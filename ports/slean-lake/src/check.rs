//! Lake.Check: the axiom and challenge/solution checks over exported environments
//! (`Lake/Check/Util.lean`, `Lake/Check/Axioms.lean`, `Lake/Check/Compare.lean`).

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::containers::{ListApi, OptionApi};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView};

lean_obj::import! {
    /// `Lean.Expr.getUsedConstants e`.
    fn get_used_constants_c(e: Obj) -> Obj = "l_Lean_Expr_getUsedConstants";
}

struct NameOps;

impl slean_rt::containers::key::KeyOps for NameOps {
    fn hash(&self, k: &Obj) -> u64 {
        NameApi::hash(Name::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        lean_types::externs::init::prelude::name_beq(Name::cast_ref(a), Name::cast_ref(b))
    }
}

/// `env.constMap[n]?` of a `LeanExport.ExportedEnv` (`[constMap, constOrder]`).
fn find_const<'a>(env: &'a Obj, n: &Name) -> Option<&'a Obj> {
    let map = env.ctor().expect("an ExportedEnv").field(0);
    slean_rt::containers::hash_map::raw::find_entry(&NameOps, map, n.as_obj()).map(|(_, v)| v)
}

fn used_constants(e: &Obj) -> Vec<Name> {
    LArray::<Obj>::from_obj(get_used_constants_c(e.clone()))
        .iter()
        .map(|n| Name::cast_ref(n).clone())
        .collect()
}

fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor").field(i)
}

/// `ConstantInfo.toConstantVal`'s type: field 2 of the `ConstantVal` (`[name, levelParams,
/// type]`) at the head of every variant's value.
fn const_val(info: &Obj) -> &Obj {
    field(field(info, 0), 0)
}

/// `Lake.Check.runForUsedConsts info f`: `f` on the constants of the type, the constant itself,
/// those of its value (opaque ones included), and an inductive's constructors and mutual block,
/// a constructor's inductive, or a recursor's rule constructors and their right-hand sides'
/// constants.
pub fn run_for_used_consts<E>(
    info: &Obj,
    f: &mut dyn FnMut(&Name) -> Result<(), E>,
) -> Result<(), E> {
    let cv = const_val(info);
    for n in used_constants(field(cv, 2)) {
        f(&n)?;
    }
    f(Name::cast_ref(field(cv, 0)))?;
    if let Some(v) =
        slean_lean::data::vocab::declaration::value_q(ConstantInfo::cast_ref(info).clone(), true)
            .get()
    {
        for n in used_constants(v.as_obj()) {
            f(&n)?;
        }
    }
    let names = |o: &Obj| -> Vec<Name> {
        lean_types::List::<Name>::cast_ref(o)
            .iter()
            .cloned()
            .collect()
    };
    match ConstantInfo::cast_ref(info).view() {
        ConstantInfoView::InductInfo { val } => {
            let v = val.as_obj();
            // `InductiveVal`: [toConstantVal, numParams, numIndices, all, ctors, numNested].
            for n in names(field(v, 4)) {
                f(&n)?;
            }
            for n in names(field(v, 3)) {
                f(&n)?;
            }
        }
        ConstantInfoView::CtorInfo { val } => {
            // `ConstructorVal`: [toConstantVal, induct, cidx, numParams, numFields].
            f(Name::cast_ref(field(val.as_obj(), 1)))?;
        }
        ConstantInfoView::RecInfo { val } => {
            // `RecursorVal`: [toConstantVal, all, numParams, numIndices, numMotives, numMinors,
            // rules]; a `RecursorRule` is [ctor, nfields, rhs].
            for rule in lean_types::List::<Obj>::cast_ref(field(val.as_obj(), 6)).iter() {
                f(Name::cast_ref(field(rule, 0)))?;
                for n in used_constants(field(rule, 2)) {
                    f(&n)?;
                }
            }
        }
        _ => {}
    }
    Ok(())
}

/// `Lake.Check.runForUsedConsts` (a port of the generic version for the identity monad cases is
/// not needed: its callers are ported).
fn except(r: Result<(), String>) -> Obj {
    match r {
        Ok(()) => Obj::new_ctor(1, [Obj::boxed(0)], 0).finish(),
        Err(e) => Obj::new_ctor(0, [LString::new(&e).into_obj()], 0).finish(),
    }
}

fn is_axiom(info: &Obj) -> bool {
    matches!(
        ConstantInfo::cast_ref(info).view(),
        ConstantInfoView::AxiomInfo { .. }
    )
}

/// `Lake.Check.Axioms.loop` from the worklist: each unchecked target's used constants, each
/// required in the solution and, when an axiom, among the legal ones; unchecked ones queued.
fn axioms_loop(
    solution: &Obj,
    legal: &std::collections::HashSet<NameKey>,
    worklist: Vec<Name>,
) -> Result<(), String> {
    let mut worklist = worklist;
    let mut checked = std::collections::HashSet::new();
    while let Some(target) = worklist.pop() {
        if checked.contains(&NameKey(target.clone())) {
            continue;
        }
        let info = find_const(solution, &target)
            .ok_or_else(|| format!("Constant not found in solution '{}'", name_str(&target)))?
            .clone();
        run_for_used_consts(&info, &mut |n: &Name| -> Result<(), String> {
            let i = find_const(solution, n)
                .ok_or_else(|| format!("Constant not found in solution '{}'", name_str(n)))?;
            if is_axiom(i)
                && !legal.contains(&NameKey(Name::cast_ref(field(const_val(i), 0)).clone()))
            {
                return Err(format!("Illegal axiom detected: '{}'", name_str(n)));
            }
            if !checked.contains(&NameKey(n.clone())) {
                worklist.push(n.clone());
            }
            Ok(())
        })?;
        checked.insert(NameKey(target));
    }
    Ok(())
}

/// A `Name` keyed by Lean's hash and equality.
#[derive(Clone)]
struct NameKey(Name);

impl PartialEq for NameKey {
    fn eq(&self, other: &Self) -> bool {
        lean_types::externs::init::prelude::name_beq(&self.0, &other.0)
    }
}

impl Eq for NameKey {}

impl std::hash::Hash for NameKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(NameApi::hash(&self.0));
    }
}

/// `Lake.Check.usedAxioms env`: each axiom some constant refers to (not itself), with its first
/// referrer in export order.
pub fn used_axioms(env: &Obj) -> LArray<Obj> {
    let order = env.ctor().expect("an ExportedEnv").field(1);
    let mut seen = std::collections::HashSet::new();
    let mut used = Vec::new();
    for name in LArray::<Obj>::cast_ref(order).iter() {
        let name = Name::cast_ref(name).clone();
        let Some(info) = find_const(env, &name).cloned() else {
            continue;
        };
        let _ = run_for_used_consts::<()>(&info, &mut |r: &Name| {
            if !lean_types::externs::init::prelude::name_beq(r, &name)
                && find_const(env, r).is_some_and(is_axiom)
                && seen.insert(NameKey(r.clone()))
            {
                used.push(
                    Obj::new_ctor(0, [r.clone().into_obj(), name.clone().into_obj()], 0).finish(),
                );
            }
            Ok(())
        });
    }
    LArray::from_vec(used)
}

/// `Lake.Check.checkAxioms solution theoremTargets definitionTargets legalAxioms`: the targets
/// (theorems, then definitions, of those kinds in the solution) checked to use only legal
/// axioms.
#[lean_obj::lean_export("Lake.Check.checkAxioms", boxed)]
pub fn check_axioms(
    solution: lean_types::lean_export::parse::ExportedEnv,
    theorems: &LArray<Name>,
    definitions: &LArray<Name>,
    legal: &LArray<Name>,
) -> lean_types::init::prelude::Except<LString, lean_types::init::prelude::PUnit> {
    let solution = lean_obj::Value::into_obj(solution);
    let r = (|| {
        let mut worklist = Vec::new();
        for t in theorems.iter() {
            let c = find_const(&solution, t)
                .ok_or_else(|| format!("Const not found in solution: '{}'", name_str(t)))?;
            let ConstantInfoView::ThmInfo { .. } = ConstantInfo::cast_ref(c).view() else {
                return Err(format!(
                    "Solution constant is not a theorem: '{}'",
                    name_str(t)
                ));
            };
            worklist.push(Name::cast_ref(field(const_val(c), 0)).clone());
        }
        for t in definitions.iter() {
            let c = find_const(&solution, t)
                .ok_or_else(|| format!("Const not found in solution: '{}'", name_str(t)))?;
            let ConstantInfoView::DefnInfo { .. } = ConstantInfo::cast_ref(c).view() else {
                return Err(format!(
                    "Solution constant is not a definition: '{}'",
                    name_str(t)
                ));
            };
            worklist.push(Name::cast_ref(field(const_val(c), 0)).clone());
        }
        let legal: std::collections::HashSet<NameKey> =
            legal.iter().map(|n| NameKey(n.clone())).collect();
        axioms_loop(&solution, &legal, worklist)
    })();
    lean_types::init::prelude::Except::from_obj(except(r))
}

/// `Lake.Check.definitionHoleMatches challengeHole solutionHole`: equal constant values and
/// safety (`DefinitionVal`: [toConstantVal, value, hints, safety, all]).
pub fn definition_hole_matches(challenge: &Obj, solution: &Obj) -> bool {
    let cv = |o: &Obj| lean_types::lean::declaration::ConstantVal::cast_ref(field(o, 0)).clone();
    let safety = |o: &Obj| o.ctor().expect("a DefinitionVal").u8(0);
    ::lean_types::lean::declaration::lean_inst_beq_constant_val_beq::<
        ::slean_lean::data::derive_rt::Rt,
    >(&cv(challenge), &cv(solution))
        && ::lean_types::lean::declaration::lean_inst_beq_definition_safety_beq::<
            ::slean_lean::data::derive_rt::Rt,
        >(
            lean_types::lean::declaration::DefinitionSafety::from_repr(safety(challenge)),
            lean_types::lean::declaration::DefinitionSafety::from_repr(safety(solution)),
        )
}

/// `Lake.Check.compareAt challenge solution theoremTargets definitionTargets primitive`: the
/// theorem targets' statements (theorems or axioms on both sides) and the definition targets'
/// holes compared, then every constant they reach checked equal between challenge and solution
/// (only the types of the targets' solutions).
#[lean_obj::lean_export("Lake.Check.compareAt", boxed)]
pub fn compare_at(
    challenge: lean_types::lean_export::parse::ExportedEnv,
    solution: lean_types::lean_export::parse::ExportedEnv,
    theorems: &LArray<Name>,
    definitions: &LArray<Name>,
    primitive: LArray<Name>,
) -> lean_types::init::prelude::Except<LString, lean_types::init::prelude::PUnit> {
    let (challenge, solution) = (
        lean_obj::Value::into_obj(challenge),
        lean_obj::Value::into_obj(solution),
    );
    let r = (|| {
        let mut worklist: Vec<Name> = primitive.iter().cloned().collect();
        for t in theorems.iter() {
            let c = find_const(&challenge, t)
                .ok_or_else(|| format!("Const not found in challenge: '{}'", name_str(t)))?;
            let s = find_const(&solution, t)
                .ok_or_else(|| format!("Const not found in solution: '{}'", name_str(t)))?;
            let kinds_match = matches!(
                (
                    ConstantInfo::cast_ref(c).view(),
                    ConstantInfo::cast_ref(s).view()
                ),
                (
                    ConstantInfoView::ThmInfo { .. },
                    ConstantInfoView::ThmInfo { .. }
                ) | (
                    ConstantInfoView::AxiomInfo { .. },
                    ConstantInfoView::AxiomInfo { .. }
                )
            );
            if !kinds_match {
                return Err(format!(
                    "Challenge and solution constant kind don't match: '{}'",
                    name_str(t)
                ));
            }
            let (cc, sc) = (const_val(c), const_val(s));
            if !::lean_types::lean::declaration::lean_inst_beq_constant_val_beq::<
                ::slean_lean::data::derive_rt::Rt,
            >(
                lean_types::lean::declaration::ConstantVal::cast_ref(cc),
                lean_types::lean::declaration::ConstantVal::cast_ref(sc),
            ) {
                return Err(format!(
                    "Challenge and solution theorem statement do not match: '{}'",
                    name_str(t)
                ));
            }
            worklist.extend(used_constants(field(cc, 2)));
        }
        for t in definitions.iter() {
            let c = find_const(&challenge, t)
                .ok_or_else(|| format!("Const not found in challenge: '{}'", name_str(t)))?;
            let s = find_const(&solution, t)
                .ok_or_else(|| format!("Const not found in solution: '{}'", name_str(t)))?;
            let ConstantInfoView::DefnInfo { .. } = ConstantInfo::cast_ref(c).view() else {
                return Err(format!(
                    "Challenge constant is not a definition: '{}'",
                    name_str(t)
                ));
            };
            let ConstantInfoView::DefnInfo { .. } = ConstantInfo::cast_ref(s).view() else {
                return Err(format!(
                    "Solution constant is not a definition: '{}'",
                    name_str(t)
                ));
            };
            if !definition_hole_matches(field(c, 0), field(s, 0)) {
                return Err(format!(
                    "Const does not match between challenge and target '{}'",
                    name_str(t)
                ));
            }
            worklist.push(Name::cast_ref(field(const_val(s), 0)).clone());
        }
        let defs: std::collections::HashSet<NameKey> =
            definitions.iter().map(|n| NameKey(n.clone())).collect();
        let thms: std::collections::HashSet<NameKey> =
            theorems.iter().map(|n| NameKey(n.clone())).collect();
        compare_loop(&challenge, &solution, &defs, &thms, worklist)
    })();
    lean_types::init::prelude::Except::from_obj(except(r))
}

/// `Lake.Check.Compare.loop`: each unchecked constant found on both sides; a target's solution
/// contributes its type's constants, any other constant must be equal on both sides and
/// contributes everything it uses.
fn compare_loop(
    challenge: &Obj,
    solution: &Obj,
    defs: &std::collections::HashSet<NameKey>,
    thms: &std::collections::HashSet<NameKey>,
    worklist: Vec<Name>,
) -> Result<(), String> {
    let mut worklist = worklist;
    let mut checked: std::collections::HashSet<NameKey> = std::collections::HashSet::new();
    while let Some(target) = worklist.pop() {
        if checked.contains(&NameKey(target.clone())) {
            continue;
        }
        let c = find_const(challenge, &target)
            .ok_or_else(|| format!("Const not found in challenge '{}'", name_str(&target)))?;
        let s = find_const(solution, &target)
            .ok_or_else(|| format!("Const not found in solution '{}'", name_str(&target)))?;
        let sname = NameKey(Name::cast_ref(field(const_val(s), 0)).clone());
        if defs.contains(&sname) || thms.contains(&sname) {
            for n in used_constants(field(const_val(s), 2)) {
                if !checked.contains(&NameKey(n.clone())) {
                    worklist.push(n);
                }
            }
        } else {
            if !::lean_types::lean::declaration::lean_inst_beq_constant_info_beq::<
                ::slean_lean::data::derive_rt::Rt,
            >(ConstantInfo::cast_ref(c), ConstantInfo::cast_ref(s))
            {
                return Err(format!(
                    "Const does not match between challenge and target '{}'",
                    name_str(&target)
                ));
            }
            let s = s.clone();
            run_for_used_consts::<()>(&s, &mut |n: &Name| {
                if !checked.contains(&NameKey(n.clone())) {
                    worklist.push(n.clone());
                }
                Ok(())
            })
            .ok();
        }
        checked.insert(NameKey(target));
    }
    Ok(())
}

/// `Lake.Check.usedAxioms` export.
#[lean_obj::lean_export("Lake.Check.usedAxioms")]
pub fn used_axioms_port(
    env: lean_types::lean_export::parse::ExportedEnv,
) -> LArray<lean_types::Prod<Name, Name>> {
    let env = lean_obj::Value::into_obj(env);
    LArray::from_obj(used_axioms(&env).into_obj())
}

/// `Lake.Check.definitionHoleMatches` export.
#[lean_obj::lean_export("Lake.Check.definitionHoleMatches", boxed)]
pub fn definition_hole_matches_port(
    challenge: &lean_types::lean::declaration::DefinitionVal,
    solution: &lean_types::lean::declaration::DefinitionVal,
) -> bool {
    definition_hole_matches(challenge.as_obj(), solution.as_obj())
}
