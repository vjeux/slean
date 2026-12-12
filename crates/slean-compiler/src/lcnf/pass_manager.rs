//! Port of `Lean.Compiler.LCNF.PassManager` (`src/Lean/Compiler/LCNF/PassManager.lean`, Copyright
//! Lean FRO, Apache 2.0) on lean-obj's safe API: the pass manager's validation, occurrence bounds
//! and the `PassInstaller` combinators (their `install` functions as Rust closures).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::compiler_m::Phase;
use lean_types::lean::compiler::lcnf::pass_manager::{
    Pass, PassApi as _, PassInstaller, PassInstallerApi as _, PassManager, PassManagerApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::{CoreFamily, CoreM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

lean_obj::import! {
    fn name_to_string(n: Name, escape: bool) -> LString = "l_Lean_Name_toString";
    fn get_pass_installer(m: &mut CoreM<'_>, n: Name) -> Result<PassInstaller, Exception> =
        "l___private_Lean_Compiler_LCNF_PassManager_0__Lean_Compiler_LCNF_PassInstaller_getPassInstallerUnsafe"(n, m..2);
}

/// `Phase.toNat`.
pub fn phase_to_nat(p: Phase) -> Nat {
    Nat::small(p as usize)
}

/// `toString` of a `Phase`.
fn phase_str(p: Phase) -> &'static str {
    match p as u8 {
        0 => "base",
        1 => "mono",
        _ => "impure",
    }
}

fn name_str(n: &Name) -> String {
    name_to_string(n.clone(), true).as_str().to_string()
}

/// `throwError s` with a `String` (coerced: `ofFormat (text s)`).
fn throw_str<T>(m: &mut CoreM<'_>, s: &str) -> Res<T> {
    let msg = slean_core::rt::message::of_format(
        lean_types::init::data::format::basic::Format::text(LString::new(s)),
    );
    Err(crate::lcnf::types::throw_core_error(m, msg))
}

/// `validatePasses phase passes`.
fn validate_passes(m: &mut CoreM<'_>, phase: Phase, passes: &LArray<Pass>) -> Res<()> {
    for pass in passes.iter() {
        if pass.phase() as u8 != phase as u8 {
            let s = format!(
                "{} has phase {} but should have {}",
                name_str(pass.name()),
                phase_str(pass.phase()),
                phase_str(phase)
            );
            return throw_str(m, &s);
        }
    }
    Ok(())
}

/// `PassManager.validate manager`.
pub fn validate(m: &mut CoreM<'_>, manager: &PassManager) -> Res<()> {
    validate_passes(m, Phase::Base, manager.base_passes())?;
    validate_passes(m, Phase::Mono, manager.mono_passes())?;
    validate_passes(m, Phase::Mono, manager.mono_passes_no_lambda())
}

/// `PassManager.findOccurrenceBounds targetName passes`.
pub fn find_occurrence_bounds(
    m: &mut CoreM<'_>,
    target: &Name,
    passes: &LArray<Pass>,
) -> Res<(Nat, Nat)> {
    let mut lowest: Option<Nat> = None;
    let mut highest: Option<Nat> = None;
    for pass in passes.iter() {
        if pass.name() == target {
            if lowest.is_none() {
                lowest = Some(pass.occurrence().clone());
            }
            highest = Some(pass.occurrence().clone());
        }
    }
    match (lowest, highest) {
        (Some(l), Some(h)) => Ok((l, h)),
        _ => throw_str(
            m,
            &format!("Could not find any occurrence of {}", name_str(target)),
        ),
    }
}

/// A `PassInstaller` of `phase`: its `install` a closure over `captures` (the Lean closure's fixed
/// arguments, so an installer stored in an extension can cross threads; spec 003 FR13).
fn installer(
    phase: Phase,
    captures: Vec<Obj>,
    f: impl Fn(&mut CoreM<'_>, &[Obj], LArray<Pass>) -> Res<LArray<Pass>> + Send + Sync + 'static,
) -> PassInstaller {
    let c = Closure::from_monadic_fn_with::<CoreFamily>(captures, 1, move |m, caps, a| {
        f(m, caps, LArray::<Pass>::from_obj(a[0].clone()))
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    PassInstaller::mk(phase, c.into_obj())
}

/// `installer.install passes`.
fn install(m: &mut CoreM<'_>, inst: &PassInstaller, passes: LArray<Pass>) -> Res<LArray<Pass>> {
    let c = Closure::from_obj(inst.install().clone());
    let r = c
        .call(m, vec![passes.into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(LArray::<Pass>::from_obj(r))
}

/// `PassInstaller.installAtEnd phase p`.
pub fn install_at_end(phase: Phase, p: Pass) -> PassInstaller {
    installer(phase, vec![p.into_obj()], |_, caps, passes| {
        let mut v: Vec<Pass> = passes.iter().cloned().collect();
        v.push(Pass::from_obj(caps[0].clone()));
        Ok(LArray::from_vec(v))
    })
}

/// `PassInstaller.append phase passesNew`.
pub fn append(phase: Phase, passes_new: LArray<Pass>) -> PassInstaller {
    installer(phase, vec![passes_new.into_obj()], |_, caps, passes| {
        let mut v: Vec<Pass> = passes.iter().cloned().collect();
        v.extend(LArray::<Pass>::cast_ref(&caps[0]).iter().cloned());
        Ok(LArray::from_vec(v))
    })
}

/// `PassInstaller.withEachOccurrence phase targetName f`.
pub fn with_each_occurrence(phase: Phase, target: Name, f: Obj) -> PassInstaller {
    installer(phase, vec![target.into_obj(), f], move |m, caps, passes| {
        let target = Name::cast_ref(&caps[0]);
        let f = &caps[1];
        let (lo, hi) = find_occurrence_bounds(m, target, &passes)?;
        let mut passes = passes;
        let (lo, hi) = (
            lo.to_small().unwrap_or(usize::MAX),
            hi.to_small().unwrap_or(0),
        );
        let mut occ = lo;
        while occ <= hi {
            let inst = PassInstaller::from_obj(
                Closure::from_obj(f.clone()).apply1(Nat::small(occ).into_obj()),
            );
            if inst.phase() as u8 != phase as u8 {
                // `panic! "phase mismatch"` (PassManager.lean, `withEachOccurrence`).
                let msg = lean_calls::init::util::mk_panic_message_with_decl(
                    &LString::new("Lean.Compiler.LCNF.PassManager"),
                    &LString::new("Lean.Compiler.LCNF.PassInstaller.withEachOccurrence"),
                    Nat::small(PANIC_LINE),
                    Nat::small(PANIC_COL),
                    &LString::new("phase mismatch"),
                );
                // `panic msg` at `CoreM`: its `default` action throws `default`.
                let act = lean_calls::init::prelude::panic_core(
                    &slean_env::globals::core_inst_inhabited_core_m(),
                    msg,
                );
                lean_obj::closure::Closure::from_obj(act)
                    .call(m, vec![])
                    .map_err(Exception::from_obj)?;
            }
            passes = install(m, &inst, passes)?;
            occ += 1;
        }
        Ok(passes)
    })
}

const PANIC_LINE: usize = 170;
const PANIC_COL: usize = 8;

fn find_idx(passes: &LArray<Pass>, target: &Name, occurrence: &Nat) -> Option<usize> {
    passes
        .iter()
        .position(|p| p.name() == target && p.occurrence() == occurrence)
}

/// `PassInstaller.installAfter phase targetName p occurrence`.
pub fn install_after(phase: Phase, target: Name, p: Obj, occurrence: Nat) -> PassInstaller {
    installer(
        phase,
        vec![target.into_obj(), p, occurrence.into_obj()],
        |m, caps, passes| {
            let (target, p, occurrence) =
                (Name::cast_ref(&caps[0]), &caps[1], Nat::cast_ref(&caps[2]));
            let Some(idx) = find_idx(&passes, target, occurrence) else {
                let t = name_str(target);
                return throw_str(
                    m,
                    &format!(
                        "Tried to insert pass after {t}, occurrence {occurrence} but {t} is not in the pass list"
                    ),
                );
            };
            let mut v: Vec<Pass> = passes.iter().cloned().collect();
            let new =
                Pass::from_obj(Closure::from_obj(p.clone()).apply1(v[idx].clone().into_obj()));
            v.insert(idx + 1, new);
            Ok(LArray::from_vec(v))
        },
    )
}

/// `PassInstaller.installBefore phase targetName p occurrence`.
pub fn install_before(phase: Phase, target: Name, p: Obj, occurrence: Nat) -> PassInstaller {
    installer(
        phase,
        vec![target.into_obj(), p, occurrence.into_obj()],
        |m, caps, passes| {
            let (target, p, occurrence) =
                (Name::cast_ref(&caps[0]), &caps[1], Nat::cast_ref(&caps[2]));
            let Some(idx) = find_idx(&passes, target, occurrence) else {
                let t = name_str(target);
                return throw_str(
                    m,
                    &format!(
                        "Tried to insert pass after {t}, occurrence {occurrence} but {t} is not in the pass list"
                    ),
                );
            };
            let mut v: Vec<Pass> = passes.iter().cloned().collect();
            let new =
                Pass::from_obj(Closure::from_obj(p.clone()).apply1(v[idx].clone().into_obj()));
            v.insert(idx, new);
            Ok(LArray::from_vec(v))
        },
    )
}

/// `PassInstaller.replacePass phase targetName p occurrence`.
pub fn replace_pass(phase: Phase, target: Name, p: Obj, occurrence: Nat) -> PassInstaller {
    installer(
        phase,
        vec![target.into_obj(), p, occurrence.into_obj()],
        |m, caps, passes| {
            let (target, p, occurrence) =
                (Name::cast_ref(&caps[0]), &caps[1], Nat::cast_ref(&caps[2]));
            let Some(idx) = find_idx(&passes, target, occurrence) else {
                let t = name_str(target);
                return throw_str(
                    m,
                    &format!(
                        "Tried to replace {t}, occurrence {occurrence} but {t} is not in the pass list"
                    ),
                );
            };
            let mut v: Vec<Pass> = passes.iter().cloned().collect();
            v[idx] = Pass::from_obj(Closure::from_obj(p.clone()).apply1(v[idx].clone().into_obj()));
            Ok(LArray::from_vec(v))
        },
    )
}

/// A closure `fun occurrence => mk phase targetName p occurrence`.
fn per_occurrence(
    phase: Phase,
    target: Name,
    p: Obj,
    mk: fn(Phase, Name, Obj, Nat) -> PassInstaller,
) -> Obj {
    Closure::from_fn_with(vec![target.into_obj(), p], 1, move |c, a| {
        mk(
            phase,
            Name::from_obj(c[0].clone()),
            c[1].clone(),
            Nat::from_obj(a[0].clone()),
        )
        .into_obj()
    })
    .into_obj()
}

/// `PassInstaller.installAfterEach phase targetName p`.
pub fn install_after_each(phase: Phase, target: Name, p: Obj) -> PassInstaller {
    with_each_occurrence(
        phase,
        target.clone(),
        per_occurrence(phase, target, p, install_after),
    )
}

/// `PassInstaller.installBeforeEachOccurrence phase targetName p`.
pub fn install_before_each_occurrence(phase: Phase, target: Name, p: Obj) -> PassInstaller {
    with_each_occurrence(
        phase,
        target.clone(),
        per_occurrence(phase, target, p, install_before),
    )
}

/// `PassInstaller.replaceEachOccurrence phase targetName p`.
pub fn replace_each_occurrence(phase: Phase, target: Name, p: Obj) -> PassInstaller {
    with_each_occurrence(
        phase,
        target.clone(),
        per_occurrence(phase, target, p, replace_pass),
    )
}

/// `PassInstaller.run manager installer`.
pub fn run(m: &mut CoreM<'_>, manager: PassManager, inst: &PassInstaller) -> Res<PassManager> {
    Ok(match inst.phase() as u8 {
        0 => {
            let ps = install(m, inst, manager.base_passes().clone())?;
            manager.with_base_passes(ps)
        }
        1 => {
            let ps = install(m, inst, manager.mono_passes().clone())?;
            manager.with_mono_passes(ps)
        }
        _ => {
            let ps = install(m, inst, manager.impure_passes().clone())?;
            manager.with_impure_passes(ps)
        }
    })
}

/// `PassInstaller.runFromDecl manager declName`.
pub fn run_from_decl(m: &mut CoreM<'_>, manager: PassManager, decl_name: Name) -> Res<PassManager> {
    let inst = get_pass_installer(m, decl_name)?;
    let new_state = run(m, manager, &inst)?;
    validate(m, &new_state)?;
    Ok(new_state)
}

/// Port entries of `Lean.Compiler.LCNF.PassManager`.
pub mod entries {
    use super::*;

    /// `Phase.toNat`.
    pub fn phase_to_nat(p: Phase) -> Nat {
        super::phase_to_nat(p)
    }
    /// `PassManager.validate`.
    pub fn validate(m: &mut CoreM<'_>, manager: &PassManager) -> Res<()> {
        super::validate(m, manager)
    }
    /// `PassManager.findOccurrenceBounds`.
    pub fn find_occurrence_bounds(
        m: &mut CoreM<'_>,
        target: Name,
        passes: &LArray<Pass>,
    ) -> Res<lean_types::Prod<Nat, Nat>> {
        let (l, h) = super::find_occurrence_bounds(m, &target, passes)?;
        Ok(lean_types::Prod::new(l, h))
    }
    /// `PassInstaller.installAtEnd`.
    pub fn install_at_end(phase: Phase, p: Pass) -> PassInstaller {
        super::install_at_end(phase, p)
    }
    /// `PassInstaller.append`.
    pub fn append(phase: Phase, passes_new: LArray<Pass>) -> PassInstaller {
        super::append(phase, passes_new)
    }
    /// `PassInstaller.withEachOccurrence`.
    pub fn with_each_occurrence(phase: Phase, target: Name, f: Obj) -> PassInstaller {
        super::with_each_occurrence(phase, target, f)
    }
    /// `PassInstaller.installAfter`.
    pub fn install_after(phase: Phase, target: Name, p: Obj, occurrence: Nat) -> PassInstaller {
        super::install_after(phase, target, p, occurrence)
    }
    /// `PassInstaller.installAfterEach`.
    pub fn install_after_each(phase: Phase, target: Name, p: Obj) -> PassInstaller {
        super::install_after_each(phase, target, p)
    }
    /// `PassInstaller.installBefore`.
    pub fn install_before(phase: Phase, target: Name, p: Obj, occurrence: Nat) -> PassInstaller {
        super::install_before(phase, target, p, occurrence)
    }
    /// `PassInstaller.installBeforeEachOccurrence`.
    pub fn install_before_each_occurrence(phase: Phase, target: Name, p: Obj) -> PassInstaller {
        super::install_before_each_occurrence(phase, target, p)
    }
    /// `PassInstaller.replacePass`.
    pub fn replace_pass(phase: Phase, target: Name, p: Obj, occurrence: Nat) -> PassInstaller {
        super::replace_pass(phase, target, p, occurrence)
    }
    /// `PassInstaller.replaceEachOccurrence`.
    pub fn replace_each_occurrence(phase: Phase, target: Name, p: Obj) -> PassInstaller {
        super::replace_each_occurrence(phase, target, p)
    }
    /// `PassInstaller.run`.
    pub fn run(m: &mut CoreM<'_>, manager: PassManager, inst: PassInstaller) -> Res<PassManager> {
        super::run(m, manager, &inst)
    }
    /// `PassInstaller.runFromDecl`.
    pub fn run_from_decl(
        m: &mut CoreM<'_>,
        manager: PassManager,
        decl_name: Name,
    ) -> Res<PassManager> {
        super::run_from_decl(m, manager, decl_name)
    }
}

lean_obj::import! {
    /// `Pass.mkPerDeclaration._lam_0` (`fun xs => xs.mapM fun decl => do checkSystem "LCNF
    /// compiler"; run decl`) over its exported entry, `run` fixed.
    pub pap fn mk_per_declaration_run_closure(run: Obj) -> Closure = "l_Lean_Compiler_LCNF_Pass_mkPerDeclaration___lam__0___boxed" / 7;
}

/// Port entries of src/Lean/Compiler/LCNF/PassManager.lean's pass constructors.
pub mod pass_entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::basic::Purity;

    /// `Pass.mkPerDeclaration name phase run occurrence`: a pass running `run` on each
    /// declaration, `checkSystem "LCNF compiler"` before each.
    pub fn mk_per_declaration(name: Name, phase: Phase, run: Obj, occurrence: Nat) -> Pass {
        Pass::mk(
            occurrence,
            phase,
            phase,
            false,
            name,
            mk_per_declaration_run_closure(run).into_obj(),
        )
    }

    /// `Phase.withPurityCheck pp ip x`: `x h` when `pp.toPurity = ip`, a panic otherwise.
    pub fn with_purity_check(
        inst: &lean_types::init::prelude::Inhabited<Obj>,
        pp: Phase,
        ip: Purity,
        x: Obj,
    ) -> Obj {
        let pu = crate::lcnf::compiler_m_ports::phase_to_purity(pp);
        if pu as u8 == ip as u8 {
            return Closure::cast_ref(&x).apply1(Obj::boxed(0));
        }
        let phase = match pp as u8 {
            0 => "base",
            1 => "mono",
            _ => "impure",
        };
        let purity = if ip as u8 == 0 { "pure" } else { "impure" };
        let msg = format!(
            "PANIC at Lean.Compiler.LCNF.Phase.withPurityCheck Lean.Compiler.LCNF.PassManager:33:4: Compiler error: {phase} is not equivalent to IR phase {purity}, this is a bug"
        );
        lean_calls::init::prelude::panic_core(inst, LString::new(&msg))
    }
}

/// Port entries of src/Lean/Compiler/LCNF/PassManager.lean's phase order.
pub mod phase_order_entries {
    use super::*;

    /// `instance : Decidable (p1 < p2) := Nat.decLt p1.toNat p2.toNat`.
    pub fn inst_decidable_lt_phase(p1: Phase, p2: Phase) -> bool {
        (p1 as u8) < (p2 as u8)
    }
    /// `instance : Decidable (p1 ≤ p2) := Nat.decLe p1.toNat p2.toNat`.
    pub fn inst_decidable_le_phase(p1: Phase, p2: Phase) -> bool {
        (p1 as u8) <= (p2 as u8)
    }
}

/// Port entries of PassManager.lean's instances and `getPassInstallerUnsafe`
/// (src/Lean/Compiler/LCNF/PassManager.lean).
pub mod instance_entries {
    use super::*;

    lean_obj::import! {
        pap fn to_string_phase_lam_0_pap() -> Closure = "l_Lean_Compiler_LCNF_instToStringPhase___lam__0___boxed" / 1;
        pap fn inhabited_pass_lam_0_pap() -> Closure = "l_Lean_Compiler_LCNF_instInhabitedPass___lam__0___boxed" / 6;
    }

    /// `instance : ToString Phase`'s `toString` (`instToStringPhase._lam_0`).
    pub fn to_string_phase_lam_0(p: u8) -> LString {
        LString::new(match p {
            0 => "base",
            1 => "mono",
            _ => "impure",
        })
    }

    /// `instance : ToString Phase`: its `toString`'s closure.
    pub fn inst_to_string_phase() -> Obj {
        to_string_phase_lam_0_pap().into_obj()
    }

    /// `instance : LT Phase` (a proposition: erased).
    pub fn inst_lt_phase() -> Obj {
        Obj::boxed(0)
    }

    /// `instance : LE Phase` (a proposition: erased).
    pub fn inst_le_phase() -> Obj {
        Obj::boxed(0)
    }

    /// `instance : Inhabited Pass`: `{ phase := .base, name := default, run := fun decls =>
    /// return decls }` (`occurrence` 0, `phaseOut` `.base`, `shouldAlwaysRunCheck` false).
    pub fn inst_inhabited_pass() -> Obj {
        let run = inhabited_pass_lam_0_pap();
        // the scalars (`phase`, `phaseOut`, `shouldAlwaysRunCheck`) are zero
        Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0), run.into_obj()], 8).finish()
    }

    /// `getPassInstallerUnsafe declName` (private): `ofExcept <| (← getEnv).evalConstCheck
    /// PassInstaller (← getOptions) ``PassInstaller declName`, an error thrown with `throwError`.
    pub fn get_pass_installer_unsafe(
        m: &mut CoreM<'_>,
        decl_name: Name,
    ) -> Result<lean_types::lean::compiler::lcnf::pass_manager::PassInstaller, Exception> {
        use lean_types::init::prelude::{Except, ExceptView};
        use slean_core::rt::core_m::CoreOps as _;
        use slean_core::rt::trace::TraceM as _;
        let env = m.env();
        let opts = m.options().clone();
        let type_name = ["Lean", "Compiler", "LCNF", "PassInstaller"]
            .iter()
            .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
        let r = Except::<LString, Obj>::from_obj(lean_calls::lean::environment::eval_const_check(
            env, &opts, type_name, decl_name,
        ));
        let err = match r.view() {
            ExceptView::Ok { a0 } => return Ok(Value::from_obj(a0.clone())),
            ExceptView::Error { a0 } => a0.clone(),
            _ => unreachable!("an Except"),
        };
        let msg = lean_calls::lean::message::string_to_message_data(err);
        let msg = m.add_message_context(msg)?;
        Err(Exception::error(m.ref_(), msg))
    }
}

/// `instance : Inhabited Pass`'s `run := fun decls => return decls` (`instInhabitedPass._lam_0`).
pub fn inhabited_pass_lam_0(
    _m: &mut lean_types::monad::CompilerM<'_>,
    decls: Obj,
) -> Result<Obj, Exception> {
    Ok(decls)
}

/// `Pass.mkPerDeclaration._lam_0` (src/Lean/Compiler/LCNF/PassManager.lean): `fun xs => xs.mapM fun
/// decl => do checkSystem "LCNF compiler"; run decl`.
pub fn mk_per_declaration_lam_0(
    m: &mut lean_types::monad::CompilerM<'_>,
    run: Obj,
    decls: Obj,
) -> Result<Obj, Exception> {
    use slean_core::rt::core_m::CoreOps as _;
    let run = Closure::from_obj(run);
    let decls = LArray::<Obj>::from_obj(decls);
    let mut out = Vec::with_capacity(decls.len());
    for d in decls.iter() {
        m.inner_mut().check_system("LCNF compiler")?;
        out.push(run.call(m, vec![d.clone()]).map_err(Exception::from_obj)?);
    }
    Ok(LArray::from_vec(out).into_obj())
}

/// `phase.withPurityCheck .pure fun h => .mkPerDeclaration name phase run occurrence`: the pass
/// constructors of CSE.lean and Simp.lean (`cse`, `simp`), the purity check's panic returning
/// `instInhabitedPass`'s value for an impure phase.
pub(crate) fn pure_per_declaration_pass(
    phase: Phase,
    name: Name,
    run: Obj,
    occurrence: Nat,
) -> Pass {
    use lean_types::lean::compiler::lcnf::basic::Purity;
    let x = Closure::from_fn_with(
        vec![name.into_obj(), run, occurrence.into_obj()],
        1,
        move |caps, _h| {
            pass_entries::mk_per_declaration(
                Name::from_obj(caps[0].clone()),
                phase,
                caps[1].clone(),
                Nat::from_obj(caps[2].clone()),
            )
            .into_obj()
        },
    );
    Pass::from_obj(pass_entries::with_purity_check(
        &lean_types::init::prelude::Inhabited::from_obj(instance_entries::inst_inhabited_pass()),
        phase,
        Purity::Pure,
        x.into_obj(),
    ))
}
