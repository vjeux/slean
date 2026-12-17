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
    let msg = crate::core::rt::message::of_format(
        lean_types::init::data::format::basic::Format::text(LString::new(s)),
    );
    Err(crate::compiler::lcnf::types::throw_core_error(m, msg))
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
                let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Lean.Compiler.LCNF.PassManager"),
                    &LString::new("Lean.Compiler.LCNF.PassInstaller.withEachOccurrence"),
                    Nat::small(PANIC_LINE),
                    Nat::small(PANIC_COL),
                    &LString::new("phase mismatch"),
                );
                // `panic msg` at `CoreM`: its `default` action throws `default`.
                let act = lean_types::externs::init::prelude::panic_core(
                    &crate::env::globals::core_inst_inhabited_core_m(),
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
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Phase.toNat", boxed, repr(x0 = u8))]
    pub fn phase_to_nat(p: Phase) -> Nat {
        super::phase_to_nat(p)
    }
    /// `PassManager.validate`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassManager.validate", boxed)]
    pub fn validate(m: &mut CoreM<'_>, manager: &PassManager) -> Res<()> {
        super::validate(m, manager)
    }
    /// `PassManager.findOccurrenceBounds`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassManager.findOccurrenceBounds", boxed)]
    pub fn find_occurrence_bounds(
        m: &mut CoreM<'_>,
        target: Name,
        passes: &LArray<Pass>,
    ) -> Res<lean_types::Prod<Nat, Nat>> {
        let (l, h) = super::find_occurrence_bounds(m, &target, passes)?;
        Ok(lean_types::Prod::new(l, h))
    }
    /// `PassInstaller.installAtEnd`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassInstaller.installAtEnd", boxed, repr(x0 = u8))]
    pub fn install_at_end(phase: Phase, p: Pass) -> PassInstaller {
        super::install_at_end(phase, p)
    }
    /// `PassInstaller.append`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassInstaller.append", boxed, repr(x0 = u8))]
    pub fn append(phase: Phase, passes_new: LArray<Pass>) -> PassInstaller {
        super::append(phase, passes_new)
    }
    /// `PassInstaller.withEachOccurrence`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassInstaller.withEachOccurrence", boxed, repr(x0 = u8))]
    pub fn with_each_occurrence(phase: Phase, target: Name, f: Obj) -> PassInstaller {
        super::with_each_occurrence(phase, target, f)
    }
    /// `PassInstaller.installAfter`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassInstaller.installAfter", boxed, repr(x0 = u8))]
    pub fn install_after(phase: Phase, target: Name, p: Obj, occurrence: Nat) -> PassInstaller {
        super::install_after(phase, target, p, occurrence)
    }
    /// `PassInstaller.installAfterEach`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassInstaller.installAfterEach", boxed, repr(x0 = u8))]
    pub fn install_after_each(phase: Phase, target: Name, p: Obj) -> PassInstaller {
        super::install_after_each(phase, target, p)
    }
    /// `PassInstaller.installBefore`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassInstaller.installBefore", boxed, repr(x0 = u8))]
    pub fn install_before(phase: Phase, target: Name, p: Obj, occurrence: Nat) -> PassInstaller {
        super::install_before(phase, target, p, occurrence)
    }
    /// `PassInstaller.installBeforeEachOccurrence`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassInstaller.installBeforeEachOccurrence", boxed, repr(x0 = u8))]
    pub fn install_before_each_occurrence(phase: Phase, target: Name, p: Obj) -> PassInstaller {
        super::install_before_each_occurrence(phase, target, p)
    }
    /// `PassInstaller.replacePass`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassInstaller.replacePass", boxed, repr(x0 = u8))]
    pub fn replace_pass(phase: Phase, target: Name, p: Obj, occurrence: Nat) -> PassInstaller {
        super::replace_pass(phase, target, p, occurrence)
    }
    /// `PassInstaller.replaceEachOccurrence`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassInstaller.replaceEachOccurrence", boxed, repr(x0 = u8))]
    pub fn replace_each_occurrence(phase: Phase, target: Name, p: Obj) -> PassInstaller {
        super::replace_each_occurrence(phase, target, p)
    }
    /// `PassInstaller.run`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassInstaller.run", boxed)]
    pub fn run(m: &mut CoreM<'_>, manager: PassManager, inst: PassInstaller) -> Res<PassManager> {
        super::run(m, manager, &inst)
    }
    /// `PassInstaller.runFromDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PassInstaller.runFromDecl", boxed)]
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
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Pass.mkPerDeclaration", boxed, repr(x1 = u8))]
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
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Phase.withPurityCheck", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4), red_arg_boxed, repr(x2 = u8, x3 = u8))]
    pub fn with_purity_check(
        inst: &lean_types::init::prelude::Inhabited<Obj>,
        pp: Phase,
        ip: Purity,
        x: Obj,
    ) -> Obj {
        let pu = crate::compiler::lcnf::compiler_m_ports::phase_to_purity(pp);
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
        lean_types::externs::init::prelude::panic_core(inst, LString::new(&msg))
    }
}

/// Port entries of src/Lean/Compiler/LCNF/PassManager.lean's phase order.
pub mod phase_order_entries {
    use super::*;

    /// `instance : Decidable (p1 < p2) := Nat.decLt p1.toNat p2.toNat`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instDecidableLtPhase", boxed, repr(x0 = u8, x1 = u8))]
    pub fn inst_decidable_lt_phase(p1: Phase, p2: Phase) -> bool {
        (p1 as u8) < (p2 as u8)
    }
    /// `instance : Decidable (p1 ≤ p2) := Nat.decLe p1.toNat p2.toNat`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instDecidableLePhase", boxed, repr(x0 = u8, x1 = u8))]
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
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instToStringPhase._lam_0", boxed)]
    pub fn to_string_phase_lam_0(p: u8) -> LString {
        LString::new(match p {
            0 => "base",
            1 => "mono",
            _ => "impure",
        })
    }

    /// `instance : ToString Phase`: its `toString`'s closure.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instToStringPhase",
        module = "Lean.Compiler.LCNF.PassManager"
    )]
    pub fn inst_to_string_phase() -> Obj {
        to_string_phase_lam_0_pap().into_obj()
    }

    /// `instance : LT Phase` (a proposition: erased).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instLTPhase",
        module = "Lean.Compiler.LCNF.PassManager"
    )]
    pub fn inst_lt_phase() -> Obj {
        Obj::boxed(0)
    }

    /// `instance : LE Phase` (a proposition: erased).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instLEPhase",
        module = "Lean.Compiler.LCNF.PassManager"
    )]
    pub fn inst_le_phase() -> Obj {
        Obj::boxed(0)
    }

    /// `instance : Inhabited Pass`: `{ phase := .base, name := default, run := fun decls =>
    /// return decls }` (`occurrence` 0, `phaseOut` `.base`, `shouldAlwaysRunCheck` false).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instInhabitedPass",
        module = "Lean.Compiler.LCNF.PassManager"
    )]
    pub fn inst_inhabited_pass() -> Obj {
        let run = inhabited_pass_lam_0_pap();
        // the scalars (`phase`, `phaseOut`, `shouldAlwaysRunCheck`) are zero
        Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0), run.into_obj()], 8).finish()
    }

    /// `getPassInstallerUnsafe declName` (private): `ofExcept <| (← getEnv).evalConstCheck
    /// PassInstaller (← getOptions) ``PassInstaller declName`, an error thrown with `throwError`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.PassManager.0.Lean.Compiler.LCNF.PassInstaller.getPassInstallerUnsafe",
        boxed
    )]
    pub fn get_pass_installer_unsafe(
        m: &mut CoreM<'_>,
        decl_name: Name,
    ) -> Result<lean_types::lean::compiler::lcnf::pass_manager::PassInstaller, Exception> {
        use crate::core::rt::core_m::CoreOps as _;
        use crate::core::rt::trace::TraceM as _;
        use lean_types::init::prelude::{Except, ExceptView};
        let env = m.env();
        let opts = m.options().clone();
        let type_name = ["Lean", "Compiler", "LCNF", "PassInstaller"]
            .iter()
            .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
        let r = Except::<LString, Obj>::from_obj(crate::env::environment::eval_const_check(
            env, &opts, type_name, decl_name,
        ));
        let err = match r.view() {
            ExceptView::Ok { a0 } => return Ok(Value::from_obj(a0.clone())),
            ExceptView::Error { a0 } => a0.clone(),
            _ => unreachable!("an Except"),
        };
        let msg = crate::data::vocab::message_format::string_to_message_data_port(err);
        let msg = m.add_message_context(msg)?;
        Err(Exception::error(m.ref_(), msg))
    }
}

/// `instance : Inhabited Pass`'s `run := fun decls => return decls` (`instInhabitedPass._lam_0`).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instInhabitedPass._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn inhabited_pass_lam_0(
    _m: &mut lean_types::monad::CompilerM<'_>,
    decls: Obj,
) -> Result<Obj, Exception> {
    Ok(decls)
}

/// `Pass.mkPerDeclaration._lam_0` (src/Lean/Compiler/LCNF/PassManager.lean): `fun xs => xs.mapM fun
/// decl => do checkSystem "LCNF compiler"; run decl`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Pass.mkPerDeclaration._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn mk_per_declaration_lam_0(
    m: &mut lean_types::monad::CompilerM<'_>,
    run: Obj,
    decls: Obj,
) -> Result<Obj, Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    let run = Closure::from_obj(run);
    let decls = LArray::<Obj>::from_obj(decls);
    let mut out = Vec::with_capacity(decls.len());
    for d in decls.iter() {
        m.inner_mut().check_system("LCNF compiler")?;
        out.push(run.call(m, vec![d.clone()]).map_err(Exception::from_obj)?);
    }
    Ok(LArray::from_vec(out).into_obj())
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_compiler_lcnf_instinhabitedpassinstaller_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instInhabitedPassInstaller_default___lam__0___boxed" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedPassInstaller", module = "Lean.Compiler.LCNF.PassManager")] pub c_l_lean_compiler_lcnf_instinhabitedpassinstaller "Lean.Compiler.LCNF.instInhabitedPassInstaller" = { c_l_lean_compiler_lcnf_instinhabitedpassinstaller_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedPassInstaller.default", module = "Lean.Compiler.LCNF.PassManager")] pub c_l_lean_compiler_lcnf_instinhabitedpassinstaller_default "Lean.Compiler.LCNF.instInhabitedPassInstaller.default" = {
        let v34_x_1 = obj(p_l_lean_compiler_lcnf_instinhabitedpassinstaller_default_lam_0_boxed_0());
        let v34_x_2 = 0u8;
        ctor(0, [v34_x_1.clone()], 1).u8(0, v34_x_2).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.Pass.phaseInv._autoParam", module = "Lean.Compiler.LCNF.PassManager")] pub c_l_lean_compiler_lcnf_pass_phaseinv_autoparam "Lean.Compiler.LCNF.Pass.phaseInv._autoParam" = {
        let v70_x_1 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_45();
        let v69_x_1 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_45();
        let v68_x_1 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_45();
        let v67_x_1 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_45();
        let v56_x_1 = boxed(0);
        let v55_x_1 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_32();
        let v56_x_2 = f_l_lean_name_mkstr1(v55_x_1.clone());
        let v54_x_1 = nat(6);
        let v54_x_2 = nat(0);
        let v54_x_3 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_32();
        let v56_x_3 = ctor(0, [v54_x_3.clone(), v54_x_2.clone(), v54_x_1.clone()], 0).finish();
        let v56_x_4 = boxed(2);
        let v57_x_1 = ctor(3, [v56_x_4.clone(), v56_x_3.clone(), v56_x_2.clone(), v56_x_1.clone()], 0).finish();
        let v57_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_22();
        let v58_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v57_x_2.clone()).push(v57_x_1.clone()));
        let v58_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_19();
        let v58_x_3 = boxed(2);
        let v59_x_1 = ctor(1, [v58_x_3.clone(), v58_x_2.clone(), v58_x_1.clone()], 0).finish();
        let v59_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_5();
        let v60_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v59_x_2.clone()).push(v59_x_1.clone()));
        let v60_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_17();
        let v60_x_3 = boxed(2);
        let v62_x_1 = ctor(1, [v60_x_3.clone(), v60_x_2.clone(), v60_x_1.clone()], 0).finish();
        let v47_x_1 = boxed(0);
        let v46_x_1 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_23();
        let v47_x_2 = f_l_lean_name_mkstr1(v46_x_1.clone());
        let v45_x_1 = nat(5);
        let v45_x_2 = nat(0);
        let v45_x_3 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_23();
        let v47_x_3 = ctor(0, [v45_x_3.clone(), v45_x_2.clone(), v45_x_1.clone()], 0).finish();
        let v47_x_4 = boxed(2);
        let v48_x_1 = ctor(3, [v47_x_4.clone(), v47_x_3.clone(), v47_x_2.clone(), v47_x_1.clone()], 0).finish();
        let v48_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_22();
        let v49_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v48_x_2.clone()).push(v48_x_1.clone()));
        let v49_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_19();
        let v49_x_3 = boxed(2);
        let v50_x_1 = ctor(1, [v49_x_3.clone(), v49_x_2.clone(), v49_x_1.clone()], 0).finish();
        let v50_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_5();
        let v52_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v50_x_2.clone()).push(v50_x_1.clone()));
        let v52_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_17();
        let v52_x_3 = boxed(2);
        let v53_x_1 = ctor(1, [v52_x_3.clone(), v52_x_2.clone(), v52_x_1.clone()], 0).finish();
        let v53_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_5();
        let v62_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v53_x_2.clone()).push(v53_x_1.clone()));
        let v63_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v62_x_2.clone()).push(v62_x_1.clone()));
        let v63_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_9();
        let v63_x_3 = boxed(2);
        let v64_x_1 = ctor(1, [v63_x_3.clone(), v63_x_2.clone(), v63_x_1.clone()], 0).finish();
        let v64_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_5();
        let v65_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v64_x_2.clone()).push(v64_x_1.clone()));
        let v40_x_1 = s("optConfig");
        let v40_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_2();
        let v40_x_3 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_1();
        let v40_x_4 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_0();
        let v65_x_2 = f_l_lean_name_mkstr4(v40_x_4.clone(), v40_x_3.clone(), v40_x_2.clone(), v40_x_1.clone());
        let v65_x_3 = boxed(2);
        let v66_x_1 = ctor(1, [v65_x_3.clone(), v65_x_2.clone(), v65_x_1.clone()], 0).finish();
        let v37_x_1 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_10();
        let v38_x_1 = f_l_lean_mkatom(v37_x_1.clone());
        let v38_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_5();
        let v66_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v38_x_2.clone()).push(v38_x_1.clone()));
        let v67_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v66_x_2.clone()).push(v66_x_1.clone()));
        let v68_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v67_x_2.clone()).push(v67_x_1.clone()));
        let v69_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v68_x_2.clone()).push(v68_x_1.clone()));
        let v70_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v69_x_2.clone()).push(v69_x_1.clone()));
        let v71_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v70_x_2.clone()).push(v70_x_1.clone()));
        let v36_x_1 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_10();
        let v36_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_2();
        let v36_x_3 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_1();
        let v36_x_4 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_0();
        let v71_x_2 = f_l_lean_name_mkstr4(v36_x_4.clone(), v36_x_3.clone(), v36_x_2.clone(), v36_x_1.clone());
        let v71_x_3 = boxed(2);
        let v72_x_1 = ctor(1, [v71_x_3.clone(), v71_x_2.clone(), v71_x_1.clone()], 0).finish();
        let v72_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_5();
        let v73_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v72_x_2.clone()).push(v72_x_1.clone()));
        let v73_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_9();
        let v73_x_3 = boxed(2);
        let v74_x_1 = ctor(1, [v73_x_3.clone(), v73_x_2.clone(), v73_x_1.clone()], 0).finish();
        let v74_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_5();
        let v75_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v74_x_2.clone()).push(v74_x_1.clone()));
        let v79_x_1 = s("tacticSeq1Indented");
        let v79_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_2();
        let v79_x_3 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_1();
        let v79_x_4 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_0();
        let v75_x_2 = f_l_lean_name_mkstr4(v79_x_4.clone(), v79_x_3.clone(), v79_x_2.clone(), v79_x_1.clone());
        let v75_x_3 = boxed(2);
        let v76_x_1 = ctor(1, [v75_x_3.clone(), v75_x_2.clone(), v75_x_1.clone()], 0).finish();
        let v76_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_5();
        let v77_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v76_x_2.clone()).push(v76_x_1.clone()));
        let v61_x_1 = s("tacticSeq");
        let v61_x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_2();
        let v61_x_3 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_1();
        let v61_x_4 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_0();
        let v77_x_2 = f_l_lean_name_mkstr4(v61_x_4.clone(), v61_x_3.clone(), v61_x_2.clone(), v61_x_1.clone());
        let v77_x_3 = boxed(2);
        ctor(1, [v77_x_3.clone(), v77_x_2.clone(), v77_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_0 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_1 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_10 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_10" = { s("simp") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_17 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_17" = {
        let x_1 = s("configItem");
        let x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_2();
        let x_3 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_1();
        let x_4 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_19 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_19" = {
        let x_1 = s("posConfigItem");
        let x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_2();
        let x_3 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_1();
        let x_4 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_2 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_22 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_22" = {
        let v44_x_1 = s("+");
        let x_1 = f_l_lean_mkatom(v44_x_1.clone());
        let x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_5();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_23 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_23" = { s("arith") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_32 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_32" = { s("decide") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_45 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_45" = {
        let x_1 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_5();
        let x_2 = c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_9();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_5 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_5" = {
        let _x_1 = nat(0);
        obj(lean_obj::LArray::<lean_obj::Obj>::new())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_compiler_lcnf_pass_phaseinv_autoparam_closed_9 "Lean.Compiler.LCNF.Pass.phaseInv._autoParam._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "pass_manager/derived.rs"]
pub mod derived;
