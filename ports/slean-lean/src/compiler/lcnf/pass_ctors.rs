//! The pass constructors of `Lean.Compiler.LCNF.CSE` (`src/Lean/Compiler/LCNF/CSE.lean`: `cse`),
//! `Lean.Compiler.LCNF.Simp` (`src/Lean/Compiler/LCNF/Simp.lean`: `simp`) and
//! `Lean.Compiler.LCNF.ElimDead` (`src/Lean/Compiler/LCNF/ElimDead.lean`: `elimDeadVars`), which
//! the builtin pass manager (`Passes`) builds: each a `Pass.mkPerDeclaration` over the
//! declaration-level port (`Decl.cse`, `Decl.simp`, `Decl.elimDeadVars`), `cse` and `simp` for a
//! pure phase only (`Phase.withPurityCheck .pure`), with the closures the compiled code builds.

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::Purity;
use lean_types::lean::compiler::lcnf::compiler_m::Phase;
use lean_types::lean::compiler::lcnf::pass_manager::Pass;
use lean_types::lean::exception::Exception;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;

mod paps {
    lean_obj::import! {
        /// `cse`'s `fun h => .mkPerDeclaration …` ([`super::cse_lam_0`]).
        pub pap fn cse_lam(should_elim_fun_decls: lean_obj::Obj, phase: lean_obj::Obj, occurrence: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Compiler_LCNF_cse___lam__0___boxed" / 4;
        /// `Decl.cse shouldElimFunDecls`, a closure over its exported entry.
        pub pap fn decl_cse(should_elim_fun_decls: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Compiler_LCNF_Decl_cse___boxed" / 7;
        /// `Decl.elimDeadVars` at a purity.
        pub pap fn decl_elim_dead_vars(pu: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Compiler_LCNF_Decl_elimDeadVars___boxed" / 7;
        /// `simp`'s `(Decl.simp · config)` ([`super::simp_lam_0`]).
        pub pap fn simp_run(config: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Compiler_LCNF_simp___lam__0___boxed" / 7;
        /// `simp`'s `fun h => .mkPerDeclaration …` ([`super::simp_lam_1`]).
        pub pap fn simp_lam(phase: lean_obj::Obj, run: lean_obj::Obj, occurrence: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Compiler_LCNF_simp___lam__1___boxed" / 4;
    }
}

/// `phase.withPurityCheck .pure k`: `k`'s pass when `phase` is pure (Lean's `default` pass
/// otherwise, with its panic).
fn pure_pass(phase: Phase, k: lean_obj::closure::Closure) -> Pass {
    ::lean_obj::retype(
        crate::compiler::lcnf::pass_manager::pass_entries::with_purity_check(
            ::lean_obj::retype_ref(
                crate::lean_globals::lean::compiler::lcnf::pass_manager::INST_INHABITED_PASS.get(),
            ),
            lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase as u8),
            Purity::Pure,
            k.into_obj(),
        ),
    )
}

/// `cse phase shouldElimFunDecls occurrence`: [`crate::compiler::lcnf::cse::decl_cse`] on each declaration.
#[lean_obj::lean_export("Lean.Compiler.LCNF.cse", boxed, repr(x0 = u8))]
pub fn cse_pass(phase: Phase, should_elim_fun_decls: bool, occurrence: Nat) -> Pass {
    let k = paps::cse_lam(
        Obj::boxed(should_elim_fun_decls as usize),
        Obj::boxed(phase as usize),
        occurrence.into_obj(),
    );
    pure_pass(phase, k)
}

/// `cse._lam_0 shouldElimFunDecls phase occurrence _`:
/// `.mkPerDeclaration `cse phase (Decl.cse shouldElimFunDecls) occurrence`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.cse._lam_0", erased = [3], boxed)]
pub fn cse_lam_0(should_elim_fun_decls: u8, phase: u8, occurrence: Obj) -> Obj {
    let name = crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("cse")));
    crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
        name,
        lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase),
        paps::decl_cse(Obj::boxed(should_elim_fun_decls as usize)).into_obj(),
        Nat::from_obj(occurrence),
    )
    .into_obj()
}

/// `simp config occurrence phase`: [`crate::compiler::lcnf::simp::decl_simp`] on each declaration.
#[lean_obj::lean_export("Lean.Compiler.LCNF.simp", boxed, repr(x2 = u8))]
pub fn simp_pass(
    config: lean_types::lean::compiler::lcnf::simp::config::Config,
    occurrence: Nat,
    phase: Phase,
) -> Pass {
    let run = paps::simp_run(config.into_obj());
    let k = paps::simp_lam(
        Obj::boxed(phase as usize),
        run.into_obj(),
        occurrence.into_obj(),
    );
    pure_pass(phase, k)
}

/// `simp._lam_1 phase run occurrence _`: `.mkPerDeclaration `simp phase run occurrence`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.simp._lam_1", erased = [3], boxed)]
pub fn simp_lam_1(phase: u8, run: Obj, occurrence: Obj) -> Obj {
    let name = crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("simp")));
    crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
        name,
        lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase),
        run,
        Nat::from_obj(occurrence),
    )
    .into_obj()
}

/// `simp._lam_0 config decl`: `Decl.simp decl config`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.simp._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn simp_lam_0(m: &mut CompilerM<'_>, config: Obj, decl: Obj) -> Result<Obj, Exception> {
    crate::compiler::lcnf::simp::decl_simp(m, Value::from_obj(decl), Value::from_obj(config))
        .map(Value::into_obj)
}

/// `elimDeadVars phase occurrence`: [`crate::compiler::lcnf::elim_dead::decl_elim_dead_vars`] at the
/// phase's purity on each declaration.
#[lean_obj::lean_export("Lean.Compiler.LCNF.elimDeadVars", boxed, repr(x0 = u8))]
pub fn elim_dead_vars_pass(phase: Phase, occurrence: Nat) -> Pass {
    // `Phase.toPurity`
    let pu = if phase == Phase::Impure {
        Purity::Impure
    } else {
        Purity::Pure
    };
    let name = crate::compiler::closed!(
        Name,
        Name::str(Name::anonymous(), LString::new("elimDeadVars"))
    );
    crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
        name,
        phase,
        paps::decl_elim_dead_vars(Obj::boxed(pu as usize)).into_obj(),
        occurrence,
    )
}
