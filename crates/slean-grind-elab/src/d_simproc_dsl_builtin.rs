//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/DSimprocDSLBuiltin.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the builtin `Sym.dsimp` dsimproc
//! elaborators.
//!
//! Each returns the closure Lean's compiled code builds: the `Sym.DSimp` function over its
//! (default) arguments, or the module's own combinator lambdas for `>>` and `<|>`. Safe code over
//! lean-types handles; entries from export!.

use crate::runtime::{Res, stx_is_of_kind};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::monad::GrindTacticM;
use slean_tactic::syntax::{arg, args};

lean_obj::import! {
    pap fn eval_ground_pap(config: Obj) -> Closure = "l_Lean_Meta_Sym_DSimp_evalGround___boxed" / 12;
    pap fn zeta_delta_all_pap() -> Closure = "l_Lean_Meta_Sym_DSimp_zetaDeltaAll___boxed" / 11;
    pap fn zeta_pap() -> Closure = "l_Lean_Meta_Sym_DSimp_zeta___boxed" / 11;
    pap fn beta_pap() -> Closure = "l_Lean_Meta_Sym_DSimp_beta___boxed" / 11;
    pap fn dsimp_match_pap() -> Closure = "l_Lean_Meta_Sym_DSimp_dsimpMatch___boxed" / 11;
    pap fn dsimp_proj_pap() -> Closure = "l_Lean_Meta_Sym_DSimp_dsimpProj___boxed" / 11;
    pap fn none_lam_0_pap() -> Closure = "l___private_Lean_Elab_Tactic_Grind_DSimprocDSLBuiltin_0__Lean_Elab_Tactic_Grind_elabNone___redArg___lam__0___boxed" / 11;
    pap fn decls_to_d_simproc_pap(decls: Obj) -> Closure = "l_Lean_Meta_Sym_DSimp_Decls_toDSimproc___boxed" / 12;
    pap fn and_then_lam_0_pap(left: Obj, right: Obj) -> Closure = "l___private_Lean_Elab_Tactic_Grind_DSimprocDSLBuiltin_0__Lean_Elab_Tactic_Grind_elabDSimprocAndThen___lam__0___boxed" / 13;
    pap fn or_else_lam_0_pap(left: Obj, right: Obj) -> Closure = "l___private_Lean_Elab_Tactic_Grind_DSimprocDSLBuiltin_0__Lean_Elab_Tactic_Grind_elabDSimprocOrElse___lam__0___boxed" / 13;
}

slean_sym::name! {
    K_REWRITE_INLINE = "Lean.Parser.Sym.DSimp.rewriteInline",
    K_AND_THEN = "Lean.Parser.Sym.DSimp.andThen",
    K_OR_ELSE = "Lean.Parser.Sym.DSimp.orElse",
    K_PAREN = "Lean.Parser.Sym.DSimp.dsimprocParen",
}

fn unsupported<T>() -> Res<T> {
    slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax()
}

/// `elabGround`: `evalGround` at its default configuration (`maxExponent := 255`, the
/// structure's only field).
pub fn elab_ground(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(eval_ground_pap(Obj::boxed(255)).into_obj())
}

/// `elabZetaDeltaAll`.
pub fn elab_zeta_delta_all(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(zeta_delta_all_pap().into_obj())
}

/// `elabZeta`.
pub fn elab_zeta(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(zeta_pap().into_obj())
}

/// `elabBeta`.
pub fn elab_beta(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(beta_pap().into_obj())
}

/// `elabReduceMatch`.
pub fn elab_reduce_match(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(dsimp_match_pap().into_obj())
}

/// `elabProj`.
pub fn elab_proj(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(dsimp_proj_pap().into_obj())
}

/// `elabRewriteInline`: `rewrite [names,*]`, the declarations' equations as a dsimproc.
pub fn elab_rewrite_inline(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    if !stx_is_of_kind(stx, K_REWRITE_INLINE.get()) {
        return unsupported();
    }
    let names: Vec<Syntax> = args(&arg(stx, 2)).iter().step_by(2).cloned().collect();
    if !names.iter().all(slean_tactic::syntax::is_ident) {
        return unsupported();
    }
    let mut decl_names = Vec::with_capacity(names.len());
    for name in names {
        decl_names.push(
            lean_calls::lean::reserved_name_action::realize_global_const_no_overload(
                crate::runtime::core(t),
                name,
            )?,
        );
    }
    let decls = lean_calls::lean::meta::sym::d_simp::rewrite::of_names(
        crate::runtime::meta(t),
        &LArray::from_vec(decl_names),
    )?;
    Ok(decls_to_d_simproc_pap(decls.into_obj()).into_obj())
}

/// `elabNone`: `fun _ => return .rfl`.
pub fn elab_none(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(none_lam_0_pap().into_obj())
}

/// `elabDSimprocAndThen`: `left >> right`.
pub fn elab_d_simproc_and_then(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    if !stx_is_of_kind(stx, K_AND_THEN.get()) {
        return unsupported();
    }
    let left = crate::simproc_dsl::elab_sym_d_simproc(t, arg(stx, 0))?;
    let right = crate::simproc_dsl::elab_sym_d_simproc(t, arg(stx, 2))?;
    Ok(and_then_lam_0_pap(left, right).into_obj())
}

/// `elabDSimprocOrElse`: `left <|> right`.
pub fn elab_d_simproc_or_else(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    if !stx_is_of_kind(stx, K_OR_ELSE.get()) {
        return unsupported();
    }
    let left = crate::simproc_dsl::elab_sym_d_simproc(t, arg(stx, 0))?;
    let right = crate::simproc_dsl::elab_sym_d_simproc(t, arg(stx, 2))?;
    Ok(or_else_lam_0_pap(left, right).into_obj())
}

/// `elabDSimprocParen`: `(proc)`.
pub fn elab_d_simproc_paren(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    if !stx_is_of_kind(stx, K_PAREN.get()) {
        return unsupported();
    }
    crate::simproc_dsl::elab_sym_d_simproc(t, arg(stx, 1))
}
