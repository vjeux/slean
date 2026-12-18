//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the builtin `Sym.simp` simproc and discharger
//! elaborators.
//!
//! Each returns a closure: the `Sym.Simp` function over its (default) arguments, or `>>`, `<|>`
//! and `fun _ => return .rfl` as Rust closures (`Simproc.andThen`/`orElse` from slean-sym).
//! Safe code over lean-types handles; entries from export!.

use crate::m;
use crate::tactic::syntax::{arg, args, get_id};
use crate::tactic_meta::grind_elab::runtime::{Res, stx_is_none, stx_is_of_kind};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;

lean_obj::import! {
    pub pap fn eval_ground_pap(config: Obj) -> Closure = "l_Lean_Meta_Sym_Simp_evalGround___boxed" / 12;
    pap fn simp_telescope_pap() -> Closure = "l_Lean_Meta_Sym_Simp_simpTelescope___boxed" / 11;
    pub pap fn simp_control_pap() -> Closure = "l_Lean_Meta_Sym_Simp_simpControl___boxed" / 11;
    pub pap fn simp_pap() -> Closure = "l_Lean_Meta_Sym_Simp_simp___boxed" / 11;
    pub pap fn simp_arrow_telescope_pap(simp_body: Obj) -> Closure = "l_Lean_Meta_Sym_Simp_simpArrowTelescope___boxed" / 12;
    pap fn discharge_none_pap() -> Closure = "l_Lean_Meta_Sym_Simp_dischargeNone___boxed" / 11;
    pap fn discharge_simp_self_pap() -> Closure = "l_Lean_Meta_Sym_Simp_dischargeSimpSelf___boxed" / 11;
    pub pap fn theorems_rewrite_pap(thms: Obj, d: Obj) -> Closure = "l_Lean_Meta_Sym_Simp_Theorems_rewrite___boxed" / 13;
    /// `simpArith d lhsOnly distrib maxChar?`: the simproc, its term, SimpM's slots and the world
    /// still to come.
    pap fn simp_arith_pap(d: Obj, lhs_only: Obj, distrib: Obj, max_char: Obj) -> Closure = "l_Lean_Meta_Sym_Simp_simpArith___boxed" / 15;
}

/// `fun _ => return .rfl`: the simproc that leaves every term alone.
pub(crate) fn simproc_rfl() -> Obj {
    use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultApi};
    Closure::from_monadic_fn_with::<lean_types::monad::SimpFamily>(vec![], 1, |_, _, _| {
        Ok(SResult::rfl(false, false).into_obj())
    })
    .into_obj()
}

/// `f >> g` (`Simproc.andThen f g`, Lean/Meta/Sym/Simp/Simproc.lean) as a closure.
pub(crate) fn simproc_and_then(f: Obj, g: Obj) -> Obj {
    Closure::from_monadic_fn_with::<lean_types::monad::SimpFamily>(
        vec![f, g],
        1,
        |d, caps, mut args| {
            let e = lean_types::lean::expr::Expr::from_obj(args.pop().expect("one argument"));
            crate::sym::simp::simproc::and_then(d, &caps[0], &caps[1], e)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    )
    .into_obj()
}

/// `f <|> g` (`Simproc.orElse f g`, Lean/Meta/Sym/Simp/Simproc.lean) as a closure.
pub(crate) fn simproc_or_else(f: Obj, g: Obj) -> Obj {
    Closure::from_monadic_fn_with::<lean_types::monad::SimpFamily>(
        vec![f, g],
        1,
        |d, caps, mut args| {
            let e = lean_types::lean::expr::Expr::from_obj(args.pop().expect("one argument"));
            crate::sym::simp::simproc::or_else(d, &caps[0], &caps[1], e)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    )
    .into_obj()
}

crate::name! {
    K_ARITH = "Lean.Parser.Sym.Simp.arith",
    K_REWRITE_SET = "Lean.Parser.Sym.Simp.rewriteSet",
    K_REWRITE_INLINE = "Lean.Parser.Sym.Simp.rewriteInline",
    K_AND_THEN = "Lean.Parser.Sym.Simp.andThen",
    K_OR_ELSE = "Lean.Parser.Sym.Simp.orElse",
    K_SIMPROC_PAREN = "Lean.Parser.Sym.Simp.simprocParen",
    K_DISCH_PAREN = "Lean.Parser.Sym.Simp.dischParen",
}

fn unsupported<T>() -> Res<T> {
    crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax()
}

/// `$[with $d?]?`: the discharger syntax of a `with` clause.
fn with_clause(opt: &Syntax) -> Option<Syntax> {
    if stx_is_none(opt) {
        None
    } else {
        Some(arg(opt, 1))
    }
}

/// `elabSimprocGround`: `evalGround` at its default configuration.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.ground",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocGround",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:22"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocGround",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn elab_simproc_ground(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    use lean_types::lean::meta::sym::simp::eval_ground::{EvalStepConfig, EvalStepConfigApi};
    // `evalGround`'s default `{}` configuration.
    let config = EvalStepConfig::mk(lean_obj::Nat::small(255), lean_obj::Nat::small(65536), true);
    Ok(eval_ground_pap(config.into_obj()).into_obj())
}

/// `elabSimprocTelescope`.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.telescope",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocTelescope",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:26"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocTelescope",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn elab_simproc_telescope(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(simp_telescope_pap().into_obj())
}

/// `elabSimprocControl`.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.control",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocControl",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:30"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocControl",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn elab_simproc_control(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(simp_control_pap().into_obj())
}

/// `elabSimprocArrowTelescope`: `simpArrowTelescope` over `simp`.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.arrowTelescope",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocArrowTelescope",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:34"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocArrowTelescope",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn elab_simproc_arrow_telescope(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(simp_arrow_telescope_pap(simp_pap().into_obj()).into_obj())
}

/// `elabSimprocSelf`.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.self",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocSelf",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:38"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocSelf",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn elab_simproc_self(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(simp_pap().into_obj())
}

/// `elabSimprocNone`: `fun _ => return .rfl`.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.none",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocNone",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:42"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocNone",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn elab_simproc_none(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(simproc_rfl())
}

/// `elabOptDischarger discharger?`: `dischargeNone` without one.
pub fn elab_opt_discharger(t: &mut GrindTacticM<'_>, discharger: Option<Syntax>) -> Res<Obj> {
    match discharger {
        None => Ok(discharge_none_pap().into_obj()),
        Some(d) => crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_discharger(t, d),
    }
}

/// `elabSimprocArith`: `arith (with d)?`, `simpArith` over the discharger.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.arith",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocArith",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:50"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocArith",
    boxed
)]
pub fn elab_simproc_arith(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    if !stx_is_of_kind(stx, K_ARITH.get()) {
        return unsupported();
    }
    let d = elab_opt_discharger(t, with_clause(&arg(stx, 1)))?;
    // `simpArith d` with its defaults: `lhsOnly := false`, `distrib := true`, `maxChar? := none`.
    Ok(simp_arith_pap(d, Obj::boxed(0), Obj::boxed(1), Obj::boxed(0)).into_obj())
}

/// `elabSimprocRewriteSet`: `rewrite set (with d)?`, the set's theorems as rewrite rules.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.rewriteSet",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocRewriteSet",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:55"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocRewriteSet",
    boxed
)]
pub fn elab_simproc_rewrite_set(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    let set_name = arg(stx, 1);
    if !stx_is_of_kind(stx, K_REWRITE_SET.get()) || !crate::tactic::syntax::is_ident(&set_name) {
        return unsupported();
    }
    let name = get_id(&set_name);
    let ext = crate::sym::simp::theorems::entry_get_sym_simp_extension_q(
        crate::tactic_meta::grind_elab::runtime::core(t),
        &name,
    )?;
    let Some(ext) = ext.get().cloned() else {
        return crate::tactic_meta::grind_elab::runtime::throw_error_at(
            t,
            &set_name,
            m!(
                "unknown Sym.simp theorem set `",
                crate::core::rt::message::of_syntax(&set_name),
                "`"
            ),
        );
    };
    let thms = crate::sym::simp::theorems::sym_simp_extension_get_theorems(
        crate::tactic_meta::grind_elab::runtime::core(t),
        &ext,
    )?;
    let d = elab_opt_discharger(t, with_clause(&arg(stx, 2)))?;
    Ok(theorems_rewrite_pap(thms.into_obj(), d).into_obj())
}

/// `elabSimprocRewriteInline`: `rewrite [names,*] (with d)?`, the declarations' theorems as
/// rewrite rules.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.rewriteInline",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocRewriteInline",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:63"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocRewriteInline",
    boxed
)]
pub fn elab_simproc_rewrite_inline(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    if !stx_is_of_kind(stx, K_REWRITE_INLINE.get()) {
        return unsupported();
    }
    let names: Vec<Syntax> = args(&arg(stx, 2)).iter().step_by(2).cloned().collect();
    if !names.iter().all(crate::tactic::syntax::is_ident) {
        return unsupported();
    }
    let mut thms = lean_types::lean::meta::sym::simp::theorems::Theorems::from_obj(
        crate::lean_globals::lean::meta::sym::simp::theorems::INST_INHABITED_THEOREMS
            .get()
            .clone()
            .into_obj(),
    );
    for name in names {
        let decl_name = crate::meta::reserved_name_action::realize_global_const_no_overload(
            crate::tactic_meta::grind_elab::runtime::core(t),
            name.clone(),
        )?;
        crate::tactic_meta::grind_elab::param::check_deprecated_at(
            crate::tactic_meta::grind_elab::runtime::meta(t),
            &name,
            &decl_name,
        )?;
        let new = crate::sym::simp::theorems::entry_mk_theorems_from_decl(
            crate::tactic_meta::grind_elab::runtime::meta(t),
            decl_name,
        )?;
        for thm in new.iter() {
            thms = crate::sym::simp::theorems::theorems_insert(thms, thm.clone());
        }
    }
    let d = elab_opt_discharger(t, with_clause(&arg(stx, 4)))?;
    Ok(theorems_rewrite_pap(thms.into_obj(), d).into_obj())
}

/// `elabSimprocAndThen`: `left >> right`.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.andThen",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocAndThen",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:73"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocAndThen",
    boxed
)]
pub fn elab_simproc_and_then(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    if !stx_is_of_kind(stx, K_AND_THEN.get()) {
        return unsupported();
    }
    let left = crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_simproc(t, arg(stx, 0))?;
    let right = crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_simproc(t, arg(stx, 2))?;
    Ok(simproc_and_then(left, right))
}

/// `elabSimprocOrElse`: `left <|> right`.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.orElse",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocOrElse",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:80"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocOrElse",
    boxed
)]
pub fn elab_simproc_or_else(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    if !stx_is_of_kind(stx, K_OR_ELSE.get()) {
        return unsupported();
    }
    let left = crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_simproc(t, arg(stx, 0))?;
    let right = crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_simproc(t, arg(stx, 2))?;
    Ok(simproc_or_else(left, right))
}

/// `elabSimprocParen`: `(proc)`.
#[lean_obj::builtin_sym_simproc(
    "Lean.Parser.Sym.Simp.simprocParen",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocParen",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:87"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabSimprocParen",
    boxed
)]
pub fn elab_simproc_paren(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    if !stx_is_of_kind(stx, K_SIMPROC_PAREN.get()) {
        return unsupported();
    }
    crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_simproc(t, arg(stx, 1))
}

/// `elabDischSelf`.
#[lean_obj::builtin_sym_discharger(
    "Lean.Parser.Sym.Simp.dischSelf",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabDischSelf",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:94"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabDischSelf",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn elab_disch_self(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(discharge_simp_self_pap().into_obj())
}

/// `elabDischNone`.
#[lean_obj::builtin_sym_discharger(
    "Lean.Parser.Sym.Simp.dischNone",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabDischNone",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:98"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabDischNone",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn elab_disch_none(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    Ok(discharge_none_pap().into_obj())
}

/// `elabDischParen`: `(d)`.
#[lean_obj::builtin_sym_discharger(
    "Lean.Parser.Sym.Simp.dischParen",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabDischParen",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:102"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabDischParen",
    boxed
)]
pub fn elab_disch_paren(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    if !stx_is_of_kind(stx, K_DISCH_PAREN.get()) {
        return unsupported();
    }
    crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_discharger(t, arg(stx, 1))
}

/// `elabDischGrind`: grind's discharger for the main goal (`dischargeNone` without goals).
#[lean_obj::builtin_sym_discharger(
    "Lean.Parser.Sym.Simp.dischGrind",
    decl = "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabDischGrind",
    lean_src = "Lean/Elab/Tactic/Grind/SimprocDSLBuiltin.lean:107"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabDischGrind", boxed, red_arg(x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn elab_disch_grind(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<Obj> {
    if crate::tactic_meta::grind_elab::basic::get_goals(t)?.is_nil() {
        return Ok(discharge_none_pap().into_obj());
    }
    let goal = crate::tactic_meta::grind_elab::basic::get_main_goal(t)?;
    crate::tactic_meta::grind_elab::basic::lift_grind_m(t, move |g| {
        crate::sym::grind::entry_goal_mk_sym_simp_discharger(g, goal)
    })
}

/// The export of `elabOptDischarger`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.SimprocDSLBuiltin.0.Lean.Elab.Tactic.Grind.elabOptDischarger",
    boxed
)]
pub fn entry_elab_opt_discharger(
    t: &mut GrindTacticM<'_>,
    discharger: lean_types::Option<lean_types::init::prelude::TSyntax>,
) -> Res<Obj> {
    elab_opt_discharger(
        t,
        discharger
            .get()
            .map(|s| Syntax::from_obj(s.clone().into_obj())),
    )
}
