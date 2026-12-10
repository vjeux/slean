//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinDo/Let.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): `let`, `have`, reassignment and `let … ←` elements.
//! `pushTypeIntoReassignment`, `wrapErasedDecl`, `elabDoErased`, `expandDoErasedArrow`,
//! `elabDoLetRec`, `elabDoReassign`, `elabDoLetElse` and `elabDoReassignArrow` build syntax by
//! quotation and stay compiled. `elabDoLetOrReassign` (for `letEqnsDecl` and pattern
//! declarations) and `elabDoLetArrow` (for pattern binds other than `_`) hand the inputs that
//! reach their quotation branches to the compiled originals before any effect.

use crate::builtin_do::basic::elab_do_id_decl;
use crate::dm::{self, DoElabM, R, name_of, text};
use crate::do_::basic::{
    abstract_m, add_local_var_info, arg, check_mut_vars_for_shadowing, declare_mut_var_q,
    declare_mut_vars_q, do_elem_cont_continue_with_unit, do_elem_cont_ensure_unit_at,
    find_mut_var_q, get_id, mk_fresh_user_name, mk_lambda_fvars, mk_let_fvars, mk_monad_app,
    register_mut_var_alias, throw_error, throw_error_at, throw_unless_mut_vars_declared,
    throw_unsupported_syntax, with_erased_proj_r,
};
use crate::do_::pattern_var::{get_let_decl_vars, is_kind};
use lean_calls::lean::elab::builtin_do::r#let as orig;
use lean_obj::{LArray, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::binders::{LetConfig, LetConfigApi, LetIdDeclViewApi};
use lean_types::lean::elab::builtin_do::r#let::{LetOrReassign, LetOrReassignView};
use lean_types::lean::elab::r#do::basic::{ContextApi, DoElemCont, DoElemContApi, MutVarApi};
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi, Prod};

static K_LET_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letDecl"]));
static K_LET_ID_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDecl"]));
static K_LET_CONFIG: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letConfig"]));
static K_DO_LET: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLet"]));
static K_DO_HAVE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doHave"]));
static K_DO_LET_ARROW: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLetArrow"]));
static K_DO_ID_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIdDecl"]));
static K_DO_PAT_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doPatDecl"]));
static K_IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));
static K_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static ELAB_LET_DECL: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "let", "decl"]));

fn t(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn raw<T: Value>(s: &T) -> Syntax {
    Syntax::cast_ref(s.as_obj()).clone()
}

fn matches_null(s: &Syntax, n: usize) -> bool {
    lean_calls::init::prelude::matches_null(s.clone(), &Nat::small(n))
}

/// `$[x]?` / `$[: $x]?`-style optional: `Ok(None)` for an empty node, `Ok(Some(stx[i]))` for a
/// node of `n` arguments, `Err(())` otherwise.
fn optional(s: &Syntax, n: usize, i: u64) -> Result<Option<Syntax>, ()> {
    if lean_calls::init::meta::defs::is_none(s) {
        Ok(None)
    } else if matches_null(s, n) {
        Ok(Some(arg(s, i)))
    } else {
        Err(())
    }
}

/// `LetOrReassign.getLetMutTk? letOrReassign`.
pub fn let_or_reassign_get_let_mut_tk_q(let_or_reassign: &LetOrReassign) -> LOption<Syntax> {
    match let_or_reassign.view() {
        LetOrReassignView::Let { mut_tk_q, .. } => mut_tk_q.clone(),
        _ => LOption::none(),
    }
}

/// `LetOrReassign.isErasedDecl letOrReassign`.
pub fn let_or_reassign_is_erased_decl(let_or_reassign: &LetOrReassign) -> bool {
    match let_or_reassign.view() {
        LetOrReassignView::Let { erased, .. } => erased,
        _ => false,
    }
}

/// `isErased letOrReassign vars`: the declaration binds an erased variable.
pub fn is_erased(
    m: &mut DoElabM<'_>,
    let_or_reassign: &LetOrReassign,
    vars: &LArray<TSyntax>,
) -> R<bool> {
    match let_or_reassign.view() {
        LetOrReassignView::Let { erased, .. } => Ok(erased),
        LetOrReassignView::Reassign => {
            let Some(v) = vars.iter().next() else {
                return Ok(false);
            };
            match find_mut_var_q(m, &get_id(v))?.get() {
                Some(mv) => Ok(mv.erased()),
                None => Ok(false),
            }
        }
        _ => Ok(false),
    }
}

/// `LetOrReassign.checkMutVars letOrReassign vars`.
pub fn let_or_reassign_check_mut_vars(
    m: &mut DoElabM<'_>,
    let_or_reassign: &LetOrReassign,
    vars: &LArray<TSyntax>,
) -> R<()> {
    match let_or_reassign.view() {
        LetOrReassignView::Reassign => {
            throw_unless_mut_vars_declared(m, vars)?;
            // Reassigning an erased variable wraps its value, which only the single-variable form
            // can do.
            if vars.len() != 1 {
                for v in vars.iter() {
                    let erased = match find_mut_var_q(m, &get_id(v))?.get() {
                        Some(mv) => mv.erased(),
                        None => false,
                    };
                    if erased {
                        let msg = dm::msg(vec![
                            text("an erased variable takes a plain reassignment, as in `"),
                            lean_calls::lean::message::of_name(get_id(v)),
                            text(" := e`"),
                        ]);
                        return throw_error_at(m, v, msg);
                    }
                }
            }
            Ok(())
        }
        _ => check_mut_vars_for_shadowing(m, vars),
    }
}

/// `LetOrReassign.registerReassignAliasInfo letOrReassign vars`.
pub fn let_or_reassign_register_reassign_alias_info(
    m: &mut DoElabM<'_>,
    let_or_reassign: &LetOrReassign,
    vars: &LArray<TSyntax>,
) -> R<()> {
    if matches!(let_or_reassign.view(), LetOrReassignView::Reassign) {
        for var in vars.iter() {
            register_mut_var_alias(m, get_id(var))?;
        }
    }
    Ok(())
}

/// `elabWithReassignments letOrReassign vars k`: `k` with `vars` declared (`let mut`) or
/// reassigned, erased variables projected.
pub fn elab_with_reassignments(
    m: &mut DoElabM<'_>,
    let_or_reassign: LetOrReassign,
    vars: LArray<TSyntax>,
    k: Obj,
) -> R<Expr> {
    elab_with_reassignments_r(
        m,
        let_or_reassign,
        vars,
        std::rc::Rc::new(move |m: &mut DoElabM<'_>| Ok(Expr::from_obj(dm::run(m, &k, vec![])?))),
    )
}

pub(crate) fn elab_with_reassignments_r(
    m: &mut DoElabM<'_>,
    let_or_reassign: LetOrReassign,
    vars: LArray<TSyntax>,
    k: crate::do_::basic::ExprK,
) -> R<Expr> {
    let mut_tk_q = let_or_reassign_get_let_mut_tk_q(&let_or_reassign);
    let erased_decl = let_or_reassign_is_erased_decl(&let_or_reassign);
    let (l2, v2) = (let_or_reassign.clone(), vars.clone());
    let body = dm::do_fn(0, move |m, _| {
        let_or_reassign_register_reassign_alias_info(m, &l2, &v2)?;
        if is_erased(m, &l2, &v2)? {
            // `vars.foldr (init := k) withErasedProj`
            let vs: Vec<TSyntax> = v2.iter().cloned().collect();
            Ok(erased_projs(m, &vs, &k)?.into_obj())
        } else {
            Ok(k(m)?.into_obj())
        }
    });
    Ok(Expr::from_obj(declare_mut_vars_q(
        m,
        &mut_tk_q,
        vars,
        erased_decl,
        body.into_obj(),
    )?))
}

fn erased_projs(m: &mut DoElabM<'_>, vs: &[TSyntax], k: &crate::do_::basic::ExprK) -> R<Expr> {
    match vs.split_first() {
        None => k(m),
        Some((v, rest)) => with_erased_proj_r(m, v.clone(), true, |m| erased_projs(m, rest, k)),
    }
}

/// `checkLetConfigInDo config` (private).
pub fn check_let_config_in_do(m: &mut DoElabM<'_>, config: &LetConfig) -> R<()> {
    if config.postpone_value() {
        return throw_error(m, text("`+postponeValue` is not supported in `do` blocks"));
    }
    if config.generalize() {
        return throw_error(m, text("`+generalize` is not supported in `do` blocks"));
    }
    Ok(())
}

/// `elabDoLetOrReassign config letOrReassign decl tk dec`: `let`, `have` and reassignment of a
/// `letDecl`.
pub fn elab_do_let_or_reassign(
    m: &mut DoElabM<'_>,
    config: LetConfig,
    let_or_reassign: LetOrReassign,
    decl: TSyntax,
    tk: Syntax,
    dec: DoElemCont,
) -> R<Expr> {
    // `letEqnsDecl` and pattern declarations reach quotation branches.
    let d = raw(&decl);
    if !(is_kind(&d, &K_LET_DECL) && is_kind(&arg(&d, 0), &K_LET_ID_DECL)) {
        return crate::orig::elab_do_let_or_reassign(m, config, let_or_reassign, decl, tk, dec);
    }
    check_let_config_in_do(m, &config)?;
    let vars = get_let_decl_vars(dm::term(m), decl.clone())?;
    let_or_reassign_check_mut_vars(m, &let_or_reassign, &vars)?;
    let dec = do_elem_cont_ensure_unit_at(m, dec, &tk)?;
    let is_erased_ = is_erased(m, &let_or_reassign, &vars)?;
    // Some decl preprocessing on the patterns and expected types:
    let decl = orig::push_type_into_reassignment(dm::term(m), &let_or_reassign, decl)?;
    let decl = if is_erased_ {
        orig::wrap_erased_decl(m, decl)?
    } else {
        decl
    };
    let gamma = dm::ctx(m).do_block_result_type().clone();
    let _m_gamma = mk_monad_app(m, gamma)?;
    let d = raw(&decl);
    if !(is_kind(&d, &K_LET_DECL) && is_kind(&arg(&d, 0), &K_LET_ID_DECL)) {
        return throw_unsupported_syntax();
    }
    let view = lean_calls::lean::elab::binders::mk_let_id_decl_view(&arg(&d, 0));
    let id = view.id().clone();
    let id = if lean_calls::init::prelude::is_ident(&id) {
        id
    } else {
        let n = dm::fresh_macro_scoped_name(m, name_of(&["x"]));
        raw(&lean_calls::init::meta::defs::mk_ident_from(&id, n, true))
    };
    let nondep = config.nondep() || matches!(let_or_reassign.view(), LetOrReassignView::Have);
    // Only non-`mut` lets will be elaborated as `let`s; `let mut` and reassigns behave as `have`s.
    let (type_stx, value_stx) = (view.r#type().clone(), view.value().clone());
    let k = dm::term_closure(1, move |m, args| {
        let xs = LArray::<Prod<Syntax, Expr>>::from_obj(args[0].clone());
        // discard binders
        let fvars: LArray<Expr> = xs
            .iter()
            .fold(LArray::new(), |a, p| a.push(p.view().1.clone()));
        let ts = type_stx.clone();
        let ty = Expr::from_obj(
            lean_calls::lean::elab::synthetic_m_vars::with_synthesize_imp::<Obj>(
                m,
                dm::term_closure(0, move |m, _| {
                    Ok(
                        lean_calls::lean::elab::term::term_elab_m::elab_type(m, ts.clone())?
                            .into_obj(),
                    )
                })
                .into_obj(),
                2,
            )?,
        );
        let let_msg = if nondep { "have" } else { "let" };
        lean_calls::lean::elab::term::term_elab_m::register_custom_error_if_m_var(
            m,
            &ty,
            type_stx.clone(),
            dm::msg(vec![
                text("failed to infer `"),
                text(let_msg),
                text("` declaration type"),
            ]),
        )?;
        lean_calls::lean::elab::term::term_elab_m::register_level_m_var_error_expr_info(
            m,
            ty.clone(),
            type_stx.clone(),
            LOption::some(dm::msg(vec![
                text("failed to infer universe levels in `"),
                text(let_msg),
                text("` declaration type"),
            ])),
        )?;
        let set_type = lean_obj::closure::Closure::from_fn(1, |args| {
            let decl = lean_types::lean::local_context::LocalDecl::from_obj(args[0].clone());
            let ty =
                lean_calls::lean::expr::cleanup_annotations(crate::do_::basic::decl_type(&decl));
            lean_calls::lean::local_context::local_decl_set_type(decl, ty).into_obj()
        });
        let lctx_p = fvars.iter().fold(dm::term_lctx(m), |lctx, fvar| {
            lean_calls::lean::local_context::modify_local_decl(
                lctx,
                crate::do_::basic::fvar_id_bang(fvar),
                set_type.clone().into_obj(),
            )
        });
        let vs = value_stx.clone();
        let val = dm::term_with_lctx_prime(m, lctx_p, |m| {
            let val = lean_calls::lean::elab::term::term_elab_m::elab_term_ensuring_type(
                m,
                vs,
                LOption::some(ty.clone()),
                true,
                true,
                LOption::none(),
            )?;
            lean_calls::lean::meta::basic::mk_lambda_f_vars(
                m.inner_mut(),
                &fvars,
                val,
                false,
                false,
                false,
                true,
                1,
            )
        })?;
        let ty = lean_calls::lean::meta::basic::mk_forall_f_vars(
            m.inner_mut(),
            &fvars,
            ty,
            false,
            true,
            true,
            1,
        )?;
        Ok(Prod::new(ty, val).into_obj())
    });
    let r = Prod::<Expr, Expr>::from_obj(lean_calls::lean::elab::binders::elab_binders_ex::<Obj>(
        dm::term(m),
        view.binders().clone(),
        k.into_obj(),
    )?);
    let (ty, val) = (r.view().0.clone(), r.view().1.clone());
    let id_name = get_id(&id);
    let kind = lean_calls::lean::local_context::of_binder_name(&id_name);
    {
        let (n, ty2, val2) = (id_name.clone(), ty.clone(), val.clone());
        dm::trace(m, ELAB_LET_DECL.get(), || {
            dm::msg(vec![
                lean_calls::lean::message::of_name(n),
                text(" : "),
                dm::of_expr(&ty2),
                text(" := "),
                dm::of_expr(&val2),
            ])
        })?;
    }
    let cont_k = {
        let dec = dec.clone();
        std::rc::Rc::new(move |m: &mut DoElabM<'_>| do_elem_cont_continue_with_unit(m, dec.clone()))
            as crate::do_::basic::ExprK
    };
    dm::with_let_decl(m, id_name, ty, val.clone(), nondep, kind, |m, x| {
        add_local_var_info(m, id.clone(), x.clone())?;
        match config.eq_q().get() {
            None => {
                let body = elab_with_reassignments_r(
                    m,
                    let_or_reassign.clone(),
                    vars.clone(),
                    cont_k.clone(),
                )?;
                if config.zeta() {
                    let abs = abstract_m(m, body, &LArray::new().push(x))?;
                    Ok(lean_calls::lean::expr::instantiate1(&abs, &val))
                } else {
                    mk_let_fvars(m, &LArray::new().push(x), body, config.used_only(), false)
                }
            }
            Some(h) => {
                let h = h.clone();
                let h_ty = lean_calls::lean::meta::app_builder::mk_eq(
                    dm::meta(m),
                    x.clone(),
                    val.clone(),
                )?;
                let refl = lean_calls::lean::meta::app_builder::mk_eq_refl(dm::meta(m), x.clone())?;
                dm::with_let_decl(m, get_id(&h), h_ty, refl, true, 0, |m, h_p| {
                    add_local_var_info(m, h.clone(), h_p.clone())?;
                    let body = elab_with_reassignments_r(
                        m,
                        let_or_reassign.clone(),
                        vars.clone(),
                        cont_k.clone(),
                    )?;
                    if config.zeta() {
                        let abs = abstract_m(m, body, &LArray::new().push(x.clone()).push(h_p))?;
                        let refl_val = lean_calls::lean::meta::app_builder::mk_eq_refl(
                            dm::meta(m),
                            val.clone(),
                        )?;
                        Ok(lean_calls::lean::expr::instantiate_rev(
                            &abs,
                            &LArray::new().push(val.clone()).push(refl_val),
                        ))
                    } else if nondep {
                        let f = mk_lambda_fvars(m, &LArray::new().push(x.clone()).push(h_p), body)?;
                        let refl_val = lean_calls::lean::meta::app_builder::mk_eq_refl(
                            dm::meta(m),
                            val.clone(),
                        )?;
                        Ok(lean_calls::lean::expr::mk_app2(f, val.clone(), refl_val))
                    } else {
                        mk_let_fvars(
                            m,
                            &LArray::new().push(x.clone()).push(h_p),
                            body,
                            config.used_only(),
                            false,
                        )
                    }
                })
            }
        }
    })
}

/// `getLetConfigAndCheckMut letConfigStx mutTk? initConfig` (private).
pub fn get_let_config_and_check_mut(
    m: &mut DoElabM<'_>,
    let_config_stx: TSyntax,
    mut_tk_q: &LOption<Syntax>,
    init_config: LetConfig,
) -> R<LetConfig> {
    let s = raw(&let_config_stx);
    if mut_tk_q.get().is_some() && lean_calls::init::prelude::get_args(&arg(&s, 0)).len() > 0 {
        return throw_error_at(
            m,
            &s,
            text("configuration options are not allowed with `let mut`"),
        );
    }
    lean_calls::lean::elab::binders::mk_let_config(dm::term(m), s, init_config)
}

/// `{ : Term.LetConfig }` with `nondep`.
fn let_config(nondep: bool) -> LetConfig {
    LetConfig::mk(nondep, false, false, false, false, LOption::none())
}

/// `elabDoLet`: `let $[mut]? $config $decl`.
pub fn elab_do_let(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doLet| let%$tk $[mut%$mutTk?]? $config:letConfig $decl:letDecl)`
    let s = raw(&stx);
    if !(is_kind(&s, &K_DO_LET)
        && is_kind(&arg(&s, 2), &K_LET_CONFIG)
        && is_kind(&arg(&s, 3), &K_LET_DECL))
    {
        return throw_unsupported_syntax();
    }
    let Ok(mut_tk_q) = optional(&arg(&s, 1), 1, 0) else {
        return throw_unsupported_syntax();
    };
    let tk = arg(&s, 0);
    let mut_tk_q = LOption::from_option(mut_tk_q);
    let config = get_let_config_and_check_mut(m, t(arg(&s, 2)), &mut_tk_q, let_config(false))?;
    let l = <LetOrReassign as lean_types::lean::elab::builtin_do::r#let::LetOrReassignApi>::r#let(
        mut_tk_q, false,
    );
    elab_do_let_or_reassign(m, config, l, t(arg(&s, 3)), tk, dec)
}

/// `elabDoHave`: `have $config $decl`.
pub fn elab_do_have(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doHave| have%$tk $config:letConfig $decl:letDecl)`
    let s = raw(&stx);
    if !(is_kind(&s, &K_DO_HAVE)
        && is_kind(&arg(&s, 1), &K_LET_CONFIG)
        && is_kind(&arg(&s, 2), &K_LET_DECL))
    {
        return throw_unsupported_syntax();
    }
    let tk = arg(&s, 0);
    let config =
        lean_calls::lean::elab::binders::mk_let_config(dm::term(m), arg(&s, 1), let_config(true))?;
    let l = <LetOrReassign as lean_types::lean::elab::builtin_do::r#let::LetOrReassignApi>::have();
    elab_do_let_or_reassign(m, config, l, t(arg(&s, 2)), tk, dec)
}

/// `elabDoLetArrow`: `let $[mut]? $cfg x ← e` and `let _ ← e`; other pattern binds reach the
/// compiled original.
pub fn elab_do_let_arrow(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doLetArrow| let%$tk $[mut%$mutTk?]? $cfg:letConfig $decl)`
    let s = raw(&stx);
    let decl = arg(&s, 3);
    // `(doIdDecl| $x:ident $[: $xType?]? ← $rhs)`
    let id_form = is_kind(&decl, &K_DO_ID_DECL) && is_kind(&arg(&decl, 0), &K_IDENT);
    // `(doPatDecl| _%$pattern $[: $patType?]? ← $rhs)`
    let hole_form = is_kind(&decl, &K_DO_PAT_DECL)
        && is_kind(&arg(&decl, 0), &K_HOLE)
        && matches_null(&arg(&decl, 4), 0);
    let opt_type = if id_form || hole_form {
        optional(&arg(&decl, 1), 2, 1)
    } else {
        Err(())
    };
    let mut_tk = optional(&arg(&s, 1), 1, 0);
    let (Ok(x_type_q), Ok(mut_tk_q)) = (opt_type, mut_tk) else {
        return crate::orig::elab_do_let_arrow(m, stx, dec);
    };
    if !(is_kind(&s, &K_DO_LET_ARROW) && is_kind(&arg(&s, 2), &K_LET_CONFIG)) {
        return crate::orig::elab_do_let_arrow(m, stx, dec);
    }
    let tk = arg(&s, 0);
    let cfg = arg(&s, 2);
    let mut_tk_q = LOption::from_option(mut_tk_q);
    let config = get_let_config_and_check_mut(m, t(cfg.clone()), &mut_tk_q, let_config(false))?;
    check_let_config_in_do(m, &config)?;
    if config.nondep() || config.used_only() || config.zeta() || config.eq_q().get().is_some() {
        return throw_error_at(
            m,
            &cfg,
            text("configuration options are not supported with `←`"),
        );
    }
    let x_type_q = LOption::from_option(x_type_q.map(t));
    let rhs = t(arg(&decl, 3));
    if id_form {
        let x = t(arg(&decl, 0));
        check_mut_vars_for_shadowing(m, &LArray::new().push(x.clone()))?;
        let dec = do_elem_cont_ensure_unit_at(m, dec, &tk)?;
        let kind = dec.kind();
        let (x2, d2) = (x.clone(), dec.clone());
        let k = dm::do_fn(0, move |m, _| {
            let d3 = d2.clone();
            let inner = dm::do_fn(0, move |m, _| {
                Ok(do_elem_cont_continue_with_unit(m, d3.clone())?.into_obj())
            });
            declare_mut_var_q(m, &mut_tk_q, x2.clone(), false, inner.into_obj())
        });
        elab_do_id_decl(m, x, x_type_q, rhs, k.into_obj(), kind)
    } else {
        let pattern = arg(&arg(&decl, 0), 0);
        let n = mk_fresh_user_name(m, name_of(&["__x"]))?;
        let x = lean_calls::init::meta::defs::mk_ident_from(&pattern, n, false);
        let dec = do_elem_cont_ensure_unit_at(m, dec, &tk)?;
        let kind = dec.kind();
        let d2 = dec.clone();
        let k = dm::do_fn(0, move |m, _| {
            Ok(do_elem_cont_continue_with_unit(m, d2.clone())?.into_obj())
        });
        elab_do_id_decl(m, x, x_type_q, rhs, k.into_obj(), kind)
    }
}
