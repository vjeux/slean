//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinDo/Let.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): `let`, `have`, reassignment, `let … ←`, `let … | …`,
//! `let rec` and `erased` elements (the quotations build their syntax through [`crate::elab_decl::quote`]).

use crate::elab_decl::builtin_do::basic::elab_do_id_decl;
use crate::elab_decl::dm::{self, DoElabM, R, name_of, text};
use crate::elab_decl::do_::basic::{
    abstract_m, add_local_var_info, arg, check_mut_vars_for_shadowing, declare_mut_var_q,
    declare_mut_vars_q, do_elem_cont_continue_with_unit, do_elem_cont_ensure_unit_at,
    find_mut_var_q, get_id, mk_fresh_user_name, mk_lambda_fvars, mk_let_fvars, mk_monad_app,
    register_mut_var_alias, throw_error, throw_error_at, throw_unless_mut_vars_declared,
    throw_unsupported_syntax, with_erased_proj_r,
};
use crate::elab_decl::do_::pattern_var::{get_let_decl_vars, is_kind};
use crate::elab_decl::quote::{Q, pre_decl, pre_ns, tk_atom};
use lean_obj::{LArray, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::binders::{LetConfig, LetConfigApi, LetIdDeclViewApi};
use lean_types::lean::elab::builtin_do::r#let::{LetOrReassign, LetOrReassignView};
use lean_types::lean::elab::r#do::basic::{
    ContextApi, DoElemCont, DoElemContApi, DoElemContKind, MutVarApi,
};
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi, Prod};
use slean_base::names::NameLit;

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
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(n))
}

/// `$[x]?` / `$[: $x]?`-style optional: `Ok(None)` for an empty node, `Ok(Some(stx[i]))` for a
/// node of `n` arguments, `Err(())` otherwise.
fn optional(s: &Syntax, n: usize, i: u64) -> Result<Option<Syntax>, ()> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(s) {
        Ok(None)
    } else if matches_null(s, n) {
        Ok(Some(arg(s, i)))
    } else {
        Err(())
    }
}

/// `LetOrReassign.getLetMutTk? letOrReassign`.
#[lean_obj::lean_export("Lean.Elab.Do.LetOrReassign.getLetMutTk?", boxed)]
pub fn let_or_reassign_get_let_mut_tk_q(let_or_reassign: &LetOrReassign) -> LOption<Syntax> {
    // version-diff 4.34..4.35 (V4_35): v4.35 adds the experimental `erased` mutable variables; other
    // mutable variables elaborate the same (DIFFERENCES.md).
    match let_or_reassign.view() {
        LetOrReassignView::Let { mut_tk_q, .. } => mut_tk_q.clone(),
        _ => LOption::none(),
    }
}

/// `LetOrReassign.isErasedDecl letOrReassign`.
#[lean_obj::lean_export("Lean.Elab.Do.LetOrReassign.isErasedDecl", boxed)]
pub fn let_or_reassign_is_erased_decl(let_or_reassign: &LetOrReassign) -> bool {
    match let_or_reassign.view() {
        LetOrReassignView::Let { erased, .. } => erased,
        _ => false,
    }
}

/// `isErased letOrReassign vars`: the declaration binds an erased variable.
#[lean_obj::lean_export("Lean.Elab.Do.isErased", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Do.LetOrReassign.checkMutVars", boxed)]
pub fn let_or_reassign_check_mut_vars(
    m: &mut DoElabM<'_>,
    let_or_reassign: &LetOrReassign,
    vars: &LArray<TSyntax>,
) -> R<()> {
    // version-diff 4.34..4.35 (V4_35): v4.35 adds the experimental `erased` mutable variables; other
    // mutable variables elaborate the same (DIFFERENCES.md).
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
                            crate::data::vocab::message::message_of_name(get_id(v)),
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
#[lean_obj::lean_export("Lean.Elab.Do.LetOrReassign.registerReassignAliasInfo", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Do.elabWithReassignments", boxed)]
pub fn elab_with_reassignments(
    m: &mut DoElabM<'_>,
    let_or_reassign: LetOrReassign,
    vars: LArray<TSyntax>,
    k: Obj,
) -> R<Expr> {
    // version-diff 4.34..4.35 (V4_35): v4.35 adds the experimental `erased` mutable variables; other
    // mutable variables elaborate the same (DIFFERENCES.md).
    elab_with_reassignments_r(
        m,
        let_or_reassign,
        vars,
        std::rc::Rc::new(move |m: &mut DoElabM<'_>| {
            Ok(Expr::from_obj(dm::run(m, k.clone(), vec![])?))
        }),
    )
}

pub(crate) fn elab_with_reassignments_r(
    m: &mut DoElabM<'_>,
    let_or_reassign: LetOrReassign,
    vars: LArray<TSyntax>,
    k: crate::elab_decl::do_::basic::ExprK,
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

fn erased_projs(
    m: &mut DoElabM<'_>,
    vs: &[TSyntax],
    k: &crate::elab_decl::do_::basic::ExprK,
) -> R<Expr> {
    match vs.split_first() {
        None => k(m),
        Some((v, rest)) => with_erased_proj_r(m, v.clone(), true, |m| erased_projs(m, rest, k)),
    }
}

/// `checkLetConfigInDo config` (private).
#[lean_obj::lean_export("_private.Lean.Elab.BuiltinDo.Let.0.Lean.Elab.Do.checkLetConfigInDo", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Do.elabDoLetOrReassign", boxed)]
pub fn elab_do_let_or_reassign(
    m: &mut DoElabM<'_>,
    config: LetConfig,
    let_or_reassign: LetOrReassign,
    decl: TSyntax,
    tk: Syntax,
    dec: DoElemCont,
) -> R<Expr> {
    // version-diff 4.34..4.35 (V4_35): v4.35 adds the experimental `erased` mutable variables; other
    // mutable variables elaborate the same (DIFFERENCES.md).
    check_let_config_in_do(m, &config)?;
    let vars = get_let_decl_vars(dm::term(m), decl.clone())?;
    let_or_reassign_check_mut_vars(m, &let_or_reassign, &vars)?;
    let dec = do_elem_cont_ensure_unit_at(m, dec, &tk)?;
    let is_erased_ = is_erased(m, &let_or_reassign, &vars)?;
    // Some decl preprocessing on the patterns and expected types:
    let decl = push_type_into_reassignment(dm::term(m), &let_or_reassign, decl)?;
    let decl = if is_erased_ {
        wrap_erased_decl(m, decl)?
    } else {
        decl
    };
    let gamma = dm::ctx(m).do_block_result_type().clone();
    let m_gamma = mk_monad_app(m, gamma)?;
    let d = raw(&decl);
    // `(letDecl| $decl:letEqnsDecl)`
    if is_kind(&d, &K_LET_DECL) && is_kind(&arg(&d, 0), &K_LET_EQNS_DECL) {
        let inner = arg(&d, 0);
        let i2 = inner.clone();
        let x = lean_obj::closure::Closure::from_fn_local(2, move |args| {
            crate::elab::binders::expand_let_eqns_decl(
                &i2,
                true,
                lean_types::init::prelude::Context::cast_ref(&args[0]),
                lean_types::init::prelude::State::from_obj(args[1].clone()),
            )
            .into_obj()
        });
        let expanded = Syntax::from_obj(crate::elab::util::lift_macro_m(m, &x.into_obj())?);
        // `(letDecl| $(⟨…⟩):letIdDecl)`
        let q = Q::of_core(dm::core_ctx(m));
        let decl_new = q.node(K_LET_DECL.get(), vec![expanded]);
        let dn = decl_new.clone();
        let k = dm::do_fn(0, move |m, _| {
            Ok(elab_do_let_or_reassign(
                m,
                config.clone(),
                let_or_reassign.clone(),
                t(dn.clone()),
                tk.clone(),
                dec.clone(),
            )?
            .into_obj())
        });
        return Ok(Expr::from_obj(
            crate::elab::term::term_elab_m::with_macro_expansion_in_do(m, inner, decl_new, |m| {
                crate::elab_decl::dm::run(m, k.as_obj().clone(), vec![])
            })?,
        ));
    }
    // `(letDecl| $pattern:term $[: $xType?]? := $rhs)`
    if let Some((pattern, x_type_q, rhs)) = match_let_pat_decl(&d) {
        let rhs = match x_type_q {
            Some(x_type) => Q::of_core(dm::core_ctx(m)).type_ascription(rhs, x_type, LET_NS),
            None => rhs,
        };
        let (lr, vs, dec2) = (let_or_reassign.clone(), vars.clone(), dec.clone());
        let cont_elab = move |m: &mut DoElabM<'_>| {
            let dec3 = dec2.clone();
            elab_with_reassignments_r(
                m,
                lr.clone(),
                vs.clone(),
                std::rc::Rc::new(move |m: &mut DoElabM<'_>| {
                    do_elem_cont_continue_with_unit(m, dec3.clone())
                }),
            )
        };
        let eq_q = config.eq_q().get().cloned();
        let p2 = pattern.clone();
        let r = crate::elab_decl::do_::basic::do_elab_to_syntax_r(
            m,
            dm::msg(vec![text("let body of "), dm::of_syntax(&pattern)]),
            cont_elab,
            move |m, body| {
                let body = Syntax::from_obj(body.into_obj());
                // The infamous MVar postponement trick below popularized by `if` is necessary in
                // Lake.CLI.Main.
                // `Lean.withRef rhs `(?m)`
                let mvar = {
                    let core = dm::core_ctx(m);
                    let r = slean_init::core_data::init::prelude::replace_ref(
                        &rhs,
                        lean_types::lean::core_m::ContextApi::r#ref(core),
                    );
                    let ctx = crate::core::rt::core_m::copy_of(core).with_ref(r);
                    let q = Q::of_core(&ctx);
                    q.node(
                        K_SYNTHETIC_HOLE.get(),
                        vec![q.atom("?"), q.ident("m", name_of(&["m"]), vec![])],
                    )
                };
                let motive = match &eq_q {
                    Some(_) => None,
                    None => Some(Syntax::from_obj(
                        crate::elab::term::term_elab_m::expr_to_syntax(
                            dm::term(m),
                            m_gamma.clone(),
                        )?
                        .into_obj(),
                    )),
                };
                let q = Q::of_core(dm::core_ctx(m));
                let discr = match &eq_q {
                    // `match $h:ident : $mvar:term with`
                    Some(h) => q.node(
                        K_MATCH_DISCR.get(),
                        vec![
                            q.null(vec![Syntax::from_obj(h.clone().into_obj()), q.atom(":")]),
                            mvar,
                        ],
                    ),
                    None => q.node(K_MATCH_DISCR.get(), vec![q.null(vec![]), mvar]),
                };
                let motive = match motive {
                    // `(motive := ∀_, $mγ)`
                    Some(mg) => q.null(vec![q.node(
                        K_MOTIVE.get(),
                        vec![
                            q.atom("("),
                            q.atom("motive"),
                            q.atom(":="),
                            q.node(
                                K_FORALL.get(),
                                vec![
                                    q.atom("∀"),
                                    q.null(vec![q.node(K_HOLE.get(), vec![q.atom("_")])]),
                                    q.null(vec![]),
                                    q.atom(","),
                                    mg,
                                ],
                            ),
                            q.atom(")"),
                        ],
                    )]),
                    None => q.null(vec![]),
                };
                let alt = q.node(
                    K_MATCH_ALT.get(),
                    vec![
                        q.atom("|"),
                        q.null(vec![q.null(vec![p2.clone()])]),
                        q.atom("=>"),
                        body,
                    ],
                );
                let mat = q.node(
                    K_TERM_MATCH.get(),
                    vec![
                        q.atom("match"),
                        q.null(vec![]),
                        motive,
                        q.null(vec![discr]),
                        q.atom("with"),
                        q.node(K_MATCH_ALTS.get(), vec![q.null(vec![alt])]),
                    ],
                );
                let mid = || q.ident("m", name_of(&["m"]), vec![]);
                let wait = q.node(
                    K_WAIT_IF_TYPE_MVAR.get(),
                    vec![
                        q.atom("wait_if_type_mvar%"),
                        q.atom("?"),
                        mid(),
                        q.atom(";"),
                        mat,
                    ],
                );
                let term = q.node(
                    K_LET_MVAR.get(),
                    vec![
                        q.atom("let_mvar%"),
                        q.atom("?"),
                        mid(),
                        q.atom(":="),
                        rhs.clone(),
                        q.atom(";"),
                        wait,
                    ],
                );
                let r = dm::get_ref(m);
                let (t2, mg) = (term.clone(), m_gamma.clone());
                let k = dm::do_fn(0, move |m, _| {
                    Ok(crate::elab::term::term_elab_m::elab_term_ensuring_type(
                        dm::term(m),
                        t2.clone(),
                        LOption::some(mg.clone()),
                        true,
                        true,
                        LOption::none(),
                    )?
                    .into_obj())
                });
                crate::elab::term::term_elab_m::with_macro_expansion_in_do(m, r, term, |m| {
                    crate::elab_decl::dm::run(m, k.as_obj().clone(), vec![])
                })
            },
            &Syntax::missing(),
        )?;
        return Ok(Expr::from_obj(r));
    }
    // `(letDecl| $decl:letIdDecl)`
    if !(is_kind(&d, &K_LET_DECL) && is_kind(&arg(&d, 0), &K_LET_ID_DECL)) {
        return throw_unsupported_syntax();
    }
    let view = crate::elab::binders::mk_let_id_decl_view(&arg(&d, 0));
    let id = view.id().clone();
    let id = if slean_init::core_data::init::prelude::syntax_is_ident(&id) {
        id
    } else {
        let n = dm::fresh_macro_scoped_name(m, name_of(&["x"]));
        raw(&slean_init::core_data::init::meta::defs::mk_ident_from(
            &id, n, true,
        ))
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
        let ty = Expr::from_obj(crate::elab::synthetic_m_vars::with_synthesize_imp(
            m,
            dm::term_closure(0, move |m, _| {
                Ok(crate::elab::term::term_elab_m::elab_type(m, ts.clone())?.into_obj())
            })
            .into_obj(),
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(2),
        )?);
        let let_msg = if nondep { "have" } else { "let" };
        crate::elab::term::term_elab_m::register_custom_error_if_mvar(
            m,
            &ty,
            type_stx.clone(),
            dm::msg(vec![
                text("failed to infer `"),
                text(let_msg),
                text("` declaration type"),
            ]),
        )?;
        crate::elab::term::term_elab_m::register_level_mvar_error_expr_info(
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
            let ty = crate::data::vocab::expr2::cleanup_annotations(
                crate::elab_decl::do_::basic::decl_type(&decl),
            );
            crate::data::vocab::local_context::set_type(decl, ty).into_obj()
        });
        let lctx_p = fvars.iter().fold(dm::term_lctx(m), |lctx, fvar| {
            crate::data::vocab::local_context::odb_entries::modify_local_decl(
                lctx,
                crate::elab_decl::do_::basic::fvar_id_bang(fvar),
                set_type.clone().into_obj(),
            )
        });
        let vs = value_stx.clone();
        let val = dm::term_with_lctx_prime(m, lctx_p, |m| {
            let val = crate::elab::term::term_elab_m::elab_term_ensuring_type(
                m,
                vs,
                LOption::some(ty.clone()),
                true,
                true,
                LOption::none(),
            )?;
            crate::meta::binding::exports::mk_lambda_fvars(
                m.inner_mut(),
                &fvars,
                val,
                false,
                false,
                false,
                true,
                lean_types::lean::expr::BinderInfo::from_repr(1),
            )
        })?;
        let ty = crate::meta::binding::exports::mk_forall_fvars(
            m.inner_mut(),
            &fvars,
            ty,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )?;
        Ok(Prod::new(ty, val).into_obj())
    });
    let r = Prod::<Expr, Expr>::from_obj(crate::elab::binders::elab_binders_ex(
        dm::term(m),
        view.binders().clone(),
        k.into_obj(),
    )?);
    let (ty, val) = (r.view().0.clone(), r.view().1.clone());
    let id_name = get_id(&id);
    let kind = crate::core::rt::compat::local_decl_kind_of_binder_name(&id_name);
    {
        let (n, ty2, val2) = (id_name.clone(), ty.clone(), val.clone());
        dm::trace(m, ELAB_LET_DECL.get(), || {
            dm::msg(vec![
                crate::data::vocab::message::message_of_name(n),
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
            as crate::elab_decl::do_::basic::ExprK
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
                    Ok(slean_leanobj::instantiate::instantiate1(&abs, &val))
                } else {
                    mk_let_fvars(m, &LArray::new().push(x), body, config.used_only(), false)
                }
            }
            Some(h) => {
                let h = h.clone();
                let h_ty =
                    crate::meta::app_builder::exports::mk_eq(dm::meta(m), x.clone(), val.clone())?;
                let refl = crate::meta::app_builder::exports::mk_eq_refl(dm::meta(m), x.clone())?;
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
                        let refl_val = crate::meta::app_builder::exports::mk_eq_refl(
                            dm::meta(m),
                            val.clone(),
                        )?;
                        Ok(slean_leanobj::instantiate::instantiate_rev(
                            &abs,
                            &LArray::new().push(val.clone()).push(refl_val),
                        ))
                    } else if nondep {
                        let f = mk_lambda_fvars(m, &LArray::new().push(x.clone()).push(h_p), body)?;
                        let refl_val = crate::meta::app_builder::exports::mk_eq_refl(
                            dm::meta(m),
                            val.clone(),
                        )?;
                        Ok(crate::data::vocab::expr::mk_app2(f, val.clone(), refl_val))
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Let.0.Lean.Elab.Do.getLetConfigAndCheckMut",
    boxed
)]
pub fn get_let_config_and_check_mut(
    m: &mut DoElabM<'_>,
    let_config_stx: TSyntax,
    mut_tk_q: &LOption<Syntax>,
    init_config: LetConfig,
) -> R<LetConfig> {
    let s = raw(&let_config_stx);
    if mut_tk_q.get().is_some()
        && slean_init::core_data::init::prelude::syntax_get_args(&arg(&s, 0)).len() > 0
    {
        return throw_error_at(
            m,
            &s,
            text("configuration options are not allowed with `let mut`"),
        );
    }
    crate::elab::binders::mk_let_config(dm::term(m), s, init_config)
}

/// `{ : Term.LetConfig }` with `nondep`.
fn let_config(nondep: bool) -> LetConfig {
    LetConfig::mk(nondep, false, false, false, false, LOption::none())
}

/// `elabDoLet`: `let $[mut]? $config $decl`.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doLet",
    decl = "Lean.Elab.Do.elabDoLet",
    lean_src = "Lean/Elab/BuiltinDo/Let.lean:193"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoLet", boxed)]
pub fn elab_do_let(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // version-diff 4.34..4.35 (V4_35): v4.35 adds the experimental `erased` mutable variables; other
    // mutable variables elaborate the same (DIFFERENCES.md).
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
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doHave",
    decl = "Lean.Elab.Do.elabDoHave",
    lean_src = "Lean/Elab/BuiltinDo/Let.lean:211"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoHave", boxed)]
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
    let config = crate::elab::binders::mk_let_config(dm::term(m), arg(&s, 1), let_config(true))?;
    let l = <LetOrReassign as lean_types::lean::elab::builtin_do::r#let::LetOrReassignApi>::have();
    elab_do_let_or_reassign(m, config, l, t(arg(&s, 2)), tk, dec)
}

/// `elabDoLetArrow`: `let $[mut]? $cfg x ← e` and `let _ ← e`; other pattern binds reach the
/// compiled original.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doLetArrow",
    decl = "Lean.Elab.Do.elabDoLetArrow",
    lean_src = "Lean/Elab/BuiltinDo/Let.lean:257"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoLetArrow", boxed)]
pub fn elab_do_let_arrow(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // version-diff 4.34..4.35 (V4_35): v4.35 adds the experimental `erased` mutable variables; other
    // mutable variables elaborate the same (DIFFERENCES.md).
    // `(doLetArrow| let%$tk $[mut%$mutTk?]? $cfg:letConfig $decl)`
    let s = raw(&stx);
    if !(is_kind(&s, &K_DO_LET_ARROW) && is_kind(&arg(&s, 2), &K_LET_CONFIG)) {
        return throw_unsupported_syntax();
    }
    let Ok(mut_tk_q) = optional(&arg(&s, 1), 1, 0) else {
        return throw_unsupported_syntax();
    };
    let (tk, cfg, decl) = (arg(&s, 0), arg(&s, 2), arg(&s, 3));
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
    // `(doIdDecl| $x:ident $[: $xType?]? ← $rhs)`
    if is_kind(&decl, &K_DO_ID_DECL) && is_kind(&arg(&decl, 0), &K_IDENT) {
        let Ok(x_type_q) = opt_type(&arg(&decl, 1)) else {
            return throw_unsupported_syntax();
        };
        let x = t(arg(&decl, 0));
        let rhs = t(arg(&decl, 3));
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
        return elab_do_id_decl(
            m,
            x,
            LOption::from_option(x_type_q.map(t)),
            rhs,
            k.into_obj(),
            kind,
        );
    }
    if !is_kind(&decl, &K_DO_PAT_DECL) {
        return throw_unsupported_syntax();
    }
    let Ok(pat_type_q) = opt_type(&arg(&decl, 1)) else {
        return throw_unsupported_syntax();
    };
    let pat_type_q = LOption::from_option(pat_type_q.map(t));
    let rhs = t(arg(&decl, 3));
    // `(doPatDecl| _%$pattern $[: $patType?]? ← $rhs)`
    if is_kind(&arg(&decl, 0), &K_HOLE) && matches_null(&arg(&decl, 4), 0) {
        let pattern = arg(&arg(&decl, 0), 0);
        let n = mk_fresh_user_name(m, name_of(&["__x"]))?;
        let x = slean_init::core_data::init::meta::defs::mk_ident_from(&pattern, n, false);
        let dec = do_elem_cont_ensure_unit_at(m, dec, &tk)?;
        let kind = dec.kind();
        let d2 = dec.clone();
        let k = dm::do_fn(0, move |m, _| {
            Ok(do_elem_cont_continue_with_unit(m, d2.clone())?.into_obj())
        });
        return elab_do_id_decl(m, x, pat_type_q, rhs, k.into_obj(), kind);
    }
    // No `ensureUnitAt` here: the else form swallows the rest of the block into `rest?`, so the
    // element keeps `dec`'s result type.
    // `(doPatDecl| $pattern:term $[: $patType?]? ← $rhs $[| $otherwise? $(rest?)?]?)`
    let pattern = arg(&decl, 0);
    let tail = arg(&decl, 4);
    let (otherwise_q, rest_q) = if slean_init::core_data::init::meta::defs::syntax_is_none(&tail) {
        (None, None)
    } else if matches_null(&tail, 3) {
        let rest = slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(&tail, 2));
        (Some(arg(&tail, 1)), rest.get().cloned())
    } else {
        return throw_unsupported_syntax();
    };
    let n = mk_fresh_user_name(m, name_of(&["__x"]))?;
    let x = slean_init::core_data::init::meta::defs::mk_ident_from(&pattern, n, false);
    let x2 = raw(&x);
    let k = dm::do_fn(0, move |m, _| {
        let q = Q::of_core(dm::core_ctx(m));
        let mut_node = q.null(
            mut_tk_q
                .get()
                .map(|tk| vec![tk_atom(tk, "mut")])
                .unwrap_or_default(),
        );
        let config = q.node(K_LET_CONFIG.get(), vec![q.null(vec![])]);
        let elem = match &otherwise_q {
            // `(doElem| let $[mut%$mutTk?]? $pattern:term := $x | $otherwise $(rest?)?)`
            Some(otherwise) => q.node(
                K_DO_LET_ELSE.get(),
                vec![
                    q.atom("let"),
                    mut_node,
                    config,
                    pattern.clone(),
                    q.atom(":="),
                    x2.clone(),
                    q.atom("|"),
                    otherwise.clone(),
                    q.null(rest_q.iter().cloned().collect()),
                ],
            ),
            // `(doElem| let $[mut%$mutTk?]? $pattern:term := $x)`
            None => q.node(
                K_DO_LET.get(),
                vec![
                    q.atom("let"),
                    mut_node,
                    config,
                    q.node(
                        K_LET_DECL.get(),
                        vec![q.node(
                            K_LET_PAT_DECL.get(),
                            vec![
                                pattern.clone(),
                                q.null(vec![]),
                                q.null(vec![]),
                                q.atom(":="),
                                x2.clone(),
                            ],
                        )],
                    ),
                ],
            ),
        };
        Ok(crate::elab_decl::do_::basic::elab_do_elem(m, t(elem), dec.clone(), true)?.into_obj())
    });
    // Unlike the two forms above, this `elabDoIdDecl` call passes no `kind` (Let.lean:278), so
    // its continuation is `elabDoIdDecl`'s default `.nonDuplicable`: an `if` or `match` on the
    // right-hand side shares it through a `__do_jp` join point instead of copying it into each
    // branch.
    elab_do_id_decl(
        m,
        x,
        pat_type_q,
        rhs,
        k.into_obj(),
        DoElemContKind::NonDuplicable,
    )
}

// ---- Quotation-built declarations (`crate::elab_decl::quote`). ----

/// The current namespace and `open`s of `Lean/Elab/BuiltinDo/Let.lean`, latest first: the
/// preresolved namespaces of its quotations' `hygieneInfo`.
const LET_NS: &[NameLit] = &[
    name!("Lean.Elab.Do"),
    name!("Lean.Meta"),
    name!("Lean.Parser.Term"),
];

static K_LET_ID: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letId"]));
static K_LET_PAT_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letPatDecl"]));
static K_LET_EQNS_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letEqnsDecl"]));
static K_TYPE_SPEC: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "typeSpec"]));
static K_APP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "app"]));
static K_SYNTHETIC_HOLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "syntheticHole"]));
static K_MATCH_DISCR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchDiscr"]));
static K_MATCH_ALT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlt"]));
static K_MATCH_ALTS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlts"]));
static K_TERM_MATCH: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "match"]));
static K_MOTIVE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "motive"]));
static K_FORALL: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "forall"]));
static K_LET_MVAR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letMVar"]));
static K_WAIT_IF_TYPE_MVAR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "waitIfTypeMVar"]));

/// `$[: $t?]?` over an `optType` node: `Ok(None)`, `Ok(Some t)`, or `Err(())` when it does not
/// match.
fn opt_type(s: &Syntax) -> Result<Option<Syntax>, ()> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(s) {
        Ok(None)
    } else if matches_null(s, 1) && is_kind(&arg(s, 0), &K_TYPE_SPEC) {
        Ok(Some(arg(&arg(s, 0), 1)))
    } else {
        Err(())
    }
}

/// `(letDecl| $x:ident $[: $xType?]? := $rhs)`.
fn match_let_id_decl(decl: &Syntax) -> Option<(Syntax, Option<Syntax>, Syntax)> {
    if !is_kind(decl, &K_LET_DECL) {
        return None;
    }
    let d = arg(decl, 0);
    if !(is_kind(&d, &K_LET_ID_DECL) && is_kind(&arg(&d, 0), &K_LET_ID)) {
        return None;
    }
    let x = arg(&arg(&d, 0), 0);
    if !(is_kind(&x, &K_IDENT) && matches_null(&arg(&d, 1), 0)) {
        return None;
    }
    let ty = opt_type(&arg(&d, 2)).ok()?;
    Some((x, ty, arg(&d, 4)))
}

/// `(letDecl| $pattern:term $[: $xType?]? := $rhs)`.
fn match_let_pat_decl(decl: &Syntax) -> Option<(Syntax, Option<Syntax>, Syntax)> {
    if !is_kind(decl, &K_LET_DECL) {
        return None;
    }
    let d = arg(decl, 0);
    if !(is_kind(&d, &K_LET_PAT_DECL) && matches_null(&arg(&d, 1), 0)) {
        return None;
    }
    let ty = opt_type(&arg(&d, 2)).ok()?;
    Some((arg(&d, 0), ty, arg(&d, 4)))
}

/// `$[: $t]?` as an `optType` node.
fn q_opt_type(q: &Q, ty: Option<Syntax>) -> Syntax {
    match ty {
        Some(t) => q.null(vec![q.node(K_TYPE_SPEC.get(), vec![q.atom(":"), t])]),
        None => q.null(vec![]),
    }
}

/// `(letIdDecl| $x:ident $[: $t]? := $rhs)`.
fn q_let_id_decl(q: &Q, x: Syntax, ty: Option<Syntax>, rhs: Syntax) -> Syntax {
    q.node(
        K_LET_ID_DECL.get(),
        vec![
            q.node(K_LET_ID.get(), vec![x]),
            q.null(vec![]),
            q_opt_type(q, ty),
            q.atom(":="),
            rhs,
        ],
    )
}

/// `f $args*` (`Term.app`).
fn q_app(q: &Q, f: Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(K_APP.get(), vec![f, q.null(args)])
}

/// `pushTypeIntoReassignment letOrReassign decl` (private): a reassignment's declaration with the
/// variable's (or pattern's) type pinned on the value.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Let.0.Lean.Elab.Do.pushTypeIntoReassignment",
    boxed
)]
pub fn push_type_into_reassignment(
    m: &mut lean_types::monad::TermM<'_>,
    let_or_reassign: &LetOrReassign,
    decl: TSyntax,
) -> R<TSyntax> {
    if !matches!(let_or_reassign.view(), LetOrReassignView::Reassign) {
        return Ok(decl);
    }
    let d = raw(&decl);
    let impossible = |m: &mut lean_types::monad::TermM<'_>, d: &Syntax| -> R<TSyntax> {
        let msg = dm::msg(vec![
            text("Impossible case in elabDoLetOrReassign. This is an elaborator bug.\n"),
            dm::of_syntax(d),
        ]);
        crate::elab_decl::do_::basic::term_throw_error(m, msg)
    };
    if is_kind(&d, &K_LET_DECL) && is_kind(&arg(&d, 0), &K_LET_ID_DECL) {
        let Some((x, x_type_q, rhs)) = match_let_id_decl(&d) else {
            return impossible(m, &d);
        };
        // We use `Term.elabTermEnsuringType` instead of `Term.ensureHasType` to turn type
        // mismatches into sorrys.
        let x_type = match x_type_q {
            Some(t) => LOption::some(crate::elab::term::term_elab_m::elab_type(m, t)?),
            None => LOption::none(),
        };
        crate::elab::term::term_elab_m::elab_term_ensuring_type(
            m,
            x.clone(),
            x_type,
            true,
            true,
            LOption::none(),
        )?;
        let id = slean_init::core_data::init::prelude::syntax_get_id(&x);
        let ld =
            crate::meta::basic_misc::exports::get_local_decl_from_user_name(m.inner_mut(), id)?;
        let ty = crate::data::vocab::local_context::ty(&ld);
        let x_type =
            Syntax::from_obj(crate::elab::term::term_elab_m::expr_to_syntax(m, ty)?.into_obj());
        let q = Q::of_core(m.inner().inner().ctx());
        let new = q.node(
            K_LET_DECL.get(),
            vec![q_let_id_decl(&q, x, Some(x_type), rhs)],
        );
        return Ok(t(new));
    }
    if is_kind(&d, &K_LET_DECL) && is_kind(&arg(&d, 0), &K_LET_PAT_DECL) {
        let Some((pattern, x_type_q, rhs)) = match_let_pat_decl(&d) else {
            return impossible(m, &d);
        };
        let pattern = match x_type_q {
            Some(x_type) => {
                let q = Q::of_core(m.inner().inner().ctx());
                q.type_ascription(pattern, x_type, LET_NS)
            }
            None => pattern,
        };
        // `Term.withoutErrToSorry` prevents a confusing secondary error message when elaborating
        // the `match` pattern, where the mut vars potentially get a different type.
        let p2 = pattern.clone();
        let elab = dm::term_closure(0, move |m, _| {
            Ok(crate::elab::term::term_elab_m::elab_term(
                m,
                p2.clone(),
                LOption::none(),
                true,
                true,
            )?
            .into_obj())
        });
        let e: Expr = ::lean_obj::retype(crate::elab::term::term_elab_m::without_err_to_sorry_imp(
            m,
            elab.into_obj(),
        )?);
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e)?;
        let pat_type =
            Syntax::from_obj(crate::elab::term::term_elab_m::expr_to_syntax(m, ty)?.into_obj());
        let q = Q::of_core(m.inner().inner().ctx());
        let value = q.type_ascription(rhs, pat_type, LET_NS);
        let new = q.node(
            K_LET_DECL.get(),
            vec![q.node(
                K_LET_PAT_DECL.get(),
                vec![pattern, q.null(vec![]), q.null(vec![]), q.atom(":="), value],
            )],
        );
        return Ok(t(new));
    }
    impossible(m, &d)
}

/// `wrapErasedDecl decl` (private): an erased binding `x : t := e` as
/// `x : Erased t := Erased.mk e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Let.0.Lean.Elab.Do.wrapErasedDecl",
    boxed
)]
pub fn wrap_erased_decl(m: &mut DoElabM<'_>, decl: TSyntax) -> R<TSyntax> {
    let Some((x, t_q, e)) = match_let_id_decl(&raw(&decl)) else {
        return throw_unsupported_syntax();
    };
    let q = Q::of_core(dm::core_ctx(m));
    let erased_mk = || {
        q.ident(
            "Erased.mk",
            name_of(&["Erased", "mk"]),
            vec![pre_decl(name!("Erased.mk"))],
        )
    };
    let new = match t_q {
        // `(letDecl| $x:ident : Erased $t := Erased.mk ($e : $t))`
        Some(t_) => {
            let erased = q.ident(
                "Erased",
                name_of(&["Erased"]),
                vec![pre_decl(name!("Erased")), pre_ns(name!("Erased"))],
            );
            let ty = q_app(&q, erased, vec![t_.clone()]);
            let value = q_app(&q, erased_mk(), vec![q.type_ascription(e, t_, LET_NS)]);
            q_let_id_decl(&q, x, Some(ty), value)
        }
        // `(letDecl| $x:ident := Erased.mk $e)`
        None => q_let_id_decl(&q, x, None, q_app(&q, erased_mk(), vec![e])),
    };
    Ok(t(q.node(K_LET_DECL.get(), vec![new])))
}

static K_DO_LET_ELSE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLetElse"]));
static K_DO_REASSIGN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doReassign"]));
static K_LET_ID_DECL_NO_BINDERS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDeclNoBinders"]));

/// `mkNode k args` (`SourceInfo.none`).
fn mk_node(k: &Name, args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    Syntax::node(
        lean_types::init::prelude::SourceInfo::none(),
        k.clone(),
        LArray::from_vec(args),
    )
}

/// `elabDoReassign`: `x := e` or `pat := e`, through `elabDoLetOrReassign` (`doReassign` is
/// `letIdDeclNoBinders <|> letPatDecl`).
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doReassign",
    decl = "Lean.Elab.Do.elabDoReassign",
    lean_src = "Lean/Elab/BuiltinDo/Let.lean:227"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoReassign", boxed)]
pub fn elab_do_reassign(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    use lean_types::lean::elab::builtin_do::r#let::LetOrReassignApi;
    let s = raw(&stx);
    if is_kind(&s, &K_DO_REASSIGN) {
        let d = arg(&s, 0);
        // `(doReassign| $x:ident $[: $xType?]? :=%$tk $rhs)`
        if is_kind(&d, &K_LET_ID_DECL_NO_BINDERS) {
            let x = arg(&arg(&d, 0), 0);
            if is_kind(&arg(&d, 0), &K_LET_ID)
                && is_kind(&x, &K_IDENT)
                && matches_null(&arg(&d, 1), 0)
            {
                if let Ok(x_type_q) = opt_type(&arg(&d, 2)) {
                    let (tk, rhs) = (arg(&d, 3), arg(&d, 4));
                    // `(letIdDecl| $x:ident $[: $xType?]? := $rhs)`
                    let q = Q::of_core(dm::core_ctx(m));
                    let decl = q_let_id_decl(&q, x, x_type_q, rhs);
                    let decl = mk_node(K_LET_DECL.get(), vec![decl]);
                    return elab_do_let_or_reassign(
                        m,
                        let_config(false),
                        LetOrReassign::reassign(),
                        t(decl),
                        tk,
                        dec,
                    );
                }
            }
        }
        // `(doReassign| $decl:letPatDecl)`
        if is_kind(&d, &K_LET_PAT_DECL) {
            let decl = mk_node(K_LET_DECL.get(), vec![d]);
            return elab_do_let_or_reassign(
                m,
                let_config(false),
                LetOrReassign::reassign(),
                t(decl.clone()),
                decl,
                dec,
            );
        }
    }
    throw_unsupported_syntax()
}

static K_DO_LET_REC: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLetRec"]));
static K_GROUP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["group"]));
static K_LET_REC_DECLS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letRecDecls"]));
static K_LETREC: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letrec"]));
static K_DO_SEQ_INDENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqIndent"]));
static K_DO_SEQ_ITEM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqItem"]));
static K_DO_EXPR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doExpr"]));
static K_DO_NESTED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doNested"]));
static K_DO_MATCH: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doMatch"]));
static K_DO_REASSIGN_ARROW: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doReassignArrow"]));

/// `MessageData.ofList (xs.map ofSyntax)` (`toMessageData` of an array of syntax).
fn of_syntax_array(xs: &LArray<TSyntax>) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message::message_of_list(lean_types::List::from_vec(
        xs.iter().map(|x| dm::of_syntax(&raw(x))).collect(),
    ))
}

/// `elabDoLetRec`: `let rec decls` around the rest of the block.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doLetRec",
    decl = "Lean.Elab.Do.elabDoLetRec",
    lean_src = "Lean/Elab/BuiltinDo/Let.lean:216"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoLetRec", boxed)]
pub fn elab_do_let_rec(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doLetRec| let%$tk rec $decls:letRecDecls)`
    let s = raw(&stx);
    if !(is_kind(&s, &K_DO_LET_REC)
        && is_kind(&arg(&s, 0), &K_GROUP)
        && is_kind(&arg(&s, 1), &K_LET_REC_DECLS))
    {
        return throw_unsupported_syntax();
    }
    let (tk, decls) = (arg(&arg(&s, 0), 0), arg(&s, 1));
    let dec = do_elem_cont_ensure_unit_at(m, dec, &tk)?;
    let vars =
        crate::elab_decl::do_::pattern_var::get_let_rec_decls_vars(dm::term(m), t(decls.clone()))?;
    let rt = dm::ctx(m).do_block_result_type().clone();
    let m_gamma = mk_monad_app(m, rt)?;
    let d2 = dec.clone();
    let r = crate::elab_decl::do_::basic::do_elab_to_syntax_r(
        m,
        dm::msg(vec![text("let rec body of group "), of_syntax_array(&vars)]),
        move |m| do_elem_cont_continue_with_unit(m, d2.clone()),
        move |m, body| {
            // Let recs may never have nested actions. We expand just for the sake of error messages.
            // `(let rec $decls:letRecDecls; $body)`
            let q = Q::of_core(dm::core_ctx(m));
            let term = q.node(
                K_LETREC.get(),
                vec![
                    q.node(K_GROUP.get(), vec![q.atom("let"), q.atom("rec")]),
                    decls.clone(),
                    q.atom(";"),
                    raw(&body),
                ],
            );
            Ok(crate::elab::term::term_elab_m::elab_term(
                dm::term(m),
                term,
                LOption::some(m_gamma.clone()),
                true,
                true,
            )?
            .into_obj())
        },
        &Syntax::missing(),
    )?;
    Ok(Expr::from_obj(r))
}

/// `(doSeqIndent|pure PUnit.unit)`.
fn q_pure_unit_seq(q: &Q) -> Syntax {
    let pure = q.ident(
        "pure",
        name_of(&["pure"]),
        vec![pre_decl(name!("Pure.pure"))],
    );
    let unit = q.ident(
        "PUnit.unit",
        name_of(&["PUnit", "unit"]),
        vec![pre_decl(name!("PUnit.unit")), pre_ns(name!("PUnit.unit"))],
    );
    let e = q.node(K_DO_EXPR.get(), vec![q_app(q, pure, vec![unit])]);
    q.node(
        K_DO_SEQ_INDENT.get(),
        vec![q.null(vec![q.node(K_DO_SEQ_ITEM.get(), vec![e, q.null(vec![])])])],
    )
}

/// `elabDoLetElse`: `let pat := rhs | otherwise; body` as a `match`.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doLetElse",
    decl = "Lean.Elab.Do.elabDoLetElse",
    lean_src = "Lean/Elab/BuiltinDo/Let.lean:239"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoLetElse", boxed)]
pub fn elab_do_let_else(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // version-diff 4.34..4.35 (V4_35): v4.35 adds the experimental `erased` mutable variables; other
    // mutable variables elaborate the same (DIFFERENCES.md).
    use lean_types::lean::elab::builtin_do::r#let::LetOrReassignApi;
    // `(doLetElse| let $[mut%$mutTk?]? $cfg:letConfig $pattern := $rhs | $otherwise $(body?)?)`
    let s = raw(&stx);
    if !(is_kind(&s, &K_DO_LET_ELSE) && is_kind(&arg(&s, 2), &K_LET_CONFIG)) {
        return throw_unsupported_syntax();
    }
    let Ok(mut_tk_q) = optional(&arg(&s, 1), 1, 0) else {
        return throw_unsupported_syntax();
    };
    let (cfg, pattern, rhs, otherwise) = (arg(&s, 2), arg(&s, 3), arg(&s, 5), arg(&s, 7));
    let body_q = slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(&s, 8))
        .get()
        .cloned();
    let mut_tk_q = LOption::from_option(mut_tk_q);
    let config = get_let_config_and_check_mut(m, t(cfg), &mut_tk_q, let_config(false))?;
    check_let_config_in_do(m, &config)?;
    let let_or_reassign = LetOrReassign::r#let(mut_tk_q.clone(), false);
    let vars =
        crate::elab_decl::do_::pattern_var::get_pattern_vars_ex(dm::term(m), t(pattern.clone()))?;
    let_or_reassign_check_mut_vars(m, &let_or_reassign, &vars)?;
    let q = Q::of_core(dm::core_ctx(m));
    let mut body = body_q.unwrap_or_else(|| q_pure_unit_seq(&q));
    // In case of `let mut`, we need to re-declare the pattern variables as `let mut`s inside `body`.
    if mut_tk_q.get().is_some() {
        for var in vars.iter() {
            // `(doSeqIndent| let mut $var := $var; do $body:doSeqIndent)`
            let v = raw(var);
            let let_mut = q.node(
                K_DO_LET.get(),
                vec![
                    q.atom("let"),
                    q.null(vec![q.atom("mut")]),
                    q.node(K_LET_CONFIG.get(), vec![q.null(vec![])]),
                    q.node(
                        K_LET_DECL.get(),
                        vec![q_let_id_decl(&q, v.clone(), None, v)],
                    ),
                ],
            );
            let nested = q.node(K_DO_NESTED.get(), vec![q.atom("do"), body]);
            body = q.node(
                K_DO_SEQ_INDENT.get(),
                vec![q.null(vec![
                    q.node(
                        K_DO_SEQ_ITEM.get(),
                        vec![let_mut, q.null(vec![q.atom(";")])],
                    ),
                    q.node(K_DO_SEQ_ITEM.get(), vec![nested, q.null(vec![])]),
                ])],
            );
        }
    }
    // `(doElem| match $[$h:ident :]? $rhs:term with | $pattern => $body | _ => $otherwise)`
    let h_part = match config.eq_q().get() {
        Some(h) => q.null(vec![raw(h), q.atom(":")]),
        None => q.null(vec![]),
    };
    let alt = |p: Syntax, rhs: Syntax| {
        q.node(
            K_MATCH_ALT.get(),
            vec![
                q.atom("|"),
                q.null(vec![q.null(vec![p])]),
                q.atom("=>"),
                rhs,
            ],
        )
    };
    let hole = q.node(K_HOLE.get(), vec![q.atom("_")]);
    let elem = q.node(
        K_DO_MATCH.get(),
        vec![
            q.atom("match"),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![q.node(K_MATCH_DISCR.get(), vec![h_part, rhs])]),
            q.atom("with"),
            q.node(
                K_MATCH_ALTS.get(),
                vec![q.null(vec![alt(pattern, body), alt(hole, otherwise)])],
            ),
        ],
    );
    crate::elab_decl::do_::basic::elab_do_elem(m, t(elem), dec, true)
}

/// `elabDoReassignArrow`: `x ← e` or `pat ← e` on `let mut` variables.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doReassignArrow",
    decl = "Lean.Elab.Do.elabDoReassignArrow",
    lean_src = "Lean/Elab/BuiltinDo/Let.lean:286"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoReassignArrow", boxed)]
pub fn elab_do_reassign_arrow(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // version-diff 4.34..4.35 (V4_35): v4.35 adds the experimental `erased` mutable variables; other
    // mutable variables elaborate the same (DIFFERENCES.md).
    let s = raw(&stx);
    if !is_kind(&s, &K_DO_REASSIGN_ARROW) {
        return throw_unsupported_syntax();
    }
    let d = arg(&s, 0);
    // `(doReassignArrow| $x:ident $[: $t?]? ← $rhs)`
    if is_kind(&d, &K_DO_ID_DECL) && is_kind(&arg(&d, 0), &K_IDENT) {
        let Ok(t_q) = opt_type(&arg(&d, 1)) else {
            return throw_unsupported_syntax();
        };
        let (x, rhs) = (arg(&d, 0), arg(&d, 3));
        crate::elab_decl::do_::basic::throw_unless_mut_var_declared(m, &t(x.clone()))?;
        // Pin the variable's declared type on the bind, so a type error blames the action.
        let ty = match t_q {
            Some(ty) => ty,
            None => {
                let id = slean_init::core_data::init::prelude::syntax_get_id(&x);
                let ld = crate::meta::basic_misc::exports::get_local_decl_from_user_name(
                    dm::meta(m),
                    id,
                )?;
                let ty = crate::data::vocab::local_context::ty(&ld);
                Syntax::from_obj(
                    crate::elab::term::term_elab_m::expr_to_syntax(dm::term(m), ty)?.into_obj(),
                )
            }
        };
        let n = mk_fresh_user_name(m, name_of(&["__x"]))?;
        let y = slean_init::core_data::init::meta::defs::mk_ident_from(&x, n, false);
        // `(doElem| $x:ident := $y)`
        let q = Q::of_core(dm::core_ctx(m));
        let elem = q.node(
            K_DO_REASSIGN.get(),
            vec![q.node(
                K_LET_ID_DECL_NO_BINDERS.get(),
                vec![
                    q.node(K_LET_ID.get(), vec![x]),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.atom(":="),
                    raw(&y),
                ],
            )],
        );
        let kind = dec.kind();
        let k = dm::do_fn(0, move |m, _| {
            Ok(
                crate::elab_decl::do_::basic::elab_do_elem(m, t(elem.clone()), dec.clone(), true)?
                    .into_obj(),
            )
        });
        return elab_do_id_decl(m, y, LOption::some(t(ty)), t(rhs), k.into_obj(), kind);
    }
    // `(doReassignArrow| $pat:term $[: $t?]? ← $rhs $[| $otherwise? $(rest?)?]?)`
    if !is_kind(&d, &K_DO_PAT_DECL) {
        return throw_unsupported_syntax();
    }
    let Ok(t_q) = opt_type(&arg(&d, 1)) else {
        return throw_unsupported_syntax();
    };
    let (pat, rhs, tail) = (arg(&d, 0), arg(&d, 3), arg(&d, 4));
    let (otherwise_none, rest_none) =
        if slean_init::core_data::init::meta::defs::syntax_is_none(&tail) {
            (true, true)
        } else if matches_null(&tail, 3) {
            (
                false,
                slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(&tail, 2))
                    .get()
                    .is_none(),
            )
        } else {
            return throw_unsupported_syntax();
        };
    if !(otherwise_none && rest_none) {
        return crate::elab_decl::do_::basic::throw_error(
            m,
            text("reassignment with `|` (i.e., \"else clause\") is not supported"),
        );
    }
    let n = mk_fresh_user_name(m, name_of(&["__x"]))?;
    let y = slean_init::core_data::init::meta::defs::mk_ident_from(&pat, n, false);
    // `(doElem| $pat:term := $y)`
    let q = Q::of_core(dm::core_ctx(m));
    let elem = q.node(
        K_DO_REASSIGN.get(),
        vec![q.node(
            K_LET_PAT_DECL.get(),
            vec![pat, q.null(vec![]), q.null(vec![]), q.atom(":="), raw(&y)],
        )],
    );
    let kind = dec.kind();
    let k = dm::do_fn(0, move |m, _| {
        Ok(
            crate::elab_decl::do_::basic::elab_do_elem(m, t(elem.clone()), dec.clone(), true)?
                .into_obj(),
        )
    });
    elab_do_id_decl(
        m,
        y,
        LOption::from_option(t_q.map(t)),
        t(rhs),
        k.into_obj(),
        kind,
    )
}

static K_DO_ERASED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doErased"]));
static K_DO_ERASED_ARROW: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doErasedArrow"]));

/// `elabDoErased`: `erased $[mut]? x $[: t]? := e`, a verification-only `let`.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doErased",
    decl = "Lean.Elab.Do.elabDoErased",
    lean_src = "Lean/Elab/BuiltinDo/Let.lean:198"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoErased", boxed)]
pub fn elab_do_erased(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // version-diff 4.35..4.36 (V4_36): v4.36 writes the `erased` quotations in category `doElem`
    // instead of `doErased`, matching the same node kind.
    use lean_types::lean::elab::builtin_do::r#let::LetOrReassignApi;
    // `(doElem| erased%$tk $[mut%$mutTk?]? $x:ident $[: $t?]? := $e)`
    let s = raw(&stx);
    if !is_kind(&s, &K_DO_ERASED) {
        return throw_unsupported_syntax();
    }
    let tk = arg(&s, 0);
    let Ok(mut_tk_q) = optional(&arg(&s, 1), 1, 0) else {
        return throw_unsupported_syntax();
    };
    let d = arg(&s, 2);
    let x = arg(&arg(&d, 0), 0);
    if !(is_kind(&d, &K_LET_ID_DECL_NO_BINDERS)
        && is_kind(&arg(&d, 0), &K_LET_ID)
        && is_kind(&x, &K_IDENT)
        && matches_null(&arg(&d, 1), 0))
    {
        return throw_unsupported_syntax();
    }
    let Ok(t_q) = opt_type(&arg(&d, 2)) else {
        return throw_unsupported_syntax();
    };
    // `(letDecl| $x:ident $[: $t?]? := $e)`
    let q = Q::of_core(dm::core_ctx(m));
    let decl = q.node(
        K_LET_DECL.get(),
        vec![q_let_id_decl(&q, x, t_q, arg(&d, 4))],
    );
    let lr = LetOrReassign::r#let(LOption::from_option(mut_tk_q), true);
    elab_do_let_or_reassign(m, let_config(false), lr, t(decl), tk, dec)
}

/// `expandDoErasedArrow`: `erased $[mut]? x $[: t]? ← rhs` is
/// `do let y $[: t]? ← rhs; erased $[mut]? x := y`.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.doErasedArrow",
    decl = "Lean.Elab.Do.expandDoErasedArrow",
    lean_src = "Lean/Elab/BuiltinDo/Let.lean:202"
)]
#[lean_obj::lean_export("Lean.Elab.Do.expandDoErasedArrow", boxed)]
pub fn expand_do_erased_arrow(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    // version-diff 4.35..4.36 (V4_36): v4.36 writes the `erased` quotations in category `doElem`
    // instead of `doErased`, matching the same node kind.
    use lean_types::init::prelude::{ExceptionApi, ResultApi};
    type MR = lean_types::init::prelude::Result<
        lean_types::init::prelude::Exception,
        lean_types::init::prelude::State,
        Syntax,
    >;
    let unsupported = |st| {
        MR::error(
            lean_types::init::prelude::Exception::unsupported_syntax(),
            st,
        )
    };
    // `(doElem| erased%$tk $[mut%$mutTk?]? $x:ident $[: $t?]? ← $rhs)`
    if !is_kind(&stx, &K_DO_ERASED_ARROW) {
        return unsupported(st);
    }
    let tk = arg(&stx, 0);
    let Ok(mut_tk_q) = optional(&arg(&stx, 1), 1, 0) else {
        return unsupported(st);
    };
    let d = arg(&stx, 2);
    let x = arg(&d, 0);
    if !(is_kind(&d, &K_DO_ID_DECL) && is_kind(&x, &K_IDENT)) {
        return unsupported(st);
    }
    let Ok(t_q) = opt_type(&arg(&d, 1)) else {
        return unsupported(st);
    };
    let rhs = arg(&d, 3);
    let q = Q::of_macro(ctx);
    // `mkIdentFrom x (← MonadQuotation.addMacroScope `__x)`
    let y_name = {
        use lean_types::init::prelude::ContextApi as _;
        slean_init::core_data::init::prelude::add_macro_scope(
            ctx.quot_context().clone(),
            name_of(&["__x"]),
            ctx.curr_macro_scope().clone(),
        )
    };
    let y = raw(&slean_init::core_data::init::meta::defs::mk_ident_from(
        &x, y_name, false,
    ));
    let config = || q.node(K_LET_CONFIG.get(), vec![q.null(vec![])]);
    // `(doElem| let $y:ident $[: $t?]? ← $rhs)`
    let let_elem = q.node(
        K_DO_LET_ARROW.get(),
        vec![
            q.atom("let"),
            q.null(vec![]),
            config(),
            q.node(
                K_DO_ID_DECL.get(),
                vec![y.clone(), q_opt_type(&q, t_q), q.atom("←"), rhs],
            ),
        ],
    );
    // `(doElem| erased%$tk $[mut%$mutTk?]? $x:ident := $y)`
    let erased_elem = q.node(
        K_DO_ERASED.get(),
        vec![
            tk_atom(&tk, "erased"),
            q.null(mut_tk_q.iter().map(|t| tk_atom(t, "mut")).collect()),
            q.node(
                K_LET_ID_DECL_NO_BINDERS.get(),
                vec![
                    q.node(K_LET_ID.get(), vec![x]),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.atom(":="),
                    y,
                ],
            ),
        ],
    );
    // `(doElem| do $letElem:doElem; $erasedElem:doElem)`
    let seq = q.node(
        K_DO_SEQ_INDENT.get(),
        vec![q.null(vec![
            q.node(
                K_DO_SEQ_ITEM.get(),
                vec![let_elem, q.null(vec![q.atom(";")])],
            ),
            q.node(K_DO_SEQ_ITEM.get(), vec![erased_elem, q.null(vec![])]),
        ])],
    );
    MR::ok(q.node(K_DO_NESTED.get(), vec![q.atom("do"), seq]), st)
}
