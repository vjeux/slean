//! Port of Lean v4.37.0's `src/Lean/Elab/Inductive.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the `inductive` command's helpers on the safe API (inductive families, binder names,
//! constructor argument reordering).
//! The `@[builtin_inductive_elab]` descriptors are built here (spec 002 FR16) from `import!` paps
//! of their ported lambdas (closures stored in an attribute); their registration
//! (startup code) is compiler-ir's.

use crate::elab_decl::term;
use crate::elab_decl::util::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::OptionApi as _;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::attributes::AttributeApi as _;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;

/// `isInductiveFamily numParams indFVar`: the type former has indices.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Inductive.0.Lean.Elab.Command.isInductiveFamily",
    boxed
)]
pub fn is_inductive_family(m: &mut TermM<'_>, num_params: Nat, ind_f_var: Expr) -> R<bool> {
    let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), ind_f_var)?;
    let (_, xs, _) = term::forall_telescope_reducing_ctx(m.inner_mut(), ty, false, false)?;
    Ok(xs.len() > nat_usize(&num_params))
}

/// `getArrowBinderNames type`: the binder names of the type's arrows.
#[lean_obj::lean_export("_private.Lean.Elab.Inductive.0.Lean.Elab.Command.getArrowBinderNames")]
pub fn get_arrow_binder_names(ty: Expr) -> LArray<Name> {
    get_arrow_binder_names_go(ty, LArray::new())
}

/// `getArrowBinderNames.go type acc`.
#[lean_obj::lean_export("_private.Lean.Elab.Inductive.0.Lean.Elab.Command.getArrowBinderNames.go")]
pub fn get_arrow_binder_names_go(ty: Expr, acc: LArray<Name>) -> LArray<Name> {
    let mut ty = ty;
    let mut acc = acc;
    loop {
        match ty.view() {
            ExprView::ForallE {
                binder_name, body, ..
            } => {
                acc = acc.push(binder_name.clone());
                ty = body.clone();
            }
            ExprView::Mdata { expr, .. } => ty = expr.clone(),
            _ => return acc,
        }
    }
}

/// `replaceArrowBinderNames type newNames`: the binder names with macro scopes replaced by the
/// new ones.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Inductive.0.Lean.Elab.Command.replaceArrowBinderNames",
    boxed
)]
pub fn replace_arrow_binder_names(ty: Expr, new_names: &LArray<Name>) -> Expr {
    replace_arrow_binder_names_go(new_names, ty, &nat(0))
}

/// `replaceArrowBinderNames.go type i`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Inductive.0.Lean.Elab.Command.replaceArrowBinderNames.go",
    boxed
)]
pub fn replace_arrow_binder_names_go(new_names: &LArray<Name>, ty: Expr, i: &Nat) -> Expr {
    let idx = nat_usize(i);
    let Some(new_name) = new_names.get(idx).cloned() else {
        return ty;
    };
    match ty.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let bi = binder_info as u8;
            let b = replace_arrow_binder_names_go(new_names, body.clone(), &nat(idx + 1));
            let n = if slean_init::core_data::init::prelude::name_has_macro_scopes(binder_name) {
                new_name
            } else {
                binder_name.clone()
            };
            crate::data::vocab::expr::mk_forall(
                n,
                lean_types::lean::expr::BinderInfo::from_repr(bi),
                binder_type.clone(),
                b,
            )
        }
        _ => ty,
    }
}

/// `reorderCtorArgs ctorType`: the longest prefix of the result's arguments that are implicit
/// auto-bound constructor arguments (each depending only on the earlier ones) moved to the front.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Inductive.0.Lean.Elab.Command.reorderCtorArgs",
    boxed
)]
pub fn reorder_ctor_args(m: &mut MetaM<'_>, ctor_type: Expr) -> R<Expr> {
    let (ctx, as_, ty) = term::forall_telescope_reducing_ctx(m, ctor_type.clone(), false, false)?;
    m.with_ctx(&ctx, |m| {
        let bs = crate::data::vocab::expr::get_app_args(ty.clone());
        let mut as_: Vec<Expr> = as_.iter().cloned().collect();
        let mut bs_prefix: Vec<Expr> = Vec::new();
        for b in bs.iter() {
            if !(matches!(b.view(), ExprView::Fvar { .. })
                && as_.iter().any(|a| slean_leanobj::expr_eq::expr_eqv(a, b)))
            {
                break;
            }
            let local_decl = term::get_fvar_local_decl(m, b)?;
            if (crate::data::vocab::local_context::binder_info(&local_decl) as u8)
                == lean_types::lean::expr::BinderInfo::Default as u8
            {
                break;
            }
            if !slean_init::core_data::init::prelude::name_has_macro_scopes(
                &crate::data::vocab::local_context::user_name(&local_decl),
            ) {
                break;
            }
            // `localDeclDependsOnPred localDecl (as.contains ·.fvarId!)`, on the state's
            // metavariable context (`crate::meta::depends_on`).
            let pf = |id: &lean_types::lean::expr::FVarId| {
                as_.iter()
                    .any(|p| name_eq(crate::data::vocab::expr::fvar_id_bang(p).name(), id.name()))
            };
            if crate::meta::depends_on::find_local_decl_depends_on(m, &local_decl, &pf, true) {
                break;
            }
            bs_prefix.push(b.clone());
            // `as.erase b`: the first occurrence removed.
            if let Some(pos) = as_
                .iter()
                .position(|a| slean_leanobj::expr_eq::expr_eqv(a, b))
            {
                as_.remove(pos);
            }
        }
        if bs_prefix.is_empty() {
            return Ok(ctor_type);
        }
        let n_prefix = bs_prefix.len();
        let mut xs = bs_prefix;
        xs.extend(as_);
        let r = crate::meta::binding::exports::mk_forall_fvars(
            m,
            &LArray::from_vec(xs),
            ty.clone(),
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )?;
        let c = crate::data::vocab::expr::get_app_fn(&ty);
        let c_ty = crate::meta::infer_type::exports::infer_type_imp(m, c)?;
        let c_ty = term::instantiate_mvars(m, c_ty);
        let binder_names = get_arrow_binder_names(c_ty);
        let names: Vec<Name> = binder_names.iter().take(n_prefix).cloned().collect();
        Ok(replace_arrow_binder_names(r, &LArray::from_vec(names)))
    })
}

static_names! {
    ELAB_INDUCTIVE = "Elab.inductive";
}

/// `elabCtors indFVars params r`: the constructors of one type of the block elaborated.
#[lean_obj::lean_export("_private.Lean.Elab.Inductive.0.Lean.Elab.Command.elabCtors", boxed)]
pub fn elab_ctors(
    m: &mut TermM<'_>,
    ind_f_vars: LArray<Expr>,
    params: LArray<Expr>,
    r: lean_types::lean::elab::mutual_inductive::ElabHeaderResult,
) -> R<lean_types::List<lean_types::lean::declaration::Constructor>> {
    use lean_types::ListApi;
    use lean_types::lean::elab::mutual_inductive::{
        ElabHeaderResultApi, InductiveViewApi, PreElabHeaderResultApi,
    };
    let view = r.to_pre_elab_header_result().view_().clone();
    let rf = view.r#ref().clone();
    term::with_ref(m, &rf, move |m| {
        let params2 = params.clone();
        crate::elab_decl::mutual_inductive::with_explicit_to_implicit_core(m, &params2, move |m| {
            let ind_f_var = r.ind_f_var().clone();
            let ind_family = is_inductive_family(m, nat(params.len()), ind_f_var.clone())?;
            let mut out = Vec::new();
            for ctor_view in view.ctors().iter() {
                use lean_types::lean::elab::mutual_inductive::CtorViewApi;
                let private = crate::core::private_name::is_private_name(ctor_view.decl_name());
                let (cv, ps, fvs, fv) = (
                    ctor_view.clone(),
                    params.clone(),
                    ind_f_vars.clone(),
                    ind_f_var.clone(),
                );
                let c = term::without_exporting_when(m, private, move |m| {
                    elab_ctor(m, &cv, &ps, &fvs, &fv, ind_family)
                })?;
                out.push(c);
            }
            Ok(lean_types::List::from_vec(out))
        })
    })
}

/// The body of `elabCtors`' `mapM` for one constructor view.
fn elab_ctor(
    m: &mut TermM<'_>,
    ctor_view: &lean_types::lean::elab::mutual_inductive::CtorView,
    params: &LArray<Expr>,
    ind_f_vars: &LArray<Expr>,
    ind_f_var: &Expr,
    ind_family: bool,
) -> R<lean_types::lean::declaration::Constructor> {
    use lean_types::ProdApi;
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    let p = crate::elab_decl::mutual_inductive::elab_param_info_updates(
        m,
        params,
        &args(ctor_view.binders()),
        &|_, _| Ok(true),
        |m, r, msg| throw_error_at(m, r, msg),
    )?;
    let (binders, overrides) = (p.fst().clone(), p.snd().clone());
    let (cv, ps, fvs, fv) = (
        ctor_view.clone(),
        params.clone(),
        ind_f_vars.clone(),
        ind_f_var.clone(),
    );
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let ctor_params =
                LArray::<Expr>::from_obj(args.into_iter().next().expect("the binders"));
            elab_ctor_body(m, &cv, &ps, &fvs, &fv, ind_family, &overrides, ctor_params)
                .map(|c| c.into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    let (inner, _scope_inner) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            crate::elab::binders::elab_binders(m, binders.clone(), k.clone().into_obj())
                .map_err(|e| e.into_obj())
        });
    let r = crate::elab::term::term_elab_m::with_auto_bound_implicit(m, inner.into_obj())?;
    Ok(lean_types::lean::declaration::Constructor::from_obj(r))
}

/// The `Term.elabBinders` continuation of `elabCtors`: the constructor's type elaborated, its
/// auto-bound implicits and remaining metavariables abstracted, its arguments reordered.
#[allow(clippy::too_many_arguments)]
fn elab_ctor_body(
    m: &mut TermM<'_>,
    ctor_view: &lean_types::lean::elab::mutual_inductive::CtorView,
    params: &LArray<Expr>,
    ind_f_vars: &LArray<Expr>,
    ind_f_var: &Expr,
    ind_family: bool,
    overrides: &Obj,
    ctor_params: LArray<Expr>,
) -> R<lean_types::lean::declaration::Constructor> {
    use lean_types::ProdApi;
    use lean_types::lean::declaration::{Constructor, ConstructorApi};
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    use slean_rt::containers::hash_map::HashMapExt;
    let rf = ctor_view.r#ref().clone();
    term::with_ref(m, &rf, |m| {
        let decl_name = ctor_view.decl_name().clone();
        let ty = match ctor_view.type_q().get().cloned() {
            None => {
                if ind_family {
                    let msg = crate::m!(
                        "Missing resulting type for constructor `",
                        decl_name.clone(),
                        "`: Its resulting type must be specified because it is part of an inductive family declaration"
                    );
                    return throw_error(m, msg);
                }
                crate::data::vocab::expr::mk_app_n(ind_f_var.clone(), params)
            }
            Some(ctor_type) => {
                let ty = crate::elab::term::term_elab_m::elab_type(m, ctor_type.clone())?;
                let (dn, t2) = (decl_name.clone(), ty.clone());
                trace(m, ELAB_INDUCTIVE.get(), move || {
                    crate::m!("elabType ", dn, " : ", t2)
                })?;
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
                    m,
                    lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(0),
                    false,
                )?;
                let ty = term::instantiate_mvars(m.inner_mut(), ty);
                let ty = check_param_occs(m.inner_mut(), ind_f_vars.clone(), params.clone(), ty)?;
                let (dn, t2) = (decl_name.clone(), ty.clone());
                trace(m, ELAB_INDUCTIVE.get(), move || {
                    crate::m!("checkParamOccs ", dn, " : ", t2)
                })?;
                let (ctx, _, resulting_type) =
                    term::forall_telescope_reducing_ctx(m.inner_mut(), ty.clone(), false, false)?;
                term::with_meta_ctx(m, &ctx, |m| -> R<()> {
                    if !slean_leanobj::expr_eq::expr_eqv(
                        &crate::data::vocab::expr::get_app_fn(&resulting_type),
                        ind_f_var,
                    ) {
                        throw_unexpected_resulting_type_mismatch(
                            m,
                            resulting_type.clone(),
                            ind_f_var.clone(),
                            decl_name.clone(),
                            &ctor_type,
                        )?;
                    }
                    if !crate::meta::infer_type::exports::is_type(
                        m.inner_mut(),
                        resulting_type.clone(),
                    )? {
                        throw_unexpected_resulting_type_not_type(
                            m,
                            resulting_type,
                            decl_name.clone(),
                            &ctor_type,
                        )?;
                    }
                    Ok(())
                })?;
                ty
            }
        };
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
        let pos =
            slean_init::core_data::init::prelude::syntax_get_tail_pos_q(ctor_view.decl_id(), true);
        let ctor_params =
            crate::elab::term::term_elab_m::add_auto_bound_implicits(m, &ctor_params, pos)?;
        let cps = ctor_params.clone();
        let (except, _scope_except) = crate::elab::scoped::scoped_fn(1, move |args| {
            let id = lean_types::lean::expr::MVarId::from_obj(
                args.into_iter().next().expect("a metavariable"),
            );
            let r = cps.iter().any(|p| match p.view() {
                ExprView::Mvar { mvar_id } => name_eq(mvar_id.name(), id.name()),
                _ => false,
            });
            Obj::boxed(r as usize)
        });
        let ty2 = term::instantiate_mvars(m.inner_mut(), ty.clone());
        let extra_ctor_params = crate::elab::term::term_elab_m::collect_unassigned_mvars(
            m,
            ty2,
            LArray::new(),
            except.into_obj(),
        )?;
        let ecp = extra_ctor_params.clone();
        trace(m, ELAB_INDUCTIVE.get(), move || {
            let ms: Vec<lean_types::lean::message::MessageData> = ecp
                .iter()
                .map(|x| crate::data::vocab::message_format::of_expr_port(x.clone()))
                .collect();
            cat(
                text("extraCtorParams: "),
                crate::data::vocab::message::message_of_list(lean_types::ListApi::from_vec(ms)),
            )
        })?;
        let all: Vec<Expr> = extra_ctor_params
            .iter()
            .chain(ctor_params.iter())
            .cloned()
            .collect();
        let ty = crate::meta::binding::exports::mk_forall_fvars(
            m.inner_mut(),
            &LArray::from_vec(all),
            ty,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )?;
        let ty = reorder_ctor_args(m.inner_mut(), ty)?;
        let ty = crate::meta::binding::exports::mk_forall_fvars(
            m.inner_mut(),
            params,
            ty,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )?;
        let map = lean_types::lean_std::data::hash_map::basic::HashMap::<
            Expr,
            lean_types::Prod<
                lean_types::init::prelude::Syntax,
                lean_types::Boxed<lean_types::lean::expr::BinderInfo>,
            >,
        >::from_obj(overrides.clone());
        let infos: Vec<lean_types::Option<lean_types::Boxed<lean_types::lean::expr::BinderInfo>>> =
            params
                .iter()
                .map(|p| match map.get(p) {
                    Some(v) => lean_types::Option::some(v.snd().clone()),
                    None => lean_types::Option::none(),
                })
                .collect();
        let ty = crate::data::vocab::expr2::update_forall_binder_infos(
            ty,
            &lean_types::ListApi::from_vec(infos),
        );
        let (dn, t2) = (decl_name.clone(), ty.clone());
        trace(m, ELAB_INDUCTIVE.get(), move || crate::m!(dn, " : ", t2))?;
        Ok(Constructor::mk(decl_name, ty))
    })
}

static_names! {
    PARSER_COMMAND_CLASS_INDUCTIVE = "Lean.Parser.Command.classInductive";
    PARSER_TERM_BY_TACTIC = "Lean.Parser.Term.byTactic";
    CLASS_ATTR_NAME = "class";
}

/// A coerced string literal as a message (`MessageData.ofFormat (.text s)`).
fn fmt_msg(s: &str) -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(s)))
}

/// `inductiveSyntaxToView modifiers decl isCoinductive`: the view of an `inductive` (or
/// `class inductive`, coinductive predicate) declaration: header, constructors, computed fields,
/// deriving clauses and `monotonicity_by`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Inductive.0.Lean.Elab.Command.inductiveSyntaxToView",
    boxed
)]
pub fn inductive_syntax_to_view(
    m: &mut TermM<'_>,
    modifiers: lean_types::lean::elab::decl_modifiers::Modifiers,
    decl: lean_types::init::prelude::Syntax,
    is_coinductive: bool,
) -> R<lean_types::lean::elab::mutual_inductive::InductiveView> {
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    use lean_types::lean::elab::decl_modifiers::{ExpandDeclIdResultApi, ModifiersApi};
    use lean_types::lean::elab::mutual_inductive::{InductiveView, InductiveViewApi};
    let is_class = is_of_kind(&decl, PARSER_COMMAND_CLASS_INDUCTIVE.get());
    let modifiers = if is_class {
        crate::elab::decl_modifiers::modifiers_add_first_attr(
            modifiers,
            lean_types::lean::elab::attributes::Attribute::mk(
                lean_types::lean::attributes::AttributeKind::Global,
                CLASS_ATTR_NAME.get().clone(),
                lean_types::init::prelude::Syntax::missing(),
                lean_types::Option::none(),
            ),
        )
    } else {
        modifiers
    };
    let p = crate::elab::decl_util::expand_opt_decl_sig(&arg(&decl, 2));
    let (binders, type_q) = (p.fst().clone(), p.snd().clone());
    let decl_id = arg(&decl, 1);
    let ns = m.inner().inner().ctx().to_cold().curr_namespace().clone();
    let level_names = crate::elab::term::term_elab_m::get_level_names(m)?;
    let r = crate::elab::term::elab_term::expand_decl_id(m, ns, level_names, &decl_id, &modifiers)?;
    let (name, decl_name, level_names, doc_string_q) = (
        r.short_name().clone(),
        r.decl_name().clone(),
        r.level_names().clone(),
        r.doc_string_q().clone(),
    );
    let is_exporting = !crate::core::private_name::is_private_name(&decl_name);
    term::with_exporting(m, is_exporting, move |m| -> R<InductiveView> {
        let (modifiers, decl, decl_id) = (modifiers.clone(), decl.clone(), decl_id.clone());
        let (binders, type_q) = (binders.clone(), type_q.clone());
        let (name, decl_name, level_names, doc_string_q) = (
            name.clone(),
            decl_name.clone(),
            level_names.clone(),
            doc_string_q.clone(),
        );
        let is_meta = crate::elab::decl_modifiers::modifiers_is_meta(&modifiers);
        if is_meta {
            let dn = decl_name.clone();
            term::meta_modify_env(m.inner_mut(), move |env| {
                crate::compiler_ir::compiler::meta_attr::mark_meta(env, dn)
            });
        }
        crate::meta::declaration_range::add_declaration_ranges_for_builtin_meta(
            m.inner_mut(),
            decl_name.clone(),
            lean_types::init::prelude::TSyntax::from_obj(lean_obj::Value::into_obj(
                modifiers.stx().clone(),
            )),
            decl.clone(),
        )?;
        if slean_init::core_data::init::prelude::name_has_macro_scopes(&decl_name) && is_coinductive
        {
            return throw_error(
                m,
                text("Coinductive predicates are not allowed inside of macro scopes"),
            );
        }
        let mut ctors = Vec::new();
        for ctor in args(&arg(&decl, 4)).iter() {
            let (c, mods, dn) = (ctor.clone(), modifiers.clone(), decl_name.clone());
            let v = term::with_ref(m, ctor, move |m| {
                inductive_ctor_view(m, c, &mods, &dn, is_coinductive, is_meta)
            })?;
            ctors.push(v);
        }
        let cf_args: Vec<lean_types::init::prelude::Syntax> =
            match slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(&decl, 5)).get()
            {
                Some(s) => args(&arg(s, 1)).iter().cloned().collect(),
                None => Vec::new(),
            };
        let mut computed_fields = Vec::new();
        for cf in cf_args {
            use lean_types::lean::elab::mutual_inductive::{
                ComputedFieldView, ComputedFieldViewApi,
            };
            let c = cf.clone();
            let v = term::with_ref(m, &cf, move |_| -> R<ComputedFieldView> {
                Ok(ComputedFieldView::mk(
                    c.clone(),
                    arg(&c, 0),
                    get_id(&arg(&c, 1)),
                    lean_types::init::prelude::TSyntax::mk(arg(&c, 3)),
                    lean_types::init::prelude::TSyntax::mk(arg(&c, 4)),
                ))
            })?;
            computed_fields.push(v);
        }
        let classes = crate::tactic::elab::deriving::basic::exports::get_opt_deriving_classes(
            m.inner_mut().inner_mut(),
            arg(&decl, 6),
        )?;
        let monotonicity_q =
            match slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(&decl, 7))
                .get()
                .cloned()
            {
                None => lean_types::Option::none(),
                Some(stx) => {
                    let s2 = stx.clone();
                    let t = term::with_ref(
                        m,
                        &stx,
                        move |m| -> R<lean_types::init::prelude::Syntax> {
                            let rf = m.inner().inner().ctx().r#ref().clone();
                            let info = slean_init::core_data::init::prelude::source_info_from_ref(
                                &rf, false,
                            );
                            Ok(slean_init::core_data::init::prelude::syntax_node2(
                                info.clone(),
                                PARSER_TERM_BY_TACTIC.get().clone(),
                                lean_types::init::prelude::Syntax::atom(
                                    info,
                                    lean_obj::LString::new("by"),
                                ),
                                arg(&s2, 1),
                            ))
                        },
                    )?;
                    lean_types::Option::some(lean_types::init::prelude::TSyntax::mk(t))
                }
            };

        if is_token(&arg(&arg(&decl, 3), 0), ":=") {
            let tk = arg(&decl, 3);
            term::with_ref(m, &arg(&decl, 0), move |m| {
                log_lint_if(
                    m.inner_mut(),
                    crate::lean_globals::lean::linter::deprecated::DEPRECATED
                        .get()
                        .clone(),
                    tk,
                    fmt_msg(
                        "`inductive ... :=` has been deprecated in favor of `inductive ... where`",
                    ),
                )?;
                Ok(())
            })?;
        }
        Ok(InductiveView::mk(
            decl.clone(),
            decl_id,
            modifiers,
            is_class,
            true,
            true,
            name,
            decl_name,
            level_names,
            binders,
            type_q,
            LArray::from_vec(ctors),
            LArray::from_vec(computed_fields),
            classes,
            doc_string_q,
            is_coinductive,
            monotonicity_q,
        ))
    })
}

/// One constructor of `inductiveSyntaxToView`.
fn inductive_ctor_view(
    m: &mut TermM<'_>,
    ctor: lean_types::init::prelude::Syntax,
    modifiers: &lean_types::lean::elab::decl_modifiers::Modifiers,
    decl_name: &Name,
    is_coinductive: bool,
    is_meta: bool,
) -> R<lean_types::lean::elab::mutual_inductive::CtorView> {
    use lean_types::lean::elab::decl_modifiers::ModifiersApi;
    use lean_types::lean::elab::mutual_inductive::{CtorView, CtorViewApi};
    let modifiers_stx = arg(&ctor, 2);
    let mut ctor_modifiers = crate::elab::decl_modifiers::elab_modifiers_term(
        m,
        lean_types::init::prelude::TSyntax::mk(modifiers_stx.clone()),
        false,
    )?;
    if let Some(leading) =
        slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(&ctor, 0))
            .get()
            .cloned()
    {
        if ctor_modifiers.doc_string_q().get().is_some() {
            crate::core::rt::log::log_error_at(m, &leading, fmt_msg("Duplicate doc string"))?;
        }
        ctor_modifiers = ctor_modifiers.with_doc_string_q(lean_types::Option::some(
            lean_types::init::prelude::TSyntax::mk(leading),
        ));
    }
    let ctor_private = crate::elab::decl_modifiers::modifiers_is_private(&ctor_modifiers);
    let struct_private = crate::elab::decl_modifiers::modifiers_is_private(modifiers);
    if ctor_private && struct_private {
        let hint = private_ctor_hint(m, &ctor, &modifiers_stx)?;
        let msg = cat(
            text(
                "Constructor cannot be marked `private` because it is already in a `private` inductive datatype",
            ),
            hint,
        );
        return throw_error(m, msg);
    }
    if ctor_modifiers.is_protected() && struct_private {
        return throw_error(
            m,
            text(
                "Constructor cannot be `protected` because it is in a `private` inductive datatype",
            ),
        );
    }
    if crate::elab::decl_modifiers::modifiers_is_noncomputable(&ctor_modifiers) {
        return throw_error(
            m,
            text("Invalid modifier: Constructors cannot be marked as `noncomputable`"),
        );
    }
    if crate::elab::decl_modifiers::modifiers_is_partial(&ctor_modifiers) {
        return throw_error(
            m,
            text("Invalid modifier: Constructors cannot be marked as `partial`"),
        );
    }
    if ctor_modifiers.is_unsafe() {
        return throw_error(
            m,
            text("Invalid modifier: Constructors cannot be marked as `unsafe`"),
        );
    }
    let ctor_name = crate::data::vocab::syntax::get_id_at(&ctor, &Nat::from_u64(3));
    if slean_init::core_data::init::prelude::name_has_macro_scopes(&ctor_name) && is_coinductive {
        return throw_error(
            m,
            text("Coinductive predicates are not allowed inside of macro scopes"),
        );
    }
    let ctor_name = slean_init::core_data::init::prelude::name_append(decl_name.clone(), ctor_name);
    let cm = ctor_modifiers.clone();
    let ctor_name = term::with_ref(m, &arg(&ctor, 3), move |m| {
        crate::elab::decl_checks::apply_visibility(m, &cm, ctor_name)
    })?;
    let p = crate::elab::decl_util::expand_opt_decl_sig(&arg(&ctor, 4));
    let (binders, type_q) = (p.fst().clone(), p.snd().clone());
    crate::meta::declaration_range::add_declaration_ranges_from_syntax_meta(
        m.inner_mut(),
        ctor_name.clone(),
        &ctor,
        (&arg(&ctor, 3)).clone(),
    )?;
    if is_meta {
        let dn = ctor_name.clone();
        term::meta_modify_env(m.inner_mut(), move |env| {
            crate::compiler_ir::compiler::meta_attr::mark_meta(env, dn)
        });
    }
    Ok(CtorView::mk(
        ctor.clone(),
        ctor_modifiers,
        ctor_name,
        arg(&ctor, 3),
        binders,
        type_q,
    ))
}

/// The hint of `inductiveSyntaxToView` deleting a constructor's `private` modifier.
fn private_ctor_hint(
    m: &mut TermM<'_>,
    ctor: &lean_types::init::prelude::Syntax,
    modifiers_stx: &lean_types::init::prelude::Syntax,
) -> R<lean_types::lean::message::MessageData> {
    use lean_types::init::prelude::{SourceInfoView, Syntax};
    use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi};
    use lean_types::lean::meta::try_this::{
        Suggestion as TrySuggestion, SuggestionApi as TrySuggestionApi, SuggestionText,
        SuggestionTextApi,
    };
    if !matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(modifiers_stx).view(),
        SourceInfoView::Original { .. }
    ) {
        return Ok(crate::lean_globals::lean::message::NIL.get().clone());
    }
    let Some(range) =
        crate::data::vocab::syntax::get_range_with_trailing_q(&arg(modifiers_stx, 2), false)
            .get()
            .cloned()
    else {
        return Ok(crate::lean_globals::lean::message::NIL.get().clone());
    };
    // `ctor.modifyArgs (·[2...4].toArray.modify 0 (·.modifyArgs (·[1...*])))`
    let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, |a| {
        let xs = LArray::<Syntax>::from_obj(a.into_iter().next().expect("the arguments"));
        let mut v: Vec<Syntax> = xs.iter().skip(2).take(2).cloned().collect();
        if let Some(first) = v.first().cloned() {
            let (g, _scope_g) = crate::elab::scoped::scoped_fn(1, |b| {
                let ys = LArray::<Syntax>::from_obj(b.into_iter().next().expect("the arguments"));
                LArray::from_vec(ys.iter().skip(1).cloned().collect::<Vec<_>>()).into_obj()
            });
            v[0] = crate::data::vocab::syntax::node_entries::modify_args(first, g.into_obj());
        }
        LArray::from_vec(v).into_obj()
    });
    let preview = crate::data::vocab::syntax::node_entries::modify_args(ctor.clone(), f.into_obj());
    // kept in the suggestion, run when a client asks: no capture (spec 003 FR13)
    let title = Closure::from_fn_with(Vec::new(), 1, |_caps, _| {
        lean_obj::LString::new("Delete `private` modifier").into_obj()
    });
    let s = Suggestion::mk(
        TrySuggestion::mk(
            SuggestionText::string(lean_obj::LString::new("")),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::some(title.into_obj()),
        ),
        lean_types::Option::some(crate::data::vocab::syntax::of_range(range, true)),
        lean_types::Option::some(preview),
        DiffGranularity::Auto,
    );
    crate::meta::hint::exports::message_data_hint(
        m.inner_mut().inner_mut(),
        fmt_msg("Remove `private` modifier from constructor"),
        &LArray::from_vec(vec![s]),
        lean_types::Option::none(),
        lean_types::Option::none(),
        false,
    )
}

static_names! {
    ERR_INDUCTIVE_PARAM_MISMATCH = "lean.inductiveParamMismatch";
    ERR_INDUCTIVE_PARAM_MISSING = "lean.inductiveParamMissing";
}

/// `elabCtors.checkParamOccs indFVars params ctorType`: each occurrence of a type being defined in
/// `ctorType` gets the declaration's parameters as its leading arguments (a mismatch or a missing
/// parameter is an error).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Inductive.0.Lean.Elab.Command.elabCtors.checkParamOccs",
    boxed
)]
pub fn check_param_occs(
    m: &mut lean_types::monad::MetaM<'_>,
    ind_f_vars: LArray<Expr>,
    params: LArray<Expr>,
    ctor_type: Expr,
) -> R<Expr> {
    use crate::meta::transform::{Step, transform};
    // The `StateT (List Expr)` state: the containing expressions, innermost last.
    let stack = std::cell::RefCell::new(vec![ctor_type.clone()]);
    let mut pre = |m: &mut lean_types::monad::MetaM<'_>, e: &Expr| -> R<Step> {
        let f = crate::data::vocab::expr::get_app_fn(e);
        if !ind_f_vars
            .iter()
            .any(|x| slean_leanobj::expr_eq::expr_eqv(x, &f))
        {
            stack.borrow_mut().push(e.clone());
            return Ok(Step::Continue(None));
        }
        let mut args: Vec<Expr> = crate::data::vocab::expr::get_app_args(e.clone())
            .iter()
            .cloned()
            .collect();
        for i in 0..args.len().min(params.len()) {
            let param = params.get(i).cloned().expect("a parameter");
            let arg = args[i].clone();
            if !crate::meta::meta_basic::exports::is_expr_def_eq(m, param.clone(), arg.clone())? {
                let p = crate::meta::check::exports::add_pp_explicit_to_expose_diff(m, arg, param)?;
                let (arg, param) = (p.fst().clone(), p.snd().clone());
                let msg = crate::m!(
                    "Mismatched inductive type parameter in",
                    crate::data::vocab::message_format::indent_expr_port(e.clone()),
                    "\nThe provided argument",
                    crate::data::vocab::message_format::indent_expr_port(arg),
                    "\nis not definitionally equal to the expected parameter",
                    crate::data::vocab::message_format::indent_expr_port(param.clone())
                );
                let note = crate::m!(
                    "The value of parameter `",
                    param,
                    "` must be fixed throughout the inductive declaration. Consider making this parameter an index if it must vary."
                );
                let msg = cat(msg, crate::data::vocab::message::message_note(note));
                return throw_error(
                    m,
                    crate::data::vocab::message::tag_with_error_name(
                        msg,
                        ERR_INDUCTIVE_PARAM_MISMATCH.get().clone(),
                    ),
                );
            }
            args[i] = param;
        }
        if args.len() < params.len() {
            let expected = crate::data::vocab::expr::mk_app_n(f.clone(), &params);
            let containing = match stack.borrow().last() {
                Some(c) => crate::data::vocab::message_format::of_expr_port(c.clone()),
                None => text("<missing>"),
            };
            let msg = crate::m!(
                "Missing parameter(s) in occurrence of inductive type: In the expression",
                crate::data::vocab::message::indent_d(containing),
                "\nfound",
                crate::data::vocab::message_format::indent_expr_port(e.clone()),
                "\nbut expected all parameters to be specified:",
                crate::data::vocab::message_format::indent_expr_port(expected)
            );
            let note = text(
                "All occurrences of an inductive type in the types of its constructors must specify its fixed parameters. Only indices can be omitted in a partial application of the type constructor.",
            );
            let msg = cat(msg, crate::data::vocab::message::message_note(note));
            return throw_error(
                m,
                crate::data::vocab::message::tag_with_error_name(
                    msg,
                    ERR_INDUCTIVE_PARAM_MISSING.get().clone(),
                ),
            );
        }
        Ok(Step::Done(crate::data::vocab::expr::mk_app_n(
            f,
            &LArray::from_vec(args),
        )))
    };
    let mut post = |_m: &mut lean_types::monad::MetaM<'_>, e: &Expr| -> R<Step> {
        let mut s = stack.borrow_mut();
        if !s.is_empty() {
            s.pop();
        }
        Ok(Step::Done(e.clone()))
    };
    transform(m, &ctor_type, &mut pre, &mut post, false, false)
}

static_names! {
    ERR_CTOR_RESULTING_TYPE_MISMATCH = "lean.ctorResultingTypeMismatch";
}

/// `throwNamedErrorAt ref name msg` in `TermElabM`.
fn throw_named_error_at<T>(
    m: &mut TermM<'_>,
    r: &lean_types::init::prelude::Syntax,
    name: &Name,
    msg: lean_types::lean::message::MessageData,
) -> R<T> {
    let tagged = crate::data::vocab::message::tag_with_error_name(msg, name.clone());
    throw_error_at(m, r, tagged)
}

/// `elabCtors.throwUnexpectedResultingTypeMismatch resultingType indFVar declName ctorType`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Inductive.0.Lean.Elab.Command.elabCtors.throwUnexpectedResultingTypeMismatch",
    boxed
)]
pub fn throw_unexpected_resulting_type_mismatch(
    m: &mut TermM<'_>,
    resulting_type: Expr,
    ind_f_var: Expr,
    decl_name: Name,
    ctor_type: &lean_types::init::prelude::Syntax,
) -> R<()> {
    // rendered with the message, maybe later and elsewhere: the variable is a capture (spec 003 FR13)
    let lazy = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![ind_f_var.clone().into_obj()],
        0,
        |m, caps, _| {
            let fv = Expr::cast_ref(&caps[0]).clone();
            let r = (|| -> R<lean_types::lean::message::MessageData> {
                if let ExprView::Fvar { fvar_id } = fv.view() {
                    let lctx = m.ctx().lctx().clone();
                    if let Some(decl) =
                        crate::data::vocab::local_context::find_q(lctx, fvar_id.clone()).get()
                    {
                        let t = crate::meta::meta_basic::exports::whnf_d(
                            m,
                            crate::data::vocab::local_context::ty(decl),
                        )?;
                        if matches!(t.view(), ExprView::ForallE { .. }) {
                            return Ok(text(" an application of"));
                        }
                    }
                }
                Ok(text(""))
            })();
            r.map(|v| v.into_obj()).map_err(|e| e.into_obj())
        },
    );
    let lazy_app_msg =
        crate::meta::basic_misc::exports::message_data_of_lazy_m(lazy.into_obj(), LArray::new());
    let msg = crate::m!(
        "Unexpected resulting type for constructor `",
        decl_name,
        "`: Expected",
        lazy_app_msg,
        crate::data::vocab::message_format::indent_expr_port(ind_f_var),
        "\nbut found",
        crate::data::vocab::message_format::indent_expr_port(resulting_type)
    );
    throw_named_error_at(m, &ctor_type, ERR_CTOR_RESULTING_TYPE_MISMATCH.get(), msg)
}

/// `elabCtors.throwUnexpectedResultingTypeNotType resultingType declName ctorType`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Inductive.0.Lean.Elab.Command.elabCtors.throwUnexpectedResultingTypeNotType",
    boxed
)]
pub fn throw_unexpected_resulting_type_not_type(
    m: &mut TermM<'_>,
    resulting_type: Expr,
    decl_name: Name,
    ctor_type: &lean_types::init::prelude::Syntax,
) -> R<()> {
    // rendered with the message, maybe later and elsewhere: the type is a capture (spec 003 FR13)
    let lazy = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![resulting_type.clone().into_obj()],
        0,
        |m, caps, _| {
            crate::meta::infer_type::exports::infer_type_imp(m, Expr::cast_ref(&caps[0]).clone())
                .map(|t| crate::data::vocab::message_format::indent_expr_port(t).into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    let lazy_msg =
        crate::meta::basic_misc::exports::message_data_of_lazy_m(lazy.into_obj(), LArray::new());
    let msg = crate::m!(
        "Unexpected resulting type for constructor `",
        decl_name,
        "`: Expected a type, but found",
        crate::data::vocab::message_format::indent_expr_port(resulting_type),
        "\nof type",
        lazy_msg
    );
    throw_named_error_at(m, &ctor_type, ERR_CTOR_RESULTING_TYPE_MISMATCH.get(), msg)
}

lean_obj::import! {
    /// `mkInductiveElabDescr`'s `mkInductiveView`, over `isCoinductive` and the `elabCtors` closure.
    pap fn descr_lam_5_pap(is_coinductive: lean_obj::Obj, elab_ctors: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_mkInductiveElabDescr___lam__5___boxed" / 11;
    /// `mkInductiveElabDescr`'s `elabCtors`.
    pap fn descr_lam_3_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_mkInductiveElabDescr___lam__3___boxed" / 10;
    /// `pure x` in `TermElabM` (`finalizeTermElab`, `InductiveElabStep3.finalize`), over `x`.
    pap fn descr_lam_0_pap(x: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_mkInductiveElabDescr___lam__0___boxed" / 8;
    /// `prefinalize := fun _ _ _ => pure x`, over `x`.
    pap fn descr_lam_1_pap(x: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_mkInductiveElabDescr___lam__1___boxed" / 11;
    /// `pure x` in `StateRefT σ MetaM` (`collectUsedFVars`, `collectExtraHeaderLMVars`), over `x`.
    pap fn descr_lam_2_pap(x: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_mkInductiveElabDescr___lam__2___boxed" / 7;
    /// `checkUniverses := fun _ _ => pure x`, over `x`.
    pap fn descr_lam_4_pap(x: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_mkInductiveElabDescr___lam__4___boxed" / 10;
}

/// The closed terms of `mkInductiveElabDescr` (built once, spec 002 FR16): `elabCtors`, and the
/// `pure ()` defaults of `InductiveElabStep2`'s hooks (`InductiveElabStep3` being the trivial
/// structure of its `finalize`).
static DESCR_ELAB_CTORS: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| descr_lam_3_pap().into_obj());
static DESCR_PURE_TERM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| descr_lam_0_pap(Obj::boxed(0)).into_obj());
static DESCR_PREFINALIZE: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| descr_lam_1_pap(DESCR_PURE_TERM.get().clone()).into_obj());
static DESCR_PURE_META: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| descr_lam_2_pap(Obj::boxed(0)).into_obj());
static DESCR_CHECK_UNIVERSES: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| descr_lam_4_pap(Obj::boxed(0)).into_obj());

/// `mkInductiveElabDescr isCoinductive`: the `inductive` (or `coinductive`) command's
/// descriptor; its view from `inductiveSyntaxToView`, its constructors from `elabCtors`.
#[lean_obj::lean_export("Lean.Elab.Command.mkInductiveElabDescr", boxed)]
pub fn mk_inductive_elab_descr(
    is_coinductive: bool,
) -> lean_types::lean::elab::mutual_inductive::InductiveElabDescr {
    use lean_types::lean::elab::mutual_inductive::{InductiveElabDescr, InductiveElabDescrApi};
    InductiveElabDescr::mk(
        descr_lam_5_pap(
            Obj::boxed(is_coinductive as usize),
            DESCR_ELAB_CTORS.get().clone(),
        )
        .into_obj(),
    )
}

/// `elabInductiveCommand := mkInductiveElabDescr` (`inductive`, `class inductive`).
#[lean_obj::builtin_inductive_elab(
    "Lean.Parser.Command.inductive",
    decl = "Lean.Elab.Command.elabInductiveCommand",
    lean_src = "Lean/Elab/Inductive.lean:346"
)]
#[lean_obj::builtin_inductive_elab(
    "Lean.Parser.Command.classInductive",
    decl = "Lean.Elab.Command.elabInductiveCommand",
    lean_src = "Lean/Elab/Inductive.lean:346",
    ordinal = "1"
)]
#[lean_obj::lean_export(
    "Lean.Elab.Command.elabInductiveCommand",
    module = "Lean.Elab.Inductive"
)]
pub fn elab_inductive_command() -> lean_types::lean::elab::mutual_inductive::InductiveElabDescr {
    mk_inductive_elab_descr(false)
}

/// `elabCoinductiveCommand := mkInductiveElabDescr (isCoinductive := true)`.
#[lean_obj::builtin_inductive_elab(
    "Lean.Parser.Command.coinductive",
    decl = "Lean.Elab.Command.elabCoinductiveCommand",
    lean_src = "Lean/Elab/Inductive.lean:349"
)]
#[lean_obj::lean_export(
    "Lean.Elab.Command.elabCoinductiveCommand",
    module = "Lean.Elab.Inductive"
)]
pub fn elab_coinductive_command() -> lean_types::lean::elab::mutual_inductive::InductiveElabDescr {
    mk_inductive_elab_descr(true)
}

/// The lambdas of `mkInductiveElabDescr` (port entries; the descriptors are their paps).
pub mod descr_entries {
    use super::*;
    use lean_types::lean::elab::mutual_inductive::{
        ElabHeaderResult, ElabHeaderResultApi, InductiveElabStep1, InductiveElabStep1Api,
        InductiveElabStep2, InductiveElabStep2Api,
    };

    /// `mkInductiveView modifiers stx := do return { view := ← inductiveSyntaxToView modifiers
    /// stx isCoinductive, elabCtors }`.
    #[lean_obj::lean_export(
        "Lean.Elab.Command.mkInductiveElabDescr._lam_5",
        via = "Lean.Elab.Term.TermElabM",
        boxed
    )]
    pub fn lam_5(
        m: &mut TermM<'_>,
        is_coinductive: u8,
        elab_ctors: Obj,
        modifiers: Obj,
        stx: Obj,
    ) -> R<Obj> {
        let view = inductive_syntax_to_view(
            m,
            lean_types::lean::elab::decl_modifiers::Modifiers::from_obj(modifiers),
            lean_types::init::prelude::Syntax::from_obj(stx),
            is_coinductive != 0,
        )?;
        Ok(InductiveElabStep1::mk(view, elab_ctors).into_obj())
    }

    /// `elabCtors rs r params := do return { ctors := ← elabCtors (rs.map (·.indFVar)) params r }`.
    #[lean_obj::lean_export(
        "Lean.Elab.Command.mkInductiveElabDescr._lam_3",
        via = "Lean.Elab.Term.TermElabM",
        boxed
    )]
    pub fn lam_3(m: &mut TermM<'_>, rs: Obj, r: Obj, params: Obj) -> R<Obj> {
        let rs = LArray::<ElabHeaderResult>::from_obj(rs);
        let ind_fvars: Vec<Expr> = rs.iter().map(|h| h.ind_f_var().clone()).collect();
        let ctors = elab_ctors(
            m,
            LArray::from_vec(ind_fvars),
            LArray::<Expr>::from_obj(params),
            ElabHeaderResult::from_obj(r),
        )?;
        Ok(InductiveElabStep2::mk(
            ctors,
            DESCR_PURE_META.get().clone(),
            DESCR_PURE_META.get().clone(),
            DESCR_CHECK_UNIVERSES.get().clone(),
            DESCR_PURE_TERM.get().clone(),
            DESCR_PREFINALIZE.get().clone(),
        )
        .into_obj())
    }

    /// `pure x` (`TermElabM`).
    #[lean_obj::lean_export(
        "Lean.Elab.Command.mkInductiveElabDescr._lam_0",
        via = "Lean.Elab.Term.TermElabM",
        boxed
    )]
    pub fn lam_0(_m: &mut TermM<'_>, x: Obj) -> R<Obj> {
        Ok(x)
    }

    /// `fun _ _ _ => pure x` (`TermElabM`).
    #[lean_obj::lean_export(
        "Lean.Elab.Command.mkInductiveElabDescr._lam_1",
        via = "Lean.Elab.Term.TermElabM",
        boxed
    )]
    pub fn lam_1(
        _m: &mut TermM<'_>,
        x: Obj,
        _level_params: &Obj,
        _params: &Obj,
        _replace_ind_fvars: &Obj,
    ) -> R<Obj> {
        Ok(x)
    }

    /// `pure x` (`StateRefT σ MetaM`).
    #[lean_obj::lean_export(
        "Lean.Elab.Command.mkInductiveElabDescr._lam_2",
        via = "Lean.Meta.MetaM",
        boxed
    )]
    pub fn lam_2(_m: &mut MetaM<'_>, x: Obj, _st: &Obj) -> R<Obj> {
        Ok(x)
    }

    /// `fun _ _ => pure x` (`TermElabM`).
    #[lean_obj::lean_export(
        "Lean.Elab.Command.mkInductiveElabDescr._lam_4",
        via = "Lean.Elab.Term.TermElabM",
        boxed
    )]
    pub fn lam_4(_m: &mut TermM<'_>, x: Obj, _num_params: &Obj, _u: &Obj) -> R<Obj> {
        Ok(x)
    }
}
