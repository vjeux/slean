//! Port of Lean v4.36.0's `src/Lean/Meta/Check.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API, its checker: `check` (`checkAux` with its
//! `ExprStructEq` cache), `checkApp`, `checkProj` and `isTypeCorrect` (`rw` checks every motive
//! with it). The error-message builders (`throwAppTypeMismatch`, `throwLetTypeMismatchMessage`,
//! `mkHasTypeButIsExpectedMsg`, `addPPExplicitToExposeDiff`) stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::meta::transform::ExprStructEq;
use lean_obj::Nat;
use lean_types::init::meta_types::TransparencyMode;
use slean_leanobj::fx::FxHashSet;

crate::static_name! {
    C_CHECK = "Meta.check";
}

fn thrown<T>(r: MetaResult<lean_obj::Obj>) -> MetaResult<T> {
    match r {
        Err(e) => Err(e),
        Ok(_) => unreachable!("a throw returned"),
    }
}

/// `ensureType e`: `discard <| getLevel e`.
fn ensure_type(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<()> {
    crate::meta::infer_type::get_level(m, e)?;
    Ok(())
}

/// `checkConstant constName us`.
fn check_constant(m: &mut MetaM<'_>, c: &Name, us: &List<Level>) -> MetaResult<()> {
    let cinfo = crate::meta::imports::get_const_val_ref(m, &c)?;
    use lean_types::lean::declaration::ConstantValApi as _;
    if us.len() != cinfo.level_params().len() {
        return thrown(
            crate::meta::infer_type::exports::throw_incorrect_number_of_levels_obj(
                m,
                c.clone(),
                us.clone(),
            ),
        );
    }
    Ok(())
}

/// `getFunctionDomain f`: the domain and binder info of `f`'s type, reduced in default
/// transparency.
fn get_function_domain(
    m: &mut MetaM<'_>,
    f: &Expr,
) -> MetaResult<(Expr, lean_types::lean::expr::BinderInfo)> {
    use crate::meta::basic::MetaOps as _;
    let f_type = m.infer_type(f.clone())?;
    let f_type = m.whnf_d(f_type)?;
    match f_type.view() {
        ExprView::ForallE {
            binder_type,
            binder_info,
            ..
        } => Ok((binder_type.clone(), binder_info)),
        _ => crate::meta::infer_type::throw_function_expected(m, f),
    }
}

/// `checkApp f a`.
pub fn check_app(m: &mut MetaM<'_>, f: &Expr, a: &Expr) -> MetaResult<()> {
    let f_type = m.infer_type(f.clone())?;
    let f_type = m.whnf(f_type)?;
    match f_type.view() {
        ExprView::ForallE { binder_type, .. } => {
            let a_type = m.infer_type(a.clone())?;
            if !m.is_def_eq(binder_type.clone(), a_type)? {
                return thrown(crate::meta::check::exports::throw_app_type_mismatch(
                    m,
                    f.clone(),
                    a.clone(),
                ));
            }
            Ok(())
        }
        _ => thrown(
            crate::meta::infer_type::exports::throw_function_expected_obj(
                m,
                Expr::app(f.clone(), a.clone()),
            ),
        ),
    }
}

/// `checkProj structName idx e`.
pub fn check_proj(m: &mut MetaM<'_>, struct_name: &Name, idx: &Nat, e: &Expr) -> MetaResult<()> {
    let ty = m.infer_type(e.clone())?;
    let struct_type = m.whnf(ty)?;
    let p = Expr::proj(struct_name.clone(), idx.clone(), e.clone());
    let proj_type = m.infer_type(p.clone())?;
    // `if (← isProp structType) && !(← isProp projType)`: both actions run first.
    let a = crate::meta::infer_type::is_prop(m, &struct_type)?;
    let b = crate::meta::infer_type::is_prop(m, &proj_type)?;
    if a && !b {
        return crate::meta::imports::throw_error_meta(
            m,
            m!(
                "invalid projection",
                crate::core::rt::message::indent_expr(&p),
                "\nfrom type",
                crate::core::rt::message::indent_expr(&struct_type)
            ),
        );
    }
    Ok(())
}

struct Checker {
    cache: FxHashSet<ExprStructEq>,
}

impl Checker {
    fn check(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<()> {
        let key = ExprStructEq(e.clone());
        if self.cache.contains(&key) {
            return Ok(());
        }
        match e.view() {
            ExprView::ForallE { .. } => self.check_forall(m, e)?,
            ExprView::Lam { .. } | ExprView::LetE { .. } => self.check_lambda_let(m, e)?,
            ExprView::Const { decl_name, us } => check_constant(m, decl_name, us)?,
            ExprView::App { r#fn, arg } => {
                self.check(m, r#fn)?;
                self.check(m, arg)?;
                check_app(m, r#fn, arg)?;
            }
            ExprView::Mdata { expr, .. } => self.check(m, expr)?,
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                self.check(m, r#struct)?;
                check_proj(m, type_name, idx, r#struct)?;
            }
            _ => {}
        }
        self.cache.insert(key);
        Ok(())
    }

    fn check_lambda_let(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<()> {
        crate::meta::abstract_nested_proofs::lambda_let_telescope(m, e, |m, xs, b| {
            for x in xs {
                let decl = m.get_fvar_local_decl(x)?;
                match decl.view() {
                    LocalDeclView::Cdecl { r#type, .. } => {
                        let t = r#type.clone();
                        ensure_type(m, &t)?;
                        self.check(m, &t)?;
                    }
                    LocalDeclView::Ldecl { r#type, value, .. } => {
                        let (t, v) = (r#type.clone(), value.clone());
                        ensure_type(m, &t)?;
                        self.check(m, &t)?;
                        let v_type = m.infer_type(v.clone())?;
                        if !m.is_def_eq(t, v_type)? {
                            return thrown(exports::throw_let_type_mismatch_message(
                                m,
                                x.fvar_id().clone(),
                            ));
                        }
                        self.check(m, &v)?;
                    }
                    _ => unreachable!("LocalDecl: a constructor"),
                }
            }
            self.check(m, &b)
        })
    }

    fn check_forall(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<()> {
        m.forall_telescope(e.clone(), false, |m, xs, b| {
            for x in xs {
                let decl = m.get_fvar_local_decl(x)?;
                use crate::meta::basic::LocalDeclExt as _;
                let t = decl.type_().clone();
                ensure_type(m, &t)?;
                self.check(m, &t)?;
            }
            ensure_type(m, &b)?;
            self.check(m, &b)
        })
    }
}

/// `check e transparency`.
pub fn check(m: &mut MetaM<'_>, e: &Expr, transparency: TransparencyMode) -> MetaResult<()> {
    let cls = C_CHECK.get().clone();
    let e2 = e.clone();
    crate::core::rt::trace::with_trace_node(
        m,
        &cls,
        crate::core::rt::trace::default_trace_result,
        move |_, _| Ok(m!(e2.clone())),
        |m| {
            let r = m.with_transparency(transparency, |m| {
                let mut c = Checker {
                    cache: FxHashSet::default(),
                };
                c.check(m, e)
            });
            match r {
                Ok(()) => Ok(()),
                Err(ex) => {
                    // `catch ex => trace[Meta.check] ex.toMessageData; throw ex` (the handler
                    // only sees what `Core.tryCatch` hands it).
                    if crate::meta::meta_basic::caught(&ex) {
                        if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), C_CHECK.get())
                        {
                            let msg =
                                crate::core::rt::imports::exception_to_message_data(ex.clone());
                            crate::core::rt::trace::add_trace(m, C_CHECK.get(), msg)?;
                        }
                    }
                    Err(ex)
                }
            }
        },
        true,
        "",
    )
}

/// `isTypeCorrect e`.
pub fn is_type_correct(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match check(m, e, TransparencyMode::All) {
        Ok(()) => Ok(true),
        Err(ex) if crate::meta::meta_basic::caught(&ex) => Ok(false),
        Err(ex) => Err(ex),
    }
}

/// `throwAppTypeMismatch f a`. The argument is "last" only when it also appears among `f`'s
/// arguments, so the wording cannot mislead. The message explains the mismatch with
/// mkHasTypeButIsExpectedMsg when `f`'s domain and `a`'s type can be computed, and otherwise
/// shows the application with explicit arguments.
pub fn throw_app_type_mismatch<T>(m: &mut MetaM<'_>, f: &Expr, a: &Expr) -> MetaResult<T> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::expr::BinderInfo;
    let is_last = crate::data::vocab::expr::get_app_args(f.clone())
        .iter()
        .any(|x| x == a);
    let arg_desc = if is_last {
        crate::m!(
            "last",
            crate::data::vocab::message_format::indent_expr_port(a.clone()),
            "\nargument "
        )
    } else {
        crate::m!(
            "argument",
            crate::data::vocab::message_format::indent_expr_port(a.clone()),
            "\n"
        )
    };
    let e = Expr::app(f.clone(), a.clone());
    let arg_desc2 = arg_desc.clone();
    let e2 = e.clone();
    let msg = lean_obj::except::try_catch(
        m,
        |m| {
            let (expected_type, binfo) = get_function_domain(m, f)?;
            let e = if binfo != BinderInfo::Default {
                crate::data::vocab::expr3::set_app_pp_explicit(e.clone())
            } else {
                e.clone()
            };
            let a_type = m.infer_type(a.clone())?;
            let trailing = crate::m!(
                "in the application",
                crate::data::vocab::message_format::indent_expr_port(e.clone())
            );
            let has_type_but_is_expected = mk_has_type_but_is_expected_msg(
                m,
                a_type,
                expected_type,
                lean_types::Option::from_option(Some(trailing)),
                &lean_obj::LArray::from_vec(vec![e]),
            )?;
            Ok(crate::m!(
                "Application type mismatch: The ",
                arg_desc.clone(),
                has_type_but_is_expected
            ))
        },
        |_, _| {
            let e = crate::data::vocab::expr3::set_app_pp_explicit(e2);
            Ok(crate::m!(
                "Application type mismatch: The ",
                arg_desc2,
                "is not of the expected type in the application",
                crate::data::vocab::message_format::indent_expr_port(e)
            ))
        },
    )?;
    crate::meta::imports::throw_error_meta(m, msg)
}

crate::static_name! {
    N_PP_ALL = "pp.all";
    N_PP_EXPLICIT = "pp.explicit";
    N_PP_SORRY_SOURCE = "pp.sorrySource";
    N_OF_NAT_OF_NAT_DIFF = "OfNat.ofNat";
    N_SORRY_AX_DIFF = "sorryAx";
    N_DIAGNOSTICS_OPT = "diagnostics";
}

fn s2m(s: &str) -> crate::core::rt::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
}

fn compose(
    a: crate::core::rt::message::MessageData,
    b: crate::core::rt::message::MessageData,
) -> crate::core::rt::message::MessageData {
    use lean_types::lean::message::MessageDataApi as _;
    crate::core::rt::message::MessageData::compose(a, b)
}

/// `has type{indentExpr g}\nbut is expected to have type{indentExpr e}{trailing}`, `trailing`
/// being `"\n" ++ t` or nothing.
fn has_type_simple_msg(
    g: &Expr,
    e: &Expr,
    trailing: &Option<crate::core::rt::message::MessageData>,
) -> crate::core::rt::message::MessageData {
    let trailing = match trailing {
        Some(t) => compose(s2m("\n"), t.clone()),
        None => crate::lean_globals::lean::message::NIL.get().clone(),
    };
    let msg = compose(
        s2m("has type"),
        crate::data::vocab::message_format::indent_expr_port(g.clone()),
    );
    let msg = compose(msg, s2m("\nbut is expected to have type"));
    let msg = compose(
        msg,
        crate::data::vocab::message_format::indent_expr_port(e.clone()),
    );
    compose(msg, trailing)
}

/// `mkHasTypeButIsExpectedMsg._lam_0 config givenType expectedType trailing?`: the lazy message's
/// body, at the caller's configuration. When the types' types are defeq (guarded), the exposed
/// types follow "has type"/"but is expected to have type"; otherwise their sorts follow too. Any
/// non-runtime exception falls back to the first form. Then the unfolded-axioms note.
pub fn mk_has_type_lam_0(
    m: &mut MetaM<'_>,
    config: lean_obj::Obj,
    given: lean_obj::Obj,
    expected: lean_obj::Obj,
    trailing: &lean_obj::Obj,
) -> MetaResult<lean_obj::Obj> {
    use lean_obj::Value as _;
    let given = Expr::from_obj(given);
    let expected = Expr::from_obj(expected);
    let trailing: Option<crate::core::rt::message::MessageData> =
        lean_types::Option::<crate::core::rt::message::MessageData>::cast_ref(trailing)
            .get()
            .cloned();
    let body = |m: &mut MetaM<'_>| -> MetaResult<lean_obj::Obj> {
        let (g0, e0, tr0) = (given.clone(), expected.clone(), trailing.clone());
        let msg = lean_obj::except::try_catch(
            m,
            |m| {
                let gt = m.infer_type(given.clone())?;
                let et = m.infer_type(expected.clone())?;
                if crate::meta::meta_basic::is_expr_def_eq_guarded(m, gt.clone(), et.clone())? {
                    let (g, e) =
                        add_pp_explicit_to_expose_diff(m, given.clone(), expected.clone())?;
                    return Ok(has_type_simple_msg(&g, &e, &trailing));
                }
                let (g, e) = add_pp_explicit_to_expose_diff(m, given.clone(), expected.clone())?;
                let (gt, et) = add_pp_explicit_to_expose_diff(m, gt, et)?;
                let tr = match &trailing {
                    None => {
                        crate::data::vocab::message_inline::inline_expr_trailing(et, Nat::small(30))
                    }
                    Some(t) => compose(
                        crate::data::vocab::message_inline::inline_expr(et, Nat::small(30)),
                        t.clone(),
                    ),
                };
                let msg = compose(
                    s2m("has type"),
                    crate::data::vocab::message_format::indent_expr_port(g),
                );
                let msg = compose(msg, s2m("\nof sort"));
                let msg = compose(
                    msg,
                    crate::data::vocab::message_inline::inline_expr(gt, Nat::small(30)),
                );
                let msg = compose(msg, s2m("but is expected to have type"));
                let msg = compose(msg, crate::data::vocab::message_format::indent_expr_port(e));
                let msg = compose(msg, s2m("\nof sort"));
                Ok(compose(msg, tr))
            },
            |m, _| {
                let (g, e) = add_pp_explicit_to_expose_diff(m, g0, e0)?;
                Ok(has_type_simple_msg(&g, &e, &tr0))
            },
        )?;
        let note = mk_unfold_axioms_note(m, &given, &expected)?;
        Ok(compose(msg, note).into_obj())
    };

    {
        let config = lean_types::lean::meta::basic::Config::from_obj(config);
        crate::meta::imports::with_config(m, config, body)
    }
}

/// `mkHasTypeButIsExpectedMsg givenType expectedType trailing? trailingExprs`: a
/// `MessageData.ofLazyM` over the expressions and the body above at the current configuration
/// (`pap` of its boxed form, as the compiled code builds it).
pub fn mk_has_type_but_is_expected_msg(
    m: &mut MetaM<'_>,
    given: Expr,
    expected: Expr,
    trailing: lean_types::Option<crate::core::rt::message::MessageData>,
    trailing_exprs: &lean_obj::LArray<Expr>,
) -> MetaResult<crate::core::rt::message::MessageData> {
    use lean_obj::Value as _;
    lean_obj::import! {
        pap fn lam_0(
            config: lean_obj::Obj,
            given: Expr,
            expected: Expr,
            trailing: lean_types::Option<crate::core::rt::message::MessageData>,
        ) -> lean_obj::closure::Closure =
            "l_Lean_Meta_mkHasTypeButIsExpectedMsg___redArg___lam__0___boxed" / 9;
    }
    let mut es = lean_obj::LArray::new()
        .push(given.clone())
        .push(expected.clone());
    for x in trailing_exprs.iter() {
        es = es.push(x.clone());
    }
    let config = m.config_ref().clone().into_obj();
    let f = lam_0(config, given, expected, trailing).into_obj();
    Ok(crate::meta::basic_misc::message_data_of_lazy_m(f, es))
}

/// `mkUnfoldAxiomsNote givenType expectedType`: in a module, the definitions that a
/// diagnostics-on `isDefEq givenType expectedType` (observed, its state kept) newly counted as
/// unfolded axioms (their definitions not exposed), as a note; the diagnostics are put back.
pub fn mk_unfold_axioms_note(
    m: &mut MetaM<'_>,
    given_type: &Expr,
    expected_type: &Expr,
) -> MetaResult<crate::core::rt::message::MessageData> {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    use lean_types::lean::meta::basic::{DiagnosticsApi as _, StateApi as _};
    let env = m.env();
    if !crate::env::environment::header(&env).is_module() {
        return Ok(crate::lean_globals::lean::message::NIL.get().clone());
    }
    let orig_diag = m.with_state(|s: &lean_types::lean::meta::basic::State| s.diag().clone());
    let r = (|| -> MetaResult<Option<crate::core::rt::message::MessageData>> {
        let (g, e) = (given_type.clone(), expected_type.clone());
        // `observing`: a non-runtime exception is kept as the (ignored) result.
        lean_obj::except::try_catch(
            m,
            |m| {
                crate::meta::synth_instance::with_options_unrestricted_meta(
                    m,
                    |o| {
                        crate::core::rt::imports::options_set_bool(
                            o,
                            N_DIAGNOSTICS_OPT.get().clone(),
                            true,
                        )
                    },
                    &|m| {
                        crate::meta::whnf_shadow::rerun_with_diagnostics(|| {
                            m.is_def_eq(g.clone(), e.clone())
                        })
                    },
                )
                .map(drop)
            },
            |_, _| Ok(()),
        )?;
        let diag = m.with_state(|s: &lean_types::lean::meta::basic::State| s.diag().clone());
        let orig_counter = orig_diag.unfold_axiom_counter().clone();
        let entries: Vec<(Name, Nat)> = slean_rt::containers::phash_map::raw::foldl(
            diag.unfold_axiom_counter(),
            Vec::new(),
            |mut acc, k, v| {
                acc.push((Name::from_obj(k.clone()), Nat::from_obj(v.clone())));
                acc
            },
        );
        // `toList` conses each entry in fold order: the list runs backwards.
        let mut blocked: Vec<crate::core::rt::message::MessageData> = Vec::new();
        for (n, count) in entries.into_iter().rev() {
            use slean_rt::containers::PersistentHashMapExt as _;
            let orig: lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Nat> =
                lean_obj::Value::from_obj(orig_counter.clone());
            let before = orig.find(&n).cloned().unwrap_or_else(|| Nat::small(0));
            let count = count.sub(&before);
            let is_defn = matches!(
                crate::core::original_const_kind::get_original_const_kind_q(env.clone(), n.clone())
                    .get()
                    .map(|k| k.get()),
                Some(lean_types::lean::environment::ConstantKind::Defn)
            );
            if count > Nat::small(0) && is_defn {
                blocked.push(m!(
                    crate::data::vocab::message_format::of_const_name_port(n, false),
                    " ↦ ",
                    count.to_string()
                ));
            }
        }
        if blocked.is_empty() {
            return Ok(None);
        }
        let line = crate::data::vocab::message::message_of_format(
            <lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::line(),
        );
        let joined = crate::data::vocab::message::message_join_sep(
            lean_types::List::from_vec(blocked),
            line,
        );
        Ok(Some(crate::data::vocab::message::message_note(m!(
            "The following definitions were not unfolded because their definition is not exposed:",
            crate::data::vocab::message::indent_d(joined)
        ))))
    })();
    m.state()
        .update(|s: lean_types::lean::meta::basic::State| s.with_diag(orig_diag));
    Ok(r?.unwrap_or_else(|| crate::lean_globals::lean::message::NIL.get().clone()))
}

/// `DeclarationLocation`'s derived `DecidableEq` (module, then the range's positions).
fn decl_location_eq(
    a: &lean_types::lean::data::declaration_range::DeclarationLocation,
    b: &lean_types::lean::data::declaration_range::DeclarationLocation,
) -> bool {
    use lean_types::lean::data::declaration_range::{
        DeclarationLocationApi as _, DeclarationRangeApi as _,
    };
    use lean_types::lean::data::position::PositionApi as _;
    let pos_eq = |p: &lean_types::lean::data::position::Position,
                  q: &lean_types::lean::data::position::Position| {
        p.line() == q.line() && p.column() == q.column()
    };
    let (ra, rb) = (a.range(), b.range());
    a.module() == b.module()
        && pos_eq(ra.pos(), rb.pos())
        && ra.char_utf16() == rb.char_utf16()
        && pos_eq(ra.end_pos(), rb.end_pos())
        && ra.end_char_utf16() == rb.end_char_utf16()
}

/// `addPPExplicitToExposeDiff a b`: `a` and `b` with pretty-printer options exposing where they
/// differ, unless `pp.all` or `pp.explicit` is set; metavariable assignments and traces made on
/// the way do not leak (`withoutModifyingState`, the trace state put back).
pub fn add_pp_explicit_to_expose_diff(
    m: &mut MetaM<'_>,
    a: Expr,
    b: Expr,
) -> MetaResult<(Expr, Expr)> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::core_m::StateApi as _;
    let opts = m.inner().options().clone();
    if crate::data::data::options::get_bool(&opts, N_PP_ALL.get(), false)
        || crate::data::data::options::get_bool(&opts, N_PP_EXPLICIT.get(), false)
    {
        return Ok((a, b));
    }
    let saved = crate::meta::basic_state::save_state(m)?;
    let r = (|| {
        // From v4.36 the traces `visit` adds are dropped (`traceState` saved and set back); v4.35
        // and earlier keep them (spec 036 FR5).
        let trace_state = Some(
            m.inner()
                .with_state(|s: &lean_types::lean::core_m::State| s.trace_state().clone()),
        );
        let a = m.instantiate_mvars(a);
        let b = m.instantiate_mvars(b);
        let r = expose_diff_visit(m, a, b)?;
        if let Some(trace_state) = trace_state {
            m.inner_mut()
                .state()
                .update(|s| s.with_trace_state(trace_state));
        }
        Ok(r)
    })();
    crate::meta::basic_state::saved_state_restore(m, &saved)?;
    r
}

/// `addPPExplicitToExposeDiff.visit a b`: any non-runtime exception gives `(a, b)` back.
fn expose_diff_visit(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<(Expr, Expr)> {
    let (a0, b0) = (a.clone(), b.clone());
    lean_obj::except::try_catch(m, |m| expose_diff_visit_core(m, a, b), |_, _| Ok((a0, b0)))
}

fn expose_diff_visit_core(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<(Expr, Expr)> {
    match (a.view(), b.view()) {
        (ExprView::Mdata { expr: a1, .. }, _) => {
            let (a1, b) = expose_diff_visit(m, a1.clone(), b.clone())?;
            Ok((
                crate::data::vocab::expr_odb::more_entries::update_mdata_bang_impl(a.clone(), a1),
                b,
            ))
        }
        (_, ExprView::Mdata { expr: b1, .. }) => {
            let (a, b1) = expose_diff_visit(m, a.clone(), b1.clone())?;
            Ok((
                a,
                crate::data::vocab::expr_odb::more_entries::update_mdata_bang_impl(b.clone(), b1),
            ))
        }
        (ExprView::Const { decl_name: nm, .. }, ExprView::Const { decl_name: nm2, .. }) => {
            if nm != nm2 {
                Ok((a.clone(), b.clone()))
            } else {
                Ok((
                    crate::data::vocab::expr3::set_pp_universes(a.clone(), true),
                    crate::data::vocab::expr3::set_pp_universes(b.clone(), true),
                ))
            }
        }
        (
            ExprView::Proj {
                idx: i,
                r#struct: a1,
                ..
            },
            ExprView::Proj {
                idx: j,
                r#struct: b1,
                ..
            },
        ) => {
            if i != j {
                return Ok((a.clone(), b.clone()));
            }
            let (a1, b1) = expose_diff_visit(m, a1.clone(), b1.clone())?;
            Ok((
                crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(a.clone(), a1),
                crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(b.clone(), b1),
            ))
        }
        (ExprView::App { .. }, ExprView::App { .. }) => expose_diff_app(m, a.clone(), b.clone()),
        (
            ExprView::ForallE {
                binder_name: na,
                binder_type: ta,
                body: ba,
                binder_info: bia,
            },
            ExprView::ForallE {
                binder_name: nb,
                binder_type: tb,
                body: bb,
                binder_info: bib,
            },
        ) => {
            let (na, ta, ba, nb, tb, bb) = (
                na.clone(),
                ta.clone(),
                ba.clone(),
                nb.clone(),
                tb.clone(),
                bb.clone(),
            );
            if !m.is_def_eq(ta.clone(), tb.clone())? {
                let (ta, tb) = expose_diff_visit(m, ta, tb)?;
                let a = Expr::forall_e(na, ta, ba, bia);
                let b = Expr::forall_e(nb, tb, bb, bib);
                return Ok((
                    crate::data::vocab::expr3::set_pp_pi_binder_types(a, true),
                    crate::data::vocab::expr3::set_pp_pi_binder_types(b, true),
                ));
            }
            m.with_local_decl(
                na.clone(),
                lean_types::lean::expr::BinderInfo::Default,
                ta.clone(),
                |m, arg| {
                    let (ba2, bb2) = expose_diff_visit(
                        m,
                        slean_leanobj::instantiate::instantiate1(&ba, &arg),
                        slean_leanobj::instantiate::instantiate1(&bb, &arg),
                    )?;
                    let xs = lean_obj::LArray::new().push(arg);
                    Ok((
                        Expr::forall_e(na, ta, slean_leanobj::abstract_::abstract_(&ba2, &xs), bia),
                        Expr::forall_e(nb, tb, slean_leanobj::abstract_::abstract_(&bb2, &xs), bib),
                    ))
                },
            )
        }
        (
            ExprView::Lam {
                binder_name: na,
                binder_type: ta,
                body: ba,
                binder_info: bia,
            },
            ExprView::Lam {
                binder_name: nb,
                binder_type: tb,
                body: bb,
                binder_info: bib,
            },
        ) => {
            let (na, ta, ba, nb, tb, bb) = (
                na.clone(),
                ta.clone(),
                ba.clone(),
                nb.clone(),
                tb.clone(),
                bb.clone(),
            );
            if !m.is_def_eq(ta.clone(), tb.clone())? {
                let (ta, tb) = expose_diff_visit(m, ta, tb)?;
                let a = Expr::lam(na, ta, ba, bia);
                let b = Expr::lam(nb, tb, bb, bib);
                return Ok((
                    crate::data::vocab::expr3::set_pp_fun_binder_types(a, true),
                    crate::data::vocab::expr3::set_pp_fun_binder_types(b, true),
                ));
            }
            m.with_local_decl(
                na.clone(),
                lean_types::lean::expr::BinderInfo::Default,
                ta.clone(),
                |m, arg| {
                    let (ba2, bb2) = expose_diff_visit(
                        m,
                        slean_leanobj::instantiate::instantiate1(&ba, &arg),
                        slean_leanobj::instantiate::instantiate1(&bb, &arg),
                    )?;
                    let xs = lean_obj::LArray::new().push(arg);
                    Ok((
                        Expr::lam(na, ta, slean_leanobj::abstract_::abstract_(&ba2, &xs), bia),
                        Expr::lam(nb, tb, slean_leanobj::abstract_::abstract_(&bb2, &xs), bib),
                    ))
                },
            )
        }
        _ => Ok((a.clone(), b.clone())),
    }
}

/// `visit`'s application case: the first differing explicit argument (else implicit one) is
/// visited, after `isDefEq` on every argument (for its assignments); the special cases of
/// `OfNat.ofNat` types and labeled `sorry`s from different places.
fn expose_diff_app(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<(Expr, Expr)> {
    use lean_types::lean::meta::sorry::SorryLabelViewApi as _;
    let a_args: Vec<Expr> = a.get_app_args().iter().cloned().collect();
    let b_args: Vec<Expr> = b.get_app_args().iter().cloned().collect();
    if a_args.len() != b_args.len() {
        return Ok((a, b));
    }
    if crate::data::vocab::expr::get_app_fn_prime(&a).is_mvar()
        || crate::data::vocab::expr::get_app_fn_prime(&b).is_mvar()
    {
        return Ok((a, b));
    }
    let a_fn = a.get_app_fn().clone();
    let b_fn = b.get_app_fn().clone();
    if !m.is_def_eq(a_fn.clone(), b_fn.clone())? {
        let (fa, fb) = expose_diff_visit(m, a_fn, b_fn)?;
        let fa = a_args.iter().fold(fa, |f, x| Expr::app(f, x.clone()));
        let fb = b_args.iter().fold(fb, |f, x| Expr::app(f, x.clone()));
        return Ok((fa, fb));
    }
    let mut as_ = a_args;
    let mut bs = b_args;
    let mut a_fn_type = m.infer_type(a_fn.clone())?;
    let mut b_fn_type = m.infer_type(b_fn.clone())?;
    let mut first_explicit_diff: Option<usize> = None;
    let mut first_implicit_diff: Option<usize> = None;
    for i in 0..as_.len() {
        if !a_fn_type.is_forall() {
            a_fn_type =
                m.with_transparency(TransparencyMode::All, |m| m.whnf(a_fn_type.clone()))?;
        }
        if !b_fn_type.is_forall() {
            b_fn_type =
                m.with_transparency(TransparencyMode::All, |m| m.whnf(b_fn_type.clone()))?;
        }
        let (abody, abi) = match a_fn_type.view() {
            ExprView::ForallE {
                body, binder_info, ..
            } => (body.clone(), binder_info),
            _ => return Ok((a, b)),
        };
        let (bbody, bbi) = match b_fn_type.view() {
            ExprView::ForallE {
                body, binder_info, ..
            } => (body.clone(), binder_info),
            _ => return Ok((a, b)),
        };
        a_fn_type = slean_leanobj::instantiate::instantiate1(&abody, &as_[i]);
        b_fn_type = slean_leanobj::instantiate::instantiate1(&bbody, &bs[i]);
        if !m.is_def_eq(as_[i].clone(), bs[i].clone())? {
            let explicit = |bi: lean_types::lean::expr::BinderInfo| {
                matches!(bi, lean_types::lean::expr::BinderInfo::Default)
            };
            if explicit(abi) && explicit(bbi) {
                first_explicit_diff = first_explicit_diff.or(Some(i));
            } else {
                first_implicit_diff = first_implicit_diff.or(Some(i));
            }
        }
    }
    let fn_q: Option<Name> = match (a_fn.view(), b_fn.view()) {
        (ExprView::Const { decl_name: ca, .. }, ExprView::Const { decl_name: cb, .. }) => {
            if ca == cb { Some(ca.clone()) } else { None }
        }
        _ => None,
    };
    if fn_q.as_ref() == Some(N_OF_NAT_OF_NAT_DIFF.get())
        && as_.len() >= 3
        && first_implicit_diff == Some(0)
    {
        return Ok((
            crate::data::vocab::expr3::set_pp_numeric_types(a, true),
            crate::data::vocab::expr3::set_pp_numeric_types(b, true),
        ));
    }
    if fn_q.as_ref() == Some(N_SORRY_AX_DIFF.get()) {
        if let Some(la) = crate::meta::sorry::exports::is_labeled_sorry_q(&a)
            .get()
            .cloned()
        {
            if let Some(lb) = crate::meta::sorry::exports::is_labeled_sorry_q(&b)
                .get()
                .cloned()
            {
                let (ma, mb) = (la.module_q().get().cloned(), lb.module_q().get().cloned());
                let same = match (&ma, &mb) {
                    (None, None) => true,
                    (Some(x), Some(y)) => decl_location_eq(x, y),
                    _ => false,
                };
                if !same {
                    let set = |e: Expr| {
                        crate::data::data::kv_map::expr_set_option(
                            e,
                            N_PP_SORRY_SOURCE.get().clone(),
                            ::lean_obj::retype(
                                crate::lean_globals::lean::data::kv_map::INST_VALUE_BOOL
                                    .get()
                                    .clone(),
                            ),
                            ::lean_obj::retype(lean_types::Boxed::new(true)),
                        )
                    };
                    return Ok((set(a), set(b)));
                }
            }
        }
    }
    if let Some(i) = first_explicit_diff.or(first_implicit_diff) {
        let (ai, bi) = expose_diff_visit(m, as_[i].clone(), bs[i].clone())?;
        as_[i] = ai;
        bs[i] = bi;
    }
    let a = as_.iter().fold(a_fn, |f, x| Expr::app(f, x.clone()));
    let b = bs.iter().fold(b_fn, |f, x| Expr::app(f, x.clone()));
    if first_explicit_diff.is_some() {
        Ok((a, b))
    } else {
        Ok((
            crate::data::vocab::expr3::set_pp_explicit(a, true),
            crate::data::vocab::expr3::set_pp_explicit(b, true),
        ))
    }
}

/// `checkWithKernel e`: the kernel type checker on `e` with its metavariables instantiated, in the
/// current environment and local context; a kernel error is thrown with its message.
/// (`instantiateExprMVars` and `instantiateMVars` run the same `lean_instantiate_expr_mvars`;
/// the latter only skips it for a term without metavariables, which it returns unchanged.)
pub fn check_with_kernel(m: &mut MetaM<'_>, e: Expr) -> MetaResult<()> {
    let e = m.instantiate_mvars(e);
    let lctx = m.lctx().clone();
    let r = lean_types::externs::lean::environment::check(m.env(), lctx, e.clone());
    match r.view() {
        lean_types::init::prelude::ExceptView::Ok { .. } => Ok(()),
        lean_types::init::prelude::ExceptView::Error { a0 } => {
            let opts = {
                use crate::core::rt::core_m::CoreOps as _;
                m.inner().options().clone()
            };
            let msg = crate::data::vocab::message_format::kernel_exception_to_message_data(
                a0.clone(),
                opts,
            );
            crate::meta::imports::throw_error_meta(
                m,
                m!(
                    "kernel type checker failed at",
                    crate::core::rt::message::indent_expr(&e),
                    "\nwith error message\n",
                    msg
                ),
            )
        }
        _ => unreachable!("Except: not an Except"),
    }
}

/// The compiled entries.
pub mod exports {

    /// `throwLetTypeMismatchMessage fvarId`: the `let` (or `have`, when nondependent) value's type
    /// against the declared type, with `addPPExplicitToExposeDiff`; Lean's `unreachable!` when the
    /// free variable is not a local definition.
    #[lean_obj::lean_export("Lean.Meta.throwLetTypeMismatchMessage", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn throw_let_type_mismatch_message(
        m: &mut MetaM<'_>,
        fvar_id: lean_types::lean::expr::FVarId,
    ) -> MetaResult<lean_obj::Obj> {
        use lean_types::lean::local_context::LocalDeclView;
        let decl = crate::meta::meta_basic::lctx_find(m.lctx(), &fvar_id).cloned();
        if let Some(decl) = decl
            && let LocalDeclView::Ldecl {
                r#type,
                value,
                nondep,
                ..
            } = decl.view()
        {
            let (t, v, nondep) = (r#type.clone(), value.clone(), nondep);
            let v_type = m.infer_type(v.clone())?;
            let (v_type, t) = super::add_pp_explicit_to_expose_diff(m, v_type, t)?;
            let kind = if nondep { "have" } else { "let" };
            return crate::meta::imports::throw_error_meta(
                m,
                m!(
                    "invalid ",
                    kind,
                    " declaration, term",
                    crate::core::rt::message::indent_expr(&v),
                    "\nhas type",
                    crate::core::rt::message::indent_expr(&v_type),
                    "\nbut is expected to have type",
                    crate::core::rt::message::indent_expr(&t)
                ),
            );
        }
        use lean_types::init::prelude::InhabitedApi as _;
        let _: Nat = lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
            lean_obj::LString::new(
                "PANIC at Lean.Meta.throwLetTypeMismatchMessage Lean.Meta.Check:199:9: unreachable code has been reached",
            ),
        );
        Err(
            crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                .get()
                .default()
                .clone(),
        )
    }

    /// `checkWithKernel e`.
    #[lean_obj::lean_export("Lean.Meta.checkWithKernel", boxed)]
    pub fn check_with_kernel(m: &mut MetaM<'_>, e: Expr) -> MetaResult<()> {
        super::check_with_kernel(m, e)
    }

    #[lean_obj::lean_export("Lean.Meta.mkHasTypeButIsExpectedMsg._redArg._lam_0", via = "Lean.Meta.MetaM", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn mk_has_type_lam_0(
        m: &mut MetaM<'_>,
        config: lean_obj::Obj,
        given: lean_obj::Obj,
        expected: lean_obj::Obj,
        trailing: &lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        super::mk_has_type_lam_0(m, config, given, expected, trailing)
    }
    #[lean_obj::lean_export("Lean.Meta.mkHasTypeButIsExpectedMsg", boxed, red_arg(x0, x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn mk_has_type_but_is_expected_msg(
        m: &mut MetaM<'_>,
        given: Expr,
        expected: Expr,
        trailing: lean_types::Option<crate::core::rt::message::MessageData>,
        trailing_exprs: &lean_obj::LArray<Expr>,
    ) -> MetaResult<crate::core::rt::message::MessageData> {
        super::mk_has_type_but_is_expected_msg(m, given, expected, trailing, trailing_exprs)
    }

    #[lean_obj::lean_export("Lean.Meta.mkUnfoldAxiomsNote", boxed)]
    pub fn mk_unfold_axioms_note(
        m: &mut MetaM<'_>,
        given_type: Expr,
        expected_type: Expr,
    ) -> MetaResult<crate::core::rt::message::MessageData> {
        super::mk_unfold_axioms_note(m, &given_type, &expected_type)
    }

    #[lean_obj::lean_export("Lean.Meta.addPPExplicitToExposeDiff", boxed)]
    pub fn add_pp_explicit_to_expose_diff(
        m: &mut MetaM<'_>,
        a: Expr,
        b: Expr,
    ) -> MetaResult<lean_types::Prod<Expr, Expr>> {
        let (a, b) = super::add_pp_explicit_to_expose_diff(m, a, b)?;
        Ok(lean_types::Prod::new(a, b))
    }

    #[lean_obj::lean_export("Lean.Meta.throwAppTypeMismatch", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn throw_app_type_mismatch(
        m: &mut MetaM<'_>,
        f: Expr,
        a: Expr,
    ) -> MetaResult<lean_obj::Obj> {
        super::throw_app_type_mismatch(m, &f, &a)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Check.0.Lean.Meta.ensureType", boxed)]
    pub fn ensure_type(m: &mut MetaM<'_>, e: Expr) -> MetaResult<()> {
        super::ensure_type(m, &e)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Check.0.Lean.Meta.checkConstant", boxed)]
    pub fn check_constant(m: &mut MetaM<'_>, c: Name, us: List<Level>) -> MetaResult<()> {
        super::check_constant(m, &c, &us)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Check.0.Lean.Meta.getFunctionDomain", boxed)]
    pub fn get_function_domain(
        m: &mut MetaM<'_>,
        f: Expr,
    ) -> MetaResult<lean_types::Prod<Expr, lean_types::Boxed<lean_types::lean::expr::BinderInfo>>>
    {
        let (d, bi) = super::get_function_domain(m, &f)?;
        Ok(lean_types::Prod::new(d, lean_types::Boxed::new(bi)))
    }
    use super::*;

    /// `Lean.Meta.check`.
    #[lean_obj::lean_export("Lean.Meta.check", boxed, repr(x1 = u8))]
    pub fn check(m: &mut MetaM<'_>, e: Expr, transparency: TransparencyMode) -> MetaResult<()> {
        super::check(m, &e, transparency)
    }

    /// `Lean.Meta.isTypeCorrect`.
    #[lean_obj::lean_export("Lean.Meta.isTypeCorrect", boxed)]
    pub fn is_type_correct(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_type_correct(m, &e)
    }

    /// `Lean.Meta.checkApp`.
    #[lean_obj::lean_export("Lean.Meta.checkApp", boxed)]
    pub fn check_app(m: &mut MetaM<'_>, f: Expr, a: Expr) -> MetaResult<()> {
        super::check_app(m, &f, &a)
    }

    /// `Lean.Meta.checkProj`.
    #[lean_obj::lean_export("Lean.Meta.checkProj", boxed)]
    pub fn check_proj(m: &mut MetaM<'_>, struct_name: Name, idx: Nat, e: Expr) -> MetaResult<()> {
        super::check_proj(m, &struct_name, &idx, &e)
    }
}
