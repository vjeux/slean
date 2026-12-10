//! Port of Lean v4.36.0's `src/Lean/Meta/Check.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API, its checker: `check` (`checkAux` with its
//! `ExprStructEq` cache), `checkApp`, `checkProj` and `isTypeCorrect` (`rw` checks every motive
//! with it). The error-message builders (`throwAppTypeMismatch`, `throwLetTypeMismatchMessage`,
//! `mkHasTypeButIsExpectedMsg`, `addPPExplicitToExposeDiff`) stay compiled.

#![forbid(unsafe_code)]

use crate::basic::{MetaM, MetaOps};
use crate::imports::MetaResult;
use crate::transform::ExprStructEq;
use lean_calls::lean as lc;
use lean_obj::Nat;
use lean_types::init::meta_types::TransparencyMode;
use slean_core::m;
use slean_core::rt::views::*;
use slean_leanobj::fx::FxHashSet;

slean_core::static_name! {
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
    crate::infer_type::get_level(m, e)?;
    Ok(())
}

/// `checkConstant constName us`.
fn check_constant(m: &mut MetaM<'_>, c: &Name, us: &List<Level>) -> MetaResult<()> {
    let cinfo = lc::meta::infer_type::get_const_val_at_infer_const_type(m, c.clone())?;
    use lean_types::lean::declaration::ConstantValApi as _;
    if us.len() != cinfo.level_params().len() {
        return thrown(lc::meta::infer_type::throw_incorrect_number_of_levels(
            m,
            c.clone(),
            us.clone(),
        ));
    }
    Ok(())
}

/// `getFunctionDomain f`: the domain and binder info of `f`'s type, reduced in default
/// transparency.
fn get_function_domain(
    m: &mut MetaM<'_>,
    f: &Expr,
) -> MetaResult<(Expr, lean_types::lean::expr::BinderInfo)> {
    use crate::basic::MetaOps as _;
    let f_type = m.infer_type(f.clone())?;
    let f_type = m.whnf_d(f_type)?;
    match f_type.view() {
        ExprView::ForallE {
            binder_type,
            binder_info,
            ..
        } => Ok((binder_type.clone(), binder_info)),
        _ => crate::infer_type::throw_function_expected(m, f),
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
                return thrown(lc::meta::check::throw_app_type_mismatch(
                    m,
                    f.clone(),
                    a.clone(),
                ));
            }
            Ok(())
        }
        _ => thrown(lc::meta::infer_type::throw_function_expected(
            m,
            Expr::app(f.clone(), a.clone()),
        )),
    }
}

/// `checkProj structName idx e`.
pub fn check_proj(m: &mut MetaM<'_>, struct_name: &Name, idx: &Nat, e: &Expr) -> MetaResult<()> {
    let ty = m.infer_type(e.clone())?;
    let struct_type = m.whnf(ty)?;
    let p = Expr::proj(struct_name.clone(), idx.clone(), e.clone());
    let proj_type = m.infer_type(p.clone())?;
    // `if (← isProp structType) && !(← isProp projType)`: both actions run first.
    let a = crate::infer_type::is_prop(m, &struct_type)?;
    let b = crate::infer_type::is_prop(m, &proj_type)?;
    if a && !b {
        return crate::imports::throw_error_meta(
            m,
            m!(
                "invalid projection",
                slean_core::rt::message::indent_expr(&p),
                "\nfrom type",
                slean_core::rt::message::indent_expr(&struct_type)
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
        crate::abstract_nested_proofs::lambda_let_telescope(m, e, |m, xs, b| {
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
                            return thrown(lc::meta::check::throw_let_type_mismatch_message(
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
                use crate::basic::LocalDeclExt as _;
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
    slean_core::rt::trace::with_trace_node(
        m,
        &cls,
        slean_core::rt::trace::default_trace_result,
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
                    if crate::meta_basic::caught(&ex) {
                        if slean_core::rt::trace::is_tracing_enabled_for(m.inner(), C_CHECK.get()) {
                            let msg =
                                slean_core::rt::imports::exception_to_message_data(ex.clone());
                            slean_core::rt::trace::add_trace(m, C_CHECK.get(), msg)?;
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
        Err(ex) if crate::meta_basic::caught(&ex) => Ok(false),
        Err(ex) => Err(ex),
    }
}

/// `throwAppTypeMismatch f a`. The argument is "last" only when it also appears among `f`'s
/// arguments, so the wording cannot mislead. The message explains the mismatch with
/// mkHasTypeButIsExpectedMsg when `f`'s domain and `a`'s type can be computed, and otherwise
/// shows the application with explicit arguments.
pub fn throw_app_type_mismatch<T>(m: &mut MetaM<'_>, f: &Expr, a: &Expr) -> MetaResult<T> {
    use crate::basic::MetaOps as _;
    use lean_types::lean::expr::BinderInfo;
    let is_last = lc::expr::get_app_args(f.clone()).iter().any(|x| x == a);
    let arg_desc = if is_last {
        slean_core::m!("last", lc::message::indent_expr(a.clone()), "\nargument ")
    } else {
        slean_core::m!("argument", lc::message::indent_expr(a.clone()), "\n")
    };
    let e = Expr::app(f.clone(), a.clone());
    let arg_desc2 = arg_desc.clone();
    let e2 = e.clone();
    let msg = lean_obj::except::try_catch(
        m,
        |m| {
            let (expected_type, binfo) = get_function_domain(m, f)?;
            let e = if binfo != BinderInfo::Default {
                lc::expr::set_app_pp_explicit(e.clone())
            } else {
                e.clone()
            };
            let a_type = m.infer_type(a.clone())?;
            let trailing =
                slean_core::m!("in the application", lc::message::indent_expr(e.clone()));
            let has_type_but_is_expected = lc::meta::check::mk_has_type_but_is_expected_msg(
                m,
                a_type,
                expected_type,
                lean_types::Option::from_option(Some(trailing)),
                &lean_obj::LArray::from_vec(vec![e]),
            )?;
            Ok(slean_core::m!(
                "Application type mismatch: The ",
                arg_desc.clone(),
                has_type_but_is_expected
            ))
        },
        |_, _| {
            let e = lc::expr::set_app_pp_explicit(e2);
            Ok(slean_core::m!(
                "Application type mismatch: The ",
                arg_desc2,
                "is not of the expected type in the application",
                lc::message::indent_expr(e)
            ))
        },
    )?;
    crate::imports::throw_error_meta(m, msg)
}

/// The compiled entries.
pub mod exports {

    pub fn throw_app_type_mismatch(
        m: &mut MetaM<'_>,
        f: Expr,
        a: Expr,
    ) -> MetaResult<lean_obj::Obj> {
        super::throw_app_type_mismatch(m, &f, &a)
    }

    pub fn ensure_type(m: &mut MetaM<'_>, e: Expr) -> MetaResult<()> {
        super::ensure_type(m, &e)
    }
    pub fn check_constant(m: &mut MetaM<'_>, c: Name, us: List<Level>) -> MetaResult<()> {
        super::check_constant(m, &c, &us)
    }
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
    pub fn check(m: &mut MetaM<'_>, e: Expr, transparency: TransparencyMode) -> MetaResult<()> {
        super::check(m, &e, transparency)
    }

    /// `Lean.Meta.isTypeCorrect`.
    pub fn is_type_correct(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_type_correct(m, &e)
    }

    /// `Lean.Meta.checkApp`.
    pub fn check_app(m: &mut MetaM<'_>, f: Expr, a: Expr) -> MetaResult<()> {
        super::check_app(m, &f, &a)
    }

    /// `Lean.Meta.checkProj`.
    pub fn check_proj(m: &mut MetaM<'_>, struct_name: Name, idx: Nat, e: Expr) -> MetaResult<()> {
        super::check_proj(m, &struct_name, &idx, &e)
    }
}
