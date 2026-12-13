//! `toDecl`'s preprocessing on Lean v4.33 and v4.34 (`src/Lean/Compiler/LCNF/ToDecl.lean` there,
//! Copyright Microsoft Corporation, Apache 2.0): before `toLCNF`, the value's nested
//! `_unsafe_rec` names are replaced with the safe ones, `@[macro_inline]` constants inlined,
//! matchers inlined (their alternatives let-bound), and `@[macro_inline]` constants inlined again
//! (`inlineMatchers` may expose `ite`s and `dite`s). v4.35 moved these replacements into
//! `toLCNF`'s `constantReplacer`, which runs them application by application (spec 036 FR4).

use crate::lcnf::to_lcnf::{MatcherApp, eta_expand_n_meta, inline_matcher_aux};
use lean_obj::{LArray, Nat};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{CoreM, MetaM};
use slean_meta::transform::{Step, core_done, core_transform, meta_done, transform};

type Res<T> = Result<T, Exception>;

/// `replaceUnsafeRecNames value`: `Core.transform` replacing each `_unsafe_rec` constant with its
/// safe declaration.
fn replace_unsafe_rec_names(m: &mut CoreM<'_>, value: &Expr) -> Res<Expr> {
    core_transform(
        m,
        value,
        &mut |_, e| {
            Ok(match e.view() {
                ExprView::Const { decl_name, us } => {
                    match slean_compiler_ir::compiler::old::is_unsafe_rec_name_q(decl_name).get() {
                        Some(safe) => Step::Done(Expr::r#const(safe.clone(), us.clone())),
                        None => Step::Done(e.clone()),
                    }
                }
                _ => Step::Continue(None),
            })
        },
        &mut core_done,
    )
}

/// `macroInline e`: `Core.transform` inlining each application of a `@[macro_inline]` constant
/// (its value at the levels, beta-reduced with the arguments, visited again).
fn macro_inline(m: &mut CoreM<'_>, e: &Expr) -> Res<Expr> {
    use slean_core::rt::core_m::CoreOps as _;
    core_transform(
        m,
        e,
        &mut |m, e| {
            let f = e.get_app_fn();
            let ExprView::Const { decl_name, us } = f.view() else {
                return Ok(Step::Continue(None));
            };
            if !slean_compiler_ir::compiler::inline_attrs::has_macro_inline_attribute(
                m.env().clone(),
                decl_name.clone(),
            ) {
                return Ok(Step::Continue(None));
            }
            let info = slean_core::rt::monad_env::get_const_info(m, decl_name.clone())?;
            let val =
                slean_env::core_m_ops::instantiate_value_level_params(m, &info, us.clone(), false)?;
            Ok(Step::Visit(slean_data::vocab::expr2::beta(
                val,
                LArray::from_vec(e.get_app_args()),
            )))
        },
        &mut core_done,
    )
}

/// `inlineMatchers e`: `Meta.transform` (in a fresh `MetaM`) inlining each saturated matcher
/// application (`inlineMatcher`: the alternatives normalized and let-bound), eta-expanding an
/// under-applied one, leaving an over-applied one, and beta-reducing a matcher-like declaration.
fn inline_matchers(m: &mut MetaM<'_>, e: &Expr) -> Res<Expr> {
    use slean_meta::basic::MetaOps as _;
    use slean_meta_match::match_::matcher_info as mi;
    transform(
        m,
        e,
        &mut |m, e| {
            let f = e.get_app_fn();
            let ExprView::Const { decl_name, us } = f.view() else {
                return Ok(Step::Continue(None));
            };
            let env = m.core_mut().env().clone();
            if let Some(info) = mi::get_matcher_info_core_q(&env, decl_name) {
                let arity = mi::arity(&info);
                let args = e.get_app_args();
                if args.len() > arity {
                    return Ok(Step::Continue(None));
                }
                if args.len() < arity {
                    let n = Nat::from_u64((arity - args.len()) as u64);
                    return Ok(Step::Visit(eta_expand_n_meta(m, e.clone(), n)?));
                }
                let alt_num_params = mi::alt_num_params(&info);
                let app = MatcherApp {
                    decl_name,
                    us,
                    first_alt: mi::get_first_alt_pos(&info),
                    alt_num_params: &alt_num_params,
                };
                return Ok(Step::Visit(inline_matcher_aux(
                    m,
                    &app,
                    0,
                    args,
                    Vec::new(),
                )?));
            }
            if mi::is_matcher_like_core(&env, decl_name) {
                let info = slean_core::rt::monad_env::get_const_info(m, decl_name.clone())?;
                let value = slean_env::core_m_ops::instantiate_value_level_params(
                    m.core_mut(),
                    &info,
                    us.clone(),
                    false,
                )?;
                return Ok(Step::Visit(slean_data::vocab::expr2::beta(
                    value,
                    LArray::from_vec(e.get_app_args()),
                )));
            }
            Ok(Step::Continue(None))
        },
        &mut meta_done,
        false,
        false,
    )
}

/// v4.33's and v4.34's `toDecl` value preprocessing, run after the eta-expansion:
/// `replaceUnsafeRecNames`, `macroInline`, `inlineMatchers` (in its own `MetaM.run'`),
/// `macroInline`.
pub(crate) fn preprocess(m: &mut CoreM<'_>, value: Expr) -> Res<Expr> {
    let value = replace_unsafe_rec_names(m, &value)?;
    let value = macro_inline(m, &value)?;
    let value = crate::lcnf::to_decl::run_meta(m, |mm| inline_matchers(mm, &value))?;
    macro_inline(m, &value)
}
