//! `Lean.Elab.Tactic.Do.Syntax` (`Lean/Elab/Tactic/Do/Syntax.lean`): the `Std.Do` notation's
//! elaborator for Hoare triples `⦃P⦄ x ⦃Q⦄` and the `⇓`/`⇓?` postcondition delaborators.

use crate::name;
use crate::util::arg;
use lean_obj::LString;
use lean_types::init::prelude::{Syntax, SyntaxApi};
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_core::m;
use slean_meta::basic::MetaOps;

name! {
    KIND_FUN = "Lean.Parser.Term.fun",
    KIND_BASIC_FUN = "Lean.Parser.Term.basicFun",
    KIND_APP = "Lean.Parser.Term.app",
    KIND_GROUP = "group",
    KIND_NULL = "null",
    KIND_NO_THROW = "Std.Do.term_⇓_=>_",
    KIND_MAY_THROW = "Std.Do.term_⇓?_=>_",
    POST_COND_NO_THROW = "Std.Do.PostCond.noThrow",
    POST_COND_MAY_THROW = "Std.Do.PostCond.mayThrow",
    KIND_TRIPLE = "Std.Do.triple",
    KIND_SPRED = "Std.Do.termSpred(_)",
    ASSERTION = "Std.Do.Assertion",
    POST_COND = "Std.Do.PostCond",
    TRIPLE = "Std.Do.Triple",
    POST_SHAPE = "Std.Do.PostShape",
    WP = "Std.Do.WP",
}

/// `withRef ref x` in `TermElabM`: `x` with the core context's reference at `ref` (when it has a
/// position).
fn with_ref_term<R>(m: &mut TermM<'_>, r: &Syntax, f: impl FnOnce(&mut TermM<'_>) -> R) -> R {
    let core_ctx = m.inner().inner().ctx().clone();
    let new_ref = lean_calls::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|meta| meta.map_inner(|core| core.rebind(&core_ctx)), f)
}

fn konst(n: &lean_types::init::prelude::Name, us: Vec<Level>) -> Expr {
    lean_calls::lean::expr::mk_const(n.clone(), List::from_vec(us))
}

/// What `elabTriple` learns about the program: its levels, monad, value type, the postcondition
/// shape metavariable, the `WP` instance and the elaborated program.
struct ProgInfo {
    u: Level,
    v: Level,
    mon: Expr,
    alpha: Expr,
    ps: Expr,
    inst: Expr,
    x: Expr,
}

/// `elabTriple` (`@[builtin_term_elab triple]`): `⦃P⦄ x ⦃Q⦄` elaborated as `Triple x P Q`, the
/// postcondition shape found first through `WP`'s out-parameter so that `P` and `Q` elaborate
/// against `Assertion ps` and `PostCond α ps`.
pub fn elab_triple(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: Option<&Expr>,
) -> Result<Expr, Exception> {
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), KIND_TRIPLE.get()) {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let p = arg(stx, 1);
    let x = arg(stx, 3);
    let q = arg(stx, 5);
    let pi = with_ref_term(m, &x, |m| -> Result<ProgInfo, Exception> {
        let x_e =
            slean_elab::term::term_elab_m::elab_term(m, x.clone(), LOption::none(), true, true)?;
        let ty = m.inner_mut().infer_type(x_e.clone())?;
        slean_elab::term::term_elab_m::try_postpone_if_mvar(m, ty.clone())?;
        let ty = m.inner_mut().instantiate_mvars(ty);
        let (mon, alpha) = match lean_calls::lean::expr::consume_m_data(&ty).view() {
            ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
            _ => {
                return slean_tactic::meta::tactic::util::throw_error(
                    m.inner_mut(),
                    m!(
                        "Type of ",
                        x_e.clone(),
                        " is not a type application: ",
                        ty.clone()
                    ),
                );
            }
        };
        let lu = slean_tactic::calls::get_level(m.inner_mut(), alpha.clone())?;
        let Some(u) = slean_data::vocab::level::dec(&lu).get().cloned() else {
            return slean_tactic::meta::tactic::util::throw_error(
                m.inner_mut(),
                m!("Wrong level 0 ", ty.clone()),
            );
        };
        let lv = slean_tactic::calls::get_level(m.inner_mut(), ty.clone())?;
        let Some(v) = slean_data::vocab::level::dec(&lv).get().cloned() else {
            return slean_tactic::meta::tactic::util::throw_error(
                m.inner_mut(),
                m!("Wrong level 0 ", ty.clone()),
            );
        };
        let ps = slean_tactic::calls::mk_fresh_expr_mvar(
            m.inner_mut(),
            konst(POST_SHAPE.get(), vec![u.clone()]),
            lean_types::lean::metavar_context::MetavarKind::Natural,
            lean_types::init::prelude::Name::anonymous(),
        )?;
        let wp_ty = Expr::app(
            Expr::app(konst(WP.get(), vec![u.clone(), v.clone()]), mon.clone()),
            ps.clone(),
        );
        let inst = slean_tactic::calls::synth_instance(m.inner_mut(), wp_ty)?;
        Ok(ProgInfo {
            u,
            v,
            mon,
            alpha,
            ps,
            inst,
            x: x_e,
        })
    })?;
    let core_ctx = m.inner().inner().ctx().clone();
    let info = lean_calls::init::prelude::from_ref(core_ctx.r#ref(), false);
    let spred = lean_calls::init::prelude::node3(
        info.clone(),
        KIND_SPRED.get().clone(),
        Syntax::atom(info.clone(), LString::new("spred(")),
        p,
        Syntax::atom(info, LString::new(")")),
    );
    let p_ty = Expr::app(konst(ASSERTION.get(), vec![pi.u.clone()]), pi.ps.clone());
    let p_e = slean_elab::term::term_elab_m::elab_term(m, spred, LOption::some(p_ty), true, true)?;
    let q_ty = Expr::app(
        Expr::app(konst(POST_COND.get(), vec![pi.u.clone()]), pi.alpha.clone()),
        pi.ps.clone(),
    );
    let q_e = slean_elab::term::term_elab_m::elab_term(m, q, LOption::some(q_ty), true, true)?;
    Ok(lean_calls::lean::expr::mk_app7(
        konst(TRIPLE.get(), vec![pi.u, pi.v]),
        pi.mon,
        pi.ps,
        pi.inst,
        pi.alpha,
        pi.x,
        p_e,
        q_e,
    ))
}

/// `unexpandPostCondNoThrow`/`unexpandPostCondMayThrow`: the delaborated argument `fun xs* => e`
/// shown as `⇓ xs* => e` (`⇓?` for `mayThrow`, `e` unpacked from `spred`), any other argument as
/// the application of the constant.
fn unexpand_post_cond(
    m: &mut lean_types::monad::DelabM<'_>,
    kind: &lean_types::init::prelude::Name,
    arrow: &str,
    konst_name: &lean_types::init::prelude::Name,
) -> Result<lean_types::init::prelude::TSyntax, Exception> {
    use lean_types::init::prelude::{TSyntax, TSyntaxApi};
    let t = slean_pp::delab_basic::with_app_arg(m, slean_pp::delab_basic::delab)?;
    let ts = t.raw().clone();
    let fun_parts = if lean_calls::init::prelude::is_of_kind(ts.clone(), KIND_FUN.get()) {
        let b = arg(&ts, 1);
        if lean_calls::init::prelude::is_of_kind(b.clone(), KIND_BASIC_FUN.get())
            && lean_calls::init::prelude::matches_null(arg(&b, 1), &lean_obj::Nat::small(0))
        {
            Some((arg(&b, 0), arg(&b, 3)))
        } else {
            None
        }
    } else {
        None
    };
    let core_ctx = m.inner().inner().ctx().clone();
    let info = lean_calls::init::prelude::from_ref(core_ctx.r#ref(), false);
    match fun_parts {
        Some((xs, e)) => {
            let xs: Vec<Syntax> = lean_calls::init::prelude::get_args(&xs)
                .iter()
                .cloned()
                .collect();
            let e = lean_calls::lean::elab::tactic::r#do::syntax::unpack_at_unexpand_post_cond(
                m,
                TSyntax::mk(e),
            )?;
            let node = |k: &lean_types::init::prelude::Name, args: Vec<Syntax>| {
                Syntax::node(info.clone(), k.clone(), lean_obj::LArray::from_vec(args))
            };
            let stx = lean_calls::init::prelude::node5(
                info.clone(),
                kind.clone(),
                node(KIND_GROUP.get(), vec![]),
                Syntax::atom(info.clone(), LString::new(arrow)),
                node(KIND_NULL.get(), xs),
                Syntax::atom(info.clone(), LString::new("=>")),
                e.raw().clone(),
            );
            Ok(TSyntax::mk(stx))
        }
        None => {
            let ident = lean_calls::init::meta::defs::lean_mk_ident(konst_name.clone());
            let args = lean_calls::init::prelude::node1(info.clone(), KIND_NULL.get().clone(), ts);
            Ok(TSyntax::mk(lean_calls::init::prelude::node2(
                info,
                KIND_APP.get().clone(),
                ident.raw().clone(),
                args,
            )))
        }
    }
}

/// `unexpandPostCondNoThrow` (`@[builtin_delab PostCond.noThrow]`).
pub fn unexpand_post_cond_no_throw(
    m: &mut lean_types::monad::DelabM<'_>,
) -> Result<lean_types::init::prelude::TSyntax, Exception> {
    unexpand_post_cond(m, KIND_NO_THROW.get(), "⇓", POST_COND_NO_THROW.get())
}

/// `unexpandPostCondMayThrow` (`@[builtin_delab PostCond.mayThrow]`).
pub fn unexpand_post_cond_may_throw(
    m: &mut lean_types::monad::DelabM<'_>,
) -> Result<lean_types::init::prelude::TSyntax, Exception> {
    unexpand_post_cond(m, KIND_MAY_THROW.get(), "⇓?", POST_COND_MAY_THROW.get())
}

pub mod exports {
    use super::*;

    pub fn unexpand_post_cond_no_throw(
        m: &mut lean_types::monad::DelabM<'_>,
    ) -> Result<lean_types::init::prelude::TSyntax, Exception> {
        crate::util::init();
        super::unexpand_post_cond_no_throw(m)
    }

    pub fn unexpand_post_cond_may_throw(
        m: &mut lean_types::monad::DelabM<'_>,
    ) -> Result<lean_types::init::prelude::TSyntax, Exception> {
        crate::util::init();
        super::unexpand_post_cond_may_throw(m)
    }

    pub fn elab_triple(
        m: &mut TermM<'_>,
        stx: Syntax,
        expected_type_q: &LOption<Expr>,
    ) -> Result<Expr, Exception> {
        crate::util::init();
        super::elab_triple(m, &stx, expected_type_q.get())
    }
}
