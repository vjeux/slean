//! Port of Lean v4.36.0's `Lean.Elab.Tactic.DiscrTreeKey` (Lean/Elab/Tactic/DiscrTreeKey.lean):
//! the discrimination-tree keys `#discr_tree_key` and `#discr_tree_simp_key` print.
//!
//! Not ported yet (the compiled originals run): the two command elaborators (CommandElabM).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::discr_tree::types::Key;
use lean_types::monad::{MetaFamily, MetaM, TermM};
use lean_types::prelude::*;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;

/// `mkPath e` (no `noIndex` at arguments).
fn mk_path(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LArray<Key>> {
    slean_meta::discr_tree::main::mk_path(m, e, false)
}

/// `mkKey e simp`: the keys of `e`'s conclusion (with `simp`, of its left-hand side as `simp`
/// indexes it, under `simp`'s global configuration).
pub fn mk_key(m: &mut MetaM<'_>, e: &Expr, simp: bool) -> MetaResult<LArray<Key>> {
    let e = e.clone();
    let (_, _, ty) = m.with_transparency(slean_meta::basic::TransparencyMode::Reducible, |m| {
        crate::calls::forall_meta_telescope_reducing(m, e, None)
    })?;
    let ty = lean_calls::lean::meta::basic::whnf_r(m, ty)?;
    if !simp {
        return mk_path(m, ty);
    }
    let x = Closure::from_monadic_fn::<MetaFamily>(0, move |m, _| {
        let r = (|| -> MetaResult<LArray<Key>> {
            if let Some(p) = lean_calls::lean::util::recognizers::eq_q(&ty).get() {
                return mk_path(m, p.snd().fst().clone());
            }
            if let Some(p) = lean_calls::lean::util::recognizers::iff_q(&ty).get() {
                return mk_path(m, p.fst().clone());
            }
            if let Some(p) = lean_calls::lean::util::recognizers::ne_q(&ty).get() {
                let (lhs, rhs) = (p.snd().fst().clone(), p.snd().snd().clone());
                let eq = lean_calls::lean::meta::app_builder::mk_eq(m, lhs, rhs)?;
                return mk_path(m, eq);
            }
            if let Some(p) = lean_calls::lean::util::recognizers::not_q(&ty).get() {
                return mk_path(m, p.clone());
            }
            mk_path(m, ty.clone())
        })();
        r.map(|k| k.into_obj()).map_err(|e| e.into_obj())
    });
    lean_calls::lean::meta::tactic::simp::simp_theorems::with_simp_global_config::<LArray<Key>>(
        m,
        x.into_obj(),
    )
}

/// `getType t`: the type of the local or global constant `t` names, else of the term `t`.
pub fn get_type(t: &mut TermM<'_>, stx: &Syntax) -> MetaResult<Expr> {
    if lean_calls::init::prelude::is_ident(stx) {
        let id = lean_calls::init::prelude::get_id(stx);
        let lctx = t.inner().lctx().clone();
        if let Some(ldecl) =
            lean_calls::lean::local_context::find_from_user_name_q(&lctx, &id).get()
        {
            return Ok(lean_calls::lean::local_context::r_type(ldecl));
        }
        let core = t.inner_mut().inner_mut();
        let n =
            lean_calls::lean::elab::info_tree::main::realize_global_const_no_overload_with_info(
                core,
                stx.clone(),
                lean_types::Option::none(),
            )?;
        return crate::calls::const_type(t.inner(), &n);
    }
    lean_calls::lean::elab::term::term_elab_m::elab_term(
        t,
        stx.clone(),
        lean_types::Option::none(),
        true,
        true,
    )
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn mk_key(m: &mut MetaM<'_>, e: Expr, simp: bool) -> MetaResult<LArray<Key>> {
        crate::init_ports();
        super::mk_key(m, &e, simp)
    }

    pub fn get_type(
        t: &mut TermM<'_>,
        stx: lean_types::init::prelude::TSyntax,
    ) -> MetaResult<Expr> {
        crate::init_ports();
        super::get_type(t, &Syntax::from_obj(stx.into_obj()))
    }
}
