//! The `DelabM` instances of Lean v4.36.0's `src/Lean/PrettyPrinter/Delaborator/Basic.lean`
//! (Copyright Microsoft Corporation, Apache 2.0) built from their definitions (spec 002 FR16):
//! `MonadReaderOf SubExpr`, `MonadWithReaderOf SubExpr` and `MonadStateOf HoleIterator`, their
//! methods native closures of their ported lambdas (`lam_entries`), never Rust closures.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::exception::Exception;
use lean_types::lean::pretty_printer::delaborator::basic::{ContextApi as _, StateApi as _};
use lean_types::monad::DelabM;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    pap fn reader_of_sub_expr_lam() -> Closure =
        "l_Lean_PrettyPrinter_Delaborator_instMonadReaderOfSubExprDelabM___lam__0___boxed" / 7;
    pap fn with_reader_of_sub_expr_lam() -> Closure =
        "l_Lean_PrettyPrinter_Delaborator_instMonadWithReaderOfSubExprDelabM___lam__0___boxed" / 10;
    pap fn hole_iter_get_lam() -> Closure =
        "l_Lean_PrettyPrinter_Delaborator_instMonadStateOfHoleIteratorDelabM___lam__0___boxed" / 7;
    pap fn hole_iter_set_lam() -> Closure =
        "l_Lean_PrettyPrinter_Delaborator_instMonadStateOfHoleIteratorDelabM___lam__1___boxed" / 8;
    pap fn hole_iter_modify_get_lam() -> Closure =
        "l_Lean_PrettyPrinter_Delaborator_instMonadStateOfHoleIteratorDelabM___lam__2___boxed" / 9;
}

/// `instMonadReaderOfSubExprDelabM`: `read := Context.subExpr <$> read`.
pub fn inst_monad_reader_of_sub_expr() -> Obj {
    reader_of_sub_expr_lam().into_obj()
}
/// `instMonadWithReaderOfSubExprDelabM`: `withReader f x := fun ctx => x { ctx with subExpr := f
/// ctx.subExpr }`.
pub fn inst_monad_with_reader_of_sub_expr() -> Obj {
    with_reader_of_sub_expr_lam().into_obj()
}
/// `instMonadStateOfHoleIteratorDelabM`: `get`, `set` and `modifyGet` on the state's `holeIter`.
pub fn inst_monad_state_of_hole_iterator() -> Obj {
    use lean_types::init::prelude::{MonadStateOf, MonadStateOfApi};
    MonadStateOf::<Obj>::mk(
        hole_iter_get_lam().into_obj(),
        hole_iter_set_lam().into_obj(),
        hole_iter_modify_get_lam().into_obj(),
    )
    .into_obj()
}

/// The instances' ported lambdas, in `DelabM`.
pub mod lam_entries {
    use super::*;

    /// `read := Context.subExpr <$> read`.
    pub fn read_sub_expr(m: &mut DelabM<'_>) -> R<Obj> {
        Ok(m.ctx().sub_expr().clone().into_obj())
    }
    /// `withReader f x := fun ctx => x { ctx with subExpr := f ctx.subExpr }`.
    pub fn with_reader_sub_expr(m: &mut DelabM<'_>, f: Obj, x: Obj) -> R<Obj> {
        let ctx = m.ctx().clone();
        let sub = Closure::from_obj(f).apply1(ctx.sub_expr().clone().into_obj());
        let ctx = ctx.with_sub_expr(lean_types::lean::sub_expr::SubExpr::from_obj(sub));
        m.with_ctx(&ctx, |m| {
            Closure::from_obj(x)
                .call(m, Vec::new())
                .map_err(Exception::from_obj)
        })
    }
    /// `get := State.holeIter <$> get`.
    pub fn hole_iter_get(m: &mut DelabM<'_>) -> R<Obj> {
        Ok(m.with_state(|s| s.hole_iter().clone().into_obj()))
    }
    /// `set iter := modify fun s => { s with holeIter := iter }`.
    pub fn hole_iter_set(m: &mut DelabM<'_>, iter: Obj) -> R<Obj> {
        let iter =
            lean_types::lean::pretty_printer::delaborator::sub_expr::HoleIterator::from_obj(iter);
        m.state().update(|s| s.with_hole_iter(iter));
        Ok(Obj::boxed(0))
    }
    /// `modifyGet f := modifyGet fun s => let (ret, holeIter') := f s.holeIter; (ret, { s with
    /// holeIter := holeIter' })`.
    pub fn hole_iter_modify_get(m: &mut DelabM<'_>, f: Obj) -> R<Obj> {
        use lean_types::{Prod, ProdApi as _};
        let h = m.with_state(|s| s.hole_iter().clone());
        let r = Prod::<Obj, Obj>::from_obj(Closure::from_obj(f).apply1(h.into_obj()));
        let iter = lean_types::lean::pretty_printer::delaborator::sub_expr::HoleIterator::from_obj(
            r.snd().clone(),
        );
        m.state().update(|s| s.with_hole_iter(iter));
        Ok(r.fst().clone())
    }
}
