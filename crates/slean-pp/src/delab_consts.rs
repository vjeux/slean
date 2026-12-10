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

// `Syntax.MonadTraverser FormatterM` / `ParenthesizerM` (`src/Lean/PrettyPrinter/Formatter.lean`,
// `Parenthesizer.lean`): `get`/`set`/`modifyGet` on the state's `stxTrav` (the instance is its
// `MonadState Traverser` field), native closures of their ported lambdas.
lean_obj::import! {
    pap fn fmt_trav_get_lam() -> Closure =
        "l_Lean_PrettyPrinter_Formatter_instMonadTraverserFormatterM___lam__0___boxed" / 5;
    pap fn fmt_trav_set_lam() -> Closure =
        "l_Lean_PrettyPrinter_Formatter_instMonadTraverserFormatterM___lam__1___boxed" / 6;
    pap fn fmt_trav_modify_get_lam() -> Closure =
        "l_Lean_PrettyPrinter_Formatter_instMonadTraverserFormatterM___lam__2___boxed" / 7;
    pap fn par_trav_get_lam() -> Closure =
        "l_Lean_PrettyPrinter_Parenthesizer_instMonadTraverserParenthesizerM___lam__0___boxed" / 5;
    pap fn par_trav_set_lam() -> Closure =
        "l_Lean_PrettyPrinter_Parenthesizer_instMonadTraverserParenthesizerM___lam__1___boxed" / 6;
    pap fn par_trav_modify_get_lam() -> Closure =
        "l_Lean_PrettyPrinter_Parenthesizer_instMonadTraverserParenthesizerM___lam__2___boxed" / 7;
}

fn monad_state(get: Closure, set: Closure, modify_get: Closure) -> Obj {
    use lean_types::init::prelude::{MonadStateOf, MonadStateOfApi};
    MonadStateOf::<Obj>::mk(get.into_obj(), set.into_obj(), modify_get.into_obj()).into_obj()
}

/// `Formatter.instMonadTraverserFormatterM`.
pub fn inst_monad_traverser_formatter() -> Obj {
    monad_state(
        fmt_trav_get_lam(),
        fmt_trav_set_lam(),
        fmt_trav_modify_get_lam(),
    )
}
/// `Parenthesizer.instMonadTraverserParenthesizerM`.
pub fn inst_monad_traverser_parenthesizer() -> Obj {
    monad_state(
        par_trav_get_lam(),
        par_trav_set_lam(),
        par_trav_modify_get_lam(),
    )
}

/// The traverser instances' ported lambdas.
pub mod trav_entries {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    use lean_types::lean::exception::Exception;
    use lean_types::lean::syntax::Traverser;
    use lean_types::monad::{FormatterM, ParenthesizerM};
    use lean_types::{Prod, ProdApi as _};

    /// `get := State.stxTrav <$> get` (formatter).
    pub fn fmt_get(m: &mut FormatterM<'_>) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::formatter::FormatterStateApi as _;
        Ok(m.with_state(|s| s.stx_trav().clone().into_obj()))
    }
    /// `set t := modify fun st => { st with stxTrav := t }` (formatter).
    pub fn fmt_set(m: &mut FormatterM<'_>, t: Obj) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::formatter::FormatterStateApi as _;
        m.state()
            .update(|s| s.with_stx_trav(Traverser::from_obj(t)));
        Ok(Obj::boxed(0))
    }
    /// `modifyGet f := modifyGet fun st => let (a, t) := f st.stxTrav; (a, { st with stxTrav := t })`
    /// (formatter).
    pub fn fmt_modify_get(m: &mut FormatterM<'_>, f: Obj) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::formatter::FormatterStateApi as _;
        let t = m.with_state(|s| s.stx_trav().clone());
        let r = Prod::<Obj, Obj>::from_obj(Closure::from_obj(f).apply1(t.into_obj()));
        m.state()
            .update(|s| s.with_stx_trav(Traverser::from_obj(r.snd().clone())));
        Ok(r.fst().clone())
    }
    /// `get` (parenthesizer).
    pub fn par_get(m: &mut ParenthesizerM<'_>) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::parenthesizer::StateApi as _;
        Ok(m.with_state(|s| s.stx_trav().clone().into_obj()))
    }
    /// `set t` (parenthesizer).
    pub fn par_set(m: &mut ParenthesizerM<'_>, t: Obj) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::parenthesizer::StateApi as _;
        m.state()
            .update(|s| s.with_stx_trav(Traverser::from_obj(t)));
        Ok(Obj::boxed(0))
    }
    /// `modifyGet f` (parenthesizer).
    pub fn par_modify_get(m: &mut ParenthesizerM<'_>, f: Obj) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::parenthesizer::StateApi as _;
        let t = m.with_state(|s| s.stx_trav().clone());
        let r = Prod::<Obj, Obj>::from_obj(Closure::from_obj(f).apply1(t.into_obj()));
        m.state()
            .update(|s| s.with_stx_trav(Traverser::from_obj(r.snd().clone())));
        Ok(r.fst().clone())
    }
}

/// `OptionsPerPos.insertAt optionsPerPos pos name value`
/// (src/Lean/PrettyPrinter/Delaborator/SubExpr.lean): the options at `pos` (or `{}`) with
/// `name := value` (`Options.set` at `DataValue` is `Options.insert`).
pub fn options_per_pos_insert_at(
    options_per_pos: lean_types::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::Nat,
        lean_types::lean::data::options::Options,
    >,
    pos: lean_obj::Nat,
    name: lean_types::init::prelude::Name,
    value: lean_types::lean::data::kv_map::DataValue,
) -> lean_types::lean_std::data::tree_map::basic::TreeMap<
    lean_obj::Nat,
    lean_types::lean::data::options::Options,
> {
    use lean_containers::tree_map::TreeMapExt as _;
    // `SubExpr.Pos` is a `Nat`, ordered by `compare`
    let cmp = |a: &lean_obj::Nat, b: &lean_obj::Nat| a.cmp(b);
    let opts = options_per_pos
        .get(cmp, &pos)
        .cloned()
        .unwrap_or_else(|| lean_calls::lean::data::options::EMPTY.get().clone());
    let opts = lean_calls::lean::data::options::insert(opts, name, value);
    options_per_pos.insert(cmp, pos, opts)
}
