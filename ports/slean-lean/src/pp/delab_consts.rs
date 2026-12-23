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
    pap fn inhabited_delab_lam(ex: Obj) -> Closure =
        "l_Lean_PrettyPrinter_Delaborator_instInhabitedDelabM___redArg___lam__0___boxed" / 8;
}

/// `instMonadReaderOfSubExprDelabM`: `read := Context.subExpr <$> read`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Delaborator.instMonadReaderOfSubExprDelabM",
    module = "Lean.PrettyPrinter.Delaborator.Basic"
)]
pub fn inst_monad_reader_of_sub_expr() -> Obj {
    reader_of_sub_expr_lam().into_obj()
}
/// `instMonadWithReaderOfSubExprDelabM`: `withReader f x := fun ctx => x { ctx with subExpr := f
/// ctx.subExpr }`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Delaborator.instMonadWithReaderOfSubExprDelabM",
    module = "Lean.PrettyPrinter.Delaborator.Basic"
)]
pub fn inst_monad_with_reader_of_sub_expr() -> Obj {
    with_reader_of_sub_expr_lam().into_obj()
}
/// `instMonadStateOfHoleIteratorDelabM`: `get`, `set` and `modifyGet` on the state's `holeIter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Delaborator.instMonadStateOfHoleIteratorDelabM",
    module = "Lean.PrettyPrinter.Delaborator.Basic"
)]
pub fn inst_monad_state_of_hole_iterator() -> Obj {
    use lean_types::init::prelude::{MonadStateOf, MonadStateOfApi};
    MonadStateOf::<Obj>::mk(
        hole_iter_get_lam().into_obj(),
        hole_iter_set_lam().into_obj(),
        hole_iter_modify_get_lam().into_obj(),
    )
    .into_obj()
}

/// `instInhabitedDelabM`'s closure, a closed term as compiled Lean caches it.
static INHABITED_DELAB: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::lean::exception::ExceptionApi as _;
    let ex = Exception::error(
        {
            use lean_types::init::prelude::SyntaxApi as _;
            lean_types::init::prelude::Syntax::missing()
        },
        crate::lean_globals::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
            .get()
            .clone(),
    );
    inhabited_delab_lam(ex.into_obj()).into_obj()
});

/// `instInhabitedDelabM`: `default := throw default` (`.error .missing default`).
#[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.instInhabitedDelabM", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_inhabited_delab_m() -> Obj {
    INHABITED_DELAB.get().clone()
}

/// The instances' ported lambdas, in `DelabM`.
pub mod lam_entries {
    use super::*;

    /// `instInhabitedDelabM`'s `default`: `throw ex`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Delaborator.instInhabitedDelabM._redArg._lam_0",
        via = "Lean.PrettyPrinter.Delaborator.DelabM",
        boxed
    )]
    pub fn inhabited_throw(_m: &mut DelabM<'_>, ex: Obj) -> R<Obj> {
        Err(Exception::from_obj(ex))
    }

    /// `read := Context.subExpr <$> read`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Delaborator.instMonadReaderOfSubExprDelabM._lam_0",
        via = "Lean.PrettyPrinter.Delaborator.DelabM",
        boxed
    )]
    pub fn read_sub_expr(m: &mut DelabM<'_>) -> R<Obj> {
        Ok(m.ctx().sub_expr().clone().into_obj())
    }
    /// `withReader f x := fun ctx => x { ctx with subExpr := f ctx.subExpr }`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.instMonadWithReaderOfSubExprDelabM._lam_0", erased = [0], via = "Lean.PrettyPrinter.Delaborator.DelabM", owned_slots = [0], boxed)]
    pub fn with_reader_sub_expr(m: &mut DelabM<'_>, f: Obj, x: Obj) -> R<Obj> {
        let ctx = m.ctx().clone();
        let sub = Closure::from_obj(f).into_apply1(ctx.sub_expr().clone().into_obj());
        let ctx = ctx.with_sub_expr(lean_types::lean::sub_expr::SubExpr::from_obj(sub));
        m.with_ctx(&ctx, |m| {
            Closure::from_obj(x)
                .into_call(m, Vec::new())
                .map_err(Exception::from_obj)
        })
    }
    /// `get := State.holeIter <$> get`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Delaborator.instMonadStateOfHoleIteratorDelabM._lam_0",
        via = "Lean.PrettyPrinter.Delaborator.DelabM",
        boxed
    )]
    pub fn hole_iter_get(m: &mut DelabM<'_>) -> R<Obj> {
        Ok(m.with_state(|s| s.hole_iter().clone().into_obj()))
    }
    /// `set iter := modify fun s => { s with holeIter := iter }`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Delaborator.instMonadStateOfHoleIteratorDelabM._lam_1",
        via = "Lean.PrettyPrinter.Delaborator.DelabM",
        boxed
    )]
    pub fn hole_iter_set(m: &mut DelabM<'_>, iter: Obj) -> R<Obj> {
        let iter =
            lean_types::lean::pretty_printer::delaborator::sub_expr::HoleIterator::from_obj(iter);
        m.state().update(|s| s.with_hole_iter(iter));
        Ok(Obj::boxed(0))
    }
    /// `modifyGet f := modifyGet fun s => let (ret, holeIter') := f s.holeIter; (ret, { s with
    /// holeIter := holeIter' })`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.instMonadStateOfHoleIteratorDelabM._lam_2", erased = [0], via = "Lean.PrettyPrinter.Delaborator.DelabM", boxed)]
    pub fn hole_iter_modify_get(m: &mut DelabM<'_>, f: Obj) -> R<Obj> {
        use lean_types::{Prod, ProdApi as _};
        let h = m.with_state(|s| s.hole_iter().clone());
        let r = Prod::<Obj, Obj>::from_obj(Closure::from_obj(f).into_apply1(h.into_obj()));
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
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.instMonadTraverserFormatterM",
    module = "Lean.PrettyPrinter.Formatter"
)]
pub fn inst_monad_traverser_formatter() -> Obj {
    monad_state(
        fmt_trav_get_lam(),
        fmt_trav_set_lam(),
        fmt_trav_modify_get_lam(),
    )
}
/// `Parenthesizer.instMonadTraverserParenthesizerM`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Parenthesizer.instMonadTraverserParenthesizerM",
    module = "Lean.PrettyPrinter.Parenthesizer"
)]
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
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Formatter.instMonadTraverserFormatterM._lam_0",
        via = "Lean.PrettyPrinter.FormatterM",
        boxed
    )]
    pub fn fmt_get(m: &mut FormatterM<'_>) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::formatter::FormatterStateApi as _;
        Ok(m.with_state(|s| s.stx_trav().clone().into_obj()))
    }
    /// `set t := modify fun st => { st with stxTrav := t }` (formatter).
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Formatter.instMonadTraverserFormatterM._lam_1",
        via = "Lean.PrettyPrinter.FormatterM",
        boxed
    )]
    pub fn fmt_set(m: &mut FormatterM<'_>, t: Obj) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::formatter::FormatterStateApi as _;
        m.state()
            .update(|s| s.with_stx_trav(Traverser::from_obj(t)));
        Ok(Obj::boxed(0))
    }
    /// `modifyGet f := modifyGet fun st => let (a, t) := f st.stxTrav; (a, { st with stxTrav := t })`
    /// (formatter).
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.instMonadTraverserFormatterM._lam_2", erased = [0], via = "Lean.PrettyPrinter.FormatterM", boxed)]
    pub fn fmt_modify_get(m: &mut FormatterM<'_>, f: Obj) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::formatter::FormatterStateApi as _;
        let t = m.with_state(|s| s.stx_trav().clone());
        let r = Prod::<Obj, Obj>::from_obj(Closure::from_obj(f).into_apply1(t.into_obj()));
        m.state()
            .update(|s| s.with_stx_trav(Traverser::from_obj(r.snd().clone())));
        Ok(r.fst().clone())
    }
    /// `get` (parenthesizer).
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.instMonadTraverserParenthesizerM._lam_0",
        via = "Lean.PrettyPrinter.ParenthesizerM",
        boxed
    )]
    pub fn par_get(m: &mut ParenthesizerM<'_>) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::parenthesizer::StateApi as _;
        Ok(m.with_state(|s| s.stx_trav().clone().into_obj()))
    }
    /// `set t` (parenthesizer).
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.instMonadTraverserParenthesizerM._lam_1",
        via = "Lean.PrettyPrinter.ParenthesizerM",
        boxed
    )]
    pub fn par_set(m: &mut ParenthesizerM<'_>, t: Obj) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::parenthesizer::StateApi as _;
        m.state()
            .update(|s| s.with_stx_trav(Traverser::from_obj(t)));
        Ok(Obj::boxed(0))
    }
    /// `modifyGet f` (parenthesizer).
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.instMonadTraverserParenthesizerM._lam_2", erased = [0], via = "Lean.PrettyPrinter.ParenthesizerM", boxed)]
    pub fn par_modify_get(m: &mut ParenthesizerM<'_>, f: Obj) -> Result<Obj, Exception> {
        use lean_types::lean::pretty_printer::parenthesizer::StateApi as _;
        let t = m.with_state(|s| s.stx_trav().clone());
        let r = Prod::<Obj, Obj>::from_obj(Closure::from_obj(f).into_apply1(t.into_obj()));
        m.state()
            .update(|s| s.with_stx_trav(Traverser::from_obj(r.snd().clone())));
        Ok(r.fst().clone())
    }
}

/// `OptionsPerPos.insertAt optionsPerPos pos name value`
/// (src/Lean/PrettyPrinter/Delaborator/SubExpr.lean): the options at `pos` (or `{}`) with
/// `name := value` (`Options.set` at `DataValue` is `Options.insert`).
#[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.OptionsPerPos.insertAt")]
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
    use slean_rt::containers::tree_map::TreeMapExt as _;
    // `SubExpr.Pos` is a `Nat`, ordered by `compare`
    let cmp = |a: &lean_obj::Nat, b: &lean_obj::Nat| a.cmp(b);
    let opts = options_per_pos.get(cmp, &pos).cloned().unwrap_or_else(|| {
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone()
    });
    let opts = crate::data::data::options::insert(opts, name, value);
    options_per_pos.insert(cmp, pos, opts)
}

/// `OptionsPerPos.merge opts1 opts2` (src/Lean/PrettyPrinter/Delaborator/SubExpr.lean):
/// `Std.TreeMap.mergeWith (fun _ => Options.mergeBy (fun _ _ dv => dv))`: each of `opts2`'s
/// positions, in order, inserted into `opts1`, the options at a position of both merged with
/// `opts2`'s values winning.
#[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.OptionsPerPos.merge")]
pub fn options_per_pos_merge(
    opts1: lean_types::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::Nat,
        lean_types::lean::data::options::Options,
    >,
    opts2: lean_types::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::Nat,
        lean_types::lean::data::options::Options,
    >,
) -> lean_types::lean_std::data::tree_map::basic::TreeMap<
    lean_obj::Nat,
    lean_types::lean::data::options::Options,
> {
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let cmp = |a: &lean_obj::Nat, b: &lean_obj::Nat| a.cmp(b);
    // `fun _ _ dv => dv`
    let second = lean_obj::closure::Closure::from_fn_with(vec![], 3, |_, mut a| a[2].take());
    opts2.foldl(opts1, |t, pos, o2| {
        let merged = match t.get(cmp, pos).cloned() {
            Some(o1) => crate::data::data::options::merge_by(
                lean_obj::Value::into_obj(second.clone()),
                o1,
                o2.clone(),
            ),
            None => o2.clone(),
        };
        t.insert(cmp, pos.clone(), merged)
    })
}

/// `HoleIterator.toPos iter`: its current position.
#[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.HoleIterator.toPos", boxed)]
pub fn hole_iterator_to_pos(
    iter: &lean_types::lean::pretty_printer::delaborator::sub_expr::HoleIterator,
) -> lean_obj::Nat {
    use lean_types::lean::pretty_printer::delaborator::sub_expr::HoleIteratorApi as _;
    iter.curr().clone()
}

/// `read >>= fun s => pure (field s)` in the monad of `inst` (`MonadReaderOf SubExpr m`'s
/// instance is its `read` action), `field` the `SubExpr` field index.
fn read_sub_expr_field(
    inst: lean_types::init::prelude::Monad<Obj>,
    read: lean_types::init::prelude::MonadReaderOf<Obj>,
    field: usize,
) -> Obj {
    use lean_types::init::prelude::{
        ApplicativeApi as _, BindApi as _, MonadApi as _, PureApi as _,
    };
    let bind = Closure::cast_ref(inst.to_bind().bind()).clone();
    let k = Closure::from_fn_with(vec![inst.into_obj()], 1, move |c, a| {
        let inst = lean_types::init::prelude::Monad::<Obj>::cast_ref(&c[0]);
        let pure = Closure::cast_ref(inst.to_applicative().to_pure().pure());
        let s = a[0].ctor().expect("a SubExpr").field(field).clone();
        pure.apply2(Obj::boxed(0), s)
    });
    bind.apply4(Obj::boxed(0), Obj::boxed(0), read.into_obj(), k.into_obj())
}

/// `SubExpr.getExpr : m Expr` (src/Lean/PrettyPrinter/Delaborator/SubExpr.lean): `return (←
/// readThe SubExpr).expr`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.getExpr", erased = [0], red_arg(x1, x2))]
pub fn sub_expr_get_expr(
    inst: lean_types::init::prelude::Monad<Obj>,
    read: lean_types::init::prelude::MonadReaderOf<Obj>,
) -> Obj {
    read_sub_expr_field(inst, read, 0)
}

/// `SubExpr.getPos : m Pos`: `return (← readThe SubExpr).pos`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.getPos", erased = [0], red_arg(x1, x2))]
pub fn sub_expr_get_pos(
    inst: lean_types::init::prelude::Monad<Obj>,
    read: lean_types::init::prelude::MonadReaderOf<Obj>,
) -> Obj {
    read_sub_expr_field(inst, read, 1)
}
