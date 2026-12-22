//! `Lean.Elab.Quotation`'s quotation elaborators (src/Lean/Elab/Quotation.lean, `elab_stx_quot`:
//! `@[builtin_term_elab K] def elabQuot : TermElab := adaptExpander stxQuot.expand`, one per
//! quotation kind: `Term.quot`, `Tactic.quot`, `Tactic.quotSeq`, `Term.dynamicQuot` and
//! `Command.quot`). Their registrations are quotation/startup.rs's. Ported by compiler-ir
//! (kernel-perf's link-check slice).

use lean_obj::Value as _;
use lean_obj::closure::Closure;
use lean_types::Option as LOption;
use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::TermM;

lean_obj::import! {
    /// `stxQuot.expand` as a closure (`adaptExpander`'s expander).
    pap fn stx_quot_expand_pap() -> Closure = "l_Lean_Elab_Term_Quotation_stxQuot_expand___boxed" / 8;
}

/// `elabQuot stx expectedType?`: `adaptExpander stxQuot.expand`, the quotation expanded, then
/// elaborated under `withMacroExpansion`.
pub fn elab_quot(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr, Exception> {
    crate::elab::term::term_elab_m::adapt_expander(
        m,
        stx_quot_expand_pap().into_obj(),
        stx,
        expected_type_q,
    )
}

/// `elabQuot` of `Term.quot` (`` `(…) ``).
#[lean_obj::lean_export(
    "Lean.Elab.Term.Quotation.elabQuot._@.Lean.Elab.Quotation.3282600398._hygCtx._hyg.3",
    boxed
)]
pub fn elab_quot_term(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr, Exception> {
    elab_quot(m, stx, expected_type_q)
}

/// `elabQuot` of `Tactic.quot` (`` `(tactic| …) ``).
#[lean_obj::lean_export(
    "Lean.Elab.Term.Quotation.elabQuot._@.Lean.Elab.Quotation.3453465178._hygCtx._hyg.3",
    boxed
)]
pub fn elab_quot_tactic(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr, Exception> {
    elab_quot(m, stx, expected_type_q)
}

/// `elabQuot` of `Tactic.quotSeq`.
#[lean_obj::lean_export(
    "Lean.Elab.Term.Quotation.elabQuot._@.Lean.Elab.Quotation.2128791227._hygCtx._hyg.3",
    boxed
)]
pub fn elab_quot_tactic_seq(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr, Exception> {
    elab_quot(m, stx, expected_type_q)
}

/// `elabQuot` of `Term.dynamicQuot` (`` `(cat| …) ``).
#[lean_obj::lean_export(
    "Lean.Elab.Term.Quotation.elabQuot._@.Lean.Elab.Quotation.1964439861._hygCtx._hyg.3",
    boxed
)]
pub fn elab_quot_dynamic(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr, Exception> {
    elab_quot(m, stx, expected_type_q)
}

/// `elabQuot` of `Command.quot` (`` `(command| …) ``).
#[lean_obj::lean_export(
    "Lean.Elab.Term.Quotation.elabQuot._@.Lean.Elab.Quotation.360195806._hygCtx._hyg.3",
    boxed
)]
pub fn elab_quot_command(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr, Exception> {
    elab_quot(m, stx, expected_type_q)
}
