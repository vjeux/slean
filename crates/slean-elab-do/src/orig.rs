//! The compiled originals that ports hand their quotation-built cases to, before any effect.
//! While a batch is pending (`# pending` in ports.txt) these are the compiled declarations
//! themselves; once it is switched on, each calls its module's typed `originals` (the compiled
//! code, linked as `slean_lean_<symbol>`), since the `l_<symbol>` entry is the port.

use crate::dm::{DoElabM, R};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::lean::elab::binders::LetConfig;
use lean_types::lean::elab::builtin_do::r#let::LetOrReassign;
use lean_types::lean::elab::r#do::basic::DoElemCont;
use lean_types::lean::expr::Expr;

/// `elabDoLetOrReassign`, compiled.
pub fn elab_do_let_or_reassign(
    m: &mut DoElabM<'_>,
    config: LetConfig,
    let_or_reassign: LetOrReassign,
    decl: TSyntax,
    tk: Syntax,
    dec: DoElemCont,
) -> R<Expr> {
    crate::exports::lean_elab_builtindo_let::originals::elab_do_let_or_reassign(
        m,
        config,
        let_or_reassign,
        decl,
        tk,
        dec,
    )
}

/// `elabDoLetArrow`, compiled.
pub fn elab_do_let_arrow(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    crate::exports::lean_elab_builtindo_let::originals::elab_do_let_arrow(m, stx, dec)
}

/// `elabDoTry`, compiled.
pub fn elab_do_try(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    crate::exports::lean_elab_builtindo_trycatch::originals::elab_do_try(m, stx, dec)
}

/// `tryElabForwardApp?`, compiled.
pub fn try_elab_forward_app_q(
    m: &mut DoElabM<'_>,
    e: TSyntax,
    dec: DoElemCont,
) -> R<LOption<Expr>> {
    crate::exports::lean_elab_builtindo_forward::originals::try_elab_forward_app_q(m, e, dec)
}

/// `elabDoFor`, compiled.
pub fn elab_do_for(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    crate::exports::lean_elab_builtindo_for::originals::elab_do_for(m, stx, dec)
}

/// `ToCodeBlock.doSeqToCode` (legacy), compiled.
pub fn do_seq_to_code(
    m: &mut lean_types::monad::ToCodeBlockM<'_>,
    do_elems: lean_types::List<Syntax>,
) -> R<lean_types::lean::elab::r#do::legacy::CodeBlock> {
    crate::exports::lean_elab_do_legacy::originals::do_seq_to_code(m, do_elems)
}
