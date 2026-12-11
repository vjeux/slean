//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/SymM.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0), its two `MacroM` helpers: the expanders of `reportIssue!` and
//! `reportDbgIssue!` (kernel-perf track). They live here, not in slean-sym, because the
//! quotation builder ([`crate::quot`]) and [`MacroM`] do; their quotations are the compiled
//! ones' trees (`namespace Lean.Meta.Sym`, nothing open).

#![forbid(unsafe_code)]

use crate::macro_m::MacroM;
use crate::quot::{Quot, name};
use lean_types::init::prelude::{
    Context, Exception as MacroException, Name, Preresolved, PreresolvedApi, Result as EResult,
    State, Syntax, TSyntax,
};
use lean_types::prelude::*;

fn decl(parts: &[&str]) -> Preresolved {
    Preresolved::decl(name(parts), lean_types::List::nil())
}

fn namespace(parts: &[&str]) -> Preresolved {
    Preresolved::namespace(name(parts))
}

fn term_kind(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

/// The message term: `` `(m! $s) `` for an interpolated string, else `` `(($s : MessageData)) ``.
fn message_term(q: &Quot, s: Syntax) -> Syntax {
    if lean_calls::init::prelude::get_kind(s.clone()) == name(&["interpolatedStrKind"]) {
        return q.node(name(&["Lean", "termM!_"]), vec![q.atom("m!"), s]);
    }
    let hygiene = q.node(
        name(&["hygieneInfo"]),
        vec![q.ident_pre(
            "",
            Name::anonymous(),
            vec![namespace(&["Lean", "Meta", "Sym"])],
        )],
    );
    let ty = q.ident_pre(
        "MessageData",
        name(&["MessageData"]),
        vec![
            decl(&["Lean", "MessageData"]),
            namespace(&["Lean", "MessageData"]),
        ],
    );
    q.node(
        term_kind("typeAscription"),
        vec![
            q.node(term_kind("hygienicLParen"), vec![q.atom("("), hygiene]),
            s,
            q.atom(":"),
            q.null(vec![ty]),
            q.atom(")"),
        ],
    )
}

/// `` `(doElem| $f $msg) `` for the report function `f` (`Sym.f`, resolving to `Lean.Meta.Sym.f`).
fn report(q: &Quot, f: &str, msg: Syntax) -> Syntax {
    let raw = format!("Sym.{f}");
    let fun = q.ident_pre(
        &raw,
        name(&["Sym", f]),
        vec![decl(&["Lean", "Meta", "Sym", f])],
    );
    q.node(
        term_kind("doExpr"),
        vec![q.node(term_kind("app"), vec![fun, q.null(vec![msg])])],
    )
}

/// `expandReport…Macro s` with the report function `f`: two quotations, each run in the
/// macro's context.
fn expand(ctx: &Context, st: State, s: Syntax, f: &str) -> EResult<MacroException, State, TSyntax> {
    let m = MacroM::new(ctx, st);
    let msg = message_term(&m.quot(), s);
    let r = report(&m.quot(), f, msg);
    m.finish(Ok(TSyntax::from_obj(r.into_obj())))
}

/// Port entries.
pub mod entries {
    use super::*;

    /// `expandReportIssueMacro s` (private): `Sym.reportIssueIfVerbose msg`.
    pub fn expand_report_issue_macro(
        s: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, TSyntax> {
        expand(ctx, st, s, "reportIssueIfVerbose")
    }

    /// `expandReportDbgIssueMacro s`: `Sym.reportDbgIssue msg`.
    pub fn expand_report_dbg_issue_macro(
        s: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, TSyntax> {
        expand(ctx, st, s, "reportDbgIssue")
    }
}
