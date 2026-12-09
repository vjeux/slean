//! Port of part of Lean v4.36.0's `src/Lean/DocString/Extension.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0) on lean-obj's safe API: recognizing Verso doc comments and the nesting rules of
//! Verso module-doc snippets.

#![forbid(unsafe_code)]

use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Except, ExceptApi, Name, NameApi, Syntax, TSyntax, TSyntaxApi};
use lean_types::lean::doc_string::extension::{
    Snippet, SnippetApi, VersoModuleDocs, VersoModuleDocsApi,
};
use lean_types::prelude::*;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `isVersoDocComment stx`: the comment's body is a Verso body.
pub fn is_verso_doc_comment(stx: &Syntax) -> bool {
    let body = lean_calls::init::prelude::get_arg(stx, &Nat::small(1));
    lean_calls::init::prelude::is_of_kind(
        body,
        &name(&["Lean", "Parser", "Command", "versoCommentBody"]),
    )
}

/// `Snippet.canNestIn level snippet`: its first section is at most one level deeper.
pub fn snippet_can_nest_in(level: &Nat, snippet: &Snippet) -> bool {
    match snippet.sections().iter().next() {
        Some(s) => *s.fst() <= level.add(&Nat::small(1)),
        None => true,
    }
}

/// `Snippet.terminalNesting snippet`: the level of its last section.
pub fn snippet_terminal_nesting(snippet: &Snippet) -> Option<Nat> {
    let secs = snippet.sections();
    let n = secs.len();
    if n == 0 {
        None
    } else {
        secs.iter().nth(n - 1).map(|s| s.fst().clone())
    }
}

/// `VersoModuleDocs.terminalNesting docs`: the last snippet's terminal nesting that exists.
pub fn terminal_nesting(docs: &VersoModuleDocs) -> Option<Nat> {
    let snippets = docs.snippets();
    (0..PersistentArrayExt::size(snippets))
        .rev()
        .find_map(|i| snippets.get(i).and_then(snippet_terminal_nesting))
}

/// `VersoModuleDocs.canAdd docs snippet`.
pub fn can_add(docs: &VersoModuleDocs, snippet: &Snippet) -> bool {
    match terminal_nesting(docs) {
        Some(level) => snippet_can_nest_in(&level, snippet),
        None => true,
    }
}

/// Port entries of `Lean.DocString.Extension`, with abi-gen's signatures.
pub mod entries {
    use super::*;

    fn opt(o: Option<Nat>) -> lean_types::Option<Nat> {
        match o {
            Some(n) => lean_types::Option::some(n),
            None => lean_types::Option::none(),
        }
    }

    /// `isVersoDocComment`.
    pub fn is_verso_doc_comment(stx: &TSyntax) -> bool {
        super::is_verso_doc_comment(stx.raw())
    }
    /// `VersoModuleDocs.Snippet.canNestIn`.
    pub fn snippet_can_nest_in(level: &Nat, snippet: &Snippet) -> bool {
        super::snippet_can_nest_in(level, snippet)
    }
    /// `VersoModuleDocs.Snippet.terminalNesting`.
    pub fn snippet_terminal_nesting(snippet: &Snippet) -> lean_types::Option<Nat> {
        opt(super::snippet_terminal_nesting(snippet))
    }
    /// `VersoModuleDocs.terminalNesting`.
    pub fn terminal_nesting(docs: &VersoModuleDocs) -> lean_types::Option<Nat> {
        opt(super::terminal_nesting(docs))
    }
    /// `VersoModuleDocs.isEmpty`.
    pub fn is_empty(docs: &VersoModuleDocs) -> bool {
        PersistentArrayExt::size(docs.snippets()) == 0
    }
    /// `VersoModuleDocs.canAdd`.
    pub fn can_add(docs: &VersoModuleDocs, snippet: &Snippet) -> bool {
        super::can_add(docs, snippet)
    }
    /// `VersoModuleDocs.add`.
    pub fn add(docs: VersoModuleDocs, snippet: Snippet) -> Except<LString, VersoModuleDocs> {
        if !super::can_add(&docs, &snippet) {
            return Except::error(LString::new("Can't nest this snippet here"));
        }
        Except::ok(VersoModuleDocs::mk(docs.snippets().clone().push(snippet)))
    }
}
