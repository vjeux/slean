//! `Lean.Syntax`'s accessors the tactic ports use (`Init/Prelude.lean`, `Init/Meta/Defs.lean`),
//! over lean-types' views: `stx[i]`, `getArgs`, `getKind`, `isOfKind`, `isNone`, `getId`,
//! `getOptional?`, `getPos?` and `replaceRef`.

use crate::tactic::calls;
use lean_obj::{LArray, LString, LeanStatic};
use lean_types::init::prelude::{
    Name, NameApi, SourceInfo, SourceInfoView, Syntax, SyntaxApi, SyntaxView,
};
use lean_types::prelude::*;

static NULL_KIND: LeanStatic<Name> = LeanStatic::new();
static IDENT_KIND: LeanStatic<Name> = LeanStatic::new();
static MISSING: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NULL_KIND.set(crate::tactic::names::simple("null"));
    IDENT_KIND.set(crate::tactic::names::simple("ident"));
    MISSING.set(crate::tactic::names::simple("missing"));
}

/// `nullKind`.
pub fn null_kind() -> &'static Name {
    NULL_KIND.get()
}

/// `Syntax.missing`.
pub fn missing() -> Syntax {
    Syntax::missing()
}

/// `stx[i]` (`getArg`): `missing` out of range or on a leaf.
pub fn arg(stx: &Syntax, i: usize) -> Syntax {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.get(i).cloned().unwrap_or_else(missing),
        _ => missing(),
    }
}

/// `stx.getArgs`.
pub fn args(stx: &Syntax) -> LArray<Syntax> {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.clone(),
        _ => LArray::new(),
    }
}

/// `stx.getNumArgs`.
pub fn num_args(stx: &Syntax) -> usize {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.len(),
        _ => 0,
    }
}

/// `stx.getKind`: a node's kind, or the pseudo-kinds `` `missing ``, the atom's text and `ident`.
pub fn kind(stx: &Syntax) -> Name {
    match stx.view() {
        SyntaxView::Node { kind, .. } => kind.clone(),
        SyntaxView::Missing => MISSING.get().clone(),
        SyntaxView::Atom { val, .. } => Name::str(crate::tactic::names::anonymous(), val.clone()),
        SyntaxView::Ident { .. } => IDENT_KIND.get().clone(),
        _ => unreachable!(),
    }
}

/// `stx.isOfKind k`.
pub fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    match stx.view() {
        // The common case without building the pseudo-kind.
        SyntaxView::Node { kind, .. } => calls::name_beq(kind, k),
        _ => calls::name_beq(&self::kind(stx), k),
    }
}

/// A node of kind `k`, as a quotation pattern matches one (Lean v4.36.0's
/// `src/Lean/Elab/Quotation.lean`): the kind decides, and the arity `n` only for a null node,
/// whose kind says nothing of its shape (an optional's, a group's). A partial node the parser's
/// error recovery leaves keeps its kind and lacks arguments, which read as `missing` (spec 023
/// FR93). Not `Syntax.isNodeOf`, which Lean's elaborators do not call.
pub fn is_node_of(stx: &Syntax, k: &Name, n: usize) -> bool {
    is_of_kind(stx, k) && (!calls::name_beq(k, NULL_KIND.get()) || num_args(stx) == n)
}

/// `stx.isNone`: an empty null node, or `missing`.
pub fn is_none(stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => {
            calls::name_beq(kind, NULL_KIND.get()) && args.is_empty()
        }
        SyntaxView::Missing => true,
        _ => false,
    }
}

/// `$[ … ]?` of `n` parts, as a quotation pattern matches it (Lean v4.36.0's
/// `src/Lean/Elab/Quotation.lean`): `Some(None)` when `stx.isNone` (an empty null node, or
/// `missing`), `Some(Some(stx))` for a null node of the `n` parts, and `None`, which fails the
/// pattern, for any other node: a partial group the parser's error recovery left (spec 023 FR93).
pub fn match_optional(stx: &Syntax, n: usize) -> Option<Option<Syntax>> {
    if is_none(stx) {
        return Some(None);
    }
    matches_null(stx, n).then(|| Some(stx.clone()))
}

/// `$[$x:k]?`, as [`match_optional`]: the one part is a node of kind `k`.
pub fn match_optional_kind(stx: &Syntax, k: &Name) -> Option<Option<Syntax>> {
    match match_optional(stx, 1)? {
        Some(g) => is_of_kind(&arg(&g, 0), k).then(|| Some(arg(&g, 0))),
        None => Some(None),
    }
}

/// `stx.matchesNull n`: a null node of `n` arguments, which `missing` is not.
pub fn matches_null(stx: &Syntax, n: usize) -> bool {
    is_node_of(stx, NULL_KIND.get(), n)
}

/// `stx.getOptional?`: the one argument of a null node with one argument.
pub fn get_optional(stx: &Syntax) -> Option<Syntax> {
    match stx.view() {
        SyntaxView::Node { kind, args, .. }
            if calls::name_beq(kind, NULL_KIND.get()) && args.len() == 1 =>
        {
            args.get(0).cloned()
        }
        _ => None,
    }
}

/// `stx.isIdent`.
pub fn is_ident(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Ident { .. })
}

/// `stx.getId`: an identifier's name, anonymous otherwise.
pub fn get_id(stx: &Syntax) -> Name {
    match stx.view() {
        SyntaxView::Ident { val, .. } => val.clone(),
        _ => crate::tactic::names::anonymous(),
    }
}

/// `stx.getHeadInfo?`: the first leaf's info, or a node's own when it has one.
pub fn head_info(stx: &Syntax) -> Option<SourceInfo> {
    match stx.view() {
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => Some(info.clone()),
        SyntaxView::Node { info, args, .. } => {
            if matches!(info.view(), SourceInfoView::None) {
                args.iter().find_map(head_info)
            } else {
                Some(info.clone())
            }
        }
        _ => None,
    }
}

/// `stx.getPos?` (`canonicalOnly := false`): whether the syntax has a start position.
pub fn has_pos(stx: &Syntax) -> bool {
    head_info(stx).is_some_and(|i| !matches!(i.view(), SourceInfoView::None))
}

/// `replaceRef ref oldRef`: `ref` when it has a position, `oldRef` otherwise.
pub fn replace_ref(r: &Syntax, old: &Syntax) -> Syntax {
    if has_pos(r) { r.clone() } else { old.clone() }
}

/// An atom (`mkAtom`): no source info.
pub fn atom(s: &str) -> Syntax {
    Syntax::atom(SourceInfo::none(), LString::new(s))
}

/// `stx.getSepArgs`: the arguments at even positions (separators dropped).
pub fn sep_args(stx: &Syntax) -> Vec<Syntax> {
    args(stx).iter().step_by(2).cloned().collect()
}

/// `mkNullNode args`.
pub fn mk_null_node(args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    Syntax::node(
        SourceInfo::none(),
        null_kind().clone(),
        LArray::from_vec(args),
    )
}

/// `stx.setArg i arg`.
pub fn set_arg(stx: Syntax, i: usize, arg: Syntax) -> Syntax {
    slean_init::core_data::init::syntax::syntax_set_arg(stx, &lean_obj::Nat::small(i), arg)
}
