//! Lean/Syntax.lean: ranges, source info updates, atom and identifier accessors, the
//! quotation and antiquotation recognizers and builders, syntax stacks and the `Traverser`
//! cursor. Equality with infos (`structRangeEq`, `eqWithInfo`), the leading/trailing updates
//! and `identComponents?` stay Lean's.

use super::closed::mk_name;
use lean_calls::init::prelude::name_append;
use lean_obj::{LArray, LString, LeanLazy, Nat};
use lean_types::init::prelude::{
    Name, NameApi, NameView, PosRaw, PosRawApi, SourceInfo, SourceInfoApi, SourceInfoView,
    SubstringRaw, Syntax, SyntaxApi, SyntaxView,
};
use lean_types::lean::syntax::{Range, RangeApi, Traverser, TraverserApi};
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};

type LOption<T> = lean_types::Option<T>;

macro_rules! names {
    ($($id:ident = $s:literal;)*) => {$(
        static $id: LeanLazy<Name> = LeanLazy::new(|| mk_name($s));
    )*};
}
macro_rules! strings {
    ($($id:ident = $s:literal;)*) => {$(
        static $id: LeanLazy<LString> = LeanLazy::new(|| LString::new($s));
    )*};
}
// Closed terms (spec 002 FR16): the literal kinds, the node kinds and the atoms these build.
names! {
    STR_LIT = "str";
    NUM_LIT = "num";
    CHAR_LIT = "char";
    NAME_LIT = "name";
    SCIENTIFIC_LIT = "scientific";
    NULL_KIND = "null";
    CHOICE_KIND = "choice";
    DYNAMIC_QUOT = "Lean.Parser.Term.dynamicQuot";
    HOLE = "Lean.Parser.Term.hole";
    TOKEN_ANTIQUOT = "token_antiquot";
    ANTIQUOT_SUFFIX_SPLICE = "antiquot_suffix_splice";
}
strings! {
    S_EMPTY = "";
}

fn byte_idx(p: &PosRaw) -> &Nat {
    p.byte_idx()
}

// ----- Ranges -----

/// `Syntax.Range.contains r pos includeStop`.
pub fn range_contains(r: &Range, pos: &PosRaw, include_stop: bool) -> bool {
    let (p, start, stop) = (byte_idx(pos), byte_idx(r.start()), byte_idx(r.stop()));
    start <= p && if include_stop { p <= stop } else { p < stop }
}
/// `Syntax.Range.includes super sub includeSuperStop includeSubStop`.
pub fn range_includes(
    sup: &Range,
    sub: &Range,
    include_super_stop: bool,
    include_sub_stop: bool,
) -> bool {
    let (sup_start, sup_stop) = (byte_idx(sup.start()), byte_idx(sup.stop()));
    let (sub_start, sub_stop) = (byte_idx(sub.start()), byte_idx(sub.stop()));
    sup_start <= sub_start
        && if include_super_stop && !include_sub_stop {
            *sub_stop <= sup_stop.add(&Nat::from_u64(1))
        } else if !include_super_stop && include_sub_stop {
            sub_stop < sup_stop
        } else {
            sub_stop <= sup_stop
        }
}
/// `Syntax.Range.overlaps first second includeFirstStop includeSecondStop`.
pub fn range_overlaps(
    first: &Range,
    second: &Range,
    include_first_stop: bool,
    include_second_stop: bool,
) -> bool {
    let (f_start, f_stop) = (byte_idx(first.start()), byte_idx(first.stop()));
    let (s_start, s_stop) = (byte_idx(second.start()), byte_idx(second.stop()));
    (if include_first_stop {
        s_start <= f_stop
    } else {
        s_start < f_stop
    }) && (if include_second_stop {
        f_start <= s_stop
    } else {
        f_start < s_stop
    })
}
/// `Syntax.Range.bsize r`.
pub fn range_bsize(r: &Range) -> Nat {
    byte_idx(r.stop()).sub(byte_idx(r.start()))
}

// ----- Source info -----

/// `SourceInfo.updateTrailing trailing info`.
pub fn source_info_update_trailing(trailing: SubstringRaw, info: SourceInfo) -> SourceInfo {
    match info.view() {
        SourceInfoView::Original {
            leading,
            pos,
            end_pos,
            ..
        } => SourceInfo::original(leading.clone(), pos.clone(), trailing, end_pos.clone()),
        _ => info,
    }
}
/// `SourceInfo.nonCanonicalSynthetic info`.
pub fn non_canonical_synthetic(info: SourceInfo) -> SourceInfo {
    match info.view() {
        SourceInfoView::Original { pos, end_pos, .. }
        | SourceInfoView::Synthetic { pos, end_pos, .. } => {
            SourceInfo::synthetic(pos.clone(), end_pos.clone(), false)
        }
        _ => SourceInfo::none(),
    }
}
/// `isLitKind k`.
pub fn is_lit_kind(k: &Name) -> bool {
    [&STR_LIT, &NUM_LIT, &CHAR_LIT, &NAME_LIT, &SCIENTIFIC_LIT]
        .into_iter()
        .any(|n| n.get() == k)
}

// ----- Accessors -----

fn args_of(stx: &Syntax) -> Option<&LArray<Syntax>> {
    match stx.view() {
        SyntaxView::Node { args, .. } => Some(args),
        _ => None,
    }
}
fn kind_of(stx: &Syntax) -> Option<&Name> {
    match stx.view() {
        SyntaxView::Node { kind, .. } => Some(kind),
        _ => None,
    }
}
/// `stx.getArg i` (`stx[i]`): `missing` out of range or off a node.
fn arg(stx: &Syntax, i: usize) -> Syntax {
    args_of(stx)
        .and_then(|a| a.get(i))
        .cloned()
        .unwrap_or_else(Syntax::missing)
}
fn num_args(stx: &Syntax) -> usize {
    args_of(stx).map_or(0, |a| a.len())
}
/// `stx.isOfKind k`: a node's kind (`missing`, atoms and identifiers have their own kinds).
fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    lean_calls::init::prelude::is_of_kind(stx.clone(), k)
}
fn get_id(stx: &Syntax) -> Name {
    match stx.view() {
        SyntaxView::Ident { val, .. } => val.clone(),
        _ => Name::anonymous(),
    }
}
fn is_ident(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Ident { .. })
}
fn is_atom(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Atom { .. })
}
fn set_arg(stx: Syntax, i: usize, v: Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, kind, args } if i < args.len() => {
            Syntax::node(info.clone(), kind.clone(), args.clone().set(i, v))
        }
        _ => stx,
    }
}
fn null_node(args: LArray<Syntax>) -> Syntax {
    Syntax::node(SourceInfo::none(), NULL_KIND.get().clone(), args)
}
/// `Syntax.getAtomVal stx`: `""` off an atom.
pub fn get_atom_val(stx: &Syntax) -> LString {
    match stx.view() {
        SyntaxView::Atom { val, .. } => val.clone(),
        _ => S_EMPTY.get().clone(),
    }
}
/// `Syntax.setAtomVal stx v`.
pub fn set_atom_val(stx: Syntax, v: LString) -> Syntax {
    match stx.view() {
        SyntaxView::Atom { info, .. } => Syntax::atom(info.clone(), v),
        _ => stx,
    }
}
/// `Syntax.getIdAt stx i`.
pub fn get_id_at(stx: &Syntax, i: &Nat) -> Name {
    get_id(&arg(stx, i.to_u64().map_or(usize::MAX, |i| i as usize)))
}
/// `Syntax.hasIdent id stx`.
pub fn has_ident(id: &Name, stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Ident { val, .. } => id == val,
        SyntaxView::Node { args, .. } => args.iter().any(|a| has_ident(id, a)),
        _ => false,
    }
}
/// `mkListNode args`: a null node.
pub fn mk_list_node(args: LArray<Syntax>) -> Syntax {
    null_node(args)
}
/// `Syntax.ofRange range canonical`: an empty synthetic atom.
pub fn of_range(range: Range, canonical: bool) -> Syntax {
    let info = SourceInfo::synthetic(range.start().clone(), range.stop().clone(), canonical);
    Syntax::atom(info, S_EMPTY.get().clone())
}

// ----- Quotations and antiquotations -----

/// The last string component of a node's kind, and the prefix before it.
fn kind_last(stx: &Syntax) -> Option<(&Name, &LString)> {
    match kind_of(stx)?.view() {
        NameView::Str { pre, str } => Some((pre, str)),
        _ => None,
    }
}
/// `Syntax.isQuot stx`: a `…quot` node or a dynamic quotation.
pub fn is_quot(stx: &Syntax) -> bool {
    kind_last(stx).is_some_and(|(_, s)| s.as_str() == "quot")
        || kind_of(stx).is_some_and(|k| k == DYNAMIC_QUOT.get())
}
/// `Syntax.getQuotContent stx`.
pub fn get_quot_content(stx: Syntax) -> Syntax {
    let stx = if num_args(&stx) == 1 {
        arg(&stx, 0)
    } else {
        stx
    };
    if is_of_kind(&stx, DYNAMIC_QUOT.get()) {
        arg(&stx, 3)
    } else {
        arg(&stx, 1)
    }
}
/// `Syntax.isAntiquot stx`.
pub fn is_antiquot(stx: &Syntax) -> bool {
    kind_last(stx).is_some_and(|(_, s)| s.as_str() == "antiquot")
}
/// `Syntax.isAntiquots stx`: an antiquotation or a choice of them.
pub fn is_antiquots(stx: Syntax) -> bool {
    let stx = &stx;
    is_antiquot(stx)
        || (is_of_kind(stx, CHOICE_KIND.get())
            && num_args(stx) > 0
            && args_of(stx).is_some_and(|a| a.iter().all(is_antiquot)))
}
/// `Syntax.getCanonicalAntiquot stx`.
pub fn get_canonical_antiquot(stx: Syntax) -> Syntax {
    if is_of_kind(&stx, CHOICE_KIND.get()) {
        arg(&stx, 0)
    } else {
        stx
    }
}
/// `Syntax.isEscapedAntiquot stx`.
pub fn is_escaped_antiquot(stx: &Syntax) -> bool {
    num_args(&arg(stx, 1)) > 0
}
/// `Syntax.unescapeAntiquot stx`: one `$` of nesting dropped.
pub fn unescape_antiquot(stx: Syntax) -> Syntax {
    if !is_antiquot(&stx) {
        return stx;
    }
    let mut nesting: Vec<Syntax> = args_of(&arg(&stx, 1))
        .map(|a| a.iter().cloned().collect())
        .unwrap_or_default();
    nesting.pop();
    set_arg(stx, 1, null_node(LArray::from_vec(nesting)))
}
/// `Syntax.getAntiquotTerm stx`.
pub fn get_antiquot_term(stx: &Syntax) -> Syntax {
    let e = if is_antiquot(stx) {
        arg(stx, 2)
    } else {
        arg(stx, 3)
    };
    if is_ident(&e) {
        e
    } else if is_atom(&e) {
        Syntax::node(
            SourceInfo::none(),
            HOLE.get().clone(),
            LArray::from_vec(vec![e]),
        )
    } else {
        arg(&e, 1)
    }
}
fn antiquot_kind(stx: &Syntax) -> Option<(Name, bool)> {
    let (pre, s) = kind_last(stx)?;
    if s.as_str() != "antiquot" {
        return None;
    }
    match pre.view() {
        NameView::Str { pre: k, str } if str.as_str() == "pseudo" => Some((k.clone(), true)),
        _ => Some((pre.clone(), false)),
    }
}
/// `Syntax.antiquotKind? stx`.
pub fn antiquot_kind_q(stx: &Syntax) -> LOption<Prod<Name, lean_types::Boxed<bool>>> {
    LOption::from_option(antiquot_kind(stx).map(|(k, p)| Prod::new(k, lean_types::Boxed::new(p))))
}
/// `Syntax.antiquotKinds stx`.
pub fn antiquot_kinds(stx: Syntax) -> List<Prod<Name, lean_types::Boxed<bool>>> {
    let stx = &stx;
    let pair = |(k, p): (Name, bool)| Prod::new(k, lean_types::Boxed::new(p));
    if is_of_kind(stx, CHOICE_KIND.get()) {
        List::from_vec(
            args_of(stx)
                .map(|a| a.iter().filter_map(antiquot_kind).map(pair).collect())
                .unwrap_or_default(),
        )
    } else {
        List::from_vec(antiquot_kind(stx).map(pair).into_iter().collect())
    }
}
fn kind_with_suffix(stx: &Syntax, suffix: &str) -> Option<Name> {
    kind_last(stx).and_then(|(pre, s)| (s.as_str() == suffix).then(|| pre.clone()))
}
/// `Syntax.antiquotSpliceKind? stx`.
pub fn antiquot_splice_kind_q(stx: &Syntax) -> LOption<Name> {
    LOption::from_option(kind_with_suffix(stx, "antiquot_scope"))
}
/// `Syntax.isAntiquotSplice stx`.
pub fn is_antiquot_splice(stx: &Syntax) -> bool {
    kind_with_suffix(stx, "antiquot_scope").is_some()
}
/// `Syntax.getAntiquotSpliceContents stx`.
pub fn get_antiquot_splice_contents(stx: &Syntax) -> LArray<Syntax> {
    args_of(&arg(stx, 3))
        .cloned()
        .unwrap_or_else(|| LArray::from_vec(Vec::new()))
}
/// `Syntax.getAntiquotSpliceSuffix stx`.
pub fn get_antiquot_splice_suffix(stx: &Syntax) -> Syntax {
    if is_antiquot_splice(stx) {
        arg(stx, 5)
    } else {
        arg(stx, 1)
    }
}
/// `Syntax.antiquotSuffixSplice? stx`.
pub fn antiquot_suffix_splice_q(stx: &Syntax) -> LOption<Name> {
    LOption::from_option(kind_with_suffix(stx, "antiquot_suffix_splice"))
}
/// `Syntax.isAntiquotSuffixSplice stx`.
pub fn is_antiquot_suffix_splice(stx: &Syntax) -> bool {
    kind_with_suffix(stx, "antiquot_suffix_splice").is_some()
}
/// `Syntax.getAntiquotSuffixSpliceInner stx`.
pub fn get_antiquot_suffix_splice_inner(stx: &Syntax) -> Syntax {
    arg(stx, 0)
}
/// `Syntax.mkAntiquotSuffixSpliceNode kind inner suffix`.
pub fn mk_antiquot_suffix_splice_node(kind: Name, inner: Syntax, suffix: LString) -> Syntax {
    let k = name_append(kind, ANTIQUOT_SUFFIX_SPLICE.get().clone());
    let atom = Syntax::atom(SourceInfo::none(), suffix);
    Syntax::node(SourceInfo::none(), k, LArray::from_vec(vec![inner, atom]))
}
/// `Syntax.isTokenAntiquot stx`.
pub fn is_token_antiquot(stx: Syntax) -> bool {
    is_of_kind(&stx, TOKEN_ANTIQUOT.get())
}
/// `Syntax.isAnyAntiquot stx`.
pub fn is_any_antiquot(stx: Syntax) -> bool {
    is_antiquot(&stx)
        || is_antiquot_splice(&stx)
        || is_antiquot_suffix_splice(&stx)
        || is_of_kind(&stx, TOKEN_ANTIQUOT.get())
}
/// `Syntax.Stack.matches stack pattern`: each given kind matches its element.
pub fn stack_matches(stack: List<Prod<Syntax, Nat>>, pattern: List<LOption<Name>>) -> bool {
    let (s, p): (Vec<_>, Vec<_>) = (stack.iter().collect(), pattern.iter().collect());
    s.len() >= p.len()
        && s.iter()
            .zip(p.iter())
            .all(|(e, k)| k.get().is_none_or(|k| is_of_kind(e.fst(), k)))
}

// ----- Traverser -----

/// `Syntax.Traverser.fromSyntax stx`.
pub fn traverser_from_syntax(stx: Syntax) -> Traverser {
    Traverser::mk(
        stx,
        LArray::from_vec(Vec::new()),
        LArray::from_vec(Vec::new()),
    )
}
/// `Syntax.Traverser.setCur t stx`.
pub fn traverser_set_cur(t: Traverser, stx: Syntax) -> Traverser {
    t.with_cur(stx)
}
fn down_u(t: Traverser, idx: usize) -> Traverser {
    let cur = t.cur().clone();
    let (parents, idxs) = (t.parents().clone(), t.idxs().clone());
    drop(t);
    let idxs = idxs.push(Nat::from_u64(idx as u64));
    if idx < num_args(&cur) {
        let child = arg(&cur, idx);
        Traverser::mk(
            child,
            parents.push(set_arg(cur, idx, Syntax::missing())),
            idxs,
        )
    } else {
        Traverser::mk(Syntax::missing(), parents.push(cur), idxs)
    }
}
/// `Syntax.Traverser.down t idx`.
pub fn traverser_down(t: Traverser, idx: Nat) -> Traverser {
    down_u(t, idx.to_u64().map_or(usize::MAX, |i| i as usize))
}
fn last_idx(t: &Traverser) -> Option<u64> {
    let n = t.idxs().len();
    t.idxs().get(n.checked_sub(1)?).and_then(|i| i.to_u64())
}
fn up_u(t: Traverser) -> Traverser {
    let n = t.parents().len();
    if n == 0 {
        return t;
    }
    let parent = t
        .parents()
        .get(n - 1)
        .cloned()
        .unwrap_or_else(Syntax::missing);
    let i = last_idx(&t).map_or(usize::MAX, |i| i as usize);
    let cur = if i < num_args(&parent) {
        set_arg(parent, i, t.cur().clone())
    } else {
        parent
    };
    let mut parents: Vec<Syntax> = t.parents().iter().cloned().collect();
    parents.pop();
    let mut idxs: Vec<Nat> = t.idxs().iter().cloned().collect();
    idxs.pop();
    Traverser::mk(cur, LArray::from_vec(parents), LArray::from_vec(idxs))
}
/// `Syntax.Traverser.up t`.
pub fn traverser_up(t: Traverser) -> Traverser {
    up_u(t)
}
/// `Syntax.Traverser.left t`.
pub fn traverser_left(t: Traverser) -> Traverser {
    if t.parents().is_empty() {
        return t;
    }
    let i = last_idx(&t).unwrap_or(0);
    down_u(up_u(t), i.saturating_sub(1) as usize)
}
/// `Syntax.Traverser.right t`.
pub fn traverser_right(t: Traverser) -> Traverser {
    if t.parents().is_empty() {
        return t;
    }
    let i = last_idx(&t).unwrap_or(0);
    down_u(up_u(t), (i + 1) as usize)
}
