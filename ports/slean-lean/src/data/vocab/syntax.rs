//! Lean/Syntax.lean: ranges, source info updates, atom and identifier accessors, the
//! quotation and antiquotation recognizers and builders, syntax stacks and the `Traverser`
//! cursor. Equality with infos (`structRangeEq`, `eqWithInfo`), the leading/trailing updates
//! and `identComponents?` stay Lean's.

use super::closed::mk_name;
use lean_obj::{LArray, LString, LeanLazy, Nat};
use lean_types::init::prelude::{
    Name, NameApi, NameView, PosRaw, PosRawApi, Preresolved, PreresolvedView, SourceInfo,
    SourceInfoApi, SourceInfoView, SubstringRaw, SubstringRawApi, Syntax, SyntaxApi, SyntaxView,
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
    ANTIQUOT_SPLICE = "antiquot_splice";
    ANTIQUOT_NESTED_EXPR = "antiquotNestedExpr";
    ANTIQUOT_NAME = "antiquotName";
    PSEUDO = "pseudo";
    ANTIQUOT = "antiquot";
}
strings! {
    S_EMPTY = "";
}

fn byte_idx(p: &PosRaw) -> &Nat {
    p.byte_idx()
}

// ----- Ranges -----

/// `Syntax.Range.contains r pos includeStop`.
#[lean_obj::lean_export("Lean.Syntax.Range.contains", boxed)]
pub fn range_contains(r: &Range, pos: &PosRaw, include_stop: bool) -> bool {
    let (p, start, stop) = (byte_idx(pos), byte_idx(r.start()), byte_idx(r.stop()));
    start <= p && if include_stop { p <= stop } else { p < stop }
}
/// `Syntax.Range.includes super sub includeSuperStop includeSubStop`.
#[lean_obj::lean_export("Lean.Syntax.Range.includes", boxed)]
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
#[lean_obj::lean_export("Lean.Syntax.Range.overlaps", boxed)]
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
#[lean_obj::lean_export("Lean.Syntax.Range.bsize", boxed)]
pub fn range_bsize(r: &Range) -> Nat {
    byte_idx(r.stop()).sub(byte_idx(r.start()))
}

// ----- Source info -----

/// `SourceInfo.updateTrailing trailing info`.
#[lean_obj::lean_export("Lean.SourceInfo.updateTrailing")]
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
#[lean_obj::lean_export("Lean.SourceInfo.nonCanonicalSynthetic")]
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
#[lean_obj::lean_export("Lean.isLitKind", boxed)]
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
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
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
/// `stx.setArg i v`: `node info k (args.setD i v)`, other syntax unchanged. In place when `stx`
/// and its arguments are exclusive, as Lean's compiled `setArg` reuses them; cloning the
/// arguments made every call copy the whole array (quadratic for the syntax traverser on wide
/// nodes, perf/OPPORTUNITIES.md).
fn set_arg(stx: Syntax, i: usize, v: Syntax) -> Syntax {
    if !matches!(stx.view(), SyntaxView::Node { args, .. } if i < args.len()) {
        return stx;
    }
    // `Syntax.node`'s fields: info, kind, args.
    const ARGS: usize = 2;
    let mut o = stx.into_obj();
    {
        let mut fields = o.make_mut().expect("a Syntax.node");
        let args = LArray::<Syntax>::from_obj(fields.take(ARGS));
        fields.set(ARGS, args.set(i, v).into_obj());
    }
    Syntax::from_obj(o)
}
fn null_node(args: LArray<Syntax>) -> Syntax {
    Syntax::node(SourceInfo::none(), NULL_KIND.get().clone(), args)
}
/// `Syntax.getAtomVal stx`: `""` off an atom.
#[lean_obj::lean_export("Lean.Syntax.getAtomVal", boxed)]
pub fn get_atom_val(stx: &Syntax) -> LString {
    match stx.view() {
        SyntaxView::Atom { val, .. } => val.clone(),
        _ => S_EMPTY.get().clone(),
    }
}
/// `Syntax.setAtomVal stx v`.
#[lean_obj::lean_export("Lean.Syntax.setAtomVal")]
pub fn set_atom_val(stx: Syntax, v: LString) -> Syntax {
    match stx.view() {
        SyntaxView::Atom { info, .. } => Syntax::atom(info.clone(), v),
        _ => stx,
    }
}
/// `Syntax.getIdAt stx i`.
#[lean_obj::lean_export("Lean.Syntax.getIdAt", boxed)]
pub fn get_id_at(stx: &Syntax, i: &Nat) -> Name {
    get_id(&arg(stx, i.to_u64().map_or(usize::MAX, |i| i as usize)))
}
/// `Syntax.hasIdent id stx`.
#[lean_obj::lean_export("Lean.Syntax.hasIdent", boxed)]
pub fn has_ident(id: &Name, stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Ident { val, .. } => id == val,
        SyntaxView::Node { args, .. } => args.iter().any(|a| has_ident(id, a)),
        _ => false,
    }
}
/// `mkListNode args`: a null node.
#[lean_obj::lean_export("Lean.mkListNode")]
pub fn mk_list_node(args: LArray<Syntax>) -> Syntax {
    null_node(args)
}
/// `Syntax.ofRange range canonical`: an empty synthetic atom.
#[lean_obj::lean_export("Lean.Syntax.ofRange", boxed)]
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
#[lean_obj::lean_export("Lean.Syntax.isQuot", boxed)]
pub fn is_quot(stx: &Syntax) -> bool {
    kind_last(stx).is_some_and(|(_, s)| s.as_str() == "quot")
        || kind_of(stx).is_some_and(|k| k == DYNAMIC_QUOT.get())
}
/// `Syntax.getQuotContent stx`.
#[lean_obj::lean_export("Lean.Syntax.getQuotContent")]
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
#[lean_obj::lean_export("Lean.Syntax.isAntiquot", boxed)]
pub fn is_antiquot(stx: &Syntax) -> bool {
    kind_last(stx).is_some_and(|(_, s)| s.as_str() == "antiquot")
}
/// `Syntax.isAntiquots stx`: an antiquotation or a choice of them.
#[lean_obj::lean_export("Lean.Syntax.isAntiquots", boxed)]
pub fn is_antiquots(stx: Syntax) -> bool {
    let stx = &stx;
    is_antiquot(stx)
        || (is_of_kind(stx, CHOICE_KIND.get())
            && num_args(stx) > 0
            && args_of(stx).is_some_and(|a| a.iter().all(is_antiquot)))
}
/// `Syntax.getCanonicalAntiquot stx`.
#[lean_obj::lean_export("Lean.Syntax.getCanonicalAntiquot")]
pub fn get_canonical_antiquot(stx: Syntax) -> Syntax {
    if is_of_kind(&stx, CHOICE_KIND.get()) {
        arg(&stx, 0)
    } else {
        stx
    }
}
/// `Syntax.isEscapedAntiquot stx`.
#[lean_obj::lean_export("Lean.Syntax.isEscapedAntiquot", boxed)]
pub fn is_escaped_antiquot(stx: &Syntax) -> bool {
    num_args(&arg(stx, 1)) > 0
}
/// `Syntax.unescapeAntiquot stx`: one `$` of nesting dropped.
#[lean_obj::lean_export("Lean.Syntax.unescapeAntiquot")]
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
#[lean_obj::lean_export("Lean.Syntax.getAntiquotTerm", boxed)]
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
#[lean_obj::lean_export("Lean.Syntax.antiquotKind?", boxed)]
pub fn antiquot_kind_q(stx: &Syntax) -> LOption<Prod<Name, lean_types::Boxed<bool>>> {
    LOption::from_option(antiquot_kind(stx).map(|(k, p)| Prod::new(k, lean_types::Boxed::new(p))))
}
/// `Syntax.antiquotKinds stx`.
#[lean_obj::lean_export("Lean.Syntax.antiquotKinds")]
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
#[lean_obj::lean_export("Lean.Syntax.antiquotSpliceKind?", boxed)]
pub fn antiquot_splice_kind_q(stx: &Syntax) -> LOption<Name> {
    LOption::from_option(kind_with_suffix(stx, "antiquot_scope"))
}
/// `Syntax.isAntiquotSplice stx`.
#[lean_obj::lean_export("Lean.Syntax.isAntiquotSplice", boxed)]
pub fn is_antiquot_splice(stx: &Syntax) -> bool {
    kind_with_suffix(stx, "antiquot_scope").is_some()
}
/// `Syntax.getAntiquotSpliceContents stx`.
#[lean_obj::lean_export("Lean.Syntax.getAntiquotSpliceContents", boxed)]
pub fn get_antiquot_splice_contents(stx: &Syntax) -> LArray<Syntax> {
    args_of(&arg(stx, 3))
        .cloned()
        .unwrap_or_else(|| LArray::from_vec(Vec::new()))
}
/// `Syntax.getAntiquotSpliceSuffix stx`.
#[lean_obj::lean_export("Lean.Syntax.getAntiquotSpliceSuffix", boxed)]
pub fn get_antiquot_splice_suffix(stx: &Syntax) -> Syntax {
    if is_antiquot_splice(stx) {
        arg(stx, 5)
    } else {
        arg(stx, 1)
    }
}
/// `Syntax.antiquotSuffixSplice? stx`.
#[lean_obj::lean_export("Lean.Syntax.antiquotSuffixSplice?", boxed)]
pub fn antiquot_suffix_splice_q(stx: &Syntax) -> LOption<Name> {
    LOption::from_option(kind_with_suffix(stx, "antiquot_suffix_splice"))
}
/// `Syntax.isAntiquotSuffixSplice stx`.
#[lean_obj::lean_export("Lean.Syntax.isAntiquotSuffixSplice", boxed)]
pub fn is_antiquot_suffix_splice(stx: &Syntax) -> bool {
    kind_with_suffix(stx, "antiquot_suffix_splice").is_some()
}
/// `Syntax.getAntiquotSuffixSpliceInner stx`.
#[lean_obj::lean_export("Lean.Syntax.getAntiquotSuffixSpliceInner", boxed)]
pub fn get_antiquot_suffix_splice_inner(stx: &Syntax) -> Syntax {
    arg(stx, 0)
}
/// `Syntax.mkAntiquotSuffixSpliceNode kind inner suffix`.
#[lean_obj::lean_export("Lean.Syntax.mkAntiquotSuffixSpliceNode")]
pub fn mk_antiquot_suffix_splice_node(kind: Name, inner: Syntax, suffix: LString) -> Syntax {
    let k = slean_init::core_data::init::prelude::name_append(
        kind,
        ANTIQUOT_SUFFIX_SPLICE.get().clone(),
    );
    let atom = Syntax::atom(SourceInfo::none(), suffix);
    Syntax::node(SourceInfo::none(), k, LArray::from_vec(vec![inner, atom]))
}
/// `Syntax.isTokenAntiquot stx`.
#[lean_obj::lean_export("Lean.Syntax.isTokenAntiquot", boxed)]
pub fn is_token_antiquot(stx: Syntax) -> bool {
    is_of_kind(&stx, TOKEN_ANTIQUOT.get())
}
/// `Syntax.isAnyAntiquot stx`.
#[lean_obj::lean_export("Lean.Syntax.isAnyAntiquot", boxed)]
pub fn is_any_antiquot(stx: Syntax) -> bool {
    is_antiquot(&stx)
        || is_antiquot_splice(&stx)
        || is_antiquot_suffix_splice(&stx)
        || is_of_kind(&stx, TOKEN_ANTIQUOT.get())
}
/// `Syntax.Stack.matches stack pattern`: each given kind matches its element.
#[lean_obj::lean_export("Lean.Syntax.Stack.matches", boxed)]
pub fn stack_matches(stack: List<Prod<Syntax, Nat>>, pattern: List<LOption<Name>>) -> bool {
    let (s, p): (Vec<_>, Vec<_>) = (stack.iter().collect(), pattern.iter().collect());
    s.len() >= p.len()
        && s.iter()
            .zip(p.iter())
            .all(|(e, k)| k.get().is_none_or(|k| is_of_kind(e.fst(), k)))
}

// ----- Traverser -----

/// `Syntax.Traverser.fromSyntax stx`.
#[lean_obj::lean_export("Lean.Syntax.Traverser.fromSyntax")]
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
#[lean_obj::lean_export("Lean.Syntax.Traverser.down")]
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
    let i = last_idx(&t).map_or(usize::MAX, |i| i as usize);
    let (cur, mut parents, mut idxs) = (t.cur().clone(), t.parents().clone(), t.idxs().clone());
    drop(t);
    // `t.parents.back!` moved out of the popped array: when the traverser was exclusive, so are
    // its arrays and the parent, and `setArg` and both pops update them in place (Lean's compiled
    // `up` reads `back!` with a new reference, so its `setArg` copies the parent's arguments).
    let parent = parents.make_mut().pop().unwrap_or_else(Syntax::missing);
    idxs.make_mut().pop();
    let cur = if i < num_args(&parent) {
        set_arg(parent, i, cur)
    } else {
        parent
    };
    Traverser::mk(cur, parents, idxs)
}
/// `Syntax.Traverser.up t`.
#[lean_obj::lean_export("Lean.Syntax.Traverser.up")]
pub fn traverser_up(t: Traverser) -> Traverser {
    up_u(t)
}
/// `Syntax.Traverser.left t`.
#[lean_obj::lean_export("Lean.Syntax.Traverser.left")]
pub fn traverser_left(t: Traverser) -> Traverser {
    if t.parents().is_empty() {
        return t;
    }
    let i = last_idx(&t).unwrap_or(0);
    down_u(up_u(t), i.saturating_sub(1) as usize)
}
/// `Syntax.Traverser.right t`.
#[lean_obj::lean_export("Lean.Syntax.Traverser.right")]
pub fn traverser_right(t: Traverser) -> Traverser {
    if t.parents().is_empty() {
        return t;
    }
    let i = last_idx(&t).unwrap_or(0);
    down_u(up_u(t), (i + 1) as usize)
}

// ----- Positions, equality and trailing whitespace -----

/// `SourceInfo.getPos? info canonicalOnly` (Init/Prelude.lean).
fn info_pos(info: &SourceInfo, canonical_only: bool) -> Option<&PosRaw> {
    match info.view() {
        SourceInfoView::Original { pos, .. } => Some(pos),
        SourceInfoView::Synthetic { pos, canonical, .. } if canonical || !canonical_only => {
            Some(pos)
        }
        _ => None,
    }
}
/// `SourceInfo.getTailPos? info canonicalOnly`.
fn info_tail_pos(info: &SourceInfo, canonical_only: bool) -> Option<&PosRaw> {
    match info.view() {
        SourceInfoView::Original { end_pos, .. } => Some(end_pos),
        SourceInfoView::Synthetic {
            end_pos, canonical, ..
        } if canonical || !canonical_only => Some(end_pos),
        _ => None,
    }
}
/// `SourceInfo.getTrailingTailPos? info canonicalOnly`.
fn info_trailing_tail_pos(info: &SourceInfo, canonical_only: bool) -> Option<&PosRaw> {
    match info.view() {
        SourceInfoView::Original { trailing, .. } => Some(trailing.stop_pos()),
        _ => info_tail_pos(info, canonical_only),
    }
}
fn mk_range(start: &PosRaw, stop: &PosRaw) -> Range {
    Range::mk(start.clone(), stop.clone())
}
/// `SourceInfo.getRange? canonicalOnly info`.
#[lean_obj::lean_export("Lean.SourceInfo.getRange?", boxed)]
pub fn source_info_get_range_q(canonical_only: bool, info: &SourceInfo) -> LOption<Range> {
    LOption::from_option(
        info_pos(info, canonical_only)
            .zip(info_tail_pos(info, canonical_only))
            .map(|(a, b)| mk_range(a, b)),
    )
}
/// `SourceInfo.getRangeWithTrailing? canonicalOnly info`.
#[lean_obj::lean_export("Lean.SourceInfo.getRangeWithTrailing?", boxed)]
pub fn source_info_get_range_with_trailing_q(
    canonical_only: bool,
    info: &SourceInfo,
) -> LOption<Range> {
    LOption::from_option(
        info_pos(info, canonical_only)
            .zip(info_trailing_tail_pos(info, canonical_only))
            .map(|(a, b)| mk_range(a, b)),
    )
}
/// `info.getRange? == info'.getRange?` (byte positions).
fn same_range(a: &SourceInfo, b: &SourceInfo) -> bool {
    let r = |i: &SourceInfo| {
        info_pos(i, false)
            .zip(info_tail_pos(i, false))
            .map(|(p, q)| (byte_idx(p).clone(), byte_idx(q).clone()))
    };
    r(a) == r(b)
}
/// `Substring.Raw`'s `==`: the same bytes (`bsize` and `substrEq`).
fn substring_eq(a: &SubstringRaw, b: &SubstringRaw) -> bool {
    let span = |s: &SubstringRaw| -> Option<(usize, usize)> {
        let start = usize::try_from(byte_idx(s.start_pos()).to_u64()?).ok()?;
        let stop = usize::try_from(byte_idx(s.stop_pos()).to_u64()?).ok()?;
        Some((start, stop.saturating_sub(start)))
    };
    match (span(a), span(b)) {
        (Some((sa, la)), Some((sb, lb))) if la == lb => {
            let (xa, xb) = (a.str().as_str().as_bytes(), b.str().as_str().as_bytes());
            match (xa.get(sa..sa + la), xb.get(sb..sb + lb)) {
                (Some(p), Some(q)) => p == q,
                // `substrEq` reads past the end as unequal bytes.
                _ => false,
            }
        }
        _ => false,
    }
}
/// The derived `SourceInfo` `==`.
fn source_info_eq(a: &SourceInfo, b: &SourceInfo) -> bool {
    match (a.view(), b.view()) {
        (
            SourceInfoView::Original {
                leading: l1,
                pos: p1,
                trailing: t1,
                end_pos: e1,
            },
            SourceInfoView::Original {
                leading: l2,
                pos: p2,
                trailing: t2,
                end_pos: e2,
            },
        ) => {
            substring_eq(l1, l2)
                && byte_idx(p1) == byte_idx(p2)
                && substring_eq(t1, t2)
                && byte_idx(e1) == byte_idx(e2)
        }
        (
            SourceInfoView::Synthetic {
                pos: p1,
                end_pos: e1,
                canonical: c1,
            },
            SourceInfoView::Synthetic {
                pos: p2,
                end_pos: e2,
                canonical: c2,
            },
        ) => byte_idx(p1) == byte_idx(p2) && byte_idx(e1) == byte_idx(e2) && c1 == c2,
        (SourceInfoView::None, SourceInfoView::None) => true,
        _ => false,
    }
}
/// The derived `Syntax.Preresolved` list `==`.
fn preresolved_eq(a: &List<Preresolved>, b: &List<Preresolved>) -> bool {
    let (va, vb): (Vec<_>, Vec<_>) = (a.iter().collect(), b.iter().collect());
    va.len() == vb.len()
        && va
            .iter()
            .zip(vb.iter())
            .all(|(x, y)| match (x.view(), y.view()) {
                (PreresolvedView::Namespace { ns: n1 }, PreresolvedView::Namespace { ns: n2 }) => {
                    n1 == n2
                }
                (
                    PreresolvedView::Decl { n: n1, fields: f1 },
                    PreresolvedView::Decl { n: n2, fields: f2 },
                ) => {
                    n1 == n2 && {
                        let (g1, g2): (Vec<_>, Vec<_>) = (f1.iter().collect(), f2.iter().collect());
                        g1.len() == g2.len()
                            && g1
                                .iter()
                                .zip(g2.iter())
                                .all(|(s, t)| s.as_str() == t.as_str())
                    }
                }
                _ => false,
            })
}
/// `Syntax.structRangeEq a b`: the same trees and position ranges, whitespace aside.
#[lean_obj::lean_export("Lean.Syntax.structRangeEq", boxed)]
pub fn struct_range_eq(a: Syntax, b: Syntax) -> bool {
    struct_range_eq_u(&a, &b)
}
fn struct_range_eq_u(a: &Syntax, b: &Syntax) -> bool {
    match (a.view(), b.view()) {
        (SyntaxView::Missing, SyntaxView::Missing) => true,
        (
            SyntaxView::Node {
                info: i1,
                kind: k1,
                args: a1,
            },
            SyntaxView::Node {
                info: i2,
                kind: k2,
                args: a2,
            },
        ) => {
            same_range(i1, i2)
                && k1 == k2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| struct_range_eq_u(x, y))
        }
        (SyntaxView::Atom { info: i1, val: v1 }, SyntaxView::Atom { info: i2, val: v2 }) => {
            same_range(i1, i2) && v1.as_str() == v2.as_str()
        }
        (
            SyntaxView::Ident {
                info: i1,
                raw_val: r1,
                val: v1,
                preresolved: p1,
            },
            SyntaxView::Ident {
                info: i2,
                raw_val: r2,
                val: v2,
                preresolved: p2,
            },
        ) => same_range(i1, i2) && substring_eq(r1, r2) && v1 == v2 && preresolved_eq(p1, p2),
        _ => false,
    }
}
/// `Syntax.eqWithInfo a b`: the same trees and source infos.
#[lean_obj::lean_export("Lean.Syntax.eqWithInfo", boxed)]
pub fn eq_with_info(a: Syntax, b: Syntax) -> bool {
    eq_with_info_u(&a, &b)
}
fn eq_with_info_u(a: &Syntax, b: &Syntax) -> bool {
    match (a.view(), b.view()) {
        (SyntaxView::Missing, SyntaxView::Missing) => true,
        (
            SyntaxView::Node {
                info: i1,
                kind: k1,
                args: a1,
            },
            SyntaxView::Node {
                info: i2,
                kind: k2,
                args: a2,
            },
        ) => {
            source_info_eq(i1, i2)
                && k1 == k2
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(x, y)| eq_with_info_u(x, y))
        }
        (SyntaxView::Atom { info: i1, val: v1 }, SyntaxView::Atom { info: i2, val: v2 }) => {
            source_info_eq(i1, i2) && v1.as_str() == v2.as_str()
        }
        (
            SyntaxView::Ident {
                info: i1,
                raw_val: r1,
                val: v1,
                preresolved: p1,
            },
            SyntaxView::Ident {
                info: i2,
                raw_val: r2,
                val: v2,
                preresolved: p2,
            },
        ) => source_info_eq(i1, i2) && substring_eq(r1, r2) && v1 == v2 && preresolved_eq(p1, p2),
        _ => false,
    }
}
/// `Syntax.updateTrailing trailing stx`: the trailing whitespace of the last token.
#[lean_obj::lean_export("Lean.Syntax.updateTrailing")]
pub fn update_trailing(trailing: SubstringRaw, stx: Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Atom { info, val } => Syntax::atom(
            source_info_update_trailing(trailing, info.clone()),
            val.clone(),
        ),
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => Syntax::ident(
            source_info_update_trailing(trailing, info.clone()),
            raw_val.clone(),
            val.clone(),
            preresolved.clone(),
        ),
        SyntaxView::Node { info, kind, args } if !args.is_empty() => {
            let i = args.len() - 1;
            let last = args.get(i).cloned().unwrap_or_else(Syntax::missing);
            let last = update_trailing(trailing, last);
            Syntax::node(info.clone(), kind.clone(), args.clone().set(i, last))
        }
        _ => stx,
    }
}
/// `Syntax.hasMissing stx`: a `missing` node anywhere.
#[lean_obj::lean_export("Lean.Syntax.hasMissing", boxed)]
pub fn has_missing(stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Missing => true,
        SyntaxView::Node { args, .. } => args.iter().any(has_missing),
        _ => false,
    }
}
fn atom(s: &str) -> Syntax {
    Syntax::atom(SourceInfo::none(), LString::new(s))
}
fn nesting_node(nesting: &Nat) -> Syntax {
    let n = nesting.to_u64().unwrap_or(0) as usize;
    null_node(LArray::from_vec((0..n).map(|_| atom("$")).collect()))
}
/// `Syntax.mkAntiquotNode kind term nesting name isPseudoKind`.
#[lean_obj::lean_export("Lean.Syntax.mkAntiquotNode", boxed)]
pub fn mk_antiquot_node(
    kind: Name,
    term: Syntax,
    nesting: Nat,
    name: LOption<LString>,
    is_pseudo_kind: bool,
) -> Syntax {
    let nest = nesting_node(&nesting);
    let term = if is_ident(&term) {
        term
    } else if is_of_kind(&term, HOLE.get()) {
        arg(&term, 0)
    } else {
        Syntax::node(
            SourceInfo::none(),
            ANTIQUOT_NESTED_EXPR.get().clone(),
            LArray::from_vec(vec![atom("("), term, atom(")")]),
        )
    };
    let name = match name.get() {
        Some(n) => Syntax::node(
            SourceInfo::none(),
            ANTIQUOT_NAME.get().clone(),
            LArray::from_vec(vec![atom(":"), Syntax::atom(SourceInfo::none(), n.clone())]),
        ),
        None => null_node(LArray::from_vec(Vec::new())),
    };
    let k = if is_pseudo_kind {
        slean_init::core_data::init::prelude::name_append(kind, PSEUDO.get().clone())
    } else {
        slean_init::core_data::init::prelude::name_append(kind, Name::anonymous())
    };
    let k = slean_init::core_data::init::prelude::name_append(k, ANTIQUOT.get().clone());
    Syntax::node(
        SourceInfo::none(),
        k,
        LArray::from_vec(vec![atom("$"), nest, term, name]),
    )
}
/// `Syntax.mkAntiquotSpliceNode kind contents suffix nesting`.
#[lean_obj::lean_export("Lean.Syntax.mkAntiquotSpliceNode")]
pub fn mk_antiquot_splice_node(
    kind: Name,
    contents: LArray<Syntax>,
    suffix: LString,
    nesting: Nat,
) -> Syntax {
    let nest = nesting_node(&nesting);
    let k = slean_init::core_data::init::prelude::name_append(kind, ANTIQUOT_SPLICE.get().clone());
    Syntax::node(
        SourceInfo::none(),
        k,
        LArray::from_vec(vec![
            atom("$"),
            nest,
            atom("["),
            null_node(contents),
            atom("]"),
            Syntax::atom(SourceInfo::none(), suffix),
        ]),
    )
}

// ----- Ranges, trailing info, reprinting, stacks, leading info, identifier components -----

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

fn pos(n: usize) -> PosRaw {
    PosRaw::mk(Nat::small(n))
}
fn pos_u(p: &PosRaw) -> usize {
    byte_idx(p).to_u64().unwrap_or(u64::MAX) as usize
}
/// `Substring.Raw.toString ss`: the bytes between its positions (empty when they are not
/// character boundaries of an ordered pair).
fn sub_text(ss: &SubstringRaw) -> &str {
    let (b, e) = (pos_u(ss.start_pos()), pos_u(ss.stop_pos()));
    if b >= e {
        ""
    } else {
        ss.str().as_str().get(b..e).unwrap_or("")
    }
}
fn empty_sub() -> SubstringRaw {
    SubstringRaw::mk(S_EMPTY.get().clone(), pos(0), pos(0))
}
/// `Syntax.getRange? stx canonicalOnly`.
#[lean_obj::lean_export("Lean.Syntax.getRange?", boxed)]
pub fn get_range_q(stx: &Syntax, canonical_only: bool) -> LOption<Range> {
    match (
        slean_init::core_data::init::prelude::syntax_get_pos_q(stx, canonical_only).get(),
        slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, canonical_only).get(),
    ) {
        (Some(a), Some(b)) => LOption::some(mk_range(a, b)),
        _ => LOption::none(),
    }
}
/// `Syntax.getRangeWithTrailing? stx canonicalOnly`.
#[lean_obj::lean_export("Lean.Syntax.getRangeWithTrailing?", boxed)]
pub fn get_range_with_trailing_q(stx: &Syntax, canonical_only: bool) -> LOption<Range> {
    match (
        slean_init::core_data::init::prelude::syntax_get_pos_q(stx, canonical_only).get(),
        slean_init::core_data::init::meta::defs::syntax_get_trailing_tail_pos_q(
            stx,
            canonical_only,
        )
        .get(),
    ) {
        (Some(a), Some(b)) => LOption::some(mk_range(a, b)),
        _ => LOption::none(),
    }
}
fn add_trailing_u(stx: &Syntax, trailing: &SubstringRaw) -> Option<Syntax> {
    let info = slean_init::core_data::init::meta::defs::syntax_get_tail_info_q(stx)
        .get()?
        .clone();
    let SourceInfoView::Original {
        leading,
        pos: p,
        trailing: inner,
        end_pos,
    } = info.view()
    else {
        return None;
    };
    if pos_u(inner.stop_pos()) != pos_u(trailing.start_pos()) {
        return None;
    }
    let t = SubstringRaw::mk(
        inner.str().clone(),
        inner.start_pos().clone(),
        trailing.stop_pos().clone(),
    );
    Some(
        slean_init::core_data::init::meta::defs::syntax_set_tail_info(
            stx.clone(),
            SourceInfo::original(leading.clone(), p.clone(), t, end_pos.clone()),
        ),
    )
}
/// `Syntax.addTrailing? stx trailing`: when `trailing` starts where the tail's trailing stops.
#[lean_obj::lean_export("Lean.Syntax.addTrailing?")]
pub fn add_trailing_q(stx: Syntax, trailing: SubstringRaw) -> LOption<Syntax> {
    LOption::from_option(add_trailing_u(&stx, &trailing))
}
/// `Syntax.addTrailing stx trailing`.
#[lean_obj::lean_export("Lean.Syntax.addTrailing")]
pub fn add_trailing(stx: Syntax, trailing: SubstringRaw) -> Syntax {
    add_trailing_u(&stx, &trailing).unwrap_or(stx)
}
/// `Syntax.reprint.reprintLeaf info val`.
fn reprint_leaf(out: &mut String, info: &SourceInfo, val: &str) {
    match info.view() {
        SourceInfoView::Original {
            leading, trailing, ..
        } => {
            out.push_str(sub_text(leading));
            out.push_str(val);
            out.push_str(sub_text(trailing));
        }
        _ => {
            out.push(' ');
            out.push_str(val);
            out.push(' ');
        }
    }
}
fn reprint_u(stx: &Syntax) -> Option<String> {
    let mut s = String::new();
    reprint_into(stx, &mut s)?;
    Some(s)
}
/// The `topDown (firstChoiceOnly := true)` walk of `reprint`: a choice node's alternatives must
/// reprint alike, and only the first is printed.
fn reprint_into(stx: &Syntax, s: &mut String) -> Option<()> {
    match stx.view() {
        SyntaxView::Atom { info, val } => reprint_leaf(s, info, val.as_str()),
        SyntaxView::Ident { info, raw_val, .. } => reprint_leaf(s, info, sub_text(raw_val)),
        SyntaxView::Node { kind, args, .. } => {
            if kind == CHOICE_KIND.get() {
                let first = args.get(0)?;
                let s0 = reprint_u(first)?;
                for a in args.iter().skip(1) {
                    if reprint_u(a)? != s0 {
                        return None;
                    }
                }
                reprint_into(first, s)?;
            } else {
                for a in args.iter() {
                    reprint_into(a, s)?;
                }
            }
        }
        _ => {}
    }
    Some(())
}
/// `Syntax.reprint stx`: the source text again, `none` when choice alternatives disagree.
#[lean_obj::lean_export("Lean.Syntax.reprint")]
pub fn reprint(stx: Syntax) -> LOption<LString> {
    LOption::from_option(reprint_u(&stx).map(|s| LString::new(&s)))
}
type Stack = List<Prod<Syntax, Nat>>;
/// `findStack?.go stack stx`, the stack one vector (outermost first) that a visited child is
/// pushed onto and popped off again when nothing under it is accepted: whether `stx` or a node
/// under it is accepted, the path then left in `stack`. Lean prepends to an immutable list; a copy
/// of the vector per visited child made the search quadratic in the depth (2% of a command of
/// 600 nested `let`s, whose unused variables linter asks this for each binding).
fn find_stack_go(
    visit: &mut dyn FnMut(&Syntax) -> bool,
    accept: &mut dyn FnMut(&Syntax) -> bool,
    stack: &mut Vec<(Syntax, usize)>,
    stx: &Syntax,
) -> bool {
    if accept(stx) {
        stack.push((stx.clone(), 0));
        return true;
    }
    for i in 0..num_args(stx) {
        let a = arg(stx, i);
        if visit(&a) {
            stack.push((stx.clone(), i));
            if find_stack_go(visit, accept, stack, &a) {
                return true;
            }
            stack.pop();
        }
    }
    false
}
/// `Syntax.findStack? root visit accept` with Rust predicates: the path to an accepted node,
/// innermost first.
pub fn find_stack_by(
    root: &Syntax,
    visit: &mut dyn FnMut(&Syntax) -> bool,
    accept: &mut dyn FnMut(&Syntax) -> bool,
) -> Option<Stack> {
    if !visit(root) {
        return None;
    }
    let mut st = Vec::new();
    if !find_stack_go(visit, accept, &mut st, root) {
        return None;
    }
    Some(List::from_vec(
        st.into_iter()
            .rev()
            .map(|(s, i)| Prod::new(s, Nat::small(i)))
            .collect(),
    ))
}
/// `Syntax.findStack? root visit accept`: the path to an accepted node, innermost first.
#[lean_obj::lean_export("Lean.Syntax.findStack?")]
pub fn find_stack_q(root: Syntax, visit: Obj, accept: Obj) -> LOption<Stack> {
    let (visit, accept) = (Closure::from_obj(visit), Closure::from_obj(accept));
    LOption::from_option(find_stack_by(
        &root,
        &mut |s: &Syntax| visit.apply1(s.clone().into_obj()).unbox() == Some(1),
        &mut |s: &Syntax| accept.apply1(s.clone().into_obj()).unbox() == Some(1),
    ))
}
/// `chooseNiceTrailStop trail` (private): the position of the trailing text's first newline, else
/// its end (`(trail.posOf '\n').offsetBy trail.startPos`).
#[lean_obj::lean_export("_private.Lean.Syntax.0.Lean.Syntax.chooseNiceTrailStop", boxed)]
pub fn choose_nice_trail_stop(trailing: &SubstringRaw) -> PosRaw {
    let t = sub_text(trailing);
    let rel = if trailing
        .str()
        .as_str()
        .get(pos_u(trailing.start_pos())..pos_u(trailing.stop_pos()))
        .is_some()
    {
        t.find('\n').unwrap_or(t.len())
    } else {
        pos_u(trailing.stop_pos()).saturating_sub(pos_u(trailing.start_pos()))
    };
    pos(pos_u(trailing.start_pos()) + rel)
}
/// `<= v4.34` owned C-ABI trampoline for `chooseNiceTrailStop` (spec 036 FR4).
#[allow(dead_code)]
pub(crate) fn choose_nice_trail_stop_v434(trailing: SubstringRaw) -> PosRaw {
    choose_nice_trail_stop(&trailing)
}
/// `updateInfo info leadStart trailStop` (private): an original source info's leading text
/// starting at `leadStart` and its trailing text stopping at `trailStop`; any other info unchanged.
#[lean_obj::lean_export("_private.Lean.Syntax.0.Lean.Syntax.updateInfo")]
pub fn update_info(info: SourceInfo, lead_start: PosRaw, trail_stop: PosRaw) -> SourceInfo {
    match info.view() {
        SourceInfoView::Original {
            leading,
            pos: p,
            trailing,
            end_pos,
        } => SourceInfo::original(
            SubstringRaw::mk(
                leading.str().clone(),
                lead_start,
                leading.stop_pos().clone(),
            ),
            p.clone(),
            SubstringRaw::mk(
                trailing.str().clone(),
                trailing.start_pos().clone(),
                trail_stop,
            ),
            end_pos.clone(),
        ),
        _ => info,
    }
}
/// `Syntax.updateLeading` (its private `updateLeadingAux`, `chooseNiceTrailStop`, `updateInfo`):
/// each token's leading text starts where the previous token's (re-split) trailing text stops.
fn update_leading_go(stx: &Syntax, prev: &mut PosRaw) -> Syntax {
    let fix = |info: &SourceInfo, prev: &mut PosRaw| -> Option<SourceInfo> {
        let SourceInfoView::Original { trailing, .. } = info.view() else {
            return None;
        };
        let stop = choose_nice_trail_stop(trailing);
        let info = update_info(info.clone(), prev.clone(), stop.clone());
        *prev = stop;
        Some(info)
    };
    match stx.view() {
        SyntaxView::Atom { info, val } => match fix(info, prev) {
            Some(i) => Syntax::atom(i, val.clone()),
            None => stx.clone(),
        },
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => match fix(info, prev) {
            Some(i) => Syntax::ident(i, raw_val.clone(), val.clone(), preresolved.clone()),
            None => stx.clone(),
        },
        SyntaxView::Node { info, kind, args } => {
            let args: Vec<Syntax> = args.iter().map(|a| update_leading_go(a, prev)).collect();
            Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
        }
        _ => stx.clone(),
    }
}
/// `Syntax.updateLeading stx`.
#[lean_obj::lean_export("Lean.Syntax.updateLeading")]
pub fn update_leading(stx: Syntax) -> Syntax {
    let mut prev = pos(0);
    update_leading_go(&stx, &mut prev)
}
/// `Syntax.replace fn stx` (`replaceM` in `Id`): `fn`'s replacement of a node, else the node over
/// its replaced arguments; `fn`'s replacement of a leaf, else the leaf.
pub fn replace(stx: &Syntax, f: &dyn Fn(&Syntax) -> Option<Syntax>) -> Syntax {
    if let Some(r) = f(stx) {
        return r;
    }
    match stx.view() {
        SyntaxView::Node { info, kind, args } => Syntax::node(
            info.clone(),
            kind.clone(),
            LArray::from_vec(args.iter().map(|a| replace(a, f)).collect()),
        ),
        _ => stx.clone(),
    }
}
/// `Syntax.eraseQuoteMacroScopes stx` (Lean v4.37.0, `rewriteBottomUp`): the macro scopes syntax
/// quotations add to identifiers erased, e.g. so that syntax a quotation built can be suggested
/// as source text. An identifier whose raw value contains `@` was created from a name that
/// already had macro scopes (an inaccessible name) and keeps them.
pub fn erase_quote_macro_scopes(stx: &Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => {
            if substring_raw_contains(raw_val, '@') {
                stx.clone()
            } else {
                Syntax::ident(
                    info.clone(),
                    raw_val.clone(),
                    slean_init::core_data::init::prelude::name_erase_macro_scopes(val),
                    preresolved.clone(),
                )
            }
        }
        SyntaxView::Node { info, kind, args } => Syntax::node(
            info.clone(),
            kind.clone(),
            LArray::from_vec(args.iter().map(erase_quote_macro_scopes).collect()),
        ),
        _ => stx.clone(),
    }
}
/// The export of `Syntax.eraseQuoteMacroScopes`.
#[lean_obj::lean_export("Lean.Syntax.eraseQuoteMacroScopes")]
pub fn entry_erase_quote_macro_scopes(stx: Syntax) -> Syntax {
    erase_quote_macro_scopes(&stx)
}
/// `s.contains c` for a raw substring: whether `c` occurs between its two positions.
pub fn substring_raw_contains(s: &SubstringRaw, c: char) -> bool {
    let v = s.view();
    let (b, e) = (
        v.start_pos.byte_idx().to_u64(),
        v.stop_pos.byte_idx().to_u64(),
    );
    let text = v.str.as_str();
    match (b, e) {
        (Some(b), Some(e)) if b < e => text
            .get(b as usize..(e as usize).min(text.len()))
            .is_some_and(|t| t.contains(c)),
        _ => false,
    }
}
/// `Syntax.replaceM updateLeadingAux stx` in `StateM String.Pos.Raw` (`updateLeading`'s
/// specialization, from the position `s`): the syntax with its tokens' leading text re-split, and
/// the position after its last token.
#[lean_obj::lean_export("Lean.Syntax.replaceM._at_.Lean.Syntax.updateLeading.spec_0")]
pub fn replace_m_update_leading(stx: Obj, s: Obj) -> Obj {
    let mut prev = PosRaw::from_obj(s);
    let stx = update_leading_go(Syntax::cast_ref(&stx), &mut prev);
    lean_types::Prod::<Obj, Obj>::new(stx.into_obj(), prev.into_obj()).into_obj()
}
/// `Syntax.asNode stx`: the node itself, else an empty null node.
#[lean_obj::lean_export("Lean.Syntax.asNode", boxed)]
pub fn as_node(stx: &Syntax) -> lean_types::init::prelude::Subtype<Syntax, Obj> {
    // `SyntaxNode` is a subtype: the node itself.
    let n = match stx.view() {
        SyntaxView::Node { .. } => stx.clone(),
        _ => null_node(LArray::from_vec(Vec::new())),
    };
    lean_types::init::prelude::Subtype::from_obj(n.into_obj())
}
/// The `trace.Elab.reuse` report of a failed comparison: `dbg_trace "reuse stopped:\n{stx1.formatStx
/// (showInfo := true)} !=\n{stx2.formatStx (showInfo := true)}"` (each format printed at the
/// default width).
fn trace_reuse_stopped(a: &Syntax, b: &Syntax) {
    let show = |s: &Syntax| {
        let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
            s.clone(),
            LOption::none(),
            true,
        );
        slean_init::core_data::init::data::format::basic::pretty(
            f,
            slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
            Nat::small(0),
            Nat::small(0),
        )
    };
    let msg = LString::new(&format!(
        "reuse stopped:\n{} !=\n{}",
        show(a).as_str(),
        show(b).as_str()
    ));
    let k = Closure::from_fn(1, |_| Obj::boxed(0));
    let _: Obj = lean_types::externs::init::util::dbg_trace(msg, k.into_obj());
}
/// `Syntax.eqWithInfoAndTraceReuse opts stx₁ stx₂`.
#[lean_obj::lean_export("Lean.Syntax.eqWithInfoAndTraceReuse", boxed)]
pub fn eq_with_info_and_trace_reuse(
    opts: &lean_types::lean::data::options::Options,
    a: Syntax,
    b: Syntax,
) -> bool {
    if eq_with_info_u(&a, &b) {
        return true;
    }
    if crate::data::data::options::get_bool(opts, &TRACE_ELAB_REUSE.get().clone(), false) {
        trace_reuse_stopped(&a, &b);
    }
    false
}
/// `Syntax.structRangeEqWithTraceReuse opts stx₁ stx₂`.
#[lean_obj::lean_export("Lean.Syntax.structRangeEqWithTraceReuse", boxed)]
pub fn struct_range_eq_with_trace_reuse(
    opts: &lean_types::lean::data::options::Options,
    a: Syntax,
    b: Syntax,
) -> bool {
    if struct_range_eq_u(&a, &b) {
        return true;
    }
    if crate::data::data::options::get_bool(opts, &TRACE_ELAB_REUSE.get().clone(), false) {
        trace_reuse_stopped(&a, &b);
    }
    false
}
names! {
    TRACE_ELAB_REUSE = "trace.Elab.reuse";
}

/// `identComponents.nameComps n nFields?`: the components, the leading ones joined when only the
/// last `nFields` are wanted.
fn name_comps(n: &Name, n_fields: Option<usize>) -> Vec<Name> {
    let comps: Vec<Name> = crate::data::data::name::components(n.clone())
        .iter()
        .cloned()
        .collect();
    match n_fields {
        Some(k) => {
            let n_prefix = comps.len().saturating_sub(k);
            let prefix = comps[..n_prefix].iter().fold(Name::anonymous(), |acc, c| {
                slean_init::core_data::init::prelude::name_append(acc, c.clone())
            });
            let mut out = vec![prefix];
            out.extend(comps[n_prefix..].iter().cloned());
            out
        }
        None => comps,
    }
}
fn sub(str: &LString, b: usize, e: usize) -> SubstringRaw {
    SubstringRaw::mk(str.clone(), pos(b), pos(e))
}
fn ident_components_u(stx: &Syntax, n_fields: Option<usize>) -> Option<(Vec<Syntax>, Vec<Syntax>)> {
    let SyntaxView::Ident {
        info, raw_val, val, ..
    } = stx.view()
    else {
        return None;
    };
    let SourceInfoView::Original {
        leading,
        pos: p,
        trailing,
        ..
    } = info.view()
    else {
        return None;
    };
    let val = slean_init::core_data::init::prelude::name_erase_macro_scopes(val);
    let name_cs = name_comps(&val, n_fields);
    let mut raw_cs: Vec<SubstringRaw> =
        slean_init::core_data::init::meta::defs::syntax_split_name_lit(raw_val.clone())
            .iter()
            .cloned()
            .collect();
    if raw_cs.is_empty() {
        return None;
    }
    let raw_start = pos_u(raw_val.start_pos());
    if let Some(k) = n_fields {
        let n_prefix = raw_cs.len().saturating_sub(k);
        let prefix_sz: usize = raw_cs[..n_prefix]
            .iter()
            .map(|ss| pos_u(ss.stop_pos()).saturating_sub(pos_u(ss.start_pos())) + 1)
            .sum();
        let prefix_sz = prefix_sz.saturating_sub(1);
        // `rawStr.extract 0 ⟨prefixSz⟩`.
        let first = if prefix_sz == 0 {
            empty_sub()
        } else {
            let e = pos_u(raw_val.stop_pos());
            sub(
                raw_val.str(),
                raw_start.min(e),
                (raw_start + prefix_sz).min(e),
            )
        };
        let mut v = vec![first];
        v.extend(raw_cs.drain(n_prefix..));
        raw_cs = v;
    }
    if name_cs.len() != raw_cs.len() {
        return None;
    }
    let p0 = pos_u(p);
    let raw_stop = pos_u(raw_val.stop_pos());
    let comps = name_cs
        .iter()
        .zip(raw_cs.iter())
        .map(|(id, ss)| {
            let off = pos_u(ss.start_pos()).saturating_sub(raw_start);
            let lead = if off == 0 {
                leading.clone()
            } else {
                empty_sub()
            };
            let trail = if pos_u(ss.stop_pos()) == raw_stop {
                trailing.clone()
            } else {
                empty_sub()
            };
            let bsize = pos_u(ss.stop_pos()).saturating_sub(pos_u(ss.start_pos()));
            let info = SourceInfo::original(lead, pos(p0 + off), trail, pos(p0 + off + bsize));
            Syntax::ident(info, ss.clone(), id.clone(), List::nil())
        })
        .collect();
    let seps = raw_cs[..raw_cs.len() - 1]
        .iter()
        .map(|ss| {
            let off = pos_u(ss.stop_pos()).saturating_sub(raw_start);
            let info =
                SourceInfo::original(empty_sub(), pos(p0 + off), empty_sub(), pos(p0 + off + 1));
            Syntax::atom(info, LString::new("."))
        })
        .collect();
    Some((comps, seps))
}
/// `nFields?`: a count past `usize` takes every field, as Lean's saturating subtraction does.
fn n_fields_of(n: &LOption<Nat>) -> Option<usize> {
    n.get().map(|k| {
        k.to_u64()
            .and_then(|k| usize::try_from(k).ok())
            .unwrap_or(usize::MAX)
    })
}
/// Lean's `unreachable!` in the `Lean.Syntax` declaration `decl` at `line:col`: the message, then
/// `default`.
fn syntax_unreachable<T: Value>(decl: &str, line: usize, col: usize, default: T) -> T {
    let m = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Syntax"),
        &LString::new(decl),
        Nat::small(line),
        Nat::small(col),
        &LString::new("unreachable code has been reached"),
    );
    lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::from_obj(default.into_obj()),
        m,
    )
}
/// `Syntax.identComponents? stx nFields?`: the components of an identifier with original source
/// info, and the `.` atoms between them.
#[lean_obj::lean_export("Lean.Syntax.identComponents?", boxed)]
pub fn ident_components_q(
    stx: Syntax,
    n_fields: &LOption<Nat>,
) -> LOption<Prod<List<Syntax>, List<Syntax>>> {
    let stx = &stx;
    if !matches!(stx.view(), SyntaxView::Ident { .. }) {
        // `| _ => unreachable!` (Syntax.lean 342:9): `none`
        return syntax_unreachable("Lean.Syntax.identComponents?", 342, 9, LOption::none());
    }
    let k = n_fields_of(n_fields);
    LOption::from_option(
        ident_components_u(stx, k).map(|(c, s)| Prod::new(List::from_vec(c), List::from_vec(s))),
    )
}
/// `Syntax.identComponents stx nFields?`: the components as identifiers (sharing the original
/// span when they cannot be split from the source).
#[lean_obj::lean_export("Lean.Syntax.identComponents", boxed)]
pub fn ident_components(stx: Syntax, n_fields: &LOption<Nat>) -> List<Syntax> {
    let stx = &stx;
    let SyntaxView::Ident {
        info, raw_val, val, ..
    } = stx.view()
    else {
        // `| _ => unreachable!` (Syntax.lean 377:9): `[]`
        return syntax_unreachable("Lean.Syntax.identComponents", 377, 9, List::nil());
    };
    let k = n_fields_of(n_fields);
    let val = slean_init::core_data::init::prelude::name_erase_macro_scopes(val);
    let parts = crate::data::data::name::get_num_parts(&val);
    if parts <= Nat::small(1) {
        return List::from_vec(vec![Syntax::ident(
            info.clone(),
            raw_val.clone(),
            val,
            List::nil(),
        )]);
    }
    if matches!(info.view(), SourceInfoView::Original { .. })
        && let Some((comps, _)) = ident_components_u(stx, k)
    {
        return List::from_vec(comps);
    }
    List::from_vec(
        name_comps(&val, k)
            .into_iter()
            .map(|n| {
                let s = slean_init::core_data::init::data::to_string::name::name_to_string(
                    n.clone(),
                    true,
                );
                let len = s.as_str().len();
                Syntax::ident(info.clone(), sub(&s, 0, len), n, List::nil())
            })
            .collect(),
    )
}

/// Port entries of Lean.Syntax's node helpers (src/Lean/Syntax.lean).
pub mod node_entries {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};

    /// `SyntaxNode.getIdAt n i`: `(n.getArg i).getId` (a `SyntaxNode` is its syntax).
    #[lean_obj::lean_export("Lean.SyntaxNode.getIdAt", boxed)]
    pub fn syntax_node_get_id_at(
        n: &lean_types::init::prelude::Subtype<Syntax, Obj>,
        i: &Nat,
    ) -> Name {
        super::get_id_at(Syntax::cast_ref(n.as_obj()), i)
    }

    /// `Syntax.modifyArgs stx fn`: a node with `fn args`; any other syntax as is.
    #[lean_obj::lean_export("Lean.Syntax.modifyArgs")]
    pub fn modify_args(stx: Syntax, f: Obj) -> Syntax {
        match stx.view() {
            SyntaxView::Node { info, kind, args } => {
                let args = Closure::from_obj(f).apply1(args.clone().into_obj());
                Syntax::node(info.clone(), kind.clone(), LArray::from_obj(args))
            }
            _ => stx,
        }
    }

    /// `Syntax.modifyArg stx i fn`: a node with `args.modify i fn`; any other syntax as is.
    #[lean_obj::lean_export("Lean.Syntax.modifyArg", boxed)]
    pub fn modify_arg(stx: Syntax, i: &Nat, f: Obj) -> Syntax {
        match stx.view() {
            SyntaxView::Node { info, kind, args } => {
                let mut args = args.clone();
                let idx = i.to_u64().map_or(usize::MAX, |i| i as usize);
                if let Some(a) = args.get(idx).cloned() {
                    let a = Closure::from_obj(f).apply1(a.into_obj());
                    args = args.set(idx, Syntax::from_obj(a));
                }
                Syntax::node(info.clone(), kind.clone(), args)
            }
            _ => stx,
        }
    }

    /// `Syntax.topDown stx firstChoiceOnly`: `⟨firstChoiceOnly, stx⟩` (the `Bool` a scalar).
    #[lean_obj::lean_export("Lean.Syntax.topDown", boxed)]
    pub fn top_down(stx: Syntax, first_choice_only: bool) -> Obj {
        Obj::new_ctor(0, [stx.into_obj()], 1)
            .u8(0, first_choice_only as u8)
            .finish()
    }

    /// `Syntax.rewriteBottomUp fn stx`: `fn` on each node after its arguments, then on the leaves.
    #[lean_obj::lean_export("Lean.Syntax.rewriteBottomUp")]
    pub fn rewrite_bottom_up(f: Obj, stx: Syntax) -> Syntax {
        fn go(f: &Closure, stx: Syntax) -> Syntax {
            let stx = match stx.view() {
                SyntaxView::Node { info, kind, args } => {
                    let args: Vec<Syntax> = args.iter().map(|a| go(f, a.clone())).collect();
                    Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
                }
                _ => stx,
            };
            Syntax::from_obj(f.apply1(stx.into_obj()))
        }
        go(&Closure::from_obj(f), stx)
    }
}

/// Port entries of `Syntax.Traverser.setCur` and the `MonadTraverser` operations (src/Lean/Syntax.lean):
/// a `MonadTraverser m` instance is its `MonadState Traverser m` (`get`, `set`, `modifyGet`).
pub mod traverser_entries {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    type MT = lean_types::lean::syntax::MonadTraverser<Obj>;

    /// `Traverser.setCur t stx`: `{ t with cur := stx }`.
    #[lean_obj::lean_export("Lean.Syntax.Traverser.setCur")]
    pub fn traverser_set_cur(t: Traverser, stx: Syntax) -> Traverser {
        Traverser::mk(stx, t.parents().clone(), t.idxs().clone())
    }

    /// `modify f` through the instance's `modifyGet` (`fun s => (PUnit.unit, f s)`), `f` built from
    /// the state and the captures.
    fn modify(st: &Obj, caps: Vec<Obj>, f: fn(Traverser, &[Obj]) -> Traverser) -> Obj {
        let c = st.ctor().expect("a MonadState instance");
        let modify_get = Closure::cast_ref(c.field(2)).clone();
        let g = Closure::from_fn_with(caps, 1, move |caps, a| {
            let t = f(Traverser::from_obj(a[0].clone()), caps);
            Obj::new_ctor(0, [Obj::boxed(0), t.into_obj()], 0).finish()
        });
        modify_get.apply2(Obj::boxed(0), g.into_obj())
    }

    /// The instance's `get`.
    fn get(st: &Obj) -> Obj {
        st.ctor().expect("a MonadState instance").field(0).clone()
    }

    /// `MonadTraverser.getCur : m Syntax`: `Traverser.cur <$> t.st.get`.
    #[lean_obj::lean_export("Lean.Syntax.MonadTraverser.getCur", erased = [0], red_arg(x1, x2))]
    pub fn get_cur(inst: lean_types::init::prelude::Monad<Obj>, t: MT) -> Obj {
        let t = t.into_obj();
        use lean_types::init::prelude::{ApplicativeApi as _, FunctorApi as _, MonadApi as _};
        let map = Closure::cast_ref(inst.to_applicative().to_functor().map()).clone();
        let cur = Closure::from_fn_with(vec![], 1, |_, a| {
            Traverser::cast_ref(&a[0]).cur().clone().into_obj()
        });
        map.apply4(Obj::boxed(0), Obj::boxed(0), cur.into_obj(), get(&t))
    }

    /// `MonadTraverser.setCur stx`: `modify fun t => t.setCur stx`.
    #[lean_obj::lean_export("Lean.Syntax.MonadTraverser.setCur", erased = [0], red_arg(x1, x2))]
    pub fn set_cur(t: MT, stx: Syntax) -> Obj {
        let t = t.into_obj();
        modify(&t, vec![stx.into_obj()], |tr, c| {
            traverser_set_cur(tr, Syntax::from_obj(c[0].clone()))
        })
    }

    /// `MonadTraverser.goDown idx`: `modify fun t => t.down idx`.
    #[lean_obj::lean_export("Lean.Syntax.MonadTraverser.goDown", erased = [0], red_arg(x1, x2))]
    pub fn go_down(t: MT, idx: Nat) -> Obj {
        let t = t.into_obj();
        modify(&t, vec![idx.into_obj()], |tr, c| {
            super::traverser_down(tr, Nat::from_obj(c[0].clone()))
        })
    }

    /// `MonadTraverser.goUp`: `modify fun t => t.up`.
    #[lean_obj::lean_export("Lean.Syntax.MonadTraverser.goUp", erased = [0], red_arg(x1))]
    pub fn go_up(t: MT) -> Obj {
        let t = t.into_obj();
        modify(&t, vec![], |tr, _| super::traverser_up(tr))
    }

    /// `MonadTraverser.goLeft`: `modify fun t => t.left`.
    #[lean_obj::lean_export("Lean.Syntax.MonadTraverser.goLeft", erased = [0], red_arg(x1))]
    pub fn go_left(t: MT) -> Obj {
        let t = t.into_obj();
        modify(&t, vec![], |tr, _| super::traverser_left(tr))
    }

    /// `MonadTraverser.goRight`: `modify fun t => t.right`.
    #[lean_obj::lean_export("Lean.Syntax.MonadTraverser.goRight", erased = [0], red_arg(x1))]
    pub fn go_right(t: MT) -> Obj {
        let t = t.into_obj();
        modify(&t, vec![], |tr, _| super::traverser_right(tr))
    }

    /// `MonadTraverser.getIdx : m Nat`: `return st.idxs.back?.getD 0` of `t.st.get`.
    #[lean_obj::lean_export("Lean.Syntax.MonadTraverser.getIdx", erased = [0], red_arg(x1, x2))]
    pub fn get_idx(inst: lean_types::init::prelude::Monad<Obj>, t: MT) -> Obj {
        let t = t.into_obj();
        let d = crate::data::monad::Dict::new(&inst);
        d.bind_with(get(&t), vec![d.inst()], |c, s| {
            let tr = Traverser::from_obj(s);
            let n = tr.idxs().len();
            let i = n
                .checked_sub(1)
                .and_then(|k| tr.idxs().get(k).cloned())
                .unwrap_or_else(|| Nat::small(0));
            crate::data::monad::Dict::of(&c[0]).pure(i.into_obj())
        })
    }
}

/// Port entries of `SyntaxNode`'s accessors and `Syntax.ifNode`/`ifNodeKind` (src/Lean/Syntax.lean): a
/// `SyntaxNode` is its syntax, always a node.
pub mod syntax_node_entries {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};

    lean_obj::import! {
        /// `a[i]!` out of bounds (`lean_array_get`'s slow path): the panic, then the default.
        fn lean_array_get_panic(def_val: Obj) -> Obj = "lean_array_get_panic";
    }
    type Node = lean_types::init::prelude::Subtype<Syntax, Obj>;

    fn parts(n: &Node) -> (SourceInfo, Name, LArray<Syntax>) {
        match Syntax::cast_ref(n.as_obj()).view() {
            SyntaxView::Node { info, kind, args } => (info.clone(), kind.clone(), args.clone()),
            _ => unreachable!("a SyntaxNode is a node"),
        }
    }

    /// `SyntaxNode.getKind n`.
    #[lean_obj::lean_export("Lean.SyntaxNode.getKind", boxed)]
    pub fn get_kind(n: &Node) -> Name {
        parts(n).1
    }
    /// `SyntaxNode.withArgs n fn`: `fn args`.
    #[lean_obj::lean_export("Lean.SyntaxNode.withArgs", erased = [0], red_arg(x1, x2))]
    pub fn with_args(n: Node, f: Obj) -> Obj {
        Closure::from_obj(f).apply1(parts(&n).2.into_obj())
    }
    /// `SyntaxNode.getNumArgs n`.
    #[lean_obj::lean_export("Lean.SyntaxNode.getNumArgs", boxed)]
    pub fn get_num_args(n: &Node) -> Nat {
        Nat::from_u64(parts(n).2.len() as u64)
    }
    /// `SyntaxNode.getArg n i`: `args[i]!`.
    #[lean_obj::lean_export("Lean.SyntaxNode.getArg", boxed)]
    pub fn get_arg(n: &Node, i: &Nat) -> Syntax {
        let args = parts(n).2;
        match i.to_u64().and_then(|k| args.get(k as usize).cloned()) {
            Some(a) => a,
            // `args[i]!` out of bounds: the runtime's panic, then `default` (`Syntax.missing`)
            None => Syntax::from_obj(lean_array_get_panic(Syntax::missing().into_obj())),
        }
    }
    /// `SyntaxNode.getArgs n`.
    #[lean_obj::lean_export("Lean.SyntaxNode.getArgs", boxed)]
    pub fn get_args(n: &Node) -> LArray<Syntax> {
        parts(n).2
    }
    /// `SyntaxNode.modifyArgs n fn`: the node with `fn args`.
    #[lean_obj::lean_export("Lean.SyntaxNode.modifyArgs")]
    pub fn syntax_node_modify_args(n: Node, f: Obj) -> Syntax {
        let (info, kind, args) = parts(&n);
        let args = Closure::from_obj(f).apply1(args.into_obj());
        Syntax::node(info, kind, LArray::from_obj(args))
    }
    /// `Syntax.ifNode stx hyes hno`: `hyes` of a node, `hno ()` otherwise.
    #[lean_obj::lean_export("Lean.Syntax.ifNode", erased = [0], red_arg(x1, x2, x3))]
    pub fn if_node(stx: Syntax, hyes: Obj, hno: Obj) -> Obj {
        match stx.view() {
            SyntaxView::Node { .. } => Closure::from_obj(hyes).apply1(stx.into_obj()),
            _ => Closure::from_obj(hno).apply1(Obj::boxed(0)),
        }
    }
    /// `Syntax.ifNodeKind stx kind hyes hno`: `hyes` of a node of `kind`, `hno ()` otherwise.
    #[lean_obj::lean_export("Lean.Syntax.ifNodeKind", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4), red_arg_boxed)]
    pub fn if_node_kind(stx: Syntax, kind: &Name, hyes: Obj, hno: Obj) -> Obj {
        match stx.view() {
            SyntaxView::Node { kind: k, .. } if k == kind => {
                Closure::from_obj(hyes).apply1(stx.into_obj())
            }
            _ => Closure::from_obj(hno).apply1(Obj::boxed(0)),
        }
    }
}

/// Port entries of src/Lean/Syntax.lean's monad-generic rewrites (runtime's, from elab-do):
/// `replaceM` and `rewriteBottomUpM`, continuations over captured instances.
pub mod rewrite_m_entries {
    use super::*;
    use crate::data::monad::Dict;
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Obj, Value};
    use lean_types::init::prelude::Monad;

    /// `args.mapM g` for a Rust `g` taking the captures: each result pushed in order.
    fn map_m(d: &Dict, args: LArray<Syntax>, caps: Vec<Obj>, g: fn(&[Obj], Syntax) -> Obj) -> Obj {
        fn go(
            d: &Dict,
            args: LArray<Syntax>,
            i: usize,
            acc: Vec<Obj>,
            caps: Vec<Obj>,
            g: fn(&[Obj], Syntax) -> Obj,
        ) -> Obj {
            if i >= args.len() {
                return d.pure(LArray::<Obj>::from_vec(acc).into_obj());
            }
            let x = g(&caps, args.get(i).expect("an argument").clone());
            let mut all = vec![
                d.inst(),
                args.into_obj(),
                LArray::<Obj>::from_vec(acc).into_obj(),
            ];
            all.extend(caps);
            d.bind_with(x, all, move |c, b| {
                let mut acc: Vec<Obj> = LArray::<Obj>::cast_ref(&c[2]).iter().cloned().collect();
                acc.push(b);
                go(
                    &Dict::of(&c[0]),
                    LArray::<Syntax>::from_obj(c[1].clone()),
                    i + 1,
                    acc,
                    c[3..].to_vec(),
                    g,
                )
            })
        }
        go(d, args, 0, Vec::new(), caps, g)
    }

    /// `replaceM fn stx`: `fn`'s replacement of a node, else the node over its replaced arguments;
    /// `fn`'s replacement of a leaf, else the leaf.
    #[lean_obj::lean_export("Lean.Syntax.replaceM", erased = [0], red_arg(x1, x2, x3))]
    pub fn replace_m(monad: Monad<Obj>, f: Obj, stx: Syntax) -> Obj {
        let d = Dict::new(&monad);
        let x = Closure::cast_ref(&f).apply1(stx.clone().into_obj());
        match stx.view() {
            SyntaxView::Node { info, kind, args } => {
                let caps = vec![
                    d.inst(),
                    f.clone(),
                    info.clone().into_obj(),
                    kind.clone().into_obj(),
                    args.clone().into_obj(),
                ];
                d.bind_with(x, caps, |c, o| {
                    let d = Dict::of(&c[0]);
                    match lean_types::Option::<Obj>::cast_ref(&o).get() {
                        Some(s) => d.pure(s.clone()),
                        None => {
                            let args = LArray::<Syntax>::from_obj(c[4].clone());
                            let mapped =
                                map_m(&d, args, vec![c[0].clone(), c[1].clone()], |c, a| {
                                    replace_m(Monad::from_obj(c[0].clone()), c[1].clone(), a)
                                });
                            d.bind_with(
                                mapped,
                                vec![d.inst(), c[2].clone(), c[3].clone()],
                                |c, args| {
                                    Dict::of(&c[0]).pure(
                                        Syntax::node(
                                            SourceInfo::from_obj(c[1].clone()),
                                            Name::from_obj(c[2].clone()),
                                            LArray::<Syntax>::from_obj(args),
                                        )
                                        .into_obj(),
                                    )
                                },
                            )
                        }
                    }
                })
            }
            _ => d.bind_with(x, vec![d.inst(), stx.into_obj()], |c, o| {
                let r = match lean_types::Option::<Obj>::cast_ref(&o).get() {
                    Some(s) => s.clone(),
                    None => c[1].clone(),
                };
                Dict::of(&c[0]).pure(r)
            }),
        }
    }

    /// `rewriteBottomUpM fn stx`: a node's arguments rewritten first, then `fn` of the node; `fn`
    /// of a leaf.
    #[lean_obj::lean_export("Lean.Syntax.rewriteBottomUpM", erased = [0], red_arg(x1, x2, x3))]
    pub fn rewrite_bottom_up_m(monad: Monad<Obj>, f: Obj, stx: Syntax) -> Obj {
        match stx.view() {
            SyntaxView::Node { info, kind, args } => {
                let d = Dict::new(&monad);
                let mapped = map_m(&d, args.clone(), vec![d.inst(), f.clone()], |c, a| {
                    rewrite_bottom_up_m(Monad::from_obj(c[0].clone()), c[1].clone(), a)
                });
                let caps = vec![f, info.clone().into_obj(), kind.clone().into_obj()];
                d.bind_with(mapped, caps, |c, args| {
                    let node = Syntax::node(
                        SourceInfo::from_obj(c[1].clone()),
                        Name::from_obj(c[2].clone()),
                        LArray::<Syntax>::from_obj(args),
                    );
                    Closure::cast_ref(&c[0]).apply1(node.into_obj())
                })
            }
            _ => Closure::cast_ref(&f).apply1(stx.into_obj()),
        }
    }
}

/// `stx.eraseQuoteMacroScopes`: the macro scopes that syntax quotations add to identifiers erased
/// (`rewriteBottomUp`), e.g. so that syntax a quotation built can be suggested as source text. An
/// identifier created from a name that already had macro scopes, such as an inaccessible name in a
/// proof state, keeps them: its raw value contains `@`.
pub fn erase_quote_macro_scopes(
    stx: &lean_types::init::prelude::Syntax,
) -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{Syntax, SyntaxApi as _, SyntaxView};
    match stx.view() {
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => {
            if substring_contains(raw_val, '@') {
                stx.clone()
            } else {
                Syntax::ident(
                    info.clone(),
                    raw_val.clone(),
                    slean_init::core_data::init::prelude::name_erase_macro_scopes(val),
                    preresolved.clone(),
                )
            }
        }
        SyntaxView::Node { info, kind, args } => Syntax::node(
            info.clone(),
            kind.clone(),
            LArray::from_vec(args.iter().map(erase_quote_macro_scopes).collect()),
        ),
        _ => stx.clone(),
    }
}

/// `s.contains c` for a raw substring: whether `c` occurs between its two positions.
fn substring_contains(s: &lean_types::init::prelude::SubstringRaw, c: char) -> bool {
    let v = s.view();
    let (b, e) = (
        v.start_pos.byte_idx().to_u64(),
        v.stop_pos.byte_idx().to_u64(),
    );
    let text = v.str.as_str();
    match (b, e) {
        (Some(b), Some(e)) if b < e => text
            .get(b as usize..(e as usize).min(text.len()))
            .is_some_and(|t| t.contains(c)),
        _ => false,
    }
}

/// `Syntax.eraseQuoteMacroScopes stx`.
#[lean_obj::lean_export("Lean.Syntax.eraseQuoteMacroScopes")]
pub fn erase_quote_macro_scopes_entry(
    stx: lean_types::init::prelude::Syntax,
) -> lean_types::init::prelude::Syntax {
    erase_quote_macro_scopes(&stx)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "syntax/derived.rs"]
pub mod derived;
