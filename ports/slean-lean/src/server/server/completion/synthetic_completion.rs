//! Port of Lean v4.37.0's `src/Lean/Server/Completion/SyntheticCompletion.lean` (Copyright Lean
//! FRO, Apache 2.0) on SAFETY.md's safe API: the completions the info tree does not record
//! (tactic positions, structure instance fields, identifiers under the cursor), found from the
//! command's syntax and the info tree.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, PosRaw, Syntax, SyntaxView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::position::{FileMap, FileMapApi as _, Position, PositionApi as _};
use lean_types::lean::elab::info_tree::types::{
    CommandContextInfoApi as _, CompletionInfo, CompletionInfoApi as _, ContextInfo,
    ContextInfoApi as _, Info, InfoTree, InfoTreeView, InfoView, PartialContextInfoView,
    TermInfoApi as _,
};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::server::completion::completion_utils::{
    ContextualizedCompletionInfo, ContextualizedCompletionInfoApi as _, HoverInfo,
    HoverInfoApi as _,
};
use lean_types::lean::syntax::{Range, RangeApi as _};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

fn name(parts: &[&str]) -> Name {
    crate::server::support::name(parts)
}

fn idx(p: &PosRaw) -> u64 {
    p.byte_idx().to_u64().unwrap_or(u64::MAX)
}

fn nat_u64(n: &Nat) -> u64 {
    n.to_u64().unwrap_or(u64::MAX)
}

fn pos(n: u64) -> PosRaw {
    PosRaw::mk(Nat::from_u64(n))
}

fn get_pos(stx: &Syntax, canonical_only: bool) -> Option<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_pos_q(stx, canonical_only)
        .get()
        .cloned()
}

fn get_tail_pos(stx: &Syntax, canonical_only: bool) -> Option<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, canonical_only)
        .get()
        .cloned()
}

fn trailing_size(stx: &Syntax) -> u64 {
    nat_u64(&slean_init::core_data::init::meta::defs::syntax_get_trailing_size(stx))
}

fn kind_is(stx: &Syntax, parts: &[&str]) -> bool {
    slean_init::core_data::init::prelude::syntax_get_kind(stx.clone()) == name(parts)
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i))
}

fn args(stx: &Syntax) -> Vec<Syntax> {
    slean_init::core_data::init::prelude::syntax_get_args(stx)
        .iter()
        .cloned()
        .collect()
}

fn is_ident(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Ident { .. })
}

fn get_id(stx: &Syntax) -> Name {
    match stx.view() {
        SyntaxView::Ident { val, .. } => val.clone(),
        _ => Name::anonymous(),
    }
}

fn to_position(file_map: &FileMap, p: &PosRaw) -> Position {
    crate::data::data::position::to_position(file_map.clone(), p)
}

// String.Pos.Raw on the file's source.

/// `Char.isWhitespace`.
fn is_whitespace(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

/// `p.atEnd s`.
fn at_end(s: &str, p: u64) -> bool {
    p >= s.len() as u64
}

/// `p.get s`: the character starting at byte `p`, or `default` (`'A'`) off a boundary.
fn get_char(s: &str, p: u64) -> char {
    let p = p as usize;
    if p < s.len() && s.is_char_boundary(p) {
        s[p..].chars().next().unwrap_or('A')
    } else {
        'A'
    }
}

/// `isCursorOnWhitespace fileMap hoverPos`.
fn is_cursor_on_whitespace(source: &str, hover: u64) -> bool {
    at_end(source, hover) || is_whitespace(get_char(source, hover))
}

/// `isCursorInProperWhitespace fileMap hoverPos`.
fn is_cursor_in_proper_whitespace(source: &str, hover: u64) -> bool {
    (at_end(source, hover) || is_whitespace(get_char(source, hover)))
        && is_whitespace(get_char(source, hover.saturating_sub(1)))
}

/// `Syntax.Range.contains r pos includeStop`.
fn range_contains(start: u64, stop: u64, p: u64, include_stop: bool) -> bool {
    start <= p && if include_stop { p <= stop } else { p < stop }
}

// findBest?

/// `findBest?.isBetter gt a b`.
fn is_better<T>(gt: &dyn Fn(&T, &T) -> bool, a: &Option<T>, b: &Option<T>) -> bool {
    match (a, b) {
        (None, None) => false,
        (Some(_), None) => true,
        (None, Some(_)) => false,
        (Some(a), Some(b)) => gt(a, b),
    }
}

/// `infoTree.visitM (postNode := findBest?.choose gt f)` from context `ctx?`: `None` for a hole.
fn find_best_visit<T: Clone>(
    gt: &dyn Fn(&T, &T) -> bool,
    f: &dyn Fn(&ContextInfo, &Info, &PersistentArray<InfoTree>) -> Option<T>,
    ctx: Option<ContextInfo>,
    t: &InfoTree,
) -> Option<Option<T>> {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            let ctx = crate::elab::info_tree::basic::merge_into_outer_q(
                i.clone(),
                LOption::from_option(ctx),
            )
            .get()
            .cloned();
            find_best_visit(gt, f, ctx, t)
        }
        InfoTreeView::Node { i, children } => {
            let Some(c) = ctx else {
                // `panic! "unexpected context-free info tree node"` (`Id`'s default: `none`).
                let _: Nat = lean_types::externs::init::prelude::panic_core(
                    &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
                    LString::new(
                        "PANIC at Lean.Elab.InfoTree.visitM.go Lean.Elab.InfoTree.Util:65:21: unexpected context-free info tree node",
                    ),
                );
                return None;
            };
            use slean_rt::containers::PersistentArrayExt as _;
            let child_ctx =
                crate::elab::info_tree::basic::update_context_q(LOption::some(c.clone()), i)
                    .get()
                    .cloned();
            let child_values: Vec<Option<Option<T>>> = children.foldl(Vec::new(), |mut v, ch| {
                v.push(find_best_visit(gt, f, child_ctx.clone(), ch));
                v
            });
            // `choose ctx info cs childValues`.
            let best_child =
                child_values
                    .into_iter()
                    .map(|v| v.flatten())
                    .fold(
                        None,
                        |acc: Option<T>, v| if is_better(gt, &acc, &v) { acc } else { v },
                    );
            Some(match f(&c, i, children) {
                Some(v) => {
                    let v = Some(v);
                    if is_better(gt, &v, &best_child) {
                        v
                    } else {
                        best_child
                    }
                }
                None => best_child,
            })
        }
        _ => None,
    }
}

/// `findBest? infoTree gt f`.
fn find_best_q<T: Clone>(
    info_tree: &InfoTree,
    gt: &dyn Fn(&T, &T) -> bool,
    f: &dyn Fn(&ContextInfo, &Info, &PersistentArray<InfoTree>) -> Option<T>,
) -> Option<T> {
    find_best_visit(gt, f, None, info_tree).flatten()
}

/// `findClosestInfoWithLocalContextAt?.isBetter (_, ia) (_, ib)`.
fn closest_is_better(ia: &Info, ib: &Info) -> bool {
    let ea = crate::data::vocab::local_context::is_empty(&crate::elab::info_tree::util::lctx(ia));
    let eb = crate::data::vocab::local_context::is_empty(&crate::elab::info_tree::util::lctx(ib));
    if !ea && eb {
        true
    } else if ea && !eb {
        false
    } else {
        // `ib.isSmaller ia` and the fallback both answer `false`.
        crate::elab::info_tree::util::is_smaller(ia, ib)
    }
}

/// `findClosestInfoWithLocalContextAt? hoverPos infoTree`.
pub fn find_closest_info_with_local_context_at_q(
    hover_pos: &PosRaw,
    info_tree: &InfoTree,
) -> Option<(ContextInfo, Info)> {
    let gt = |a: &(ContextInfo, Info), b: &(ContextInfo, Info)| -> bool {
        closest_is_better(&a.1, &b.1)
    };
    let f = |ctx: &ContextInfo,
             info: &Info,
             _: &PersistentArray<InfoTree>|
     -> Option<(ContextInfo, Info)> {
        if crate::elab::info_tree::util::occurs_in_or_on_boundary(info, hover_pos) {
            Some((ctx.clone(), info.clone()))
        } else {
            None
        }
    };
    find_best_q(info_tree, &gt, &f)
}

/// `stx.findStack? (·.getRange?.any (·.contains hoverPos (includeStop := true)))`.
fn find_stack(root: &Syntax, hover: u64) -> Option<Vec<(Syntax, usize)>> {
    let visit = |stx: &Syntax| match crate::data::vocab::syntax::get_range_q(stx, false).get() {
        Some(r) => range_contains(idx(r.start()), idx(r.stop()), hover, true),
        None => false,
    };
    fn go(
        visit: &dyn Fn(&Syntax) -> bool,
        stack: Vec<(Syntax, usize)>,
        stx: &Syntax,
    ) -> Option<Vec<(Syntax, usize)>> {
        let n = nat_u64(&slean_init::core_data::init::prelude::syntax_get_num_args(
            stx,
        )) as usize;
        if n == 0 {
            // `accept := fun stx => !stx.hasArgs`.
            let mut s = vec![(stx.clone(), 0)];
            s.extend(stack);
            return Some(s);
        }
        for i in 0..n {
            let si = arg(stx, i);
            if visit(&si) {
                let mut st = vec![(stx.clone(), i)];
                st.extend(stack.iter().cloned());
                if let Some(r) = go(visit, st, &si) {
                    return Some(r);
                }
            }
        }
        None
    }
    if visit(root) {
        go(&visit, Vec::new(), root)
    } else {
        None
    }
}

/// `` stx matches `($_:ident.) ``.
fn is_ident_dot(stx: &Syntax) -> bool {
    kind_is(stx, &["Lean", "Parser", "Term", "completion"]) && is_ident(&arg(stx, 0))
}

/// `findSyntheticIdentifierCompletion? hoverPos infoTree`.
pub fn find_synthetic_identifier_completion_q(
    hover_pos: &PosRaw,
    info_tree: &InfoTree,
) -> Option<ContextualizedCompletionInfo> {
    let (ctx, info) = find_closest_info_with_local_context_at_q(hover_pos, info_tree)?;
    let hover = idx(hover_pos);
    let stack = find_stack(&crate::elab::info_tree::basic::info_stx(&info), hover)?;
    let stack: Vec<(Syntax, usize)> = stack
        .into_iter()
        .skip_while(|(stx, _)| !(is_ident(stx) || is_ident_dot(stx)))
        .collect();
    let (stx, _) = stack.first()?.clone();
    let is_dot_id = stack
        .iter()
        .any(|(s, _)| kind_is(s, &["Lean", "Parser", "Term", "dotIdent"]) && is_ident(&arg(s, 1)));
    if is_dot_id {
        return None;
    }
    let (id, dangling_dot) = if is_ident(&stx) {
        (get_id(&stx), false)
    } else if is_ident_dot(&stx) {
        (get_id(&arg(&stx, 0)), true)
    } else {
        return None;
    };
    let tail_pos = match get_tail_pos(&stx, false) {
        Some(p) => p,
        None => lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(pos(0)),
            LString::new("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none"),
        ),
    };
    let hover_info = if hover < idx(&tail_pos) {
        HoverInfo::inside(Nat::from_u64(idx(&tail_pos) - hover))
    } else {
        HoverInfo::after()
    };
    let lctx = crate::elab::info_tree::util::lctx(&info);
    Some(ContextualizedCompletionInfo::mk(
        hover_info,
        ctx,
        CompletionInfo::id(stx, id, dangling_dot, lctx, LOption::none()),
    ))
}

// isSyntheticTacticCompletion

struct TacticCompletion<'a> {
    file_map: &'a FileMap,
    source: &'a str,
    hover: u64,
}

impl<'a> TacticCompletion<'a> {
    fn new(file_map: &'a FileMap, hover_pos: &PosRaw) -> Self {
        TacticCompletion {
            file_map,
            source: file_map.source().as_str(),
            hover: idx(hover_pos),
        }
    }
}

impl TacticCompletion<'_> {
    fn go(
        &self,
        hover_file_pos: &Position,
        stx: &Syntax,
        leading_ws: u64,
        leading_token_tail_pos: Option<u64>,
    ) -> bool {
        match (get_pos(stx, false), get_tail_pos(stx, false)) {
            (Some(start_pos), Some(end_pos)) => {
                let in_range = idx(&start_pos).saturating_sub(leading_ws) <= self.hover
                    && self.hover <= idx(&end_pos) + trailing_size(stx);
                if !in_range {
                    return false;
                }
                let mut ws_before_arg = leading_ws;
                let mut last_arg_tail_pos = leading_token_tail_pos;
                for a in args(stx) {
                    if self.go(hover_file_pos, &a, ws_before_arg, last_arg_tail_pos) {
                        return true;
                    }
                    ws_before_arg = trailing_size(&a);
                    last_arg_tail_pos = get_tail_pos(&a, false)
                        .map(|p| idx(&p))
                        .or(last_arg_tail_pos);
                }
                self.is_completion_in_empty_tactic_block(stx, last_arg_tail_pos)
                    || self.is_completion_after_semicolon(stx)
                    || self.is_completion_on_tactic_block_indentation(hover_file_pos, stx)
            }
            _ => self.is_completion_in_empty_tactic_block(stx, leading_token_tail_pos),
        }
    }

    fn is_completion_on_tactic_block_indentation(
        &self,
        hover_file_pos: &Position,
        stx: &Syntax,
    ) -> bool {
        let Some(tactics_node) = get_tactics_node(stx) else {
            return false;
        };
        let Some(first_tactic_pos) = get_pos(&tactics_node, false) else {
            return false;
        };
        let first_tactic_column = to_position(self.file_map, &first_tactic_pos)
            .column()
            .clone();
        let in_block = *hover_file_pos.column() == first_tactic_column;
        is_cursor_in_proper_whitespace(self.source, self.hover) && in_block
    }

    fn is_completion_after_semicolon(&self, stx: &Syntax) -> bool {
        let Some(tactics_node) = get_tactics_node(stx) else {
            return false;
        };
        let tactics = args(&tactics_node);
        is_cursor_on_whitespace(self.source, self.hover)
            && tactics.iter().any(|tactic| {
                let Some(tail_pos) = get_tail_pos(tactic, false) else {
                    return false;
                };
                slean_init::core_data::init::meta::defs::syntax_is_token(
                    LString::new(";"),
                    tactic.clone(),
                ) && idx(&tail_pos) <= self.hover
                    && self.hover <= idx(&tail_pos) + trailing_size(tactic)
            })
    }

    fn is_completion_in_empty_tactic_block(
        &self,
        stx: &Syntax,
        leading_token_tail_pos: Option<u64>,
    ) -> bool {
        if !is_cursor_in_proper_whitespace(self.source, self.hover) {
            return false;
        }
        if !is_empty_tactic_block(stx) {
            return false;
        }
        if kind_is(stx, &["Lean", "Parser", "Tactic", "tacticSeqBracketed"]) {
            let Some(open_end_pos) = get_tail_pos(&arg(stx, 0), false) else {
                return false;
            };
            let Some(close_start_pos) = get_pos(&arg(stx, 2), false) else {
                return false;
            };
            return idx(&open_end_pos) <= self.hover && self.hover <= idx(&close_start_pos);
        }
        self.is_at_expected_tactic_indentation(leading_token_tail_pos)
    }

    fn is_at_expected_tactic_indentation(&self, leading_token_tail_pos: Option<u64>) -> bool {
        let Some(token_tail_pos) = leading_token_tail_pos else {
            return true;
        };
        let hover_file_pos = to_position(self.file_map, &pos(self.hover));
        let token_tail_file_pos = to_position(self.file_map, &pos(token_tail_pos));
        if hover_file_pos.line() == token_tail_file_pos.line() {
            return self.hover >= token_tail_pos;
        }
        let line_start =
            crate::data::data::position::line_start(self.file_map, token_tail_file_pos.line());
        let expected_column = self.count_leading_spaces(idx(&line_start)) + 2;
        nat_u64(hover_file_pos.column()) == expected_column
    }

    fn count_leading_spaces(&self, p: u64) -> u64 {
        let mut p = p;
        let mut n = 0;
        while !at_end(self.source, p) {
            let c = get_char(self.source, p);
            if c != ' ' {
                break;
            }
            p += c.len_utf8() as u64;
            n += 1;
        }
        n
    }
}

/// `isSyntheticTacticCompletion.getTacticsNode? stx`.
fn get_tactics_node(stx: &Syntax) -> Option<Syntax> {
    if kind_is(stx, &["Lean", "Parser", "Tactic", "tacticSeq1Indented"]) {
        Some(arg(stx, 0))
    } else if kind_is(stx, &["Lean", "Parser", "Tactic", "tacticSeqBracketed"]) {
        Some(arg(stx, 1))
    } else {
        None
    }
}

/// `isSyntheticTacticCompletion.isEmpty`.
fn is_empty(stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Missing => true,
        SyntaxView::Ident { .. } | SyntaxView::Atom { .. } => false,
        SyntaxView::Node { args, .. } => args.iter().all(is_empty),
        _ => unreachable!(),
    }
}

/// `isSyntheticTacticCompletion.isEmptyTacticBlock`.
fn is_empty_tactic_block(stx: &Syntax) -> bool {
    kind_is(stx, &["Lean", "Parser", "Tactic", "tacticSeq"]) && is_empty(stx)
        || kind_is(stx, &["Lean", "Parser", "Tactic", "tacticSeq1Indented"]) && is_empty(stx)
        || kind_is(stx, &["Lean", "Parser", "Tactic", "tacticSeqBracketed"])
            && is_empty(&arg(stx, 1))
}

/// `isSyntheticTacticCompletion fileMap hoverPos cmdStx`.
pub fn is_synthetic_tactic_completion(
    file_map: &FileMap,
    hover_pos: &PosRaw,
    cmd_stx: &Syntax,
) -> bool {
    let tc = TacticCompletion::new(file_map, hover_pos);
    let hover_file_pos = to_position(file_map, hover_pos);
    tc.go(&hover_file_pos, cmd_stx, 0, None)
}

/// `findOutermostContextInfo? i`.
pub fn find_outermost_context_info_q(i: &InfoTree) -> Option<ContextInfo> {
    match i.view() {
        InfoTreeView::Context { i: ctx, t } => match ctx.view() {
            PartialContextInfoView::CommandCtx { info } => Some(ContextInfo::mk(
                info.clone(),
                LOption::none(),
                LArray::new(),
            )),
            _ => find_outermost_context_info_q(t),
        },
        InfoTreeView::Node { children, .. } => {
            use slean_rt::containers::PersistentArrayExt as _;
            children.foldl(None, |found, c| {
                found.or_else(|| find_outermost_context_info_q(c))
            })
        }
        _ => None,
    }
}

/// `findSyntheticTacticCompletion? fileMap hoverPos cmdStx infoTree`.
pub fn find_synthetic_tactic_completion_q(
    file_map: &FileMap,
    hover_pos: &PosRaw,
    cmd_stx: &Syntax,
    info_tree: &InfoTree,
) -> Option<ContextualizedCompletionInfo> {
    let ctx = find_outermost_context_info_q(info_tree)?;
    if !is_synthetic_tactic_completion(file_map, hover_pos, cmd_stx) {
        return None;
    }
    Some(ContextualizedCompletionInfo::mk(
        HoverInfo::after(),
        ctx,
        CompletionInfo::tactic(Syntax::missing()),
    ))
}

/// `findExpectedTypeAt infoTree hoverPos`.
pub fn find_expected_type_at(
    info_tree: &InfoTree,
    hover_pos: &PosRaw,
) -> Option<(ContextInfo, Expr)> {
    let hover = idx(hover_pos);
    let p = Closure::from_fn(1, move |mut a| {
        let i = Info::from_obj(a.remove(0));
        let r = (|| {
            let p = crate::elab::info_tree::util::pos_q(&i).get().cloned()?;
            let tail = crate::elab::info_tree::util::tail_pos_q(&i)
                .get()
                .cloned()?;
            let InfoView::OfTermInfo { i: ti } = i.view() else {
                return None;
            };
            Some(ti.expected_type_q().get().is_some() && idx(&p) <= hover && hover <= idx(&tail))
        })()
        .unwrap_or(false);
        lean_obj::Obj::boxed(r as usize)
    });
    let r = crate::elab::info_tree::util::smallest_info_q(p.into_obj(), info_tree.clone())
        .get()
        .cloned()?;
    let (ctx, info) = (r.fst().clone(), r.snd().clone());
    let InfoView::OfTermInfo { i } = info.view() else {
        return None;
    };
    let expected = match i.expected_type_q().get() {
        Some(e) => e.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(crate::data::vocab::expr::mk_bvar(
                Nat::small(0),
            )),
            LString::new("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none"),
        ),
    };
    Some((ctx, expected))
}

/// `findWithLeadingToken? p stx` (`foldWithLeadingToken` at `Option Syntax`).
fn find_with_leading_token_q(
    p: &dyn Fn(Option<&Syntax>, &Syntax) -> bool,
    stx: &Syntax,
) -> Option<Syntax> {
    fn go(
        p: &dyn Fn(Option<&Syntax>, &Syntax) -> bool,
        leading: Option<Syntax>,
        acc: Option<Syntax>,
        stx: &Syntax,
    ) -> (Option<Syntax>, Option<Syntax>) {
        let acc = match acc {
            Some(found) => Some(found),
            None => {
                if p(leading.as_ref(), stx) {
                    Some(stx.clone())
                } else {
                    None
                }
            }
        };
        match stx.view() {
            SyntaxView::Missing => (None, acc),
            SyntaxView::Atom { .. } | SyntaxView::Ident { .. } => (Some(stx.clone()), acc),
            SyntaxView::Node { args, .. } => {
                let mut acc = acc;
                let mut last: Option<Syntax> = None;
                for a in args.iter() {
                    let (last2, acc2) = go(p, last.clone().or_else(|| leading.clone()), acc, a);
                    last = last2.or(last);
                    acc = acc2;
                }
                (last, acc)
            }
            _ => unreachable!(),
        }
    }
    go(p, None, None, stx).1
}

/// `foldWithLeadingToken.go f leadingToken? acc stx` over a Lean folding function
/// (`α → Option Syntax → Syntax → α`).
fn fold_with_leading_token_go(
    f: &Closure,
    leading: Option<Syntax>,
    acc: Obj,
    stx: &Syntax,
) -> (Option<Syntax>, Obj) {
    let acc = f.apply(vec![
        acc,
        LOption::from_option(leading.clone()).into_obj(),
        stx.clone().into_obj(),
    ]);
    match stx.view() {
        SyntaxView::Missing => (None, acc),
        SyntaxView::Atom { .. } | SyntaxView::Ident { .. } => (Some(stx.clone()), acc),
        SyntaxView::Node { args, .. } => {
            let mut acc = acc;
            let mut last: Option<Syntax> = None;
            for a in args.iter() {
                let (last2, acc2) =
                    fold_with_leading_token_go(f, last.clone().or_else(|| leading.clone()), acc, a);
                last = last2.or(last);
                acc = acc2;
            }
            (last, acc)
        }
        _ => unreachable!(),
    }
}

/// `isSyntheticStructFieldCompletion fileMap hoverPos cmdStx`.
pub fn is_synthetic_struct_field_completion(
    file_map: &FileMap,
    hover_pos: &PosRaw,
    cmd_stx: &Syntax,
) -> bool {
    let source = file_map.source().as_str().to_string();
    let hover = idx(hover_pos);
    let on_ws = is_cursor_on_whitespace(&source, hover);
    let in_proper_ws = is_cursor_in_proper_whitespace(&source, hover);
    if !on_ws {
        return false;
    }
    let hover_file_pos = to_position(file_map, hover_pos);
    let p = |leading: Option<&Syntax>, stx: &Syntax| -> bool {
        let Some(leading) = leading else {
            return false;
        };
        if !kind_is(stx, &["Lean", "Parser", "Term", "structInstFields"]) {
            return false;
        }
        let fields_and_seps = args(&arg(stx, 0));
        let Some(outer_start) = get_tail_pos(leading, true) else {
            return false;
        };
        let outer_stop =
            slean_init::core_data::init::meta::defs::syntax_get_trailing_tail_pos_q(stx, true)
                .get()
                .cloned()
                .or_else(|| {
                    slean_init::core_data::init::meta::defs::syntax_get_trailing_tail_pos_q(
                        leading, true,
                    )
                    .get()
                    .cloned()
                });
        let Some(outer_stop) = outer_stop else {
            return false;
        };
        if fields_and_seps.is_empty()
            && range_contains(idx(&outer_start), idx(&outer_stop), hover, true)
        {
            return true;
        }
        let after_sep = fields_and_seps.iter().enumerate().any(|(i, field_or_sep)| {
            if i % 2 == 0 || !matches!(field_or_sep.view(), SyntaxView::Atom { .. }) {
                return false;
            }
            let Some(sep_tail_pos) = get_tail_pos(field_or_sep, false) else {
                return false;
            };
            idx(&sep_tail_pos) <= hover && hover <= idx(&sep_tail_pos) + trailing_size(field_or_sep)
        });
        if after_sep {
            return true;
        }
        if !in_proper_ws {
            return false;
        }
        let Some(first_field_pos) = get_pos(stx, false) else {
            return false;
        };
        let first_field_column = to_position(file_map, &first_field_pos).column().clone();
        *hover_file_pos.column() == first_field_column
    };
    find_with_leading_token_q(&p, cmd_stx).is_some()
}

/// `findSyntheticFieldCompletion? fileMap hoverPos cmdStx infoTree`.
pub fn find_synthetic_field_completion_q(
    file_map: &FileMap,
    hover_pos: &PosRaw,
    cmd_stx: &Syntax,
    info_tree: &InfoTree,
) -> Option<ContextualizedCompletionInfo> {
    if !is_synthetic_struct_field_completion(file_map, hover_pos, cmd_stx) {
        return None;
    }
    let (ctx, expected_type) = find_expected_type_at(info_tree, hover_pos)?;
    let head = crate::data::vocab::expr::get_app_fn(&expected_type);
    let ExprView::Const {
        decl_name: type_name,
        ..
    } = head.view()
    else {
        return None;
    };
    let type_name = type_name.clone();
    if !crate::env::structure::is_structure(
        ctx.to_command_context_info().env().clone(),
        type_name.clone(),
    ) {
        return None;
    }
    let lctx = crate::lean_globals::lean::local_context::EMPTY
        .get()
        .clone();
    Some(ContextualizedCompletionInfo::mk(
        HoverInfo::after(),
        ctx,
        CompletionInfo::field_id(Syntax::missing(), LOption::none(), lctx, type_name),
    ))
}

/// `findSyntheticCompletions fileMap hoverPos cmdStx infoTree`.
pub fn find_synthetic_completions(
    file_map: &FileMap,
    hover_pos: &PosRaw,
    cmd_stx: &Syntax,
    info_tree: &InfoTree,
) -> Vec<ContextualizedCompletionInfo> {
    find_synthetic_tactic_completion_q(file_map, hover_pos, cmd_stx, info_tree)
        .or_else(|| find_synthetic_field_completion_q(file_map, hover_pos, cmd_stx, info_tree))
        .or_else(|| find_synthetic_identifier_completion_q(hover_pos, info_tree))
        .into_iter()
        .collect()
}

/// The compiled entries.
pub mod exports {

    fn lean_bool(o: Obj) -> bool {
        o.unbox().expect("a Bool is a boxed scalar") != 0
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isCursorOnWhitespace",
        boxed
    )]
    pub fn is_cursor_on_whitespace(file_map: &FileMap, hover_pos: &PosRaw) -> bool {
        super::is_cursor_on_whitespace(file_map.source().as_str(), idx(hover_pos))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isCursorInProperWhitespace",
        boxed
    )]
    pub fn is_cursor_in_proper_whitespace(file_map: &FileMap, hover_pos: &PosRaw) -> bool {
        super::is_cursor_in_proper_whitespace(file_map.source().as_str(), idx(hover_pos))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findClosestInfoWithLocalContextAt?.isBetter",
        boxed
    )]
    pub fn closest_is_better(a: &Prod<ContextInfo, Info>, b: &Prod<ContextInfo, Info>) -> bool {
        super::closest_is_better(a.snd(), b.snd())
    }
    /// `findBest?.isBetter gt a b`.
    #[lean_obj::lean_export("_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findBest?.isBetter", erased = [0], boxed, red_arg(x1, x2, x3), red_arg_boxed)]
    pub fn find_best_is_better(gt: Obj, a: LOption<Obj>, b: LOption<Obj>) -> bool {
        let gt = Closure::from_obj(gt);
        let gt = |x: &Obj, y: &Obj| lean_bool(gt.apply(vec![x.clone(), y.clone()]));
        super::is_better(&gt, &a.get().cloned(), &b.get().cloned())
    }
    /// `findBest?.choose gt f ctx info cs childValues`.
    #[lean_obj::lean_export("_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findBest?.choose", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
    pub fn find_best_choose(
        gt: Obj,
        f: Obj,
        ctx: ContextInfo,
        info: Info,
        cs: PersistentArray<InfoTree>,
        child_values: List<LOption<LOption<Obj>>>,
    ) -> LOption<Obj> {
        let gt = Closure::from_obj(gt);
        let gt = |x: &Obj, y: &Obj| lean_bool(gt.apply(vec![x.clone(), y.clone()]));
        let best_child = child_values
            .iter()
            .map(|v| v.get().and_then(|v| v.get().cloned()))
            .fold(None, |acc: Option<Obj>, v| {
                if super::is_better(&gt, &acc, &v) {
                    acc
                } else {
                    v
                }
            });
        let fv: LOption<Obj> = Value::from_obj(Closure::from_obj(f).apply(vec![
            ctx.into_obj(),
            info.into_obj(),
            cs.into_obj(),
        ]));
        LOption::from_option(match fv.get().cloned() {
            Some(v) => {
                let v = Some(v);
                if super::is_better(&gt, &v, &best_child) {
                    v
                } else {
                    best_child
                }
            }
            None => best_child,
        })
    }
    /// `findBest? infoTree gt f`.
    #[lean_obj::lean_export("_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findBest?", erased = [0], red_arg(x1, x2, x3))]
    pub fn find_best_q(info_tree: InfoTree, gt: Obj, f: Obj) -> LOption<Obj> {
        let gt = Closure::from_obj(gt);
        let gt = |x: &Obj, y: &Obj| lean_bool(gt.apply(vec![x.clone(), y.clone()]));
        let f = Closure::from_obj(f);
        let f = |c: &ContextInfo, i: &Info, cs: &PersistentArray<InfoTree>| -> Option<Obj> {
            let r: LOption<Obj> = Value::from_obj(f.apply(vec![
                c.clone().into_obj(),
                i.clone().into_obj(),
                cs.clone().into_obj(),
            ]));
            r.get().cloned()
        };
        LOption::from_option(super::find_best_q(&info_tree, &gt, &f))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isSyntheticTacticCompletion.countLeadingSpaces",
        boxed
    )]
    pub fn count_leading_spaces(file_map: &FileMap, p: PosRaw) -> Nat {
        Nat::from_u64(
            TacticCompletion::new(file_map, &PosRaw::mk(Nat::small(0)))
                .count_leading_spaces(idx(&p)),
        )
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isSyntheticTacticCompletion.getTacticsNode?"
    )]
    pub fn get_tactics_node_q(stx: Syntax) -> LOption<Syntax> {
        LOption::from_option(super::get_tactics_node(&stx))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isSyntheticTacticCompletion.go",
        boxed
    )]
    pub fn tactic_go(
        file_map: FileMap,
        hover_pos: &PosRaw,
        hover_file_pos: &Position,
        stx: Syntax,
        depth: Nat,
        leading: LOption<PosRaw>,
    ) -> bool {
        let tc = TacticCompletion::new(&file_map, hover_pos);
        tc.go(
            hover_file_pos,
            &stx,
            nat_u64(&depth),
            leading.get().map(idx),
        )
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isSyntheticTacticCompletion.isAtExpectedTacticIndentation",
        boxed
    )]
    pub fn is_at_expected_tactic_indentation(
        file_map: FileMap,
        hover_pos: &PosRaw,
        leading: &LOption<PosRaw>,
    ) -> bool {
        TacticCompletion::new(&file_map, hover_pos)
            .is_at_expected_tactic_indentation(leading.get().map(idx))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isSyntheticTacticCompletion.isCompletionAfterSemicolon",
        boxed
    )]
    pub fn is_completion_after_semicolon(
        file_map: &FileMap,
        hover_pos: &PosRaw,
        stx: Syntax,
    ) -> bool {
        TacticCompletion::new(file_map, hover_pos).is_completion_after_semicolon(&stx)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isSyntheticTacticCompletion.isCompletionInEmptyTacticBlock",
        boxed
    )]
    pub fn is_completion_in_empty_tactic_block(
        file_map: FileMap,
        hover_pos: &PosRaw,
        stx: Syntax,
        leading: &LOption<PosRaw>,
    ) -> bool {
        TacticCompletion::new(&file_map, hover_pos)
            .is_completion_in_empty_tactic_block(&stx, leading.get().map(idx))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isSyntheticTacticCompletion.isCompletionOnTacticBlockIndentation",
        boxed
    )]
    pub fn is_completion_on_tactic_block_indentation(
        file_map: FileMap,
        hover_pos: &PosRaw,
        hover_file_pos: &Position,
        stx: Syntax,
    ) -> bool {
        TacticCompletion::new(&file_map, hover_pos)
            .is_completion_on_tactic_block_indentation(hover_file_pos, &stx)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isSyntheticTacticCompletion.isEmpty",
        boxed
    )]
    pub fn is_empty(stx: &Syntax) -> bool {
        super::is_empty(stx)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isSyntheticTacticCompletion.isEmptyTacticBlock",
        boxed
    )]
    pub fn is_empty_tactic_block(stx: Syntax) -> bool {
        super::is_empty_tactic_block(&stx)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findOutermostContextInfo?.go"
    )]
    pub fn find_outermost_context_info_go(i: InfoTree) -> LOption<ContextInfo> {
        LOption::from_option(super::find_outermost_context_info_q(&i))
    }
    /// `foldWithLeadingToken f init stx` (`[Inhabited α]` unused: the fold has no partial cases).
    #[lean_obj::lean_export("_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.foldWithLeadingToken", erased = [0], boxed, red_arg(x2, x3, x4))]
    pub fn fold_with_leading_token(
        _inh: &lean_types::init::prelude::Inhabited<Obj>,
        f: Obj,
        init: Obj,
        stx: Syntax,
    ) -> Obj {
        fold_with_leading_token_go(&Closure::from_obj(f), None, init, &stx).1
    }
    #[lean_obj::lean_export("_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.foldWithLeadingToken.go", erased = [0], boxed, red_arg(x1, x3, x4, x5))]
    pub fn fold_with_leading_token_go_export(
        f: Obj,
        _inh: &lean_types::init::prelude::Inhabited<Obj>,
        leading: LOption<Syntax>,
        acc: Obj,
        stx: Syntax,
    ) -> Prod<LOption<Syntax>, Obj> {
        let (l, a) =
            fold_with_leading_token_go(&Closure::from_obj(f), leading.get().cloned(), acc, &stx);
        Prod::new(LOption::from_option(l), a)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findWithLeadingToken?"
    )]
    pub fn find_with_leading_token_q(p: Obj, stx: Syntax) -> LOption<Syntax> {
        let p = Closure::from_obj(p);
        let p = |l: Option<&Syntax>, s: &Syntax| {
            lean_bool(p.apply(vec![
                LOption::from_option(l.cloned()).into_obj(),
                s.clone().into_obj(),
            ]))
        };
        LOption::from_option(super::find_with_leading_token_q(&p, &stx))
    }
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findClosestInfoWithLocalContextAt?"
    )]
    pub fn find_closest_info_with_local_context_at_q(
        hover_pos: PosRaw,
        info_tree: InfoTree,
    ) -> LOption<Prod<ContextInfo, Info>> {
        LOption::from_option(
            super::find_closest_info_with_local_context_at_q(&hover_pos, &info_tree)
                .map(|(c, i)| Prod::new(c, i)),
        )
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findSyntheticIdentifierCompletion?"
    )]
    pub fn find_synthetic_identifier_completion_q(
        hover_pos: PosRaw,
        info_tree: InfoTree,
    ) -> LOption<ContextualizedCompletionInfo> {
        LOption::from_option(super::find_synthetic_identifier_completion_q(
            &hover_pos, &info_tree,
        ))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isSyntheticTacticCompletion",
        boxed
    )]
    pub fn is_synthetic_tactic_completion(
        file_map: FileMap,
        hover_pos: &PosRaw,
        cmd_stx: Syntax,
    ) -> bool {
        super::is_synthetic_tactic_completion(&file_map, hover_pos, &cmd_stx)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findOutermostContextInfo?"
    )]
    pub fn find_outermost_context_info_q(i: InfoTree) -> LOption<ContextInfo> {
        LOption::from_option(super::find_outermost_context_info_q(&i))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findSyntheticTacticCompletion?",
        boxed
    )]
    pub fn find_synthetic_tactic_completion_q(
        file_map: FileMap,
        hover_pos: &PosRaw,
        cmd_stx: Syntax,
        info_tree: InfoTree,
    ) -> LOption<ContextualizedCompletionInfo> {
        LOption::from_option(super::find_synthetic_tactic_completion_q(
            &file_map, hover_pos, &cmd_stx, &info_tree,
        ))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findExpectedTypeAt"
    )]
    pub fn find_expected_type_at(
        info_tree: InfoTree,
        hover_pos: PosRaw,
    ) -> LOption<Prod<ContextInfo, Expr>> {
        LOption::from_option(
            super::find_expected_type_at(&info_tree, &hover_pos).map(|(c, e)| Prod::new(c, e)),
        )
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.isSyntheticStructFieldCompletion",
        boxed
    )]
    pub fn is_synthetic_struct_field_completion(
        file_map: FileMap,
        hover_pos: PosRaw,
        cmd_stx: Syntax,
    ) -> bool {
        super::is_synthetic_struct_field_completion(&file_map, &hover_pos, &cmd_stx)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.SyntheticCompletion.0.Lean.Server.Completion.findSyntheticFieldCompletion?"
    )]
    pub fn find_synthetic_field_completion_q(
        file_map: FileMap,
        hover_pos: PosRaw,
        cmd_stx: Syntax,
        info_tree: InfoTree,
    ) -> LOption<ContextualizedCompletionInfo> {
        LOption::from_option(super::find_synthetic_field_completion_q(
            &file_map, &hover_pos, &cmd_stx, &info_tree,
        ))
    }
    #[lean_obj::lean_export("Lean.Server.Completion.findSyntheticCompletions")]
    pub fn find_synthetic_completions(
        file_map: FileMap,
        hover_pos: PosRaw,
        cmd_stx: Syntax,
        info_tree: InfoTree,
    ) -> LArray<ContextualizedCompletionInfo> {
        LArray::from_vec(super::find_synthetic_completions(
            &file_map, &hover_pos, &cmd_stx, &info_tree,
        ))
    }
}

#[allow(dead_code)]
fn _unused(_: List<Name>, _: Range) {}
