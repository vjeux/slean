//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/FmtM/Comments.lean`
//! (Copyright Lean FRO, Apache 2.0): comment extraction (`parseComments`, `collectComments`),
//! in-Doc comment insertion (`tryInsertingComments`), and post-rendering comment insertion
//! (`insertComments`).

#![forbid(unsafe_code)]

use crate::fmt::core_basic::{self as cb, FmtDoc};
use crate::fmt::error::{R, malformed_input_syntax};
use crate::fmt::primitives;
use crate::fmt::range_tree::{
    bin_search_leftmost, bin_search_rightmost, compare_ranges, range_includes, range_start,
    range_stop,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{
    PosRaw, PosRawApi as _, SourceInfo, SourceInfoView, SubstringRaw, SubstringRawApi as _, Syntax,
    SyntaxView,
};
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::fmt::fmt_m::attribute::{
    Comment, CommentApi as _, CommentCollectorEntry, CommentCollectorEntryApi as _,
    Kind as CommentKind, Placement as CommentPlacement, RangeKind, Whitespace as CommentWhitespace,
};
use lean_types::lean::fmt::fmt_m::line_info::{SyntaxLineInfo, SyntaxLineInfoApi as _};
use lean_types::lean::syntax::{Range, RangeApi as _};
use lean_types::lean_std::data::hash_map::basic::HashMap as LHashMap;
use lean_types::{Boxed, BoxedApi as _, OptionApi as _, Prod, ProdApi as _};
use slean_rt::containers::hash_map::HashMapExt;
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};

fn pos_usize(p: &PosRaw) -> usize {
    p.byte_idx().to_u64().unwrap_or(0) as usize
}

fn pos_raw(b: usize) -> PosRaw {
    PosRaw::mk(Nat::from_u64(b as u64))
}

fn range_key(r: &Range) -> (usize, usize) {
    (range_start(r), range_stop(r))
}

fn range_of_key((a, b): (usize, usize)) -> Range {
    Range::mk(pos_raw(a), pos_raw(b))
}

pub fn indent_str(s: &str, num_spaces: usize, skip_first_line: bool) -> String {
    let pad = " ".repeat(num_spaces);
    s.split('\n')
        .enumerate()
        .map(|(i, line)| {
            if skip_first_line && i == 0 {
                line.to_string()
            } else {
                format!("{pad}{line}")
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

// ---- Comment rendering & placement ----

#[derive(Clone, Debug)]
pub struct CommentRendering {
    pub rendered: String,
    pub is_multi_line: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RenderedPlacementKind {
    AfterClosestPreviousNewline,
    BeforeClosestNextNewline,
    AfterToken,
}

#[derive(Clone, Debug)]
struct RenderedPlacement {
    kind: RenderedPlacementKind,
    rendering: CommentRendering,
}

pub fn comment_render(c: &Comment) -> Vec<CommentRendering> {
    let content: Vec<&str> = c.content().iter().map(|s| s.as_str()).collect();
    match c.kind() {
        CommentKind::LineComment => {
            let lines: Vec<String> = content
                .iter()
                .map(|line| {
                    if line.chars().all(|ch| ch == '-') {
                        format!("--{line}")
                    } else {
                        format!("-- {line}")
                    }
                })
                .collect();
            let is_multi = lines.len() > 1;
            vec![CommentRendering {
                rendered: lines.join("\n"),
                is_multi_line: is_multi,
            }]
        }
        CommentKind::BlockComment => {
            let first = content.first().copied().unwrap_or("");
            let single = if first.is_empty() {
                "/- -/".to_string()
            } else {
                format!("/- {first} -/")
            };
            let multi = format!("/-\n{}\n-/", content.join("\n"));
            if content.len() == 1 {
                vec![
                    CommentRendering {
                        rendered: single,
                        is_multi_line: false,
                    },
                    CommentRendering {
                        rendered: multi,
                        is_multi_line: true,
                    },
                ]
            } else {
                vec![CommentRendering {
                    rendered: multi,
                    is_multi_line: true,
                }]
            }
        }
    }
}

fn comment_rendered_placements(c: &Comment) -> Vec<RenderedPlacement> {
    let mut out = Vec::new();
    for rendering in comment_render(c) {
        let kinds: &[RenderedPlacementKind] = match (c.kind(), c.placement()) {
            (CommentKind::LineComment, CommentPlacement::AfterToken) => &[
                RenderedPlacementKind::BeforeClosestNextNewline,
                RenderedPlacementKind::AfterClosestPreviousNewline,
            ],
            (CommentKind::LineComment, CommentPlacement::OnLineBeforeToken) => {
                &[RenderedPlacementKind::AfterClosestPreviousNewline]
            }
            (CommentKind::BlockComment, CommentPlacement::AfterToken) => {
                if rendering.is_multi_line {
                    &[RenderedPlacementKind::AfterClosestPreviousNewline]
                } else {
                    &[
                        RenderedPlacementKind::BeforeClosestNextNewline,
                        RenderedPlacementKind::AfterClosestPreviousNewline,
                    ]
                }
            }
            (CommentKind::BlockComment, CommentPlacement::OnLineBeforeToken) => {
                &[RenderedPlacementKind::AfterClosestPreviousNewline]
            }
        };
        for &kind in kinds {
            out.push(RenderedPlacement {
                kind,
                rendering: rendering.clone(),
            });
        }
    }
    out
}

fn kind_start_symbol(k: CommentKind) -> &'static str {
    match k {
        CommentKind::LineComment => "--",
        CommentKind::BlockComment => "/-",
    }
}

fn kind_end_symbol(k: CommentKind) -> &'static str {
    match k {
        CommentKind::LineComment => "\n",
        CommentKind::BlockComment => "-/",
    }
}

fn kind_has_nesting(k: CommentKind) -> bool {
    matches!(k, CommentKind::BlockComment)
}

// ---- Extraction: normalizeCommentContent & parseComments ----

pub fn normalize_comment_content(
    s: &str,
    start_symbol: &str,
    end_symbol: &str,
    start_column_offset: usize,
    is_line_comment: bool,
) -> Vec<String> {
    let s = s.strip_prefix(start_symbol).unwrap_or(s);
    let s = s.strip_suffix(end_symbol).unwrap_or(s);
    let lines: Vec<&str> = s.split('\n').map(|l| l.trim_end_matches(' ')).collect();
    let mut min_offset: Option<usize> = None;
    for (i, line) in lines.iter().enumerate() {
        let indent = line.chars().take_while(|&c| c == ' ').count();
        let line_len = line.chars().count();
        if indent == line_len {
            continue;
        }
        let base = if i == 0 {
            start_column_offset + start_symbol.chars().count()
        } else {
            0
        };
        let col = base + indent;
        min_offset = Some(match min_offset {
            None => col,
            Some(prev) => prev.min(col),
        });
    }
    let indentation = min_offset.unwrap_or(start_column_offset);
    let first_line = if is_line_comment {
        lines[0].strip_prefix(' ').unwrap_or(lines[0])
    } else {
        lines[0]
    };
    let mut deindented = Vec::with_capacity(lines.len());
    deindented.push(first_line.to_string());
    for line in &lines[1..] {
        let mut l = *line;
        let mut rem = indentation;
        while rem > 0 {
            if let Some(rest) = l.strip_prefix(' ') {
                l = rest;
                rem -= 1;
            } else {
                break;
            }
        }
        if is_line_comment {
            if let Some(rest) = l.strip_prefix(start_symbol) {
                l = rest.strip_prefix(' ').unwrap_or(rest);
            }
        }
        deindented.push(l.to_string());
    }
    let joined = deindented.join("\n");
    let content = if is_line_comment {
        joined.as_str()
    } else {
        joined.trim_matches(|c| c == ' ' || c == '\n')
    };
    content.split('\n').map(|l| l.to_string()).collect()
}

#[derive(Clone)]
struct PendingComment {
    kind: CommentKind,
    placement: CommentPlacement,
    original_token_range: Range,
    original_whitespace_kind: CommentWhitespace,
    empty_line_before: bool,
    raw: String,
    start_column_offset: usize,
    start_pos: usize,
    end_pos: usize,
}

impl PendingComment {
    fn finalize(self) -> Comment {
        let content = normalize_comment_content(
            &self.raw,
            kind_start_symbol(self.kind),
            kind_end_symbol(self.kind),
            self.start_column_offset,
            matches!(self.kind, CommentKind::LineComment),
        );
        let lcontent = LArray::from_vec(content.into_iter().map(|s| LString::new(&s)).collect());
        Comment::mk(
            self.kind,
            self.placement,
            self.original_token_range,
            Range::mk(pos_raw(self.start_pos), pos_raw(self.end_pos)),
            self.original_whitespace_kind,
            lcontent,
            self.empty_line_before,
        )
    }
}

fn is_groupable(group: &PendingComment, c: &PendingComment) -> bool {
    matches!(group.kind, CommentKind::LineComment)
        && matches!(c.kind, CommentKind::LineComment)
        && group.placement == c.placement
}

fn has_empty_line_between(
    newline_positions: &[usize],
    prev: &PendingComment,
    c: &PendingComment,
) -> bool {
    let Some((i, _)) = bin_search_rightmost(newline_positions, &c.start_pos, |&p| p, |a, b| a < b)
    else {
        return false;
    };
    if i == 0 {
        return false;
    }
    let line_before_c_start = newline_positions[i - 1] + 1;
    prev.end_pos <= line_before_c_start
}

/// Parse all comments in `sub` (which is a slice of `full_source` at `start..stop`).
pub fn parse_comments_str(
    line_infos: &[SyntaxLineInfo],
    original_token_range: &Range,
    ws_kind: CommentWhitespace,
    full_source: &str,
    ws_start: usize,
    ws_stop: usize,
) -> Vec<Comment> {
    let initial_ws = &full_source[ws_start..ws_stop];
    let first_nl_pos = initial_ws
        .find('\n')
        .map(|rel| ws_start + rel)
        .unwrap_or(ws_stop);

    let mut cur = ws_start;
    let mut closed: Vec<PendingComment> = Vec::new();
    let mut open: Option<PendingComment> = None;
    let mut nesting: usize = 0;

    while cur < ws_stop {
        let rest = &full_source[cur..ws_stop];
        if open.is_none() {
            let mut opened = false;
            for kind in [CommentKind::LineComment, CommentKind::BlockComment] {
                let sym = kind_start_symbol(kind);
                if rest.starts_with(sym) {
                    let (_, li) = bin_search_rightmost(
                        line_infos,
                        &cur,
                        |l| pos_usize(l.start_pos()),
                        |a, b| a < b,
                    )
                    .expect("parseComments: lineInfo");
                    let li_start = pos_usize(li.start_pos());
                    let start_col = full_source[li_start..cur].chars().count();
                    let is_after_nl = cur >= first_nl_pos;
                    let placement = if matches!(ws_kind, CommentWhitespace::Leading) || is_after_nl
                    {
                        CommentPlacement::OnLineBeforeToken
                    } else {
                        CommentPlacement::AfterToken
                    };
                    open = Some(PendingComment {
                        kind,
                        placement,
                        original_token_range: original_token_range.clone(),
                        original_whitespace_kind: ws_kind,
                        empty_line_before: false,
                        raw: sym.to_string(),
                        start_column_offset: start_col,
                        start_pos: cur,
                        end_pos: cur + sym.len(),
                    });
                    nesting = 1;
                    cur += sym.len();
                    opened = true;
                    break;
                }
            }
            if !opened {
                let ch = rest.chars().next().unwrap();
                cur += ch.len_utf8();
            }
        } else {
            let kind = open.as_ref().unwrap().kind;
            let end_sym = kind_end_symbol(kind);
            if rest.starts_with(end_sym) {
                let oc = open.as_mut().unwrap();
                oc.raw.push_str(end_sym);
                oc.end_pos += end_sym.len();
                cur += end_sym.len();
                nesting -= 1;
                if !kind_has_nesting(kind) || nesting == 0 {
                    closed.push(open.take().unwrap());
                }
                continue;
            }
            let start_sym = kind_start_symbol(kind);
            if kind_has_nesting(kind) && rest.starts_with(start_sym) {
                let oc = open.as_mut().unwrap();
                oc.raw.push_str(start_sym);
                oc.end_pos += start_sym.len();
                cur += start_sym.len();
                nesting += 1;
                continue;
            }
            let ch = rest.chars().next().unwrap();
            let oc = open.as_mut().unwrap();
            oc.raw.push(ch);
            oc.end_pos += ch.len_utf8();
            cur += ch.len_utf8();
        }
    }
    if let Some(oc) = open {
        if kind_end_symbol(oc.kind).chars().all(char::is_whitespace) {
            closed.push(oc);
        }
    }

    if closed.is_empty() {
        return Vec::new();
    }
    let nl_positions: Vec<usize> = initial_ws
        .match_indices('\n')
        .map(|(i, _)| ws_start + i)
        .collect();

    let mut grouped: Vec<PendingComment> = Vec::new();
    let mut group = closed[0].clone();
    for c in closed.into_iter().skip(1) {
        let empty_before = has_empty_line_between(&nl_positions, &group, &c);
        if empty_before || !is_groupable(&group, &c) {
            grouped.push(group);
            group = PendingComment {
                empty_line_before: empty_before,
                ..c
            };
        } else {
            group.raw.push_str(&c.raw);
            group.end_pos = c.end_pos;
        }
    }
    grouped.push(group);
    grouped.into_iter().map(PendingComment::finalize).collect()
}

pub fn substring_bounds(sub: &SubstringRaw) -> Option<(&str, usize, usize)> {
    let s = sub.str().as_str();
    let a = pos_usize(sub.start_pos());
    let b = pos_usize(sub.stop_pos());
    if a <= b && b <= s.len() && s.is_char_boundary(a) && s.is_char_boundary(b) {
        Some((s, a, b))
    } else {
        None
    }
}

pub fn parse_comments_sub(
    line_infos: &[SyntaxLineInfo],
    token_range: &Range,
    ws_kind: CommentWhitespace,
    sub: &SubstringRaw,
) -> Option<Vec<Comment>> {
    let (src, a, b) = substring_bounds(sub)?;
    Some(parse_comments_str(
        line_infos,
        token_range,
        ws_kind,
        src,
        a,
        b,
    ))
}

fn head_info_of(stx: &Syntax) -> Option<SourceInfo> {
    match stx.view() {
        SyntaxView::Missing => None,
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => Some(info.clone()),
        SyntaxView::Node { args, .. } => {
            for a in args.iter() {
                if let Some(i) = head_info_of(a) {
                    return Some(i);
                }
            }
            None
        }
    }
}

fn tail_info_of(stx: &Syntax) -> Option<SourceInfo> {
    match stx.view() {
        SyntaxView::Missing => None,
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => Some(info.clone()),
        SyntaxView::Node { args, .. } => {
            let v: Vec<&Syntax> = args.iter().collect();
            for a in v.into_iter().rev() {
                if let Some(i) = tail_info_of(a) {
                    return Some(i);
                }
            }
            None
        }
    }
}

/// Build a `Lean.Fmt.CommentCollector.Context` (`{ env, opts, lineInfos }`) Lean object.
pub fn mk_collector_ctx(
    env: LeanEnvironment,
    opts: Options,
    line_infos: LArray<SyntaxLineInfo>,
) -> Obj {
    Obj::new_ctor(
        0,
        [env.into_obj(), opts.into_obj(), line_infos.into_obj()],
        0,
    )
    .finish()
}

pub fn collector_leading_comments(ctx: &Obj, stx: &Syntax) -> Vec<Comment> {
    let Some(info) = head_info_of(stx) else {
        return Vec::new();
    };
    if let SourceInfoView::Original {
        leading,
        pos,
        end_pos,
        ..
    } = info.view()
    {
        let range = Range::mk(pos.clone(), end_pos.clone());
        let lis_arr = LArray::<SyntaxLineInfo>::cast_ref(
            ctx.ctor().expect("CommentCollector.Context").field(2),
        );
        let lis: Vec<SyntaxLineInfo> = lis_arr.iter().cloned().collect();
        parse_comments_sub(&lis, &range, CommentWhitespace::Leading, leading).unwrap_or_default()
    } else {
        Vec::new()
    }
}

pub fn collector_trailing_comments(ctx: &Obj, stx: &Syntax) -> Vec<Comment> {
    let Some(info) = tail_info_of(stx) else {
        return Vec::new();
    };
    if let SourceInfoView::Original {
        pos,
        trailing,
        end_pos,
        ..
    } = info.view()
    {
        let range = Range::mk(pos.clone(), end_pos.clone());
        let lis_arr = LArray::<SyntaxLineInfo>::cast_ref(
            ctx.ctor().expect("CommentCollector.Context").field(2),
        );
        let lis: Vec<SyntaxLineInfo> = lis_arr.iter().cloned().collect();
        parse_comments_sub(&lis, &range, CommentWhitespace::Trailing, trailing).unwrap_or_default()
    } else {
        Vec::new()
    }
}

// ---- collectComments ----

struct Claim {
    priority: Nat,
    associated_range: (usize, usize),
    comment: Comment,
}

fn go_claims(
    collectors: &[CommentCollectorEntry],
    ctx: &Obj,
    stx: &Syntax,
    claims: &mut HashMap<(usize, usize), Claim>,
) {
    let SyntaxView::Node { kind, args, .. } = stx.view() else {
        return;
    };
    if kind == &crate::core::rt::names::name(&["choice"]) {
        if let Some(first) = args.iter().next() {
            go_claims(collectors, ctx, first, claims);
        }
        return;
    }
    for entry in collectors {
        let arr_obj = Closure::from_obj(entry.collector().clone())
            .apply(vec![ctx.clone(), stx.clone().into_obj()]);
        let arr = LArray::<Prod<Comment, Range>>::from_obj(arr_obj);
        for pair in arr.iter() {
            let comment = pair.fst().clone();
            let assoc = range_key(pair.snd());
            let ws_key = range_key(comment.original_whitespace_range());
            let prio = entry.priority().clone();
            match claims.get_mut(&ws_key) {
                None => {
                    claims.insert(
                        ws_key,
                        Claim {
                            priority: prio,
                            associated_range: assoc,
                            comment,
                        },
                    );
                }
                Some(existing) => {
                    if existing.priority < prio {
                        *existing = Claim {
                            priority: prio,
                            associated_range: assoc,
                            comment,
                        };
                    }
                }
            }
        }
    }
    for arg in args.iter() {
        go_claims(collectors, ctx, arg, claims);
    }
}

/// Collect all comments in `stx`, keyed by associated syntax range `(start, stop)`.
pub fn collect_comments(
    env: &LeanEnvironment,
    opts: &Options,
    collectors: &[CommentCollectorEntry],
    line_infos: &[SyntaxLineInfo],
    stx: &Syntax,
) -> R<HashMap<(usize, usize), Vec<Comment>>> {
    let mut claims: HashMap<(usize, usize), Claim> = HashMap::new();
    if !collectors.is_empty() {
        let ctx = mk_collector_ctx(
            env.clone(),
            opts.clone(),
            LArray::from_vec(line_infos.to_vec()),
        );
        go_claims(collectors, &ctx, stx, &mut claims);
    }

    let claimed_ranges: HashSet<(usize, usize)> = claims.keys().copied().collect();
    let mut comments: HashMap<(usize, usize), Vec<Comment>> = HashMap::new();
    for claim in claims.into_values() {
        comments
            .entry(claim.associated_range)
            .or_default()
            .push(claim.comment);
    }

    let mut pending: Vec<Comment> = Vec::new();

    fn add_comments(
        line_infos: &[SyntaxLineInfo],
        comments: &mut HashMap<(usize, usize), Vec<Comment>>,
        range: (usize, usize),
        new_comments: Vec<Comment>,
    ) {
        for c in new_comments {
            let target = if matches!(c.kind(), CommentKind::BlockComment)
                && matches!(c.placement(), CommentPlacement::AfterToken)
                && c.content().len() > 1
            {
                let start = range_start(c.original_whitespace_range());
                let (_, li) = bin_search_rightmost(
                    line_infos,
                    &start,
                    |l| pos_usize(l.start_pos()),
                    |a, b| a < b,
                )
                .expect("collectComments: lineInfo");
                let first_tok = li.token_ranges().iter().next().expect("tokenRanges[0]");
                range_key(first_tok)
            } else {
                range
            };
            comments.entry(target).or_default().push(c);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn go(
        line_infos: &[SyntaxLineInfo],
        claimed: &HashSet<(usize, usize)>,
        pending: &mut Vec<Comment>,
        comments: &mut HashMap<(usize, usize), Vec<Comment>>,
        root: &Syntax,
        stx: &Syntax,
    ) -> R<()> {
        match stx.view() {
            SyntaxView::Missing => Ok(()),
            SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => {
                let range_opt = crate::data::vocab::syntax::source_info_get_range_q(false, info)
                    .get()
                    .cloned();
                let Some(range) = range_opt else {
                    return Err(malformed_input_syntax(root.clone(), "missing token range"));
                };
                if let SourceInfoView::Original {
                    leading, trailing, ..
                } = info.view()
                {
                    let Some(cs) =
                        parse_comments_sub(line_infos, &range, CommentWhitespace::Leading, leading)
                    else {
                        return Err(malformed_input_syntax(
                            root.clone(),
                            "substring is invalid and cannot be converted to a slice",
                        ));
                    };
                    for c in cs {
                        if !claimed.contains(&range_key(c.original_whitespace_range())) {
                            pending.push(c);
                        }
                    }
                    let pend = std::mem::take(pending);
                    add_comments(line_infos, comments, range_key(&range), pend);

                    let Some(cs) = parse_comments_sub(
                        line_infos,
                        &range,
                        CommentWhitespace::Trailing,
                        trailing,
                    ) else {
                        return Err(malformed_input_syntax(
                            root.clone(),
                            "substring is invalid and cannot be converted to a slice",
                        ));
                    };
                    let mut after = Vec::new();
                    for c in cs {
                        if !claimed.contains(&range_key(c.original_whitespace_range())) {
                            if matches!(c.placement(), CommentPlacement::AfterToken) {
                                after.push(c);
                            } else {
                                pending.push(c);
                            }
                        }
                    }
                    add_comments(line_infos, comments, range_key(&range), after);
                } else {
                    let pend = std::mem::take(pending);
                    add_comments(line_infos, comments, range_key(&range), pend);
                }
                Ok(())
            }
            SyntaxView::Node { kind, args, .. } => {
                if kind == &crate::core::rt::names::name(&["choice"]) {
                    if let Some(first) = args.iter().next() {
                        return go(line_infos, claimed, pending, comments, root, first);
                    }
                    return Ok(());
                }
                for a in args.iter() {
                    go(line_infos, claimed, pending, comments, root, a)?;
                }
                Ok(())
            }
        }
    }

    go(
        line_infos,
        &claimed_ranges,
        &mut pending,
        &mut comments,
        stx,
        stx,
    )?;
    for cs in comments.values_mut() {
        cs.sort_by_key(|c| range_start(c.original_whitespace_range()));
    }
    Ok(comments)
}

// ---- Placement: tryInsertingComments ----

fn comment_placement(c: &Comment) -> RenderedPlacementKind {
    match (c.kind(), c.placement()) {
        (CommentKind::LineComment, CommentPlacement::OnLineBeforeToken)
        | (CommentKind::BlockComment, CommentPlacement::OnLineBeforeToken) => {
            RenderedPlacementKind::AfterClosestPreviousNewline
        }
        (CommentKind::LineComment, CommentPlacement::AfterToken) => {
            RenderedPlacementKind::BeforeClosestNextNewline
        }
        (CommentKind::BlockComment, CommentPlacement::AfterToken) => {
            if c.content().len() > 1 {
                RenderedPlacementKind::AfterClosestPreviousNewline
            } else {
                RenderedPlacementKind::AfterToken
            }
        }
    }
}

fn is_separated_by_empty_line(prev: &Comment, next: &Comment) -> bool {
    matches!(prev.placement(), CommentPlacement::OnLineBeforeToken)
        && matches!(next.placement(), CommentPlacement::OnLineBeforeToken)
        && next.empty_line_before()
        && range_key(prev.original_token_range()) == range_key(next.original_token_range())
        && prev.original_whitespace_kind() == next.original_whitespace_kind()
        && range_stop(prev.original_whitespace_range())
            <= range_start(next.original_whitespace_range())
}

fn comment_eq(a: &Comment, b: &Comment) -> bool {
    a.kind() == b.kind()
        && a.placement() == b.placement()
        && range_key(a.original_token_range()) == range_key(b.original_token_range())
        && range_key(a.original_whitespace_range()) == range_key(b.original_whitespace_range())
        && a.original_whitespace_kind() == b.original_whitespace_kind()
        && a.empty_line_before() == b.empty_line_before()
        && a.content().len() == b.content().len()
        && a.content()
            .iter()
            .zip(b.content().iter())
            .all(|(x, y)| x.as_bytes() == y.as_bytes())
}

fn rendering_to_doc(r: &CommentRendering) -> FmtDoc {
    let lines: Vec<FmtDoc> = r
        .rendered
        .split('\n')
        .map(|s| cb::doc_text(LString::new(s)))
        .collect();
    cb::doc_aligned(cb::doc_join_using(&cb::doc_hard_nl(), &lines))
}

struct TryInsertState {
    comments: HashMap<u64, ((usize, usize), Vec<Comment>)>,
    keep_alive: Vec<FmtDoc>,
    cache: HashMap<usize, (FmtDoc, Vec<Comment>)>,
    fresh_tag_id: u64,
    syntax_to_tags: HashMap<(usize, usize), (Vec<u64>, RangeKind)>,
}

impl TryInsertState {
    fn tag_doc(&mut self, doc: FmtDoc, c: &Comment) -> FmtDoc {
        let id = self.fresh_tag_id;
        self.fresh_tag_id += 1;
        let rk = range_key(c.original_whitespace_range());
        self.syntax_to_tags
            .entry(rk)
            .and_modify(|(tags, _)| tags.push(id))
            .or_insert_with(|| (vec![id], RangeKind::Whitespace));
        cb::doc_tagged(Nat::from_u64(id), doc)
    }

    fn insert_comments(&mut self, anchor: FmtDoc, cs: &[Comment]) -> FmtDoc {
        const PENALTY: usize = 999_999;
        let penalty_cost = cb::cost_of_failure_fallback_penalty(PENALTY);
        let mut result = anchor;
        for c in cs {
            match comment_placement(c) {
                RenderedPlacementKind::AfterClosestPreviousNewline => continue,
                RenderedPlacementKind::BeforeClosestNextNewline => {
                    let docs: Vec<FmtDoc> = comment_render(c)
                        .iter()
                        .map(|r| {
                            let d = cb::doc_final(rendering_to_doc(r));
                            self.tag_doc(d, c)
                        })
                        .collect();
                    let after_line = cb::doc_append(
                        result.clone(),
                        cb::doc_free(cb::doc_append(
                            cb::doc_text(LString::new(" ")),
                            cb::doc_one_of(&docs),
                        )),
                    );
                    result = cb::doc_one_of(&[
                        after_line,
                        cb::doc_costing(penalty_cost.clone(), result),
                    ]);
                }
                RenderedPlacementKind::AfterToken => {
                    let renderings: Vec<CommentRendering> = comment_render(c)
                        .into_iter()
                        .filter(|r| !r.is_multi_line)
                        .collect();
                    let tok_docs: Vec<FmtDoc> = renderings
                        .iter()
                        .map(|r| {
                            let d = rendering_to_doc(r);
                            self.tag_doc(d, c)
                        })
                        .collect();
                    let after_tok = cb::doc_append(
                        cb::doc_append(result.clone(), cb::doc_text(LString::new(" "))),
                        cb::doc_one_of(&tok_docs),
                    );
                    let line_docs: Vec<FmtDoc> = renderings
                        .iter()
                        .map(|r| {
                            let d = cb::doc_final(rendering_to_doc(r));
                            self.tag_doc(d, c)
                        })
                        .collect();
                    let after_line = cb::doc_append(
                        result.clone(),
                        cb::doc_free(cb::doc_append(
                            cb::doc_text(LString::new(" ")),
                            cb::doc_one_of(&line_docs),
                        )),
                    );
                    result = cb::doc_one_of(&[
                        after_tok,
                        after_line,
                        cb::doc_costing(penalty_cost.clone(), result),
                    ]);
                }
            }
        }
        let mut next: Option<&Comment> = None;
        for c in cs.iter().rev() {
            if comment_placement(c) != RenderedPlacementKind::AfterClosestPreviousNewline {
                continue;
            }
            let docs: Vec<FmtDoc> = comment_render(c)
                .iter()
                .map(|r| {
                    let d = cb::doc_initial(rendering_to_doc(r));
                    self.tag_doc(d, c)
                })
                .collect();
            let sep = if next.is_some_and(|n| is_separated_by_empty_line(c, n)) {
                cb::doc_append(cb::doc_hard_nl(), cb::doc_hard_nl())
            } else {
                cb::doc_hard_nl()
            };
            let doc = cb::doc_aligned(cb::doc_append(
                cb::doc_free(cb::doc_append(cb::doc_one_of(&docs), sep)),
                result.clone(),
            ));
            result = cb::doc_one_of(&[doc, cb::doc_costing(penalty_cost.clone(), result)]);
            next = Some(c);
        }
        result
    }

    fn go_memoized(&mut self, d: FmtDoc) -> (FmtDoc, Vec<Comment>) {
        let key = d.as_obj().addr();
        if let Some(cached) = self.cache.get(&key) {
            return cached.clone();
        }
        self.keep_alive.push(d.clone());
        let res = self.go(d);
        self.cache.insert(key, res.clone());
        res
    }

    fn go(&mut self, d: FmtDoc) -> (FmtDoc, Vec<Comment>) {
        let o = d.as_obj();
        if o.unbox() == Some(0) {
            return (d, Vec::new());
        }
        let c = o.ctor().expect("Doc");
        match c.tag() {
            1 | 2 => (d, Vec::new()),
            3 => {
                let id_nat = Nat::cast_ref(c.field(1)).clone();
                let id = id_nat.to_u64().unwrap_or(0);
                let (inner, mut pend) = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()));
                let tagged = cb::doc_tagged(id_nat, inner);
                if let Some((_, extra)) = self.comments.get(&id) {
                    pend.extend(extra.iter().cloned());
                }
                (tagged, pend)
            }
            4 => {
                let (inner, p) = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()));
                (cb::doc_flattened(inner), p)
            }
            5 => {
                let (inner, p) = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()));
                (cb::doc_unflattenable(inner), p)
            }
            6 => {
                let n = Nat::cast_ref(c.field(1)).clone();
                let cum = c.u8(8) != 0;
                let (inner, p) = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()));
                (cb::doc_indented(n, cum, inner), p)
            }
            7 => {
                let (inner, p) = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()));
                (cb::doc_aligned(inner), p)
            }
            8 => {
                let onc = c.u8(8) != 0;
                let (inner, p) = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()));
                (cb::doc_unindented(onc, inner), p)
            }
            9 => {
                let (inner, p) = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()));
                (cb::doc_final(inner), p)
            }
            10 => {
                let (inner, p) = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()));
                (cb::doc_initial(inner), p)
            }
            11 => {
                let (inner, p) = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()));
                (cb::doc_free(inner), p)
            }
            12 => {
                let a = lean_types::lean::fmt::core::basic::Assertion::cast_ref(c.field(1)).clone();
                let (inner, p) = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()));
                (cb::doc_guarded(a, inner), p)
            }
            13 => {
                let cost =
                    lean_types::lean::fmt::core::formatter::DefaultCost::cast_ref(c.field(1))
                        .clone();
                let (inner, p) = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()));
                (cb::doc_costing(cost, inner), p)
            }
            14 => {
                let (d1, p1) = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()));
                let (d2, p2) = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()));
                let shared: Vec<Comment> = p1
                    .iter()
                    .filter(|c1| p2.iter().any(|c2| comment_eq(c1, c2)))
                    .cloned()
                    .collect();
                let p1_un: Vec<Comment> = p1
                    .into_iter()
                    .filter(|c1| !shared.iter().any(|s| comment_eq(c1, s)))
                    .collect();
                let p2_un: Vec<Comment> = p2
                    .into_iter()
                    .filter(|c2| !shared.iter().any(|s| comment_eq(c2, s)))
                    .collect();
                let d1 = self.insert_comments(d1, &p1_un);
                let d2 = self.insert_comments(d2, &p2_un);
                (cb::doc_either(d1, d2), shared)
            }
            15 => {
                let (mut d1, p1) = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()));
                let (before1, after1): (Vec<_>, Vec<_>) = p1.iter().cloned().partition(|c| {
                    comment_placement(c) == RenderedPlacementKind::AfterClosestPreviousNewline
                });
                let (mut d2, p2) = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()));
                let d1_empty = cb::doc_is_always_empty(&d1);
                let d2_empty = cb::doc_is_always_empty(&d2);
                if !d2_empty {
                    d1 = self.insert_comments(d1, &after1);
                }
                let (before2, after2): (Vec<_>, Vec<_>) = p2.iter().cloned().partition(|c| {
                    comment_placement(c) == RenderedPlacementKind::AfterClosestPreviousNewline
                });
                if !d1_empty {
                    d2 = self.insert_comments(d2, &before2);
                }
                let mut out_p = if !d2_empty { before1 } else { p1 };
                if !d1_empty {
                    out_p.extend(after2);
                } else {
                    out_p.extend(p2);
                }
                (cb::doc_append_raw(d1, d2), out_p)
            }
            _ => unreachable!("Doc tag out of range"),
        }
    }
}

pub fn try_inserting_comments(
    doc: FmtDoc,
    comments: &HashMap<(usize, usize), Vec<Comment>>,
    fresh_tag_id: u64,
    syntax_to_tags: HashMap<(usize, usize), (Vec<u64>, RangeKind)>,
) -> (FmtDoc, HashMap<(usize, usize), (Vec<u64>, RangeKind)>) {
    let handled_ws: Vec<(usize, usize)> = syntax_to_tags
        .iter()
        .filter(|(_, (_, k))| matches!(k, RangeKind::Whitespace))
        .map(|(&r, _)| r)
        .collect();

    let filtered: Vec<((usize, usize), Vec<Comment>)> = comments
        .iter()
        .filter_map(|(&r, cs)| {
            let kept: Vec<Comment> = cs
                .iter()
                .filter(|c| {
                    let (cs_a, cs_b) = range_key(c.original_whitespace_range());
                    !handled_ws.iter().any(|&(wa, wb)| wa <= cs_a && cs_b <= wb)
                })
                .cloned()
                .collect();
            if kept.is_empty() {
                None
            } else {
                Some((r, kept))
            }
        })
        .collect();

    let mut by_start: Vec<((usize, usize), u64)> = syntax_to_tags
        .iter()
        .filter_map(|(&r, (tags, _))| tags.first().map(|&t| (r, t)))
        .collect();
    by_start.sort_by(|(a, _), (b, _)| a.0.cmp(&b.0).then_with(|| (a.1 - a.0).cmp(&(b.1 - b.0))));

    let mut by_stop: Vec<((usize, usize), u64)> = by_start.clone();
    by_stop.sort_by(|(a, _), (b, _)| a.1.cmp(&b.1).then_with(|| (b.1 - b.0).cmp(&(a.1 - a.0))));

    let mut by_tag: HashMap<u64, ((usize, usize), Vec<Comment>)> = HashMap::new();
    for (range, cs) in filtered {
        if let Some((tags, _)) = syntax_to_tags.get(&range) {
            if let Some(&t0) = tags.first() {
                by_tag
                    .entry(t0)
                    .and_modify(|(_, prev)| prev.extend(cs.clone()))
                    .or_insert((range, cs));
                continue;
            }
        }
        let (prev_fb, next_fb): (Vec<_>, Vec<_>) = cs.into_iter().partition(|c| {
            matches!(c.placement(), CommentPlacement::AfterToken)
                && !(matches!(c.kind(), CommentKind::BlockComment) && c.content().len() > 1)
        });
        if !prev_fb.is_empty() {
            if let Some((_, &(r_fb, t_fb))) =
                bin_search_rightmost(&by_stop, &range.1, |e| e.0.1, |a, b| a < b)
            {
                by_tag
                    .entry(t_fb)
                    .and_modify(|(_, prev)| prev.extend(prev_fb.clone()))
                    .or_insert((r_fb, prev_fb));
            }
        }
        if !next_fb.is_empty() {
            if let Some((_, &(r_fb, t_fb))) =
                bin_search_leftmost(&by_start, &range.0, |e| e.0.0, |a, b| a < b)
            {
                by_tag
                    .entry(t_fb)
                    .and_modify(|(_, prev)| prev.extend(next_fb.clone()))
                    .or_insert((r_fb, next_fb));
            }
        }
    }
    for (_, cs) in by_tag.values_mut() {
        cs.sort_by_key(|c| range_start(c.original_whitespace_range()));
    }

    let mut st = TryInsertState {
        comments: by_tag,
        keep_alive: Vec::new(),
        cache: HashMap::new(),
        fresh_tag_id,
        syntax_to_tags,
    };
    let (d, p) = st.go(doc);
    let d = st.insert_comments(d, &p);
    (d, st.syntax_to_tags)
}

// ---- Post-rendering comment insertion (`insertComments`) ----

#[derive(Clone, Copy, Debug)]
pub struct CommentInsertion {
    pub pos: usize,
    pub size: usize,
}

#[derive(Clone, Copy, Debug)]
struct RenderLineInfo {
    length: usize,
    indentation: usize,
    start: usize,
    end: usize,
}

fn collect_render_line_infos(s: &str) -> Vec<RenderLineInfo> {
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut length = 0usize;
    let mut indentation = 0usize;
    let mut non_space = false;
    for (idx, c) in s.char_indices() {
        if c == ' ' && !non_space {
            length += 1;
            indentation += 1;
        } else if c == '\n' {
            out.push(RenderLineInfo {
                length,
                indentation,
                start,
                end: idx,
            });
            start = idx + 1;
            length = 0;
            indentation = 0;
            non_space = false;
        } else {
            length += 1;
            non_space = true;
        }
    }
    out.push(RenderLineInfo {
        length,
        indentation,
        start,
        end: s.len(),
    });
    out
}

fn trimmed_range(s: &str) -> (usize, usize) {
    let start = s
        .char_indices()
        .find(|&(_, c)| !c.is_whitespace())
        .map(|(i, _)| i)
        .unwrap_or(s.len());
    let end = s
        .char_indices()
        .rev()
        .find(|&(_, c)| !c.is_whitespace())
        .map(|(i, c)| i + c.len_utf8())
        .unwrap_or(0);
    if start <= end {
        (start, end)
    } else {
        (start, s.len())
    }
}

fn find_best_rendered_range(rendering: &str, ranges: &HashSet<(usize, usize)>) -> (usize, usize) {
    let mut best: Option<((usize, usize), usize)> = None;
    for &r in ranges {
        let len = rendering[r.0..r.1].chars().count();
        match best {
            None => best = Some((r, len)),
            Some((br, bl)) => {
                if len < bl || (len == bl && r.0 < br.0) {
                    best = Some((r, len));
                }
            }
        }
    }
    best.expect("non-empty rendered range set").0
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct RevSubsliceKey(usize, usize);

impl Ord for RevSubsliceKey {
    fn cmp(&self, other: &Self) -> Ordering {
        // Descending by `(start asc, end desc)` => reverse of `compareSubslicesLargest`.
        other.0.cmp(&self.0).then_with(|| self.1.cmp(&other.1))
    }
}

impl PartialOrd for RevSubsliceKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

pub fn insert_comments(
    max_column_width: usize,
    rendering: &str,
    syntax_to_rendered: &HashMap<(usize, usize), HashSet<(usize, usize)>>,
    comments: &HashMap<(usize, usize), Vec<Comment>>,
    protected_ranges: &[(usize, usize)],
    rendered_line_comments: &[usize],
) -> (String, Vec<CommentInsertion>) {
    // 1. Reassociate comments to rendered subslices.
    let mut by_start: Vec<((usize, usize), &HashSet<(usize, usize)>)> =
        syntax_to_rendered.iter().map(|(&r, s)| (r, s)).collect();
    by_start.sort_by(|(a, _), (b, _)| a.0.cmp(&b.0).then_with(|| (a.1 - a.0).cmp(&(b.1 - b.0))));
    let mut by_stop = by_start.clone();
    by_stop.sort_by(|(a, _), (b, _)| a.1.cmp(&b.1).then_with(|| (b.1 - b.0).cmp(&(a.1 - a.0))));

    let mut sorted_comments: Vec<((usize, usize), &Vec<Comment>)> =
        comments.iter().map(|(&r, cs)| (r, cs)).collect();
    sorted_comments.sort_by(|(a, _), (b, _)| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)));

    let fallback_trimmed = {
        let mut s = HashSet::new();
        s.insert(trimmed_range(rendering));
        s
    };

    let mut reassociated: HashMap<(usize, usize), Vec<Comment>> = HashMap::new();
    for (range, cs) in sorted_comments {
        if let Some(exact) = syntax_to_rendered.get(&range) {
            let best = find_best_rendered_range(rendering, exact);
            reassociated
                .entry(best)
                .or_default()
                .extend(cs.iter().cloned());
            continue;
        }
        let (prev_fb, next_fb): (Vec<_>, Vec<_>) = cs.iter().cloned().partition(|c| {
            matches!(c.placement(), CommentPlacement::AfterToken)
                && !(matches!(c.kind(), CommentKind::BlockComment) && c.content().len() > 1)
        });
        if !prev_fb.is_empty() {
            let set = bin_search_rightmost(&by_stop, &range.1, |e| e.0.1, |a, b| a < b)
                .map(|(_, e)| e.1)
                .unwrap_or(&fallback_trimmed);
            let best = find_best_rendered_range(rendering, set);
            reassociated.entry(best).or_default().extend(prev_fb);
        }
        if !next_fb.is_empty() {
            let set = bin_search_leftmost(&by_start, &range.0, |e| e.0.0, |a, b| a < b)
                .map(|(_, e)| e.1)
                .unwrap_or(&fallback_trimmed);
            let best = find_best_rendered_range(rendering, set);
            reassociated.entry(best).or_default().extend(next_fb);
        }
    }

    // 2. Determine rendered multi-line protected token ranges (outer non-overlapping).
    let mut ml_ranges: Vec<(usize, usize)> = Vec::new();
    for pr in protected_ranges {
        if let Some(set) = syntax_to_rendered.get(pr) {
            for &rr in set {
                if rendering[rr.0..rr.1].contains('\n') {
                    ml_ranges.push(rr);
                }
            }
        }
    }
    ml_ranges.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)));
    let mut outer_ml: Vec<(usize, usize)> = Vec::new();
    for rr in ml_ranges {
        if outer_ml.last().is_some_and(|&prev| rr.1 <= prev.1) {
            continue;
        }
        outer_ml.push(rr);
    }

    // 3. Determine comment insertions.
    let line_infos = collect_render_line_infos(rendering);
    let mut lc_line_starts: HashSet<usize> = HashSet::new();
    for &pos in rendered_line_comments {
        if let Some((_, li)) = bin_search_rightmost(&line_infos, &pos, |l| l.start, |a, b| a < b) {
            lc_line_starts.insert(li.start);
        }
    }

    let find_li = |pos: usize| -> RenderLineInfo {
        *bin_search_rightmost(&line_infos, &pos, |l| l.start, |a, b| a < b)
            .expect("findLineInfoContaining")
            .1
    };
    let ml_containing = |pos: usize| -> Option<(usize, usize)> {
        let (_, &tok) = bin_search_rightmost(&outer_ml, &pos, |r| r.0, |a, b| a < b)?;
        if tok.0 < pos && pos < tok.1 {
            Some(tok)
        } else {
            None
        }
    };
    let escape_ml = |mut li: RenderLineInfo| -> RenderLineInfo {
        while let Some(tok) = ml_containing(li.start) {
            li = find_li(tok.0);
        }
        li
    };

    let ordered: BTreeMap<RevSubsliceKey, Vec<Comment>> = reassociated
        .into_iter()
        .map(|((a, b), mut cs)| {
            cs.reverse();
            (RevSubsliceKey(a, b), cs)
        })
        .collect();

    let mut insertions_map: HashMap<usize, String> = HashMap::new();
    let mut first_inserted: HashMap<usize, Comment> = HashMap::new();

    for (RevSubsliceKey(r_start, r_end), cs) in ordered {
        for c in cs {
            let placements = comment_rendered_placements(&c);
            let last_idx = placements.len().saturating_sub(1);
            for (i, rp) in placements.iter().enumerate() {
                let is_final = i == last_idx;
                let width = rp
                    .rendering
                    .rendered
                    .split('\n')
                    .map(|l| l.chars().count())
                    .max()
                    .unwrap_or(0);
                match rp.kind {
                    RenderedPlacementKind::AfterClosestPreviousNewline => {
                        let li = escape_ml(find_li(r_start));
                        if !is_final && li.indentation + width > max_column_width {
                            continue;
                        }
                        let ins_pos = li.start;
                        let mut text = format!(
                            "{}\n",
                            indent_str(&rp.rendering.rendered, li.indentation, false)
                        );
                        if first_inserted
                            .get(&ins_pos)
                            .is_some_and(|next_c| is_separated_by_empty_line(&c, next_c))
                        {
                            text.push('\n');
                        }
                        insertions_map
                            .entry(ins_pos)
                            .and_modify(|existing| *existing = format!("{text}{existing}"))
                            .or_insert(text);
                        first_inserted.insert(ins_pos, c.clone());
                    }
                    RenderedPlacementKind::BeforeClosestNextNewline => {
                        let li = find_li(r_end);
                        if ml_containing(li.end).is_some() {
                            continue;
                        }
                        if lc_line_starts.contains(&li.start) {
                            continue;
                        }
                        let ins_pos = li.end;
                        if insertions_map.contains_key(&ins_pos) {
                            continue;
                        }
                        if li.length + 1 + width > max_column_width {
                            continue;
                        }
                        let text = format!(
                            " {}",
                            indent_str(&rp.rendering.rendered, li.length + 1, true)
                        );
                        insertions_map.insert(ins_pos, text);
                    }
                    RenderedPlacementKind::AfterToken => unreachable!(),
                }
                break;
            }
        }
    }

    let mut insertions: Vec<(usize, String)> = insertions_map.into_iter().collect();
    insertions.sort_by_key(|(pos, _)| *pos);

    let mut out = String::with_capacity(rendering.len() + 64);
    let mut records = Vec::with_capacity(insertions.len());
    let mut start_pos = 0usize;
    for (ins_pos, text) in insertions {
        out.push_str(&rendering[start_pos..ins_pos]);
        let before = out.len();
        out.push_str(&text);
        if let Some(after_ch) = rendering[ins_pos..].chars().next() {
            if let Some(end_ch) = text.chars().next_back() {
                if !end_ch.is_whitespace() && !after_ch.is_whitespace() {
                    out.push(' ');
                }
            }
        }
        records.push(CommentInsertion {
            pos: ins_pos,
            size: out.len() - before,
        });
        start_pos = ins_pos;
    }
    out.push_str(&rendering[start_pos..]);
    (out, records)
}

/// Convert Lean `HashMap Syntax.Range (Array TagId × RangeKind)` to Rust `HashMap`.
pub fn lean_tags_to_rust(
    tags: &LHashMap<Range, Prod<LArray<Nat>, Boxed<RangeKind>>>,
) -> HashMap<(usize, usize), (Vec<u64>, RangeKind)> {
    tags.fold(HashMap::new(), |mut out, r, p| {
        let ids: Vec<u64> = p.fst().iter().map(|n| n.to_u64().unwrap_or(0)).collect();
        let kind = p.snd().get();
        out.insert(range_key(r), (ids, kind));
        out
    })
}

pub fn rust_tags_to_lean(
    tags: HashMap<(usize, usize), (Vec<u64>, RangeKind)>,
) -> LHashMap<Range, Prod<LArray<Nat>, Boxed<RangeKind>>> {
    let mut out: LHashMap<Range, Prod<LArray<Nat>, Boxed<RangeKind>>> = HashMapExt::empty();
    for (rk, (ids, kind)) in tags {
        let arr = LArray::from_vec(ids.into_iter().map(Nat::from_u64).collect());
        out = out.insert(range_of_key(rk), Prod::new(arr, Boxed::new(kind)));
    }
    out
}

#[allow(dead_code)]
fn _unused_imports_guard() {
    let _ = (
        compare_ranges,
        range_includes,
        primitives::MULTI_LINE_RAW_TAG_ID,
    );
    let _: Option<Obj> = None;
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, s};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.Comment.instInhabitedRendering", module = "Lean.Fmt.FmtM.Comments")] pub c_l_lean_fmt_comment_instinhabitedrendering "Lean.Fmt.Comment.instInhabitedRendering" = {
        let x_1 = c_l_lean_fmt_comment_instinhabitedrendering_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.Comment.instInhabitedRendering.default", module = "Lean.Fmt.FmtM.Comments")] pub c_l_lean_fmt_comment_instinhabitedrendering_default "Lean.Fmt.Comment.instInhabitedRendering.default" = {
        let x_1 = c_l_lean_fmt_comment_instinhabitedrendering_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_comment_instinhabitedrendering_default_closed_0 "Lean.Fmt.Comment.instInhabitedRendering.default._closed_0" = {
        let x_1 = 0u8;
        let x_2 = c_l_private_init_data_array_basic_0_array_mapfinidxmunsafe_map_at_00_private_lean_fmt_fmtm_comments_0_string_indent_spec_3_redarg_closed_0();
        let x_3 = ctor(0, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_array_basic_0_array_mapfinidxmunsafe_map_at_00_private_lean_fmt_fmtm_comments_0_string_indent_spec_3_redarg_closed_0 "_private.Init.Data.Array.Basic.0.Array.mapFinIdxMUnsafe.map._at_._private.Lean.Fmt.FmtM.Comments.0.String.indent.spec_3._redArg._closed_0" = {
        let x_1 = s("");
        x_1
    } }
}
