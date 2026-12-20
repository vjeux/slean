//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/FmtM/Main.lean`
//! (Copyright Lean FRO, Apache 2.0): `commandMain`, `fileMain`, `validateSyntax`,
//! `checkUnitRanges`, `fileMapWithPrefix`, `reparseRendering`, `checkReparse`, `normalize`.

#![forbid(unsafe_code)]

use crate::fmt::attribute::get_comment_collectors;
use crate::fmt::basic::{
    fmt, fmt_leading_with_retained_newlines_and_comments, fmt_m_run,
    fmt_trailing_with_retained_newlines_and_comments, resolve_choice_nodes,
};
use crate::fmt::comments::{
    self, CommentInsertion, collect_comments, insert_comments, lean_tags_to_rust,
    parse_comments_sub, try_inserting_comments,
};
use crate::fmt::core_formatter::format_rust;
use crate::fmt::error::{R, error_of_formatting_error, malformed_input_syntax};
use crate::fmt::line_info::collect_syntax_line_infos;
use crate::fmt::primitives as p;
use crate::fmt::range_tree::{bin_search_leftmost, bin_search_rightmost, range_start, range_stop};
use crate::fmt::util_module::mk_module_syntax;
use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{
    Except, ExceptApi as _, PosRaw, PosRawApi as _, SourceInfo, SourceInfoView, SubstringRaw,
    SubstringRawApi as _, Syntax, SyntaxApi as _, SyntaxView,
};
use lean_types::lean::data::position::{FileMap, FileMapApi as _};
use lean_types::lean::fmt::fmt_m::attribute::{
    BacktrackableStateApi as _, Comment, CommentApi as _, Context as FmtContext, ContextApi as _,
    Kind as CommentKind, Placement as CommentPlacement, RangeKind, StateApi as _,
    TaggedDocApi as _, Whitespace as CommentWhitespace,
};
use lean_types::lean::fmt::fmt_m::error::{
    Error as FmtError, ErrorApi as _, FmtError as InnerFmtError, FmtErrorApi as _,
};
use lean_types::lean::fmt::fmt_m::line_info::SyntaxLineInfo;
use lean_types::lean::fmt::fmt_m::main::{
    CommandRendering, CommandRenderingApi as _, RenderedUnit, RenderedUnitApi as _,
    RenderingCheckFailure, RenderingCheckFailureApi as _, UnitMismatch,
};
use lean_types::lean::syntax::{Range, RangeApi as _};
use lean_types::{Option as LOption, OptionApi as _};
use std::collections::{HashMap, HashSet};

crate::static_name! {
    N_CHOICE = "choice";
}

fn pos_usize(p: &PosRaw) -> usize {
    p.byte_idx().to_u64().unwrap_or(0) as usize
}

fn pos_raw(b: usize) -> PosRaw {
    PosRaw::mk(Nat::from_u64(b as u64))
}

/// Trim trailing spaces on each line, drop trailing empty lines, ensure a single trailing `\n`.
pub fn normalize(rendering: &str) -> String {
    let mut lines: Vec<&str> = rendering
        .split('\n')
        .map(|l| l.trim_end_matches(' '))
        .collect();
    while lines.last().is_some_and(|l| l.is_empty()) {
        lines.pop();
    }
    lines.push("");
    lines.join("\n")
}

fn connect_tags(
    syntax_to_tags: &HashMap<(usize, usize), (Vec<u64>, RangeKind)>,
    tags_to_rendered: &HashMap<u64, HashSet<(usize, usize)>>,
) -> HashMap<(usize, usize), (HashSet<(usize, usize)>, RangeKind)> {
    let mut out = HashMap::new();
    for (&rk, (tags, kind)) in syntax_to_tags {
        let mut ranges = HashSet::new();
        for &t in tags {
            if let Some(rs) = tags_to_rendered.get(&t) {
                for &(a, b) in rs {
                    if a < b {
                        ranges.insert((a, b));
                    }
                }
            }
        }
        if !ranges.is_empty() {
            out.insert(rk, (ranges, *kind));
        }
    }
    out
}

fn filter_already_formatted_comments(
    comments: &HashMap<(usize, usize), Vec<Comment>>,
    ws_rendered: &HashMap<(usize, usize), HashSet<(usize, usize)>>,
) -> HashMap<(usize, usize), Vec<Comment>> {
    let ws_keys: Vec<(usize, usize)> = ws_rendered.keys().copied().collect();
    let mut out = HashMap::new();
    for (&rk, cs) in comments {
        let kept: Vec<Comment> = cs
            .iter()
            .filter(|c| {
                let wr = c.original_whitespace_range();
                let (ca, cb) = (range_start(wr), range_stop(wr));
                !ws_keys.iter().any(|&(wa, wb)| wa <= ca && cb <= wb)
            })
            .cloned()
            .collect();
        if !kept.is_empty() {
            out.insert(rk, kept);
        }
    }
    out
}

fn insert_remaining_comments(
    rendering: &str,
    nodes_rendered: &HashMap<(usize, usize), HashSet<(usize, usize)>>,
    ws_rendered: &HashMap<(usize, usize), HashSet<(usize, usize)>>,
    comments: &HashMap<(usize, usize), Vec<Comment>>,
    protected_ranges: &[(usize, usize)],
) -> (String, Vec<CommentInsertion>) {
    let mut rendered_line_comments = Vec::new();
    for cs in comments.values() {
        for c in cs {
            if matches!(c.kind(), CommentKind::LineComment) {
                let wr = c.original_whitespace_range();
                let key = (range_start(wr), range_stop(wr));
                if let Some(subs) = ws_rendered.get(&key) {
                    for &(start, _) in subs {
                        rendered_line_comments.push(start);
                    }
                }
            }
        }
    }
    let rem = filter_already_formatted_comments(comments, ws_rendered);
    insert_comments(
        100,
        rendering,
        nodes_rendered,
        &rem,
        protected_ranges,
        &rendered_line_comments,
    )
}

fn collect_ranges(stx: &Syntax) -> (Vec<(usize, usize)>, HashMap<(usize, usize), Syntax>) {
    fn go(
        stx: &Syntax,
        collect_tokens: bool,
        tokens: &mut Vec<(usize, usize)>,
        nodes: &mut HashMap<(usize, usize), Syntax>,
    ) -> Option<(usize, usize)> {
        match stx.view() {
            SyntaxView::Missing => None,
            SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => {
                if let SourceInfoView::Original { pos, end_pos, .. } = info.view() {
                    let r = (pos_usize(pos), pos_usize(end_pos));
                    nodes.insert(r, stx.clone());
                    if collect_tokens && r.0 < r.1 {
                        tokens.push(r);
                    }
                    Some(r)
                } else {
                    None
                }
            }
            SyntaxView::Node { kind, args, .. } => {
                let mut start = None;
                let mut stop = None;
                for (i, a) in args.iter().enumerate() {
                    let later_choice = kind == N_CHOICE.get() && i > 0;
                    if let Some((as_, ae)) = go(a, collect_tokens && !later_choice, tokens, nodes) {
                        if start.is_none() {
                            start = Some(as_);
                        }
                        stop = Some(ae);
                    }
                }
                let (Some(a), Some(b)) = (start, stop) else {
                    return None;
                };
                nodes.insert((a, b), stx.clone());
                Some((a, b))
            }
        }
    }
    let mut tokens = Vec::new();
    let mut nodes = HashMap::new();
    go(stx, true, &mut tokens, &mut nodes);
    (tokens, nodes)
}

fn rendered_units(
    stx: &Syntax,
    nodes_rendered: &HashMap<(usize, usize), HashSet<(usize, usize)>>,
    insertions: &[CommentInsertion],
) -> Vec<RenderedUnit> {
    let (_, input_nodes) = collect_ranges(stx);
    let mut size_before = Vec::with_capacity(insertions.len() + 1);
    size_before.push(0usize);
    for ins in insertions {
        size_before.push(*size_before.last().unwrap() + ins.size);
    }
    let shift = |pos: usize, is_start: bool| -> usize {
        let n = if is_start {
            bin_search_rightmost(insertions, &pos, |i| i.pos, |a, b| a < b)
                .map(|(i, _)| i + 1)
                .unwrap_or(0)
        } else {
            bin_search_leftmost(insertions, &pos, |i| i.pos, |a, b| a < b)
                .map(|(i, _)| i)
                .unwrap_or(insertions.len())
        };
        pos + size_before[n]
    };

    let mut units = Vec::new();
    for (&input_range, subs) in nodes_rendered {
        let Some(input) = input_nodes.get(&input_range) else {
            continue;
        };
        for &(a, b) in subs {
            units.push(RenderedUnit::mk(
                input.clone(),
                pos_raw(shift(a, true)),
                pos_raw(shift(b, false)),
            ));
        }
    }
    units
}

pub fn command_raw(ctx: &FmtContext, stx: &Syntax) -> R<String> {
    let Some(range) = p::syntax_range(stx) else {
        return Err(malformed_input_syntax(stx.clone(), "missing range"));
    };
    let (a, b) = (range_start(&range), range_stop(&range));
    let src = ctx.text().source().as_str();
    if a > b || b > src.len() || !src.is_char_boundary(a) || !src.is_char_boundary(b) {
        return Err(malformed_input_syntax(stx.clone(), "invalid range"));
    }
    let (lead_td, _) = fmt_m_run(ctx, |m| {
        fmt_leading_with_retained_newlines_and_comments(m, stx)
    })?;
    let leading = format_rust(100, 200, lead_td.doc().clone(), false, 0)
        .map_err(|e| error_of_formatting_error(stx.clone(), e))?
        .rendering;
    let mut raw_text = src[a..b].to_string();

    if let Some(tail_tk) = crate::fmt::basic::syntax_tail_token(stx) {
        let info = match tail_tk.view() {
            SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => Some(info),
            _ => None,
        };
        if let Some(info) = info {
            if let SourceInfoView::Original {
                pos,
                trailing,
                end_pos,
                ..
            } = info.view()
            {
                let lis: Vec<SyntaxLineInfo> = ctx.line_infos().iter().cloned().collect();
                let r = Range::mk(pos.clone(), end_pos.clone());
                if let Some(cs) =
                    parse_comments_sub(&lis, &r, CommentWhitespace::Trailing, trailing)
                {
                    if let Some(last_after) = cs
                        .iter()
                        .filter(|c| matches!(c.placement(), CommentPlacement::AfterToken))
                        .next_back()
                    {
                        let stop2 = range_stop(last_after.original_whitespace_range());
                        if b <= stop2 && stop2 <= src.len() && src.is_char_boundary(stop2) {
                            raw_text.push_str(src[b..stop2].trim_end());
                        }
                    }
                }
            }
        }
    }

    let (trail_td, _) = fmt_m_run(ctx, |m| {
        fmt_trailing_with_retained_newlines_and_comments(m, stx, true)
    })?;
    let trailing = format_rust(100, 200, trail_td.doc().clone(), false, 0)
        .map_err(|e| error_of_formatting_error(stx.clone(), e))?
        .rendering;

    let indent = if raw_text.contains('\n') {
        let pos = crate::data::data::position::to_position(ctx.text().clone(), &pos_raw(a));
        use lean_types::lean::data::position::PositionApi as _;
        " ".repeat(pos.column().to_u64().unwrap_or(0) as usize)
    } else {
        String::new()
    };
    Ok(format!("{leading}{indent}{raw_text}{trailing}"))
}

/// Core `Lean.Fmt.commandMain ctx stx fatal`.
pub fn command_main(ctx: &FmtContext, stx: &Syntax, fatal: bool) -> R<CommandRendering> {
    let try_fmt = || -> R<CommandRendering> {
        let stx_resolved = resolve_choice_nodes(ctx, stx);
        let collectors: Vec<_> = get_comment_collectors(ctx.env().clone())
            .iter()
            .cloned()
            .collect();
        let lis: Vec<_> = ctx.line_infos().iter().cloned().collect();
        let comments = collect_comments(ctx.env(), ctx.opts(), &collectors, &lis, &stx_resolved)?;
        let (doc_td, final_st) = fmt_m_run(ctx, |m| {
            let lead = fmt_leading_with_retained_newlines_and_comments(m, &stx_resolved)?;
            let body = fmt(m, stx_resolved.clone())?;
            let trail = fmt_trailing_with_retained_newlines_and_comments(m, &stx_resolved, true)?;
            Ok(p::append(p::append(lead, body), trail))
        })?;
        let fresh_id = final_st.fresh_tag_id().to_u64().unwrap_or(1);
        let stags = lean_tags_to_rust(final_st.to_backtrackable_state().tags());
        let (doc, stags) = try_inserting_comments(doc_td.doc().clone(), &comments, fresh_id, stags);
        let output = format_rust(100, 200, doc, false, 0)
            .map_err(|e| error_of_formatting_error(stx_resolved.clone(), e))?;
        let s2r = connect_tags(&stags, &output.tags);
        let protected: Vec<(usize, usize)> = s2r
            .iter()
            .filter(|(_, (_, k))| matches!(k, RangeKind::Text | RangeKind::Raw))
            .map(|(&r, _)| r)
            .collect();
        let mut nodes_r = HashMap::new();
        let mut ws_r = HashMap::new();
        for (r, (set, k)) in s2r {
            if matches!(k, RangeKind::Whitespace) {
                ws_r.insert(r, set);
            } else {
                nodes_r.insert(r, set);
            }
        }
        let (rendering, insertions) =
            insert_remaining_comments(&output.rendering, &nodes_r, &ws_r, &comments, &protected);
        let units = rendered_units(&stx_resolved, &nodes_r, &insertions);
        Ok(CommandRendering::mk(
            LString::new(&rendering),
            LArray::from_vec(units),
        ))
    };

    match try_fmt() {
        Ok(cr) => Ok(cr),
        Err(e) => {
            if fatal {
                Err(e)
            } else {
                let raw = command_raw(ctx, stx)?;
                Ok(CommandRendering::mk(LString::new(&raw), LArray::new()))
            }
        }
    }
}

/// Exported `Lean.Fmt.commandMain` (`ctx stx fatal`).
#[lean_obj::lean_export("Lean.Fmt.commandMain", boxed)]
pub fn command_main_export(
    ctx: FmtContext,
    stx: Syntax,
    fatal: bool,
) -> Except<FmtError, CommandRendering> {
    match command_main(&ctx, &stx, fatal) {
        Ok(v) => Except::ok(v),
        Err(e) => Except::error(e),
    }
}

/// `Lean.Fmt.checkUnitRanges reparsed units`.
pub fn check_unit_ranges(
    reparsed: &Syntax,
    units: &[RenderedUnit],
) -> Option<(RenderedUnit, UnitMismatch)> {
    let (tokens, nodes) = collect_ranges(reparsed);
    let first_from = |pos: usize| -> usize {
        bin_search_leftmost(&tokens, &pos, |r| r.0, |a, b| a < b)
            .map(|(i, _)| i)
            .unwrap_or(tokens.len())
    };
    for u in units {
        let us = pos_usize(u.start());
        let ue = pos_usize(u.stop());
        let first = first_from(us);
        let after_last = first_from(ue);
        if first > 0 && tokens[first - 1].1 > us {
            return Some((u.clone(), UnitMismatch::TokenCrossesStart));
        }
        if after_last > 0 && tokens[after_last - 1].1 > ue {
            return Some((u.clone(), UnitMismatch::TokenCrossesStop));
        }
        if first < after_last && !nodes.contains_key(&(tokens[first].0, tokens[after_last - 1].1)) {
            return Some((u.clone(), UnitMismatch::NoNodeOrToken));
        }
    }
    None
}

/// `Lean.Fmt.RenderingCheckFailure.toError cmd failure`.
pub fn rendering_check_failure_to_error(cmd: Syntax, f: &RenderingCheckFailure) -> FmtError {
    use lean_types::lean::fmt::fmt_m::main::RenderingCheckFailureView;
    match f.view() {
        RenderingCheckFailureView::ParseError => FmtError::fmt_(InnerFmtError::reparse_failure(
            cmd,
            LString::new(
                "The parser cannot parse the rendering of this command again. This issue \
                 is commonly caused by the formatter stripping semicolons that were used to prevent \
                 accidentally parsing too far.",
            ),
        )),
        RenderingCheckFailureView::StopMismatch => {
            FmtError::fmt_(InnerFmtError::reparse_stop_mismatch(
                cmd,
                LString::new(
                    "The parser reads the rendering of this command as a command that ends before or after the \
                     rendering. This issue is commonly caused by line breaks or indentation that end the \
                     command early.",
                ),
            ))
        }
        RenderingCheckFailureView::UnitMismatch { unit, .. } => {
            FmtError::fmt_(InnerFmtError::reparse_structure_mismatch(
                unit.input().clone(),
                LString::new(
                    "The parser does not read the rendering of this syntax as one syntax node or token at the \
                     position of the rendering. This issue is commonly caused by line breaks or indentation \
                     that change where a block ends, or by missing parentheses or separators.",
                ),
            ))
        }
    }
}

/// `Lean.Fmt.validateSyntax text stx`.
pub fn validate_syntax(text: &FileMap, stx: &Syntax) -> R<()> {
    let src = text.source().as_str();
    let mut cur = 0usize;

    fn go_part(
        src: &str,
        cur: &mut usize,
        stx: &Syntax,
        part_name: &str,
        part: &str,
        start: usize,
        stop: usize,
    ) -> R<()> {
        if start != *cur {
            return Err(malformed_input_syntax(
                stx.clone(),
                &format!(
                    "the {part_name} of a token starts at byte {start}, but the text before it ends at byte {}",
                    *cur
                ),
            ));
        }
        if start > stop
            || stop > src.len()
            || !src.is_char_boundary(start)
            || !src.is_char_boundary(stop)
        {
            return Err(malformed_input_syntax(
                stx.clone(),
                &format!(
                    "the {part_name} of a token has the range from byte {start} to byte {stop}, which is not a valid range of the file"
                ),
            ));
        }
        if &src[start..stop] != part {
            return Err(malformed_input_syntax(
                stx.clone(),
                &format!(
                    "the {part_name} of a token does not match the file from byte {start} to byte {stop}"
                ),
            ));
        }
        *cur = stop;
        Ok(())
    }

    fn go_ws(
        src: &str,
        cur: &mut usize,
        stx: &Syntax,
        part_name: &str,
        ws: &SubstringRaw,
    ) -> R<()> {
        let Some((s, a, b)) = comments::substring_bounds(ws) else {
            return Err(malformed_input_syntax(
                stx.clone(),
                &format!("the {part_name} of a token is not a valid substring"),
            ));
        };
        go_part(src, cur, stx, part_name, &s[a..b], a, b)
    }

    fn go_tok(src: &str, cur: &mut usize, stx: &Syntax, info: &SourceInfo, val: &str) -> R<()> {
        match info.view() {
            SourceInfoView::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => {
                go_ws(src, cur, stx, "leading whitespace", leading)?;
                go_part(
                    src,
                    cur,
                    stx,
                    "text",
                    val,
                    pos_usize(pos),
                    pos_usize(end_pos),
                )?;
                go_ws(src, cur, stx, "trailing whitespace", trailing)
            }
            SourceInfoView::Synthetic { .. } => Err(malformed_input_syntax(
                stx.clone(),
                "the syntax contains synthetic source info",
            )),
            SourceInfoView::None => Err(malformed_input_syntax(
                stx.clone(),
                "a token has no source info",
            )),
        }
    }

    fn go(src: &str, cur: &mut usize, parent: &Syntax, stx: &Syntax) -> R<()> {
        match stx.view() {
            SyntaxView::Missing => Err(malformed_input_syntax(
                parent.clone(),
                "the syntax contains `Syntax.missing`",
            )),
            SyntaxView::Atom { info, val } => go_tok(src, cur, stx, info, val.as_str()),
            SyntaxView::Ident { info, raw_val, .. } => {
                let Some((s, a, b)) = comments::substring_bounds(raw_val) else {
                    return Err(malformed_input_syntax(
                        stx.clone(),
                        "the raw text of an identifier is not a valid substring",
                    ));
                };
                if let SourceInfoView::Original { pos, end_pos, .. } = info.view() {
                    if a != pos_usize(pos) || b != pos_usize(end_pos) {
                        return Err(malformed_input_syntax(
                            stx.clone(),
                            "the raw text of an identifier does not have the range of the identifier",
                        ));
                    }
                }
                go_tok(src, cur, stx, info, &s[a..b])
            }
            SyntaxView::Node { info, kind, args } => {
                if matches!(info.view(), SourceInfoView::Synthetic { .. }) {
                    return Err(malformed_input_syntax(
                        stx.clone(),
                        "the syntax contains synthetic source info",
                    ));
                }
                if kind == N_CHOICE.get() {
                    let v: Vec<&Syntax> = args.iter().collect();
                    if let Some((first, rest)) = v.split_first() {
                        let start = *cur;
                        go(src, cur, stx, first)?;
                        let stop = *cur;
                        for alt in rest {
                            *cur = start;
                            go(src, cur, stx, alt)?;
                            if *cur != stop {
                                return Err(malformed_input_syntax(
                                    stx.clone(),
                                    &format!(
                                        "the alternatives of a choice node end at different positions (byte {stop} and byte {})",
                                        *cur
                                    ),
                                ));
                            }
                        }
                    }
                } else {
                    for a in args.iter() {
                        go(src, cur, stx, a)?;
                    }
                }
                Ok(())
            }
        }
    }

    go(src, &mut cur, stx, stx)?;
    if cur != src.len() {
        return Err(malformed_input_syntax(
            stx.clone(),
            &format!(
                "the syntax ends at byte {cur}, but the file ends at byte {}",
                src.len()
            ),
        ));
    }
    Ok(())
}

#[allow(dead_code)]
fn _keep() {
    let _ = (
        collect_syntax_line_infos,
        mk_module_syntax,
        LOption::<Obj>::none,
        Syntax::missing,
    );
}
