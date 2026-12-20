//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/FmtM/LineInfo.lean`
//! (Copyright Lean FRO, Apache 2.0): per-line length, indentation, and token ranges for `Syntax`.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{
    PosRaw, PosRawApi as _, SourceInfo, SourceInfoView, SubstringRaw, SubstringRawApi as _, Syntax,
    SyntaxView,
};
use lean_types::lean::fmt::fmt_m::line_info::{SyntaxLineInfo, SyntaxLineInfoApi as _};
use lean_types::lean::syntax::{Range, RangeApi as _};

fn pos_raw(b: usize) -> PosRaw {
    PosRaw::mk(Nat::from_u64(b as u64))
}

fn pos_usize(p: &PosRaw) -> usize {
    p.byte_idx().to_u64().unwrap_or(0) as usize
}

fn substring_to_string(sub: &SubstringRaw) -> String {
    let s = sub.str().as_str();
    let start = pos_usize(sub.start_pos()).min(s.len());
    let stop = pos_usize(sub.stop_pos()).min(s.len());
    if start <= stop && s.is_char_boundary(start) && s.is_char_boundary(stop) {
        s[start..stop].to_string()
    } else {
        String::new()
    }
}

fn source_info_leading(info: &SourceInfo) -> Option<String> {
    match info.view() {
        SourceInfoView::Original { leading, .. } => Some(substring_to_string(leading)),
        _ => None,
    }
}

fn source_info_trailing(info: &SourceInfo) -> Option<String> {
    match info.view() {
        SourceInfoView::Original { trailing, .. } => Some(substring_to_string(trailing)),
        _ => None,
    }
}

fn source_info_start_pos(info: &SourceInfo) -> Option<usize> {
    match info.view() {
        SourceInfoView::Original { leading, .. } => Some(pos_usize(leading.start_pos())),
        SourceInfoView::Synthetic { pos, .. } => Some(pos_usize(pos)),
        SourceInfoView::None => None,
    }
}

fn head_info(stx: &Syntax) -> Option<SourceInfo> {
    match stx.view() {
        SyntaxView::Missing => None,
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => Some(info.clone()),
        SyntaxView::Node { args, .. } => {
            for a in args.iter() {
                if let Some(i) = head_info(a) {
                    return Some(i);
                }
            }
            None
        }
    }
}

pub fn syntax_start_pos(stx: &Syntax) -> Option<usize> {
    head_info(stx).and_then(|i| source_info_start_pos(&i))
}

struct LinePiece<'a> {
    length: usize,
    indentation: usize,
    text: &'a str,
}

fn collect_line_pieces(s: &str) -> Vec<LinePiece<'_>> {
    let mut out = Vec::new();
    let mut line_start = 0usize;
    let mut line_len = 0usize;
    let mut line_indent = 0usize;
    let mut found_non_space = false;
    for (idx, c) in s.char_indices() {
        if c == ' ' && !found_non_space {
            line_len += 1;
            line_indent += 1;
        } else if c == '\n' {
            out.push(LinePiece {
                length: line_len,
                indentation: line_indent,
                text: &s[line_start..idx],
            });
            line_len = 0;
            line_indent = 0;
            line_start = idx + 1;
            found_non_space = false;
        } else {
            line_len += 1;
            found_non_space = true;
        }
    }
    out.push(LinePiece {
        length: line_len,
        indentation: line_indent,
        text: &s[line_start..],
    });
    out
}

struct PendingLine {
    length: usize,
    indentation: usize,
    line: String,
    token_ranges: Vec<Range>,
    start_pos: usize,
    end_pos: usize,
}

impl PendingLine {
    fn into_lean(self) -> SyntaxLineInfo {
        SyntaxLineInfo::mk(
            Nat::from_u64(self.length as u64),
            Nat::from_u64(self.indentation as u64),
            LString::new(&self.line),
            LArray::from_vec(self.token_ranges),
            pos_raw(self.start_pos),
            pos_raw(self.end_pos),
        )
    }
}

struct CollectorState {
    finished: Vec<SyntaxLineInfo>,
    pending: PendingLine,
}

impl CollectorState {
    fn advance_by(&mut self, s: &str, is_token: bool) {
        let pieces = collect_line_pieces(s);
        let tok_start = self.pending.end_pos;
        let tok_end = tok_start + s.len();
        let tok_range = if is_token {
            Some(Range::mk(pos_raw(tok_start), pos_raw(tok_end)))
        } else {
            None
        };
        let first = &pieces[0];
        let mut end_pos = self.pending.end_pos + first.text.len();
        let new_indent = if self.pending.indentation < self.pending.length || is_token {
            self.pending.indentation
        } else {
            self.pending.indentation + first.indentation
        };
        self.pending.length += first.length;
        self.pending.indentation = new_indent;
        self.pending.line.push_str(first.text);
        if let Some(ref r) = tok_range {
            self.pending.token_ranges.push(r.clone());
        }
        self.pending.end_pos = end_pos;

        if pieces.len() > 1 {
            let mut next_start = end_pos + 1; // + '\n'
            for piece in &pieces[1..] {
                let prev = std::mem::replace(
                    &mut self.pending,
                    PendingLine {
                        length: piece.length,
                        indentation: if !is_token { piece.indentation } else { 0 },
                        line: piece.text.to_string(),
                        token_ranges: tok_range.iter().cloned().collect(),
                        start_pos: next_start,
                        end_pos: next_start + piece.text.len(),
                    },
                );
                self.finished.push(prev.into_lean());
                end_pos = next_start + piece.text.len();
                next_start = end_pos + 1;
            }
        }
    }

    fn go(&mut self, stx: &Syntax) {
        match stx.view() {
            SyntaxView::Missing => {}
            SyntaxView::Atom { info, val } => {
                if let Some(leading) = source_info_leading(info) {
                    self.advance_by(&leading, false);
                }
                self.advance_by(val.as_str(), true);
                if let Some(trailing) = source_info_trailing(info) {
                    self.advance_by(&trailing, false);
                }
            }
            SyntaxView::Ident { info, raw_val, .. } => {
                if let Some(leading) = source_info_leading(info) {
                    self.advance_by(&leading, false);
                }
                let raw = substring_to_string(raw_val);
                self.advance_by(&raw, true);
                if let Some(trailing) = source_info_trailing(info) {
                    self.advance_by(&trailing, false);
                }
            }
            SyntaxView::Node { kind, args, .. } => {
                if kind == &crate::core::rt::names::name(&["choice"]) {
                    if let Some(first) = args.iter().next() {
                        self.go(first);
                    }
                    return;
                }
                for a in args.iter() {
                    self.go(a);
                }
            }
        }
    }
}

/// `Lean.Fmt.collectSyntaxLineInfos stx`.
pub fn collect_syntax_line_infos(stx: &Syntax) -> LArray<SyntaxLineInfo> {
    let start_pos = syntax_start_pos(stx).unwrap_or(0);
    let mut state = CollectorState {
        finished: Vec::new(),
        pending: PendingLine {
            length: 0,
            indentation: 0,
            line: String::new(),
            token_ranges: Vec::new(),
            start_pos,
            end_pos: start_pos,
        },
    };
    state.go(stx);
    let mut out = state.finished;
    out.push(state.pending.into_lean());
    LArray::from_vec(out)
}

#[lean_obj::lean_export("Lean.Fmt.collectSyntaxLineInfos")]
pub fn collect_syntax_line_infos_export(stx: Syntax) -> LArray<SyntaxLineInfo> {
    collect_syntax_line_infos(&stx)
}
/// `Lean.Fmt.instToStringSyntaxLineInfo._lam_0`: `"<field 2> [<field 4> - <field 5>; #<field 0>;
/// i<field 1>]"`, the numbers in decimal.
#[lean_obj::lean_export("Lean.Fmt.instToStringSyntaxLineInfo._lam_0")]
pub fn inst_to_string_syntax_line_info_lam_0(info: lean_obj::Obj) -> LString {
    let c = info.ctor().expect("a SyntaxLineInfo");
    let nat = |i: usize| {
        slean_init::core_data::init::data::repr::nat_repr_fast(<Nat as lean_obj::Value>::cast_ref(
            c.field(i),
        ))
    };
    let s = <LString as lean_obj::Value>::cast_ref(c.field(2));
    LString::new(&format!(
        "{} [{} - {}; #{}; i{}]",
        s.as_str(),
        nat(4).as_str(),
        nat(5).as_str(),
        nat(0).as_str(),
        nat(1).as_str()
    ))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        pap fn p_l_lean_fmt_insttostringsyntaxlineinfo_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instToStringSyntaxLineInfo___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedSyntaxLineInfo", module = "Lean.Fmt.FmtM.LineInfo")] pub c_l_lean_fmt_instinhabitedsyntaxlineinfo "Lean.Fmt.instInhabitedSyntaxLineInfo" = {
        let x_1 = c_l_lean_fmt_instinhabitedsyntaxlineinfo_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedSyntaxLineInfo.default", module = "Lean.Fmt.FmtM.LineInfo")] pub c_l_lean_fmt_instinhabitedsyntaxlineinfo_default "Lean.Fmt.instInhabitedSyntaxLineInfo.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedsyntaxlineinfo_default_closed_2();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedsyntaxlineinfo_default_closed_0 "Lean.Fmt.instInhabitedSyntaxLineInfo.default._closed_0" = {
        let x_1 = s("");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedsyntaxlineinfo_default_closed_1 "Lean.Fmt.instInhabitedSyntaxLineInfo.default._closed_1" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedsyntaxlineinfo_default_closed_2 "Lean.Fmt.instInhabitedSyntaxLineInfo.default._closed_2" = {
        let x_1 = c_l_lean_fmt_instinhabitedsyntaxlineinfo_default_closed_1();
        let x_2 = c_l_lean_fmt_instinhabitedsyntaxlineinfo_default_closed_0();
        let x_3 = boxed(0);
        let x_4 = ctor(0, [x_3.clone(), x_3.clone(), x_2.clone(), x_1.clone(), x_3.clone(), x_3.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instToStringSyntaxLineInfo", module = "Lean.Fmt.FmtM.LineInfo")] pub c_l_lean_fmt_insttostringsyntaxlineinfo "Lean.Fmt.instToStringSyntaxLineInfo" = {
        let x_1 = c_l_lean_fmt_insttostringsyntaxlineinfo_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_insttostringsyntaxlineinfo_closed_0 "Lean.Fmt.instToStringSyntaxLineInfo._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_insttostringsyntaxlineinfo_lam_0_0());
        x_1
    } }
}
