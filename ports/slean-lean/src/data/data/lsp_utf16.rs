//! Lean/Data/Lsp/Utf16.lean: UTF-16 positions (LSP's) of Lean strings and file maps, and the
//! declaration ranges built from them (one per declaration, `declRangeExt`).
//!
//! Positions are raw byte offsets walked as `String.Pos.Raw.get`/`next` do: the character
//! starting there, else the default `'A'` (one byte, one UTF-16 unit), past the end too.

use super::position::{byte_idx, char_widths, text_index, to_position};
use lean_obj::{LString, Nat, Value};
use lean_types::init::prelude::PosRaw;
use lean_types::lean::data::declaration_range::{DeclarationRange, DeclarationRangeApi};
use lean_types::lean::data::lsp::basic_aux::{
    Position as LspPosition, PositionApi as LspPositionApi, Range as LspRange,
    RangeApi as LspRangeApi,
};
use lean_types::lean::data::position::{FileMap, FileMapApi, Position, PositionApi};
use lean_types::lean::syntax::{Range as SyntaxRange, RangeApi as SyntaxRangeApi};

fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}
fn pos(n: Nat) -> PosRaw {
    PosRaw::from_obj(n.into_obj())
}
fn csize16(c: char) -> u64 {
    if (c as u32) <= 0xFFFF { 1 } else { 2 }
}

/// `n` characters on from byte `off` of `s` (`String.Pos.Raw.next`, `n` times): the byte index
/// there, and the UTF-16 units of the characters passed. Past the end, a step is one byte and one
/// unit: the steps left there are added at once, so that the result is exact whatever the numbers
/// (spec 002 FR35).
fn advance(s: &str, off: &Nat, n: &Nat) -> (Nat, Nat) {
    let b = s.as_bytes();
    let (mut at, mut units, mut steps) = (text_index(off), 0u64, 0u64);
    // `s` has fewer characters than a count past `u64`.
    let most = n.to_u64().unwrap_or(u64::MAX);
    while steps < most && at < b.len() {
        let (bytes, u) = char_widths(b, at);
        at += bytes;
        units += u;
        steps += 1;
    }
    let left = n.sub(&nat(steps));
    let at = if steps == 0 {
        off.clone()
    } else {
        nat(at as u64)
    };
    (at.add(&left), nat(units).add(&left))
}
/// The characters from byte `off` of `s` that cover `units` UTF-16 units: as many as it takes, one
/// for each unit left past the end.
fn covering(s: &str, off: &Nat, units: &Nat) -> Nat {
    let b = s.as_bytes();
    let (mut at, mut seen, mut steps) = (text_index(off), 0u64, 0u64);
    let most = units.to_u64().unwrap_or(u64::MAX);
    while seen < most && at < b.len() {
        let (bytes, u) = char_widths(b, at);
        at += bytes;
        seen += u;
        steps += 1;
    }
    // Truncated: the last character may have taken two units where one was left.
    nat(steps).add(&units.sub(&nat(seen)))
}

/// `Char.utf16Size c`.
#[lean_obj::lean_export("Lean.Char.utf16Size", boxed)]
pub fn utf16_size(c: char) -> u32 {
    if (c as u32) <= 0xFFFF { 1 } else { 2 }
}
/// `String.utf16Length s`.
#[lean_obj::lean_export("Lean.String.utf16Length")]
pub fn utf16_length(s: LString) -> Nat {
    nat(s.as_str().chars().map(csize16).sum())
}
/// `String.codepointPosToUtf16PosFrom s n off`: the UTF-16 length of the `n` code points from
/// byte `off`.
#[lean_obj::lean_export("Lean.String.codepointPosToUtf16PosFrom", boxed)]
pub fn codepoint_pos_to_utf16_pos_from(s: &LString, n: Nat, off: PosRaw) -> Nat {
    advance(s.as_str(), byte_idx(&off), &n).1
}
/// `String.codepointPosToUtf16Pos s pos`.
#[lean_obj::lean_export("Lean.String.codepointPosToUtf16Pos", boxed)]
pub fn codepoint_pos_to_utf16_pos(s: &LString, p: Nat) -> Nat {
    advance(s.as_str(), &nat(0), &p).1
}
/// `String.utf16PosToCodepointPosFrom s utf16pos off`: the code points from byte `off` covering
/// `utf16pos` UTF-16 units.
#[lean_obj::lean_export("Lean.String.utf16PosToCodepointPosFrom", boxed)]
pub fn utf16_pos_to_codepoint_pos_from(s: &LString, utf16: Nat, off: PosRaw) -> Nat {
    covering(s.as_str(), byte_idx(&off), &utf16)
}
/// `String.utf16PosToCodepointPos s pos`.
#[lean_obj::lean_export("Lean.String.utf16PosToCodepointPos", boxed)]
pub fn utf16_pos_to_codepoint_pos(s: &LString, p: Nat) -> Nat {
    covering(s.as_str(), &nat(0), &p)
}
/// `String.codepointPosToUtf8PosFrom s utf8pos n`: `n` code points past byte `utf8pos`.
#[lean_obj::lean_export("Lean.String.codepointPosToUtf8PosFrom", boxed)]
pub fn codepoint_pos_to_utf8_pos_from(s: &LString, off: PosRaw, n: Nat) -> PosRaw {
    pos(advance(s.as_str(), byte_idx(&off), &n).0)
}

/// `Lean.FileMap.lineStartPos text line` (private): line `line`'s (0-based) start, else the last
/// position.
#[lean_obj::lean_export("_private.Lean.Data.Lsp.Utf16.0.Lean.FileMap.lineStartPos", boxed)]
pub fn line_start_pos_entry(text: &FileMap, line: &Nat) -> PosRaw {
    crate::env::raw_fields::read_the_file();
    line_start_pos(text, line)
}
pub fn line_start_pos(text: &FileMap, line: &Nat) -> PosRaw {
    let ps = text.positions();
    line.to_u64()
        .and_then(|i| ps.get(i as usize))
        .or_else(|| ps.get(ps.len().checked_sub(1)?))
        .cloned()
        .unwrap_or_else(|| pos(nat(0)))
}
fn lsp_to_utf8(text: &FileMap, p: &LspPosition) -> PosRaw {
    let s = text.source().as_str();
    let start = line_start_pos(text, p.line());
    let chr = covering(s, byte_idx(&start), p.character());
    pos(advance(s, byte_idx(&start), &chr).0)
}
/// `FileMap.lspPosToUtf8Pos text pos`.
#[lean_obj::lean_export("Lean.FileMap.lspPosToUtf8Pos", boxed)]
pub fn lsp_pos_to_utf8_pos_entry(text: &FileMap, p: LspPosition) -> PosRaw {
    crate::env::raw_fields::read_the_file();
    lsp_pos_to_utf8_pos(text, p)
}
pub fn lsp_pos_to_utf8_pos(text: &FileMap, p: LspPosition) -> PosRaw {
    lsp_to_utf8(text, &p)
}
fn lean_to_lsp(text: &FileMap, p: &Position) -> LspPosition {
    let line = p.line().sub(&nat(1));
    let start = line_start_pos(text, &line);
    let chr = advance(text.source().as_str(), byte_idx(&start), p.column()).1;
    LspPosition::mk(line, chr)
}
/// `FileMap.leanPosToLspPos text ⟨line, col⟩`: 0-based line, UTF-16 column.
#[lean_obj::lean_export("Lean.FileMap.leanPosToLspPos")]
pub fn lean_pos_to_lsp_pos_entry(text: FileMap, p: Position) -> LspPosition {
    crate::env::raw_fields::read_the_file();
    lean_pos_to_lsp_pos(text, p)
}
pub fn lean_pos_to_lsp_pos(text: FileMap, p: Position) -> LspPosition {
    lean_to_lsp(&text, &p)
}
fn utf8_to_lsp(text: &FileMap, p: &PosRaw) -> LspPosition {
    lean_to_lsp(text, &to_position(text.clone(), p))
}
/// `FileMap.utf8PosToLspPos text pos`.
#[lean_obj::lean_export("Lean.FileMap.utf8PosToLspPos", boxed)]
pub fn utf8_pos_to_lsp_pos_entry(text: FileMap, p: &PosRaw) -> LspPosition {
    crate::env::raw_fields::read_the_file();
    utf8_pos_to_lsp_pos(text, p)
}
pub fn utf8_pos_to_lsp_pos(text: FileMap, p: &PosRaw) -> LspPosition {
    utf8_to_lsp(&text, p)
}
/// `FileMap.utf8RangeToLspRange text range`.
#[lean_obj::lean_export("Lean.FileMap.utf8RangeToLspRange")]
pub fn utf8_range_to_lsp_range_entry(text: FileMap, r: SyntaxRange) -> LspRange {
    crate::env::raw_fields::read_the_file();
    utf8_range_to_lsp_range(text, r)
}
pub fn utf8_range_to_lsp_range(text: FileMap, r: SyntaxRange) -> LspRange {
    LspRange::mk(utf8_to_lsp(&text, r.start()), utf8_to_lsp(&text, r.stop()))
}
/// `FileMap.lspRangeToUtf8Range text range`.
#[lean_obj::lean_export("Lean.FileMap.lspRangeToUtf8Range", boxed)]
pub fn lsp_range_to_utf8_range_entry(text: &FileMap, r: LspRange) -> SyntaxRange {
    crate::env::raw_fields::read_the_file();
    lsp_range_to_utf8_range(text, r)
}
pub fn lsp_range_to_utf8_range(text: &FileMap, r: LspRange) -> SyntaxRange {
    SyntaxRange::mk(lsp_to_utf8(text, r.start()), lsp_to_utf8(text, r.end()))
}
/// `DeclarationRange.ofFilePositions text pos endPos`: with the positions' UTF-16 columns.
#[lean_obj::lean_export("Lean.DeclarationRange.ofFilePositions")]
pub fn of_file_positions_entry(text: FileMap, p: Position, end_pos: Position) -> DeclarationRange {
    crate::env::raw_fields::read_the_file();
    of_file_positions(text, p, end_pos)
}
pub fn of_file_positions(text: FileMap, p: Position, end_pos: Position) -> DeclarationRange {
    let c = lean_to_lsp(&text, &p).character().clone();
    let ec = lean_to_lsp(&text, &end_pos).character().clone();
    DeclarationRange::mk(p, c, end_pos, ec)
}
/// `DeclarationRange.ofStringPositions text pos endPos`.
#[lean_obj::lean_export("Lean.DeclarationRange.ofStringPositions", boxed)]
pub fn of_string_positions_entry(text: FileMap, p: &PosRaw, end_pos: &PosRaw) -> DeclarationRange {
    crate::env::raw_fields::read_the_file();
    of_string_positions(text, p, end_pos)
}
pub fn of_string_positions(text: FileMap, p: &PosRaw, end_pos: &PosRaw) -> DeclarationRange {
    let a = to_position(text.clone(), p);
    let b = to_position(text.clone(), end_pos);
    of_file_positions(text, a, b)
}
/// `DeclarationRange.toLspRange r`: 0-based lines, the stored UTF-16 columns.
#[lean_obj::lean_export("Lean.DeclarationRange.toLspRange")]
pub fn to_lsp_range(r: DeclarationRange) -> LspRange {
    let one = nat(1);
    LspRange::mk(
        LspPosition::mk(r.pos().line().sub(&one), r.char_utf16().clone()),
        LspPosition::mk(r.end_pos().line().sub(&one), r.end_char_utf16().clone()),
    )
}
/// `FileMap.lspRangeOfStx? text stx canonicalOnly`: the syntax's range in LSP coordinates.
#[lean_obj::lean_export("Lean.FileMap.lspRangeOfStx?", boxed)]
pub fn lsp_range_of_stx_q_entry(
    text: FileMap,
    stx: &lean_types::init::prelude::Syntax,
    canonical_only: bool,
) -> lean_types::Option<LspRange> {
    crate::env::raw_fields::read_the_file();
    lsp_range_of_stx_q(text, stx, canonical_only)
}
pub fn lsp_range_of_stx_q(
    text: FileMap,
    stx: &lean_types::init::prelude::Syntax,
    canonical_only: bool,
) -> lean_types::Option<LspRange> {
    use lean_types::prelude::*;
    match crate::data::vocab::syntax::get_range_q(stx, canonical_only).get() {
        Some(r) => lean_types::Option::some(utf8_range_to_lsp_range(text, r.clone())),
        None => lean_types::Option::none(),
    }
}

/// `Lean.String.csize16 c` (private): `c`'s UTF-16 length.
#[lean_obj::lean_export("_private.Lean.Data.Lsp.Utf16.0.Lean.String.csize16", boxed)]
pub fn csize16_nat(c: char) -> Nat {
    nat(csize16(c))
}

/// `Lean.String.codepointPosToUtf16PosFromAux s cp utf8pos utf16pos` (private): `utf16pos` plus the
/// UTF-16 length of the `cp` code points from byte `utf8pos`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Lsp.Utf16.0.Lean.String.codepointPosToUtf16PosFromAux",
    boxed
)]
pub fn codepoint_pos_to_utf16_pos_from_aux(
    s: &LString,
    cp: Nat,
    utf8pos: PosRaw,
    utf16pos: Nat,
) -> Nat {
    utf16pos.add(&advance(s.as_str(), byte_idx(&utf8pos), &cp).1)
}

/// `Lean.String.utf16PosToCodepointPosFromAux s utf16pos utf8pos cp` (private): `cp` plus the code
/// points from byte `utf8pos` covering `utf16pos` UTF-16 units.
#[lean_obj::lean_export(
    "_private.Lean.Data.Lsp.Utf16.0.Lean.String.utf16PosToCodepointPosFromAux",
    boxed
)]
pub fn utf16_pos_to_codepoint_pos_from_aux(
    s: &LString,
    utf16pos: Nat,
    utf8pos: PosRaw,
    cp: Nat,
) -> Nat {
    cp.add(&covering(s.as_str(), byte_idx(&utf8pos), &utf16pos))
}
