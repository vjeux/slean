//! Lean/Data/Lsp/Utf16.lean: UTF-16 positions (LSP's) of Lean strings and file maps, and the
//! declaration ranges built from them (one per declaration, `declRangeExt`).
//!
//! Positions are raw byte offsets walked as `String.Pos.Raw.get`/`next` do: the character
//! starting there, else the default `'A'` (one byte, one UTF-16 unit), past the end too.

use super::position::to_position;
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
fn to_usize(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}
fn raw(p: &PosRaw) -> usize {
    to_usize(Nat::cast_ref(p.as_obj()))
}
fn pos(n: usize) -> PosRaw {
    PosRaw::from_obj(nat(n as u64).into_obj())
}

/// `String.Pos.Raw.get s p`: the character starting at byte `p`, else `'A'`.
fn get(s: &str, p: usize) -> char {
    if p < s.len() && s.is_char_boundary(p) {
        s[p..].chars().next().unwrap()
    } else {
        'A'
    }
}
/// `String.Pos.Raw.next s p`.
fn next(s: &str, p: usize) -> usize {
    p + get(s, p).len_utf8()
}
fn csize16(c: char) -> u64 {
    if (c as u32) <= 0xFFFF { 1 } else { 2 }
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
fn cp_to_utf16_from(s: &str, n: usize, off: usize) -> u64 {
    if off <= s.len() && s.is_char_boundary(off) {
        // From a boundary, each step is one whole character: count the units at its first byte
        // (four-byte characters take two), without decoding; past the end, one unit per step.
        let b = s.as_bytes();
        let (mut p, mut u, mut k) = (off, 0u64, 0usize);
        while k < n && p < b.len() {
            let c = b[p];
            if (c & 0xC0) != 0x80 {
                k += 1;
                u += if c >= 0xF0 { 2 } else { 1 };
            }
            p += 1;
        }
        return u.saturating_add((n - k) as u64);
    }
    let (mut p, mut u) = (off, 0u64);
    for _ in 0..n {
        u += csize16(get(s, p));
        p = next(s, p);
    }
    u
}
/// `String.codepointPosToUtf16PosFrom s n off`: the UTF-16 length of the `n` code points from
/// byte `off`.
#[lean_obj::lean_export("Lean.String.codepointPosToUtf16PosFrom", boxed)]
pub fn codepoint_pos_to_utf16_pos_from(s: &LString, n: Nat, off: PosRaw) -> Nat {
    nat(cp_to_utf16_from(s.as_str(), to_usize(&n), raw(&off)))
}
/// `String.codepointPosToUtf16Pos s pos`.
#[lean_obj::lean_export("Lean.String.codepointPosToUtf16Pos", boxed)]
pub fn codepoint_pos_to_utf16_pos(s: &LString, p: Nat) -> Nat {
    nat(cp_to_utf16_from(s.as_str(), to_usize(&p), 0))
}
fn utf16_to_cp_from(s: &str, utf16: u64, off: usize) -> u64 {
    let (mut u, mut p, mut cp) = (utf16, off, 0u64);
    while u != 0 {
        u = u.saturating_sub(csize16(get(s, p)));
        p = next(s, p);
        cp += 1;
    }
    cp
}
/// `String.utf16PosToCodepointPosFrom s utf16pos off`: the code points from byte `off` covering
/// `utf16pos` UTF-16 units.
#[lean_obj::lean_export("Lean.String.utf16PosToCodepointPosFrom", boxed)]
pub fn utf16_pos_to_codepoint_pos_from(s: &LString, utf16: Nat, off: PosRaw) -> Nat {
    nat(utf16_to_cp_from(
        s.as_str(),
        utf16.to_u64().unwrap_or(u64::MAX),
        raw(&off),
    ))
}
/// `String.utf16PosToCodepointPos s pos`.
#[lean_obj::lean_export("Lean.String.utf16PosToCodepointPos", boxed)]
pub fn utf16_pos_to_codepoint_pos(s: &LString, p: Nat) -> Nat {
    nat(utf16_to_cp_from(
        s.as_str(),
        p.to_u64().unwrap_or(u64::MAX),
        0,
    ))
}
fn cp_to_utf8_from(s: &str, off: usize, n: usize) -> usize {
    (0..n).fold(off, |p, _| next(s, p))
}
/// `String.codepointPosToUtf8PosFrom s utf8pos n`: `n` code points past byte `utf8pos`.
#[lean_obj::lean_export("Lean.String.codepointPosToUtf8PosFrom", boxed)]
pub fn codepoint_pos_to_utf8_pos_from(s: &LString, off: PosRaw, n: Nat) -> PosRaw {
    pos(cp_to_utf8_from(s.as_str(), raw(&off), to_usize(&n)))
}

/// `lineStartPos text line`: line `line`'s (0-based) start, else the last position.
fn line_start_pos(text: &FileMap, line: usize) -> usize {
    let ps = text.positions();
    match ps.get(line) {
        Some(p) => raw(p),
        None if ps.is_empty() => 0,
        None => raw(ps.get(ps.len() - 1).unwrap()),
    }
}
fn lsp_to_utf8(text: &FileMap, p: &LspPosition) -> usize {
    let s = text.source().as_str();
    let start = line_start_pos(text, to_usize(p.line()));
    let chr = utf16_to_cp_from(s, p.character().to_u64().unwrap_or(u64::MAX), start);
    cp_to_utf8_from(s, start, chr as usize)
}
/// `FileMap.lspPosToUtf8Pos text pos`.
#[lean_obj::lean_export("Lean.FileMap.lspPosToUtf8Pos", boxed)]
pub fn lsp_pos_to_utf8_pos(text: &FileMap, p: LspPosition) -> PosRaw {
    pos(lsp_to_utf8(text, &p))
}
fn lean_to_lsp(text: &FileMap, p: &Position) -> LspPosition {
    let line = p.line().sub(&nat(1));
    let start = line_start_pos(text, to_usize(&line));
    let chr = cp_to_utf16_from(text.source().as_str(), to_usize(p.column()), start);
    LspPosition::mk(line, nat(chr))
}
/// `FileMap.leanPosToLspPos text ⟨line, col⟩`: 0-based line, UTF-16 column.
#[lean_obj::lean_export("Lean.FileMap.leanPosToLspPos")]
pub fn lean_pos_to_lsp_pos(text: FileMap, p: Position) -> LspPosition {
    lean_to_lsp(&text, &p)
}
fn utf8_to_lsp(text: &FileMap, p: &PosRaw) -> LspPosition {
    lean_to_lsp(text, &to_position(text.clone(), p))
}
/// `FileMap.utf8PosToLspPos text pos`.
#[lean_obj::lean_export("Lean.FileMap.utf8PosToLspPos", boxed)]
pub fn utf8_pos_to_lsp_pos(text: FileMap, p: &PosRaw) -> LspPosition {
    utf8_to_lsp(&text, p)
}
/// `FileMap.utf8RangeToLspRange text range`.
#[lean_obj::lean_export("Lean.FileMap.utf8RangeToLspRange")]
pub fn utf8_range_to_lsp_range(text: FileMap, r: SyntaxRange) -> LspRange {
    LspRange::mk(utf8_to_lsp(&text, r.start()), utf8_to_lsp(&text, r.stop()))
}
/// `FileMap.lspRangeToUtf8Range text range`.
#[lean_obj::lean_export("Lean.FileMap.lspRangeToUtf8Range", boxed)]
pub fn lsp_range_to_utf8_range(text: &FileMap, r: LspRange) -> SyntaxRange {
    SyntaxRange::mk(
        pos(lsp_to_utf8(text, r.start())),
        pos(lsp_to_utf8(text, r.end())),
    )
}
/// `DeclarationRange.ofFilePositions text pos endPos`: with the positions' UTF-16 columns.
#[lean_obj::lean_export("Lean.DeclarationRange.ofFilePositions")]
pub fn of_file_positions(text: FileMap, p: Position, end_pos: Position) -> DeclarationRange {
    let c = lean_to_lsp(&text, &p).character().clone();
    let ec = lean_to_lsp(&text, &end_pos).character().clone();
    DeclarationRange::mk(p, c, end_pos, ec)
}
/// `DeclarationRange.ofStringPositions text pos endPos`.
#[lean_obj::lean_export("Lean.DeclarationRange.ofStringPositions", boxed)]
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
    let s = s.as_str();
    let mut p = raw(&utf8pos);
    let mut u = utf16pos;
    for _ in 0..to_usize(&cp) {
        u = u.add(&nat(csize16(get(s, p))));
        p = next(s, p);
    }
    u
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
    let s = s.as_str();
    let mut u = utf16pos.to_u64().unwrap_or(u64::MAX);
    let mut p = raw(&utf8pos);
    let mut cp = cp;
    while u != 0 {
        u = u.saturating_sub(csize16(get(s, p)));
        p = next(s, p);
        cp = cp.add(&nat(1));
    }
    cp
}

/// `Lean.FileMap.lineStartPos text line` (private).
#[lean_obj::lean_export("_private.Lean.Data.Lsp.Utf16.0.Lean.FileMap.lineStartPos", boxed)]
pub fn line_start_pos_port(text: &FileMap, line: &Nat) -> PosRaw {
    pos(line_start_pos(text, to_usize(line)))
}
