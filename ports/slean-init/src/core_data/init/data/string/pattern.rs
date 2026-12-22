//! Init/Data/String/Pattern/String.lean and Pattern/Pred.lean (Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): `ForwardSliceSearcher.buildTable` (the KMP table of a pattern's bytes) and the
//! `ForwardPattern` instance of a character predicate, with the lambdas that instance closes over
//! (spec 002 FR29, FR7).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value as _};
use lean_types::init::data::string::defs::{Slice, SliceApi as _};
use lean_types::init::data::string::pattern::basic::{ForwardPattern, ForwardPatternApi as _};
use lean_types::init::data::vector::basic::Vector;

/// The slice's bytes.
fn bytes(s: &Slice) -> &[u8] {
    let b = s.start_inclusive().as_obj().unbox().unwrap_or(0);
    let e = s.end_exclusive().as_obj().unbox().unwrap_or(0);
    let all = s.str().as_bytes();
    let b = b.min(all.len());
    &all[b..e.min(all.len()).max(b)]
}

/// `ForwardSliceSearcher.buildTable pat`: for each byte index `i`, the length of the longest
/// proper prefix of `pat[..=i]` that is also its suffix (`go` pushes `computeDistance` of each
/// next byte, from `#[0]`; `#v[]` for the empty pattern).
#[lean_obj::lean_export("String.Slice.Pattern.ForwardSliceSearcher.buildTable", boxed)]
pub fn build_table(pat: &Slice) -> Vector<Nat> {
    let b = bytes(pat);
    let mut table: Vec<usize> = Vec::with_capacity(b.len());
    if !b.is_empty() {
        table.push(0);
    }
    while table.len() < b.len() {
        let pat_byte = b[table.len()];
        // `computeDistance patByte table _ _ table[table.size - 1]`
        let mut guess = table[table.len() - 1];
        let dist = loop {
            if b[guess] == pat_byte {
                break guess + 1;
            }
            if guess == 0 {
                break 0;
            }
            guess = table[guess - 1];
        };
        table.push(dist);
    }
    Vector::from_obj(LArray::from_vec(table.into_iter().map(Nat::small).collect()).into_obj())
}

/// `skipPrefix? s` of the predicate `p`: `none` on an empty slice, else past the first character
/// when `p` holds of it (`some` of the position after it), else `none`.
fn skip_prefix(p: &Obj, s: &Obj) -> Option<usize> {
    let b = bytes(Slice::cast_ref(s));
    let first = *b.first()?;
    // the first character: its first byte gives its length
    let width = match first {
        x if x >= 0xF0 => 4,
        x if x >= 0xE0 => 3,
        x if x >= 0xC0 => 2,
        _ => 1,
    };
    let c = std::str::from_utf8(&b[..width.min(b.len())])
        .ok()
        .and_then(|t| t.chars().next())
        .unwrap_or('A');
    let holds = Closure::cast_ref(p).apply1(Obj::boxed(u32::from(c) as usize));
    (holds.unbox() == Some(1)).then(|| c.len_utf8())
}

/// `Option s.Pos`: `none`, or `some` of the position (its byte offset in the slice).
fn option_pos(p: Option<usize>) -> Obj {
    match p {
        None => Obj::boxed(0),
        Some(i) => Obj::new_ctor(1, [Nat::small(i).into_obj()], 0).finish(),
    }
}

/// The instance's `skipPrefix? s` (`instForwardPatternForallCharBool._lam_0`).
#[lean_obj::lean_export(
    "String.Slice.Pattern.CharPred.instForwardPatternForallCharBool._lam_0",
    boxed
)]
pub fn inst_forward_pattern_forall_char_bool_lam_0(p: Obj, s: &Obj) -> Obj {
    option_pos(skip_prefix(&p, s))
}

/// The instance's `skipPrefixOfNonempty? s h` (`instForwardPatternForallCharBool._lam_1`): as
/// `skipPrefix?`, the slice being nonempty (`h`).
#[lean_obj::lean_export("String.Slice.Pattern.CharPred.instForwardPatternForallCharBool._lam_1", erased = [2], boxed)]
pub fn inst_forward_pattern_forall_char_bool_lam_1(p: Obj, s: &Obj) -> Obj {
    option_pos(skip_prefix(&p, s))
}

/// The instance's `startsWith s := (skipPrefix? s).isSome` (the class's default;
/// `instForwardPatternForallCharBool._lam_2`).
#[lean_obj::lean_export(
    "String.Slice.Pattern.CharPred.instForwardPatternForallCharBool._lam_2",
    boxed
)]
pub fn inst_forward_pattern_forall_char_bool_lam_2(p: Obj, s: &Obj) -> u8 {
    u8::from(skip_prefix(&p, s).is_some())
}

lean_obj::import! {
    /// The instance's lambdas, as compiled code closes over them.
    pap fn skip_prefix_pap() -> Closure = "l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool___lam__0___boxed" / 2;
    pap fn skip_prefix_of_nonempty_pap() -> Closure = "l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool___lam__1___boxed" / 3;
    pap fn starts_with_pap() -> Closure = "l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool___lam__2___boxed" / 2;
}

/// `instance {p : Char → Bool} : ForwardPattern p` (Pattern/Pred.lean): its `skipPrefix?`,
/// `skipPrefixOfNonempty?` and (default) `startsWith`, each its lambda applied to `p`.
#[lean_obj::lean_export("String.Slice.Pattern.CharPred.instForwardPatternForallCharBool")]
pub fn inst_forward_pattern_forall_char_bool(p: Obj) -> ForwardPattern<Obj> {
    ForwardPattern::mk(
        skip_prefix_pap().apply1(p.clone()),
        skip_prefix_of_nonempty_pap().apply1(p.clone()),
        starts_with_pap().apply1(p),
    )
}
