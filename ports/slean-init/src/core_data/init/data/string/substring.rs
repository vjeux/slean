//! Init/Data/String/Substring.lean (Lean 4, Apache 2.0): `Substring.Raw`'s exported
//! implementations (`lean_substring_*`) and the helpers they use (spec 002 FR29), on Lean's raw
//! byte positions (`String.Pos.Raw.get`/`next`/`prev`/`extract`, the runtime's).

use crate::core_data::init::prelude::panic_message;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{PosRaw, PosRawApi, SubstringRaw, SubstringRawApi};
use slean_rt::string as rt;

fn pos(n: Nat) -> PosRaw {
    PosRaw::mk(n)
}

/// `ss.bsize`: `stop - start` (truncated).
fn bsize(ss: &SubstringRaw) -> Nat {
    ss.stop_pos().byte_idx().sub(ss.start_pos().byte_idx())
}

/// `Substring.Raw.next ss p`: the substring-relative position after `p`, `p` itself at the end.
fn next(ss: &SubstringRaw, p: &Nat) -> Nat {
    let b = ss.start_pos().byte_idx();
    let abs = p.add(b);
    if &abs == ss.stop_pos().byte_idx() {
        p.clone()
    } else {
        rt::utf8_next(ss.str(), &abs).sub(b)
    }
}

/// `Substring.Raw.prev ss p`: the substring-relative position before `p`, `p` itself at the start.
fn prev(ss: &SubstringRaw, p: &Nat) -> Nat {
    let b = ss.start_pos().byte_idx();
    let abs = p.add(b);
    if &abs == b {
        p.clone()
    } else {
        rt::utf8_prev(ss.str(), &abs).sub(b)
    }
}

/// `Substring.Raw.Internal.isEmptyImpl ss` (`lean_substring_isempty`).
#[lean_obj::lean_export(
    "Substring.Raw.Internal.isEmptyImpl",
    symbol = "lean_substring_isempty",
    boxed
)]
pub fn substring_is_empty_impl(ss: SubstringRaw) -> bool {
    bsize(&ss).is_zero()
}

/// `Substring.Raw.Internal.toStringImpl ss` (`lean_substring_tostring`): the region's copy.
#[lean_obj::lean_export(
    "Substring.Raw.Internal.toStringImpl",
    symbol = "lean_substring_tostring"
)]
pub fn substring_to_string_impl(ss: SubstringRaw) -> LString {
    rt::utf8_extract(
        ss.str(),
        ss.start_pos().byte_idx(),
        ss.stop_pos().byte_idx(),
    )
}

/// `Substring.Raw.Internal.getImpl ss p` (`lean_substring_get`): the character at `start + p`.
#[lean_obj::lean_export("Substring.Raw.Internal.getImpl", symbol = "lean_substring_get", boxed)]
pub fn substring_get_impl(ss: SubstringRaw, p: PosRaw) -> u32 {
    rt::utf8_get(ss.str(), &p.byte_idx().add(ss.start_pos().byte_idx()))
}

/// `Substring.Raw.Internal.prevImpl ss p` (`lean_substring_prev`).
#[lean_obj::lean_export("Substring.Raw.Internal.prevImpl", symbol = "lean_substring_prev")]
pub fn substring_prev_impl(ss: SubstringRaw, p: PosRaw) -> PosRaw {
    pos(prev(&ss, p.byte_idx()))
}

/// `Substring.Raw.Internal.frontImpl ss` (`lean_substring_front`): `ss.get 0`.
#[lean_obj::lean_export(
    "Substring.Raw.Internal.frontImpl",
    symbol = "lean_substring_front",
    boxed
)]
pub fn substring_front_impl(ss: SubstringRaw) -> u32 {
    rt::utf8_get(ss.str(), ss.start_pos().byte_idx())
}

/// `Substring.Raw.nextn ss n p`: `n` characters after `p`, stopping at the end.
#[lean_obj::lean_export("Substring.Raw.nextn", boxed)]
pub fn substring_nextn(ss: &SubstringRaw, n: Nat, p: PosRaw) -> PosRaw {
    let mut p = p.byte_idx().clone();
    for () in n.cut().times() {
        let after = next(ss, &p);
        // (at the end, and each later step stays there)
        if after == p {
            break;
        }
        p = after;
    }
    pos(p)
}

/// `Substring.Raw.Internal.dropImpl ss n` (`lean_substring_drop`): the start moved `n`
/// characters forward, not past the end.
#[lean_obj::lean_export("Substring.Raw.Internal.dropImpl", symbol = "lean_substring_drop")]
pub fn substring_drop_impl(ss: SubstringRaw, n: Nat) -> SubstringRaw {
    let p = substring_nextn(&ss, n, pos(Nat::small(0)));
    let b = p.byte_idx().add(ss.start_pos().byte_idx());
    SubstringRaw::mk(ss.str().clone(), pos(b), ss.stop_pos().clone())
}

/// `Substring.Raw.Internal.extractImpl ss b' e'` (`lean_substring_extract`): the region between
/// two substring-relative positions (an empty substring of `""` when `b' ≥ e'`).
#[lean_obj::lean_export(
    "Substring.Raw.Internal.extractImpl",
    symbol = "lean_substring_extract"
)]
pub fn substring_extract_impl(ss: SubstringRaw, b2: PosRaw, e2: PosRaw) -> SubstringRaw {
    if b2.byte_idx() >= e2.byte_idx() {
        return SubstringRaw::mk(LString::new(""), pos(Nat::small(0)), pos(Nat::small(0)));
    }
    let (b, e) = (ss.start_pos().byte_idx(), ss.stop_pos().byte_idx());
    let nb = b2.byte_idx().add(b);
    let ne = e2.byte_idx().add(b);
    let min = |x: Nat| if e < &x { e.clone() } else { x };
    SubstringRaw::mk(ss.str().clone(), pos(min(nb)), pos(min(ne)))
}

/// `ss.toString`: Lean's `extract`, so to the string's end where `ss` stops at no character of it, and nothing where it starts at none.
pub fn text(ss: &SubstringRaw) -> &str {
    rt::utf8_extract_str(
        ss.str(),
        ss.start_pos().byte_idx(),
        ss.stop_pos().byte_idx(),
    )
}

/// The text of `ss.toSlice?.get!`, which is how Lean's `Substring.Raw.all`, `any` and `contains` read one: where an end is at no
/// character of the string, or the ends are the wrong way round, the panic, and then no text.
pub fn slice_text(ss: &SubstringRaw) -> &str {
    let at = |p: &PosRaw| p.byte_idx().to_small();
    let text = at(ss.start_pos()).zip(at(ss.stop_pos()));
    let text = text.and_then(|(b, e)| ss.str().as_str().get(b..e));
    text.unwrap_or_else(|| {
        panic_message("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
        ""
    })
}

/// `Substring.Raw.Internal.allImpl ss p` (`lean_substring_all`): `p` holds for every character ([`slice_text`]).
#[lean_obj::lean_export("Substring.Raw.Internal.allImpl", symbol = "lean_substring_all", boxed)]
pub fn substring_all_impl(ss: SubstringRaw, p: Obj) -> bool {
    let p = Closure::cast_ref(&p);
    substring_all(&ss, |c| p.apply1(Obj::boxed(c as usize)).unbox() == Some(1))
}

/// `ss.all p` ([`slice_text`]); `ss.any p` is `!ss.all (!p ·)`.
pub fn substring_all(ss: &SubstringRaw, mut p: impl FnMut(u32) -> bool) -> bool {
    slice_text(ss).chars().all(|c| p(c.into()))
}

/// `Substring.Raw.takeWhileAux s stop p i`: the first position from `i` before `stop` whose
/// character fails `p`, else where the walk stopped.
fn take_while_aux(s: &LString, stop: &Nat, p: impl Fn(u32) -> bool, mut i: Nat) -> Nat {
    while &i < stop && p(rt::utf8_get(s, &i)) {
        i = rt::utf8_next(s, &i);
    }
    i
}

/// `Substring.Raw.trim ss`: without the white space at its ends, wherever those are.
pub fn trim(ss: &SubstringRaw) -> SubstringRaw {
    let white = |c| char::from_u32(c).is_some_and(slean_base::chars::is_whitespace);
    let (s, mut stop) = (ss.str(), ss.stop_pos().byte_idx().clone());
    let start = take_while_aux(s, &stop, white, ss.start_pos().byte_idx().clone());
    while start < stop {
        let last = rt::utf8_prev(s, &stop);
        if !white(rt::utf8_get(s, &last)) {
            break;
        }
        stop = last;
    }
    SubstringRaw::mk(s.clone(), pos(start), pos(stop))
}

/// `Substring.Raw.Internal.takeWhileImpl ss p` (`lean_substring_takewhile`): the longest prefix
/// whose characters satisfy `p`.
#[lean_obj::lean_export(
    "Substring.Raw.Internal.takeWhileImpl",
    symbol = "lean_substring_takewhile"
)]
pub fn substring_take_while_impl(ss: SubstringRaw, p: Obj) -> SubstringRaw {
    let e = take_while_aux(
        ss.str(),
        ss.stop_pos().byte_idx(),
        |c| Closure::cast_ref(&p).apply1(Obj::boxed(c as usize)).unbox() == Some(1),
        ss.start_pos().byte_idx().clone(),
    );
    SubstringRaw::mk(ss.str().clone(), ss.start_pos().clone(), pos(e))
}

/// `Substring.Raw.repair ss`: each invalid endpoint moved to the string's end.
#[lean_obj::lean_export("Substring.Raw.repair")]
pub fn substring_repair(ss: SubstringRaw) -> SubstringRaw {
    let s = ss.str();
    let end = Nat::small(s.as_bytes().len());
    let fix = |p: &Nat| {
        if rt::is_valid_pos(s, p) {
            p.clone()
        } else {
            end.clone()
        }
    };
    SubstringRaw::mk(
        s.clone(),
        pos(fix(ss.start_pos().byte_idx())),
        pos(fix(ss.stop_pos().byte_idx())),
    )
}

/// `String.Pos.Raw.substrEq s1 pos1 s2 pos2 sz`: both regions in bounds and equal character by
/// character.
#[lean_obj::lean_export("String.Pos.Raw.substrEq", boxed)]
pub fn string_pos_raw_substr_eq(
    s1: &LString,
    pos1: PosRaw,
    s2: &LString,
    pos2: PosRaw,
    sz: &Nat,
) -> bool {
    let (p1, p2) = (pos1.byte_idx(), pos2.byte_idx());
    let stop = p1.add(sz);
    if stop > Nat::small(s1.as_bytes().len()) || p2.add(sz) > Nat::small(s2.as_bytes().len()) {
        return false;
    }
    substr_eq_loop(s1, s2, p1.clone(), p2.clone(), &stop)
}

/// `Pos.Raw.substrEq.loop s1 s2 off1 off2 stop1` (private): the characters from `off1` up to
/// `stop1` equal those from `off2`.
#[lean_obj::lean_export(
    "_private.Init.Data.String.Basic.0.String.Pos.Raw.substrEq.loop",
    boxed
)]
pub fn string_pos_raw_substr_eq_loop(
    s1: &LString,
    s2: &LString,
    off1: PosRaw,
    off2: PosRaw,
    stop1: &PosRaw,
) -> bool {
    substr_eq_loop(
        s1,
        s2,
        off1.byte_idx().clone(),
        off2.byte_idx().clone(),
        stop1.byte_idx(),
    )
}

fn substr_eq_loop(s1: &LString, s2: &LString, o1: Nat, o2: Nat, stop: &Nat) -> bool {
    let (mut o1, mut o2) = (o1, o2);
    while &o1 < stop {
        let (c1, c2) = (rt::utf8_get(s1, &o1), rt::utf8_get(s2, &o2));
        if c1 != c2 {
            return false;
        }
        let w = |c: u32| Nat::small(char::from_u32(c).map_or(1, |c| c.len_utf8()));
        o1 = o1.add(&w(c1));
        o2 = o2.add(&w(c2));
    }
    true
}

/// `ss1 == ss2`: the regions of the repaired substrings hold the same characters, read as bytes
/// (repaired, the ends of a region are character boundaries; one that stops before it starts is
/// empty).
pub fn same_text(ss1: &SubstringRaw, ss2: &SubstringRaw) -> bool {
    fn region(ss: &SubstringRaw) -> &str {
        let s = ss.str().as_str();
        let at = |p: &PosRaw| {
            let p = p.byte_idx().to_small().filter(|&p| s.is_char_boundary(p));
            p.unwrap_or(s.len())
        };
        s.get(at(ss.start_pos())..at(ss.stop_pos())).unwrap_or("")
    }
    region(ss1) == region(ss2)
}

/// `Substring.Raw.beq ss1 ss2` (`lean_substring_beq` through `beqImpl`).
#[lean_obj::lean_export("Substring.Raw.beq", boxed)]
pub fn substring_beq(ss1: SubstringRaw, ss2: SubstringRaw) -> bool {
    same_text(&ss1, &ss2)
}

/// `Substring.Raw.Internal.beqImpl ss1 ss2`.
#[lean_obj::lean_export("Substring.Raw.Internal.beqImpl", symbol = "lean_substring_beq", boxed)]
pub fn substring_beq_impl(ss1: SubstringRaw, ss2: SubstringRaw) -> bool {
    substring_beq(ss1, ss2)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_substring_raw_beq_boxed_0() -> lean_obj::closure::Closure = "l_Substring_Raw_beq___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Substring.Raw.hasBeq", module = "Init.Data.String.Substring")] pub c_l_substring_raw_hasbeq "Substring.Raw.hasBeq" = { obj(p_l_substring_raw_beq_boxed_0()) } }
}
