//! Init/Data/String/TakeDrop.lean (Lean 4, Apache 2.0): the exported `String.Internal` drop,
//! prefix, trim and `nextWhile` implementations (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{PosRaw, PosRawApi};
use slean_rt::string as rt;

/// `String.Internal.dropImpl s n` (`lean_string_drop`): `s` without its first `n` characters. (Cut by [`rt::utf8_extract`], as `String.extract` is in this version: nothing where that
/// would begin inside a character of a string that is no text, spec 010 FR84.)
#[lean_obj::lean_export("String.Internal.dropImpl", symbol = "lean_string_drop")]
pub fn string_drop_impl(s: LString, n: Nat) -> LString {
    let len = s.as_bytes().len();
    let start = n.cut().nth(rt::characters(&s)).map_or(len, |(i, _)| i);
    rt::utf8_extract(&s, &Nat::small(start), &Nat::small(len))
}

/// `String.Internal.dropRightImpl s n` (`lean_string_dropright`): without its last `n`.
#[lean_obj::lean_export("String.Internal.dropRightImpl", symbol = "lean_string_dropright")]
pub fn string_drop_right_impl(s: LString, n: Nat) -> LString {
    let len = s.as_bytes().len();
    let mut end = len;
    for () in n.cut().times() {
        // (past the end where no character starts before it: spec 010 FR84)
        let before = rt::utf8_prev(&s, &Nat::small(end)).to_small();
        end = before.filter(|p| *p < len).unwrap_or(0);
        if end == 0 {
            break;
        }
    }
    rt::utf8_extract(&s, &Nat::small(0), &Nat::small(end))
}

/// `String.Internal.isPrefixOfImpl p s` (`lean_string_isprefixof`).
#[lean_obj::lean_export(
    "String.Internal.isPrefixOfImpl",
    symbol = "lean_string_isprefixof",
    boxed
)]
pub fn string_is_prefix_of_impl(p: LString, s: LString) -> bool {
    s.as_bytes().starts_with(p.as_bytes())
}

/// `String.Internal.trimImpl s` (`lean_string_trim`): `trimAscii`, the ASCII whitespace (space,
/// tab, line feed, carriage return) at both ends removed.
#[lean_obj::lean_export("String.Internal.trimImpl", symbol = "lean_string_trim")]
pub fn string_trim_impl(s: LString) -> LString {
    let t = s.as_str();
    let from = t.len() - slean_base::chars::trim_ascii_start(t).len();
    s.part(from, from + slean_base::chars::trim_ascii(t).len())
}

/// `String.Internal.nextWhileImpl s p i` (`lean_string_nextwhile`): the first position from `i`
/// whose character fails `p`, or the end.
#[lean_obj::lean_export("String.Internal.nextWhileImpl", symbol = "lean_string_nextwhile")]
pub fn string_next_while_impl(s: LString, p: Obj, i: PosRaw) -> PosRaw {
    let p = Closure::cast_ref(&p);
    let end = Nat::small(s.as_bytes().len());
    let mut i = i.byte_idx().clone();
    while i < end {
        let c = rt::utf8_get(&s, &i);
        if p.apply1(Obj::boxed(c as usize)).unbox() != Some(1) {
            break;
        }
        i = rt::utf8_next(&s, &i);
    }
    PosRaw::mk(i)
}
