//! Init/Data/String/Search.lean (Lean 4, Apache 2.0): the exported `String.Internal` search
//! implementations (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{PosRaw, PosRawApi};

/// `String.Internal.posOfImpl s c` (`lean_string_posof`): the byte position of the first `c`,
/// else the end.
#[lean_obj::lean_export("String.Internal.posOfImpl", symbol = "lean_string_posof", boxed)]
pub fn string_pos_of_impl(s: LString, c: char) -> PosRaw {
    let t = s.as_str();
    let at = t.find(c).unwrap_or(t.len());
    PosRaw::mk(Nat::small(at))
}

/// `String.Internal.containsImpl s c` (`lean_string_contains`).
#[lean_obj::lean_export("String.Internal.containsImpl", symbol = "lean_string_contains", boxed)]
pub fn string_contains_impl(s: LString, c: char) -> bool {
    s.as_str().contains(c)
}

/// `String.Internal.anyImpl s p` (`lean_string_any`): some character satisfies `p`.
#[lean_obj::lean_export("String.Internal.anyImpl", symbol = "lean_string_any", boxed)]
pub fn string_any_impl(s: LString, p: Obj) -> bool {
    let p = Closure::cast_ref(&p);
    s.as_str()
        .chars()
        .any(|c| p.apply1(Obj::boxed(c as usize)).unbox() == Some(1))
}

/// `String.Internal.frontImpl s` (`lean_string_front`): the first character, `'A'` (the default)
/// for the empty string.
#[lean_obj::lean_export("String.Internal.frontImpl", symbol = "lean_string_front", boxed)]
pub fn string_front_impl(s: LString) -> char {
    s.as_str().chars().next().unwrap_or('A')
}
