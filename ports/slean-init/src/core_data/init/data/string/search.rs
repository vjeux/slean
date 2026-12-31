//! Init/Data/String/Search.lean (Lean 4, Apache 2.0): the exported `String.Internal` search
//! implementations (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{PosRaw, PosRawApi};
use slean_rt::string::characters;

/// `String.Internal.posOfImpl s c` (`lean_string_posof`): the byte position of the first `c`,
/// else the end.
#[lean_obj::lean_export("String.Internal.posOfImpl", symbol = "lean_string_posof", boxed)]
pub fn string_pos_of_impl(s: LString, c: char) -> PosRaw {
    let at = match s.is_text() {
        true => s.as_str().find(c),
        false => characters(&s).find(|x| x.1 == c).map(|x| x.0),
    };
    PosRaw::mk(Nat::small(at.unwrap_or(s.as_bytes().len())))
}

/// `String.Internal.containsImpl s c` (`lean_string_contains`).
#[lean_obj::lean_export("String.Internal.containsImpl", symbol = "lean_string_contains", boxed)]
pub fn string_contains_impl(s: LString, c: char) -> bool {
    match s.is_text() {
        true => s.as_str().contains(c),
        false => characters(&s).any(|x| x.1 == c),
    }
}

/// `String.Internal.anyImpl s p` (`lean_string_any`): some character satisfies `p`.
#[lean_obj::lean_export("String.Internal.anyImpl", symbol = "lean_string_any", boxed)]
pub fn string_any_impl(s: LString, p: Obj) -> bool {
    let p = Closure::cast_ref(&p);
    characters(&s).any(|(_, c)| p.apply1(Obj::boxed(c as usize)).unbox() == Some(1))
}

/// `String.Internal.frontImpl s` (`lean_string_front`): the first character, `'A'` (the default)
/// for the empty string.
#[lean_obj::lean_export("String.Internal.frontImpl", symbol = "lean_string_front", boxed)]
pub fn string_front_impl(s: LString) -> char {
    characters(&s).next().map_or('A', |x| x.1)
}
