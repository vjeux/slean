//! Port of Lake's `Lake.Config.Pattern` (`src/lake/Lake/Config/Pattern.lean`): matching values
//! against patterns. The pattern builders (`Pattern.ofFn`, `ofDescr`, `empty`, `star`, ...), which
//! make closures, and the instances are the original's. Lake code is not under a heartbeat budget.
//!
//! A `Pattern` is the structure `filter` (a closure), `name`, `descr?`; `PatternDescr`: 0 `not p`,
//! 1 `all ps`, 2 `any ps`, 3 `coe p`; `StrPatDescr`: 0 `mem xs`, 1 `startsWith affix`,
//! 2 `endsWith affix`.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};

/// `Lake.StrPatDescr.matches s self`.
pub fn str_pat_descr_matches(s: &LString, d: &Obj) -> bool {
    let c = d.ctor().expect("a StrPatDescr is a constructor");
    let s = s.as_bytes();
    match c.tag() {
        0 => LArray::<Obj>::cast_ref(c.field(0))
            .iter()
            .any(|x| LString::cast_ref(x).as_bytes() == s),
        1 => s.starts_with(LString::cast_ref(c.field(0)).as_bytes()),
        _ => s.ends_with(LString::cast_ref(c.field(0)).as_bytes()),
    }
}

/// A `Bool` a closure returned.
fn bool_of(o: Obj) -> bool {
    o.unbox().is_some_and(|b| b != 0)
}

/// `p =~ val` for a `Pattern`: its `filter` applied to the value.
fn pattern_satisfies(p: &Obj, val: &Obj) -> bool {
    let filter = p.ctor().expect("a Pattern is a structure").field(0).clone();
    bool_of(Closure::from_obj(filter).apply1(val.clone()))
}

/// `Lake.PatternDescr.matches [IsPattern β α] val self`: `IsPattern` has one method, so its
/// instance is `satisfies`'s closure.
pub fn pattern_descr_matches(inst: Obj, val: Obj, d: Obj) -> bool {
    let c = d.ctor().expect("a PatternDescr is a constructor");
    match c.tag() {
        0 => !pattern_satisfies(c.field(0), &val),
        1 => LArray::<Obj>::cast_ref(c.field(0))
            .iter()
            .all(|p| pattern_satisfies(p, &val)),
        2 => LArray::<Obj>::cast_ref(c.field(0))
            .iter()
            .any(|p| pattern_satisfies(p, &val)),
        _ => bool_of(Closure::from_obj(inst).apply2(c.field(0).clone(), val)),
    }
}
