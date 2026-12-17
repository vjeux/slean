//! Names (`util/name.cpp`, `util/name_generator.cpp` of Lean v4.36.0).
//!
//! `Name.anonymous` is `box(0)`; `Name.str p s` has tag 1 and `Name.num p n` tag 2, both with
//! a cached hash.

use crate::obj::ObjExt as _;
use crate::obj::{Obj, string_to_str};
use lean_obj::{LString, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};

/// `name(prefix, s)` (C++ `name(name const &, char const *)`).
pub fn name_mk_str(prefix: &Obj, s: &str) -> Obj {
    Name::str(Name::cast_ref(prefix).clone(), LString::new(s)).into_obj()
}

/// `name(prefix, string_ref)`.
pub fn name_mk_string_obj(prefix: &Obj, s: &Obj) -> Obj {
    Name::str(Name::cast_ref(prefix).clone(), LString::cast_ref(s).clone()).into_obj()
}

/// `name(prefix, unsigned k)`.
pub fn name_mk_num(prefix: &Obj, k: u32) -> Obj {
    Name::num(
        Name::cast_ref(prefix).clone(),
        lean_obj::Nat::from_u64(u64::from(k)),
    )
    .into_obj()
}

/// `name(prefix, nat const & k)`.
pub fn name_mk_num_obj(prefix: &Obj, k: &Obj) -> Obj {
    Name::num(
        Name::cast_ref(prefix).clone(),
        lean_obj::Nat::cast_ref(k).clone(),
    )
    .into_obj()
}

/// `name{"A", "B", ...}`.
pub fn mk_name(parts: &[&str]) -> Obj {
    let mut n = Obj::nil();
    for p in parts {
        n = name_mk_str(&n, p);
    }
    n
}

/// `operator==` on names (`lean_name_eq`).
#[inline]
pub fn name_eq(a: &Obj, b: &Obj) -> bool {
    lean_name_eq(a, b)
}

lean_obj::import! {
    // The runtime's `lean_name_eq` (pointer, then hash, then components), as the C++ calls it.
    fn lean_name_eq(a: &Obj, b: &Obj) -> bool = "lean_name_eq";
}

/// `is_anonymous`.
#[inline]
pub fn name_is_anonymous(n: &Obj) -> bool {
    n.is_scalar()
}

/// `is_string`.
#[inline]
pub fn name_is_string(n: &Obj) -> bool {
    !n.is_scalar() && n.obj_tag() == 1
}

/// `get_prefix`.
#[inline]
pub fn name_prefix(n: &Obj) -> &Obj {
    n.field(0)
}

/// `get_string` (a `String` object).
#[inline]
pub fn name_string(n: &Obj) -> &Obj {
    n.field(1)
}

/// `get_numeral` (a `Nat` object).
#[inline]
pub fn name_numeral(n: &Obj) -> &Obj {
    n.field(1)
}

/// `hash`.
#[inline]
pub fn name_hash(n: &Obj) -> u64 {
    // `lean_name_hash`: the stored hash of a `str`/`num`, 1723 for `anonymous`.
    n.ctor().map_or(1723, |c| c.u64(0))
}

/// The C++ `operator<<` rendering of a name (`display_name`).
pub fn name_to_string(n: &Obj) -> String {
    if name_is_anonymous(n) {
        return "[anonymous]".into();
    }
    let mut out = String::new();
    display_name_core(&mut out, n);
    out
}

fn display_name_core(out: &mut String, n: &Obj) {
    let pre = name_prefix(n);
    if !name_is_anonymous(pre) {
        display_name_core(out, pre);
        out.push('.');
    }
    if name_is_string(n) {
        let s = string_to_str(name_string(n));
        if s.is_empty() {
            out.push_str("«»");
        } else {
            out.push_str(s);
        }
    } else {
        out.push_str(&crate::nat::Nat::view(name_numeral(n)).to_string());
    }
}

/// `name_generator`.
pub struct NameGenerator {
    prefix: Obj,
    next_idx: u32,
}

impl NameGenerator {
    /// `name_generator(prefix)`.
    pub fn new(prefix: &Obj) -> NameGenerator {
        NameGenerator {
            prefix: prefix.clone(),
            next_idx: 0,
        }
    }

    /// `next`.
    pub fn next(&mut self) -> Obj {
        if self.next_idx == u32::MAX {
            self.prefix = name_mk_num(&self.prefix, self.next_idx);
            self.next_idx = 0;
        }
        let r = name_mk_num(&self.prefix, self.next_idx);
        self.next_idx += 1;
        r
    }
}

/// `is_atomic`.
pub fn name_is_atomic(n: &Obj) -> bool {
    name_is_anonymous(n) || name_is_anonymous(name_prefix(n))
}

/// `operator+` (name concatenation).
pub fn name_concat(n1: &Obj, n2: &Obj) -> Obj {
    if name_is_anonymous(n2) {
        n1.clone()
    } else if name_is_anonymous(n1) {
        n2.clone()
    } else {
        let prefix = if !name_is_atomic(n2) {
            name_concat(n1, name_prefix(n2))
        } else {
            n1.clone()
        };
        if name_is_string(n2) {
            name_mk_string_obj(&prefix, name_string(n2))
        } else {
            name_mk_num_obj(&prefix, name_numeral(n2))
        }
    }
}

/// `replace_prefix`.
pub fn name_replace_prefix(n: &Obj, prefix: &Obj, new_prefix: &Obj) -> Obj {
    if name_eq(n, prefix) {
        return new_prefix.clone();
    }
    if name_is_anonymous(n) {
        return n.clone();
    }
    let p = name_replace_prefix(name_prefix(n), prefix, new_prefix);
    if p.ptr_eq(n) {
        return n.clone();
    }
    if name_is_string(n) {
        name_mk_string_obj(&p, name_string(n))
    } else {
        name_mk_num_obj(&p, name_numeral(n))
    }
}
