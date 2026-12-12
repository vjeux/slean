//! Names (`util/name.cpp`, `util/name_generator.cpp` of Lean v4.36.0).
//!
//! `Name.anonymous` is `box(0)`; `Name.str p s` has tag 1 and `Name.num p n` tag 2, both with
//! a cached hash.

use crate::obj::{Obj, mk_string, string_to_str};
use slean_rt::lean::*;

unsafe extern "C-unwind" {
    fn lean_name_mk_string(p: *mut lean_object, s: *mut lean_object) -> *mut lean_object;
    fn lean_name_mk_numeral(p: *mut lean_object, n: *mut lean_object) -> *mut lean_object;
}

/// `name(prefix, s)` (C++ `name(name const &, char const *)`).
pub fn name_mk_str(prefix: &Obj, s: &str) -> Obj {
    let s = mk_string(s);
    unsafe { Obj::from_owned(lean_name_mk_string(prefix.to_obj_arg(), s.into_raw())) }
}

/// `name(prefix, string_ref)`.
pub fn name_mk_string_obj(prefix: &Obj, s: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_name_mk_string(prefix.to_obj_arg(), s.to_obj_arg())) }
}

/// `name(prefix, unsigned k)`.
pub fn name_mk_num(prefix: &Obj, k: u32) -> Obj {
    unsafe {
        let n = lean_usize_to_nat(k as usize);
        Obj::from_owned(lean_name_mk_numeral(prefix.to_obj_arg(), n))
    }
}

/// `name(prefix, nat const & k)`.
pub fn name_mk_num_obj(prefix: &Obj, k: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_name_mk_numeral(prefix.to_obj_arg(), k.to_obj_arg())) }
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
    unsafe { lean_name_eq(a.raw(), b.raw()) != 0 }
}

/// `is_anonymous`.
#[inline]
pub fn name_is_anonymous(n: &Obj) -> bool {
    n.is_scalar()
}

/// `is_string`.
#[inline]
pub fn name_is_string(n: &Obj) -> bool {
    !n.is_scalar() && n.tag() == 1
}

/// `is_numeral`.
#[inline]
pub fn name_is_numeral(n: &Obj) -> bool {
    !n.is_scalar() && n.tag() == 2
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
    unsafe { lean_name_hash(n.raw()) }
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

unsafe extern "C-unwind" {
    fn lean_name_append_after(n: *mut lean_object, s: *mut lean_object) -> *mut lean_object;
    fn lean_name_append_index_after(n: *mut lean_object, i: *mut lean_object) -> *mut lean_object;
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

/// `append_after(char const *)`.
pub fn name_append_after_str(n: &Obj, s: &str) -> Obj {
    let s = mk_string(s);
    unsafe { Obj::from_owned(lean_name_append_after(n.to_obj_arg(), s.into_raw())) }
}

/// `append_after(unsigned)`.
pub fn name_append_after_idx(n: &Obj, i: u32) -> Obj {
    unsafe {
        Obj::from_owned(lean_name_append_index_after(
            n.to_obj_arg(),
            lean_usize_to_nat(i as usize),
        ))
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

/// `is_prefix_of(n1, n2)`.
pub fn name_is_prefix_of(n1: &Obj, n2: &Obj) -> bool {
    if name_is_atomic(n2) {
        return name_eq(n1, n2);
    }
    fn limbs(n: &Obj) -> Vec<&Obj> {
        let mut v = Vec::new();
        let mut c = n;
        while !c.is_scalar() {
            v.push(c);
            c = name_prefix(c);
        }
        v.reverse();
        v
    }
    let (l1, l2) = (limbs(n1), limbs(n2));
    if l1.len() > l2.len() {
        return false;
    } else if l1.len() == l2.len() && name_hash(n1) as u32 != name_hash(n2) as u32 {
        return false;
    }
    for (i1, i2) in l1.iter().zip(l2.iter()) {
        if i1.tag() != i2.tag() {
            return false;
        }
        if name_is_string(i1) {
            if crate::obj::string_to_str(name_string(i1))
                != crate::obj::string_to_str(name_string(i2))
            {
                return false;
            }
        } else if !crate::nat::Nat::eq(name_numeral(i1), name_numeral(i2)) {
            return false;
        }
    }
    true
}

/// `quick_cmp`: by 32-bit hash, then structurally.
pub fn name_quick_cmp(a: &Obj, b: &Obj) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    if a.ptr_eq(b) {
        return Equal;
    }
    let (h1, h2) = (name_hash(a) as u32, name_hash(b) as u32);
    if h1 != h2 {
        if h1 < h2 { Less } else { Greater }
    } else if name_eq(a, b) {
        Equal
    } else {
        crate::level::name_cmp(a, b)
    }
}
