//! Universe levels over Lean objects (`kernel/level.cpp` of Lean v4.36.0).
//!
//! `Level.zero` may be a boxed scalar; `succ` (tag 1), `max` (2), `imax` (3), `param` (4),
//! `mvar` (5) are constructor objects with cached data.

use crate::interrupt::check_system_level;
use crate::name::*;
use crate::obj::{Obj, list_head, list_is_nil, list_iter, list_of, list_tail};
use slean_rt::lean::*;
use std::sync::OnceLock;

unsafe extern "C-unwind" {
    fn lean_level_hash(l: *mut lean_object) -> u32;
    fn lean_level_depth(l: *mut lean_object) -> u32;
    fn lean_level_has_mvar(l: *mut lean_object) -> u8;
    fn lean_level_has_param(l: *mut lean_object) -> u8;
    fn lean_level_mk_zero(u: *mut lean_object) -> *mut lean_object;
    fn lean_level_mk_succ(l: *mut lean_object) -> *mut lean_object;
    fn lean_level_mk_param(n: *mut lean_object) -> *mut lean_object;
    fn lean_level_mk_max(a: *mut lean_object, b: *mut lean_object) -> *mut lean_object;
    fn lean_level_mk_imax(a: *mut lean_object, b: *mut lean_object) -> *mut lean_object;
}

/// `level_kind`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum LevelKind {
    Zero,
    Succ,
    Max,
    IMax,
    Param,
    MVar,
}

/// `kind`.
#[inline]
pub fn level_kind(l: &Obj) -> LevelKind {
    if l.is_scalar() {
        return LevelKind::Zero;
    }
    match l.tag() {
        0 => LevelKind::Zero,
        1 => LevelKind::Succ,
        2 => LevelKind::Max,
        3 => LevelKind::IMax,
        4 => LevelKind::Param,
        _ => LevelKind::MVar,
    }
}

pub fn is_zero(l: &Obj) -> bool {
    level_kind(l) == LevelKind::Zero
}
pub fn is_succ(l: &Obj) -> bool {
    level_kind(l) == LevelKind::Succ
}
pub fn is_max(l: &Obj) -> bool {
    level_kind(l) == LevelKind::Max
}
pub fn is_imax(l: &Obj) -> bool {
    level_kind(l) == LevelKind::IMax
}
pub fn is_param(l: &Obj) -> bool {
    level_kind(l) == LevelKind::Param
}
pub fn is_level_mvar(l: &Obj) -> bool {
    level_kind(l) == LevelKind::MVar
}
pub fn succ_of(l: &Obj) -> &Obj {
    l.field(0)
}
pub fn level_lhs(l: &Obj) -> &Obj {
    l.field(0)
}
pub fn level_rhs(l: &Obj) -> &Obj {
    l.field(1)
}
pub fn param_id(l: &Obj) -> &Obj {
    l.field(0)
}
pub fn level_id(l: &Obj) -> &Obj {
    l.field(0)
}

/// The cached `Level.data` of a level that is not zero: Lean stores it after the object fields of
/// every constructor (`leanprover/lean4#17084`: read in place instead of calling Lean's accessors,
/// which take and release a reference per read).
#[inline]
fn level_data(l: &Obj) -> u64 {
    l.get_u64(l.num_objs() * 8)
}

/// `Level.data` of `Level.zero`, which is a scalar and stores none: what Lean's accessors return
/// for it, asked once (Lean code compares levels before the kernel initializes).
fn zero_data() -> u64 {
    static Z: OnceLock<u64> = OnceLock::new();
    *Z.get_or_init(|| {
        let z = lean_box(0);
        // SAFETY: Lean's `Level` accessors on the scalar `Level.zero`; they allocate nothing.
        let (h, d, m, p) = unsafe {
            (
                lean_level_hash(z),
                lean_level_depth(z),
                lean_level_has_mvar(z),
                lean_level_has_param(z),
            )
        };
        // `lean_level_mk_data`'s layout: hash, then the flags at bits 32 and 33, the depth from
        // bit 40.
        u64::from(h) | (u64::from(m != 0) << 32) | (u64::from(p != 0) << 33) | (u64::from(d) << 40)
    })
}

#[inline]
fn data_of(l: &Obj) -> u64 {
    if level_kind(l) == LevelKind::Zero {
        zero_data()
    } else {
        level_data(l)
    }
}

/// `hash`.
#[inline]
pub fn level_hash(l: &Obj) -> u32 {
    data_of(l) as u32
}
/// `get_depth`.
#[inline]
pub fn get_depth(l: &Obj) -> u32 {
    (data_of(l) >> 40) as u32
}
/// `has_param`.
#[inline]
pub fn level_has_param(l: &Obj) -> bool {
    (data_of(l) >> 33) & 1 == 1
}
/// `has_mvar`.
#[inline]
pub fn level_has_mvar(l: &Obj) -> bool {
    (data_of(l) >> 32) & 1 == 1
}

pub fn mk_succ(l: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_level_mk_succ(l.to_obj_arg())) }
}
pub fn mk_max_core(a: &Obj, b: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_level_mk_max(a.to_obj_arg(), b.to_obj_arg())) }
}
pub fn mk_imax_core(a: &Obj, b: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_level_mk_imax(a.to_obj_arg(), b.to_obj_arg())) }
}
pub fn mk_univ_param(n: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_level_mk_param(n.to_obj_arg())) }
}

struct LevelGlobals {
    zero: Obj,
    one: Obj,
}
// SAFETY: persistent objects.
unsafe impl Send for LevelGlobals {}
unsafe impl Sync for LevelGlobals {}
static LEVELS: OnceLock<LevelGlobals> = OnceLock::new();

/// `initialize_level`.
pub fn initialize_level() {
    LEVELS.get_or_init(|| {
        let zero = unsafe { Obj::from_owned(lean_level_mk_zero(lean_box(0))) };
        zero.mark_persistent();
        let one = mk_succ(&zero);
        one.mark_persistent();
        LevelGlobals { zero, one }
    });
}

/// `mk_level_zero`.
pub fn mk_level_zero() -> &'static Obj {
    initialize_level();
    &LEVELS.get().expect("initialized").zero
}

/// `mk_level_one`.
pub fn mk_level_one() -> &'static Obj {
    initialize_level();
    &LEVELS.get().expect("initialized").one
}

/// `is_explicit`.
pub fn is_explicit(l: &Obj) -> bool {
    match level_kind(l) {
        LevelKind::Zero => true,
        LevelKind::Param | LevelKind::MVar | LevelKind::Max | LevelKind::IMax => false,
        LevelKind::Succ => is_explicit(succ_of(l)),
    }
}

/// `to_offset`: `(l, k)` with `succ^k l` the input.
pub fn to_offset(l: &Obj) -> (Obj, u32) {
    let mut l = l.clone();
    let mut k = 0;
    while is_succ(&l) {
        l = succ_of(&l).clone();
        k += 1;
    }
    (l, k)
}

/// `operator==`.
pub fn level_eq(l1: &Obj, l2: &Obj) -> bool {
    if level_kind(l1) != level_kind(l2) {
        return false;
    }
    if level_hash(l1) != level_hash(l2) {
        return false;
    }
    if l1.ptr_eq(l2) {
        return true;
    }
    match level_kind(l1) {
        LevelKind::Zero => return true,
        LevelKind::Param | LevelKind::MVar => return name_eq(level_id(l1), level_id(l2)),
        LevelKind::Max | LevelKind::IMax | LevelKind::Succ => {
            if get_depth(l1) != get_depth(l2) {
                return false;
            }
        }
    }
    match level_kind(l1) {
        LevelKind::Max | LevelKind::IMax => {
            level_eq(level_lhs(l1), level_lhs(l2)) && level_eq(level_rhs(l1), level_rhs(l2))
        }
        LevelKind::Succ => level_eq(succ_of(l1), succ_of(l2)),
        _ => unreachable!(),
    }
}

/// `mk_max`.
pub fn mk_max(l1: &Obj, l2: &Obj) -> Obj {
    if is_explicit(l1) && is_explicit(l2) {
        if get_depth(l1) >= get_depth(l2) {
            l1.clone()
        } else {
            l2.clone()
        }
    } else if level_eq(l1, l2) || is_zero(l2) {
        l1.clone()
    } else if is_zero(l1) {
        l2.clone()
    } else if is_max(l2) && (level_eq(level_lhs(l2), l1) || level_eq(level_rhs(l2), l1)) {
        l2.clone()
    } else if is_max(l1) && (level_eq(level_lhs(l1), l2) || level_eq(level_rhs(l1), l2)) {
        l1.clone()
    } else {
        let p1 = to_offset(l1);
        let p2 = to_offset(l2);
        if level_eq(&p1.0, &p2.0) {
            if p1.1 > p2.1 { l1.clone() } else { l2.clone() }
        } else {
            drop((p1, p2));
            mk_max_core(l1, l2)
        }
    }
}

/// `is_one`.
pub fn is_one(l: &Obj) -> bool {
    level_eq(l, mk_level_one())
}

/// `is_not_zero`.
pub fn is_not_zero(l: &Obj) -> bool {
    match level_kind(l) {
        LevelKind::Zero | LevelKind::Param | LevelKind::MVar => false,
        LevelKind::Succ => true,
        LevelKind::Max => is_not_zero(level_lhs(l)) || is_not_zero(level_rhs(l)),
        LevelKind::IMax => is_not_zero(level_rhs(l)),
    }
}

/// `mk_imax`.
pub fn mk_imax(l1: &Obj, l2: &Obj) -> Obj {
    if is_not_zero(l2) {
        mk_max(l1, l2)
    } else if is_zero(l2) || is_zero(l1) || is_one(l1) {
        l2.clone()
    } else if level_eq(l1, l2) {
        l1.clone()
    } else {
        mk_imax_core(l1, l2)
    }
}

/// `normalizes_to_zero`.
pub fn normalizes_to_zero(l: &Obj) -> bool {
    match level_kind(l) {
        LevelKind::Zero => true,
        LevelKind::Param | LevelKind::MVar | LevelKind::Succ => false,
        LevelKind::Max => normalizes_to_zero(level_lhs(l)) && normalizes_to_zero(level_rhs(l)),
        LevelKind::IMax => normalizes_to_zero(level_rhs(l)),
    }
}

/// C++ `cmp(name, name)` (`name::cmp_core`).
pub fn name_cmp(a: &Obj, b: &Obj) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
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
    let (l1, l2) = (limbs(a), limbs(b));
    for (i1, i2) in l1.iter().zip(l2.iter()) {
        let (s1, s2) = (name_is_string(i1), name_is_string(i2));
        if s1 != s2 {
            return if s1 { Greater } else { Less };
        }
        if s1 {
            let (x, y) = (
                crate::obj::string_to_str(name_string(i1)).as_bytes(),
                crate::obj::string_to_str(name_string(i2)).as_bytes(),
            );
            match x.cmp(y) {
                Equal => {}
                o => return o,
            }
        } else {
            let (x, y) = (name_numeral(i1), name_numeral(i2));
            if unsafe { lean_nat_lt(x.raw(), y.raw()) } {
                return Less;
            }
            if unsafe { lean_nat_lt(y.raw(), x.raw()) } {
                return Greater;
            }
        }
    }
    l1.len().cmp(&l2.len())
}

/// `is_norm_lt`.
fn is_norm_lt(a: &Obj, b: &Obj) -> bool {
    if a.ptr_eq(b) {
        return false;
    }
    let p1 = to_offset(a);
    let p2 = to_offset(b);
    let (l1, l2) = (&p1.0, &p2.0);
    if !level_eq(l1, l2) {
        if level_kind(l1) != level_kind(l2) {
            return level_kind(l1) < level_kind(l2);
        }
        match level_kind(l1) {
            LevelKind::Param | LevelKind::MVar => name_cmp(level_id(l1), level_id(l2)).is_lt(),
            LevelKind::Max | LevelKind::IMax => {
                if !level_eq(level_lhs(l1), level_lhs(l2)) {
                    is_norm_lt(level_lhs(l1), level_lhs(l2))
                } else {
                    is_norm_lt(level_rhs(l1), level_rhs(l2))
                }
            }
            _ => unreachable!(),
        }
    } else {
        p1.1 < p2.1
    }
}

fn push_max_args(l: &Obj, r: &mut Vec<Obj>) {
    if is_max(l) {
        push_max_args(level_lhs(l), r);
        push_max_args(level_rhs(l), r);
    } else {
        r.push(l.clone());
    }
}

fn mk_max_buf(args: &[Obj]) -> Obj {
    let n = args.len();
    if n == 1 {
        return args[0].clone();
    }
    let mut r = mk_max(&args[n - 2], &args[n - 1]);
    let mut i = n - 2;
    while i > 0 {
        i -= 1;
        r = mk_max(&args[i], &r);
    }
    r
}

fn mk_succ_k(l: Obj, mut k: u32) -> Obj {
    let mut l = l;
    while k > 0 {
        k -= 1;
        l = mk_succ(&l);
    }
    l
}

/// `std::sort` with `is_norm_lt`: libstdc++ sorts ranges of at most 16 elements by insertion
/// sort, which is stable; longer ranges (never seen in practice) use the same stable order.
fn sort_norm(args: &mut [Obj]) {
    for i in 1..args.len() {
        let mut j = i;
        while j > 0 && is_norm_lt(&args[j], &args[j - 1]) {
            args.swap(j, j - 1);
            j -= 1;
        }
    }
}

/// `normalize`.
pub fn normalize(l: &Obj) -> Obj {
    let p = to_offset(l);
    let r = &p.0;
    match level_kind(r) {
        LevelKind::Succ => unreachable!(),
        LevelKind::Zero | LevelKind::Param | LevelKind::MVar => l.clone(),
        LevelKind::IMax => {
            let l1 = normalize(level_lhs(r));
            let l2 = normalize(level_rhs(r));
            mk_succ_k(mk_imax(&l1, &l2), p.1)
        }
        LevelKind::Max => {
            let mut todo: Vec<Obj> = Vec::new();
            let mut args: Vec<Obj> = Vec::new();
            push_max_args(r, &mut todo);
            for a in &todo {
                let n = normalize(a);
                push_max_args(&n, &mut args);
            }
            sort_norm(&mut args);
            let mut rargs = todo;
            rargs.clear();
            let mut i = 0;
            if is_explicit(&args[i]) {
                while i + 1 < args.len() && is_explicit(&args[i + 1]) {
                    i += 1;
                }
                let k = to_offset(&args[i]).1;
                let mut j = i + 1;
                while j < args.len() {
                    if to_offset(&args[j]).1 >= k {
                        break;
                    }
                    j += 1;
                }
                if j < args.len() {
                    i += 1;
                }
            }
            rargs.push(args[i].clone());
            let mut p_prev = to_offset(&args[i]);
            i += 1;
            while i < args.len() {
                let p_curr = to_offset(&args[i]);
                if level_eq(&p_prev.0, &p_curr.0) {
                    if p_prev.1 < p_curr.1 {
                        p_prev = p_curr;
                        rargs.pop();
                        rargs.push(args[i].clone());
                    }
                } else {
                    p_prev = p_curr;
                    rargs.push(args[i].clone());
                }
                i += 1;
            }
            drop(p_prev);
            for a in rargs.iter_mut() {
                let x = std::mem::replace(a, Obj::nil());
                *a = mk_succ_k(x, p.1);
            }
            mk_max_buf(&rargs)
        }
    }
}

/// `is_equivalent`.
pub fn is_equivalent(lhs: &Obj, rhs: &Obj) -> bool {
    check_system_level();
    level_eq(lhs, rhs) || level_eq(&normalize(lhs), &normalize(rhs))
}

/// `is_geq_core` (inputs normalized).
pub fn is_geq_core(l1: &Obj, l2: &Obj) -> bool {
    if level_eq(l1, l2) || is_zero(l2) {
        return true;
    }
    if is_max(l2) {
        return is_geq(l1, level_lhs(l2)) && is_geq(l1, level_rhs(l2));
    }
    if is_max(l1) && (is_geq(level_lhs(l1), l2) || is_geq(level_rhs(l1), l2)) {
        return true;
    }
    if is_imax(l2) {
        return is_geq(l1, level_lhs(l2)) && is_geq(l1, level_rhs(l2));
    }
    if is_imax(l1) {
        return is_geq(level_rhs(l1), l2);
    }
    let p1 = to_offset(l1);
    let p2 = to_offset(l2);
    if level_eq(&p1.0, &p2.0) || is_zero(&p2.0) {
        return p1.1 >= p2.1;
    }
    if p1.1 == p2.1 && p1.1 > 0 {
        return is_geq(&p1.0, &p2.0);
    }
    false
}

/// `is_geq`.
pub fn is_geq(l1: &Obj, l2: &Obj) -> bool {
    is_geq_core(&normalize(l1), &normalize(l2))
}

/// `update_succ`.
pub fn update_succ(l: &Obj, new_arg: &Obj) -> Obj {
    if succ_of(l).ptr_eq(new_arg) {
        l.clone()
    } else {
        mk_succ(new_arg)
    }
}

/// `update_max`.
pub fn update_max(l: &Obj, new_lhs: &Obj, new_rhs: &Obj) -> Obj {
    if level_lhs(l).ptr_eq(new_lhs) && level_rhs(l).ptr_eq(new_rhs) {
        l.clone()
    } else if is_max(l) {
        mk_max(new_lhs, new_rhs)
    } else {
        mk_imax(new_lhs, new_rhs)
    }
}

/// `replace_level_fn`.
pub fn replace_level(l: &Obj, f: &mut impl FnMut(&Obj) -> Option<Obj>) -> Obj {
    if let Some(r) = f(l) {
        return r;
    }
    match level_kind(l) {
        LevelKind::Succ => {
            let a = replace_level(succ_of(l), f);
            update_succ(l, &a)
        }
        LevelKind::Max | LevelKind::IMax => {
            let l1 = replace_level(level_lhs(l), f);
            let l2 = replace_level(level_rhs(l), f);
            update_max(l, &l1, &l2)
        }
        LevelKind::Zero | LevelKind::Param | LevelKind::MVar => l.clone(),
    }
}

/// `for_each_level_fn`.
pub fn for_each_level(l: &Obj, f: &mut impl FnMut(&Obj) -> bool) {
    if !f(l) {
        return;
    }
    match level_kind(l) {
        LevelKind::Succ => for_each_level(succ_of(l), f),
        LevelKind::Max | LevelKind::IMax => {
            for_each_level(level_lhs(l), f);
            for_each_level(level_rhs(l), f);
        }
        _ => {}
    }
}

/// `get_undef_param`.
pub fn get_undef_param(l: &Obj, ps: &Obj) -> Option<Obj> {
    let mut r: Option<Obj> = None;
    for_each_level(l, &mut |l| {
        if !level_has_param(l) || r.is_some() {
            return false;
        }
        if is_param(l) && !list_iter(ps).any(|p| name_eq(p, param_id(l))) {
            r = Some(param_id(l).clone());
        }
        true
    });
    r
}

/// `instantiate(level, ps, ls)`.
pub fn instantiate_level(l: &Obj, ps: &Obj, ls: &Obj) -> Obj {
    replace_level(l, &mut |l| {
        if !level_has_param(l) {
            Some(l.clone())
        } else if is_param(l) {
            let id = param_id(l);
            let (mut it1, mut it2) = (ps, ls);
            while !list_is_nil(it1) && !list_is_nil(it2) {
                if name_eq(list_head(it1), id) {
                    return Some(list_head(it2).clone());
                }
                it1 = list_tail(it1);
                it2 = list_tail(it2);
            }
            Some(l.clone())
        } else {
            None
        }
    })
}

/// `lparams_to_levels`.
pub fn lparams_to_levels(ps: &Obj) -> Obj {
    let ls: Vec<Obj> = list_iter(ps).map(mk_univ_param).collect();
    list_of(&ls)
}
