//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Core/Basic.lean`
//! (Copyright Lean FRO, Apache 2.0): `FullnessState`, `FullnessStateSet`, `Doc` (computed-field
//! inductive, tags 0..=15), `DefaultCost` helpers, all `Doc` combinators (`fillWith`,
//! `fillWrappingWith`, `fillSomeUsingSpace`, etc.), and memoized `Doc.beq`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat, Obj, Value as _};
use lean_types::lean::fmt::core::basic::{Assertion, Doc};
use lean_types::lean::fmt::core::formatter::{DefaultCost, DefaultCostApi as _};
use lean_types::{Option as LOption, OptionApi as _};
use std::collections::HashMap;

pub type FmtDoc = Doc<DefaultCost>;

// ---- FullnessState / FullnessStateSet ----

#[inline]
pub const fn fs_is_full_after(s: u8) -> bool {
    (s & 0b0001) != 0
}
#[inline]
pub const fn fs_is_full_before(s: u8) -> bool {
    (s & 0b0010) != 0
}
#[inline]
pub const fn fs_is_initial_after(s: u8) -> bool {
    (s & 0b0100) != 0
}
#[inline]
pub const fn fs_is_initial_before(s: u8) -> bool {
    (s & 0b1000) != 0
}
#[inline]
pub const fn fs_set_full_before(s: u8, v: bool) -> u8 {
    (s & 0b1111_1101) | ((v as u8) << 1)
}
#[inline]
pub const fn fs_set_full_after(s: u8, v: bool) -> u8 {
    (s & 0b1111_1110) | (v as u8)
}
#[inline]
pub const fn fs_set_initial_before(s: u8, v: bool) -> u8 {
    (s & 0b1111_0111) | ((v as u8) << 3)
}
#[inline]
pub const fn fs_set_initial_after(s: u8, v: bool) -> u8 {
    (s & 0b1111_1011) | ((v as u8) << 2)
}

#[inline]
pub const fn fss_contains(set: u16, s: u8) -> bool {
    ((set >> (s as u16)) & 1) != 0
}

#[inline]
pub const fn fss_final_any(inner: u16) -> u16 {
    ((inner << 1) | inner) & 0xAAAA
}
#[inline]
pub const fn fss_final_all(inner: u16) -> u16 {
    (inner << 1) & inner & 0xAAAA
}
#[inline]
pub const fn fss_initial_any(inner: u16) -> u16 {
    ((inner << 8) | inner) & 0xFF00
}
#[inline]
pub const fn fss_initial_all(inner: u16) -> u16 {
    (inner << 8) & inner & 0xFF00
}

pub fn fss_of_pred(p: impl Fn(u8) -> bool) -> u16 {
    let mut acc = 0u16;
    for i in 0u8..16 {
        if p(i) {
            acc |= 1u16 << (i as u16);
        }
    }
    acc
}

pub fn fss_any_split(p: impl Fn(u8, u8) -> bool) -> u16 {
    fss_of_pred(|s| {
        for mid_full in [false, true] {
            for mid_init in [false, true] {
                let s1 = fs_set_initial_after(fs_set_full_after(s, mid_full), mid_init);
                let s2 = fs_set_initial_before(fs_set_full_before(s, mid_full), mid_init);
                if p(s1, s2) {
                    return true;
                }
            }
        }
        false
    })
}

pub const fn newline_failure_set() -> u16 {
    let mut acc = 0u16;
    let mut i = 0u8;
    while i < 16 {
        if fs_is_full_after(i) || fs_is_initial_before(i) {
            acc |= 1u16 << (i as u16);
        }
        i += 1;
    }
    acc
}

/// `textFails.isFailureFor before after`: a `text` node cannot turn a line from full to non-full
/// or from non-full to full, and only an empty one can be placed on a full line. Fullness and
/// initialness impose the same constraints on `text` in opposite directions.
const fn text_fails_for(before: bool, after: bool, is_empty: bool) -> bool {
    match (before, after) {
        (false, false) => false,
        (true, false) | (false, true) => true,
        (true, true) => !is_empty,
    }
}

pub const fn text_failure_set(is_empty: bool) -> u16 {
    let mut acc = 0u16;
    let mut i = 0u8;
    while i < 16 {
        let fail_full = text_fails_for(fs_is_full_before(i), fs_is_full_after(i), is_empty);
        let fail_init = text_fails_for(fs_is_initial_before(i), fs_is_initial_after(i), is_empty);
        if fail_full || fail_init {
            acc |= 1u16 << (i as u16);
        }
        i += 1;
    }
    acc
}

// ---- DefaultCost helpers ----

pub fn cost_of_failure_fallback_penalty(amount: usize) -> DefaultCost {
    DefaultCost::mk(
        Nat::from_u64(amount as u64),
        Nat::small(0),
        Nat::small(0),
        Nat::small(0),
        Nat::small(0),
    )
}

pub fn cost_of_overflow_fallback_penalty(amount: usize) -> DefaultCost {
    DefaultCost::mk(
        Nat::small(0),
        Nat::small(0),
        Nat::from_u64(amount as u64),
        Nat::small(0),
        Nat::small(0),
    )
}

pub fn cost_of_height_fallback_penalty(amount: usize) -> DefaultCost {
    DefaultCost::mk(
        Nat::small(0),
        Nat::small(0),
        Nat::small(0),
        Nat::small(0),
        Nat::from_u64(amount as u64),
    )
}

// ---- Computed-field accessors on `Doc` ----

#[derive(Clone)]
pub struct DocMeta {
    pub failure_set: u16,
    pub never_fails_set: u16,
    pub max_newline_count: Option<Nat>,
    pub always_emptiness: u8, // 0=alwaysEmpty, 1=alwaysEmptyIfFlattened, 2=sometimesNonEmpty
    pub always_non_emptiness: u8, // 0=alwaysNonEmpty, 1=sometimesEmpty
    pub atomicness: u8, // 0=atomic, 1=atomicIfFlat, 2=compAtomic, 3=compAtomicIfFlat, 4=nonAtomic
    pub contains_guarded: bool,
}

pub fn doc_meta(d: &FmtDoc) -> DocMeta {
    let o = d.as_obj();
    if o.unbox() == Some(0) {
        return DocMeta {
            failure_set: 0xFFFF,
            never_fails_set: 0,
            max_newline_count: None,
            always_emptiness: 2,
            always_non_emptiness: 1,
            atomicness: 0,
            contains_guarded: false,
        };
    }
    let c = o.ctor().expect("Doc: a constructor");
    let max_nl = LOption::<Nat>::cast_ref(c.field(0)).get().cloned();
    DocMeta {
        failure_set: c.u16(0),
        never_fails_set: c.u16(2),
        max_newline_count: max_nl,
        always_emptiness: c.u8(4),
        always_non_emptiness: c.u8(5),
        atomicness: c.u8(6),
        contains_guarded: c.u8(7) != 0,
    }
}

fn opt_nat_obj(v: Option<Nat>) -> Obj {
    match v {
        Some(n) => Obj::new_ctor(1, [n.into_obj()], 0).finish(),
        None => Obj::boxed(0),
    }
}

fn build_doc<const N: usize>(
    tag: u8,
    fields: [Obj; N],
    m: &DocMeta,
    extra_u8: Option<u8>,
) -> FmtDoc {
    let scalar_sz = if extra_u8.is_some() { 9 } else { 8 };
    let mut b = Obj::new_ctor(tag, fields, scalar_sz)
        .u16(0, m.failure_set)
        .u16(2, m.never_fails_set)
        .u8(4, m.always_emptiness)
        .u8(5, m.always_non_emptiness)
        .u8(6, m.atomicness)
        .u8(7, u8::from(m.contains_guarded));
    if let Some(v) = extra_u8 {
        b = b.u8(8, v);
    }
    FmtDoc::from_obj(b.finish())
}

// ---- Predicates on `Doc` ----

pub fn doc_is_failure(d: &FmtDoc, fullness: u8) -> bool {
    fss_contains(doc_meta(d).failure_set, fullness)
}

pub fn doc_never_fails(d: &FmtDoc, fullness: u8) -> bool {
    fss_contains(doc_meta(d).never_fails_set, fullness)
}

pub fn doc_has_context_dependent_failure(d: &FmtDoc, fullness: u8) -> bool {
    let m = doc_meta(d);
    !fss_contains(m.failure_set | m.never_fails_set, fullness)
}

pub fn doc_is_always_empty(d: &FmtDoc) -> bool {
    doc_meta(d).always_emptiness == 0
}

pub fn doc_is_always_non_empty(d: &FmtDoc) -> bool {
    doc_meta(d).always_non_emptiness == 0
}

pub fn doc_is_compound_atomic(d: &FmtDoc) -> bool {
    let a = doc_meta(d).atomicness;
    a == 0 || a == 2
}

pub fn doc_is_atomic(d: &FmtDoc) -> bool {
    doc_meta(d).atomicness == 0
}

// ---- 16 `Doc` constructors ----

pub fn doc_failure() -> FmtDoc {
    FmtDoc::from_obj(Obj::boxed(0))
}

pub fn doc_newline(f: LString) -> FmtDoc {
    let empty = f.as_str().is_empty();
    let fs = newline_failure_set();
    let m = DocMeta {
        failure_set: fs,
        never_fails_set: !fs,
        max_newline_count: Some(Nat::small(1)),
        always_emptiness: if empty { 1 } else { 2 },
        always_non_emptiness: if empty { 1 } else { 0 },
        atomicness: 1,
        contains_guarded: false,
    };
    build_doc(
        1,
        [opt_nat_obj(m.max_newline_count.clone()), f.into_obj()],
        &m,
        None,
    )
}

pub fn doc_text(s: LString) -> FmtDoc {
    let empty = s.as_str().is_empty();
    let nls = s.as_bytes().iter().filter(|&&b| b == b'\n').count();
    let fs = text_failure_set(empty);
    let m = DocMeta {
        failure_set: fs,
        never_fails_set: !fs,
        max_newline_count: Some(Nat::from_u64(nls as u64)),
        always_emptiness: if empty { 0 } else { 2 },
        always_non_emptiness: if empty { 1 } else { 0 },
        atomicness: 0,
        contains_guarded: false,
    };
    build_doc(
        2,
        [opt_nat_obj(m.max_newline_count.clone()), s.into_obj()],
        &m,
        None,
    )
}

pub fn doc_tagged(id: Nat, d: FmtDoc) -> FmtDoc {
    let m = doc_meta(&d);
    build_doc(
        3,
        [
            opt_nat_obj(m.max_newline_count.clone()),
            id.into_obj(),
            d.into_obj(),
        ],
        &m,
        None,
    )
}

pub fn doc_flattened(d: FmtDoc) -> FmtDoc {
    let dm = doc_meta(&d);
    let ae = match dm.always_emptiness {
        0 | 1 => 0,
        _ => 2,
    };
    let at = match dm.atomicness {
        0 | 1 => 0,
        2 | 3 => 2,
        _ => 4,
    };
    let m = DocMeta {
        failure_set: 0,
        never_fails_set: 0,
        max_newline_count: Some(Nat::small(0)),
        always_emptiness: ae,
        always_non_emptiness: dm.always_non_emptiness,
        atomicness: at,
        contains_guarded: dm.contains_guarded,
    };
    build_doc(
        4,
        [opt_nat_obj(m.max_newline_count.clone()), d.into_obj()],
        &m,
        None,
    )
}

pub fn doc_unflattenable(d: FmtDoc) -> FmtDoc {
    let dm = doc_meta(&d);
    let max_nl = dm
        .max_newline_count
        .map(|n| if n.is_zero() { Nat::small(1) } else { n });
    let ae = match dm.always_emptiness {
        0 => 0,
        _ => 2,
    };
    let at = match dm.atomicness {
        0 => 0,
        2 => 2,
        _ => 4,
    };
    let m = DocMeta {
        failure_set: 0,
        never_fails_set: 0,
        max_newline_count: max_nl,
        always_emptiness: ae,
        always_non_emptiness: dm.always_non_emptiness,
        atomicness: at,
        contains_guarded: dm.contains_guarded,
    };
    build_doc(
        5,
        [opt_nat_obj(m.max_newline_count.clone()), d.into_obj()],
        &m,
        None,
    )
}

pub fn doc_indented(n: Nat, is_cumulative: bool, d: FmtDoc) -> FmtDoc {
    let m = doc_meta(&d);
    build_doc(
        6,
        [
            opt_nat_obj(m.max_newline_count.clone()),
            n.into_obj(),
            d.into_obj(),
        ],
        &m,
        Some(u8::from(is_cumulative)),
    )
}

pub fn doc_aligned(d: FmtDoc) -> FmtDoc {
    let m = doc_meta(&d);
    build_doc(
        7,
        [opt_nat_obj(m.max_newline_count.clone()), d.into_obj()],
        &m,
        None,
    )
}

pub fn doc_unindented(only_non_cumulative: bool, d: FmtDoc) -> FmtDoc {
    let m = doc_meta(&d);
    build_doc(
        8,
        [opt_nat_obj(m.max_newline_count.clone()), d.into_obj()],
        &m,
        Some(u8::from(only_non_cumulative)),
    )
}

pub fn doc_final(d: FmtDoc) -> FmtDoc {
    let dm = doc_meta(&d);
    let m = DocMeta {
        failure_set: 0x5555 | fss_final_all(dm.failure_set),
        never_fails_set: fss_final_any(dm.never_fails_set),
        ..dm
    };
    build_doc(
        9,
        [opt_nat_obj(m.max_newline_count.clone()), d.into_obj()],
        &m,
        None,
    )
}

pub fn doc_initial(d: FmtDoc) -> FmtDoc {
    let dm = doc_meta(&d);
    let m = DocMeta {
        failure_set: 0x00FF | fss_initial_all(dm.failure_set),
        never_fails_set: fss_initial_any(dm.never_fails_set),
        ..dm
    };
    build_doc(
        10,
        [opt_nat_obj(m.max_newline_count.clone()), d.into_obj()],
        &m,
        None,
    )
}

pub fn doc_free(d: FmtDoc) -> FmtDoc {
    let m = doc_meta(&d);
    build_doc(
        11,
        [opt_nat_obj(m.max_newline_count.clone()), d.into_obj()],
        &m,
        None,
    )
}

pub fn doc_guarded(p: Assertion, d: FmtDoc) -> FmtDoc {
    let dm = doc_meta(&d);
    let m = DocMeta {
        never_fails_set: 0,
        contains_guarded: true,
        ..dm
    };
    build_doc(
        12,
        [
            opt_nat_obj(m.max_newline_count.clone()),
            p.into_obj(),
            d.into_obj(),
        ],
        &m,
        None,
    )
}

pub fn doc_costing(cost: DefaultCost, d: FmtDoc) -> FmtDoc {
    let m = doc_meta(&d);
    build_doc(
        13,
        [
            opt_nat_obj(m.max_newline_count.clone()),
            cost.into_obj(),
            d.into_obj(),
        ],
        &m,
        None,
    )
}

pub fn doc_either(a: FmtDoc, b: FmtDoc) -> FmtDoc {
    let am = doc_meta(&a);
    let bm = doc_meta(&b);
    let max_nl = match (am.max_newline_count, bm.max_newline_count) {
        (Some(x), Some(y)) => Some(if x >= y { x } else { y }),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    };
    let m = DocMeta {
        failure_set: am.failure_set & bm.failure_set,
        never_fails_set: am.never_fails_set | bm.never_fails_set,
        max_newline_count: max_nl,
        always_emptiness: am.always_emptiness.max(bm.always_emptiness),
        always_non_emptiness: am.always_non_emptiness.max(bm.always_non_emptiness),
        atomicness: 4,
        contains_guarded: am.contains_guarded || bm.contains_guarded,
    };
    build_doc(
        14,
        [
            opt_nat_obj(m.max_newline_count.clone()),
            a.into_obj(),
            b.into_obj(),
        ],
        &m,
        None,
    )
}

pub fn doc_append_raw(a: FmtDoc, b: FmtDoc) -> FmtDoc {
    let am = doc_meta(&a);
    let bm = doc_meta(&b);
    let failure_set = if am.failure_set == 0xFFFF || bm.failure_set == 0xFFFF {
        0xFFFF
    } else {
        !fss_any_split(|s1, s2| {
            !fss_contains(am.failure_set, s1) && !fss_contains(bm.failure_set, s2)
        })
    };
    let never_fails_set = if am.never_fails_set == 0 || bm.never_fails_set == 0 {
        0
    } else {
        fss_any_split(|s1, s2| {
            fss_contains(am.never_fails_set, s1) && fss_contains(bm.never_fails_set, s2)
        })
    };
    let max_nl = match (am.max_newline_count, bm.max_newline_count) {
        (Some(x), Some(y)) => Some(x.add(&y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    };
    let atomicness = if am.always_emptiness == 0 {
        bm.atomicness
    } else if bm.always_emptiness == 0 {
        am.atomicness
    } else {
        am.atomicness.max(bm.atomicness).max(2)
    };
    let m = DocMeta {
        failure_set,
        never_fails_set,
        max_newline_count: max_nl,
        always_emptiness: am.always_emptiness.max(bm.always_emptiness),
        always_non_emptiness: am.always_non_emptiness.max(bm.always_non_emptiness),
        atomicness,
        contains_guarded: am.contains_guarded || bm.contains_guarded,
    };
    build_doc(
        15,
        [
            opt_nat_obj(m.max_newline_count.clone()),
            a.into_obj(),
            b.into_obj(),
        ],
        &m,
        None,
    )
}

// ---- High-level `Doc` combinators ----

pub fn doc_empty() -> FmtDoc {
    doc_text(LString::new(""))
}
pub fn doc_nl() -> FmtDoc {
    doc_newline(LString::new(" "))
}
pub fn doc_break() -> FmtDoc {
    doc_newline(LString::new(""))
}
pub fn doc_hard_nl() -> FmtDoc {
    doc_unflattenable(doc_nl())
}
pub fn doc_nested(d: FmtDoc) -> FmtDoc {
    doc_indented(Nat::small(2), false, d)
}
pub fn doc_hard_nested(d: FmtDoc) -> FmtDoc {
    doc_indented(Nat::small(2), true, d)
}
pub fn doc_maybe_flattened(d: FmtDoc) -> FmtDoc {
    let f = doc_flattened(d.clone());
    doc_either(d, f)
}

pub fn doc_append(a: FmtDoc, b: FmtDoc) -> FmtDoc {
    if doc_is_always_empty(&a) {
        b
    } else if doc_is_always_empty(&b) {
        a
    } else {
        doc_append_raw(a, b)
    }
}

pub fn doc_one_of(ds: &[FmtDoc]) -> FmtDoc {
    let Some((first, rest)) = ds.split_first() else {
        return doc_failure();
    };
    rest.iter()
        .fold(first.clone(), |acc, d| doc_either(acc, d.clone()))
}

pub fn doc_join(ds: &[FmtDoc]) -> FmtDoc {
    let Some((first, rest)) = ds.split_first() else {
        return doc_empty();
    };
    rest.iter()
        .fold(first.clone(), |acc, d| doc_append(acc, d.clone()))
}

pub fn doc_join_using(sep: &FmtDoc, ds: &[FmtDoc]) -> FmtDoc {
    let Some((first, rest)) = ds.split_first() else {
        return doc_empty();
    };
    rest.iter().fold(first.clone(), |acc, d| {
        doc_append(doc_append(acc, sep.clone()), d.clone())
    })
}

pub struct FillSep<T> {
    pub flat: T,
    pub broken: T,
}

pub fn doc_fill_with(ds: &[FmtDoc], sep: impl Fn(usize) -> FillSep<FmtDoc>) -> FmtDoc {
    if ds.is_empty() {
        return doc_empty();
    }
    if ds.len() == 1 {
        return ds[0].clone();
    }
    let mut last_flat = doc_flattened(ds[0].clone());
    let mut last_not_flat = ds[0].clone();
    for (idx, d) in ds.iter().enumerate().skip(1) {
        let s = sep(idx - 1);
        let last_maybe = doc_one_of(&[last_flat.clone(), last_not_flat]);
        let fd = doc_flattened(d.clone());
        last_flat = doc_one_of(&[
            doc_join(&[last_flat, s.flat, fd.clone()]),
            doc_join(&[last_maybe.clone(), s.broken.clone(), doc_hard_nl(), fd]),
        ]);
        last_not_flat = doc_join(&[last_maybe, s.broken, doc_hard_nl(), d.clone()]);
    }
    doc_one_of(&[last_flat, last_not_flat])
}

pub fn doc_fill(ds: &[FmtDoc]) -> FmtDoc {
    doc_fill_with(ds, |_| FillSep {
        flat: doc_empty(),
        broken: doc_empty(),
    })
}

pub fn doc_fill_using_space(ds: &[FmtDoc]) -> FmtDoc {
    doc_fill_with(ds, |_| FillSep {
        flat: doc_text(LString::new(" ")),
        broken: doc_empty(),
    })
}

pub fn doc_fill_using_space_with_soft_boundaries(
    boundary_penalty: &DefaultCost,
    dss: &[Vec<FmtDoc>],
) -> FmtDoc {
    let mut is_boundary = Vec::new();
    let mut flat_docs = Vec::new();
    for group in dss {
        for (i, d) in group.iter().enumerate() {
            is_boundary.push(i == 0);
            flat_docs.push(d.clone());
        }
    }
    let sep = doc_text(LString::new(" "));
    let bsep = doc_costing(boundary_penalty.clone(), sep.clone());
    doc_fill_with(&flat_docs, |i| FillSep {
        flat: if is_boundary[i + 1] {
            bsep.clone()
        } else {
            sep.clone()
        },
        broken: doc_empty(),
    })
}

pub fn doc_fill_wrapping_with(
    ds: &[FmtDoc],
    wrap: impl Fn(FmtDoc) -> FmtDoc,
    sep: impl Fn(usize) -> Option<FmtDoc>,
) -> FmtDoc {
    if ds.is_empty() {
        return doc_empty();
    }
    if ds.len() == 1 {
        return ds[0].clone();
    }
    let last = ds.last().unwrap().clone();
    let mut rest_flat = doc_flattened(last.clone());
    let mut rest_not_flat = last;
    for i in (0..ds.len() - 1).rev() {
        let d = &ds[i];
        let rest_maybe = doc_one_of(&[rest_flat.clone(), rest_not_flat]);
        match sep(i) {
            Some(flat_sep) => {
                let wrapped_broken = wrap(doc_join(&[doc_hard_nl(), rest_maybe]));
                let fd = doc_flattened(d.clone());
                rest_flat = doc_one_of(&[
                    doc_join(&[fd.clone(), wrap(doc_join(&[flat_sep, rest_flat]))]),
                    doc_join(&[fd, wrapped_broken.clone()]),
                ]);
                rest_not_flat = doc_join(&[d.clone(), wrapped_broken]);
            }
            None => {
                let wrapped = wrap(doc_join(&[doc_nl(), rest_maybe]));
                rest_flat = doc_join(&[doc_flattened(d.clone()), wrapped.clone()]);
                rest_not_flat = doc_join(&[d.clone(), wrapped]);
            }
        }
    }
    doc_one_of(&[rest_flat, rest_not_flat])
}

pub fn doc_fill_wrapping(ds: &[FmtDoc], wrap: impl Fn(FmtDoc) -> FmtDoc) -> FmtDoc {
    doc_fill_wrapping_with(ds, wrap, |_| Some(doc_empty()))
}

pub fn doc_fill_using_space_wrapping(ds: &[FmtDoc], wrap: impl Fn(FmtDoc) -> FmtDoc) -> FmtDoc {
    doc_fill_wrapping_with(ds, wrap, |_| Some(doc_text(LString::new(" "))))
}

pub fn doc_fill_some_using_space(ds: &[(FmtDoc, bool)]) -> FmtDoc {
    if ds.is_empty() {
        return doc_empty();
    }
    let mut groups: Vec<Vec<FmtDoc>> = Vec::new();
    let mut cur: Vec<FmtDoc> = Vec::new();
    let mut prev_allow = false;
    for (i, (d, allow)) in ds.iter().enumerate() {
        if i == 0 || (prev_allow && *allow) {
            cur.push(d.clone());
        } else {
            groups.push(std::mem::take(&mut cur));
            cur.push(d.clone());
        }
        prev_allow = *allow;
    }
    if !cur.is_empty() {
        groups.push(cur);
    }
    let filled: Vec<FmtDoc> = groups.iter().map(|g| doc_fill_using_space(g)).collect();
    doc_join_using(&doc_nl(), &filled)
}

pub fn doc_fill_some_using_space_wrapping(
    ds: &[(FmtDoc, bool)],
    wrap: impl Fn(FmtDoc) -> FmtDoc,
) -> FmtDoc {
    let docs: Vec<FmtDoc> = ds.iter().map(|(d, _)| d.clone()).collect();
    doc_fill_wrapping_with(&docs, wrap, |i| {
        if ds[i].1 && ds[i + 1].1 {
            Some(doc_text(LString::new(" ")))
        } else {
            None
        }
    })
}

/// Memoized structural equality on `Doc DefaultCost` (`Doc.beq`).
pub fn doc_beq(a: &FmtDoc, b: &FmtDoc) -> bool {
    let mut cache: HashMap<(usize, usize), bool> = HashMap::new();
    doc_beq_go(a.as_obj(), b.as_obj(), &mut cache)
}

fn doc_beq_go(a: &Obj, b: &Obj, cache: &mut HashMap<(usize, usize), bool>) -> bool {
    let key = (a.addr(), b.addr());
    if key.0 == key.1 {
        return true;
    }
    if let Some(&res) = cache.get(&key) {
        return res;
    }
    let res = match (a.unbox(), b.unbox()) {
        (Some(0), Some(0)) => true,
        (Some(_), _) | (_, Some(_)) => false,
        (None, None) => {
            let (ca, cb) = (a.ctor().expect("Doc"), b.ctor().expect("Doc"));
            if ca.tag() != cb.tag() {
                false
            } else {
                match ca.tag() {
                    1 | 2 => {
                        LString::cast_ref(ca.field(1)).as_bytes()
                            == LString::cast_ref(cb.field(1)).as_bytes()
                    }
                    3 => {
                        Nat::cast_ref(ca.field(1)) == Nat::cast_ref(cb.field(1))
                            && doc_beq_go(ca.field(2), cb.field(2), cache)
                    }
                    4 | 5 | 7 | 9 | 10 | 11 => doc_beq_go(ca.field(1), cb.field(1), cache),
                    6 => {
                        Nat::cast_ref(ca.field(1)) == Nat::cast_ref(cb.field(1))
                            && ca.u8(8) == cb.u8(8)
                            && doc_beq_go(ca.field(2), cb.field(2), cache)
                    }
                    8 => ca.u8(8) == cb.u8(8) && doc_beq_go(ca.field(1), cb.field(1), cache),
                    12 => {
                        use lean_types::lean::fmt::core::basic::AssertionApi as _;
                        Assertion::cast_ref(ca.field(1)).id()
                            == Assertion::cast_ref(cb.field(1)).id()
                            && doc_beq_go(ca.field(2), cb.field(2), cache)
                    }
                    13 => {
                        let (da, db) = (
                            DefaultCost::cast_ref(ca.field(1)),
                            DefaultCost::cast_ref(cb.field(1)),
                        );
                        da.failure_fallback_penalty() == db.failure_fallback_penalty()
                            && da.overflow_cost() == db.overflow_cost()
                            && da.overflow_fallback_penalty() == db.overflow_fallback_penalty()
                            && da.height_cost() == db.height_cost()
                            && da.height_fallback_penalty() == db.height_fallback_penalty()
                            && doc_beq_go(ca.field(2), cb.field(2), cache)
                    }
                    14 | 15 => {
                        doc_beq_go(ca.field(1), cb.field(1), cache)
                            && doc_beq_go(ca.field(2), cb.field(2), cache)
                    }
                    _ => false,
                }
            }
        }
    };
    cache.insert(key, res);
    res
}
// ---- Instances of `TagId` and `Assertion` (their lambdas; the instances are closed constants) ----

/// `Lean.Fmt.instOrdTagId._lam_0`: `compare` on the underlying `Nat`s, as `Ordering`'s tag.
#[lean_obj::lean_export("Lean.Fmt.instOrdTagId._lam_0", boxed)]
pub fn inst_ord_tag_id_lam_0(a: &Nat, b: &Nat) -> u8 {
    if a < b {
        0
    } else if a == b {
        1
    } else {
        2
    }
}

/// `Lean.Fmt.instReprAssertion._lam_0`: `"<assertion>"`, whatever the assertion and precedence.
#[lean_obj::lean_export("Lean.Fmt.instReprAssertion._lam_0", boxed)]
pub fn inst_repr_assertion_lam_0(
    _assertion: &Obj,
    _prec: &Nat,
) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::FormatApi as _;
    lean_types::init::data::format::basic::Format::text(LString::new("<assertion>"))
}

/// `Lean.Fmt.instReprTagId._lam_0`: the `Nat`'s decimal digits, whatever the precedence.
#[lean_obj::lean_export("Lean.Fmt.instReprTagId._lam_0", boxed)]
pub fn inst_repr_tag_id_lam_0(
    id: &Nat,
    _prec: &Nat,
) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::FormatApi as _;
    lean_types::init::data::format::basic::Format::text(
        slean_init::core_data::init::data::repr::nat_repr_fast(id),
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_fmt_instordtagid_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instOrdTagId___lam__0___boxed" / 2;
        pap fn p_l_lean_fmt_instreprassertion_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instReprAssertion___lam__0___boxed" / 2;
        pap fn p_l_lean_fmt_instreprtagid_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instReprTagId___lam__0___boxed" / 2;
        pap fn p_l_nat_add_boxed_0() -> lean_obj::closure::Closure = "l_Nat_add___boxed" / 2;
        pap fn p_l_nat_deceq_boxed_0() -> lean_obj::closure::Closure = "l_Nat_decEq___boxed" / 2;
        pap fn p_l_nat_reprfast_boxed_0() -> lean_obj::closure::Closure = "l_Nat_reprFast___boxed" / 1;
        pap fn p_l_uint64_ofnat_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_ofNat___boxed" / 1;
        pap fn p_l_uint8_deceq_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_decEq___boxed" / 2;
        pap fn p_l_uint8_touint64_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_toUInt64___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instBEqFullnessState", module = "Lean.Fmt.Core.Basic")] pub c_l_lean_fmt_instbeqfullnessstate "Lean.Fmt.instBEqFullnessState" = {
        let x_1 = c_l_lean_fmt_instbeqfullnessstate_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instbeqfullnessstate_closed_0 "Lean.Fmt.instBEqFullnessState._closed_0" = {
        let x_1 = obj(p_l_uint8_deceq_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instBEqTagId", module = "Lean.Fmt.Core.Basic")] pub c_l_lean_fmt_instbeqtagid "Lean.Fmt.instBEqTagId" = {
        let x_1 = c_l_lean_fmt_instbeqtagid_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instbeqtagid_closed_0 "Lean.Fmt.instBEqTagId._closed_0" = {
        let x_1 = obj(p_l_nat_deceq_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instHAddTagIdNat", module = "Lean.Fmt.Core.Basic")] pub c_l_lean_fmt_insthaddtagidnat "Lean.Fmt.instHAddTagIdNat" = {
        let x_1 = c_l_lean_fmt_insthaddtagidnat_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_insthaddtagidnat_closed_0 "Lean.Fmt.instHAddTagIdNat._closed_0" = {
        let x_1 = obj(p_l_nat_add_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instHashableFullnessState", module = "Lean.Fmt.Core.Basic")] pub c_l_lean_fmt_insthashablefullnessstate "Lean.Fmt.instHashableFullnessState" = {
        let x_1 = c_l_lean_fmt_insthashablefullnessstate_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_insthashablefullnessstate_closed_0 "Lean.Fmt.instHashableFullnessState._closed_0" = {
        let x_1 = obj(p_l_uint8_touint64_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instHashableTagId", module = "Lean.Fmt.Core.Basic")] pub c_l_lean_fmt_insthashabletagid "Lean.Fmt.instHashableTagId" = {
        let x_1 = c_l_lean_fmt_insthashabletagid_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_insthashabletagid_closed_0 "Lean.Fmt.instHashableTagId._closed_0" = {
        let x_1 = obj(p_l_uint64_ofnat_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instOrdTagId", module = "Lean.Fmt.Core.Basic")] pub c_l_lean_fmt_instordtagid "Lean.Fmt.instOrdTagId" = {
        let x_1 = c_l_lean_fmt_instordtagid_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instordtagid_closed_0 "Lean.Fmt.instOrdTagId._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_instordtagid_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instReprAssertion", module = "Lean.Fmt.Core.Basic")] pub c_l_lean_fmt_instreprassertion "Lean.Fmt.instReprAssertion" = {
        let x_1 = c_l_lean_fmt_instreprassertion_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instreprassertion_closed_0 "Lean.Fmt.instReprAssertion._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_instreprassertion_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instReprTagId", module = "Lean.Fmt.Core.Basic")] pub c_l_lean_fmt_instreprtagid "Lean.Fmt.instReprTagId" = {
        let x_1 = c_l_lean_fmt_instreprtagid_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instreprtagid_closed_0 "Lean.Fmt.instReprTagId._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_instreprtagid_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instToStringTagId", module = "Lean.Fmt.Core.Basic")] pub c_l_lean_fmt_insttostringtagid "Lean.Fmt.instToStringTagId" = {
        let x_1 = c_l_lean_fmt_insttostringtagid_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_insttostringtagid_closed_0 "Lean.Fmt.instToStringTagId._closed_0" = {
        let x_1 = obj(p_l_nat_reprfast_boxed_0());
        x_1
    } }
}
