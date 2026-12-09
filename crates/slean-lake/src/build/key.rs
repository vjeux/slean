//! Port of Lake's `Lake.Build.Key` (`src/lake/Lake/Build/Key.lean`): build keys' ordering, hash
//! and constructors. The printing (`toString`, `toSimpleString`, `PartialBuildKey.toString`), the
//! parser (`PartialBuildKey.parse`), the derived `Repr` and `DecidableEq`, the eliminators and the
//! instances are the original's (export!'s forwarders and aliases).
//!
//! `BuildKey` constructors: 0 `module m`, 1 `package p`, 2 `packageModule p m`,
//! 3 `packageTarget p t`, 4 `facet target f`. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{Obj, Value};
use lean_types::init::data::ord::basic::Ordering as LeanOrdering;
use lean_types::init::prelude::{Name, NameApi, NameView};
use std::cmp::Ordering;

/// A key's constructor object.
fn key<const N: usize>(tag: u8, fields: [Obj; N]) -> Obj {
    Obj::new_ctor(tag, fields, 0).finish()
}

/// A key's constructor index and fields.
fn parts(k: &Obj) -> (u8, &Obj, Option<&Obj>) {
    let c = k.ctor().expect("a BuildKey is a constructor");
    let second = (c.num_objs() > 1).then(|| c.field(1));
    (c.tag(), c.field(0), second)
}

fn name(o: &Obj) -> &Name {
    Name::cast_ref(o)
}

/// `Name.quickCmp` (`quickCmpImpl`): the same object, else the hashes, else `quickCmpAux`.
fn name_quick_cmp(a: &Name, b: &Name) -> Ordering {
    if a.ptr_eq(b) {
        return Ordering::Equal;
    }
    match a.hash().cmp(&b.hash()) {
        Ordering::Equal => name_quick_cmp_aux(a, b),
        o => o,
    }
}

/// `Name.quickCmpAux`: the last components (numbers before strings, numbers by value, strings by
/// their bytes), then the prefixes.
fn name_quick_cmp_aux(a: &Name, b: &Name) -> Ordering {
    let (o, pa, pb) = match (a.view(), b.view()) {
        (NameView::Anonymous, NameView::Anonymous) => return Ordering::Equal,
        (NameView::Anonymous, _) => return Ordering::Less,
        (_, NameView::Anonymous) => return Ordering::Greater,
        (NameView::Num { pre: pa, i: x }, NameView::Num { pre: pb, i: y }) => (x.cmp(y), pa, pb),
        (NameView::Num { .. }, NameView::Str { .. }) => return Ordering::Less,
        (NameView::Str { .. }, NameView::Num { .. }) => return Ordering::Greater,
        (NameView::Str { pre: pa, str: x }, NameView::Str { pre: pb, str: y }) => {
            (x.as_bytes().cmp(y.as_bytes()), pa, pb)
        }
    };
    match o {
        Ordering::Equal => name_quick_cmp_aux(pa, pb),
        o => o,
    }
}

/// The second field of a two-field constructor, as a name.
fn second(x: Option<&Obj>) -> &Name {
    name(x.expect("a two-field constructor"))
}

/// `BuildKey.quickCmp`, as in Lake's source: constructors in order, then their fields
/// (`packageModule` compares its module before its package).
fn quick_cmp(k: &Obj, k2: &Obj) -> Ordering {
    let ((t, a, b), (t2, a2, b2)) = (parts(k), parts(k2));
    match (t, t2) {
        (0, 0) | (1, 1) => name_quick_cmp(name(a), name(a2)),
        (2, 2) => {
            name_quick_cmp(second(b), second(b2)).then_with(|| name_quick_cmp(name(a), name(a2)))
        }
        (3, 3) => {
            name_quick_cmp(name(a), name(a2)).then_with(|| name_quick_cmp(second(b), second(b2)))
        }
        (4, 4) => quick_cmp(a, a2).then_with(|| name_quick_cmp(second(b), second(b2))),
        _ => t.cmp(&t2),
    }
}

/// `Lake.BuildKey.quickCmp`.
pub fn quick_cmp_port(k: &Obj, k2: &Obj) -> LeanOrdering {
    match quick_cmp(k, k2) {
        Ordering::Less => LeanOrdering::Lt,
        Ordering::Equal => LeanOrdering::Eq,
        Ordering::Greater => LeanOrdering::Gt,
    }
}

/// The derived `Hashable`: `mixHash` of the constructor index and each field's hash, in order.
fn hash(k: &Obj) -> u64 {
    let mix = slean_rt::hash::hash;
    let (t, a, b) = parts(k);
    let h = u64::from(t);
    match (t, b) {
        (4, Some(f)) => mix(mix(h, hash(a)), name(f).hash()),
        (_, Some(b)) => mix(mix(h, name(a).hash()), name(b).hash()),
        (_, None) => mix(h, name(a).hash()),
    }
}

/// `Lake.instHashableBuildKey.hash`.
pub fn hash_port(k: &Obj) -> u64 {
    hash(k)
}

/// `Lake.BuildKey.customTarget p t := .packageTarget p t`.
pub fn custom_target(p: Name, t: Name) -> Obj {
    key(3, [p.into_obj(), t.into_obj()])
}

/// `Lake.BuildKey.moduleFacet m f := .facet (.module m) f`.
pub fn module_facet(m: Name, f: Name) -> Obj {
    key(4, [key(0, [m.into_obj()]), f.into_obj()])
}

/// `Lake.BuildKey.packageFacet p f := .facet (.package p) f`.
pub fn package_facet(p: Name, f: Name) -> Obj {
    key(4, [key(1, [p.into_obj()]), f.into_obj()])
}

/// `Lake.BuildKey.packageModuleFacet p m f := .facet (.packageModule p m) f`.
pub fn package_module_facet(p: Name, m: Name, f: Name) -> Obj {
    key(4, [key(2, [p.into_obj(), m.into_obj()]), f.into_obj()])
}

/// `Lake.BuildKey.targetFacet p t f := .facet (.packageTarget p t) f`.
pub fn target_facet(p: Name, t: Name, f: Name) -> Obj {
    key(4, [key(3, [p.into_obj(), t.into_obj()]), f.into_obj()])
}

/// `Lake.PartialBuildKey.mk key := key`.
pub fn partial_mk(k: &Obj) -> Obj {
    k.clone()
}
