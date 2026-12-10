//! Compiler-generated helpers of Lake.Build's inductive types: constructor eliminators
//! (`ctorElim`, `<ctor>.elim`), `ofNat`, and the derived `DecidableEq` and `Ord` instances
//! (`Lake/Build/Job/Basic.lean`, `Lake/Build/Common.lean`, `Lake/Build/Key.lean`).

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;

/// An enumeration's `ctorElim` / `<ctor>.elim` (reduced): the continuation itself.
pub fn enum_elim(k: &Obj) -> Obj {
    k.clone()
}

/// An enumeration's `ctorElim motive ctorIdx t h k`: the continuation.
pub fn enum_ctor_elim(_idx: &Nat, _t: u8, k: &Obj) -> Obj {
    k.clone()
}

/// An enumeration's `<ctor>.elim motive t h k`: the continuation.
pub fn enum_ctor_case_elim(_t: u8, k: &Obj) -> Obj {
    k.clone()
}

/// `ofNat n` of an enumeration of `count` constructors: `n` itself, the last for larger `n`.
fn of_nat(n: &Nat, count: u8) -> u8 {
    n.to_u64()
        .map_or(count - 1, |v| v.min(u64::from(count - 1)) as u8)
}

/// `Lake.JobAction.ofNat n`.
pub fn job_action_of_nat(n: &Nat) -> u8 {
    of_nat(n, 6)
}

/// `Lake.OutputStatus.ofNat n`.
pub fn output_status_of_nat(n: &Nat) -> u8 {
    of_nat(n, 3)
}

/// A derived `DecidableEq` of an enumeration: equal constructor indices.
pub fn enum_dec_eq(x: u8, y: u8) -> bool {
    x == y
}

/// `Lake.instOrdJobAction.ord x y`: the constructor indices compared (`Ordering`: `lt` 0,
/// `eq` 1, `gt` 2).
pub fn job_action_ord(x: u8, y: u8) -> u8 {
    match x.cmp(&y) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

/// `Lake.SavedTrace.ctorElim t k` (reduced): `k` applied to an `ok` trace's data (tag 2), else
/// `k` itself.
pub fn saved_trace_elim(t: Obj, k: Obj) -> Obj {
    match t.ctor().filter(|c| c.tag() == 2) {
        Some(c) => Closure::cast_ref(&k).apply1(c.field(0).clone()),
        None => k,
    }
}

/// `Lake.SavedTrace.ctorElim motive ctorIdx t h k`.
pub fn saved_trace_ctor_elim(_idx: &Nat, t: Obj, k: Obj) -> Obj {
    saved_trace_elim(t, k)
}

/// `Lake.SavedTrace.<ctor>.elim motive t h k`.
pub fn saved_trace_case_elim(t: Obj, k: Obj) -> Obj {
    saved_trace_elim(t, k)
}

/// `Lake.BuildKey.ctorElim t k` (reduced): `k` applied to the constructor's fields (one for
/// `module` and `package`, two for the others).
pub fn build_key_elim(t: Obj, k: Obj) -> Obj {
    let c = t.ctor().expect("a BuildKey");
    match c.tag() {
        2..=4 => Closure::cast_ref(&k).apply2(c.field(0).clone(), c.field(1).clone()),
        _ => Closure::cast_ref(&k).apply1(c.field(0).clone()),
    }
}

/// `Lake.BuildKey.ctorElim motive ctorIdx t h k`.
pub fn build_key_ctor_elim(_idx: &Nat, t: Obj, k: Obj) -> Obj {
    build_key_elim(t, k)
}

/// `Lake.BuildKey.<ctor>.elim motive t h k`.
pub fn build_key_case_elim(t: Obj, k: Obj) -> Obj {
    build_key_elim(t, k)
}

fn name_eq(a: &Obj, b: &Obj) -> bool {
    lean_calls::init::prelude::name_beq(Name::cast_ref(a), Name::cast_ref(b))
}

/// `Lake.instDecidableEqBuildKey.decEq x y`: the same constructor with equal fields (the facet
/// key's target compared recursively).
pub fn build_key_dec_eq(x: &Obj, y: &Obj) -> bool {
    let (a, b) = (x.ctor().expect("a BuildKey"), y.ctor().expect("a BuildKey"));
    if a.tag() != b.tag() {
        return false;
    }
    match a.tag() {
        0 | 1 => name_eq(a.field(0), b.field(0)),
        2 | 3 => name_eq(a.field(0), b.field(0)) && name_eq(a.field(1), b.field(1)),
        _ => build_key_dec_eq(a.field(0), b.field(0)) && name_eq(a.field(1), b.field(1)),
    }
}

/// `Lake.BuildInfo.ctorElim t k` (reduced): `k` applied to a target's package and name (tag 0)
/// or a facet's target, kind, data and facet name.
pub fn build_info_elim(t: Obj, k: Obj) -> Obj {
    let c = t.ctor().expect("a BuildInfo");
    let f: Vec<Obj> = (0..if c.tag() == 0 { 2 } else { 4 })
        .map(|i| c.field(i).clone())
        .collect();
    Closure::cast_ref(&k).apply(f)
}

/// `Lake.BuildInfo.ctorElim motive ctorIdx t h k`.
pub fn build_info_ctor_elim(_idx: &Nat, t: Obj, k: Obj) -> Obj {
    build_info_elim(t, k)
}

/// `Lake.BuildInfo.<ctor>.elim motive t h k`.
pub fn build_info_case_elim(t: Obj, k: Obj) -> Obj {
    build_info_elim(t, k)
}

/// `Lake.Package.key self`: `BuildKey.package self.keyName`.
pub fn package_key(p: &Obj) -> Obj {
    Obj::new_ctor(1, [p.ctor().expect("a Package").field(2).clone()], 0).finish()
}

/// `Lake.Package.targetKey target self`: `BuildKey.packageTarget self.keyName target`.
pub fn package_target_key(target: Name, p: &Obj) -> Obj {
    Obj::new_ctor(
        3,
        [
            p.ctor().expect("a Package").field(2).clone(),
            target.into_obj(),
        ],
        0,
    )
    .finish()
}
