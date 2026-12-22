//! Compiler-generated helpers of Lake.Build's inductive types: constructor eliminators
//! (`ctorElim`, `<ctor>.elim`), `ofNat`, and the derived `DecidableEq` and `Ord` instances
//! (`Lake/Build/Job/Basic.lean`, `Lake/Build/Common.lean`, `Lake/Build/Key.lean`).

use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;

/// `ofNat n` of an enumeration of `count` constructors: `n` itself, the last for larger `n`.
fn of_nat(n: &Nat, count: u8) -> u8 {
    n.to_u64()
        .map_or(count - 1, |v| v.min(u64::from(count - 1)) as u8)
}

/// `Lake.JobAction.ofNat n`.
#[lean_obj::lean_export("Lake.JobAction.ofNat", boxed)]
pub fn job_action_of_nat(n: &Nat) -> u8 {
    of_nat(n, 6)
}

/// `Lake.OutputStatus.ofNat n`.
#[lean_obj::lean_export("Lake.OutputStatus.ofNat", boxed)]
pub fn output_status_of_nat(n: &Nat) -> u8 {
    of_nat(n, 3)
}

/// A derived `DecidableEq` of an enumeration: equal constructor indices.
#[lean_obj::lean_export("Lake.instDecidableEqOutputStatus", boxed)]
#[lean_obj::lean_export("Lake.instDecidableEqJobAction", boxed)]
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

fn name_eq(a: &Obj, b: &Obj) -> bool {
    lean_types::externs::init::prelude::name_beq(Name::cast_ref(a), Name::cast_ref(b))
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

/// `Lake.Package.key self`: `BuildKey.package self.keyName`.
#[lean_obj::lean_export("Lake.Package.key", boxed)]
pub fn package_key(p: &Obj) -> Obj {
    Obj::new_ctor(1, [p.ctor().expect("a Package").field(2).clone()], 0).finish()
}

/// `Lake.Package.targetKey target self`: `BuildKey.packageTarget self.keyName target`.
#[lean_obj::lean_export("Lake.Package.targetKey", boxed)]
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

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "enum_helpers/derived.rs"]
pub mod derived;
