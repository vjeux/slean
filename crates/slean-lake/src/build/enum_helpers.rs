//! Compiler-generated helpers of Lake.Build's inductive types: constructor eliminators
//! (`ctorElim`, `<ctor>.elim`), `ofNat`, and the derived `DecidableEq` and `Ord` instances
//! (`Lake/Build/Job/Basic.lean`, `Lake/Build/Common.lean`, `Lake/Build/Key.lean`).

use lean_obj::{Nat, Obj};
use lean_types::init::prelude::Name;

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
