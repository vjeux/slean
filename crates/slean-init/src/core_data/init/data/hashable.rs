//! Init/Data/Hashable.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{LeanLazy, Nat, Value};
use lean_types::init::prelude::{Hashable, HashableApi};
use lean_types::{Boxed, BoxedApi};

static INST_HASHABLE_NAT: LeanLazy<Hashable<Nat>> = LeanLazy::new(|| {
    let f = Closure::from_fn(1, |mut args| {
        let n = Nat::from_obj(args.remove(0));
        // `UInt64.ofNat n`: `n` modulo 2^64
        let h = n
            .to_u64()
            .unwrap_or_else(|| n.limbs().and_then(|l| l.first().copied()).unwrap_or(0));
        Boxed::new(h).into_obj()
    });
    Hashable::mk(f.into_obj())
});

/// `instHashableNat`: `hash n := UInt64.ofNat n`.
pub fn inst_hashable_nat() -> Hashable<Nat> {
    INST_HASHABLE_NAT.get().clone()
}
