//! Std/Data/DHashMap/Internal/Defs.lean (Lean 4, Apache 2.0): `Raw₀.insert` (spec 002 FR29), the
//! bucket insertion of `Std.HashMap`'s port.

use crate::core_data::lean_std::data::hash_map::basic::{Inst, insert};
use lean_obj::Obj;
use lean_types::init::prelude::{BEq, Hashable};
use lean_types::lean_std::data::d_hash_map::raw_def::Raw;

/// `Std.DHashMap.Internal.Raw₀.insert m a b`: `(a, b)` in its bucket, replacing an equal key's
/// entry in place, else consed and the buckets doubled past three quarters full. (A `Raw₀` is its
/// `Raw`, the bucket count's proof erased.)
pub fn raw0_insert(beq: BEq<Obj>, hash: Hashable<Obj>, m: Obj, a: Obj, b: Obj) -> Obj {
    let m = Raw::<Obj, Obj>::from_obj(m);
    insert(
        &Inst {
            beq: &beq,
            hash: &hash,
        },
        m,
        a,
        b,
    )
    .into_obj()
}
