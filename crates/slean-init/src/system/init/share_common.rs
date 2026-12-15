//! `Init.ShareCommon` (src/Init/ShareCommon.lean). The sharing primitives (`State.shareCommon`,
//! `shareCommon'`) are the runtime's (`@[extern]`).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `ShareCommon.mkStateImpl σ` (unsafe): `σ.get.mkState ()`, the fresh map and set of the factory
/// (a `StateFactoryImpl`, whose first object field is `mkState`).
pub fn mk_state_impl(factory: Obj) -> Obj {
    let mk_state = factory.ctor().expect("a StateFactoryImpl").field(0).clone();
    Closure::from_obj(mk_state).apply1(Obj::boxed(0))
}
