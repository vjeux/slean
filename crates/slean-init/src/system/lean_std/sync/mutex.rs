//! `Std.Sync.Mutex` (src/Std/Sync/Mutex.lean). The base mutex and condition variable primitives
//! are the runtime's (`@[extern]`).

use lean_obj::Obj;
use lean_types::lean_std::sync::mutex::{Mutex, MutexApi as _};

/// `Std.Mutex.new a` (BaseIO): a reference holding `a`, with a fresh base mutex.
#[lean_obj::lean_export("Std.Mutex.new", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn mutex_new(a: Obj) -> Mutex<Obj> {
    let r = lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(a);
    let m = lean_types::externs::lean_std::sync::mutex::base_mutex_new();
    Mutex::mk(r.into_obj(), m)
}

/// `Std.instCoeOutRecursiveMutexBaseRecursiveMutex`'s function: the recursive mutex's base mutex
/// (its second field).
#[lean_obj::lean_export("Std.instCoeOutRecursiveMutexBaseRecursiveMutex._redArg._lam_0", boxed)]
pub fn recursive_mutex_base(m: &Obj) -> Obj {
    m.ctor().expect("a RecursiveMutex").field(1).clone()
}

/// `Std.instCoeOutSharedMutexBaseSharedMutex`'s function: the shared mutex's base mutex (its
/// second field).
#[lean_obj::lean_export("Std.instCoeOutSharedMutexBaseSharedMutex._redArg._lam_0", boxed)]
pub fn shared_mutex_base(m: &Obj) -> Obj {
    m.ctor().expect("a SharedMutex").field(1).clone()
}
