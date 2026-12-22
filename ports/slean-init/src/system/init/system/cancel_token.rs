//! `Init.System.CancelToken` (src/Init/System/CancelToken.lean): a promise resolved when the
//! token is set, and a flag read without waiting.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::system::cancel_token::{CancelToken, CancelTokenApi as _};
use lean_types::init::system::st::Ref;

/// The token's flag (`setRef : IO.Ref Bool`).
fn set_ref(tk: &CancelToken) -> &Ref<Obj, Obj> {
    Ref::cast_ref(tk.set_ref())
}

/// `f`, which reads or sets a token's flag: whether its work is wanted any more is no state of the
/// file's, which a command that asks would depend on (spec 043 FR19).
fn flag(f: impl FnOnce() -> Obj) -> Obj {
    slean_rt::task_reads::by_ports(f)
}

/// `IO.CancelToken.new` (BaseIO): a fresh promise and a reference holding `false`.
#[lean_obj::lean_export("IO.CancelToken.new", world, boxed)]
pub fn new() -> CancelToken {
    let promise = lean_types::externs::init::system::promise::new::<Obj>();
    let set_ref = lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(Obj::boxed(0));
    CancelToken::mk(promise, set_ref.into_obj())
}

/// `IO.CancelToken.set tk` (BaseIO): resolves the promise *before* setting the flag, so that
/// `isSet = true` implies that the callbacks chained synchronously on it have run.
#[lean_obj::lean_export("IO.CancelToken.set", world, boxed)]
pub fn set(tk: &CancelToken) {
    drop(lean_types::externs::init::system::promise::resolve(
        Obj::boxed(0),
        tk.promise(),
    ));
    drop(flag(|| {
        lean_types::externs::init::system::st::r_ref_swap(set_ref(tk), Obj::boxed(1))
    }));
}

/// `IO.CancelToken.isSet tk` (BaseIO).
#[lean_obj::lean_export("IO.CancelToken.isSet", world, boxed)]
pub fn is_set(tk: &CancelToken) -> bool {
    flag(|| lean_types::externs::init::system::st::r_ref_get_(set_ref(tk))).unbox() == Some(1)
}

/// `IO.CancelToken.onSet tk action` (BaseIO): `action` chained synchronously on the promise's
/// optional result, so that it runs inline in `set` (or when the token is dropped), at once if the
/// token is already set.
#[lean_obj::lean_export("IO.CancelToken.onSet", world, boxed)]
pub fn on_set(tk: &CancelToken, action: Obj) {
    let k = Closure::from_fn_with(vec![action], 2, |caps, _args| {
        // `fun _ => action`, run in `BaseIO` (its world argument)
        Closure::from_obj(caps[0].take()).into_apply1(Obj::boxed(0))
    });
    let task = lean_types::externs::init::system::promise::result_q(tk.promise());
    drop(crate::system::init::system::io::base_io_chain_task(
        ::lean_obj::retype(task),
        k.into_obj(),
        Nat::small(0),
        true,
    ));
}

/// `isSetExport` (private, `@[export lean_io_cancel_token_is_set]`): `isSet`, for the runtime.
#[lean_obj::lean_export(
    "_private.Init.System.CancelToken.0.IO.CancelToken.isSetExport",
    symbol = "lean_io_cancel_token_is_set",
    world,
    boxed
)]
pub fn is_set_export(tk: CancelToken) -> bool {
    is_set(&tk)
}
