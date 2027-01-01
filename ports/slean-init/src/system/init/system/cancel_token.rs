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

/// `IO.CancelToken.new` (BaseIO), for slean's own code: the work that it's for is asked whether it's still wanted by this alone ([`is_set_by_lean`]).
pub fn new() -> CancelToken {
    let token = new_by_lean();
    lean_obj::containers::is_for_a_token_of_sleans(token.promise().as_obj());
    token
}

/// `IO.CancelToken.new` as Lean code calls it: a fresh promise and a reference holding `false`.
#[lean_obj::lean_export("IO.CancelToken.new", world, boxed)]
pub fn new_by_lean() -> CancelToken {
    let promise = lean_types::externs::init::system::promise::new::<Obj>();
    let set_ref = lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(Obj::boxed(0));
    CancelToken::mk(promise, set_ref.into_obj())
}

/// `IO.CancelToken.set tk` (BaseIO): resolves the promise *before* setting the flag, so that
/// `isSet = true` implies that the callbacks chained synchronously on it have run. This is slean's own code's, which
/// ends work that nobody waits for: that's no state of the file, which a command that asks would depend on (spec 043
/// FR19).
pub fn set(tk: &CancelToken) {
    lean_types::externs::init::system::promise::resolve(Obj::boxed(0), tk.promise());
    slean_rt::task_reads::by_ports(|| set_flag(tk));
}

fn set_flag(tk: &CancelToken) {
    drop(lean_types::externs::init::system::st::r_ref_swap(
        set_ref(tk),
        Obj::boxed(1),
    ));
}

lean_obj::import! {
    /// `IO.Promise.resolve` as Lean code calls it.
    fn resolve(value: Obj, promise: &lean_types::init::system::promise::Promise<Obj>) -> Obj = "lean_io_promise_resolve";
}

/// `IO.CancelToken.set tk` as Lean code calls it: a token that it keeps is a state like any other's (spec 043 FR19).
#[lean_obj::lean_export("IO.CancelToken.set", world, boxed)]
pub fn set_by_lean(tk: &CancelToken) {
    resolve(Obj::boxed(0), tk.promise());
    set_flag(tk);
}

/// `IO.CancelToken.isSet tk` (BaseIO), for slean's own code.
pub fn is_set(tk: &CancelToken) -> bool {
    slean_rt::wanted::is_set(tk.as_obj())
}

/// `IO.CancelToken.isSet tk` as Lean code calls it ([`set_by_lean`]). `Core.checkInterrupted` is a part of whatever calls it, so a program's tactics ask that at their steps, of the token that slean's own code has
/// made for them: that's a read like any other, but nobody who does it waits for somebody to set it (spec 043 FR39).
#[lean_obj::lean_export("IO.CancelToken.isSet", world, boxed)]
pub fn is_set_by_lean(tk: &CancelToken) -> bool {
    if lean_obj::containers::is_of_a_token_of_sleans(tk.promise().as_obj()) {
        lean_obj::containers::asks_a_token(tk.set_ref());
        return is_set(tk);
    }
    slean_rt::observe::looks_or_sleeps();
    lean_types::externs::init::system::st::r_ref_get_(set_ref(tk)).unbox() == Some(1)
}

/// `IO.CancelToken.onSet tk action` (BaseIO): `action` chained synchronously on the promise's
/// optional result, so that it runs inline in `set` (or when the token is dropped), at once if the
/// token is already set.
#[lean_obj::lean_export("IO.CancelToken.onSet", world, boxed, reads = threads)]
pub fn on_set(tk: &CancelToken, action: Obj) {
    let k = Closure::from_fn_with(vec![action], 2, |caps, _args| {
        // `fun _ => action`, run in `BaseIO` (its world argument)
        Closure::from_obj(caps[0].take()).into_apply1(Obj::boxed(0))
    });
    let task = lean_types::externs::init::system::promise::result_q(tk.promise());
    crate::system::init::system::io::base_io_chain_task(
        ::lean_obj::retype(task),
        k.into_obj(),
        Nat::small(0),
        true,
    );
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
