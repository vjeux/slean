//! Port of Lean v4.36.0's `src/Lean/Util/Profile.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API: `profileitIOUnsafe`, the `EIO` form of `profileit` (the runtime's
//! `lean_profileit` times the action).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::ExceptApi as _;
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::Options;

lean_obj::import! {
    /// `profileit category opts fn decl` (`@[extern "lean_profileit"]`).
    fn profileit(category: &LString, opts: &Options, f: Obj, decl: Name) -> Obj = "lean_profileit";
}

/// `profileitIOUnsafe category opts act decl`: `profileit` of the thunk running `act` (`unsafeEIO`:
/// its result or error as an `Except`), whose result is returned or thrown.
pub fn profileit_io_unsafe(
    category: &LString,
    opts: &Options,
    act: Obj,
    decl: Name,
) -> Result<Obj, Obj> {
    let thunk = Closure::from_fn_with(vec![act], 1, |caps, _unit| {
        type E = lean_types::init::prelude::Except<Obj, Obj>;
        let out = Closure::cast_ref(&caps[0]).apply(vec![Obj::boxed(0)]);
        match lean_obj::closure::decode_est_out(out) {
            Ok(a) => E::ok(a).into_obj(),
            Err(e) => E::error(e).into_obj(),
        }
    });
    let r = profileit(category, opts, thunk.into_obj(), decl);
    match lean_types::init::prelude::Except::<Obj, Obj>::cast_ref(&r).view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => Ok(a0.clone()),
        lean_types::init::prelude::ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!("Except: not an Except"),
    }
}
