//! Temporary FFI glue of the `TacticM` layer (SAFETY.md tier 2, hand-written until IR's `import!`
//! generates it and elaborator core's `TermOps` on `&mut` handles replace it):
//! `Term.saveState` and `Term.SavedState.restore`.

use lean_obj::closure::decode_est_out;
use lean_obj::ffi::{from_raw, into_raw};
use lean_obj::monad::MonadHandle;
use lean_obj::{Obj, Value};
use lean_types::lean::elab::term::term_elab_m::TermSavedState;
use lean_types::lean::exception::Exception;
use lean_types::monad::TermM;
use slean_rt::lean::lean_object;

type O = *mut lean_object;

unsafe extern "C" {
    fn l_Lean_Elab_Term_saveState(c: O, s: O, mc: O, ms: O, cc: O, cs: O) -> O;
    fn l_Lean_Elab_Term_SavedState_restore(
        st: O,
        restore_info: u8,
        c: O,
        s: O,
        mc: O,
        ms: O,
        cc: O,
        cs: O,
    ) -> O;
}

/// Decodes a compiled `TermElabM` function's `EST.Out`.
fn result<T: Value>(r: Obj) -> Result<T, Exception> {
    decode_est_out(r)
        .map(T::from_obj)
        .map_err(Exception::from_obj)
}

/// `Term.saveState`.
pub fn term_save_state(m: &mut TermM<'_>) -> Result<TermSavedState, Exception> {
    let a = m.abi_args();
    let a = a.as_slice();
    // SAFETY: the compiled function borrows the handle's six slots (the term, meta and core
    // contexts and state cells, in compiled order) and returns an owned `EST.Out`.
    let r: Obj = unsafe {
        from_raw(l_Lean_Elab_Term_saveState(
            a[0], a[1], a[2], a[3], a[4], a[5],
        ))
    };
    result(r)
}

/// `Term.SavedState.restore s restoreInfo`.
pub fn term_restore(
    m: &mut TermM<'_>,
    s: TermSavedState,
    restore_info: bool,
) -> Result<(), Exception> {
    let a = m.abi_args();
    let a = a.as_slice();
    // SAFETY: the compiled function takes `s` owned, `restoreInfo` as a `uint8_t`, borrows the
    // handle's six slots and returns an owned `EST.Out`.
    let r: Obj = unsafe {
        from_raw(l_Lean_Elab_Term_SavedState_restore(
            into_raw(s),
            restore_info as u8,
            a[0],
            a[1],
            a[2],
            a[3],
            a[4],
            a[5],
        ))
    };
    result::<Obj>(r).map(drop)
}
