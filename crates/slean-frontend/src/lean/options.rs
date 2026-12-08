//! `Lean.Option.register` for a `Bool` option (Lean v4.36.0's `src/Lean/Data/Options.lean`,
//! Copyright Microsoft Corporation, Apache 2.0), as the compiler specializes it in each module
//! with a `register_builtin_option ... : Bool`.

use slean_leanobj::compiled::{O, alloc, build, take_some};
use slean_rt::lean::*;

unsafe extern "C" {
    fn lean_register_option(name: O, decl: O) -> O;
}

/// `Option.register name decl ref` (an `IO (Lean.Option Bool)`): `name` and `decl_ref` owned,
/// `decl` (`{ defValue, descr, deprecation? }`) borrowed.
pub(crate) unsafe fn register_bool_option(name: O, decl: O, decl_ref: O) -> O {
    unsafe {
        let def = lean_ctor_get(decl, 0);
        let descr = lean_ctor_get(decl, 1);
        let deprecation = lean_ctor_get(decl, 2);
        // `DataValue.ofBool defValue`.
        let value = lean_alloc_ctor(1, 0, 1);
        lean_ctor_set_uint8(value, 0, lean_unbox(def) as u8);
        lean_inc(deprecation);
        lean_inc_ref(descr);
        lean_inc_n(name, 2);
        let od = alloc(0, &[name, decl_ref, value, descr, deprecation]);
        let r = lean_register_option(name, od);
        if lean_obj_tag(r) == 0 {
            let (cell, _) = take_some::<1>(r, [false]);
            lean_inc(def);
            build(cell, 0, &[alloc(0, &[name, def])])
        } else {
            lean_dec(name);
            let (cell, [e]) = take_some::<1>(r, [true]);
            build(cell, 1, &[e])
        }
    }
}
