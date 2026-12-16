//! spec 002 FR30: `lean_expr_data`, lean.h's inline behind `Expr.data`, is a symbol for the code that
//! calls an extern by name. With zero C on another Lean version, the Lean package compiled from its
//! IR calls it (the v4.37 link failed on `undefined symbol: lean_expr_data`, Dec 15).

use slean_rt::lean::*;
use slean_rt_full as _;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

unsafe extern "C" {
    fn lean_expr_data(e: *mut lean_object) -> u64;
}

/// spec 002 FR30: the data of an `Expr` constructor is the first scalar after its object fields,
/// whatever their number (`Expr.bvar` has none, `Expr.app` two), through the safe function and its
/// C symbol alike.
#[test]
fn expr_data_reads_the_scalar_after_the_fields() {
    let bvar = lean_obj::Obj::new_ctor(0, [], 8)
        .u64(0, 0x1234_5678_9abc_def0)
        .finish();
    let app = lean_obj::Obj::new_ctor(5, [lean_obj::Obj::boxed(1), lean_obj::Obj::boxed(2)], 8)
        .u64(0, 42)
        .finish();
    assert_eq!(slean_rt_std::expr_data(&bvar), 0x1234_5678_9abc_def0);
    assert_eq!(slean_rt_std::expr_data(&app), 42);
    // SAFETY: fresh constructor objects with their fields and scalar set, passed borrowed (as
    // `Expr.data`'s `@&` argument), then freed.
    unsafe {
        let bvar = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_uint64(bvar, 0, 7);
        let app = lean_alloc_ctor(5, 2, 8);
        lean_ctor_set(app, 0, lean_box(1));
        lean_ctor_set(app, 1, lean_box(2));
        lean_ctor_set_uint64(app, 2 * 8, 99);
        assert_eq!(lean_expr_data(bvar), 7);
        assert_eq!(lean_expr_data(app), 99);
        lean_dec(bvar);
        lean_dec(app);
    }
}
