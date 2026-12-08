//! Port of Lake's `Lake.Util.Opaque` (`src/lake/Lake/Util/Opaque.lean`): opaque values (an
//! identity at runtime). Lake code is not under a heartbeat budget.

use slean_leanobj::port;
use slean_rt::lean::*;

type Obj = *mut lean_object;

// ---- Lake.Util.Opaque --------------------------------------------------------------------------

pub mod opaque {
    use super::*;

    const MODULE: &str = "Lake.Util.Opaque";

    // `POpaque.mk`, `Opaque.mk`, `POpaque.cast`, `castTo`: `unsafeCast`, the value itself. The
    // full and reduced forms borrow it; the boxed forms own it.
    macro_rules! identities {
        ($(($full:ident, $full_boxed:ident, $red:ident, $red_boxed:ident)),* $(,)?) => {
            $(
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $full(_ty: Obj, a: Obj) -> Obj {
                    unsafe { lean_inc(a) };
                    a
                }
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $full_boxed(_ty: Obj, a: Obj) -> Obj {
                    a
                }
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $red(a: Obj) -> Obj {
                    unsafe { lean_inc(a) };
                    a
                }
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $red_boxed(a: Obj) -> Obj {
                    a
                }
            )*
            fn identity_entry_points() -> Vec<*const ()> {
                vec![$($full as *const (), $full_boxed as *const (), $red as *const (), $red_boxed as *const ()),*]
            }
        };
    }

    identities!(
        (
            l_Lake_POpaque_mk,
            l_Lake_POpaque_mk___boxed,
            l_Lake_POpaque_mk___redArg,
            l_Lake_POpaque_mk___redArg___boxed
        ),
        (
            l_Lake_Opaque_mk,
            l_Lake_Opaque_mk___boxed,
            l_Lake_Opaque_mk___redArg,
            l_Lake_Opaque_mk___redArg___boxed
        ),
        (
            l_Lake_POpaque_cast,
            l_Lake_POpaque_cast___boxed,
            l_Lake_POpaque_cast___redArg,
            l_Lake_POpaque_cast___redArg___boxed
        ),
        (
            l_Lake_POpaque_castTo,
            l_Lake_POpaque_castTo___boxed,
            l_Lake_POpaque_castTo___redArg,
            l_Lake_POpaque_castTo___redArg___boxed
        ),
    );

    /// `POpaque.nonemptyType` (private, `opaque`): Lean's runtime initializer sets it to
    /// `lean_box(0)`, the value of every erased proof or type, so it starts as that scalar here.
    #[unsafe(no_mangle)]
    pub static mut l___private_Lake_Util_Opaque_0__Lake_POpaque_nonemptyType: Obj =
        std::ptr::without_provenance_mut(1);

    slean_leanobj::module_init! {
        module: MODULE,
        names: runtime_initialize_Lake_Util_Opaque, meta_initialize_Lake_Util_Opaque, initialize_Lake_Util_Opaque;
        imports: [
            Init_Prelude: runtime_initialize_Init_Prelude, initialize_Init_Prelude,
            Init_Tactics: runtime_initialize_Init_Tactics, initialize_Init_Tactics,
        ];
        globals: [l___private_Lake_Util_Opaque_0__Lake_POpaque_nonemptyType];
        aliases: [];
        runtime: |_| {
            port::without_heartbeat_budget(MODULE);
            None
        };
        meta: |_| None;
    }

    pub fn entry_points() -> Vec<*const ()> {
        let mut v = identity_entry_points();
        v.extend([
            &raw const l___private_Lake_Util_Opaque_0__Lake_POpaque_nonemptyType as *const (),
            runtime_initialize_Lake_Util_Opaque as *const (),
            meta_initialize_Lake_Util_Opaque as *const (),
            initialize_Lake_Util_Opaque as *const (),
        ]);
        v
    }
}

/// Every entry point of the ported module.
pub fn entry_points() -> Vec<*const ()> {
    opaque::entry_points()
}
