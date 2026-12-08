//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/CastLike.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the cast-like functions grind's solvers introduce
//! (`Grind.Ring.OfSemiring.toQ`, `Grind.IntModule.OfNatModule.toQ`, `NatCast.natCast`,
//! `IntCast.intCast`).

use crate::util::persistent_name;
use slean_leanobj::port;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Tactic.Grind.CastLike";

type FnBool1 = unsafe extern "C" fn(*mut lean_object) -> u8;

/// The cast-like declarations' names, in the order `isCastLikeDeclName` compares them; made
/// persistent by the runtime initializer (the compiled module has static closed terms).
static mut CAST_LIKE: [*mut lean_object; 4] = [std::ptr::null_mut(); 4];

/// `isCastLikeDeclName (declName : Name) : Bool`.
fn is_cast_like_decl_name(decl_name: *mut lean_object) -> u8 {
    unsafe {
        let names = &*(&raw const CAST_LIKE);
        u8::from(names.iter().any(|&n| lean_name_eq(decl_name, n) != 0))
    }
}

/// `isCastLikeFn (f : Expr) : Bool`: `f` is a constant whose name is cast-like.
fn is_cast_like_fn(f: *mut lean_object) -> u8 {
    unsafe {
        // `Expr.const declName us` is constructor 4.
        if lean_obj_tag(f) == 4 {
            is_cast_like_decl_name(lean_ctor_get(f, 0))
        } else {
            0
        }
    }
}

/// `isCastLikeApp (e : Expr) : Bool`: `isCastLikeFn e.getAppFn`.
fn is_cast_like_app(e: *mut lean_object) -> u8 {
    unsafe {
        let mut f = e;
        // `Expr.app f a` is constructor 5.
        while lean_obj_tag(f) == 5 {
            f = lean_ctor_get(f, 0);
        }
        is_cast_like_fn(f)
    }
}

macro_rules! predicate {
    ($name:ident, $boxed:ident, $lean:literal, $body:ident) => {
        #[doc = concat!("`", $lean, "`: borrowed.")]
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(x: *mut lean_object) -> u8 {
            if !port::enabled(MODULE) {
                return unsafe { port::original::<FnBool1>(stringify!($name))(x) };
            }
            port::scalar(
                MODULE,
                $lean,
                &[],
                || $body(x),
                || unsafe { port::original::<FnBool1>(stringify!($name))(x) },
            )
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(x: *mut lean_object) -> *mut lean_object {
            unsafe {
                let r = $name(x);
                lean_dec(x);
                lean_box(r as usize)
            }
        }
    };
}

predicate!(
    l_Lean_Meta_Grind_isCastLikeDeclName,
    l_Lean_Meta_Grind_isCastLikeDeclName___boxed,
    "Lean.Meta.Grind.isCastLikeDeclName",
    is_cast_like_decl_name
);
predicate!(
    l_Lean_Meta_Grind_isCastLikeFn,
    l_Lean_Meta_Grind_isCastLikeFn___boxed,
    "Lean.Meta.Grind.isCastLikeFn",
    is_cast_like_fn
);
predicate!(
    l_Lean_Meta_Grind_isCastLikeApp,
    l_Lean_Meta_Grind_isCastLikeApp___boxed,
    "Lean.Meta.Grind.isCastLikeApp",
    is_cast_like_app
);

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_CastLike, meta_initialize_Lean_Meta_Tactic_Grind_CastLike, initialize_Lean_Meta_Tactic_Grind_CastLike;
    imports: [
        Lean_Expr: runtime_initialize_Lean_Expr, initialize_Lean_Expr,
        Init_Grind_Ring_Envelope: runtime_initialize_Init_Grind_Ring_Envelope, initialize_Init_Grind_Ring_Envelope,
        Init_Grind_Module_Envelope: runtime_initialize_Init_Grind_Module_Envelope, initialize_Init_Grind_Module_Envelope,
    ];
    globals: [];
    aliases: [];
    runtime: |_| unsafe {
        CAST_LIKE = [
            persistent_name(&["Lean", "Grind", "Ring", "OfSemiring", "toQ"]),
            persistent_name(&["Lean", "Grind", "IntModule", "OfNatModule", "toQ"]),
            persistent_name(&["NatCast", "natCast"]),
            persistent_name(&["IntCast", "intCast"]),
        ];
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Grind_isCastLikeDeclName as *const (),
        l_Lean_Meta_Grind_isCastLikeDeclName___boxed as *const (),
        l_Lean_Meta_Grind_isCastLikeFn as *const (),
        l_Lean_Meta_Grind_isCastLikeFn___boxed as *const (),
        l_Lean_Meta_Grind_isCastLikeApp as *const (),
        l_Lean_Meta_Grind_isCastLikeApp___boxed as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_CastLike as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_CastLike as *const (),
        initialize_Lean_Meta_Tactic_Grind_CastLike as *const (),
    ]
}
