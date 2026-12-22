//! Startup code of `Lean.Meta.Tactic.Simp.SimpTheorems`
//! (`src/Lean/Meta/Tactic/Simp/SimpTheorems.lean`): its `register_builtin_option` blocks'
//! `initFn`s (each registers the option and returns it; `ref := decl_name%`, the option's
//! `Lean.Meta.…` constant) and `simpExtensionMapRef`'s. Ported by compiler-ir for elaborator core
//! (the coordinator's startup work).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Option as LeanOption;

macro_rules! meta_bool_options {
    ($($(#[$init_lean:meta])* $init:ident = $name:literal, $def:literal, $descr:literal;)*) => {$(
        #[doc = concat!("`register_builtin_option ", $name, " : Bool` (`namespace Lean.Meta`).")]
        $(#[$init_lean])* pub fn $init() -> Result<LeanOption<Obj>, IoError> {
            let parts: Vec<&str> = $name.split('.').collect();
            let mut r = vec!["Lean", "Meta"];
            r.extend_from_slice(&parts);
            crate::data::data::options::register_builtin_bool_option(
                crate::core::rt::names::name(&parts),
                $def,
                $descr,
                crate::core::rt::names::name(&r),
            )
        }
    )*};
}

meta_bool_options! {
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.SimpTheorems.838478111._hygCtx._hyg.4", io, boxed)] init_fn_backward_dsimp_use_def_eq_attr = "backward.dsimp.useDefEqAttr", true,
        "Use `defeq` attribute rather than checking theorem body to decide whether a theorem can be used in `dsimp` or with `implicitDefEqProofs`.";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.SimpTheorems.1566985679._hygCtx._hyg.4", io, boxed)] init_fn_debug_tactic_simp_check_def_eq_attr = "debug.tactic.simp.checkDefEqAttr", false,
        "If true, whenever `dsimp` fails to apply a rewrite rule because it is not marked as `defeq`, check whether it would have been considered as a rfl theorem before the introduction of the `defeq` attribute, and warn if it was. Note that this is a costly check.";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.SimpTheorems.3342137799._hygCtx._hyg.4", io, boxed)] init_fn_warning_simp_var_head = "warning.simp.varHead", true,
        "If true, warns when the head symbol of the left-hand side of a `@[simp]` theorem is a variable. Such lemmas are tried on every simp step, which can be slow.";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.SimpTheorems.1130199362._hygCtx._hyg.4", io, boxed)] init_fn_warning_simp_other_head = "warning.simp.otherHead", true,
        "If true, warns when the left-hand side of a `@[simp]` theorem is headed by a `.other` key in the discrimination tree (e.g. a lambda expression). Such lemmas can cause slowdowns.";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.SimpTheorems.4199954707._hygCtx._hyg.4", io, boxed)] init_fn_simp_rfl_check_transparency = "simp.rfl.checkTransparency", false,
        "if true, Lean generates a warning if the left and right-hand sides of the `[simp]` equation are not definitionally equal at the restricted transparency level used by `simp` ";
}

/// `builtin_initialize simpExtensionMapRef : IO.Ref SimpExtensionMap ← IO.mkRef {}`: its `initFn`
/// (`{}` is `emptyWithCapacity 8`, 16 buckets).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.SimpTheorems.2970893097._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_simp_extension_map_ref() -> Result<Obj, IoError> {
    let empty = slean_rt::containers::hash_map::raw::empty(8);
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(empty)
        .as_obj()
        .clone())
}
