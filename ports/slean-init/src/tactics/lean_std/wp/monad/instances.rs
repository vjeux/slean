//! Std/WP/Monad/Instances.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016, spec 035 FR10).

use lean_obj::Obj;

/// `WP.mk`, the `MonadicWP` instances' value: its two fields are proofs, erased to `box(0)`.
fn wp_mk() -> Obj {
    lean_obj::cst::ctor(0, [lean_obj::cst::boxed(0), lean_obj::cst::boxed(0)], 0).finish()
}

/// `instance : MonadicWP Id Prop EStack.end`'s compiler-made `_lam_0`: its `WP`.
#[lean_obj::lean_export("Std.WP.instMonadicWPIdPropEStackEnd._lam_0", erased = [0])]
pub fn inst_monadic_wp_id_prop_estack_end_lam_0() -> Obj {
    wp_mk()
}

/// `instance : MonadicWP Option Prop (∀ _ : Unit, …)`'s compiler-made `_lam_0`: its `WP`.
#[lean_obj::lean_export("Std.WP.instMonadicWPOptionPropForallUnit._lam_0", erased = [0])]
pub fn inst_monadic_wp_option_prop_forall_unit_lam_0() -> Obj {
    wp_mk()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_std_wp_instmonadicwpidpropestackend_lam_0_0() -> lean_obj::closure::Closure = "l_Std_WP_instMonadicWPIdPropEStackEnd___lam__0" / 1;
        pap fn p_l_std_wp_instmonadicwpoptionpropforallunit_lam_0_0() -> lean_obj::closure::Closure = "l_Std_WP_instMonadicWPOptionPropForallUnit___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.WP.instMonadicWPIdPropEStackEnd", module = "Std.WP.Monad.Instances")] pub c_l_std_wp_instmonadicwpidpropestackend "Std.WP.instMonadicWPIdPropEStackEnd" = {
        let x_1 = c_l_std_wp_instmonadicwpidpropestackend_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_instmonadicwpidpropestackend_closed_0 "Std.WP.instMonadicWPIdPropEStackEnd._closed_0" = {
        let x_1 = obj(p_l_std_wp_instmonadicwpidpropestackend_lam_0_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.WP.instMonadicWPOptionPropForallUnit", module = "Std.WP.Monad.Instances")] pub c_l_std_wp_instmonadicwpoptionpropforallunit "Std.WP.instMonadicWPOptionPropForallUnit" = {
        let x_1 = c_l_std_wp_instmonadicwpoptionpropforallunit_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_instmonadicwpoptionpropforallunit_closed_0 "Std.WP.instMonadicWPOptionPropForallUnit._closed_0" = {
        let x_1 = obj(p_l_std_wp_instmonadicwpoptionpropforallunit_lam_0_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.WP.Id.instWPMonad", module = "Std.WP.Monad.Instances")] pub c_l_std_wp_id_instwpmonad "Std.WP.Id.instWPMonad" = {
        let x_1 = c_l_std_wp_instmonadicwpidpropestackend_closed_0();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.WP.Option.instWPMonad", module = "Std.WP.Monad.Instances")] pub c_l_std_wp_option_instwpmonad "Std.WP.Option.instWPMonad" = {
        let x_1 = c_l_std_wp_instmonadicwpoptionpropforallunit_closed_0();
        x_1
    } }
}
