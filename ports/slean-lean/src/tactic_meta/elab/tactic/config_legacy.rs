//! Port of Lean v4.37.0's `Lean.Elab.Tactic.Config` (Lean/Elab/Tactic/Config.lean): the legacy
//! `declare_config_elab_legacy` and `declare_command_config_elab_legacy` macros and their
//! `mkConfigElaborator`, which expand to the three declarations of a configuration elaborator
//! (`evalUnsafe`, the `eval` it implements, and the elaborator). The quotations' trees are
//! transcribed node by node (the identifiers hygienic in the macro's scope, with the
//! declarations and namespaces Lean's quotation pre-resolved them to); `{ : $type }` is built at
//! the type's reference (`withRef type`) and shared by its three occurrences.

/// The compiled `MacroM` signatures (the context borrowed, the state owned, an
/// `EStateM.Result` back) over the functions above.
pub mod exports {}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.commandConfigElab", module = "Lean.Elab.Tactic.Config")] pub c_l_lean_elab_tactic_commandconfigelab "Lean.Elab.Tactic.commandConfigElab" = {
        let v427_x_1 = c_l_lean_elab_tactic_configelab_closed_13();
        let v426_x_1 = c_l_lean_elab_tactic_configelab_closed_13();
        let v424_x_1 = s("declare_command_config_elab_legacy");
        let v425_x_1 = ctor(5, [v424_x_1.clone()], 0).finish();
        let v425_x_2 = c_l_lean_elab_tactic_configelab_closed_9();
        let v425_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v426_x_2 = ctor(2, [v425_x_3.clone(), v425_x_2.clone(), v425_x_1.clone()], 0).finish();
        let v426_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v427_x_2 = ctor(2, [v426_x_3.clone(), v426_x_2.clone(), v426_x_1.clone()], 0).finish();
        let v427_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v428_x_1 = ctor(2, [v427_x_3.clone(), v427_x_2.clone(), v427_x_1.clone()], 0).finish();
        let v428_x_2 = nat(1022);
        let v422_x_1 = s("commandConfigElab");
        let v422_x_2 = c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_2();
        let v422_x_3 = c_l_private_init_data_array_basic_0_array_forin_x27unsafe_loop_at_00lean_elab_tactic_elabconfig_spec_4_lam_2_closed_8();
        let v422_x_4 = c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_0();
        let v428_x_3 = f_l_lean_name_mkstr4(v422_x_4.clone(), v422_x_3.clone(), v422_x_2.clone(), v422_x_1.clone());
        ctor(3, [v428_x_3.clone(), v428_x_2.clone(), v428_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.configElab", module = "Lean.Elab.Tactic.Config")] pub c_l_lean_elab_tactic_configelab "Lean.Elab.Tactic.configElab" = {
        let v435_x_1 = c_l_lean_elab_tactic_configelab_closed_13();
        let v434_x_1 = c_l_lean_elab_tactic_configelab_closed_13();
        let v432_x_1 = s("declare_config_elab_legacy");
        let v433_x_1 = ctor(5, [v432_x_1.clone()], 0).finish();
        let v433_x_2 = c_l_lean_elab_tactic_configelab_closed_9();
        let v433_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v434_x_2 = ctor(2, [v433_x_3.clone(), v433_x_2.clone(), v433_x_1.clone()], 0).finish();
        let v434_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v435_x_2 = ctor(2, [v434_x_3.clone(), v434_x_2.clone(), v434_x_1.clone()], 0).finish();
        let v435_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v436_x_1 = ctor(2, [v435_x_3.clone(), v435_x_2.clone(), v435_x_1.clone()], 0).finish();
        let v436_x_2 = nat(1022);
        let v430_x_1 = s("configElab");
        let v430_x_2 = c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_2();
        let v430_x_3 = c_l_private_init_data_array_basic_0_array_forin_x27unsafe_loop_at_00lean_elab_tactic_elabconfig_spec_4_lam_2_closed_8();
        let v430_x_4 = c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_0();
        let v436_x_3 = f_l_lean_name_mkstr4(v430_x_4.clone(), v430_x_3.clone(), v430_x_2.clone(), v430_x_1.clone());
        ctor(3, [v436_x_3.clone(), v436_x_2.clone(), v436_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_configelab_closed_13 "Lean.Elab.Tactic.configElab._closed_13" = {
        let v1900_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v1900_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_configelab_closed_3 "Lean.Elab.Tactic.configElab._closed_3" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_configelab_closed_9 "Lean.Elab.Tactic.configElab._closed_9" = {
        let v441_x_1 = s("docComment");
        let v442_x_1 = f_l_lean_name_mkstr1(v441_x_1.clone());
        let x_1 = ctor(0, [v442_x_1.clone()], 0).finish();
        let v439_x_1 = s("optional");
        let x_2 = f_l_lean_name_mkstr1(v439_x_1.clone());
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_array_basic_0_array_forin_x27unsafe_loop_at_00lean_elab_tactic_elabconfig_spec_4_lam_2_closed_8 "_private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_.Lean.Elab.Tactic.elabConfig.spec_4._lam_2._closed_8" = {
        s("Elab")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_0 "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Elab.Tactic.mkConfigItemViews.spec_0._closed_0" = {
        s("Lean")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_2 "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Elab.Tactic.mkConfigItemViews.spec_0._closed_2" = {
        s("Tactic")
    } }
}
