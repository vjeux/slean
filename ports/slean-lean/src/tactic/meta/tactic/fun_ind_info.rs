//! `Lean.Meta.Tactic.FunIndInfo` (`Lean/Meta/Tactic/FunIndInfo.lean`): the names of a function's
//! induction and cases principles, and the information recorded about them.

use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::names;
use lean_obj::Obj;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::meta::tactic::fun_ind_info::FunIndInfo;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

fn suffixed(decl_name: &Name, s: &str) -> Name {
    slean_init::core_data::init::prelude::name_append(decl_name.clone(), names::simple(s))
}

/// `getFunInductName declName unfolding`.
pub fn get_fun_induct_name(decl_name: &Name, unfolding: bool) -> Name {
    suffixed(
        decl_name,
        if unfolding {
            "induct_unfolding"
        } else {
            "induct"
        },
    )
}

/// `getFunCasesName declName unfolding`.
pub fn get_fun_cases_name(decl_name: &Name, unfolding: bool) -> Name {
    suffixed(
        decl_name,
        if unfolding {
            "fun_cases_unfolding"
        } else {
            "fun_cases"
        },
    )
}

/// `getMutualInductName declName unfolding`.
pub fn get_mutual_induct_name(decl_name: &Name, unfolding: bool) -> Name {
    suffixed(
        decl_name,
        if unfolding {
            "mutual_induct_unfolding"
        } else {
            "mutual_induct"
        },
    )
}

/// `getFunInduct? unfolding cases declName`: the realized principle of a definition.
pub fn get_fun_induct_q(
    c: &mut CoreM<'_>,
    unfolding: bool,
    cases: bool,
    decl_name: &Name,
) -> MetaResult<Option<Name>> {
    // `getConstInfo declName` (an unknown constant's error).
    let info = crate::core::rt::monad_env::get_const_info(c, decl_name.clone())?;
    if !matches!(info.view(), ConstantInfoView::DefnInfo { .. }) {
        return Ok(None);
    }
    lean_obj::except::try_catch(
        c,
        |c| {
            let thm = if cases {
                get_fun_cases_name(decl_name, unfolding)
            } else {
                get_fun_induct_name(decl_name, unfolding)
            };
            crate::meta::reserved_name_action::realize_global_const_no_overload_core(c, thm)
                .map(Some)
        },
        |_, _| Ok(None),
    )
}

/// `getFunIndInfoForInduct? inductName`.
pub fn get_fun_ind_info_for_induct_q(
    c: &mut CoreM<'_>,
    induct_name: &Name,
) -> MetaResult<Option<FunIndInfo>> {
    // `funIndInfoExt.find? (← getEnv) inductName` (the extension's async mode, exported level).
    use lean_types::lean::env_extension::MapDeclarationExtension;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let ext = MapDeclarationExtension::<lean_obj::Obj>::from_obj(FUN_IND_INFO_EXT.get().clone());
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let env = crate::core::rt::core_m::CoreOps::env(c);
    let inhabited = lean_types::init::prelude::Inhabited::mk(
        crate::lean_globals::lean::meta::tactic::fun_ind_info::INST_INHABITED_FUN_IND_INFO_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    Ok(crate::env::env_extension::map_find(
        inhabited,
        &ext,
        env,
        induct_name.clone(),
        &mode,
        lean_types::lean::environment::OLeanLevel::Exported,
    )
    .get()
    .map(|o| FunIndInfo::from_obj(o.clone())))
}

/// `getFunIndInfo? cases unfolding funName`.
pub fn get_fun_ind_info_q(
    c: &mut CoreM<'_>,
    cases: bool,
    unfolding: bool,
    fun_name: &Name,
) -> MetaResult<Option<FunIndInfo>> {
    let Some(induct_name) = get_fun_induct_q(c, unfolding, cases, fun_name)? else {
        return Ok(None);
    };
    get_fun_ind_info_for_induct_q(c, &induct_name)
}

lean_obj::global! {
    /// `Lean.Meta.funIndInfoExt : MapDeclarationExtension FunIndInfo`.
    pub static FUN_IND_INFO_EXT: lean_obj::Obj = "l_Lean_Meta_funIndInfoExt";
}

/// `setFunIndInfo funIndInfo`: the extension's entry for the induction principle added (the
/// environment changed through `modifyEnv`, which resets the cache); `assert!` of its absence
/// first, whose violation panics with Lean's message and throws the default exception.
pub fn set_fun_ind_info(c: &mut CoreM<'_>, info: FunIndInfo) -> MetaResult<()> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::env_extension::MapDeclarationExtension;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::meta::tactic::fun_ind_info::FunIndInfoApi as _;
    let ext = MapDeclarationExtension::<lean_obj::Obj>::from_obj(FUN_IND_INFO_EXT.get().clone());
    let name = info.fun_ind_name().clone();
    let env = c.env();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let inhabited = lean_types::init::prelude::Inhabited::mk(
        crate::lean_globals::lean::meta::tactic::fun_ind_info::INST_INHABITED_FUN_IND_INFO_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    if crate::env::env_extension::map_contains(inhabited, &ext, env, name.clone(), &mode) {
        let text = "PANIC at Lean.Meta.setFunIndInfo Lean.Meta.Tactic.FunIndInfo:79:2: assertion violation: !(funIndInfoExt.contains ( __do_lift._@.Lean.Meta.Tactic.FunIndInfo.992483078._hygCtx._hyg.9.0 ) funIndInfo.funIndName)\n  ";
        let _: lean_obj::Nat = lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
            lean_obj::LString::new(text),
        );
        use lean_types::init::prelude::InhabitedApi as _;
        return Err(
            crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                .get()
                .default()
                .clone(),
        );
    }
    c.modify_env(|env| {
        crate::env::env_extension::map_insert(
            ext.clone(),
            env,
            name.clone(),
            info.clone().into_obj(),
            false,
        )
    });
    Ok(())
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.setFunIndInfo", boxed)]
    pub fn set_fun_ind_info(c: &mut CoreM<'_>, info: FunIndInfo) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::set_fun_ind_info(c, info)
    }

    #[lean_obj::lean_export("Lean.Meta.getFunInductName", boxed)]
    pub fn get_fun_induct_name(decl_name: Name, unfolding: bool) -> Name {
        crate::tactic::init_ports();
        super::get_fun_induct_name(&decl_name, unfolding)
    }

    #[lean_obj::lean_export("Lean.Meta.getFunCasesName", boxed)]
    pub fn get_fun_cases_name(decl_name: Name, unfolding: bool) -> Name {
        crate::tactic::init_ports();
        super::get_fun_cases_name(&decl_name, unfolding)
    }

    #[lean_obj::lean_export("Lean.Meta.getMutualInductName", boxed)]
    pub fn get_mutual_induct_name(decl_name: Name, unfolding: bool) -> Name {
        crate::tactic::init_ports();
        super::get_mutual_induct_name(&decl_name, unfolding)
    }

    #[lean_obj::lean_export("Lean.Meta.getFunInduct?", boxed)]
    pub fn get_fun_induct_q(
        c: &mut CoreM<'_>,
        unfolding: bool,
        cases: bool,
        decl_name: Name,
    ) -> MetaResult<lean_types::Option<Name>> {
        crate::tactic::init_ports();
        Ok(
            match super::get_fun_induct_q(c, unfolding, cases, &decl_name)? {
                Some(n) => lean_types::Option::some(n),
                None => lean_types::Option::none(),
            },
        )
    }

    #[lean_obj::lean_export("Lean.Meta.getFunIndInfoForInduct?", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn get_fun_ind_info_for_induct_q(
        c: &mut CoreM<'_>,
        induct_name: Name,
    ) -> MetaResult<lean_types::Option<FunIndInfo>> {
        crate::tactic::init_ports();
        Ok(
            match super::get_fun_ind_info_for_induct_q(c, &induct_name)? {
                Some(i) => lean_types::Option::some(i),
                None => lean_types::Option::none(),
            },
        )
    }

    #[lean_obj::lean_export("Lean.Meta.getFunIndInfo?", boxed)]
    pub fn get_fun_ind_info_q(
        c: &mut CoreM<'_>,
        cases: bool,
        unfolding: bool,
        fun_name: Name,
    ) -> MetaResult<lean_types::Option<FunIndInfo>> {
        crate::tactic::init_ports();
        Ok(
            match super::get_fun_ind_info_q(c, cases, unfolding, &fun_name)? {
                Some(i) => lean_types::Option::some(i),
                None => lean_types::Option::none(),
            },
        )
    }

    #[allow(dead_code)]
    fn _unused(o: Obj) -> Obj {
        let _ = calls::nat_to_usize;
        o
    }
}
