//! `Lean.Meta.Tactic.FunIndInfo` (`Lean/Meta/Tactic/FunIndInfo.lean`): the names of a function's
//! induction and cases principles, and the information recorded about them.

use crate::calls;
use crate::names;
use lean_obj::Obj;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::meta::tactic::fun_ind_info::FunIndInfo;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_meta::imports::MetaResult;

fn suffixed(decl_name: &Name, s: &str) -> Name {
    lean_calls::init::prelude::name_append(decl_name.clone(), names::simple(s))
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
    // `getConstInfo declName`: an unknown constant goes through the compiled original, for its
    // error.
    let env = slean_core::rt::core_m::CoreOps::env(c);
    let Some(info) =
        lean_calls::lean::environment::environment_find_q_(env, decl_name.clone(), false)
            .get()
            .cloned()
    else {
        return Ok(
            lean_calls::lean::meta::tactic::fun_ind_info::get_fun_induct_q(
                c,
                unfolding,
                cases,
                decl_name.clone(),
            )?
            .get()
            .cloned(),
        );
    };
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
            lean_calls::lean::reserved_name_action::realize_global_const_no_overload_core(c, thm)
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
    // The compiled original (`funIndInfoExt.find?` at the extension's async mode).
    Ok(
        lean_calls::lean::meta::tactic::fun_ind_info::get_fun_ind_info_for_induct_q(
            c,
            induct_name.clone(),
        )?
        .get()
        .cloned(),
    )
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

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn get_fun_induct_name(decl_name: Name, unfolding: bool) -> Name {
        crate::init_ports();
        super::get_fun_induct_name(&decl_name, unfolding)
    }

    pub fn get_fun_cases_name(decl_name: Name, unfolding: bool) -> Name {
        crate::init_ports();
        super::get_fun_cases_name(&decl_name, unfolding)
    }

    pub fn get_mutual_induct_name(decl_name: Name, unfolding: bool) -> Name {
        crate::init_ports();
        super::get_mutual_induct_name(&decl_name, unfolding)
    }

    pub fn get_fun_induct_q(
        c: &mut CoreM<'_>,
        unfolding: bool,
        cases: bool,
        decl_name: Name,
    ) -> MetaResult<lean_types::Option<Name>> {
        crate::init_ports();
        Ok(
            match super::get_fun_induct_q(c, unfolding, cases, &decl_name)? {
                Some(n) => lean_types::Option::some(n),
                None => lean_types::Option::none(),
            },
        )
    }

    pub fn get_fun_ind_info_for_induct_q(
        c: &mut CoreM<'_>,
        induct_name: Name,
    ) -> MetaResult<lean_types::Option<FunIndInfo>> {
        crate::init_ports();
        Ok(
            match super::get_fun_ind_info_for_induct_q(c, &induct_name)? {
                Some(i) => lean_types::Option::some(i),
                None => lean_types::Option::none(),
            },
        )
    }

    pub fn get_fun_ind_info_q(
        c: &mut CoreM<'_>,
        cases: bool,
        unfolding: bool,
        fun_name: Name,
    ) -> MetaResult<lean_types::Option<FunIndInfo>> {
        crate::init_ports();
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
