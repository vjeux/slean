//! `Lean.Meta.Constructions.CasesOn` (`Lean/Meta/Constructions/CasesOn.lean`): `casesOn`, from
//! the kernel's `mkCasesOnImp`.

use super::*;
use crate::core::rt::trace::{default_trace_result, with_trace_node};
use lean_types::lean::declaration::{ConstantValApi, InductiveValApi};

crate::meta_match_name! {
    MK_CASES_ON = "Meta.mkCasesOn",
}

/// Whether the inductive type `decl_name` eliminates into any universe: its recursor has a level
/// parameter more than the type (`recInfo.levelParams.length > indVal.levelParams.length`, the
/// check `mkCtorElim` and `mkNoConfusionCtors`/`mkNoConfusionCore` make).
pub fn is_large_eliminating(m: &mut MetaM<'_>, decl_name: &Name) -> R<bool> {
    use super::ConstantInfoOwnedExt;
    let c = crate::core::rt::monad_env::get_const_info(m, (decl_name).clone())?;
    let ConstantInfoOwned::Induct(ind_val) = c.view_owned() else {
        return Ok(false);
    };
    let rec_info = crate::core::rt::monad_env::get_const_info(
        m,
        crate::data::vocab::declaration::mk_rec_name(decl_name.clone()),
    )?;
    let rec_lps = crate::data::vocab::declaration::to_constant_val(&rec_info)
        .level_params()
        .len();
    Ok(rec_lps > ind_val.to_constant_val().level_params().len())
}

/// `mkCasesOn declName`: declares `declName.casesOn`.
pub fn mk_cases_on(m: &mut MetaM<'_>, decl_name: &Name) -> R<()> {
    let msg_name = decl_name.clone();
    with_trace_node(
        m,
        MK_CASES_ON.get(),
        default_trace_result,
        move |_, _| Ok(m!(msg_name)),
        |m| {
            let name = crate::core::aux_recursor::mk_cases_on_name(decl_name.clone());
            let kenv = crate::env::environment::to_kernel_env(m.env().clone());
            let r = lean_types::externs::lean::meta::constructions::cases_on::mk_cases_on_imp(
                kenv, decl_name,
            );
            let decl = of_except_kernel_exception(m, r)?;
            add_decl(m, decl)?;
            set_reducible_attribute(m, &name);
            mark_aux_recursor(m, &name);
            enable_realizations_for_const(m, &name)
        },
        true,
        "",
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.mkCasesOn", boxed)]
    pub fn mk_cases_on(m: &mut MetaM<'_>, decl_name: Name) -> R<()> {
        super::mk_cases_on(m, &decl_name)
    }
}
