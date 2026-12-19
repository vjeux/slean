//! Port of Lean v4.36.0's `Lean.Elab.Deriving.SizeOf` (Lean/Elab/Deriving/SizeOf.lean): the
//! `SizeOf` deriving handler (for types of `Prelude.lean`, whose instances are not generated
//! automatically).

use crate::meta::imports::MetaResult;
use lean_obj::LArray;
use lean_obj::Value as _;
use lean_types::init::prelude::Name;
use lean_types::monad::CommandM;

/// `mkSizeOfHandler declNames`: `Meta.mkSizeOfInstances` for each inductive type.
pub fn mk_size_of_handler(c: &mut CommandM<'_>, decl_names: &[Name]) -> MetaResult<bool> {
    if !super::util::cmd::all_inductive(c, decl_names) {
        return Ok(false);
    }
    for n in decl_names {
        let n1 = n.clone();
        super::util::cmd::without_expose_from_ctors(c, n, move |c| {
            super::util::cmd::lift_term(c, vec![n1.clone().into_obj()], |t, caps| {
                crate::meta_match::size_of::exports::mk_size_of_instances(
                    t.inner_mut(),
                    Name::cast_ref(&caps[0]).clone(),
                )
                .map(|()| lean_obj::Obj::boxed(0))
            })
        })?;
    }
    Ok(true)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Deriving.SizeOf.mkSizeOfHandler", boxed)]
    pub fn mk_size_of_handler(c: &mut CommandM<'_>, decl_names: &LArray<Name>) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_size_of_handler(c, &names)
    }
}
