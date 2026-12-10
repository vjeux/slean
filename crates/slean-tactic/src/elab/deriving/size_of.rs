//! Port of Lean v4.36.0's `Lean.Elab.Deriving.SizeOf` (Lean/Elab/Deriving/SizeOf.lean): the
//! `SizeOf` deriving handler (for types of `Prelude.lean`, whose instances are not generated
//! automatically).

use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::monad::CommandM;
use slean_meta::imports::MetaResult;

/// `mkSizeOfHandler declNames`: `Meta.mkSizeOfInstances` for each inductive type.
pub fn mk_size_of_handler(c: &mut CommandM<'_>, decl_names: &[Name]) -> MetaResult<bool> {
    if !super::util::cmd::all_inductive(c, decl_names) {
        return Ok(false);
    }
    for n in decl_names {
        let n1 = n.clone();
        super::util::cmd::without_expose_from_ctors(c, n, move |c| {
            let n2 = n1.clone();
            super::util::cmd::lift_term(c, move |t| {
                lean_calls::lean::meta::size_of::mk_size_of_instances(t.inner_mut(), n2.clone())
            })
        })?;
    }
    Ok(true)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn mk_size_of_handler(c: &mut CommandM<'_>, decl_names: &LArray<Name>) -> MetaResult<bool> {
        crate::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_size_of_handler(c, &names)
    }
}
