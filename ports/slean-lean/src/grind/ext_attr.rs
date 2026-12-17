//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/ExtAttr.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): the `[grind ext]` attribute's checks.
//!
//! Safe code over CoreM and lean-types views.

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::trace::TraceM;
use crate::grind::handles::Res;
use lean_obj::Obj;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashSetExt;

fn throw_core<T>(m: &mut CoreM<'_>, msg: lean_types::lean::message::MessageData) -> Res<T> {
    let r = m.ref_();
    let msg = m.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `validateExtAttr declName`: an `[ext]` theorem or a structure.
#[lean_obj::lean_export("Lean.Meta.Grind.validateExtAttr", boxed)]
pub fn validate_ext_attr(m: &mut CoreM<'_>, decl_name: Name) -> Res<()> {
    if crate::tactic_meta::meta::tactic::ext::exports::is_ext_theorem(m, decl_name.clone())? {
        return Ok(());
    }
    let env = m.env().clone();
    if crate::env::structure::is_structure(env, decl_name.clone()) {
        return Ok(());
    }
    throw_core(
        m,
        crate::m!(
            "invalid `[grind ext]`, `",
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
            "` is neither tagged with `[ext]` nor is a structure"
        ),
    )
}

/// `ExtTheorems.eraseDecl s declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.ExtTheorems.eraseDecl", boxed)]
pub fn ext_theorems_erase_decl(m: &mut CoreM<'_>, s: Obj, decl_name: Name) -> Res<Obj> {
    let s = PersistentHashSet::<Name>::from_obj(s);
    if s.contains(&decl_name) {
        Ok(s.erase(&decl_name).into_obj())
    } else {
        throw_core(
            m,
            crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(decl_name, false),
                "` is not marked with the `[grind ext]` attribute"
            ),
        )
    }
}
