//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Mutual.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): `cleanPreDef` and `addPreDefAttributes`, shared by well-founded recursion and
//! partial fixpoints. `addPreDefsFromUnary` stays compiled for now.

use crate::options::name_of;
use lean_obj::{HashEq, LArray, LeanLazy, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::attributes::AttributeApplicationTime;
use lean_types::lean::elab::attributes::AttributeApi;
use lean_types::lean::elab::decl_modifiers::ModifiersApi;
use lean_types::lean::elab::def_view::DefKind;
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::{MetaM, TermM};

type Result<T> = core::result::Result<T, Exception>;

static REDUCIBILITY_ATTRS: LeanLazy<LArray<Name>> = LeanLazy::new(|| {
    LArray::from_vec(
        [
            "reducible",
            "semireducible",
            "instance_reducible",
            "implicit_reducible",
        ]
        .iter()
        .map(|s| name_of(&[s]))
        .collect(),
    )
});

/// `cleanPreDef preDef cacheProofs`: the `RecApp` syntax markers removed and nested proofs
/// abstracted, for the equation infos.
pub fn clean_pre_def(
    m: &mut MetaM<'_>,
    pre_def: PreDefinition,
    cache_proofs: bool,
) -> Result<PreDefinition> {
    let pre_def = crate::pre_definition::basic::erase_rec_app_syntax(m.inner_mut(), pre_def)?;
    lean_calls::lean::elab::pre_definition::basic::abstract_nested_proofs(m, pre_def, cache_proofs)
}

/// `addPreDefAttributes preDefs`: the final attributes (irreducible unless the user chose a
/// reducibility; the equation-affecting options; realizations; the post-compilation attributes),
/// once the equation infos exist.
pub fn add_pre_def_attributes(m: &mut TermM<'_>, pre_defs: LArray<PreDefinition>) -> Result<()> {
    for pre_def in pre_defs.iter() {
        if pre_def.kind() == DefKind::Theorem {
            continue;
        }
        let user_set = pre_def.modifiers().attrs().iter().any(|a| {
            REDUCIBILITY_ATTRS.get().iter().any(|n| {
                <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(
                    a.name().as_obj(),
                    n.as_obj(),
                )
            })
        });
        if !user_set {
            lean_calls::lean::elab::pre_definition::mutual::set_irreducible_attribute_at_add_pre_def_attributes(
                m,
                pre_def.decl_name().clone(),
            )?;
        }
    }
    for pre_def in pre_defs.iter() {
        lean_calls::lean::meta::eqns::save_eqn_affecting_options(
            m.inner_mut(),
            pre_def.decl_name().clone(),
        )?;
    }
    let mut rev: Vec<PreDefinition> = pre_defs.iter().cloned().collect();
    rev.reverse();
    for pre_def in &rev {
        lean_calls::lean::core_m::enable_realizations_for_const(
            m.inner_mut().inner_mut(),
            pre_def.decl_name().clone(),
        )?;
    }
    for pre_def in pre_defs.iter() {
        crate::pre_definition::basic::apply_attributes_of(
            m,
            &LArray::from_vec(vec![pre_def.clone()]),
            AttributeApplicationTime::AfterCompilation,
        )?;
    }
    Ok(())
}
