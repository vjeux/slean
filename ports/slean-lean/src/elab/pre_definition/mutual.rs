//! Port of Lean v4.37.0's `src/Lean/Elab/PreDefinition/Mutual.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): `cleanPreDef` and `addPreDefAttributes`, shared by well-founded recursion and
//! partial fixpoints, and `addPreDefsFromUnary`.

use crate::elab::options::name_of;
use lean_obj::{HashEq, LArray, LeanLazy, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::attributes::AttributeApplicationTime;
use lean_types::lean::elab::attributes::AttributeApi;
use lean_types::lean::elab::decl_modifiers::ModifiersApi;
use lean_types::lean::elab::def_view::DefKind;
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;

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
#[lean_obj::lean_export("Lean.Elab.Mutual.cleanPreDef", boxed)]
pub fn clean_pre_def(
    m: &mut MetaM<'_>,
    pre_def: PreDefinition,
    cache_proofs: bool,
) -> Result<PreDefinition> {
    let pre_def = crate::elab::pre_definition::basic::erase_rec_app_syntax(m.inner_mut(), pre_def)?;
    crate::elab::pre_definition::basic::abstract_nested_proofs(m, pre_def, cache_proofs)
}

/// `addPreDefAttributes preDefs`: the final attributes (irreducible unless the user chose a
/// reducibility; the equation-affecting options; realizations; the post-compilation attributes),
/// once the equation infos exist.
#[lean_obj::lean_export("Lean.Elab.Mutual.addPreDefAttributes", boxed)]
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
            // `setIrreducibleAttribute`: `setReducibilityStatus declName .irreducible`
            let n = pre_def.decl_name().clone();
            crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
                crate::env::reducibility_attrs::set_reducibility_status_core(
                    env,
                    n,
                    lean_types::lean::reducibility_attrs::ReducibilityStatus::Irreducible,
                    lean_types::lean::attributes::AttributeKind::Global,
                    Name::anonymous(),
                )
            });
        }
    }
    for pre_def in pre_defs.iter() {
        crate::meta::eqns::exports::save_eqn_affecting_options(
            m.inner_mut(),
            pre_def.decl_name().clone(),
        )?;
    }
    let mut rev: Vec<PreDefinition> = pre_defs.iter().cloned().collect();
    rev.reverse();
    for pre_def in &rev {
        crate::env::core_m_ops::core_enable_realizations_for_const(
            m.inner_mut().inner_mut(),
            pre_def.decl_name().clone(),
        )?;
    }
    for pre_def in pre_defs.iter() {
        crate::elab::pre_definition::basic::apply_attributes_of(
            m,
            &LArray::from_vec(vec![pre_def.clone()]),
            AttributeApplicationTime::AfterCompilation,
        )?;
    }
    Ok(())
}

/// `addPreDefsFromUnary docCtx preDefs preDefsNonrec unaryPreDefNonRec cacheProofs`: the unary
/// (packed) non-recursive definition, then (unless it is the clique's only function itself) each
/// function's non-recursive definition in terms of it, with `allowUnsafeReducibility` set. The
/// unary definition loses its `implemented_by` attributes (issue #2899), and its docstring when it
/// is not the clique's only function (the docstrings are the user-facing definitions').
#[lean_obj::lean_export("Lean.Elab.Mutual.addPreDefsFromUnary", boxed)]
pub fn add_pre_defs_from_unary(
    m: &mut TermM<'_>,
    doc_ctx: crate::elab::pre_definition::basic::DocCtx,
    pre_defs: LArray<PreDefinition>,
    pre_defs_nonrec: &LArray<PreDefinition>,
    unary_pre_def_non_rec: PreDefinition,
    cache_proofs: bool,
) -> Result<()> {
    {
        use lean_types::lean::elab::decl_modifiers::ModifiersApi;
        let implemented_by = name_of(&["implemented_by"]);
        let modifiers = unary_pre_def_non_rec.modifiers().clone();
        let attrs: Vec<_> = modifiers
            .attrs()
            .iter()
            .filter(|a| {
                !<lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(
                    a.name().as_obj(),
                    implemented_by.as_obj(),
                )
            })
            .cloned()
            .collect();
        let pre_def_non_rec = unary_pre_def_non_rec
            .clone()
            .with_modifiers(modifiers.with_attrs(LArray::from_vec(attrs)));
        let decl_names =
            lean_types::List::from_vec(pre_defs.iter().map(|p| p.decl_name().clone()).collect());
        let first_name = match pre_defs.get(0) {
            Some(p) => p.decl_name().clone(),
            None => {
                let d = crate::lean_globals::lean::elab::pre_definition::basic::DEFAULT
                    .get()
                    .clone();
                let none = lean_types::init::prelude::Inhabited::mk(d);
                ::lean_obj::retype::<_, PreDefinition>(slean_init::core_data::init::prelude::panic(
                    ::lean_obj::retype_ref(&none),
                    lean_obj::LString::new("index out of bounds"),
                ))
                .decl_name()
                .clone()
            }
        };
        let allow = name_of(&["allowUnsafeReducibility"]);
        crate::elab::port_util::with_options_t(
            m,
            |opts| crate::data::data::options::set_bool(opts, allow, true),
            |m| {
                let single = <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(
                    unary_pre_def_non_rec.decl_name().as_obj(),
                    first_name.as_obj(),
                );
                let own_all = |p: &PreDefinition| {
                    lean_types::List::cons(p.decl_name().clone(), lean_types::List::nil())
                };
                if single {
                    crate::elab::pre_definition::basic::add_non_rec(
                        m,
                        doc_ctx.clone(),
                        pre_def_non_rec.clone(),
                        false,
                        own_all(&pre_def_non_rec),
                        cache_proofs,
                        false,
                        true,
                        true,
                    )
                } else {
                    // The docstrings belong to the user-facing definitions, added below.
                    let pre_def_non_rec = pre_def_non_rec.clone().with_modifiers(
                        pre_def_non_rec
                            .modifiers()
                            .clone()
                            .with_doc_string_q(lean_types::Option::none()),
                    );
                    crate::elab::info_tree::main::with_enable_info_tree(m, false, |m| {
                        crate::elab::pre_definition::basic::add_non_rec(
                            m,
                            doc_ctx.clone(),
                            pre_def_non_rec.clone(),
                            false,
                            own_all(&pre_def_non_rec),
                            cache_proofs,
                            false,
                            true,
                            true,
                        )
                    })?;
                    for p in pre_defs_nonrec.iter() {
                        crate::elab::pre_definition::basic::add_non_rec(
                            m,
                            doc_ctx.clone(),
                            p.clone(),
                            false,
                            decl_names.clone(),
                            cache_proofs,
                            false,
                            true,
                            true,
                        )?;
                    }
                    Ok(())
                }
            },
        )
    }
}
