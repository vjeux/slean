<<<<<<< branch
//! Port of Lean v4.37.0's `src/Lean/Meta/UnificationHint.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: `tryUnificationHints` (every failed
//! `isDefEq` step tries it both ways) and `decodeUnificationHint`. The `unification_hint`
//! attribute (`addUnificationHint`) stays compiled.
||||||| base
//! Port of Lean v4.36.0's `src/Lean/Meta/UnificationHint.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: `tryUnificationHints` (every failed
//! `isDefEq` step tries it both ways) and `decodeUnificationHint`. The `unification_hint`
//! attribute (`addUnificationHint`) stays compiled.
=======
//! Port of Lean v4.36.0's `src/Lean/Meta/UnificationHint.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: the `unification_hint` attribute
//! (`addUnificationHint`) and the hints' tree, which the native `isDefEq` reads
//! (`tryUnificationHints`: slean-meta-arena's defeq.rs).
>>>>>>> main

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::Nat;

crate::static_name! {
    N_EQ = "Eq";
}

/// `UnificationConstraint`.
struct Constraint {
    lhs: Expr,
    rhs: Expr,
}

/// `decodeConstraint e`: `e.eq?`.
fn decode_constraint(e: &Expr) -> Option<Constraint> {
    if !crate::data::vocab::expr::is_app_of_arity(e, N_EQ.get(), Nat::small(3)) {
        return None;
    }
    let args = e.get_app_args();
    Some(Constraint {
        lhs: args[1].clone(),
        rhs: args[2].clone(),
    })
}

/// `UnificationHints.add hints e`: `e.val` inserted under `e.keys`
/// (`DiscrTree.insertKeyValue`, values compared with `Name`'s `BEq`).
pub fn unification_hints_add(
    hints: lean_types::lean::meta::unification_hint::UnificationHints,
    e: &lean_types::lean::meta::unification_hint::UnificationHintEntry,
) -> lean_types::lean::meta::unification_hint::UnificationHints {
    use lean_types::lean::meta::unification_hint::{
        UnificationHintEntryApi as _, UnificationHintsApi as _,
    };
    // A one-field structure is its field (unboxed): the tree moves out of `hints` instead of being
    // cloned, so an exclusive tree is updated in place.
    let tree: lean_types::lean::meta::discr_tree::types::DiscrTree<Obj> =
        lean_types::lean::meta::discr_tree::types::DiscrTree::from_obj(hints.into_obj());
    let tree = lean_obj::retype(crate::meta::discr_tree::basic::exports::insert_key_value(
        lean_obj::retype(
            slean_init::lean_globals::init::prelude::INST_B_EQ
                .get()
                .clone(),
        ),
        tree,
        e.keys().clone(),
        lean_obj::Value::into_obj(e.val().clone()),
    ));
    lean_types::lean::meta::unification_hint::UnificationHints::mk(tree)
}

/// `addUnificationHint declName kind`: in a new metavariable depth, the definition's body after
/// its lambda telescope (as metavariables) decoded into a hint (Lean's decoding errors thrown),
/// its pattern's left side indexed under the module's configuration, the hint validated, and the
/// entry added at the attribute kind.
pub fn add_unification_hint(m: &mut MetaM<'_>, decl_name: &Name, kind: u8) -> MetaResult<()> {
    m.with_new_mctx_depth(false, |m| {
        let Some(info) = crate::meta::imports::environment_find_q(&m.env(), decl_name) else {
            return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(
                m,
                decl_name.clone(),
            )
            .map(drop);
        };
        let Some(val) = crate::data::vocab::declaration::value_q(info, false)
            .get()
            .cloned()
        else {
            return crate::meta::imports::throw_error_meta(
                m,
                m!("invalid unification hint, it must be a definition"),
            );
        };
        let (_, _, body) = crate::meta::meta_telescope::lambda_meta_telescope(m, &val, None)?;
        let hint = match decode_unification_hint_msg(&body) {
            Err(msg) => return crate::meta::imports::throw_error_meta(m, msg),
            Ok(h) => h,
        };
        use lean_types::lean::meta::unification_hint::UnificationConstraintApi as _;
        use lean_types::lean::meta::unification_hint::{
            UnificationHintApi as _, UnificationHintEntryApi as _,
        };
        let lhs = hint.pattern().lhs().clone();
        let ctx = crate::core::rt::core_m::copy_of(m.context()).with_keyed_config(
            crate::lean_globals::lean::meta::unification_hint::CONFIG
                .get()
                .clone(),
        );
        let keys = m.with_meta_ctx(&ctx, |m| {
            crate::meta::discr_tree::main::mk_path(m, lhs, false)
        })?;
        validate_hint(m, &hint)?;
        let entry = lean_types::lean::meta::unification_hint::UnificationHintEntry::mk(
            keys,
            decl_name.clone(),
        );
        use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
        let ext: ScopedEnvExtension<
            lean_obj::Obj,
            lean_types::lean::meta::unification_hint::UnificationHintEntry,
            lean_obj::Obj,
        > = lean_obj::Value::from_obj(
            crate::lean_globals::lean::meta::unification_hint::UNIFICATION_HINT_EXTENSION
                .get()
                .clone(),
        );
        match kind {
            0 => crate::meta::imports::meta_modify_env(m, |env| {
                crate::env::scoped_env_extension::add_entry(ext, env, entry)
            }),
            1 => crate::meta::imports::meta_modify_env(m, |env| {
                crate::env::scoped_env_extension::add_local_entry(ext, env, entry)
            }),
            _ => {
                use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
                let ns = m.inner().ctx().to_cold().curr_namespace().clone();
                crate::meta::imports::meta_modify_env(m, |env| {
                    crate::env::scoped_env_extension::add_scoped_entry(ext, env, ns, entry)
                })
            }
        }
        Ok(())
    })
}

/// `instInhabitedUnificationHints`, built once: compiled code reads it as a closed term, and
/// building the default (an empty `PersistentHashMap`, 32 entries) on every `getRecordedHints`
/// was 2% of lean-bench core/simp (`tryUnificationHints` runs on most `isDefEq` failures).
static INST_INHABITED_UNIFICATION_HINTS: lean_obj::LeanLazy<
    lean_types::init::prelude::Inhabited<
        lean_types::lean::meta::unification_hint::UnificationHints,
    >,
> = lean_obj::LeanLazy::new(
    ::lean_types::lean::meta::unification_hint::lean_meta_inst_inhabited_unification_hints::<
        crate::data::derive_rt::Rt,
    >,
);

/// The unification hints' tree in `env` (`unificationHintExtension`'s state), read without
/// recording the access (the shadow's question has read it already).
pub(crate) fn recorded_hints_tree(
    env: &lean_types::lean::environment::LeanEnvironment,
) -> lean_types::lean::meta::discr_tree::types::DiscrTree<lean_types::init::prelude::Name> {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::meta::unification_hint::UnificationHintsApi as _;
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
    let ext: ScopedEnvExtension<
        lean_obj::Obj,
        lean_types::lean::meta::unification_hint::UnificationHintEntry,
        lean_types::lean::meta::unification_hint::UnificationHints,
    > = lean_obj::Value::from_obj(
        crate::lean_globals::lean::meta::unification_hint::UNIFICATION_HINT_EXTENSION
            .get()
            .clone(),
    );
    let env_ext = ext.ext().to_env_extension().clone();
    use lean_obj::Value as _;
    let st = crate::env::scoped_env_extension::get_state(
        lean_types::init::prelude::Inhabited::<lean_obj::Obj>::cast_ref(
            INST_INHABITED_UNIFICATION_HINTS.get().as_obj(),
        ),
        ScopedEnvExtension::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::cast_ref(ext.as_obj()),
        env.clone(),
        env_ext.async_mode(),
        true,
    );
    let hints: lean_types::lean::meta::unification_hint::UnificationHints =
        lean_obj::Value::from_obj(st);
    hints.discr_tree().clone()
}

/// `recordExtGenAccess unificationHintExtension.ext.toEnvExtension`: the hints' generation, as
/// `getRecordedHints` records it (for a search that read the hints without it: the native
/// resolution, spec 023 FR83).
pub(crate) fn record_hints_access(m: &mut crate::core::rt::core_m::CoreM<'_>) -> MetaResult<()> {
    crate::meta::imports::record_ext_gen_access(m, hints_env_extension())
}

/// `unificationHintExtension.ext.toEnvExtension`.
pub(crate) fn hints_env_extension() -> lean_types::lean::environment::EnvExtension<lean_obj::Obj> {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
    let ext: ScopedEnvExtension<
        lean_obj::Obj,
        lean_types::lean::meta::unification_hint::UnificationHintEntry,
        lean_types::lean::meta::unification_hint::UnificationHints,
    > = lean_obj::Value::from_obj(
        crate::lean_globals::lean::meta::unification_hint::UNIFICATION_HINT_EXTENSION
            .get()
            .clone(),
    );
    let env_ext = ext.ext().to_env_extension().clone();
    lean_types::lean::environment::EnvExtension::from_obj(lean_obj::Value::into_obj(env_ext))
}

/// `decodeUnificationHint e` (private, UnificationHint.lean:52) with Lean's error messages:
/// constraints are `Eq` premises (`e.eq?`) that the rest of the statement does not depend on, and
/// the conclusion is the pattern.
fn decode_unification_hint_msg(
    e: &Expr,
) -> Result<
    lean_types::lean::meta::unification_hint::UnificationHint,
    crate::core::rt::message::MessageData,
> {
    use crate::core::rt::message::indent_expr;
    use lean_types::expr_data::ExprDataApi as _;
    use lean_types::lean::meta::unification_hint::{
        UnificationConstraint, UnificationConstraintApi as _, UnificationHint,
        UnificationHintApi as _,
    };
    let decode_constraint = |e: &Expr| match decode_constraint(e) {
        Some(c) => Ok(UnificationConstraint::mk(c.lhs, c.rhs)),
        None => Err(m!(
            "invalid unification hint constraint, unexpected term",
            indent_expr(e)
        )),
    };
    let mut cs = Vec::new();
    let mut e = e.clone();
    loop {
        let next = match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let c = decode_constraint(binder_type)?;
                if body.loose_bvar_range() > 0 {
                    return Err(m!(
                        "invalid unification hint constraint, unexpected dependency",
                        indent_expr(&e)
                    ));
                }
                cs.push(c);
                body.clone()
            }
            _ => {
                let p = decode_constraint(&e)?;
                return Ok(UnificationHint::mk(p, lean_types::List::from_vec(cs)));
            }
        };
        e = next;
    }
}

/// `validateHint hint` (private, UnificationHint.lean:70): every constraint's sides, then the
/// pattern's, must unify, else Lean's error.
fn validate_hint(
    m: &mut MetaM<'_>,
    hint: &lean_types::lean::meta::unification_hint::UnificationHint,
) -> MetaResult<()> {
    use crate::core::rt::message::indent_expr;
    use lean_types::lean::meta::unification_hint::{
        UnificationConstraintApi as _, UnificationHintApi as _,
    };
    for c in hint.constraints().iter() {
        if !m.is_def_eq(c.lhs().clone(), c.rhs().clone())? {
            return crate::meta::imports::throw_error_meta(
                m,
                m!(
                    "invalid unification hint, failed to unify constraint left-hand-side",
                    indent_expr(c.lhs()),
                    "\nwith right-hand-side",
                    indent_expr(c.rhs())
                ),
            );
        }
    }
    let p = hint.pattern();
    if !m.is_def_eq(p.lhs().clone(), p.rhs().clone())? {
        return crate::meta::imports::throw_error_meta(
            m,
            m!(
                "invalid unification hint, failed to unify pattern left-hand-side",
                indent_expr(p.lhs()),
                "\nwith right-hand-side",
                indent_expr(p.rhs())
            ),
        );
    }
    Ok(())
}
