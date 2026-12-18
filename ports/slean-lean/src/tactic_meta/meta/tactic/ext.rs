//! Port of Lean v4.37.0's `Lean.Meta.Tactic.Ext` (Lean/Meta/Tactic/Ext.lean): the `@[ext]`
//! theorem store.
//!
//! The extension's `addEntry` (a lambda of its initializer) and the derived instances stay
//! compiled; the monad-generic `ExtTheorems.erase` runs the binds compiled Lean does.

use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::ext::{
    ExtTheorem, ExtTheoremApi as _, ExtTheorems, ExtTheoremsApi as _,
};
use lean_types::monad::{CoreM, MetaM};
use slean_rt::containers::phash_set::PersistentHashSetExt as _;

type Res<T> = Result<T, Exception>;

/// `extExtension.getState env`.
fn ext_state(env: lean_types::lean::environment::LeanEnvironment) -> ExtTheorems {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        ExtTheorem,
        ExtTheorem,
        ExtTheorems,
    >::from_obj(
        crate::lean_globals::lean::meta::tactic::ext::EXT_EXTENSION
            .get()
            .clone(),
    );
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    crate::core::rt::compat::scoped_ext_get_state(
        crate::lean_globals::lean::meta::tactic::ext::INST_INHABITED_EXT_THEOREMS.get(),
        &ext,
        env,
        &async_mode,
        false,
    )
}

fn erased(d: &ExtTheorems) -> &PersistentHashSet<Name> {
    PersistentHashSet::<Name>::cast_ref(d.erased())
}

/// `getExtTheorems ty`: the `@[ext]` theorems whose key matches `ty`, not erased, from high
/// priority to low (a stable sort, then reversed).
pub fn get_ext_theorems(m: &mut MetaM<'_>, ty: Expr) -> Res<LArray<ExtTheorem>> {
    use crate::core::rt::core_m::CoreOps as _;
    let ext_theorems = ext_state(m.inner().env());
    let arr = crate::meta::discr_tree::main::get_match(m, ext_theorems.tree(), ty)?;
    let mut v: Vec<ExtTheorem> = arr
        .iter()
        .filter(|thm| !erased(&ext_theorems).contains(thm.decl_name()))
        .cloned()
        .collect();
    // `Array.insertionSort (·.priority < ·.priority)`
    for i in 1..v.len() {
        let mut j = i;
        while j > 0 && v[j].priority() < v[j - 1].priority() {
            v.swap(j, j - 1);
            j -= 1;
        }
    }
    v.reverse();
    Ok(LArray::from_vec(v))
}

/// `d.eraseCore declName`: `declName` added to the erased set.
pub fn ext_theorems_erase_core(d: ExtTheorems, decl_name: Name) -> ExtTheorems {
    let erased = erased(&d).clone().insert(decl_name);
    d.with_erased(erased.into_obj())
}

/// `d.contains declName`: some `@[ext]` theorem of the tree is `declName`, and it is not erased.
pub fn ext_theorems_contains(d: &ExtTheorems, decl_name: &Name) -> bool {
    let found = crate::meta::discr_tree_util::fold_values(
        &|r, a| {
            let r = r.unbox() == Some(1);
            let b = r || ExtTheorem::cast_ref(a).decl_name() == decl_name;
            Obj::boxed(b as usize)
        },
        Obj::boxed(0),
        lean_types::lean::meta::discr_tree::types::DiscrTree::<Obj>::cast_ref(d.tree().as_obj()),
    )
    .unbox()
        == Some(1);
    found && !erased(d).contains(decl_name)
}

/// `isExtTheorem declName`.
pub fn is_ext_theorem(c: &mut CoreM<'_>, decl_name: &Name) -> Res<bool> {
    use crate::core::rt::core_m::CoreOps as _;
    Ok(ext_theorems_contains(&ext_state(c.env()), decl_name))
}

/// `ExtTheorems.erase d declName` at any monad (`[Monad m] [MonadError m]`): `d` without the
/// `[ext]` theorem `declName`, failing when `d` does not contain it (the binds compiled Lean
/// runs: `throwError msg >>= fun _ => pure (d.eraseCore declName)` then).
pub fn ext_theorems_erase(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    d: lean_types::lean::meta::tactic::ext::ExtTheorems,
    decl_name: lean_types::init::prelude::Name,
) -> lean_obj::Obj {
    use crate::tactic::generic::Monad;
    use lean_obj::Value;
    use lean_types::init::prelude::Name;
    use lean_types::lean::meta::tactic::ext::ExtTheorems;
    let m = Monad(monad.clone());
    if crate::tactic_meta::meta::tactic::ext::exports::ext_theorems_contains(&d, decl_name.clone())
    {
        return m.pure(
            crate::tactic_meta::meta::tactic::ext::exports::ext_theorems_erase_core(d, decl_name)
                .into_obj(),
        );
    }
    let msg = crate::m!(
        "Cannot erase `[ext]` attribute from `",
        crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
        "`: It does not have this attribute"
    );
    let thrown = crate::env::exception::throw_error(monad.clone(), error, msg);
    let caps = vec![monad.into_obj(), d.into_obj(), decl_name.into_obj()];
    m.bind_with(thrown, caps, |c, _| {
        let m = Monad(lean_types::init::prelude::Monad::from_obj(c[0].clone()));
        let d = ExtTheorems::from_obj(c[1].clone());
        let erased = crate::tactic_meta::meta::tactic::ext::exports::ext_theorems_erase_core(
            d,
            Name::cast_ref(&c[2]).clone(),
        );
        m.pure(erased.into_obj())
    })
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Ext.getExtTheorems", boxed)]
    pub fn get_ext_theorems(m: &mut MetaM<'_>, ty: Expr) -> Res<LArray<ExtTheorem>> {
        super::get_ext_theorems(m, ty)
    }

    #[lean_obj::lean_export("Lean.Meta.Ext.ExtTheorems.eraseCore")]
    pub fn ext_theorems_erase_core(d: ExtTheorems, decl_name: Name) -> ExtTheorems {
        super::ext_theorems_erase_core(d, decl_name)
    }

    #[lean_obj::lean_export("Lean.Meta.Ext.ExtTheorems.contains", boxed)]
    pub fn ext_theorems_contains(d: &ExtTheorems, decl_name: Name) -> bool {
        super::ext_theorems_contains(d, &decl_name)
    }

    #[lean_obj::lean_export("Lean.Meta.Ext.isExtTheorem", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn is_ext_theorem(c: &mut CoreM<'_>, decl_name: Name) -> Res<bool> {
        super::is_ext_theorem(c, &decl_name)
    }

    #[lean_obj::lean_export("Lean.Meta.Ext.ExtTheorems.erase", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn ext_theorems_erase(
        monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
        error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
        d: ExtTheorems,
        decl_name: Name,
    ) -> lean_obj::Obj {
        super::ext_theorems_erase(monad, error, d, decl_name)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "ext/derived.rs"]
pub mod derived;
