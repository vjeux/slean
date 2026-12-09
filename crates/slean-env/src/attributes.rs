//! Lean/Attributes.lean: the attribute lookups (`TagAttribute.hasTag`,
//! `ParametricAttribute.getParam?`, `EnumAttributes.getValue`) over the persistent extensions'
//! imported entries (sorted by `Name.quickLt`, so binary-searched) and their local states.
//! Registration, the attribute table and `add`/`erase` stay Lean's.

use crate::environment::{get_module_entries, get_module_idx_for_q, persistent_get_state};
use lean_containers::name::quick_cmp;
use lean_containers::{TreeMapExt, TreeSetExt};
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::attributes::{
    EnumAttributes, EnumAttributesApi, ParametricAttribute, ParametricAttributeApi, TagAttribute,
    TagAttributeApi,
};
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use std::cmp::Ordering;

type LOption<T> = lean_types::Option<T>;
type Ext = PersistentEnvExtension<Obj, Obj, Obj>;

/// `Array.binSearch as k lt` over `as` sorted by `lt` on the key `key(a)`: Lean's index sequence
/// (`binSearchAux`), the element neither less nor greater than `k`.
fn bin_search<'a>(as_: &'a LArray<Obj>, k: &Name, key: impl Fn(&Obj) -> &Name) -> Option<&'a Obj> {
    let n = as_.len();
    if n == 0 {
        return None;
    }
    let (mut lo, mut hi) = (0usize, n - 1);
    loop {
        let m = (lo + hi) / 2;
        let a = as_.get(m)?;
        match quick_cmp(key(a), k) {
            Ordering::Less => {
                if m + 1 <= hi {
                    lo = m + 1;
                } else {
                    return None;
                }
            }
            Ordering::Greater => {
                if m == 0 || m - 1 < lo {
                    return None;
                }
                hi = m - 1;
            }
            Ordering::Equal => return Some(a),
        }
    }
}
fn ext_obj<T: Value>(e: &T) -> &Ext {
    Ext::cast_ref(e.as_obj())
}
/// The default asyncMode/asyncDecl `getState` reads with: the extension's mode, `decl` as the
/// declaration (`(asyncDecl := decl)`).
fn local_state(inst: Inhabited<Obj>, ext: &Ext, env: &LeanEnvironment, decl: &Name) -> Obj {
    let mode = ext.to_env_extension().async_mode().clone();
    persistent_get_state(inst, ext, env.clone(), &mode, decl.clone(), false)
}
fn local_state_anon(inst: Inhabited<Obj>, ext: &Ext, env: &LeanEnvironment) -> Obj {
    let mode = ext.to_env_extension().async_mode().clone();
    persistent_get_state(inst, ext, env.clone(), &mode, Name::anonymous(), false)
}
fn prod_fst(o: &Obj) -> &Name {
    Prod::<Name, Obj>::cast_ref(o).fst()
}

/// `TagAttribute.hasTag attr env decl`.
pub fn has_tag(attr: &TagAttribute, env: LeanEnvironment, decl: Name) -> bool {
    let (env, decl) = (&env, &decl);
    let ext = ext_obj(attr.ext());
    let inst = || Inhabited::mk(TreeSet::<Name>::empty().into_obj());
    match get_module_idx_for_q(env, decl).get() {
        Some(m) => {
            let es = get_module_entries(
                inst(),
                ext,
                env,
                m,
                lean_types::lean::environment::OLeanLevel::Exported,
            );
            bin_search(&es, decl, |o| Name::cast_ref(o)).is_some()
        }
        None => TreeSet::<Name>::cast_ref(&local_state(inst(), ext, env, decl))
            .contains(quick_cmp, decl),
    }
}
/// `ParametricAttribute.getParamFromExt? ext preserveOrder env decl`.
pub fn get_param_from_ext_q(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<
        Prod<Name, Obj>,
        Prod<Name, Obj>,
        Prod<lean_types::List<Name>, Obj>,
    >,
    preserve_order: bool,
    env: LeanEnvironment,
    decl: Name,
) -> LOption<Obj> {
    param_from_ext(&inst, ext_obj(ext), preserve_order, &env, &decl)
}
fn param_from_ext(
    inst: &Inhabited<Obj>,
    ext: &Ext,
    preserve_order: bool,
    env: &LeanEnvironment,
    decl: &Name,
) -> LOption<Obj> {
    // The state's `Inhabited`: `([], default)`.
    let state_inst = || {
        Inhabited::mk(
            Prod::<Obj, Obj>::new(
                lean_types::List::<Obj>::nil().into_obj(),
                TreeMap::<Name, Obj>::empty().into_obj(),
            )
            .into_obj(),
        )
    };
    let _ = inst;
    LOption::from_option(match get_module_idx_for_q(env, decl).get() {
        Some(m) => {
            let es = get_module_entries(
                state_inst(),
                ext,
                env,
                m,
                lean_types::lean::environment::OLeanLevel::Exported,
            );
            let found = if preserve_order {
                es.iter().find(|o| prod_fst(o) == decl)
            } else {
                bin_search(&es, decl, prod_fst)
            };
            found.map(|o| Prod::<Name, Obj>::cast_ref(o).snd().clone())
        }
        None => {
            let s = local_state_anon(state_inst(), ext, env);
            let map = TreeMap::<Name, Obj>::cast_ref(Prod::<Obj, Obj>::cast_ref(&s).snd());
            map.get(quick_cmp, decl).cloned()
        }
    })
}
/// `ParametricAttribute.getParam? attr env decl`.
pub fn get_param_q(
    inst: Inhabited<Obj>,
    attr: &ParametricAttribute<Obj>,
    env: LeanEnvironment,
    decl: Name,
) -> LOption<Obj> {
    param_from_ext(
        &inst,
        ext_obj(attr.ext()),
        attr.preserve_order(),
        &env,
        &decl,
    )
}
/// `EnumAttributes.getValue attr env decl`.
pub fn get_value(
    inst: Inhabited<Obj>,
    attr: EnumAttributes<Obj>,
    env: LeanEnvironment,
    decl: Name,
) -> LOption<Obj> {
    let _ = inst;
    let (attr, env, decl) = (&attr, &env, &decl);
    let ext = ext_obj(attr.ext());
    let state_inst = || Inhabited::mk(TreeMap::<Name, Obj>::empty().into_obj());
    LOption::from_option(match get_module_idx_for_q(env, decl).get() {
        Some(m) => {
            let es = get_module_entries(
                state_inst(),
                ext,
                env,
                m,
                lean_types::lean::environment::OLeanLevel::Exported,
            );
            bin_search(&es, decl, prod_fst).map(|o| Prod::<Name, Obj>::cast_ref(o).snd().clone())
        }
        None => TreeMap::<Name, Obj>::cast_ref(&local_state(state_inst(), ext, env, decl))
            .get(quick_cmp, decl)
            .cloned(),
    })
}
