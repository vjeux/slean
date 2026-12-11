//! Port of Lake's `Lake.Util.OrderedTagAttribute` (`src/lake/Lake/Util/OrderedTagAttribute.lean`):
//! querying an ordered tag attribute's entries. `registerOrderedTagAttribute` stays compiled.

#![forbid(unsafe_code)]

use lean_obj::{LArray, Obj, Value};

lean_obj::import! {
    fn get_module_idx_for(env: &Obj, decl: &Obj) -> Obj = "l_Lean_Environment_getModuleIdxFor_x3f";
    fn persistent_get_state(inst: Obj, ext: &Obj, env: Obj, async_mode: &Obj, async_decl: Obj, level: u8) -> Obj =
        "l_Lean_PersistentEnvExtension_getState___redArg";
    fn persistent_get_module_entries(inst: Obj, ext: &Obj, env: &Obj, mod_idx: &Obj, level: u8) -> Obj =
        "l_Lean_PersistentEnvExtension_getModuleEntries___redArg";
    fn env_ext_get_state_unsafe(inst: &Obj, ext: &Obj, env: Obj, async_mode: &Obj, async_decl: Obj, level: u8) -> Obj =
        "l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg";
    fn inst_inhabited_persistent_state(inst: Obj) -> Obj = "l_Lean_instInhabitedPersistentEnvExtensionState___redArg";
}

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a structure").field(i).clone()
}

fn names(a: Obj) -> Vec<Obj> {
    LArray::<Obj>::from_obj(a).iter().cloned().collect()
}

/// `Name.quickLt a b`.
fn quick_lt(a: &Obj, b: &Obj) -> bool {
    use lean_types::init::prelude::Name;
    lean_containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
        == core::cmp::Ordering::Less
}

/// `Array.binSearchContains as k Name.quickLt` over a sorted array.
fn bin_search_contains(items: &[Obj], k: &Obj) -> bool {
    if items.is_empty() {
        return false;
    }
    // `binSearchAux`: `lo ≤ hi`, midpoint `(lo + hi) / 2`.
    let (mut lo, mut hi) = (0usize, items.len() - 1);
    loop {
        let m = (lo + hi) / 2;
        let a = &items[m];
        if quick_lt(a, k) {
            lo = m + 1;
        } else if quick_lt(k, a) {
            if m == 0 {
                return false;
            }
            hi = m - 1;
        } else {
            return true;
        }
        if lo > hi {
            return false;
        }
    }
}

/// `Lake.OrderedTagAttribute.hasTag attr env decl`: an imported declaration's tag is looked up
/// in its module's (sorted) entries, a local one in the extension's state.
pub fn has_tag(
    attr: &Obj,
    env: lean_types::lean::environment::LeanEnvironment,
    decl: &lean_types::init::prelude::Name,
) -> bool {
    let (env, decl) = (env.into_obj(), decl.as_obj());
    let empty = LArray::<Obj>::from_vec(Vec::new()).into_obj();
    let ext = field(attr, 1);
    match get_module_idx_for(&env, decl).ctor() {
        None => {
            let to_ext = field(&ext, 0);
            let async_mode = field(&to_ext, 2);
            let s = persistent_get_state(empty, &ext, env, &async_mode, Obj::boxed(0), 0);
            use lean_types::init::prelude::Name;
            names(s).iter().any(|n| {
                lean_calls::init::prelude::name_beq(Name::cast_ref(n), Name::cast_ref(decl))
            })
        }
        Some(c) => {
            let entries = persistent_get_module_entries(empty, &ext, &env, c.field(0), 0);
            bin_search_contains(&names(entries), decl)
        }
    }
}

/// `Lake.OrderedTagAttribute.getAllEntries attr env`: every imported module's entries, then the
/// local ones.
pub fn get_all_entries(
    attr: &Obj,
    env: lean_types::lean::environment::LeanEnvironment,
) -> LArray<lean_types::init::prelude::Name> {
    let env = env.into_obj();
    let ext = field(attr, 1);
    let to_ext = field(&ext, 0);
    let async_mode = field(&to_ext, 2);
    let inst = inst_inhabited_persistent_state(LArray::<Obj>::from_vec(Vec::new()).into_obj());
    let s = env_ext_get_state_unsafe(&inst, &to_ext, env, &async_mode, Obj::boxed(0), 0);
    let mut out: Vec<Obj> = Vec::new();
    for mod_entries in names(field(&s, 0)) {
        out.extend(names(mod_entries));
    }
    out.extend(names(field(&s, 1)));
    LArray::from_obj(LArray::from_vec(out).into_obj())
}
