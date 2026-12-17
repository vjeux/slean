//! Port of Lake's `Lake.Build.Store` (`src/lake/Lake/Build/Store.lean`): the build store and its
//! deprecated facet collectors. `collectModuleFacetMap` (a name map insertion) stays compiled.
//!
//! A `BuildStore` is a `DTreeMap` from build keys to jobs: a leaf (`box 1`) or an inner node
//! `[size, key, job, left, right]`, visited in order. A facet key is `BuildKey.facet target
//! facet` (tag 4); its target is a `module` (0), `package` (1), `packageModule` (2) or
//! `packageTarget` (3) key.

use lean_obj::{LArray, Obj, Value};
use lean_types::containers::{OptionApi, ProdApi};
use lean_types::init::prelude::Name;
use lean_types::lean_std::data::d_tree_map::basic::DTreeMap;
use lean_types::{Option as LOption, Prod};

/// The store's entries in key order.
fn entries(t: &Obj, out: &mut Vec<(Obj, Obj)>) {
    if let Some(c) = t.ctor() {
        entries(c.field(3), out);
        out.push((c.field(1).clone(), c.field(2).clone()));
        entries(c.field(4), out);
    }
}

/// A facet key's target key and facet name.
fn facet_parts(k: &Obj) -> Option<(&Obj, &Name)> {
    let c = k.ctor()?;
    (c.tag() == 4).then(|| (c.field(0), Name::cast_ref(c.field(1))))
}

fn is(f: &Name, facet: &Name) -> bool {
    lean_types::externs::init::prelude::name_beq(f, facet)
}

fn module_facet(facet: &Name, k: &Obj) -> Option<Name> {
    let (target, f) = facet_parts(k)?;
    let t = target.ctor()?;
    let m = match t.tag() {
        0 => t.field(0),
        2 => t.field(1),
        _ => return None,
    };
    is(f, facet).then(|| Name::cast_ref(m).clone())
}

fn facet_of_target(facet: &Name, k: &Obj, tag: u8) -> bool {
    facet_parts(k)
        .is_some_and(|(target, f)| target.ctor().is_some_and(|t| t.tag() == tag) && is(f, facet))
}

/// `_private.Lake.Build.Store.0.Lake.BuildStore.getModuleFacetJob? facet k v`.
#[lean_obj::lean_export("_private.Lake.Build.Store.0.Lake.BuildStore.getModuleFacetJob?", erased = [0, 2], boxed, red_arg(x1 borrowed, x3, x4), red_arg_boxed)]
pub fn get_module_facet_job_q(facet: &Name, k: Obj, v: Obj) -> LOption<Prod<Name, Obj>> {
    LOption::from_option(module_facet(facet, &k).map(|m| Prod::new(m, v)))
}

/// `_private.Lake.Build.Store.0.Lake.BuildStore.getPackageFacetJob? facet k v`.
#[lean_obj::lean_export("_private.Lake.Build.Store.0.Lake.BuildStore.getPackageFacetJob?", erased = [0, 2], boxed, red_arg(x1 borrowed, x3, x4), red_arg_boxed)]
pub fn get_package_facet_job_q(facet: &Name, k: Obj, v: Obj) -> LOption<Obj> {
    LOption::from_option(facet_of_target(facet, &k, 1).then_some(v))
}

/// `_private.Lake.Build.Store.0.Lake.BuildStore.getTargetFacetJob? facet k v`.
#[lean_obj::lean_export("_private.Lake.Build.Store.0.Lake.BuildStore.getTargetFacetJob?", erased = [0, 2], boxed, red_arg(x1 borrowed, x3 borrowed, x4), red_arg_boxed)]
pub fn get_target_facet_job_q(facet: &Name, k: &Obj, v: Obj) -> LOption<Obj> {
    LOption::from_option(facet_of_target(facet, k, 3).then_some(v))
}

fn collect(store: &DTreeMap<Obj, Obj>, keep: impl Fn(&Obj) -> bool) -> LArray<Obj> {
    let mut all = Vec::new();
    entries(store.as_obj(), &mut all);
    LArray::from_vec(
        all.into_iter()
            .filter(|(k, _)| keep(k))
            .map(|(_, v)| v)
            .collect(),
    )
}

/// `Lake.BuildStore.collectModuleFacetArray self facet` (deprecated).
#[lean_obj::lean_export("Lake.BuildStore.collectModuleFacetArray", erased = [0, 3], red_arg(x1, x2))]
pub fn collect_module_facet_array(store: DTreeMap<Obj, Obj>, facet: Name) -> LArray<Obj> {
    collect(&store, |k| module_facet(&facet, k).is_some())
}

/// `Lake.BuildStore.collectPackageFacetArray self facet` (deprecated).
#[lean_obj::lean_export("Lake.BuildStore.collectPackageFacetArray", erased = [0, 3], red_arg(x1, x2))]
pub fn collect_package_facet_array(store: DTreeMap<Obj, Obj>, facet: Name) -> LArray<Obj> {
    collect(&store, |k| facet_of_target(&facet, k, 1))
}

/// `Lake.BuildStore.collectTargetFacetArray self facet` (deprecated).
#[lean_obj::lean_export("Lake.BuildStore.collectTargetFacetArray", erased = [0, 3], red_arg(x1, x2))]
pub fn collect_target_facet_array(store: DTreeMap<Obj, Obj>, facet: Name) -> LArray<Obj> {
    collect(&store, |k| facet_of_target(&facet, k, 3))
}

/// `Lake.BuildStore.empty`.
#[lean_obj::lean_export("Lake.BuildStore.empty", module = "Lake.Build.Store")]
pub fn build_store_empty() -> DTreeMap<Obj, Obj> {
    DTreeMap::from_obj(Obj::boxed(1))
}

/// `Lake.BuildStore.collectModuleFacetMap self facet` (deprecated): the jobs of the facet by
/// module name (a later key's job replacing an earlier one's).
#[lean_obj::lean_export("Lake.BuildStore.collectModuleFacetMap", erased = [0, 3], red_arg(x1, x2))]
pub fn collect_module_facet_map(store: DTreeMap<Obj, Obj>, facet: Name) -> Obj {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt;
    let mut all = Vec::new();
    entries(store.as_obj(), &mut all);
    let mut map = TreeMap::<Name, Obj>::empty();
    for (k, v) in all {
        if let Some(m) = module_facet(&facet, &k) {
            map = map.insert(slean_rt::containers::name::quick_cmp, m, v);
        }
    }
    map.into_obj()
}

/// `Lake.BuildStore.collectSharedExternLibs self`: the jobs of the extern libraries' `shared`
/// facet (`externLib.shared`).
#[lean_obj::lean_export("Lake.BuildStore.collectSharedExternLibs", erased = [0, 2], red_arg(x1))]
pub fn collect_shared_extern_libs(store: DTreeMap<Obj, Obj>) -> LArray<Obj> {
    use lean_types::init::prelude::NameApi;
    let facet = Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::new("externLib")),
        lean_obj::LString::new("shared"),
    );
    collect_target_facet_array(store, facet)
}
