//! Port of Lake's `Lake.Build.InitFacets` (`src/lake/Lake/Build/InitFacets.lean`, Copyright (c)
//! 2025 Mac Malone, Apache 2.0): `initFacetConfigs`, the initial facet map, built once per
//! process (spec 002 FR16) from the facet groups' compiled globals.

#![forbid(unsafe_code)]

use lean_obj::{LeanLazy, Obj};

lean_obj::import! {
    /// `Lake.FacetConfigMap.insert` (the facet's name, its configuration, the map).
    fn facet_config_map_insert(name: Obj, cfg: Obj, map: Obj) -> Obj = "l_Lake_FacetConfigMap_insert";
}

lean_obj::global! {
    pub static MODULE_FACETS: Obj = "l_Lake_Module_initFacetConfigs";
    pub static PACKAGE_FACETS: Obj = "l_Lake_Package_initFacetConfigs";
    pub static LIBRARY_FACETS: Obj = "l_Lake_LeanLib_initFacetConfigs";
    pub static EXE_FACETS: Obj = "l_Lake_LeanExe_initFacetConfigs";
    pub static EXTERN_LIB_FACETS: Obj = "l_Lake_ExternLib_initFacetConfigs";
    pub static INPUT_FILE_FACETS: Obj = "l_Lake_InputFile_initFacetConfigs";
    pub static INPUT_DIR_FACETS: Obj = "l_Lake_InputDir_initFacetConfigs";
}

/// `initFacetConfigs.insert group map`: `group.foldl (init := map) fun m _ v =>
/// m.insert v.toFacetConfig`, in key order (a `DTreeMap.Internal.Impl`: `inner size k v l r` is
/// constructor 0, `leaf` the scalar 1; `toFacetConfig` is the identity at runtime).
fn insert_group(map: Obj, group: &Obj) -> Obj {
    let mut map = map;
    let mut t = group.clone();
    loop {
        let node = match t.ctor() {
            Some(c) if c.tag() == 0 => (
                c.field(1).clone(),
                c.field(2).clone(),
                c.field(3).clone(),
                c.field(4).clone(),
            ),
            _ => return map,
        };
        let (k, v, l, r) = node;
        map = insert_group(map, &l);
        map = facet_config_map_insert(k, v, map);
        t = r;
    }
}

/// `Lake.initFacetConfigs`: the module, package, library, executable, external library, input
/// file and input directory facets, in that order, over `DNameMap.empty`.
#[lean_obj::lean_export("Lake.initFacetConfigs", module = "Lake.Build.InitFacets")]
pub fn init_facet_configs() -> Obj {
    static MAP: LeanLazy<Obj> = LeanLazy::new(|| {
        [
            &MODULE_FACETS,
            &PACKAGE_FACETS,
            &LIBRARY_FACETS,
            &EXE_FACETS,
            &EXTERN_LIB_FACETS,
            &INPUT_FILE_FACETS,
            &INPUT_DIR_FACETS,
        ]
        .into_iter()
        .fold(Obj::boxed(1), |m, g| insert_group(m, g.get()))
    });
    MAP.get().clone()
}

/// `m.insert k v` on a `DNameMap` (`Std.DTreeMap.Internal.Impl.insert` under `Name.quickCmp`, as the
/// facet groups' compiled specializations do).
pub(crate) fn dname_map_insert(k: Obj, v: Obj, m: Obj) -> Obj {
    use slean_rt::containers::TreeMapExt;
    type NameMap =
        lean_types::lean_std::data::tree_map::basic::TreeMap<lean_types::init::prelude::Name, Obj>;
    NameMap::from_obj(m)
        .insert(
            slean_rt::containers::name::quick_cmp,
            lean_types::init::prelude::Name::from_obj(k),
            v,
        )
        .into_obj()
}
