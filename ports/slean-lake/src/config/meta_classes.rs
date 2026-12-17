//! Port of Lake's `Lake.Config.MetaClasses` (`src/lake/Lake/Config/MetaClasses.lean`, Copyright
//! Mac Malone, Apache 2.0): `mkFieldDefault` and the `ConfigField` instance through a
//! `ConfigParent` (each projection composed with the parent's).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

lean_obj::import! {
    pap fn get_pap(field: Obj, parent: Obj) -> Closure = "l_Lake_instConfigFieldOfConfigParent___redArg___lam__0" / 3;
    pap fn set_pap(parent: Obj, field: Obj) -> Closure = "l_Lake_instConfigFieldOfConfigParent___redArg___lam__1" / 4;
    pap fn modify_pap(parent: Obj, field: Obj) -> Closure = "l_Lake_instConfigFieldOfConfigParent___redArg___lam__2" / 4;
    pap fn mk_default_pap(field: Obj, parent: Obj) -> Closure = "l_Lake_instConfigFieldOfConfigParent___redArg___lam__3" / 3;
}

fn proj(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a ConfigProj").field(i).clone()
}

fn app(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

/// `Lake.mkFieldDefault name cfg`: `field.mkDefault cfg`.
#[lean_obj::lean_export("Lake.mkFieldDefault", erased = [0, 1], boxed, red_arg(x3, x4))]
pub fn mk_field_default(_name: &lean_types::init::prelude::Name, field: Obj, cfg: Obj) -> Obj {
    app(&proj(&field, 3), vec![cfg])
}

/// `Lake.instConfigFieldOfConfigParent`: the field of the parent, through the parent's projection.
#[lean_obj::lean_export("Lake.instConfigFieldOfConfigParent", erased = [0, 1, 3], boxed, red_arg(x4, x5))]
pub fn inst_config_field_of_config_parent(
    _name: &lean_types::init::prelude::Name,
    parent: Obj,
    field: Obj,
) -> Obj {
    Obj::new_ctor(
        0,
        [
            get_pap(field.clone(), parent.clone()).into_obj(),
            set_pap(parent.clone(), field.clone()).into_obj(),
            modify_pap(parent.clone(), field.clone()).into_obj(),
            mk_default_pap(field, parent).into_obj(),
        ],
        0,
    )
    .finish()
}

/// `_lam_0 field parent s`: `field.get (parent.get s)`.
#[lean_obj::lean_export("Lake.instConfigFieldOfConfigParent._redArg._lam_0")]
pub fn get_lam(field: Obj, parent: Obj, s: Obj) -> Obj {
    app(&proj(&field, 0), vec![app(&proj(&parent, 0), vec![s])])
}

/// `_lam_1 parent field a s`: `parent.modify (field.set a) s`.
#[lean_obj::lean_export("Lake.instConfigFieldOfConfigParent._redArg._lam_1")]
pub fn set_lam(parent: Obj, field: Obj, a: Obj, s: Obj) -> Obj {
    app(&proj(&parent, 2), vec![app(&proj(&field, 1), vec![a]), s])
}

/// `_lam_2 parent field f s`: `parent.modify (field.modify f) s`.
#[lean_obj::lean_export("Lake.instConfigFieldOfConfigParent._redArg._lam_2")]
pub fn modify_lam(parent: Obj, field: Obj, f: Obj, s: Obj) -> Obj {
    app(&proj(&parent, 2), vec![app(&proj(&field, 2), vec![f]), s])
}

/// `_lam_3 field parent s`: `field.mkDefault (parent.get s)`.
#[lean_obj::lean_export("Lake.instConfigFieldOfConfigParent._redArg._lam_3")]
pub fn mk_default_lam(field: Obj, parent: Obj, s: Obj) -> Obj {
    app(&proj(&field, 3), vec![app(&proj(&parent, 0), vec![s])])
}

/// `ConfigInfo.fieldMap`'s default (`fields.foldl (init := ∅) fun m i => m.insert i.name i`), one
/// step: the field's information under its name (`ConfigFieldInfo.name`, its first field). The
/// `instConfigInfo` the `configuration` command makes (Lake/Config/Meta.lean) closes over it as
/// its `_lam_0`.
#[lean_obj::lean_export("Lake.WorkspaceConfig.instConfigInfo._lam_0")]
#[lean_obj::lean_export("Lake.InputFileConfig.instConfigInfo._lam_0")]
#[lean_obj::lean_export("Lake.LeanExeConfig.instConfigInfo._lam_0")]
pub fn config_info_field_map_insert(m: Obj, info: Obj) -> Obj {
    use lean_types::init::prelude::Name;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;
    let name = Name::from_obj(proj(&info, 0));
    TreeMap::<Name, Obj>::from_obj(m)
        .insert(slean_rt::containers::name::quick_cmp, name, info)
        .into_obj()
}
