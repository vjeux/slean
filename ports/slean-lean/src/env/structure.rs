//! Lean/Structure.lean: the structure queries over `structureExt` (imported entries sorted by
//! `Name.quickLt`, binary-searched; the local `PersistentHashMap`), field and parent lookups,
//! default/autoParam function names, paths to base structures and the non-recursive structure
//! tests. Registration (`registerStructure`, `setStructureParents`) and the resolution orders
//! stay Lean's.

use crate::env::environment::{contains, find_q, get_module_entries, get_module_idx_for_q};
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name, NameApi};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::declaration::{
    ConstantInfoView, ConstructorVal, ConstructorValApi, InductiveValApi,
};
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, OLeanLevel, PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::lean::structure::{
    StructureFieldInfo, StructureFieldInfoApi, StructureInfo, StructureInfoApi,
    StructureParentInfo, StructureParentInfoApi,
};
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};
use slean_leanobj::fx::FxHashSet as HashSet;
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::name::quick_cmp;
use std::cmp::Ordering;

type LOption<T> = lean_types::Option<T>;
type Ext = PersistentEnvExtension<Obj, Obj, Obj>;
type InfoMap = PersistentHashMap<Name, StructureInfo>;

/// The suffixes `_flat_ctor`, `_default`, `_inherited_default`, `_autoParam` (closed names).
static FLAT_CTOR: LeanLazy<Name> = LeanLazy::new(|| atom("_flat_ctor"));
static DEFAULT: LeanLazy<Name> = LeanLazy::new(|| atom("_default"));
static INHERITED_DEFAULT: LeanLazy<Name> = LeanLazy::new(|| atom("_inherited_default"));
static AUTO_PARAM: LeanLazy<Name> = LeanLazy::new(|| atom("_autoParam"));
fn atom(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

/// `StructureFieldInfo.lt i₁ i₂`: by `Name.quickLt` on the field names.
#[lean_obj::lean_export("Lean.StructureFieldInfo.lt", boxed)]
pub fn field_info_lt(a: &StructureFieldInfo, b: &StructureFieldInfo) -> bool {
    quick_cmp(a.field_name(), b.field_name()) == Ordering::Less
}
/// `StructureInfo.lt i₁ i₂`: by `Name.quickLt` on the structure names.
#[lean_obj::lean_export("Lean.StructureInfo.lt", boxed)]
pub fn structure_info_lt(a: &StructureInfo, b: &StructureInfo) -> bool {
    quick_cmp(a.struct_name(), b.struct_name()) == Ordering::Less
}
/// `Array.binSearch` by `Name.quickLt` on `key`: Lean's index sequence.
fn bin_search<'a, T: Value>(
    as_: &'a LArray<T>,
    k: &Name,
    key: impl Fn(&T) -> &Name,
) -> Option<&'a T> {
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
                if m < hi {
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
fn field_info_of(info: &StructureInfo, field: &Name) -> Option<StructureFieldInfo> {
    bin_search(info.field_info(), field, |f| f.field_name()).cloned()
}
/// `StructureInfo.getProjFn? info i`.
#[lean_obj::lean_export("Lean.StructureInfo.getProjFn?", boxed)]
pub fn get_proj_fn_q(info: &StructureInfo, i: &Nat) -> LOption<Name> {
    let names = info.field_names();
    LOption::from_option(
        i.to_u64()
            .and_then(|i| names.get(usize::try_from(i).ok()?))
            .and_then(|f| field_info_of(info, f))
            .map(|fi| fi.proj_fn().clone()),
    )
}
fn ext() -> &'static Ext {
    Ext::cast_ref(
        crate::lean_globals::lean::structure::STRUCTURE_EXT
            .get()
            .as_obj(),
    )
}
/// The `Inhabited (Unit × StructureState)` of `structureExt`'s reads: `((), {})`.
fn state_inst() -> Inhabited<Obj> {
    Inhabited::mk(STATE_DEFAULT.get().clone())
}
static STATE_DEFAULT: LeanLazy<Obj> =
    LeanLazy::new(|| Prod::<Obj, Obj>::new(Obj::boxed(0), InfoMap::empty().into_obj()).into_obj());
fn structure_info(env: &LeanEnvironment, n: &Name) -> Option<StructureInfo> {
    let ext = ext();
    match get_module_idx_for_q(env, n).get() {
        Some(m) => {
            let es = get_module_entries(state_inst(), ext, env, m, OLeanLevel::Exported);
            bin_search(&es, n, |o| StructureInfo::cast_ref(o).struct_name())
                .map(|o| StructureInfo::cast_ref(o).clone())
        }
        None => {
            let mode = ext.to_env_extension().async_mode().clone();
            let s = crate::env::environment::persistent_state_ref(
                || STATE_DEFAULT.get().clone(),
                ext,
                env,
                &mode,
                &Name::anonymous(),
                false,
            );
            InfoMap::cast_ref(Prod::<Obj, Obj>::cast_ref(&s).snd())
                .find(n)
                .cloned()
        }
    }
}
/// `getStructureInfo? env structName`.
#[lean_obj::lean_export("Lean.getStructureInfo?")]
pub fn get_structure_info_q(env: LeanEnvironment, n: Name) -> LOption<StructureInfo> {
    LOption::from_option(structure_info(&env, &n))
}
/// `getStructureInfo env structName`; not a structure is the source's `panic!`
/// (Lean/Structure.lean:147), returning `default`.
#[lean_obj::lean_export("Lean.getStructureInfo")]
pub fn get_structure_info(env: LeanEnvironment, n: Name) -> StructureInfo {
    match structure_info(&env, &n) {
        Some(i) => i,
        None => crate::data::panic::panic_with_pos(
            ::lean_types::lean::structure::lean_inst_inhabited_structure_info_default::<
                crate::data::derive_rt::Rt,
            >(),
            "Lean.Structure",
            "Lean.getStructureInfo",
            147,
            4,
            "structure expected",
        ),
    }
}
fn info_or_panic(env: &LeanEnvironment, n: &Name) -> StructureInfo {
    get_structure_info(env.clone(), n.clone())
}
/// `getStructureCtor env constName`: a non-structure (or an ill-formed one) is one of the source's
/// `panic!`s (Lean/Structure.lean:161-162), returning `default`.
#[lean_obj::lean_export("Lean.getStructureCtor")]
pub fn get_structure_ctor(env: LeanEnvironment, n: Name) -> ConstructorVal {
    let ill_formed = |line: u64, col: u64, msg: &str| {
        crate::data::panic::panic_with_pos(
            ::lean_types::lean::declaration::lean_inst_inhabited_constructor_val_default::<
                crate::data::derive_rt::Rt,
            >(),
            "Lean.Structure",
            "Lean.getStructureCtor",
            line,
            col,
            msg,
        )
    };
    let info = find_q(env.clone(), n.clone(), false);
    let Some(ConstantInfoView::InductInfo { val }) = info.get().map(|c| c.view()) else {
        return ill_formed(162, 9, "structure expected");
    };
    let Some(ctor) = single(val.ctors()) else {
        return ill_formed(162, 9, "structure expected");
    };
    let ctor_info = find_q(env.clone(), ctor.clone(), false);
    match ctor_info.get().map(|c| c.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => val.clone(),
        _ => ill_formed(161, 11, "ill-formed environment"),
    }
}
fn single(l: &List<Name>) -> Option<&Name> {
    let mut it = l.iter();
    let first = it.next()?;
    it.next().is_none().then_some(first)
}
/// `getStructureFields env structName`.
#[lean_obj::lean_export("Lean.getStructureFields")]
pub fn get_structure_fields(env: LeanEnvironment, n: Name) -> LArray<Name> {
    info_or_panic(&env, &n).field_names().clone()
}
fn field_info(env: &LeanEnvironment, s: &Name, f: &Name) -> Option<StructureFieldInfo> {
    structure_info(env, s).and_then(|i| field_info_of(&i, f))
}
/// `getFieldInfo? env structName fieldName`.
#[lean_obj::lean_export("Lean.getFieldInfo?")]
pub fn get_field_info_q(env: LeanEnvironment, s: Name, f: Name) -> LOption<StructureFieldInfo> {
    LOption::from_option(field_info(&env, &s, &f))
}
fn subobject_field(env: &LeanEnvironment, s: &Name, f: &Name) -> Option<Name> {
    field_info(env, s, f).and_then(|fi| fi.subobject_q().get().cloned())
}
/// `isSubobjectField? env structName fieldName`.
#[lean_obj::lean_export("Lean.isSubobjectField?")]
pub fn is_subobject_field_q(env: LeanEnvironment, s: Name, f: Name) -> LOption<Name> {
    LOption::from_option(subobject_field(&env, &s, &f))
}
/// `getStructureParentInfo env structName`.
#[lean_obj::lean_export("Lean.getStructureParentInfo")]
pub fn get_structure_parent_info(env: LeanEnvironment, n: Name) -> LArray<StructureParentInfo> {
    info_or_panic(&env, &n).parent_info().clone()
}
fn subobjects(env: &LeanEnvironment, n: &Name) -> Vec<Name> {
    info_or_panic(env, n)
        .field_names()
        .iter()
        .filter_map(|f| subobject_field(env, n, f))
        .collect()
}
/// `getStructureSubobjects env structName`.
#[lean_obj::lean_export("Lean.getStructureSubobjects")]
pub fn get_structure_subobjects(env: LeanEnvironment, n: Name) -> LArray<Name> {
    LArray::from_vec(subobjects(&env, &n))
}
fn find_field(env: &LeanEnvironment, s: &Name, f: &Name) -> Option<Name> {
    if info_or_panic(env, s).field_names().iter().any(|x| x == f) {
        return Some(s.clone());
    }
    subobjects(env, s)
        .iter()
        .find_map(|p| find_field(env, p, f))
}
/// `findField? env structName fieldName`.
#[lean_obj::lean_export("Lean.findField?", boxed)]
pub fn find_field_q(env: LeanEnvironment, s: Name, f: &Name) -> LOption<Name> {
    LOption::from_option(find_field(&env, &s, f))
}
/// `findParentProjStruct? env structName projName`.
#[lean_obj::lean_export("Lean.findParentProjStruct?", boxed)]
pub fn find_parent_proj_struct_q(env: LeanEnvironment, s: Name, proj: &Name) -> LOption<Name> {
    let s = &s;
    fn go(env: &LeanEnvironment, s: &Name, proj: &Name, seen: &mut HashSet<Name>) -> Option<Name> {
        if seen.contains(s) {
            return None;
        }
        let parents = info_or_panic(env, s).parent_info().clone();
        if let Some(p) = parents
            .iter()
            .find(|p| crate::data::data::name::is_suffix_of(proj, p.proj_fn()))
        {
            return Some(p.struct_name().clone());
        }
        seen.insert(s.clone());
        parents
            .iter()
            .find_map(|p| go(env, p.struct_name(), proj, seen))
    }
    LOption::from_option(go(&env, s, proj, &mut HashSet::default()))
}
/// `mkFlatCtorOfStructCtorName structCtorName`.
#[lean_obj::lean_export("Lean.mkFlatCtorOfStructCtorName")]
pub fn mk_flat_ctor_of_struct_ctor_name(n: Name) -> Name {
    slean_init::core_data::init::prelude::name_append(n, FLAT_CTOR.get().clone())
}
fn flattened(env: &LeanEnvironment, s: &Name, acc: &mut Vec<Name>, include: bool) {
    for f in info_or_panic(env, s).field_names().iter() {
        match subobject_field(env, s, f) {
            Some(parent) => {
                if include {
                    acc.push(f.clone());
                }
                flattened(env, &parent, acc, include);
            }
            None => acc.push(f.clone()),
        }
    }
}
/// `getStructureFieldsFlattened env structName includeSubobjectFields`.
#[lean_obj::lean_export("Lean.getStructureFieldsFlattened", boxed)]
pub fn get_structure_fields_flattened(
    env: LeanEnvironment,
    s: Name,
    include: bool,
) -> LArray<Name> {
    let mut v = Vec::new();
    flattened(&env, &s, &mut v, include);
    LArray::from_vec(v)
}
/// `isStructure env constName`.
#[lean_obj::lean_export("Lean.isStructure", boxed)]
pub fn is_structure(env: LeanEnvironment, n: Name) -> bool {
    structure_info(&env, &n).is_some()
}
fn proj_fn_for_field(env: &LeanEnvironment, s: &Name, f: &Name) -> Option<Name> {
    field_info(env, s, f).map(|fi| fi.proj_fn().clone())
}
/// `getProjFnForField? env structName fieldName`.
#[lean_obj::lean_export("Lean.getProjFnForField?")]
pub fn get_proj_fn_for_field_q(env: LeanEnvironment, s: Name, f: Name) -> LOption<Name> {
    LOption::from_option(proj_fn_for_field(&env, &s, &f))
}
/// `mkDefaultFnOfProjFn projFn`.
#[lean_obj::lean_export("Lean.mkDefaultFnOfProjFn")]
pub fn mk_default_fn_of_proj_fn(p: Name) -> Name {
    slean_init::core_data::init::prelude::name_append(p, DEFAULT.get().clone())
}
/// `mkInheritedDefaultFnOfProjFn projFn`.
#[lean_obj::lean_export("Lean.mkInheritedDefaultFnOfProjFn")]
pub fn mk_inherited_default_fn_of_proj_fn(p: Name) -> Name {
    slean_init::core_data::init::prelude::name_append(p, INHERITED_DEFAULT.get().clone())
}
/// `mkAutoParamFnOfProjFn projFn`.
#[lean_obj::lean_export("Lean.mkAutoParamFnOfProjFn")]
pub fn mk_auto_param_fn_of_proj_fn(p: Name) -> Name {
    slean_init::core_data::init::prelude::name_append(p, AUTO_PARAM.get().clone())
}
/// `getFnForFieldUsing? mkName env structName fieldName`.
fn fn_for_field_using(
    mk: fn(Name) -> Name,
    env: &LeanEnvironment,
    s: &Name,
    f: &Name,
) -> Option<Name> {
    let def_fn = match proj_fn_for_field(env, s, f) {
        Some(p) => mk(p),
        None => mk(slean_init::core_data::init::prelude::name_append(
            s.clone(),
            f.clone(),
        )),
    };
    contains(env.clone(), def_fn.clone(), true).then_some(def_fn)
}
/// `getDefaultFnForField? env structName fieldName`.
#[lean_obj::lean_export("Lean.getDefaultFnForField?")]
pub fn get_default_fn_for_field_q(env: LeanEnvironment, s: Name, f: Name) -> LOption<Name> {
    LOption::from_option(fn_for_field_using(mk_default_fn_of_proj_fn, &env, &s, &f))
}
/// `getEffectiveDefaultFnForField? env structName fieldName`.
#[lean_obj::lean_export("Lean.getEffectiveDefaultFnForField?")]
pub fn get_effective_default_fn_for_field_q(
    env: LeanEnvironment,
    s: Name,
    f: Name,
) -> LOption<Name> {
    let (s, f) = (&s, &f);
    LOption::from_option(
        fn_for_field_using(mk_default_fn_of_proj_fn, &env, s, f)
            .or_else(|| fn_for_field_using(mk_inherited_default_fn_of_proj_fn, &env, s, f)),
    )
}
/// `getAutoParamFnForField? env structName fieldName`.
#[lean_obj::lean_export("Lean.getAutoParamFnForField?")]
pub fn get_auto_param_fn_for_field_q(env: LeanEnvironment, s: Name, f: Name) -> LOption<Name> {
    LOption::from_option(fn_for_field_using(
        mk_auto_param_fn_of_proj_fn,
        &env,
        &s,
        &f,
    ))
}
/// `getPathToBaseStructure? env baseStructName structName`: a depth-first search through the
/// subobject fields, then the parents, with one visited set threaded through (`OptionT` over
/// `StateM`, whose failed branches keep their state).
#[lean_obj::lean_export("Lean.getPathToBaseStructure?", boxed)]
pub fn get_path_to_base_structure_q(
    env: LeanEnvironment,
    base: &Name,
    s: Name,
) -> LOption<List<Name>> {
    let s = &s;
    fn go(
        env: &LeanEnvironment,
        base: &Name,
        s: &Name,
        path: Vec<Name>,
        seen: &mut HashSet<Name>,
    ) -> Option<Vec<Name>> {
        if base == s {
            return Some(path);
        }
        if seen.contains(s) {
            return None;
        }
        seen.insert(s.clone());
        let info = structure_info(env, s)?;
        for field in info.field_info().iter() {
            if let Some(parent) = field.subobject_q().get() {
                let mut p = path.clone();
                p.push(field.proj_fn().clone());
                if let Some(r) = go(env, base, parent, p, seen) {
                    return Some(r);
                }
            }
        }
        for parent in info.parent_info().iter() {
            let mut p = path.clone();
            p.push(parent.proj_fn().clone());
            if let Some(r) = go(env, base, parent.struct_name(), p, seen) {
                return Some(r);
            }
        }
        None
    }
    // `path` holds the projections outermost first: Lean's consed list, reversed at the end.
    LOption::from_option(go(&env, base, s, Vec::new(), &mut HashSet::default()).map(List::from_vec))
}
/// `hasEta env constName` (Lean v4.38.0-rc2): `constName` is an inductive type whose `hasEta` tag
/// is set (a non-recursive type with one constructor and no indices, with the kernel's eta rule).
#[lean_obj::lean_export("Lean.hasEta", boxed)]
pub fn has_eta(env: LeanEnvironment, n: Name) -> bool {
    match find_q(env, n, false).get().map(|c| c.view()) {
        Some(ConstantInfoView::InductInfo { val }) => val.has_eta(),
        _ => false,
    }
}
/// The single constructor of a non-recursive inductive type without indices.
fn non_rec_ctor(env: &LeanEnvironment, n: &Name) -> Option<Name> {
    match find_q(env.clone(), n.clone(), false)
        .get()
        .map(|c| c.view())
    {
        Some(ConstantInfoView::InductInfo { val })
            if !val.is_rec() && val.num_indices().to_u64() == Some(0) =>
        {
            single(val.ctors()).cloned()
        }
        _ => None,
    }
}
/// `isNonRecStructure env constName`.
#[lean_obj::lean_export("Lean.isNonRecStructure", boxed)]
pub fn is_non_rec_structure(env: LeanEnvironment, n: Name) -> bool {
    non_rec_ctor(&env, &n).is_some()
}
/// `getNonRecStructureCtor? env constName`: a non-constructor in an ill-formed environment is the
/// source's `panic!` (Lean/Structure.lean:382), returning `default` (`none`).
#[lean_obj::lean_export("Lean.getNonRecStructureCtor?")]
pub fn get_non_rec_structure_ctor_q(env: LeanEnvironment, n: Name) -> LOption<ConstructorVal> {
    match non_rec_ctor(&env, &n) {
        None => LOption::from_option(None),
        Some(c) => match find_q(env.clone(), c, false).get().map(|c| c.view()) {
            Some(ConstantInfoView::CtorInfo { val }) => LOption::from_option(Some(val.clone())),
            _ => crate::data::panic::panic_with_pos(
                LOption::from_option(None),
                "Lean.Structure",
                "Lean.getNonRecStructureCtor?",
                382,
                11,
                "ill-formed environment",
            ),
        },
    }
}
/// `getNonRecStructureNumFields env constName`: 0 when not such a structure.
#[lean_obj::lean_export("Lean.getNonRecStructureNumFields")]
pub fn get_non_rec_structure_num_fields(env: LeanEnvironment, n: Name) -> Nat {
    match non_rec_ctor(&env, &n) {
        Some(c) => match find_q(env.clone(), c, false).get().map(|c| c.view()) {
            Some(ConstantInfoView::CtorInfo { val }) => val.num_fields().clone(),
            _ => Nat::from_u64(0),
        },
        None => Nat::from_u64(0),
    }
}

/// `getProjFnInfoForField? env structName fieldName`: the field's projection and its info.
#[lean_obj::lean_export("Lean.getProjFnInfoForField?")]
pub fn get_proj_fn_info_for_field_q(
    env: LeanEnvironment,
    s: Name,
    f: Name,
) -> LOption<lean_types::Prod<Name, lean_types::lean::proj_fns::ProjectionFunctionInfo>> {
    use lean_types::ProdApi;
    let Some(proj) = get_proj_fn_for_field_q(env.clone(), s, f).get().cloned() else {
        return LOption::none();
    };
    match crate::core::proj_fns::get_projection_fn_info_q(env, proj.clone()).get() {
        Some(info) => LOption::some(lean_types::Prod::new(proj, info.clone())),
        None => LOption::none(),
    }
}

/// `getStructureResolutionOrder? env structName` (private): the cached resolution order.
#[lean_obj::lean_export("_private.Lean.Structure.0.Lean.getStructureResolutionOrder?", boxed)]
pub fn get_structure_resolution_order_q(
    env: LeanEnvironment,
    struct_name: &Name,
) -> LOption<LArray<Name>> {
    use lean_types::lean::environment::{EnvExtension, EnvExtensionApi};
    use lean_types::lean::structure::{StructureResolutionState, StructureResolutionStateApi};
    let ext = EnvExtension::<Obj>::from_obj(
        crate::lean_globals::lean::structure::STRUCTURE_RESOLUTION_EXT
            .get()
            .clone()
            .into_obj(),
    );
    let mode = ext.async_mode().clone();
    let inst = Inhabited::mk(PersistentHashMap::<Name, LArray<Name>>::empty().into_obj());
    let st = crate::env::environment::get_state_unsafe(
        &inst,
        &ext,
        env,
        &mode,
        Name::anonymous(),
        false,
    );
    let res = StructureResolutionState::cast_ref(&st).resolutions();
    LOption::from_option(
        PersistentHashMap::<Name, LArray<Name>>::cast_ref(res)
            .find(struct_name)
            .cloned(),
    )
}

/// `registerStructure env e`: the structure's info (field names in order, field infos sorted by
/// `StructureFieldInfo.lt`), logged by its name; a second registration is the source's panic,
/// returning `env`.
#[lean_obj::lean_export("Lean.registerStructure")]
pub fn register_structure(
    env: LeanEnvironment,
    e: lean_types::lean::structure::StructureDescr,
) -> LeanEnvironment {
    use lean_types::lean::structure::{StructureDescrApi, StructureFieldInfoApi, StructureInfoApi};
    let name = e.struct_name().clone();
    let ext = ext();
    let mode = ext.to_env_extension().async_mode().clone();
    // v4.36 registers a structure once (up to v4.35 its entry is added again).

    let s = crate::env::environment::persistent_state_ref(
        || STATE_DEFAULT.get().clone(),
        ext,
        &env,
        &mode,
        &Name::anonymous(),
        false,
    );
    if InfoMap::cast_ref(Prod::<Obj, Obj>::cast_ref(&s).snd()).contains(&name) {
        // The source's `panic!` (Lean/Structure.lean:116), whose `default` is `env` itself.
        let msg = format!(
            "structure `{}` is already registered",
            crate::data::panic::name_str(&name)
        );
        return crate::data::panic::panic_with_pos(
            env,
            "Lean.Structure",
            "Lean.registerStructure",
            116,
            4,
            &msg,
        );
    }

    let fields: Vec<StructureFieldInfo> = e.fields().iter().cloned().collect();
    let field_names: Vec<Name> = fields.iter().map(|f| f.field_name().clone()).collect();
    let mut sorted = fields;
    // Field names are distinct, so any sort by `lt` is `qsort`'s order.
    sorted.sort_by(|a, b| {
        if field_info_lt(a, b) {
            Ordering::Less
        } else if field_info_lt(b, a) {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    });
    let info = StructureInfo::mk(
        name.clone(),
        LArray::from_vec(field_names),
        LArray::from_vec(sorted),
        LArray::new(),
    );
    crate::env::environment::add_entry(
        ext.clone(),
        env,
        info.into_obj(),
        &mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::decl(name),
    )
}

/// The compiled entries of the private helpers above (Lean/Structure.lean).
pub mod exports {
    use super::*;

    /// `getStructureFieldsFlattenedAux env structName fullNames includeSubobjectFields`.
    #[lean_obj::lean_export("_private.Lean.Structure.0.Lean.getStructureFieldsFlattenedAux", boxed)]
    pub fn get_structure_fields_flattened_aux(
        env: LeanEnvironment,
        s: Name,
        full_names: LArray<Name>,
        include: bool,
    ) -> LArray<Name> {
        let mut v: Vec<Name> = full_names.iter().cloned().collect();
        flattened(&env, &s, &mut v, include);
        LArray::from_vec(v)
    }

    /// `getFnForFieldUsing? mkName env structName fieldName`, `mkName` a Lean function.
    #[lean_obj::lean_export("_private.Lean.Structure.0.Lean.getFnForFieldUsing?")]
    pub fn get_fn_for_field_using_q(
        mk_name: Obj,
        env: LeanEnvironment,
        s: Name,
        f: Name,
    ) -> LOption<Name> {
        let mk = lean_obj::closure::Closure::cast_ref(&mk_name);
        let def_fn = match proj_fn_for_field(&env, &s, &f) {
            Some(p) => Name::from_obj(mk.apply1(p.into_obj())),
            None => Name::from_obj(
                mk.apply1(slean_init::core_data::init::prelude::name_append(s, f).into_obj()),
            ),
        };
        LOption::from_option(contains(env, def_fn.clone(), true).then_some(def_fn))
    }

    type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;

    /// `findParentProjStruct?.go structName` at `StateM NameSet`: the result and the visited set.
    #[lean_obj::lean_export("_private.Lean.Structure.0.Lean.findParentProjStruct?.go", boxed)]
    pub fn find_parent_proj_struct_q_go(
        env: LeanEnvironment,
        proj: &Name,
        s: Name,
        visited: NameSet,
    ) -> Obj {
        use crate::data::data::name_map::basic::{name_set_contains, name_set_insert};
        fn go(
            env: &LeanEnvironment,
            proj: &Name,
            s: &Name,
            visited: NameSet,
        ) -> (Option<Name>, NameSet) {
            if name_set_contains(&visited, s) {
                return (None, visited);
            }
            let parents = get_structure_parent_info(env.clone(), s.clone());
            if let Some(p) = parents
                .iter()
                .find(|p| crate::data::data::name::is_suffix_of(proj, p.proj_fn()))
            {
                return (Some(p.struct_name().clone()), visited);
            }
            let mut visited = name_set_insert(visited, s.clone());
            for p in parents.iter() {
                let (r, v) = go(env, proj, p.struct_name(), visited);
                visited = v;
                if r.is_some() {
                    return (r, visited);
                }
            }
            (None, visited)
        }
        let (r, v) = go(&env, proj, &s, visited);
        Prod::<LOption<Name>, NameSet>::new(LOption::from_option(r), v).into_obj()
    }

    /// `getPathToBaseStructure?.go structName path` at `OptionT (StateM NameSet)`: the reversed
    /// path and the visited set (a failed branch keeps its state).
    #[lean_obj::lean_export("_private.Lean.Structure.0.Lean.getPathToBaseStructure?.go", boxed)]
    pub fn get_path_to_base_structure_q_go(
        env: LeanEnvironment,
        base: &Name,
        s: Name,
        path: List<Name>,
        visited: NameSet,
    ) -> Obj {
        use crate::data::data::name_map::basic::{name_set_contains, name_set_insert};
        use lean_types::ListApi;
        fn go(
            env: &LeanEnvironment,
            base: &Name,
            s: &Name,
            path: List<Name>,
            visited: NameSet,
        ) -> (Option<List<Name>>, NameSet) {
            if base == s {
                let v: Vec<Name> = path.iter().cloned().collect();
                return (Some(List::from_vec(v.into_iter().rev().collect())), visited);
            }
            if name_set_contains(&visited, s) {
                return (None, visited);
            }
            let mut visited = name_set_insert(visited, s.clone());
            let Some(info) = structure_info(env, s) else {
                return (None, visited);
            };
            for field in info.field_info().iter() {
                if let Some(parent) = field.subobject_q().get() {
                    let p = List::cons(field.proj_fn().clone(), path.clone());
                    let (r, v) = go(env, base, parent, p, visited);
                    visited = v;
                    if r.is_some() {
                        return (r, visited);
                    }
                }
            }
            for parent in info.parent_info().iter() {
                let p = List::cons(parent.proj_fn().clone(), path.clone());
                let (r, v) = go(env, base, parent.struct_name(), p, visited);
                visited = v;
                if r.is_some() {
                    return (r, visited);
                }
            }
            (None, visited)
        }
        let (r, v) = go(&env, base, &s, path, visited);
        Prod::<LOption<List<Name>>, NameSet>::new(LOption::from_option(r), v).into_obj()
    }
}

/// The monad-generic `getStructureResolutionOrder`, `getAllParentStructures` and
/// `setStructureResolutionOrder` (Lean/Structure.lean), as the compiled code builds them.
pub mod generic {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::{ApplicativeApi, FunctorApi, Monad, MonadApi};
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};

    lean_obj::import! {
        pap fn order_lam_0_pap() -> Closure = "l_Lean_getStructureResolutionOrder___redArg___lam__0___boxed" / 1;
        pap fn parents_lam_0_pap(beq: Obj, n: Obj) -> Closure = "l_Lean_getAllParentStructures___redArg___lam__0" / 3;
        pap fn set_order_lam_0_pap(beq: Obj, hash: Obj, n: Obj, order: Obj) -> Closure = "l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__0" / 5;
        pap fn set_order_lam_1_pap(f: Obj) -> Closure = "l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__1" / 2;
        pap fn name_beq_pap() -> Closure = "l_Lean_Name_beq___boxed" / 2;
        pap fn name_hash_pap() -> Closure = "l_Lean_Name_hash___override___boxed" / 1;
    }

    /// `getStructureResolutionOrder._closed_0`: `fun r => r.resolutionOrder`.
    static ORDER_OF: LeanLazy<Obj> = LeanLazy::new(|| order_lam_0_pap().into_obj());
    /// `setStructureParents._closed_0/_1`: `Name`'s `BEq` and `Hashable` closures.
    static NAME_BEQ: LeanLazy<Obj> = LeanLazy::new(|| name_beq_pap().into_obj());
    static NAME_HASH: LeanLazy<Obj> = LeanLazy::new(|| name_hash_pap().into_obj());

    fn map_of(inst: &Monad<Obj>) -> &Closure {
        Closure::cast_ref(inst.to_applicative().to_functor().map())
    }

    /// `getStructureResolutionOrder structName`: the (relaxed) C3 resolution order.
    #[lean_obj::lean_export("Lean.getStructureResolutionOrder", erased = [0], red_arg(x1, x2, x3))]
    pub fn get_structure_resolution_order(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        n: Name,
    ) -> Obj {
        let r = crate::env::structure::resolution_order::compute_structure_resolution_order(
            inst_monad.clone(),
            inst_env,
            n,
            true,
        );
        map_of(&inst_monad).apply4(Obj::boxed(0), Obj::boxed(0), ORDER_OF.get().clone(), r)
    }

    /// `getAllParentStructures structName`: the resolution order without the structure itself.
    #[lean_obj::lean_export("Lean.getAllParentStructures", erased = [0], red_arg(x1, x2, x3))]
    pub fn get_all_parent_structures(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        n: Name,
    ) -> Obj {
        let f = parents_lam_0_pap(NAME_BEQ.get().clone(), n.clone().into_obj());
        let r = get_structure_resolution_order(inst_monad.clone(), inst_env, n);
        map_of(&inst_monad).apply4(Obj::boxed(0), Obj::boxed(0), f.into_obj(), r)
    }

    /// `setStructureResolutionOrder structName order` (private): records the order in
    /// `structureResolutionExt`.
    #[lean_obj::lean_export("_private.Lean.Structure.0.Lean.setStructureResolutionOrder", erased = [0], red_arg(x1, x2, x3))]
    pub fn set_structure_resolution_order(
        inst_env: MonadEnv<Obj>,
        n: Name,
        order: LArray<Name>,
    ) -> Obj {
        let f = set_order_lam_0_pap(
            NAME_BEQ.get().clone(),
            NAME_HASH.get().clone(),
            n.into_obj(),
            order.into_obj(),
        );
        let g = set_order_lam_1_pap(f.into_obj());
        Closure::cast_ref(inst_env.modify_env()).apply1(g.into_obj())
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `fun r => r.resolutionOrder`.
        #[lean_obj::lean_export("Lean.getStructureResolutionOrder._redArg._lam_0", boxed)]
        pub fn order_lam_0(r: &Obj) -> Obj {
            use lean_types::lean::structure::{
                StructureResolutionOrderResult, StructureResolutionOrderResultApi,
            };
            StructureResolutionOrderResult::cast_ref(r)
                .resolution_order()
                .clone()
                .into_obj()
        }
        /// `fun order => order.erase structName`.
        #[lean_obj::lean_export("Lean.getAllParentStructures._redArg._lam_0")]
        pub fn parents_lam_0(_beq: Obj, n: Obj, order: Obj) -> Obj {
            let order = LArray::<Name>::from_obj(order);
            let n = Name::cast_ref(&n);
            let pos = order.iter().position(|x| x == n);
            match pos {
                None => order.into_obj(),
                Some(i) => {
                    let mut v: Vec<Name> = order.iter().cloned().collect();
                    v.remove(i);
                    LArray::from_vec(v).into_obj()
                }
            }
        }
        /// `fun s => s.insert structName order`.
        #[lean_obj::lean_export(
            "_private.Lean.Structure.0.Lean.setStructureResolutionOrder._redArg._lam_0"
        )]
        pub fn set_order_lam_0(_beq: Obj, _hash: Obj, n: Obj, order: Obj, s: Obj) -> Obj {
            let m: PersistentHashMap<Name, LArray<Name>> = Value::from_obj(s);
            m.insert(Name::from_obj(n), LArray::from_obj(order))
                .into_obj()
        }
        /// `fun env => structureResolutionExt.modifyState env f`.
        #[lean_obj::lean_export(
            "_private.Lean.Structure.0.Lean.setStructureResolutionOrder._redArg._lam_1"
        )]
        pub fn set_order_lam_1(f: Obj, env: Obj) -> Obj {
            let ext = crate::lean_globals::lean::structure::STRUCTURE_RESOLUTION_EXT
                .get()
                .clone();
            let mode = ext.async_mode().clone();
            crate::env::environment::modify_state_core(
                lean_types::lean::environment::EnvExtension::from_obj(ext.into_obj()),
                LeanEnvironment::from_obj(env),
                f,
                &mode,
                Name::anonymous(),
                true,
            )
            .into_obj()
        }
    }
}

/// `setStructureParents structName parentInfo` (Lean/Structure.lean, over the caller's
/// dictionaries), as the compiled code builds it: the structure's entry, re-added to
/// `structureExt` with the new parents (the declaration change logged when the extension logs
/// writes), or "cannot set structure parents" when the structure is not in the current module.
pub mod set_parents {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::{BindApi, Monad, MonadApi};
    use lean_types::lean::environment::{AsyncMode, EnvExtension, MonadEnv, MonadEnvApi};
    use lean_types::lean::exception::MonadError;
    use lean_types::lean::message::MessageData;

    lean_obj::import! {
        pap fn lam_0_pap(inh: Obj, beq: Obj, hash: Obj, n: Obj, parents: Obj, modify: Obj, inst_monad: Obj, inst_error: Obj) -> Closure = "l_Lean_setStructureParents___redArg___lam__0" / 9;
        pap fn lam_1_pap(info: Obj, parents: Obj, add_entry: Obj, log: Obj, env_ext: Obj, mode: Obj, decl: Obj, n: Obj) -> Closure = "l_Lean_setStructureParents___redArg___lam__1___boxed" / 9;
        pap fn name_beq_pap() -> Closure = "l_Lean_Name_beq___boxed" / 2;
        pap fn name_hash_pap() -> Closure = "l_Lean_Name_hash___override___boxed" / 1;
    }

    /// `registerStructure._closed_0`: `structureExt`'s `Inhabited (Unit × StructureState)`.
    static INH_STATE: LeanLazy<Obj> = LeanLazy::new(|| {
        Prod::<Obj, Obj>::new(
            Obj::boxed(0),
            crate::lean_globals::lean::structure::INST_INHABITED_STRUCTURE_STATE_DEFAULT
                .get()
                .clone()
                .into_obj(),
        )
        .into_obj()
    });
    static MSG_PRE: LeanLazy<MessageData> = LeanLazy::new(|| {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "cannot set structure parents for `",
        ))
    });
    static MSG_POST: LeanLazy<MessageData> = LeanLazy::new(|| {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "`, structure not defined in current module",
        ))
    });

    /// `setStructureParents structName parentInfo`.
    #[lean_obj::lean_export("Lean.setStructureParents", erased = [0], red_arg(x1, x2, x3, x4, x5))]
    pub fn set_structure_parents(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_error: MonadError<Obj>,
        n: Name,
        parents: LArray<StructureParentInfo>,
    ) -> Obj {
        let b = inst_monad.to_bind().bind().clone();
        let k = lam_0_pap(
            INH_STATE.get().clone(),
            name_beq_pap().into_obj(),
            name_hash_pap().into_obj(),
            n.into_obj(),
            parents.into_obj(),
            inst_env.modify_env().clone(),
            inst_monad.into_obj(),
            inst_error.into_obj(),
        );
        Closure::cast_ref(&b).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_env.get_env().clone(),
            k.into_obj(),
        )
    }

    /// `setStructureParents structName parentInfo` run directly on a `CoreM`-based handle: the
    /// structure's entry in `structureExt` re-added with the new parents (the declaration change
    /// logged first when the extension logs writes), or "cannot set structure parents" through
    /// `add` when the structure is not in the current module.
    pub fn set_structure_parents_direct<'a, H: crate::core::rt::trace::TraceM<'a>>(
        h: &mut H,
        n: &Name,
        parents: LArray<StructureParentInfo>,
        add: crate::core::rt::monad_env::AddErrorContext<'_, H>,
    ) -> crate::core::rt::core_m::CoreResult<()> {
        use lean_types::lean::core_m::StateApi as _;
        let pext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(super::ext().as_obj());
        let env_ext = pext.to_env_extension().clone();
        let add_entry = pext.add_entry_fn().clone();
        let mode = env_ext.async_mode().clone();
        let log = env_ext.log_writes();
        let env = h.trace_core().with_state(|s| s.env().clone());
        let st = crate::env::environment::persistent_get_state(
            Inhabited::<Obj>::from_obj(INH_STATE.get().clone()),
            pext,
            env,
            &mode,
            Name::anonymous(),
            false,
        );
        let st = Prod::<Obj, Obj>::from_obj(st);
        let map = PersistentHashMap::<Name, StructureInfo>::cast_ref(st.snd());
        let Some(info) = map.find(n) else {
            let m = MessageData::compose(
                MSG_PRE.get().clone(),
                crate::data::vocab::message::message_of_name(n.clone()),
            );
            let m = MessageData::compose(m, MSG_POST.get().clone());
            return crate::core::rt::monad_env::throw_error_with(h, m, add);
        };
        let info = info.clone().with_parent_info(parents);
        let f = register_lam_0_closure(add_entry, info.into_obj());
        let n = n.clone();
        h.modify_env_m(move |mut env| {
            if log {
                env = crate::env::environment::log_decl_change(env, n);
            }
            crate::env::environment::modify_state_core(
                EnvExtension::from_obj(env_ext.into_obj()),
                env,
                f.into_obj(),
                &mode,
                Name::anonymous(),
                true,
            )
        });
        Ok(())
    }

    /// The exported lambdas.
    /// `registerStructure._lam_0 addEntryFn e s`: `{ s with state := addEntryFn s.state e }` on a
    /// `PersistentEnvExtensionState` (`PersistentEnvExtension.addEntry`'s modifier, which the
    /// compiler shares with `setStructureParents`).
    #[lean_obj::lean_export("Lean.registerStructure._lam_0")]
    pub fn register_structure_lam_0(add_entry_fn: Obj, e: Obj, s: Obj) -> Obj {
        let c = s.ctor().expect("PersistentEnvExtensionState");
        let (imported, state) = (c.field(0).clone(), c.field(1).clone());
        let state = Closure::cast_ref(&add_entry_fn).apply(vec![state, e]);
        Obj::new_ctor(0, [imported, state], 0).finish()
    }

    /// `registerStructure._lam_0 addEntryFn e` as a closure of the state.
    fn register_lam_0_closure(add_entry_fn: Obj, e: Obj) -> Closure {
        Closure::from_fn_with(vec![add_entry_fn, e], 1, |c, mut a| {
            register_structure_lam_0(c[0].clone(), c[1].clone(), a.pop().expect("the state"))
        })
    }

    pub mod lambdas {
        use super::*;

        /// The structure's entry looked up; `modifyEnv` with the update, or the error.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.setStructureParents._redArg._lam_0")]
        pub fn sp_lam_0(
            inh: Obj,
            _beq: Obj,
            _hash: Obj,
            n: Obj,
            parents: Obj,
            modify: Obj,
            inst_monad: Obj,
            inst_error: Obj,
            env: Obj,
        ) -> Obj {
            let ext = crate::lean_globals::lean::structure::STRUCTURE_EXT.get();
            let pext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext.as_obj());
            let env_ext = pext.to_env_extension().clone();
            let add_entry = pext.add_entry_fn().clone();
            let mode = env_ext.async_mode().clone();
            let log = lean_types::lean::environment::EnvExtensionApi::log_writes(&env_ext);
            let st = crate::env::environment::persistent_get_state(
                Inhabited::<Obj>::from_obj(inh),
                pext,
                LeanEnvironment::from_obj(env),
                &mode,
                Name::anonymous(),
                false,
            );
            let st = Prod::<Obj, Obj>::from_obj(st);
            let map = PersistentHashMap::<Name, StructureInfo>::cast_ref(st.snd());
            let n = Name::from_obj(n);
            match map.find(&n) {
                Some(info) => {
                    let k = lam_1_pap(
                        info.clone().into_obj(),
                        parents,
                        add_entry,
                        Obj::boxed(log as usize),
                        env_ext.into_obj(),
                        mode.into_obj(),
                        Name::anonymous().into_obj(),
                        n.into_obj(),
                    );
                    Closure::cast_ref(&modify).apply1(k.into_obj())
                }
                None => {
                    let m = MessageData::compose(
                        MSG_PRE.get().clone(),
                        crate::data::vocab::message::message_of_name(n),
                    );
                    let m = MessageData::compose(m, MSG_POST.get().clone());
                    crate::env::exception::throw_error(
                        Value::from_obj(inst_monad),
                        MonadError::from_obj(inst_error),
                        m,
                    )
                }
            }
        }
        /// The environment update: `structureExt.modifyState` with the new parents (the change
        /// logged first when the extension logs writes).
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.setStructureParents._redArg._lam_1", boxed)]
        pub fn sp_lam_1(
            info: Obj,
            parents: Obj,
            add_entry: Obj,
            log: u8,
            env_ext: Obj,
            mode: &Obj,
            decl: Obj,
            n: Obj,
            env: Obj,
        ) -> Obj {
            let info = StructureInfo::from_obj(info).with_parent_info(LArray::from_obj(parents));
            let f = register_lam_0_closure(add_entry, info.into_obj());
            let mut env = LeanEnvironment::from_obj(env);
            if log != 0 {
                env = crate::env::environment::log_decl_change(env, Name::from_obj(n));
            }
            crate::env::environment::modify_state_core(
                EnvExtension::from_obj(env_ext),
                env,
                f.into_obj(),
                AsyncMode::cast_ref(mode),
                Name::from_obj(decl),
                true,
            )
            .into_obj()
        }
    }
}

/// `computeStructureResolutionOrder structName relaxed` (over the caller's dictionaries), as the
/// compiled code builds it: the cached order, else `mergeStructureResolutionOrders` over the
/// parents (compiled) and the result cached with `setStructureResolutionOrder`.
pub mod resolution_order {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};
    use lean_types::lean::structure::StructureResolutionOrderResult;

    lean_obj::import! {
        pap fn lam_0_pap() -> Closure = "l_Lean_computeStructureResolutionOrder___redArg___lam__0___boxed" / 1;
        pap fn lam_1_pap(pure: Obj, result: Obj) -> Closure = "l_Lean_computeStructureResolutionOrder___redArg___lam__1" / 3;
        pap fn lam_2_pap(pure: Obj, inst_env: Obj, n: Obj, bind: Obj) -> Closure = "l_Lean_computeStructureResolutionOrder___redArg___lam__2" / 5;
        pap fn lam_3_pap(n: Obj, pure: Obj, c0: Obj, inst_monad: Obj, inst_env: Obj, relaxed: Obj, bind: Obj, k: Obj) -> Closure = "l_Lean_computeStructureResolutionOrder___redArg___lam__3___boxed" / 9;
    }

    /// `_closed_0`: `(·.structName)`.
    static STRUCT_NAME_OF: LeanLazy<Obj> = LeanLazy::new(|| lam_0_pap().into_obj());

    fn bind(b: &Obj, x: Obj, k: Obj) -> Obj {
        Closure::cast_ref(b).apply4(Obj::boxed(0), Obj::boxed(0), x, k)
    }

    /// `computeStructureResolutionOrder structName relaxed`.
    #[lean_obj::lean_export("Lean.computeStructureResolutionOrder", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed)]
    pub fn compute_structure_resolution_order(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        n: Name,
        relaxed: bool,
    ) -> Obj {
        let b = inst_monad.to_bind().bind().clone();
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        let get_env = inst_env.get_env().clone();
        let k2 = lam_2_pap(
            p.clone(),
            inst_env.clone().into_obj(),
            n.clone().into_obj(),
            b.clone(),
        );
        let k3 = lam_3_pap(
            n.into_obj(),
            p,
            STRUCT_NAME_OF.get().clone(),
            inst_monad.into_obj(),
            inst_env.into_obj(),
            Obj::boxed(relaxed as usize),
            b.clone(),
            k2.into_obj(),
        );
        bind(&b, get_env, k3.into_obj())
    }

    /// `mergeStructureResolutionOrders structName parentNames relaxed`: the parents' orders (each
    /// through `computeStructureResolutionOrder _ true`, in order), then the C3 merge, which runs
    /// no action (`selectParent` only returns).
    #[lean_obj::lean_export("Lean.mergeStructureResolutionOrders", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed)]
    pub fn merge_structure_resolution_orders(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        n: Name,
        parents: LArray<Name>,
        relaxed: bool,
    ) -> Obj {
        merge_loop(
            inst_monad.into_obj(),
            inst_env.into_obj(),
            n,
            parents,
            relaxed,
            0,
            Vec::new(),
        )
    }
    fn merge_loop(
        monad: Obj,
        env: Obj,
        n: Name,
        parents: LArray<Name>,
        relaxed: bool,
        i: usize,
        acc: Vec<LArray<Name>>,
    ) -> Obj {
        let m = Monad::<Obj>::cast_ref(&monad);
        let Some(p) = parents.get(i).cloned() else {
            let p = m.to_applicative().to_pure().pure().clone();
            let r = merge_orders(n, &parents, acc, relaxed);
            return Closure::cast_ref(&p).apply2(Obj::boxed(0), r.into_obj());
        };
        let b = m.to_bind().bind().clone();
        let x = compute_structure_resolution_order(
            Monad::from_obj(monad.clone()),
            MonadEnv::from_obj(env.clone()),
            p,
            true,
        );
        let k = Closure::from_fn_with(
            vec![
                monad,
                env,
                n.into_obj(),
                parents.into_obj(),
                Obj::boxed(relaxed as usize),
                Obj::boxed(i + 1),
                LArray::from_vec(acc).into_obj(),
            ],
            1,
            |c, args| {
                let r = StructureResolutionOrderResult::cast_ref(&args[0]);
                let mut acc: Vec<LArray<Name>> = LArray::<LArray<Name>>::cast_ref(&c[6])
                    .iter()
                    .cloned()
                    .collect();
                acc.push(r.resolution_order().clone());
                merge_loop(
                    c[0].clone(),
                    c[1].clone(),
                    Name::cast_ref(&c[2]).clone(),
                    LArray::<Name>::cast_ref(&c[3]).clone(),
                    c[4].unbox() == Some(1),
                    c[5].unbox().expect("index"),
                    acc,
                )
            },
        );
        bind(&b, x, k.into_obj())
    }
    /// The `while` loop of `mergeStructureResolutionOrders`.
    pub(crate) fn merge_orders(
        n: Name,
        parents: &LArray<Name>,
        parent_orders: Vec<LArray<Name>>,
        relaxed: bool,
    ) -> StructureResolutionOrderResult {
        use lean_types::lean::structure::{
            StructureResolutionOrderConflict, StructureResolutionOrderConflictApi,
        };
        let parent_names: Vec<Name> = parents.iter().cloned().collect();
        let mut res_orders: Vec<Vec<Name>> = std::iter::once(parent_names.clone())
            .chain(parent_orders.iter().map(|o| o.iter().cloned().collect()))
            .filter(|o: &Vec<Name>| !o.is_empty())
            .collect();
        let mut res_order = vec![n];
        let mut defects = Vec::new();
        while !res_orders.is_empty() {
            let (good, name) = select_parent_pure(&res_orders);
            if !(good || relaxed) {
                let mut conflicts: Vec<Name> = res_orders
                    .iter()
                    .filter(|o| o.get(1..).unwrap_or(&[]).iter().any(|x| *x == name))
                    .map(|o| o[0].clone())
                    .collect();
                conflicts.sort_by(|a, b| slean_rt::containers::name::cmp(a, b));
                conflicts.dedup();
                let conflicts = conflicts
                    .into_iter()
                    .map(|c| Prod::new(lean_types::Boxed::new(parent_names.contains(&c)), c))
                    .collect();
                defects.push(StructureResolutionOrderConflict::mk(
                    parent_names.contains(&name),
                    name.clone(),
                    LArray::from_vec(conflicts),
                ));
            }
            res_order.push(name.clone());
            res_orders = res_orders
                .into_iter()
                .map(|o| o.into_iter().filter(|x| *x != name).collect::<Vec<_>>())
                .filter(|o| !o.is_empty())
                .collect();
        }
        StructureResolutionOrderResult::mk(LArray::from_vec(res_order), LArray::from_vec(defects))
    }
    /// `selectParent resOrders`: the first parent consistent with every order (relaxing the end
    /// of `resOrders` until one is), and whether no relaxing was needed.
    fn select_parent_pure(res_orders: &[Vec<Name>]) -> (bool, Name) {
        let size = res_orders.len();
        for relax in 0..size {
            let hi = size - relax;
            for i in 0..hi {
                let parent = &res_orders[i][0];
                let consistent =
                    |o: &Vec<Name>| o.get(1..).unwrap_or(&[]).iter().all(|x| x != parent);
                if res_orders[..i].iter().all(consistent)
                    && res_orders[i + 1..hi].iter().all(consistent)
                {
                    return (relax == 0, parent.clone());
                }
            }
        }
        (false, res_orders[0][0].clone())
    }
    /// `mergeStructureResolutionOrders.selectParent resOrders` (it only returns).
    #[lean_obj::lean_export("_private.Lean.Structure.0.Lean.mergeStructureResolutionOrders.selectParent", erased = [0], red_arg(x1, x2))]
    pub fn select_parent(inst_monad: Monad<Obj>, res_orders: LArray<LArray<Name>>) -> Obj {
        let orders: Vec<Vec<Name>> = res_orders
            .iter()
            .map(|o| o.iter().cloned().collect())
            .collect();
        let (good, parent) = select_parent_pure(&orders);
        let r = Prod::new(lean_types::Boxed::new(good), parent);
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        Closure::cast_ref(&p).apply2(Obj::boxed(0), r.into_obj())
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `(·.structName)`.
        #[lean_obj::lean_export("Lean.computeStructureResolutionOrder._redArg._lam_0", boxed)]
        pub fn csro_lam_0(p: &Obj) -> Obj {
            StructureParentInfo::cast_ref(p)
                .struct_name()
                .clone()
                .into_obj()
        }
        /// `fun _ => pure result`.
        #[lean_obj::lean_export("Lean.computeStructureResolutionOrder._redArg._lam_1")]
        pub fn csro_lam_1(pure: Obj, result: Obj, _u: Obj) -> Obj {
            Closure::cast_ref(&pure).apply2(Obj::boxed(0), result)
        }
        /// After the merge: cache the order, then return the result.
        #[lean_obj::lean_export("Lean.computeStructureResolutionOrder._redArg._lam_2")]
        pub fn csro_lam_2(pure: Obj, inst_env: Obj, n: Obj, bind_: Obj, result: Obj) -> Obj {
            let order = StructureResolutionOrderResult::cast_ref(&result)
                .resolution_order()
                .clone();
            let k = lam_1_pap(pure, result);
            let x = super::super::generic::set_structure_resolution_order(
                MonadEnv::from_obj(inst_env),
                Name::from_obj(n),
                order,
            );
            bind(&bind_, x, k.into_obj())
        }
        /// After `getEnv`: the cached order, or the merge over the parents.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.computeStructureResolutionOrder._redArg._lam_3", boxed)]
        pub fn csro_lam_3(
            n: Obj,
            pure: Obj,
            _c0: Obj,
            inst_monad: Obj,
            inst_env: Obj,
            relaxed: u8,
            bind_: Obj,
            k: Obj,
            env: Obj,
        ) -> Obj {
            let env = LeanEnvironment::from_obj(env);
            let name = Name::cast_ref(&n);
            if let Some(ro) = get_structure_resolution_order_q(env.clone(), name).get() {
                let r = StructureResolutionOrderResult::mk(ro.clone(), LArray::new());
                return Closure::cast_ref(&pure).apply2(Obj::boxed(0), r.into_obj());
            }
            let parents: Vec<Name> = get_structure_parent_info(env, name.clone())
                .iter()
                .map(|p| p.struct_name().clone())
                .collect();
            let x = super::merge_structure_resolution_orders(
                Monad::from_obj(inst_monad),
                MonadEnv::from_obj(inst_env),
                Name::from_obj(n),
                LArray::from_vec(parents),
                relaxed != 0,
            );
            bind(&bind_, x, k)
        }
    }
}

/// Lean/Structure.lean's monad-generic resolution-order declarations run directly on a
/// `CoreM`-based handle (`CoreM`, `MetaM` and the stacks over `MetaM`; PLAN Phase 1 #5): `getEnv`
/// reads the `CoreM` state, `modifyEnv` is the monad's (`TraceM::modify_env_m`, which clears
/// `MetaM`'s caches as its instance does).
pub mod direct {
    use super::*;
    use crate::core::rt::trace::TraceM;
    use lean_types::lean::structure::StructureResolutionOrderResult;

    pub use super::set_parents::set_structure_parents_direct as set_structure_parents;

    fn env_of<'a, H: TraceM<'a>>(h: &H) -> LeanEnvironment {
        use lean_types::lean::core_m::StateApi as _;
        h.trace_core().with_state(|s| s.env().clone())
    }

    /// `computeStructureResolutionOrder structName relaxed`: the cached order, else the C3 merge
    /// of the parents' orders (`mergeStructureResolutionOrders`), cached
    /// (`setStructureResolutionOrder`, an unlogged `structureResolutionExt` update).
    pub fn compute_structure_resolution_order<'a, H: TraceM<'a>>(
        h: &mut H,
        n: &Name,
        relaxed: bool,
    ) -> StructureResolutionOrderResult {
        let env = env_of(h);
        if let Some(order) = super::get_structure_resolution_order_q(env.clone(), n).get() {
            return StructureResolutionOrderResult::mk(order.clone(), LArray::new());
        }
        let parents: Vec<Name> = super::get_structure_parent_info(env, n.clone())
            .iter()
            .map(|p| p.struct_name().clone())
            .collect();
        let result = merge_structure_resolution_orders(h, n, &LArray::from_vec(parents), relaxed);
        set_structure_resolution_order(h, n, result.resolution_order().clone());
        result
    }

    /// `mergeStructureResolutionOrders structName parentNames relaxed`: each parent's order
    /// (`computeStructureResolutionOrder _ true`, in order), then the C3 merge.
    pub fn merge_structure_resolution_orders<'a, H: TraceM<'a>>(
        h: &mut H,
        n: &Name,
        parents: &LArray<Name>,
        relaxed: bool,
    ) -> StructureResolutionOrderResult {
        let orders: Vec<LArray<Name>> = parents
            .iter()
            .map(|p| {
                compute_structure_resolution_order(h, p, true)
                    .resolution_order()
                    .clone()
            })
            .collect();
        super::resolution_order::merge_orders(n.clone(), parents, orders, relaxed)
    }

    /// `getStructureResolutionOrder structName`: the relaxed C3 resolution order.
    pub fn get_structure_resolution_order<'a, H: TraceM<'a>>(h: &mut H, n: &Name) -> LArray<Name> {
        compute_structure_resolution_order(h, n, true)
            .resolution_order()
            .clone()
    }

    /// `getAllParentStructures structName`: the resolution order without the structure itself
    /// (`Array.erase`: its first occurrence).
    pub fn get_all_parent_structures<'a, H: TraceM<'a>>(h: &mut H, n: &Name) -> LArray<Name> {
        let mut order: Vec<Name> = get_structure_resolution_order(h, n)
            .iter()
            .cloned()
            .collect();
        if let Some(i) = order.iter().position(|x| x == n) {
            order.remove(i);
        }
        LArray::from_vec(order)
    }

    /// `setStructureResolutionOrder structName order` (private).
    fn set_structure_resolution_order<'a, H: TraceM<'a>>(h: &mut H, n: &Name, order: LArray<Name>) {
        use lean_obj::closure::Closure;
        let f = Closure::from_fn_with(
            vec![n.clone().into_obj(), order.into_obj()],
            1,
            |c, mut a| {
                super::generic::lambdas::set_order_lam_0(
                    Obj::boxed(0),
                    Obj::boxed(0),
                    c[0].clone(),
                    c[1].clone(),
                    a.pop().expect("the state"),
                )
            },
        );
        h.modify_env_m(|env| {
            LeanEnvironment::from_obj(super::generic::lambdas::set_order_lam_1(
                f.into_obj(),
                env.into_obj(),
            ))
        });
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "structure/derived.rs"]
pub mod derived;
