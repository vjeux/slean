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

// ----- The attribute table (`attributeExtension`) -----

type AttrMap = lean_types::lean_std::data::hash_map::basic::HashMap<
    Name,
    lean_types::lean::attributes::AttributeImpl,
>;

/// `attributeExtension.getState env`'s map.
fn attribute_map(env: &LeanEnvironment) -> AttrMap {
    use lean_types::lean::attributes::{AttributeExtensionState, AttributeExtensionStateApi};
    let ext = lean_calls::lean::attributes::ATTRIBUTE_EXTENSION.get();
    let ext = Ext::cast_ref(ext.as_obj());
    let mode = ext.to_env_extension().async_mode().clone();
    let s = crate::environment::persistent_state_ref(
        || {
            lean_calls::lean::attributes::INST_INHABITED_ATTRIBUTE_EXTENSION_STATE_DEFAULT
                .get()
                .clone()
                .into_obj()
        },
        ext,
        env,
        &mode,
        &Name::anonymous(),
        false,
    );
    AttributeExtensionState::cast_ref(&s).map().clone()
}
/// `isAttribute env attrName`.
pub fn is_attribute(env: LeanEnvironment, attr_name: &Name) -> bool {
    use lean_containers::HashMapExt;
    attribute_map(&env).contains(attr_name)
}
/// `getAttributeNames env`: the table's keys, consed in its fold order.
pub fn get_attribute_names(env: LeanEnvironment) -> lean_types::List<Name> {
    use lean_containers::HashMapExt;
    attribute_map(&env).fold(lean_types::List::nil(), |r, n, _| {
        lean_types::List::cons(n.clone(), r)
    })
}
/// `getAttributeImpl env attrName`.
pub fn get_attribute_impl(
    env: LeanEnvironment,
    attr_name: Name,
) -> lean_types::init::prelude::Except<lean_obj::LString, lean_types::lean::attributes::AttributeImpl>
{
    use lean_containers::HashMapExt;
    use lean_types::init::prelude::{Except, ExceptApi};
    match attribute_map(&env).get(&attr_name) {
        Some(a) => Except::ok(a.clone()),
        None => {
            let n = lean_calls::init::data::to_string::name::to_string(attr_name, true);
            Except::error(lean_obj::LString::new(&format!(
                "Unknown attribute `{}`",
                n.as_str()
            )))
        }
    }
}
/// `Attribute.add declName attrName stx kind` (`AttrM` is `CoreM`): the attribute's own `add`. An
/// unknown attribute is reported by the original (`ofExcept`'s error at the current reference).
pub fn attribute_add(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
    attr_name: Name,
    stx: lean_types::init::prelude::Syntax,
    kind: lean_types::lean::attributes::AttributeKind,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::attributes::AttributeImplApi;
    let env = m.with_state(|s| {
        use lean_types::lean::core_m::StateApi;
        s.env().clone()
    });
    let add = {
        use lean_containers::HashMapExt;
        attribute_map(&env).get(&attr_name).map(|a| a.add().clone())
    };
    let Some(add) = add else {
        return crate::exports::lean_attributes::originals::attribute_add(
            m, decl_name, attr_name, stx, kind as u8,
        );
    };
    lean_obj::closure::Closure::from_obj(add)
        .call(
            m,
            vec![
                decl_name.into_obj(),
                stx.into_obj(),
                Obj::boxed(kind as usize),
            ],
        )
        .map_err(lean_types::lean::exception::Exception::from_obj)
}
/// `Attribute.erase declName attrName`: the attribute's own `erase`.
pub fn attribute_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
    attr_name: Name,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::attributes::AttributeImplApi;
    let env = m.with_state(|s| {
        use lean_types::lean::core_m::StateApi;
        s.env().clone()
    });
    let erase = {
        use lean_containers::HashMapExt;
        attribute_map(&env)
            .get(&attr_name)
            .map(|a| a.erase().clone())
    };
    let Some(erase) = erase else {
        return crate::exports::lean_attributes::originals::attribute_erase(
            m, decl_name, attr_name,
        );
    };
    lean_obj::closure::Closure::from_obj(erase)
        .call(m, vec![decl_name.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

// ----- Argument checks, attribute builders and the `set` operations -----

type LExcept<E, A> = lean_types::init::prelude::Except<E, A>;
type CoreResult<T> = Result<T, lean_types::lean::exception::Exception>;
use crate::exports::lean_attributes::originals as orig;

fn name_of(s: &str) -> Name {
    let mut n = Name::anonymous();
    for part in s.split('.') {
        n = Name::str(n, lean_obj::LString::new(part));
    }
    n
}

/// `Attribute.Builtin.ensureNoArgs stx` (an argument is reported by the original).
pub fn ensure_no_args(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<()> {
    use lean_calls::init::prelude::{get_arg, get_kind};
    use lean_types::init::prelude::SyntaxView;
    let k = get_kind(stx.clone());
    let eq = |a: &Name, s: &str| lean_calls::init::prelude::name_beq(a, &name_of(s));
    let none_at =
        |i: u64| lean_calls::init::meta::defs::is_none(&get_arg(&stx, &lean_obj::Nat::from_u64(i)));
    if eq(&k, "Lean.Parser.Attr.simple") && none_at(1) && none_at(2) {
        return Ok(());
    }
    if eq(&k, "Lean.Parser.Attr.class") || matches!(stx.view(), SyntaxView::Missing) {
        return Ok(());
    }
    orig::ensure_no_args(m, stx).map(drop)
}

/// `Attribute.Builtin.getIdent? stx`: the identifier argument of a `simple`, `macro` or `export`
/// attribute (anything else is reported by the original).
pub fn get_ident_q(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<lean_types::Option<lean_types::init::prelude::Syntax>> {
    use lean_calls::init::prelude::{get_arg, get_kind, is_ident};
    use lean_types::OptionApi;
    let k = get_kind(stx.clone());
    let eq = |a: &Name, s: &str| lean_calls::init::prelude::name_beq(a, &name_of(s));
    if eq(&k, "Lean.Parser.Attr.simple") {
        let a1 = get_arg(&stx, &lean_obj::Nat::small(1));
        if !lean_calls::init::meta::defs::is_none(&a1) {
            let a10 = get_arg(&a1, &lean_obj::Nat::small(0));
            if is_ident(&a10) {
                return Ok(lean_types::Option::some(a10));
            }
        }
        return Ok(lean_types::Option::none());
    }
    if eq(&k, "Lean.Parser.Attr.macro") || eq(&k, "Lean.Parser.Attr.export") {
        return Ok(lean_types::Option::some(get_arg(
            &stx,
            &lean_obj::Nat::small(1),
        )));
    }
    orig::get_ident_q(m, stx)
}

/// `Attribute.Builtin.getIdent stx`: `getIdent?`'s identifier (its absence is reported by the
/// original).
pub fn get_ident(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<lean_types::init::prelude::Syntax> {
    use lean_types::OptionApi;
    match get_ident_q(m, stx.clone())?.get() {
        Some(id) => Ok(id.clone()),
        None => orig::get_ident(m, stx),
    }
}

/// `Attribute.Builtin.getId stx`: the name of `getIdent`'s identifier.
pub fn get_id(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<Name> {
    let id = get_ident(m, stx)?;
    Ok(lean_calls::init::prelude::get_id(&id))
}

/// `Attribute.Builtin.getPrio stx`: the optional priority of a `simple` attribute (anything else
/// is reported by the original).
pub fn get_prio(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<lean_obj::Nat> {
    use lean_calls::init::prelude::{get_arg, get_kind};
    let k = get_kind(stx.clone());
    if lean_calls::init::prelude::name_beq(&k, &name_of("Lean.Parser.Attr.simple")) {
        return get_attr_param_opt_prio(m, get_arg(&stx, &lean_obj::Nat::small(1)));
    }
    orig::get_prio(m, stx)
}

/// `getAttrParamOptPrio optPrioStx`: the default priority (1000) when absent, else the numeral
/// (anything else is reported by the original).
pub fn get_attr_param_opt_prio(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<lean_obj::Nat> {
    if lean_calls::init::meta::defs::is_none(&stx) {
        return Ok(lean_obj::Nat::small(1000));
    }
    let arg = lean_calls::init::prelude::get_arg(&stx, &lean_obj::Nat::small(0));
    match lean_calls::init::meta::defs::is_nat_lit_q(&arg).get() {
        Some(p) => Ok(p.clone()),
        None => orig::get_attr_param_opt_prio(m, stx),
    }
}

/// `getNumBuiltinAttributesImpl` (`lean_get_num_attributes`): the size of `attributeMapRef`.
pub fn get_num_builtin_attributes_impl()
-> Result<lean_obj::Nat, lean_types::init::system::io_error::Error> {
    use lean_containers::HashMapExt;
    let r = lean_obj::monad::LeanRef::new(
        lean_calls::lean::attributes::ATTRIBUTE_MAP_REF
            .get()
            .clone(),
    )
    .expect("attributeMapRef: an IO.Ref");
    let map = AttrMap::from_obj(r.get());
    Ok(lean_obj::Nat::small(map.size()))
}

fn orig_io<T, E: Value>(r: Result<T, E>) -> Result<T, lean_types::init::system::io_error::Error> {
    r.map_err(|e| lean_types::init::system::io_error::Error::from_obj(e.into_obj()))
}

/// `mkAttributeImplOfEntry e`: the registered builder of `e.builderId` applied to the entry (an
/// unknown builder or a builder's error is reported by the original).
pub fn mk_attribute_impl_of_entry(
    e: lean_types::lean::attributes::AttributeExtensionOLeanEntry,
) -> Result<lean_types::lean::attributes::AttributeImpl, lean_types::init::system::io_error::Error>
{
    use lean_containers::HashMapExt;
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::attributes::{AttributeExtensionOLeanEntryApi, AttributeImpl};
    type Table = lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj>;
    let r = lean_obj::monad::LeanRef::new(
        lean_calls::lean::attributes::ATTRIBUTE_IMPL_BUILDER_TABLE_REF
            .get()
            .clone(),
    )
    .expect("attributeImplBuilderTableRef: an IO.Ref");
    let table = Table::from_obj(r.get());
    let Some(builder) = table.get(e.builder_id()).cloned() else {
        return orig_io(orig::mk_attribute_impl_of_entry(e));
    };
    let res = lean_obj::closure::Closure::cast_ref(&builder)
        .apply2(e.r#ref().clone().into_obj(), e.args().clone().into_obj());
    let res = LExcept::<lean_obj::LString, AttributeImpl>::from_obj(res);
    match res.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        _ => orig_io(orig::mk_attribute_impl_of_entry(e)),
    }
}

/// `EnumAttributes.setValue attrs env decl val`: the entry, added for the declaration's async
/// branch (each refusal is reported by the original, with its message).
pub fn enum_set_value(
    attrs: EnumAttributes<Obj>,
    env: LeanEnvironment,
    decl: Name,
    val: Obj,
) -> LExcept<lean_obj::LString, LeanEnvironment> {
    use lean_types::init::prelude::ExceptApi;
    let ext = ext_obj(attrs.ext()).clone();
    let ee = lean_types::lean::environment::EnvExtension::<Obj>::from_obj(
        ext.to_env_extension().clone().into_obj(),
    );
    let mode = ext.to_env_extension().async_mode().clone();
    let state_inst = || Inhabited::mk(TreeMap::<Name, Obj>::empty().into_obj());
    let refused = get_module_idx_for_q(&env, &decl).get().is_some()
        || !crate::environment::env_ext_async_may_modify(&ee, env.clone(), decl.clone(), &mode)
        || TreeMap::<Name, Obj>::cast_ref(&local_state(state_inst(), &ext, &env, &decl))
            .get(quick_cmp, &decl)
            .is_some();
    if refused {
        return orig::enum_set_value(attrs, env, decl, val);
    }
    let entry = Prod::<Name, Obj>::new(decl.clone(), val).into_obj();
    let env = crate::environment::add_entry(
        ext,
        env,
        entry,
        &mode,
        decl,
        lean_types::lean::environment::WriteLog::missing(),
    );
    LExcept::ok(env)
}

type ParamExt =
    PersistentEnvExtension<Prod<Name, Obj>, Prod<Name, Obj>, Prod<lean_types::List<Name>, Obj>>;

/// `ParametricAttribute.setParamFromExt ext attr env decl param` (each refusal is reported by the
/// original, with its message).
pub fn set_param_from_ext(
    ext: ParamExt,
    attr: lean_types::lean::attributes::AttributeImpl,
    env: LeanEnvironment,
    decl: Name,
    param: Obj,
) -> LExcept<lean_obj::LString, LeanEnvironment> {
    use lean_types::init::prelude::ExceptApi;
    let e = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext.clone().into_obj());
    let state_inst = || {
        Inhabited::mk(
            Prod::<lean_types::List<Name>, Obj>::new(
                lean_types::List::nil(),
                TreeMap::<Name, Obj>::empty().into_obj(),
            )
            .into_obj(),
        )
    };
    let set = get_module_idx_for_q(&env, &decl).get().is_some() || {
        let st = local_state_anon(state_inst(), &e, &env);
        TreeMap::<Name, Obj>::cast_ref(Prod::<lean_types::List<Name>, Obj>::cast_ref(&st).snd())
            .get(quick_cmp, &decl)
            .is_some()
    };
    if set {
        return orig::set_param_from_ext(ext, attr, env, decl, param);
    }
    let mode = e.to_env_extension().async_mode().clone();
    let entry = Prod::<Name, Obj>::new(decl, param).into_obj();
    let env = crate::environment::add_entry(
        e,
        env,
        entry,
        &mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    );
    LExcept::ok(env)
}

/// `ParametricAttribute.setParam attr env decl param`.
pub fn set_param(
    attr: ParametricAttribute<Obj>,
    env: LeanEnvironment,
    decl: Name,
    param: Obj,
) -> LExcept<lean_obj::LString, LeanEnvironment> {
    let ext = ParamExt::from_obj(attr.ext().clone().into_obj());
    set_param_from_ext(ext, attr.attr().clone(), env, decl, param)
}

// ----- Registering builtin attributes and attribute builders -----

/// `registerBuiltinAttribute attr`: into `attributeMapRef`, once per name and only during
/// initialization (each refusal is reported by the original).
pub fn register_builtin_attribute(
    attr: lean_types::lean::attributes::AttributeImpl,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_containers::HashMapExt;
    use lean_types::lean::attributes::{AttributeImplApi, AttributeImplCoreApi};
    let r = lean_obj::monad::LeanRef::new(
        lean_calls::lean::attributes::ATTRIBUTE_MAP_REF
            .get()
            .clone(),
    )
    .expect("attributeMapRef: an IO.Ref");
    let name = attr.to_attribute_impl_core().name().clone();
    let m = AttrMap::from_obj(r.get());
    if m.contains(&name) || !lean_calls::lean::importing_flag::initializing() {
        drop(m);
        return orig_io(orig::register_builtin_attribute(attr));
    }
    r.set(m.insert(name, attr).into_obj());
    Ok(Obj::boxed(0))
}

/// `registerAttributeImplBuilder builderId builder`: into `attributeImplBuilderTableRef`, once
/// per id (a repeated id is reported by the original).
pub fn register_attribute_impl_builder(
    builder_id: Name,
    builder: Obj,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_containers::HashMapExt;
    type Table = lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj>;
    let r = lean_obj::monad::LeanRef::new(
        lean_calls::lean::attributes::ATTRIBUTE_IMPL_BUILDER_TABLE_REF
            .get()
            .clone(),
    )
    .expect("attributeImplBuilderTableRef: an IO.Ref");
    let table = Table::from_obj(r.get());
    if table.contains(&builder_id) {
        drop(table);
        return orig_io(orig::register_attribute_impl_builder(builder_id, builder));
    }
    r.set(table.insert(builder_id, builder).into_obj());
    Ok(Obj::boxed(0))
}
