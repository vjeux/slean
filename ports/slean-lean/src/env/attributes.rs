//! Lean/Attributes.lean: the attribute lookups (`TagAttribute.hasTag`,
//! `ParametricAttribute.getParam?`, `EnumAttributes.getValue`) over the persistent extensions'
//! imported entries (sorted by `Name.quickLt`, so binary-searched) and their local states.
//! Registration, the attribute table and `add`/`erase` stay Lean's.

use crate::env::environment::{get_module_entries, get_module_idx_for_q, persistent_get_state};
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::attributes::{
    EnumAttributes, EnumAttributesApi, ParametricAttribute, ParametricAttributeApi, TagAttribute,
    TagAttributeApi,
};
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{TreeMapExt, TreeSetExt};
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
#[lean_obj::lean_export("Lean.TagAttribute.hasTag", boxed)]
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
        None => {
            // spec 031 FR99: a read of the key `decl` only (whether the local state holds it), as
            // `TagDeclarationExtension.isTagged` records its reads (slean-env's env_extension).
            if slean_record::active() {
                let name =
                    lean_types::lean::environment::EnvExtensionApi::name(ext.to_env_extension())
                        .clone();
                slean_record::keyed::read(slean_record::keyed::ext_fp(&name), decl);
            }
            let s = slean_record::unrecorded(|| local_state(inst(), ext, env, decl));
            TreeSet::<Name>::cast_ref(&s).contains(quick_cmp, decl)
        }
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
    get_param_from_ext_q_export(inst, ext, preserve_order, env, decl, &LOption::none())
}

/// Exported `ParametricAttribute.getParamFromExt?` (v4.38 adds `modIdx? : Option ModuleIdx`).
#[lean_obj::lean_export("Lean.ParametricAttribute.getParamFromExt?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4, x5, x6 borrowed), red_arg_boxed)]
pub fn get_param_from_ext_q_export(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<
        Prod<Name, Obj>,
        Prod<Name, Obj>,
        Prod<lean_types::List<Name>, Obj>,
    >,
    preserve_order: bool,
    env: LeanEnvironment,
    decl: Name,
    _mod_idx_q: &LOption<lean_obj::Nat>,
) -> LOption<Obj> {
    param_from_ext(&inst, ext_obj(ext), preserve_order, &env, &decl)
}
/// A parametric attribute's state default, `([], ∅)` (its `Inhabited`), built once as Lean's
/// closed term is: every `getParam?` passes it, and building it per call was an allocation.
static PARAM_STATE_DEFAULT: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    Prod::<Obj, Obj>::new(
        lean_types::List::<Obj>::nil().into_obj(),
        TreeMap::<Name, Obj>::empty().into_obj(),
    )
    .into_obj()
});

fn param_from_ext(
    inst: &Inhabited<Obj>,
    ext: &Ext,
    preserve_order: bool,
    env: &LeanEnvironment,
    decl: &Name,
) -> LOption<Obj> {
    let _ = inst;
    LOption::from_option(param_from_ext_ref(ext, preserve_order, env, decl))
}
fn param_from_ext_ref(
    ext: &Ext,
    preserve_order: bool,
    env: &LeanEnvironment,
    decl: &Name,
) -> Option<Obj> {
    // The state's `Inhabited`: `([], default)`.
    let state_inst = || Inhabited::mk(PARAM_STATE_DEFAULT.get().clone());
    match get_module_idx_for_q(env, decl).get() {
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
    }
}
/// `ParametricAttribute.getParam? attr env decl`.
/// `ParametricAttribute.getParam?` over any view of the parameter (spec 016: callers hold
/// typed views, the export glue instantiates `Obj`; the same objects).
pub fn get_param_q<T: lean_obj::Value>(
    inst: Inhabited<T>,
    attr: &ParametricAttribute<T>,
    env: LeanEnvironment,
    decl: Name,
) -> LOption<T> {
    lean_obj::retype(get_param_q_obj(
        lean_obj::retype(inst),
        lean_obj::retype_ref(attr),
        env,
        decl,
    ))
}

/// Exported `ParametricAttribute.getParam?` (v4.38 adds `modIdx? : Option ModuleIdx`).
#[lean_obj::lean_export("Lean.ParametricAttribute.getParam?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4, x5 borrowed), red_arg_boxed)]
pub fn get_param_q_export(
    inst: Inhabited<Obj>,
    attr: &ParametricAttribute<Obj>,
    env: LeanEnvironment,
    decl: Name,
    _mod_idx_q: &LOption<lean_obj::Nat>,
) -> LOption<Obj> {
    get_param_q_obj(inst, attr, env, decl)
}

pub fn get_param_q_obj(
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
/// [`get_param_q`] for Rust callers, the environment and the name borrowed: an imported
/// declaration's lookup writes no reference count of the shared environment, and no `Option`
/// object is built (the same recorded reads and results, spec 017 FR4).
pub fn get_param_ref<T: Value>(
    attr: &ParametricAttribute<T>,
    env: &LeanEnvironment,
    decl: &Name,
) -> Option<T> {
    let attr = ParametricAttribute::<Obj>::cast_ref(attr.as_obj());
    param_from_ext_ref(ext_obj(attr.ext()), attr.preserve_order(), env, decl).map(T::from_obj)
}
/// `EnumAttributes.getValue attr env decl`.
#[lean_obj::lean_export("Lean.EnumAttributes.getValue", erased = [0], red_arg(x1, x2, x3, x4))]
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
        None => {
            // spec 031 FR99: a read of the key `decl` only, as `TagAttribute.hasTag` records it.
            if slean_record::active() {
                let name =
                    lean_types::lean::environment::EnvExtensionApi::name(ext.to_env_extension())
                        .clone();
                slean_record::keyed::read(slean_record::keyed::ext_fp(&name), decl);
            }
            let s = slean_record::unrecorded(|| local_state(state_inst(), ext, env, decl));
            TreeMap::<Name, Obj>::cast_ref(&s)
                .get(quick_cmp, decl)
                .cloned()
        }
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
    let ext = crate::lean_globals::lean::attributes::ATTRIBUTE_EXTENSION.get();
    let ext = Ext::cast_ref(ext.as_obj());
    let mode = ext.to_env_extension().async_mode().clone();
    let s = crate::env::environment::persistent_state_ref(
        || {
            crate::lean_globals::lean::attributes::INST_INHABITED_ATTRIBUTE_EXTENSION_STATE_DEFAULT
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
#[lean_obj::lean_export("Lean.isAttribute", boxed)]
pub fn is_attribute(env: LeanEnvironment, attr_name: &Name) -> bool {
    use slean_rt::containers::HashMapExt;
    attribute_map(&env).contains(attr_name)
}
/// `getAttributeNames env`: the table's keys, consed in its fold order.
#[lean_obj::lean_export("Lean.getAttributeNames")]
pub fn get_attribute_names(env: LeanEnvironment) -> lean_types::List<Name> {
    use slean_rt::containers::HashMapExt;
    attribute_map(&env).fold(lean_types::List::nil(), |r, n, _| {
        lean_types::List::cons(n.clone(), r)
    })
}
/// `getAttributeImpl env attrName`.
#[lean_obj::lean_export("Lean.getAttributeImpl")]
pub fn get_attribute_impl(
    env: LeanEnvironment,
    attr_name: Name,
) -> lean_types::init::prelude::Except<lean_obj::LString, lean_types::lean::attributes::AttributeImpl>
{
    use lean_types::init::prelude::{Except, ExceptApi};
    use slean_rt::containers::HashMapExt;
    match attribute_map(&env).get(&attr_name) {
        Some(a) => Except::ok(a.clone()),
        None => Except::error(unknown_attribute_msg(attr_name)),
    }
}
/// `getAttributeImpl`'s error for an attribute the environment does not know.
fn unknown_attribute_msg(attr_name: Name) -> lean_obj::LString {
    let n = slean_init::core_data::init::data::to_string::name::name_to_string(attr_name, true);
    lean_obj::LString::new(&format!("Unknown attribute `{}`", n.as_str()))
}
/// `ofExcept (getAttributeImpl env attrName)`'s error at `AttrM`: `throwError` of the message.
fn throw_unknown_attribute(
    m: &mut lean_types::monad::CoreM<'_>,
    attr_name: Name,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    let msg = crate::data::vocab::message_format::string_to_message_data_port(
        unknown_attribute_msg(attr_name),
    );
    crate::core::rt::monad_env::throw_error(m, msg)
}
/// `Attribute.add declName attrName stx kind` (`AttrM` is `CoreM`): the attribute's own `add`, an
/// unknown attribute's error thrown at the current reference.
#[lean_obj::lean_export("Lean.Attribute.add", boxed, repr(x3 = u8), types(ret = "()"))]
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
        use slean_rt::containers::HashMapExt;
        attribute_map(&env).get(&attr_name).map(|a| a.add().clone())
    };
    let Some(add) = add else {
        return throw_unknown_attribute(m, attr_name);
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
#[lean_obj::lean_export("Lean.Attribute.erase", boxed, types(ret = "()"))]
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
        use slean_rt::containers::HashMapExt;
        attribute_map(&env)
            .get(&attr_name)
            .map(|a| a.erase().clone())
    };
    let Some(erase) = erase else {
        return throw_unknown_attribute(m, attr_name);
    };
    lean_obj::closure::Closure::from_obj(erase)
        .call(m, vec![decl_name.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

// ----- Argument checks, attribute builders and the `set` operations -----

type LExcept<E, A> = lean_types::init::prelude::Except<E, A>;
type CoreResult<T> = Result<T, lean_types::lean::exception::Exception>;

fn name_of(s: &str) -> Name {
    let mut n = Name::anonymous();
    for part in s.split('.') {
        n = Name::str(n, lean_obj::LString::new(part));
    }
    n
}

/// `Attribute.Builtin.ensureNoArgs stx`.
#[lean_obj::lean_export("Lean.Attribute.Builtin.ensureNoArgs", boxed)]
pub fn ensure_no_args(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<()> {
    use lean_types::init::prelude::SyntaxView;
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let eq = |a: &Name, s: &str| lean_types::externs::init::prelude::name_beq(a, &name_of(s));
    let none_at = |i: u64| {
        slean_init::core_data::init::meta::defs::syntax_is_none(
            &slean_init::core_data::init::prelude::syntax_get_arg(
                &stx,
                &lean_obj::Nat::from_u64(i),
            ),
        )
    };
    if eq(&k, "Lean.Parser.Attr.simple") && none_at(1) && none_at(2) {
        return Ok(());
    }
    if eq(&k, "Lean.Parser.Attr.class") || matches!(stx.view(), SyntaxView::Missing) {
        return Ok(());
    }
    crate::core::rt::monad_env::throw_error_at(
        m,
        &stx,
        crate::core::rt::message::of_str(
            "Unexpected attribute argument: This attribute takes no arguments",
        ),
    )
}

/// `Attribute.Builtin.getIdent? stx`: the identifier argument of a `simple`, `macro` or `export`
/// attribute.
#[lean_obj::lean_export("Lean.Attribute.Builtin.getIdent?", boxed)]
pub fn get_ident_q(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<lean_types::Option<lean_types::init::prelude::Syntax>> {
    use lean_types::OptionApi;
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let eq = |a: &Name, s: &str| lean_types::externs::init::prelude::name_beq(a, &name_of(s));
    if eq(&k, "Lean.Parser.Attr.simple") {
        let a1 =
            slean_init::core_data::init::prelude::syntax_get_arg(&stx, &lean_obj::Nat::small(1));
        if !slean_init::core_data::init::meta::defs::syntax_is_none(&a1) {
            let a10 =
                slean_init::core_data::init::prelude::syntax_get_arg(&a1, &lean_obj::Nat::small(0));
            if slean_init::core_data::init::prelude::syntax_is_ident(&a10) {
                return Ok(lean_types::Option::some(a10));
            }
        }
        return Ok(lean_types::Option::none());
    }
    if eq(&k, "Lean.Parser.Attr.macro") || eq(&k, "Lean.Parser.Attr.export") {
        return Ok(lean_types::Option::some(
            slean_init::core_data::init::prelude::syntax_get_arg(&stx, &lean_obj::Nat::small(1)),
        ));
    }
    crate::core::rt::monad_env::throw_error_at(
        m,
        &stx,
        crate::core::rt::message::of_str("Unexpected attribute argument"),
    )
}

/// `Attribute.Builtin.getIdent stx`: `getIdent?`'s identifier.
#[lean_obj::lean_export("Lean.Attribute.Builtin.getIdent", boxed)]
pub fn get_ident(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<lean_types::init::prelude::Syntax> {
    use lean_types::OptionApi;
    match get_ident_q(m, stx.clone())?.get() {
        Some(id) => Ok(id.clone()),
        None => {
            let msg = crate::m!(
                "Unexpected attribute argument: Expected identifier, but found",
                crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(&stx))
            );
            crate::core::rt::monad_env::throw_error_at(m, &stx, msg)
        }
    }
}

/// `Attribute.Builtin.getId stx`: the name of `getIdent`'s identifier.
#[lean_obj::lean_export("Lean.Attribute.Builtin.getId", boxed)]
pub fn get_id(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<Name> {
    let id = get_ident(m, stx)?;
    Ok(slean_init::core_data::init::prelude::syntax_get_id(&id))
}

/// `Attribute.Builtin.getPrio stx`: the optional priority of a `simple` attribute.
#[lean_obj::lean_export("Lean.Attribute.Builtin.getPrio", boxed)]
pub fn get_prio(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<lean_obj::Nat> {
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if lean_types::externs::init::prelude::name_beq(&k, &name_of("Lean.Parser.Attr.simple")) {
        return get_attr_param_opt_prio(
            m,
            slean_init::core_data::init::prelude::syntax_get_arg(&stx, &lean_obj::Nat::small(1)),
        );
    }
    let msg = crate::m!(
        "Unexpected attribute argument: Expected an optional priority, but found",
        crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(&stx))
    );
    crate::core::rt::monad_env::throw_error_at(m, &stx, msg)
}

/// `getAttrParamOptPrio optPrioStx`: the default priority (1000) when absent, else the numeral.
#[lean_obj::lean_export("Lean.getAttrParamOptPrio", boxed)]
pub fn get_attr_param_opt_prio(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<lean_obj::Nat> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(&stx) {
        return Ok(lean_obj::Nat::small(1000));
    }
    let arg = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &lean_obj::Nat::small(0));
    match slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&arg).get() {
        Some(p) => Ok(p.clone()),
        None => {
            let msg = crate::m!(
                "Unexpected attribute argument: Expected a priority, but found",
                crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(&stx))
            );
            crate::core::rt::monad_env::throw_error_at(m, &stx, msg)
        }
    }
}

/// `getNumBuiltinAttributesImpl` (`lean_get_num_attributes`): the size of `attributeMapRef`.
#[lean_obj::lean_export(
    "Lean.getNumBuiltinAttributesImpl",
    symbol = "lean_get_num_attributes",
    io,
    boxed
)]
pub fn get_num_builtin_attributes_impl()
-> Result<lean_obj::Nat, lean_types::init::system::io_error::Error> {
    use slean_rt::containers::HashMapExt;
    let r = lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::attributes::ATTRIBUTE_MAP_REF
            .get()
            .clone(),
    )
    .expect("attributeMapRef: an IO.Ref");
    let map = AttrMap::from_obj(r.get());
    Ok(lean_obj::Nat::small(map.size()))
}

crate::env::environment::keyed_tags! {
    static ATTRIBUTE_TAGS = "attribute-modules";
}

/// spec 011 FR32: whether the attribute `name`, if an initializer registered it, is `env`'s: a
/// builtin one, or one a module of `env`'s imports registered. The registries keyed by an
/// attribute's name (the simp, simproc, `sym` simp and label extensions' maps, which the
/// initializer registering the attribute fills) are each environment's by it.
pub fn attribute_of_env(env: &LeanEnvironment, name: &Name) -> bool {
    ATTRIBUTE_TAGS.visible(env, name)
}

/// `updateEnvAttributesImpl env` (`@[export lean_update_env_attributes]`): every builtin
/// attribute of `attributeMapRef` the environment's table lacks, added in the ref's fold order;
/// of those a module's initializers registered, only its importers' (spec 011 FR32: a process
/// that imported another closure holds that closure's attributes too).
#[lean_obj::lean_export(
    "Lean.updateEnvAttributesImpl",
    symbol = "lean_update_env_attributes",
    io,
    boxed
)]
pub fn update_env_attributes_impl(
    env: LeanEnvironment,
) -> Result<LeanEnvironment, lean_types::init::system::io_error::Error> {
    use lean_types::lean::attributes::{AttributeExtensionState, AttributeExtensionStateApi};
    use slean_rt::containers::HashMapExt;
    let r = lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::attributes::ATTRIBUTE_MAP_REF
            .get()
            .clone(),
    )
    .expect("attributeMapRef: an IO.Ref");
    let map = AttrMap::from_obj(r.get());
    let ext = crate::lean_globals::lean::attributes::ATTRIBUTE_EXTENSION.get();
    let ext = Ext::cast_ref(ext.as_obj());
    let mode = ext.to_env_extension().async_mode().clone();
    let s = AttributeExtensionState::from_obj(crate::env::environment::persistent_state_ref(
        || {
            crate::lean_globals::lean::attributes::INST_INHABITED_ATTRIBUTE_EXTENSION_STATE_DEFAULT
                .get()
                .clone()
                .into_obj()
        },
        ext,
        &env,
        &mode,
        &Name::anonymous(),
        false,
    ));
    let s = map.fold(s, |s, name, imp| {
        if s.map().contains(name) || !ATTRIBUTE_TAGS.visible(&env, name) {
            s
        } else {
            // spec 016: the table updated in place
            s.update_map(|m| m.insert(name.clone(), imp.clone()))
        }
    });
    Ok(crate::env::environment::persistent_set_state(
        ext.clone(),
        env,
        s.into_obj(),
        lean_types::lean::environment::WriteLog::missing(),
    ))
}

/// `throw (IO.userError msg)`.
fn io_user_error<T>(msg: &str) -> Result<T, lean_types::init::system::io_error::Error> {
    Err(slean_init::system::init::system::io_error::user_error(
        lean_obj::LString::new(msg),
    ))
}

/// `toString n` for a name (escaped, as `s!` interpolates it).
fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `mkAttributeImplOfEntry e`: the registered builder of `e.builderId` applied to the entry.
#[lean_obj::lean_export("Lean.mkAttributeImplOfEntry", io, boxed)]
pub fn mk_attribute_impl_of_entry(
    e: lean_types::lean::attributes::AttributeExtensionOLeanEntry,
) -> Result<lean_types::lean::attributes::AttributeImpl, lean_types::init::system::io_error::Error>
{
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::attributes::{AttributeExtensionOLeanEntryApi, AttributeImpl};
    use slean_rt::containers::HashMapExt;
    type Table = lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj>;
    let r = lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::attributes::ATTRIBUTE_IMPL_BUILDER_TABLE_REF
            .get()
            .clone(),
    )
    .expect("attributeImplBuilderTableRef: an IO.Ref");
    let table = Table::from_obj(r.get());
    let Some(builder) = table.get(e.builder_id()).cloned() else {
        return io_user_error(&format!(
            "Unknown attribute implementation builder `{}`",
            name_str(e.builder_id())
        ));
    };
    let res = lean_obj::closure::Closure::cast_ref(&builder)
        .apply2(e.r#ref().clone().into_obj(), e.args().clone().into_obj());
    let res = LExcept::<lean_obj::LString, AttributeImpl>::from_obj(res);
    // `IO.ofExcept`: the builder's error becomes an `IO.userError`
    match res.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => io_user_error(a0.as_str()),
        _ => unreachable!("Except: error or ok"),
    }
}

/// `EnumAttributes.setValue attrs env decl val`: the entry, added for the declaration's async
/// branch.
#[lean_obj::lean_export("Lean.EnumAttributes.setValue", erased = [0], red_arg(x1, x2, x3, x4))]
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
    let refusal = if get_module_idx_for_q(&env, &decl).get().is_some() {
        Some("Declaration is in an imported module".to_string())
    } else if !crate::env::environment::env_ext_async_may_modify(
        &ee,
        env.clone(),
        decl.clone(),
        &mode,
    ) {
        // `toString env.asyncPrefix?`: Option's `ToString`
        let pfx = match crate::env::environment::async_prefix_q(env.clone()).get() {
            None => "none".to_string(),
            Some(n) => format!("(some {})", name_str(n)),
        };
        Some(format!(
            "Declaration is not from this async context `{pfx}`"
        ))
    } else if {
        // spec 031 FR99: a read of the key `decl` only (whether it has a value already).
        if slean_record::active() {
            slean_record::keyed::read(
                slean_record::keyed::ext_fp(
                    &lean_types::lean::environment::EnvExtensionApi::name(&ee).clone(),
                ),
                &decl,
            );
        }
        let s = slean_record::unrecorded(|| local_state(state_inst(), &ext, &env, &decl));
        TreeMap::<Name, Obj>::cast_ref(&s)
            .get(quick_cmp, &decl)
            .is_some()
    } {
        Some("Attribute has already been set".to_string())
    } else {
        None
    };
    if let Some(why) = refusal {
        let msg = format!(
            "Internal error calling `{}.setValue` for `{}`: {why}",
            name_str(&lean_types::lean::environment::EnvExtensionApi::name(&ee).clone()),
            name_str(&decl)
        );
        return LExcept::error(lean_obj::LString::new(&msg));
    }
    let entry = Prod::<Name, Obj>::new(decl.clone(), val).into_obj();
    let env = crate::env::environment::add_entry(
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

/// `ParametricAttribute.setParamFromExt ext attr env decl param`.
#[lean_obj::lean_export("Lean.ParametricAttribute.setParamFromExt", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn set_param_from_ext(
    ext: ParamExt,
    attr: lean_types::lean::attributes::AttributeImpl,
    env: LeanEnvironment,
    decl: Name,
    param: Obj,
) -> LExcept<lean_obj::LString, LeanEnvironment> {
    use lean_types::init::prelude::ExceptApi;
    let e = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext.clone().into_obj());
    let state_inst = || Inhabited::mk(PARAM_STATE_DEFAULT.get().clone());
    let refusal = if get_module_idx_for_q(&env, &decl).get().is_some() {
        Some("Declaration is in an imported module")
    } else {
        let st = local_state_anon(state_inst(), &e, &env);
        TreeMap::<Name, Obj>::cast_ref(Prod::<lean_types::List<Name>, Obj>::cast_ref(&st).snd())
            .get(quick_cmp, &decl)
            .is_some()
            .then_some("Attribute has already been set")
    };
    if let Some(why) = refusal {
        use lean_types::lean::attributes::{AttributeImplApi as _, AttributeImplCoreApi as _};
        let msg = format!(
            "Failed to add parametric attribute `[{}]` to `{}`: {why}",
            name_str(attr.to_attribute_impl_core().name()),
            name_str(&decl)
        );
        return LExcept::error(lean_obj::LString::new(&msg));
    }
    let mode = e.to_env_extension().async_mode().clone();
    let entry = Prod::<Name, Obj>::new(decl, param).into_obj();
    let env = crate::env::environment::add_entry(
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
#[lean_obj::lean_export("Lean.ParametricAttribute.setParam", erased = [0], red_arg(x1, x2, x3, x4))]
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

/// `automationAttrsRef`: the attributes, such as `simp` and `grind`, that add a declaration to a
/// set of lemmas used by automation, each with its `isGuardedBy` (a `NameMap` of closures).
fn automation_attrs_ref() -> lean_obj::monad::LeanRef<Obj> {
    lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::attributes::AUTOMATION_ATTRS_REF
            .get()
            .clone(),
    )
    .expect("automationAttrsRef: an IO.Ref")
}

/// `registerAutomationAttr attrName isGuardedBy`: `attrName` adds declarations to a set used by
/// automation; `isGuardedBy p declName stx : CoreM Bool` says whether automation only uses
/// `declName`, as added by the attribute syntax `stx`, on terms containing a constant satisfying
/// `p`.
#[lean_obj::lean_export("Lean.registerAutomationAttr", io, boxed, types(ret = "()"))]
pub fn register_automation_attr(
    attr_name: Name,
    is_guarded_by: Obj,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    let r = automation_attrs_ref();
    let m = crate::data::data::name_map::basic::name_map_insert(r.get(), attr_name, is_guarded_by);
    r.set(m.into_obj());
    Ok(Obj::boxed(0))
}

/// `isAutomationAttr attrName`: `attrName` adds declarations to a set used by automation.
#[lean_obj::lean_export("Lean.isAutomationAttr", io, boxed)]
pub fn is_automation_attr(
    attr_name: &Name,
) -> Result<bool, lean_types::init::system::io_error::Error> {
    Ok(crate::data::data::name_map::basic::name_map_contains(
        &automation_attrs_ref().get(),
        attr_name,
    ))
}

/// `isAutomationAttrGuardedBy attrName p declName stx`: automation only uses `declName`, as added
/// by the automation attribute `attrName` with syntax `stx`, on terms that contain a constant
/// satisfying `p` (`false` for an attribute not registered with `registerAutomationAttr`).
#[lean_obj::lean_export("Lean.isAutomationAttrGuardedBy", boxed)]
pub fn is_automation_attr_guarded_by(
    core: &mut lean_types::monad::CoreM<'_>,
    attr_name: &Name,
    p: Obj,
    decl_name: Name,
    stx: lean_types::init::prelude::Syntax,
) -> Result<bool, lean_types::lean::exception::Exception> {
    let m = automation_attrs_ref().get();
    let Some(is_guarded_by) =
        crate::data::data::name_map::basic::name_map_find_q_as::<Obj>(&m, attr_name)
            .get()
            .cloned()
    else {
        return Ok(false);
    };
    let r = lean_obj::closure::Closure::from_obj(is_guarded_by)
        .call(core, vec![p, decl_name.into_obj(), stx.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    Ok(r.unbox().is_some_and(|b| b != 0))
}

/// `registerBuiltinAttribute attr`: into `attributeMapRef`, once per name and only during
/// initialization.
#[lean_obj::lean_export("Lean.registerBuiltinAttribute", io, boxed, types(ret = "()"))]
pub fn register_builtin_attribute(
    attr: lean_types::lean::attributes::AttributeImpl,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::attributes::{AttributeImplApi, AttributeImplCoreApi};
    use slean_rt::containers::HashMapExt;
    let r = lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::attributes::ATTRIBUTE_MAP_REF
            .get()
            .clone(),
    )
    .expect("attributeMapRef: an IO.Ref");
    let name = attr.to_attribute_impl_core().name().clone();
    let m = AttrMap::from_obj(r.get());
    if m.contains(&name) {
        return io_user_error(&format!(
            "Invalid builtin attribute declaration: `{}` has already been used",
            name_str(&name)
        ));
    }
    if !crate::data::util::importing_flag::initializing() {
        return io_user_error(
            "Failed to register attribute: Attributes can only be registered during initialization",
        );
    }
    ATTRIBUTE_TAGS.note(&name);
    r.set(m.insert(name, attr).into_obj());
    Ok(Obj::boxed(0))
}

/// `registerAttributeImplBuilder builderId builder`: into `attributeImplBuilderTableRef`, once
/// per id.
#[lean_obj::lean_export("Lean.registerAttributeImplBuilder", io, boxed, types(ret = "()"))]
pub fn register_attribute_impl_builder(
    builder_id: Name,
    builder: Obj,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use slean_rt::containers::HashMapExt;
    type Table = lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj>;
    let r = lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::attributes::ATTRIBUTE_IMPL_BUILDER_TABLE_REF
            .get()
            .clone(),
    )
    .expect("attributeImplBuilderTableRef: an IO.Ref");
    let table = Table::from_obj(r.get());
    if table.contains(&builder_id) {
        return io_user_error(&format!(
            "Attribute implementation builder `{}` has already been declared",
            name_str(&builder_id)
        ));
    }
    r.set(table.insert(builder_id, builder).into_obj());
    Ok(Obj::boxed(0))
}

// ----- The attribute errors of `AttrM` (`throwAttrMustBeGlobal`, ... in `CoreM`) -----

pub(crate) type Md = lean_types::lean::message::MessageData;

macro_rules! md_lazy {
    ($name:ident, $s:expr) => {
        static $name: lean_obj::LeanLazy<Md> = lean_obj::LeanLazy::new(|| {
            crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
                $s,
            ))
        });
    };
}
md_lazy!(M_ATTR_SCOPE, "Invalid attribute scope: Attribute `[");
md_lazy!(M_MUST_BE_GLOBAL, "]` must be global, not `");
md_lazy!(M_BACKTICK, "`");
md_lazy!(M_CANNOT_ADD, "Cannot add attribute `[");
md_lazy!(M_TO_DECL, "]` to declaration `");
md_lazy!(M_IMPORTED, "` because it is in an imported module");
md_lazy!(
    M_NOT_ASYNC,
    "` because it is not from the present async context"
);
md_lazy!(M_SPACE_BACKTICK, " `");
md_lazy!(M_ATTRIBUTE, "Attribute `[");
md_lazy!(M_CANNOT_ERASE, "]` cannot be erased");
/// `MessageData.nil`: `ofFormat Format.nil`.
static M_NIL: lean_obj::LeanLazy<Md> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::nil())
});

static S_GLOBAL: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("global"));
static S_LOCAL: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("local"));
static S_SCOPED: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("scoped"));

fn md_compose(a: Md, b: Md) -> Md {
    use lean_types::lean::message::MessageDataApi;
    Md::compose(a, b)
}

/// `throwError msg` in `CoreM`: the message in the current context, at the current reference.
pub(crate) fn core_throw_error<T>(m: &mut lean_types::monad::CoreM<'_>, msg: Md) -> CoreResult<T> {
    use lean_types::lean::exception::{Exception, ExceptionApi};
    let r = m.ctx().r#ref().clone();
    let act = lean_obj::closure::Closure::cast_ref(
        crate::lean_globals::lean::core_m::INST_ADD_MESSAGE_CONTEXT_CORE_M
            .get()
            .as_obj(),
    )
    .apply1(msg.into_obj());
    let msg = lean_obj::closure::Closure::from_obj(act)
        .call(m, vec![])
        .map_err(Exception::from_obj)?;
    Err(Exception::error(r, Md::from_obj(msg)))
}

fn of_name(n: &Name) -> Md {
    crate::data::vocab::message::message_of_name(n.clone())
}

fn of_const_name(n: &Name) -> Md {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
}

/// `throwAttrMustBeGlobal name kind`.
pub fn throw_attr_must_be_global<T>(
    m: &mut lean_types::monad::CoreM<'_>,
    name: &Name,
    kind: u8,
) -> CoreResult<T> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let k = match kind {
        0 => S_GLOBAL.get().clone(),
        1 => S_LOCAL.get().clone(),
        _ => S_SCOPED.get().clone(),
    };
    let msg = md_compose(M_ATTR_SCOPE.get().clone(), of_name(name));
    let msg = md_compose(msg, M_MUST_BE_GLOBAL.get().clone());
    let msg = md_compose(
        msg,
        crate::data::vocab::message::message_of_format(Format::text(k)),
    );
    let msg = md_compose(msg, M_BACKTICK.get().clone());
    core_throw_error(m, msg)
}

/// `throwAttrDeclInImportedModule attrName declName`.
pub fn throw_attr_decl_in_imported_module<T>(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: &Name,
    decl: &Name,
) -> CoreResult<T> {
    let msg = md_compose(M_CANNOT_ADD.get().clone(), of_name(attr));
    let msg = md_compose(msg, M_TO_DECL.get().clone());
    let msg = md_compose(msg, of_const_name(decl));
    let msg = md_compose(msg, M_IMPORTED.get().clone());
    core_throw_error(m, msg)
}

/// `throwAttrNotInAsyncCtx attrName declName asyncPrefix?`.
fn throw_attr_not_in_async_ctx<T>(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: &Name,
    decl: &Name,
    prefix: &LOption<Name>,
) -> CoreResult<T> {
    let p = match prefix.get() {
        None => M_NIL.get().clone(),
        Some(p) => md_compose(
            md_compose(M_SPACE_BACKTICK.get().clone(), of_name(p)),
            M_BACKTICK.get().clone(),
        ),
    };
    let msg = md_compose(M_CANNOT_ADD.get().clone(), of_name(attr));
    let msg = md_compose(msg, M_TO_DECL.get().clone());
    let msg = md_compose(msg, of_const_name(decl));
    let msg = md_compose(msg, M_NOT_ASYNC.get().clone());
    core_throw_error(m, md_compose(msg, p))
}

/// `TagAttribute.setTag attr decl`'s checks: the error when `decl` is imported or not in the present
/// async context.
pub fn tag_attribute_set_tag_check(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: &TagAttribute,
    decl: &Name,
) -> CoreResult<()> {
    use lean_types::lean::attributes::AttributeImplApi as _;
    use lean_types::lean::attributes::AttributeImplCoreApi as _;
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let env = m.with_state(|s| s.env().clone());
    let name = attr.attr().to_attribute_impl_core().name().clone();
    if get_module_idx_for_q(&env, decl).get().is_some() {
        return throw_attr_decl_in_imported_module(m, &name, decl);
    }
    let ext = attr.ext();
    let mode = ext.to_env_extension().async_mode().clone();
    let ee = lean_types::lean::environment::EnvExtension::<Obj>::from_obj(
        ext.to_env_extension().clone().into_obj(),
    );
    if !crate::env::environment::env_ext_async_may_modify(&ee, env.clone(), decl.clone(), &mode) {
        let p = crate::env::environment::async_prefix_q(env);
        return throw_attr_not_in_async_ctx(m, &name, decl, &p);
    }
    Ok(())
}

/// `TagAttribute.setTag attr decl`'s `modifyEnv` function: `attr.ext.addEntry (asyncDecl := decl)
/// env decl` (the caller's `modifyEnv`, so that a `MetaM` caller resets its cache).
pub fn tag_attribute_set_tag_entry(
    attr: &TagAttribute,
    env: LeanEnvironment,
    decl: &Name,
) -> LeanEnvironment {
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(
        attr.ext().clone().into_obj(),
    );
    let mode = ext.to_env_extension().async_mode().clone();
    crate::env::environment::add_entry(
        ext,
        env,
        decl.clone().into_obj(),
        &mode,
        decl.clone(),
        lean_types::lean::environment::WriteLog::decl(decl.clone()),
    )
}

/// The default `erase` of an attribute: ``throwError "Attribute `[{name}]` cannot be erased"``.
pub fn throw_cannot_be_erased<T>(
    m: &mut lean_types::monad::CoreM<'_>,
    name: &Name,
) -> CoreResult<T> {
    let msg = md_compose(M_ATTRIBUTE.get().clone(), of_name(name));
    core_throw_error(m, md_compose(msg, M_CANNOT_ERASE.get().clone()))
}

// ----- `registerTagAttribute` (its closures paps of its exported lambdas) -----

type TagSet = TreeSet<Name>;

static RTA_NO_ENTRIES: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Name>::new().into_obj());

/// `registerTagAttribute`'s `exportEntriesFn` (`_lam_1`): `fun _ => #[]`.
#[lean_obj::lean_export("Lean.registerTagAttribute._lam_1", boxed)]
pub fn rta_no_entries_lam(_s: &Obj) -> Obj {
    RTA_NO_ENTRIES.get().clone()
}

/// `registerTagAttribute`'s `replay?` (`_lam_0`): the new constants `newState` tags, added to `s`.
#[lean_obj::lean_export("Lean.registerTagAttribute._lam_0", boxed)]
pub fn rta_replay_lam(_old: &Obj, new: &Obj, consts: Obj, s: Obj) -> Obj {
    let new = TagSet::cast_ref(new);
    lean_types::List::<Name>::from_obj(consts)
        .iter()
        .fold(TagSet::from_obj(s), |s, c| {
            if new.contains(quick_cmp, c) {
                s.insert(quick_cmp, c.clone())
            } else {
                s
            }
        })
        .into_obj()
}

static RTA_STATS_PREFIX: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let t = |s: &str| Format::text(lean_obj::LString::new(s));
    let line = Format::line();
    Format::append(
        Format::append(t("tag attribute"), line),
        t("number of local entries: "),
    )
    .into_obj()
});

/// `registerTagAttribute`'s `statsFn` (`_lam_2`): `"tag attribute" ++ Format.line ++ "number of
/// local entries: " ++ format s.size`.
#[lean_obj::lean_export("Lean.registerTagAttribute._lam_2", boxed)]
pub fn rta_stats_lam(s: &Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let n = lean_obj::Nat::from_u64(TagSet::cast_ref(s).size() as u64);
    let text = Format::text(slean_init::core_data::init::data::repr::nat_repr_fast(&n));
    Format::append(Format::from_obj(RTA_STATS_PREFIX.get().clone()), text).into_obj()
}

/// `registerTagAttribute`'s `exportEntriesFnEx` (`_lam_3`): the tagged names in order, the
/// exported ones those the exporting environment has.
#[lean_obj::lean_export("Lean.registerTagAttribute._lam_3")]
pub fn rta_export_entries_lam(env: Obj, es: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi};
    let env = LeanEnvironment::from_obj(env);
    let all: Vec<Name> = TagSet::from_obj(es).foldl(Vec::new(), |mut v, n| {
        v.push(n.clone());
        v
    });
    let exporting = crate::env::environment::set_exporting(env, true);
    let exported: Vec<Name> = all
        .iter()
        .filter(|n| crate::env::environment::contains(exporting.clone(), (*n).clone(), false))
        .cloned()
        .collect();
    let exported = if exported.is_empty() {
        LArray::<Name>::from_obj(RTA_NO_ENTRIES.get().clone())
    } else {
        LArray::from_vec(exported)
    };
    OLeanEntries::<LArray<Name>>::mk(exported.clone(), exported, LArray::from_vec(all)).into_obj()
}

/// `registerTagAttribute`'s `erase` (`_lam_4`, given the attribute's name).
#[lean_obj::lean_export("Lean.registerTagAttribute._lam_4", via = "Lean.Core.CoreM", boxed)]
pub fn rta_erase_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    name: Obj,
    _decl: &Obj,
) -> CoreResult<Obj> {
    throw_cannot_be_erased(m, &Name::from_obj(name))
}

/// `registerTagAttribute`'s `addImportedFn` (`_lam_5`, given `{}`; an `ImportM` action returning
/// its `EST.Out` cell): `fun _ _ => pure {}`.
#[lean_obj::lean_export("Lean.registerTagAttribute._lam_5", world, boxed)]
pub fn rta_add_imported_lam(empty: Obj, _as: &Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// `registerTagAttribute`'s `mkInitial` (`_lam_6`, given `{}`; an `IO` action returning its
/// `EST.Out` cell): `pure {}`.
#[lean_obj::lean_export("Lean.registerTagAttribute._lam_6", world, boxed)]
pub fn rta_mk_initial_lam(empty: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// `registerTagAttribute`'s `add` (`_lam_8`, given the extension, `validate` and the attribute's
/// name): no arguments, global only, not imported, from the present async context, validated,
/// then the tag.
#[lean_obj::lean_export("Lean.registerTagAttribute._lam_8", via = "Lean.Core.CoreM", boxed)]
pub fn rta_add_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    ext: Obj,
    validate: Obj,
    name: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    use lean_types::lean::core_m::{Cache, CacheApi, StateApi};
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use slean_rt::containers::PersistentHashMapExt;
    let (name, decl) = (Name::from_obj(name), Name::from_obj(decl));
    ensure_no_args(m, lean_types::init::prelude::Syntax::from_obj(stx))?;
    if kind != 0 {
        return throw_attr_must_be_global(m, &name, kind);
    }
    let env = m.with_state(|s| s.env().clone());
    if get_module_idx_for_q(&env, &decl).get().is_some() {
        return throw_attr_decl_in_imported_module(m, &name, &decl);
    }
    let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext);
    let mode = ext.to_env_extension().async_mode().clone();
    let ee = lean_types::lean::environment::EnvExtension::<Obj>::from_obj(
        ext.to_env_extension().clone().into_obj(),
    );
    if !crate::env::environment::env_ext_async_may_modify(&ee, env.clone(), decl.clone(), &mode) {
        let p = crate::env::environment::async_prefix_q(env);
        return throw_attr_not_in_async_ctx(m, &name, &decl, &p);
    }
    lean_obj::closure::Closure::cast_ref(&validate)
        .call(m, vec![decl.clone().into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    let entry = decl.clone().into_obj();
    m.state().update(|s| {
        let env = crate::env::environment::add_entry(
            ext.clone(),
            s.env().clone(),
            entry.clone(),
            &mode,
            decl.clone(),
            lean_types::lean::environment::WriteLog::decl(decl.clone()),
        );
        s.with_env(env).with_cache(Cache::mk(
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        ))
    });
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn rta_no_entries_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerTagAttribute___lam__1___boxed" / 1;
    pap fn rta_replay_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerTagAttribute___lam__0___boxed" / 4;
    pap fn rta_stats_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerTagAttribute___lam__2___boxed" / 1;
    pap fn rta_export_entries_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerTagAttribute___lam__3" / 2;
    pap fn rta_erase_lam_pap(name: Obj) -> lean_obj::closure::Closure =
        "l_Lean_registerTagAttribute___lam__4___boxed" / 5;
    pap fn rta_add_imported_lam_pap(empty: Obj) -> lean_obj::closure::Closure =
        "l_Lean_registerTagAttribute___lam__5___boxed" / 4;
    pap fn rta_mk_initial_lam_pap(empty: Obj) -> lean_obj::closure::Closure =
        "l_Lean_registerTagAttribute___lam__6___boxed" / 2;
    pap fn rta_add_lam_pap(ext: Obj, validate: Obj, name: Obj) -> lean_obj::closure::Closure =
        "l_Lean_registerTagAttribute___lam__8___boxed" / 9;
    pap fn rta_name_set_insert_pap() -> lean_obj::closure::Closure = "l_Lean_NameSet_insert" / 2;
}

/// `registerTagAttribute name descr validate ref applicationTime asyncMode logWrites`: a
/// persistent extension of the tagged names and its builtin attribute.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.registerTagAttribute", io, boxed, repr(x4 = u8))]
pub fn register_tag_attribute(
    name: Name,
    descr: lean_obj::LString,
    validate: Obj,
    r#ref: Name,
    application_time: lean_types::lean::attributes::AttributeApplicationTime,
    async_mode: lean_types::lean::environment::AsyncMode,
    log_writes: bool,
) -> Result<lean_types::lean::attributes::TagAttribute, lean_types::init::system::io_error::Error> {
    use lean_types::lean::attributes::{
        AttributeImpl, AttributeImplApi, AttributeImplCore, AttributeImplCoreApi, TagAttribute,
        TagAttributeApi,
    };
    use lean_types::lean::environment::{
        PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi,
    };
    let empty = || TagSet::empty().into_obj();
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        r#ref.clone(),
        rta_mk_initial_lam_pap(empty()).into_obj(),
        rta_add_imported_lam_pap(empty()).into_obj(),
        rta_name_set_insert_pap().into_obj(),
        rta_export_entries_lam_pap().into_obj(),
        rta_stats_lam_pap().into_obj(),
        async_mode,
        LOption::some(rta_replay_lam_pap().into_obj()),
        false,
        log_writes,
    );
    let d =
        PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, rta_no_entries_lam_pap().into_obj());
    let ext = crate::env::environment::register_persistent_env_extension_unsafe(
        &Inhabited::mk(Obj::boxed(0)),
        d,
    )?;
    let add = rta_add_lam_pap(ext.clone().into_obj(), validate, name.clone().into_obj());
    let attr_core = AttributeImplCore::mk(r#ref, name.clone(), descr, application_time);
    let attr = AttributeImpl::mk(
        attr_core,
        add.into_obj(),
        rta_erase_lam_pap(name.into_obj()).into_obj(),
        default_forwarded_attrs(),
    );
    register_builtin_attribute(attr.clone())?;
    Ok(TagAttribute::mk(
        attr,
        lean_obj::Lean::from_obj(ext.into_obj()),
    ))
}

/// Default `AttributeImpl.forwardedAttrs`: `fun _ => #[]` (Lean v4.38, Lean/Attributes.lean).
pub fn default_forwarded_attrs() -> Obj {
    static F: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        lean_obj::closure::Closure::from_fn(1, |_| LArray::<Obj>::new().into_obj()).into_obj()
    });
    F.get().clone()
}

// ----- `registerParametricAttributeExt`, `registerParametricAttributeForExt`,
// `registerParametricAttribute` (closures paps of their exported lambdas) -----

type ParamMap = TreeMap<Name, Obj>;
type ParamState = Prod<lean_types::List<Name>, Obj>;

static RPAE_NO_ENTRIES: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());
/// `([], {})`: the initial state (one shared object, as Lean's closed term is).
static RPAE_EMPTY_STATE: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::ListApi;
    ParamState::new(lean_types::List::nil(), ParamMap::empty().into_obj()).into_obj()
});

/// `registerParametricAttributeExt`'s `addEntryFn` (`_lam_0`): `fun (decls, m) (n, v) => (n ::
/// decls, m.insert n v)`.
#[lean_obj::lean_export("Lean.registerParametricAttributeExt._redArg._lam_0")]
pub fn rpae_add_entry_lam(s: Obj, p: Obj) -> Obj {
    use lean_types::ListApi;
    let s = ParamState::from_obj(s);
    let p = Prod::<Name, Obj>::from_obj(p);
    let decls = lean_types::List::cons(p.fst().clone(), s.fst().clone());
    let m = ParamMap::from_obj(s.snd().clone()).insert(quick_cmp, p.fst().clone(), p.snd().clone());
    ParamState::new(decls, m.into_obj()).into_obj()
}

/// `registerParametricAttributeExt`'s `exportEntriesFnEx` (`_lam_1`, given `filterExport` and
/// `preserveOrder`): the entries in declaration order or sorted by name, the exported ones those
/// `filterExport` keeps.
#[lean_obj::lean_export("Lean.registerParametricAttributeExt._redArg._lam_1", boxed)]
pub fn rpae_export_entries_lam(filter_export: Obj, preserve_order: u8, env: Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi};
    let s = ParamState::from_obj(s);
    let m = ParamMap::cast_ref(s.snd());
    let all: Vec<Obj> = if preserve_order != 0 {
        // `decls.toArray.reverse.filterMap fun n => return (n, ← m.find? n)`
        let mut decls: Vec<Name> = s.fst().iter().cloned().collect();
        decls.reverse();
        decls
            .into_iter()
            .filter_map(|n| {
                m.get(quick_cmp, &n)
                    .map(|v| Prod::<Name, Obj>::new(n.clone(), v.clone()).into_obj())
            })
            .collect()
    } else {
        // `m.foldl (fun a n p => a.push (n, p)) #[]`, already in `Name.quickLt` order
        m.foldl(Vec::new(), |mut a, n, p| {
            a.push(Prod::<Name, Obj>::new(n.clone(), p.clone()).into_obj());
            a
        })
    };
    let f = lean_obj::closure::Closure::cast_ref(&filter_export);
    let exported: Vec<Obj> = all
        .iter()
        .filter(|e| {
            let e = Prod::<Name, Obj>::cast_ref(e);
            f.apply3(env.clone(), e.fst().clone().into_obj(), e.snd().clone())
                .unbox()
                == Some(1)
        })
        .cloned()
        .collect();
    let exported = if exported.is_empty() {
        LArray::<Obj>::from_obj(RPAE_NO_ENTRIES.get().clone())
    } else {
        LArray::from_vec(exported)
    };
    OLeanEntries::<LArray<Obj>>::mk(exported.clone(), exported, LArray::from_vec(all)).into_obj()
}

static RPAE_STATS_PREFIX: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let t = |s: &str| Format::text(lean_obj::LString::new(s));
    Format::append(
        Format::append(t("parametric attribute"), Format::line()),
        t("number of local entries: "),
    )
    .into_obj()
});

/// `registerParametricAttributeExt`'s `statsFn` (`_lam_2`): `"parametric attribute" ++
/// Format.line ++ "number of local entries: " ++ format m.size`.
#[lean_obj::lean_export("Lean.registerParametricAttributeExt._redArg._lam_2")]
pub fn rpae_stats_lam(s: Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let s = ParamState::from_obj(s);
    let n = lean_obj::Nat::from_u64(ParamMap::cast_ref(s.snd()).size() as u64);
    let text = Format::text(slean_init::core_data::init::data::repr::nat_repr_fast(n));
    Format::append(Format::from_obj(RPAE_STATS_PREFIX.get().clone()), text).into_obj()
}

/// `registerParametricAttributeExt`'s `exportEntriesFn` (`_lam_3`): `fun _ => #[]`.
#[lean_obj::lean_export("Lean.registerParametricAttributeExt._redArg._lam_3", boxed)]
pub fn rpae_no_entries_lam(_s: &Obj) -> Obj {
    RPAE_NO_ENTRIES.get().clone()
}

/// `registerParametricAttributeExt`'s `mkInitial` (`_lam_4`, given `([], {})`; an `IO` action
/// returning its `EST.Out` cell).
#[lean_obj::lean_export("Lean.registerParametricAttributeExt._redArg._lam_4", world, boxed)]
pub fn rpae_mk_initial_lam(s: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(s))
}

/// `registerParametricAttributeExt`'s `addImportedFn` (`_lam_5`, given `([], {})`; an `ImportM`
/// action returning its `EST.Out` cell).
#[lean_obj::lean_export("Lean.registerParametricAttributeExt._redArg._lam_5", world, boxed)]
pub fn rpae_add_imported_lam(s: Obj, _as: &Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(s))
}

lean_obj::import! {
    pap fn rpae_add_entry_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerParametricAttributeExt___redArg___lam__0" / 2;
    pap fn rpae_export_entries_lam_pap(filter_export: Obj, preserve_order: Obj) -> lean_obj::closure::Closure =
        "l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed" / 4;
    pap fn rpae_stats_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerParametricAttributeExt___redArg___lam__2" / 1;
    pap fn rpae_no_entries_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerParametricAttributeExt___redArg___lam__3___boxed" / 1;
    pap fn rpae_mk_initial_lam_pap(s: Obj) -> lean_obj::closure::Closure =
        "l_Lean_registerParametricAttributeExt___redArg___lam__4___boxed" / 2;
    pap fn rpae_add_imported_lam_pap(s: Obj) -> lean_obj::closure::Closure =
        "l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed" / 4;
}

/// `registerParametricAttributeExt ref preserveOrder filterExport logWrites`.
#[lean_obj::lean_export("Lean.registerParametricAttributeExt", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, void), red_arg_boxed)]
pub fn register_parametric_attribute_ext(
    r#ref: Name,
    preserve_order: bool,
    filter_export: Obj,
    log_writes: bool,
) -> Result<ParamExt, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{
        AsyncMode, PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi,
    };
    let empty = || RPAE_EMPTY_STATE.get().clone();
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        r#ref,
        rpae_mk_initial_lam_pap(empty()).into_obj(),
        rpae_add_imported_lam_pap(empty()).into_obj(),
        rpae_add_entry_lam_pap().into_obj(),
        rpae_export_entries_lam_pap(filter_export, Obj::boxed(preserve_order as usize)).into_obj(),
        rpae_stats_lam_pap().into_obj(),
        AsyncMode::from_obj(Obj::boxed(2)),
        LOption::none(),
        false,
        log_writes,
    );
    let d = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(
        core,
        rpae_no_entries_lam_pap().into_obj(),
    );
    crate::env::environment::register_persistent_env_extension_unsafe(
        &Inhabited::mk(Obj::boxed(0)),
        d,
    )
    .map(|e| ParamExt::from_obj(e.into_obj()))
}

/// `registerParametricAttributeForExt`'s `add` (`_lam_1`, given `afterSet`, `getParam`, the
/// extension and the attribute's core): global only, not imported, the parameter recorded, then
/// `afterSet`, whose failure (other than an interrupt or a runtime exception) restores the
/// environment.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lean.registerParametricAttributeForExt._redArg._lam_0",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn rpafe_add_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    after_set: Obj,
    get_param: Obj,
    ext: Obj,
    core: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    use lean_types::lean::attributes::{AttributeImplCore, AttributeImplCoreApi};
    use lean_types::lean::core_m::{Cache, CacheApi, StateApi};
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use lean_types::lean::exception::Exception;
    use slean_rt::containers::PersistentHashMapExt;
    let name = AttributeImplCore::cast_ref(&core).name().clone();
    let decl = Name::from_obj(decl);
    if kind != 0 {
        return throw_attr_must_be_global(m, &name, kind);
    }
    let env = m.with_state(|s| s.env().clone());
    if get_module_idx_for_q(&env, &decl).get().is_some() {
        return throw_attr_decl_in_imported_module(m, &name, &decl);
    }
    let val = lean_obj::closure::Closure::cast_ref(&get_param)
        .call(m, vec![decl.clone().into_obj(), stx])
        .map_err(Exception::from_obj)?;
    let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext);
    let mode = ext.to_env_extension().async_mode().clone();
    let entry = Prod::<Name, Obj>::new(decl.clone(), val.clone()).into_obj();
    let empty_cache = || {
        Cache::mk(
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        )
    };
    m.state().update(|s| {
        let e = crate::env::environment::add_entry(
            ext.clone(),
            s.env().clone(),
            entry.clone(),
            &mode,
            decl.clone(),
            lean_types::lean::environment::WriteLog::decl(decl.clone()),
        );
        s.with_env(e).with_cache(empty_cache())
    });
    match lean_obj::closure::Closure::cast_ref(&after_set).call(m, vec![decl.into_obj(), val]) {
        Ok(r) => Ok(r),
        Err(e) => {
            let ex = Exception::from_obj(e);
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                return Err(ex);
            }
            // `setEnv env`
            m.state()
                .update(|s| s.with_env(env.clone()).with_cache(empty_cache()));
            Ok(Obj::boxed(0))
        }
    }
}

/// `registerParametricAttributeForExt`'s `erase` (`_lam_2`, given the attribute's core).
#[lean_obj::lean_export(
    "Lean.registerParametricAttributeForExt._redArg._lam_2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn rpafe_erase_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    core: Obj,
    _decl: &Obj,
) -> CoreResult<Obj> {
    use lean_types::lean::attributes::{AttributeImplCore, AttributeImplCoreApi};
    let name = AttributeImplCore::cast_ref(&core).name().clone();
    throw_cannot_be_erased(m, &name)
}

lean_obj::import! {
    pap fn rpafe_add_lam_pap(after_set: Obj, get_param: Obj, ext: Obj, core: Obj) -> lean_obj::closure::Closure =
        "l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed" / 10;
    pap fn rpafe_erase_lam_pap(core: Obj) -> lean_obj::closure::Closure =
        "l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed" / 5;
}

/// `registerParametricAttributeForExt impl ext`: the attribute over `ext`, registered as builtin.
#[lean_obj::lean_export("Lean.registerParametricAttributeForExt", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn register_parametric_attribute_for_ext(
    imp: lean_types::lean::attributes::ParametricAttributeImpl<Obj>,
    ext: ParamExt,
) -> Result<
    lean_types::lean::attributes::ParametricAttribute<Obj>,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::lean::attributes::{
        AttributeImpl, AttributeImplApi, ParametricAttribute, ParametricAttributeApi,
        ParametricAttributeImplApi,
    };
    let core = imp.to_attribute_impl_core().clone();
    let add = rpafe_add_lam_pap(
        imp.after_set().clone(),
        imp.get_param().clone(),
        ext.clone().into_obj(),
        core.clone().into_obj(),
    );
    let attr = AttributeImpl::mk(
        core.clone(),
        add.into_obj(),
        rpafe_erase_lam_pap(core.into_obj()).into_obj(),
        default_forwarded_attrs(),
    );
    register_builtin_attribute(attr.clone())?;
    Ok(ParametricAttribute::mk(attr, ext, imp.preserve_order()))
}

/// `registerParametricAttribute impl`: its extension, then the attribute over it.
#[lean_obj::lean_export("Lean.registerParametricAttribute", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn register_parametric_attribute(
    imp: lean_types::lean::attributes::ParametricAttributeImpl<Obj>,
) -> Result<
    lean_types::lean::attributes::ParametricAttribute<Obj>,
    lean_types::init::system::io_error::Error,
> {
    // spec 036 FR4: v4.33 has neither `registerParametricAttributeExt` nor
    // `registerParametricAttributeForExt` (nor the ports of their lambdas): its own
    // `registerParametricAttribute` registers both with closures of compiled code, so that an
    // environment holding them can be compacted (`--incr-header-save`), which the Rust closures of
    // this port on v4.33 prevent.

    #[allow(unreachable_code)]
    use lean_types::lean::attributes::{AttributeImplCoreApi, ParametricAttributeImplApi};
    let ext = register_parametric_attribute_ext(
        imp.to_attribute_impl_core().r#ref().clone(),
        imp.preserve_order(),
        imp.filter_export().clone(),
        false,
    )?;
    register_parametric_attribute_for_ext(imp, ext)
}

// ----- `registerEnumAttributes` (closures paps of its exported lambdas) -----

/// `registerEnumAttributes`'s `exportEntriesFn` (`_lam_0`): `fun _ => #[]`.
#[lean_obj::lean_export("Lean.registerEnumAttributes._redArg._lam_0", boxed)]
pub fn rea_no_entries_lam(_s: &Obj) -> Obj {
    RPAE_NO_ENTRIES.get().clone()
}

/// `registerEnumAttributes`'s `replay?` (`_lam_1`): the new constants' values in `newState`,
/// added to `st`.
#[lean_obj::lean_export("Lean.registerEnumAttributes._redArg._lam_1", boxed)]
pub fn rea_replay_lam(_old: &Obj, new: &Obj, consts: Obj, st: Obj) -> Obj {
    let new = ParamMap::cast_ref(new);
    lean_types::List::<Name>::from_obj(consts)
        .iter()
        .fold(ParamMap::from_obj(st), |st, c| {
            match new.get(quick_cmp, c) {
                Some(v) => st.insert(quick_cmp, c.clone(), v.clone()),
                None => st,
            }
        })
        .into_obj()
}

static REA_STATS_PREFIX: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let t = |s: &str| Format::text(lean_obj::LString::new(s));
    Format::append(
        Format::append(t("enumeration attribute extension"), Format::line()),
        t("number of local entries: "),
    )
    .into_obj()
});

/// `registerEnumAttributes`'s `statsFn` (`_lam_2`).
#[lean_obj::lean_export("Lean.registerEnumAttributes._redArg._lam_2", boxed)]
pub fn rea_stats_lam(s: &Obj) -> Obj {
    let s = s.clone();
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let n = lean_obj::Nat::from_u64(ParamMap::from_obj(s).size() as u64);
    let text = Format::text(slean_init::core_data::init::data::repr::nat_repr_fast(n));
    Format::append(Format::from_obj(REA_STATS_PREFIX.get().clone()), text).into_obj()
}

/// `registerEnumAttributes`'s `exportEntriesFnEx` (`_lam_3`): the entries by name, the exported
/// ones those the exporting environment has.
#[lean_obj::lean_export("Lean.registerEnumAttributes._redArg._lam_3", boxed)]
pub fn rea_export_entries_lam(env: Obj, m: &Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi};
    let env = LeanEnvironment::from_obj(env);
    let all: Vec<Obj> = ParamMap::cast_ref(m).foldl(Vec::new(), |mut a, n, p| {
        a.push(Prod::<Name, Obj>::new(n.clone(), p.clone()).into_obj());
        a
    });
    let exporting = crate::env::environment::set_exporting(env, true);
    let exported: Vec<Obj> = all
        .iter()
        .filter(|e| {
            crate::env::environment::contains(
                exporting.clone(),
                Prod::<Name, Obj>::cast_ref(e).fst().clone(),
                false,
            )
        })
        .cloned()
        .collect();
    let exported = if exported.is_empty() {
        LArray::<Obj>::from_obj(RPAE_NO_ENTRIES.get().clone())
    } else {
        LArray::from_vec(exported)
    };
    OLeanEntries::<LArray<Obj>>::mk(exported.clone(), exported, LArray::from_vec(all)).into_obj()
}

/// `registerEnumAttributes`'s `addEntryFn` (`_lam_4`): `fun s p => s.insert p.1 p.2`.
#[lean_obj::lean_export("Lean.registerEnumAttributes._redArg._lam_4")]
pub fn rea_add_entry_lam(s: Obj, p: Obj) -> Obj {
    let p = Prod::<Name, Obj>::from_obj(p);
    ParamMap::from_obj(s)
        .insert(quick_cmp, p.fst().clone(), p.snd().clone())
        .into_obj()
}

/// `registerEnumAttributes`'s `addImportedFn` (`_lam_6`, given `{}`; an `ImportM` action
/// returning its `EST.Out` cell).
#[lean_obj::lean_export("Lean.registerEnumAttributes._redArg._lam_6", world, boxed)]
pub fn rea_add_imported_lam(empty: Obj, _as: &Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// An enumeration attribute's `erase` (`spec_2`'s `_lam_0`, given its name).
#[lean_obj::lean_export(
    "List.mapTR.loop._at_.Lean.registerEnumAttributes.spec_2._redArg._lam_1",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn rea_erase_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    name: Obj,
    _decl: &Obj,
) -> CoreResult<Obj> {
    throw_cannot_be_erased(m, &Name::from_obj(name))
}

/// An enumeration attribute's `add` (`spec_2`'s `_lam_2`, given `validate`, its value, the
/// extension and its name): no arguments, global only, not imported, validated, then the value.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "List.mapTR.loop._at_.Lean.registerEnumAttributes.spec_2._redArg._lam_2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn rea_add_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    validate: Obj,
    val: Obj,
    ext: Obj,
    name: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    use lean_types::lean::core_m::{Cache, CacheApi, StateApi};
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use lean_types::lean::exception::Exception;
    use slean_rt::containers::PersistentHashMapExt;
    let (name, decl) = (Name::from_obj(name), Name::from_obj(decl));
    ensure_no_args(m, lean_types::init::prelude::Syntax::from_obj(stx))?;
    if kind != 0 {
        return throw_attr_must_be_global(m, &name, kind);
    }
    let env = m.with_state(|s| s.env().clone());
    if get_module_idx_for_q(&env, &decl).get().is_some() {
        return throw_attr_decl_in_imported_module(m, &name, &decl);
    }
    lean_obj::closure::Closure::cast_ref(&validate)
        .call(m, vec![decl.clone().into_obj(), val.clone()])
        .map_err(Exception::from_obj)?;
    let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext);
    let mode = ext.to_env_extension().async_mode().clone();
    let entry = Prod::<Name, Obj>::new(decl.clone(), val).into_obj();
    m.state().update(|s| {
        let e = crate::env::environment::add_entry(
            ext.clone(),
            s.env().clone(),
            entry.clone(),
            &mode,
            decl.clone(),
            lean_types::lean::environment::WriteLog::missing(),
        );
        s.with_env(e).with_cache(Cache::mk(
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        ))
    });
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn rea_no_entries_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerEnumAttributes___redArg___lam__0___boxed" / 1;
    pap fn rea_replay_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerEnumAttributes___redArg___lam__1___boxed" / 4;
    pap fn rea_stats_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerEnumAttributes___redArg___lam__2___boxed" / 1;
    pap fn rea_export_entries_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerEnumAttributes___redArg___lam__3___boxed" / 2;
    pap fn rea_add_entry_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_registerEnumAttributes___redArg___lam__4" / 2;
    pap fn rea_add_imported_lam_pap(empty: Obj) -> lean_obj::closure::Closure =
        "l_Lean_registerEnumAttributes___redArg___lam__6___boxed" / 4;
    pap fn rea_erase_lam_pap(name: Obj) -> lean_obj::closure::Closure =
        "l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed" / 5;
    pap fn rea_add_lam_pap(validate: Obj, val: Obj, ext: Obj, name: Obj) -> lean_obj::closure::Closure =
        "l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed" / 10;
}

/// `registerEnumAttributes attrDescrs validate applicationTime ref`: one extension of the
/// declarations' values and one builtin attribute per `(name, descr, val)`.
#[lean_obj::lean_export("Lean.registerEnumAttributes", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, void), red_arg_boxed, repr(x3 = u8))]
pub fn register_enum_attributes(
    attr_descrs: lean_types::List<Prod<Name, Prod<lean_obj::LString, Obj>>>,
    validate: Obj,
    application_time: lean_types::lean::attributes::AttributeApplicationTime,
    r#ref: Name,
) -> Result<
    lean_types::lean::attributes::EnumAttributes<Obj>,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::lean::attributes::{
        AttributeImpl, AttributeImplApi, AttributeImplCore, AttributeImplCoreApi, EnumAttributes,
        EnumAttributesApi,
    };
    use lean_types::lean::environment::{
        AsyncMode, PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi,
    };
    let empty = || ParamMap::empty().into_obj();
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        r#ref.clone(),
        rta_mk_initial_lam_pap(empty()).into_obj(),
        rea_add_imported_lam_pap(empty()).into_obj(),
        rea_add_entry_lam_pap().into_obj(),
        rea_export_entries_lam_pap().into_obj(),
        rea_stats_lam_pap().into_obj(),
        AsyncMode::from_obj(REA_ASYNC_MAIN_ENV.get().clone()),
        LOption::some(rea_replay_lam_pap().into_obj()),
        false,
        false,
    );
    let d =
        PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, rea_no_entries_lam_pap().into_obj());
    let ext = crate::env::environment::register_persistent_env_extension_unsafe(
        &Inhabited::mk(Obj::boxed(0)),
        d,
    )?;
    let mut attrs: Vec<AttributeImpl> = Vec::new();
    for e in attr_descrs.iter() {
        let name = e.fst().clone();
        let rest = e.snd();
        let attr_core = AttributeImplCore::mk(
            r#ref.clone(),
            name.clone(),
            rest.fst().clone(),
            application_time.clone(),
        );
        let add = rea_add_lam_pap(
            validate.clone(),
            rest.snd().clone(),
            ext.clone().into_obj(),
            name.clone().into_obj(),
        );
        attrs.push(AttributeImpl::mk(
            attr_core,
            add.into_obj(),
            rea_erase_lam_pap(name.into_obj()).into_obj(),
            default_forwarded_attrs(),
        ));
    }
    for a in &attrs {
        register_builtin_attribute(a.clone())?;
    }
    Ok(EnumAttributes::mk(
        lean_types::List::from_vec(attrs),
        lean_obj::Lean::from_obj(ext.into_obj()),
    ))
}

/// `.async .mainEnv`: the enumeration attributes' async mode.
static REA_ASYNC_MAIN_ENV: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| Obj::new_ctor(3, [], 1).u8(0, 0).finish());

/// `getBuiltinAttributeImpl attrName`: the builtin attribute registered under `attrName`.
#[lean_obj::lean_export("Lean.getBuiltinAttributeImpl", io, boxed)]
pub fn get_builtin_attribute_impl(
    attr_name: Name,
) -> Result<lean_types::lean::attributes::AttributeImpl, lean_types::init::system::io_error::Error>
{
    use slean_rt::containers::HashMapExt;
    let r = lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::attributes::ATTRIBUTE_MAP_REF
            .get()
            .clone(),
    )
    .expect("attributeMapRef: an IO.Ref");
    let m = AttrMap::from_obj(r.get());
    match m.get(&attr_name) {
        Some(a) => Ok(a.clone()),
        None => {
            let n =
                slean_init::core_data::init::data::to_string::name::name_to_string(attr_name, true);
            let msg = format!("Unknown attribute `{}`", n.as_str());
            Err(slean_init::system::init::system::io_error::user_error(
                lean_obj::LString::new(&msg),
            ))
        }
    }
}

// ----- `ensureAttrDeclIsPublic`, `ensureAttrDeclIsMeta` -----

md_lazy!(M_DECLARATION, "]`: Declaration `");
md_lazy!(M_MUST_BE_META, "` must be marked as `meta`");
md_lazy!(M_MUST_BE_PUBLIC, "` must be public");

/// `ensureAttrDeclIsPublic attrName declName attrKind`: outside the module system, or for a local
/// attribute, nothing to check; otherwise, under `withExporting`, `checkPrivateInPublic declName`
/// and the declaration must be visible.
#[lean_obj::lean_export("Lean.ensureAttrDeclIsPublic", boxed, repr(x2 = u8), types(ret = "()"))]
pub fn ensure_attr_decl_is_public(
    m: &mut lean_types::monad::CoreM<'_>,
    attr_name: Name,
    decl_name: Name,
    kind: lean_types::lean::attributes::AttributeKind,
) -> CoreResult<Obj> {
    use lean_types::lean::core_m::StateApi;
    use lean_types::lean::environment::EnvironmentHeaderApi;
    let is_module = m.with_state(|s| crate::env::environment::header(s.env()).is_module());
    if !is_module || matches!(kind, lean_types::lean::attributes::AttributeKind::Local) {
        return Ok(Obj::boxed(0));
    }
    // `withExporting`: under the module system, `modifyEnv` only when the flag changes
    let old = m.with_state(|s| s.env().is_exporting());
    if !old {
        crate::core::rt::core_m::CoreOps::modify_env(m, |e| {
            crate::env::environment::set_exporting(e, true)
        });
    }
    let r = (|| {
        crate::core::rt::monad_env::check_private_in_public(m, &decl_name)?;
        let env = m.with_state(|s| s.env().clone());
        if !crate::env::environment::contains(env, decl_name.clone(), true) {
            let msg = md_compose(M_CANNOT_ADD.get().clone(), of_name(&attr_name));
            let msg = md_compose(msg, M_DECLARATION.get().clone());
            let msg = md_compose(msg, of_const_name(&decl_name));
            return core_throw_error(m, md_compose(msg, M_MUST_BE_PUBLIC.get().clone()));
        }
        Ok(Obj::boxed(0))
    })();
    if !old {
        crate::core::rt::core_m::CoreOps::modify_env(m, |e| {
            crate::env::environment::set_exporting(e, false)
        });
    }
    r
}

/// `ensureAttrDeclIsMeta attrName declName attrKind`: under the module system the declaration must
/// be marked `meta`; then `ensureAttrDeclIsPublic`.
#[lean_obj::lean_export("Lean.ensureAttrDeclIsMeta", boxed, repr(x2 = u8), types(ret = "()"))]
pub fn ensure_attr_decl_is_meta(
    m: &mut lean_types::monad::CoreM<'_>,
    attr_name: Name,
    decl_name: Name,
    kind: lean_types::lean::attributes::AttributeKind,
) -> CoreResult<Obj> {
    use lean_types::lean::core_m::StateApi;
    use lean_types::lean::environment::EnvironmentHeaderApi;
    let (is_module, env) = m.with_state(|s| {
        (
            crate::env::environment::header(s.env()).is_module(),
            s.env().clone(),
        )
    });
    if is_module && !crate::compiler_ir::compiler::meta_attr::is_marked_meta(env, decl_name.clone())
    {
        let msg = md_compose(M_CANNOT_ADD.get().clone(), of_name(&attr_name));
        let msg = md_compose(msg, M_DECLARATION.get().clone());
        let msg = md_compose(msg, of_const_name(&decl_name));
        let msg = md_compose(msg, M_MUST_BE_META.get().clone());
        return core_throw_error(m, msg);
    }
    ensure_attr_decl_is_public(m, attr_name, decl_name, kind)
}

/// `registerAttributeOfBuilder env builderId ref args` (Lean source: src/Lean/Attributes.lean):
/// the attribute built from its builder entry, added to `attributeExtension` unless its name is
/// taken.
#[lean_obj::lean_export("Lean.registerAttributeOfBuilder", io, boxed)]
pub fn register_attribute_of_builder(
    env: LeanEnvironment,
    builder_id: Name,
    r#ref: Name,
    args: lean_types::List<lean_types::lean::data::kv_map::DataValue>,
) -> Result<LeanEnvironment, lean_types::init::system::io_error::Error> {
    use lean_types::lean::attributes::{
        AttributeExtensionOLeanEntry, AttributeExtensionOLeanEntryApi, AttributeImplApi,
        AttributeImplCoreApi,
    };
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let entry = AttributeExtensionOLeanEntry::mk(builder_id, r#ref, args);
    let attr = mk_attribute_impl_of_entry(entry.clone())?;
    let name = attr.to_attribute_impl_core().name().clone();
    if is_attribute(env.clone(), &name) {
        return Err(slean_init::system::init::system::io_error::user_error(
            lean_obj::LString::new(&format!(
                "Invalid builtin attribute declaration: `{}` has already been used",
                slean_init::core_data::init::data::to_string::name::name_to_string(name, true)
                    .as_str()
            )),
        ));
    }
    let ext = crate::lean_globals::lean::attributes::ATTRIBUTE_EXTENSION.get();
    let pext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
        ext.as_obj(),
    )
    .clone();
    let mode = pext.to_env_extension().async_mode().clone();
    Ok(crate::env::environment::add_entry(
        pext,
        env,
        lean_types::Prod::<Obj, Obj>::new(entry.into_obj(), attr.into_obj()).into_obj(),
        &mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    ))
}

/// Port entries of the rest of src/Lean/Attributes.lean (runtime's, from elab-do): the attribute
/// errors (monad-generic over `MonadError`), the builtin attribute table's queries, and
/// `Attribute.Builtin.getId?`.
pub mod rest_entries {
    use super::*;
    use lean_types::init::data::format::basic::Format;
    use lean_types::lean::message::MessageData;

    fn s(t: &str) -> MessageData {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(t))
    }
    fn comp(parts: Vec<MessageData>) -> MessageData {
        let mut it = parts.into_iter();
        let first = it.next().expect("a message part");
        it.fold(first, MessageData::compose)
    }
    fn attr_map() -> AttrMap {
        let r = lean_obj::monad::LeanRef::new(
            crate::lean_globals::lean::attributes::ATTRIBUTE_MAP_REF
                .get()
                .clone(),
        )
        .expect("attributeMapRef: an IO.Ref");
        AttrMap::from_obj(r.get())
    }

    /// `throwAttrMustBeGlobal name kind`.
    #[lean_obj::lean_export("Lean.throwAttrMustBeGlobal", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5), red_arg_boxed, repr(x5 = u8))]
    pub fn throw_attr_must_be_global(
        monad: lean_types::init::prelude::Monad<Obj>,
        merr: lean_types::lean::exception::MonadError<Obj>,
        name: Name,
        kind: lean_types::lean::attributes::AttributeKind,
    ) -> Obj {
        use lean_types::lean::attributes::AttributeKind as K;
        // `{kind}`: `ToMessageData` through `ToString`
        let k = match kind {
            K::Global => "global",
            K::Local => "local",
            _ => "scoped",
        };
        let msg = comp(vec![
            s("Invalid attribute scope: Attribute `["),
            crate::data::vocab::message::message_of_name(name),
            s("]` must be global, not `"),
            crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(k))),
            s("`"),
        ]);
        crate::env::exception::throw_error(monad, merr, msg)
    }

    /// `throwAttrDeclInImportedModule attrName declName`.
    #[lean_obj::lean_export("Lean.throwAttrDeclInImportedModule", erased = [0, 3], red_arg(x1, x2, x4, x5))]
    pub fn throw_attr_decl_in_imported_module(
        monad: lean_types::init::prelude::Monad<Obj>,
        merr: lean_types::lean::exception::MonadError<Obj>,
        attr_name: Name,
        decl_name: Name,
    ) -> Obj {
        let msg = comp(vec![
            s("Cannot add attribute `["),
            crate::data::vocab::message::message_of_name(attr_name),
            s("]` to declaration `"),
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
            s("` because it is in an imported module"),
        ]);
        crate::env::exception::throw_error(monad, merr, msg)
    }

    /// `throwAttrNotInAsyncCtx attrName declName asyncPrefix?`.
    #[lean_obj::lean_export("Lean.throwAttrNotInAsyncCtx", erased = [0, 3], red_arg(x1, x2, x4, x5, x6))]
    pub fn throw_attr_not_in_async_ctx(
        monad: lean_types::init::prelude::Monad<Obj>,
        merr: lean_types::lean::exception::MonadError<Obj>,
        attr_name: Name,
        decl_name: Name,
        async_prefix_q: lean_types::Option<Name>,
    ) -> Obj {
        // `asyncPrefix?.map (m!" `{·}`") |>.getD .nil`
        let async_prefix = match async_prefix_q.get() {
            Some(p) => comp(vec![
                s(" `"),
                crate::data::vocab::message::message_of_name(p.clone()),
                s("`"),
            ]),
            None => crate::lean_globals::lean::message::NIL.get().clone(),
        };
        let msg = comp(vec![
            s("Cannot add attribute `["),
            crate::data::vocab::message::message_of_name(attr_name),
            s("]` to declaration `"),
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
            s("` because it is not from the present async context"),
            async_prefix,
        ]);
        crate::env::exception::throw_error(monad, merr, msg)
    }

    /// `throwAttrDeclNotOfExpectedType attrName declName givenType expectedType`.
    #[lean_obj::lean_export("Lean.throwAttrDeclNotOfExpectedType", erased = [0, 3], red_arg(x1, x2, x4, x5, x6, x7))]
    pub fn throw_attr_decl_not_of_expected_type(
        monad: lean_types::init::prelude::Monad<Obj>,
        merr: lean_types::lean::exception::MonadError<Obj>,
        attr_name: Name,
        decl_name: Name,
        given: lean_types::lean::expr::Expr,
        expected: lean_types::lean::expr::Expr,
    ) -> Obj {
        let msg = attr_decl_not_of_expected_type_msg(attr_name, decl_name, given, expected);
        crate::env::exception::throw_error(monad, merr, msg)
    }

    /// `throwAttrDeclNotOfExpectedType`'s message.
    pub(crate) fn attr_decl_not_of_expected_type_msg(
        attr_name: Name,
        decl_name: Name,
        given: lean_types::lean::expr::Expr,
        expected: lean_types::lean::expr::Expr,
    ) -> MessageData {
        comp(vec![
            s("Cannot add attribute `["),
            crate::data::vocab::message::message_of_name(attr_name.clone()),
            s("]`: Declaration `"),
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
            s("` has type"),
            crate::data::vocab::message_format::indent_expr_port(given),
            s("\nbut `["),
            crate::data::vocab::message::message_of_name(attr_name),
            s("]` can only be added to declarations of type"),
            crate::data::vocab::message_format::indent_expr_port(expected),
        ])
    }

    /// `isBuiltinAttribute n`: `attributeMapRef` contains `n`.
    #[lean_obj::lean_export("Lean.isBuiltinAttribute", io, boxed)]
    pub fn is_builtin_attribute(
        n: &Name,
    ) -> Result<bool, lean_types::init::system::io_error::Error> {
        use slean_rt::containers::HashMapExt;
        Ok(attr_map().contains(n))
    }

    /// `getBuiltinAttributeNames`: `(← attributeMapRef.get).fold (init := []) fun r n _ =>
    /// n::r`.
    #[lean_obj::lean_export("Lean.getBuiltinAttributeNames", io, boxed)]
    pub fn get_builtin_attribute_names()
    -> Result<lean_types::List<Name>, lean_types::init::system::io_error::Error> {
        use slean_rt::containers::HashMapExt;
        let m = attr_map();
        Ok(m.fold(lean_types::List::<Name>::nil(), |r, n, _| {
            lean_types::List::cons(n.clone(), r)
        }))
    }

    /// `Attribute.Builtin.getId? stx`: `Syntax.getId <$> (← getIdent? stx)`.
    #[lean_obj::lean_export("Lean.Attribute.Builtin.getId?", boxed)]
    pub fn get_id_q(
        m: &mut lean_types::monad::CoreM<'_>,
        stx: lean_types::init::prelude::Syntax,
    ) -> Result<lean_types::Option<Name>, lean_types::lean::exception::Exception> {
        let ident = crate::env::attributes::get_ident_q(m, stx)?;
        Ok(match ident.get() {
            Some(i) => {
                lean_types::Option::some(slean_init::core_data::init::prelude::syntax_get_id(i))
            }
            None => lean_types::Option::none(),
        })
    }
}

/// Port entries of the lambdas src/Lean/Attributes.lean's instances close over (aux decls), so
/// their constants are native.
pub mod instance_lams {
    use lean_obj::{Obj, Value};

    /// `instMonadLiftImportMAttrM._lam_0`: `liftM (m := IO) (x { env := ← getEnv, opts := ←
    /// getOptions })`, the `IO` error lifted as `CoreM`'s `liftIOCore` does (at the current
    /// reference, `↑(toString err)`).
    #[lean_obj::lean_export("Lean.instMonadLiftImportMAttrM._lam_0", erased = [0], via = "Lean.Core.CoreM", boxed)]
    pub fn monad_lift_import_m_attr_m_lam_0(
        m: &mut lean_types::monad::CoreM<'_>,
        x: Obj,
    ) -> Result<Obj, lean_types::lean::exception::Exception> {
        use crate::core::rt::core_m::CoreOps as _;
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        use lean_types::lean::environment::ContextApi as _;
        let env = m.env();
        let opts = m.ctx().to_cold().options().clone();
        let ctx = lean_types::lean::environment::Context::mk(env, opts);
        // an `ImportM` action: `ReaderT ImportM.Context IO`, applied to its context and the world
        let r = lean_obj::closure::Closure::from_obj(x).apply2(ctx.into_obj(), Obj::boxed(0));
        // not a Lean exception: the `IO` error, lifted below.
        match lean_obj::closure::decode_est_out(r) {
            Ok(v) => Ok(v),
            Err(e) => {
                use lean_types::init::data::format::basic::{Format, FormatApi as _};
                let s = slean_init::system::init::system::io_error::to_string(
                    lean_types::init::system::io_error::Error::from_obj(e),
                );
                let r = m.ctx().r#ref().clone();
                use lean_types::lean::exception::ExceptionApi as _;
                Err(lean_types::lean::exception::Exception::error(
                    r,
                    crate::data::vocab::message::message_of_format(Format::text(s)),
                ))
            }
        }
    }
}

/// `AttributeExtension.addImported es` (private; `ImportM`): `attributeMapRef`'s attributes with
/// each imported entry's implementation (`mkAttributeImplOfEntry`) inserted, in import order;
/// no new entries. Of the attributes a module's initializers registered, only those of the
/// importing environment's modules (spec 011 FR32: a process that imported another closure holds
/// that closure's attributes too).
#[lean_obj::lean_export(
    "_private.Lean.Attributes.0.Lean.AttributeExtension.addImported",
    io,
    boxed
)]
pub fn attribute_extension_add_imported(
    es: &LArray<LArray<lean_types::lean::attributes::AttributeExtensionOLeanEntry>>,
    ctx: &lean_types::lean::environment::Context,
) -> Result<
    lean_types::lean::attributes::AttributeExtensionState,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::lean::attributes::{
        AttributeExtensionState, AttributeExtensionStateApi as _, AttributeImplApi as _,
        AttributeImplCoreApi as _,
    };
    use slean_rt::containers::HashMapExt;
    let r = lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::attributes::ATTRIBUTE_MAP_REF
            .get()
            .clone(),
    )
    .expect("attributeMapRef: an IO.Ref");
    let mut map = AttrMap::from_obj(r.get());
    {
        use lean_types::lean::environment::ContextApi as _;
        let env = ctx.env();
        let hidden = map.fold(Vec::new(), |mut hidden, name: &Name, _| {
            if !ATTRIBUTE_TAGS.visible(env, name) {
                hidden.push(name.clone());
            }
            hidden
        });
        for name in &hidden {
            map = map.erase(name);
        }
    }
    for entries in es.iter() {
        for entry in entries.iter() {
            let attr_impl = mk_attribute_impl_of_entry(entry.clone())?;
            let name = attr_impl.to_attribute_impl_core().name().clone();
            map = map.insert(name, attr_impl);
        }
    }
    Ok(AttributeExtensionState::mk(lean_types::List::nil(), map))
}

/// `addAttrEntry s e` (private): `{ s with map := s.map.insert e.2.name e.2, newEntries := e.1 ::
/// s.newEntries }`.
#[lean_obj::lean_export("_private.Lean.Attributes.0.Lean.addAttrEntry")]
pub fn add_attr_entry(
    s: lean_types::lean::attributes::AttributeExtensionState,
    e: lean_types::Prod<
        lean_types::lean::attributes::AttributeExtensionOLeanEntry,
        lean_types::lean::attributes::AttributeImpl,
    >,
) -> lean_types::lean::attributes::AttributeExtensionState {
    use lean_types::lean::attributes::{
        AttributeExtensionState, AttributeExtensionStateApi as _, AttributeImplApi as _,
        AttributeImplCoreApi as _,
    };
    use slean_rt::containers::HashMapExt;
    let name = e.snd().to_attribute_impl_core().name().clone();
    let map = s.map().clone().insert(name, e.snd().clone());
    let new_entries = lean_types::List::cons(e.fst().clone(), s.new_entries().clone());
    AttributeExtensionState::mk(new_entries, map)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_instinhabitedenvextension_default_redarg() -> lean_obj::Obj = "l_Lean_instInhabitedEnvExtension_default___redArg";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        pap fn p_l_lean_instinhabitedattributeimpl_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedAttributeImpl_default___lam__0___boxed" / 6;
        pap fn p_l_lean_instinhabitedattributeimpl_default_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedAttributeImpl_default___lam__1___boxed" / 1;
        pap fn p_l_lean_instinhabitedattributeimpl_default_lam_2_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instInhabitedAttributeImpl_default___lam__2___boxed" / 5;
        pap fn p_l_lean_instinhabitedtagattribute_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedTagAttribute_default___lam__0___boxed" / 3;
        pap fn p_l_lean_instinhabitedtagattribute_default_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedTagAttribute_default___lam__1___boxed" / 2;
        pap fn p_l_lean_instinhabitedtagattribute_default_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedTagAttribute_default___lam__2___boxed" / 2;
        pap fn p_l_lean_instinhabitedtagattribute_default_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedTagAttribute_default___lam__3___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedAttributeImpl", module = "Lean.Attributes")] pub c_l_lean_instinhabitedattributeimpl "Lean.instInhabitedAttributeImpl" = { c_l_lean_instinhabitedattributeimpl_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedAttributeImpl.default", module = "Lean.Attributes")] pub c_l_lean_instinhabitedattributeimpl_default "Lean.instInhabitedAttributeImpl.default" = {
        let v735_x_1 = c_l_lean_instinhabitedattributeimplcore_default();
        let v736_x_1 = obj(p_l_lean_instinhabitedattributeimpl_default_lam_2_boxed_1(v735_x_1.clone()));
        let v736_x_2 = obj(p_l_lean_instinhabitedattributeimpl_default_lam_0_boxed_0());
        let v736_x_3 = c_l_lean_instinhabitedattributeimplcore_default();
        let v736_x_4 = obj(p_l_lean_instinhabitedattributeimpl_default_lam_1_boxed_0());
        ctor(0, [v736_x_3.clone(), v736_x_2.clone(), v736_x_1.clone(), v736_x_4.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_instinhabitedattributeimplcore_default "Lean.instInhabitedAttributeImplCore.default" = {
        let v741_x_1 = 0u8;
        let v741_x_2 = s("");
        let v741_x_3 = boxed(0);
        let v739_x_1 = s("default");
        let v739_x_2 = s("instInhabitedAttributeImplCore");
        let v739_x_3 = s("Lean");
        let v741_x_4 = f_l_lean_name_mkstr3(v739_x_3.clone(), v739_x_2.clone(), v739_x_1.clone());
        ctor(0, [v741_x_4.clone(), v741_x_3.clone(), v741_x_2.clone()], 1).u8(0, v741_x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedTagAttribute", module = "Lean.Attributes")] pub c_l_lean_instinhabitedtagattribute "Lean.instInhabitedTagAttribute" = { c_l_lean_instinhabitedtagattribute_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedTagAttribute.default", module = "Lean.Attributes")] pub c_l_lean_instinhabitedtagattribute_default "Lean.instInhabitedTagAttribute.default" = {
        let v756_x_1 = obj(p_l_lean_instinhabitedtagattribute_default_lam_3_boxed_0());
        let v756_x_2 = obj(p_l_lean_instinhabitedtagattribute_default_lam_2_boxed_0());
        let v756_x_3 = obj(p_l_lean_instinhabitedtagattribute_default_lam_1_boxed_0());
        let v756_x_4 = obj(p_l_lean_instinhabitedtagattribute_default_lam_0_boxed_0());
        let v756_x_5 = boxed(0);
        let v756_x_6 = f_l_lean_instinhabitedenvextension_default_redarg();
        let v757_x_1 = ctor(0, [v756_x_6.clone(), v756_x_5.clone(), v756_x_4.clone(), v756_x_3.clone(), v756_x_2.clone(), v756_x_1.clone()], 0).finish();
        let v757_x_2 = c_l_lean_instinhabitedattributeimpl_default();
        ctor(0, [v757_x_2.clone(), v757_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "attributes/derived.rs"]
pub mod derived;
