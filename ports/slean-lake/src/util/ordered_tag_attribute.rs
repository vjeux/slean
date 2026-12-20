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
    slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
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
#[lean_obj::lean_export("Lake.OrderedTagAttribute.hasTag", boxed)]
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
                lean_types::externs::init::prelude::name_beq(
                    Name::cast_ref(n),
                    Name::cast_ref(decl),
                )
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
#[lean_obj::lean_export("Lake.OrderedTagAttribute.getAllEntries", boxed)]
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

// ----- `registerOrderedTagAttribute` (its closures paps of its exported lambdas)

lean_obj::import! {
    pap fn rota_lam_0_pap() -> lean_obj::closure::Closure = "l_Lake_registerOrderedTagAttribute___lam__0___boxed" / 1;
    pap fn rota_lam_1_pap() -> lean_obj::closure::Closure = "l_Lake_registerOrderedTagAttribute___lam__1___boxed" / 1;
    pap fn rota_lam_2_pap() -> lean_obj::closure::Closure = "l_Lake_registerOrderedTagAttribute___lam__2___boxed" / 1;
    pap fn rota_lam_3_pap() -> lean_obj::closure::Closure = "l_Lake_registerOrderedTagAttribute___lam__3___boxed" / 2;
    pap fn rota_lam_4_pap() -> lean_obj::closure::Closure = "l_Lake_registerOrderedTagAttribute___lam__4" / 2;
    pap fn rota_lam_5_pap(name: Obj) -> lean_obj::closure::Closure = "l_Lake_registerOrderedTagAttribute___lam__5___boxed" / 5;
    pap fn rota_lam_6_pap(empty: Obj) -> lean_obj::closure::Closure = "l_Lake_registerOrderedTagAttribute___lam__6___boxed" / 4;
    pap fn rota_lam_7_pap(empty: Obj) -> lean_obj::closure::Closure = "l_Lake_registerOrderedTagAttribute___lam__7___boxed" / 2;
    pap fn rota_lam_8_pap(ext: Obj, decl: Obj) -> lean_obj::closure::Closure = "l_Lake_registerOrderedTagAttribute___lam__8" / 3;
    pap fn rota_lam_9_pap(ext: Obj, validate: Obj, name: Obj) -> lean_obj::closure::Closure = "l_Lake_registerOrderedTagAttribute___lam__9___boxed" / 9;
}

/// `Lake.registerOrderedTagAttribute name descr validate ref`: a tag attribute whose entries keep
/// their order (an array extension, `mainOnly`), added only globally, to declarations of the
/// current module, after `validate`; it cannot be erased.
#[lean_obj::lean_export("Lake.registerOrderedTagAttribute", io, boxed)]
pub fn register_ordered_tag_attribute(
    name: lean_types::init::prelude::Name,
    descr: lean_obj::LString,
    validate: Obj,
    r#ref: lean_types::init::prelude::Name,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::attributes::{AttributeImpl, AttributeImplCore};
    use lean_types::lean::environment::{AsyncMode, PersistentEnvExtensionDescr};
    use lean_types::prelude::*;
    let empty = || LArray::<Obj>::new().into_obj();
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        r#ref.clone(),
        rota_lam_6_pap(empty()).into_obj(),
        rota_lam_5_pap(empty()).into_obj(),
        rota_lam_4_pap().into_obj(),
        rota_lam_3_pap().into_obj(),
        rota_lam_1_pap().into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
        false,
    );
    let d = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, rota_lam_0_pap().into_obj());
    let ext = slean_lean::env::environment::register_persistent_env_extension_unsafe(
        &Inhabited::mk(Obj::boxed(0)),
        d,
    )?;
    let ext = ext.into_obj();
    let add = rota_lam_9_pap(ext.clone(), validate, name.clone().into_obj());
    let attr_core = AttributeImplCore::mk(
        r#ref,
        name.clone(),
        descr,
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
    );
    let attr = AttributeImpl::mk(
        attr_core,
        add.into_obj(),
        rota_lam_5_pap(name.into_obj()).into_obj(),
        rota_lam_2_pap().into_obj(),
    );
    slean_lean::env::attributes::register_builtin_attribute(attr.clone())?;
    Ok(Obj::new_ctor(0, [attr.into_obj(), ext], 0).finish())
}

/// `registerOrderedTagAttribute._lam_0 es`: `es`.
#[lean_obj::lean_export("Lake.registerOrderedTagAttribute._lam_0", boxed)]
pub fn rota_lam_0(es: &Obj) -> Obj {
    es.clone()
}

/// `registerOrderedTagAttribute._lam_1 s` (`statsFn`): `"tag attribute" ++ Format.line ++
/// "number of local entries: " ++ format s.size`.
#[lean_obj::lean_export("Lake.registerOrderedTagAttribute._lam_1", boxed)]
pub fn rota_lam_1(s: &Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let n = LArray::<Obj>::cast_ref(s).len();
    let head = Format::append(
        Format::append(
            Format::text(lean_obj::LString::new("tag attribute")),
            Format::line(),
        ),
        Format::text(lean_obj::LString::new("number of local entries: ")),
    );
    Format::append(head, Format::text(lean_obj::LString::new(&n.to_string()))).into_obj()
}

/// `registerOrderedTagAttribute._lam_2 _stx` (`forwardedAttrs`): `#[]`.
#[lean_obj::lean_export("Lake.registerOrderedTagAttribute._lam_2", boxed)]
pub fn rota_lam_2(_stx: &Obj) -> Obj {
    LArray::<Obj>::new().into_obj()
}

/// `registerOrderedTagAttribute._lam_3 env es` (`exportEntriesFn`): `es` for every level.
#[lean_obj::lean_export("Lake.registerOrderedTagAttribute._lam_3", boxed)]
pub fn rota_lam_3(_env: &Obj, es: Obj) -> Obj {
    Obj::new_ctor(0, [es.clone(), es.clone(), es], 0).finish()
}

/// `registerOrderedTagAttribute._lam_4 s n` (`addEntryFn`): `s.push n`.
#[lean_obj::lean_export("Lake.registerOrderedTagAttribute._lam_4")]
pub fn rota_lam_4(s: Obj, n: Obj) -> Obj {
    let mut v: Vec<Obj> = LArray::<Obj>::from_obj(s).iter().cloned().collect();
    v.push(n);
    LArray::from_vec(v).into_obj()
}

/// `registerOrderedTagAttribute._lam_5 name decl` (`erase`): ``throwError "Attribute `[{name}]`
/// cannot be erased"``.
#[lean_obj::lean_export(
    "Lake.registerOrderedTagAttribute._lam_5",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn rota_lam_5(
    m: &mut lean_types::monad::CoreM<'_>,
    name: Obj,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    slean_lean::env::attributes::throw_cannot_be_erased(
        m,
        &lean_types::init::prelude::Name::from_obj(name),
    )
}

/// `registerOrderedTagAttribute._lam_6 empty _ _` (`addImportedFn`): `pure {}`.
#[lean_obj::lean_export("Lake.registerOrderedTagAttribute._lam_6", world, boxed)]
pub fn rota_lam_6(empty: Obj, _a: &Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// `registerOrderedTagAttribute._lam_7 empty` (`mkInitial`): `pure {}`.
#[lean_obj::lean_export("Lake.registerOrderedTagAttribute._lam_7", world, boxed)]
pub fn rota_lam_7(empty: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// `registerOrderedTagAttribute._lam_8 ext decl s`: `ext.addEntry`'s update, the entry added to
/// the state with `addEntryFn`.
#[lean_obj::lean_export("Lake.registerOrderedTagAttribute._lam_8")]
pub fn rota_lam_8(ext: Obj, decl: Obj, s: Obj) -> Obj {
    let add_entry = field(&ext, 3);
    let st = lean_obj::closure::Closure::cast_ref(&add_entry).apply(vec![field(&s, 1), decl]);
    Obj::new_ctor(0, [field(&s, 0), st], 0).finish()
}

/// `registerOrderedTagAttribute._lam_9 ext validate name decl stx kind` (`add`): no arguments,
/// global only, a declaration of this module, `validate decl`, then the entry added.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lake.registerOrderedTagAttribute._lam_9",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn rota_lam_9(
    m: &mut lean_types::monad::CoreM<'_>,
    ext: Obj,
    validate: Obj,
    name: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::init::prelude::Name;
    use lean_types::lean::environment::{EnvExtension, EnvExtensionApi as _};
    use lean_types::prelude::*;
    use slean_lean::core::rt::CoreOps as _;
    let (name, decl_n) = (Name::from_obj(name), Name::from_obj(decl.clone()));
    slean_lean::env::attributes::ensure_no_args(
        m,
        lean_types::init::prelude::Syntax::from_obj(stx),
    )?;
    if kind != 0 {
        return slean_lean::env::attributes::throw_attr_must_be_global(m, &name, kind);
    }
    let env = m.env();
    if slean_lean::env::environment::get_module_idx_for_q(&env, &decl_n)
        .get()
        .is_some()
    {
        return slean_lean::env::attributes::throw_attr_decl_in_imported_module(m, &name, &decl_n);
    }
    lean_obj::closure::Closure::cast_ref(&validate)
        .call(m, vec![decl.clone()])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    let ee = EnvExtension::<Obj>::from_obj(field(&ext, 0));
    let f = rota_lam_8_pap(ext, decl).into_obj();
    m.modify_env(|env| {
        let env = if ee.log_writes() {
            slean_lean::env::environment::panic_unlogged_write(ee.clone(), &env)
        } else {
            env
        };
        slean_lean::env::environment::modify_state_core(
            ee.clone(),
            env,
            f,
            &ee.async_mode().clone(),
            Name::anonymous(),
            true,
        )
    });
    Ok(Obj::boxed(0))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_instinhabitedenvextension_default_redarg() -> lean_obj::Obj = "l_Lean_instInhabitedEnvExtension_default___redArg";
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lake_instinhabitedorderedtagattribute_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instInhabitedOrderedTagAttribute_default___lam__0___boxed" / 3;
        pap fn p_l_lake_instinhabitedorderedtagattribute_default_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instInhabitedOrderedTagAttribute_default___lam__1___boxed" / 2;
        pap fn p_l_lake_instinhabitedorderedtagattribute_default_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instInhabitedOrderedTagAttribute_default___lam__2___boxed" / 2;
        pap fn p_l_lake_instinhabitedorderedtagattribute_default_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instInhabitedOrderedTagAttribute_default___lam__3___boxed" / 1;
    }
    lean_obj::global! {
        pub static G_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT: lean_obj::Obj = "l_Lean_instInhabitedAttributeImpl_default";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedOrderedTagAttribute", module = "Lake.Util.OrderedTagAttribute")] pub c_l_lake_instinhabitedorderedtagattribute "Lake.instInhabitedOrderedTagAttribute" = { c_l_lake_instinhabitedorderedtagattribute_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedOrderedTagAttribute.default", module = "Lake.Util.OrderedTagAttribute")] pub c_l_lake_instinhabitedorderedtagattribute_default "Lake.instInhabitedOrderedTagAttribute.default" = {
        let v240_x_1 = obj(p_l_lake_instinhabitedorderedtagattribute_default_lam_3_boxed_0());
        let v240_x_2 = obj(p_l_lake_instinhabitedorderedtagattribute_default_lam_2_boxed_0());
        let v240_x_3 = obj(p_l_lake_instinhabitedorderedtagattribute_default_lam_1_boxed_0());
        let v240_x_4 = obj(p_l_lake_instinhabitedorderedtagattribute_default_lam_0_boxed_0());
        let v240_x_5 = boxed(0);
        let v240_x_6 = f_l_lean_instinhabitedenvextension_default_redarg();
        let v241_x_1 = ctor(0, [v240_x_6.clone(), v240_x_5.clone(), v240_x_4.clone(), v240_x_3.clone(), v240_x_2.clone(), v240_x_1.clone()], 0).finish();
        let v241_x_2 = G_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT.get().clone();
        ctor(0, [v241_x_2.clone(), v241_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.registerOrderedTagAttribute._auto_1", module = "Lake.Util.OrderedTagAttribute")] pub c_l_lake_registerorderedtagattribute_auto_1 "Lake.registerOrderedTagAttribute._auto_1" = {
        let v365_x_1 = s("decl_name%");
        let v366_x_1 = f_l_lean_mkatom(v365_x_1.clone());
        let v366_x_2 = c_l_lake_registerorderedtagattribute_auto_1_closed_5();
        let v367_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v366_x_2.clone()).push(v366_x_1.clone()));
        let v363_x_1 = s("declName");
        let v363_x_2 = s("Term");
        let v363_x_3 = c_l_lake_registerorderedtagattribute_auto_1_closed_1();
        let v363_x_4 = c_l_lake_registerorderedtagattribute_auto_1_closed_0();
        let v367_x_2 = f_l_lean_name_mkstr4(v363_x_4.clone(), v363_x_3.clone(), v363_x_2.clone(), v363_x_1.clone());
        let v367_x_3 = boxed(2);
        let v368_x_1 = ctor(1, [v367_x_3.clone(), v367_x_2.clone(), v367_x_1.clone()], 0).finish();
        let v359_x_1 = c_l_lake_registerorderedtagattribute_auto_1_closed_10();
        let v360_x_1 = f_l_lean_mkatom(v359_x_1.clone());
        let v360_x_2 = c_l_lake_registerorderedtagattribute_auto_1_closed_5();
        let v368_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v360_x_2.clone()).push(v360_x_1.clone()));
        let v369_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v368_x_2.clone()).push(v368_x_1.clone()));
        let v358_x_1 = c_l_lake_registerorderedtagattribute_auto_1_closed_10();
        let v358_x_2 = c_l_lake_registerorderedtagattribute_auto_1_closed_2();
        let v358_x_3 = c_l_lake_registerorderedtagattribute_auto_1_closed_1();
        let v358_x_4 = c_l_lake_registerorderedtagattribute_auto_1_closed_0();
        let v369_x_2 = f_l_lean_name_mkstr4(v358_x_4.clone(), v358_x_3.clone(), v358_x_2.clone(), v358_x_1.clone());
        let v369_x_3 = boxed(2);
        let v370_x_1 = ctor(1, [v369_x_3.clone(), v369_x_2.clone(), v369_x_1.clone()], 0).finish();
        let v370_x_2 = c_l_lake_registerorderedtagattribute_auto_1_closed_5();
        let v371_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v370_x_2.clone()).push(v370_x_1.clone()));
        let v381_x_1 = s("null");
        let v371_x_2 = f_l_lean_name_mkstr1(v381_x_1.clone());
        let v371_x_3 = boxed(2);
        let v372_x_1 = ctor(1, [v371_x_3.clone(), v371_x_2.clone(), v371_x_1.clone()], 0).finish();
        let v372_x_2 = c_l_lake_registerorderedtagattribute_auto_1_closed_5();
        let v373_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v372_x_2.clone()).push(v372_x_1.clone()));
        let v379_x_1 = s("tacticSeq1Indented");
        let v379_x_2 = c_l_lake_registerorderedtagattribute_auto_1_closed_2();
        let v379_x_3 = c_l_lake_registerorderedtagattribute_auto_1_closed_1();
        let v379_x_4 = c_l_lake_registerorderedtagattribute_auto_1_closed_0();
        let v373_x_2 = f_l_lean_name_mkstr4(v379_x_4.clone(), v379_x_3.clone(), v379_x_2.clone(), v379_x_1.clone());
        let v373_x_3 = boxed(2);
        let v374_x_1 = ctor(1, [v373_x_3.clone(), v373_x_2.clone(), v373_x_1.clone()], 0).finish();
        let v374_x_2 = c_l_lake_registerorderedtagattribute_auto_1_closed_5();
        let v375_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v374_x_2.clone()).push(v374_x_1.clone()));
        let v377_x_1 = s("tacticSeq");
        let v377_x_2 = c_l_lake_registerorderedtagattribute_auto_1_closed_2();
        let v377_x_3 = c_l_lake_registerorderedtagattribute_auto_1_closed_1();
        let v377_x_4 = c_l_lake_registerorderedtagattribute_auto_1_closed_0();
        let v375_x_2 = f_l_lean_name_mkstr4(v377_x_4.clone(), v377_x_3.clone(), v377_x_2.clone(), v377_x_1.clone());
        let v375_x_3 = boxed(2);
        ctor(1, [v375_x_3.clone(), v375_x_2.clone(), v375_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_registerorderedtagattribute_auto_1_closed_0 "Lake.registerOrderedTagAttribute._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_registerorderedtagattribute_auto_1_closed_1 "Lake.registerOrderedTagAttribute._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_registerorderedtagattribute_auto_1_closed_10 "Lake.registerOrderedTagAttribute._auto_1._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_registerorderedtagattribute_auto_1_closed_2 "Lake.registerOrderedTagAttribute._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_registerorderedtagattribute_auto_1_closed_5 "Lake.registerOrderedTagAttribute._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "ordered_tag_attribute/derived.rs"]
pub mod derived;
