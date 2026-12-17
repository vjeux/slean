//! Lean/LabelAttribute.lean: "label" attributes, which only record the declarations they tag in a
//! scoped extension (`registerLabelAttr`, `register_label_attr`), and the lookup `labelled`. The
//! closures the extension and the attribute hold are paps of this module's exported lambdas.

use crate::env::attributes::register_builtin_attribute;
use crate::env::core_m_ops::core_modify_env;
use crate::env::scoped_env_extension as sx;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, LeanLazy, Obj, Value};
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::{
    AttributeApplicationTime, AttributeImpl, AttributeImplApi, AttributeImplCore,
    AttributeImplCoreApi, AttributeKind,
};
use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi};
use lean_types::lean::exception::{Exception, MonadError};
use lean_types::lean::scoped_env_extension::SimpleScopedEnvExtensionDescrApi;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type LabelExtensionMap = lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj>;
type ScopedExt = lean_types::lean::scoped_env_extension::ScopedEnvExtension<Obj, Obj, Obj>;

/// `ext.ext.toEnvExtension.asyncMode`: the mode `getState` reads with by default.
fn async_mode(ext: &ScopedExt) -> lean_types::lean::environment::AsyncMode {
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi;
    ext.ext().to_env_extension().async_mode().clone()
}

lean_obj::import! {
    pap fn mk_label_ext_lam_0_pap() -> Closure = "l_Lean_mkLabelExt___lam__0___boxed" / 2;
    pap fn mk_label_ext_lam_1_pap() -> Closure = "l_Lean_mkLabelExt___lam__1" / 2;
    pap fn mk_label_ext_lam_2_pap() -> Closure = "l_Lean_mkLabelExt___lam__2___boxed" / 1;
    pap fn mk_label_attr_lam_0_pap(ext: Obj) -> Closure = "l_Lean_mkLabelAttr___lam__0___boxed" / 7;
    pap fn mk_label_attr_lam_1_pap(s: Obj, decl: Obj) -> Closure = "l_Lean_mkLabelAttr___lam__1___boxed" / 3;
    pap fn mk_label_attr_lam_2_pap(ext: Obj, inst: Obj) -> Closure = "l_Lean_mkLabelAttr___lam__2___boxed" / 6;
}

/// `Inhabited (Array Name)` (its default, `#[]`): what `getState` takes.
fn inhabited_array() -> Inhabited<Obj> {
    Inhabited::<Obj>::from_obj(LArray::<Obj>::new().into_obj())
}

/// `mkLabelExt`'s `exportEntry?` (`_lam_0`): `fun _ a => .uniform (some a)`.
#[lean_obj::lean_export("Lean.mkLabelExt._lam_0", boxed)]
pub fn mk_label_ext_lam_0(_env: &Obj, a: Obj) -> Obj {
    let some = lean_types::Option::<Obj>::some(a);
    OLeanEntries::<lean_types::Option<Obj>>::mk(some.clone(), some.clone(), some).into_obj()
}

/// `mkLabelExt`'s `addEntry` (`_lam_1`): `fun d e => if d.contains e then d else d.push e`.
#[lean_obj::lean_export("Lean.mkLabelExt._lam_1")]
pub fn mk_label_ext_lam_1(d: Obj, e: Obj) -> Obj {
    let d = LArray::<Name>::from_obj(d);
    let e = Name::from_obj(e);
    if d.iter().any(|n| n == &e) {
        d.into_obj()
    } else {
        d.push(e).into_obj()
    }
}

/// `mkLabelExt`'s `finalizeImport` (`_lam_2`): `id`.
#[lean_obj::lean_export("Lean.mkLabelExt._lam_2", boxed)]
pub fn mk_label_ext_lam_2(s: &Obj) -> Obj {
    s.clone()
}

/// `mkLabelExt name`: a simple scoped extension tracking an array of names.
#[lean_obj::lean_export("Lean.mkLabelExt", io, boxed)]
pub fn mk_label_ext(name: Name) -> Result<Obj, IoError> {
    let descr = lean_types::compat::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
        name,
        mk_label_ext_lam_1_pap().into_obj(),
        LArray::<Obj>::new().into_obj(),
        mk_label_ext_lam_2_pap().into_obj(),
        mk_label_ext_lam_0_pap().into_obj(),
        false,
        false,
        lean_types::Option::none(),
    );
    sx::register_simple_scoped_env_extension(descr)
}

/// `mkLabelAttr`'s `add` (`_lam_0`): `fun declName _ kind => ext.add declName kind`.
#[lean_obj::lean_export("Lean.mkLabelAttr._lam_0", via = "Lean.Core.CoreM", boxed)]
pub fn mk_label_attr_lam_0(
    m: &mut CoreM<'_>,
    ext: Obj,
    decl_name: Obj,
    _stx: &Obj,
    kind: u8,
) -> Result<Obj, Exception> {
    let kind = AttributeKind::from_repr(kind);
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let ns = m.ctx().to_cold().curr_namespace().clone();
    core_modify_env(m, |env| {
        sx::add_core(env, ScopedExt::from_obj(ext), decl_name, kind, ns)
    });
    Ok(Obj::boxed(0))
}

/// `mkLabelAttr`'s state update in `erase` (`_lam_1`): `fun _ => s.erase declName`.
#[lean_obj::lean_export("Lean.mkLabelAttr._lam_1", boxed)]
pub fn mk_label_attr_lam_1(s: Obj, decl_name: &Obj, _old: &Obj) -> Obj {
    let s = LArray::<Name>::from_obj(s);
    let decl_name = Name::cast_ref(decl_name);
    let found = s.iter().position(|n| n == decl_name);
    match found {
        Some(i) => LArray::from_vec(
            s.iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, n)| n.clone())
                .collect(),
        ),
        None => s,
    }
    .into_obj()
}

/// `mkLabelAttr`'s `erase` (`_lam_2`): `let s := ext.getState (← getEnv); modifyEnv fun env =>
/// ext.modifyState env fun _ => s.erase declName`.
#[lean_obj::lean_export("Lean.mkLabelAttr._lam_2", via = "Lean.Core.CoreM", boxed)]
pub fn mk_label_attr_lam_2(
    m: &mut CoreM<'_>,
    ext: Obj,
    inst: &Obj,
    decl_name: Obj,
) -> Result<Obj, Exception> {
    use lean_types::lean::core_m::StateApi;
    let ext = ScopedExt::from_obj(ext);
    let env = m.with_state(|s| s.env().clone());
    let mode = async_mode(&ext);
    let s = sx::get_state(Inhabited::<Obj>::cast_ref(inst), &ext, env, &mode, false);
    let f = mk_label_attr_lam_1_pap(s, decl_name).into_obj();
    core_modify_env(m, |env| sx::modify_state(ext, env, f));
    Ok(Obj::boxed(0))
}

/// `mkLabelAttr attrName attrDescr ext ref`: the builtin attribute adding to `ext` (after
/// compilation) and erasing from its state.
#[lean_obj::lean_export("Lean.mkLabelAttr", io, boxed)]
pub fn mk_label_attr(
    attr_name: Name,
    attr_descr: LString,
    ext: Obj,
    r#ref: Name,
) -> Result<(), IoError> {
    let core = AttributeImplCore::mk(
        r#ref,
        attr_name,
        attr_descr,
        AttributeApplicationTime::AfterCompilation,
    );
    let attr = AttributeImpl::mk(
        core,
        mk_label_attr_lam_0_pap(ext.clone()).into_obj(),
        mk_label_attr_lam_2_pap(ext, inhabited_array().into_obj()).into_obj(),
    );
    register_builtin_attribute(attr).map(|_| ())
}

/// `registerLabelAttr attrName attrDescr ref`: the extension and the attribute, recorded in
/// `labelExtensionMapRef` under the attribute's name.
#[lean_obj::lean_export("Lean.registerLabelAttr", io, boxed)]
pub fn register_label_attr(
    attr_name: Name,
    attr_descr: LString,
    r#ref: Name,
) -> Result<Obj, IoError> {
    use lean_containers::HashMapExt;
    let ext = mk_label_ext(r#ref.clone())?;
    mk_label_attr(attr_name.clone(), attr_descr, ext.clone(), r#ref)?;
    LeanRef::<Obj>::new(
        crate::lean_globals::lean::label_attribute::LABEL_EXTENSION_MAP_REF
            .get()
            .clone(),
    )
    .expect("labelExtensionMapRef: an IO.Ref")
    .modify(|m| {
        LabelExtensionMap::from_obj(m)
            .insert(attr_name, ext.clone())
            .into_obj()
    });
    Ok(ext)
}

/// `CoreM`'s `MonadError` (a class abbreviation over three instances), built once.
pub(crate) static CORE_MONAD_ERROR: LeanLazy<MonadError<Obj>> = LeanLazy::new(|| {
    use lean_types::lean::exception::MonadErrorApi as _;
    MonadError::mk(
        crate::lean_globals::lean::core_m::INST_MONAD_EXCEPT_OF_EXCEPTION_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_REF_CORE_M
            .get()
            .clone(),
        lean_calls::lean::exception::inst_add_error_message_context_of_add_message_context_of_monad::<
            Obj,
        >(
            crate::lean_globals::lean::core_m::INST_ADD_MESSAGE_CONTEXT_CORE_M
                .get()
                .clone(),
            crate::lean_globals::lean::core_m::INST_MONAD_CORE_M
                .get()
                .clone(),
        ),
    )
});

/// `labelled attrName`: the declarations labelled with `attrName`, else "No extension named".
#[lean_obj::lean_export("Lean.labelled", boxed)]
pub fn labelled(m: &mut CoreM<'_>, attr_name: Name) -> Result<LArray<Name>, Exception> {
    use lean_containers::HashMapExt;
    use lean_types::lean::core_m::StateApi;
    let map = LeanRef::<Obj>::new(
        crate::lean_globals::lean::label_attribute::LABEL_EXTENSION_MAP_REF
            .get()
            .clone(),
    )
    .expect("labelExtensionMapRef: an IO.Ref")
    .get();
    // spec 011 FR32: the labels of `env`'s imports only
    let env = m.with_state(|s| s.env().clone());
    let ext = LabelExtensionMap::from_obj(map)
        .get(&attr_name)
        .cloned()
        .filter(|_| crate::env::attributes::attribute_of_env(&env, &attr_name));
    let Some(ext) = ext else {
        let msg = lean_types::lean::message::MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "No extension named ",
            )),
            crate::data::vocab::message::message_of_name(attr_name),
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    };
    let ext = ScopedExt::from_obj(ext);
    let mode = async_mode(&ext);
    Ok(LArray::from_obj(sx::get_state(
        &inhabited_array(),
        &ext,
        env,
        &mode,
        false,
    )))
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_l_lean_name_mkstr6(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr6";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.mkLabelAttr._auto_1", module = "Lean.LabelAttribute")] pub c_l_lean_mklabelattr_auto_1 "Lean.mkLabelAttr._auto_1" = { c_l_lean_mklabelext_auto_1_closed_28() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.mkLabelExt._auto_1", module = "Lean.LabelAttribute")] pub c_l_lean_mklabelext_auto_1 "Lean.mkLabelExt._auto_1" = { c_l_lean_mklabelext_auto_1_closed_28() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_mklabelext_auto_1_closed_0 "Lean.mkLabelExt._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_mklabelext_auto_1_closed_1 "Lean.mkLabelExt._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_mklabelext_auto_1_closed_10 "Lean.mkLabelExt._auto_1._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_mklabelext_auto_1_closed_2 "Lean.mkLabelExt._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_mklabelext_auto_1_closed_28 "Lean.mkLabelExt._auto_1._closed_28" = {
        let v1197_x_1 = s("decl_name%");
        let v1198_x_1 = f_l_lean_mkatom(v1197_x_1.clone());
        let v1198_x_2 = c_l_lean_mklabelext_auto_1_closed_5();
        let v1199_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1198_x_2.clone()).push(v1198_x_1.clone()));
        let v1195_x_1 = s("declName");
        let v1195_x_2 = s("Term");
        let v1195_x_3 = c_l_lean_mklabelext_auto_1_closed_1();
        let v1195_x_4 = c_l_lean_mklabelext_auto_1_closed_0();
        let v1199_x_2 = f_l_lean_name_mkstr4(v1195_x_4.clone(), v1195_x_3.clone(), v1195_x_2.clone(), v1195_x_1.clone());
        let v1199_x_3 = boxed(2);
        let v1200_x_1 = ctor(1, [v1199_x_3.clone(), v1199_x_2.clone(), v1199_x_1.clone()], 0).finish();
        let v1191_x_1 = c_l_lean_mklabelext_auto_1_closed_10();
        let v1192_x_1 = f_l_lean_mkatom(v1191_x_1.clone());
        let v1192_x_2 = c_l_lean_mklabelext_auto_1_closed_5();
        let v1200_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1192_x_2.clone()).push(v1192_x_1.clone()));
        let v1201_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1200_x_2.clone()).push(v1200_x_1.clone()));
        let v1190_x_1 = c_l_lean_mklabelext_auto_1_closed_10();
        let v1190_x_2 = c_l_lean_mklabelext_auto_1_closed_2();
        let v1190_x_3 = c_l_lean_mklabelext_auto_1_closed_1();
        let v1190_x_4 = c_l_lean_mklabelext_auto_1_closed_0();
        let v1201_x_2 = f_l_lean_name_mkstr4(v1190_x_4.clone(), v1190_x_3.clone(), v1190_x_2.clone(), v1190_x_1.clone());
        let v1201_x_3 = boxed(2);
        let v1202_x_1 = ctor(1, [v1201_x_3.clone(), v1201_x_2.clone(), v1201_x_1.clone()], 0).finish();
        let v1202_x_2 = c_l_lean_mklabelext_auto_1_closed_5();
        let v1203_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1202_x_2.clone()).push(v1202_x_1.clone()));
        let v1212_x_1 = s("null");
        let v1203_x_2 = f_l_lean_name_mkstr1(v1212_x_1.clone());
        let v1203_x_3 = boxed(2);
        let v1204_x_1 = ctor(1, [v1203_x_3.clone(), v1203_x_2.clone(), v1203_x_1.clone()], 0).finish();
        let v1204_x_2 = c_l_lean_mklabelext_auto_1_closed_5();
        let v1205_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1204_x_2.clone()).push(v1204_x_1.clone()));
        let v1210_x_1 = s("tacticSeq1Indented");
        let v1210_x_2 = c_l_lean_mklabelext_auto_1_closed_2();
        let v1210_x_3 = c_l_lean_mklabelext_auto_1_closed_1();
        let v1210_x_4 = c_l_lean_mklabelext_auto_1_closed_0();
        let v1205_x_2 = f_l_lean_name_mkstr4(v1210_x_4.clone(), v1210_x_3.clone(), v1210_x_2.clone(), v1210_x_1.clone());
        let v1205_x_3 = boxed(2);
        let v1206_x_1 = ctor(1, [v1205_x_3.clone(), v1205_x_2.clone(), v1205_x_1.clone()], 0).finish();
        let v1206_x_2 = c_l_lean_mklabelext_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1206_x_2.clone()).push(v1206_x_1.clone()));
        let v1208_x_1 = s("tacticSeq");
        let v1208_x_2 = c_l_lean_mklabelext_auto_1_closed_2();
        let v1208_x_3 = c_l_lean_mklabelext_auto_1_closed_1();
        let v1208_x_4 = c_l_lean_mklabelext_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v1208_x_4.clone(), v1208_x_3.clone(), v1208_x_2.clone(), v1208_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_mklabelext_auto_1_closed_5 "Lean.mkLabelExt._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Command.registerLabelAttr", module = "Lean.LabelAttribute")] pub c_l_lean_parser_command_registerlabelattr "Lean.Parser.Command.registerLabelAttr" = {
        let v1345_x_1 = s("ident");
        let v1346_x_1 = f_l_lean_name_mkstr1(v1345_x_1.clone());
        let v1347_x_1 = ctor(0, [v1346_x_1.clone()], 0).finish();
        let v1342_x_1 = s("register_label_attr ");
        let v1343_x_1 = ctor(5, [v1342_x_1.clone()], 0).finish();
        let v1355_x_1 = s("docComment");
        let v1339_x_1 = f_l_lean_name_mkstr1(v1355_x_1.clone());
        let v1340_x_1 = ctor(0, [v1339_x_1.clone()], 0).finish();
        let v1353_x_1 = s("optional");
        let v1340_x_2 = f_l_lean_name_mkstr1(v1353_x_1.clone());
        let v1343_x_2 = ctor(1, [v1340_x_2.clone(), v1340_x_1.clone()], 0).finish();
        let v1343_x_3 = c_l_lean_parser_command_registerlabelattr_closed_5();
        let v1347_x_2 = ctor(2, [v1343_x_3.clone(), v1343_x_2.clone(), v1343_x_1.clone()], 0).finish();
        let v1347_x_3 = c_l_lean_parser_command_registerlabelattr_closed_5();
        let v1348_x_1 = ctor(2, [v1347_x_3.clone(), v1347_x_2.clone(), v1347_x_1.clone()], 0).finish();
        let v1348_x_2 = nat(1022);
        let v1350_x_1 = s("registerLabelAttr");
        let v1350_x_2 = s("Command");
        let v1350_x_3 = c_l_lean_mklabelext_auto_1_closed_1();
        let v1350_x_4 = s("_root_");
        let v1350_x_5 = c_l_lean_mklabelext_auto_1_closed_0();
        let v1348_x_3 = f_l_lean_name_mkstr6(v1350_x_5.clone(), v1350_x_4.clone(), v1350_x_5.clone(), v1350_x_3.clone(), v1350_x_2.clone(), v1350_x_1.clone());
        ctor(3, [v1348_x_3.clone(), v1348_x_2.clone(), v1348_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_registerlabelattr_closed_5 "Lean.Parser.Command.registerLabelAttr._closed_5" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.registerLabelAttr._auto_1", module = "Lean.LabelAttribute")] pub c_l_lean_registerlabelattr_auto_1 "Lean.registerLabelAttr._auto_1" = { c_l_lean_mklabelext_auto_1_closed_28() } }
}
