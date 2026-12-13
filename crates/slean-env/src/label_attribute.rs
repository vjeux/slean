//! Lean/LabelAttribute.lean: "label" attributes, which only record the declarations they tag in a
//! scoped extension (`registerLabelAttr`, `register_label_attr`), and the lookup `labelled`. The
//! closures the extension and the attribute hold are paps of this module's exported lambdas.

use crate::attributes::register_builtin_attribute;
use crate::core_m_ops::core_modify_env;
use crate::scoped_env_extension as sx;
use lean_calls::lean::core_m as cm;
use lean_calls::lean::label_attribute::LABEL_EXTENSION_MAP_REF;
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
use lean_types::lean::scoped_env_extension::{
    SimpleScopedEnvExtensionDescr, SimpleScopedEnvExtensionDescrApi,
};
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
pub fn mk_label_ext_lam_0(_env: &Obj, a: Obj) -> Obj {
    let some = lean_types::Option::<Obj>::some(a);
    OLeanEntries::<lean_types::Option<Obj>>::mk(some.clone(), some.clone(), some).into_obj()
}

/// `mkLabelExt`'s `addEntry` (`_lam_1`): `fun d e => if d.contains e then d else d.push e`.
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
pub fn mk_label_ext_lam_2(s: &Obj) -> Obj {
    s.clone()
}

/// `mkLabelExt name`: a simple scoped extension tracking an array of names.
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
pub fn register_label_attr(
    attr_name: Name,
    attr_descr: LString,
    r#ref: Name,
) -> Result<Obj, IoError> {
    use lean_containers::HashMapExt;
    let ext = mk_label_ext(r#ref.clone())?;
    mk_label_attr(attr_name.clone(), attr_descr, ext.clone(), r#ref)?;
    LeanRef::<Obj>::new(LABEL_EXTENSION_MAP_REF.get().clone())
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
        cm::INST_MONAD_EXCEPT_OF_EXCEPTION_CORE_M.get().clone(),
        cm::INST_MONAD_REF_CORE_M.get().clone(),
        lean_calls::lean::exception::inst_add_error_message_context_of_add_message_context_of_monad::<
            Obj,
        >(
            cm::INST_ADD_MESSAGE_CONTEXT_CORE_M.get().clone(),
            cm::INST_MONAD_CORE_M.get().clone(),
        ),
    )
});

/// `labelled attrName`: the declarations labelled with `attrName`, else "No extension named".
pub fn labelled(m: &mut CoreM<'_>, attr_name: Name) -> Result<LArray<Name>, Exception> {
    use lean_containers::HashMapExt;
    use lean_types::lean::core_m::StateApi;
    let map = LeanRef::<Obj>::new(LABEL_EXTENSION_MAP_REF.get().clone())
        .expect("labelExtensionMapRef: an IO.Ref")
        .get();
    let Some(ext) = LabelExtensionMap::from_obj(map).get(&attr_name).cloned() else {
        let msg = lean_types::lean::message::MessageData::compose(
            slean_data::vocab::message_format::string_to_message_data_port(LString::new(
                "No extension named ",
            )),
            slean_data::vocab::message::message_of_name(attr_name),
        );
        let act = lean_calls::lean::exception::throw_error::<Obj>(
            cm::INST_MONAD_CORE_M.get().clone(),
            CORE_MONAD_ERROR.get().clone(),
            msg,
        );
        return Err(Closure::cast_ref(&act)
            .call(m, Vec::new())
            .map(|_| ())
            .map_err(Exception::from_obj)
            .expect_err("throwError throws"));
    };
    let ext = ScopedExt::from_obj(ext);
    let env = m.with_state(|s| s.env().clone());
    let mode = async_mode(&ext);
    Ok(LArray::from_obj(sx::get_state(
        &inhabited_array(),
        &ext,
        env,
        &mode,
        false,
    )))
}
