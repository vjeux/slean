//! Port of Lean v4.36.0's `src/Lean/Elab/DocString/Builtin/Postponed.lean` (Copyright Lean FRO,
//! LLC; Apache 2.0) on the safe API: running the deferred docstring checks of a package's modules.
//!
//! The handler extension, the `deferred_doc_check` attributes and `getHandler` (an `evalConst`)
//! stay compiled.

use lean_calls::lean::elab::doc_string::builtin::postponed as c;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
use lean_types::lean::doc_string::deferred_check::{DeferredCheck, DeferredCheckApi};
use lean_types::lean::environment::{
    EnvExtensionApi as _, EnvironmentHeaderApi as _, LeanEnvironment,
    PersistentEnvExtensionApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use slean_core::m;
use slean_core::rt::message as msg;

type R<T> = Result<T, Exception>;

/// `DeferredCheck.addBuiltinHandler key impl`: the handler registered for checks whose data has
/// the type named `key`.
pub fn add_builtin_handler(
    key: Name,
    r#impl: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    let r = lean_obj::monad::LeanRef::<Obj>::new(c::BUILTIN_HANDLERS.get().clone())
        .expect("builtinHandlers is an IO.Ref");
    r.modify(|m| {
        lean_containers::tree_map::raw::insert(
            &|a: &Obj, b: &Obj| {
                lean_containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
            },
            m,
            key.into_obj(),
            r#impl,
        )
    });
    Ok(())
}

/// `withScope c act`: `act` in the reference site's options, namespace and open declarations.
pub fn with_scope(core: &mut CoreM<'_>, c: &DeferredCheck, act: Obj) -> R<Obj> {
    let ctx = lean_calls::lean::core_m::set_options(core.ctx().clone(), c.options().clone());
    let cold = ctx
        .to_cold()
        .clone()
        .with_curr_namespace(c.curr_namespace().clone())
        .with_open_decls(c.open_decls().clone());
    let ctx = ctx.with_to_cold(cold);
    let mut core2 = core.reborrow_with_ctx(&ctx);
    Closure::from_obj(act)
        .call(&mut core2, Vec::new())
        .map_err(Exception::from_obj)
}

/// `withScope`'s entry.
pub fn with_scope_entry(core: &mut CoreM<'_>, c: DeferredCheck, act: Obj) -> R<Obj> {
    with_scope(core, &c, act)
}

/// `deferredCheckExt`.
fn deferred_check_ext() -> &'static lean_types::lean::environment::PersistentEnvExtension<
    DeferredCheck,
    DeferredCheck,
    LArray<DeferredCheck>,
> {
    lean_calls::lean::doc_string::deferred_check::DEFERRED_CHECK_EXT.get()
}

/// `inPackage mod`.
fn in_package_of(in_package: &Obj, m: &Name) -> bool {
    let r = Closure::from_obj(in_package.clone()).apply1(m.clone().into_obj());
    lean_types::Boxed::<bool>::from_obj(r).get()
}

/// `collect env inPackage`: the deferred checks of the imported modules and of the main module
/// that satisfy `inPackage`, each with its module.
pub fn collect(env: LeanEnvironment, in_package: Obj) -> LArray<Prod<Name, DeferredCheck>> {
    use lean_types::init::prelude::Inhabited;
    let ext = deferred_check_ext();
    let mut out = Vec::new();
    let header = lean_calls::lean::environment::header(&env);
    let module_names = header.module_names().clone();
    for (i, m) in module_names.iter().enumerate() {
        if in_package_of(&in_package, m) {
            let inh = Inhabited::<LArray<DeferredCheck>>::from_obj(
                LArray::<DeferredCheck>::new().into_obj(),
            );
            let entries = lean_calls::lean::environment::get_module_entries(
                inh,
                ext,
                &env,
                &Nat::small(i),
                0,
            );
            out.extend(entries.iter().map(|c| Prod::new(m.clone(), c.clone())));
        }
    }
    let m = lean_calls::lean::environment::main_module(&env);
    if in_package_of(&in_package, &m) {
        let inh =
            Inhabited::<LArray<DeferredCheck>>::from_obj(LArray::<DeferredCheck>::new().into_obj());
        let async_mode = ext.to_env_extension().async_mode().clone();
        let state = lean_calls::lean::environment::get_state(
            inh,
            ext,
            env,
            &async_mode,
            Name::anonymous(),
            false,
        );
        out.extend(state.iter().map(|c| Prod::new(m.clone(), c.clone())));
    }
    LArray::from_vec(out)
}

/// `run inPackage shouldCheck`: the deferred checks of the modules satisfying `inPackage` that
/// `shouldCheck` selects, run by their handlers in their reference sites' scopes; the failures,
/// each with its module and error.
pub fn run(
    core: &mut CoreM<'_>,
    in_package: Obj,
    should_check: Obj,
) -> R<LArray<Prod<Name, Prod<DeferredCheck, MessageData>>>> {
    use lean_types::init::prelude::Inhabited;
    use slean_core::rt::CoreOps;
    let cmp =
        |a: &Obj, b: &Obj| lean_containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b));
    let env = core.env();
    // `handlerExt.getState env` (a `SimplePersistentEnvExtension`'s state, a `NameMap Name`).
    let handlers: Obj = {
        use lean_types::lean::environment::PersistentEnvExtension;
        let ext = c::HANDLER_EXT.get();
        let async_mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
            .to_env_extension()
            .async_mode()
            .clone();
        let inh = Inhabited::<Obj>::from_obj(lean_containers::tree_map::raw::empty());
        lean_calls::lean::env_extension::get_state(
            inh,
            ext,
            env.clone(),
            &async_mode,
            Name::anonymous(),
        )
    };
    let builtins = lean_obj::monad::LeanRef::<Obj>::new(c::BUILTIN_HANDLERS.get().clone())
        .expect("builtinHandlers is an IO.Ref")
        .get();
    let header = lean_calls::lean::environment::header(&env);
    let mut module_names = lean_containers::tree_map::raw::empty();
    for n in header.module_names().iter() {
        module_names = lean_containers::tree_map::raw::insert(
            &cmp,
            module_names,
            n.clone().into_obj(),
            Obj::boxed(0),
        );
    }
    let mut failures = Vec::new();
    for e in collect(env, in_package).iter() {
        let (m, c) = (e.fst().clone(), e.snd().clone());
        let check = Closure::from_obj(should_check.clone())
            .call(core, vec![c.clone().into_obj()])
            .map_err(Exception::from_obj)?;
        if !lean_types::Boxed::<bool>::from_obj(check).get() {
            continue;
        }
        let missing: Vec<Name> = c
            .imports()
            .iter()
            .filter(|n| {
                lean_containers::tree_map::raw::get_entry(&cmp, &module_names, n.as_obj()).is_none()
            })
            .cloned()
            .collect();
        if !missing.is_empty() {
            let list = lean_calls::lean::message::of_list(lean_types::List::from_vec(
                missing.iter().map(|n| msg::of_name(n)).collect(),
            ));
            let msg = m!(
                "the check requires ",
                list,
                " to be imported, but they are not"
            );
            failures.push(Prod::new(m, Prod::new(c, msg)));
            continue;
        }
        let type_name = crate::elab::doc_string::dynamic_type_name(c.check()).clone();
        let handler = match crate::elab::doc_string::name_map_get(&builtins, &type_name) {
            Some(r#impl) => Some(r#impl.clone()),
            None => match crate::elab::doc_string::name_map_get(&handlers, &type_name) {
                Some(decl_name) => Some(c::get_handler_unsafe(
                    core,
                    Name::cast_ref(decl_name).clone(),
                )?),
                None => None,
            },
        };
        match handler {
            None => {
                let msg = m!(
                    "no handler registered for deferred check `",
                    msg::of_name(&type_name),
                    "`"
                );
                failures.push(Prod::new(m, Prod::new(c, msg)));
            }
            Some(handler) => {
                let act = Closure::from_obj(handler).apply1(c.check().clone());
                let r = lean_obj::except::try_catch(
                    core,
                    |core| with_scope(core, &c, act).map(|_| None),
                    |_, e: Exception| Ok(Some(e)),
                )?;
                if let Some(e) = r {
                    let msg = lean_calls::lean::exception::to_message_data(e);
                    failures.push(Prod::new(m, Prod::new(c, msg)));
                }
            }
        }
    }
    Ok(LArray::from_vec(failures))
}
