//! Port of Lean v4.37.0's `src/Lean/Elab/DocString/Builtin/Postponed.lean` (Copyright Lean FRO,
//! LLC; Apache 2.0) on the safe API: running the deferred docstring checks of a package's modules.
//!
//! The handler extension, the `deferred_doc_check` attributes and `getHandler` (an `evalConst`)
//! stay compiled.

use crate::core::rt::message as msg;
use crate::m;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
use lean_types::lean::doc_string::deferred_check::{DeferredCheck, DeferredCheckApi};
use lean_types::lean::environment::{
    EnvExtensionApi as _, LeanEnvironment, PersistentEnvExtensionApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};

type R<T> = Result<T, Exception>;

/// `DeferredCheck.addBuiltinHandler key impl`: the handler registered for checks whose data has
/// the type named `key`.
#[lean_obj::lean_export("Lean.Doc.DeferredCheck.addBuiltinHandler", io, boxed)]
pub fn add_builtin_handler(
    key: Name,
    r#impl: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    let r = lean_obj::monad::LeanRef::<Obj>::new(
        crate::lean_globals::lean::elab::doc_string::builtin::postponed::BUILTIN_HANDLERS
            .get()
            .clone(),
    )
    .expect("builtinHandlers is an IO.Ref");
    r.modify(|m| {
        slean_rt::containers::tree_map::raw::insert(
            &|a: &Obj, b: &Obj| {
                slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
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
    let ctx = crate::env::core_m_ops::context_set_options(core.ctx().clone(), c.options().clone());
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.withScope", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn with_scope_entry(core: &mut CoreM<'_>, c: DeferredCheck, act: Obj) -> R<Obj> {
    with_scope(core, &c, act)
}

/// `deferredCheckExt`.
fn deferred_check_ext() -> &'static lean_types::lean::environment::PersistentEnvExtension<
    DeferredCheck,
    DeferredCheck,
    LArray<DeferredCheck>,
> {
    crate::lean_globals::lean::doc_string::deferred_check::DEFERRED_CHECK_EXT.get()
}

/// `inPackage mod`.
fn in_package_of(in_package: &Obj, m: &Name) -> bool {
    let r = Closure::from_obj(in_package.clone()).apply1(m.clone().into_obj());
    lean_types::Boxed::<bool>::from_obj(r).get()
}

/// `collect env inPackage`: the deferred checks of the imported modules and of the main module
/// that satisfy `inPackage`, each with its module.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.collect"
)]
pub fn collect(env: LeanEnvironment, in_package: Obj) -> LArray<Prod<Name, DeferredCheck>> {
    use lean_types::init::prelude::Inhabited;
    let ext = deferred_check_ext();
    let mut out = Vec::new();
    let header = crate::env::environment::header(&env);
    let module_names =
        lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header).clone();
    for (i, m) in module_names.iter().enumerate() {
        if in_package_of(&in_package, m) {
            let inh = Inhabited::<LArray<DeferredCheck>>::from_obj(
                LArray::<DeferredCheck>::new().into_obj(),
            );
            let entries: LArray<DeferredCheck> =
                lean_obj::retype(crate::env::environment::get_module_entries(
                    lean_obj::retype(inh),
                    lean_obj::retype_ref(ext),
                    &env,
                    &Nat::small(i),
                    lean_types::lean::environment::OLeanLevel::from_repr(0),
                ));
            out.extend(entries.iter().map(|c| Prod::new(m.clone(), c.clone())));
        }
    }
    let m = crate::env::environment::main_module(&env);
    if in_package_of(&in_package, &m) {
        let inh =
            Inhabited::<LArray<DeferredCheck>>::from_obj(LArray::<DeferredCheck>::new().into_obj());
        let async_mode = ext.to_env_extension().async_mode().clone();
        let state = crate::env::typed::persistent_ext_get_state(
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
#[lean_obj::lean_export("Lean.Doc.DeferredCheck.run", boxed)]
pub fn run(
    core: &mut CoreM<'_>,
    in_package: Obj,
    should_check: Obj,
) -> R<LArray<Prod<Name, Prod<DeferredCheck, MessageData>>>> {
    use crate::core::rt::CoreOps;
    use lean_types::init::prelude::Inhabited;
    let cmp = |a: &Obj, b: &Obj| {
        slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
    };
    let env = core.env();
    // `handlerExt.getState env` (a `SimplePersistentEnvExtension`'s state, a `NameMap Name`).
    let handlers: Obj = {
        use lean_types::lean::environment::PersistentEnvExtension;
        let ext =
            crate::lean_globals::lean::elab::doc_string::builtin::postponed::HANDLER_EXT.get();
        let async_mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
            .to_env_extension()
            .async_mode()
            .clone();
        let inh = Inhabited::<Obj>::from_obj(slean_rt::containers::tree_map::raw::empty());
        crate::env::env_extension::simple_get_state(
            inh,
            ext,
            env.clone(),
            &async_mode,
            Name::anonymous(),
        )
    };
    let builtins = lean_obj::monad::LeanRef::<Obj>::new(
        crate::lean_globals::lean::elab::doc_string::builtin::postponed::BUILTIN_HANDLERS
            .get()
            .clone(),
    )
    .expect("builtinHandlers is an IO.Ref")
    .get();
    let header = crate::env::environment::header(&env);
    let mut module_names = slean_rt::containers::tree_map::raw::empty();
    for n in lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
        .clone()
        .iter()
    {
        module_names = slean_rt::containers::tree_map::raw::insert(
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
                slean_rt::containers::tree_map::raw::get_entry(&cmp, &module_names, n.as_obj())
                    .is_none()
            })
            .cloned()
            .collect();
        if !missing.is_empty() {
            let list = crate::data::vocab::message::message_of_list(lean_types::List::from_vec(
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
        let type_name = crate::doc::elab::doc_string::dynamic_type_name(c.check()).clone();
        let handler = match crate::doc::elab::doc_string::name_map_get(&builtins, &type_name) {
            Some(r#impl) => Some(r#impl.clone()),
            None => match crate::doc::elab::doc_string::name_map_get(&handlers, &type_name) {
                Some(decl_name) => {
                    Some(get_handler_unsafe(core, Name::cast_ref(decl_name).clone())?)
                }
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
                    let msg = crate::env::exception::to_message_data(e);
                    failures.push(Prod::new(m, Prod::new(c, msg)));
                }
            }
        }
    }
    Ok(LArray::from_vec(failures))
}

/// `getHandlerUnsafe declName`: `evalConstCheck DeferredCheckHandler ``DeferredCheckHandler
/// declName` in `CoreM` (an abort for a declaration with a compile error, else
/// `Environment.evalConstCheck`'s value or its error thrown).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.getHandlerUnsafe",
    boxed
)]
pub fn get_handler_unsafe(core: &mut lean_types::monad::CoreM<'_>, decl_name: Name) -> R<Obj> {
    use lean_types::init::prelude::{Except, ExceptView, NameApi as _};
    use lean_types::lean::core_m::StateApi as _;
    let type_name = ["Lean", "Doc", "DeferredCheckHandler"]
        .iter()
        .fold(Name::anonymous(), |p, s| {
            Name::str(p, lean_obj::LString::new(s))
        });
    let env = core.with_state(|s| s.env().clone());
    if crate::compiler_ir::compiler::ir::compiler_m::has_compile_error(
        env.clone(),
        decl_name.clone(),
    ) {
        return Err(crate::elab::exception::abort_command_exception());
    }
    let opts = crate::env::core_m_ops::checked_options(core.ctx());
    let r = Except::<lean_obj::LString, Obj>::from_obj(crate::env::environment::eval_const_check(
        env, &opts, type_name, decl_name,
    ));
    let err = match r.view() {
        ExceptView::Ok { a0 } => return Ok(a0.clone()),
        ExceptView::Error { a0 } => a0.clone(),
        _ => unreachable!(),
    };
    crate::doc::elab::doc_string::builtin::keywords::core_throw_error(
        core,
        crate::data::vocab::message_format::string_to_message_data_port(err),
    )?;
    unreachable!("throwError returned")
}
