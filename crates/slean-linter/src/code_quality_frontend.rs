//! `Lean.Linter.CodeQuality.Frontend` (src/Lean/Linter/CodeQuality/Frontend.lean, Lean v4.36.0,
//! Apache 2.0): the package code quality checks' lookup and driver (the tactic-meta track), as
//! `env_linter_frontend` does for the environment linters.

use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::code_quality::basic::Entry;
use lean_types::lean::linter::code_quality::frontend::{
    CheckResult, CheckResultApi as _, NamedPackageCheck, NamedPackageCheckApi as _, PackageCheck,
    PackageCheckApi as _, PackageCheckContext,
};
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::global! {
    /// `packageCheckExt : SimplePersistentEnvExtension Name (Array Name)`.
    pub static PACKAGE_CHECK_EXT: lean_obj::Obj = "l_Lean_Linter_CodeQuality_packageCheckExt";
}

fn core_env(m: &mut CoreM<'_>) -> LeanEnvironment {
    slean_core::rt::core_m::CoreOps::env(m).clone()
}

fn dotted(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

/// `getPackageCheck declName`: `declName`'s value as a `PackageCheck` (`evalConstCheck`, an
/// error at `CoreM` when it is not one), with its name.
pub fn get_package_check(m: &mut CoreM<'_>, decl: &Name) -> R<NamedPackageCheck> {
    use lean_types::init::prelude::{Except, ExceptView};
    let env = core_env(m);
    let opts = slean_core::rt::core_m::CoreOps::options(m).clone();
    let r: Except<LString, PackageCheck> =
        Except::from_obj(lean_calls::lean::environment::eval_const_check(
            env,
            &opts,
            dotted(&["Lean", "Linter", "CodeQuality", "PackageCheck"]),
            decl.clone(),
        ));
    match r.view() {
        ExceptView::Ok { a0 } => Ok(NamedPackageCheck::mk(a0.clone(), decl.clone())),
        ExceptView::Error { a0 } => {
            // `ofExcept`: `throwError (toMessageData e)` at `CoreM`.
            let text = crate::env_linter_frontend::add_message_context_partial(
                m,
                lean_calls::lean::message::string_to_message_data(a0.clone()),
            );
            Err(Exception::error(
                slean_core::rt::core_m::CoreOps::ref_(m),
                text,
            ))
        }
        _ => unreachable!(),
    }
}

/// `getPackageChecks`: every registered check, ordered by declaration name (`binInsert` with
/// `Name.lt`, a later equal name replacing the earlier).
pub fn get_package_checks(m: &mut CoreM<'_>) -> R<Vec<NamedPackageCheck>> {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let ext = PACKAGE_CHECK_EXT.get();
    let mode = lean_types::lean::environment::PersistentEnvExtension::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    >::cast_ref(ext)
    .to_env_extension()
    .async_mode()
    .clone();
    let inh = lean_types::init::prelude::Inhabited::from_obj(LArray::<Name>::new().into_obj());
    let state: LArray<Name> =
        lean_calls::lean::env_extension::get_state(inh, ext, core_env(m), &mode, Name::anonymous());
    let mut result: Vec<NamedPackageCheck> = Vec::new();
    for decl in state.iter() {
        let check = get_package_check(m, decl)?;
        let lt = |a: &Name, b: &Name| lean_calls::lean::data::name::lt(a, b);
        match result.binary_search_by(|x| {
            if lt(x.decl_name(), check.decl_name()) {
                std::cmp::Ordering::Less
            } else if lt(check.decl_name(), x.decl_name()) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        }) {
            Ok(i) => result[i] = check,
            Err(i) => result.insert(i, check),
        }
    }
    Ok(result)
}

/// `runPackageChecks checks ctx`: each check in its own task (`Core.wrapAsync` over `MetaM.run'`
/// with the command's meta context, then `EIO.asTask`), the entries concatenated in order and a
/// failing check's exception reported as `<declName> has failed: <error>`.
pub fn run_package_checks(
    m: &mut CoreM<'_>,
    checks: &LArray<NamedPackageCheck>,
    ctx: &PackageCheckContext,
) -> R<CheckResult> {
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::{Except, ExceptView, InhabitedApi as _};
    type Out = Except<Exception, LArray<Entry>>;
    let mut tasks: Vec<(Name, lean_types::Task<Out>)> = Vec::new();
    for check in checks.iter() {
        // `check.run ctx |>.run' Elab.Command.mkMetaContext`.
        let act = Closure::from_obj(check.to_package_check().run().clone())
            .apply1(ctx.clone().into_obj());
        let act = lean_obj::Shared::new(act);
        let thunk = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(1, move |c, _| {
            let mctx = lean_calls::lean::elab::command::MK_META_CONTEXT
                .get()
                .clone();
            let st = lean_calls::lean::meta::basic::INST_INHABITED_STATE
                .get()
                .default()
                .clone();
            lean_calls::lean::meta::basic::run_prime::<lean_obj::Obj>(
                c,
                act.get().clone(),
                mctx,
                st,
            )
            .map_err(|e| e.into_obj())
        });
        let f =
            lean_calls::lean::core_m::wrap_async(m, thunk.into_obj(), lean_types::Option::none())?;
        let eio = Closure::from_obj(f).apply1(lean_obj::Obj::boxed(0));
        let task = lean_calls::init::system::io::eio_as_task::<Exception, LArray<Entry>>(
            eio.into_obj(),
            Nat::small(0),
        );
        tasks.push((check.decl_name().clone(), task));
    }
    let mut entries: Vec<Entry> = Vec::new();
    let mut errors: Vec<MessageData> = Vec::new();
    for (decl, task) in tasks {
        match task.get().view() {
            ExceptView::Ok { a0 } => entries.extend(a0.iter().cloned()),
            ExceptView::Error { a0 } => {
                // `s!"{declName} has failed: " ++ err.toMessageData`
                let head = format!(
                    "{} has failed: ",
                    lean_calls::init::data::to_string::name::to_string(decl.clone(), true).as_str()
                );
                errors.push(MessageData::compose(
                    lean_calls::lean::message::string_to_message_data(LString::new(&head)),
                    lean_calls::lean::exception::to_message_data(a0.clone()),
                ));
            }
            _ => unreachable!(),
        }
    }
    Ok(CheckResult::mk(
        LArray::from_vec(entries),
        LArray::from_vec(errors),
    ))
}

/// Port entries of `Lean.Linter.CodeQuality.Frontend`.
pub mod entries {
    use super::*;

    /// `getPackageCheck declName`.
    pub fn get_package_check(m: &mut CoreM<'_>, decl: Name) -> R<NamedPackageCheck> {
        super::get_package_check(m, &decl)
    }
    /// `getPackageChecks`.
    pub fn get_package_checks(m: &mut CoreM<'_>) -> R<LArray<NamedPackageCheck>> {
        super::get_package_checks(m).map(LArray::from_vec)
    }
    /// `runPackageChecks checks ctx`.
    pub fn run_package_checks(
        m: &mut CoreM<'_>,
        checks: LArray<NamedPackageCheck>,
        ctx: PackageCheckContext,
    ) -> R<CheckResult> {
        super::run_package_checks(m, &checks, &ctx)
    }
}

/// `builtin_initialize packageCheckExt : SimplePersistentEnvExtension Name (Array Name) ←
/// registerSimplePersistentEnvExtension { addImportedFn := fun nss => nss.foldl (init := #[])
/// (· ++ ·), addEntryFn := Array.push }`: its `initFn`, every descriptor function a Rust closure.
pub fn init_fn_package_check_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Obj, Value};
    use lean_types::init::prelude::{Inhabited, Name};
    use lean_types::lean::env_extension::{
        SimplePersistentEnvExtensionDescr, SimplePersistentEnvExtensionDescrApi as _,
    };
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use lean_types::prelude::*;
    // `addEntryFn := Array.push`
    let add_entry_fn = Closure::from_fn(2, |mut args| {
        let e = args.pop().expect("two arguments");
        let a = LArray::<Obj>::from_obj(args.pop().expect("two arguments"));
        a.push(e).into_obj()
    });
    // `addImportedFn := fun nss => nss.foldl (init := #[]) (· ++ ·)`
    let add_imported_fn = Closure::from_fn(1, |mut args| {
        let nss = LArray::<LArray<Obj>>::from_obj(args.pop().expect("one argument"));
        let mut out: Vec<Obj> = Vec::new();
        for ns in nss.iter() {
            out.extend(ns.iter().cloned());
        }
        LArray::from_vec(out).into_obj()
    });
    // `toArrayFn := fun es => es.toArray`
    let to_array_fn = Closure::from_fn(1, |mut args| {
        let es = lean_types::List::<Obj>::from_obj(args.pop().expect("one argument"));
        LArray::from_vec(es.iter().cloned().collect()).into_obj()
    });
    let name = ["Lean", "Linter", "CodeQuality", "packageCheckExt"]
        .iter()
        .fold(Name::anonymous(), |p, s| {
            Name::str(p, lean_obj::LString::new(s))
        });
    let descr = SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        name,
        add_entry_fn.into_obj(),
        add_imported_fn.into_obj(),
        to_array_fn.into_obj(),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    // `Inhabited (Array Name)`: `#[]`.
    lean_calls::lean::env_extension::register_simple_persistent_env_extension(
        &Inhabited::<Obj>::from_obj(LArray::<Obj>::new().into_obj()),
        descr,
    )
}
