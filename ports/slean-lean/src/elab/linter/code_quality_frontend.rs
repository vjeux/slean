//! `Lean.Linter.CodeQuality.Frontend` (src/Lean/Linter/CodeQuality/Frontend.lean, Lean v4.37.0,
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
    crate::core::rt::core_m::CoreOps::env(m).clone()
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
    let opts = crate::core::rt::core_m::CoreOps::options(m).clone();
    let r: Except<LString, PackageCheck> =
        Except::from_obj(crate::env::environment::eval_const_check(
            env,
            &opts,
            dotted(&["Lean", "Linter", "CodeQuality", "PackageCheck"]),
            decl.clone(),
        ));
    match r.view() {
        ExceptView::Ok { a0 } => Ok(NamedPackageCheck::mk(a0.clone(), decl.clone())),
        ExceptView::Error { a0 } => {
            // `ofExcept`: `throwError (toMessageData e)` at `CoreM`.
            let text = crate::elab::linter::env_linter_frontend::add_message_context_partial(
                m,
                crate::data::vocab::message_format::string_to_message_data_port(a0.clone()),
            );
            Err(Exception::error(
                crate::core::rt::core_m::CoreOps::ref_(m),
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
    let state: LArray<Name> = ::lean_obj::retype(crate::env::env_extension::simple_get_state(
        inh,
        ext,
        core_env(m),
        &mode,
        Name::anonymous(),
    ));
    let mut result: Vec<NamedPackageCheck> = Vec::new();
    for decl in state.iter() {
        let check = get_package_check(m, decl)?;
        let lt = |a: &Name, b: &Name| crate::data::data::name::lt(a, b);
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
            let mctx = crate::lean_globals::lean::elab::command::MK_META_CONTEXT
                .get()
                .clone();
            let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE
                .get()
                .default()
                .clone();
            crate::meta::basic_misc::exports::meta_m_run_prime(c, act.get().clone(), mctx, st)
                .map_err(|e| e.into_obj())
        });
        let f =
            crate::env::core_m_ops::wrap_async(m, thunk.into_obj(), lean_types::Option::none())?;
        let eio = Closure::from_obj(f).apply1(lean_obj::Obj::boxed(0));
        let task = ::lean_obj::retype(slean_init::system::init::system::io::eio_as_task(
            eio.into_obj(),
            Nat::small(0),
        ));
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
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        decl.clone(),
                        true
                    )
                    .as_str()
                );
                errors.push(MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        &head,
                    )),
                    crate::env::exception::to_message_data(a0.clone()),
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
    #[lean_obj::lean_export("Lean.Linter.CodeQuality.getPackageCheck", boxed)]
    pub fn get_package_check(m: &mut CoreM<'_>, decl: Name) -> R<NamedPackageCheck> {
        super::get_package_check(m, &decl)
    }
    /// `getPackageChecks`.
    #[lean_obj::lean_export("Lean.Linter.CodeQuality.getPackageChecks", boxed, slot)]
    pub fn get_package_checks(m: &mut CoreM<'_>) -> R<LArray<NamedPackageCheck>> {
        super::get_package_checks(m).map(LArray::from_vec)
    }
    /// `runPackageChecks checks ctx`.
    #[lean_obj::lean_export("Lean.Linter.CodeQuality.runPackageChecks", boxed, slot)]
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
#[lean_obj::lean_export(
    "_private.Lean.Linter.CodeQuality.Frontend.0.Lean.Linter.CodeQuality.initFn._@.Lean.Linter.CodeQuality.Frontend.282274628._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_package_check_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Obj, Value};
    use lean_types::init::prelude::{Inhabited, Name};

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
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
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
    ::lean_obj::retype_result(
        crate::env::env_extension::register_simple_persistent_env_extension(
            &Inhabited::<Obj>::from_obj(LArray::<Obj>::new().into_obj()),
            descr,
        ),
    )
}

/// The `package_code_quality_check` attribute (`builtin_initialize registerBuiltinAttribute {
/// name := `package_code_quality_check, … }`).
pub mod package_code_quality_check_attr {
    use crate::elab::linter::env_linter_frontend::builtin_env_linter_attr::{
        ci_type, run_meta, throw_core,
    };
    use lean_types::lean::environment::WriteLogApi as _;

    use lean_obj::{LString, Obj, Value};
    use lean_types::init::prelude::Name;
    use lean_types::lean::attributes::AttributeKind;
    use lean_types::lean::exception::Exception;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use lean_types::monad::CoreM;
    use lean_types::prelude::*;

    fn s(t: &str) -> MessageData {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
    }

    fn cat(parts: Vec<MessageData>) -> MessageData {
        parts
            .into_iter()
            .reduce(MessageData::compose)
            .expect("a message")
    }

    use crate::core::rt::names::name;

    /// The attribute's `add decl _stx kind`.
    fn add(c: &mut CoreM<'_>, decl: Name, kind: AttributeKind) -> Result<(), Exception> {
        use lean_types::lean::core_m::StateApi as _;
        use lean_types::lean::environment::{
            EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
        };
        if kind != AttributeKind::Global {
            return throw_core(
                c,
                s("invalid attribute `package_code_quality_check`, must be global"),
            );
        }
        let env = c.with_state(|st| st.env().clone());
        let is_public = !crate::core::private_name::is_private_name(&decl);
        let is_meta = crate::compiler_ir::compiler::meta_attr::is_marked_meta(env, decl.clone());
        if !(is_public && is_meta) {
            return throw_core(
                c,
                cat(vec![
                    s("invalid attribute `package_code_quality_check`, declaration `"),
                    crate::data::vocab::message_format::of_const_name_port(decl.clone(), false),
                    s("` must be marked as `public` and `meta`"),
                    s(if is_public {
                        " but is only marked `public`"
                    } else {
                        ""
                    }),
                    s(if is_meta {
                        " but is only marked `meta`"
                    } else {
                        ""
                    }),
                ]),
            );
        }
        let ci = crate::core::rt::monad_env::get_const_info(c, decl.clone())?;
        let ty = ci_type(&ci);
        let package_check = name(&["Lean", "Linter", "CodeQuality", "PackageCheck"]);
        let target =
            lean_types::lean::expr::Expr::r#const(package_check.clone(), lean_types::List::nil());
        let ty2 = ty.clone();
        let ok = run_meta(c, |m| {
            use crate::meta::basic::MetaOps as _;
            m.is_def_eq(ty2, target)
        })?;
        if !ok {
            return throw_core(
                c,
                cat(vec![
                    s("`"),
                    crate::data::vocab::message_format::of_const_name_port(decl.clone(), false),
                    s("` must have type `"),
                    crate::data::vocab::message_format::of_const_name_port(package_check, false),
                    s("`, got `"),
                    crate::data::vocab::message_format::of_expr_port(ty),
                    s("`"),
                ]),
            );
        }
        // `modifyEnv fun env => packageCheckExt.addEntry env decl`
        let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(
            super::PACKAGE_CHECK_EXT.get().clone(),
        );
        let mode = ext.to_env_extension().async_mode().clone();
        use crate::core::rt::core_m::CoreOps as _;
        c.modify_env(|env| {
            crate::env::environment::add_entry(
                ext,
                env,
                decl.into_obj(),
                &mode,
                Name::anonymous(),
                lean_types::lean::environment::WriteLog::missing(),
            )
        });
        Ok(())
    }

    /// The attribute's `initFn`.
    /// The attribute's `add` (`_lam_1`; six hoisted values first: the anonymous name, the
    /// strings `Lean`, `Linter`, `CodeQuality`, 0, an empty `NameMap`).
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Linter.CodeQuality.Frontend.0.Lean.Linter.CodeQuality.initFn._lam_1._@.Lean.Linter.CodeQuality.Frontend.3402679419._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn package_code_quality_check_attr_add(
        c: &mut CoreM<'_>,
        _x0: Obj,
        _x1: Obj,
        _x2: Obj,
        _x3: Obj,
        _x4: Obj,
        _x5: Obj,
        decl: Obj,
        _stx: &Obj,
        kind: u8,
    ) -> Result<Obj, lean_types::lean::exception::Exception> {
        add(c, Name::from_obj(decl), AttributeKind::from_repr(kind)).map(|()| Obj::boxed(0))
    }

    /// The attribute's `erase` (`_lam_2`; the attribute's name captured): the default.
    #[lean_obj::lean_export(
        "_private.Lean.Linter.CodeQuality.Frontend.0.Lean.Linter.CodeQuality.initFn._lam_2._@.Lean.Linter.CodeQuality.Frontend.3402679419._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn package_code_quality_check_attr_erase(
        c: &mut CoreM<'_>,
        attr: Obj,
        _decl: &Obj,
    ) -> Result<Obj, lean_types::lean::exception::Exception> {
        crate::meta::startup::attr_cannot_be_erased(c, &attr)
    }

    /// The attribute's `initFn`: `add`/`erase` are paps of the initFn lambdas' exported entries
    /// with the compiled closed term's values (spec 002 FR26).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.CodeQuality.Frontend.0.Lean.Linter.CodeQuality.initFn._@.Lean.Linter.CodeQuality.Frontend.3402679419._hygCtx._hyg.2",
        io,
        boxed,
        types(ret = "()")
    )]
    pub fn init_fn_package_code_quality_check_attr()
    -> Result<Obj, lean_types::init::system::io_error::Error> {
        let attr_name = name(&["package_code_quality_check"]);
        let r#ref = crate::core::rt::names::hygienic_private_name(
            &["Lean", "Linter", "CodeQuality", "Frontend"],
            &["Lean", "Linter", "CodeQuality", "initFn"],
            3402679419,
            2,
        );
        let str_ = |s: &str| {
            lean_obj::Shared::new(LString::new(s))
                .into_inner()
                .into_obj()
        };
        crate::meta::startup::register_builtin_attribute(
            r#ref,
            attr_name.clone(),
            "Use this declaration as a check in the code quality metrics driver",
            lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
            package_code_quality_check_attr_add_pap(
                Obj::boxed(0),
                str_("Lean"),
                str_("Linter"),
                str_("CodeQuality"),
                Obj::boxed(0),
                Obj::boxed(1),
            ),
            package_code_quality_check_attr_erase_pap(
                lean_obj::Shared::new(attr_name).into_inner().into_obj(),
            ),
        )
    }

    lean_obj::import! {
        pap fn package_code_quality_check_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj, x2: lean_obj::Obj, x3: lean_obj::Obj, x4: lean_obj::Obj, x5: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_CodeQuality_Frontend_0__Lean_Linter_CodeQuality_initFn___lam__1_00___x40_Lean_Linter_CodeQuality_Frontend_3402679419____hygCtx___hyg_2____boxed" / 12;
        pap fn package_code_quality_check_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_CodeQuality_Frontend_0__Lean_Linter_CodeQuality_initFn___lam__2_00___x40_Lean_Linter_CodeQuality_Frontend_3402679419____hygCtx___hyg_2____boxed" / 5;
    }
}
