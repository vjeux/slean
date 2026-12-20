//! Port of Lean v4.37.0's `src/Lean/Linter/PersistentLintLog.lean` (Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: reading every imported module's recorded lints and
//! code-quality entries.

#![forbid(unsafe_code)]

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::NameApi as _;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{LeanEnvironment, PersistentEnvExtension};
use lean_types::lean::linter::persistent_lint_log::LintEntry;
// Code-quality entries are new in v4.35.

use lean_types::lean::linter::persistent_lint_log::CodeQualityLogEntry;

use crate::core::rt::names::name;
use lean_types::prelude::*;

lean_obj::global! {
    /// `lintLogExt`.
    pub static LINT_LOG_EXT: Obj = "l_Lean_Linter_lintLogExt";
}

lean_obj::global! {
    /// `codeQualityLogExt` (v4.35 on).
    pub static CODE_QUALITY_LOG_EXT: Obj = "l_Lean_Linter_codeQualityLogExt";
}

/// `env.header.moduleNames.mapIdx fun i mod => (mod, ext.getModuleEntries env i (level := .server))`.
fn all_module_entries<T: Value>(env: &LeanEnvironment, ext: &Obj) -> LArray<Prod<Name, LArray<T>>> {
    let header = crate::env::environment::header(env);
    let ext = PersistentEnvExtension::<T, Obj, Obj>::from_obj(ext.clone());
    // The state's `Inhabited` instance, as compiled `getAllLints` passes it: `#[]`.
    let inst = || Inhabited::<Obj>::from_obj(LArray::<Obj>::new().into_obj());
    let mut out = Vec::new();
    for (i, m) in lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
        .clone()
        .iter()
        .enumerate()
    {
        // `OLeanLevel.server`.
        let entries = ::lean_obj::retype(crate::env::environment::get_module_entries(
            inst(),
            ::lean_obj::retype_ref(&ext),
            env,
            &Nat::small(i),
            lean_types::lean::environment::OLeanLevel::from_repr(1),
        ));
        out.push(Prod::new(m.clone(), entries));
    }
    LArray::from_vec(out)
}

/// `getAllLints env`: each imported module with the lints its build recorded.
pub fn get_all_lints(env: &LeanEnvironment) -> LArray<Prod<Name, LArray<LintEntry>>> {
    all_module_entries(env, LINT_LOG_EXT.get())
}

/// `getAllCodeQualityEntries env`: each imported module with its recorded code-quality entries.
pub fn get_all_code_quality_entries(
    env: &LeanEnvironment,
) -> LArray<Prod<Name, LArray<CodeQualityLogEntry>>> {
    all_module_entries(env, CODE_QUALITY_LOG_EXT.get())
}

/// `recordLints fileMap env commandLints`: each command's linter messages (those whose data
/// `isLinterMessage` with a non-anonymous kind), serialized and added to `lintLogExt` with the
/// position of the command's declaration range (tactic-meta track).
pub fn record_lints(
    file_map: &lean_types::lean::data::position::FileMap,
    env: LeanEnvironment,
    command_lints: &LArray<
        Prod<
            lean_types::Option<lean_types::init::prelude::Syntax>,
            lean_types::lean::message::MessageLog,
        >,
    >,
) -> LeanEnvironment {
    use lean_types::lean::data::declaration_range::DeclarationRangeApi as _;
    use lean_types::lean::linter::persistent_lint_log::LintEntryApi as _;
    use lean_types::lean::message::BaseMessageApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let ext =
        PersistentEnvExtension::<LintEntry, LintEntry, Obj>::from_obj(LINT_LOG_EXT.get().clone());
    let mut env = env;
    for p in command_lints.iter() {
        // `getDeclarationRange? stx`: the range of the command, from its source positions.
        let position = p.fst().get().and_then(|stx| {
            crate::data::vocab::syntax::get_range_q(stx, false)
                .get()
                .map(|r| {
                    crate::data::data::lsp_utf16::of_string_positions(
                        file_map.clone(),
                        r.start(),
                        r.stop(),
                    )
                    .pos()
                    .clone()
                })
        });
        use slean_rt::containers::persistent_array::PersistentArrayExt as _;
        let msgs = crate::data::vocab::message::reported_plus_unreported(p.snd().clone());
        let msgs: Vec<_> = msgs.foldl(Vec::new(), |mut v, x| {
            v.push(x.clone());
            v
        });
        for m in msgs.iter() {
            if !crate::elab::linter::init::tag_entries::is_linter_message(m.data().clone()) {
                continue;
            }
            let kind = crate::data::vocab::message::kind(m.data());
            if kind == Name::anonymous() {
                continue;
            }
            let sm = crate::data::vocab::message_format::message_serialize(m.clone());
            let bm = sm
                .to_base_message()
                .clone()
                .with_file_name(lean_obj::LString::new(""));
            let sm = lean_types::lean::message::SerialMessage::mk(bm, sm.kind().clone());
            let entry = LintEntry::mk(kind, sm, lean_types::Option::from_option(position.clone()));
            let mode = ext.to_env_extension().async_mode().clone();
            env = crate::env::typed::persistent_ext_add_entry(
                ext.clone(),
                env,
                entry,
                &mode,
                Name::anonymous(),
                lean_types::lean::environment::WriteLog::missing(),
            );
        }
    }
    env
}

/// Port entries of `Lean.Linter.PersistentLintLog`.
/// `logCodeQualityEntry e` at a monad with `MonadEnv`: its `modifyEnv` applied to
/// `codeQualityLogExt.addEntry · { linter? := none, entry := e }` (the returned value is that action).
pub fn log_code_quality_entry(
    inst: lean_types::lean::environment::MonadEnv<Obj>,
    e: lean_types::lean::linter::code_quality::basic::Entry,
) -> Obj {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, MonadEnvApi as _, PersistentEnvExtension,
        PersistentEnvExtensionApi as _,
    };
    use lean_types::lean::linter::persistent_lint_log::CodeQualityLogEntryApi as _;
    let entry = CodeQualityLogEntry::mk(lean_types::Option::none(), e);
    let f = lean_obj::closure::Closure::from_fn_with(vec![entry.into_obj()], 1, |caps, args| {
        let env = LeanEnvironment::from_obj(args[0].clone());
        let ext =
            PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(CODE_QUALITY_LOG_EXT.get()).clone();
        let mode = ext.to_env_extension().async_mode().clone();
        crate::env::environment::add_entry(
            ext,
            env,
            caps[0].clone(),
            &mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        )
        .into_obj()
    });
    lean_obj::closure::Closure::cast_ref(inst.modify_env()).apply1(f.into_obj())
}

pub mod entries {
    use super::*;

    /// `logCodeQualityEntry e` (its monad argument erased, `Monad` unused).
    #[lean_obj::lean_export("Lean.Linter.logCodeQualityEntry", erased = [0], boxed, red_arg(x2, x3))]
    pub fn log_code_quality_entry(
        _monad: &lean_types::init::prelude::Monad<Obj>,
        inst: lean_types::lean::environment::MonadEnv<Obj>,
        e: lean_types::lean::linter::code_quality::basic::Entry,
    ) -> Obj {
        super::log_code_quality_entry(inst, e)
    }

    /// `recordLints fileMap env commandLints` (`BaseIO`).
    #[lean_obj::lean_export("Lean.Linter.recordLints", world, boxed)]
    pub fn record_lints(
        file_map: &lean_types::lean::data::position::FileMap,
        env: LeanEnvironment,
        command_lints: &LArray<
            Prod<
                lean_types::Option<lean_types::init::prelude::Syntax>,
                lean_types::lean::message::MessageLog,
            >,
        >,
    ) -> LeanEnvironment {
        super::record_lints(file_map, env, command_lints)
    }

    /// `getAllLints`.
    #[lean_obj::lean_export("Lean.Linter.getAllLints", boxed)]
    pub fn get_all_lints(env: &LeanEnvironment) -> LArray<Prod<Name, LArray<LintEntry>>> {
        super::get_all_lints(env)
    }

    /// `getAllCodeQualityEntries`.
    #[lean_obj::lean_export("Lean.Linter.getAllCodeQualityEntries", boxed)]
    pub fn get_all_code_quality_entries(
        env: &LeanEnvironment,
    ) -> LArray<Prod<Name, LArray<CodeQualityLogEntry>>> {
        super::get_all_code_quality_entries(env)
    }
}

/// The descriptor both extensions of the module register (`registerPersistentEnvExtension
/// { mkInitial := pure #[], addImportedFn := fun _ => pure #[], addEntryFn := Array.push,
/// exportEntriesFnEx := fun _ entries => { exported := #[], server := entries, «private» :=
/// entries } }`, the other fields their defaults), each function a Rust closure.
fn log_ext_descr(
    decl_name: Name,
) -> lean_types::lean::environment::PersistentEnvExtensionDescr<Obj, Obj, Obj> {
    use lean_obj::closure::{Closure, est_out};
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, OLeanEntries, OLeanEntriesApi as _,
        PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi as _,
    };
    let empty = || LArray::<Obj>::new().into_obj();
    // `mkInitial := pure #[]` (`IO`: the world token).
    let mk_initial = Closure::from_fn(1, move |_| est_out(Ok(empty())));
    // `addImportedFn := fun _ => pure #[]` (`ImportM`: the entries, the context, the world).
    let add_imported = Closure::from_fn(3, move |_| est_out(Ok(empty())));
    // `addEntryFn := Array.push`
    let add_entry = Closure::from_fn(2, |mut args| {
        let e = args.pop().expect("two arguments");
        let a = LArray::<Obj>::from_obj(args.pop().expect("two arguments"));
        a.push(e).into_obj()
    });
    // `exportEntriesFnEx := fun _ entries => { exported := #[], server := entries, «private» := entries }`
    let export_ex = Closure::from_fn(2, move |mut args| {
        let entries = args.pop().expect("two arguments");
        OLeanEntries::<Obj>::mk(empty(), entries.clone(), entries).into_obj()
    });
    // `statsFn := fun _ => Format.nil`
    let stats = Closure::from_fn(1, |_| {
        use lean_types::init::data::format::basic::{Format, FormatApi as _};
        Format::nil().into_obj()
    });
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        decl_name,
        mk_initial.into_obj(),
        add_imported.into_obj(),
        add_entry.into_obj(),
        export_ex.into_obj(),
        stats.into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
        false,
    );
    // `exportEntriesFn := fun _ => #[]` (its default when `exportEntriesFnEx` is given)
    let export = Closure::from_fn(1, move |_| empty());
    PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export.into_obj())
}

/// `builtin_initialize lintLogExt : PersistentEnvExtension LintEntry LintEntry (Array LintEntry)`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.PersistentLintLog.0.Lean.Linter.initFn._@.Lean.Linter.PersistentLintLog.3011828955._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_lint_log_ext() -> Result<
    lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>,
    lean_types::init::system::io_error::Error,
> {
    crate::env::environment::register_persistent_env_extension_unsafe(
        &Inhabited::<Obj>::from_obj(LArray::<Obj>::new().into_obj()),
        log_ext_descr(name(&["Lean", "Linter", "lintLogExt"])),
    )
}

/// `builtin_initialize codeQualityLogExt : PersistentEnvExtension CodeQualityLogEntry
/// CodeQualityLogEntry (Array CodeQualityLogEntry)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.PersistentLintLog.0.Lean.Linter.initFn._@.Lean.Linter.PersistentLintLog.2419959412._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_code_quality_log_ext() -> Result<
    lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>,
    lean_types::init::system::io_error::Error,
> {
    crate::env::environment::register_persistent_env_extension_unsafe(
        &Inhabited::<Obj>::from_obj(LArray::<Obj>::new().into_obj()),
        log_ext_descr(name(&["Lean", "Linter", "codeQualityLogExt"])),
    )
}

/// `instance : MonadFileMap (ReaderT FileMap BaseIO) := ⟨read⟩` (the class is represented by its
/// only field, `getFileMap`): `fun r => pure r`, the `BaseIO` action taking the world token.
#[lean_obj::lean_export(
    "Lean.Linter.instMonadFileMapReaderTFileMapBaseIO",
    module = "Lean.Linter.PersistentLintLog"
)]
pub fn inst_monad_file_map_reader_t_file_map_base_io() -> Obj {
    use lean_obj::closure::{Closure, est_out};
    Closure::from_fn(1, |mut args| {
        let r = args.pop().expect("one argument");
        // The reader's value travels as the closure's Lean capture (no Rust state).
        Closure::from_fn_with(vec![r], 1, |caps, _| est_out(Ok(caps[0].clone()))).into_obj()
    })
    .into_obj()
}
