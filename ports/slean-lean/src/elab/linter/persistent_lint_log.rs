//! Port of Lean v4.35.0's `src/Lean/Linter/PersistentLintLog.lean` (Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: reading every imported module's recorded lints and
//! code-quality entries.

#![forbid(unsafe_code)]

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::environment::{LeanEnvironment, PersistentEnvExtension};
use lean_types::lean::linter::persistent_lint_log::LintEntry;

use crate::core::rt::names::name;
use lean_types::prelude::*;

lean_obj::global! {
    /// `lintLogExt`.
    pub static LINT_LOG_EXT: Obj = "l_Lean_Linter_lintLogExt";
}

/// `env.header.moduleNames.mapIdx fun i mod => (mod, ext.getModuleEntries env i (level := .server))`.
fn all_module_entries<T: Value>(env: &LeanEnvironment, ext: &Obj) -> LArray<Prod<Name, LArray<T>>> {
    let header = crate::env::environment::header(env);
    let ext = PersistentEnvExtension::<T, Obj, Obj>::from_obj(ext.clone());
    // The state's `Inhabited` instance, as compiled `getAllLints` passes it: `#[]`.
    let inst = || Inhabited::<Obj>::from_obj(LArray::<Obj>::new().into_obj());
    let mut out = Vec::new();
    for (i, m) in lean_types::compat::env_header_module_names(&header)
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
            let entry = LintEntry::mk(
                kind,
                sm,
                lean_types::Option::from_option(position.clone()),
                m.file_name().clone(),
            );
            let mode = ext.to_env_extension().async_mode().clone();
            env = crate::core::rt::compat::persistent_ext_add_entry(
                ext.clone(),
                env,
                entry,
                &mode,
                Name::anonymous(),
            );
        }
    }
    env
}

/// Port entries of `Lean.Linter.PersistentLintLog`.
pub mod entries {
    use super::*;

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
        crate::env::raw_fields::read_the_file();
        super::record_lints(file_map, env, command_lints)
    }

    /// `getAllLints`.
    #[lean_obj::lean_export("Lean.Linter.getAllLints", boxed)]
    pub fn get_all_lints(env: &LeanEnvironment) -> LArray<Prod<Name, LArray<LintEntry>>> {
        super::get_all_lints(env)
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
    let core = lean_types::compat::persistent_env_ext_descr_core_mk::<Obj, Obj, Obj>(
        decl_name,
        mk_initial.into_obj(),
        add_imported.into_obj(),
        add_entry.into_obj(),
        export_ex.into_obj(),
        stats.into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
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

/// `instance : MonadFileMap (ReaderT FileMap BaseIO) := ⟨read⟩` (the class is represented by its
/// only field, `getFileMap`): `fun r => pure r`, the `BaseIO` action taking the world token.
#[lean_obj::lean_export(
    "Lean.Linter.instMonadFileMapReaderTFileMapBaseIO",
    module = "Lean.Linter.PersistentLintLog"
)]
pub fn inst_monad_file_map_reader_t_file_map_base_io() -> Obj {
    use lean_obj::closure::Closure;
    Closure::from_fn(1, |mut args| {
        let r = args.pop().expect("one argument");
        // The reader's value travels as the closure's Lean capture (no Rust state). A `BaseIO` action can't fail: its result is the
        // value itself, no `EST.Out`.
        Closure::from_fn_with(vec![r], 1, |caps, _| caps[0].take()).into_obj()
    })
    .into_obj()
}
