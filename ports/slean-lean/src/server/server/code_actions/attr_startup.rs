//! Startup code of `Lean.Server.CodeActions.Attr` (Lean v4.37.0's
//! `src/Lean/Server/CodeActions/Attr.lean`, Copyright Lean FRO, Apache 2.0): the hole and command
//! code action extensions (`holeCodeActionExt`, `cmdCodeActionExt`) and the `hole_code_action`,
//! `command_code_action` and `builtin_command_code_action` attributes, as their `initFn`s and
//! lambdas, and `addBuiltin`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::AttributeKind;
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::server::code_actions::attr::{
    CommandCodeActionEntry, CommandCodeActionEntryApi as _, CommandCodeActions,
};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};

type CoreResult<T> = Result<T, Exception>;

/// `holeCodeActionExt`'s type.
type HoleExt = lean_types::lean::environment::PersistentEnvExtension<
    Name,
    Prod<Name, Obj>,
    Prod<LArray<Name>, LArray<Obj>>,
>;
/// `cmdCodeActionExt`'s type.
type CmdExt = lean_types::lean::environment::PersistentEnvExtension<
    CommandCodeActionEntry,
    Prod<CommandCodeActionEntry, Obj>,
    Prod<LArray<CommandCodeActionEntry>, CommandCodeActions>,
>;

/// The `initFn`s' own names (`ref := by exact decl_name%`, `decl_name%` in the descriptors).
fn init_fn_name(ctx: u64) -> Name {
    crate::core::rt::names::hygienic_private_name(
        &["Lean", "Server", "CodeActions", "Attr"],
        &["Lean", "CodeAction", "initFn"],
        ctx,
        2,
    )
}

fn shared<T: Value>(v: T) -> T {
    lean_obj::Shared::new(v).into_inner()
}

fn name(parts: &[&str]) -> Name {
    shared(crate::core::rt::names::name(parts))
}

lean_obj::import! {
    // holeCodeActionExt (73882864)
    pap fn hole_add_entry_pap() -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__0_00___x40_Lean_Server_CodeActions_Attr_73882864____hygCtx___hyg_2_" / 2;
    pap fn hole_export_entries_ex_pap() -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__1_00___x40_Lean_Server_CodeActions_Attr_73882864____hygCtx___hyg_2____boxed" / 2;
    pap fn hole_stats_pap() -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__2_00___x40_Lean_Server_CodeActions_Attr_73882864____hygCtx___hyg_2____boxed" / 1;
    pap fn hole_export_entries_pap() -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__3_00___x40_Lean_Server_CodeActions_Attr_73882864____hygCtx___hyg_2____boxed" / 1;
    pap fn hole_add_imported_pap(empty: Obj, start: Obj, init: Obj) -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__4_00___x40_Lean_Server_CodeActions_Attr_73882864____hygCtx___hyg_2____boxed" / 6;
    pap fn hole_mk_initial_pap(init: Obj) -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__5_00___x40_Lean_Server_CodeActions_Attr_73882864____hygCtx___hyg_2____boxed" / 2;
    // the `hole_code_action` attribute (1824323934); its `erase` is every attribute's here
    pap fn hole_attr_add_pap(attr: Obj, async_decl: Obj) -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__1_00___x40_Lean_Server_CodeActions_Attr_1824323934____hygCtx___hyg_2____boxed" / 8;
    pap fn attr_erase_pap(attr: Obj) -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__2_00___x40_Lean_Server_CodeActions_Attr_1824323934____hygCtx___hyg_2____boxed" / 5;
    // cmdCodeActionExt (145477870)
    pap fn cmd_export_entries_pap() -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__0_00___x40_Lean_Server_CodeActions_Attr_145477870____hygCtx___hyg_2____boxed" / 1;
    pap fn cmd_stats_pap() -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__1_00___x40_Lean_Server_CodeActions_Attr_145477870____hygCtx___hyg_2____boxed" / 1;
    pap fn cmd_export_entries_ex_pap() -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__2_00___x40_Lean_Server_CodeActions_Attr_145477870____hygCtx___hyg_2____boxed" / 2;
    pap fn cmd_add_entry_pap() -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__3_00___x40_Lean_Server_CodeActions_Attr_145477870____hygCtx___hyg_2_" / 2;
    pap fn cmd_mk_initial_pap(builtins: Obj) -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__4_00___x40_Lean_Server_CodeActions_Attr_145477870____hygCtx___hyg_2____boxed" / 2;
    pap fn cmd_add_imported_pap(builtins: Obj) -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__5_00___x40_Lean_Server_CodeActions_Attr_145477870____hygCtx___hyg_2____boxed" / 4;
    // the `command_code_action` attribute (249496773)
    pap fn cmd_attr_add_pap(async_decl: Obj, attr: Obj, lean: Obj, kind: Obj, start: Obj) -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__1_00___x40_Lean_Server_CodeActions_Attr_249496773____hygCtx___hyg_2____boxed" / 11;
    // the `builtin_command_code_action` attribute (1324802641)
    pap fn builtin_cmd_attr_add_pap(lean: Obj, kind: Obj) -> Closure =
        "l___private_Lean_Server_CodeActions_Attr_0__Lean_CodeAction_initFn___lam__0_00___x40_Lean_Server_CodeActions_Attr_1324802641____hygCtx___hyg_2____boxed" / 8;
}

/// `#[]`, the extensions' exported entries' initial array (one shared closed term).
static EMPTY: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());

fn pair(a: Obj, b: Obj) -> Obj {
    Prod::<Obj, Obj>::new(a, b).into_obj()
}

fn fst(p: &Obj) -> &Obj {
    Prod::<Obj, Obj>::cast_ref(p).fst()
}

fn snd(p: &Obj) -> &Obj {
    Prod::<Obj, Obj>::cast_ref(p).snd()
}

/// `registerPersistentEnvExtension descr` for the two extensions (`asyncMode := .mainOnly`, no
/// `replay?`, neither generation-tracked nor write-logged).
#[allow(clippy::too_many_arguments)]
fn register_ext(
    ext_name: &str,
    mk_initial: Closure,
    add_imported: Closure,
    add_entry: Closure,
    export_entries_ex: Closure,
    stats: Closure,
    export_entries: Closure,
) -> Result<lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>, IoError> {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        name(&["Lean", "CodeAction", ext_name]),
        mk_initial.into_obj(),
        add_imported.into_obj(),
        add_entry.into_obj(),
        export_entries_ex.into_obj(),
        stats.into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
        false,
    );
    let descr = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export_entries.into_obj());
    // The state's `Inhabited` instance is unused by the registration.
    crate::env::environment::register_persistent_env_extension_unsafe(
        &lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0)),
        shared(descr),
    )
}

// ----- `holeCodeActionExt` -----

/// `builtin_initialize holeCodeActionExt : PersistentEnvExtension Name (Name × HoleCodeAction)
/// (Array Name × Array HoleCodeAction) ← registerPersistentEnvExtension {…}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._@.Lean.Server.CodeActions.Attr.73882864._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_hole_code_action_ext() -> Result<HoleExt, IoError> {
    let initial = shared(pair(EMPTY.get().clone(), EMPTY.get().clone()));
    register_ext(
        "holeCodeActionExt",
        hole_mk_initial_pap(initial),
        hole_add_imported_pap(EMPTY.get().clone(), Obj::boxed(0), EMPTY.get().clone()),
        hole_add_entry_pap(),
        hole_export_entries_ex_pap(),
        hole_stats_pap(),
        hole_export_entries_pap(),
    )
    .map(|e| HoleExt::from_obj(e.into_obj()))
}

/// `addEntryFn := fun (s₁, s₂) (n₁, n₂) => (s₁.push n₁, s₂.push n₂)` (`_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_0._@.Lean.Server.CodeActions.Attr.73882864._hygCtx._hyg.2"
)]
pub fn hole_add_entry_l(s: Obj, e: Obj) -> Obj {
    let s1 = LArray::<Obj>::from_obj(fst(&s).clone()).push(fst(&e).clone());
    let s2 = LArray::<Obj>::from_obj(snd(&s).clone()).push(snd(&e).clone());
    pair(s1.into_obj(), s2.into_obj())
}

/// `exportEntriesFnEx`, from `exportEntriesFn := (·.1)` (`_lam_1`): `.uniform s.1`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_1._@.Lean.Server.CodeActions.Attr.73882864._hygCtx._hyg.2",
    boxed
)]
pub fn hole_export_entries_ex_l(_env: &Obj, s: &Obj) -> Obj {
    crate::env::environment::olean_entries_uniform(fst(s).clone()).into_obj()
}

/// `statsFn`'s default (`_lam_2`): `fun _ => Format.nil`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_2._@.Lean.Server.CodeActions.Attr.73882864._hygCtx._hyg.2",
    boxed
)]
pub fn hole_stats_l(_s: &Obj) -> Obj {
    Obj::boxed(0)
}

/// `exportEntriesFn := (·.1)` (`_lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_3._@.Lean.Server.CodeActions.Attr.73882864._hygCtx._hyg.2",
    boxed
)]
pub fn hole_export_entries_l(s: &Obj) -> Obj {
    fst(s).clone()
}

/// `addImportedFn := fun as => return (#[], ← as.foldlM (init := #[]) fun m as => as.foldlM
/// (init := m) fun m a => return m.push (← mkHoleCodeAction a))` (`_lam_4`, given `#[]`, the
/// fold's start and its `#[]`; an `ImportM` action, its `EST.Out` cell).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_4._@.Lean.Server.CodeActions.Attr.73882864._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn hole_add_imported_l(empty: Obj, _start: &Obj, init: Obj, as_: &Obj, ctx: &Obj) -> Obj {
    let ctx = lean_types::lean::environment::Context::cast_ref(ctx);
    let mut acc = LArray::<Obj>::from_obj(init);
    for mod_entries in LArray::<LArray<Name>>::cast_ref(as_).iter() {
        for a in mod_entries.iter() {
            match super::attr::mk_hole_code_action(a.clone(), ctx) {
                Ok(act) => acc = acc.push(act),
                Err(e) => return lean_obj::closure::est_out(Err(e.into_obj())),
            }
        }
    }
    lean_obj::closure::est_out(Ok(pair(empty, acc.into_obj())))
}

/// `mkInitial := pure (#[], #[])` (`_lam_5`, given the pair).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_5._@.Lean.Server.CodeActions.Attr.73882864._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn hole_mk_initial_l(init: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(init))
}

// ----- `cmdCodeActionExt` -----

/// `builtin_initialize cmdCodeActionExt : PersistentEnvExtension CommandCodeActionEntry
/// (CommandCodeActionEntry × CommandCodeAction) (Array CommandCodeActionEntry ×
/// CommandCodeActions) ← registerPersistentEnvExtension {…}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._@.Lean.Server.CodeActions.Attr.145477870._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_cmd_code_action_ext() -> Result<CmdExt, IoError> {
    let builtins = crate::lean_globals::lean::server::code_actions::attr::BUILTIN_CMD_CODE_ACTIONS
        .get()
        .clone();
    register_ext(
        "cmdCodeActionExt",
        cmd_mk_initial_pap(builtins.clone()),
        cmd_add_imported_pap(builtins),
        cmd_add_entry_pap(),
        cmd_export_entries_ex_pap(),
        cmd_stats_pap(),
        cmd_export_entries_pap(),
    )
    .map(|e| CmdExt::from_obj(e.into_obj()))
}

/// `exportEntriesFn := (·.1)` (`_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_0._@.Lean.Server.CodeActions.Attr.145477870._hygCtx._hyg.2",
    boxed
)]
pub fn cmd_export_entries_l(s: &Obj) -> Obj {
    fst(s).clone()
}

/// `statsFn`'s default (`_lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_1._@.Lean.Server.CodeActions.Attr.145477870._hygCtx._hyg.2",
    boxed
)]
pub fn cmd_stats_l(_s: &Obj) -> Obj {
    Obj::boxed(0)
}

/// `exportEntriesFnEx`, from `exportEntriesFn := (·.1)` (`_lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_2._@.Lean.Server.CodeActions.Attr.145477870._hygCtx._hyg.2",
    boxed
)]
pub fn cmd_export_entries_ex_l(_env: &Obj, s: &Obj) -> Obj {
    crate::env::environment::olean_entries_uniform(fst(s).clone()).into_obj()
}

/// `addEntryFn := fun (s₁, s₂) (e, n₂) => (s₁.push e, s₂.insert e.cmdKinds n₂)` (`_lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_3._@.Lean.Server.CodeActions.Attr.145477870._hygCtx._hyg.2"
)]
pub fn cmd_add_entry_l(s: Obj, e: Obj) -> Obj {
    let entry = fst(&e).clone();
    let kinds = CommandCodeActionEntry::cast_ref(&entry).cmd_kinds().clone();
    let s1 = LArray::<Obj>::from_obj(fst(&s).clone()).push(entry);
    let s2 = super::attr::insert(
        CommandCodeActions::from_obj(snd(&s).clone()),
        &kinds,
        snd(&e).clone(),
    );
    pair(s1.into_obj(), s2.into_obj())
}

fn builtin_cmd_code_actions(r: &Obj) -> Obj {
    lean_obj::monad::LeanRef::<Obj>::new(r.clone())
        .expect("builtinCmdCodeActions: an IO.Ref")
        .get()
}

/// `mkInitial := return (#[], ← builtinCmdCodeActions.get)` (`_lam_4`, given the reference).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_4._@.Lean.Server.CodeActions.Attr.145477870._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn cmd_mk_initial_l(r: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(pair(EMPTY.get().clone(), builtin_cmd_code_actions(r))))
}

/// `addImportedFn := fun as => do let init ← builtinCmdCodeActions.get; return (#[], ←
/// as.foldlM (init := init) fun m as => as.foldlM (init := m) fun m ⟨name, kinds⟩ => return
/// m.insert kinds (← mkCommandCodeAction name))` (`_lam_5`, given the reference).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_5._@.Lean.Server.CodeActions.Attr.145477870._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn cmd_add_imported_l(r: &Obj, as_: &Obj, ctx: &Obj) -> Obj {
    let ctx = lean_types::lean::environment::Context::cast_ref(ctx);
    let mut acc = CommandCodeActions::from_obj(builtin_cmd_code_actions(r));
    for mod_entries in LArray::<LArray<CommandCodeActionEntry>>::cast_ref(as_).iter() {
        for e in mod_entries.iter() {
            match super::attr::mk_command_code_action(e.decl_name().clone(), ctx) {
                Ok(act) => acc = super::attr::insert(acc, e.cmd_kinds(), act),
                Err(err) => return lean_obj::closure::est_out(Err(err.into_obj())),
            }
        }
    }
    lean_obj::closure::est_out(Ok(pair(EMPTY.get().clone(), acc.into_obj())))
}

// ----- The attributes -----

/// `registerBuiltinAttribute { ref := decl_name%, name, descr, applicationTime := .afterCompilation,
/// add, erase }`.
fn register_attr(ctx: u64, attr: Name, descr: &str, add: Closure) -> Result<(), IoError> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let core = AttributeImplCore::mk(
        shared(init_fn_name(ctx)),
        attr.clone(),
        lean_obj::LString::new(descr),
        AttributeApplicationTime::AfterCompilation,
    );
    let erase = attr_erase_pap(attr.into_obj());
    let r#impl = AttributeImpl::mk(
        core,
        add.into_obj(),
        erase.into_obj(),
        crate::env::attributes::default_forwarded_attrs(),
    );
    crate::env::attributes::register_builtin_attribute(shared(r#impl)).map(drop)
}

/// `builtin_initialize registerBuiltinAttribute { name := `hole_code_action, … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._@.Lean.Server.CodeActions.Attr.1824323934._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_hole_code_action_attr() -> Result<(), IoError> {
    let attr = name(&["hole_code_action"]);
    register_attr(
        1824323934,
        attr.clone(),
        "Declare a new hole code action, to appear in the code actions on ?_ and _",
        hole_attr_add_pap(attr.into_obj(), Name::anonymous().into_obj()),
    )
}

/// `builtin_initialize registerBuiltinAttribute { name := `command_code_action, … }`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._@.Lean.Server.CodeActions.Attr.249496773._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_command_code_action_attr() -> Result<(), IoError> {
    let attr = name(&["command_code_action"]);
    register_attr(
        249496773,
        attr.clone(),
        "Declare a new command code action, to appear in the code actions on commands",
        cmd_attr_add_pap(
            Name::anonymous().into_obj(),
            attr.into_obj(),
            shared(lean_obj::LString::new("Lean")).into_obj(),
            shared(lean_obj::LString::new("command_code_action")).into_obj(),
            Obj::boxed(0),
        ),
    )
}

/// `builtin_initialize registerBuiltinAttribute { name := `builtin_command_code_action, … }`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._@.Lean.Server.CodeActions.Attr.1324802641._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_command_code_action_attr() -> Result<(), IoError> {
    register_attr(
        1324802641,
        name(&["builtin_command_code_action"]),
        "Declare a new builtin command code action, to appear in the code actions on commands",
        builtin_cmd_attr_add_pap(
            shared(lean_obj::LString::new("Lean")).into_obj(),
            shared(lean_obj::LString::new("builtin_command_code_action")).into_obj(),
        ),
    )
}

/// Every attribute's default `erase` (`_lam_2` of `hole_code_action`'s `initFn`, given the
/// attribute's name): ``throwError m!"Attribute `[{name}]` cannot be erased"``.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_2._@.Lean.Server.CodeActions.Attr.1824323934._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn attr_erase_l(m: &mut CoreM<'_>, attr: Obj, _decl: &Obj) -> CoreResult<Obj> {
    crate::env::attributes::throw_cannot_be_erased(m, &Name::from_obj(attr))
}

/// `liftIOCore`'s error (src/Lean/CoreM.lean): `Exception.error ref (toString err)`, the message
/// one `Format.text`.
fn lift_io_error(m: &mut CoreM<'_>, e: IoError) -> Exception {
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    let s = slean_init::system::init::system::io_error::to_string(e);
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let msg = crate::data::vocab::message::message_of_format(Format::text(s));
    Exception::error(m.ctx().r#ref().clone(), msg)
}

/// The `ImportM` context the attributes evaluate code actions in: `{ env := ← getEnv, opts := ←
/// getOptions }`.
fn import_context(m: &mut CoreM<'_>) -> lean_types::lean::environment::Context {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::environment::ContextApi as _;
    let env = m.with_state(|s| s.env().clone());
    let opts = crate::env::core_m_ops::checked_options(m.ctx());
    lean_types::lean::environment::Context::mk(env, opts)
}

/// `modifyEnv (ext.addEntry · entry)` (`asyncDecl := .anonymous`, `log := .missing`).
fn add_entry(m: &mut CoreM<'_>, ext: &Obj, entry: Obj) {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext).clone();
    let mode = ext.to_env_extension().async_mode().clone();
    crate::core::rt::core_m::CoreOps::modify_env(m, |env| {
        crate::env::environment::add_entry(
            ext,
            env,
            entry,
            &mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        )
    });
}

fn get_sorry_dep_is_some(m: &mut CoreM<'_>, decl: &Name) -> bool {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.with_state(|s| s.env().clone());
    crate::compiler_ir::compiler::ir::compiler_m::get_sorry_dep(env, decl.clone())
        .get()
        .is_some()
}

/// `hole_code_action`'s `add decl stx kind` (`_lam_1`, given the attribute's name and `.anonymous`):
/// no arguments, a global attribute on a `meta` declaration; unless it is in progress (a `sorry`
/// dependency), its code action, evaluated, joins `holeCodeActionExt`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_1._@.Lean.Server.CodeActions.Attr.1824323934._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn hole_attr_add_l(
    m: &mut CoreM<'_>,
    attr: Obj,
    _async_decl: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    let attr = Name::from_obj(attr);
    let decl = Name::from_obj(decl);
    crate::env::attributes::ensure_no_args(m, Syntax::from_obj(stx))?;
    if AttributeKind::from_repr(kind) != AttributeKind::Global {
        return crate::env::attributes::throw_attr_must_be_global(m, &attr, kind);
    }
    crate::env::attributes::ensure_attr_decl_is_meta(
        m,
        attr,
        decl.clone(),
        AttributeKind::from_repr(kind),
    )?;
    if get_sorry_dep_is_some(m, &decl) {
        return Ok(Obj::boxed(0));
    }
    let ctx = import_context(m);
    let act =
        super::attr::mk_hole_code_action(decl.clone(), &ctx).map_err(|e| lift_io_error(m, e))?;
    add_entry(
        m,
        crate::lean_globals::lean::server::code_actions::attr::HOLE_CODE_ACTION_EXT
            .get()
            .as_obj(),
        pair(decl.into_obj(), act),
    );
    Ok(Obj::boxed(0))
}

/// `args.mapM realizeGlobalConstNoOverloadWithInfo` over the attribute's `$args*`.
fn realize_args(m: &mut CoreM<'_>, stx: &Syntax) -> CoreResult<LArray<Name>> {
    let args = slean_init::core_data::init::prelude::syntax_get_args(
        &slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(1)),
    );
    let mut out = Vec::with_capacity(args.len());
    for a in args.iter() {
        out.push(
            crate::elab::info_tree::main::realize_global_const_no_overload_with_info(m, a, None)?,
        );
    }
    Ok(LArray::from_vec(out))
}

/// `command_code_action`'s `add decl stx kind` (`_lam_1`, given `.anonymous`, the attribute's
/// name, the syntax kind's parts and the fold's start): a global attribute on a `meta`
/// declaration; `(attr| command_code_action $args*)` (anything else is ignored), the arguments
/// resolved; unless the declaration is in progress, each argument's module recorded as a use and
/// the entry, with its evaluated code action, joins `cmdCodeActionExt`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_1._@.Lean.Server.CodeActions.Attr.249496773._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn cmd_attr_add_l(
    m: &mut CoreM<'_>,
    _async_decl: Obj,
    attr: Obj,
    lean: Obj,
    kind_name: Obj,
    _start: &Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    let attr = Name::from_obj(attr);
    let decl = Name::from_obj(decl);
    let stx = Syntax::from_obj(stx);
    if AttributeKind::from_repr(kind) != AttributeKind::Global {
        return crate::env::attributes::throw_attr_must_be_global(m, &attr, kind);
    }
    crate::env::attributes::ensure_attr_decl_is_meta(
        m,
        attr,
        decl.clone(),
        AttributeKind::from_repr(kind),
    )?;
    let k = syntax_kind(&lean, &kind_name);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &k) {
        return Ok(Obj::boxed(0));
    }
    let args = realize_args(m, &stx)?;
    if get_sorry_dep_is_some(m, &decl) {
        return Ok(Obj::boxed(0));
    }
    for a in args.iter() {
        crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, a, false)?;
    }
    let ctx = import_context(m);
    let act =
        super::attr::mk_command_code_action(decl.clone(), &ctx).map_err(|e| lift_io_error(m, e))?;
    let entry = CommandCodeActionEntry::mk(decl, args);
    add_entry(
        m,
        crate::lean_globals::lean::server::code_actions::attr::CMD_CODE_ACTION_EXT
            .get()
            .as_obj(),
        pair(entry.into_obj(), act),
    );
    Ok(Obj::boxed(0))
}

/// `Name.mkStr2 lean kind`: the attribute syntax's kind.
fn syntax_kind(lean: &Obj, kind: &Obj) -> Name {
    Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::cast_ref(lean).clone()),
        lean_obj::LString::cast_ref(kind).clone(),
    )
}

/// `builtin_command_code_action`'s `add decl stx kind` (`_lam_0`, given the syntax kind's parts):
/// a global attribute (reported as `command_code_action`'s); `(attr| builtin_command_code_action
/// $args*)` or an error; the arguments resolved; unless the declaration is in progress,
/// `addBuiltin decl args`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._lam_0._@.Lean.Server.CodeActions.Attr.1324802641._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn builtin_cmd_attr_add_l(
    m: &mut CoreM<'_>,
    lean: Obj,
    kind_name: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    let decl = Name::from_obj(decl);
    let stx = Syntax::from_obj(stx);
    if AttributeKind::from_repr(kind) != AttributeKind::Global {
        return crate::env::attributes::throw_attr_must_be_global(
            m,
            &name(&["command_code_action"]),
            kind,
        );
    }
    let k = syntax_kind(&lean, &kind_name);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &k) {
        return crate::core::rt::monad_env::throw_error(
            m,
            crate::core::rt::message::of_str("Unexpected `command_code_action` attribute syntax"),
        );
    }
    let args = realize_args(m, &stx)?;
    if get_sorry_dep_is_some(m, &decl) {
        return Ok(Obj::boxed(0));
    }
    add_builtin(m, decl, args)?;
    Ok(Obj::boxed(0))
}

/// `addBuiltin declName args` (private): `declareBuiltin (← mkFreshUserName (declName ++
/// `declare)) (mkAppN (mkConst ``insertBuiltin) #[toExpr args, mkConst declName])`, run as a
/// `MetaM` action with a fresh state.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.addBuiltin",
    boxed
)]
pub fn add_builtin(m: &mut CoreM<'_>, decl: Name, args: LArray<Name>) -> CoreResult<()> {
    use crate::data::vocab::expr::{mk_app_n, mk_app2, mk_const};
    use lean_types::lean::level::{Level, LevelApi as _};
    let lvl0 = || lean_types::List::from_vec(vec![Level::zero()]);
    let name_ty = mk_const(name(&["Lean", "Name"]), lean_types::List::nil());
    let nil = lean_types::lean::expr::Expr::app(
        mk_const(name(&["List", "nil"]), lvl0()),
        name_ty.clone(),
    );
    let cons = lean_types::lean::expr::Expr::app(
        mk_const(name(&["List", "cons"]), lvl0()),
        name_ty.clone(),
    );
    // `toExpr args`: `List.toArray` of the list's `toExprAux`
    let names: Vec<Name> = args.iter().cloned().collect();
    let list = names.iter().rev().fold(nil, |acc, n| {
        mk_app2(
            cons.clone(),
            crate::data::vocab::to_expr::name_to_expr_aux(n.clone()),
            acc,
        )
    });
    let args_e = mk_app2(mk_const(name(&["List", "toArray"]), lvl0()), name_ty, list);
    let val = mk_app_n(
        mk_const(
            name(&["Lean", "CodeAction", "insertBuiltin"]),
            lean_types::List::nil(),
        ),
        &LArray::from_vec(vec![
            args_e,
            mk_const(decl.clone(), lean_types::List::nil()),
        ]),
    );
    let declare = slean_init::core_data::init::prelude::name_append(decl, name(&["declare"]));
    let init_decl = crate::env::core_m_ops::mk_fresh_user_name(m, declare)?;
    crate::compiler_ir::compiler::init_attr::declare_builtin(m, init_decl, val)
}
