//! Startup code of `Lean.Elab.DocString` (src/Lean/Elab/DocString.lean, Copyright Lean FRO, LLC,
//! Apache 2.0): the `initFn`s of its `builtin_initialize` blocks that make the docstring extension
//! tables (`modDocstringStateExt`, the six scoped environment extensions and the six builtin
//! `IO.Ref`s), and the lambdas the extensions close over (ports of their aux declarations, so the
//! closures are native).
//!
//! What an `initFn` stores in a global table is made persistent-safe first
//! (`lean_obj::Shared::new(v).into_inner()`): the originals register closed terms.

use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::prelude::*;

type IoError = lean_types::init::system::io_error::Error;

/// `Lean.Doc.<s>`.
fn doc_name(s: &str) -> Name {
    let n = Name::str(Name::anonymous(), lean_obj::LString::new("Lean"));
    let n = Name::str(n, lean_obj::LString::new("Doc"));
    Name::str(n, lean_obj::LString::new(s))
}

/// `IO.mkRef v`, its value made persistent-safe.
fn mk_ref(v: Obj) -> Result<Obj, IoError> {
    let v = lean_obj::Shared::new(v).into_inner();
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(v).as_obj().clone())
}

/// The empty `NameMap`: `Std.TreeMap`'s `Impl.leaf`, its second constructor.
fn empty_name_map() -> Obj {
    Obj::boxed(1)
}

// ----- the builtin tables (`IO.mkRef {}` / `IO.mkRef #[]`) -----

/// `builtin_initialize builtinDocRoles : IO.Ref (NameMap (Array (Name × DocRoleExpander))) ←
/// IO.mkRef {}`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.3866164309._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_doc_roles() -> Result<Obj, IoError> {
    mk_ref(empty_name_map())
}

/// `builtin_initialize builtinDocCodeBlocks : IO.Ref (NameMap (Array (Name ×
/// DocCodeBlockExpander))) ← IO.mkRef {}`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.288960067._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_doc_code_blocks() -> Result<Obj, IoError> {
    mk_ref(empty_name_map())
}

/// `builtin_initialize builtinDocDirectives : IO.Ref (NameMap (Array (Name ×
/// DocDirectiveExpander))) ← IO.mkRef {}`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.966400761._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_doc_directives() -> Result<Obj, IoError> {
    mk_ref(empty_name_map())
}

/// `builtin_initialize builtinDocCommands : IO.Ref (NameMap (Array (Name × DocCommandExpander)))
/// ← IO.mkRef {}`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.1692624857._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_doc_commands() -> Result<Obj, IoError> {
    mk_ref(empty_name_map())
}

/// `builtin_initialize builtinCodeSuggestions : IO.Ref (Array (Name × CodeSuggester)) ← IO.mkRef
/// #[]`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.3328340222._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_code_suggestions() -> Result<Obj, IoError> {
    mk_ref(LArray::<Obj>::new().into_obj())
}

/// `builtin_initialize builtinCodeBlockSuggestions : IO.Ref (Array (Name × CodeBlockSuggester)) ←
/// IO.mkRef #[]`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.4070225551._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_code_block_suggestions() -> Result<Obj, IoError> {
    mk_ref(LArray::<Obj>::new().into_obj())
}

// ----- `modDocstringStateExt` (`registerEnvExtension (pure none)`) -----

/// `private builtin_initialize modDocstringStateExt : EnvExtension (Option ModuleDocstringState) ←
/// registerEnvExtension (pure none)`: its `initFn` (no `replay?`, `asyncMode := .mainOnly`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.2096266574._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_mod_docstring_state_ext() -> Result<Obj, IoError> {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let none = lean_types::Option::<Obj>::none().into_obj();
    crate::core::rt::compat::register_env_extension::<Obj>(
        lean_obj::Shared::new(mod_docstring_state_ext_mk_initial(none).into_obj()).into_inner(),
        lean_types::Option::none(),
        AsyncMode::main_only(),
    )
    .map(Value::into_obj)
}

/// `modDocstringStateExt`'s `mkInitial := pure none` (`initFn._lam_0`, over the hoisted `none`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.2096266574._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn mod_docstring_state_ext_lam_0(v: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(v))
}

// ----- the scoped extensions (`registerSimpleScopedEnvExtension { addEntry, initial }`) -----

use lean_obj::closure::Closure;

lean_obj::import! {
    pap fn mod_docstring_state_ext_mk_initial(v: Obj) -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_2096266574____hygCtx___hyg_2____boxed" / 2;
    pap fn name_set_insert_pap() -> Closure = "l_Lean_NameSet_insert" / 2;
    pap fn export_entry_set_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_4269191401____hygCtx___hyg_2____boxed" / 2;
    pap fn finalize_import_id_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_4269191401____hygCtx___hyg_2____boxed" / 1;
    pap fn add_entry_map_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_1180459801____hygCtx___hyg_2_" / 2;
    pap fn export_entry_map_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_1180459801____hygCtx___hyg_2____boxed" / 2;
}

/// `registerSimpleScopedEnvExtension { name := decl_name%, addEntry, initial }`: the descriptor's
/// other fields their defaults (`finalizeImport := id`, every `.olean` level exporting the entry,
/// no `entryDecl?`, `trackGen`/`logWrites` false).
fn register(name: &str, add_entry: Closure, initial: Obj, export: Closure) -> Result<Obj, IoError> {
    let descr = lean_types::compat::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
        doc_name(name),
        add_entry.into_obj(),
        initial,
        finalize_import_id_pap().into_obj(),
        export.into_obj(),
    );
    let descr = lean_obj::Shared::new(descr).into_inner();
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(descr)
}

/// `builtin_initialize codeSuggestionExt : SimpleScopedEnvExtension Name NameSet ←
/// registerSimpleScopedEnvExtension { addEntry := fun xs suggester => xs.insert suggester, initial
/// := {} }`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.4269191401._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_code_suggestion_ext() -> Result<Obj, IoError> {
    let initial = crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
        .get()
        .clone()
        .into_obj();
    register(
        "codeSuggestionExt",
        name_set_insert_pap(),
        initial,
        export_entry_set_pap(),
    )
}

/// `builtin_initialize codeBlockSuggestionExt`: as `codeSuggestionExt`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.4042854543._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_code_block_suggestion_ext() -> Result<Obj, IoError> {
    let initial = crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
        .get()
        .clone()
        .into_obj();
    register(
        "codeBlockSuggestionExt",
        name_set_insert_pap(),
        initial,
        export_entry_set_pap(),
    )
}

/// `builtin_initialize docRoleExt : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name))
/// ← registerSimpleScopedEnvExtension { addEntry := fun xs (roleName, expander) => xs.alter
/// roleName fun v? => v?.getD #[] |>.push expander, initial := {} }`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.1180459801._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_doc_role_ext() -> Result<Obj, IoError> {
    register(
        "docRoleExt",
        add_entry_map_pap(),
        empty_name_map(),
        export_entry_map_pap(),
    )
}

/// `builtin_initialize docCodeBlockExt`: as `docRoleExt`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.4181173906._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_doc_code_block_ext() -> Result<Obj, IoError> {
    register(
        "docCodeBlockExt",
        add_entry_map_pap(),
        empty_name_map(),
        export_entry_map_pap(),
    )
}

/// `builtin_initialize docDirectiveExt`: as `docRoleExt`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.1381276721._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_doc_directive_ext() -> Result<Obj, IoError> {
    register(
        "docDirectiveExt",
        add_entry_map_pap(),
        empty_name_map(),
        export_entry_map_pap(),
    )
}

/// `builtin_initialize docCommandExt`: as `docRoleExt`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.3145482433._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_doc_command_ext() -> Result<Obj, IoError> {
    register(
        "docCommandExt",
        add_entry_map_pap(),
        empty_name_map(),
        export_entry_map_pap(),
    )
}

/// Port entries of the lambdas the scoped extensions above close over (aux declarations; the
/// compiler shares them between the extensions).
pub mod init_lams {
    use super::*;

    /// The descriptor's default `exportEntry?`: the entry at every `.olean` level
    /// (`OLeanEntries.mk (some e) (some e) (some e)`).
    fn export_all(e: Obj) -> Obj {
        use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
        let s = lean_types::Option::<Obj>::some(e);
        OLeanEntries::<lean_types::Option<Obj>>::mk(s.clone(), s.clone(), s).into_obj()
    }

    /// `initFn._lam_0` (`codeSuggestionExt`'s, shared by `codeBlockSuggestionExt`): the default
    /// `exportEntry?`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.4269191401._hygCtx._hyg.2",
        boxed
    )]
    pub fn export_entry_set_lam_0(_level: &Obj, e: Obj) -> Obj {
        export_all(e)
    }

    /// `initFn._lam_1` (`codeSuggestionExt`'s, shared by all six): the default `finalizeImport`,
    /// `id`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.4269191401._hygCtx._hyg.2",
        boxed
    )]
    pub fn finalize_import_lam_1(s: &Obj) -> Obj {
        s.clone()
    }

    /// `initFn._lam_0` (`docRoleExt`'s, shared by the code block, directive and command
    /// extensions): `fun xs (roleName, expander) => xs.alter roleName fun v? => v?.getD #[] |>.push
    /// expander`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.1180459801._hygCtx._hyg.2"
    )]
    pub fn add_entry_map_lam_0(xs: Obj, p: Obj) -> Obj {
        use crate::data::data::name_map::basic::{name_map_find_q, name_map_insert};
        let c = p.ctor().expect("a pair");
        let role_name = Name::cast_ref(c.field(0)).clone();
        let expander = c.field(1).clone();
        let v = match name_map_find_q(&xs, &role_name).get() {
            Some(a) => LArray::<Obj>::from_obj(a.clone()),
            None => LArray::new(),
        };
        name_map_insert(xs, role_name, v.push(expander).into_obj()).into_obj()
    }

    /// `initFn._lam_1` (`docRoleExt`'s, shared by the code block, directive and command
    /// extensions): the default `exportEntry?`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.1180459801._hygCtx._hyg.2",
        boxed
    )]
    pub fn export_entry_map_lam_1(_level: &Obj, e: Obj) -> Obj {
        export_all(e)
    }
}
