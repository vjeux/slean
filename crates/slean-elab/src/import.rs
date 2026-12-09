//! Port of Lean v4.36.0's `src/Lean/Elab/Import.lean` (Copyright Microsoft Corporation, Apache
//! 2.0), with slean's lean-patches 0040 (import images), in safe Rust over lean-types (SAFETY.md
//! tier 3): the header's imports, the deprecated-import and module-name portability checks, and
//! header processing. `importModulesWithImage` (the patch's import through heap images, with
//! plugins, `withImporting`, `profileitIO` and the modules' initializers) and the extern
//! `importImageNativeInits` stay compiled; `processHeaderCore` calls the former.

use lean_calls::init::data::to_string::name::to_string as name_to_string;
use lean_calls::init::meta::defs::{get_id, get_trailing_q, is_none};
use lean_calls::init::prelude::{
    get_arg, get_args, is_of_kind, matches_null, panic_core, syntax_get_pos_q,
};
use lean_calls::init::system::io_error::to_string as io_error_to_string;
use lean_calls::init::util::mk_panic_message_with_decl;
use lean_calls::lean::compiler::mod_pkg_ext::set_module_package;
use lean_calls::lean::core_m::IN_SERVER;
use lean_calls::lean::data::name_map::basic::{
    find_q as name_map_find_q, name_map_insert, name_set_contains, name_set_insert,
};
use lean_calls::lean::data::options::{options_get_bool, set_bool};
use lean_calls::lean::data::position::to_position;
use lean_calls::lean::deprecated_module::{
    MODULE as LINTER_DEPRECATED_MODULE, format_deprecated_module_warning,
    get_deprecated_module_by_idx_q,
};
use lean_calls::lean::environment::{get_module_idx_q, mk_empty_environment, set_main_module};
use lean_calls::lean::message::{add as message_log_add, of_format};
use lean_calls::lean::parser::extension::mk_input_context;
use lean_calls::lean::parser::module::parse_header;
use lean_calls::lean::util::path::{find_lean, find_o_lean, get_src_search_path};
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{Inhabited, Name, NameView, PosRaw, Syntax, TSyntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::message::{BaseMessage, MessageData, MessageLog, MessageSeverity};
use lean_types::lean::parser::types::InputContext;
use lean_types::lean::setup::{Import, ModuleHeader, Plugin};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption, Prod};
use slean_rt_std::string as rstr;

lean_obj::import! {
    /// `importModulesWithImage imports opts trustLevel plugins leakEnv level arts` (private, from
    /// lean-patches 0040; the level is `OLeanLevel`'s index).
    fn import_modules_with_image(imports: LArray<Import>, opts: Options, trust_level: u32, plugins: LArray<Plugin>, leak_env: bool, level: u8, arts: Obj) -> core::result::Result<LeanEnvironment, IoError> = "l___private_Lean_Elab_Import_0__Lean_Elab_importModulesWithImage";
}

fn nat(n: usize) -> Nat {
    Nat::small(n)
}

/// `` `Lean.Parser.Module.<k> ``
fn module_kind(k: &str) -> Name {
    let n = Name::str(Name::anonymous(), LString::new("Lean"));
    let n = Name::str(n, LString::new("Parser"));
    let n = Name::str(n, LString::new("Module"));
    Name::str(n, LString::new(k))
}

static HEADER: LeanLazy<Name> = LeanLazy::new(|| module_kind("header"));
static MODULE_TK: LeanLazy<Name> = LeanLazy::new(|| module_kind("moduleTk"));
static PRELUDE: LeanLazy<Name> = LeanLazy::new(|| module_kind("prelude"));
static IMPORT: LeanLazy<Name> = LeanLazy::new(|| module_kind("import"));
static PUBLIC: LeanLazy<Name> = LeanLazy::new(|| module_kind("public"));
static META: LeanLazy<Name> = LeanLazy::new(|| module_kind("meta"));
static ALL: LeanLazy<Name> = LeanLazy::new(|| module_kind("all"));
static INIT: LeanLazy<Name> = LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("Init")));
static DEPRECATED_MODULE_EXT: LeanLazy<Name> = LeanLazy::new(|| {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Lean")),
        LString::new("deprecatedModuleExt"),
    )
});

/// `NameSet.empty` and the empty `NameMap` (`{}`): `Std.DTreeMap.Internal.Impl.leaf`.
fn empty_tree<T: Value>() -> T {
    T::from_obj(Obj::boxed(1))
}

/// `msg : MessageData` for a string `msg` (`ofFormat (format msg)`).
fn string_message(s: LString) -> MessageData {
    of_format(Format::text(s))
}

/// The message `{ fileName, pos, severity, data }` with the other fields' defaults.
fn message(
    file_name: LString,
    pos: lean_types::lean::data::position::Position,
    severity: MessageSeverity,
    data: MessageData,
) -> BaseMessage<MessageData> {
    BaseMessage::mk(
        file_name,
        pos,
        LOption::none(),
        false,
        severity,
        false,
        LString::new(""),
        data,
    )
}

/// `stx.getTrailing?.any (·.toString.contains "deprecated_module: ignore")`
fn trailing_ignores_deprecation(stx: &Syntax) -> bool {
    match get_trailing_q(stx).get() {
        Some(t) => {
            let s = rstr::utf8_extract(t.str(), t.start_pos().byte_idx(), t.stop_pos().byte_idx());
            s.as_str().contains("deprecated_module: ignore")
        }
        None => false,
    }
}

/// `$[k%$tk]?` at argument `i` of `stx`: `Some(None)` when absent, `Some(Some(tk))` for a node of
/// kind `kind`, `None` when the syntax does not match.
fn optional_atom(stx: &Syntax, i: usize, kind: &Name) -> Option<Option<Syntax>> {
    let a = get_arg(stx, &nat(i));
    if is_none(&a) {
        return Some(None);
    }
    if !matches_null(a.clone(), &nat(1)) {
        return None;
    }
    let t = get_arg(&a, &nat(0));
    if !is_of_kind(t.clone(), kind) {
        return None;
    }
    Some(Some(get_arg(&t, &nat(0))))
}

/// The parts of `` `(Parser.Module.header| $[module%$moduleTk]? $[prelude%$preludeTk]?
/// $importsStx*) ``: the two optional atoms and the imports.
fn match_header(stx: &Syntax) -> Option<(Option<Syntax>, Option<Syntax>, LArray<Syntax>)> {
    if !is_of_kind(stx.clone(), HEADER.get()) {
        return None;
    }
    let module_tk = optional_atom(stx, 0, MODULE_TK.get())?;
    let prelude_tk = optional_atom(stx, 1, PRELUDE.get())?;
    let imports = get_args(&get_arg(stx, &nat(2)));
    Some((module_tk, prelude_tk, imports))
}

/// The parts of `` `(Parser.Module.import| $[public%$publicTk]? $[meta%$metaTk]? import
/// $[all%$allTk]? $n) ``: the three optional atoms and the module identifier.
type ImportParts = (Option<Syntax>, Option<Syntax>, Option<Syntax>, Syntax);

fn match_import(stx: &Syntax) -> Option<ImportParts> {
    if !is_of_kind(stx.clone(), IMPORT.get()) {
        return None;
    }
    let public_tk = optional_atom(stx, 0, PUBLIC.get())?;
    let meta_tk = optional_atom(stx, 1, META.get())?;
    let all_tk = optional_atom(stx, 3, ALL.get())?;
    if !matches_null(get_arg(stx, &nat(5)), &nat(0)) {
        return None;
    }
    Some((public_tk, meta_tk, all_tk, get_arg(stx, &nat(4))))
}

/// `unreachable!` in `HeaderSyntax.imports`, at Lean's line and column, with the default `d`.
fn unreachable<T: Value>(line: u64, col: u64, d: T) -> T {
    let msg = mk_panic_message_with_decl(
        &LString::new("Lean.Elab.Import"),
        &LString::new("Lean.Elab.HeaderSyntax.imports"),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new("unreachable code has been reached"),
    );
    panic_core(&Inhabited::mk(d), msg)
}

/// `HeaderSyntax.startPos header := header.raw.getPos?.getD 0`
pub fn header_start_pos(header: &TSyntax) -> PosRaw {
    match syntax_get_pos_q(header.raw(), false).get() {
        Some(p) => p.clone(),
        None => PosRaw::mk(nat(0)),
    }
}

/// `HeaderSyntax.isModule header := !header.raw[0].isNone`
pub fn header_is_module(header: &TSyntax) -> bool {
    !is_none(&get_arg(header.raw(), &nat(0)))
}

/// `HeaderSyntax.imports stx includeInit`: `Init` (also as `meta`) unless `prelude` or not
/// `includeInit`, then the imports, exported when `public` or outside the module system.
pub fn header_imports(stx: TSyntax, include_init: bool) -> LArray<Import> {
    let Some((module_tk, prelude_tk, imports_stx)) = match_header(stx.raw()) else {
        return unreachable(42, 9, LArray::new());
    };
    let mut imports = if prelude_tk.is_none() && include_init {
        LArray::new()
            .push(Import::mk(INIT.get().clone(), false, true, false))
            .push(Import::mk(INIT.get().clone(), false, true, true))
    } else {
        LArray::new()
    };
    for imp in imports_stx.iter() {
        let i = match match_import(imp) {
            Some((public_tk, meta_tk, all_tk, n)) => Import::mk(
                get_id(TSyntax::cast_ref(n.as_obj())),
                all_tk.is_some(),
                public_tk.is_some() || module_tk.is_none(),
                meta_tk.is_some(),
            ),
            None => unreachable(41, 13, default_import()),
        };
        imports = imports.push(i);
    }
    imports
}

/// `instance : Inhabited Import` (derived): the structure's defaults (`isExported := true`).
fn default_import() -> Import {
    Import::mk(Name::anonymous(), false, true, false)
}

/// `HeaderSyntax.toModuleHeader stx := { isModule := stx.isModule, imports := stx.imports }`
pub fn header_to_module_header(stx: TSyntax) -> ModuleHeader {
    let is_module = header_is_module(&stx);
    ModuleHeader::mk(header_imports(stx, true), is_module)
}

/// `headerToImports := @HeaderSyntax.imports`
pub fn header_to_imports(stx: TSyntax, include_init: bool) -> LArray<Import> {
    header_imports(stx, include_init)
}

type NameSet = TreeSet<Name>;

/// `checkDeprecatedImports env imports opts inputCtx startPos messages headerStx?
/// origHeaderStx?`: a warning for each import of a deprecated module, unless the linter is off,
/// the `module` keyword says `-- deprecated_module: ignore` (all) or the import does (that one).
#[allow(clippy::too_many_arguments)]
pub fn check_deprecated_imports(
    env: &LeanEnvironment,
    imports: &LArray<Import>,
    opts: Options,
    input_ctx: InputContext,
    start_pos: PosRaw,
    messages: MessageLog,
    header_stx: LOption<TSyntax>,
    orig_header_stx: LOption<TSyntax>,
) -> MessageLog {
    let mut opts = opts;
    let mut ignore: NameSet = empty_tree();
    // `NameMap String.Pos.Raw`
    let mut positions: Obj = empty_tree();
    let header = orig_header_stx.get().or(header_stx.get()).cloned();
    if let Some((module_tk, _, imports_stx)) = header.as_ref().and_then(|h| match_header(h.raw())) {
        if module_tk.as_ref().is_some_and(trailing_ignores_deprecation) {
            opts = set_bool(opts, LINTER_DEPRECATED_MODULE.get().name().clone(), false);
        }
        for imp in imports_stx.iter() {
            let Some((_, _, _, n)) = match_import(imp) else {
                continue;
            };
            let n = TSyntax::cast_ref(n.as_obj());
            if trailing_ignores_deprecation(imp) {
                ignore = name_set_insert(ignore, get_id(n));
            }
            if let Some(pos) = syntax_get_pos_q(imp, false).get() {
                positions = name_map_insert(positions, get_id(n), pos.clone()).into_obj();
            }
        }
    }
    let linter = LINTER_DEPRECATED_MODULE.get();
    if !options_get_bool(&opts, linter.name(), linter.def_value().view()) {
        return messages;
    }
    let mut messages = messages;
    for imp in imports.iter() {
        let module = imp.module();
        if name_set_contains(&ignore, module) {
            continue;
        }
        let Some(idx) = get_module_idx_q(env, module).get().cloned() else {
            continue;
        };
        let Some(entry) = get_deprecated_module_by_idx_q(env, &idx).get().cloned() else {
            continue;
        };
        let pos = match name_map_find_q::<PosRaw>(&positions, module).get() {
            Some(p) => p.clone(),
            None => start_pos.clone(),
        };
        let pos = to_position(input_ctx.file_map().clone(), &pos);
        let warning = format_deprecated_module_warning(env, &idx, module.clone(), entry);
        let data =
            MessageData::tagged(DEPRECATED_MODULE_EXT.get().clone(), string_message(warning));
        let msg = message(
            input_ctx.file_name().clone(),
            pos,
            MessageSeverity::Warning,
            data,
        );
        messages = message_log_add(msg, messages);
    }
    messages
}

/// `osForbiddenChars` (private in Lean)
const OS_FORBIDDEN_CHARS: [char; 7] = ['<', '>', '"', '|', '?', '*', '!'];

/// `osForbiddenNames` (private in Lean)
const OS_FORBIDDEN_NAMES: [&str; 28] = [
    "CON", "PRN", "AUX", "NUL", "COM1", "COM2", "COM3", "COM4", "COM5", "COM6", "COM7", "COM8",
    "COM9", "COM¹", "COM²", "COM³", "LPT1", "LPT2", "LPT3", "LPT4", "LPT5", "LPT6", "LPT7", "LPT8",
    "LPT9", "LPT¹", "LPT²", "LPT³",
];

/// `osForbiddenChars : Array Char` (private in Lean)
pub fn os_forbidden_chars() -> LArray<Boxed<u32>> {
    LArray::from_vec(
        OS_FORBIDDEN_CHARS
            .iter()
            .map(|c| Boxed::new(*c as u32))
            .collect(),
    )
}

/// `osForbiddenNames : Array String` (private in Lean)
pub fn os_forbidden_names() -> LArray<LString> {
    LArray::from_vec(OS_FORBIDDEN_NAMES.iter().map(|s| LString::new(s)).collect())
}

/// `checkComponentPortability comp` (private in Lean): why a module name component is not a
/// portable file name, if it is not.
pub fn check_component_portability(comp: LString) -> LOption<LString> {
    let s = comp.as_str();
    // `comp.toUpper`: `Char.toUpper` changes ASCII letters only.
    let upper = s.to_ascii_uppercase();
    if OS_FORBIDDEN_NAMES.contains(&upper.as_str()) {
        return LOption::some(LString::new(&format!(
            "'{s}' is a reserved file name on some operating systems"
        )));
    }
    match OS_FORBIDDEN_CHARS.iter().find(|c| s.contains(**c)) {
        Some(c) => LOption::some(LString::new(&format!(
            "contains character '{c}' which is forbidden on some operating systems"
        ))),
        None => LOption::none(),
    }
}

/// `checkModuleNamePortability.go` (private in Lean): an error for each component of `name`, from
/// the last, that is not portable.
pub fn check_module_name_portability_go(
    main_module: Name,
    input_ctx: InputContext,
    start_pos: &PosRaw,
    name: Name,
    messages: MessageLog,
) -> MessageLog {
    let (mut name, mut messages) = (name, messages);
    loop {
        let parent = match name.view() {
            NameView::Anonymous => return messages,
            NameView::Str { pre, str } => {
                if let Some(reason) = check_component_portability(str.clone()).get() {
                    let text = format!(
                        "module name '{}' is not portable: {}",
                        name_to_string(main_module.clone(), true).as_str(),
                        reason.as_str()
                    );
                    let msg = message(
                        input_ctx.file_name().clone(),
                        to_position(input_ctx.file_map().clone(), start_pos),
                        MessageSeverity::Error,
                        string_message(LString::new(&text)),
                    );
                    messages = message_log_add(msg, messages);
                }
                pre.clone()
            }
            NameView::Num { pre, .. } => pre.clone(),
            _ => unreachable!("a name is anonymous, a string or a number"),
        };
        name = parent;
    }
}

/// `checkModuleNamePortability mainModule inputCtx startPos messages`
pub fn check_module_name_portability(
    main_module: Name,
    input_ctx: InputContext,
    start_pos: &PosRaw,
    messages: MessageLog,
) -> MessageLog {
    check_module_name_portability_go(
        main_module.clone(),
        input_ctx,
        start_pos,
        main_module,
        messages,
    )
}

/// `processHeaderCore startPos imports isModule opts messages inputCtx trustLevel plugins leakEnv
/// mainModule package? arts headerStx? origHeaderStx?`: the imported environment (an empty one,
/// with an error, when importing fails) and the header's messages.
#[allow(clippy::too_many_arguments)]
pub fn process_header_core(
    start_pos: PosRaw,
    imports: LArray<Import>,
    is_module: bool,
    opts: Options,
    messages: MessageLog,
    input_ctx: InputContext,
    trust_level: u32,
    plugins: LArray<Plugin>,
    leak_env: bool,
    main_module: Name,
    package: LOption<LString>,
    arts: Obj,
    header_stx: LOption<TSyntax>,
    orig_header_stx: LOption<TSyntax>,
) -> Result<Prod<LeanEnvironment, MessageLog>, IoError> {
    // `OLeanLevel`: `.exported`, `.server`, `.private`
    let level = if is_module {
        let in_server = IN_SERVER.get();
        if options_get_bool(&opts, in_server.name(), in_server.def_value().view()) {
            1
        } else {
            0
        }
    } else {
        2
    };
    let imported = import_modules_with_image(
        imports.clone(),
        opts.clone(),
        trust_level,
        plugins,
        leak_env,
        level,
        arts,
    );
    let (env, messages) = match imported {
        Ok(env) => (env, messages),
        Err(e) => {
            let env = mk_empty_environment(0)?;
            let pos = to_position(input_ctx.file_map().clone(), &start_pos);
            let msg = message(
                input_ctx.file_name().clone(),
                pos,
                MessageSeverity::Error,
                string_message(io_error_to_string(e)),
            );
            (env, message_log_add(msg, messages))
        }
    };
    let env = set_module_package(package, set_main_module(env, main_module.clone()));
    let messages = check_deprecated_imports(
        &env,
        &imports,
        opts,
        input_ctx.clone(),
        start_pos.clone(),
        messages,
        header_stx,
        orig_header_stx,
    );
    let messages = check_module_name_portability(main_module, input_ctx, &start_pos, messages);
    Ok(Prod::new(env, messages))
}

/// `processHeader header opts messages inputCtx trustLevel plugins leakEnv mainModule`
#[allow(clippy::too_many_arguments)]
pub fn process_header(
    header: TSyntax,
    opts: Options,
    messages: MessageLog,
    input_ctx: InputContext,
    trust_level: u32,
    plugins: LArray<Plugin>,
    leak_env: bool,
    main_module: Name,
) -> Result<Prod<LeanEnvironment, MessageLog>, IoError> {
    let start_pos = header_start_pos(&header);
    let imports = header_imports(header.clone(), true);
    let is_module = header_is_module(&header);
    process_header_core(
        start_pos,
        imports,
        is_module,
        opts,
        messages,
        input_ctx,
        trust_level,
        plugins,
        leak_env,
        main_module,
        LOption::none(),
        empty_tree(),
        LOption::some(header),
        LOption::none(),
    )
}

/// `parseImports input fileName?`: the header's imports, the position after it and the parser's
/// messages.
pub fn parse_imports(
    input: LString,
    file_name: LOption<LString>,
) -> Result<
    Prod<LArray<Import>, Prod<lean_types::lean::data::position::Position, MessageLog>>,
    IoError,
> {
    let file_name = match file_name.get() {
        Some(f) => f.clone(),
        None => LString::new("<input>"),
    };
    let end_pos = PosRaw::mk(Nat::from_u64(input.as_bytes().len() as u64));
    let input_ctx = mk_input_context(input, file_name, true, end_pos);
    let r = parse_header(input_ctx.clone())?;
    let (header, rest) = (r.fst(), r.snd());
    let (parser_state, messages) = (rest.fst(), rest.snd());
    let imports = header_imports(header.clone(), true);
    let pos = to_position(input_ctx.file_map().clone(), parser_state.pos());
    Ok(Prod::new(imports, Prod::new(pos, messages.clone())))
}

/// `printImports input fileName?`: each import's .olean file, one per line.
pub fn print_imports(input: LString, file_name: LOption<LString>) -> Result<Obj, IoError> {
    let deps = parse_imports(input, file_name)?;
    for dep in deps.fst().iter() {
        let fname = find_o_lean(dep.module().clone())?;
        crate::parse_imports_fast::println(fname.to_string().clone())?;
    }
    Ok(Obj::boxed(0))
}

/// `printImportSrcs input fileName?`: each import's source file, one per line.
pub fn print_import_srcs(input: LString, file_name: LOption<LString>) -> Result<Obj, IoError> {
    let sp = get_src_search_path()?;
    let deps = parse_imports(input, file_name)?;
    for dep in deps.fst().iter() {
        let fname = find_lean(sp.clone(), dep.module().clone())?;
        crate::parse_imports_fast::println(fname.to_string().clone())?;
    }
    Ok(Obj::boxed(0))
}
