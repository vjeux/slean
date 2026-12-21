//! Port of Lake's `Lake.Load.Lean.Elab` (`src/lake/Lake/Load/Lean/Elab.lean`): the import cache
//! of configuration headers (`importModulesUsingCache`), the elaboration of a configuration file
//! (`elabConfigFile`), the import of its `.olean` on top of the cached imports
//! (`importConfigFileCore`), and `importConfigFile`, which imports the `.olean` when its trace
//! matches and otherwise elaborates the configuration and saves the `.olean` and its trace, under
//! file locks, with `processHeader` (the header's imports, or an empty environment and an error
//! message). Lake code is not under a heartbeat budget.
//!
//! The cache: the original keeps a `HashMap (Array Import) Environment` in a private `IO.Ref` that
//! only `importModulesUsingCache` reads; the port keeps an array of (imports, environment) pairs in
//! the same reference (a process runs either the port or the original), compared with `Import`'s
//! derived equality (module, importAll, isExported, isMeta).
//!
//! Layouts: `LoadConfig` (see [`crate::load::resolve`]): lakeEnv 0, pkgIdx 3, pkgName 4, pkgDir 6,
//! configFile 8, lakeOpts 12, leanOpts 13, reconfigure the first scalar byte; `Import`: module, then
//! the bytes importAll, isExported, isMeta; `ConfigTrace`: idx, name, platform, leanHash, options,
//! then the scalar configHash; `Hash` is a boxed `UInt64`; `IO.Error`: 0 `alreadyExists`, 11
//! `noFileOrDirectory`; `IO.FS.Mode`: 0 read, 1 write, 2 writeNew, 3 readWrite; `OLeanLevel`: 2
//! `private`; an `Except`: 0 `error`, 1 `ok`.

#![forbid(unsafe_code)]

use crate::load::resolve::join_rel;
use crate::util::elog::{Failed, Log};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::containers::OptionApi;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};

lean_obj::import! {
    /// `ST.Ref.get`
    fn st_ref_get(r: &Obj) -> Obj = "lean_st_ref_get";
    /// `ST.Ref.set` (`lean_st_ref_set` is inline in lean.h: swap, dropping the old value)
    fn st_ref_swap(r: &Obj, a: Obj) -> Obj = "lean_st_ref_swap";
    /// `Lean.Name.beq`
    fn name_eq(a: &Obj, b: &Obj) -> u8 = "lean_name_eq";
    /// `Lean.enableInitializersExecution` (`@[export lean_enable_initializer_execution]`)
    fn enable_initializers_execution() -> Obj = "lean_enable_initializer_execution";
    /// `Lean.importModules`
    fn import_modules(imports: Obj, opts: Obj, trust: u32, plugins: Obj, leak_env: u8, load_exts: u8, level: u8, arts: Obj) -> Result<Obj, IoError> = "l_Lean_importModules";
    /// `System.FilePath.fileName`
    fn file_name(p: FilePath) -> Obj = "l_System_FilePath_fileName";
    /// `System.FilePath.withExtension`
    fn with_extension(p: FilePath, ext: &LString) -> FilePath = "l_System_FilePath_withExtension";
    /// `Lake.LoadConfig.configDir`
    fn config_dir(cfg: Obj) -> FilePath = "l_Lake_LoadConfig_configDir";
    /// `Lake.LoadConfig.lakeDir`
    fn lake_dir(cfg: Obj) -> FilePath = "l_Lake_LoadConfig_lakeDir";
    /// `IO.FS.createDirAll`
    fn create_dir_all(p: FilePath) -> Result<Obj, IoError> = "l_IO_FS_createDirAll";
    /// `System.FilePath.pathExists`
    fn path_exists(p: &FilePath) -> u8 = "l_System_FilePath_pathExists";
    /// `Lake.computeTextFileHash`
    fn compute_text_file_hash(p: &FilePath) -> Result<Obj, IoError> = "l_Lake_computeTextFileHash";
    /// `Lake.Env.leanGithash`
    fn lean_githash(env: &Obj) -> LString = "l_Lake_Env_leanGithash";
    /// `ConfigTrace`'s derived `toJson` (private)
    fn trace_to_json(t: Obj) -> Obj = "l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson";
    /// `ConfigTrace`'s derived `fromJson?` (private)
    fn trace_from_json(j: Obj) -> Obj = "l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson";
    /// `Lean.Json.pretty`
    fn json_pretty(j: Obj, width: &Obj) -> LString = "l_Lean_Json_pretty";
    /// `Lean.Json.parse`
    fn json_parse(s: LString) -> Obj = "l_Lean_Json_parse";
    /// `Lake.JsonObject.fromJson?`
    fn json_object_from_json(j: Obj) -> Obj = "l_Lake_JsonObject_fromJson_x3f";
    /// `Lake.JsonObject.get`
    fn json_object_get(erased: Obj, inst: Obj, obj: &Obj, prop: LString) -> Obj = "l_Lake_JsonObject_get";
    /// `Lean.instFromJsonNameMap`
    fn inst_from_json_name_map(erased: Obj, inst: Obj) -> Obj = "l_Lean_instFromJsonNameMap";
    /// `Lean.Elab.headerToImports`
    fn header_to_imports(header: Obj, include_init: u8) -> Obj = "l_Lean_Elab_headerToImports";
    /// `Lean.Syntax.getPos?`
    fn syntax_get_pos(stx: &Obj, canonical_only: u8) -> Obj = "l_Lean_Syntax_getPos_x3f";
    /// `Lean.FileMap.toPosition`
    fn file_map_to_position(fmap: Obj, pos: &Obj) -> Obj = "l_Lean_FileMap_toPosition";
    /// `Lean.MessageData.ofFormat`
    fn message_data_of_format(f: Obj) -> Obj = "l_Lean_MessageData_ofFormat";
    /// `Lean.MessageLog.add`
    fn message_log_add(msg: Obj, log: Obj) -> Obj = "l_Lean_MessageLog_add";
    /// `Lean.mkEmptyEnvironment`
    fn mk_empty_environment(trust_level: u32) -> Result<Obj, IoError> = "l_Lean_mkEmptyEnvironment";
    /// `IO.FS.readFile`
    fn read_file(p: &FilePath) -> Result<LString, IoError> = "l_IO_FS_readFile";
    /// `Lean.Parser.mkInputContext`
    fn mk_input_context(input: LString, file_name: LString, normalize: u8, end_pos: Obj, valid: Obj) -> Obj = "l_Lean_Parser_mkInputContext";
    /// `Lean.Environment.setMainModule`
    fn set_main_module(env: Obj, name: Obj) -> Obj = "l_Lean_Environment_setMainModule";
    /// `Lean.EnvExtension.setState`
    fn env_ext_set_state(erased: Obj, ext: Obj, env: Obj, s: Obj, async_mode: &Obj, write_log: Obj) -> Obj = "l_Lean_EnvExtension_setState";
    /// `Lean.Elab.Command.mkState`
    fn mk_command_state(env: Obj, messages: Obj, opts: Obj) -> Obj = "l_Lean_Elab_Command_mkState";
    /// `Lean.Elab.IO.processCommands`
    fn process_commands(input_ctx: Obj, parser_state: Obj, command_state: Obj) -> Result<Obj, IoError> = "l_Lean_Elab_IO_processCommands";
    /// `Lean.PersistentArray.toArray`
    fn persistent_array_to_array(erased: Obj, a: &Obj) -> LArray<Obj> = "l_Lean_PersistentArray_toArray";
    /// `Lake.LogEntry.ofMessage` (BaseIO)
    fn log_entry_of_message(msg: Obj) -> Obj = "l_Lake_LogEntry_ofMessage";
    /// `Lean.MessageLog.hasErrors`
    fn message_log_has_errors(log: &Obj) -> u8 = "l_Lean_MessageLog_hasErrors";
    /// `Lean.readModuleData` (the data and its compacted region)
    fn read_module_data(path: &FilePath) -> Result<Obj, IoError> = "l_Lean_readModuleData";
    /// `Lake.addToEnv`
    fn add_to_env(env: Obj, info: Obj) -> Obj = "lake_environment_add";
    /// `Lean.NameSet.contains`
    fn name_set_contains(s: &Obj, n: &Obj) -> u8 = "l_Lean_NameSet_contains";
    /// `Lean.PersistentEnvExtension.addEntry`
    fn persistent_add_entry(a: Obj, b: Obj, c: Obj, ext: Obj, env: Obj, entry: Obj, async_mode: &Obj, async_decl: Obj, write_log: Obj) -> Obj = "l_Lean_PersistentEnvExtension_addEntry";
    /// `Lean.writeModule`
    fn write_module(env: Obj, path: FilePath, write_ir: u8) -> Result<Obj, IoError> = "l_Lean_writeModule";
}

lean_obj::global! {
    pub static IMPORT_ENV_CACHE: Obj = "l___private_Lake_Load_Lean_Elab_0__Lake_importEnvCache";
    pub static PLATFORM_TARGET: LString = "l_System_Platform_target";
    pub static INST_FROM_JSON_STRING: Obj = "l_Lean_instFromJsonString";
    pub static CONFIG_MODULE_NAME: Obj = "l_Lake_configModuleName";
    pub static NAME_EXT: Obj = "l_Lake_nameExt";
    pub static DIR_EXT: Obj = "l_Lake_dirExt";
    pub static OPTS_EXT: Obj = "l_Lake_optsExt";
    pub static LAKE_EXTS: Obj = "l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts";
    pub static PERSISTENT_ENV_EXTENSIONS_REF: Obj = "l_Lean_persistentEnvExtensionsRef";
}

lean_obj::import! {
    fn st_mk_ref_cache(a: Obj) -> Obj = "lean_st_mk_ref";
}

/// `builtin_initialize importEnvCache : IO.Ref (Std.HashMap (Array Import) Environment) ←
/// IO.mkRef {}` (`Lake/Load/Lean/Elab.lean`): its `initFn`, an empty map (`emptyWithCapacity 8`)
/// in a new reference. The all-Rust binary has no compiled initializer to resolve it from.
#[lean_obj::lean_export(
    "_private.Lake.Load.Lean.Elab.0.Lake.initFn._@.Lake.Load.Lean.Elab.851604885._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_import_env_cache() -> Result<Obj, IoError> {
    Ok(st_mk_ref_cache(slean_rt::containers::hash_map::raw::empty(
        8,
    )))
}

/// `Lake.processHeader header opts inputCtx` on `messages`: the header's imports through the
/// cache; when importing fails, an empty environment and the error as a message at the header.
fn process_header(
    header: Obj,
    opts: Obj,
    input_ctx: &Obj,
    messages: Obj,
) -> Result<(Obj, Obj), IoError> {
    let imports = header_to_imports(header.clone(), 1);
    match import_modules_using_cache_obj(imports, opts, 1024) {
        Ok(env) => Ok((env, messages)),
        Err(e) => {
            let pos = syntax_get_pos(&header, 0);
            let pos = lean_types::Option::<Obj>::cast_ref(&pos)
                .get()
                .cloned()
                .unwrap_or_else(|| Obj::boxed(0));
            let pos = file_map_to_position(field(input_ctx, 2).clone(), &pos);
            // `data := toString e` (`Coe String MessageData`: `ofFormat (Format.text s)`).
            let text = slean_init::system::init::system::io_error::to_string(e);
            let data = message_data_of_format(Obj::new_ctor(3, [text.into_obj()], 0).finish());
            // `{ fileName, data, pos }`: no end position, severity `error`, no caption.
            let msg = Obj::new_ctor(
                0,
                [
                    field(input_ctx, 1).clone(),
                    pos,
                    Obj::boxed(0),
                    LString::new("").into_obj(),
                    data,
                ],
                3,
            )
            .u8(0, 0)
            .u8(1, 2)
            .u8(2, 0)
            .finish();
            let messages = message_log_add(msg, messages);
            Ok((mk_empty_environment(0)?, messages))
        }
    }
}

/// `Lake.elabConfigFile pkgIdx pkgName pkgDir lakeOpts leanOpts configFile`: the configuration
/// file parsed and elaborated with Lake's extensions set for its package; its messages logged.
fn elab_config_file(
    log: &mut Log,
    pkg_idx: Obj,
    pkg_name: Obj,
    pkg_dir: Obj,
    lake_opts: Obj,
    lean_opts: Obj,
    config_file: &FilePath,
) -> Result<(Obj, Vec<(u8, String)>), Failed> {
    let input = log.io(read_file(config_file))?;
    let end_pos = Nat::from_u64(input.as_str().len() as u64).into_obj();
    let file_name = config_file.to_string().clone();
    let input_ctx = mk_input_context(input, file_name, 1, end_pos, Obj::boxed(0));
    let parsed = log.io(parse_header(input_ctx.clone(), Obj::boxed(0)))?;
    let (header, rest) = (field(&parsed, 0).clone(), field(&parsed, 1));
    let (parser_state, messages) = (field(rest, 0).clone(), field(rest, 1).clone());
    let (env, messages) = log.io(process_header(
        header,
        lean_opts.clone(),
        &input_ctx,
        messages,
    ))?;
    let env = set_main_module(env, CONFIG_MODULE_NAME.get().clone());
    // `ext.setState env s`, with the extension's own asynchronous mode and no write log.
    let set_state = |ext: &Obj, env: Obj, s: Obj| {
        let async_mode = field(ext, 2).clone();
        env_ext_set_state(
            Obj::boxed(0),
            ext.clone(),
            env,
            s,
            &async_mode,
            Obj::boxed(0),
        )
    };
    let some = |o: Obj| lean_types::Option::some(o).into_obj();
    let env = set_state(
        NAME_EXT.get(),
        env,
        Obj::new_ctor(0, [pkg_idx, pkg_name], 0).finish(),
    );
    let env = set_state(DIR_EXT.get(), env, some(pkg_dir));
    let env = set_state(OPTS_EXT.get(), env, some(lake_opts));
    let command_state = mk_command_state(env, messages, lean_opts);
    let s = log.io(process_commands(input_ctx, parser_state, command_state))?;
    let cs = field(&s, 0);
    let messages = field(cs, 1);
    // `messages.forM (logMessage ·)`: the unreported messages, the silent ones skipped.
    let mut logged = Vec::new();
    let file = path_str(config_file);
    for msg in persistent_array_to_array(Obj::boxed(0), field(messages, 1)).iter() {
        if msg.ctor().expect("a Message").u8(2) == 0 {
            let entry = log_entry_of_message(msg.clone());
            if let Some(e) = entry.ctor() {
                let text = LString::cast_ref(e.field(0)).as_str();
                logged.push((e.u8(0), text.replace(&file, shared::FILE)));
            }
            log.push_entry(entry);
        }
    }
    if message_log_has_errors(messages) != 0 {
        return Err(log.error(&format!(
            "{}: package configuration has errors",
            path_str(config_file)
        )));
    }
    Ok((field(cs, 0).clone(), logged))
}

/// `Lake.importConfigFileCore olean leanOpts`: the configuration's imports (through the cache)
/// with the `.olean`'s constants and its entries of Lake's extensions added on top.
fn import_config_file_core(olean: &FilePath, lean_opts: Obj) -> Result<Obj, IoError> {
    let r = read_module_data(olean)?;
    let module = field(&r, 0).clone();
    let m = module.ctor().expect("a ModuleData");
    let imports = m.field(0).clone();
    let mut env = import_modules_using_cache_obj(imports, lean_opts, 1024)?;
    for info in LArray::<Obj>::cast_ref(m.field(2)).iter() {
        env = add_to_env(env, info.clone());
    }
    let descrs = st_ref_get(PERSISTENT_ENV_EXTENSIONS_REF.get());
    let descrs = LArray::<Obj>::cast_ref(&descrs);
    for pair in LArray::<Obj>::cast_ref(m.field(4)).iter() {
        let (ext_name, entries) = (field(pair, 0), field(pair, 1));
        if name_set_contains(LAKE_EXTS.get(), ext_name) == 0 {
            continue;
        }
        // `mkExtNameMap 0`: the last extension of that name.
        let Some(ext) = descrs
            .iter()
            .filter(|d| name_eq(field(d, 1), ext_name) != 0)
            .last()
        else {
            continue;
        };
        for entry in LArray::<Obj>::cast_ref(entries).iter() {
            // `ext.addEntry env entry (asyncMode := .sync)`.
            env = persistent_add_entry(
                Obj::boxed(0),
                Obj::boxed(0),
                Obj::boxed(0),
                ext.clone(),
                env,
                entry.clone(),
                &Obj::boxed(0),
                Obj::boxed(0),
                Obj::boxed(0),
            );
        }
    }
    Ok(env)
}

const READ: u8 = 0;
const WRITE: u8 = 1;
const WRITE_NEW: u8 = 2;
const READ_WRITE: u8 = 3;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor object").field(i)
}

/// `Import`'s derived `==`.
fn import_eq(a: &Obj, b: &Obj) -> bool {
    let (ca, cb) = (a.ctor().expect("an Import"), b.ctor().expect("an Import"));
    name_eq(ca.field(0), cb.field(0)) != 0 && (0..3).all(|i| ca.u8(i) == cb.u8(i))
}

/// `Array Import`'s derived `==`.
fn imports_eq(a: &Obj, b: &Obj) -> bool {
    let (a, b) = (LArray::<Obj>::cast_ref(a), LArray::<Obj>::cast_ref(b));
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| import_eq(x, y))
}

/// The cached (imports, environment) pairs.
fn cache_entries() -> Vec<Obj> {
    let cache = st_ref_get(IMPORT_ENV_CACHE.get());
    if cache.is_array() {
        LArray::<Obj>::cast_ref(&cache).iter().cloned().collect()
    } else {
        // The original's empty map: no port run stored anything yet.
        vec![]
    }
}

/// `Lake.importModulesUsingCache imports opts trustLevel`: `importModules` (with the environment
/// extensions loaded), or the environment a previous call imported for the same imports.
#[lean_obj::lean_export("Lake.importModulesUsingCache", io, boxed)]
pub fn import_modules_using_cache(
    imports: LArray<lean_types::lean::setup::Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
) -> Result<lean_types::lean::environment::LeanEnvironment, IoError> {
    let env = import_modules_using_cache_obj(imports.into_obj(), opts.into_obj(), trust_level)?;
    Ok(lean_types::lean::environment::LeanEnvironment::from_obj(
        env,
    ))
}

fn import_modules_using_cache_obj(
    imports: Obj,
    opts: Obj,
    trust_level: u32,
) -> Result<Obj, IoError> {
    let imports = LArray::<Obj>::from_obj(imports);
    if let Some(p) = cache_entries()
        .iter()
        .find(|p| imports_eq(field(p, 0), imports.as_obj()))
    {
        return Ok(field(p, 1).clone());
    }
    // spec 031 FR61: Lean's frontend first (spec 031 FR85's deferred initializers).
    crate::lake_main::ensure_frontend();
    enable_initializers_execution();
    // spec 031 FR61: the environment stays in the cache until the process exits, so it is imported
    // persistent (`leakEnv`), through slean's environment loader (spec 011): a configuration's
    // imports (`import Lake`, `lakefile.olean`'s) kept for the process's later ones.
    let env = slean_lean::elab::import::import_modules_persistent(
        LArray::from_obj(imports.clone().into_obj()),
        lean_types::lean::data::options::Options::from_obj(opts),
        trust_level,
    )?
    .into_obj();
    // `importEnvCache.modify (·.insert imports env)`: an equal key's value is replaced.
    let pair = Obj::new_ctor(0, [imports.clone().into_obj(), env.clone()], 0).finish();
    let mut entries = cache_entries();
    match entries
        .iter()
        .position(|p| imports_eq(field(p, 0), imports.as_obj()))
    {
        Some(i) => entries[i] = pair,
        None => entries.push(pair),
    }
    st_ref_swap(IMPORT_ENV_CACHE.get(), LArray::from_vec(entries).into_obj());
    Ok(env)
}

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

fn path_str(p: &FilePath) -> String {
    p.to_string().as_str().to_string()
}

/// `a / b` (Lake's `joinRelative`).
fn join(a: &FilePath, b: &FilePath) -> FilePath {
    path(&join_rel(&path_str(a), &path_str(b)))
}

struct Paths {
    olean: FilePath,
    trace_file: FilePath,
    lock_file: FilePath,
}

/// The `acquireTrace h` of `importConfigFile`: an exclusive lock on the trace, through the lock
/// file; `h` (holding a shared lock) is unlocked either way.
fn acquire_trace(p: &Paths, h: &Obj) -> Result<Obj, IoError> {
    let h_lock = lean_types::externs::init::system::io::mk(&p.lock_file, WRITE)?;
    if lean_types::externs::init::system::io::try_lock(&h_lock, true)? {
        lean_types::externs::init::system::io::unlock(h)?;
        let h = lean_types::externs::init::system::io::mk(&p.trace_file, READ_WRITE)?;
        lean_types::externs::init::system::io::lock(&h, true)?;
        lean_types::externs::init::system::io::unlock(&h_lock)?;
        Ok(h)
    } else {
        lean_types::externs::init::system::io::unlock(h)?;
        Err(IoError::user_error(LString::new(
            "could not acquire an exclusive configuration lock; another process may already be reconfiguring the package",
        )))
    }
}

/// `Lake.importConfigFile cfg`, a `LogIO` computation.
#[lean_obj::lean_export("Lake.importConfigFile", world, boxed)]
pub fn import_config_file(cfg: Obj, log: Obj) -> Obj {
    // spec 031 FR85: elaborating a `lakefile.lean` needs Lean's frontend.
    crate::lake_main::ensure_frontend();
    let mut log = Log::of(log);
    let r = import_config_file_go(&cfg, &mut log);
    log.finish(r)
}

fn import_config_file_go(cfg: &Obj, log: &mut Log) -> Result<Obj, Failed> {
    let c = cfg.ctor().expect("a LoadConfig");
    let config_file = FilePath::cast_ref(c.field(8)).clone();
    let name = file_name(config_file.clone());
    let Some(config_name) = lean_types::Option::<Obj>::cast_ref(&name).get() else {
        return Err(log.error("invalid configuration file name"));
    };
    let config_name = path(LString::cast_ref(config_name).as_str());
    let dir = config_dir(cfg.clone());
    log.io(create_dir_all(dir.clone()))?;
    let with = |ext: &str| {
        join(
            &dir,
            &with_extension(config_name.clone(), &LString::new(ext)),
        )
    };
    let p = Paths {
        olean: with("olean"),
        trace_file: with("olean.trace"),
        lock_file: with("olean.lock"),
    };
    let config_hash = log.io(compute_text_file_hash(&config_file))?;
    let lake_opts = c.field(12).clone();
    if path_exists(&p.trace_file) != 0 {
        let h = log.io(lean_types::externs::init::system::io::mk(
            &p.trace_file,
            READ,
        ))?;
        return validate_trace(cfg, &p, &config_hash, h, log);
    }
    log.io(create_dir_all(lake_dir(cfg.clone())))?;
    match lean_types::externs::init::system::io::mk(&p.trace_file, WRITE_NEW) {
        Ok(h) => {
            log.io(lean_types::externs::init::system::io::lock(&h, true))?;
            elab_config(cfg, &p, &config_hash, &h, lake_opts, log)
        }
        Err(e) if e.as_obj().ctor().is_some_and(|c| c.tag() == 0) => {
            let h = log.io(lean_types::externs::init::system::io::mk(
                &p.trace_file,
                READ,
            ))?;
            validate_trace(cfg, &p, &config_hash, h, log)
        }
        Err(e) => {
            let msg = slean_init::system::init::system::io_error::to_string(e);
            Err(log.error(msg.as_str()))
        }
    }
}

/// The `elabConfig h lakeOpts` of `importConfigFile`: the trace written first (so a failed
/// elaboration reconfigures next time), then the configuration elaborated and its `.olean` saved.
fn elab_config(
    cfg: &Obj,
    p: &Paths,
    config_hash: &Obj,
    h: &Obj,
    lake_opts: Obj,
    log: &mut Log,
) -> Result<Obj, Failed> {
    let c = cfg.ctor().expect("a LoadConfig");
    match lean_types::externs::init::system::io::remove_file(&p.olean) {
        Ok(_) => {}
        Err(e) if e.as_obj().ctor().is_some_and(|c| c.tag() == 11) => {}
        Err(e) => {
            // `errorWithLog do logError (toString e); h.unlock; IO.FS.removeFile traceFile`.
            let ini = log.pos();
            let msg = slean_init::system::init::system::io_error::to_string(e);
            log.push(crate::util::elog::ERROR, msg.as_str());
            log.io(lean_types::externs::init::system::io::unlock(h))?;
            log.io(lean_types::externs::init::system::io::remove_file(
                &p.trace_file,
            ))?;
            return Err(Failed(ini));
        }
    }
    let hash = config_hash.ctor().expect("a boxed UInt64").u64(0);
    let trace = Obj::new_ctor(
        0,
        [
            c.field(3).clone(),
            c.field(4).clone(),
            PLATFORM_TARGET.get().clone().into_obj(),
            lean_githash(c.field(0)).into_obj(),
            lake_opts.clone(),
        ],
        8,
    )
    .u64(0, hash)
    .finish();
    let text = json_pretty(trace_to_json(trace), &Obj::boxed(80));
    // spec 031 FR120: the configuration as another workspace elaborated it with this trace.
    let shared = shared::place(text.as_str(), c.field(6), FilePath::cast_ref(c.field(8)));
    log.io(slean_init::system::init::system::io::handle_put_str_ln(
        h, text,
    ))?;
    log.io(lean_types::externs::init::system::io::flush(h))?;
    log.io(lean_types::externs::init::system::io::truncate(h))?;
    let reconfigure = c.u8(0) != 0;
    if let Some(s) = shared.as_ref().filter(|_| !reconfigure)
        && let Some(logged) = s.take(std::path::Path::new(&path_str(&p.olean)))
    {
        let file = path_str(FilePath::cast_ref(c.field(8)));
        for (level, message) in &logged {
            log.push(*level, &message.replace(shared::FILE, &file));
        }
        let env = log.io(import_config_file_core(&p.olean, c.field(13).clone()))?;
        log.io(lean_types::externs::init::system::io::unlock(h))?;
        return Ok(env);
    }
    let (env, logged) = elab_config_file(
        log,
        c.field(3).clone(),
        c.field(4).clone(),
        c.field(6).clone(),
        lake_opts,
        c.field(13).clone(),
        FilePath::cast_ref(c.field(8)),
    )?;
    log.io(write_module(env.clone(), p.olean.clone(), 1))?;
    if let Some(s) = shared {
        s.keep(std::path::Path::new(&path_str(&p.olean)), &logged);
    }
    log.io(lean_types::externs::init::system::io::unlock(h))?;
    Ok(env)
}

/// spec 031 FR120: package configurations elaborated once for every workspace: the `.olean` a
/// configuration file elaborated into and the messages its elaboration logged, kept in slean's
/// cache `lake-config` under the configuration's trace (`Lake.importConfigFile`'s: the file's
/// hash, the package's index and name, the platform, Lean's hash, the Lake options), the slean
/// build (its executable's size, modification time and inode), and, for a file that names
/// `__dir__`, the package's directory: what Lake's own `.olean` beside a workspace assumes, for
/// every workspace.
mod shared {
    use lean_obj::{LString, Obj, Value};
    use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
    use std::path::{Path, PathBuf};

    /// The configuration file's path in the messages kept, which name the file they are about.
    pub(super) const FILE: &str = "\u{0}configuration file\u{0}";

    /// A configuration's place in the cache: its `.olean` and its messages.
    pub(super) struct Place {
        olean: PathBuf,
        log: PathBuf,
    }

    /// The place of the configuration `config_file` (of the package in `pkg_dir`) elaborated with
    /// the trace `trace`; `None` without a cache or an executable.
    pub(super) fn place(trace: &str, pkg_dir: &Obj, config_file: &FilePath) -> Option<Place> {
        let dir = slean_base::cache_dir("lake-config")?;
        let exe = std::fs::metadata(std::env::current_exe().ok()?).ok()?;
        let mut h = blake3::Hasher::new();
        h.update(b"slean lake configuration 1\n");
        h.update(trace.as_bytes());
        h.update(&exe.len().to_le_bytes());
        if let Ok(m) = exe.modified()
            && let Ok(d) = m.duration_since(std::time::UNIX_EPOCH)
        {
            h.update(&d.as_nanos().to_le_bytes());
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            h.update(&exe.ino().to_le_bytes());
        }
        let text = std::fs::read_to_string(config_file.to_string().as_str()).ok()?;
        if text.contains("__dir__") {
            h.update(b"\0");
            h.update(LString::cast_ref(pkg_dir).as_str().as_bytes());
        }
        let key: String = h.finalize().as_bytes()[..16]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        Some(Place {
            olean: dir.join(format!("{key}.olean")),
            log: dir.join(format!("{key}.log.json")),
        })
    }

    impl Place {
        /// The kept `.olean` copied to `olean`, and the messages its elaboration logged; `None`
        /// when none is kept (or it cannot be put there). A copy of its own, written now, as
        /// Lake's own `.olean` is: a link would keep the kept file's modification time, so that
        /// the workspace's file read as older than the run that put it there (the oracle's
        /// build-output comparison took such configurations for files only the reference wrote).
        pub(super) fn take(&self, olean: &Path) -> Option<Vec<(u8, String)>> {
            let logged: Vec<(u8, String)> =
                serde_json::from_slice(&std::fs::read(&self.log).ok()?).ok()?;
            let _ = std::fs::remove_file(olean);
            std::fs::copy(&self.olean, olean).is_ok().then_some(logged)
        }

        /// Keeps `olean`, just written, and the messages `logged`: the `.olean` first, each under
        /// a temporary name renamed into place, so that a configuration is taken only whole.
        pub(super) fn keep(&self, olean: &Path, logged: &[(u8, String)]) {
            let Some(dir) = self.olean.parent() else {
                return;
            };
            if std::fs::create_dir_all(dir).is_err() {
                return;
            }
            let part = |p: &Path| p.with_extension(format!("{}.part", std::process::id()));
            let (o, l) = (part(&self.olean), part(&self.log));
            let kept = (std::fs::hard_link(olean, &o).is_ok() || std::fs::copy(olean, &o).is_ok())
                && std::fs::rename(&o, &self.olean).is_ok()
                && serde_json::to_vec(logged)
                    .ok()
                    .is_some_and(|b| std::fs::write(&l, b).is_ok())
                && std::fs::rename(&l, &self.log).is_ok();
            if !kept {
                let _ = std::fs::remove_file(&o);
                let _ = std::fs::remove_file(&l);
            }
        }
    }
}

/// The `validateTrace h` of `importConfigFile`: the `.olean` imported when the trace matches the
/// configuration, its package and the toolchain; otherwise reconfigured (with the trace's Lake
/// options, when it still has them).
fn validate_trace(
    cfg: &Obj,
    p: &Paths,
    config_hash: &Obj,
    h: Obj,
    log: &mut Log,
) -> Result<Obj, Failed> {
    let c = cfg.ctor().expect("a LoadConfig");
    let lake_opts = c.field(12).clone();
    let reconfigure = c.u8(0) != 0;
    let elab_with = |log: &mut Log, opts: Obj| -> Result<Obj, Failed> {
        let h2 = log.io(acquire_trace(p, &h))?;
        elab_config(cfg, p, config_hash, &h2, opts, log)
    };
    if reconfigure {
        return elab_with(log, lake_opts);
    }
    log.io(lean_types::externs::init::system::io::lock(&h, false))?;
    let contents = log.io(slean_init::system::init::system::io::handle_read_to_end(&h))?;
    let parsed = json_parse(contents);
    let pc = parsed.ctor().expect("an Except");
    if pc.tag() != 1 {
        return elab_with(log, lake_opts);
    }
    let json = pc.field(0).clone();
    let tr = trace_from_json(json.clone());
    let tc = tr.ctor().expect("an Except");
    if tc.tag() == 1 {
        let trace = tc.field(0).clone();
        let t = trace.ctor().expect("a ConfigTrace");
        let hash = config_hash.ctor().expect("a boxed UInt64").u64(0);
        let up_to_date = path_exists(&p.olean) != 0
            && Nat::cast_ref(t.field(0)) == Nat::cast_ref(c.field(3))
            && name_eq(t.field(1), c.field(4)) != 0
            && t.u64(0) == hash
            && LString::cast_ref(t.field(2)).as_str() == PLATFORM_TARGET.get().as_str()
            && LString::cast_ref(t.field(3)).as_str() == lean_githash(c.field(0)).as_str();
        if up_to_date {
            let env = log.io(import_config_file_core(&p.olean, c.field(13).clone()))?;
            log.io(lean_types::externs::init::system::io::unlock(&h))?;
            return Ok(env);
        }
        return elab_with(log, t.field(4).clone());
    }
    // A trace of another format: just its Lake options, if it has them.
    let obj = json_object_from_json(json);
    let oc = obj.ctor().expect("an Except");
    if oc.tag() == 1 {
        let inst = inst_from_json_name_map(Obj::boxed(0), INST_FROM_JSON_STRING.get().clone());
        let opts = json_object_get(Obj::boxed(0), inst, oc.field(0), LString::new("options"));
        let oc2 = opts.ctor().expect("an Except");
        if oc2.tag() == 1 {
            return elab_with(log, oc2.field(0).clone());
        }
    }
    elab_with(log, lake_opts)
}

/// `Lake.processHeader header opts inputCtx` (private, `StateT MessageLog IO Environment`): see
/// [`process_header`].
#[lean_obj::lean_export("_private.Lake.Load.Lean.Elab.0.Lake.processHeader", io, boxed)]
pub fn process_header_port(
    header: lean_types::init::prelude::TSyntax,
    opts: lean_types::lean::data::options::Options,
    input_ctx: lean_types::lean::parser::types::InputContext,
    messages: lean_types::lean::message::MessageLog,
) -> Result<Obj, IoError> {
    let (env, messages) = process_header(
        header.into_obj(),
        opts.into_obj(),
        input_ctx.as_obj(),
        messages.into_obj(),
    )?;
    Ok(Obj::new_ctor(0, [env, messages], 0).finish())
}

/// `Lake.elabConfigFile pkgIdx pkgName pkgDir lakeOpts leanOpts configFile` (private, `LogIO`):
/// see [`elab_config_file`].
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Load.Lean.Elab.0.Lake.elabConfigFile", world, boxed)]
pub fn elab_config_file_port(
    pkg_idx: Nat,
    pkg_name: lean_types::init::prelude::Name,
    pkg_dir: FilePath,
    lake_opts: Obj,
    lean_opts: lean_types::lean::data::options::Options,
    config_file: FilePath,
    log: Obj,
) -> Obj {
    let mut log = Log::of(log);
    let r = elab_config_file(
        &mut log,
        pkg_idx.into_obj(),
        pkg_name.into_obj(),
        pkg_dir.into_obj(),
        lake_opts,
        lean_opts.into_obj(),
        &config_file,
    )
    .map(|(env, _)| env);
    log.finish(r)
}

/// `Lake.importConfigFileCore olean leanOpts` (private, `IO Environment`): see
/// [`import_config_file_core`].
#[lean_obj::lean_export("_private.Lake.Load.Lean.Elab.0.Lake.importConfigFileCore", io, boxed)]
pub fn import_config_file_core_port(
    olean: &FilePath,
    lean_opts: lean_types::lean::data::options::Options,
) -> Result<lean_types::lean::environment::LeanEnvironment, IoError> {
    import_config_file_core(olean, lean_opts.into_obj())
        .map(lean_types::lean::environment::LeanEnvironment::from_obj)
}

// `Lean.Parser.parseHeader inputCtx startPos` (the header, the parser state and the messages);
// `startPos : String.Pos.Raw` is a trivial structure: its `Nat`.

lean_obj::import! {
    fn parse_header(input_ctx: Obj, start_pos: Obj) -> Result<Obj, IoError> = "l_Lean_Parser_parseHeader";
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "elab/derived.rs"]
pub mod derived;
