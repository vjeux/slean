//! Port of Lean v4.34.1's `src/Lean/Elab/Import.lean` (Copyright Microsoft Corporation, Apache
//! 2.0), in safe Rust over lean-types (SAFETY.md tier 3): the header's imports, the
//! deprecated-import and module-name portability checks, and header processing, through slean's
//! environment loader (`import_modules_kept`: `importModules (loadExts := true)` with plugins,
//! `withImporting`, `profileitIO` and the modules' initializers, and the imports this process made
//! kept for its later ones, spec 011).

use crate::data::data::name_map::basic::name_map_find_q_as as name_map_find_q;
use crate::env::digest_of::{Digest, DigestOf};
use crate::env::parallel_import::Tables;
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
use slean_base::part::Part;
use slean_init::core_data::init::prelude::syntax_get_arg as get_arg;
use slean_rt::string as rstr;

/// spec 011, spec 031 FR61: `importModules (loadExts := true)` of a persistent environment
/// (`leakEnv`, Lake's private `OLeanLevel`, no plugins and no artifacts) through the environment
/// loader: slean-lake's configuration imports (`Lake.importModulesUsingCache`), whose environment
/// its cache keeps until the process exits. Initializer execution must be on.
pub fn import_modules_persistent(
    imports: LArray<Import>,
    opts: Options,
    trust_level: u32,
) -> Result<LeanEnvironment, IoError> {
    import_modules_kept(
        imports,
        opts,
        trust_level,
        LArray::new(),
        true,
        2,
        empty_tree::<Obj>(),
    )
}

/// [`import_modules_kept_core`], then a session's initializers (spec 044 FR5).
pub(crate) fn import_modules_kept(
    imports: LArray<Import>,
    opts: Options,
    trust_level: u32,
    plugins: LArray<Plugin>,
    leak_env: bool,
    level: u8,
    arts: Obj,
) -> Result<LeanEnvironment, IoError> {
    // spec 044 FR22: what earlier imports saw of the files is checked again
    crate::env::fs_view::begin_import();
    let session_opts = lean_obj::session::current().map(|_| opts.clone());
    crate::env::session_base::begin_import();
    let tasks_before = lean_obj::session::acts().0;
    let asked = imports.clone();
    let env = import_modules_kept_core(imports, opts, trust_level, plugins, leak_env, level, arts)?;
    check_is_of(&env, &asked)?;
    // spec 044 FR5: a session runs its import's initializers itself, once each (its own record of
    // the modules whose initializers ran, `interpretedModInits`, is a global cell)
    if let Some(opts) = session_opts
        && crate::data::util::importing_flag::is_initializer_execution_enabled()
    {
        crate::compiler_ir::compiler::init_attr::run_init_attrs(env.clone(), opts)?;
    }
    // spec 044 FR5: stock Lean makes the environment persistent here, which waits for the tasks its extensions'
    // states hold (a session keeps it for itself: it only waits). No task was made: none to wait for
    if leak_env && lean_obj::session::acts().0 != tasks_before {
        env.as_obj().wait_for_tasks();
    }
    Ok(env)
}

/// spec 011: `importModules (loadExts := true) imports opts trustLevel plugins leakEnv level arts`
/// (the level is `OLeanLevel`'s index) through the environment loader: an import this process made
/// already (FR32 Tier 1), else one of the import's first modules extended with the others (FR31),
/// else a cold import. Only persistent environments (`leakEnv`, with initializer execution on)
/// are kept. Every such import comes here, `importModules`' included.
fn import_modules_kept_core(
    imports: LArray<Import>,
    opts: Options,
    trust_level: u32,
    plugins: LArray<Plugin>,
    leak_env: bool,
    level: u8,
    arts: Obj,
) -> Result<LeanEnvironment, IoError> {
    let kept = leak_env && crate::data::util::importing_flag::is_initializer_execution_enabled();
    if !kept {
        return crate::env::module_data::import_modules_own(
            imports,
            opts,
            trust_level,
            plugins,
            leak_env,
            true,
            lean_types::lean::environment::OLeanLevel::from_repr(level),
            arts,
        );
    }
    let profiler = crate::data::data::options::get(
        &opts,
        crate::lean_globals::lean::util::profile::PROFILER.get(),
    );
    let prof_opts = opts.clone();
    // spec 015 FR77: the precompiled libraries of the run, before anything is imported
    crate::compiler_ir::compiler::init_attr::load_plugins(&plugins)?;
    // spec 011 FR32 Tier 1: an import this process made already, unless a file
    // changed since; every import it makes is kept for the later ones
    let key = import_key(
        &imports,
        &opts,
        trust_level,
        &plugins,
        leak_env,
        level,
        &arts,
        &crate::data::util::path::search_path_dirs(),
    );
    // spec 044 FR17: a session takes the base an earlier session's same import left, running its
    // modules' initializers itself (FR5); else it imports cold
    let in_session = lean_obj::session::bound();
    let began = crate::env::module_data::persistent_env_extensions();
    // (held while the import is made, so that the sessions making it meanwhile wait for it)
    let _making = if in_session {
        match crate::env::session_base::take(key, &opts, &arts)? {
            Ok(env) => return Ok(noted(env, &opts)),
            Err(making) => Some(making),
        }
    } else {
        None
    };
    if !in_session && let Some(env) = frozen_get(key, &arts) {
        slean_base::logln!("env-loader", "kept {}", modules_of(&env));
        return Ok(env);
    }
    // what the tables hold that this import's extensions begin with, and how many initializers had changed something before it
    let tables = std::rc::Rc::<std::cell::RefCell<Tables>>::default();
    let (all, here) = crate::compiler_ir::compiler::init_attr::changing_initializers();
    let of_import = tables.clone();
    let body = move || -> Result<LeanEnvironment, IoError> {
        let tables = of_import;
        // the import's time, from reading its modules (`SLEAN_LOG=env-loader`)
        let t0 = std::time::Instant::now();
        for imp in imports.iter() {
            if matches!(
                imp.module().view(),
                lean_types::init::prelude::NameView::Anonymous
            ) {
                return Err(slean_init::system::init::system::io_error::user_error(
                    LString::new("import failed, trying to import module with anonymous name"),
                ));
            }
        }
        // `withImporting x`: `try importingRef.set true; x finally importingRef.set false;
        // runInitializersRef.set false`
        let flag =
            |g: &Obj| lean_obj::monad::LeanRef::<Obj>::new(g.clone()).expect("an IO.Ref Bool");
        let importing = flag(crate::lean_globals::lean::importing_flag::IMPORTING_REF.get());
        let run_init = flag(crate::lean_globals::lean::importing_flag::RUN_INITIALIZERS_REF.get());
        importing.set(Obj::boxed(1));
        let r = (|| {
            // `importModulesCore (globalLevel := level) imports arts |>.run` from `{}`, or from
            // where a base's walk ended when the statements begin with its header's (spec 044
            // FR26: the modules after the base's, and a stubbed base's stubbed module, read now)
            let start = in_session
                .then(|| crate::env::session_base::start_for(&imports, level))
                .flatten();
            let walk = |from: Option<&crate::env::session_base::Start>| {
                let st = crate::env::module_data::walk_imports(
                    &imports,
                    lean_types::lean::environment::OLeanLevel::from_repr(level),
                    &arts,
                    from.map(|start| start.state.get()),
                )?;
                let s = lean_types::externs::init::system::st::r_ref_get_(&st);
                Ok::<_, IoError>((st, s))
            };
            let (mut st, mut s) = walk(start.as_ref())?;
            if let Some(start) = &start {
                match start.holds(&s, &arts) {
                    Ok(()) => {
                        slean_base::logln!(
                            "env-loader",
                            "read from base {}'s walk{}",
                            start.modules,
                            crate::env::session_base::importer()
                        )
                    }
                    Err(why) => {
                        slean_base::logln!(
                            "env-loader",
                            "base {}'s walk does not start this import ({why}){}",
                            start.modules,
                            crate::env::session_base::importer()
                        );
                        (st, s) = walk(None)?;
                    }
                }
            }
            // spec 044 FR26: where the walk ended, for the base this import may make
            crate::env::session_base::note_start(&s, &imports, level, &arts);
            let t_read = t0.elapsed();
            let modules = {
                use lean_types::lean::environment::ImportStateApi as _;
                s.module_names().len()
            };
            // spec 011 FR31: an import this process made of the import's first modules (the same
            // regions: unchanged files are read once per process), extended with the others; not in
            // a session (spec 044 OQ4: another session's import holds what its initializers
            // registered)
            // spec 044 FR21: in a session, a base of an earlier session's import, its modules'
            // initializers run in this session first (FR18)
            let session_prefix = if in_session {
                crate::env::session_base::prefix(&s)
            } else {
                None
            };
            let kept = match &session_prefix {
                Some(p) => Some((p.env.clone(), p.modules, p.tables.clone())),
                None if in_session => None,
                None => in_memory_base(&s),
            };
            let why = if let Some((base_env, n, began_with)) = kept {
                crate::env::keyed_decls_attribute::flush_all_pending();
                let plan = crate::env::module_data::plan_extend(
                    &base_env,
                    began_with,
                    &s,
                    level != 2,
                    false,
                    !in_session,
                )?;
                let t_plan = t0.elapsed();
                let mut t_init = t_plan;
                let extended = match plan {
                    Some(plan) => {
                        let ready = match &session_prefix {
                            Some(p) => crate::env::session_base::run_base_initializers(p, &opts)?,
                            None => true,
                        };
                        t_init = t0.elapsed();
                        if ready {
                            // spec 044 OQ2: a session's environment is freed with the session
                            let env = crate::env::module_data::extend_planned(
                                plan,
                                imports.clone(),
                                opts.clone(),
                                trust_level,
                                !in_session,
                                true,
                                lean_types::lean::environment::OLeanLevel::from_repr(level),
                                level != 2,
                                &began,
                                &mut tables.borrow_mut(),
                            )?;
                            Some(match &session_prefix {
                                Some(p) => {
                                    crate::env::session_base::refresh_extended(env, p, &opts)?
                                }
                                None => env,
                            })
                        } else {
                            None
                        }
                    }
                    None => None,
                };
                crate::env::keyed_decls_attribute::flush_all_pending();
                if let Some(env) = extended {
                    let ms = |d: std::time::Duration| d.as_millis();
                    slean_base::logln!(
                        "env-loader",
                        "extend {n} {modules} memory ({} ms: reading {}, plan {}, initializers {}, the rest {}){}",
                        ms(t0.elapsed()),
                        ms(t_read),
                        ms(t_plan - t_read),
                        ms(t_init - t_plan),
                        ms(t0.elapsed() - t_init),
                        crate::env::session_base::importer()
                    );
                    // `Runtime.forget`: never freed, or freed with the session (spec 044 OQ2)
                    let _ = lean_types::externs::init::system::io::forget(s);
                    let _ = lean_types::externs::init::system::io::forget(st);
                    release_packs();
                    return Ok(env);
                }
                // spec 044 FR26: a pinned base made for this import goes now, though it declined
                if let Some(p) = &session_prefix {
                    crate::env::session_base::release_pin(p);
                }
                "the kept import declined"
            } else if in_session {
                "a session imports cold"
            } else {
                "no kept import of its first modules"
            };
            // why the import is finalized cold, and its time (`SLEAN_LOG=env-loader`)
            crate::env::keyed_decls_attribute::flush_all_pending();
            let env = crate::env::module_data::finalize_import_begun(
                &s,
                imports.clone(),
                opts.clone(),
                trust_level,
                true,
                true,
                lean_types::lean::environment::OLeanLevel::from_repr(level),
                level != 2,
                false,
                Some(&began),
                &mut tables.borrow_mut(),
            );
            crate::env::keyed_decls_attribute::flush_all_pending();
            let env = env?;
            slean_base::logln!(
                "env-loader",
                "cold {modules} {why} ({} ms: reading {}){}",
                t0.elapsed().as_millis(),
                t_read.as_millis(),
                crate::env::session_base::importer()
            );
            // `Runtime.forget`: the import state is never freed, or freed with the session that
            // imported (spec 044 OQ2)
            let _ = lean_types::externs::init::system::io::forget(s);
            let _ = lean_types::externs::init::system::io::forget(st);
            release_packs();
            Ok(env)
        })();
        importing.set(Obj::boxed(0));
        run_init.set(Obj::boxed(0));
        r
    };
    let keep = |r: Result<LeanEnvironment, IoError>| {
        let tables = tables.take();
        // spec 044 FR17: a session's import is a base for the later sessions' same import
        if lean_obj::session::bound() {
            let offered = |env| crate::env::session_base::offer(key, env, tables);
            return r.map(|env| noted(offered(env), &prof_opts));
        }
        let now = crate::compiler_ir::compiler::init_attr::changing_initializers();
        // (while another import's initializers changed something, this one may have read it before or after)
        if let Ok(env) = &r
            && now.0 - all == now.1 - here
        {
            frozen_put(key, env, tables);
        }
        r
    };
    if !profiler {
        return keep(body());
    }
    // `profileitIO "import" opts`: the body as an `IO` action timed under "import".
    // The closure `profileitIOUnsafe` applies (on this thread, before it returns) takes the body
    // from a thread-local slot, so it captures no Lean value.
    IMPORT_BODY.with(|b| *b.borrow_mut() = Some(Box::new(body)));
    let act = lean_obj::closure::Closure::from_fn(1, |_| {
        let f = IMPORT_BODY
            .with(|b| b.borrow_mut().take())
            .expect("the import body, run once");
        lean_obj::closure::est_out(f().map(Value::into_obj).map_err(Value::into_obj))
    });
    let r = crate::data::util::profile::profileit_io_unsafe_as::<IoError, LeanEnvironment>(
        &LString::new("import"),
        &prof_opts,
        act.into_obj(),
        Name::anonymous(),
    );
    IMPORT_BODY.with(|b| b.borrow_mut().take());
    keep(r)
}

type ImportBody = Box<dyn FnOnce() -> Result<LeanEnvironment, IoError>>;

thread_local! {
    /// The body of this thread's [`import_modules_kept_core`] under the profiler.
    static IMPORT_BODY: std::cell::RefCell<Option<ImportBody>> = const { std::cell::RefCell::new(None) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { body: none(IMPORT_BODY) }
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
    crate::data::vocab::message::message_of_format(Format::text(s))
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
    match slean_init::core_data::init::meta::defs::syntax_get_trailing_q(stx).get() {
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
    let a = slean_init::core_data::init::prelude::syntax_get_arg(stx, &nat(i));
    if slean_init::core_data::init::meta::defs::syntax_is_none(&a) {
        return Some(None);
    }
    if !slean_init::core_data::init::prelude::syntax_matches_null(a.clone(), &nat(1)) {
        return None;
    }
    let t = slean_init::core_data::init::prelude::syntax_get_arg(&a, &nat(0));
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(t.clone(), kind) {
        return None;
    }
    Some(Some(slean_init::core_data::init::prelude::syntax_get_arg(
        &t,
        &nat(0),
    )))
}

/// The parts of `` `(Parser.Module.header| $[module%$moduleTk]? $[prelude%$preludeTk]?
/// $importsStx*) ``: the two optional atoms and the imports.
fn match_header(stx: &Syntax) -> Option<(Option<Syntax>, Option<Syntax>, LArray<Syntax>)> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), HEADER.get()) {
        return None;
    }
    let module_tk = optional_atom(stx, 0, MODULE_TK.get())?;
    let prelude_tk = optional_atom(stx, 1, PRELUDE.get())?;
    let imports = slean_init::core_data::init::prelude::syntax_get_args(&get_arg(stx, &nat(2)));
    Some((module_tk, prelude_tk, imports))
}

/// The parts of `` `(Parser.Module.import| $[public%$publicTk]? $[meta%$metaTk]? import
/// $[all%$allTk]? $n) ``: the three optional atoms and the module identifier.
type ImportParts = (Option<Syntax>, Option<Syntax>, Option<Syntax>, Syntax);

fn match_import(stx: &Syntax) -> Option<ImportParts> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), IMPORT.get()) {
        return None;
    }
    let public_tk = optional_atom(stx, 0, PUBLIC.get())?;
    let meta_tk = optional_atom(stx, 1, META.get())?;
    let all_tk = optional_atom(stx, 3, ALL.get())?;
    if !slean_init::core_data::init::prelude::syntax_matches_null(
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &nat(5)),
        &nat(0),
    ) {
        return None;
    }
    Some((
        public_tk,
        meta_tk,
        all_tk,
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &nat(4)),
    ))
}

/// `unreachable!` in `HeaderSyntax.imports`, at Lean's line and column, with the default `d`.
fn unreachable<T: Value>(line: u64, col: u64, d: T) -> T {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Elab.Import"),
        &LString::new("Lean.Elab.HeaderSyntax.imports"),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new("unreachable code has been reached"),
    );
    lean_types::externs::init::prelude::panic_core(&Inhabited::mk(d), msg)
}

/// `HeaderSyntax.startPos header := header.raw.getPos?.getD 0`
#[lean_obj::lean_export("Lean.Elab.HeaderSyntax.startPos", boxed)]
pub fn header_start_pos(header: &TSyntax) -> PosRaw {
    match slean_init::core_data::init::prelude::syntax_get_pos_q(header.raw(), false).get() {
        Some(p) => p.clone(),
        None => PosRaw::mk(nat(0)),
    }
}

/// `HeaderSyntax.isModule header := !header.raw[0].isNone`
#[lean_obj::lean_export("Lean.Elab.HeaderSyntax.isModule", boxed)]
pub fn header_is_module(header: &TSyntax) -> bool {
    !slean_init::core_data::init::meta::defs::syntax_is_none(
        &slean_init::core_data::init::prelude::syntax_get_arg(header.raw(), &nat(0)),
    )
}

/// `HeaderSyntax.imports stx includeInit`: `Init` (also as `meta`) unless `prelude` or not
/// `includeInit`, then the imports, exported when `public` or outside the module system.
#[lean_obj::lean_export("Lean.Elab.HeaderSyntax.imports", boxed)]
pub fn header_imports(stx: TSyntax, include_init: bool) -> LArray<Import> {
    let Some((module_tk, prelude_tk, imports_stx)) = match_header(stx.raw()) else {
        return unreachable(41, 9, LArray::new());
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
                slean_init::core_data::init::meta::defs::tsyntax_get_id(TSyntax::cast_ref(
                    n.as_obj(),
                )),
                all_tk.is_some(),
                public_tk.is_some() || module_tk.is_none(),
                meta_tk.is_some(),
            ),
            None => unreachable(40, 13, default_import()),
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
#[lean_obj::lean_export("Lean.Elab.HeaderSyntax.toModuleHeader")]
pub fn header_to_module_header(stx: TSyntax) -> ModuleHeader {
    let is_module = header_is_module(&stx);
    ModuleHeader::mk(header_imports(stx, true), is_module)
}

/// `headerToImports := @HeaderSyntax.imports`
#[lean_obj::lean_export("Lean.Elab.headerToImports", boxed)]
pub fn header_to_imports(stx: TSyntax, include_init: bool) -> LArray<Import> {
    header_imports(stx, include_init)
}

type NameSet = TreeSet<Name>;

/// `checkDeprecatedImports env imports opts inputCtx startPos messages headerStx?
/// origHeaderStx?`: a warning for each import of a deprecated module, unless the linter is off,
/// the `module` keyword says `-- deprecated_module: ignore` (all) or the import does (that one).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.checkDeprecatedImports", boxed)]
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
            opts = crate::data::data::options::set_bool(
                opts,
                crate::lean_globals::lean::deprecated_module::MODULE
                    .get()
                    .name()
                    .clone(),
                false,
            );
        }
        for imp in imports_stx.iter() {
            let Some((_, _, _, n)) = match_import(imp) else {
                continue;
            };
            let n = TSyntax::cast_ref(n.as_obj());
            if trailing_ignores_deprecation(imp) {
                ignore = crate::data::data::name_map::basic::name_set_insert(
                    ignore,
                    slean_init::core_data::init::meta::defs::tsyntax_get_id(n),
                );
            }
            if let Some(pos) =
                slean_init::core_data::init::prelude::syntax_get_pos_q(imp, false).get()
            {
                positions = crate::data::data::name_map::basic::name_map_insert(
                    positions,
                    slean_init::core_data::init::meta::defs::tsyntax_get_id(n),
                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(pos.clone())),
                )
                .into_obj();
            }
        }
    }
    let linter = crate::lean_globals::lean::deprecated_module::MODULE.get();
    if !crate::data::data::options::get(&opts, linter) {
        return messages;
    }
    let mut messages = messages;
    for imp in imports.iter() {
        let module = imp.module();
        if crate::data::data::name_map::basic::name_set_contains(&ignore, module) {
            continue;
        }
        let Some(idx) = crate::env::environment::get_module_idx_q(env, module)
            .get()
            .cloned()
        else {
            continue;
        };
        let Some(entry) = crate::env::deprecated_module::get_deprecated_module_by_idx_q(env, &idx)
            .get()
            .cloned()
        else {
            continue;
        };
        let pos = match name_map_find_q::<PosRaw>(&positions, module).get() {
            Some(p) => p.clone(),
            None => start_pos.clone(),
        };
        let pos = crate::data::data::position::to_position(input_ctx.file_map().clone(), &pos);
        let warning = crate::env::deprecated_module::format_deprecated_module_warning(
            env,
            &idx,
            module.clone(),
            entry,
        );
        let data =
            MessageData::tagged(DEPRECATED_MODULE_EXT.get().clone(), string_message(warning));
        let msg = message(
            input_ctx.file_name().clone(),
            pos,
            MessageSeverity::Warning,
            data,
        );
        messages = crate::data::vocab::message::add(msg, messages);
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars",
    module = "Lean.Elab.Import"
)]
pub fn os_forbidden_chars() -> LArray<Boxed<u32>> {
    LArray::from_vec(
        OS_FORBIDDEN_CHARS
            .iter()
            .map(|c| Boxed::new(*c as u32))
            .collect(),
    )
}

/// `osForbiddenNames : Array String` (private in Lean)
#[lean_obj::lean_export(
    "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenNames",
    module = "Lean.Elab.Import"
)]
pub fn os_forbidden_names() -> LArray<LString> {
    LArray::from_vec(OS_FORBIDDEN_NAMES.iter().map(|s| LString::new(s)).collect())
}

/// `checkComponentPortability comp` (private in Lean): why a module name component is not a
/// portable file name, if it is not.
#[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.checkComponentPortability")]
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Import.0.Lean.Elab.checkModuleNamePortability.go",
    boxed
)]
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
                        main_module,
                        reason.as_str()
                    );
                    let msg = message(
                        input_ctx.file_name().clone(),
                        crate::data::data::position::to_position(
                            input_ctx.file_map().clone(),
                            start_pos,
                        ),
                        MessageSeverity::Error,
                        string_message(LString::new(&text)),
                    );
                    messages = crate::data::vocab::message::add(msg, messages);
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
#[lean_obj::lean_export("Lean.Elab.checkModuleNamePortability", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.processHeaderCore", io, boxed)]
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
        let in_server = crate::lean_globals::lean::core_m::IN_SERVER.get();
        if crate::data::data::options::get(&opts, in_server) {
            1
        } else {
            0
        }
    } else {
        2
    };
    let imported = import_modules_kept(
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
            let env = crate::env::environment::mk_empty_environment(0)?;
            let pos =
                crate::data::data::position::to_position(input_ctx.file_map().clone(), &start_pos);
            let msg = message(
                input_ctx.file_name().clone(),
                pos,
                MessageSeverity::Error,
                string_message(slean_init::system::init::system::io_error::to_string(e)),
            );
            (env, crate::data::vocab::message::add(msg, messages))
        }
    };
    let env = crate::compiler_ir::compiler::mod_pkg_ext::environment_set_module_package(
        package,
        crate::env::environment::set_main_module(env, main_module.clone()),
    );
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
#[lean_obj::lean_export("Lean.Elab.processHeader", io, boxed)]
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
#[lean_obj::lean_export("Lean.Elab.parseImports", io, boxed)]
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
    let input_ctx = crate::parser::safe::extension::ext_entries3::mk_input_context(
        input, file_name, true, end_pos,
    );
    // v4.37's `parseHeader` takes a start position (`0` by default).
    let r = crate::parser::safe::module::parse_header(input_ctx.clone()).map(
        lean_obj::retype::<
            _,
            lean_types::Prod<
                lean_types::init::prelude::TSyntax,
                lean_types::Prod<
                    lean_types::lean::parser::module::ModuleParserState,
                    lean_types::lean::message::MessageLog,
                >,
            >,
        >,
    )?;
    let (header, rest) = (r.fst(), r.snd());
    let (parser_state, messages) = (rest.fst(), rest.snd());
    let imports = header_imports(header.clone(), true);
    let pos =
        crate::data::data::position::to_position(input_ctx.file_map().clone(), parser_state.pos());
    Ok(Prod::new(imports, Prod::new(pos, messages.clone())))
}

/// `printImports input fileName?`: each import's .olean file, one per line (`lean --deps`). An
/// import held natively, with no `.olean` on disk, is named by the file holding it (spec 017
/// FR44, [`crate::env::native_slean::deps_file`]).
#[lean_obj::lean_export("Lean.Elab.printImports", io, boxed, types(ret = "()"))]
pub fn print_imports(input: LString, file_name: LOption<LString>) -> Result<Obj, IoError> {
    let deps = parse_imports(input, file_name)?;
    for dep in deps.fst().iter() {
        let fname = crate::data::util::path::find_olean_own(dep.module().clone())?;
        let fname = crate::env::native_slean::deps_file(dep.module(), &fname);
        crate::elab::parse_imports_fast::println(fname.to_string().clone())?;
    }
    Ok(Obj::boxed(0))
}

/// `printImportSrcs input fileName?`: each import's source file, one per line.
#[lean_obj::lean_export("Lean.Elab.printImportSrcs", io, boxed, types(ret = "()"))]
pub fn print_import_srcs(input: LString, file_name: LOption<LString>) -> Result<Obj, IoError> {
    let sp = crate::data::util::path::get_src_search_path()?;
    let deps = parse_imports(input, file_name)?;
    for dep in deps.fst().iter() {
        let fname = crate::data::util::path::find_lean(sp.clone(), dep.module().clone())?;
        crate::elab::parse_imports_fast::println(fname.to_string().clone())?;
    }
    Ok(Obj::boxed(0))
}

// ---------------------------------------------------------------------------------------------
// spec 011 FR32 Tier 1: the imports a process made and kept.

/// An import the process kept: its arguments' key, the environment, what modules' initializers had registered when it
/// was made, what the tables held that its extensions began with, and what its modules' files were when it read them (one that
/// is another now makes it stale).
struct Frozen {
    key: Digest,
    registered: Registered,
    tables: Tables,
    env: lean_obj::Shared<LeanEnvironment>,
    files: Vec<Option<ReadFrom>>,
}

/// The process's kept imports, newest last.
static FROZEN: crate::sync::Mutex<Vec<Frozen>> = crate::sync::Mutex::new(Vec::new());

/// How many imports a process keeps (the oldest goes first; spec 011 FR32 Tier 1).
const FROZEN_MAX: usize = 8;

/// spec 017 FR54: after an import (every kept import, the header's included, not only
/// `importModules`'), the packs it opened on this thread are let go of: their memos (a slot for
/// every row the import reached, ~860 MB of tables after a by-itself `import Lean` from the core's
/// package pack, against the 971 MB of objects the environment reaches) and their mappings; the
/// parts built from them stay the environment's and the process's later imports'.
pub fn release_packs() {
    crate::env::pack_read::release_open();
    // the tables were Rust's, from glibc's arenas, which keep what is freed into them
    slean_rt::alloc::trim_system_heap();
    if slean_base::log("import-census").is_some() {
        slean_base::logln!(
            "import-census",
            "after the packs' release: {} MiB of its own\n{}",
            slean_base::mem::held().own >> 20,
            slean_rt::alloc::heap_stats()
        );
    }
}

/// spec 011 FR32: what an import was asked for: its arguments, the run's native imports and the search path its
/// modules are looked up on. Two requests have one key only when they are the same.
#[allow(clippy::too_many_arguments)]
pub fn import_key(
    imports: &LArray<Import>,
    opts: &Options,
    trust_level: u32,
    plugins: &LArray<Plugin>,
    leak_env: bool,
    level: u8,
    arts: &Obj,
    search_path: &[String],
) -> Digest {
    let mut d = DigestOf::default();
    for o in [imports.as_obj(), opts.as_obj(), plugins.as_obj(), arts] {
        d.value(o);
    }
    d.number(trust_level.into());
    d.number(leak_env.into());
    d.number(level.into());
    d.number(crate::compiler_ir::compiler::init_attr::libraries().into());
    d.number(search_path.len() as u64);
    search_path.iter().for_each(|t| d.text(t));
    d.digest()
}

/// Whether two lists of imports are one: the same modules in the same order, each imported in the same way. (By
/// what each says, Lean's `==`: not by how its objects are laid out, which an import kept or read from a file may
/// do otherwise.)
pub fn same_imports(a: &LArray<Import>, b: &LArray<Import>) -> bool {
    use lean_types::lean::setup::ImportApi as _;
    let same = |x: &Import, y: &Import| {
        x.module() == y.module()
            && (x.import_all(), x.is_exported(), x.is_meta())
                == (y.import_all(), y.is_exported(), y.is_meta())
    };
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| same(x, y))
}

/// spec 011 FR32: an error unless `env` is an environment of the imports `asked`, as its header lists them,
/// whichever way it came (kept, extended, a snapshot's): the module elaborated on it is written with that list
/// as its own, and its importers read the modules it names.
pub fn check_is_of(env: &LeanEnvironment, asked: &LArray<Import>) -> Result<(), IoError> {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    if same_imports(crate::env::environment::header(env).imports(), asked) {
        return Ok(());
    }
    Err(slean_init::system::init::system::io_error::user_error(
        LString::new("import failed: the environment found for the module is one of other imports"),
    ))
}

/// spec 011 FR32: what an import takes of what was registered for the whole process: the extensions
/// ([`crate::env::session_base::registry`]), how many attributes there are, and how many modules' initializers changed
/// something that was there before them. An import that something was registered after has none of it: no state for the
/// extension, no attribute in its table.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Registered {
    extensions: Digest,
    attributes: Option<usize>,
    initializers: u64,
}

impl Registered {
    fn now() -> Registered {
        Registered {
            extensions: crate::env::session_base::registry(),
            attributes: crate::env::attributes::get_num_builtin_attributes_impl()
                .ok()
                .and_then(|n| n.to_small()),
            initializers: crate::compiler_ir::compiler::init_attr::changing_initializers().0,
        }
    }
}

/// spec 044 FR22: what a module's part was read from: a pack, by which it is; any
/// other file, by its identity when it was opened. Never by what its path leads to afterwards: a module's
/// pack replaced while an import read it was kept for good, as the file that replaced it (Dec 22).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum ReadFrom {
    Pack(slean_pack::raw::Key),
    File(slean_base::file::FileId),
}

/// What an import made now would read at one path after another: the last one's answer is kept, a package
/// pack holding thousands of modules.
#[derive(Default)]
struct ReadNow(Option<(String, Option<ReadFrom>)>);

impl ReadNow {
    /// What the file at `path` is: a pack's, by the pack it is.
    fn at(&mut self, path: &str, pack: bool) -> Option<ReadFrom> {
        if let Some((last, read)) = &self.0
            && last == path
        {
            return *read;
        }
        let file = std::path::Path::new(path);
        // spec 044 FR22: within an import, asked of the file system once an import; a recorded build's
        // (spec 031 FR106) from the file system, each an event
        let recorded = slean_base::observe::on().then(|| slean_base::observe::file_id(path));
        let read = if pack {
            crate::env::pack_read::pack_id(file).map(ReadFrom::Pack)
        } else {
            let id = recorded.unwrap_or_else(|| crate::env::fs_view::file_id(file));
            id.map(ReadFrom::File)
        };
        self.0 = Some((path.to_owned(), read));
        read
    }
}

/// What each region of `env` was read from, in the order of the header's regions, whose paths
/// [`stale_file`] reads again (not a copy of each path per kept import: 55,625 paths of an `import
/// Mathlib` from its loose files); `None` when that isn't known (a part file made in memory from a
/// pack that holds it, spec 017 FR57; a file of which another import has read another version since).
/// No `stat`: a one-shot process pays nothing for keeping its import.
pub(crate) fn module_files(env: &LeanEnvironment) -> Vec<Option<ReadFrom>> {
    let read = |(path, root, pack): (String, usize, _)| match pack {
        Some(id) => Some(ReadFrom::Pack(id)),
        None => Some(ReadFrom::File(
            slean_olean_abi::reader::identity_of(&path, root)??.0,
        )),
    };
    regions_of(env).into_iter().map(read).collect()
}

/// Of each region of `env`, in the order of its header's: the path, the root, and the pack
/// whose rows it was built from, if it was (spec 017 FR54).
pub(crate) fn regions_of(
    env: &LeanEnvironment,
) -> Vec<(String, usize, Option<slean_pack::raw::Key>)> {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    read_from(crate::env::environment::header(env).regions())
}

/// spec 015 FR78: the files that an environment's import read.
#[derive(Default)]
pub struct FilesRead {
    /// Each file, the root of a region that was read from it, and which pack it was, if it was one.
    files: Vec<(std::sync::Arc<str>, usize, Option<slean_pack::raw::Key>)>,
    by_path: slean_base::hash::table::FxHashMap<std::sync::Arc<str>, u32>,
    /// The file of each region, by the address of its root.
    by_root: slean_base::hash::table::FxHashMap<usize, u32>,
}

impl FilesRead {
    pub fn of(env: &LeanEnvironment) -> FilesRead {
        let mut read = FilesRead::default();
        for (path, root, pack) in regions_of(env) {
            let path = std::sync::Arc::from(path);
            let known = read.by_path.get(&path).copied();
            let at = known.unwrap_or_else(|| {
                read.files.push((std::sync::Arc::clone(&path), root, pack));
                let at = read.files.len() as u32 - 1;
                read.by_path.insert(path, at);
                at
            });
            read.by_root.insert(root, at);
        }
        read
    }

    /// The file that the module's data at the address `root` was read from.
    pub fn of_data(&self, root: usize) -> Option<&std::path::Path> {
        let at = *self.by_root.get(&root)?;
        Some(std::path::Path::new(&*self.files[at as usize].0))
    }

    /// The same, with what it was read from ([`ReadFrom`]), if that is known still.
    fn data_from(&self, root: usize) -> Option<(&str, Option<ReadFrom>)> {
        let (path, root, pack) = &self.files[*self.by_root.get(&root)? as usize];
        let from = match pack {
            Some(id) => Some(ReadFrom::Pack(*id)),
            None => {
                let pack = slean_olean_abi::reader::pack_of(*root).map(ReadFrom::Pack);
                pack.or_else(|| slean_olean_abi::reader::file_of(path, *root).map(ReadFrom::File))
            }
        };
        Some((path, from))
    }

    /// Whether `file`, which is the pack `pack` now, if it's one, is what the import read there. (It may have read nothing
    /// there.)
    pub fn is_as_read(&self, file: &std::path::Path, pack: Option<slean_pack::raw::Key>) -> bool {
        let at = file.to_str().and_then(|file| self.by_path.get(file));
        let Some((path, root, was)) = at.map(|&at| &self.files[at as usize]) else {
            return true;
        };
        if was.is_some() || pack.is_some() {
            return *was == pack;
        }
        let read = slean_olean_abi::reader::identity_of(path, *root).flatten();
        read.is_some_and(|(id, _)| slean_base::file::FileId::at(file, true) == Some(id))
    }
}

/// [`regions_of`] of a list of regions.
pub(crate) fn read_from(
    regions: &LArray<lean_types::lean::compacted_region::CompactedRegion>,
) -> Vec<(String, usize, Option<slean_pack::raw::Key>)> {
    use lean_types::lean::compacted_region::CompactedRegionApi as _;
    let roots: Vec<&Obj> = regions.iter().map(|r| r.root().as_obj()).collect();
    let packs = crate::env::pack_read::packs_read(&roots);
    let paths = regions
        .iter()
        .map(|r| r.file_path().to_string().as_str().to_owned());
    (paths.zip(&roots).zip(packs))
        .map(|((path, root), pack)| (path, root.addr(), pack))
        .collect()
}

/// The first file of the kept import `env` that does not hold what the import read, and whether what that
/// was is known ([`module_files`]'s, `files`). (Read before anything else of the import: what it holds of
/// an `.olean` file is that file's bytes, which one rewritten in place no longer has.) The reader answers
/// for the region files, as for a read (a file can change and keep its identity: spec 011 FR32).
fn changed_file(env: &LeanEnvironment, files: &[Option<ReadFrom>]) -> Option<(String, bool)> {
    use lean_types::lean::compacted_region::CompactedRegionApi as _;
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let regions: Vec<(String, usize)> = crate::env::environment::header(env)
        .regions()
        .iter()
        .map(|r| {
            let root = r.root().as_obj().addr();
            (r.file_path().to_string().as_str().to_owned(), root)
        })
        .collect();
    if regions.len() != files.len() {
        return Some((String::new(), false));
    }
    let i = crate::env::fs_view::reading(|| {
        let mut now = ReadNow::default();
        let same = |i: usize| {
            let pack = matches!(files[i], Some(ReadFrom::Pack(_)));
            files[i].is_some() && now.at(&regions[i].0, pack) == files[i]
        };
        slean_olean_abi::reader::first_changed(&regions, same)
    })?;
    Some((regions[i].0.clone(), files[i].is_some()))
}

/// [`changed_file`] of the kept import `env`, or the first of its modules that an import made now would
/// read from another file. `None` when the import stands.
///
/// A module can be another with every file as it was: one built since that a package pack held has a
/// file of its own now (spec 017 DEC-12), and its package's pack does not change. (Asked of the files
/// alone, an import kept the version before every edit for as long as the process lived, and what `lean`
/// built with it proved `False`, with no axiom, Dec 21.) A module that `arts`, the import's, names the
/// files of is read from those.
pub(crate) fn stale_file(
    env: &LeanEnvironment,
    files: &[Option<ReadFrom>],
    arts: &Obj,
) -> Option<(String, bool)> {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    if let Some(changed) = changed_file(env, files) {
        return Some(changed);
    }
    let read: slean_base::hash::table::FxHashSet<_> = files.iter().flatten().collect();
    let mut at = ReadNow::default();
    let header = crate::env::environment::header(env);
    // (`header.moduleNames`, which v4.34.1 computes)
    header.modules().iter().find_map(|m| {
        let m = m.to_import().module();
        if crate::data::data::name_map::basic::name_map_find_q(arts, m)
            .get()
            .is_some()
        {
            return None;
        }
        let now = crate::data::util::path::find_olean_own(m.clone())
            .ok()
            .and_then(|olean| {
                let file = crate::env::native_slean::deps_file(m, &olean);
                let file = file.to_string();
                at.at(file.as_str(), Part::Slean.is(file.as_str().as_ref()))
            });
        let same = now.is_some_and(|now| read.contains(&now));
        (!same).then(|| (m.to_string(), true))
    })
}

/// How the imports of this process found their modules' files ([`note_search`]).
struct Searched {
    /// The search path of the first.
    path: Option<Vec<String>>,
    /// Whether one of them had another, or was given the files of a module.
    otherwise: bool,
}

static SEARCHED: slean_base::sync::Mutex<Searched> = slean_base::sync::Mutex::new(Searched {
    path: None,
    otherwise: false,
});

/// Notes for [`check_files`] what an import goes by to find its modules' files: the search path, and those that `arts` names.
pub(crate) fn note_search(arts: &Obj) {
    let mut searched = SEARCHED.lock().unwrap_or_else(|e| e.into_inner());
    if !searched.otherwise {
        let path = crate::data::util::path::search_path_dirs();
        let is_first = searched.path.get_or_insert_with(|| path.clone()) == &path;
        searched.otherwise = !is_first || arts.unbox().is_none();
    }
}

/// Whether every import of this process found its modules' files by the search path that there is now.
fn all_by_name() -> bool {
    let searched = SEARCHED.lock().unwrap_or_else(|e| e.into_inner());
    let path = crate::data::util::path::search_path_dirs;
    !searched.otherwise && searched.path.as_ref().is_none_or(|first| *first == path())
}

/// spec 014 FR104: an error if a module that `env` imports was read from another file than its name leads to: than the one that `given`
/// has it from, the environment that the run was given for its header; or where that hasn't the module, or none is given, than an import
/// would find by the search path now. A name that leads nowhere leads to no other file, and one that holds the same bytes is no other.
pub fn check_files(env: &LeanEnvironment, given: Option<&LeanEnvironment>) -> Result<(), IoError> {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let header = crate::env::environment::header(env);
    // (what a run writes whose own code imports nothing)
    let is_of = |given: &LeanEnvironment| {
        let given = crate::env::environment::header(given);
        given.regions().as_obj().ptr_eq(header.regions().as_obj())
            && given.modules().as_obj().ptr_eq(header.modules().as_obj())
            && given
                .module_data()
                .as_obj()
                .ptr_eq(header.module_data().as_obj())
    };
    if given.map_or_else(all_by_name, is_of) {
        return Ok(());
    }
    let given = given.map(|given| {
        let (header, read) = (crate::env::environment::header(given), FilesRead::of(given));
        let of = |(m, data): (&Name, &lean_types::lean::environment::ModuleData)| {
            let (path, from) = read.data_from(data.as_obj().addr())?;
            Some((m.clone(), (path.to_owned(), from)))
        };
        let names = lean_types::compat::env_header_module_names(&header);
        let modules = names.iter().zip(header.module_data().iter());
        modules
            .filter_map(of)
            .collect::<slean_base::hash::table::FxHashMap<_, _>>()
    });
    let mut at = ReadNow::default();
    let mut now = |path: &str| at.at(path, Part::Slean.is(path.as_ref()));
    let read = FilesRead::of(env);
    let names = lean_types::compat::env_header_module_names(&header);
    for (m, data) in names.iter().zip(header.module_data().iter()) {
        let Some((path, from)) = read.data_from(data.as_obj().addr()) else {
            return Err(slean_init::system::init::system::io_error::user_error(
                LString::new(&format!(
                    "import failed: nothing says which file the module '{m}' was read from"
                )),
            ));
        };
        let (other, leads_to) = match given.as_ref().and_then(|given| given.get(m)) {
            Some((path, from)) => (path.clone(), *from),
            None => {
                let Ok(olean) = crate::data::util::path::find_olean_own(m.clone()) else {
                    continue;
                };
                let file = crate::env::native_slean::deps_file(m, &olean);
                // (the same file of the module's as the one that was read, which can be the one with its code)
                let part = Part::split(path).map_or(Part::Olean, |(_, part)| part);
                let file = match Part::Slean.is(file.to_string().as_str().as_ref()) {
                    true => file,
                    false => crate::data::util::path::part_beside(&file, part),
                };
                let file = file.to_string().as_str().to_owned();
                let from = now(&file);
                if from.is_none() {
                    continue;
                }
                (file, from)
            }
        };
        if from.is_some() && from == leads_to {
            continue;
        }
        // (what isn't there any more as it was read can't be compared)
        let are_there = from.is_some() && from == now(path) && leads_to == now(&other);
        let bytes = |path: &str| std::fs::read(path).ok();
        if !are_there || bytes(path).is_none_or(|b| Some(b) != bytes(&other)) {
            let leads = match other == path {
                true => "which was replaced since".to_owned(),
                false => format!("and its name leads to '{other}'"),
            };
            return Err(slean_init::system::init::system::io_error::user_error(
                LString::new(&format!(
                    "import failed: the module '{m}' was read from '{path}', {leads}"
                )),
            ));
        }
    }
    Ok(())
}

/// The frozen import of these arguments, unless a module's file changed since (then dropped):
/// with a fresh map of realized constants, the one mutable part an import makes. `None` too where an
/// initializer registered something since ([`Registered`]): stock Lean makes every import anew, and the frozen one,
/// extended by no module ([`in_memory_base`]), is what it makes then.
pub fn frozen_get(key: Digest, arts: &Obj) -> Option<LeanEnvironment> {
    let registered = Registered::now();
    let mut frozen = FROZEN.lock().unwrap_or_else(|e| e.into_inner());
    let k = frozen
        .iter()
        .position(|f| f.key == key && f.registered == registered && f.tables.hold())?;
    // every region's file is the one the import read (a changed file is another)
    let fresh = stale_file(frozen[k].env.get(), &frozen[k].files, arts).is_none();
    if !fresh {
        frozen.remove(k);
        return None;
    }
    Some(fresh_realizations(frozen[k].env.get().clone()))
}

/// The number of modules `env` imports (`SLEAN_LOG=env-loader`'s lines).
fn modules_of(env: &LeanEnvironment) -> usize {
    // `header.moduleNames`, which v4.35.0 computes (`header.modules.map (·.module)`)
    lean_types::compat::env_header_module_names(&crate::env::environment::header(env)).len()
}

/// spec 011 FR32 Tier 1: keeps the import `env` this process made (`key`, its arguments'), for the
/// later imports of the process: the same arguments (while no module's file changed) and the imports
/// of more modules after its own ([`in_memory_base`]). Its objects are persistent (`leakEnv`): kept
/// or not, they are never freed.
fn frozen_put(key: Digest, env: &LeanEnvironment, tables: Tables) {
    let registered = Registered::now();
    // (an import that another thread made meanwhile registered more: this one has no state for that)
    if !crate::env::environment::has_every_extension(env) {
        return;
    }
    {
        let frozen = FROZEN.lock().unwrap_or_else(|e| e.into_inner());
        if frozen
            .iter()
            .any(|f| f.key == key && f.registered == registered && f.tables.hold())
        {
            return;
        }
    }
    let files = module_files(env);
    let mut frozen = FROZEN.lock().unwrap_or_else(|e| e.into_inner());
    frozen.retain(|f| f.key != key);
    if frozen.len() >= FROZEN_MAX {
        frozen.remove(0);
    }
    frozen.push(Frozen {
        key,
        registered,
        tables,
        env: lean_obj::Shared::new(env.clone()),
        files,
    });
}

/// The regions of the first `n` modules of the import `s`, in its order: their data parts', then
/// their IR parts'.
pub(crate) fn first_regions(
    s: &lean_types::lean::environment::ImportState,
    n: usize,
) -> LArray<lean_types::lean::compacted_region::CompactedRegion> {
    use lean_types::ProdApi as _;
    use lean_types::lean::environment::{ImportStateApi as _, ImportedModuleApi as _};
    use slean_rt::containers::HashMapExt as _;
    let modules: Vec<_> = s
        .module_names()
        .iter()
        .take(n)
        .filter_map(|n| s.module_name_map().get(n).cloned())
        .collect();
    let mut regions = Vec::new();
    for m in &modules {
        regions.extend(m.parts().iter().map(|p| p.snd().clone()));
    }
    for m in &modules {
        regions.extend(m.ir_parts().iter().map(|p| p.snd().clone()));
    }
    LArray::from_vec(regions)
}

/// spec 011 FR32 Tier 1: the environment of an import this process made whose modules are the first
/// of the import `s`, in its order, read from the same regions (an unchanged file is read once per
/// process, slean-olean-abi's shared regions): the one with the most modules, their number, and what the tables held that its
/// extensions began with.
fn in_memory_base(
    s: &lean_types::lean::environment::ImportState,
) -> Option<(LeanEnvironment, usize, Tables)> {
    use lean_types::lean::compacted_region::CompactedRegionApi as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, ImportStateApi as _};
    let names = s.module_names();
    let frozen = FROZEN.lock().unwrap_or_else(|e| e.into_inner());
    let mut best: Option<(LeanEnvironment, usize, Tables)> = None;
    for f in frozen.iter() {
        let b = f.env.get();
        let header = crate::env::environment::header(b);
        // `header.moduleNames`, which v4.35.0 computes (`header.modules.map (·.module)`)
        let bnames = lean_types::compat::env_header_module_names(&header);
        let nb = bnames.len();
        if nb == 0 || nb > names.len() || best.as_ref().is_some_and(|(_, n, _)| *n >= nb) {
            continue;
        }
        // (the import under way has just read its modules' files: of the same regions, which costs less to
        // see, a kept one's are not asked again)
        let regions = first_regions(s, nb);
        let bregions = header.regions();
        let same = regions.len() == bregions.len()
            && regions
                .iter()
                .zip(bregions.iter())
                .all(|(x, y)| x.root().as_obj().ptr_eq(y.root().as_obj()))
            && changed_file(b, &f.files).is_none()
            && bnames.iter().zip(names.iter()).all(|(a, n)| a == n);
        if same && crate::compiler_ir::compiler::init_attr::same_libraries(b) {
            best = Some((b.clone(), nb, f.tables.clone()));
        }
    }
    best
}

/// `env` as a new import leaves it: its import realization context with a new, empty map of
/// realized constants (`finalizeImport` makes one per import; Lean/Environment.lean).
pub fn fresh_realizations(env: LeanEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::{
        LeanEnvironmentApi as _, RealizationContext, RealizationContextApi as _,
    };
    let Some(ctx) = env.import_realization_ctx_q().get().cloned() else {
        return env;
    };
    // Realizations run in `env` itself, as `finalizeImport` makes the context (the environment it
    // holds has none of its own): a taking session's, whose refreshed extension slots its
    // realizations read, not the base maker's (spec 044 FR19).
    let own = env.clone().with_import_realization_ctx_q(LOption::none());
    let ctx = RealizationContext::mk(
        lean_types::init::core::NonScalar::from_obj(own.into_obj()),
        ctx.opts().clone(),
        crate::env::environment::realize_map_ref(),
    );
    env.with_import_realization_ctx_q(LOption::some(ctx))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_1", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_1 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_1" = {
        let x_1 = 33u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_2", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_2 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_2" = {
        let x_1 = 42u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_3", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_3 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_3" = {
        let x_1 = 63u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_4", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_4 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_4" = {
        let x_1 = 124u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_5", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_5 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_5" = {
        let x_1 = 34u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_6", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_6 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_6" = {
        let x_1 = 62u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_7", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_7 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_7" = {
        let x_1 = 60u32;
        boxed(x_1 as usize)
    } }
}

/// spec 044 FR27: `env`, a session's import, recorded as the bound session's environment for the
/// calls compiled code makes back into the interpreter: the code its imports hold, compiled in
/// any session, then finds their declarations in the session's own environment (a session taking
/// an import base enters no interpreter while importing, and another session's, the one recorded
/// last, may lack them).
fn noted(env: LeanEnvironment, opts: &Options) -> LeanEnvironment {
    let _ = note_session_env(&env, opts);
    env
}

lean_obj::import! {
    /// slean-ir-capi's: records `env` with `opts` as the bound session's interpreter environment.
    fn note_session_env(env: &LeanEnvironment, opts: &Options) -> lean_obj::Obj = "slean_ir_note_session_env";
}
