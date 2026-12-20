//! Port of Lake's `Lake.CLI.BuiltinLint` (`src/lake/Lake/CLI/BuiltinLint.lean`): `lake lint`'s
//! builtin linting. Text-linter warnings and code quality entries are recovered from the
//! `.olean`s of the package's modules (imported at the `server` level); environment linters,
//! deferred docstring checks and package code quality checks run in `CoreM` over the imported
//! environment. Lake code is not under a heartbeat budget.
//!
//! Layouts (IR): `Args` holds `linterOverrides`, `mods`, `checks`, `srcSearchPath` and the bytes
//! `lintOnly`, `mode` (`Mode`: 0 `report`, 1 `recordExceptions`, 2 `codeQuality`); an
//! `ExceptionRecord` `file`, `pos`, `option`; `LintingOutcome` is `reported failed` (0, a byte),
//! `recorded records unlocated` (1) or `codeQualityChecks entries` (2), `DeferredCheckOutcome` its
//! first two. A `LintEntry` holds `linter`, `message`, `position?`, `file`; a
//! `CodeQualityLogEntry` `linter?`, `entry`; a `NamedEnvLinter` `toEnvLinter`, `optName`,
//! `declName`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::{ListApi, OptionApi, ProdApi};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::core_m::StateApi;
use lean_types::monad::CoreM;

lean_obj::import! {
    /// `Lean.Linter.getAllLints env`
    fn get_all_lints(env: &Obj) -> Obj = "l_Lean_Linter_getAllLints";
    /// `Lean.Linter.getAllCodeQualityEntries env`
    fn get_all_code_quality_entries(env: &Obj) -> Obj = "l_Lean_Linter_getAllCodeQualityEntries";
    /// `Lean.LeanOptions.ofArray`
    fn lean_options_of_array(opts: &Obj) -> Obj = "l_Lean_LeanOptions_ofArray";
    /// `Lean.Core.CoreM.toIO x ctx s`: the result and the final state, an exception as a user
    /// error.
    fn core_m_to_io(x: Obj, ctx: Obj, s: Obj) -> Result<Obj, IoError> = "l_Lean_Core_CoreM_toIO___redArg";
    /// `Lean.Linter.EnvLinter.getDeclsInPackage pkg` (CoreM)
    #[slot]
    fn get_decls_in_package(m: &mut CoreM<'_>, pkg: &Name) -> Result<LArray<Name>, Obj> = "l_Lean_Linter_EnvLinter_getDeclsInPackage"(pkg, m..2);
    /// `Lean.Linter.EnvLinter.getEnvLinters opts?` (CoreM)
    #[slot]
    fn get_env_linters(m: &mut CoreM<'_>, opts: &Obj) -> Result<LArray<Obj>, Obj> = "l_Lean_Linter_EnvLinter_getEnvLinters"(opts, m..2);
    /// `Lean.Linter.EnvLinter.lintCore decls linters` (CoreM)
    #[slot]
    fn lint_core(m: &mut CoreM<'_>, decls: &LArray<Name>, linters: LArray<Obj>) -> Result<LArray<Obj>, Obj> = "l_Lean_Linter_EnvLinter_lintCore"(decls, linters, m..2);
    /// `Lean.Linter.EnvLinter.formatLinterResults results decls groupByFilename whereDesc
    /// numLinters useErrorFormat` (CoreM)
    #[slot]
    fn format_linter_results(m: &mut CoreM<'_>, results: LArray<Obj>, decls: &LArray<Name>, group_by_filename: u8, where_desc: LString, num_linters: &Nat, use_error_format: u8) -> Result<Obj, Obj> = "l_Lean_Linter_EnvLinter_formatLinterResults"(results, decls, group_by_filename, where_desc, num_linters, use_error_format, m..2);
    /// `Lean.Linter.CodeQuality.getPackageChecks` (CoreM)
    #[slot]
    fn get_package_checks(m: &mut CoreM<'_>) -> Result<LArray<Obj>, Obj> = "l_Lean_Linter_CodeQuality_getPackageChecks"(m..2);
    /// `Lean.Linter.CodeQuality.runPackageChecks checks ctx` (CoreM)
    #[slot]
    fn run_package_checks(m: &mut CoreM<'_>, checks: LArray<Obj>, ctx: Obj) -> Result<Obj, Obj> = "l_Lean_Linter_CodeQuality_runPackageChecks"(checks, ctx, m..2);
    /// `Lean.Linter.CodeQuality.instToJsonEntry.toJson`
    fn entry_to_json(e: Obj) -> lean_types::lean::data::json::basic::Json = "l_Lean_Linter_CodeQuality_instToJsonEntry_toJson";
    /// `Lean.findOLean mod` (IO)
    fn find_olean(m: Name) -> Result<FilePath, IoError> = "l_Lean_findOLean";
    /// `Lean.MessageData.format msg ctx?` (BaseIO: the format itself)
    fn message_data_format(msg: Obj, ctx: Obj) -> Obj = "l_Lean_MessageData_format";
    /// `ST.Ref.get`
    fn ref_get(r: &Obj) -> Obj = "lean_st_ref_get";
    /// `Lean.CompactedRegion.free region` (IO, unsafe)
    fn compacted_region_free(region: Obj) -> Result<Obj, IoError> = "lean_compacted_region_free";
}

const REPORT: u8 = 0;
const RECORD_EXCEPTIONS: u8 = 1;
const CODE_QUALITY: u8 = 2;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn byte(o: &Obj, i: usize) -> u8 {
    o.ctor().expect("a structure").u8(i)
}

/// `Args.mode`.
fn mode(args: &Obj) -> u8 {
    byte(args, 1)
}

/// `Args.lintOnly`.
fn lint_only(args: &Obj) -> bool {
    byte(args, 0) != 0
}

/// `toString n` of a name.
fn name_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `IO.println s`.
fn println(s: &str) -> Result<(), IoError> {
    slean_init::system::init::system::io::stream_put_str_ln(
        lean_types::externs::init::system::io::get_stdout(),
        LString::new(s),
    )
    .map(drop)
}

/// `IO.print s`.
fn print(s: &str) -> Result<(), IoError> {
    // `instToStringString`: the identity
    let inst = Closure::from_fn(1, |a: Vec<Obj>| a[0].clone());
    slean_init::system::init::system::io::print(
        lean_types::init::data::to_string::basic::ToString::from_obj(inst.into_obj()),
        ::lean_obj::retype(LString::new(s)),
    )
    .map(drop)
}

/// `IO.eprintln s`.
fn eprintln(s: &str) -> Result<(), IoError> {
    slean_init::system::init::system::io::stream_put_str_ln(
        lean_types::externs::init::system::io::get_stderr(),
        LString::new(s),
    )
    .map(drop)
}

/// `Exception.error ref msg` at the `CoreM.toIO` context's reference (`.missing`).
fn error_exception(msg: Obj) -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), msg], 0).finish()
}

/// An I/O result in `CoreM` (`liftIOCore`): its error as `Exception.error ref (toString err)`.
fn core_io<T>(r: Result<T, IoError>) -> Result<T, Obj> {
    r.map_err(|e| {
        let s = slean_init::system::init::system::io_error::to_string(e);
        error_exception(
            slean_lean::data::vocab::message_format::string_to_message_data_port(s).into_obj(),
        )
    })
}

/// `{ fileName := "", fileMap := default }` and `{ env }`: the `CoreM.toIO` arguments of the
/// linting passes.
fn run_core(
    env: &Obj,
    f: impl Fn(&mut CoreM<'_>) -> Result<Obj, Obj> + Send + Sync + 'static,
) -> Result<Obj, IoError> {
    let x = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(0, move |m, _| f(m));
    let ctx = crate::toml::load::core_context(
        LString::new("").into_obj(),
        slean_lean::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    let s = crate::toml::load::core_state(env.clone());
    // `(a, s)`: the result
    let r = core_m_to_io(x.into_obj(), ctx, s)?;
    Ok(field(&r, 0).clone())
}

/// `Lake.BuiltinLint.leanOptOverrides args`: the `weak.`-prefixed linter overrides (the last for a
/// linter wins), and `internal.cmdlineSnapshots := false` when recording exceptions.
pub fn lean_opt_overrides(args: &Obj) -> Obj {
    use slean_rt::containers::TreeMapExt;
    type NameMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;
    let mut merged = NameMap::from_obj(Obj::boxed(1));
    for p in LArray::<Obj>::cast_ref(field(args, 0)).iter() {
        merged = merged.insert(
            slean_rt::containers::name::quick_cmp,
            Name::cast_ref(field(p, 0)).clone(),
            field(p, 1).clone(),
        );
    }
    let weak = Name::str(Name::anonymous(), LString::new("weak"));
    let mut base = Vec::new();
    for (n, b) in merged.foldl(Vec::new(), |mut acc, k, v| {
        acc.push((k.clone(), v.clone()));
        acc
    }) {
        let name = slean_init::core_data::init::prelude::name_append(weak.clone(), n);
        // `.ofBool b` (constructor 1, a byte)
        let value = Obj::new_ctor(1, [], 1)
            .u8(0, u8::from(b.unbox() == Some(1)))
            .finish();
        base.push(Obj::new_ctor(0, [name.into_obj(), value], 0).finish());
    }
    if mode(args) == RECORD_EXCEPTIONS {
        let n = Name::str(
            Name::str(Name::anonymous(), LString::new("internal")),
            LString::new("cmdlineSnapshots"),
        );
        let value = Obj::new_ctor(1, [], 1).u8(0, 0).finish();
        base.push(Obj::new_ctor(0, [n.into_obj(), value], 0).finish());
    }
    lean_options_of_array(&LArray::from_vec(base).into_obj())
}

/// `Lake.BuiltinLint.collectTextLints env pkgRoot` (private): the recorded text-linter entries of
/// the package's modules, the modules without any dropped.
pub fn collect_text_lints(env: &Obj, pkg_root: &Name) -> LArray<Obj> {
    let mut acc = Vec::new();
    for p in LArray::<Obj>::cast_ref(&get_all_lints(env)).iter() {
        let m = Name::cast_ref(field(p, 0));
        if slean_lean::data::data::name::is_prefix_of(pkg_root, m)
            && !LArray::<Obj>::cast_ref(field(p, 1)).is_empty()
        {
            acc.push(p.clone());
        }
    }
    LArray::from_vec(acc)
}

/// `Lake.BuiltinLint.collectRecordedCodeQuality args linterOpts env mod collectedModules`
/// (private): the recorded code quality entries of the package's modules not collected yet, and
/// the collected modules.
pub fn collect_recorded_code_quality(
    args: &Obj,
    linter_opts: &Obj,
    env: &Obj,
    m: &Name,
    collected: Obj,
) -> Obj {
    let root = slean_init::core_data::init::meta::defs::name_get_root(m);
    let mut collected =
        lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::from_obj(collected);
    let mut acc = Vec::new();
    for p in LArray::<Obj>::cast_ref(&get_all_code_quality_entries(env)).iter() {
        let n = Name::cast_ref(field(p, 0));
        if !(slean_lean::data::data::name::is_prefix_of(&root, n)
            && !slean_lean::data::data::name_map::basic::name_set_contains(&collected, n))
        {
            continue;
        }
        collected = slean_lean::data::data::name_map::basic::name_set_insert(collected, n.clone());
        for e in LArray::<Obj>::cast_ref(field(p, 1)).iter() {
            // `e.linter?.all (isLinterEnabledByOptions · linterOpts)` under `--lint-only`
            if lint_only(args) {
                if let Some(l) = LOption::<Name>::cast_ref(field(e, 0)).get() {
                    let lo = lean_types::lean::linter::init::LinterOptions::cast_ref(linter_opts);
                    if !slean_lean::elab::linter::entries::is_linter_enabled_by_options(l, lo) {
                        continue;
                    }
                }
            }
            acc.push(field(e, 1).clone());
        }
    }
    Obj::new_ctor(
        0,
        [LArray::from_vec(acc).into_obj(), collected.into_obj()],
        0,
    )
    .finish()
}

/// `Lake.BuiltinLint.getIsModule modData` (private): whether the module participates in the
/// module system.
pub fn get_is_module(mod_data: &Obj) -> bool {
    // `ModuleData.isModule` (byte 0 after five objects)
    byte(mod_data, 0) != 0
}

/// `Lake.BuiltinLint.recordedMarker` (private).
pub const RECORDED_MARKER: &str = "-- recorded by `lake lint --record-exceptions`";

/// `Lake.BuiltinLint.recordedMarker` (private), as the constant's value.
pub fn recorded_marker() -> LString {
    LString::new(RECORDED_MARKER)
}

/// `Lake.BuiltinLint.isIndentChar c` (private).
pub fn is_indent_char(c: u32) -> bool {
    c == u32::from(' ') || c == u32::from('\t')
}

/// `Lake.BuiltinLint.leadingWhitespace line` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.leadingWhitespace",
    boxed
)]
pub fn leading_whitespace(line: &LString) -> LString {
    let s: String = line
        .as_str()
        .chars()
        .take_while(|&c| is_indent_char(u32::from(c)))
        .collect();
    LString::new(&s)
}

/// `Lake.BuiltinLint.recordExceptionsToFiles records` (private): before every flagged declaration
/// a `set_option <linter> false in <marker>` line per option (deduplicated, sorted by name).
#[lean_obj::lean_export(
    "_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.recordExceptionsToFiles",
    io,
    boxed,
    types(ret = "()")
)]
pub fn record_exceptions_to_files(records: &LArray<Obj>) -> Result<Obj, IoError> {
    // `byFile`: the records per file, in the `HashMap`'s order (by the file's string hash).
    let mut by_file: Vec<(String, FilePath, Vec<(Nat, Name)>)> = Vec::new();
    for r in records.iter() {
        let file = FilePath::cast_ref(field(r, 0)).clone();
        let key = file.to_string().as_str().to_string();
        let line = Nat::cast_ref(field(field(r, 1), 0)).clone();
        let opt = Name::cast_ref(field(r, 2)).clone();
        match by_file.iter_mut().find(|(k, _, _)| *k == key) {
            Some((_, _, v)) => v.push((line, opt)),
            None => by_file.push((key, file, vec![(line, opt)])),
        }
    }
    for (_, file, line_opts) in hash_map_order(by_file) {
        // Options deduplicated per line.
        let mut per_line: Vec<(Nat, Vec<Name>)> = Vec::new();
        for (ln, opt) in &line_opts {
            match per_line.iter_mut().find(|(l, _)| l == ln) {
                Some((_, cur)) => {
                    if !cur
                        .iter()
                        .any(|o| lean_types::externs::init::prelude::name_beq(o, opt))
                    {
                        cur.push(opt.clone());
                    }
                }
                None => per_line.push((ln.clone(), vec![opt.clone()])),
            }
        }
        let content = match slean_init::system::init::system::io::read_file(&file) {
            Ok(c) => c,
            Err(_) => {
                eprintln(&format!(
                    "warning: could not read `{}`; skipping its {} exception(s)",
                    file.to_string().as_str(),
                    line_opts.len()
                ))?;
                continue;
            }
        };
        let mut lines: Vec<String> = content.as_str().split('\n').map(str::to_string).collect();
        // Target lines back to front, so insertions do not move earlier ones.
        per_line.sort_by(|a, b| b.0.cmp(&a.0));
        let mut inserted = 0usize;
        for (ln, mut opts) in per_line {
            // `ln - 1`, truncated at 0
            let Some(idx) = ln.to_u64().map(|l| l.saturating_sub(1) as usize) else {
                continue;
            };
            if idx < lines.len() {
                insert_options(&mut lines, idx, &mut opts, &mut inserted);
            }
        }
        if inserted > 0 {
            println(&format!(
                "recording {inserted} exception{} in {}",
                if inserted == 1 { "" } else { "s" },
                file.to_string().as_str()
            ))?;
            slean_init::system::init::system::io::write_file(
                &file,
                &LString::new(&lines.join("\n")),
            )?;
        }
    }
    Ok(Obj::boxed(0))
}

/// The `set_option` lines of a flagged line's options, inserted before it.
fn insert_options(lines: &mut Vec<String>, idx: usize, opts: &mut [Name], inserted: &mut usize) {
    let indent = leading_whitespace(&LString::new(&lines[idx]));
    opts.sort_by(|a, b| name_string(a).cmp(&name_string(b)));
    let new_lines: Vec<String> = opts
        .iter()
        .map(|o| {
            format!(
                "{}set_option {} false in {RECORDED_MARKER}",
                indent.as_str(),
                name_string(o)
            )
        })
        .collect();
    *inserted += new_lines.len();
    lines.splice(idx..idx, new_lines);
}

/// A `Std.HashMap String _`'s `toArray` order of entries inserted in order (an insert of a present
/// key replaces its value in place).
fn hash_map_order<T>(entries: Vec<(String, FilePath, T)>) -> Vec<(String, FilePath, T)> {
    use slean_rt::containers::hash_map::HashMapExt;
    type Map = lean_types::lean_std::data::hash_map::basic::HashMap<lean_obj::Lean<StrKey>, Obj>;
    let mut m = Map::empty();
    for (i, (k, _, _)) in entries.iter().enumerate() {
        m = m.insert(
            lean_obj::Lean::<StrKey>::from_obj(LString::new(k).into_obj()),
            Nat::from_u64(i as u64).into_obj(),
        );
    }
    let order: Vec<usize> = m.fold(Vec::new(), |mut acc, _, v| {
        acc.push(Nat::cast_ref(v).to_u64().expect("an index") as usize);
        acc
    });
    let mut slots: Vec<Option<(String, FilePath, T)>> = entries.into_iter().map(Some).collect();
    order
        .into_iter()
        .map(|i| slots[i].take().expect("each entry once"))
        .collect()
}

/// `Lake.BuiltinLint.describeSite site` (private).
pub fn describe_site(site: &Obj) -> String {
    let c = site.ctor().expect("a DeferredCheckSite");
    if c.tag() == 0 {
        format!(
            "the docstring of `{}`",
            name_string(Name::cast_ref(c.field(0)))
        )
    } else {
        let i = Nat::cast_ref(c.field(0)).add(&Nat::from_u64(1));
        format!("module docstring #{i}")
    }
}

/// `Lake.BuiltinLint.describeSite site` (private), as the declaration.
pub fn describe_site_port(site: Obj) -> LString {
    LString::new(&describe_site(&site))
}

// ----- Outcomes

/// `LintingOutcome.reported failed` / `DeferredCheckOutcome.reported failed`.
fn reported(failed: bool) -> Obj {
    Obj::new_ctor(0, [], 1).u8(0, u8::from(failed)).finish()
}

/// `LintingOutcome.recorded records unlocated` / `DeferredCheckOutcome.recorded`.
fn recorded(records: Vec<Obj>, unlocated: bool) -> Obj {
    Obj::new_ctor(1, [LArray::from_vec(records).into_obj()], 1)
        .u8(0, u8::from(unlocated))
        .finish()
}

/// `LintingOutcome.codeQualityChecks entries`.
fn code_quality_checks(entries: Vec<Obj>) -> Obj {
    Obj::new_ctor(2, [LArray::from_vec(entries).into_obj()], 0).finish()
}

/// `{ file, pos, option }`.
fn exception_record(file: Obj, pos: Obj, option: Obj) -> Obj {
    Obj::new_ctor(0, [file, pos, option], 0).finish()
}

/// A code quality entry `{ name, source, value := .scalar count.toFloat }`.
fn scalar_entry(name: &Name, source: Obj, count: u64) -> Obj {
    let value = Obj::new_ctor(0, [], 8).f64(0, count as f64).finish();
    Obj::new_ctor(
        0,
        [LString::new(&name_string(name)).into_obj(), source, value],
        0,
    )
    .finish()
}

/// `linter.doc.deferred`.
fn deferred_option() -> &'static lean_types::lean::data::options::Option<lean_types::Boxed<bool>> {
    slean_lean::lean_globals::lean::elab::doc_string::builtin::postponed::DEFERRED.get()
}

/// `sp.findWithExt "lean" mod`.
fn find_lean(sp: &Obj, m: &Name) -> Result<Option<FilePath>, IoError> {
    let r = slean_lean::data::util::path::find_with_ext(
        lean_types::List::from_obj(sp.clone()),
        &LString::new("lean"),
        m.clone(),
    )?;
    Ok(r.get().cloned())
}

/// `msg.toString`.
fn msg_string(msg: &Obj) -> String {
    slean_lean::data::vocab::message_format::message_to_string(
        lean_types::lean::message::MessageData::cast_ref(msg).clone(),
    )
    .as_str()
    .to_string()
}

/// `(← getEnv)` in `CoreM`.
fn core_env(m: &mut CoreM<'_>) -> Obj {
    m.with_state(|s| s.env().clone().into_obj())
}

/// A generic monadic action instantiated at `CoreM`, run on the handle.
fn run_action(m: &mut CoreM<'_>, act: Obj) -> Result<Obj, Obj> {
    Closure::cast_ref(&act).call(m, vec![])
}

/// `findDeclarationRanges? declName` at `CoreM`.
fn find_declaration_ranges_q(m: &mut CoreM<'_>, decl: &Name) -> Result<Option<Obj>, Obj> {
    let monad = slean_lean::lean_globals::lean::core_m::INST_MONAD_CORE_M
        .get()
        .clone();
    let menv = slean_lean::lean_globals::lean::core_m::INST_MONAD_ENV_CORE_M
        .get()
        .clone();
    let env = lean_types::lean::environment::LeanEnvironment::from_obj(core_env(m));
    let is_rec = run_action(
        m,
        slean_lean::env::monad_env::is_rec(monad.clone(), menv.clone(), decl.clone()),
    )?;
    let target = if slean_lean::core::aux_recursor::is_aux_recursor(env.clone(), decl.clone())
        || slean_lean::core::aux_recursor::is_no_confusion(env, decl.clone())
        || is_rec.unbox() == Some(1)
    {
        slean_lean::data::data::name::get_prefix(decl)
    } else {
        decl.clone()
    };
    let ranges = run_action(
        m,
        slean_lean::env::declaration_range::find_declaration_ranges_core_q(monad, menv, target),
    )?;
    if let Some(r) = LOption::<Obj>::cast_ref(&ranges).get() {
        return Ok(Some(r.clone()));
    }
    // `(← builtinDeclRanges.get).find? declName`
    let builtin =
        ref_get(slean_lean::lean_globals::lean::declaration_range::BUILTIN_DECL_RANGES.get());
    Ok(
        slean_lean::data::data::name_map::basic::name_map_find_q(&builtin, decl)
            .get()
            .cloned(),
    )
}

/// `findModuleOf? declName` at `CoreM`: the module of an existing declaration.
fn find_module_of_q(m: &mut CoreM<'_>, decl: &Name) -> Result<Option<Name>, Obj> {
    let env = lean_types::lean::environment::LeanEnvironment::from_obj(core_env(m));
    // `discard <| getConstInfo declName`: the declaration exists.
    if !slean_lean::env::environment::contains(env.clone(), decl.clone(), false) {
        let msg = slean_lean::data::vocab::message_format::string_to_message_data_port(
            LString::new(&format!("unknown constant '{}'", name_string(decl))),
        );
        return Err(error_exception(msg.into_obj()));
    }
    Ok(
        slean_lean::env::environment::get_module_idx_for_q(&env, decl)
            .get()
            .and_then(|i| {
                let names = slean_lean::env::environment::all_imported_module_names(&env);
                names.get(i.to_u64()? as usize).cloned()
            }),
    )
}

/// `Lake.BuiltinLint.runTextLinters args linterOpts env mod` (private): the recorded text-linter
/// warnings of the package's modules, by mode.
pub fn run_text_linters(
    args: &Obj,
    linter_opts: &Obj,
    env: &Obj,
    m: &Name,
) -> Result<Obj, IoError> {
    let root = slean_init::core_data::init::meta::defs::name_get_root(m);
    let lo = lean_types::lean::linter::init::LinterOptions::cast_ref(linter_opts);
    let mut groups: Vec<(Name, Vec<Obj>)> = collect_text_lints(env, &root)
        .iter()
        .map(|p| {
            (
                Name::cast_ref(field(p, 0)).clone(),
                LArray::<Obj>::cast_ref(field(p, 1))
                    .iter()
                    .cloned()
                    .collect(),
            )
        })
        .collect();
    if lint_only(args) {
        groups = groups
            .into_iter()
            .filter_map(|(m, es)| {
                let es: Vec<Obj> = es
                    .into_iter()
                    .filter(|e| {
                        slean_lean::elab::linter::entries::is_linter_enabled_by_options(
                            Name::cast_ref(field(e, 0)),
                            lo,
                        )
                    })
                    .collect();
                (!es.is_empty()).then_some((m, es))
            })
            .collect();
    }
    let failed = !groups.is_empty();
    match mode(args) {
        REPORT => {
            for (m, es) in &groups {
                println(&format!(
                    "-- Text linter diagnostics in {}:",
                    name_string(m)
                ))?;
                for e in es {
                    let msg =
                        lean_types::lean::message::SerialMessage::cast_ref(field(e, 1)).clone();
                    print(
                        slean_lean::data::vocab::message_format::serial_message_to_string(
                            msg, false,
                        )
                        .as_str(),
                    )?;
                }
            }
            Ok(reported(failed))
        }
        RECORD_EXCEPTIONS => {
            let mut records = Vec::new();
            let mut unlocated = false;
            for (m, es) in &groups {
                for e in es {
                    match LOption::<Obj>::cast_ref(field(e, 2)).get() {
                        Some(pos) => records.push(exception_record(
                            field(e, 3).clone(),
                            pos.clone(),
                            field(e, 0).clone(),
                        )),
                        None => {
                            eprintln(&format!(
                                "warning: could not determine the command position of a `{}` text-linter warning in `{}`; skipping its exception",
                                name_string(Name::cast_ref(field(e, 0))),
                                name_string(m)
                            ))?;
                            unlocated = true;
                        }
                    }
                }
            }
            Ok(recorded(records, unlocated))
        }
        _ => {
            let mut entries = Vec::new();
            for (m, es) in &groups {
                // `counts : NameMap Nat`, iterated in its order
                let mut counts: Vec<(Name, u64)> = Vec::new();
                for e in es {
                    let l = Name::cast_ref(field(e, 0));
                    match counts
                        .iter_mut()
                        .find(|(n, _)| lean_types::externs::init::prelude::name_beq(n, l))
                    {
                        Some((_, c)) => *c += 1,
                        None => counts.push((l.clone(), 1)),
                    }
                }
                counts.sort_by(|a, b| slean_rt::containers::name::quick_cmp(&a.0, &b.0));
                for (linter, count) in counts {
                    let source = Obj::new_ctor(0, [m.clone().into_obj()], 0).finish();
                    entries.push(scalar_entry(&linter, source, count));
                }
            }
            Ok(code_quality_checks(entries))
        }
    }
}

/// `Lake.BuiltinLint.deferredSitePos? failMod site` (private, `CoreM`): where to record an
/// exception for a docstring whose deferred check failed.
pub fn deferred_site_pos_q(
    m: &mut CoreM<'_>,
    fail_mod: &Name,
    site: &Obj,
) -> Result<Option<Obj>, Obj> {
    let c = site.ctor().expect("a DeferredCheckSite");
    if c.tag() == 0 {
        // `(← findDeclarationRanges? n).map (·.range.pos)`
        Ok(find_declaration_ranges_q(m, Name::cast_ref(c.field(0)))?
            .map(|r| field(field(&r, 0), 0).clone()))
    } else {
        let env = lean_types::lean::environment::LeanEnvironment::from_obj(core_env(m));
        let Some(snippets) =
            slean_lean::parser::safe::doc_extension::rest::get_verso_module_doc_q(&env, fail_mod)
                .get()
                .cloned()
        else {
            return Ok(None);
        };
        let i = Nat::cast_ref(c.field(0)).to_u64();
        Ok(
            i.and_then(|i| snippets.get(i as usize).map(|s| s.as_obj().clone()))
                .map(|s| field(field(&s, 2), 0).clone()),
        )
    }
}

/// `Lake.BuiltinLint.runDeferredChecks args linterOpts sp env pkgRoot docCheckedModules`
/// (private): the deferred docstring checks of the package's modules not checked yet, and the
/// checked modules.
pub fn run_deferred_checks(
    args: &Obj,
    linter_opts: &Obj,
    sp: Obj,
    env: Obj,
    pkg_root: Name,
    doc_checked: Obj,
) -> Result<Obj, IoError> {
    let lo = lean_types::lean::linter::init::LinterOptions::cast_ref(linter_opts);
    let selected = if lint_only(args) {
        let name = Name::cast_ref(field(deferred_option().as_obj(), 0)).clone();
        slean_lean::elab::linter::entries::is_linter_enabled_by_options(&name, lo)
    } else {
        slean_lean::elab::linter::entries::get_linter_value(deferred_option(), lo)
    };
    if !selected {
        let outcome = if mode(args) == RECORD_EXCEPTIONS {
            recorded(vec![], false)
        } else {
            reported(false)
        };
        return Ok(Obj::new_ctor(0, [outcome, doc_checked], 0).finish());
    }
    let record = mode(args) == RECORD_EXCEPTIONS;
    let (root, checked, sp2) = (
        lean_obj::Shared::new(pkg_root.clone()),
        lean_obj::Shared::new(doc_checked.clone()),
        lean_obj::Shared::new(sp.clone()),
    );
    let outcome = run_core(&env, move |m| {
        let (root2, checked2) = (root.clone(), checked.clone());
        let sp2 = sp2.get().clone();
        // `fun m => pkgRoot.isPrefixOf m && !docCheckedModules.contains m`
        let in_package = Closure::from_fn(1, move |a: Vec<Obj>| {
            let n = Name::cast_ref(&a[0]);
            let set = lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::cast_ref(
                checked2.get(),
            );
            let b = slean_lean::data::data::name::is_prefix_of(root2.get(), n)
                && !slean_lean::data::data::name_map::basic::name_set_contains(set, n);
            Obj::boxed(usize::from(b))
        });
        // `fun c => return getLinterValue linter.doc.deferred (← c.options.toLinterOptions)`
        let should_check = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(1, |m, a| {
            let monad = slean_lean::lean_globals::lean::core_m::INST_MONAD_CORE_M
                .get()
                .clone();
            let menv = slean_lean::lean_globals::lean::core_m::INST_MONAD_ENV_CORE_M
                .get()
                .clone();
            let opts = lean_types::lean::data::options::Options::cast_ref(field(&a[0], 6)).clone();
            let lo = run_action(
                m,
                slean_lean::elab::linter::init::generic_entries::to_linter_options(
                    monad, menv, opts,
                ),
            )?;
            let lo = lean_types::lean::linter::init::LinterOptions::cast_ref(&lo);
            Ok(Obj::boxed(usize::from(
                slean_lean::elab::linter::entries::get_linter_value(deferred_option(), lo),
            )))
        });
        let failures = slean_lean::doc::elab::doc_string::builtin::postponed::run(
            m,
            in_package.into_obj(),
            should_check.into_obj(),
        )
        .map_err(|e| e.into_obj())?;
        let deferred_name = name_string(Name::cast_ref(field(deferred_option().as_obj(), 0)));
        if record {
            let mut recs = Vec::new();
            let mut unlocated = false;
            for f in failures.iter() {
                let fail_mod = f.fst().clone();
                let c = f.snd().fst().as_obj().clone();
                match deferred_site_pos_q(m, &fail_mod, field(&c, 0))? {
                    Some(pos) => match core_io(find_lean(&sp2, &fail_mod))? {
                        Some(file) => recs.push(exception_record(
                            file.into_obj(),
                            pos,
                            field(deferred_option().as_obj(), 0).clone(),
                        )),
                        None => {
                            core_io(eprintln(&format!(
                                "warning: could not locate source file for `{}` to record a `{deferred_name}` exception",
                                name_string(&fail_mod)
                            )))?;
                            unlocated = true;
                        }
                    },
                    None => {
                        core_io(eprintln(&format!(
                            "warning: could not determine the position of {} in `{}`; cannot record a `{deferred_name}` exception",
                            describe_site(field(&c, 0)),
                            name_string(&fail_mod)
                        )))?;
                        unlocated = true;
                    }
                }
            }
            Ok(recorded(recs, unlocated))
        } else {
            for f in failures.iter() {
                let fail_mod = f.fst().clone();
                let c = f.snd().fst().as_obj().clone();
                let msg = f.snd().snd().as_obj().clone();
                let source = LString::cast_ref(field(&c, 2));
                let context = if source.as_str().is_empty() {
                    String::new()
                } else {
                    format!(" ({})", source.as_str())
                };
                match core_io(find_lean(&sp2, &fail_mod))? {
                    Some(file) => core_io(eprintln(&format!(
                        "{}: error: in {}{context}: {}",
                        file.to_string().as_str(),
                        describe_site(field(&c, 0)),
                        msg_string(&msg)
                    )))?,
                    None => core_io(eprintln(&format!(
                        "error: in module `{}`, in {}{context}: {}",
                        name_string(&fail_mod),
                        describe_site(field(&c, 0)),
                        msg_string(&msg)
                    )))?,
                }
            }
            Ok(reported(!failures.is_empty()))
        }
    })?;
    // This target's transitive imports in the package: later targets do not re-run their checks.
    let mut checked =
        lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::from_obj(doc_checked);
    let env = lean_types::lean::environment::LeanEnvironment::from_obj(env);
    let header = slean_lean::env::environment::header(&env);
    for n in lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
        .clone()
        .iter()
    {
        if slean_lean::data::data::name::is_prefix_of(&pkg_root, n) {
            checked = slean_lean::data::data::name_map::basic::name_set_insert(checked, n.clone());
        }
    }
    Ok(Obj::new_ctor(0, [outcome, checked.into_obj()], 0).finish())
}

/// `Lake.BuiltinLint.runEnvironmentLinters args linterOpts sp env mod` (private): the
/// registered environment linters (the enabled ones under `--lint-only`) over the package's
/// declarations, by mode.
pub fn run_environment_linters(
    args: &Obj,
    linter_opts: Obj,
    sp: Obj,
    env: Obj,
    m: Name,
) -> Result<Obj, IoError> {
    let (args, mode) = (args.clone(), mode(args));
    let (args, linter_opts, sp, m) = (
        lean_obj::Shared::new(args),
        lean_obj::Shared::new(linter_opts),
        lean_obj::Shared::new(sp),
        lean_obj::Shared::new(m),
    );
    run_core(&env, move |cm| {
        let (args, linter_opts, sp, m) = (
            args.get().clone(),
            linter_opts.get().clone(),
            sp.get().clone(),
            m.get().clone(),
        );
        let root = slean_init::core_data::init::meta::defs::name_get_root(&m);
        let decls = get_decls_in_package(cm, &root)?;
        let opts = if lint_only(&args) {
            lean_types::Option::some(linter_opts.clone()).into_obj()
        } else {
            Obj::boxed(0)
        };
        let linters = get_env_linters(cm, &opts)?;
        if linters.is_empty() && mode == REPORT {
            core_io(println(&format!(
                "-- No environment linters were run for {}.",
                name_string(&m)
            )))?;
            return Ok(reported(false));
        }
        let num_linters = linters.len();
        let results = lint_core(cm, &decls, linters)?;
        // `results.any (!·.2.isEmpty)`: a linter with findings
        let failed = results.iter().any(|p| hash_map_size(field(p, 1)) != 0);
        let main = {
            let env = lean_types::lean::environment::LeanEnvironment::from_obj(core_env(cm));
            slean_lean::env::environment::main_module(&env)
        };
        match mode {
            REPORT => {
                if failed {
                    let fmt = format_linter_results(
                        cm,
                        results,
                        &decls,
                        1,
                        LString::new(&format!("in {}", name_string(&m))),
                        &Nat::from_u64(num_linters as u64),
                        1,
                    )?;
                    core_io(print(&msg_string(&fmt)))?;
                } else {
                    core_io(println(&format!(
                        "-- Environment linting passed for {}.",
                        name_string(&m)
                    )))?;
                }
                Ok(reported(failed))
            }
            RECORD_EXCEPTIONS => {
                let mut recs = Vec::new();
                let mut unlocated = false;
                for p in results.iter() {
                    let opt_name = Name::cast_ref(field(field(p, 0), 1)).clone();
                    for decl in hash_map_keys(field(p, 1)) {
                        match find_declaration_ranges_q(cm, &decl)? {
                            Some(ranges) => {
                                let decl_mod =
                                    find_module_of_q(cm, &decl)?.unwrap_or_else(|| main.clone());
                                match core_io(find_lean(&sp, &decl_mod))? {
                                    Some(file) => recs.push(exception_record(
                                        file.into_obj(),
                                        field(field(&ranges, 0), 0).clone(),
                                        opt_name.clone().into_obj(),
                                    )),
                                    None => {
                                        core_io(eprintln(&format!(
                                            "warning: could not locate source file for `{}` to record a `{}` exception",
                                            name_string(&decl_mod),
                                            name_string(&opt_name)
                                        )))?;
                                        unlocated = true;
                                    }
                                }
                            }
                            None => {
                                core_io(eprintln(&format!(
                                    "warning: no declaration range for `{}`; cannot record a `{}` exception",
                                    name_string(&decl),
                                    name_string(&opt_name)
                                )))?;
                                unlocated = true;
                            }
                        }
                    }
                }
                Ok(recorded(recs, unlocated))
            }
            _ => {
                let mut entries = Vec::new();
                for p in results.iter() {
                    let opt_name = Name::cast_ref(field(field(p, 0), 1)).clone();
                    // `(module, declaration) → count`, ordered by the modules then the names
                    let mut counts: Vec<((Name, Name), u64)> = Vec::new();
                    for decl in hash_map_keys(field(p, 1)) {
                        let decl_mod = find_module_of_q(cm, &decl)?.unwrap_or_else(|| main.clone());
                        match counts.iter_mut().find(|((a, b), _)| {
                            lean_types::externs::init::prelude::name_beq(a, &decl_mod)
                                && lean_types::externs::init::prelude::name_beq(b, &decl)
                        }) {
                            Some((_, c)) => *c += 1,
                            None => counts.push(((decl_mod, decl), 1)),
                        }
                    }
                    counts.sort_by(|((a1, a2), _), ((b1, b2), _)| {
                        slean_rt::containers::name::quick_cmp(a1, b1)
                            .then(slean_rt::containers::name::quick_cmp(a2, b2))
                    });
                    for ((decl_mod, decl), count) in counts {
                        let source =
                            Obj::new_ctor(1, [decl_mod.into_obj(), decl.into_obj()], 0).finish();
                        entries.push(scalar_entry(&opt_name, source, count));
                    }
                }
                Ok(code_quality_checks(entries))
            }
        }
    })
}

/// A `Std.HashMap Name _`'s size.
fn hash_map_size(m: &Obj) -> usize {
    use slean_rt::containers::hash_map::HashMapExt;
    lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::cast_ref(m).size()
}

/// A `Std.HashMap Name _`'s keys, in `toArray` order.
fn hash_map_keys(m: &Obj) -> Vec<Name> {
    use slean_rt::containers::hash_map::HashMapExt;
    lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::cast_ref(m).fold(
        Vec::new(),
        |mut acc, k, _| {
            acc.push(k.clone());
            acc
        },
    )
}

/// `Lake.BuiltinLint.runPackageCodeQualityChecks sp env mod` (private): the registered package
/// code quality checks over the package of `mod`; their errors on standard error.
pub fn run_package_code_quality_checks(sp: Obj, env: Obj, m: Name) -> Result<Obj, IoError> {
    let (sp, m) = (lean_obj::Shared::new(sp), lean_obj::Shared::new(m));
    let r = run_core(&env, move |cm| {
        let (sp, m) = (sp.get().clone(), m.get().clone());
        let checks = get_package_checks(cm)?;
        let ctx = Obj::new_ctor(0, [sp.clone(), m.clone().into_obj()], 0).finish();
        let result = run_package_checks(cm, checks, ctx)?;
        let (outcome, errors) = (
            field(&result, 0).clone(),
            LArray::<Obj>::cast_ref(field(&result, 1)).clone(),
        );
        let failed = !errors.is_empty();
        for e in errors.iter() {
            let fmt = message_data_format(e.clone(), Obj::boxed(0));
            core_io(eprintln(
                slean_init::core_data::init::data::format::basic::pretty(
                    lean_types::init::data::format::basic::Format::from_obj(fmt),
                    &Nat::from_u64(120),
                    Nat::from_u64(0),
                    Nat::from_u64(0),
                )
                .as_str(),
            ))?;
        }
        Ok(Obj::new_ctor(0, [outcome, Obj::boxed(usize::from(failed))], 0).finish())
    })?;
    // `⟨outcome, anyFailed⟩`
    let failed = field(&r, 1).unbox() == Some(1);
    Ok(Obj::new_ctor(0, [field(&r, 0).clone()], 1)
        .u8(0, u8::from(failed))
        .finish())
}

/// A `String` key of a `Std.HashMap` (`Hashable String`, `BEq String`).
pub struct StrKey;

impl lean_obj::Kind for StrKey {
    type View<'a> = &'a str;
    fn view(o: &Obj) -> &str {
        LString::cast_ref(o).as_str()
    }
    fn matches(o: &Obj) -> bool {
        o.unbox().is_none()
    }
}

impl lean_obj::HashEq for StrKey {
    fn lean_hash(o: &Obj) -> u64 {
        slean_rt::string::hash(LString::cast_ref(o))
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        LString::cast_ref(a).as_str() == LString::cast_ref(b).as_str()
    }
}

/// `{ module := m }`: an import with the defaults (`importAll := false`, `isExported := true`,
/// `isMeta := false`).
fn import_of(m: Name) -> Obj {
    Obj::new_ctor(0, [m.into_obj()], 3)
        .u8(0, 0)
        .u8(1, 1)
        .u8(2, 0)
        .finish()
}

/// `Lake.BuiltinLint.run args`: builtin linting of the root modules, by mode; the exit code.
#[lean_obj::lean_export("Lake.BuiltinLint.run", io, boxed)]
pub fn run(args: Obj) -> Result<u32, IoError> {
    let mods: Vec<Name> = LArray::<Name>::cast_ref(field(&args, 1))
        .iter()
        .cloned()
        .collect();
    if mods.is_empty() {
        eprintln("lake lint: no modules specified for builtin linting")?;
        return Ok(1);
    }
    let env_linter_module = import_of(Name::str(
        Name::str(
            Name::str(Name::anonymous(), LString::new("Lean")),
            LString::new("Linter"),
        ),
        LString::new("EnvLinter"),
    ));
    let check_imports: Vec<Obj> = LArray::<Name>::cast_ref(field(&args, 2))
        .iter()
        .map(|c| import_of(c.clone()))
        .collect();
    // `args.srcSearchPath ++ (← getSrcSearchPath)`
    let mut sp: Vec<FilePath> = lean_types::List::<FilePath>::cast_ref(field(&args, 3))
        .iter()
        .cloned()
        .collect();
    sp.extend(
        slean_lean::data::util::path::get_src_search_path()?
            .iter()
            .cloned(),
    );
    let sp = lean_types::List::from_vec(sp).into_obj();
    let mut any_failed = false;
    let mut any_unlocated = false;
    let mut records: Vec<Obj> = Vec::new();
    let mut entries: Vec<Obj> = Vec::new();
    let mut doc_checked = slean_lean::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
        .get()
        .clone()
        .into_obj();
    let mut metrics_collected =
        slean_lean::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
            .get()
            .clone()
            .into_obj();
    for m in &mods {
        drop(slean_lean::data::util::importing_flag::enable_initializers_execution());
        // The `.olean` header tells whether `m` is a module-system module: import at the server
        // level then, as `processHeaderCore` does, exposing `lintLogExt`'s state. spec 017 FR46: a
        // module held natively (its own `.slean`, a store) has no `.olean`: its parts are read as
        // `lean`'s imports read them.
        let mod_file = find_olean(m.clone())?;
        // The header read stays referenced until the end of the iteration, as before: the import
        // below maps the module's `.olean` again at its base address, where it is then dropped.
        let header;
        let is_module = if !std::path::Path::new(mod_file.to_string().as_str()).exists() {
            // Held natively: its regions are kept (they may be decoded in memory), not freed.
            header = slean_lean::env::module_data::read_module_data_parts_of_mod(m.clone())?;
            let Some(first) = header.iter().next() else {
                return Err(lean_types::init::system::io_error::ErrorApi::user_error(
                    LString::new(&format!(
                        "{}: no module data",
                        mod_file.to_string().as_str()
                    )),
                ));
            };
            get_is_module(first.fst().as_obj())
        } else {
            let data = slean_lean::env::module_data::read_module_data(&mod_file)?;
            let is_module = get_is_module(data.fst().as_obj());
            compacted_region_free(data.snd().as_obj().clone())?;
            header = LArray::from_vec(vec![data]);
            is_module
        };
        // `OLeanLevel.server` (1) or `.private` (2)
        let level = if is_module { 1 } else { 2 };
        let mut imports = vec![import_of(m.clone()), env_linter_module.clone()];
        imports.extend(check_imports.iter().cloned());
        let env = slean_lean::env::module_data::import_modules(
            LArray::from_vec(
                imports
                    .into_iter()
                    .map(lean_types::lean::setup::Import::from_obj)
                    .collect(),
            ),
            slean_lean::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
            1024,
            LArray::new(),
            false,
            true,
            lean_types::lean::environment::OLeanLevel::from_repr(level),
            Obj::boxed(1),
        )?
        .into_obj();
        // The overrides as linter options, with the environment's linter sets.
        let mut overrides = slean_lean::lean_globals::lean::data::options::EMPTY
            .get()
            .clone();
        for p in LArray::<Obj>::cast_ref(field(&args, 0)).iter() {
            overrides = slean_lean::data::data::options::set_bool(
                overrides,
                Name::cast_ref(field(p, 0)).clone(),
                field(p, 1).unbox() == Some(1),
            );
        }
        let overrides = lean_obj::Shared::new(overrides);
        let linter_opts = run_core(&env, move |cm| {
            let monad = slean_lean::lean_globals::lean::core_m::INST_MONAD_CORE_M
                .get()
                .clone();
            let menv = slean_lean::lean_globals::lean::core_m::INST_MONAD_ENV_CORE_M
                .get()
                .clone();
            run_action(
                cm,
                slean_lean::elab::linter::init::generic_entries::to_linter_options(
                    monad,
                    menv,
                    overrides.get().clone(),
                ),
            )
        })?;
        match_outcome(
            &run_text_linters(&args, &linter_opts, &env, m)?,
            &mut any_failed,
            &mut any_unlocated,
            &mut records,
            &mut entries,
        );
        match_outcome(
            &run_environment_linters(
                &args,
                linter_opts.clone(),
                sp.clone(),
                env.clone(),
                m.clone(),
            )?,
            &mut any_failed,
            &mut any_unlocated,
            &mut records,
            &mut entries,
        );
        if mode(&args) == CODE_QUALITY {
            let r = collect_recorded_code_quality(&args, &linter_opts, &env, m, metrics_collected);
            metrics_collected = field(&r, 1).clone();
            entries.extend(LArray::<Obj>::cast_ref(field(&r, 0)).iter().cloned());
            let pc = run_package_code_quality_checks(sp.clone(), env.clone(), m.clone())?;
            entries.extend(LArray::<Obj>::cast_ref(field(&pc, 0)).iter().cloned());
            if byte(&pc, 0) != 0 {
                any_failed = true;
            }
        } else {
            let root = slean_init::core_data::init::meta::defs::name_get_root(m);
            let r = run_deferred_checks(
                &args,
                &linter_opts,
                sp.clone(),
                env.clone(),
                root,
                doc_checked,
            )?;
            doc_checked = field(&r, 1).clone();
            match_outcome(
                field(&r, 0),
                &mut any_failed,
                &mut any_unlocated,
                &mut records,
                &mut entries,
            );
        }
    }
    match mode(&args) {
        REPORT => Ok(u32::from(any_failed)),
        RECORD_EXCEPTIONS => {
            record_exceptions_to_files(&LArray::from_vec(records))?;
            Ok(u32::from(any_unlocated))
        }
        _ => {
            for e in entries {
                let j = entry_to_json(e);
                println(slean_lean::data::data::json::pretty(j, &Nat::from_u64(80)).as_str())?;
            }
            Ok(u32::from(any_failed))
        }
    }
}

/// A linting outcome folded into the run's state.
fn match_outcome(
    outcome: &Obj,
    any_failed: &mut bool,
    any_unlocated: &mut bool,
    records: &mut Vec<Obj>,
    entries: &mut Vec<Obj>,
) {
    let c = outcome.ctor().expect("an outcome");
    match c.tag() {
        0 => *any_failed = *any_failed || c.u8(0) != 0,
        1 => {
            records.extend(LArray::<Obj>::cast_ref(c.field(0)).iter().cloned());
            if c.u8(0) != 0 {
                *any_unlocated = true;
            }
        }
        _ => entries.extend(LArray::<Obj>::cast_ref(c.field(0)).iter().cloned()),
    }
}

/// `Lake.BuiltinLint.instBEqMode.beq` (derived).
pub fn inst_beq_mode_beq(a: u8, b: u8) -> bool {
    a == b
}

// ----- Port entries: the declarations at their compiled types.

use lean_types::lean::environment::{LeanEnvironment, ModuleData};
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean_std::data::tree_set::basic::TreeSet;

/// `Lake.BuiltinLint.leanOptOverrides args`.
#[lean_obj::lean_export("Lake.BuiltinLint.leanOptOverrides", boxed)]
pub fn lean_opt_overrides_port(args: &Obj) -> lean_types::lean::util::lean_options::LeanOptions {
    lean_types::lean::util::lean_options::LeanOptions::from_obj(lean_opt_overrides(args))
}

/// `Lake.BuiltinLint.collectTextLints env pkgRoot` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.collectTextLints",
    boxed
)]
pub fn collect_text_lints_port(
    env: &LeanEnvironment,
    pkg_root: &Name,
) -> LArray<lean_types::Prod<Name, LArray<lean_types::lean::linter::persistent_lint_log::LintEntry>>>
{
    LArray::from_obj(collect_text_lints(env.as_obj(), pkg_root).into_obj())
}

/// `Lake.BuiltinLint.collectRecordedCodeQuality args linterOpts env mod collectedModules`
/// (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.collectRecordedCodeQuality",
    boxed
)]
pub fn collect_recorded_code_quality_port(
    args: &Obj,
    linter_opts: &LinterOptions,
    env: &LeanEnvironment,
    m: &Name,
    collected: TreeSet<Name>,
) -> lean_types::Prod<LArray<lean_types::lean::linter::code_quality::basic::Entry>, TreeSet<Name>> {
    lean_types::Prod::from_obj(collect_recorded_code_quality(
        args,
        linter_opts.as_obj(),
        env.as_obj(),
        m,
        collected.into_obj(),
    ))
}

/// `Lake.BuiltinLint.getIsModule modData` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.getIsModule",
    world,
    boxed
)]
pub fn get_is_module_port(mod_data: &ModuleData) -> bool {
    get_is_module(mod_data.as_obj())
}

/// `Lake.BuiltinLint.isIndentChar c` (private).
#[lean_obj::lean_export("_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.isIndentChar", boxed)]
pub fn is_indent_char_port(c: char) -> bool {
    is_indent_char(u32::from(c))
}

/// `Lake.BuiltinLint.deferredSitePos? failMod site` (private, `CoreM`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.deferredSitePos?",
    boxed
)]
pub fn deferred_site_pos_q_port(
    m: &mut CoreM<'_>,
    fail_mod: &Name,
    site: lean_types::lean::doc_string::deferred_check::DeferredCheckSite,
) -> Result<LOption<lean_types::lean::data::position::Position>, Obj> {
    let r = deferred_site_pos_q(m, fail_mod, site.as_obj())?;
    Ok(LOption::from_option(
        r.map(lean_types::lean::data::position::Position::from_obj),
    ))
}

/// `Lake.BuiltinLint.describeSite site` (private).
#[lean_obj::lean_export("_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.describeSite")]
pub fn describe_site_typed(
    site: lean_types::lean::doc_string::deferred_check::DeferredCheckSite,
) -> LString {
    LString::new(&describe_site(site.as_obj()))
}

/// `Lake.BuiltinLint.runDeferredChecks args linterOpts sp env pkgRoot docCheckedModules`
/// (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.runDeferredChecks",
    io,
    boxed
)]
pub fn run_deferred_checks_port(
    args: &Obj,
    linter_opts: &LinterOptions,
    sp: lean_types::List<FilePath>,
    env: LeanEnvironment,
    pkg_root: Name,
    doc_checked: TreeSet<Name>,
) -> Result<Obj, IoError> {
    run_deferred_checks(
        args,
        linter_opts.as_obj(),
        sp.into_obj(),
        env.into_obj(),
        pkg_root,
        doc_checked.into_obj(),
    )
}

/// `Lake.BuiltinLint.runTextLinters args linterOpts sp env mod` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.runTextLinters",
    io,
    boxed
)]
pub fn run_text_linters_port(
    args: &Obj,
    linter_opts: &LinterOptions,
    _sp: lean_types::List<FilePath>,
    env: &LeanEnvironment,
    m: &Name,
) -> Result<Obj, IoError> {
    run_text_linters(args, linter_opts.as_obj(), env.as_obj(), m)
}

/// `Lake.BuiltinLint.runEnvironmentLinters args linterOpts sp env mod` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.runEnvironmentLinters",
    io,
    boxed
)]
pub fn run_environment_linters_port(
    args: &Obj,
    linter_opts: LinterOptions,
    sp: lean_types::List<FilePath>,
    env: LeanEnvironment,
    m: Name,
) -> Result<Obj, IoError> {
    run_environment_linters(
        args,
        linter_opts.into_obj(),
        sp.into_obj(),
        env.into_obj(),
        m,
    )
}

/// `Lake.BuiltinLint.runPackageCodeQualityChecks sp env mod` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.runPackageCodeQualityChecks",
    io,
    boxed
)]
pub fn run_package_code_quality_checks_port(
    sp: lean_types::List<FilePath>,
    env: LeanEnvironment,
    m: Name,
) -> Result<Obj, IoError> {
    run_package_code_quality_checks(sp.into_obj(), env.into_obj(), m)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.BuiltinLint.run._boxed_const_1", module = "Lake.CLI.BuiltinLint")] pub c_l_lake_builtinlint_run_boxed_const_1 "Lake.BuiltinLint.run._boxed_const_1" = { let x_1 = 0u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.BuiltinLint.run._boxed_const_2", module = "Lake.CLI.BuiltinLint")] pub c_l_lake_builtinlint_run_boxed_const_2 "Lake.BuiltinLint.run._boxed_const_2" = { let x_1 = 1u32; boxed(x_1 as usize) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "builtin_lint/derived.rs"]
pub mod derived;
