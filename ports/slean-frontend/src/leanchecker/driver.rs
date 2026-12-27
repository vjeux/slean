//! Port of lean4 `src/LeanChecker.lean` (v4.37.0; Copyright (c) 2023 Kim Morrison, Apache 2.0):
//! `leanchecker`'s driver. It replays a module's constants through the kernel, either into the
//! environment of the module's imports (`replayFromImports`, every target module in its own
//! task) or, with `--fresh`, every constant the module sees into an empty environment
//! (`replayFromFresh`); `--from-export` replays a lean4export file instead (`checkExport`).
//! slean's `leanchecker` binary calls [`main`] from its own Rust `main` (src/main.rs).
//!
//! Safe code over lean-types handles, calling the Rust ports; the few declarations with no port
//! are imported below.

use super::fast::{self, No};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Except, ExceptView, Name, NameApi};
use lean_types::init::system::file_path::FilePath;
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::environment::{ImportState, KernelEnvironment, ModuleData, ModuleDataApi};
use lean_types::lean::setup::{Import, ImportApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, names as names_of};
use slean_base::hash::table::FxHashSet;
use slean_base::names;
use slean_kernel::Failure;
use slean_olean::ndjson::ExportFile;
use slean_rt::containers::hash_map::HashMapExt;

/// `IO.Error`.
pub type IoError = lean_types::init::system::io_error::Error;

/// `Lean.Kernel.Environment.replay newConstants env` (`Lean.Replay`), called directly through
/// `slean-env`'s Rust port so it works on Lean v4.33 too (where only `Lean.Environment.replay`
/// existed as a C symbol; spec 036 FR4).
fn kernel_replay(
    new_constants: HashMap<Name, ConstantInfo>,
    env: KernelEnvironment,
) -> Result<KernelEnvironment, IoError> {
    slean_lean::env::replay::kernel_replay(&new_constants, env)
}
lean_obj::import! {
    /// `Lake.Manifest.load? file`.
    fn manifest_load_q(file: FilePath) -> Result<LOption<Obj>, IoError> = "l_Lake_Manifest_load_x3f";
    /// `IO.FS.Handle.mk fn mode`.
    fn handle_mk(path: &FilePath, mode: u8) -> Result<Obj, IoError> = "lean_io_prim_handle_mk";
}

lean_obj::global! {
    /// `instToStringString` (Init's compiled instance object).
    pub static INST_TO_STRING_STRING: lean_obj::Obj = "l_instToStringString";
}

/// `OLeanLevel.server`, `OLeanLevel.private`.
const OLEAN_SERVER: u8 = 1;
const OLEAN_PRIVATE: u8 = 2;
/// `IO.FS.Mode.read`.
const MODE_READ: u8 = 0;

fn user_error(msg: String) -> IoError {
    IoError::user_error(LString::new(&msg))
}

fn path(s: &str) -> FilePath {
    FilePath::from_obj(LString::new(s).into_obj())
}

fn path_str(p: &FilePath) -> String {
    LString::cast_ref(p.obj()).as_str().to_string()
}

fn string_inst() -> lean_types::init::data::to_string::basic::ToString<LString> {
    lean_types::init::data::to_string::basic::ToString::from_obj(
        INST_TO_STRING_STRING.get().clone(),
    )
}

/// `IO.println s`.
fn io_println(s: &str) -> Result<(), IoError> {
    slean_init::system::init::system::io::println(
        ::lean_obj::retype(string_inst()),
        ::lean_obj::retype(LString::new(s)),
    )?;
    Ok(())
}

/// `IO.eprintln s`.
fn io_eprintln(s: &str) -> Result<(), IoError> {
    slean_init::system::init::system::io::eprintln(
        ::lean_obj::retype(string_inst()),
        ::lean_obj::retype(LString::new(s)),
    )?;
    Ok(())
}

/// `println msg silent`: `msg` on stdout unless `silent`.
pub fn println(msg: &str, silent: bool) -> Result<(), IoError> {
    if !silent {
        io_println(msg)?;
    }
    Ok(())
}

/// `{module}` as an `Import` (`importAll := false`, `isExported := true`, `isMeta := false`).
fn import_of(module: Name) -> Import {
    Import::mk(module, false, true, false)
}

/// `replayFromImports module`: the module's own constants (from its `.olean` parts) replayed
/// into the environment of its imports.
pub fn replay_from_imports(module: Name) -> Result<(), IoError> {
    let m_file = slean_lean::data::util::path::find_olean(module.clone())?;
    let parts = if !slean_lean::env::module_data::on_disk(&m_file) {
        // spec 017 FR46: a module held natively (its directory's store, its own `.slean`) has no
        // `.olean`: its parts are read as `lean`'s imports read them (the same error when it is
        // not held at all).
        slean_lean::env::module_data::read_module_data_parts_of_mod(module.clone())?
    } else {
        if !slean_init::system::init::system::io::path_exists(&m_file) {
            return Err(user_error(format!(
                "object file '{}' of module {} does not exist",
                path_str(&m_file),
                module
            )));
        }
        let mut fnames = vec![m_file.clone()];
        let s_file = slean_lean::env::module_data::adjust_file_name(
            m_file.clone(),
            lean_types::lean::environment::OLeanLevel::from_repr(OLEAN_SERVER),
        );
        if slean_init::system::init::system::io::path_exists(&s_file) {
            fnames.push(s_file);
            let p_file = slean_lean::env::module_data::adjust_file_name(
                m_file.clone(),
                lean_types::lean::environment::OLeanLevel::from_repr(OLEAN_PRIVATE),
            );
            if slean_init::system::init::system::io::path_exists(&p_file) {
                fnames.push(p_file);
            }
        }
        slean_lean::env::module_data::read_module_data_parts(&LArray::from_vec(fnames))?
    };
    let parts: Vec<_> = parts.iter().cloned().collect();
    let Some(first) = parts.first() else {
        return Err(user_error("failed to read module data".to_string()));
    };
    let module_data: ModuleData = first.fst().clone();
    let imports = module_data.imports().clone();
    // `importModulesCore mod.imports |>.run`: from an empty `ImportState`.
    let state = lean_types::externs::init::system::st::prim_mk_ref::<Obj, ImportState>(
        empty_import_state(),
    );
    let imported = slean_lean::env::module_data::import_modules_core(
        &imports,
        lean_types::lean::environment::OLeanLevel::from_repr(OLEAN_PRIVATE),
        empty_name_map(),
        false,
        false,
        &state,
    );
    // spec 017 FR54: the packs the import opened (their memo tables) go once it read them, as
    // `importModules`' import releases them: replayed module after module, every module's import
    // kept them all, on every replay thread.
    slean_lean::env::pack_read::release_open();
    imported?;
    let s = lean_types::externs::init::system::st::r_ref_get_(&state);
    let env = slean_lean::env::module_data::finalize_import(
        &s,
        imports,
        empty_options(),
        0,
        false,
        false,
        lean_types::lean::environment::OLeanLevel::from_repr(OLEAN_PRIVATE),
        true,
        false,
    )?;
    let last: &ModuleData = parts[parts.len() - 1].fst();
    let mut new_constants: HashMap<Name, ConstantInfo> = HashMap::empty();
    for (name, ci) in last.const_names().iter().zip(last.constants().iter()) {
        new_constants = new_constants.insert(name.clone(), ci.clone());
    }
    let kenv = slean_lean::env::environment::to_kernel_env(env.clone());
    kernel_replay(new_constants, kenv)?;
    // spec 017 FR9: Lean's IR decs these before the call; their headers live in the regions
    // freed next (the module's own parts, the import state).
    drop(parts);
    drop(module_data);
    drop(s);
    drop(state);
    slean_lean::env::free_regions::free_regions(env)?;
    Ok(())
}

/// `{}` as an `ImportState`.
fn empty_import_state() -> ImportState {
    slean_lean::lean_globals::lean::environment::INST_INHABITED_IMPORT_STATE_DEFAULT
        .get()
        .clone()
}

/// `{}` as a `NameMap ImportArtifacts`.
fn empty_name_map() -> Obj {
    <lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj> as slean_rt::containers::tree_map::TreeMapExt<Name, Obj>>::empty().into_obj()
}

/// `{}` as `Options`.
fn empty_options() -> lean_types::lean::data::options::Options {
    <lean_types::lean::data::options::Options as lean_types::lean::data::options::OptionsApi>::mk(
        empty_name_map(),
        false,
    )
}

/// `replayFromFresh module`: every constant of the module's environment replayed into an empty
/// one (`withImportModules #[{module}] {}`).
pub fn replay_from_fresh(module: Name) -> Result<(), IoError> {
    let env = slean_lean::env::module_data::import_modules(
        LArray::from_vec(vec![import_of(module)]),
        empty_options(),
        0,
        LArray::from_vec(Vec::new()),
        false,
        false,
        lean_types::lean::environment::OLeanLevel::from_repr(OLEAN_PRIVATE),
        empty_name_map(),
    )?;
    // `try act env finally env.freeRegions`.
    let r = (|| -> Result<(), IoError> {
        let empty = slean_lean::env::environment::mk_empty_environment(0)?;
        let constants = slean_lean::env::environment::constants(env.clone());
        // v4.37: `env.constants.map₁.foldl (fun m n c => m.insert n c) ({} : Std.HashMap Name
        // ConstantInfo)` (the imported constants in their tries' order); before, `map₁` itself.
        let map1: HashMap<Name, ConstantInfo> = {
            use lean_types::lean::const_map::ConstMapApi as _;
            slean_rt::containers::const_trie::fold(
                lean_obj::Value::as_obj(constants.map1()),
                HashMap::empty(),
                |m: HashMap<Name, ConstantInfo>, n, c| {
                    m.insert(n.clone(), ConstantInfo::cast_ref(c).clone())
                },
            )
        };
        kernel_replay(map1, slean_lean::env::environment::to_kernel_env(empty))?;
        Ok(())
    })();
    slean_lean::env::free_regions::free_regions(env)?;
    r
}

/// `getCurrentModule`: the main package's name from `lake-manifest.json`, capitalized
/// (anonymous without a manifest).
pub fn get_current_module() -> Result<Name, IoError> {
    match manifest_load_q(path("lake-manifest.json"))?.get() {
        None => Ok(Name::anonymous()),
        Some(manifest) => {
            // `Manifest.name`: its first field.
            let name = Name::cast_ref(manifest.ctor().expect("a Lake.Manifest").field(0)).clone();
            Ok(slean_init::core_data::init::meta::defs::name_capitalize(
                name,
            ))
        }
    }
}

/// `toString args` for a `List String`: `[a, b]`.
fn list_str(xs: &[String]) -> String {
    format!("[{}]", xs.join(", "))
}

/// `checkExport args silent`: the lean4export file `args` names checked by slean-kernel from an
/// empty environment, as Lean's kernel replays it (spec 014 FR16): the file read with
/// slean-olean's parallel reader and its declarations checked on every core
/// ([`slean_kernel::kcheck::read_export`], [`slean_kernel::kcheck::check_export`], the arena's
/// `slean-kcheck` too), stock's lines printed and its exit codes given. A declaration the kernel
/// declines is no verdict (`slean: unsupported:`, exit code 2, spec 040 FR3). What it says of one the
/// kernel refuses, [`super::words`] knows.
pub fn check_export(args: &[String], silent: bool) -> Result<u32, IoError> {
    let [export_file] = args else {
        return Err(user_error(format!(
            "Exactly one export file expected but got: {}",
            list_str(args)
        )));
    };
    let file = ExportFile::open(std::path::Path::new(export_file)).map_err(|e| {
        // Opened as stock opens it, for its words about a file it cannot read.
        let stocks = handle_mk(&path(export_file), MODE_READ).err();
        stocks.unwrap_or_else(|| user_error(e.to_string()))
    })?;
    let run = slean_kernel::kcheck::Run {
        threads: slean_base::concurrency::budget(),
        ..Default::default()
    };
    let export = slean_kernel::kcheck::read_export(&file, &run).map_err(user_error)?;
    let checked = slean_kernel::kcheck::check_export(&export, &run, None);
    let Err(e) = checked else {
        // (the process ends: to free it all takes longer)
        std::mem::forget(export);
        println("Lean default kernel accepts the solution", silent)?;
        return Ok(0);
    };
    drop(export);
    match e.error.failure() {
        Failure::Reject => {
            if !silent {
                println(&super::words::refusal(&file, &e), silent)?;
            }
            Ok(1)
        }
        Failure::Malformed => {
            // Stock Lean's reader refuses a name declared twice; the rest it doesn't look at.
            let stocks = slean_kernel_lean::exported_env::read(&file).err();
            Err(user_error(stocks.unwrap_or_else(|| e.error.to_string())))
        }
        Failure::Decline => {
            let (name, why) = (&e.name, &e.error);
            eprintln!("slean: unsupported: slean-kernel cannot check '{name}' ({why})");
            Ok(2)
        }
    }
}

/// `IO.asTask (replayFromImports m)`: the replay on a dedicated task.
fn replay_task(m: &Name) -> lean_types::Task<Except<IoError, Obj>> {
    let act = Closure::from_fn_with(vec![m.clone().into_obj()], 1, |caps, _args| {
        let m = Name::cast_ref(&caps[0]).clone();
        lean_obj::closure::est_out(
            replay_from_imports(m)
                .map(|()| Obj::boxed(0))
                .map_err(Value::into_obj),
        )
    });
    slean_init::system::init::system::io::io_as_task(act.into_obj(), lean_obj::Nat::small(0))
}

/// spec 014 FR16: the targets checked on the fast kernel
/// ([`crate::leanchecker::fast::check`]); `Ok` when it accepted every check the reference makes, so the
/// replay is skipped. `SLEAN_LOG=leanchecker` says what it did.
fn fast_path(sp: &List<FilePath>, targets: &[Name], fresh: bool) -> Result<(), No> {
    let stats = fast::stats();
    let search: Vec<std::path::PathBuf> = sp
        .iter()
        .map(|p| std::path::PathBuf::from(path_str(p)))
        .collect();
    let threads = slean_base::concurrency::budget();
    let names: Vec<names::Name> = targets.iter().map(lean_types::names::kept).collect();
    // (`modToFilePath` finds no file for a name with a number)
    let of_texts = |n: &names::Name| !n.parts().any(names::Part::is_number);
    let checked = match names.iter().all(of_texts) {
        true => fast::check(&search, &names, fresh, threads),
        false => Err(No::from(
            "a module name has a numeric component".to_string(),
        )),
    };
    match checked {
        Ok(c) => {
            if stats {
                slean_base::logln!(
                    "leanchecker",
                    "leanchecker: the fast kernel accepted {} declarations of {} target modules \
                     ({} modules read in {:.2?}, {} of their {} constants decoded before the \
                     checks, checked on {threads} threads in {:.2?}; theorems declared again: {} \
                     with the same proof, {} with another)",
                    c.records,
                    targets.len(),
                    c.modules,
                    c.prepare,
                    c.decoded.0,
                    c.decoded.1,
                    c.check,
                    c.copies.0,
                    c.copies.1
                );
            }
            Ok(())
        }
        Err(no) => {
            if stats {
                let what = match &no {
                    No::Unknown(why) | No::Refused { why, .. } => format!("replaying: {why}"),
                    No::Altered(e) => e.clone(),
                };
                slean_base::logln!("leanchecker", "leanchecker: {what}");
            }
            Err(no)
        }
    }
}

/// spec 014 FR91: the end of a run whose replay accepts every target, where the fast kernel said `no`: a refusal
/// stays one. The error, and its module.
fn stays(no: No) -> Option<(Option<String>, String)> {
    match no {
        No::Unknown(_) => None,
        No::Refused { module, why } => Some((module, why)),
        No::Altered(why) => Some((None, why)),
    }
}

fn after_replay(no: No) -> Result<u32, IoError> {
    let Some((module, e)) = stays(no) else {
        return Ok(0);
    };
    if let Some(m) = module {
        io_eprintln(&format!("leanchecker found a problem in {m}"))?;
    }
    Err(user_error(e))
}

/// `targetModules`: the modules `there`, in the search path's order, that `targets` name (as prefixes, unless `fresh`), each once and the last
/// one found first, as Lean's `List.insert` leaves them. Or the first target that names none.
fn target_modules<'t>(
    targets: &'t [Name],
    there: &[Name],
    fresh: bool,
) -> Result<Vec<Name>, &'t Name> {
    let (mut found, mut known) = (Vec::new(), FxHashSet::default());
    for target in targets {
        let is_named = |m: &&Name| {
            !fresh && slean_lean::data::data::name::is_prefix_of(target, m) || target == *m
        };
        let mut its = there.iter().filter(is_named).peekable();
        its.peek().ok_or(target)?;
        found.extend(its.filter(|m| known.insert(names_of::kept(m))).cloned());
    }
    found.reverse();
    Ok(found)
}

/// `checkOlean args fresh verbose silent`: the modules `args` name (prefixes, unless `fresh`;
/// the current package without arguments) replayed, each in its own task (one module, replayed
/// from scratch, under `fresh`).
pub fn check_olean(
    args: &[String],
    fresh: bool,
    verbose: bool,
    silent: bool,
) -> Result<u32, IoError> {
    let sysroot = slean_lean::data::util::path::find_sysroot(LString::new("lean"))?;
    slean_lean::data::util::path::init_search_path(sysroot, List::nil())?;
    let targets: Vec<Name> = if args.is_empty() {
        vec![get_current_module()?]
    } else {
        let mut v = Vec::with_capacity(args.len());
        for arg in args {
            let m = slean_init::core_data::init::meta::defs::string_to_name(LString::new(arg));
            if matches!(m.view(), lean_types::init::prelude::NameView::Anonymous) {
                return Err(user_error(format!("Could not resolve module: {arg}")));
            }
            v.push(m);
        }
        v
    };
    let sp_ref = lean_types::init::system::st::Ref::<Obj, List<FilePath>>::cast_ref(
        slean_lean::lean_globals::lean::util::path::SEARCH_PATH_REF.get(),
    )
    .clone();
    let sp: List<FilePath> = lean_types::externs::init::system::st::r_ref_get_(&sp_ref);
    // (Lean looks through the search path once for each target)
    let ext = LString::new(slean_base::part::Part::Olean.ext());
    let mut there = Vec::new();
    for p in slean_lean::data::util::path::find_all_with_ext(&sp, ext)?.iter() {
        let m = slean_lean::data::util::path::search_module_name_of_file_name(p.clone(), &sp)?;
        there.extend(m.get().cloned());
    }
    let target_modules = target_modules(&targets, &there, fresh)
        .map_err(|target| user_error(format!("Could not find any oleans for: {target}")))?;
    if fresh {
        if target_modules.len() != 1 {
            let names: Vec<String> = target_modules.iter().map(Name::to_string).collect();
            return Err(user_error(format!(
                "--fresh flag is only valid when specifying a single module:\n{}",
                list_str(&names)
            )));
        }
        let no = match fast_path(&sp, &target_modules, true) {
            Err(No::Altered(e)) => return Err(user_error(e)),
            said => said.err(),
        };
        for m in &target_modules {
            if verbose {
                println(&format!("replaying {} with --fresh", m), silent)?;
            }
            if no.is_some() {
                replay_from_fresh(m.clone())?;
            }
        }
        no.map_or(Ok(0), after_replay)
    } else {
        let no = match fast_path(&sp, &target_modules, false) {
            Err(No::Altered(e)) => return Err(user_error(e)),
            Err(no) => no,
            Ok(()) => {
                for m in &target_modules {
                    if verbose {
                        println(&format!("replaying {}", m), silent)?;
                    }
                }
                return Ok(0);
            }
        };
        let tasks: Vec<(Name, lean_types::Task<Except<IoError, Obj>>)> = target_modules
            .iter()
            .map(|m| (m.clone(), replay_task(m)))
            .collect();
        for (m, t) in tasks {
            if verbose {
                println(&format!("replaying {}", m), silent)?;
            }
            if let ExceptView::Error { a0: e } = t.get().view() {
                io_eprintln(&format!("leanchecker found a problem in {}", m))?;
                return Err(e.clone());
            }
        }
        after_replay(no)
    }
}

/// `main args`: `leanchecker [-v|--verbose] [--fresh] [--silent] [modules…]`, or
/// `leanchecker --from-export [--silent] <file>`.
pub fn main(args: List<LString>) -> Result<u32, IoError> {
    // spec 014 FR16: the fast kernel checks without the `addDecl` bridge; a replay goes through
    // `addDecl` (the fast kernel there too, its rejections reported as Lean's kernel reports them).
    let (flags, args): (Vec<String>, Vec<String>) = args
        .iter()
        .map(|s| s.as_str().to_string())
        .partition(|s| s.starts_with('-'));
    let has = |f: &str| flags.iter().any(|x| x == f);
    let load_export = has("--from-export");
    let silent = has("--silent");
    if load_export {
        check_export(&args, silent)
    } else {
        let verbose = has("-v") || has("--verbose");
        let fresh = has("--fresh");
        check_olean(&args, fresh, verbose, silent)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR16: the modules are those that Lean's `leanchecker` checks, in its order (`List.insert` puts a new one in front), by hand. And a
    /// library of 200,000 takes no minutes to find them: each was compared with all that were found before.
    #[test]
    fn each_module_is_checked_once_and_the_last_one_found_first() {
        let name =
            |s: &str| slean_init::core_data::init::meta::defs::string_to_name(LString::new(s));
        let names = |all: &[&str]| all.iter().map(|s| name(s)).collect::<Vec<_>>();
        let there = names(&["A", "A.X", "B", "B.C", "B.C.D", "A", "Ab"]);
        let of = |targets: &[&str], fresh| {
            let targets = names(targets);
            let found = target_modules(&targets, &there, fresh);
            found.map_err(Clone::clone)
        };
        let all = ["A", "B.C", "A.X"];
        assert_eq!(of(&all, false), Ok(names(&["B.C.D", "B.C", "A.X", "A"])));
        assert_eq!(of(&all, true), Ok(names(&["A.X", "B.C", "A"])));
        assert_eq!(of(&["A", "B.D", "C"], false), Err(name("B.D")));
        assert_eq!(of(&["B.C.D.E"], false), Err(name("B.C.D.E")));
        let many: Vec<Name> = (0..200_000).map(|i| name(&format!("M.x{i}"))).collect();
        let from = std::time::Instant::now();
        let targets = names(&["M"]);
        let found = target_modules(&targets, &many, false).map(|found| found.len());
        assert_eq!(found, Ok(200_000));
        assert!(from.elapsed().as_secs() < 20, "{:?}", from.elapsed());
    }

    /// [`target_modules`] as Lean's `checkOlean` has it.
    fn by_list_insert<'t>(
        targets: &'t [Name],
        there: &[Name],
        fresh: bool,
    ) -> Result<Vec<Name>, &'t Name> {
        let mut found: Vec<Name> = Vec::new();
        for target in targets {
            let mut is_there = false;
            for m in there {
                let is_prefix = slean_lean::data::data::name::is_prefix_of(target, m);
                if !fresh && is_prefix || target == m {
                    if !found.contains(m) {
                        found.insert(0, m.clone());
                    }
                    is_there = true;
                }
            }
            if !is_there {
                return Err(target);
            }
        }
        Ok(found)
    }

    /// spec 014 FR16: on a thousand lists with modules that are there twice, prefixes of one another and names that aren't there, the modules and their order
    /// are those of Lean's own steps.
    #[test]
    fn the_modules_are_those_of_leans_steps() {
        let mut random = slean_base::random::Random::new(16);
        let mut a_name = || {
            let parts = 1 + random.below(3);
            let mut push = |n: Name, _| Name::str(n, LString::new(random.pick(&["A", "B", "C"])));
            (0..parts).fold(Name::anonymous(), &mut push)
        };
        let mut kinds = [0; 3];
        for round in 0..1000 {
            let there: Vec<Name> = (0..round % 23).map(|_| a_name()).collect();
            let targets: Vec<Name> = (0..1 + round % 4).map(|_| a_name()).collect();
            for fresh in [false, true] {
                let said = target_modules(&targets, &there, fresh);
                assert_eq!(said, by_list_insert(&targets, &there, fresh), "{there:?}");
                kinds[said.map_or(0, |found| 1 + usize::from(found.len() > 1))] += 1;
            }
        }
        assert!(kinds.iter().all(|&n| n > 100), "{kinds:?}");
    }

    /// spec 014 FR16: two modules whose names have one hash are two.
    #[test]
    fn two_names_with_one_hash_are_two_modules() {
        // (`lean_uint64_mix_hash` of the prefix's hash and the number, with the first undone)
        const M: u64 = 0xc6a4_a793_5bd1_e995;
        let mixed = |k: u64| {
            let k = k.wrapping_mul(M);
            (k ^ k >> 47) ^ M
        };
        let undone = |k: u64| {
            let k = k ^ M;
            let inverse = (0..6).fold(M, |x, _| {
                x.wrapping_mul(2_u64.wrapping_sub(M.wrapping_mul(x)))
            });
            (k ^ k >> 47).wrapping_mul(inverse)
        };
        let named = |s: &str| Name::str(Name::anonymous(), LString::new(s));
        let (p, q) = (named("A"), named("B"));
        let n = undone(p.hash() ^ q.hash() ^ mixed(7));
        let there = [
            Name::num(p, lean_obj::Nat::from_u64(7)),
            Name::num(q, lean_obj::Nat::from_u64(n)),
        ];
        assert_eq!(there[0].hash(), there[1].hash());
        let found = target_modules(&there, &there, false).expect("both");
        assert_eq!(found, [there[1].clone(), there[0].clone()]);
    }

    /// spec 014 FR91: a refusal is a problem found, though the replay accepts, and so is what went wrong for a
    /// reason that nobody gave a meaning; what the kernel cannot decide is the replay's to say.
    #[test]
    fn a_refusal_stays_one() {
        let of = |s: &str| s.to_string();
        let refused = No::Refused {
            module: Some(of("M")),
            why: of("while checking declaration 'M.t':"),
        };
        let stay = Some((Some(of("M")), of("while checking declaration 'M.t':")));
        assert_eq!(stays(refused), stay);
        assert_eq!(
            stays(No::from(of("M.olean: cut"))),
            Some((None, of("M.olean: cut")))
        );
        assert_eq!(stays(No::Unknown(of("declined"))), None);
    }
}
