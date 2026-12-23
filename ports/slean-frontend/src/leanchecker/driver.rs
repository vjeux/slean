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
use lean_types::{List, Option as LOption};
use slean_kernel::{Failure, error::Detail};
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

/// `toString n` for a name (`Name.toString`, escaped).
fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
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
                name_str(&module)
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
/// declines is no verdict (`slean: unsupported:`, exit code 2, spec 040 FR3); the quotient
/// constants are checked as the kernel adds them, against the ones it makes (stock compares them
/// after its replay: a mismatch is the kernel's rejection, DIFFERENCES.md).
pub fn check_export(args: &[String], silent: bool) -> Result<u32, IoError> {
    let [export_file] = args else {
        return Err(user_error(format!(
            "Exactly one export file expected but got: {}",
            list_str(args)
        )));
    };
    // Opened as stock opens it, for its error on a file it cannot read.
    drop(handle_mk(&path(export_file), MODE_READ)?);
    let run = slean_kernel::kcheck::Run {
        threads: slean_base::concurrency::budget(),
        ..Default::default()
    };
    let export = slean_kernel::kcheck::read_export(std::path::Path::new(export_file), &run)
        .map_err(user_error)?;
    match slean_kernel::kcheck::check_export(export, &run, None) {
        Ok(_) => {
            println("Lean default kernel accepts the solution", silent)?;
            Ok(0)
        }
        Err(e) => match e.error.failure {
            Failure::Reject => {
                // Stock's first two lines (its `replay`'s and its exception's first; the rest of the
                // exception, its terms, slean-kernel's checks of an export do not build), or its
                // `replay`'s own.
                let of_replay =
                    matches!(&e.error.detail, Some(r) if matches!(r.detail, Detail::NotAsMade(_)));
                let what = if of_replay {
                    e.error.msg
                } else {
                    format!(
                        "while replaying declaration '{}':\n(kernel) {}",
                        e.name, e.error.msg
                    )
                };
                println(
                    &format!("Lean default kernel rejects the solution: {what}"),
                    silent,
                )?;
                Ok(1)
            }
            Failure::Malformed => Err(user_error(e.error.msg)),
            Failure::Decline => {
                eprintln!(
                    "slean: unsupported: slean-kernel cannot check '{}' ({})",
                    e.name, e.error.msg
                );
                Ok(2)
            }
        },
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
    let names = targets.iter().map(mod_name_of).collect::<Option<Vec<_>>>();
    let names = names.ok_or_else(|| No::from("a module name has a numeric component".to_string()));
    match names.and_then(|names| fast::check(&search, &names, fresh, threads)) {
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

/// A module name's components (`None` for a numeric one, which `modToFilePath` rejects).
fn mod_name_of(n: &Name) -> Option<Vec<String>> {
    let mut parts = Vec::new();
    let mut cur = n.clone();
    loop {
        let pre = match cur.view() {
            lean_types::init::prelude::NameView::Anonymous => break,
            lean_types::init::prelude::NameView::Str { pre, str } => {
                parts.push(str.as_str().to_string());
                pre.clone()
            }
            lean_types::init::prelude::NameView::Num { .. } => return None,
        };
        cur = pre;
    }
    parts.reverse();
    Some(parts)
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
    // `targetModules`, a `List Name` built by `List.insert` (new names in front).
    let mut target_modules: Vec<Name> = Vec::new();
    let sp_ref = lean_types::init::system::st::Ref::<Obj, List<FilePath>>::cast_ref(
        slean_lean::lean_globals::lean::util::path::SEARCH_PATH_REF.get(),
    )
    .clone();
    let sp: List<FilePath> = lean_types::externs::init::system::st::r_ref_get_(&sp_ref);
    for target in &targets {
        let mut found = false;
        let paths = slean_lean::data::util::path::find_all_with_ext(
            &sp,
            LString::new(slean_base::part::Part::Olean.ext()),
        )?;
        for p in paths.iter() {
            if let Some(m) =
                slean_lean::data::util::path::search_module_name_of_file_name(p.clone(), &sp)?
                    .get()
                    .cloned()
            {
                if !fresh && slean_lean::data::data::name::is_prefix_of(target, &m) || *target == m
                {
                    if !target_modules.contains(&m) {
                        target_modules.insert(0, m);
                    }
                    found = true;
                }
            }
        }
        if !found {
            return Err(user_error(format!(
                "Could not find any oleans for: {}",
                name_str(target)
            )));
        }
    }
    if fresh {
        if target_modules.len() != 1 {
            let names: Vec<String> = target_modules.iter().map(name_str).collect();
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
                println(&format!("replaying {} with --fresh", name_str(m)), silent)?;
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
                        println(&format!("replaying {}", name_str(m)), silent)?;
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
                println(&format!("replaying {}", name_str(&m)), silent)?;
            }
            if let ExceptView::Error { a0: e } = t.get().view() {
                io_eprintln(&format!("leanchecker found a problem in {}", name_str(&m)))?;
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
