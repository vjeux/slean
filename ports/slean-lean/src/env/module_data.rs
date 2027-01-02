//! Lean/Environment.lean: the `.olean` writer and reader: `computeExtEntries`, `mkModuleData`,
//! `mkIRData`, `writeModule`, `saveModuleData(Parts)`, `readModuleData(Parts)`,
//! `OLeanLevel.adjustFileName`. The `unsafe` blocks (`CompactedRegion.save`/`read`) stay the
//! compiled helpers Lean's compiler splits them into.

use crate::data::util::path::part_beside;
use crate::data::vocab::declaration::to_constant_val;
use crate::data::vocab::message_format::{kernel_says, kernel_words};
use crate::env::const_trie::Taken;
use crate::env::fs_view::{Begun, Whose, files_for};
use crate::env::import_needs::{Asks, Takes};
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Value};
use lean_types::Option as LOption;
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::CompactedRegion;
use lean_types::lean::const_map::ConstMapApi;
use lean_types::lean::const_trie::ImportedConsts;
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::environment::{
    AsyncMode, AsyncModeView, ExceptionApi, KernelEnvironment, LeanEnvironment, ModuleData,
    OLeanEntries, OLeanLevel, PersistentEnvExtension,
};
use lean_types::prelude::*;
use slean_base::code_exts::CodeExt;
use slean_base::hash::table::FxHashMap;
use slean_base::name;
use slean_base::part::Part;
use slean_base::sync::{Arc, OnceLock, RwLock};
use slean_kernel_lean::environment::{AxiomsSaid, TakenIn};
use slean_kernel_lean::headers::{ImportRead, Module};
use slean_kernel_lean::open;
use slean_olean::equiv::{DECLARED_KINDS, EXPORTED_AXIOMS};
use slean_olean::image::Image;
use slean_olean_abi::reader::{Imported, WentBy};
use slean_pack::held::{Found, Held};

type Entries = LArray<Prod<Name, LArray<Obj>>>;
type Ext = PersistentEnvExtension<Obj, Obj, Obj>;

/// `persistentEnvExtensionsRef.get`.
pub(crate) fn persistent_env_extensions() -> LArray<Ext> {
    crate::env::environment::persistent_env_extensions_ref().get()
}

/// The persistent environment extension registered under `name` (`persistentEnvExtensionsRef`):
/// for a crate that reads an extension another crate's glue defines.
pub fn persistent_env_extension_named(name: &Name) -> Option<Ext> {
    persistent_env_extensions()
        .iter()
        .find(|e| {
            use lean_types::lean::environment::PersistentEnvExtensionApi as _;
            e.name() == name
        })
        .cloned()
}

/// `OLeanLevel.adjustFileName base level`.
#[lean_obj::lean_export("Lean.OLeanLevel.adjustFileName", boxed, repr(x1 = u8))]
pub fn adjust_file_name(base: FilePath, level: OLeanLevel) -> FilePath {
    match level {
        OLeanLevel::Exported => base,
        OLeanLevel::Server => crate::data::util::path::file_path_add_extension(&base, "server"),
        OLeanLevel::Private => crate::data::util::path::file_path_add_extension(&base, "private"),
    }
}

fn entries_at(oe: &OLeanEntries<Obj>, level: OLeanLevel) -> &Obj {
    match level {
        OLeanLevel::Exported => oe.exported(),
        OLeanLevel::Server => oe.server(),
        OLeanLevel::Private => oe.private(),
    }
}

/// The extension `ext` as Lean made it.
fn lean_s_own(ext: CodeExt) -> Obj {
    use crate::lean_globals::lean as g;
    use g::compiler as c;
    use lean_types::lean::attributes::ParametricAttributeApi;
    match ext {
        CodeExt::Functions => c::ir::compiler_m::DECL_MAP_EXT.get().clone(),
        CodeExt::Init => c::init_attr::REGULAR_INIT_ATTR.get().ext().as_obj().clone(),
        CodeExt::BuiltinInit => c::init_attr::BUILTIN_INIT_ATTR.get().ext().as_obj().clone(),
        CodeExt::Export => c::export_attr::EXPORT_ATTR.get().ext().as_obj().clone(),
        CodeExt::ImplementedBy => {
            let attr = c::implemented_by_attr::IMPLEMENTED_BY_ATTR.get();
            attr.ext().as_obj().clone()
        }
        CodeExt::CSimp => {
            use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
            let ext = ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(c::c_simp_attr::EXT.get());
            ext.ext().as_obj().clone()
        }
        CodeExt::Package => c::mod_pkg_ext::MOD_PKG_EXT.get().clone(),
        CodeExt::Meta => c::meta_attr::META_EXT.get().clone(),
        CodeExt::Base => c::lcnf::phase_ext::BASE_EXT.get().clone(),
        CodeExt::Mono => c::lcnf::phase_ext::MONO_EXT.get().clone(),
        CodeExt::Later => c::lcnf::main::POSTPONED_COMPILE_DECLS_EXT.get().clone(),
        CodeExt::Ranges => g::declaration_range::DECL_RANGE_EXT.get().as_obj().clone(),
    }
}

/// spec 015 FR98: that of the extensions `all`, whose entries make a module's file, those that say what the module's code is
/// are Lean's own, each once. A module may write into Lean's list (`persistentEnvExtensionsRef`), and what it puts there under
/// one of these names isn't what Lean makes the module's C of.
fn code_exts_are_lean_s(all: &LArray<Ext>) -> Result<(), IoError> {
    for &ext in CodeExt::ALL {
        let own = lean_s_own(ext);
        let mut named = all
            .iter()
            .filter(|e| lean_types::names::is(e.name(), ext.name()));
        let first = named.next().is_some_and(|e| e.as_obj().ptr_eq(&own));
        if !first || named.next().is_some() {
            return Err(user_error(&format!(
                "can't write the module: its environment extension `{}` isn't Lean's own",
                ext.name().text()
            )));
        }
    }
    Ok(())
}

/// `computeExtEntries env`: each persistent extension's `exportEntriesFn` once, then the
/// non-empty entry arrays per level. spec 011 FR32: the extensions in the order a fresh process
/// importing `env`'s modules registers them, which the `.olean` files list their entries in: a
/// `lake build` worker (spec 031 FR66) that imported another closure first registered some of
/// them earlier (a worker that compiled `Mathlib.Order.Defs.PartialOrder`, whose closure has
/// `Mathlib.Tactic.Translate.ToDual` but not `Mathlib.Tactic.Push.Attr`, then
/// `Mathlib.Order.BoundedOrder.Basic` listed `ToDual.translations` before `Push.pushExt`).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.computeExtEntries", io, boxed)]
pub fn compute_ext_entries(env: LeanEnvironment) -> Result<OLeanEntries<Entries>, IoError> {
    compute_ext_entries_with(env, None)
}

/// [`compute_ext_entries`] for a `written` module with the constants of `kenv`: with `axioms` for the entries of `exportedAxiomsExt`, whatever function the list of
/// extensions has for them, and with those of `privateConstKindsExt` that are so.
fn compute_ext_entries_with(
    env: LeanEnvironment,
    written: Option<(&LArray<Obj>, &KernelEnvironment)>,
) -> Result<OLeanEntries<Entries>, IoError> {
    let p_exts = persistent_env_extensions();
    code_exts_are_lean_s(&p_exts)?;
    let order = crate::env::environment::persistent_extensions_visible(&env, &p_exts)
        .unwrap_or_else(|| (0..p_exts.len()).collect());
    let mut all: Vec<(Name, OLeanEntries<Obj>)> = Vec::with_capacity(order.len());
    for p_ext in order.into_iter().filter_map(|i| p_exts.get(i)) {
        let e = p_ext.to_env_extension();
        if crate::env::environment::is_a_program_s(p_ext) {
            slean_rt::containers::asked::everything(
                "a table of Lean's, whose function is a program's",
            );
        }
        if let Some((axioms, _)) = written
            && lean_types::names::is(p_ext.name(), EXPORTED_AXIOMS)
        {
            let axioms = axioms.clone().into_obj();
            let oe = crate::env::environment::olean_entries_uniform(axioms);
            all.push((p_ext.name().clone(), oe));
            continue;
        }
        let mode = match e.async_mode().view() {
            AsyncModeView::Async { .. } => AsyncMode::sync(),
            _ => e.async_mode().clone(),
        };
        let whole = crate::env::environment::persistent_whole_state(
            || {
                crate::lean_globals::lean::environment::INST_INHABITED_ENV_EXTENSION_STATE
                    .get()
                    .default()
                    .clone()
            },
            p_ext,
            &env,
            &mode,
            &Name::anonymous(),
            false,
        );
        // (spec 011 FR30: of one registered since `env` was made, that was Lean's panic, and nothing is in `env` to export)
        if !crate::env::environment::has_state(&env, e) {
            continue;
        }
        let exports = Closure::cast_ref(p_ext.export_entries_fn());
        crate::env::pack_read::build_what_it_made_for(exports.as_obj(), whole.as_obj());
        let oe = exports.apply2(env.clone().into_obj(), whole.state().clone());
        let mut oe = OLeanEntries::from_obj(oe);
        if let Some((_, kenv)) = written
            && lean_types::names::is(p_ext.name(), DECLARED_KINDS)
        {
            oe = crate::core::original_const_kind::those_that_are_so(&oe, kenv);
        }
        all.push((p_ext.name().clone(), oe));
    }
    let filter = |level: OLeanLevel| -> Entries {
        let mut out = LArray::new();
        for (name, oe) in &all {
            let ents = LArray::<Obj>::cast_ref(entries_at(oe, level));
            if !ents.is_empty() {
                out = out.push(Prod::new(name.clone(), ents.clone()));
            }
        }
        out
    };
    Ok(OLeanEntries::mk(
        filter(OLeanLevel::Exported),
        filter(OLeanLevel::Server),
        filter(OLeanLevel::Private),
    ))
}

/// `kenv.constants.foldStage2 f init`: over the constants added since the import (`map₂`).
fn fold_stage2<A>(
    kenv: &lean_types::lean::environment::KernelEnvironment,
    init: A,
    f: impl FnMut(A, &Obj, &Obj) -> A,
) -> A {
    let constants = kenv.constants_unrecorded();
    use slean_rt::containers::const_map::ConstMapExt as _;
    let m2 = constants.local().as_obj();
    slean_rt::containers::phash_map::raw::foldl(m2, init, f)
}

/// `mkModuleData env level extEntries?`.
#[lean_obj::lean_export("Lean.mkModuleData", io, boxed, repr(x1 = u8))]
pub fn mk_module_data(
    env: LeanEnvironment,
    level: OLeanLevel,
    ext_entries_q: &LOption<OLeanEntries<Entries>>,
) -> Result<ModuleData, IoError> {
    let env = crate::env::environment::set_exporting(env, level != OLeanLevel::Private);
    let entries = match ext_entries_q.get() {
        Some(ee) => Entries::cast_ref(entries_at(
            OLeanEntries::<Obj>::cast_ref(ee.as_obj()),
            level,
        ))
        .clone(),
        None => {
            let ee = compute_ext_entries(env.clone())?;
            Entries::cast_ref(entries_at(
                OLeanEntries::<Obj>::cast_ref(ee.as_obj()),
                level,
            ))
            .clone()
        }
    };
    let kenv = env.checked().get().clone();
    let constants: LArray<ConstantInfo> = if level == OLeanLevel::Private {
        fold_stage2(&kenv, LArray::new(), |cs: LArray<ConstantInfo>, _, c| {
            cs.push(ConstantInfo::cast_ref(c).clone())
        })
    } else {
        let names: Vec<Name> = fold_stage2(&kenv, Vec::new(), |mut v: Vec<Name>, n, _| {
            v.push(Name::cast_ref(n).clone());
            v
        });
        let mut cs: Vec<ConstantInfo> = names
            .into_iter()
            .filter_map(|n| {
                crate::env::environment::find_q(env.clone(), n, false)
                    .get()
                    .cloned()
            })
            .collect();
        // `qsort (lt := fun c₁ c₂ => c₁.name.quickCmp c₂.name == .lt)`
        slean_base::sort::qsort(&mut cs, |a, b| {
            slean_rt::containers::name::quick_cmp(
                to_constant_val(a).name(),
                to_constant_val(b).name(),
            )
            .is_lt()
        });
        LArray::from_vec(cs)
    };
    let mut const_names = LArray::new();
    for c in constants.iter() {
        const_names = const_names.push(to_constant_val(c).name().clone());
    }
    let header = crate::env::environment::header_ref(&env);
    Ok(lean_types::compat::module_data_mk(
        header.is_module(),
        header.imports().clone(),
        const_names,
        constants,
        // Every olean part of a module carries the same IR (`declMapExt`): the exported level's
        // extra constants, the `.ir` part listing the rest.
        crate::compiler_ir::compiler::ir::compiler_m::get_ir_extra_const_names(
            env.clone(),
            if header.is_module() {
                OLeanLevel::Exported
            } else {
                OLeanLevel::Private
            },
            false,
        ),
        entries,
    ))
}

/// `mkIRData env`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.mkIRData")]
pub fn mk_ir_data(env: LeanEnvironment) -> ModuleData {
    let env = &env;
    let header = crate::env::environment::header_ref(env);
    lean_types::compat::module_data_mk(
        header.is_module(),
        header.imports().clone(),
        LArray::new(),
        LArray::new(),
        crate::compiler_ir::compiler::ir::compiler_m::get_ir_extra_const_names(
            env.clone(),
            OLeanLevel::Private,
            true,
        ),
        crate::compiler_ir::compiler::ir::compiler_m::export_ir_entries(env.clone()),
    )
}

/// `writeModule env fname writeIR`. spec 017 FR44: a `.slean` file name (`lean -o M.slean`) writes the
/// module's parts as one module pack instead ([`write_module_slean`]); `SLEAN_PACK=0` writes the
/// `.olean` files beside it as before.
#[lean_obj::lean_export("Lean.writeModule", io, boxed, types(ret = "()"), given(whose = slean_lean::env::fs_view::Whose::Programs))]
pub fn write_module(
    env: LeanEnvironment,
    fname: FilePath,
    write_ir: bool,
    whose: Whose,
) -> Result<Obj, IoError> {
    // (a file that a program writes has to be there again: spec 043 FR34)
    files_for(whose);
    let read = import_of(&env)?;
    crate::elab::import::check_files(&env, &read, None)?;
    write_module_as((env, write_ir, read), fname, slean_rt::runs::asks_to_write)
}

/// What the import read that gave `env` its imported constants, by which whoever writes a module of `env`, or looks for its imports'
/// files, goes from then on (spec 014 FR99, FR105). An error unless its header says just that.
pub(crate) fn import_of(env: &LeanEnvironment) -> Result<Arc<ImportRead>, IoError> {
    let header = crate::env::environment::header_ref(env);
    let read = slean_kernel_lean::environment::import_of(env.checked().get(), header);
    read.map_err(|why| kernel_error(vec![why]))
}

/// Whether [`import_of`] goes by the same two objects for `a` and `b`: the map of the imported constants and the header.
pub(crate) fn has_the_same_import(a: &LeanEnvironment, b: &LeanEnvironment) -> bool {
    let header = |env| crate::env::environment::header_ref(env).as_obj();
    check_goes_on(a, b).is_ok() && header(a).ptr_eq(header(b))
}

/// [`write_module`], of an environment with the constants of the import that `read` this ([`import_of`]), if whoever wants the file may have it: that `asks` (`slean_rt::runs`).
pub(crate) fn write_module_as(
    (env, write_ir, read): (LeanEnvironment, bool, Arc<ImportRead>),
    fname: FilePath,
    asks: fn(&std::path::Path) -> Result<(), String>,
) -> Result<Obj, IoError> {
    let path = fname.to_string().as_str().to_owned();
    asks(path.as_ref()).map_err(|why| user_error(&why))?;
    if let Some((stem, Part::Slean)) = Part::split(&path) {
        if slean_base::olean_only() {
            let olean = FilePath::mk(lean_obj::LString::new(&Part::Olean.name(stem)));
            return write_module_files(env, olean, write_ir, read);
        }
        return write_module_slean(env, std::path::Path::new(&path), write_ir, read);
    }
    write_module_files(env, fname, write_ir, read)
}

/// Whether `lean -o file` writes one `.slean` file, which holds the run's other outputs too: its
/// `.ilean` (spec 017 FR62) and its C (FR69).
pub(crate) fn writes_slean(file: &FilePath) -> bool {
    Part::Slean.is(file.to_string().as_str().as_ref()) && !slean_base::olean_only()
}

/// spec 017 FR44, FR50: the parts `writeModule` saves (`.olean`, `.olean.server`, `.olean.private`,
/// `.ir.sig`, `.ir`) as one module pack at `target` (spec 017 DEC-9), written under a temporary
/// name and renamed into place. The parts never come to the disk ([`Saved`]).
fn write_module_slean(
    env: LeanEnvironment,
    target: &std::path::Path,
    write_ir: bool,
    read: Arc<ImportRead>,
) -> Result<Obj, IoError> {
    let main_name = crate::env::environment::header_ref(&env)
        .main_module()
        .clone();
    let made_at = crate::env::native_slean::made_at(target);
    let imported = made_at
        .is_some()
        .then(|| crate::elab::import::regions_of(&env));
    // The path the parts would have as `.olean` files (their package and search-path entry come
    // from it).
    let olean = Part::Olean.beside(target).to_string_lossy().into_owned();
    let fname = FilePath::mk(lean_obj::LString::new(&olean));
    let given = Given::of(env, fname, write_ir, read)?;
    let at = |e: &dyn std::fmt::Display| user_error(&format!("{}: {e}", target.display()));
    let (stem, _) = Part::split(&olean).ok_or_else(|| at(&"no module's file"))?;
    let bytes = pack_bytes(&main_name, stem, given, &at)?;
    let Some(((made_at, given), imported)) = made_at.zip(imported) else {
        slean_base::replace::replace_file(target, &bytes).map_err(|e| at(&e))?;
        return Ok(Obj::boxed(0));
    };
    // (Lake puts it in its place, with what this says of it. An importer that's told of a module's `.olean` files has them made of the
    // pack that's in their place by then.)
    let read = imported.iter().filter_map(|(path, root, pack)| {
        use crate::elab::import::ReadFrom;
        use slean_olean_abi::reader;
        let pack = pack.or_else(|| reader::pack_of(*root)).map(ReadFrom::Pack);
        let from = pack.or_else(|| reader::file_of(path, *root).map(ReadFrom::File));
        if from.is_none() {
            slean_rt::containers::asked::everything("an import, and nobody knows of which file");
        }
        Some((path.as_str(), from?))
    });
    let bytes = slean_pack::made_of::with(bytes, given, read).map_err(|e| at(&e))?;
    std::fs::write(&made_at, &bytes).map_err(|e| at(&e))?;
    if slean_rt::session::over() {
        // (it was over meanwhile, by a task that exited, say, and whoever ran it has removed what was there by then: this may have come after that)
        let _ = std::fs::remove_file(&made_at);
    }
    Ok(Obj::boxed(0))
}

/// spec 017 DEC-15: the module's own file, made straight of what its official files would have, and compared with what the kernel took in once it's there. None of
/// these is made, unless something is wrong: then they say what.
fn pack_bytes(
    main_name: &Name,
    stem: &str,
    given: Given,
    at: &dyn Fn(&dyn std::fmt::Display) -> IoError,
) -> Result<Vec<u8>, IoError> {
    let module = lean_types::names::kept(main_name);
    // spec 017 FR48 tier 2: the proof-term cache entries its elaboration stored.
    let proofs = crate::env::native_slean::take_proof_entries();
    let mut extra = Vec::new();
    if !proofs.is_empty() {
        extra.push(slean_pack::records::section(proofs));
    }
    // spec 017 FR62, FR69: its `.ilean` and its C.
    use crate::env::native_slean::{ModuleText, take_text};
    if let Some(json) = take_text(stem, ModuleText::Ilean) {
        extra.push(slean_pack::ilean::section(&json));
    }
    if let Some(c) = take_text(stem, ModuleText::C) {
        extra.push(slean_pack::c_text::section(&c));
    }
    let bytes = match given.file(&module, &extra)? {
        Some(bytes) => bytes,
        None => {
            let saved = given.saved()?;
            let (data, code) = (&saved.data, saved.code.as_ref());
            slean_pack::adapter::module_pack(&module, data, code, extra).map_err(|e| at(&e))?
        }
    };
    // (whichever way it was made: no file is written that wasn't compared)
    let bytes = Arc::new(bytes);
    let file = slean_pack::raw::Pack::open(bytes.clone()).map_err(|e| at(&e))?;
    given
        .taken
        .check_file(&file, &given.read.itself, &given.rests_on)
        .map_err(kernel_error)?;
    check_open(&given.taken, open::asked_for())?;
    drop(file);
    Ok(Arc::unwrap_or_clone(bytes))
}

/// spec 017 FR46: writes the code that `leanir` makes of the module `main` after the module: `parts`, its `.ir.sig`
/// and its `.ir`. They have the form that the module has: where its data is in a pack (`in_pack`), each file is a pack,
/// the second of both parts; where it's in `.olean` files, they are the files Lean writes.
pub fn write_module_code(
    main: &Name,
    parts: &LArray<Prod<FilePath, ModuleData>>,
    in_pack: bool,
) -> Result<(), IoError> {
    let files = code_files(main, parts)?;
    if !in_pack {
        return write_files(code_image(files)?.parts());
    }
    let module = lean_types::names::kept(main);
    for (i, (path, _)) in files.iter().enumerate() {
        let at = |e: &dyn std::fmt::Display| user_error(&format!("{path}: {e}"));
        let code = code_image(files[..=i].to_vec())?;
        let pack = slean_pack::adapter::code_pack(&module, &code);
        slean_base::replace::replace_file(path.as_ref(), &pack.map_err(|e| at(&e))?)
            .map_err(|e| at(&e))?;
    }
    Ok(())
}

/// The image of `files`, which hold a module's code and are about to be written. An error if one of them holds a constant: whoever
/// imports the module would take it for one of the module's.
fn code_image(files: Vec<(String, Vec<u8>)>) -> Result<Image, IoError> {
    let read = || {
        let code = Image::of_saved(files)?;
        slean_olean::agree::no_constants(&code).map(|()| code)
    };
    read().map_err(|e| user_error(&e.to_string()))
}

/// The files with the code of the module `main`, its `.ir.sig` and `.ir`, as they are about to be written: each one's path and bytes.
fn code_files(
    main: &Name,
    parts: &LArray<Prod<FilePath, ModuleData>>,
) -> Result<Vec<(String, Vec<u8>)>, IoError> {
    files_of(
        &Name::str(main.clone(), lean_obj::LString::new("ir")),
        parts,
    )
}

/// The files of `parts`, each with its constants' prefix trees ([`setup_tries`]), one after the other in a chain named `key`, as they are
/// about to be written: each one's path and bytes.
fn files_of(
    key: &Name,
    parts: &LArray<Prod<FilePath, ModuleData>>,
) -> Result<Vec<(String, Vec<u8>)>, IoError> {
    // (The trees go to every part before the first is saved: the chained compactor knows an object it has written by its address, so what
    // the earlier parts hold has to live until the last one's.)
    let with_trees = |p: &Prod<FilePath, ModuleData>| {
        let path = p.fst().to_string().as_str().to_owned();
        (path, setup_tries(p.snd()))
    };
    let parts: Vec<(String, ModuleData)> = parts.iter().map(with_trees).collect();
    let part = |p| -> (String, &Obj) {
        let (path, data): &(String, ModuleData) = p;
        (path.clone(), data.as_obj())
    };
    slean_olean_abi::externs::module_files(key.as_obj(), parts.iter().map(part))
        .map_err(|e| user_error(&e))
}

/// Writes `files`, each at its path.
fn write_files<'a>(
    files: impl IntoIterator<Item = &'a slean_olean::image::Part>,
) -> Result<(), IoError> {
    for file in files {
        let path = file.path().to_string_lossy();
        let written = slean_olean_abi::externs::write_whole(&path, file.bytes());
        written.map_err(|e| user_error(&e))?;
    }
    Ok(())
}

/// The IR parts of a module in its files `fnames`, its `.ir.sig` and then its `.ir`: those that Lean writes, or a pack's
/// ([`write_module_code`]).
pub(crate) fn read_ir_files(
    fnames: &LArray<FilePath>,
) -> Result<LArray<Prod<ModuleData, CompactedRegion>>, IoError> {
    // (the last file has the parts of those before it)
    let last = fnames.iter().last().filter(|_| !slean_base::olean_only());
    let code = last.and_then(|f| {
        let path = f.to_string();
        crate::env::pack_read::read_code(path.as_str().as_ref(), fnames.len())
    });
    code.unwrap_or_else(|| read_module_data_parts_own(fnames))
}

/// A module's files as they are about to be written. Nothing comes between what was compared (spec 014 FR99) and the files: what is
/// compared is what these bytes say.
struct Saved {
    /// Those with its constants: its `.olean`, and of a `module` its `.olean.server` and `.olean.private`.
    data: Image,
    /// Those with its code, its `.ir.sig` and `.ir`, where they are asked for.
    code: Option<Image>,
}

/// What a module's files get: Lean's own objects, and what the kernel took in, with which the finished files are compared.
struct Given {
    main: Name,
    kenv: KernelEnvironment,
    taken: TakenIn,
    read: Arc<ImportRead>,
    rests_on: AxiomsSaid,
    /// Each official file's path and what it has: those with its constants, and those with its code, where these are asked for.
    data: LArray<Prod<FilePath, ModuleData>>,
    code: Option<LArray<Prod<FilePath, ModuleData>>>,
}

impl Given {
    /// What the files get that `writeModule env fname writeIR` writes. (Its official files have their constants' prefix trees besides: [`files_of`].)
    fn of(
        env: LeanEnvironment,
        fname: FilePath,
        write_ir: bool,
        read: Arc<ImportRead>,
    ) -> Result<Given, IoError> {
        let kenv = env.checked().get().clone();
        let taken = TakenIn::of_import(&kenv, &read);
        let header = crate::env::environment::header_ref(&env);
        let main = header.main_module().clone();
        // (`check_saved` compares all constants with what the kernel took in, by which this goes)
        let compared = crate::env::collect_axioms::Compared::Later;
        let axioms = crate::env::collect_axioms::entries(&env, compared);
        let rests_on = AxiomsSaid::of(&axioms);
        let entries_of = |env| -> Result<_, IoError> {
            let entries = compute_ext_entries_with(env, Some((&axioms, &kenv)))?;
            Ok(LOption::some(entries))
        };
        let mut code = None;
        let data = if header.is_module() {
            let ext_entries = entries_of(env.clone())?;
            let mut parts = LArray::new();
            for level in [
                OLeanLevel::Exported,
                OLeanLevel::Server,
                OLeanLevel::Private,
            ] {
                let data = mk_module_data(env.clone(), level, &ext_entries)?;
                parts = parts.push(Prod::new(adjust_file_name(fname.clone(), level), data));
            }
            if write_ir {
                let default =
                    crate::lean_globals::lean::environment::INST_INHABITED_MODULE_DATA_DEFAULT
                        .get()
                        .clone();
                code = Some(LArray::from_vec(vec![
                    Prod::new(part_beside(&fname, Part::IrSig), default),
                    Prod::new(part_beside(&fname, Part::Ir), mk_ir_data(env)),
                ]));
            }
            parts
        } else {
            let env = crate::env::environment::set_exporting(env, false);
            let entries = entries_of(env.clone())?;
            let data = mk_module_data(env, OLeanLevel::Private, &entries)?;
            LArray::from_vec(vec![Prod::new(fname, data)])
        };
        Ok(Given {
            main,
            kenv,
            taken,
            read,
            rests_on,
            data,
            code,
        })
    }

    /// The module's own file, or `None` where something in it can't be in one.
    fn file(
        &self,
        module: &slean_base::names::Name,
        extra: &[slean_pack::write::Section],
    ) -> Result<Option<Vec<u8>>, IoError> {
        let code = self.code.iter().flat_map(|code| code.iter());
        let parts = self
            .data
            .iter()
            .zip(0u8..)
            .chain(code.zip(slean_pack::format::Level::Ir as u8..));
        fn part((p, level): (&Prod<FilePath, ModuleData>, u8)) -> (String, u8, &Obj) {
            (
                p.fst().to_string().as_str().to_owned(),
                level,
                p.snd().as_obj(),
            )
        }
        let ir = Name::str(self.main.clone(), lean_obj::LString::new("ir"));
        let keys = [self.main.as_obj(), ir.as_obj()];
        let parts: Vec<_> = parts.map(part).collect();
        // (what can't be saved can be a change that the kernel has a name for)
        let changed = |e: String| {
            check_own(&self.taken, &self.kenv)
                .err()
                .unwrap_or_else(|| user_error(&e))
        };
        slean_olean_abi::externs::module_file(module, keys, &parts, extra).map_err(changed)
    }

    /// The module's official files. An error unless they say what the kernel took in, and no more than that, over the import that `read` this, and what its
    /// constants rest on.
    fn saved(&self) -> Result<Saved, IoError> {
        let Given {
            main,
            kenv,
            taken,
            read,
            rests_on,
            data,
            code,
        } = self;
        // (All of it is saved before any of it is compared: saving runs the file's own code. What can't be saved at all, a string that
        // is no text, can be a change that the kernel has a name for.)
        let changed = |e| check_own(taken, kenv).err().unwrap_or(e);
        let data = files_of(main, data).map_err(changed)?;
        let code = code
            .as_ref()
            .map(|parts| code_files(main, parts))
            .transpose()?;
        let wrong = |e: slean_olean::Error| user_error(&e.to_string());
        let data = Image::of_saved(data).map_err(wrong)?;
        taken
            .check_saved(&data, &read.itself, rests_on)
            .map_err(kernel_error)?;
        check_open(taken, open::asked_for())?;
        let code = code.map(code_image).transpose()?;
        Ok(Saved { data, code })
    }
}

impl Saved {
    /// Its files, in the order that Lean writes them.
    fn files(&self) -> impl Iterator<Item = &slean_olean::image::Part> {
        let images = std::iter::once(&self.data).chain(&self.code);
        images.flat_map(|i| i.parts())
    }
}

/// `ModuleData.setupTries data`: `data` with its constants' prefix tree (`constTrie? := some
/// (.ofArrays constNames constants)`) and its extra constants' (`extraConstTrie? := some (.ofNames
/// extraConstNames)`), which the module writers add just before saving.
pub(crate) fn setup_tries(data: &ModuleData) -> ModuleData {
    use lean_types::lean::const_trie::ConstTrie;
    use slean_rt::containers::const_trie as ct;
    let names = |a: &LArray<Name>| LArray::<Obj>::cast_ref(a.as_obj()).as_slice().to_vec();
    let constants = LArray::<Obj>::cast_ref(data.constants().as_obj()).as_slice();
    let trie = ct::of_arrays(&names(data.const_names()), constants);
    let extra = ct::of_names(&names(data.extra_const_names()));
    data.clone()
        .with_const_trie_q(LOption::some(ConstTrie::from_obj(trie)))
        .with_extra_const_trie_q(LOption::some(ConstTrie::from_obj(extra)))
}

/// `writeModule`'s own files.
fn write_module_files(
    env: LeanEnvironment,
    fname: FilePath,
    write_ir: bool,
    read: Arc<ImportRead>,
) -> Result<Obj, IoError> {
    let saved = Given::of(env, fname, write_ir, read)?.saved()?;
    write_files(saved.files()).map(|()| Obj::boxed(0))
}

/// The error of each of `said`, which the kernel says of constants, in the words that its exceptions have.
fn kernel_error(said: Vec<String>) -> IoError {
    use lean_types::lean::environment::Exception;
    let said = said
        .iter()
        .map(|why| Exception::other(lean_obj::LString::new(why)));
    let said: Vec<String> = said.map(|e| kernel_words(&e)).collect();
    user_error(&said.join("\n"))
}

/// spec 014 FR99, FR103, FR105: an error unless `env`'s own constants say now what the kernel took in, over the constants that its
/// imports have, and those that got in without a check are right (but for who `asks` for constants without one), at the end of a run
/// that writes no module and before somebody saves them otherwise. `given`, if nobody goes by the header of `env`: the environment that
/// it was made of. With the imported constants of that one, it has the right ones whatever its header says.
pub fn check_declared(
    env: &LeanEnvironment,
    given: Option<&LeanEnvironment>,
    asks: bool,
) -> Result<(), IoError> {
    let taken = match given {
        Some(given) if check_goes_on(env, given).is_ok() => {
            TakenIn::over(env.checked().get(), given.checked().get())
        }
        _ => TakenIn::of_import(env.checked().get(), &import_of(env)?),
    };
    check_own(&taken, env.checked().get())?;
    check_open(&taken, asks)
}

/// What the kernel took into `env`, over the constants of an import (spec 014 FR105).
pub(crate) fn taken_in(env: &LeanEnvironment) -> TakenIn {
    TakenIn::of(env.checked().get())
}

/// spec 014 FR105: an error unless `env`, which a file or a command made of `from`, has the imported constants of that one still: whoever
/// asked for it goes on with it, or judges what was declared, and believes that they are.
pub fn check_goes_on(env: &LeanEnvironment, from: &LeanEnvironment) -> Result<(), IoError> {
    let (env, from) = (env.checked().get(), from.checked().get());
    let has = slean_kernel_lean::environment::has_the_imports_of(env, from);
    has.map_err(|why| kernel_error(vec![why]))
}

/// spec 014 FR103: the same of those alone that got in without a check, after a command of a session that goes on.
pub fn check_unchecked(env: &LeanEnvironment, asks: bool) -> Result<(), IoError> {
    check_open(&taken_in(env), asks)
}

/// spec 014 FR103: what the kernel has to say of the constant `n` of `env`'s own, unless it's right with all that it rests on,
/// whether somebody asked for constants without a check or not.
pub fn check_one(env: &LeanEnvironment, n: &Name) -> Result<(), IoError> {
    (taken_in(env).check_one(n, &kernel_says)).map_err(|why| kernel_error(vec![why]))
}

/// An error unless the constants of `kenv`'s own say now what the kernel took in, as `taken` has it.
fn check_own(taken: &TakenIn, kenv: &KernelEnvironment) -> Result<(), IoError> {
    let own = fold_stage2(kenv, Vec::new(), |mut own, _, c| {
        own.push(ConstantInfo::cast_ref(c).clone());
        own
    });
    taken.check_declared(&own).map_err(kernel_error)
}

/// An error unless those of `taken` that got in without a check are right, or somebody `asks` for constants without one.
fn check_open(taken: &TakenIn, asks: bool) -> Result<(), IoError> {
    (taken.check_open(asks, &kernel_says)).map_err(kernel_error)
}

/// `saveModuleDataParts mod parts`: each part, its constants' prefix trees added
/// (`ModuleData.setupTries`), saved after the previous ones (`Compactor` chain).
#[lean_obj::lean_export("Lean.saveModuleDataParts", io, boxed, types(ret = "()"))]
pub fn save_module_data_parts(
    m: &Name,
    parts: LArray<Prod<FilePath, ModuleData>>,
) -> Result<Obj, IoError> {
    slean_rt::observe::outside();
    save_parts(&parts, |f, d, cs| {
        region::save(f, m, d, &LArray::new(), cs, 0)
    })
}

fn save_parts(
    parts: &LArray<Prod<FilePath, ModuleData>>,
    save: impl Fn(&FilePath, &ModuleData, LOption<Obj>) -> Result<Obj, IoError>,
) -> Result<Obj, IoError> {
    // The tries go to every part before the first save: the chained compactor knows an object it has
    // written by its address, so what the earlier parts hold has to live until the last save.
    let parts: Vec<(FilePath, ModuleData)> = parts
        .iter()
        .map(|p| (p.fst().clone(), setup_tries(p.snd())))
        .collect();
    let mut cs = LOption::none();
    for (fname, data) in &parts {
        cs = LOption::some(save(fname, data, cs)?);
    }
    Ok(Obj::boxed(0))
}
/// `readModuleDataParts fnames`: each part read with the regions of the previous ones.
#[lean_obj::lean_export("Lean.readModuleDataParts", io, boxed)]
pub fn read_module_data_parts(
    fnames: &LArray<FilePath>,
) -> Result<LArray<Prod<ModuleData, CompactedRegion>>, IoError> {
    files_for(Whose::Programs);
    read_module_data_parts_own(fnames)
}

/// [`read_module_data_parts`], for slean's own code.
pub(crate) fn read_module_data_parts_own(
    fnames: &LArray<FilePath>,
) -> Result<LArray<Prod<ModuleData, CompactedRegion>>, IoError> {
    let mut dep_regions: LArray<CompactedRegion> = LArray::new();
    let mut result = LArray::new();
    for fname in fnames.iter() {
        let part = slean_rt::observe::own(|| region::read(fname, &dep_regions))?;
        dep_regions = dep_regions.push(part.snd().clone());
        result = result.push(part);
    }
    Ok(result)
}
/// `saveModuleData fname mod data`.
#[lean_obj::lean_export("Lean.saveModuleData", io, boxed, types(ret = "()"))]
pub fn save_module_data(fname: &FilePath, m: &Name, data: &ModuleData) -> Result<Obj, IoError> {
    slean_rt::observe::outside();
    region::save(fname, m, data, &LArray::new(), LOption::none(), 0).map(|_| Obj::boxed(0))
}

/// The image of the one file at `path` that slean writes `data` in, the module `m`, as it is about to be written (spec 017 FR75).
pub(crate) fn image_of(path: String, m: &Name, data: &ModuleData) -> Result<Image, String> {
    let part = std::iter::once((path, data.as_obj()));
    let files = slean_olean_abi::externs::module_files(m.as_obj(), part)?;
    Image::of_saved(files).map_err(|e| e.to_string())
}
/// `readModuleData fname`.
#[lean_obj::lean_export("Lean.readModuleData", io, boxed)]
pub fn read_module_data(fname: &FilePath) -> Result<Prod<ModuleData, CompactedRegion>, IoError> {
    files_for(Whose::Programs);
    region::read(fname, &LArray::new())
}

/// What [`write_module`] wrote at `fname`, for slean's Lake, which keeps its configurations so (spec 017
/// FR76): the data of its `.olean` part, from that file or from a `.slean`. (An import's entries wait
/// in the latter: [`crate::env::pack_read::build`].)
pub fn read_written(fname: &FilePath) -> Result<ModuleData, IoError> {
    files_for(Whose::Sleans);
    let path = fname.to_string();
    let path = std::path::Path::new(path.as_str());
    if !Part::Slean.is(path) {
        return region::read(fname, &LArray::new()).map(|p| p.fst().clone());
    }
    let parts = crate::env::pack_read::read_parts(path, false, 1)?;
    let first = parts.iter().next().map(|p| p.fst().clone());
    first.ok_or_else(|| {
        user_error(&format!(
            "failed to read '{}': it holds no module",
            path.display()
        ))
    })
}

pub(crate) mod region {
    lean_obj::import! {
        /// `CompactedRegion.read (α := ModuleData) fname depRegions` (Lean source:
        /// src/Lean/CompactedRegion.lean; an extern of the runtime).
        pub fn read(fname: &lean_types::init::system::file_path::FilePath, dep_regions: &lean_obj::LArray<lean_types::lean::compacted_region::CompactedRegion>) -> core::result::Result<lean_types::Prod<lean_types::lean::environment::ModuleData, lean_types::lean::compacted_region::CompactedRegion>, lean_types::init::system::io_error::Error> = "lean_compacted_region_read";
        /// `Array.set!` out of range: the runtime's index panic, the array unchanged.
        pub fn array_set_panic(a: lean_obj::Obj, v: lean_obj::Obj) -> lean_obj::Obj = "lean_array_set_panic";
        /// `CompactedRegion.save fname key data depRegions prev allowClosures`.
        pub fn save(fname: &lean_types::init::system::file_path::FilePath, key: &lean_types::init::prelude::Name, data: &lean_types::lean::environment::ModuleData, dep_regions: &lean_obj::LArray<lean_types::lean::compacted_region::CompactedRegion>, prev: lean_types::Option<lean_obj::Obj>, allow_closures: u8) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_compacted_region_save";
    }
}

// ----- The import's helpers -----

use lean_obj::Nat;
use lean_types::lean::environment::{
    EffectiveImport, ImportState, ImportStateApi, ImportedModule, ImportedModuleApi,
};
use lean_types::lean::setup::Import;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use slean_rt::containers::HashMapExt;

/// `mkExtNameMap startingAt`: each persistent extension's name to its index, from `startingAt`.
#[lean_obj::lean_export("Lean.mkExtNameMap", io, boxed)]
pub fn mk_ext_name_map(starting_at: Nat) -> Result<HashMap<Name, Nat>, IoError> {
    let descrs = persistent_env_extensions();
    let mut result: HashMap<Name, Nat> = HashMap::empty();
    let start = starting_at.to_u64().map_or(usize::MAX, |s| s as usize);
    for (i, d) in descrs.iter().enumerate().skip(start) {
        result = result.insert(d.name().clone(), Nat::from_u64(i as u64));
    }
    Ok(result)
}
type Pees = lean_types::lean::environment::PersistentEnvExtensionState<Obj, Obj>;
/// A type-erased extension state, as a `PersistentEnvExtensionState`.
fn pees(s: Obj) -> Pees {
    Pees::from_obj(s)
}
/// `a.set! i v` (out of range, `a` after the runtime's index panic).
fn array_set_bang<T: Value>(a: LArray<T>, i: usize, v: T) -> LArray<T> {
    if i < a.len() {
        a.set(i, v)
    } else {
        LArray::from_obj(region::array_set_panic(a.into_obj(), v.into_obj()))
    }
}
/// `setImportedEntries states mods startingAt`: the extensions from `startingAt` get one entry
/// array per module, then each module's entries go to their extension.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.setImportedEntries", io, boxed)]
pub fn set_imported_entries(
    states: LArray<Obj>,
    mods: LArray<ModuleData>,
    starting_at: Nat,
) -> Result<LArray<Obj>, IoError> {
    let start = starting_at.to_u64().map_or(usize::MAX, |s| s as usize);
    set_imported_entries_in(
        states,
        &mods,
        start,
        None,
        &|_| false,
        &mut Notes::default(),
    )
}

/// [`set_imported_entries`] of an import that has none of the extensions that are `outside` it (spec 011 FR30:
/// [`crate::env::environment::defined_outside`]): its modules' entries are never theirs, whatever their name. Where the import's first modules are
/// a kept one's (`from`, spec 011 FR31), an extension has the arrays that the one of its name had there, and only the later modules are gone through. `notes` gets
/// the names that the extensions had.
fn set_imported_entries_in(
    states: LArray<Obj>,
    mods: &LArray<ModuleData>,
    start: usize,
    from: Option<&ExtendBase>,
    outside: &dyn Fn(&Ext) -> bool,
    notes: &mut Notes,
) -> Result<LArray<Obj>, IoError> {
    let ext_descrs = persistent_env_extensions();
    let ext_name_idx = ExtByName::new(&ext_descrs, start, outside);
    let (n, nb) = (mods.len(), from.map_or(0, |f| f.modules));
    // (a program can put one extension into the list twice: it gets the entries of both names then, as the modules have them, and nothing of the kept import)
    let index = crate::env::environment::extension_index;
    let mut times: slean_base::hash::table::FxHashMap<Option<usize>, usize> = Default::default();
    for d in ext_descrs.iter().skip(start) {
        *times.entry(index(d)).or_default() += 1;
    }
    // by position among the extensions: whether the kept import had none of that name, so that its modules' entries are still to be looked for
    let mut lacks = vec![false; ext_descrs.len()];
    let mut tables = Tables::new(&ext_descrs, states);
    for (i, d) in ext_descrs.iter().enumerate().skip(start) {
        // `{ s with importedEntries := .replicate mods.size #[] }`
        let is_its = ext_name_idx.get(d.name()) == Some(i);
        if let Some(index) = index(d) {
            notes.gets(index, is_its.then(|| d.name()));
            if is_its {
                crate::env::environment::has_the_entries_of(index, d.name());
            }
        }
        let goes_on = is_its && times[&index(d)] == 1;
        let first = from
            .filter(|_| goes_on)
            .and_then(|f| f.entries_of(d.name()));
        lacks[i] = is_its && nb > 0 && first.is_none();
        let entries = match first {
            Some(first) if n == nb => first,
            Some(first) => {
                let more = std::iter::repeat_n(LArray::<Obj>::new(), n - nb);
                LArray::from_vec(first.iter().cloned().chain(more).collect())
            }
            None => LArray::replicate(n, LArray::new()),
        };
        tables.begins(i, entries);
    }
    tables.are_invalid(&ext_name_idx, mods);
    if lacks.contains(&true) {
        for (mod_idx, m) in mods.iter().take(nb).enumerate() {
            each_entries(m, |e, entries| {
                if let Some(i) = ext_name_idx.of(e).filter(|&i| lacks[i]) {
                    tables.place(i, mod_idx, entries);
                }
            });
        }
    }
    let key = unplaced::key(mods);
    if start > 0
        && let Some(left) = unplaced::take(key, &ext_name_idx)
    {
        // A later pass over the same import's modules (extensions that `[init]` declarations
        // registered), whose names no earlier pass gave entries to: only those that none placed can belong to them.
        // `SLEAN_DEBUG=recheck`: the full rescan too, compared structurally.
        let check = slean_base::rechecking().then(|| tables.clone());
        let mut still = Vec::new();
        for (mod_idx, e, entries) in left {
            match ext_name_idx.of(e.as_ref()) {
                Some(i) => tables.place(i, mod_idx, &entries),
                None => still.push((mod_idx, e, entries)),
            }
        }
        unplaced::put(key, still);
        let states = tables.into_states();
        if let Some(mut tables) = check {
            for (mod_idx, m) in mods.iter().enumerate() {
                each_entries(m, |e, entries| {
                    if let Some(i) = ext_name_idx.of(e) {
                        tables.place(i, mod_idx, entries);
                    }
                });
            }
            let full = tables.into_states();
            let mut walk = lean_obj::graph::Walk::new(usize::MAX).runs().thunks();
            let differ = walk.differ(full.as_obj(), states.as_obj());
            assert_eq!(differ, None, "slean recheck (spec 017 FR25)");
        }
        return Ok(states);
    }
    let record = start == 0 && unplaced::recording(key);
    let mut left = Vec::new();
    for (mod_idx, m) in mods.iter().enumerate().skip(nb) {
        each_entries(m, |e, entries| match ext_name_idx.of(e) {
            Some(i) => tables.place(i, mod_idx, entries),
            None if record => left.push((mod_idx, e.to_owned(), entries.clone())),
            None => {}
        });
    }
    if record {
        unplaced::begins(key, &ext_name_idx, left);
    }
    Ok(tables.into_states())
}

/// The extension that some of a module's entries are of: by its name, or by the number that the process has for it.
#[derive(Clone, Copy)]
enum OfExt<'a> {
    Named(&'a Name),
    Numbered(u32),
}

/// An [`OfExt`] that's kept.
enum KeptExt {
    Named(Name),
    Numbered(u32),
}

impl OfExt<'_> {
    fn to_owned(self) -> KeptExt {
        match self {
            OfExt::Named(name) => KeptExt::Named(name.clone()),
            OfExt::Numbered(number) => KeptExt::Numbered(number),
        }
    }
}

impl KeptExt {
    fn as_ref(&self) -> OfExt<'_> {
        match self {
            KeptExt::Named(name) => OfExt::Named(name),
            KeptExt::Numbered(number) => OfExt::Numbered(*number),
        }
    }
}

/// `f` of each of the arrays of entries that the module `m` lists, in its order.
fn each_entries(m: &ModuleData, mut f: impl FnMut(OfExt<'_>, &LArray<Obj>)) {
    match crate::env::pack_read::listed(m.entries().as_obj()) {
        Some(its) => {
            let its = its.iter();
            its.for_each(|(number, its)| f(OfExt::Numbered(*number), its.get()));
        }
        None => {
            let its = m.entries().iter();
            its.for_each(|e| f(OfExt::Named(e.fst()), e.snd()));
        }
    }
}

/// The modules' entries of the extensions while an import puts them together: `{ s with importedEntries := s.importedEntries.set! modIdx entries }` for each of a module's arrays, in place, in
/// tables that the states get at the end. (proofs/EntriesGivenOut.lean)
#[derive(Clone)]
struct Tables<'a> {
    exts: &'a LArray<Ext>,
    states: LArray<Obj>,
    /// By an extension's place in `exts` its state's, if it has one. (A program can have one extension in the list twice, or one whose index is no state's.)
    state_of: Vec<Option<usize>>,
    /// By a state's place the table that it gets.
    its: Vec<Option<LArray<LArray<Obj>>>>,
}

impl Tables<'_> {
    fn new(exts: &LArray<Ext>, states: LArray<Obj>) -> Tables<'_> {
        let index = |d| crate::env::environment::extension_index(d).filter(|i| *i < states.len());
        Tables {
            exts,
            state_of: exts.iter().map(index).collect(),
            its: vec![None; states.len()],
            states,
        }
    }

    /// Lean says of an extension without a state that it's invalid whenever it would give it something, and goes on.
    fn is_invalid(&self, i: usize) {
        if self.state_of[i].is_none() {
            let ext = self.exts.get(i).expect("an index of the extensions");
            let (ext, none) = (ext.to_env_extension(), LArray::new());
            drop(crate::env::environment::modify_state_impl_port(
                ext,
                none,
                |s| s,
            ));
        }
    }

    /// So for each module that lists one.
    fn are_invalid(&self, names: &ExtByName, mods: &LArray<ModuleData>) {
        if self.state_of.iter().all(Option::is_some) {
            return;
        }
        for m in mods.iter() {
            let listed = m.entries().iter().filter_map(|e| names.get(e.fst()));
            listed.for_each(|i| self.is_invalid(i));
        }
    }

    /// The table of the extension at the place `i`, if it has a state: at first that one's.
    fn of(&mut self, i: usize) -> Option<&mut LArray<LArray<Obj>>> {
        let at = self.state_of[i]?;
        let own = || {
            let state = self.states.get(at).expect("a state's index");
            Pees::cast_ref(state).imported_entries().clone()
        };
        Some(self.its[at].get_or_insert_with(own))
    }

    /// `{ s with importedEntries := entries }`
    fn begins(&mut self, i: usize, entries: LArray<LArray<Obj>>) {
        self.is_invalid(i);
        if let Some(its) = self.of(i) {
            *its = entries;
        }
    }

    /// `if s.importedEntries.isEmpty then .replicate modules #[] else s.importedEntries`
    fn is_listed(&mut self, i: usize, modules: usize) {
        if let Some(its) = self.of(i).filter(|its| its.is_empty()) {
            *its = LArray::replicate(modules, LArray::new());
        }
    }

    /// `s.importedEntries.set! module entries`
    ///
    /// spec 017 FR27: an empty array leaves the one that the place has (`replicate`'s, which all share), so that reading the module's entries later (`[init]`'s scan of every module) reads no object
    /// mapped from the module's file; but one standing for a pack-held module's deferred entries (spec 017 FR59) is placed.
    fn place(&mut self, i: usize, module: usize, entries: &LArray<Obj>) {
        let is_nothing = |its: &LArray<Obj>| entries.stays_empty() && its.stays_empty();
        if let Some(its) = self
            .of(i)
            .filter(|its| !its.get(module).is_some_and(is_nothing))
        {
            let table = std::mem::replace(its, LArray::new());
            // (one of a file's that nobody has read isn't read for this: spec 017 FR72)
            let entries = LArray::from_obj(entries.as_obj().clone_unread());
            *its = array_set_bang(table, module, entries);
        }
    }

    /// The states, each with its table.
    fn into_states(self) -> LArray<Obj> {
        let mut states = self.states;
        let mut all = states.make_mut();
        for (at, its) in self.its.into_iter().enumerate() {
            if let Some(its) = its {
                let state = pees(all.take(at)).with_imported_entries(its);
                all.set(at, state.into_obj());
            }
        }
        states
    }
}

/// `mkExtNameMap startingAt` for the lookups of [`set_imported_entries`] and
/// [`set_imported_ir_entries`]: the persistent extensions from `start` on, but for another import's,
/// by their names' cached hashes, then `Name.beq` on a hash match, the last registered of equal
/// names winning as in the `HashMap` `mkExtNameMap` builds. A lookup in that `HashMap` cost 260 ns per entry even with
/// its data in cache, 62 to 90 ms over the 239 K entries of `import Mathlib`.
struct ExtByName {
    by_hash: slean_base::hash::table::FxHashMap<u64, Vec<(Name, usize)>>,
    /// By the process's number for the name ([`crate::env::pack_read::listed`]), which no other name has.
    by_number: slean_base::hash::table::FxHashMap<u32, usize>,
}

impl ExtByName {
    fn new(descrs: &LArray<Ext>, start: usize, outside: &dyn Fn(&Ext) -> bool) -> ExtByName {
        use slean_rt::containers::Key as _;
        let mut its = ExtByName {
            by_hash: Default::default(),
            by_number: Default::default(),
        };
        for (i, d) in descrs.iter().enumerate().skip(start) {
            if outside(d) {
                continue;
            }
            let (name, hash) = (d.name(), d.name().key_hash());
            its.by_hash.entry(hash).or_default().push((name.clone(), i));
            let number = crate::env::import_walk::number(&lean_types::names::kept(name));
            its.by_number.insert(number, i);
        }
        its
    }

    /// The hashes of these names.
    fn hashes(&self) -> impl Iterator<Item = u64> {
        self.by_hash.keys().copied()
    }

    fn of(&self, e: OfExt<'_>) -> Option<usize> {
        match e {
            OfExt::Named(name) => self.get(name),
            OfExt::Numbered(number) => self.by_number.get(&number).copied(),
        }
    }

    fn get(&self, n: &Name) -> Option<usize> {
        use slean_rt::containers::Key as _;
        self.by_hash
            .get(&n.key_hash())?
            .iter()
            .rev()
            .find(|(k, _)| n.key_eq(k))
            .map(|(_, i)| *i)
    }
}

/// The entries the first [`set_imported_entries`] pass of an import could not place (their
/// extensions are registered later, by imported `[init]` declarations), kept for the import's
/// later passes: each of those rescanned every entry of every module (200 K hash lookups on
/// `import Mathlib`) to find the few that belong to the new extensions. Kept on the importing
/// thread while [`finalize_import`] runs, for its module array only (by address and length; the
/// array lives through the call).
///
/// A later pass has to look at every module again where one of its names was in an earlier one, which took the entries of that name away from here: an initializer can move an
/// extension to the end of the list, or give a new one the name of another.
mod unplaced {
    use super::*;
    use slean_base::hash::table::FxHashSet;
    use std::cell::RefCell;

    pub(super) type Key = (usize, usize);
    /// Each array with its module's number and its extension.
    type Left = Vec<(usize, KeptExt, LArray<Obj>)>;

    pub(super) struct Import {
        key: Key,
        /// The names that the passes gave entries to, by their hashes: what's left has none of these.
        names: FxHashSet<u64>,
        left: Option<Left>,
    }

    thread_local! {
        static UNPLACED: RefCell<Option<Import>> = const { RefCell::new(None) };
    }

    pub(super) fn key(mods: &LArray<ModuleData>) -> Key {
        (mods.as_obj().addr(), mods.len())
    }

    /// Records the first pass over `mods` until the guard is dropped.
    pub(super) fn record(mods: &LArray<ModuleData>) -> Guard {
        let import = Import {
            key: key(mods),
            names: FxHashSet::default(),
            left: None,
        };
        slean_base::scoped::replace(&UNPLACED, Some(import))
    }

    pub(super) type Guard = slean_base::scoped::Replaced<Option<Import>>;

    pub(super) fn recording(k: Key) -> bool {
        UNPLACED.with_borrow(|u| u.as_ref().is_some_and(|u| u.key == k))
    }

    /// `f` of the import that's recorded, if it's the one of `k`.
    fn with<R>(k: Key, f: impl FnOnce(&mut Import) -> Option<R>) -> Option<R> {
        UNPLACED.with_borrow_mut(|u| f(u.as_mut().filter(|u| u.key == k)?))
    }

    /// The first pass gave the names of `exts` their entries, and has these `left`.
    pub(super) fn begins(k: Key, exts: &ExtByName, left: Left) {
        with(k, |u| {
            u.names.extend(exts.hashes());
            u.left = Some(left);
            Some(())
        });
    }

    /// The entries left, for a pass that gives the names of `exts` theirs, unless an earlier one gave some to one of these.
    pub(super) fn take(k: Key, exts: &ExtByName) -> Option<Left> {
        with(k, |u| {
            let is_new = !exts.hashes().any(|name| u.names.contains(&name));
            u.names.extend(exts.hashes());
            is_new.then(|| u.left.take()).flatten()
        })
    }

    /// These are left still.
    pub(super) fn put(k: Key, left: Left) {
        with(k, |u| {
            u.left = Some(left);
            Some(())
        });
    }
}
/// `setImportedIREntries states mods`: as `setImportedEntries` for every extension, leaving the
/// entries of extensions without any in `mods` empty.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.setImportedIREntries", io, boxed)]
pub fn set_imported_ir_entries(
    states: LArray<Obj>,
    mods: LArray<ModuleData>,
) -> Result<LArray<Obj>, IoError> {
    set_imported_ir_entries_in(states, &mods, &|_| false)
}

/// [`set_imported_ir_entries`] of an import, as [`set_imported_entries_in`].
fn set_imported_ir_entries_in(
    states: LArray<Obj>,
    mods: &LArray<ModuleData>,
    outside: &dyn Fn(&Ext) -> bool,
) -> Result<LArray<Obj>, IoError> {
    let ext_descrs = persistent_env_extensions();
    let ext_name_idx = ExtByName::new(&ext_descrs, 0, outside);
    let mut tables = Tables::new(&ext_descrs, states);
    tables.are_invalid(&ext_name_idx, mods);
    for (mod_idx, m) in mods.iter().enumerate() {
        each_entries(m, |e, entries| {
            if let Some(i) = ext_name_idx.of(e) {
                // (`importedEntries` has one array per module once a module lists the extension)
                tables.is_listed(i, mods.len());
                tables.place(i, mod_idx, entries);
            }
        });
    }
    Ok(tables.into_states())
}
/// `readModuleDataPartsOfMod mod`: the `.olean`, then for a `module` its `.olean.server` and
/// `.olean.private`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.readModuleDataPartsOfMod", io, boxed)]
pub fn read_module_data_parts_of_mod(
    m: Name,
) -> Result<LArray<Prod<ModuleData, CompactedRegion>>, IoError> {
    files_for(Whose::Programs);
    let (olean, found) = crate::env::pack_read::find(&m)?;
    match found {
        Some(Found::Files(_)) => {
            let olean = FilePath::mk(lean_obj::LString::new(&olean.to_string_lossy()));
            Ok(read_parts(&olean, usize::MAX)?.0)
        }
        // spec 017 DEC-9, FR54: a module in a pack, its own or its package's.
        Some(Found::Held(held)) => crate::env::pack_read::read(&held, false, usize::MAX),
        Some(Found::Other(own)) => Err(crate::env::pack_read::made_by_another(&own)),
        None => Err(no_object_file(&olean, &m)),
    }
}

/// Lean's error for a module `m` that is nowhere, whose first `.olean` file would be `olean`; or for the pack that may
/// hold it, when a slean with another number made that (spec 017 FR73).
pub(crate) fn no_object_file(olean: &std::path::Path, m: &Name) -> IoError {
    let dir = slean_base::modname::dir_of(olean, &lean_types::names::kept(m));
    if let Some(e) = dir.and_then(crate::env::pack_read::in_another_s) {
        return e;
    }
    user_error(&format!(
        "object file '{}' of module {} does not exist",
        olean.display(),
        m
    ))
}

/// spec 017 FR44: whether the file system itself has `p` (following symbolic links), the test
/// before a module's parts are read natively. `System.FilePath.pathExists` also reports a part
/// slean serves from a `.slean` (FR45: user code's `realPath`, `metadata`, `readModuleData`), and
/// reading the module through those files decodes it in every process instead of mapping its
/// regions: 0.9 s to 309-453 s an import of an EthLib module once 4ce497669 served a module's own
/// `.slean` (gruszka-verify, Dec 17).
pub fn on_disk(p: &FilePath) -> bool {
    // (from its directory's names, once an import: spec 044 FR22)
    crate::env::fs_view::exists(std::path::Path::new(p.to_string().as_str()))
}

/// spec 017 FR27: a module's part files, all that it has, and what the import's walk goes by of the first `reads`, which the
/// import reads: the module system's parts when the main file says it is in it.
pub(crate) fn read_parts(m_file: &FilePath, reads: usize) -> Result<(Parts, Said), IoError> {
    // (what an import reads is known: the module's files)
    let read = |f: &FilePath, of: &LArray<_>| slean_rt::observe::own(|| region::read(f, of));
    let main = read(m_file, &LArray::new())?;
    let mut said = vec![said_by(m_file, &main)?];
    let is_module = said[0]
        .as_ref()
        .map_or_else(|| main.fst().is_module(), |s| s.is_module);
    if !is_module {
        return Ok((LArray::from_vec(vec![main]), said));
    }
    let s_file = adjust_file_name(m_file.clone(), OLeanLevel::Server);
    let server = read(&s_file, &LArray::from_vec(vec![main.snd().clone()]))?;
    let p_file = adjust_file_name(m_file.clone(), OLeanLevel::Private);
    let deps = vec![main.snd().clone(), server.snd().clone()];
    let private = read(&p_file, &LArray::from_vec(deps))?;
    let read = [(&s_file, &server), (&p_file, &private)].into_iter();
    for (file, part) in read.take(reads.saturating_sub(1)) {
        said.push(said_by(file, part)?);
    }
    Ok((LArray::from_vec(vec![main, server, private]), said))
}

/// What an import's walk goes by of a module's part files, in the parts' order (`None`: the file's region itself).
pub(crate) type Said = Vec<Option<std::sync::Arc<WentBy>>>;

/// spec 017 FR27: what an import's walk goes by of the part file `path`, read into `part`: `None` where that's the region itself,
/// its file's identity telling of every change ([`slean_olean::file::told`]). Any other's is what the file holds when the
/// walk ends ([`slean_olean_abi::reader::gone_by`]).
///
/// A part that lists a constant under another name than its own is refused ([`listed`]). A file whose identity tells is
/// asked once: a look at each of Mathlib's constants brings 2 GB of its files into memory.
pub(crate) fn said_by(
    path: &FilePath,
    part: &Prod<ModuleData, CompactedRegion>,
) -> Result<Option<std::sync::Arc<WentBy>>, IoError> {
    use slean_olean::file::Told;
    use slean_olean_abi::valid_cache::{NO_DIGEST, Policy, known, note};
    // The identity of the bytes the reader mapped (its `fstat`), not of whatever the path names now, or
    // named at another import's read.
    let (p, root) = (path.to_string(), part.snd().root());
    let (p, root) = (p.as_str(), lean_obj::Value::as_obj(root).addr());
    // (none: another import has read another version since; what this one read is asked as any)
    let Some(of) = slean_olean_abi::reader::identity_of(p, root) else {
        return Ok(None);
    };
    if let Some((id, told)) = of {
        let is_listed = known(&id, Policy::LISTED);
        match told {
            Some(Told::All) if !is_listed => {
                listed(p, part.fst())?;
                note(&id, Policy::LISTED, &NO_DIGEST);
                return Ok(None);
            }
            // (it wasn't asked, since nothing was left to record of a file whose identity tells)
            None | Some(Told::All) if is_listed => return Ok(None),
            _ => {}
        }
    }
    // (its data is looked at by that alone, once its bytes may be: they can be another version's by now)
    let mut said = Ok(());
    let made = |d: &Obj| {
        let d = ModuleData::cast_ref(d);
        said = listed(p, d);
        what_it_says(d)
    };
    let s = slean_olean_abi::reader::gone_by(p, root, made);
    said.map(|()| Some(s))
}

/// spec 014 FR90: refuses the part `d`, read from `file`, when it lists a constant under another name than its own.
fn listed(file: &str, d: &ModuleData) -> Result<(), IoError> {
    let (constants, names) = (d.constants().len(), d.const_names().len());
    if constants != names {
        return Err(user_error(&format!(
            "failed to read file '{file}': {constants} constants are listed under {names} names"
        )));
    }
    let mut constants = d.constants().iter().zip(d.const_names().iter());
    match constants.find(|(c, n)| crate::data::vocab::declaration::ci_name(c) != **n) {
        Some((c, n)) => {
            let own = crate::data::vocab::declaration::ci_name(c).to_string();
            let n = n.to_string();
            Err(user_error(&format!(
                "failed to read file '{file}': the constant {own} is listed as {n}"
            )))
        }
        None => in_tree(file, d),
    }
}

/// spec 014 FR90, from Lean v4.37 on, whose import goes by the part's trees and not by its lists: refuses the part `d`, read from
/// `file`, when a tree of it doesn't say what its list does. (A part without trees is Lean's own error.)
fn in_tree(file: &str, d: &ModuleData) -> Result<(), IoError> {
    use crate::env::const_trie::another_s;
    let named = |names: &LArray<Name>| LArray::<Obj>::cast_ref(names.as_obj()).clone();
    let constants = LArray::<Obj>::cast_ref(d.constants().as_obj()).as_slice();
    let tree = d.const_trie_q().get();
    let extra = d.extra_const_trie_q().get();
    let (names, extras) = (named(d.const_names()), named(d.extra_const_names()));
    let of_constants =
        || tree.and_then(|t| another_s(t.as_obj(), names.as_slice(), Some(constants)));
    let of_extra = || extra.and_then(|t| another_s(t.as_obj(), extras.as_slice(), None));
    match of_constants().or_else(of_extra) {
        Some(n) => {
            let n = Name::cast_ref(&n);
            let what = "is another in the tree of the module's names";
            Err(user_error(&format!(
                "failed to read file '{file}': {n} {what}"
            )))
        }
        None => Ok(()),
    }
}

/// `i`, kept.
pub(crate) fn imported(i: &Import) -> Imported {
    Imported {
        module: lean_types::names::kept(i.module()),
        import_all: i.import_all(),
        is_exported: i.is_exported(),
        is_meta: i.is_meta(),
    }
}

/// Whether the module of `d` is in the module system, and its imports.
fn what_it_says(d: &ModuleData) -> WentBy {
    WentBy {
        is_module: d.is_module(),
        imports: d.imports().iter().map(imported).collect(),
    }
}

/// `readIRPartsOfMod mod`: the `.ir.sig` and `.ir` when the signature file exists.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.readIRPartsOfMod", io, boxed, given(whose = slean_lean::env::fs_view::Whose::Programs))]
pub fn read_ir_parts_of_mod(
    m: Name,
    whose: Whose,
) -> Result<LArray<Prod<ModuleData, CompactedRegion>>, IoError> {
    files_for(whose);
    let (olean, found) = crate::env::pack_read::find(&m)?;
    let files = code_files_of(&olean);
    match found {
        // spec 017 FR54, DEC-9: a module in its package's pack, which holds all of it, or in its own `.slean`, but for one whose code
        // `leanir` wrote apart.
        Some(Found::Held(held)) if matches!(held, Held::Package(..)) || files.is_none() => {
            crate::env::pack_read::read(&held, true, usize::MAX)
        }
        Some(Found::Other(own)) => Err(crate::env::pack_read::made_by_another(&own)),
        _ => files.map_or_else(|| Ok(LArray::new()), |files| read_ir_files(&files)),
    }
}

/// The files with the code of the module whose first `.olean` file is or would be `olean`, if the first of them is there. (From its directory's
/// names, once an import: spec 044 FR22; `pathExists` was a `statx` per module and import.)
pub(crate) fn code_files_of(olean: &std::path::Path) -> Option<LArray<FilePath>> {
    let olean = FilePath::mk(lean_obj::LString::new(&olean.to_string_lossy()));
    let files = Part::CODE.map(|part| part_beside(&olean, part));
    on_disk(&files[0]).then(|| LArray::from_vec(files.into()))
}
pub fn user_error(msg: &str) -> IoError {
    IoError::user_error(lean_obj::LString::new(msg))
}

/// spec 017 FR82: the error of an import that has a module from the file `path`, which is another one by now.
pub(crate) fn replaced(path: &std::path::Path) -> IoError {
    let path = path.display();
    user_error(&format!(
        "'{path}' was replaced while it was being imported"
    ))
}

fn first_of(a: &LArray<Prod<ModuleData, CompactedRegion>>, i: usize) -> Option<ModuleData> {
    a.get(i).map(|p| p.fst().clone())
}
fn last_of(a: &LArray<Prod<ModuleData, CompactedRegion>>) -> Option<ModuleData> {
    a.len().checked_sub(1).and_then(|i| first_of(a, i))
}
fn opt(o: Option<ModuleData>) -> LOption<ModuleData> {
    match o {
        Some(d) => LOption::some(d),
        None => LOption::none(),
    }
}
fn public_module(m: &ImportedModule) -> Option<ModuleData> {
    if m.to_effective_import().has_data() {
        first_of(m.parts(), 0)
    } else {
        last_of(m.ir_parts())
    }
}
fn get_data(m: &ImportedModule, level: OLeanLevel) -> Option<ModuleData> {
    let level = if public_module(m)?.is_module() {
        level
    } else {
        OLeanLevel::Exported
    };
    first_of(m.parts(), level as usize)
}
pub(crate) fn main_module(m: &ImportedModule) -> Option<ModuleData> {
    if m.to_effective_import().has_data() {
        let all = m.to_effective_import().to_import().import_all();
        get_data(
            m,
            if all {
                OLeanLevel::Private
            } else {
                OLeanLevel::Exported
            },
        )
    } else {
        last_of(m.ir_parts())
    }
}
/// `ImportedModule.publicModule? self`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.ImportedModule.publicModule?", boxed)]
pub fn public_module_q(m: &ImportedModule) -> LOption<ModuleData> {
    opt(public_module(m))
}
/// `ImportedModule.getData? self level`: without the module system, only the exported level.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.ImportedModule.getData?", boxed, repr(x1 = u8))]
pub fn get_data_q(m: &ImportedModule, level: OLeanLevel) -> LOption<ModuleData> {
    opt(get_data(m, level))
}
/// `ImportedModule.mainModule? self`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.ImportedModule.mainModule?", boxed)]
pub fn main_module_q(m: &ImportedModule) -> LOption<ModuleData> {
    opt(main_module(m))
}
/// `ImportedModule.serverData? self level`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.ImportedModule.serverData?", boxed, repr(x1 = u8))]
pub fn server_data_q(m: &ImportedModule, level: OLeanLevel) -> LOption<ModuleData> {
    let level = if m.to_effective_import().to_import().import_all() {
        OLeanLevel::Private
    } else if level as u8 >= OLeanLevel::Server as u8 {
        level
    } else {
        OLeanLevel::Exported
    };
    opt(get_data(m, level))
}
/// `ImportedModule.irData? self loadIRSig`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.ImportedModule.irData?", boxed)]
pub fn ir_data_q(m: &ImportedModule, load_ir_sig: bool) -> LOption<ModuleData> {
    opt(match ir_part(m, load_ir_sig) {
        IrPart::Main => main_module(m),
        IrPart::Code(i) => first_of(m.ir_parts(), i),
    })
}

/// Which part of a module its `irData?` is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IrPart {
    /// Its `mainModule?`.
    Main,
    /// The one at this place of its `irParts`.
    Code(usize),
}

pub(crate) fn ir_part(m: &ImportedModule, load_ir_sig: bool) -> IrPart {
    let is_module = || main_module(m).is_some_and(|d| d.is_module());
    let Some(last) = m.ir_parts().len().checked_sub(1).filter(|_| is_module()) else {
        return IrPart::Main;
    };
    match !load_ir_sig || m.to_effective_import().to_import().import_all() {
        true => IrPart::Code(last),
        false => IrPart::Code(0),
    }
}
/// `ImportState.markAllExported self`: every module's `isExported` set (for `shake`).
#[lean_obj::lean_export("Lean.ImportState.markAllExported")]
pub fn mark_all_exported(s: ImportState) -> ImportState {
    let map = s.module_name_map();
    let new_map = map.fold(map.clone(), |acc, k, v| {
        let imp = v.to_effective_import().to_import();
        if imp.is_exported() {
            return acc;
        }
        let imp = Import::mk(imp.module().clone(), imp.import_all(), true, imp.is_meta());
        let eff = v.to_effective_import();
        let eff = EffectiveImport::mk(imp, eff.ir_phases(), eff.has_data());
        let v2 = ImportedModule::mk(
            eff,
            v.parts().clone(),
            v.ir_parts().clone(),
            v.needs_ir_trans(),
        );
        acc.insert(k.clone(), v2)
    });
    ImportState::mk(new_map, s.module_names().clone())
}

// ----- importModulesCore -----

use lean_types::init::system::st::Ref;

use crate::env::import_walk::{self, Left, Whole};
use crate::env::made_of::MadeOf;
use crate::env::pack_read::Parts;
use crate::env::parallel_import::GoesBy;
use crate::env::session_base::{Kept, Made, Notes};

/// `ImportArtifacts.olean?` and the like: `toArrays[i]?.bind (·[j]?)` (the structure is its one
/// field at runtime).
pub(crate) fn art(arts: &Obj, i: usize, j: usize) -> Option<FilePath> {
    LArray::<LArray<FilePath>>::cast_ref(arts)
        .get(i)
        .and_then(|a| a.get(j).cloned())
}
/// `ImportArtifacts.oleanParts inServer arts`.
pub fn import_artifacts_olean_parts(in_server: bool, arts: &Obj) -> LArray<FilePath> {
    let mut fnames = LArray::new();
    if let Some(m_file) = art(arts, 0, 0) {
        fnames = fnames.push(m_file);
        if let Some(s_file) = art(arts, 0, 1) {
            let p = art(arts, 0, 2);
            if in_server || p.is_some() {
                fnames = fnames.push(s_file);
            }
            if let Some(p_file) = p {
                fnames = fnames.push(p_file);
            }
        }
    }
    fnames
}
/// `ImportArtifacts.irParts arts`.
pub fn import_artifacts_ir_parts(arts: &Obj) -> LArray<FilePath> {
    LArray::<LArray<FilePath>>::cast_ref(arts)
        .get(1)
        .cloned()
        .unwrap_or_else(LArray::new)
}

/// spec 017 FR28: the chains of region files of the module `m` (its `.olean` parts, its
/// `.ir.sig` and `.ir`), for validation ahead of the walk; none for a module in a `.slean`. `arts`: what `--setup` names for it.
pub(crate) fn part_chains(m: &Name, arts: Option<Obj>, in_server: bool) -> Vec<Vec<String>> {
    let strings = |fs: &LArray<FilePath>| -> Vec<String> {
        fs.iter()
            .map(|f| f.to_string().as_str().to_owned())
            .collect()
    };
    let chains = match arts {
        Some(a) if crate::env::native_slean::setup_slean(art(&a, 0, 0).as_ref()).is_some() => {
            return Vec::new();
        }
        Some(a) => vec![
            strings(&import_artifacts_olean_parts(in_server, &a)),
            strings(&import_artifacts_ir_parts(&a)),
        ],
        None => {
            let Ok(m_file) = crate::data::util::path::find_olean_own(m.clone()) else {
                return Vec::new();
            };
            if !on_disk(&m_file) {
                return Vec::new();
            }
            let mut olean = vec![m_file.clone()];
            for level in [OLeanLevel::Server, OLeanLevel::Private] {
                let f = adjust_file_name(m_file.clone(), level);
                if on_disk(&f) {
                    olean.push(f);
                }
            }
            let ir: Vec<FilePath> = Part::CODE
                .into_iter()
                .map(|part| part_beside(&m_file, part))
                .take_while(on_disk)
                .collect();
            vec![
                strings(&LArray::from_vec(olean)),
                strings(&LArray::from_vec(ir)),
            ]
        }
    };
    chains.into_iter().filter(|c| !c.is_empty()).collect()
}

/// `importModulesCore (globalLevel := level) imports arts |>.run`, from `{}`, by the rule for an
/// import's files ([`crate::env::fs_view::reading`]). Of statements that nobody else has: a program's own can say something else before the
/// walk is over (spec 014 FR105).
pub(crate) fn walk_imports(
    imports: &LArray<Import>,
    level: OLeanLevel,
    arts: &Obj,
    begun: Begun,
) -> Result<Walked, IoError> {
    let is_module = (level as u8) < (OLeanLevel::Private as u8);
    let itself = slean_kernel_lean::headers::asked(is_module, imports);
    let imports = statements(&itself);
    let none = ImportState::mk(slean_rt::containers::HashMapExt::empty(), LArray::new());
    let (left, ended) = modules_of(&imports, level, arts, is_module, false, &none, begun);
    ended?;
    let read = import_walk::state(none, &left);
    let modules = left.came;
    let parts = import_parts(whole_of(&modules), false)?;
    let of = |(m, d): (&Whole, &ModuleData)| {
        Module::named(m.name.clone(), m.module.to_effective_import(), d)
    };
    let by_kernel = Arc::new(ImportRead {
        itself,
        modules: modules.iter().zip(&parts.module_data).map(of).collect(),
        files: slean_kernel_lean::headers::files(regions_of(&parts.modules)),
    });
    Ok(Walked {
        read,
        parts,
        imports,
        level,
        by_kernel,
        by_name: modules.iter().map(|m| m.by_name(is_module)).collect(),
    })
}

fn whole_of(modules: &[Whole]) -> Vec<ImportedModule> {
    modules.iter().map(|m| m.module.clone()).collect()
}

/// What `importModulesCore imports` makes of the state `from`, and the error that it ends with, if one, as Lean's own words have it. Of an import that has
/// begun: somebody has said whose it is.
fn modules_of(
    imports: &LArray<Import>,
    global_level: OLeanLevel,
    arts: &Obj,
    is_exported: bool,
    load_ir_sig: bool,
    from: &ImportState,
    _: Begun,
) -> (Left, Result<(), IoError>) {
    let _reading = crate::env::pack_read::reading();
    crate::elab::import::note_search(arts);
    let asks = Asks {
        level: global_level,
        signatures: load_ir_sig,
    };
    import_walk::walk(imports, Takes::at_first(is_exported), asks, arts, from)
}

/// The regions of an import that read `modules`, as its header has them: of all of these the module's parts, then of all their code's.
pub(crate) fn regions_of(modules: &[ImportedModule]) -> impl Iterator<Item = &CompactedRegion> {
    use lean_types::lean::environment::ImportedModuleApi as _;
    let parts = modules.iter().flat_map(|m| m.parts().iter());
    let code = modules.iter().flat_map(|m| m.ir_parts().iter());
    parts.chain(code).map(|p| p.snd())
}

/// spec 033 FR15: whether an import of what `env` imports, made now, would read what that one has read: by an import's own walk. (A package can be in an earlier directory of the search path by now,
/// or a module have files that it hadn't: neither is a change of any file that was read.) By olean/db.
pub fn reads_the_same(env: &LeanEnvironment) -> bool {
    let header = crate::env::environment::header(env);
    let is_module = header.is_module();
    let level = [OLeanLevel::Private, OLeanLevel::Exported][usize::from(is_module)];
    let begun = crate::env::fs_view::begin_import(Whose::Sleans);
    crate::data::util::path::finds_roots(crate::data::util::path::no_roots());
    let none = ImportState::mk(HashMapExt::empty(), LArray::new());
    let (imports, arts) = (header.imports(), Obj::boxed(0));
    let (left, ended) = modules_of(imports, level, &arts, is_module, false, &none, begun);
    let now = LArray::from_vec(regions_of(&whole_of(&left.came)).cloned().collect());
    ended.is_ok() && crate::elab::import::has_read(env, &now) // not a Lean exception: an import's `IO` error, with which it would read something else
}

/// The import statements that `itself` says.
fn statements(itself: &slean_olean::agree::Header) -> LArray<Import> {
    let import = |(module, [all, exported, meta]): &(slean_base::names::Name, [bool; 3])| {
        Import::mk(lean_types::names::object(module), *all, *exported, *meta)
    };
    LArray::from_vec(itself.imports.iter().map(import).collect())
}

/// The statements of the import that gave `env` its imported constants, for who has it made again ([`import_of`]).
pub fn asked_for(env: &LeanEnvironment) -> Result<LArray<Import>, IoError> {
    Ok(statements(&import_of(env)?.itself))
}

/// spec 014 FR105: what slean's own walk over the modules that `imports` name has read. Only [`walk_imports`] makes one, and only an
/// environment made of one has the constants of its imports by the kernel's word: a program that calls `finalizeImport` itself gives it
/// whatever it has put together.
pub(crate) struct Walked {
    read: ImportState,
    parts: ImportParts,
    imports: LArray<Import>,
    level: OLeanLevel,
    /// What the kernel keeps of it: made here, before any code of these modules has run.
    by_kernel: Arc<ImportRead>,
    /// Where its modules are, and what it has of each, for those that are in a file.
    by_name: Vec<Option<crate::env::pack_read::by_name::Module>>,
}

/// Which of the data parts of `m` an import has: in its private scope, and in the one that it shows if it's a `module`.
pub(crate) fn levels_of(m: &ImportedModule, is_module: bool) -> [Option<u8>; 2] {
    let import = m.to_effective_import();
    let public = public_module(m).filter(|_| import.has_data());
    let all = import.to_import().import_all();
    let level = |d: &ModuleData| if d.is_module() && all { 2 } else { 0 };
    [
        public.as_ref().map(level),
        public
            .filter(|_| is_module && import.to_import().is_exported())
            .map(|_| 0),
    ]
}

impl Walked {
    pub(crate) fn read(&self) -> &ImportState {
        &self.read
    }

    /// Leaves what was read where it is: it's never freed, or with the session that imported (spec 044 OQ2).
    pub(crate) fn let_be(self) {
        let _ = lean_types::externs::init::system::io::forget(self.read);
    }

    /// Its environment ([`finalize_import_as`]); `notes` as in [`finalize_loop`].
    pub(crate) fn finalize(
        &self,
        opts: lean_types::lean::data::options::Options,
        trust_level: u32,
        leak_env: bool,
        load_exts: bool,
        notes: &mut Notes,
    ) -> Result<LeanEnvironment, IoError> {
        finalize_import_as(
            &self.read,
            &self.parts,
            self.imports.clone(),
            opts,
            trust_level,
            leak_env,
            load_exts,
            self.level,
            self.level != OLeanLevel::Private,
            Some(self),
            notes,
        )
    }
}

/// From now on the kernel knows the imported constants of `env`, made of what a walk of slean's own `read`.
fn note_import(env: &LeanEnvironment, read: &Arc<ImportRead>) {
    use lean_types::lean::environment::{LeanEnvironmentApi as _, VisibilityMapApi as _};
    for base in [env.base().private(), env.base().public()] {
        slean_kernel_lean::environment::note_import(base, read.clone());
    }
}

/// `importModulesCore imports globalLevel arts isExported loadIRSig` (in `ImportStateM`, the
/// state reference `st`): the import closure with each module's import level.
#[lean_obj::lean_export("Lean.importModulesCore", io, boxed, repr(x1 = u8), types(ret = "()"))]
pub fn import_modules_core(
    imports: &LArray<Import>,
    global_level: OLeanLevel,
    arts: Obj,
    is_exported: bool,
    load_ir_sig: bool,
    st: &Ref<Obj, ImportState>,
) -> Result<Obj, IoError> {
    // (an import of its own: spec 044 FR22)
    let begun = crate::env::fs_view::begin_import(Whose::Programs);
    let st = LeanRef::<ImportState>::new(st.as_obj().clone()).expect("ImportStateM's state");
    let walk = |from: &ImportState| {
        modules_of(
            imports,
            global_level,
            &arts,
            is_exported,
            load_ir_sig,
            from,
            begun,
        )
    };
    // (with an error, too, the state is what the walk had come to: who catches it goes on from there)
    let (left, ended) = walk(&st.get());
    st.modify(|from| import_walk::state(from, &left));
    ended.map(|()| Obj::boxed(0))
}

// ----- subsumesInfo -----

use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::expr::{Expr, ExprView};

fn names_eq(a: &lean_types::List<Name>, b: &lean_types::List<Name>) -> bool {
    let (mut a, mut b) = (a.iter(), b.iter());
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) if x == y => {}
            _ => return false,
        }
    }
}
/// `subsumesInfo.isPropCheap constMap ty`: `ty = ∀ ..., p xs...` with `p : ∀ args..., Prop` for
/// as many `args` as `xs`.
fn is_prop_cheap(find: &dyn Fn(&Name) -> Option<ConstantInfo>, ty: &Expr) -> bool {
    let mut ty = ty.clone();
    loop {
        let body = match ty.view() {
            ExprView::ForallE { body, .. } => body.clone(),
            _ => break,
        };
        ty = body;
    }
    let f = crate::data::vocab::expr::get_app_fn(&ty);
    let n = match f.view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => return false,
    };
    let Some(decl) = find(&n) else {
        return false;
    };
    let mut p = to_constant_val(&decl).r#type().clone();
    let num_args = crate::data::vocab::expr::get_app_num_args(&ty)
        .to_u64()
        .unwrap_or(u64::MAX);
    for _ in 0..num_args {
        let body = match p.view() {
            ExprView::ForallE { body, .. } => body.clone(),
            _ => return false,
        };
        p = body;
    }
    crate::data::vocab::expr::is_prop(&p)
}
/// Whether the two have one name, one type and the same universe parameters.
fn alike(cinfo1: &ConstantInfo, cinfo2: &ConstantInfo) -> bool {
    let (v1, v2) = (to_constant_val(cinfo1), to_constant_val(cinfo2));
    // (asked of the rows where they're there: two types that nobody has read aren't made for it, spec 017 FR83)
    let same = |a: &Expr, b: &Expr| {
        let by_rows = slean_pages::same(a.as_obj(), b.as_obj());
        by_rows.unwrap_or_else(|| slean_leanobj::expr_eq::expr_eqv(a, b))
    };
    v1.name() == v2.name()
        && same(v1.r#type(), v2.r#type())
        && names_eq(v1.level_params(), v2.level_params())
}
/// `subsumesInfo constMap cinfo₁ cinfo₂`: the same theorem or axiom, `cinfo₁` possibly richer (a
/// theorem exported as an axiom).
pub fn subsumes_info(
    find: &dyn Fn(&Name) -> Option<ConstantInfo>,
    cinfo1: &ConstantInfo,
    cinfo2: &ConstantInfo,
) -> bool {
    if !alike(cinfo1, cinfo2) {
        return false;
    }
    match (cinfo1.view(), cinfo2.view()) {
        (ConstantInfoView::ThmInfo { val: t1 }, ConstantInfoView::ThmInfo { val: t2 }) => {
            names_eq(t1.all(), t2.all())
        }
        (ConstantInfoView::ThmInfo { val: t1 }, ConstantInfoView::AxiomInfo { val: a2 }) => {
            let all = t1.all();
            let mut it = all.iter();
            matches!((it.next(), it.next()), (Some(n), None) if n == to_constant_val(cinfo2).name())
                && !a2.is_unsafe()
        }
        (ConstantInfoView::AxiomInfo { val: a1 }, ConstantInfoView::AxiomInfo { val: a2 }) => {
            a1.is_unsafe() == a2.is_unsafe() && is_prop_cheap(find, a1.to_constant_val().r#type())
        }
        _ => false,
    }
}

/// `OLeanEntries.get e level`.
#[lean_obj::lean_export("Lean.OLeanEntries.get", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed, repr(x2 = u8))]
pub fn olean_entries_get(e: &OLeanEntries<Obj>, level: OLeanLevel) -> Obj {
    entries_at(e, level).clone()
}
/// `OLeanEntries.uniform a`: the same entries at every level.
#[lean_obj::lean_export("Lean.OLeanEntries.uniform", erased = [0], red_arg(x1))]
pub fn olean_entries_uniform(a: Obj) -> OLeanEntries<Obj> {
    OLeanEntries::mk(a.clone(), a.clone(), a)
}

// ----- `finalizeImport` (Lean source: src/Lean/Environment.lean) -----

lean_obj::import! {
    /// `ST.Prim.mkRef`.
    fn fi_mk_ref(v: Obj) -> Obj = "lean_st_mk_ref";
}

/// `ST.Prim.mkRef v` (a fresh `IO.Ref`).
pub(crate) fn mk_ref(v: Obj) -> Obj {
    fi_mk_ref(v)
}

/// `finalizeImport s imports opts trustLevel leakEnv loadExts level isModule loadIRSig`: the imported
/// environment: its constant maps ([`import_const_maps`]; a constant two modules define differently
/// fails the import with `throwAlreadyImported`'s error), the imported extension entries, then the
/// extensions' finalization, the realization context last.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lean.finalizeImport",
    io,
    boxed,
    repr(x6 = u8),
    types(x0 = "lean_types::lean::environment::ImportState")
)]
pub fn finalize_import(
    s: impl std::borrow::Borrow<ImportState>,
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    leak_env: bool,
    load_exts: bool,
    level: OLeanLevel,
    is_module: bool,
    load_ir_sig: bool,
) -> Result<LeanEnvironment, IoError> {
    let s = s.borrow();
    let parts = import_parts(modules_in(s), load_ir_sig)?;
    finalize_import_as(
        s,
        &parts,
        imports,
        opts,
        trust_level,
        leak_env,
        load_exts,
        level,
        is_module,
        None,
        &mut Notes::default(),
    )
}

/// [`finalize_import`]; `walked` is what slean's own walk has read, where that made `s` and `parts`, and `notes` as in [`finalize_loop`].
#[allow(clippy::too_many_arguments)]
fn finalize_import_as(
    s: &ImportState,
    parts: &ImportParts,
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    leak_env: bool,
    load_exts: bool,
    level: OLeanLevel,
    is_module: bool,
    walked: Option<&Walked>,
    notes: &mut Notes,
) -> Result<LeanEnvironment, IoError> {
    // spec 031 FR85: imported modules need every module's extensions and attribute
    // implementations registered (`lake` defers the frontend's until an import; an empty
    // environment, Lake's TOML parser's, needs none).
    slean_leanobj::port::frontend_needed();
    // spec 044 OQ2: a session's import is freed with the session, not leaked for the rest of the
    // process: neither its constant maps built persistent nor its environment marked so (a worker
    // kept every session's imported environment, 26 MiB a session, and its maps, 8.7 MiB)
    let leak_env = leak_env && !lean_obj::session::bound();

    let by_name = walked.map_or(&[][..], |walked| &walked.by_name);
    let maps = import_const_maps(s, &imports, parts, by_name, is_module, leak_env)?;
    assemble_import(
        parts,
        maps,
        imports,
        opts,
        trust_level,
        leak_env,
        load_exts,
        level,
        is_module,
        None,
        walked.map(|walked| &walked.by_kernel),
        notes,
    )
}

/// Whether `module` is of one of the toolchain's libraries whose compiled code Lake's process may have, and
/// `lean` never has.
pub fn is_a_tool_s(module: &Name) -> bool {
    use slean_base::names::Part::Str;
    lean_types::names::parts(module, |parts| {
        matches!(
            parts,
            [Str("Lake" | "LakeMain" | "LeanExport" | "LeanChecker"), ..]
        )
    })
}

/// spec 044 FR45: the run of the module `main` itself, in Lake's process, leaves it when the module is a
/// tool's ([`is_a_tool_s`]): what it declares has the names of the compiled code there.
pub fn leave_lakes_process_as(main: &Name) -> Result<(), IoError> {
    if slean_rt::session::may_leave()
        && is_a_tool_s(main)
        && slean_rt::session::leave("a module of Lake's")
    {
        return Err(user_error("the run of this file is over"));
    }
    Ok(())
}

/// spec 011 FR31: an extension of a base to an import, decided ([`plan_extend`]) before anything
/// of it runs: the import's parts and its constant maps, extended from the base's.
pub(crate) struct ExtendPlan<'a> {
    parts: &'a ImportParts,
    maps: ConstMaps,
    from: ExtendBase,
    imports: LArray<Import>,
    level: OLeanLevel,
    by_kernel: Arc<ImportRead>,
}

/// spec 011 FR31: what extending `base`, an import's environment, to the import that `walked` read takes, decided before
/// anything of the extension runs ([`extend_planned`] then runs the other modules' initializers):
/// `None` when `base` cannot be extended so: its modules are not
/// the first of the import's, in its order and imported as it imports them, it holds local constants, the kernel doesn't know it
/// for an import's (spec 014 FR105), or
/// another module's constant is in it already (the cold path then decides between the two
/// definitions, or reports the conflict). A base declined so has run nothing in the
/// process: its
/// initializers would have registered their persistent extensions before the import's own, in the
/// base's order, which a module's `.olean` writes its extensions' entries in (the oracle, 23
/// Mathlib modules, when a base was declined and the import fell back to a cold one).
pub(crate) fn plan_extend<'a>(
    kept: Arc<Kept>,
    walked: &'a Walked,
    leak_env: bool,
) -> Result<Option<ExtendPlan<'a>>, IoError> {
    slean_leanobj::port::frontend_needed();
    let base = kept.env();
    if import_of(base).is_err() {
        return Ok(declined(format_args!("a base that is no import's")));
    }
    let (s, parts, level) = (&walked.read, &walked.parts, walked.level);
    let is_module = level != OLeanLevel::Private;
    if extendable(base, parts, is_module).is_none() {
        return Ok(None);
    }
    let by_name = &walked.by_name;
    let maps = import_const_maps(s, &walked.imports, parts, by_name, is_module, leak_env)?;
    let from = ExtendBase::of(kept);
    let imports = walked.imports.clone();
    Ok(Some(ExtendPlan {
        parts,
        maps,
        from,
        imports,
        level,
        by_kernel: walked.by_kernel.clone(),
    }))
}

/// spec 011 FR31: the extension that [`plan_extend`] decided. Its extensions' states are made as a new import makes them.
pub(crate) fn extend_planned(
    plan: ExtendPlan<'_>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    leak_env: bool,
    load_exts: bool,
    notes: &mut Notes,
) -> Result<LeanEnvironment, IoError> {
    assemble_import(
        plan.parts,
        plan.maps,
        plan.imports,
        opts,
        trust_level,
        leak_env,
        load_exts,
        plan.level,
        plan.level != OLeanLevel::Private,
        Some(&plan.from),
        Some(&plan.by_kernel),
        notes,
    )
}

/// spec 011 FR32: no extension of a base, logged with `why` (`SLEAN_LOG=env-loader`).
fn declined<T>(why: std::fmt::Arguments<'_>) -> Option<T> {
    slean_base::logln!(
        "env-loader",
        "declined {why}{}",
        crate::env::session_base::importer()
    );
    None
}

/// spec 011 FR31, spec 044 FR18: what an import goes by whose first modules (or all of them) are a kept one's: its extensions, and its number of modules.
///
/// Handed on are the modules' entries, and to an import of the same modules the states that it would make alike ([`handed_on`]). Every other function that an import calls runs
/// again, where Lean's import calls it and with the environment as it is there.
pub(crate) struct ExtendBase {
    exts: LArray<Obj>,
    modules: usize,
    kept: Arc<Kept>,
}

impl ExtendBase {
    fn of(kept: Arc<Kept>) -> ExtendBase {
        use lean_types::lean::environment::{
            EnvironmentHeaderApi as _, KernelEnvironmentApi as _, LeanEnvironmentApi as _,
            VisibilityMapApi as _,
        };
        ExtendBase {
            exts: kept.env().base().private().extensions().clone(),
            modules: crate::env::environment::header(kept.env()).modules().len(),
            kept,
        }
    }

    /// How its state of the extension `d` was made, where an import of `modules` modules, whose `notes` are these, can have it ([`handed_on`]).
    fn has_state_of(&self, d: &Ext, modules: usize, notes: &mut Notes) -> Option<&Arc<Made>> {
        let index = crate::env::environment::extension_index(d)?;
        let can = modules == self.modules
            && crate::env::parallel_import::goes_by(d).is_some()
            && self.kept.is_alike(notes);
        can.then(|| self.kept.has_state_of(index))?
    }

    /// Its modules' entries of the extension with this name; `None` where it had no such one.
    fn entries_of(&self, name: &Name) -> Option<LArray<LArray<Obj>>> {
        let entries = self.entries_in(&self.exts, name)?;
        (entries.len() == self.modules).then_some(entries)
    }

    /// The entries of the extension with this name in `states`, one of the arrays that it has of them.
    fn entries_in(&self, states: &LArray<Obj>, name: &Name) -> Option<LArray<LArray<Obj>>> {
        let state = pees(states.get(self.kept.index_of(name)?)?.clone());
        Some(state.imported_entries().clone())
    }
}

/// The imported entries that the function of the persistent extension `d` goes by in `env`: its own, and those of the extension with its summaries, if it has one
/// ([`summaries_of`](crate::env::parallel_import::summaries_of)). None for that one where no extension has the name, which is an error of the function's.
fn entries_for(d: &Ext, env: &LeanEnvironment) -> Vec<LArray<LArray<Obj>>> {
    let of = |d: &Ext| {
        let s = fpe_get_state(
            EnvExtension::<Obj>::cast_ref(d.to_env_extension().as_obj()),
            env,
        );
        pees(s).imported_entries().clone()
    };
    let name = crate::env::parallel_import::summaries_of(d);
    let its = name.and_then(|name| {
        // (as the function itself finds it: the first in the list)
        let all = persistent_env_extensions();
        all.iter().find(|e| e.name() == name.get()).map(of)
    });
    std::iter::once(of(d)).chain(its).collect()
}

/// Whether these are the very entries of the same modules.
fn are_the_same(a: &LArray<LArray<Obj>>, b: &LArray<LArray<Obj>>) -> bool {
    let same = |(a, b): (&LArray<Obj>, &LArray<Obj>)| a.as_obj().ptr_eq(b.as_obj());
    a.as_obj().ptr_eq(b.as_obj()) || a.len() == b.len() && a.iter().zip(b.iter()).all(same)
}

/// spec 044 FR18: the state of the persistent extension `descr` (its index `idx`; what its function goes by in this import: [`entries_for`]) and how it was made, if the kept import
/// `from` has it, this import is of the same modules, and the function would make the same here: one of Lean's own ([`goes_by`](crate::env::parallel_import::goes_by)). It counts the
/// heartbeats that this took.
fn handed_on(
    from: &ExtendBase,
    descr: &Ext,
    idx: usize,
    entries: &[LArray<LArray<Obj>>],
    ctx: &Obj,
    notes: &mut Notes,
) -> Option<(Obj, Arc<Made>)> {
    use lean_types::lean::environment::PersistentEnvExtensionStateApi as _;
    let (now, summaries) = (&entries[0], entries.get(1));
    let made = from.has_state_of(descr, now.len(), notes)?.clone();
    let base = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(from.exts.get(idx)?);
    // (it was made of these very entries: a program can put the extension into the list under another name, whose entries are others, or give the one with the summaries another
    // name)
    let its = made.summaries.as_ref();
    let its = its.map(|its| LArray::<LArray<Obj>>::cast_ref(its.get()));
    let same = match (its, summaries) {
        (Some(its), Some(now)) => are_the_same(its, now),
        (its, now) => its.is_none() && now.is_none(),
    };
    if !same || !are_the_same(base.imported_entries(), now) {
        return None;
    }
    crate::env::parallel_import::recheck(descr, now, ctx, base.state(), "spec 044 FR18");
    // (an object of its own around the state: spec 044 FR52)
    let slot = PersistentEnvExtensionState::<Obj, Obj>::mk(now.clone(), base.state().clone());
    let beats = slean_rt::alloc::get_num_heartbeats();
    slean_rt::alloc::set_heartbeats(beats.wrapping_add(made.heartbeats));
    Some((slot.into_obj(), made))
}

/// spec 044 FR17, spec 011 FR32: the import that was `kept`, for another one of the same modules: its constants, header and modules' entries, and the
/// extensions' states made as a new import makes them, but for those that it hands on. It has all entries that the extensions registered now can have
/// ([`Kept::has_all_entries`]), and the files are as they were ([`crate::elab::import::stale_file`]).
pub(crate) fn import_again(
    kept: Arc<Kept>,
    opts: lean_types::lean::data::options::Options,
    leak_env: bool,
    level: OLeanLevel,
) -> Result<LeanEnvironment, IoError> {
    use lean_types::lean::environment::{
        Diagnostics, DiagnosticsApi as _, EnvironmentHeaderApi as _, KernelEnvironmentApi as _,
        LeanEnvironmentApi as _, VisibilityMap, VisibilityMapApi as _,
    };
    use slean_rt::containers::PersistentHashMapExt as _;
    slean_leanobj::port::frontend_needed();
    let env = kept.env().clone();
    let from = ExtendBase::of(kept);
    let header = crate::env::environment::header(&env);
    let (mods, modules) = (header.module_data().clone(), header.modules().clone());
    let exts = crate::env::environment::env_ext_mk_initial_ext_states()?;
    let outside = crate::env::environment::defined_outside(&modules);
    let _unplaced = unplaced::record(&mods);
    let notes = &mut Notes::default();
    let extensions = set_imported_entries_in(exts.clone(), &mods, 0, Some(&from), &outside, notes)?;
    let ext_gens = crate::env::environment::ensure_gens_array_size_port(LArray::new());
    let begins = |view: &lean_types::lean::environment::KernelEnvironment, exts, ir| {
        let nothing =
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::empty();
        lean_types::lean::environment::KernelEnvironment::mk(
            view.constants_unrecorded().clone(),
            view.quot_init(),
            Diagnostics::mk(nothing.into_obj(), false),
            view.imported_extra_consts().clone(),
            exts,
            ir,
            ext_gens.clone(),
            Nat::small(0),
            view.header().clone(),
        )
    };
    // `irBaseExts`, and `serverBaseExts` for the server: what the extensions begin with, and the entries there
    let descrs = persistent_env_extensions();
    let by_name = ExtByName::new(&descrs, 0, &outside);
    let with_entries_in = |states: &LArray<Obj>, none: LArray<LArray<Obj>>| {
        descrs
            .iter()
            .enumerate()
            .fold(exts.clone(), |made, (i, d)| {
                let is_its = by_name.get(d.name()) == Some(i);
                let entries = is_its.then(|| from.entries_in(states, d.name())).flatten();
                let entries = entries.unwrap_or_else(|| none.clone());
                let with = |s| pees(s).with_imported_entries(entries).into_obj();
                crate::env::environment::modify_state_impl_port(d.to_env_extension(), made, with)
            })
    };
    let ir = with_entries_in(env.base().private().ir_base_exts(), LArray::new());
    let server = match level {
        OLeanLevel::Server => {
            let none = LArray::replicate(mods.len(), LArray::new());
            with_entries_in(env.server_base_exts(), none)
        }
        _ => extensions.clone(),
    };
    let private = begins(env.base().private(), extensions, ir);
    let public = begins(env.base().public(), exts.clone(), exts);
    let mut again = crate::env::environment::of_kernel_env(private.clone())
        .with_base(VisibilityMap::mk(private, public))
        .with_server_base_exts(server);
    if leak_env {
        again = lean_types::externs::init::system::io::mark_persistent(again);
    }
    let again = finalize_loop(mods, opts.clone(), 0, again, leak_env, Some(&from), notes)?;
    Ok(with_realizations(again, opts))
}

/// `env` as `finalizeImport` leaves it: with a context of its own for what's realized in it, and an empty map.
pub fn with_realizations(
    env: LeanEnvironment,
    opts: lean_types::lean::data::options::Options,
) -> LeanEnvironment {
    use lean_types::lean::environment::{
        LeanEnvironmentApi as _, RealizationContext, RealizationContextApi as _,
    };
    let ctx = RealizationContext::mk(
        lean_types::init::core::NonScalar::from_obj(env.clone().into_obj()),
        opts,
        crate::env::environment::realize_map_ref(),
    );
    env.with_import_realization_ctx_q(LOption::some(ctx))
}

/// What `finalizeImport` reads of an import's modules, in its order: each module, its main data
/// (`level`'s) and its IR data.
struct ImportParts {
    modules: Vec<ImportedModule>,
    module_data: Vec<ModuleData>,
    ir_data: Vec<ModuleData>,
}

/// The imported constant maps: `const2ModIdx`, the private constants, the public constants.
type ConstMaps = (
    ImportedConsts<ConstantInfo>,
    ImportedConsts<ConstantInfo>,
    ImportedConsts<Obj>,
);

/// The modules of the state `s`, in the order of `moduleNames`.
fn modules_in(s: &ImportState) -> Vec<ImportedModule> {
    let in_map = |n| s.module_name_map().get(n).cloned();
    s.module_names().iter().filter_map(in_map).collect()
}

/// The parts of these modules of an import ([`ImportParts`]); an error for one without its data file.
fn import_parts(modules: Vec<ImportedModule>, load_ir_sig: bool) -> Result<ImportParts, IoError> {
    use lean_types::lean::environment::{EffectiveImportApi, ImportedModuleApi};
    let missing = |what: &str, m: &ImportedModule| {
        let name = m.to_effective_import().to_import().module().clone();
        user_error(&format!("missing {what} for module {name}"))
    };
    let main = |m| main_module(m).ok_or_else(|| missing("data file", m));
    let module_data = modules.iter().map(main).collect::<Result<_, _>>()?;
    let ir = |m| {
        let its = ir_data_q(m, load_ir_sig);
        let its = its.get().cloned();
        its.ok_or_else(|| missing("IR data file", m))
    };
    let ir_data = modules.iter().map(ir).collect::<Result<_, _>>()?;
    Ok(ImportParts {
        modules,
        module_data,
        ir_data,
    })
}

/// A module's prefix tree over its constants or its extra constants (`data.constTrie?.get!`,
/// `data.extraConstTrie?.get!`): every part `saveModuleDataParts` or `writeModule` saved has its
/// tries; for one without, `get!`'s panic and `ConstTrie`'s default, `.inner .anonymous #[]`.
fn module_trie(t: Option<Obj>) -> Obj {
    t.unwrap_or_else(|| {
        crate::compiler_ir::panic_at(
            Obj::new_ctor(1, [Obj::boxed(0), LArray::<Obj>::new().into_obj()], 0).finish(),
            "Option.get!",
            "Init.Data.Option.BasicAux",
            22,
            14,
            "value is none",
        )
    })
}

/// The `(modIdx, constTrie?.get!)` pairs of the modules' data.
fn const_trees(data: &[ModuleData]) -> Vec<Obj> {
    data.iter()
        .enumerate()
        .map(|(i, d)| {
            let t = d.const_trie_q().get().map(|t| t.clone().into_obj());
            pair(Nat::small(i).into_obj(), module_trie(t))
        })
        .collect()
}

/// `finalizeImport` asks for the modules' trees once more than it needs, and says of each module without one that it has none, each time.
fn const_trees_are_asked_again(data: &[ModuleData]) {
    let lack = data.iter().filter(|d| d.const_trie_q().get().is_none());
    lack.for_each(|_| drop(module_trie(None)));
}

/// The constants of an import (`finalizeImport`'s, Lean v4.37): `checkImportConflicts`
/// ([`check_import_conflicts`]), then the modules' private trees merged lazily, a name several modules declare resolved by
/// `resolveImportedEntry`; the IR's extra constants merged (the first module's entry); when the
/// importer is a `module`, the exported modules' public trees merged as the private ones. Each has
/// a lookup cache of its own, freed with it, unless the environment is leaked (`withCache`).
///
/// `by_name`: where each module is whose file can be asked for names, if this is an import that slean's own walk has read. Lookups go by these files then, where all modules are in one ([`maps_by_name`]).
fn import_const_maps(
    s: &ImportState,
    imports: &LArray<Import>,
    parts: &ImportParts,
    by_name: &[Option<crate::env::pack_read::by_name::Module>],
    is_module: bool,
    leak_env: bool,
) -> Result<ConstMaps, IoError> {
    use crate::env::const_trie as ct;
    if let Some(maps) = maps_by_name(parts, by_name, is_module, leak_env)? {
        return Ok(maps);
    }
    let trees = const_trees(&parts.module_data);
    let open = check_import_conflicts(s, imports, parts, &trees)?;
    // (`checkImportConflicts` has asked for them, once by its compiled code, and `privTrees` are others)
    const_trees_are_asked_again(&parts.module_data);
    let with_cache = |t: Obj| if leak_env { t } else { ct::with_cache(&t) };
    let private = ImportedConsts::from_obj(with_cache(merge_resolved(&trees)));
    if let Some(clash) = open.iter().find(|c| !c.is_of_one_proposition(&private)) {
        clash.throw(s)?;
    }
    let extra_trees: Vec<Obj> = parts
        .ir_data
        .iter()
        .enumerate()
        .map(|(i, d)| {
            let t = d.extra_const_trie_q().get().map(|t| t.clone().into_obj());
            pair(Nat::small(i).into_obj(), module_trie(t))
        })
        .collect();
    let extra = with_cache(ct::merge_module_trees_lazy(
        &extra_trees,
        &ct::first_entry(),
    ));
    let taken = ct::taken_names(&trees, &extra_trees);
    note_taken(extra.addr(), taken);
    let public = public_data(parts, is_module);
    let public_trees: Vec<Obj> = public
        .into_iter()
        .map(|(i, d)| {
            let t = d.const_trie_q().get().map(|t| t.clone().into_obj());
            pair(Nat::small(i).into_obj(), module_trie(t))
        })
        .collect();
    let public = with_cache(merge_resolved(&public_trees));
    Ok((
        private,
        ImportedConsts::from_obj(public),
        ImportedConsts::from_obj(extra),
    ))
}

/// What an importing `module` shows of the modules that it imports, each with its number.
fn public_data(parts: &ImportParts, is_module: bool) -> Vec<(usize, ModuleData)> {
    let modules = parts.modules.iter().enumerate().filter(|_| is_module);
    let shown = modules.filter(|(_, m)| m.to_effective_import().to_import().is_exported());
    shown
        .filter_map(|(i, m)| Some((i, public_module(m)?)))
        .collect()
}

/// The constants of an import whose modules' files say what each name is (spec 012 FR45): its trees are merged once somebody goes through one. `None` where Lean's own way has to be gone: a module is in no file
/// that can be asked, or two of them define a constant differently, which that way finds as well, and says; and where there's a module alone, whose tree is the import's.
fn maps_by_name(
    parts: &ImportParts,
    modules: &[Option<crate::env::pack_read::by_name::Module>],
    is_module: bool,
    leak_env: bool,
) -> Result<Option<ConstMaps>, IoError> {
    use crate::env::pack_read::by_name::{ByName, Not, Tree, Which};
    use slean_pack::together::Scope;
    use slean_rt::containers::const_trie::in_files;
    if modules.len() < 2 {
        return Ok(None);
    }
    let (its, taken) = match ByName::of(modules) {
        Ok(its) => its,
        Err(Not::Read(path, e)) => return Err(crate::env::pack_read::fail(&path, &e)),
        Err(why @ (Not::There | Not::Alike)) => {
            slean_base::logln!("env-loader", "constants not by their names: {why:?}");
            return Ok(None);
        }
    };
    let of = Arc::new(its);
    let map = |which, data: Vec<(usize, ModuleData)>| {
        let files = Tree {
            of: of.clone(),
            which,
        };
        in_files(merged_later(which, &data), Box::new(files), leak_env)
    };
    let all = |data: &[ModuleData]| data.iter().cloned().enumerate().collect();
    let private = map(Which::Constants(Scope::Private), all(&parts.module_data));
    let extra = map(Which::Functions, all(&parts.ir_data));
    let shown = public_data(parts, is_module);
    let public = map(Which::Constants(Scope::Public), shown);
    note_taken(extra.addr(), taken);
    Ok(Some((
        ImportedConsts::from_obj(private),
        ImportedConsts::from_obj(public),
        ImportedConsts::from_obj(extra),
    )))
}

/// The tree `which` of an import, merged of what its modules have, which are `data`, each with its number: `ImportedTree.lazy .anonymous none children`, where that is `mergeModuleTreesLazy`'s, whose children
/// are made of these once somebody reads them. (Of one module the tree is that one's.)
fn merged_later(which: crate::env::pack_read::by_name::Which, data: &[(usize, ModuleData)]) -> Obj {
    use crate::env::pack_read::by_name::Which;
    let of_code = which == Which::Functions;
    let of = |(i, d): &(usize, ModuleData)| pair(Nat::small(*i).into_obj(), d.as_obj().clone());
    let data = LArray::from_vec(data.iter().map(of).collect());
    if data.len() == 1 {
        return merged(&data, of_code);
    }
    let children = Closure::from_fn_with(
        [data.into_obj(), Obj::boxed(of_code.into())],
        1,
        |caps, _| {
            // (what an import does before anybody asks counts as nobody's heartbeats)
            let heartbeats = slean_rt::alloc::get_num_heartbeats();
            let tree = merged(LArray::cast_ref(&caps[0]), caps[1].unbox() == Some(1));
            slean_rt::alloc::set_heartbeats(heartbeats);
            let children = tree.ctor().expect("an ImportedTree.lazy").field(2);
            lean_obj::LThunk::<LArray<Obj>>::cast_ref(children)
                .get()
                .clone()
                .into_obj()
        },
    );
    crate::env::const_trie::lazy_root(children.into_obj())
}

/// The tree that `mergeModuleTreesLazy` makes of what these modules have, each with its number: of their constants, or `of_code` of the names that their code has besides.
fn merged(data: &LArray<Obj>, of_code: bool) -> Obj {
    use crate::env::const_trie as ct;
    let tree = |its: &Obj| {
        let its = its.ctor().expect("a pair");
        let d = ModuleData::cast_ref(its.field(1));
        let tree = match of_code {
            true => d.extra_const_trie_q().get().map(|t| t.as_obj().clone()),
            false => d.const_trie_q().get().map(|t| t.as_obj().clone()),
        };
        pair(its.field(0).clone(), module_trie(tree))
    };
    let trees: Vec<Obj> = data.iter().map(tree).collect();
    let its = match of_code {
        true => ct::merge_module_trees_lazy(&trees, &ct::first_entry()),
        false => merge_resolved(&trees),
    };
    its.ctor().expect("an ImportedConsts").field(1).clone()
}

/// The constants `imported`, and none of a file's own.
fn imported_only(imported: ImportedConsts<ConstantInfo>) -> lean_types::lean::const_map::ConstMap {
    use lean_types::lean::{
        const_map::ConstMapApi as _, data::persistent_hash_map::PersistentHashMap,
    };
    use slean_rt::containers::PersistentHashMapExt as _;
    let own = PersistentHashMap::<Name, ConstantInfo>::empty();
    lean_types::lean::const_map::ConstMap::mk(imported, own.into_obj())
}

/// The names taken in the constants an import made ([`crate::env::const_trie::Taken`]), by the
/// address of its `importedExtraConsts`: what the last import whose object is there has, none when
/// it has none. (An address is another one's once the first is freed, and every import is noted.)
fn taken_in_imports() -> &'static RwLock<FxHashMap<usize, Arc<[Taken]>>> {
    static T: OnceLock<RwLock<FxHashMap<usize, Arc<[Taken]>>>> = OnceLock::new();
    T.get_or_init(Default::default)
}

/// Notes the names `taken` in the import whose `importedExtraConsts` is at `extra`
/// ([`names_taken_in`]).
pub(super) fn note_taken(extra: usize, taken: Vec<Taken>) {
    let noted = taken_in_imports();
    if taken.is_empty() {
        let stale = noted.read().unwrap().contains_key(&extra);
        if stale {
            noted.write().unwrap().remove(&extra);
        }
        return;
    }
    slean_base::logln!("env-loader", "{} names are another module's", taken.len());
    noted.write().unwrap().insert(extra, taken.into());
}

/// spec 015 FR73: the names other modules took in the environment whose `importedExtraConsts` is at
/// `extra`, in the order of the modules that have them. (A snapshot has its environment's with it, and notes them as
/// it's read: spec 043 FR25.)
pub(crate) fn names_taken_in(extra: usize) -> Option<Arc<[Taken]>> {
    taken_in_imports().read().unwrap().get(&extra).cloned()
}

/// `mergeModuleTreesLazy trees (resolveImportedEntry find?)`, where `find?` finds the first
/// declaration of each name in module order (`(mergeModuleTreesLazy trees).find?`).
fn merge_resolved(trees: &[Obj]) -> Obj {
    use crate::env::const_trie as ct;
    let first = ct::merge_module_trees_lazy(trees, &ct::first_entry());
    let resolve = Closure::from_fn_with([first], 1, |caps, args| {
        resolve_imported_entry(&caps[0], LArray::<Obj>::cast_ref(&args[0]).as_slice())
    });
    ct::merge_module_trees_lazy(trees, resolve.as_obj())
}

/// `resolveImportedEntry find? entries` (Lean v4.37): of a name several modules declare
/// (`entries`, its `(declaration, modIdx)` in module order), the first declaration, replaced by a
/// later one that subsumes it, with the first module's index; `first` is the merge whose `find?`
/// gives each name's first declaration (`checkImportConflicts` ruled out conflicts before).
fn resolve_imported_entry(first: &Obj, entries: &[Obj]) -> Obj {
    let Some(e0) = entries.first() else {
        return Obj::boxed(0);
    };
    let c = e0.ctor().expect("a pair");
    let (mut winner, i0) = (c.field(0).clone(), c.field(1).clone());
    let find = |n: &Name| {
        slean_rt::containers::const_trie::find_val(first, n)
            .map(|c| ConstantInfo::cast_ref(c).clone())
    };
    for e in &entries[1..] {
        let c = e.ctor().expect("a pair").field(0);
        if subsumes_info(
            &find,
            ConstantInfo::cast_ref(c),
            ConstantInfo::cast_ref(&winner),
        ) {
            winner = c.clone();
        }
    }
    Obj::new_ctor(1, [pair(winner, i0)], 0).finish()
}

/// A name that two of an import's modules declare in ways neither of which subsumes the other (`subsumesInfo`).
struct Clash {
    name: Name,
    /// The first module that declares it, and the one that declares it otherwise, by their indices.
    first: Nat,
    second: Nat,
    /// The type of both, where each is a theorem or an axiom, as a theorem is one to whom its module doesn't show the proof:
    /// they clash unless it's a proposition.
    ty: Option<Expr>,
}

impl Clash {
    fn throw(&self, s: &ImportState) -> Result<(), IoError> {
        throw_already_imported(s, &self.first, &self.second, self.name.clone()).map(|_| ())
    }

    /// Whether both say that one proposition holds, by the kernel's word on their type. `constants` are the import's.
    fn is_of_one_proposition(&self, constants: &ImportedConsts<ConstantInfo>) -> bool {
        use crate::env::environment as env;
        use lean_types::init::prelude::ExceptView;
        use lean_types::lean::expr::BinderInfo;
        use lean_types::lean::level::Level;
        let Some(ty) = &self.ty else {
            return false;
        };
        let constants = imported_only(constants.clone());
        let env = env::of_kernel_env(env::kernel_env_of(constants, true, LArray::new(), 0));
        // (what takes a proposition takes it)
        let (prop, zeroth) = (Expr::sort(Level::zero()), Expr::bvar(Nat::small(0)));
        let id = Expr::lam(Name::anonymous(), prop, zeroth, BinderInfo::Default);
        let locals = crate::lean_globals::lean::local_context::EMPTY.get();
        let e = Expr::app(id, ty.clone());
        let said = lean_types::externs::lean::environment::check(env, locals.clone(), e);
        matches!(said.view(), ExceptView::Ok { .. })
    }
}

/// Whether `c` is a theorem, or an axiom that can be one.
fn says_it_holds(c: &ConstantInfo) -> bool {
    match c.view() {
        ConstantInfoView::ThmInfo { .. } => true,
        ConstantInfoView::AxiomInfo { val } => !val.is_unsafe(),
        _ => false,
    }
}

/// The names of `dups` (`ImportedConsts.collectDuplicates`' of the modules' trees `trees`) whose declarations clash, as
/// `checkImportConflicts` compares them: a later one that subsumes the first takes its place.
fn clashes(trees: &[Obj], dups: &[Obj]) -> Vec<Clash> {
    use crate::env::const_trie as ct;
    let mut clashes = Vec::new();
    if dups.is_empty() {
        return clashes;
    }
    let first = ct::merge_module_trees_lazy(trees, &ct::first_entry());
    let find = |n: &Name| {
        slean_rt::containers::const_trie::find_val(&first, n)
            .map(|c| ConstantInfo::cast_ref(c).clone())
    };
    for dup in dups {
        let d = dup.ctor().expect("a Duplicate");
        let (name, entries) = (d.field(0), LArray::<Obj>::cast_ref(d.field(1)));
        let mut entries = entries.iter().map(|e| {
            let e = e.ctor().expect("a pair");
            let (c, i) = (e.field(0).clone(), e.field(1).clone());
            (ConstantInfo::from_obj(c), Nat::from_obj(i))
        });
        let Some((mut winner, i0)) = entries.next() else {
            continue;
        };
        for (c, i) in entries {
            if subsumes_info(&find, &c, &winner) {
                winner = c;
            } else if !subsumes_info(&find, &winner, &c) {
                let same = says_it_holds(&winner) && says_it_holds(&c) && alike(&winner, &c);
                clashes.push(Clash {
                    name: Name::cast_ref(name).clone(),
                    first: i0.clone(),
                    second: i,
                    ty: same.then(|| to_constant_val(&c).r#type().clone()),
                });
            }
        }
    }
    clashes
}

/// `checkImportConflicts s imports modules moduleData` (Lean v4.37): an error for a name that two of an import's modules
/// declare in ways neither of which subsumes the other (`throwAlreadyImported`). `trees` are the modules' constants.
///
/// spec 017 FR20: Lean takes two modules as compared that one of the import's direct imports had both of
/// ([`compared_by_direct_imports`]). slean compares them again: that one compared the files that were there when it was
/// compiled. What only slean compares is an error too, but where both say that one proposition holds. `subsumesInfo` goes
/// by the look of the type there, and the kernel has to say it, which needs the import's constants: those clashes are
/// returned.
fn check_import_conflicts(
    s: &ImportState,
    imports: &LArray<Import>,
    parts: &ImportParts,
    trees: &[Obj],
) -> Result<Vec<Clash>, IoError> {
    use crate::env::const_trie as ct;
    let all = clashes(trees, &ct::collect_duplicates(trees, &[]));
    if all.is_empty() {
        return Ok(all);
    }
    // (Lean's error is the first of those that it compares)
    let compared = compared_by_direct_imports(imports, parts);
    let of_lean = clashes(trees, &ct::collect_duplicates(trees, &compared));
    let wrong = all.iter().find(|c| c.ty.is_none());
    if let Some(clash) = of_lean.first().or(wrong) {
        clash.throw(s)?;
    }
    Ok(all)
}

/// For each module of an import, a bit for each of the import's (first 64) direct imports whose own import had it, at least
/// at this import's levels: two modules with a bit in common are those that `checkImportConflicts` leaves out. Each direct
/// import's propagation of `importModulesFrom.go`'s levels is replayed bit-parallel over one reverse pass of the
/// topologically sorted modules: whether it loaded each module's data (`needsData`) and at the `importAll` level (`allOf`).
fn compared_by_direct_imports(imports: &LArray<Import>, parts: &ImportParts) -> Vec<u64> {
    use slean_rt::containers::key::Key as _;
    let (modules, module_data) = (&parts.modules, &parts.module_data);
    let n = module_data.len();
    // `idxOf`: each module's index by name (the last of equal names, as `HashMap.insert`).
    let mut by_name: std::collections::HashMap<u64, Vec<usize>> = Default::default();
    for (i, m) in modules.iter().enumerate() {
        let name = m.to_effective_import().to_import().module().clone();
        by_name
            .entry(slean_rt::containers::name::hash_of(name.obj()))
            .or_default()
            .push(i);
    }
    let idx_of = |name: &Name| -> Option<usize> {
        by_name
            .get(&slean_rt::containers::name::hash_of(name.obj()))
            .and_then(|is| {
                is.iter().rev().copied().find(|&i| {
                    modules[i]
                        .to_effective_import()
                        .to_import()
                        .module()
                        .key_eq(name)
                })
            })
    };
    let mut needs_data = vec![0u64; n];
    let mut all_of = vec![0u64; n];
    // The direct imports compiled without the module system: they imported everything at `all`.
    let mut priv_global = 0u64;
    for (k, imp) in imports.iter().enumerate().take(64) {
        if let Some(i) = idx_of(imp.module()) {
            let bit = 1u64 << k;
            needs_data[i] |= bit;
            all_of[i] |= bit;
            if !module_data[i].is_module() {
                priv_global |= bit;
            }
        }
    }
    for x in (0..n).rev() {
        let nd = needs_data[x];
        if nd == 0 {
            continue;
        }
        let ao = all_of[x];
        for i in module_data[x].imports().iter() {
            if let Some(d) = idx_of(i.module()) {
                // `needsData_B = needsData_A && (i.isExported || importAll_A)`
                let contrib = nd & if i.is_exported() { u64::MAX } else { ao };
                if contrib != 0 {
                    needs_data[d] |= contrib;
                }
                // `importAll_B = globalLevel == .private || importAll_A && i.importAll`
                let ao_contrib = (contrib & priv_global) | if i.import_all() { ao } else { 0 };
                if ao_contrib != 0 {
                    all_of[d] |= ao_contrib;
                }
            }
        }
    }
    // A certificate covers a module if it loaded its data, at the `importAll` level if this
    // import does.
    (0..n)
        .map(|x| {
            let import_all = modules
                .get(x)
                .is_some_and(|m| m.to_effective_import().to_import().import_all());
            if import_all {
                needs_data[x] & all_of[x]
            } else {
                needs_data[x]
            }
        })
        .collect()
}

/// spec 011 FR31: whether `base` extends to the import of `parts` ([`plan_extend`]): its modules
/// are the import's first ones, each imported as the import imports it, from a `module` or not as
/// the import is, and it holds no local constants. The import's constants are merged as a cold
/// import's ([`import_const_maps`]: the modules' trees merge lazily, at no cost to redo).
fn extendable(base: &LeanEnvironment, parts: &ImportParts, is_module: bool) -> Option<()> {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::environment::{
        EffectiveImportApi as _, EnvironmentHeaderApi as _, ImportedModuleApi as _,
        KernelEnvironmentApi as _, LeanEnvironmentApi as _, VisibilityMapApi as _,
    };
    use lean_types::lean::setup::ImportApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    let header = crate::env::environment::header(base);
    let base_modules = header.modules();
    let nb = base_modules.len();
    // The base's modules are the import's first modules, each imported as the import imports it:
    // the same flags (`import all`, `public`, `meta`, its data and IR phases), from a `module` or
    // not as the import is. Its extension states hold what those flags make visible: a base
    // another import saved with the same modules but other flags (`import Lean` for a `public
    // import` of one of its modules, or an `import all` of one) is not this import's.
    let same = |b: &lean_types::lean::environment::EffectiveImport, m: &ImportedModule| {
        let e = m.to_effective_import();
        let (bi, ei) = (b.to_import(), e.to_import());
        bi.module() == ei.module()
            && bi.import_all() == ei.import_all()
            && bi.is_exported() == ei.is_exported()
            && bi.is_meta() == ei.is_meta()
            && b.has_data() == e.has_data()
            && b.ir_phases() as u8 == e.ir_phases() as u8
    };
    if nb > parts.modules.len() {
        return declined(format_args!(
            "{nb} base modules for {}",
            parts.modules.len()
        ));
    }
    if header.is_module() != is_module {
        return declined(format_args!("isModule {}", header.is_module()));
    }
    if let Some((b, m)) = base_modules
        .iter()
        .zip(&parts.modules)
        .find(|(b, m)| !same(b, m))
    {
        let walk = m.to_effective_import().to_import().module().clone();
        return if b.to_import().module() == &walk {
            declined(format_args!("flags of {}", walk))
        } else {
            declined(format_args!(
                "{} where the import has {}",
                b.to_import().module(),
                walk
            ))
        };
    }
    let (private, public) = (base.base().private(), base.base().public());
    let local = |k: &lean_types::lean::environment::KernelEnvironment| {
        !PersistentHashMap::<Name, ConstantInfo>::cast_ref(k.constants_unrecorded().map2())
            .is_empty()
    };
    if local(private) || local(public) {
        return declined(format_args!("local constants"));
    }
    Some(())
}

/// The rest of `finalizeImport`, from the import's parts and constant maps: the extensions' initial
/// states and imported entries, the environment, the extensions' finalization, the realization
/// context. `notes` as in [`finalize_loop`].
#[allow(clippy::too_many_arguments)]
fn assemble_import(
    parts: &ImportParts,
    maps: ConstMaps,
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    leak_env: bool,
    load_exts: bool,
    level: OLeanLevel,
    is_module: bool,
    from: Option<&ExtendBase>,
    by_kernel: Option<&Arc<ImportRead>>,
    notes: &mut Notes,
) -> Result<LeanEnvironment, IoError> {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::environment::{
        Diagnostics, DiagnosticsApi, EffectiveImport, EffectiveImportApi, ImportedModuleApi,
        LeanEnvironmentApi, VisibilityMap, VisibilityMapApi,
    };
    use slean_rt::containers::PersistentHashMapExt;
    let ImportParts {
        modules,
        module_data,
        ir_data,
        ..
    } = parts;
    let (modules, module_data, ir_data) = (modules.clone(), module_data.clone(), ir_data.clone());
    let (private_imported, public_imported, extra_consts) = maps;
    let md_arr = LArray::from_vec(module_data.clone());
    crate::compiler_ir::compiler::init_attr::note_libraries(md_arr.as_obj());
    // its phases' times (`SLEAN_LOG=env-loader`)
    let t0 = std::time::Instant::now();
    let exts = crate::env::environment::env_ext_mk_initial_ext_states()?;
    let t_initial = t0.elapsed();
    let effective: Vec<EffectiveImport> = modules
        .iter()
        .map(|m| m.to_effective_import().clone())
        .collect();
    let module_names: Vec<Name> = effective
        .iter()
        .map(|e| e.to_import().module().clone())
        .collect();
    let mut name2idx = HashMap::<Name, Nat>::empty();
    for (i, n) in module_names.iter().enumerate() {
        name2idx = name2idx.insert(n.clone(), Nat::small(i as _));
    }
    let import_all: Vec<EffectiveImport> = effective
        .iter()
        .filter(|e| e.to_import().import_all())
        .cloned()
        .collect();
    let regions = regions_of(&modules).cloned().collect();
    let effective = LArray::from_vec(effective);
    // spec 011 FR30: the extensions of another import's modules
    let outside = crate::env::environment::defined_outside(&effective);
    let header = |regions: LArray<CompactedRegion>| {
        lean_types::compat::env_header_mk(
            trust_level,
            Name::anonymous(),
            is_module,
            imports.clone(),
            regions,
            effective.clone(),
            LArray::from_vec(module_names.clone()),
            name2idx.clone(),
            LArray::from_vec(import_all.clone()),
            md_arr.clone(),
        )
    };
    let ext_gens = crate::env::environment::ensure_gens_array_size_port(LArray::new());
    let base = |constants, exts: LArray<Obj>, ir_exts: LArray<Obj>, regions| {
        lean_types::lean::environment::KernelEnvironment::mk(
            constants,
            !imports.is_empty(),
            Diagnostics::mk(PersistentHashMap::<Name, Nat>::empty().into_obj(), false),
            extra_consts.clone(),
            exts,
            ir_exts,
            ext_gens.clone(),
            Nat::small(0),
            header(regions),
        )
    };
    let public_base = base(
        imported_only(public_imported),
        exts.clone(),
        exts.clone(),
        LArray::new(),
    );
    // The entries this pass cannot place, kept for the loop's later passes (see `unplaced`).
    let _unplaced = unplaced::record(&md_arr);
    let t_entries0 = t0.elapsed();
    let extensions = set_imported_entries_in(exts.clone(), &md_arr, 0, from, &outside, notes)?;
    let t_entries = t0.elapsed();
    let server_is_main = level != OLeanLevel::Server;
    let ir_base_exts =
        set_imported_ir_entries_in(exts.clone(), &LArray::from_vec(ir_data), &outside)?;
    let t_ir = t0.elapsed();
    let server_base_exts = if server_is_main {
        extensions.clone()
    } else {
        let server_data: Vec<ModuleData> = modules
            .iter()
            .enumerate()
            .map(|(i, m)| match server_data_q(m, level).get() {
                Some(d) => d.clone(),
                None => module_data[i].clone(),
            })
            .collect();
        set_imported_entries_in(
            exts.clone(),
            &LArray::from_vec(server_data),
            0,
            None,
            &outside,
            // (the same extensions, by the same names)
            notes,
        )?
    };
    let private_base = base(
        imported_only(private_imported),
        extensions,
        ir_base_exts,
        LArray::from_vec(regions),
    );
    // `{ base.private, base.public, importRealizationCtx? := none, serverBaseExts }`
    let mut env = crate::env::environment::of_kernel_env(private_base.clone())
        .with_base(VisibilityMap::mk(private_base, public_base))
        .with_server_base_exts(server_base_exts);
    if leak_env {
        // Safety (the original's): nothing else holds `env` yet.
        env = lean_types::externs::init::system::io::mark_persistent(env);
    }
    // (before any code of these modules runs, which can ask the kernel something of them)
    if let Some(read) = by_kernel {
        note_import(&env, read);
    }
    let t_server = t0.elapsed();
    if load_exts {
        env = finalize_loop(md_arr, opts.clone(), 0, env, leak_env, from, notes)?;
    }
    let ms = |d: std::time::Duration| d.as_secs_f64() * 1000.0;
    slean_base::logln!(
        "env-loader",
        "assemble{}: initial states {:.0} ms, setup {:.0}, entries {:.0}, IR {:.0}, server and maps {:.0}, finalization {:.0}",
        if from.is_some() { " (extended)" } else { "" },
        ms(t_initial),
        ms(t_entries0 - t_initial),
        ms(t_entries - t_entries0),
        ms(t_ir - t_entries),
        ms(t_server - t_ir),
        ms(t0.elapsed() - t_server)
    );
    crate::env::import_census::report(&env);
    Ok(with_realizations(env, opts))
}

// ----- `importModules` (Lean source: src/Lean/Environment.lean) -----

/// `importModules imports opts trustLevel plugins leakEnv loadExts level arts`: under
/// `profileitIO "import"`, the import closure (`importModulesCore`) under `withImporting`, after
/// loading the plugins, then `finalizeImport`. Who calls it in Rust says whose import it is: slean's own code
/// imports what a configuration does, say, the toolchain's modules.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.importModules", io, boxed, repr(x6 = u8), given(whose = slean_lean::env::fs_view::Whose::Programs))]
pub fn import_modules(
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    plugins: LArray<lean_types::lean::setup::Plugin>,
    leak_env: bool,
    load_exts: bool,
    level: OLeanLevel,
    arts: Obj,
    whose: Whose,
) -> Result<LeanEnvironment, IoError> {
    // spec 044 FR22: what earlier imports saw of the files is checked again
    let begun = crate::env::fs_view::begin_import(whose);
    // spec 011 FR32: one environment loader. A persistent import (`leakEnv`, its extensions
    // loaded, initializers on) goes through it: the process's kept imports and the extension of a
    // kept base, each giving the environment this import makes.
    if leak_env
        && load_exts
        && crate::data::util::importing_flag::is_initializer_execution_enabled()
    {
        return crate::elab::import::import_modules_kept(
            imports,
            opts,
            trust_level,
            plugins,
            leak_env,
            level as u8,
            arts,
            whose,
        );
    }
    if !crate::data::util::profile::is_on(&opts) {
        return import_modules_body(
            imports,
            opts,
            trust_level,
            plugins,
            leak_env,
            load_exts,
            level,
            arts,
            begun,
        );
    }
    // `profileitIO "import" opts`: the import as an `IO` action, run (and timed) at once
    let act = Closure::from_fn_with(
        vec![
            imports.into_obj(),
            opts.clone().into_obj(),
            plugins.into_obj(),
            arts,
            Obj::boxed(trust_level as usize),
            Obj::boxed(leak_env as usize),
            Obj::boxed(load_exts as usize),
            Obj::boxed(level as usize),
        ],
        1,
        move |caps, _| {
            let level = match caps[7].unbox() {
                Some(0) => OLeanLevel::Exported,
                Some(1) => OLeanLevel::Server,
                _ => OLeanLevel::Private,
            };
            let r = import_modules_body(
                LArray::cast_ref(&caps[0]).clone(),
                lean_types::lean::data::options::Options::cast_ref(&caps[1]).clone(),
                caps[4].unbox().unwrap_or(0) as u32,
                LArray::cast_ref(&caps[2]).clone(),
                caps[5].unbox() == Some(1),
                caps[6].unbox() == Some(1),
                level,
                caps[3].take(),
                begun,
            );
            lean_obj::closure::est_out(r.map(Value::into_obj).map_err(Value::into_obj))
        },
    );
    ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
        &lean_obj::LString::new("import"),
        &opts,
        act.into_obj(),
        Name::anonymous(),
    ))
}

#[allow(clippy::too_many_arguments)]
fn import_modules_body(
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    plugins: LArray<lean_types::lean::setup::Plugin>,
    leak_env: bool,
    load_exts: bool,
    level: OLeanLevel,
    arts: Obj,
    begun: Begun,
) -> Result<LeanEnvironment, IoError> {
    for imp in imports.iter() {
        if matches!(
            imp.module().view(),
            lean_types::init::prelude::NameView::Anonymous
        ) {
            return Err(user_error(
                "import failed, trying to import module with anonymous name",
            ));
        }
    }
    // `withImporting x`: `try importingRef.set true; x finally importingRef.set false;
    // runInitializersRef.set false`
    let importing = LeanRef::<Obj>::new(
        crate::lean_globals::lean::importing_flag::IMPORTING_REF
            .get()
            .clone(),
    )
    .expect("importingRef: an IO.Ref");
    let run_init = LeanRef::<Obj>::new(
        crate::lean_globals::lean::importing_flag::RUN_INITIALIZERS_REF
            .get()
            .clone(),
    )
    .expect("runInitializersRef: an IO.Ref");
    importing.set(Obj::boxed(1));
    let r = (|| {
        // `plugins.forM fun {path, initFn?} => Lean.loadPlugin path initFn?`
        crate::compiler_ir::compiler::init_attr::load_plugins(&plugins)?;
        let walked = walk_imports(&imports, level, &arts, begun)?;
        // spec 017 FR54: every part is read: the packs opened for it are let go of (their memos
        // and mappings), the parts built from them kept for later imports of the process.
        crate::env::pack_read::release_open();
        let notes = &mut Notes::default();
        walked.finalize(opts, trust_level, leak_env, load_exts, notes)
    })();
    importing.set(Obj::boxed(0));
    run_init.set(Obj::boxed(0));
    r
}

/// `withImportModules imports opts act trustLevel` (unsafe): `act` on the imported environment
/// (no plugins, extensions not loaded, `private` level, no artifacts), its regions freed after,
/// whatever `act` did.
#[lean_obj::lean_export("Lean.withImportModules", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, void), red_arg_boxed)]
pub fn with_import_modules(
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    act: Obj,
    trust_level: u32,
) -> Result<Obj, IoError> {
    let env = import_modules(
        imports,
        opts,
        trust_level,
        LArray::new(),
        false,
        false,
        OLeanLevel::Private,
        // `{}`: an empty `NameMap`
        Obj::boxed(1),
        Whose::Programs,
    )?;
    let r = lean_obj::closure::decode_est_out(
        Closure::from_obj(act).into_apply2(env.clone().into_obj(), Obj::boxed(0)),
    );
    // `finally env.freeRegions`: its error wins
    crate::env::free_regions::free_regions(env)?;
    r.map_err(IoError::from_obj)
}

// ----- `finalizePersistentExtensions` (Lean source: src/Lean/Environment.lean) -----

use lean_types::lean::environment::{EnvExtension, PersistentEnvExtensionState};

/// `extDescr.toEnvExtension.getState (asyncMode := .sync) env`: a persistent extension's state.
fn fpe_get_state(e: &EnvExtension<Obj>, env: &LeanEnvironment) -> Obj {
    let sync = AsyncMode::sync();
    let anonymous = Name::anonymous();
    match crate::env::environment::get_state_port(e, env, &sync, &anonymous, false) {
        Some(s) => s,
        None => {
            // `Inhabited (PersistentEnvExtensionState EnvExtensionEntry EnvExtensionState)`
            let inst = lean_types::init::prelude::Inhabited::mk(
                PersistentEnvExtensionState::<Obj, Obj>::mk(
                    LArray::from_vec(Vec::new()),
                    crate::env::globals::inst_inhabited_env_extension_state(),
                )
                .into_obj(),
            );
            crate::env::environment::state_panic(&inst, e, env, false)
        }
    }
}

/// `finalizePersistentExtensions env mods opts`: `loop 0 env`.
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.finalizePersistentExtensions",
    io,
    boxed
)]
pub fn finalize_persistent_extensions(
    env: LeanEnvironment,
    mods: LArray<ModuleData>,
    opts: lean_types::lean::data::options::Options,
) -> Result<LeanEnvironment, IoError> {
    finalize_persistent_extensions_loop(mods, opts, lean_obj::Nat::small(0), env)
}

/// `finalizePersistentExtensions.loop i env`: from the `i`-th persistent extension on (the array
/// re-read each step: importing a user-defined extension grows it), the extension's imported
/// entries added to its state; `[init]` attributes run right after `regularInitAttr`'s state is
/// set; and when the step registered extensions or builtin attributes, their imported entries set
/// up and the environment's attributes updated.
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.finalizePersistentExtensions.loop",
    io,
    boxed
)]
pub fn finalize_persistent_extensions_loop(
    mods: LArray<ModuleData>,
    opts: lean_types::lean::data::options::Options,
    i: lean_obj::Nat,
    env: LeanEnvironment,
) -> Result<LeanEnvironment, IoError> {
    let i = i.to_u64().map_or(usize::MAX, |i| i as usize);
    finalize_loop(mods, opts, i, env, false, None, &mut Notes::default())
}

/// [`finalize_persistent_extensions_loop`]; where the import's first modules, or all of them, are the kept import's `from`, with what that hands on ([`ExtendBase`]). `notes` gets
/// what others need of this one. `for_good`: the environment is never freed, and marked so in the end.
fn finalize_loop(
    mods: LArray<ModuleData>,
    opts: lean_types::lean::data::options::Options,
    mut i: usize,
    mut env: LeanEnvironment,
    for_good: bool,
    from: Option<&ExtendBase>,
    notes: &mut Notes,
) -> Result<LeanEnvironment, IoError> {
    use lean_types::lean::environment::ContextApi;
    notes.has(&opts);
    // Parallel import (crate::env::parallel_import): the imported states that slean's own functions make,
    // handed in before the first of them, each taken at its extension's index below.
    let at_first = persistent_env_extensions();
    let mut prefetch = (i == 0).then(|| {
        let ctx = lean_types::lean::environment::Context::mk(env.clone(), opts.clone());
        let mut is_there = |d: &Ext| {
            let has = |f: &ExtendBase| f.has_state_of(d, mods.len(), notes).is_some();
            from.is_some_and(has)
        };
        let entries = |d: &Ext| entries_for(d, &env);
        let whole = from.is_none().then_some(&env);
        crate::env::parallel_import::start(
            &at_first,
            ctx.as_obj(),
            for_good,
            &mut is_there,
            entries,
            whole,
        )
    });
    // spec 011 FR30: the extensions another import closure's modules registered keep their initial
    // states here
    let outside =
        crate::env::environment::defined_outside(crate::env::environment::header(&env).modules());
    loop {
        let descrs = persistent_env_extensions();
        if i >= descrs.len() {
            crate::compiler_ir::compiler::init_attr::run_left_initializers(&env, &opts)?;
            if for_good {
                env = lean_types::externs::init::system::io::mark_persistent(env);
                (prefetch.iter().flat_map(|p| &p.cells)).for_each(|c| c.get().mark_persistent());
            }
            return Ok(env);
        }
        let descr = descrs.get(i).expect("checked in range").clone();
        if outside(&descr) {
            i += 1;
            continue;
        }
        let ext = descr.to_env_extension().clone();
        let e = EnvExtension::<Obj>::cast_ref(ext.as_obj());
        let s = fpe_get_state(e, &env);
        let s = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&s).clone();
        let prev_size = persistent_env_extensions().len();
        let prev_attr_size = crate::env::attributes::get_num_builtin_attributes_impl()?;
        let ctx = lean_types::lean::environment::Context::mk(env.clone(), opts.clone());
        let ext_idx = crate::env::environment::extension_index(&descr).unwrap_or(usize::MAX);
        let sequential = || {
            crate::env::session_base::acting(|| {
                let entries = s.imported_entries();
                let ctx = ctx.clone().into_obj();
                crate::env::env_extension::imported_state(&descr, entries, ctx)
            })
        };
        if crate::env::environment::is_a_program_s(&descr) {
            slean_rt::containers::asked::everything(
                "a table of Lean's, whose function is a program's",
            );
        }
        crate::env::environment::gets_every_entry(&descr);
        let entries = entries_for(&descr, &env);
        let kept = from.and_then(|f| handed_on(f, &descr, ext_idx, &entries, ctx.as_obj(), notes));
        let slot = match kept {
            Some((slot, made)) => {
                notes.is_made(ext_idx, Some(made));
                slot
            }
            None => {
                let before = slean_rt::alloc::get_num_heartbeats();
                let its = prefetch.as_mut();
                let its = its.and_then(|p| p.take(&descr, &entries, ctx.as_obj()));
                let ((r, acted), of) = match (its, crate::env::parallel_import::goes_by(&descr)) {
                    (None, Some(GoesBy::More(references, _))) => {
                        crate::env::made_of::making(&references, sequential)
                    }
                    (its, goes_by) => (
                        its.unwrap_or_else(sequential),
                        goes_by.map(|_| MadeOf::default()),
                    ),
                };
                let heartbeats = slean_rt::alloc::get_num_heartbeats().wrapping_sub(before);
                let summaries = entries.get(1).cloned();
                let summaries = summaries.map(|s| lean_obj::Shared::new(s.into_obj()));
                let made = of.filter(|_| !acted).map(|of| Made {
                    of,
                    summaries,
                    heartbeats,
                });
                notes.is_made(ext_idx, made.map(Arc::new));
                let new_state = r.map_err(IoError::from_obj)?;
                PersistentEnvExtensionState::<Obj, Obj>::mk(s.imported_entries().clone(), new_state)
                    .into_obj()
            }
        };
        // unlogged: nothing has been recorded against this environment yet
        env = crate::env::environment::env_ext_set_state(
            EnvExtension::from_obj(ext.into_obj()),
            env,
            slot,
            &AsyncMode::sync(),
            lean_types::compat::write_log_unlogged(),
        );
        if lean_types::names::is(descr.name(), name!("Lean.regularInitAttr")) {
            // `[init]` attributes run once `regularInitAttr`'s entries are set, before later
            // (user-defined) extensions use the declarations they initialize
            crate::compiler_ir::compiler::init_attr::run_init_attrs(env.clone(), opts.clone())?;
            crate::env::environment::refuse_names_used_twice(&env)?;
        }
        env = crate::env::environment::ensure_extensions_array_size(env)?;
        if persistent_env_extensions().len() > prev_size
            || crate::env::attributes::get_num_builtin_attributes_impl()? > prev_attr_size
        {
            // the step imported a user-defined extension (the `init` attribute's): its imported
            // entries, then the attributes' environment
            let kenv = env.base().private().clone();
            let states = kenv.extensions().clone();
            let exts = set_imported_entries_in(states, &mods, prev_size, from, &outside, notes)?;
            env = crate::env::environment::set_checked_sync(env, kenv.with_extensions(exts));
            env = crate::env::attributes::update_env_attributes_impl(env)?;
        }
        i += 1;
    }
}

lean_obj::import! {
    /// `a[i]!` out of range: the runtime's index panic, the default.
    fn array_get_panic(default: Obj) -> Obj = "lean_array_get_panic";
}

/// `throwAlreadyImported s const2ModIdx modIdx cname`: the import of the `modIdx`-th module fails,
/// the environment already holding `cname` from the module `const2ModIdx` maps it to.
#[lean_obj::lean_export("Lean.throwAlreadyImported", erased = [0], io, boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4, void), red_arg_boxed)]
pub fn throw_already_imported(
    s: &lean_types::lean::environment::ImportState,
    prev_mod_idx: &Nat,
    mod_idx: &Nat,
    cname: Name,
) -> Result<Obj, IoError> {
    use lean_types::lean::environment::ImportStateApi;
    // `s.moduleNames[i]!`
    let name_at = |i: &Nat| -> Name {
        match i.to_u64().and_then(|i| s.module_names().get(i as usize)) {
            Some(n) => n.clone(),
            None => Name::from_obj(array_get_panic(Name::anonymous().into_obj())),
        }
    };
    let mod_name = name_at(mod_idx);
    let const_mod_name = name_at(prev_mod_idx);
    let show =
        |n: Name| slean_init::core_data::init::data::to_string::name::name_to_string(n, true);
    Err(user_error(&format!(
        "import {} failed, environment already contains '{}' from {}",
        show(mod_name).as_str(),
        show(cname).as_str(),
        show(const_mod_name).as_str()
    )))
}

fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}
