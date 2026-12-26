//! Lean/Environment.lean: the `.olean` writer and reader: `computeExtEntries`, `mkModuleData`,
//! `mkIRData`, `writeModule`, `saveModuleData(Parts)`, `readModuleData(Parts)`,
//! `OLeanLevel.adjustFileName`. The `unsafe` blocks (`CompactedRegion.save`/`read`) stay the
//! compiled helpers Lean's compiler splits them into.

use crate::data::util::path::part_beside;
use crate::data::vocab::declaration::to_constant_val;
use crate::data::vocab::message_format::{kernel_says, kernel_words};
use crate::env::const_trie::Taken;
use crate::env::parallel_import::Tables;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::CompactedRegion;
use lean_types::lean::const_trie::ImportedConsts;
use lean_types::lean::declaration::{ConstantInfo, ConstantValApi};
use lean_types::lean::environment::{
    AsyncMode, AsyncModeView, EnvExtensionApi, EnvironmentHeaderApi, KernelEnvironment,
    KernelEnvironmentApi, LeanEnvironment, ModuleData, ModuleDataApi, OLeanEntries,
    OLeanEntriesApi, OLeanLevel, PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use slean_base::code_exts::CodeExt;
use slean_base::hash::table::FxHashMap;
use slean_base::part::Part;
use slean_base::sync::{Arc, OnceLock, RwLock};
use slean_kernel_lean::environment::{AxiomsSaid, TakenIn};
use slean_kernel_lean::headers::{ImportRead, Module};
use slean_kernel_lean::meaning::Loaded;
use slean_kernel_lean::open;
use slean_olean::equiv::EXPORTED_AXIOMS;
use slean_olean::image::Image;
use slean_olean_abi::reader::{Imported, WentBy};
use slean_pack::held::{Found, Held, SearchPath};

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

/// [`compute_ext_entries`], with `axioms` for the entries of `exportedAxiomsExt`, if somebody gives them, whatever function the list of
/// extensions has for them.
fn compute_ext_entries_with(
    env: LeanEnvironment,
    axioms: Option<&LArray<Obj>>,
) -> Result<OLeanEntries<Entries>, IoError> {
    let p_exts = persistent_env_extensions();
    code_exts_are_lean_s(&p_exts)?;
    let order = crate::env::environment::persistent_extensions_visible(&env, &p_exts)
        .unwrap_or_else(|| (0..p_exts.len()).collect());
    let mut all: Vec<(Name, OLeanEntries<Obj>)> = Vec::with_capacity(order.len());
    for p_ext in order.into_iter().filter_map(|i| p_exts.get(i)) {
        let e = p_ext.to_env_extension();
        if let Some(axioms) = axioms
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
        let state = crate::env::environment::persistent_state_ref(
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
        let oe = Closure::cast_ref(p_ext.export_entries_fn()).apply2(env.clone().into_obj(), state);
        all.push((p_ext.name().clone(), OLeanEntries::from_obj(oe)));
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
#[lean_obj::lean_export("Lean.writeModule", io, boxed, types(ret = "()"))]
pub fn write_module(env: LeanEnvironment, fname: FilePath, write_ir: bool) -> Result<Obj, IoError> {
    let read = import_of(&env)?;
    crate::elab::import::check_files(&env, &read, None)?;
    write_module_as(env, fname, write_ir, read)
}

/// What the import read that gave `env` its imported constants, by which whoever writes a module of `env`, or looks for its imports'
/// files, goes from then on (spec 014 FR99, FR105). An error unless its header says just that.
pub(crate) fn import_of(env: &LeanEnvironment) -> Result<Arc<ImportRead>, IoError> {
    let header = crate::env::environment::header_ref(env);
    let read = slean_kernel_lean::environment::import_of(env.checked().get(), header);
    read.map_err(|why| kernel_error(vec![why]))
}

/// [`write_module`], of an environment with the constants of the import that `read` this ([`import_of`]).
pub(crate) fn write_module_as(
    env: LeanEnvironment,
    fname: FilePath,
    write_ir: bool,
    read: Arc<ImportRead>,
) -> Result<Obj, IoError> {
    let path = fname.to_string().as_str().to_owned();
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
    // The path the parts would have as `.olean` files (their package and search-path entry come
    // from it).
    let olean = Part::Olean.beside(target).to_string_lossy().into_owned();
    let saved = Saved::of(
        env,
        FilePath::mk(lean_obj::LString::new(&olean)),
        write_ir,
        read,
    )?;
    let at = |e: &dyn std::fmt::Display| user_error(&format!("{}: {e}", target.display()));
    let (stem, _) = Part::split(&olean).ok_or_else(|| at(&"no module's file"))?;
    let bytes = pack_bytes(&main_name, stem, saved, &at)?;
    slean_base::replace::replace_file(target, &bytes).map_err(|e| at(&e))?;
    Ok(Obj::boxed(0))
}

/// spec 017 DEC-9: the parts as one module pack: slean-pack's stock adapter, the regions cached.
fn pack_bytes(
    main_name: &Name,
    stem: &str,
    saved: Saved,
    at: &dyn Fn(&dyn std::fmt::Display) -> IoError,
) -> Result<Vec<u8>, IoError> {
    let module = lean_types::names::kept(main_name);
    let of = |p| -> Option<(Part, &[u8])> {
        let p: &slean_olean::image::Part = p;
        Some((Part::split(p.path().to_str()?)?.1, p.bytes()))
    };
    let hashes: Vec<_> = saved.files().filter_map(of).collect();
    let hashes = slean_pack::records::part_hashes_record(&hashes);
    // spec 017 FR48 tier 2: the proof-term cache entries its elaboration stored.
    let proofs = crate::env::native_slean::take_proof_entries();
    // spec 017 FR50: Lake's hashes of its part files, which a build's checks of the modules
    // importing it read instead of making the files again from the pack to hash them.
    let mut extra = vec![slean_pack::adapter::part_hashes_section(hashes)];
    if !proofs.is_empty() {
        extra.push(slean_pack::adapter::proof_cache_section(
            slean_pack::records::proof_cache_record(proofs),
        ));
    }
    // spec 017 FR62, FR69: its `.ilean` and its C, last of them (just before the `LakeTraces`
    // slot).
    use crate::env::native_slean::{ModuleText, take_text};
    if let Some(json) = take_text(stem, ModuleText::Ilean) {
        extra.push(slean_pack::ilean::module_section(&module, &json));
    }
    if let Some(c) = take_text(stem, ModuleText::C) {
        extra.push(slean_pack::c_text::section(&c).map_err(|e| at(&e))?);
    }
    let (data, code) = (&saved.data, saved.code.as_ref());
    slean_pack::adapter::module_pack(&module, data, code, extra).map_err(|e| at(&e))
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
fn read_ir_files(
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

impl Saved {
    /// The files that `writeModule env fname writeIR` writes, each with its constants' prefix trees ([`setup_tries`]).
    ///
    /// An error unless they say what the kernel took in, and no more than that, over the import that `read` this, and what its
    /// constants rest on.
    fn of(
        env: LeanEnvironment,
        fname: FilePath,
        write_ir: bool,
        read: Arc<ImportRead>,
    ) -> Result<Saved, IoError> {
        let kenv = env.checked().get().clone();
        let taken = TakenIn::of_import(&kenv, &read);
        let header = crate::env::environment::header_ref(&env);
        let main = header.main_module().clone();
        let axioms = crate::env::collect_axioms::entries(&env);
        let rests_on = AxiomsSaid::of(&axioms);
        let entries_of = |env| -> Result<_, IoError> {
            let entries = compute_ext_entries_with(env, Some(&axioms))?;
            Ok(LOption::some(entries))
        };
        let mut code = None;
        let parts = if header.is_module() {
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
        // (All of it is saved before any of it is compared: saving runs the file's own code. What can't be saved at all, a string that
        // is no text, can be a change that the kernel has a name for.)
        let changed = |e| check_own(&taken, &kenv).err().unwrap_or(e);
        let data = files_of(&main, &parts).map_err(changed)?;
        let code = code.map(|parts| code_files(&main, &parts)).transpose()?;
        let wrong = |e: slean_olean::Error| user_error(&e.to_string());
        let data = Image::of_saved(data).map_err(wrong)?;
        taken
            .check_saved(&data, &read.itself, &rests_on)
            .map_err(kernel_error)?;
        check_open(&taken, open::asked_for())?;
        let code = code.map(code_image).transpose()?;
        Ok(Saved { data, code })
    }

    /// Its files, in the order that Lean writes them.
    fn files(&self) -> impl Iterator<Item = &slean_olean::image::Part> {
        let images = std::iter::once(&self.data).chain(&self.code);
        images.flat_map(|i| i.parts())
    }
}

/// `ModuleData.setupTries data`: `data` with its constants' prefix tree (`constTrie? := some
/// (.ofArrays constNames constants)`) and its extra constants' (`extraConstTrie? := some (.ofNames
/// extraConstNames)`), which the module writers add just before saving, and a module pack's
/// reader adds to the parts it builds (spec 017 FR54: the pack does not store them).
pub(crate) fn setup_tries(data: &ModuleData) -> ModuleData {
    use crate::env::const_trie as ct;
    use lean_types::lean::const_trie::ConstTrie;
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
    let saved = Saved::of(env, fname, write_ir, read)?;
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
    slean_rt::observe::outside();
    read_module_data_parts_own(fnames)
}

/// [`read_module_data_parts`], for slean's own code.
pub(crate) fn read_module_data_parts_own(
    fnames: &LArray<FilePath>,
) -> Result<LArray<Prod<ModuleData, CompactedRegion>>, IoError> {
    let mut dep_regions: LArray<CompactedRegion> = LArray::new();
    let mut result = LArray::new();
    for fname in fnames.iter() {
        let part = region::read(fname, &dep_regions)?;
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
    slean_rt::observe::outside();
    region::read(fname, &LArray::new())
}

/// What [`write_module`] wrote at `fname`, for slean's Lake, which keeps its configurations so (spec 017
/// FR76): the data of its `.olean` part, from that file or from a `.slean`. (An import's entries wait
/// in the latter: [`crate::env::pack_read::build`].)
pub fn read_written(fname: &FilePath) -> Result<ModuleData, IoError> {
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
    EffectiveImport, EffectiveImportApi, ImportState, ImportStateApi, ImportedModule,
    ImportedModuleApi,
};
use lean_types::lean::setup::{Import, ImportApi};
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
    set_imported_entries_in(states, &mods, start, &|_| false)
}

/// [`set_imported_entries`] of an import that has none of the extensions that are `outside` it (spec 011 FR30:
/// [`crate::env::environment::defined_outside`]): its modules' entries are never theirs, whatever their name.
fn set_imported_entries_in(
    states: LArray<Obj>,
    mods: &LArray<ModuleData>,
    start: usize,
    outside: &dyn Fn(&Ext) -> bool,
) -> Result<LArray<Obj>, IoError> {
    let mut states = states;
    let ext_descrs = persistent_env_extensions();
    for d in ext_descrs.iter().skip(start) {
        // `{ s with importedEntries := .replicate mods.size #[] }`
        states =
            crate::env::environment::modify_state_impl_port(d.to_env_extension(), states, |s| {
                pees(s)
                    .with_imported_entries(LArray::replicate(mods.len(), LArray::new()))
                    .into_obj()
            });
    }
    let ext_name_idx = ExtByName::new(&ext_descrs, start, outside);
    // `{ s with importedEntries := s.importedEntries.set! modIdx entries }`, in place (spec 016
    // FR49): a clone of the field made every `set!` copy the module-sized array, once per module
    // and extension with entries
    let place = |states: LArray<Obj>, entry_idx: usize, mod_idx: usize, e: &ImportedEntries| {
        let d = ext_descrs
            .get(entry_idx)
            .expect("an index of the extensions");
        let entries = e.snd().clone();
        // spec 017 FR27: an empty array leaves the slot's shared empty array (`replicate`'s), so that
        // reading the module's entries later (`[init]`'s scan of every module) reads no object
        // mapped from the module's file; but one standing for a pack-held
        // module's deferred entries (spec 017 FR59) is placed.
        if crate::env::pack_read::entries_len(&entries) == 0 {
            return states;
        }
        crate::env::environment::modify_state_impl_port(d.to_env_extension(), states, |s| {
            pees(s)
                .update_imported_entries(|ie| array_set_bang(ie, mod_idx, entries))
                .into_obj()
        })
    };
    let key = unplaced::key(mods);
    // (an extension that the first pass knew got its entries there, and has lost them above: an initializer can move
    // it past `start`)
    let new = |known: usize| ext_descrs.iter().skip(start).all(|d| ext_index(d) >= known);
    if start > 0
        && let Some(left) = unplaced::take(key, new)
    {
        // A later pass over the same import's modules (extensions that `[init]` declarations
        // registered): only the entries no earlier pass placed can belong to them.
        // `SLEAN_DEBUG=import-rescan-check`: the full rescan too, compared structurally.
        let check = slean_base::debug("import-rescan-check").then(|| states.clone());
        let mut still = Vec::new();
        for (mod_idx, e) in left {
            match ext_name_idx.get(e.fst()) {
                Some(entry_idx) => states = place(states, entry_idx, mod_idx, &e),
                None => still.push((mod_idx, e)),
            }
        }
        unplaced::put(key, still);
        if let Some(mut full) = check {
            for (mod_idx, m) in mods.iter().enumerate() {
                for e in m.entries().iter() {
                    if let Some(entry_idx) = ext_name_idx.get(e.fst()) {
                        full = place(full, entry_idx, mod_idx, e);
                    }
                }
            }
            if let Some(d) = crate::env::parallel_import::graph_diff(full.as_obj(), states.as_obj())
            {
                slean_base::eprintln!("slean: import-rescan-check: the states differ ({d})");
            }
        }
        return Ok(states);
    }
    let record = start == 0 && unplaced::recording(key);
    let mut left = Vec::new();
    for (mod_idx, m) in mods.iter().enumerate() {
        for e in m.entries().iter() {
            match ext_name_idx.get(e.fst()) {
                Some(entry_idx) => states = place(states, entry_idx, mod_idx, e),
                None if record => left.push((mod_idx, e.clone())),
                None => {}
            }
        }
    }
    if record {
        unplaced::put(key, left);
    }
    Ok(states)
}

/// spec 011 FR31: [`set_imported_entries`] of an extended import (`from`): each persistent
/// extension's imported entries are the base's arrays (its modules', shared), then the later
/// modules'; an extension registered since the base was imported gets every module's. The entries
/// of the later modules no extension takes are kept for the passes after `[init]` declarations
/// register extensions, as the cold import keeps them.
fn set_imported_entries_from(
    states: LArray<Obj>,
    mods: &LArray<ModuleData>,
    from: &ExtendBase,
    outside: &dyn Fn(&Ext) -> bool,
) -> Result<LArray<Obj>, IoError> {
    use lean_types::lean::environment::EnvExtensionApi as _;
    let mut states = states;
    let ext_descrs = persistent_env_extensions();
    let (n, nb) = (mods.len(), from.modules);
    // by position among the extensions: whether every module's entries go to it (registered since)
    let mut every = vec![false; ext_descrs.len()];
    for (i, d) in ext_descrs.iter().enumerate() {
        let ext = d.to_env_extension();
        let base = ext
            .idx()
            .to_small()
            .and_then(|idx| from.exts.get(idx).cloned())
            .map(|s| pees(s).imported_entries().clone())
            .filter(|ie| ie.len() == nb);
        let entries = match base {
            Some(ie) => {
                let empty = LArray::<Obj>::new();
                LArray::from_vec(
                    ie.iter()
                        .cloned()
                        .chain(std::iter::repeat_n(empty, n - nb))
                        .collect(),
                )
            }
            None => {
                every[i] = true;
                LArray::replicate(n, LArray::new())
            }
        };
        states = crate::env::environment::modify_state_impl_port(ext, states, |s| {
            pees(s).with_imported_entries(entries).into_obj()
        });
    }
    let ext_name_idx = ExtByName::new(&ext_descrs, 0, outside);
    let place = |states: LArray<Obj>, entry_idx: usize, mod_idx: usize, e: &ImportedEntries| {
        let d = ext_descrs
            .get(entry_idx)
            .expect("an index of the extensions");
        let entries = e.snd().clone();
        if crate::env::pack_read::entries_len(&entries) == 0 {
            return states;
        }
        crate::env::environment::modify_state_impl_port(d.to_env_extension(), states, |s| {
            pees(s)
                .update_imported_entries(|ie| array_set_bang(ie, mod_idx, entries))
                .into_obj()
        })
    };
    let key = unplaced::key(mods);
    let record = unplaced::recording(key);
    let any_every = every.iter().any(|&b| b);
    let mut left = Vec::new();
    for (mod_idx, m) in mods.iter().enumerate() {
        let later = mod_idx >= nb;
        if !later && !any_every {
            continue;
        }
        for e in m.entries().iter() {
            match ext_name_idx.get(e.fst()) {
                Some(entry_idx) if later || every[entry_idx] => {
                    states = place(states, entry_idx, mod_idx, e)
                }
                Some(_) => {}
                None if record && later => left.push((mod_idx, e.clone())),
                None => {}
            }
        }
    }
    if record {
        unplaced::put(key, left);
    }
    Ok(states)
}

/// A module's entries of one extension: its name and the entries.
type ImportedEntries = Prod<Name, LArray<Obj>>;

/// `mkExtNameMap startingAt` for the lookups of [`set_imported_entries`] and
/// [`set_imported_ir_entries`]: the persistent extensions from `start` on, but for another import's,
/// by their names' cached hashes, then `Name.beq` on a hash match, the last registered of equal
/// names winning as in the `HashMap` `mkExtNameMap` builds. A lookup in that `HashMap` cost 260 ns per entry even with
/// its data in cache, 62 to 90 ms over the 239 K entries of `import Mathlib`.
struct ExtByName(slean_base::hash::table::FxHashMap<u64, Vec<(Name, usize)>>);

impl ExtByName {
    fn new(descrs: &LArray<Ext>, start: usize, outside: &dyn Fn(&Ext) -> bool) -> ExtByName {
        use slean_rt::containers::Key as _;
        let mut m: slean_base::hash::table::FxHashMap<u64, Vec<(Name, usize)>> = Default::default();
        for (i, d) in descrs.iter().enumerate().skip(start) {
            if outside(d) {
                continue;
            }
            m.entry(d.name().key_hash())
                .or_default()
                .push((d.name().clone(), i));
        }
        ExtByName(m)
    }

    fn get(&self, n: &Name) -> Option<usize> {
        use slean_rt::containers::Key as _;
        self.0
            .get(&n.key_hash())?
            .iter()
            .rev()
            .find(|(k, _)| n.key_eq(k))
            .map(|(_, i)| *i)
    }
}

/// The index of the environment extension that `ext` keeps its state in.
fn ext_index(ext: &Ext) -> usize {
    use lean_types::lean::environment::EnvExtensionApi as _;
    ext.to_env_extension()
        .idx()
        .to_small()
        .unwrap_or(usize::MAX)
}

/// The entries the first [`set_imported_entries`] pass of an import could not place (their
/// extensions are registered later, by imported `[init]` declarations), kept for the import's
/// later passes: each of those rescanned every entry of every module (200 K hash lookups on
/// `import Mathlib`) to find the few that belong to the new extensions. Kept on the importing
/// thread while [`finalize_import`] runs, for its module array only (by address and length; the
/// array lives through the call), with how many environment extensions there were when it began.
mod unplaced {
    use super::*;
    use std::cell::RefCell;

    pub(super) type Key = (usize, usize);
    type Left = Vec<(usize, ImportedEntries)>;
    type Import = (Key, usize, Option<Left>);

    thread_local! {
        static UNPLACED: RefCell<Option<Import>> = const { RefCell::new(None) };
    }

    pub(super) fn key(mods: &LArray<ModuleData>) -> Key {
        (mods.as_obj().addr(), mods.len())
    }

    /// Records the first pass over `mods` until the guard is dropped.
    pub(super) fn record(mods: &LArray<ModuleData>) -> Guard {
        let known = crate::env::environment::env_extension_count();
        slean_base::scoped::replace(&UNPLACED, Some((key(mods), known, None)))
    }

    pub(super) type Guard = slean_base::scoped::Replaced<Option<Import>>;

    pub(super) fn recording(k: Key) -> bool {
        UNPLACED.with_borrow(|u| u.as_ref().is_some_and(|(key, ..)| *key == k))
    }

    /// The entries left, if `new` says of the first pass's extensions, those with an index below the one it's given,
    /// that none is asked for.
    pub(super) fn take(k: Key, new: impl Fn(usize) -> bool) -> Option<Left> {
        UNPLACED.with_borrow_mut(|u| match u {
            Some((key, known, left)) if *key == k && new(*known) => left.take(),
            _ => None,
        })
    }

    pub(super) fn put(k: Key, left: Left) {
        UNPLACED.with_borrow_mut(|u| {
            if let Some((key, _, slot)) = u
                && *key == k
            {
                *slot = Some(left);
            }
        })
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
    let mut states = states;
    let ext_descrs = persistent_env_extensions();
    let ext_name_idx = ExtByName::new(&ext_descrs, 0, outside);
    for (mod_idx, m) in mods.iter().enumerate() {
        for e in m.entries().iter() {
            if let Some(entry_idx) = ext_name_idx.get(e.fst()) {
                // `importedEntries` one array per module once the extension has entries
                let d = ext_descrs
                    .get(entry_idx)
                    .expect("an index of the extensions");
                let entries = e.snd().clone();
                let n = mods.len();
                // spec 017 FR27: an empty array leaves the slot's shared empty array (as in
                // `set_imported_entries`), but FR59's marker of deferred entries; the module-sized
                // array is made all the same.
                let empty = crate::env::pack_read::entries_len(&entries) == 0;
                states = crate::env::environment::modify_state_impl_port(
                    d.to_env_extension(),
                    states,
                    |s| {
                        pees(s)
                            .update_imported_entries(|ie| {
                                let ie = if ie.is_empty() {
                                    LArray::replicate(n, LArray::new())
                                } else {
                                    ie
                                };
                                if empty {
                                    ie
                                } else {
                                    array_set_bang(ie, mod_idx, entries)
                                }
                            })
                            .into_obj()
                    },
                );
            }
        }
    }
    Ok(states)
}
/// `readModuleDataPartsOfMod mod`: the `.olean`, then for a `module` its `.olean.server` and
/// `.olean.private`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.readModuleDataPartsOfMod", io, boxed)]
pub fn read_module_data_parts_of_mod(
    m: Name,
) -> Result<LArray<Prod<ModuleData, CompactedRegion>>, IoError> {
    Ok(read_parts_of_mod(m, None, usize::MAX)?.0)
}

/// The constants that two modules have in the import whose modules' data `data` is, for the kernel (spec 014 FR102): each with the first of
/// them and with each other one, by their indices. (Each module comes with a tree of its names, so the import needn't note them.)
fn twice_for_the_kernel(
    _: &Obj,
    data: &[lean_obj::Shared<ModuleData>],
) -> Option<Vec<(Name, [usize; 2])>> {
    let data: Vec<ModuleData> = data.iter().map(|d| d.get().clone()).collect();
    Some(crate::env::const_trie::twice(&const_trees(&data)))
}

/// The kernel asks slean's own import about modules.
pub fn answer_the_kernel() {
    slean_kernel_lean::meaning::ask(twice_for_the_kernel);
}

/// Lean's error for a module `m` that is nowhere, whose first `.olean` file would be `olean`; or for the pack that may
/// hold it, when a slean with another number made that (spec 017 FR73).
fn no_object_file(olean: &std::path::Path, m: &Name) -> IoError {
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

/// [`read_module_data_parts_of_mod`] for an import at `level`, if any, that reads its first `reads` parts (spec 017 FR65), with
/// what its walk goes by of them (nothing of a module read from a `.slean`): a pack gives these parts alone, a module's own
/// files are all opened.
fn read_parts_of_mod(
    m: Name,
    level: Option<OLeanLevel>,
    reads: usize,
) -> Result<(Parts, Said), IoError> {
    let (olean, found) = crate::env::pack_read::find(&m)?;
    match found {
        Some(Found::Files(_)) => {
            let olean = FilePath::mk(lean_obj::LString::new(&olean.to_string_lossy()));
            read_parts(&olean, reads)
        }
        // spec 017 DEC-9, FR54: a module in a pack, its own or its package's.
        Some(Found::Held(held)) => {
            if let Some(level) = level {
                crate::env::pack_read::build_from(&held, level, &in_a_pack)?;
            }
            let parts = crate::env::pack_read::read(&held, false, reads)?;
            Ok((parts, Vec::new()))
        }
        Some(Found::Other(own)) => Err(crate::env::pack_read::made_by_another(&own)),
        None => Err(no_object_file(&olean, &m)),
    }
}

/// spec 017 FR27: a module's part files, all that it has, and what the import's walk goes by of the first `reads`, which the
/// import reads: the module system's parts when the main file says it is in it.
fn read_parts(m_file: &FilePath, reads: usize) -> Result<(Parts, Said), IoError> {
    let main = region::read(m_file, &LArray::new())?;
    let mut said = vec![said_by(m_file, &main)?];
    let is_module = said[0]
        .as_ref()
        .map_or_else(|| main.fst().is_module(), |s| s.is_module);
    if !is_module {
        return Ok((LArray::from_vec(vec![main]), said));
    }
    let s_file = adjust_file_name(m_file.clone(), OLeanLevel::Server);
    let server = region::read(&s_file, &LArray::from_vec(vec![main.snd().clone()]))?;
    let p_file = adjust_file_name(m_file.clone(), OLeanLevel::Private);
    let deps = vec![main.snd().clone(), server.snd().clone()];
    let private = region::read(&p_file, &LArray::from_vec(deps))?;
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
fn said_by(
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

/// The imports of `said`, as an import has them.
fn imports_of(said: &WentBy) -> LArray<Import> {
    let import = |i: &Imported| {
        let module = lean_types::names::object(&i.module);
        Import::mk(module, i.import_all, i.is_exported, i.is_meta)
    };
    LArray::from_vec(said.imports.iter().map(import).collect())
}

/// Whether the module of `d` is in the module system, and its imports.
fn what_it_says(d: &ModuleData) -> WentBy {
    let imported = |i: &Import| Imported {
        module: lean_types::names::kept(i.module()),
        import_all: i.import_all(),
        is_exported: i.is_exported(),
        is_meta: i.is_meta(),
    };
    WentBy {
        is_module: d.is_module(),
        imports: d.imports().iter().map(imported).collect(),
    }
}

/// `readIRPartsOfMod mod`: the `.ir.sig` and `.ir` when the signature file exists.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.readIRPartsOfMod", io, boxed)]
pub fn read_ir_parts_of_mod(m: Name) -> Result<LArray<Prod<ModuleData, CompactedRegion>>, IoError> {
    let (m_file, found) = crate::env::pack_read::find(&m)?;
    let m_file = FilePath::mk(lean_obj::LString::new(&m_file.to_string_lossy()));
    let ir_sig_file = part_beside(&m_file, Part::IrSig);
    // (from its directory's names, once an import: spec 044 FR22; `pathExists` was a `statx` per
    // module and import)
    match found {
        // spec 017 FR54: a module in its package's pack, which holds all of it.
        Some(Found::Held(held @ Held::Package(..))) => {
            return crate::env::pack_read::read(&held, true, usize::MAX);
        }
        // spec 017 DEC-9: a module in its own `.slean`, but for one whose code `leanir` wrote apart.
        Some(Found::Held(held @ Held::Own(_))) if !on_disk(&ir_sig_file) => {
            return crate::env::pack_read::read(&held, true, usize::MAX);
        }
        _ if !on_disk(&ir_sig_file) => return Ok(LArray::new()),
        _ => {}
    }
    let ir_file = part_beside(&m_file, Part::Ir);
    read_ir_files(&LArray::from_vec(vec![ir_sig_file, ir_file]))
}
pub(crate) fn user_error(msg: &str) -> IoError {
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
fn main_module(m: &ImportedModule) -> Option<ModuleData> {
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
    let main = main_module(m);
    if m.ir_parts().is_empty() || !main.as_ref().is_some_and(|d| d.is_module()) {
        opt(main)
    } else if !load_ir_sig || m.to_effective_import().to_import().import_all() {
        opt(last_of(m.ir_parts()))
    } else {
        opt(first_of(m.ir_parts(), 0))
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
use lean_types::lean::setup::IRPhases;

use crate::env::pack_read::{Parts, in_a_pack};

/// `ImportArtifacts.olean?` and the like: `toArrays[i]?.bind (·[j]?)` (the structure is its one
/// field at runtime).
fn art(arts: &Obj, i: usize, j: usize) -> Option<FilePath> {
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
/// spec 044 FR26: whether the artifact maps `a` and `b` (`--setup`'s `importArts`) name the same
/// files for the module `m` (neither naming any: both find it on the search path).
pub(crate) fn same_arts(a: &Obj, b: &Obj, m: &Name) -> bool {
    let find = |arts: &Obj| {
        crate::data::data::name_map::basic::name_map_find_q(arts, m)
            .get()
            .cloned()
    };
    // the two lists of lists of paths, compared in place
    let same = |x: &Obj, y: &Obj| {
        let (x, y) = (
            LArray::<LArray<FilePath>>::cast_ref(x),
            LArray::<LArray<FilePath>>::cast_ref(y),
        );
        x.len() == y.len()
            && x.iter().zip(y.iter()).all(|(a, b)| {
                a.len() == b.len()
                    && a.iter()
                        .zip(b.iter())
                        .all(|(p, q)| p.to_string().as_bytes() == q.to_string().as_bytes())
            })
    };
    match (find(a), find(b)) {
        (None, None) => true,
        (Some(x), Some(y)) => x.ptr_eq(&y) || same(&x, &y),
        _ => false,
    }
}

pub fn import_artifacts_ir_parts(arts: &Obj) -> LArray<FilePath> {
    LArray::<LArray<FilePath>>::cast_ref(arts)
        .get(1)
        .cloned()
        .unwrap_or_else(LArray::new)
}

struct Core<'a> {
    global_level: OLeanLevel,
    arts: &'a Obj,
    load_ir_sig: bool,
    st: LeanRef<ImportState>,
    /// spec 017 FR27: what the walk goes by of each loaded module's data parts, by module name.
    said: std::cell::RefCell<slean_base::hash::table::FxHashMap<Name, Said>>,
    /// The time spent loading modules' data parts and IR parts, and how many loads
    /// (`SLEAN_LOG=env-loader`).
    loads: std::cell::Cell<[(std::time::Duration, usize); 2]>,
    /// spec 044 FR26: the module taken as a stub, and its own imports
    /// ([`crate::env::session_base::set_prepare_stub`]).
    stub: Option<(Name, LArray<Import>)>,
    /// The modules the walk has come to ([`slean_olean_abi::reader::going_round`]).
    entered: std::cell::RefCell<slean_base::hash::table::FxHashSet<Name>>,
}

impl Core<'_> {
    /// `f`, a load of kind `k` (0: data parts, 1: IR parts), timed into [`Core::loads`].
    fn timed<T>(&self, k: usize, f: impl FnOnce() -> T) -> T {
        let t0 = std::time::Instant::now();
        let r = f();
        let mut loads = self.loads.get();
        loads[k].0 += t0.elapsed();
        loads[k].1 += 1;
        self.loads.set(loads);
        r
    }
    fn find_arts(&self, m: &Name) -> Option<Obj> {
        crate::data::data::name_map::basic::name_map_find_q(self.arts, m)
            .get()
            .cloned()
    }
    /// `loadData i`.
    fn load_data(&self, i: &Import, all: bool) -> Result<Parts, IoError> {
        let in_server = self.global_level as u8 >= OLeanLevel::Server as u8;
        let arts = self.find_arts(i.module());
        let files = arts
            .as_ref()
            .map(|a| import_artifacts_olean_parts(in_server, a));
        // spec 017 FR44: `--setup` naming the module's `.slean`: as many parts as the lists name.
        let slean = arts
            .as_ref()
            .and_then(|a| crate::env::native_slean::setup_slean(art(a, 0, 0).as_ref()));
        let noted = slean.is_none();
        // spec 017 FR65: the parts `getData` reads: the exported part, the server's in the server, and
        // the private part only for an import of it `all` (or at the importer's private level). A pack
        // gives these alone. Of a module's own files each is opened, as `loadData` does: one that is
        // missing or no part of a module is refused, whatever the import reads of it.
        let reads = |n: usize| {
            if all {
                n
            } else if in_server {
                n.min(2)
            } else {
                n.min(1)
            }
        };
        let (parts, said) = match (slean, files) {
            (Some(p), Some(files)) => (
                crate::env::native_slean::read_setup(&p, i.module(), false, reads(files.len()))?,
                Vec::new(),
            ),
            (_, Some(files)) => {
                let parts = read_module_data_parts_own(&files)?;
                let read = files.iter().zip(parts.iter());
                let said = read
                    .take(reads(files.len()))
                    .map(|(f, p)| said_by(f, p))
                    .collect::<Result<_, _>>()?;
                (parts, said)
            }
            _ => read_parts_of_mod(i.module().clone(), Some(self.global_level), reads(3))?,
        };
        if noted {
            let mut all = self.said.borrow_mut();
            all.insert(i.module().clone(), said);
        }
        Ok(parts)
    }
    /// spec 017 FR27: whether `m`'s `mainModule?` is in the module system, and the imports `goRec` walks
    /// for it.
    fn main_of(&self, m: &ImportedModule) -> Option<(bool, LArray<Import>)> {
        let by = |s: Option<&WentBy>, part: &Prod<ModuleData, CompactedRegion>| match s {
            Some(s) => (s.is_module, imports_of(s)),
            None => (part.fst().is_module(), part.fst().imports().clone()),
        };
        let ei = m.to_effective_import();
        if !ei.has_data() {
            let part = m.ir_parts().iter().last()?;
            // (code: no constant to be listed, [`Core::load_ir`])
            let said = said_by(part.snd().file_path(), part).ok()?;
            return Some(by(said.as_deref(), part));
        }
        let said = self.said.borrow();
        let said = said.get(ei.to_import().module());
        let part = |level: OLeanLevel| {
            let i = level as usize;
            let said = said.and_then(|s| s.get(i)?.as_deref());
            Some(by(said, m.parts().get(i)?))
        };
        // `mainModule?` = `getData? (if importAll then .private else .exported)`, whose level is
        // `.exported` outside the module system: the part at that index, if there is one.
        let public = part(OLeanLevel::Exported)?;
        if public.0 && ei.to_import().import_all() {
            return part(OLeanLevel::Private);
        }
        Some(public)
    }
    /// spec 017 FR82: the data parts of the module `m`, which the import has come to again, now as `all`: those that it has of
    /// it, and those that it lacks (spec 017 FR65), of the same version. (Read again from the files that were there by then, a
    /// module that a build had replaced meanwhile stood over the modules below it that the import had before.)
    fn whole(&self, m: &ImportedModule) -> Result<Parts, IoError> {
        let in_server = self.global_level as u8 >= OLeanLevel::Server as u8;
        let name = m.to_effective_import().to_import().module();
        let arts = self.find_arts(name);
        let named = arts.map(|a| import_artifacts_olean_parts(in_server, &a).len());
        let named = named.unwrap_or(usize::MAX);
        if let Some(parts) = crate::env::pack_read::whole(name, m.parts(), named)? {
            return Ok(parts);
        }
        // (its own files were all read where the import came to it first)
        let mut said = self.said.borrow_mut();
        let said = said.entry(name.clone()).or_default();
        for part in m.parts().iter().skip(said.len()) {
            said.push(said_by(part.snd().file_path(), part)?);
        }
        Ok(m.parts().clone())
    }
    /// `loadIR i`.
    fn load_ir(&self, i: &Import) -> Result<Parts, IoError> {
        let ir = self
            .find_arts(i.module())
            .map(|a| import_artifacts_ir_parts(&a));
        if ir.as_ref().is_some_and(|ir| ir.is_empty()) {
            return Ok(LArray::new());
        }
        let parts = match ir {
            // spec 017 FR44, FR45: the IR in the `.slean` its list names; `leanir`'s own files for a
            // module compiled later (`compiler.postponeCompile`), whatever holds its data.
            Some(ir) => match crate::env::native_slean::setup_slean(ir.get(0)) {
                Some(p) => crate::env::native_slean::read_setup(&p, i.module(), true, ir.len()),
                None => read_ir_files(&ir),
            },
            None => read_ir_parts_of_mod(i.module().clone()),
        }?;
        // spec 014 FR90: a module's code holds no constant.
        match parts.iter().last() {
            Some(code) if !code.fst().constants().is_empty() => {
                let file = code.snd().file_path().to_string();
                let what = "the module's code holds a constant";
                Err(user_error(&format!(
                    "failed to read file '{}': {what}",
                    file.as_str()
                )))
            }
            _ => Ok(parts),
        }
    }
    fn lookup(&self, m: &Name) -> Option<ImportedModule> {
        self.st.get().module_name_map().get(m).cloned()
    }
    /// `goRec mod`: the module's imports, with the flags `goRec` was defined with.
    fn go_rec(&self, m: &ImportedModule, flags: (bool, bool, bool, bool)) -> Result<(), IoError> {
        let (import_all, is_exported, needs_data, needs_ir_trans) = flags;
        let Some((_, imports)) = self.main_of(m) else {
            return Ok(());
        };
        self.go(
            &imports,
            import_all,
            is_exported,
            needs_data,
            needs_ir_trans,
        )
    }
    /// spec 017 FR28: the chains of region files of the module `i` names (its `.olean` parts, its
    /// `.ir.sig` and `.ir`), for validation ahead of the walk; none for a module in a `.slean`.
    fn part_chains(&self, i: &Import) -> Vec<Vec<String>> {
        let strings = |fs: &LArray<FilePath>| -> Vec<String> {
            fs.iter()
                .map(|f| f.to_string().as_str().to_owned())
                .collect()
        };
        let chains = match self.find_arts(i.module()) {
            Some(a) if crate::env::native_slean::setup_slean(art(&a, 0, 0).as_ref()).is_some() => {
                return Vec::new();
            }
            Some(a) => {
                let in_server = self.global_level as u8 >= OLeanLevel::Server as u8;
                vec![
                    strings(&import_artifacts_olean_parts(in_server, &a)),
                    strings(&import_artifacts_ir_parts(&a)),
                ]
            }
            None => {
                let Ok(m_file) = crate::data::util::path::find_olean_own(i.module().clone()) else {
                    return Vec::new();
                };
                let exists = |f: &FilePath| {
                    crate::env::fs_view::exists(std::path::Path::new(f.to_string().as_str()))
                };
                if !exists(&m_file) {
                    return Vec::new();
                }
                let mut olean = vec![m_file.clone()];
                for level in [OLeanLevel::Server, OLeanLevel::Private] {
                    let f = adjust_file_name(m_file.clone(), level);
                    if exists(&f) {
                        olean.push(f);
                    }
                }
                let ir: Vec<FilePath> = Part::CODE
                    .into_iter()
                    .map(|part| part_beside(&m_file, part))
                    .take_while(exists)
                    .collect();
                vec![
                    strings(&LArray::from_vec(olean)),
                    strings(&LArray::from_vec(ir)),
                ]
            }
        };
        chains.into_iter().filter(|c| !c.is_empty()).collect()
    }
    /// `importModulesCore.go imports importAll isExported needsData needsIRTrans`.
    fn go(
        &self,
        imports: &LArray<Import>,
        import_all: bool,
        is_exported: bool,
        needs_data: bool,
        needs_ir_trans: bool,
    ) -> Result<(), IoError> {
        let level = self.global_level as u8;
        // spec 017 FR28: on a cold import, the modules about to be read validated on workers ahead
        // of this walk, which then finds them recorded.
        if slean_olean::prevalidate::cold() {
            slean_olean::prevalidate::set_finder(|| {
                let dirs = crate::data::util::path::search_path_dirs();
                let path = SearchPath::new(&slean_pack::held::Now, dirs);
                move |m| path.module(m).ok()??.files()
            });
            let chains: Vec<Vec<String>> = imports
                .iter()
                .filter(|i| self.lookup(i.module()).is_none())
                .flat_map(|i| self.part_chains(i))
                .collect();
            slean_olean::prevalidate::submit(chains);
        }
        for i in imports.iter() {
            let needs_data = needs_data && (i.is_exported() || import_all);
            let import_all = level == OLeanLevel::Private as u8 || import_all && i.import_all();
            let is_exported = is_exported && i.is_exported();
            let needs_ir_trans = needs_ir_trans || (!self.load_ir_sig && needs_data && i.is_meta());
            let needs_ir = needs_ir_trans
                || import_all
                || level > OLeanLevel::Exported as u8
                || (self.load_ir_sig && needs_data);
            if !needs_data && !needs_ir {
                continue;
            }
            let ir_phases = if import_all {
                IRPhases::All
            } else if needs_ir_trans {
                IRPhases::Comptime
            } else {
                IRPhases::Runtime
            };
            let flags = (import_all, is_exported, needs_data, needs_ir_trans);
            if let Some(m) = self.lookup(i.module()) {
                // Already imported: bump the flags.
                let mi = m.to_effective_import();
                let import_all = import_all || mi.to_import().import_all();
                let is_exported = is_exported || mi.to_import().is_exported();
                let needs_data = needs_data || mi.has_data();
                let needs_ir_trans = needs_ir_trans || m.needs_ir_trans();
                let needs_ir = needs_ir_trans || import_all || (self.load_ir_sig && needs_data);
                let ir_phases = if ir_phases == mi.ir_phases() {
                    ir_phases
                } else {
                    IRPhases::All
                };
                let parts = if needs_data && m.parts().is_empty() {
                    self.timed(0, || self.load_data(i, import_all))?
                } else if import_all && !mi.to_import().import_all() {
                    self.timed(0, || self.whole(&m))?
                } else {
                    m.parts().clone()
                };
                let ir_parts = if needs_ir && m.ir_parts().is_empty() {
                    self.timed(1, || self.load_ir(i))?
                } else {
                    m.ir_parts().clone()
                };
                let bumped_flags = import_all != mi.to_import().import_all()
                    || is_exported != mi.to_import().is_exported()
                    || needs_ir_trans != m.needs_ir_trans()
                    || needs_data != mi.has_data()
                    || ir_phases != mi.ir_phases();
                // (IR needed only now comes with a flag that changed. IR not found is no reason: a
                // module outside the module system never has any, and each way to reach it was a walk
                // of all below it.)
                if bumped_flags {
                    let imp = mi.to_import();
                    let bumped = ImportedModule::mk(
                        EffectiveImport::mk(
                            Import::mk(
                                imp.module().clone(),
                                import_all,
                                is_exported,
                                imp.is_meta(),
                            ),
                            ir_phases,
                            needs_data,
                        ),
                        parts,
                        ir_parts,
                        needs_ir_trans,
                    );
                    let key = i.module().clone();
                    self.st.modify(|s| {
                        let names = s.module_names().clone();
                        let map = s.module_name_map().clone();
                        drop(s);
                        ImportState::mk(map.insert(key, bumped), names)
                    });
                    // Bump the entire closure (from the module as it was).
                    self.go_rec(&m, flags)?;
                }
                continue;
            }
            // A newly discovered module.
            // spec 044 FR26: the stub's own imports, imported as it imports them; the stub is left
            // out of the closure (the module it stands for is not built yet)
            if let Some((stub, stub_imports)) = &self.stub
                && stub == i.module()
            {
                self.go(
                    stub_imports,
                    import_all,
                    is_exported,
                    needs_data,
                    needs_ir_trans,
                )?;
                continue;
            }
            // (it's in the closure once its imports are)
            if !self.entered.borrow_mut().insert(i.module().clone())
                && slean_olean_abi::reader::going_round()
            {
                continue;
            }
            let parts = if needs_data {
                self.timed(0, || self.load_data(i, import_all))?
            } else {
                LArray::new()
            };
            let ir_parts = if needs_ir {
                self.timed(1, || self.load_ir(i))?
            } else {
                LArray::new()
            };
            let m = ImportedModule::mk(
                EffectiveImport::mk(
                    Import::mk(i.module().clone(), import_all, is_exported, i.is_meta()),
                    ir_phases,
                    needs_data,
                ),
                parts,
                ir_parts,
                needs_ir_trans,
            );
            self.go_rec(&m, flags)?;
            let key = i.module().clone();
            self.st.modify(|s| {
                let names = s.module_names().clone();
                let map = s.module_name_map().clone();
                drop(s);
                ImportState::mk(map.insert(key.clone(), m), names.push(key))
            });
        }
        Ok(())
    }
}

/// `importModulesCore (globalLevel := level) imports arts |>.run`, from `{}` or the state `from`, by the rule for an
/// import's files ([`crate::env::fs_view::reading`]). Of statements that nobody else has: a program's own can say something else before the
/// walk is over (spec 014 FR105).
pub(crate) fn walk_imports(
    imports: &LArray<Import>,
    level: OLeanLevel,
    arts: &Obj,
    from: Option<&Obj>,
) -> Result<Walked, IoError> {
    let is_module = (level as u8) < (OLeanLevel::Private as u8);
    let itself = slean_kernel_lean::headers::asked(is_module, imports);
    let imports = statements(&itself);
    let (state, read) = crate::env::fs_view::reading(|| {
        let st = match from {
            Some(from) => ImportState::from_obj(from.clone()),
            None => ImportState::mk(slean_rt::containers::HashMapExt::empty(), LArray::new()),
        };
        let st = lean_types::externs::init::system::st::prim_mk_ref::<Obj, _>(st);
        import_modules_core_own(&imports, level, arts.clone(), is_module, false, &st)?;
        let read = lean_types::externs::init::system::st::r_ref_get_(&st);
        Ok::<_, IoError>((st, read))
    })?;
    let (modules, files, loaded) = read_by_walk(&read)?;
    Ok(Walked {
        by_kernel: ByKernel {
            read: Arc::new(ImportRead {
                itself,
                modules,
                files,
            }),
            loaded: Arc::new(loaded),
        },
        state,
        read,
        imports,
        level,
    })
}

/// What the state `s` of an import's walk says that it read: the modules, each with the data that's imported of it, what stands for
/// the files, and the data itself. An error where it has a module under another name than its own.
pub(crate) fn read_by_walk(
    s: &ImportState,
) -> Result<(Vec<Module>, slean_base::hash::Digest, Loaded), IoError> {
    use lean_types::lean::environment::{ImportStateApi as _, ImportedModuleApi as _};
    let parts = import_parts(s, false)?;
    let modules = parts.modules.iter().map(|m| m.to_effective_import());
    let modules: Vec<Module> = modules.zip(&parts.module_data).map(Module::of).collect();
    let is_own = |(n, m): (&Name, &Module)| lean_types::names::is_kept(n, &m.name);
    let names = s.module_names();
    let in_order = names.len() == modules.len() && names.iter().zip(&modules).all(is_own);
    let by_name = s.module_name_map().fold(true, |so_far, n, m| {
        let own = m.to_effective_import().to_import().module();
        so_far && n == own && n.hash() == own.hash()
    });
    match in_order && by_name {
        true => {
            let regions = || regions_of(&parts.modules);
            let files = slean_kernel_lean::headers::files(regions());
            let loaded = Loaded::of(&modules, &parts.module_data, regions());
            Ok((modules, files, loaded))
        }
        false => Err(user_error(
            "import failed: a module was read under another name",
        )),
    }
}

/// The regions of an import that read `modules`, as its header has them: of all of these the module's parts, then of all their code's.
fn regions_of(modules: &[ImportedModule]) -> impl Iterator<Item = &CompactedRegion> {
    use lean_types::lean::environment::ImportedModuleApi as _;
    let parts = modules.iter().flat_map(|m| m.parts().iter());
    let code = modules.iter().flat_map(|m| m.ir_parts().iter());
    parts.chain(code).map(|p| p.snd())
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
    state: Ref<Obj, ImportState>,
    read: ImportState,
    imports: LArray<Import>,
    level: OLeanLevel,
    /// What the kernel keeps of it: made here, before any code of these modules has run.
    by_kernel: ByKernel,
}

impl Walked {
    pub(crate) fn read(&self) -> &ImportState {
        &self.read
    }

    pub(crate) fn by_kernel(&self) -> Arc<ImportRead> {
        self.by_kernel.read.clone()
    }

    /// Leaves what was read where it is: it's never freed, or with the session that imported (spec 044 OQ2).
    pub(crate) fn let_be(self) {
        let _ = lean_types::externs::init::system::io::forget(self.read);
        let _ = lean_types::externs::init::system::io::forget(self.state);
    }

    /// Its environment ([`finalize_import_begun`]).
    pub(crate) fn finalize(
        &self,
        opts: lean_types::lean::data::options::Options,
        trust_level: u32,
        leak_env: bool,
        load_exts: bool,
        began: Option<&LArray<Ext>>,
        tables: &mut Tables,
    ) -> Result<LeanEnvironment, IoError> {
        finalize_import_begun(
            &self.read,
            self.imports.clone(),
            opts,
            trust_level,
            leak_env,
            load_exts,
            self.level,
            self.level != OLeanLevel::Private,
            false,
            began,
            Some(&self.by_kernel),
            tables,
        )
    }
}

/// What the kernel keeps of what a walk of slean's own read.
#[derive(Clone)]
struct ByKernel {
    read: Arc<ImportRead>,
    loaded: Arc<Loaded>,
}

impl ByKernel {
    /// From now on the kernel knows the imported constants of `env`, made of what was read.
    fn note(&self, env: &LeanEnvironment) {
        use lean_types::lean::environment::{LeanEnvironmentApi as _, VisibilityMapApi as _};
        for base in [env.base().private(), env.base().public()] {
            let ByKernel { read, loaded } = self.clone();
            slean_kernel_lean::environment::note_import(base, read, loaded);
        }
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
    slean_rt::observe::outside();
    import_modules_core_own(imports, global_level, arts, is_exported, load_ir_sig, st)
}

/// [`import_modules_core`], for slean's own code.
pub(crate) fn import_modules_core_own(
    imports: &LArray<Import>,
    global_level: OLeanLevel,
    arts: Obj,
    is_exported: bool,
    load_ir_sig: bool,
    st: &Ref<Obj, ImportState>,
) -> Result<Obj, IoError> {
    let _reading = crate::env::pack_read::reading();
    // (dropped after the workers have ended)
    let _record = slean_olean::valid_cache::Walk::begin();
    crate::elab::import::note_search(&arts);
    // spec 017 FR58: the parts of the closure's modules that packs hold, built ahead (a large
    // closure on threads sharing each pack's memo) for the walk below to read; what fails here,
    // the walk reads and reports itself.
    let t0 = std::time::Instant::now();
    let preloaded = crate::env::pack_read::preload_imports(
        imports
            .iter()
            .map(|i| lean_types::names::kept(i.module()))
            .collect(),
        global_level,
    )
    .unwrap_or(0);
    let t_preload = t0.elapsed();
    /// The files validated ahead of the walk are read no more once it ends, however it does.
    struct Ahead;
    impl Drop for Ahead {
        fn drop(&mut self) {
            slean_olean::prevalidate::end();
            slean_olean_abi::reader::import_ended();
        }
    }
    let _ahead = Ahead;
    let core = Core {
        global_level,
        arts: &arts,
        load_ir_sig,
        st: LeanRef::new(st.as_obj().clone()).expect("ImportStateM's state: an ST.Ref"),
        said: Default::default(),
        loads: Default::default(),
        stub: crate::env::session_base::prepare_stub(),
        entered: Default::default(),
    };
    core.go(imports, true, is_exported, true, false)?;
    let [(t_data, n_data), (t_ir, n_ir)] = core.loads.get();
    slean_base::logln!(
        "env-loader",
        "read: preload {preloaded} modules {} ms, {n_data} data loads {} ms, {n_ir} IR loads {} ms, the walk {} ms",
        t_preload.as_millis(),
        t_data.as_millis(),
        t_ir.as_millis(),
        (t0.elapsed() - t_preload - t_data - t_ir).as_millis()
    );
    if (global_level as u8) < OLeanLevel::Private as u8 {
        for i in imports.iter() {
            let main = core.lookup(i.module()).and_then(|m| core.main_of(&m));
            if main.is_some_and(|(is_module, _)| !is_module) {
                return Err(user_error(&format!(
                    "cannot import non-`module` {} from `module`",
                    i.module()
                )));
            }
        }
    }
    Ok(Obj::boxed(0))
}

// ----- subsumesInfo -----

use lean_types::lean::declaration::{AxiomValApi, ConstantInfoView, TheoremValApi};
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
    v1.name() == v2.name()
        && slean_leanobj::expr_eq::expr_eqv(v1.r#type(), v2.r#type())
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
    finalize_import_begun(
        s.borrow(),
        imports,
        opts,
        trust_level,
        leak_env,
        load_exts,
        level,
        is_module,
        load_ir_sig,
        None,
        None,
        &mut Tables::default(),
    )
}

/// [`finalize_import`] of an import some of whose modules' initializers may have run in it already, for a base that
/// was declined then: `began` is the list of persistent extensions as it was before them (else as it is). `tables` gets what
/// its extensions begin with.
#[allow(clippy::too_many_arguments)]
fn finalize_import_begun(
    s: &ImportState,
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    leak_env: bool,
    load_exts: bool,
    level: OLeanLevel,
    is_module: bool,
    load_ir_sig: bool,
    began: Option<&LArray<Ext>>,
    by_kernel: Option<&ByKernel>,
    tables: &mut Tables,
) -> Result<LeanEnvironment, IoError> {
    // spec 031 FR85: imported modules need every module's extensions and attribute
    // implementations registered (`lake` defers the frontend's until an import; an empty
    // environment, Lake's TOML parser's, needs none).
    slean_leanobj::port::frontend_needed();
    // spec 044 OQ2: a session's import is freed with the session, not leaked for the rest of the
    // process: neither its constant maps built persistent nor its environment marked so (a worker
    // kept every session's imported environment, 26 MiB a session, and its maps, 8.7 MiB)
    let leak_env = leak_env && !lean_obj::session::bound();

    let began = began.cloned().unwrap_or_else(persistent_env_extensions);
    let parts = import_parts(s, load_ir_sig)?;
    let maps = import_const_maps(s, &imports, &parts, is_module, leak_env)?;
    assemble_import(
        &parts,
        maps,
        imports,
        opts,
        trust_level,
        leak_env,
        load_exts,
        level,
        is_module,
        &began,
        None,
        by_kernel,
        tables,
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
pub(crate) struct ExtendPlan {
    parts: ImportParts,
    maps: ConstMaps,
    from: ExtendBase,
    imports: LArray<Import>,
    level: OLeanLevel,
    by_kernel: ByKernel,
}

/// spec 011 FR31: what extending `base`, an import's environment, to the import that `walked` read takes, decided before
/// anything of the extension runs ([`extend_planned`] then runs the other modules' initializers):
/// `None` when `base` cannot be extended so: its modules are not
/// the first of the import's, in its order and imported as it imports them, it holds local constants, the kernel doesn't know it
/// for an import's (spec 014 FR105), or
/// another module's constant is in it already (the cold path then decides between the two
/// definitions, or reports the conflict). `tables` is what its extensions began with. A base declined so has run nothing in the
/// process: its
/// initializers would have registered their persistent extensions before the import's own, in the
/// base's order, which a module's `.olean` writes its extensions' entries in (the oracle, 23
/// Mathlib modules, when a base was declined and the import fell back to a cold one).
pub(crate) fn plan_extend(
    base: &LeanEnvironment,
    tables: Tables,
    walked: &Walked,
    leak_env: bool,
) -> Result<Option<ExtendPlan>, IoError> {
    slean_leanobj::port::frontend_needed();
    if import_of(base).is_err() {
        return Ok(declined(format_args!("a base that is no import's")));
    }
    let (s, level) = (&walked.read, walked.level);
    let is_module = level != OLeanLevel::Private;
    let parts = import_parts(s, false)?;
    if extendable(base, &parts, is_module).is_none() {
        return Ok(None);
    }
    let maps = import_const_maps(s, &walked.imports, &parts, is_module, leak_env)?;
    use lean_types::lean::environment::{
        EnvironmentHeaderApi as _, KernelEnvironmentApi as _, LeanEnvironmentApi as _,
        VisibilityMapApi as _,
    };
    let from = ExtendBase {
        exts: base.base().private().extensions().clone(),
        modules: crate::env::environment::header(base).modules().len(),
        tables,
    };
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

/// spec 011 FR31: the extension [`plan_extend`] decided, once the base's modules' initializers have
/// run (or their state was restored): the other modules' run in the extensions' finalization. `began` is the list of
/// persistent extensions as it was before the first of them.
pub(crate) fn extend_planned(
    plan: ExtendPlan,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    leak_env: bool,
    load_exts: bool,
    began: &LArray<Ext>,
    tables: &mut Tables,
) -> Result<LeanEnvironment, IoError> {
    assemble_import(
        &plan.parts,
        plan.maps,
        plan.imports,
        opts,
        trust_level,
        leak_env,
        load_exts,
        plan.level,
        plan.level != OLeanLevel::Private,
        began,
        Some(&plan.from),
        Some(&plan.by_kernel),
        tables,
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

/// spec 011 FR31: what an extended import's extensions continue from: the base's extension states,
/// and its number of modules (the first modules of the import).
pub(crate) struct ExtendBase {
    exts: LArray<Obj>,
    modules: usize,
    /// What the tables held that some of its extensions began with.
    tables: Tables,
}

/// spec 011 FR31: the state of the persistent extension `descr` (its index `idx`, its imported
/// entries `s`) continued from the base's, for an extension whose import is a fold over its
/// entries (`scoped_env_extension::add_imported_continued`) and would begin with what the base's did; `None` for the
/// others: a module's initializer may have written into the table, the new modules' too.
fn continued_state(
    from: &ExtendBase,
    descr: &Ext,
    idx: usize,
    s: &PersistentEnvExtensionState<Obj, Obj>,
    ctx: &lean_types::lean::environment::Context,
) -> Option<Result<Obj, IoError>> {
    use lean_types::lean::environment::PersistentEnvExtensionStateApi as _;
    if !from.tables.hold_for(descr) {
        return None;
    }
    let base = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(from.exts.get(idx)?);
    let later = LArray::from_vec(
        s.imported_entries()
            .iter()
            .skip(from.modules)
            .map(|es| {
                LArray::<lean_types::lean::scoped_env_extension::Entry<Obj>>::from_obj(
                    es.clone().into_obj(),
                )
            })
            .collect(),
    );
    let r =
        crate::env::scoped_env_extension::add_imported_continued(descr, base.state(), &later, ctx)?;
    Some(r.map(|state| {
        PersistentEnvExtensionState::<Obj, Obj>::mk(s.imported_entries().clone(), state).into_obj()
    }))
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

/// The parts of the import `s` ([`ImportParts`]); an error for a module without its data file.
fn import_parts(s: &ImportState, load_ir_sig: bool) -> Result<ImportParts, IoError> {
    use lean_types::lean::environment::{EffectiveImportApi, ImportStateApi, ImportedModuleApi};
    let modules: Vec<ImportedModule> = s
        .module_names()
        .iter()
        .filter_map(|n| s.module_name_map().get(n).cloned())
        .collect();
    let mod_name = |m: &ImportedModule| m.to_effective_import().to_import().module().clone();
    let mut module_data: Vec<ModuleData> = Vec::with_capacity(modules.len());
    for m in &modules {
        match main_module(m) {
            Some(d) => module_data.push(d),
            None => {
                return Err(user_error(&format!(
                    "missing data file for module {}",
                    mod_name(m)
                )));
            }
        }
    }
    let mut ir_data: Vec<ModuleData> = Vec::with_capacity(modules.len());
    for m in &modules {
        match ir_data_q(m, load_ir_sig).get() {
            Some(d) => ir_data.push(d.clone()),
            None => {
                return Err(user_error(&format!(
                    "missing IR data file for module {}",
                    mod_name(m)
                )));
            }
        }
    }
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

/// The constants of an import (`finalizeImport`'s, Lean v4.37): `checkImportConflicts`
/// ([`check_import_conflicts`]), then the modules' private trees merged lazily, a name several modules declare resolved by
/// `resolveImportedEntry`; the IR's extra constants merged (the first module's entry); when the
/// importer is a `module`, the exported modules' public trees merged as the private ones. Each has
/// a lookup cache of its own, freed with it, unless the environment is leaked (`withCache`).
fn import_const_maps(
    s: &ImportState,
    imports: &LArray<Import>,
    parts: &ImportParts,
    is_module: bool,
    leak_env: bool,
) -> Result<ConstMaps, IoError> {
    use crate::env::const_trie as ct;
    let trees = const_trees(&parts.module_data);
    let open = check_import_conflicts(s, imports, parts, &trees)?;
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
    let mut public_trees = Vec::new();
    if is_module {
        for (i, m) in parts.modules.iter().enumerate() {
            if m.to_effective_import().to_import().is_exported()
                && let Some(d) = public_module(m)
            {
                let t = d.const_trie_q().get().map(|t| t.clone().into_obj());
                public_trees.push(pair(Nat::small(i).into_obj(), module_trie(t)));
            }
        }
    }
    let public = with_cache(merge_resolved(&public_trees));
    Ok((
        private,
        ImportedConsts::from_obj(public),
        ImportedConsts::from_obj(extra),
    ))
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
/// context. `tables` gets what its extensions begin with.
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
    began: &LArray<Ext>,
    from: Option<&ExtendBase>,
    by_kernel: Option<&ByKernel>,
    tables: &mut Tables,
) -> Result<LeanEnvironment, IoError> {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::environment::{
        Diagnostics, DiagnosticsApi, EffectiveImport, EffectiveImportApi, ImportedModuleApi,
        LeanEnvironmentApi, RealizationContext, RealizationContextApi, VisibilityMap,
        VisibilityMapApi,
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
    let extensions = match from {
        Some(f) => set_imported_entries_from(exts.clone(), &md_arr, f, &outside)?,
        None => set_imported_entries_in(exts.clone(), &md_arr, 0, &outside)?,
    };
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
        set_imported_entries_in(exts.clone(), &LArray::from_vec(server_data), 0, &outside)?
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
    if let Some(by_kernel) = by_kernel {
        by_kernel.note(&env);
    }
    let t_server = t0.elapsed();
    if load_exts {
        env = finalize_loop(md_arr, opts.clone(), 0, env, began, from, tables)?;
        if leak_env {
            env = lean_types::externs::init::system::io::mark_persistent(env);
        }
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
    let ctx = RealizationContext::mk(
        lean_types::init::core::NonScalar::from_obj(env.clone().into_obj()),
        opts,
        crate::env::environment::realize_map_ref(),
    );
    Ok(env.with_import_realization_ctx_q(LOption::some(ctx)))
}

// ----- `importModules` (Lean source: src/Lean/Environment.lean) -----

/// `importModules imports opts trustLevel plugins leakEnv loadExts level arts`: under
/// `profileitIO "import"`, the import closure (`importModulesCore`) under `withImporting`, after
/// loading the plugins, then `finalizeImport`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.importModules", io, boxed, repr(x6 = u8))]
pub fn import_modules(
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    plugins: LArray<lean_types::lean::setup::Plugin>,
    leak_env: bool,
    load_exts: bool,
    level: OLeanLevel,
    arts: Obj,
) -> Result<LeanEnvironment, IoError> {
    slean_rt::observe::outside();
    import_modules_own(
        imports,
        opts,
        trust_level,
        plugins,
        leak_env,
        load_exts,
        level,
        arts,
    )
}

/// [`import_modules`], for slean's own code: Lake's, which imports what a configuration does, the
/// toolchain's modules. Lean code that imports reads files nobody lists (spec 031 FR106): which of the
/// search path's directories has a module, and what each holds.
#[allow(clippy::too_many_arguments)]
pub fn import_modules_own(
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    plugins: LArray<lean_types::lean::setup::Plugin>,
    leak_env: bool,
    load_exts: bool,
    level: OLeanLevel,
    arts: Obj,
) -> Result<LeanEnvironment, IoError> {
    // spec 044 FR22: what earlier imports saw of the files is checked again
    crate::env::fs_view::begin_import();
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
        );
    }
    let profiler = crate::data::data::options::get(
        &opts,
        crate::lean_globals::lean::util::profile::PROFILER.get(),
    );
    if !profiler {
        return import_modules_body(
            imports,
            opts,
            trust_level,
            plugins,
            leak_env,
            load_exts,
            level,
            arts,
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
        |caps, _| {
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
        let walked = walk_imports(&imports, level, &arts, None)?;
        // spec 017 FR54: every part is read: the packs opened for it are let go of (their memos
        // and mappings), the parts built from them kept for later imports of the process.
        crate::env::pack_read::release_open();
        let tables = &mut Tables::default();
        walked.finalize(opts, trust_level, leak_env, load_exts, None, tables)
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
    slean_rt::observe::outside();
    let env = import_modules_own(
        imports,
        opts,
        trust_level,
        LArray::new(),
        false,
        false,
        OLeanLevel::Private,
        // `{}`: an empty `NameMap`
        Obj::boxed(1),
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
/// spec 044 FR19: the state of the persistent extension at environment-extension index `ext_idx`
/// made again in the calling session: its imported entries (the state's, in `env`) added again
/// by the session's own registration of it (`addImportedFn`, its initializers having run in the
/// session), as `finalizeImport` adds them; `None` when no persistent extension of the session's
/// is at that index.
///
/// As there, before `env` has a realization context: an extension that asks for a value kept with the import gets an
/// error, and one that keeps the environment it is given (the parsers' does, until an imported parser is
/// used) holds none of these values. They hold extension states, so with the context the environment held itself,
/// which no count frees.
pub(crate) fn imported_state_again(
    env: &LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    ext_idx: usize,
) -> Result<Option<Obj>, IoError> {
    use lean_types::lean::environment::EnvExtensionApi as _;
    let descrs = persistent_env_extensions();
    let Some(descr) = descrs
        .iter()
        .find(|d| d.to_env_extension().idx().to_u64() == Some(ext_idx as u64))
    else {
        return Ok(None);
    };
    let e = EnvExtension::<Obj>::cast_ref(descr.to_env_extension().as_obj());
    let s = fpe_get_state(e, env);
    let s = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&s).clone();
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let importing = env.clone().with_import_realization_ctx_q(LOption::none());
    let ctx = lean_types::lean::environment::Context::mk(importing, opts.clone());
    let state =
        lean_obj::closure::decode_est_out(Closure::cast_ref(descr.add_imported_fn()).apply3(
            s.imported_entries().clone().into_obj(),
            ctx.into_obj(),
            Obj::boxed(0),
        ))
        .map_err(IoError::from_obj)?;
    Ok(Some(
        PersistentEnvExtensionState::<Obj, Obj>::mk(s.imported_entries().clone(), state).into_obj(),
    ))
}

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
    let (began, mut tables) = (persistent_env_extensions(), Tables::default());
    finalize_loop(mods, opts, i, env, &began, None, &mut tables)
}

/// [`finalize_persistent_extensions_loop`], the extensions of an extended import (spec 011 FR31)
/// continuing from the base's states where their import is a fold (`continued_state`). `began` is the list of
/// extensions as it was before the import ran any module's initializers; the base's modules' may have run. `tables` gets what
/// the extensions begin with.
fn finalize_loop(
    mods: LArray<ModuleData>,
    opts: lean_types::lean::data::options::Options,
    i: usize,
    env: LeanEnvironment,
    began: &LArray<Ext>,
    from: Option<&ExtendBase>,
    tables: &mut Tables,
) -> Result<LeanEnvironment, IoError> {
    let mut from = from;
    use lean_types::lean::environment::ContextApi;
    let mut env = env;
    let mut i = i;
    let init_attr = Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::new("Lean")),
        lean_obj::LString::new("regularInitAttr"),
    );
    // Parallel import (crate::env::parallel_import): the pure extensions' imported states,
    // computed on workers from the start, each taken at its extension's index below.
    let at_first = persistent_env_extensions();
    let mut prefetch = if i == 0 {
        let ctx = lean_types::lean::environment::Context::mk(env.clone(), opts.clone());
        crate::env::parallel_import::start(&at_first, ctx.into_obj(), |j| {
            let d = at_first.get(j).expect("in range");
            let s = fpe_get_state(
                EnvExtension::<Obj>::cast_ref(d.to_env_extension().as_obj()),
                &env,
            );
            PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&s)
                .imported_entries()
                .clone()
        })
    } else {
        None
    };
    // spec 011 FR30: the extensions another import closure's modules registered keep their initial
    // states here
    let outside =
        crate::env::environment::defined_outside(crate::env::environment::header(&env).modules());
    let mut again: Vec<Ext> = Vec::new();
    loop {
        let descrs = persistent_env_extensions();
        if i >= descrs.len() {
            crate::compiler_ir::compiler::init_attr::run_left_initializers(&env, &opts)?;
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
        let mut prev_size = persistent_env_extensions().len();
        let prev_attr_size = crate::env::attributes::get_num_builtin_attributes_impl()?;
        let ctx = lean_types::lean::environment::Context::mk(env.clone(), opts.clone());
        let ext_idx = {
            use lean_types::lean::environment::EnvExtensionApi;
            descr
                .to_env_extension()
                .idx()
                .to_u64()
                .map_or(usize::MAX, |x| x as usize)
        };
        let sequential = || {
            let whose = || format!("{}'s addImportedFn", descr.name());
            crate::env::session_base::extension_function(whose, || {
                lean_obj::closure::decode_est_out(
                    Closure::cast_ref(descr.add_imported_fn()).apply3(
                        s.imported_entries().clone().into_obj(),
                        ctx.clone().into_obj(),
                        Obj::boxed(0),
                    ),
                )
            })
        };
        tables.note(&descr);
        let continued = from.and_then(|f| continued_state(f, &descr, ext_idx, &s, &ctx));
        let slot = match continued {
            Some(r) => r?,
            None => {
                let r = match prefetch.as_mut() {
                    Some(p) => match p.take(&descr, &descr.name().to_string(), sequential) {
                        Some(r) => r,
                        None => sequential(),
                    },
                    None => sequential(),
                };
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
        if descr.name() == &init_attr {
            // `[init]` attributes run once `regularInitAttr`'s entries are set, before later
            // (user-defined) extensions use the declarations they initialize
            crate::compiler_ir::compiler::init_attr::run_init_attrs(env.clone(), opts.clone())?;
            crate::env::environment::refuse_names_used_twice(&env)?;
            // spec 011 FR30: an extension's place in the list says from here on what it gets of the modules'
            // entries. Where an initializer did more to the list than add to it, those that the base's modules
            // registered, which had theirs from the start, begin anew (wherever they were put before this loop)
            use crate::env::environment::only_grown;
            let as_it_was = at_first.len() == began.len() && only_grown(began, &at_first);
            if !as_it_was && !only_grown(began, &persistent_env_extensions()) {
                let new = |e: &&Ext| !began.iter().any(|b| b.ptr_eq(e));
                again = at_first.iter().filter(new).cloned().collect();
                (from, prefetch) = (None, None);
                prev_size = began.len();
            }
        }
        env = crate::env::environment::ensure_extensions_array_size(env)?;
        if persistent_env_extensions().len() > prev_size
            || crate::env::attributes::get_num_builtin_attributes_impl()? > prev_attr_size
            || !again.is_empty()
        {
            // the step imported a user-defined extension (the `init` attribute's): its imported
            // entries, then the attributes' environment
            let kenv = env.base().private().clone();
            let states = again
                .drain(..)
                .fold(kenv.extensions().clone(), |states, d| {
                    let none = |s| pees(s).with_imported_entries(LArray::new()).into_obj();
                    crate::env::environment::modify_state_impl_port(
                        d.to_env_extension(),
                        states,
                        none,
                    )
                });
            let exts = set_imported_entries_in(states, &mods, prev_size, &outside)?;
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
