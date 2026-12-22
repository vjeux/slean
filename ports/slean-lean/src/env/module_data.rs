//! Lean/Environment.lean: the `.olean` writer and reader: `computeExtEntries`, `mkModuleData`,
//! `mkIRData`, `writeModule`, `saveModuleData(Parts)`, `readModuleData(Parts)`,
//! `OLeanLevel.adjustFileName`. The `unsafe` blocks (`CompactedRegion.save`/`read`) stay the
//! compiled helpers Lean's compiler splits them into.

use crate::data::vocab::declaration::to_constant_val;
use crate::env::native_slean::note_artifact;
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
    AsyncMode, AsyncModeView, EnvExtensionApi, EnvironmentHeaderApi, KernelEnvironmentApi,
    LeanEnvironment, ModuleData, ModuleDataApi, OLeanEntries, OLeanEntriesApi, OLeanLevel,
    PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};

type Entries = LArray<Prod<Name, LArray<Obj>>>;
type Ext = PersistentEnvExtension<Obj, Obj, Obj>;

/// `persistentEnvExtensionsRef.get`.
pub(crate) fn persistent_env_extensions() -> LArray<Ext> {
    LeanRef::<LArray<Ext>>::new(
        crate::lean_globals::lean::environment::PERSISTENT_ENV_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("persistentEnvExtensionsRef: an IO.Ref")
    .get()
}

/// The persistent environment extension registered under `name` (`persistentEnvExtensionsRef`):
/// for a crate that reads an extension another crate's glue defines.
pub fn persistent_env_extension_named(name: &Name) -> Option<Ext> {
    persistent_env_extensions()
        .iter()
        .find(|e| {
            use lean_types::lean::environment::PersistentEnvExtensionApi as _;
            lean_types::externs::init::prelude::name_beq(e.name(), name)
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

/// `computeExtEntries env`: each persistent extension's `exportEntriesFn` once, then the
/// non-empty entry arrays per level. spec 011 FR32: the extensions in the order a fresh process
/// importing `env`'s modules registers them, which the `.olean` files list their entries in: a
/// `lake build` worker (spec 031 FR66) that imported another closure first registered some of
/// them earlier (a worker that compiled `Mathlib.Order.Defs.PartialOrder`, whose closure has
/// `Mathlib.Tactic.Translate.ToDual` but not `Mathlib.Tactic.Push.Attr`, then
/// `Mathlib.Order.BoundedOrder.Basic` listed `ToDual.translations` before `Push.pushExt`).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.computeExtEntries", io, boxed)]
pub fn compute_ext_entries(env: LeanEnvironment) -> Result<OLeanEntries<Entries>, IoError> {
    let p_exts = persistent_env_extensions();
    let order = crate::env::environment::persistent_extensions_visible(&env, p_exts.len())
        .unwrap_or_else(|| (0..p_exts.len()).collect());
    let mut all: Vec<(Name, OLeanEntries<Obj>)> = Vec::with_capacity(order.len());
    for p_ext in order.into_iter().filter_map(|i| p_exts.get(i)) {
        let e = p_ext.to_env_extension();
        let mode = match e.async_mode().view() {
            AsyncModeView::Async { .. } => AsyncMode::sync(),
            _ => e.async_mode().clone(),
        };
        let state = crate::env::environment::persistent_export_state(
            || {
                crate::lean_globals::lean::environment::INST_INHABITED_ENV_EXTENSION_STATE
                    .get()
                    .default()
                    .clone()
            },
            p_ext,
            &env,
            &mode,
        )
        .map_err(IoError::from_obj)?;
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
                let found = crate::env::environment::find_q(env.clone(), n.clone(), false)
                    .get()
                    .cloned();
                // Up to v4.35 an old code generator's auxiliary constant (`_cstage`, `_spec_`,
                // `_elambda`) the exporting view hides is taken from the kernel environment.
                {
                    let _ = n;
                    found
                }
            })
            .collect();
        // Distinct names: any sort by `Name.quickCmp` gives `qsort`'s order.
        cs.sort_by(|a, b| {
            slean_rt::containers::name::quick_cmp(
                to_constant_val(a).name(),
                to_constant_val(b).name(),
            )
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
        crate::compiler_ir::compiler::ir::compiler_m::get_ir_extra_const_names(
            env.clone(),
            lean_types::lean::environment::OLeanLevel::from_repr(level as u8),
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
    let path = fname.to_string().as_str().to_owned();
    if let Some(stem) = path.strip_suffix(".slean") {
        if olean_forced() {
            let olean = FilePath::mk(lean_obj::LString::new(&format!("{stem}.olean")));
            return write_module_parts(env, olean, write_ir);
        }
        return write_module_slean(env, std::path::Path::new(&path), write_ir);
    }
    write_module_parts(env, fname, write_ir)
}

/// spec 017 (`--olean`, `SLEAN_PACK=0`): `.olean` files are read and written as stock Lean's.
pub fn olean_forced() -> bool {
    slean_base::packs_off(std::env::var_os("SLEAN_PACK").as_deref())
}

/// Whether `lean -o file` writes one `.slean` file, which holds the run's other outputs too: its
/// `.ilean` (spec 017 FR62) and its C (FR69).
pub(crate) fn writes_slean(file: &FilePath) -> bool {
    file.to_string().as_str().ends_with(".slean") && !olean_forced()
}

/// spec 017 FR44, FR50: the parts `writeModule` saves (`.olean`, `.olean.server`, `.olean.private`,
/// `.ir.sig`, `.ir`) as one module pack at `target` (spec 017 DEC-9), written under a temporary
/// name and renamed into place. The parts are saved to memory (slean-olean-abi's
/// `capture_saves`), never to the disk.
fn write_module_slean(
    env: LeanEnvironment,
    target: &std::path::Path,
    write_ir: bool,
) -> Result<Obj, IoError> {
    let main_name = crate::env::environment::header_ref(&env)
        .main_module()
        .clone();
    let main = name_string(&main_name);
    // The path the parts would have as `.olean` files (their package and search-path entry come
    // from it).
    let olean = target.with_extension("olean");
    let (saved, captured) = slean_olean_abi::externs::capture_saves(|| {
        write_module_parts(
            env,
            FilePath::mk(lean_obj::LString::new(&olean.to_string_lossy())),
            write_ir,
        )
    });
    saved?;
    let at = |e: &dyn std::fmt::Display| user_error(&format!("{}: {e}", target.display()));
    let stem = olean.with_extension("").to_string_lossy().into_owned();
    let parts: Vec<(String, Vec<u8>)> = captured
        .into_iter()
        .filter_map(|(p, b)| p.strip_prefix(&stem).map(|s| (s.to_owned(), b)))
        .collect();
    let bytes = pack_bytes(&main_name, &main, &stem, &parts, &at)?;
    if slean_pack::mem_store::is_enabled()
        && let Some((lib_dir, pkg_name)) = slean_pack::local_pack::package_of_slean(target)
    {
        let dotted = crate::env::native_slean::dotted(&main_name).unwrap_or_else(|| main.clone());
        slean_pack::mem_store::global()
            .put_module(&lib_dir, &pkg_name, &dotted, bytes)
            .map_err(|e| at(&e))?;
        return Ok(Obj::boxed(0));
    }
    slean_pack::local_pack::atomic_write(target, &bytes).map_err(|e| at(&e))?;
    Ok(Obj::boxed(0))
}

/// spec 017 DEC-9: the parts as one module pack: slean-pack's stock adapter, the regions cached.
fn pack_bytes(
    main_name: &Name,
    main: &str,
    stem: &str,
    parts: &[(String, Vec<u8>)],
    at: &dyn Fn(&dyn std::fmt::Display) -> IoError,
) -> Result<Vec<u8>, IoError> {
    // spec 017 DEC-9: the parts as one module pack (slean-pack's stock adapter), under the name's
    // key, as readers look modules up (`native_slean::dotted`: `Foo.«3d»` is `Foo.3d`,
    // `Fc.Arxiv.«2607.27197»` stays so).
    let name = crate::env::native_slean::dotted(main_name).unwrap_or_else(|| main.to_owned());
    let image = |suffixes: &[&str]| -> Result<Option<slean_olean::image::Image>, IoError> {
        let mut ps = Vec::new();
        for s in suffixes {
            if let Some((_, b)) = parts.iter().find(|(x, _)| x == s) {
                let p = std::path::PathBuf::from(format!("{stem}{s}"));
                ps.push(slean_olean::image::Part::from_vec(p, b.clone()).map_err(|e| at(&e))?);
            }
        }
        if ps.is_empty() {
            return Ok(None);
        }
        slean_olean::image::Image::from_parts(ps)
            .map(Some)
            .map_err(|e| at(&e))
    };
    let img = image(&slean_pack::records::DATA_SUFFIXES)?
        .ok_or_else(|| at(&"no .olean part was saved"))?;
    let ir = image(&slean_pack::records::IR_SUFFIXES)?;
    // spec 017 FR48 tier 2: the proof-term cache entries its elaboration stored.
    let proofs = crate::env::native_slean::take_proof_entries();
    // spec 017 FR50: Lake's hashes of its part files, which a build's checks of the modules
    // importing it read instead of making the files again from the pack to hash them.
    let mut extra = vec![slean_pack::adapter::part_hashes_section(
        slean_pack::records::part_hashes_record(parts),
    )];
    if !proofs.is_empty() {
        extra.push(slean_pack::adapter::proof_cache_section(
            slean_pack::records::proof_cache_record(proofs),
        ));
    }
    // spec 017 FR62, FR69: its `.ilean` and its C, last of them (just before the `LakeTraces`
    // slot).
    use crate::env::native_slean::{ModuleText, take_text};
    if let Some(json) = take_text(stem, ModuleText::Ilean) {
        extra.push(slean_pack::ilean::module_section(&name, &json));
    }
    if let Some(c) = take_text(stem, ModuleText::C) {
        extra.push(slean_pack::c_text::section(&c).map_err(|e| at(&e))?);
    }
    slean_pack::adapter::module_pack(&name, &img, ir.as_ref(), extra).map_err(|e| at(&e))
}

/// `writeModule`'s own parts: the `.olean` files Lean writes. v4.37 adds the constant tries to each
/// part before saving (`ModuleData.setupTries`), which this port does not build: there Lean's
/// compiled function runs (held by ports-compat).
fn write_module_parts(
    env: LeanEnvironment,
    fname: FilePath,
    write_ir: bool,
) -> Result<Obj, IoError> {
    let header = crate::env::environment::header_ref(&env);
    let main = header.main_module().clone();
    if header.is_module() {
        let ext_entries = LOption::some(compute_ext_entries(env.clone())?);
        let mut parts = LArray::new();
        for level in [
            OLeanLevel::Exported,
            OLeanLevel::Server,
            OLeanLevel::Private,
        ] {
            let data = mk_module_data(env.clone(), level, &ext_entries)?;
            parts = parts.push(Prod::new(adjust_file_name(fname.clone(), level), data));
        }
        save_module_data_parts_own(&main, &parts)?;
        if write_ir {
            let ir_data = mk_ir_data(env.clone());
            let default =
                crate::lean_globals::lean::environment::INST_INHABITED_MODULE_DATA_DEFAULT
                    .get()
                    .clone();
            let ir_parts = LArray::from_vec(vec![
                Prod::new(
                    crate::data::util::path::file_path_with_extension(&fname, "ir.sig"),
                    default,
                ),
                Prod::new(
                    crate::data::util::path::file_path_with_extension(&fname, "ir"),
                    ir_data,
                ),
            ]);
            save_module_data_parts_own(&Name::str(main, lean_obj::LString::new("ir")), &ir_parts)?;
        }
        Ok(Obj::boxed(0))
    } else {
        let data = mk_module_data(env, OLeanLevel::Private, &LOption::none())?;
<<<<<<< branch
        crate::reuse::cross::note_exports(&data);
        save_module_data(&fname, &main, &setup_tries(&data))
||||||| base
        crate::reuse::cross::note_exports(&data);
        save_module_data(&fname, &main, &data)
=======
        save_module_data_own(&fname, &main, &data)
>>>>>>> main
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

/// `saveModuleDataParts mod parts`: each part saved after the previous ones (`Compactor` chain).
/// v4.37 first adds each part's constant tries (`ModuleData.setupTries`): there Lean's compiled
/// function runs (held by ports-compat).
#[lean_obj::lean_export(
    "Lean.saveModuleDataParts",
    io,
    boxed,
    types(
        x1 = "lean_obj::LArray<lean_types::Prod<lean_types::init::system::file_path::FilePath, lean_types::lean::environment::ModuleData>>",
        ret = "()"
    )
)]
pub fn save_module_data_parts(
    m: &Name,
    parts: impl std::borrow::Borrow<LArray<Prod<FilePath, ModuleData>>>,
) -> Result<Obj, IoError> {
<<<<<<< branch
    let parts: Vec<(FilePath, ModuleData)> = parts
        .borrow()
        .iter()
        .map(|p| (p.fst().clone(), setup_tries(p.snd())))
        .collect();
||||||| base
    #[allow(unreachable_code)]
=======
    slean_rt::observe::outside();
    save_module_data_parts_own(m, parts)
}

/// [`save_module_data_parts`], for slean's own code.
pub(crate) fn save_module_data_parts_own(
    m: &Name,
    parts: &LArray<Prod<FilePath, ModuleData>>,
) -> Result<Obj, IoError> {
    #[allow(unreachable_code)]
>>>>>>> main
    let mut cs: LOption<Obj> = LOption::none();
    for (fname, data) in &parts {
        // `unsafe CompactedRegion.save fname mod data #[] cs`
        let c = region::save(fname, m, data, &LArray::new(), cs, 0)?;
        cs = LOption::some(c);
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
    save_module_data_own(fname, m, data)
}

/// [`save_module_data`], for slean's own code.
pub(crate) fn save_module_data_own(
    fname: &FilePath,
    m: &Name,
    data: &ModuleData,
) -> Result<Obj, IoError> {
    region::save(fname, m, data, &LArray::new(), LOption::none(), 0).map(|_| Obj::boxed(0))
}
/// `readModuleData fname`.
#[lean_obj::lean_export("Lean.readModuleData", io, boxed)]
pub fn read_module_data(fname: &FilePath) -> Result<Prod<ModuleData, CompactedRegion>, IoError> {
    slean_rt::observe::outside();
    read_module_data_own(fname)
}

/// [`read_module_data`], for slean's own code: Lake's, which reads a configuration's `.olean` (the
/// region's reader says which file it reads).
pub fn read_module_data_own(
    fname: &FilePath,
) -> Result<Prod<ModuleData, CompactedRegion>, IoError> {
    region::read(fname, &LArray::new())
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
    let mut states = states;
    let ext_descrs = persistent_env_extensions();
    let start = starting_at.to_u64().map_or(usize::MAX, |s| s as usize);
    for d in ext_descrs.iter().skip(start) {
        // `{ s with importedEntries := .replicate mods.size #[] }`
        states =
            crate::env::environment::modify_state_impl_port(d.to_env_extension(), states, |s| {
                pees(s)
                    .with_imported_entries(LArray::replicate(mods.len(), LArray::new()))
                    .into_obj()
            });
    }
    let ext_name_idx = ExtByName::new(&ext_descrs, start);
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
        if entries.is_empty() && !crate::env::pack_read::is_deferred_marker(&entries) {
            return states;
        }
        crate::env::environment::modify_state_impl_port(d.to_env_extension(), states, |s| {
            pees(s)
                .update_imported_entries(|ie| array_set_bang(ie, mod_idx, entries))
                .into_obj()
        })
    };
    let key = unplaced::key(&mods);
    if start > 0
        && let Some(left) = unplaced::take(key)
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
            .and_then(|idx| Some((idx, from.exts.get(idx)?.clone())))
            .map(|(idx, s)| {
                pees(crate::env::lazy_import::force(idx, s))
                    .imported_entries()
                    .clone()
            })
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
    let ext_name_idx = ExtByName::new(&ext_descrs, 0);
    let place = |states: LArray<Obj>, entry_idx: usize, mod_idx: usize, e: &ImportedEntries| {
        let d = ext_descrs
            .get(entry_idx)
            .expect("an index of the extensions");
        let entries = e.snd().clone();
        if entries.is_empty() && !crate::env::pack_read::is_deferred_marker(&entries) {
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
/// [`set_imported_ir_entries`]: the persistent extensions from `start` on by their names' cached
/// hashes, then `Name.beq` on a hash match, the last registered of equal names winning as in the
/// `HashMap` `mkExtNameMap` builds. A lookup in that `HashMap` cost 260 ns per entry even with
/// its data in cache, 62 to 90 ms over the 239 K entries of `import Mathlib`.
struct ExtByName(slean_leanobj::fx::FxHashMap<u64, Vec<(Name, usize)>>);

impl ExtByName {
    fn new(descrs: &LArray<Ext>, start: usize) -> ExtByName {
        use slean_rt::containers::Key as _;
        let mut m: slean_leanobj::fx::FxHashMap<u64, Vec<(Name, usize)>> = Default::default();
        for (i, d) in descrs.iter().enumerate().skip(start) {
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

/// The entries the first [`set_imported_entries`] pass of an import could not place (their
/// extensions are registered later, by imported `[init]` declarations), kept for the import's
/// later passes: each of those rescanned every entry of every module (200 K hash lookups on
/// `import Mathlib`) to find the few that belong to the new extensions. Kept on the importing
/// thread while [`finalize_import`] runs, for its module array only (by address and length; the
/// array lives through the call).
mod unplaced {
    use super::*;
    use std::cell::RefCell;

    pub(super) type Key = (usize, usize);

    thread_local! {
        static UNPLACED: RefCell<Option<(Key, Option<Vec<(usize, ImportedEntries)>>)>> =
            const { RefCell::new(None) };
    }

    pub(super) fn key(mods: &LArray<ModuleData>) -> Key {
        (mods.as_obj().addr(), mods.len())
    }

    /// Records the first pass over `mods` until the guard is dropped.
    pub(super) fn record(mods: &LArray<ModuleData>) -> Guard {
        let prev = UNPLACED.with(|u| u.replace(Some((key(mods), None))));
        Guard(prev)
    }

    pub(super) struct Guard(Option<(Key, Option<Vec<(usize, ImportedEntries)>>)>);

    impl Drop for Guard {
        fn drop(&mut self) {
            let prev = self.0.take();
            UNPLACED.with(|u| *u.borrow_mut() = prev);
        }
    }

    pub(super) fn recording(k: Key) -> bool {
        UNPLACED.with(|u| u.borrow().as_ref().is_some_and(|(key, _)| *key == k))
    }

    pub(super) fn take(k: Key) -> Option<Vec<(usize, ImportedEntries)>> {
        UNPLACED.with(|u| match u.borrow_mut().as_mut() {
            Some((key, left)) if *key == k => left.take(),
            _ => None,
        })
    }

    pub(super) fn put(k: Key, left: Vec<(usize, ImportedEntries)>) {
        UNPLACED.with(|u| {
            if let Some((key, slot)) = u.borrow_mut().as_mut()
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
    let mut states = states;
    let ext_descrs = persistent_env_extensions();
    let ext_name_idx = ExtByName::new(&ext_descrs, 0);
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
                let empty =
                    entries.is_empty() && !crate::env::pack_read::is_deferred_marker(&entries);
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
    let m_file = crate::data::util::path::find_olean_own(m.clone())?;
    // spec 017 FR54: a module a package pack of its directory holds.
    if let Some(parts) = crate::env::native_slean::read_package_held(&m, &m_file, false, usize::MAX)
    {
        return parts;
    }
    if !on_disk(&m_file) {
        // spec 017 DEC-9: a module held in its own `.slean`, a module pack.
        if let Some(parts) =
            crate::env::native_slean::read_own_pack_or_held(&m, &m_file, false, usize::MAX)
        {
            return parts;
        }
        // a part slean serves only as a file (spec 017 FR45), or none
        if !slean_init::system::init::system::io::path_exists(&m_file) {
            return Err(no_object_file(&m_file, &m));
        }
    }
    Ok(read_parts_summarized(&m_file, usize::MAX)?.0)
}

/// Lean's error for a module `m` whose `.olean` path `m_file` names no file.
fn no_object_file(m_file: &FilePath, m: &Name) -> IoError {
    user_error(&format!(
        "object file '{}' of module {} does not exist",
        m_file.to_string().as_str(),
        name_string(m)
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

/// [`read_module_data_parts_of_mod`] up to its first `limit` parts (spec 017 FR65: those the
/// import reads), with the parts' summaries (none for a module read from a `.slean`).
fn read_parts_of_mod_summarized(m: Name, limit: usize) -> Result<(Parts, PartSummaries), IoError> {
    let m_file = crate::data::util::path::find_olean_own(m.clone())?;
    // spec 017 FR54: a module a package pack of its directory holds, read once (asking whether the
    // pack holds it reads the parts).
    if let Some(parts) = crate::env::native_slean::read_package_held(&m, &m_file, false, limit) {
        return Ok((parts?, Vec::new()));
    }
    if !on_disk(&m_file) {
        // spec 017 DEC-9: a module held in its own `.slean`, a module pack.
        if let Some(parts) =
            crate::env::native_slean::read_own_pack_or_held(&m, &m_file, false, limit)
        {
            return Ok((parts?, Vec::new()));
        }
        return Ok((read_module_data_parts_of_mod(m)?, Vec::new()));
    }
    read_parts_summarized(&m_file, limit)
}

/// spec 017 FR27: a module's part files and their summaries, the module system's parts when the
/// main file's summary says it is in it (its `ModuleData` is not read when the summary was
/// recorded).
fn read_parts_summarized(
    m_file: &FilePath,
    limit: usize,
) -> Result<(Parts, PartSummaries), IoError> {
    let main = region::read(m_file, &LArray::new())?;
    let main_sum = part_summary(m_file, &main);
    let is_module = main_sum
        .as_ref()
        .map_or_else(|| main.fst().is_module(), |s| s.is_module);
    if !is_module || limit <= 1 {
        return Ok((LArray::from_vec(vec![main]), vec![main_sum]));
    }
    let s_file = adjust_file_name(m_file.clone(), OLeanLevel::Server);
    let server = region::read(&s_file, &LArray::from_vec(vec![main.snd().clone()]))?;
    if limit == 2 {
        let sums = vec![main_sum, part_summary(&s_file, &server)];
        return Ok((LArray::from_vec(vec![main, server]), sums));
    }
    let p_file = adjust_file_name(m_file.clone(), OLeanLevel::Private);
    let private = region::read(
        &p_file,
        &LArray::from_vec(vec![main.snd().clone(), server.snd().clone()]),
    )?;
    let sums = vec![
        main_sum,
        part_summary(&s_file, &server),
        part_summary(&p_file, &private),
    ];
    Ok((LArray::from_vec(vec![main, server, private]), sums))
}

/// The summaries of a module's part files, in the parts' order (`None`: no record for that file).
pub(crate) type PartSummaries = Vec<Option<std::sync::Arc<slean_olean::summary::Summary>>>;

/// The summary of the part file `path`, read into `part`: the recorded one, else made from its data
/// (reading its root) and recorded.
fn part_summary(
    path: &FilePath,
    part: &Prod<ModuleData, CompactedRegion>,
) -> Option<std::sync::Arc<slean_olean::summary::Summary>> {
    if !slean_olean::summary::enabled() {
        return None;
    }
    // The identity of the bytes the reader mapped (its `fstat`), not of whatever the path names now.
    let p = path.to_string();
    let p = p.as_str().as_bytes();
    let id = slean_olean::archive::read_identity(p)?;
    if let Some(s) = slean_olean::summary::lookup(p, &id) {
        return Some(s);
    }
    let d = part.fst();
    let imports: Vec<slean_olean::summary::Import> = d
        .imports()
        .iter()
        .map(|i| slean_olean::summary::Import {
            module: name_components(i.module()),
            import_all: i.import_all(),
            is_exported: i.is_exported(),
            is_meta: i.is_meta(),
        })
        .collect();
    let s = slean_olean::summary::Summary::new(d.is_module(), &imports);
    Some(slean_olean::summary::note(p, &id, s))
}

/// A name's components from its root.
fn name_components(n: &Name) -> Vec<slean_olean::summary::Component> {
    use lean_types::init::prelude::NameView;
    let mut out = Vec::new();
    let mut n = n.clone();
    loop {
        match n.view() {
            NameView::Anonymous => break,
            NameView::Str { pre, str: s } => {
                out.push(slean_olean::summary::Component::Str(s.as_str().to_owned()));
                n = pre.clone();
            }
            NameView::Num { pre, i } => {
                out.push(slean_olean::summary::Component::Num(
                    i.to_u64().unwrap_or(u64::MAX),
                ));
                n = pre.clone();
            }
        }
    }
    out.reverse();
    out
}

/// The name of `components` ([`name_components`]'s inverse).
fn name_of_components<'a>(
    components: impl Iterator<Item = slean_olean::summary::ComponentRef<'a>>,
) -> Name {
    components.fold(Name::anonymous(), |p, c| match c {
        slean_olean::summary::ComponentRef::Str(s) => Name::str(p, lean_obj::LString::new(s)),
        slean_olean::summary::ComponentRef::Num(k) => Name::num(p, Nat::from_u64(k)),
    })
}
/// `readIRPartsOfMod mod`: the `.ir.sig` and `.ir` when the signature file exists.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.readIRPartsOfMod", io, boxed)]
pub fn read_ir_parts_of_mod(m: Name) -> Result<LArray<Prod<ModuleData, CompactedRegion>>, IoError> {
    let m_file = crate::data::util::path::find_olean_own(m.clone())?;
    // spec 017 FR54: a module a package pack of its directory holds.
    if let Some(parts) = crate::env::native_slean::read_package_held(&m, &m_file, true, usize::MAX)
    {
        return parts;
    }
    let ir_sig_file = crate::data::util::path::file_path_with_extension(&m_file, "ir.sig");
    // (from its directory's names, once an import: spec 044 FR22; `pathExists` was a `statx` per
    // module and import)
    let sig_on_disk = on_disk(&ir_sig_file);
    // spec 017 DEC-9: a module held in its own `.slean`, a module pack (its `.olean` missing too),
    // the file system itself asked ([`on_disk`]).
    if !sig_on_disk
        && !on_disk(&m_file)
        && let Some(parts) =
            crate::env::native_slean::read_own_pack_or_held(&m, &m_file, true, usize::MAX)
    {
        return parts;
    }
    if !sig_on_disk {
        return Ok(LArray::new());
    }
    let ir_sig = region::read(&ir_sig_file, &LArray::new())?;
    let ir_file = crate::data::util::path::file_path_with_extension(&m_file, "ir");
    let ir = region::read(&ir_file, &LArray::from_vec(vec![ir_sig.snd().clone()]))?;
    Ok(LArray::from_vec(vec![ir_sig, ir]))
}
pub(crate) fn user_error(msg: &str) -> IoError {
    IoError::user_error(lean_obj::LString::new(msg))
}

pub(crate) fn name_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_owned()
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

type Parts = LArray<Prod<ModuleData, CompactedRegion>>;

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
                        .all(|(p, q)| p.to_string().as_str() == q.to_string().as_str())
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
    /// spec 017 FR27: the summaries of each loaded module's data parts, by module name.
    summaries: std::cell::RefCell<slean_leanobj::fx::FxHashMap<NameKey, PartSummaries>>,
    /// The names made from summaries' components, each once.
    imports: std::cell::RefCell<slean_leanobj::fx::FxHashMap<Box<[u8]>, Import>>,
    /// The time spent loading modules' data parts and IR parts, and how many loads
    /// (`SLEAN_LOG=env-loader`).
    loads: std::cell::Cell<[(std::time::Duration, usize); 2]>,
    /// spec 044 FR26: the module taken as a stub, and its own imports
    /// ([`crate::env::session_base::set_prepare_stub`]).
    stub: Option<(Name, LArray<Import>)>,
    /// spec 015 FR52: the modules walked as reached by a native import's code (their IR read, and
    /// their imports walked so), each walked so once.
    ir_closure: std::cell::RefCell<slean_leanobj::fx::FxHashSet<NameKey>>,
    /// spec 015 FR52: the modules in the closure only because a native import's code reaches them
    /// (their IR only): an import that reaches one gives it its flags as to a new module.
    closure_only: std::cell::RefCell<slean_leanobj::fx::FxHashSet<NameKey>>,
    /// Whether a module was read from `.olean` files the import found ([`Core::refuse_failed`]).
    oleans: std::cell::Cell<bool>,
}

/// A module name as a hash map key: its cached hash and `Name.beq`, without making a string of it.
struct NameKey(Name);

impl std::hash::Hash for NameKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        use slean_rt::containers::Key as _;
        h.write_u64(self.0.key_hash());
    }
}

impl PartialEq for NameKey {
    fn eq(&self, other: &Self) -> bool {
        use slean_rt::containers::Key as _;
        self.0.key_eq(&other.0)
    }
}

impl Eq for NameKey {}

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
        arts.iter()
            .for_each(|a| note_artifact(i.module(), art(a, 0, 0).as_ref()));
        // spec 017 FR65: the parts `getData` reads: the exported part, the server's in the server, and
        // the private part only for an import of it `all` (or at the importer's private level).
        let reads = |n: usize| {
            if all {
                n
            } else if in_server {
                n.min(2)
            } else {
                n.min(1)
            }
        };
        let (parts, sums) = match (slean, files) {
            (Some(p), Some(files)) => (
                crate::env::native_slean::read_setup(&p, i.module(), false, reads(files.len()))?,
                Vec::new(),
            ),
            (_, Some(files)) => {
                let files =
                    LArray::from_vec(files.iter().take(reads(files.len())).cloned().collect());
                let parts = read_module_data_parts_own(&files)?;
                let sums = files
                    .iter()
                    .zip(parts.iter())
                    .map(|(f, p)| part_summary(f, p))
                    .collect();
                (parts, sums)
            }
            _ => {
                let (parts, sums) = read_parts_of_mod_summarized(i.module().clone(), reads(3))?;
                if !sums.is_empty() {
                    self.oleans.set(true);
                }
                (parts, sums)
            }
        };
        if noted {
            self.note_summaries(i.module(), sums);
        }
        Ok(parts)
    }
    /// spec 017 DEC-12: refuses, as stock Lean does, a module that stock Lake has tried to build
    /// since the pack holding it was written, and failed to (`slean_pack::held::tried_since`): its
    /// version there may be of an older version of an import (`False` followed from the two, with no
    /// axiom, Dec 21). Stock Lake had built the modules it imports, so an import that reads no
    /// `.olean` file asks nothing.
    fn refuse_failed(&self) -> Result<(), IoError> {
        if !self.oleans.get() {
            return Ok(());
        }
        for m in self.st.get().module_names().iter() {
            let Some(read) = self.lookup(m) else { continue };
            let Some(part) = read.parts().iter().next() else {
                continue;
            };
            let file = part.snd().file_path().to_string();
            let pack = std::path::Path::new(file.as_str());
            if pack.extension().is_none_or(|x| x != "slean") || self.find_arts(m).is_some() {
                continue;
            }
            let olean = crate::data::util::path::find_olean_own(m.clone())?;
            if slean_pack::held::tried_since(olean.to_string().as_str().as_ref(), pack) {
                return Err(no_object_file(&olean, m));
            }
        }
        Ok(())
    }
    fn note_summaries(&self, m: &Name, sums: PartSummaries) {
        self.summaries.borrow_mut().insert(NameKey(m.clone()), sums);
    }
    /// spec 017 FR27: the imports `goRec` walks for `m` (its `mainModule?`'s), from its parts'
    /// summaries: `None` when one it needs was not recorded (the caller reads the data).
    fn summary_imports(&self, m: &ImportedModule) -> Option<LArray<Import>> {
        let ei = m.to_effective_import();
        if !ei.has_data() {
            return None;
        }
        let imp = ei.to_import();
        let sums = self.summaries.borrow();
        let sums = sums.get(&NameKey(imp.module().clone()))?;
        // `mainModule?` = `getData? (if importAll then .private else .exported)`, whose level is
        // `.exported` outside the module system: the part at that index, if there is one.
        let public = sums.first()?.as_ref()?;
        let level = if public.is_module && imp.import_all() {
            OLeanLevel::Private
        } else {
            OLeanLevel::Exported
        };
        let Some(part) = sums.get(level as usize) else {
            return Some(LArray::new());
        };
        let s = part.as_ref()?;
        // Each distinct import made once, by its record.
        Some(LArray::from_vec(
            s.imports()
                .map(|i| {
                    if let Some(known) = self.imports.borrow().get(i.bytes) {
                        return known.clone();
                    }
                    let made = Import::mk(
                        name_of_components(i.components()),
                        i.import_all,
                        i.is_exported,
                        i.is_meta,
                    );
                    self.imports
                        .borrow_mut()
                        .insert(i.bytes.into(), made.clone());
                    made
                })
                .collect(),
        ))
    }
    /// `loadIR i`.
    fn load_ir(&self, i: &Import) -> Result<Parts, IoError> {
        let ir = self
            .find_arts(i.module())
            .map(|a| import_artifacts_ir_parts(&a));
        if ir.as_ref().is_some_and(|ir| ir.is_empty()) {
            return Ok(LArray::new());
        }
        note_artifact(i.module(), ir.as_ref().and_then(|ir| ir.get(0)));
        match ir {
            // spec 017 FR44, FR45: the IR in the `.slean` its list names; `leanir`'s own files for a
            // module compiled later (`compiler.postponeCompile`), whatever holds its data.
            Some(ir) => match crate::env::native_slean::setup_slean(ir.get(0)) {
                Some(p) => crate::env::native_slean::read_setup(&p, i.module(), true, ir.len()),
                None => read_module_data_parts_own(&ir),
            },
            None => read_ir_parts_of_mod(i.module().clone()),
        }
    }
    fn lookup(&self, m: &Name) -> Option<ImportedModule> {
        self.st.get().module_name_map().get(m).cloned()
    }
    /// `goRec mod`: the module's imports, with the flags `goRec` was defined with.
    fn go_rec(
        &self,
        m: &ImportedModule,
        flags: (bool, bool, bool, bool, bool),
    ) -> Result<(), IoError> {
        let (import_all, is_exported, needs_data, needs_ir_trans, ir_closure) = flags;
        if let Some(imports) = self.summary_imports(m) {
            return self.go(
                &imports,
                import_all,
                is_exported,
                needs_data,
                needs_ir_trans,
                ir_closure,
            );
        }
        if let Some(d) = main_module(m) {
            self.go(
                d.imports(),
                import_all,
                is_exported,
                needs_data,
                needs_ir_trans,
                ir_closure,
            )?;
        }
        Ok(())
    }
    /// spec 015 FR52: the module `i` names reached by a native import's code only: its IR read (a
    /// module not imported yet enters the closure with its IR only, its flags unset), and its
    /// imports walked so, each module once; its import is otherwise as it was.
    fn walk_closure_only(&self, i: &Import) -> Result<(), IoError> {
        let key = i.module().clone();
        if !self.ir_closure.borrow_mut().insert(NameKey(key.clone())) {
            return Ok(());
        }
        let flags = (false, false, false, false, true);
        if let Some(m) = self.lookup(&key) {
            let m = if m.ir_parts().is_empty() {
                let ir_parts = self.timed(1, || self.load_ir(i))?;
                let read = ImportedModule::mk(
                    m.to_effective_import().clone(),
                    m.parts().clone(),
                    ir_parts,
                    m.needs_ir_trans(),
                );
                let stored = read.clone();
                self.st.modify(|s| {
                    let names = s.module_names().clone();
                    let map = s.module_name_map().clone();
                    drop(s);
                    ImportState::mk(map.insert(key, stored), names)
                });
                read
            } else {
                m
            };
            return self.go_rec(&m, flags);
        }
        let ir_parts = self.timed(1, || self.load_ir(i))?;
        let m = ImportedModule::mk(
            EffectiveImport::mk(
                Import::mk(key.clone(), false, false, i.is_meta()),
                IRPhases::Runtime,
                false,
            ),
            LArray::new(),
            ir_parts,
            false,
        );
        self.closure_only.borrow_mut().insert(NameKey(key.clone()));
        self.go_rec(&m, flags)?;
        self.st.modify(|s| {
            let names = s.module_names().clone();
            let map = s.module_name_map().clone();
            drop(s);
            ImportState::mk(map.insert(key.clone(), m), names.push(key))
        });
        Ok(())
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
                let ir: Vec<FilePath> = ["ir.sig", "ir"]
                    .iter()
                    .map(|x| crate::data::util::path::file_path_with_extension(&m_file, x))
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
    /// `importModulesCore.go imports importAll isExported needsData needsIRTrans`; `ir_closure`:
    /// the imports are reached by a native import's code (spec 015 FR52).
    fn go(
        &self,
        imports: &LArray<Import>,
        import_all: bool,
        is_exported: bool,
        needs_data: bool,
        needs_ir_trans: bool,
        ir_closure: bool,
    ) -> Result<(), IoError> {
        let level = self.global_level as u8;
        // spec 017 FR28: on a cold import, the modules about to be read validated on workers ahead
        // of this walk, which then finds them recorded.
        if slean_olean::prevalidate::cold() {
            slean_olean::prevalidate::set_search_path(|| {
                crate::data::util::path::search_path_dirs()
                    .into_iter()
                    .map(std::path::PathBuf::from)
                    .collect()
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
            // spec 015 FR47: a module whose native code stock Lake loads into this process (a
            // precompiled library's) runs here through its IR, its private declarations included:
            // the `[builtin_init]` registrations it runs as its native initializer would, and the
            // code they register. Its IR is read as for `import all`, whatever the import.
            let native = crate::compiler_ir::compiler::init_attr::is_native_import(i.module());
            let needs_ir = needs_ir_trans
                || import_all
                || native
                || level > OLeanLevel::Exported as u8
                || (self.load_ir_sig && needs_data);
            // spec 015 FR52: and its imports' IR, transitively: the code its initializers run
            // reaches what its native code would have linked, which the importer may not import
            // itself (Batteries' linters, registered over `withSetOptionIn` in a meta section,
            // reach `Lean.Linter.Basic` through Batteries' `public meta import` only). The IR is
            // read for the interpreter: no import's flags or phases change for it.
            let ir_closure = ir_closure || native;
            if !needs_data && !needs_ir {
                if ir_closure {
                    self.walk_closure_only(i)?;
                }
                continue;
            }
            let needs_ir = needs_ir || ir_closure;
            let ir_phases = if import_all {
                IRPhases::All
            } else if needs_ir_trans {
                IRPhases::Comptime
            } else {
                IRPhases::Runtime
            };
            let flags = (
                import_all,
                is_exported,
                needs_data,
                needs_ir_trans,
                ir_closure,
            );
            // The first walk of this module from a native import's code (FR52).
            let closure_walk = ir_closure
                && self
                    .ir_closure
                    .borrow_mut()
                    .insert(NameKey(i.module().clone()));
            if let Some(m) = self.lookup(i.module()) {
                // Already imported: bump the flags.
                let mi = m.to_effective_import();
                // A module only a native import's code reached (its flags all unset) takes this
                // import's phases as a new module would (FR52).
                let fresh = self
                    .closure_only
                    .borrow_mut()
                    .remove(&NameKey(i.module().clone()));
                let import_all = import_all || mi.to_import().import_all();
                let is_exported = is_exported || mi.to_import().is_exported();
                let needs_data = needs_data || mi.has_data();
                let needs_ir_trans = needs_ir_trans || m.needs_ir_trans();
                let needs_ir =
                    needs_ir_trans || import_all || ir_closure || (self.load_ir_sig && needs_data);
                let ir_phases = if fresh || ir_phases == mi.ir_phases() {
                    ir_phases
                } else {
                    IRPhases::All
                };
                // spec 017 FR65: a module now imported `all` reads the parts it lacked.
                let parts = if needs_data
                    && (m.parts().is_empty() || (import_all && !mi.to_import().import_all()))
                {
                    self.timed(0, || self.load_data(i, import_all))?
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
                // IR needed only now comes with a flag that changed or with the first walk from a
                // native import's code. IR not found is no reason: a module outside the module
                // system never has any, and each way to reach it was a walk of all below it.
                if bumped_flags || closure_walk {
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
                    ir_closure,
                )?;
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
    // spec 017 FR58: the parts of the closure's modules that packs hold, built ahead (a large
    // closure on threads sharing each pack's memo) for the walk below to read; what fails here,
    // the walk reads and reports itself.
    let t0 = std::time::Instant::now();
    let preloaded = crate::env::pack_read::preload_imports(
        imports.iter().map(|i| i.module().clone()).collect(),
        global_level,
    )
    .unwrap_or(0);
    let t_preload = t0.elapsed();
    /// The files validated ahead of the walk are read no more once it ends, however it does.
    struct Ahead;
    impl Drop for Ahead {
        fn drop(&mut self) {
            slean_olean::prevalidate::end();
        }
    }
    let _ahead = Ahead;
    let core = Core {
        global_level,
        arts: &arts,
        load_ir_sig,
        st: LeanRef::new(st.as_obj().clone()).expect("ImportStateM's state: an ST.Ref"),
        summaries: Default::default(),
        imports: Default::default(),
        loads: Default::default(),
        stub: crate::env::session_base::prepare_stub(),
        ir_closure: Default::default(),
        closure_only: Default::default(),
        oleans: Default::default(),
    };
    core.go(imports, true, is_exported, true, false, false)?;
    core.refuse_failed()?;
    // spec 017 FR27: the summaries the walk made, to their libraries' logs.
    slean_olean::summary::flush();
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
            if let Some(d) = core.lookup(i.module()).and_then(|m| main_module(&m)) {
                if !d.is_module() {
                    return Err(user_error(&format!(
                        "cannot import non-`module` {} from `module`",
                        name_string(i.module())
                    )));
                }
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
/// `subsumesInfo constMap cinfo₁ cinfo₂`: the same theorem or axiom, `cinfo₁` possibly richer (a
/// theorem exported as an axiom).
pub fn subsumes_info(
    find: &dyn Fn(&Name) -> Option<ConstantInfo>,
    cinfo1: &ConstantInfo,
    cinfo2: &ConstantInfo,
) -> bool {
    let (v1, v2) = (to_constant_val(cinfo1), to_constant_val(cinfo2));
    if !(v1.name() == v2.name()
        && slean_leanobj::expr_eq::expr_eqv(v1.r#type(), v2.r#type())
        && names_eq(v1.level_params(), v2.level_params()))
    {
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

/// `const2ModIdx` as `finalizeImport`'s loop has built it when module `mod_idx` fails on
/// `cname`, at `cname`: the first module before it whose constants or IR `extraConstNames` name
/// `cname` (`insertIfNew`, module by module). `throwAlreadyImported` reads nothing else.
fn first_module_of(
    module_data: &[ModuleData],
    ir_data: &[ModuleData],
    mod_idx: &Nat,
    cname: &Name,
) -> HashMap<Name, Nat> {
    use slean_rt::containers::key::Key;
    let before = mod_idx.to_u64().map_or(usize::MAX, |i| i as usize);
    let names_it = |a: &LArray<Name>| a.iter().any(|n| n.key_eq(cname));
    let first = (0..before.min(module_data.len())).find(|&j| {
        names_it(module_data[j].const_names())
            || ir_data
                .get(j)
                .is_some_and(|d| names_it(d.extra_const_names()))
    });
    let map: HashMap<Name, Nat> = HashMap::empty();
    match first {
        Some(j) => map.insert(cname.clone(), Nat::from_u64(j as u64)),
        None => map,
    }
}

/// `ST.Prim.mkRef v` (a fresh `IO.Ref`).
pub(crate) fn mk_ref(v: Obj) -> Obj {
    fi_mk_ref(v)
}

/// `finalizeImport s imports opts trustLevel leakEnv loadExts level isModule loadIRSig`. v4.37
/// rewrote it (the modules' prefix trees merged lazily, `checkImportConflicts`), so its port is
/// held there (ports-compat) and the compiled original serves Rust callers too.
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
    // spec 031 FR85: imported modules need every module's extensions and attribute
    // implementations registered (`lake` defers the frontend's until an import; an empty
    // environment, Lake's TOML parser's, needs none).
    slean_leanobj::port::frontend_needed();
    leave_lakes_process_for(s)?;
    // spec 044 OQ2: a session's import is freed with the session, not leaked for the rest of the
    // process: neither its constant maps built persistent nor its environment marked so (a worker
    // kept every session's imported environment, 26 MiB a session, and its maps, 8.7 MiB)
    let leak_env = leak_env && !lean_obj::session::bound();

    finalize_import_v436(
        s,
        imports,
        opts,
        trust_level,
        leak_env,
        load_exts,
        level,
        is_module,
        load_ir_sig,
    )
}

/// `finalizeImport` up to v4.36: the imported environment: its constant maps (slean's native
/// `importConstMaps`; a constant two modules define differently fails the import with
/// `throwAlreadyImported`'s error), the imported extension entries, then the extensions'
/// finalization, the realization context last. Nothing here calls the compiled original
/// (lean-patches' `SLEAN_IMPORT_CHECK=1` check of the native maps against Lean's runs in Lean's
/// own `finalizeImport`, with this port switched off).
#[allow(clippy::too_many_arguments)]
fn finalize_import_v436(
    s: &ImportState,
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    leak_env: bool,
    load_exts: bool,
    level: OLeanLevel,
    is_module: bool,
    load_ir_sig: bool,
) -> Result<LeanEnvironment, IoError> {
    let parts = import_parts(s, is_module, load_ir_sig)?;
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
        None,
    )
}

/// spec 011 FR31: `finalizeImport` of the import `s` from `base`, the environment `finalizeImport`
/// made of the import of `s`'s first modules, with nothing added since: `base`'s modules are a
/// prefix of `s`'s, in its order, so every module keeps its index and the result is the one a cold
/// `finalizeImport` of `s` makes. `base`'s constant maps are extended with the other modules'
/// constants (each map's bucket array copied once, every entry of `base`'s shared), or built as the
/// cold import builds them when a map of all of `s`'s constants takes more buckets than `base`'s;
/// the extensions are finalized over all of `s`'s modules' entries, the initializers of `base`'s
/// modules having run already (`interpretedModInits`). `None` when `base` cannot be extended so
/// ([`plan_extend`]).
#[allow(clippy::too_many_arguments)]
pub fn extend_import(
    base: &LeanEnvironment,
    s: &ImportState,
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    leak_env: bool,
    load_exts: bool,
    level: OLeanLevel,
    is_module: bool,
    load_ir_sig: bool,
) -> Result<Option<LeanEnvironment>, IoError> {
    match plan_extend(base, s, is_module, load_ir_sig, leak_env)? {
        Some(plan) => extend_planned(
            plan,
            imports,
            opts,
            trust_level,
            leak_env,
            load_exts,
            level,
            is_module,
        )
        .map(Some),
        None => Ok(None),
    }
}

/// The toolchain's libraries whose compiled code Lake's process may have, and `lean` never has.
const TOOLS: [&str; 4] = ["Lake", "LakeMain", "LeanExport", "LeanChecker"];

/// Whether `module` is one of [`TOOLS`]'.
pub fn is_a_tool_s(module: &Name) -> bool {
    TOOLS.contains(&name_string(&crate::data::util::path::get_root(module)).as_str())
}

/// spec 044 FR45: the run of the module `main` itself, in Lake's process, leaves it when the module is one
/// of [`TOOLS`]': what it declares has the names of the compiled code there.
pub fn leave_lakes_process_as(main: &Name) -> Result<(), IoError> {
    leave_lakes_process(|| is_a_tool_s(main))
}

/// spec 044 FR45: a module's run in Lake's process finds none of the compiled code of [`TOOLS`] there. An
/// ahead-of-time library's code does: where one is asked for, a run whose import closure `s` has a module
/// of theirs that needs its initializer, which ran in Lake's session alone or didn't, leaves.
fn leave_lakes_process_for(s: &ImportState) -> Result<(), IoError> {
    use lean_types::lean::environment::ImportStateApi as _;
    let needs =
        |n: &Name| is_a_tool_s(n) && s.module_name_map().get(n).is_some_and(needs_initializer);
    let asked = slean_base::env::aot_asked_for;
    leave_lakes_process(|| asked() && s.module_names().iter().any(needs))
}

fn leave_lakes_process(needs: impl FnOnce() -> bool) -> Result<(), IoError> {
    if slean_rt::session::may_leave() && needs() && slean_rt::session::leave("a module of Lake's") {
        return Err(user_error("the run of this file is over"));
    }
    Ok(())
}

/// Whether the imported module `m` has something its initializer sets: a declaration of `initialize` or
/// `builtin_initialize`, or a constant (a declaration without parameters). Not one that the compiler
/// took out of a function, `f._closed_0`: `f`'s compiled code has that for itself.
fn needs_initializer(m: &ImportedModule) -> bool {
    use crate::compiler_ir::compiler::ir::basic::{decl_name_ref, decl_params_ref};
    use lean_types::lean::compiler::ir::basic::Decl;
    let constant = |d: &Obj| {
        let d = Decl::cast_ref(d);
        let name = name_string(decl_name_ref(d));
        let part = name.rsplit('.').next().unwrap_or_default();
        decl_params_ref(d).is_empty() && !part.starts_with("_closed_")
    };
    let ir = ir_data_q(m, false).get().cloned();
    main_module(m).into_iter().chain(ir).any(|d| {
        d.entries().iter().any(|e| {
            let entries = crate::env::pack_read::deferred_entries(e.snd());
            let entries = entries.as_ref().unwrap_or(e.snd());
            match name_string(e.fst()).as_str() {
                "Lean.regularInitAttr" | "Lean.builtinInitAttr" => !entries.is_empty(),
                "Lean.IR.declMapExt" => entries.iter().any(constant),
                _ => false,
            }
        })
    })
}

/// spec 011 FR31: an extension of a base to an import, decided ([`plan_extend`]) before anything
/// of it runs: the import's parts and its constant maps, extended from the base's.
pub struct ExtendPlan {
    parts: ImportParts,
    maps: ConstMaps,
    from: ExtendBase,
}

/// spec 011 FR31: what extending `base` to the import `s` takes ([`extend_import`]), decided before
/// anything of the extension runs ([`extend_planned`] then runs the other modules' initializers):
/// `None` when `base` cannot be extended so: its modules are not
/// the first of `s`'s, in its order and imported as `s` imports them, it holds local constants, or
/// another module's constant is in it already (the cold path then decides between the two
/// definitions, or reports the conflict). A base declined so has run nothing in the process: its
/// initializers would have registered their persistent extensions before the import's own, in the
/// base's order, which a module's `.olean` writes its extensions' entries in (the oracle, 23
/// Mathlib modules, when a base was declined and the import fell back to a cold one).
pub fn plan_extend(
    base: &LeanEnvironment,
    s: &ImportState,
    is_module: bool,
    load_ir_sig: bool,
    leak_env: bool,
) -> Result<Option<ExtendPlan>, IoError> {
    slean_leanobj::port::frontend_needed();
    leave_lakes_process_for(s)?;
    let parts = import_parts(s, is_module, load_ir_sig)?;
    if extendable(base, &parts, is_module).is_none() {
        return Ok(None);
    }
    let maps = import_const_maps(s, &LArray::new(), &parts, is_module, leak_env)?;
    use lean_types::lean::environment::{
        EnvironmentHeaderApi as _, KernelEnvironmentApi as _, LeanEnvironmentApi as _,
        VisibilityMapApi as _,
    };
    let from = ExtendBase {
        exts: base.base().private().extensions().clone(),
        modules: crate::env::environment::header(base).modules().len(),
    };
    Ok(Some(ExtendPlan { parts, maps, from }))
}

/// spec 011 FR31: the extension [`plan_extend`] decided, once the base's modules' initializers have
/// run (or their state was restored): the other modules' run in the extensions' finalization.
#[allow(clippy::too_many_arguments)]
pub fn extend_planned(
    plan: ExtendPlan,
    imports: LArray<Import>,
    opts: lean_types::lean::data::options::Options,
    trust_level: u32,
    leak_env: bool,
    load_exts: bool,
    level: OLeanLevel,
    is_module: bool,
) -> Result<LeanEnvironment, IoError> {
    assemble_import(
        &plan.parts,
        plan.maps,
        imports,
        opts,
        trust_level,
        leak_env,
        load_exts,
        level,
        is_module,
        Some(&plan.from),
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

/// spec 011 FR31: what an extended import's extensions continue from: the base's extension states
/// and its number of modules (the first modules of the import).
pub(crate) struct ExtendBase {
    exts: LArray<Obj>,
    modules: usize,
}

/// spec 011 FR31: the state of the persistent extension `descr` (its index `idx`, its imported
/// entries `s`) continued from the base's, for an extension whose import is a fold over its
/// entries (`scoped_env_extension::add_imported_continued`); `None` for the others.
fn continued_state(
    from: &ExtendBase,
    descr: &Ext,
    idx: usize,
    s: &PersistentEnvExtensionState<Obj, Obj>,
    ctx: &lean_types::lean::environment::Context,
) -> Option<Result<Obj, IoError>> {
    use lean_types::lean::environment::PersistentEnvExtensionStateApi as _;
    let base = crate::env::lazy_import::force(idx, from.exts.get(idx)?.clone());
    let base = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&base);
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
    let r = crate::env::scoped_env_extension::add_imported_continued(
        descr.name(),
        base.state(),
        &later,
        ctx,
    )?;
    Some(r.map(|state| {
        PersistentEnvExtensionState::<Obj, Obj>::mk(s.imported_entries().clone(), state).into_obj()
    }))
}

/// What `finalizeImport` reads of an import's modules, in its order: each module, its main data
/// (`level`'s), its IR data, and the exported modules' public data when the importer is a `module`.
struct ImportParts {
    modules: Vec<ImportedModule>,
    module_data: Vec<ModuleData>,
    ir_data: Vec<ModuleData>,
    public_data: Vec<ModuleData>,
}

/// The imported constant maps: `const2ModIdx`, the private constants, the public constants.
type ConstMaps = (
    ImportedConsts<ConstantInfo>,
    ImportedConsts<ConstantInfo>,
    ImportedConsts<Obj>,
);

/// The parts of the import `s` ([`ImportParts`]); an error for a module without its data file.
fn import_parts(
    s: &ImportState,
    is_module: bool,
    load_ir_sig: bool,
) -> Result<ImportParts, IoError> {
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
                    name_string(&mod_name(m))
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
                    name_string(&mod_name(m))
                )));
            }
        }
    }
    let is_exported = |m: &ImportedModule| m.to_effective_import().to_import().is_exported();
    let public_data: Vec<ModuleData> = if is_module {
        modules
            .iter()
            .filter(|m| is_exported(m))
            .filter_map(public_module)
            .collect()
    } else {
        Vec::new()
    };
    Ok(ImportParts {
        modules,
        module_data,
        ir_data,
        public_data,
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

/// The constants of an import (`finalizeImport`'s, Lean v4.37): `checkImportConflicts`, then the
/// modules' private trees merged lazily, a name several modules declare resolved by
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
    check_import_conflicts(s, imports, parts)?;
    let with_cache = |t: Obj| if leak_env { t } else { ct::with_cache(&t) };
    let private = with_cache(merge_resolved(&const_trees(&parts.module_data)));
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
        ImportedConsts::from_obj(private),
        ImportedConsts::from_obj(public),
        ImportedConsts::from_obj(extra),
    ))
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

/// `checkImportConflicts s imports modules moduleData` (Lean v4.37): an error for the first name
/// two imported modules declare in ways neither subsumes (`throwAlreadyImported`). A pair of
/// modules is exempt when one of the import's (first 64) direct imports loaded both modules' data,
/// at least at this import's levels, when it was compiled: its compilation checked them. Each
/// direct import's propagation of `importModulesFrom.go`'s levels is replayed bit-parallel over
/// one reverse pass of the topologically sorted modules: whether it loaded each module's data
/// (`needsData`) and at the `importAll` level (`allOf`).
fn check_import_conflicts(
    s: &ImportState,
    imports: &LArray<Import>,
    parts: &ImportParts,
) -> Result<(), IoError> {
    use crate::env::const_trie as ct;
    use slean_rt::containers::key::Key as _;
    let (modules, module_data) = (&parts.modules, &parts.module_data);
    let n = module_data.len();
    // `idxOf`: each module's index by name (the last of equal names, as `HashMap.insert`).
    let mut by_name: std::collections::HashMap<u64, Vec<usize>> = Default::default();
    for (i, m) in modules.iter().enumerate() {
        let name = m.to_effective_import().to_import().module().clone();
        by_name
            .entry(slean_rt::containers::const_trie::name_hash(name.obj()))
            .or_default()
            .push(i);
    }
    let idx_of = |name: &Name| -> Option<usize> {
        by_name
            .get(&slean_rt::containers::const_trie::name_hash(name.obj()))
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
    let covered: Vec<u64> = (0..n)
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
        .collect();
    let trees = const_trees(module_data);
    let dups = ct::collect_duplicates(&trees, &covered);
    if dups.is_empty() {
        return Ok(());
    }
    let first = ct::merge_module_trees_lazy(&trees, &ct::first_entry());
    let find = |n: &Name| {
        slean_rt::containers::const_trie::find_val(&first, n)
            .map(|c| ConstantInfo::cast_ref(c).clone())
    };
    for dup in &dups {
        let d = dup.ctor().expect("a Duplicate");
        let (name, entries) = (d.field(0), LArray::<Obj>::cast_ref(d.field(1)));
        let entries = entries.as_slice();
        let Some(e0) = entries.first() else {
            continue;
        };
        let e0 = e0.ctor().expect("a pair");
        let (mut winner, i0) = (e0.field(0).clone(), e0.field(1).clone());
        for e in &entries[1..] {
            let e = e.ctor().expect("a pair");
            let (c, i) = (e.field(0), e.field(1));
            if subsumes_info(
                &find,
                ConstantInfo::cast_ref(c),
                ConstantInfo::cast_ref(&winner),
            ) {
                winner = c.clone();
            } else if !subsumes_info(
                &find,
                ConstantInfo::cast_ref(&winner),
                ConstantInfo::cast_ref(c),
            ) {
                throw_already_imported(
                    s,
                    Nat::cast_ref(&i0),
                    Nat::cast_ref(i),
                    Name::cast_ref(name).clone(),
                )?;
            }
        }
    }
    Ok(())
}

/// spec 011 FR31: whether `base` extends to the import of `parts` ([`extend_import`]): its modules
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
            declined(format_args!("flags of {}", name_string(&walk)))
        } else {
            declined(format_args!(
                "{} where the import has {}",
                name_string(b.to_import().module()),
                name_string(&walk)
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
<<<<<<< branch
    Some(())
||||||| base
    let mut private_map = private.constants().map1().clone();
    let mut public_map = public.constants().map1().clone();
    let mut const2mod = private.const2_mod_idx().clone();
    // Each map as the cold import builds it, entry for entry and bucket for bucket (a fold over
    // one, `exact?`'s, visits its entries in that order): `base`'s has as many buckets as the cold
    // import gives a map of all the constants (`(n * 4 / 3).next_power_of_two()`), so that no
    // insert resizes it, and an insert puts its entry first in its bucket, as the cold map holds
    // each module's entries before the earlier modules'.
    let count = |ds: &mut dyn Iterator<Item = &ModuleData>| -> usize {
        ds.map(|d| d.const_names().len()).sum()
    };
    let num_private = count(&mut parts.module_data.iter());
    let num_extra: usize = parts
        .ir_data
        .iter()
        .map(|d| d.extra_const_names().len())
        .sum();
    let num_public = count(&mut parts.public_data.iter());
    let buckets = |n: usize| (n * 4 / 3).next_power_of_two();
    let same =
        |m: &Obj, n: usize| slean_rt::containers::hash_map::raw::num_buckets(m) == buckets(n);
    if !same(private_map.as_obj(), num_private)
        || !same(const2mod.as_obj(), num_private + num_extra)
        || (is_module && !same(public_map.as_obj(), num_public))
    {
        // A map of the whole import has more buckets than the base's (a base made for a smaller
        // import, its maps sized for it): inserting into the base's would lay entries out in
        // other buckets than the cold import's, so its maps are built as the cold import builds
        // them, the rest still extended (1,085 of 1,155 extensions on the Mathlib.Order cone
        // were declined for this, each importing cold)
        slean_base::logln!(
            "env-loader",
            "extend: the constant maps are built for {num_private} constants"
        );
        return Some(Extended::Rebuild);
    }
    for (j, (d, ir)) in parts
        .module_data
        .iter()
        .zip(&parts.ir_data)
        .enumerate()
        .skip(nb)
    {
        let idx = Nat::small(j);
        for (n, c) in d.const_names().iter().zip(d.constants().iter()) {
            // a constant an earlier module defines too, settled as the cold import settles it
            // (`finalizeImport`, slean-olean-abi's `resolve`): replaced by this copy when it
            // subsumes the first (`subsumesInfo`, reading the map as it stands), kept when the
            // first subsumes it, else the import's error, which the cold import reports (a
            // realized `congr_simp` or `_simp_N` lemma two modules hold was 40 declines a build)
            match private_map.get(n).cloned() {
                Some(prev) => {
                    if subsumes_info(&private_map, c.clone(), &prev) {
                        private_map = private_map.insert(n.clone(), c.clone());
                    } else if !subsumes_info(&private_map, prev, c) {
                        return declined(format_args!("{} defined twice", name_string(n)));
                    }
                }
                None => private_map = private_map.insert(n.clone(), c.clone()),
            }
            const2mod = const2mod.insert_if_new(n.clone(), idx.clone());
        }
        for n in ir.extra_const_names().iter() {
            const2mod = const2mod.insert_if_new(n.clone(), idx.clone());
        }
    }
    if is_module {
        let exported = |m: &&ImportedModule| m.to_effective_import().to_import().is_exported();
        for d in parts.modules[nb..]
            .iter()
            .filter(exported)
            .filter_map(public_module)
        {
            for (n, c) in d.const_names().iter().zip(d.constants().iter()) {
                // (the cold import's rule, without its error: the private map has it)
                match public_map.get(n).cloned() {
                    Some(prev) => {
                        if subsumes_info(&public_map, c.clone(), &prev) {
                            public_map = public_map.insert(n.clone(), c.clone());
                        }
                    }
                    None => public_map = public_map.insert(n.clone(), c.clone()),
                }
            }
        }
    }
    Some(Extended::Maps((const2mod, private_map, public_map)))
}

/// What [`extended_const_maps`] makes of a base's constant maps.
enum Extended {
    /// The base's maps with the other modules' constants.
    Maps(ConstMaps),
    /// The maps to build as the cold import builds them ([`cold_const_maps`]).
    Rebuild,
=======
    let mut private_map = private.constants_unrecorded().map1().clone();
    let mut public_map = public.constants_unrecorded().map1().clone();
    let mut const2mod = private.const2_mod_idx().clone();
    // Each map as the cold import builds it, entry for entry and bucket for bucket (a fold over
    // one, `exact?`'s, visits its entries in that order): `base`'s has as many buckets as the cold
    // import gives a map of all the constants (`(n * 4 / 3).next_power_of_two()`), so that no
    // insert resizes it, and an insert puts its entry first in its bucket, as the cold map holds
    // each module's entries before the earlier modules'.
    let count = |ds: &mut dyn Iterator<Item = &ModuleData>| -> usize {
        ds.map(|d| d.const_names().len()).sum()
    };
    let num_private = count(&mut parts.module_data.iter());
    let num_extra: usize = parts
        .ir_data
        .iter()
        .map(|d| d.extra_const_names().len())
        .sum();
    let num_public = count(&mut parts.public_data.iter());
    let buckets = |n: usize| (n * 4 / 3).next_power_of_two();
    let same =
        |m: &Obj, n: usize| slean_rt::containers::hash_map::raw::num_buckets(m) == buckets(n);
    if !same(private_map.as_obj(), num_private)
        || !same(const2mod.as_obj(), num_private + num_extra)
        || (is_module && !same(public_map.as_obj(), num_public))
    {
        // A map of the whole import has more buckets than the base's (a base made for a smaller
        // import, its maps sized for it): inserting into the base's would lay entries out in
        // other buckets than the cold import's, so its maps are built as the cold import builds
        // them, the rest still extended (1,085 of 1,155 extensions on the Mathlib.Order cone
        // were declined for this, each importing cold)
        slean_base::logln!(
            "env-loader",
            "extend: the constant maps are built for {num_private} constants"
        );
        return Some(Extended::Rebuild);
    }
    let mut taken = slean_olean_abi::import::taken_in(const2mod.as_obj().addr())
        .map_or_else(Vec::new, |t| t.to_vec());
    // `n`, module `j`'s at `at` among its constants or its IR's names, is another module's
    // ([`slean_olean_abi::import::Taken`]): `const2ModIdx` had it before
    let mut take = |const2mod: &HashMap<Name, Nat>, n: &Name, j: usize, ir: bool, at: usize| {
        let by = const2mod.get(n).and_then(|i| i.to_u64())? as usize;
        let constant_there = || {
            let there = parts.module_data.get(by).map(|d| d.const_names());
            there.is_some_and(|names| names.iter().any(|m| m == n))
        };
        if by != j && (ir || !constant_there()) {
            taken.push(slean_olean_abi::import::Taken {
                module: j as u32,
                ir,
                at: at as u32,
                by: by as u32,
            });
        }
        Some(())
    };
    for (j, (d, ir)) in parts
        .module_data
        .iter()
        .zip(&parts.ir_data)
        .enumerate()
        .skip(nb)
    {
        let idx = Nat::small(j);
        let mut names = const2mod.size();
        for (at, (n, c)) in d.const_names().iter().zip(d.constants().iter()).enumerate() {
            // a constant an earlier module defines too, settled as the cold import settles it
            // (`finalizeImport`, slean-olean-abi's `resolve`): replaced by this copy when it
            // subsumes the first (`subsumesInfo`, reading the map as it stands), kept when the
            // first subsumes it, else the import's error, which the cold import reports (a
            // realized `congr_simp` or `_simp_N` lemma two modules hold was 40 declines a build)
            match private_map.get(n).cloned() {
                Some(prev) => {
                    if subsumes_info(&private_map, c.clone(), &prev) {
                        private_map = private_map.insert(n.clone(), c.clone());
                    } else if !subsumes_info(&private_map, prev, c) {
                        return declined(format_args!("{} defined twice", name_string(n)));
                    }
                }
                None => private_map = private_map.insert(n.clone(), c.clone()),
            }
            const2mod = const2mod.insert_if_new(n.clone(), idx.clone());
            if const2mod.size() == names {
                take(&const2mod, n, j, false, at);
            }
            names = const2mod.size();
        }
        for (at, n) in ir.extra_const_names().iter().enumerate() {
            const2mod = const2mod.insert_if_new(n.clone(), idx.clone());
            if const2mod.size() == names {
                take(&const2mod, n, j, true, at);
            }
            names = const2mod.size();
        }
    }
    slean_olean_abi::import::note_taken(const2mod.as_obj().addr(), taken);
    if is_module {
        let exported = |m: &&ImportedModule| m.to_effective_import().to_import().is_exported();
        for d in parts.modules[nb..]
            .iter()
            .filter(exported)
            .filter_map(public_module)
        {
            for (n, c) in d.const_names().iter().zip(d.constants().iter()) {
                // (the cold import's rule, without its error: the private map has it)
                match public_map.get(n).cloned() {
                    Some(prev) => {
                        if subsumes_info(&public_map, c.clone(), &prev) {
                            public_map = public_map.insert(n.clone(), c.clone());
                        }
                    }
                    None => public_map = public_map.insert(n.clone(), c.clone()),
                }
            }
        }
    }
    Some(Extended::Maps((const2mod, private_map, public_map)))
}

/// What [`extended_const_maps`] makes of a base's constant maps.
enum Extended {
    /// The base's maps with the other modules' constants.
    Maps(ConstMaps),
    /// The maps to build as the cold import builds them ([`cold_const_maps`]).
    Rebuild,
>>>>>>> main
}

/// The rest of `finalizeImport`, from the import's parts and constant maps: the extensions' initial
/// states and imported entries, the environment, the extensions' finalization, the realization
/// context.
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
) -> Result<LeanEnvironment, IoError> {
    use lean_types::lean::const_map::{ConstMap, ConstMapApi as _};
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
    crate::compiler_ir::compiler::init_attr::note_native_imports(md_arr.as_obj());
    // its phases' times (`SLEAN_LOG=env-loader`)
    let t0 = std::time::Instant::now();
    let exts = crate::env::environment::env_ext_mk_initial_ext_states()?;
    let t_initial = t0.elapsed();
    let constants = |imported: ImportedConsts<ConstantInfo>| {
        ConstMap::mk(
            imported,
            PersistentHashMap::<Name, ConstantInfo>::empty().into_obj(),
        )
    };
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
    let mut regions: Vec<CompactedRegion> = Vec::new();
    for m in &modules {
        regions.extend(m.parts().iter().map(|p| p.snd().clone()));
    }
    for m in &modules {
        regions.extend(m.ir_parts().iter().map(|p| p.snd().clone()));
    }
    let header = |regions: LArray<CompactedRegion>| {
        lean_types::compat::env_header_mk(
            trust_level,
            Name::anonymous(),
            is_module,
            imports.clone(),
            regions,
            LArray::from_vec(effective.clone()),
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
        constants(public_imported),
        exts.clone(),
        exts.clone(),
        LArray::new(),
    );
    // The entries this pass cannot place, kept for the loop's later passes (see `unplaced`).
    let _unplaced = unplaced::record(&md_arr);
    let t_entries0 = t0.elapsed();
    let extensions = match from {
        Some(f) => set_imported_entries_from(exts.clone(), &md_arr, f)?,
        None => set_imported_entries(exts.clone(), md_arr.clone(), Nat::small(0))?,
    };
    let t_entries = t0.elapsed();
    let server_is_main = level != OLeanLevel::Server;
    let ir_base_exts = set_imported_ir_entries(exts.clone(), LArray::from_vec(ir_data))?;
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
        set_imported_entries(exts.clone(), LArray::from_vec(server_data), Nat::small(0))?
    };
    let private_base = base(
        constants(private_imported),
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
    let t_server = t0.elapsed();
    if load_exts {
        env = finalize_loop(md_arr, opts.clone(), 0, env, from)?;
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
    let r = fi_mk_ref(
        <lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj> as slean_rt::containers::TreeMapExt<Name, Obj>>::empty()
            .into_obj(),
    );
    crate::env::import_census::report(&env);
    let ctx = RealizationContext::mk(
        lean_types::init::core::NonScalar::from_obj(env.clone().into_obj()),
        opts,
        r,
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
    let profiler = {
        use lean_types::init::prelude::NameApi;
        let n = Name::str(Name::anonymous(), lean_obj::LString::new("profiler"));
        crate::data::data::options::get_bool(&opts, &n, false)
    };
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
                caps[3].clone(),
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
        for p in plugins.iter() {
            use lean_types::lean::setup::PluginApi as _;
            crate::env::load_dynlib::load_plugin(p.path().clone(), p.init_fn_q().clone())?;
        }
        let st = fi_mk_ref(
            lean_types::lean::environment::ImportState::mk(
                slean_rt::containers::HashMapExt::empty(),
                LArray::new(),
            )
            .into_obj(),
        );
        let st_ref = Ref::<Obj, ImportState>::from_obj(st);
        import_modules_core_own(
            &imports,
            level,
            arts,
            (level as u8) < (OLeanLevel::Private as u8),
            false,
            &st_ref,
        )?;
        // spec 017 FR54: every part is read: the packs opened for it are let go of (their memos
        // and mappings), the parts built from them kept for later imports of the process.
        crate::env::pack_read::release_open();
        let s = ImportState::from_obj(
            lean_types::externs::init::system::st::r_ref_get_(&st_ref).into_obj(),
        );
        finalize_import(
            &s,
            imports.clone(),
            opts,
            trust_level,
            leak_env,
            load_exts,
            level,
            level != OLeanLevel::Private,
            false,
        )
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
        Closure::cast_ref(&act).apply2(env.clone().into_obj(), Obj::boxed(0)),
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
    let ctx = lean_types::lean::environment::Context::mk(env.clone(), opts.clone());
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
    finalize_loop(mods, opts, i, env, None)
}

/// [`finalize_persistent_extensions_loop`], the extensions of an extended import (spec 011 FR31)
/// continuing from the base's states where their import is a fold (`continued_state`).
fn finalize_loop(
    mods: LArray<ModuleData>,
    opts: lean_types::lean::data::options::Options,
    i: usize,
    env: LeanEnvironment,
    from: Option<&ExtendBase>,
) -> Result<LeanEnvironment, IoError> {
    use lean_types::lean::environment::ContextApi;
    let mut env = env;
    let mut i = i;
    let init_attr = Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::new("Lean")),
        lean_obj::LString::new("regularInitAttr"),
    );
    // Parallel import (crate::env::parallel_import): the pure extensions' imported states,
    // computed on workers from the start, each taken at its extension's index below.
    // Lazy import (crate::env::lazy_import): the pure extensions' imported states computed on
    // first use instead (nothing left for the workers).
    let lazy = crate::env::lazy_import::mode();
    let mut prefetch = if i == 0 && lazy == crate::env::lazy_import::Mode::Off {
        let descrs = persistent_env_extensions();
        let ctx = lean_types::lean::environment::Context::mk(env.clone(), opts.clone());
        crate::env::parallel_import::start(&descrs, ctx.into_obj(), |j| {
            let d = descrs.get(j).expect("in range");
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
    loop {
        let descrs = persistent_env_extensions();
        if i >= descrs.len() {
            crate::compiler_ir::compiler::init_attr::run_left_initializers(&env, &opts)?;
            return Ok(env);
        }
        if outside(i) {
            i += 1;
            continue;
        }
        let descr = descrs.get(i).expect("checked in range").clone();
        let ext = descr.to_env_extension().clone();
        let e = EnvExtension::<Obj>::cast_ref(ext.as_obj());
        let s = fpe_get_state(e, &env);
        let s = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&s).clone();
        let prev_size = persistent_env_extensions().len();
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
        let lazy_state = (lazy != crate::env::lazy_import::Mode::Off
            && crate::env::parallel_import::is_pure(ext_idx))
        .then(|| {
            crate::env::lazy_import::lazy_state(
                ext_idx,
                descr.add_imported_fn().clone(),
                s.imported_entries().clone().into_obj(),
                ctx.clone().into_obj(),
            )
        })
        .flatten();
        let sequential = || {
            let whose = || format!("{}'s addImportedFn", name_string(descr.name()));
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
        let continued = from.and_then(|f| continued_state(f, &descr, ext_idx, &s, &ctx));
        let slot = match (continued, lazy_state) {
            (Some(r), _) => r?,
            (None, Some(thunk)) => {
                if lazy == crate::env::lazy_import::Mode::Check {
                    let eager = sequential().map_err(IoError::from_obj)?;
                    let eager = PersistentEnvExtensionState::<Obj, Obj>::mk(
                        s.imported_entries().clone(),
                        eager,
                    );
                    crate::env::lazy_import::check(
                        &name_string(descr.name()),
                        ext_idx,
                        &thunk,
                        eager.as_obj(),
                    );
                }
                thunk
            }
            (None, None) => {
                let r = match prefetch.as_mut() {
                    Some(p) => match p.take(i, &name_string(descr.name()), sequential) {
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
        }
        env = crate::env::environment::ensure_extensions_array_size(env)?;
        if persistent_env_extensions().len() > prev_size
            || crate::env::attributes::get_num_builtin_attributes_impl()? > prev_attr_size
        {
            // the step imported a user-defined extension (the `init` attribute's): its imported
            // entries, then the attributes' environment
            let kenv = env.base().private().clone();
            let exts = set_imported_entries(
                kenv.extensions().clone(),
                mods.clone(),
                lean_obj::Nat::small(prev_size),
            )?;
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

/// v4.37's `throwAlreadyImported s prevModIdx modIdx cname`: the import of the `modIdx`-th module
/// fails, the environment already holding `cname` from the `prevModIdx`-th (found by
/// `checkImportConflicts`, which replaced `const2ModIdx`).
pub fn throw_already_imported_v4_37(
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

/// spec 017 FR27: the cached hash (`Name.hash`) of each declaration's name in `entries`, a
/// module's IR entries of `declMapExt` (`Lean.IR.Decl`s sorted by `Name.quickLt`, so by name hash
/// first), in order: from the summary of the IR file the array is mapped from, made and recorded
/// the first time a file's are asked for. slean-ir searches the hashes, then compares the names of
/// equal hash only, rather than reading a declaration and its name at each step of a binary search
/// (each in a page of its own: 70% of an `import Mathlib` image hit's `.ir` pages). `None` for an
/// array not mapped from an IR file at its base address (the caller searches as before).
pub fn ir_decl_hashes(entries: &LArray<Obj>) -> Option<std::sync::Arc<[u64]>> {
    use slean_rt::containers::Key as _;
    // By the array's address and its file's identity (a region released and another file mapped
    // there since has other declarations).
    type Cache = slean_leanobj::fx::FxHashMap<
        usize,
        (slean_olean::archive::FileId, Option<std::sync::Arc<[u64]>>),
    >;
    static CACHE: crate::sync::OnceLock<crate::sync::Mutex<Cache>> = crate::sync::OnceLock::new();
    let at = entries.as_obj().addr();
    let (path, id) = slean_olean::archive::ir_region_of(at)?;
    let cache = CACHE.get_or_init(Default::default);
    if let Some((known, h)) = cache.lock().unwrap().get(&at)
        && *known == id
    {
        return h.clone();
    }
    let found = (|| {
        let recorded = slean_olean::summary::lookup_ir(&path, &id).filter(|ir| ir.at == at as u64);
        let hashes = match recorded {
            Some(ir) => ir.hashes,
            None => {
                // Each `Decl`'s name is its first field (`fdecl f …`, `extern f …`).
                let hashes: Option<Box<[u64]>> = entries
                    .iter()
                    .map(|d| match lean_obj::graph::node(d) {
                        lean_obj::graph::Node::Ctor { fields, .. } => {
                            fields.first().map(|n| Name::cast_ref(n).key_hash())
                        }
                        _ => None,
                    })
                    .collect();
                let hashes = hashes?;
                slean_olean::summary::note_ir(
                    &path,
                    &id,
                    slean_olean::summary::IrDecls {
                        at: at as u64,
                        hashes: hashes.clone(),
                    },
                );
                slean_olean::summary::flush();
                hashes
            }
        };
        Some(std::sync::Arc::<[u64]>::from(hashes))
    })();
    cache.lock().unwrap().insert(at, (id, found.clone()));
    found
}

fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}
