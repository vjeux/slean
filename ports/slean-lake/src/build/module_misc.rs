//! Parts of Lake's `Lake.Build.Module` (`src/lake/Lake/Build/Module.lean`) outside its fetch
//! functions: a module's artifact checks and modification time, the maintenance of its output
//! hashes, its output artifacts' times and Lean artifact paths, the empty import info, the meta
//! export info's disambiguation hash and the package discriminant. The `FetchM`/`JobM` build
//! functions, facet configurations and the import-info insertion stay compiled.
//!
//! A `ModuleOutputArtifacts` holds `olean`, `oleanServer?`, `oleanPrivate?`, `ilean`, `irSig?`,
//! `ir?`, `c?`, `bc?` and `ltar?` (fields 0–8), then the byte `isModule`; an `Artifact` holds
//! its description, path, name and modification time (field 3). A `ModuleArtifacts` (Lean's
//! `Lean.ModuleArtifacts`) holds nine optional paths: `lean?`, `olean?`, `oleanServer?`,
//! `oleanPrivate?`, `ilean?`, `irSig?`, `ir?`, `c?`, `bc?`.

use crate::config::module as md;
use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io::SystemTime;
use lean_types::init::system::io_error::{Error as IoError, ErrorApi, ErrorView as IoErrorView};
use slean_base::part::Part;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `Lean.Internal.hasLLVMBackend ()`.
fn has_llvm() -> bool {
    lean_types::externs::init::meta::defs::has_llvm_backend(Obj::boxed(0))
}

use crate::util::io::on_disk as exists;

/// `Lake.Module.checkArtifactsExist self isModule`: whether every artifact the build produces is
/// on disk.
#[lean_obj::lean_export("Lake.Module.checkArtifactsExist", world, boxed)]
pub fn check_artifacts_exist(m: Obj, is_module: bool) -> bool {
    // spec 017 FR45: a module held natively has its parts in its `.slean` (or a store).
    if let Some((held, _)) = crate::build::native_slean::held(&m) {
        // spec 017 FR46: `leanir`'s files, of a module whose code generation is postponed
        // (`module_imports::native_artifacts_in`): its `.slean` has no IR.
        let postponed = || {
            // (of its own pack the parts are asked and no hash, which a trace would name: `--rehash` may write others there)
            if let slean_pack::held::Held::Own(own) = &held {
                return is_module && crate::build::module_imports::code_apart(own);
            }
            // (which parts it has is asked here: no trace names it by this)
            let names = crate::build::native_slean::Names::default();
            let parts = crate::build::native_slean::part_hashes(&names, &m, &held, true);
            is_module && parts.is_ok_and(|p| !p.contains_key(&Part::IrSig))
        };
        let of_leanir = [md::ir_sig_file, md::ir_file, md::c_file];
        if of_leanir.iter().any(|f| !exists(&f(m.clone()))) && postponed() {
            return false;
        }
        // spec 017 FR74: its own file, which was damaged, is built again, as an `.olean` is that doesn't validate.
        if matches!(&held, slean_pack::held::Held::Own(own) if !slean_pack::install::is_whole(own))
        {
            return false;
        }
        // spec 031 FR118: its `.ilean` a pack may hold.
        let ilean = md::ilean_file(m.clone());
        let ilean_held = || {
            use lean_types::init::system::file_path::FilePathApi as _;
            slean_pack::ilean::held(std::path::Path::new(ilean.to_string().as_str()))
        };
        // spec 017 FR63: and no C, written only when a target compiles it.
        return exists(&ilean) || ilean_held();
    }
    if !exists(&md::olean_file(m.clone()))
        || !exists(&md::ilean_file(m.clone()))
        || !exists(&md::c_file(m.clone()))
    {
        return false;
    }
    if has_llvm() && !exists(&md::module_bc_file(m.clone())) {
        return false;
    }
    if is_module
        && (!exists(&md::olean_server_file(m.clone()))
            || !exists(&md::olean_private_file(m.clone()))
            || !exists(&md::ir_sig_file(m.clone()))
            || !exists(&md::ir_file(m.clone())))
    {
        return false;
    }
    regions_validate(&m, is_module)
}

/// spec 017 FR22: whether the module's region files validate as `lean` will read them when it
/// imports the module (its `.olean` parts, and its `.ir` parts when they are built). A module
/// whose files do not (corrupted, or from an untrusted source) counts as unbuilt: Lake rebuilds
/// it from its source instead of handing its files to an import that would refuse them. (Another
/// `lean`'s files, spec 031 FR130, are of its own release, and it reads them.)
fn regions_validate(m: &Obj, is_module: bool) -> bool {
    if !crate::build::native_slean::own_lean() {
        return true;
    }
    use lean_types::init::system::file_path::FilePathApi;
    let s = |p: FilePath| p.to_string().as_str().to_string();
    let mut olean = vec![s(md::olean_file(m.clone()))];
    if is_module {
        olean.push(s(md::olean_server_file(m.clone())));
        olean.push(s(md::olean_private_file(m.clone())));
    }
    let refs: Vec<&str> = olean.iter().map(String::as_str).collect();
    if slean_olean_abi::reader::parts_validate(&refs).is_err() {
        return false;
    }
    if is_module {
        let ir = [s(md::ir_sig_file(m.clone())), s(md::ir_file(m.clone()))];
        let refs: Vec<&str> = ir.iter().map(String::as_str).collect();
        return slean_olean_abi::reader::parts_validate(&refs).is_ok();
    }
    true
}

/// `Lake.Module.checkExists self isModule`: its `.ltar`, else every artifact.
#[lean_obj::lean_export("Lake.Module.checkExists", world, boxed)]
pub fn check_exists(m: Obj, is_module: bool) -> bool {
    exists(&md::module_ltar_file(m.clone())) || check_artifacts_exist(m, is_module)
}

fn mtime(p: FilePath) -> Result<SystemTime, IoError> {
    crate::build::trace::get_file_m_time(&p)
}

/// `max a b` of modification times (`maxOfLe`: `b` unless `b < a`).
fn later(a: SystemTime, b: SystemTime) -> SystemTime {
    use lean_types::init::system::io::SystemTimeApi;
    if a.sec().cmp(b.sec()).then(a.nsec().cmp(&b.nsec())).is_le() {
        b
    } else {
        a
    }
}

fn artifacts_m_time(m: &Obj, is_module: bool) -> Result<SystemTime, IoError> {
    // spec 017 FR45: a module held natively: its `.slean` (or store) and `.ilean`; no C, which
    // only a target that compiles it writes (spec 017 FR63).
    if let Some((held, _)) = crate::build::native_slean::held(m) {
        return Ok(later(
            mtime(md::ilean_file(m.clone()))?,
            mtime(crate::build::native_slean::held_file(&held))?,
        ));
    }
    let olean = mtime(md::olean_file(m.clone()))?;
    let mut t = later(mtime(md::ilean_file(m.clone()))?, olean);
    t = later(t, mtime(md::c_file(m.clone()))?);
    if has_llvm() {
        t = later(t, mtime(md::module_bc_file(m.clone()))?);
    }
    if is_module {
        t = later(mtime(md::olean_server_file(m.clone()))?, t);
        t = later(mtime(md::olean_private_file(m.clone()))?, t);
        t = later(mtime(md::ir_sig_file(m.clone()))?, t);
        t = later(mtime(md::ir_file(m.clone()))?, t);
    }
    Ok(t)
}

/// `Lake.Module.getMTime self isModule`: the latest of the artifacts' times, else the `.ltar`'s
/// (the first error stands when there is no `.ltar` either).
#[lean_obj::lean_export("Lake.Module.getMTime", io, boxed)]
pub fn get_m_time(m: Obj, is_module: bool) -> Result<SystemTime, IoError> {
    match artifacts_m_time(&m, is_module) {
        Ok(t) => Ok(t),
        Err(e) => match mtime(md::module_ltar_file(m)) {
            Ok(t) => Ok(t),
            Err(e2) if matches!(e2.view(), IoErrorView::NoFileOrDirectory { .. }) => Err(e),
            Err(e2) => Err(e2),
        },
    }
}

/// `try … catch e => error s!"{msg}: {e}"`.
fn wrap(r: Result<(), IoError>, msg: &str) -> Result<(), IoError> {
    r.map_err(|e| {
        let e = slean_init::system::init::system::io_error::to_string(e);
        IoError::user_error(LString::new(&format!("{msg}: {}", e.as_str())))
    })
}

fn remove_all(files: &[FilePath]) -> Result<(), IoError> {
    for f in files {
        crate::util::io::remove_file_if_exists(f)?;
    }
    Ok(())
}

fn clear_hashes(files: Vec<FilePath>) -> Result<(), IoError> {
    for f in files {
        crate::build::common::clear_file_hash(f)?;
    }
    Ok(())
}

/// The files that a build of the module `m` by stock Lake makes, but for its records.
pub(crate) fn all_outputs(m: &Obj) -> Vec<FilePath> {
    vec![
        md::module_ltar_file(m.clone()),
        md::olean_file(m.clone()),
        md::olean_server_file(m.clone()),
        md::olean_private_file(m.clone()),
        md::ilean_file(m.clone()),
        md::ir_sig_file(m.clone()),
        md::ir_file(m.clone()),
        md::c_file(m.clone()),
        md::module_bc_file(m.clone()),
    ]
}

/// `Lake.Module.clearOutputHashes`: every output's `.hash` file removed.
#[lean_obj::lean_export("Lake.Module.clearOutputHashes", io, boxed)]
pub fn clear_output_hashes(m: Obj) -> Result<(), IoError> {
    wrap(
        clear_hashes(all_outputs(&m)),
        "failed to remove output hashes",
    )
}

/// The files removed that a build by stock Lake would have left of the module: [`clear_output_artifacts`] without the module's own `.slean`.
pub(crate) fn clear_output_files(m: &Obj) -> Result<(), IoError> {
    remove_all(&all_outputs(m))
}

/// What there is of the module `m` goes, but where its trace, which would be at `trace`, says something that `stays` takes ([`crate::build::native_slean::goes`]); else
/// "failed to remove output artifacts: <error>".
pub(crate) fn clear_old_artifacts(
    m: &Obj,
    trace: &std::path::Path,
    stays: impl Fn(&str, slean_base::file::Place) -> bool,
) -> Result<crate::build::native_slean::Went, IoError> {
    let mut went = None;
    let cleared = crate::build::native_slean::goes(m, trace, stays).map(|is| went = Some(is));
    wrap(cleared, "failed to remove output artifacts").map(|()| went.expect("it went well"))
}

/// The outputs' `.hash` files removed, where they are files: what a pack says that's there by now is another build's (spec 017 FR77).
pub(crate) fn clear_hash_files(m: &Obj) -> Result<(), IoError> {
    let clear = |file: FilePath| {
        crate::util::io::remove_file_if_exists(&crate::build::common::hash_file(&file))
    };
    wrap(
        all_outputs(m).into_iter().try_for_each(clear),
        "failed to remove output hashes",
    )
}

/// The `.hash` files of a module's outputs as they are now, with their modification times.
pub(crate) struct KeptHashes(Vec<(std::path::PathBuf, slean_pack::lake_traces::Record)>);

impl KeptHashes {
    /// Those of `m`: of the parts its pack holds (spec 017 FR45), its pack's records (FR60), or Lake's files.
    pub(crate) fn of(m: &Obj) -> KeptHashes {
        use lean_types::init::system::file_path::FilePathApi as _;
        let written = |f: &std::path::Path| {
            let at = slean_base::file::written(&crate::plan::obs::metadata(f).ok()?).ok()?;
            Some(slean_base::file::time_of(at))
        };
        let read = |f: FilePath| {
            let f = std::path::PathBuf::from(f.to_string().as_str());
            let at = std::path::PathBuf::from(format!("{}.hash", f.display()));
            let part = || {
                let (pack, hash) = slean_pack::adapter::held_hash_file(&f)?;
                let (data, mtime) = (format!("{hash:016x}").into_bytes(), written(&pack)?);
                Some(slean_pack::lake_traces::Record { data, mtime })
            };
            let file = || {
                let (data, mtime) = (crate::plan::obs::read(&at).ok()?, written(&at)?);
                Some(slean_pack::lake_traces::Record { data, mtime })
            };
            let kept = part()
                .or_else(|| slean_pack::lake_traces::get(&at))
                .or_else(file)?;
            Some((at, kept))
        };
        KeptHashes(all_outputs(m).into_iter().filter_map(read).collect())
    }

    /// Puts back those that are gone, as Lake's files. `buildLean` removes a module's hashes once `lean` has
    /// built it (from v4.36.0 on before that), so a failed build leaves the last one's; in native mode they went
    /// with the `.slean` that held them.
    pub(crate) fn put_back(self) {
        for (at, kept) in self.0 {
            if crate::plan::obs::is_file(&at) {
                continue;
            }
            crate::plan::obs::mutate("write", &at);
            let (s, ns) = kept.mtime;
            let written =
                std::time::UNIX_EPOCH + std::time::Duration::new(u64::try_from(s).unwrap_or(0), ns);
            // (a hash that is missing is computed when it is asked for)
            let _ = std::fs::write(&at, &kept.data).and_then(|()| {
                std::fs::File::options()
                    .write(true)
                    .open(&at)?
                    .set_modified(written)
            });
        }
    }
}

/// `Lake.Module.cacheOutputHashes`: a `.hash` file for every output.
#[lean_obj::lean_export("Lake.Module.cacheOutputHashes", io, boxed)]
pub fn cache_output_hashes(m: Obj) -> Result<(), IoError> {
    let cache = |f: FilePath| crate::build::common::cache_file_hash(f, false);
    let cache_if = |f: FilePath| -> Result<(), IoError> {
        if exists(&f) {
            cache(f)?;
        }
        Ok(())
    };
    cache_if(md::module_ltar_file(m.clone()))?;
    cache(md::olean_file(m.clone()))?;
    cache_if(md::olean_server_file(m.clone()))?;
    cache_if(md::olean_private_file(m.clone()))?;
    cache(md::ilean_file(m.clone()))?;
    cache_if(md::ir_sig_file(m.clone()))?;
    cache_if(md::ir_file(m.clone()))?;
    cache(md::c_file(m.clone()))?;
    if has_llvm() {
        cache(md::module_bc_file(m))?;
    }
    Ok(())
}

/// An `Artifact` with its modification time replaced.
fn with_mtime(art: &Obj, t: &SystemTime) -> Obj {
    let c = art.ctor().expect("an Artifact");
    Obj::new_ctor(
        0,
        [
            c.field(0).clone(),
            c.field(1).clone(),
            c.field(2).clone(),
            t.as_obj().clone(),
        ],
        0,
    )
    .finish()
}

fn opt_with_mtime(art: &Obj, t: &SystemTime) -> Obj {
    match LOption::<Obj>::cast_ref(art).get() {
        Some(a) => LOption::some(with_mtime(a, t)).into_obj(),
        None => art.clone(),
    }
}

/// `_private.Lake.Build.Module.0.Lake.ModuleOutputArtifacts.setMTime self mtime`: every artifact
/// but the `.ltar` at that time.
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.ModuleOutputArtifacts.setMTime")]
pub fn set_m_time(arts: Obj, t: SystemTime) -> Obj {
    let c = arts.ctor().expect("a ModuleOutputArtifacts");
    let fields = [
        with_mtime(c.field(0), &t),
        opt_with_mtime(c.field(1), &t),
        opt_with_mtime(c.field(2), &t),
        with_mtime(c.field(3), &t),
        opt_with_mtime(c.field(4), &t),
        opt_with_mtime(c.field(5), &t),
        with_mtime(c.field(6), &t),
        opt_with_mtime(c.field(7), &t),
        c.field(8).clone(),
    ];
    Obj::new_ctor(0, fields, 1).u8(0, c.u8(0)).finish()
}

/// `_private.Lake.Build.Module.0.Lake.Module.mkArtifacts mod srcFile isModule`: the paths Lean
/// writes the module's artifacts to.
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Module.mkArtifacts", boxed)]
pub fn mk_artifacts(m: Obj, src: FilePath, is_module: bool) -> Obj {
    let some = |p: FilePath| LOption::some(p).into_obj();
    let when = |b: bool, p: FilePath| {
        if b {
            some(p)
        } else {
            LOption::<FilePath>::none().into_obj()
        }
    };
    let fields = [
        some(src),
        some(md::olean_file(m.clone())),
        when(is_module, md::olean_server_file(m.clone())),
        when(is_module, md::olean_private_file(m.clone())),
        some(md::ilean_file(m.clone())),
        when(is_module, md::ir_sig_file(m.clone())),
        when(is_module, md::ir_file(m.clone())),
        some(md::c_file(m.clone())),
        when(has_llvm(), md::module_bc_file(m)),
    ];
    Obj::new_ctor(0, fields, 0).finish()
}

/// `_private.Lake.Build.Module.0.Lake.ModuleImportInfo.nil modName`: no direct artifacts and
/// empty traces captioned after the module.
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.ModuleImportInfo.nil")]
pub fn import_info_nil(n: Name) -> Obj {
    let name = LString::new(&n.to_string());
    let name = name.as_str();
    let nil = |s: String| crate::build::trace::build_trace_nil(LString::new(&s));
    let fields = [
        crate::util::name::name_map_empty(),
        nil("imports".into()),
        nil(format!("{name} transitive imports (public)")),
        nil(format!("{name} transitive imports (meta)")),
        nil(format!("{name} transitive imports (all)")),
        nil(format!("{name} transitive imports (legacy)")),
    ];
    Obj::new_ctor(0, fields, 0).finish()
}

/// `_private.Lake.Build.Module.0.Lake.Package.discriminant self`: the pretty name, with
/// `@<version>` unless the version is `0.0.0`.
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Package.discriminant")]
pub fn discriminant(pkg: Obj) -> LString {
    let pretty = crate::config::package::pretty_name(pkg.clone());
    let version = field(field(&pkg, 6), 16);
    let shown = crate::util::version::std_ver_to_string(version.clone());
    if is_default_std_ver(version) {
        pretty
    } else {
        LString::new(&format!("{}@{}", pretty.as_str(), shown.as_str()))
    }
}

/// `ver == {}` for a `StdVer` (its core and special descriptor fields): `0.0.0` without a
/// descriptor.
fn is_default_std_ver(v: &Obj) -> bool {
    let core = field(v, 0);
    let zero = |i: usize| lean_obj::Nat::cast_ref(field(core, i)).is_zero();
    zero(0) && zero(1) && zero(2) && LString::cast_ref(field(v, 1)).as_str().is_empty()
}

/// A `BuildTrace`'s hash.
fn trace_hash(t: &Obj) -> u64 {
    crate::build::trace::fields(t).3
}

/// `_private.Lake.Build.Module.0.Lake.ModuleExportInfo.disambiguationHash self nonModule imp`:
/// the transitive and artifact traces' hashes mixed for the kind of import. `ModuleExportInfo`
/// holds `[srcTrace(0), arts(1), artsTrace(2), metaArtsTrace(3), allArts(4), allArtsTrace(5),
/// transTrace(6), metaTransTrace(7), allTransTrace(8), legacyTransTrace(9)]`; an `Import` holds
/// its module, then the bytes `importAll`, `isExported` and `isMeta`.
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.ModuleExportInfo.disambiguationHash",
    boxed
)]
pub fn disambiguation_hash(
    info: &Obj,
    non_module: bool,
    imp: &lean_types::lean::setup::Import,
) -> u64 {
    let c = imp.as_obj().ctor().expect("an Import");
    let (import_all, is_meta) = (c.u8(0) != 0, c.u8(2) != 0);
    let h = |i: usize| trace_hash(field(info, i));
    let mix = crate::build::trace::mix;
    if non_module {
        mix(h(9), h(5))
    } else if import_all {
        mix(h(8), h(5))
    } else if is_meta {
        mix(h(7), h(3))
    } else {
        mix(h(6), h(2))
    }
}

/// `_private.Lake.Build.Module.0.Lake.ModuleImportInfo.addImport info nonModule imp expInfo`:
/// the import's artifacts in `directArts` (its full artifacts for a non-module importer or
/// `import all`; never demoting an `import all`) and its traces mixed into the importer's. A
/// `ModuleImportInfo` holds `[directArts(0), trace(1), transTrace(2), metaTransTrace(3),
/// allTransTrace(4), legacyTransTrace(5)]`.
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.ModuleImportInfo.addImport", boxed)]
pub fn add_import(
    info: Obj,
    non_module: bool,
    imp: lean_types::lean::setup::Import,
    exp: Obj,
) -> Obj {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt;
    let mut info = info;
    let mut f: [Obj; 6] = {
        let mut m = info.make_mut().expect("a ModuleImportInfo");
        std::array::from_fn(|i| m.take(i))
    };
    drop(info);
    let take = |o: &mut Obj| std::mem::replace(o, Obj::boxed(0));
    let ic = imp.as_obj().ctor().expect("an Import");
    let module = Name::cast_ref(ic.field(0)).clone();
    let (import_all, is_exported, is_meta) = (ic.u8(0) != 0, ic.u8(1) != 0, ic.u8(2) != 0);
    let e = |i: usize| field(&exp, i).clone();
    let mix = crate::build::trace::build_trace_mix;
    let wo = crate::build::trace::without_inputs;
    let cmp = slean_rt::containers::name::quick_cmp;
    let dir = || TreeMap::<Name, Obj>::from_obj(f[0].clone());
    if non_module || import_all {
        f[0] = TreeMap::<Name, Obj>::from_obj(take(&mut f[0]))
            .insert(cmp, module.clone(), e(4))
            .into_obj();
        let trans = if non_module { e(9) } else { e(8) };
        f[1] = mix(mix(take(&mut f[1]), trans), wo(e(5)));
    } else {
        if !dir().contains(cmp, &module) {
            f[0] = TreeMap::<Name, Obj>::from_obj(take(&mut f[0]))
                .insert(cmp, module.clone(), e(1))
                .into_obj();
        }
        f[1] = if is_meta {
            mix(mix(take(&mut f[1]), e(7)), wo(e(3)))
        } else {
            mix(mix(take(&mut f[1]), e(6)), wo(e(2)))
        };
    }
    f[5] = wo(mix(mix(take(&mut f[5]), e(9)), wo(e(5))));
    f[4] = if import_all {
        wo(mix(mix(take(&mut f[4]), e(8)), wo(e(5))))
    } else if is_meta {
        wo(mix(mix(take(&mut f[4]), e(7)), wo(e(3))))
    } else {
        wo(mix(mix(take(&mut f[4]), e(6)), wo(e(2))))
    };
    f[3] = wo(mix(mix(take(&mut f[3]), e(7)), wo(e(3))));
    if is_exported {
        f[2] = if is_meta {
            wo(mix(mix(take(&mut f[2]), e(7)), wo(e(3))))
        } else {
            wo(mix(mix(take(&mut f[2]), e(6)), wo(e(2))))
        };
    }
    Obj::new_ctor(0, f, 0).finish()
}

/// spec 031 FR138: `info` with `its`, the trace of files that an import reads and nothing builds, in each of its traces.
pub(crate) fn add_files(info: Obj, its: Obj) -> Obj {
    let mix = crate::build::trace::build_trace_mix;
    let wo = crate::build::trace::without_inputs;
    let mut info = info;
    let mut m = info.make_mut().expect("a ModuleImportInfo");
    for i in 1..6 {
        let t = mix(m.take(i), its.clone());
        // (as [`add_import`] keeps them)
        m.set(i, if i == 1 { t } else { wo(t) });
    }
    info
}

/// `Lake.Module.clearOutputArtifacts mod`: every output file removed (the archive, oleans,
/// ilean, IR, C and bitcode), else "failed to remove output artifacts: <error>". Also the module's
/// own `.slean`, which a native build writes in place of its `.olean` files (spec 017 FR45): a
/// rebuild that fails leaves none, as Lake's leaves no `.olean` (tests/pkg/ver_clash kept phase 1's
/// `.slean` of a module whose phase-2 rebuild failed); nor its version in its package's pack to be
/// read again (spec 017 DEC-12).
#[lean_obj::lean_export("Lake.Module.clearOutputArtifacts", io, boxed)]
pub fn clear_output_artifacts(m: Obj) -> Result<(), IoError> {
    let mut files = all_outputs(&m);
    files.push(crate::build::native_slean::output_file(&md::olean_file(
        m.clone(),
    )));
    crate::build::native_slean::let_go(&m);
    let cleared = remove_all(&files).and_then(|()| {
        crate::build::native_slean::hide(&m)
            .map_err(|e| IoError::user_error(LString::new(&format!("{e}"))))
    });
    wrap(cleared, "failed to remove output artifacts")
}
