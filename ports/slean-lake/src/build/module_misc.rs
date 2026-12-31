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

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `Lean.Internal.hasLLVMBackend ()`.
fn has_llvm() -> bool {
    lean_types::externs::init::meta::defs::has_llvm_backend(Obj::boxed(0))
}

use crate::util::io::on_disk as exists;

/// `Lake.Module.checkArtifactsExist self isModule skipIR`: whether every artifact the build
/// produces is on disk (the IR and C ones only unless `skipIR`).
#[lean_obj::lean_export("Lake.Module.checkArtifactsExist", world, boxed)]
pub fn check_artifacts_exist(m: Obj, is_module: bool, skip_ir: bool) -> bool {
    // spec 017 FR45: a module held natively has its parts in its `.slean` (or a store).
    if let Some((held, _)) = crate::build::native_slean::held(&m) {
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
    if !exists(&md::olean_file(m.clone())) || !exists(&md::ilean_file(m.clone())) {
        return false;
    }
    if has_llvm() && !exists(&md::module_bc_file(m.clone())) {
        return false;
    }
    if is_module
        && (!exists(&md::olean_server_file(m.clone()))
            || !exists(&md::olean_private_file(m.clone())))
    {
        return false;
    }
    if !skip_ir {
        if !exists(&md::c_file(m.clone())) {
            return false;
        }
        if is_module && (!exists(&md::ir_sig_file(m.clone())) || !exists(&md::ir_file(m.clone()))) {
            return false;
        }
    }
    regions_validate(&m, is_module, skip_ir)
}

/// spec 017 FR22: whether the module's region files validate as `lean` will read them when it
/// imports the module (its `.olean` parts, and its `.ir` parts when they are built). A module
/// whose files do not (corrupted, or from an untrusted source) counts as unbuilt: Lake rebuilds
/// it from its source instead of handing its files to an import that would refuse them. (Another
/// `lean`'s files, spec 031 FR130, are of its own release, and it reads them.)
fn regions_validate(m: &Obj, is_module: bool, skip_ir: bool) -> bool {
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
    if !skip_ir && is_module {
        let ir = [s(md::ir_sig_file(m.clone())), s(md::ir_file(m.clone()))];
        let refs: Vec<&str> = ir.iter().map(String::as_str).collect();
        return slean_olean_abi::reader::parts_validate(&refs).is_ok();
    }
    true
}

/// `Lake.Module.checkExists self isModule skipIR`: its `.ltar`, else every artifact.
#[lean_obj::lean_export("Lake.Module.checkExists", world, boxed)]
pub fn check_exists(m: Obj, is_module: bool, skip_ir: bool) -> bool {
    exists(&md::module_ltar_file(m.clone())) || check_artifacts_exist(m, is_module, skip_ir)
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

fn artifacts_m_time(m: &Obj, is_module: bool, skip_ir: bool) -> Result<SystemTime, IoError> {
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
    if has_llvm() {
        t = later(t, mtime(md::module_bc_file(m.clone()))?);
    }
    if is_module {
        t = later(mtime(md::olean_server_file(m.clone()))?, t);
        t = later(mtime(md::olean_private_file(m.clone()))?, t);
    }
    if !skip_ir {
        t = later(t, mtime(md::c_file(m.clone()))?);
        if is_module {
            t = later(mtime(md::ir_sig_file(m.clone()))?, t);
            t = later(mtime(md::ir_file(m.clone()))?, t);
        }
    }
    Ok(t)
}

/// `Lake.Module.getMTime self isModule skipIR`: the latest of the artifacts' times, else the
/// `.ltar`'s (the first error stands when there is no `.ltar` either).
#[lean_obj::lean_export("Lake.Module.getMTime", io, boxed)]
pub fn get_m_time(m: Obj, is_module: bool, skip_ir: bool) -> Result<SystemTime, IoError> {
    match artifacts_m_time(&m, is_module, skip_ir) {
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

/// `try x catch e => error s!"{msg}: {e}" finally f` (`IO`'s `tryFinally`): `f` runs either way,
/// and its error, if any, wins over `x`'s.
fn wrap_finally(
    r: Result<(), IoError>,
    msg: &str,
    f: impl FnOnce() -> Result<(), IoError>,
) -> Result<(), IoError> {
    let r = wrap(r, msg);
    f()?;
    r
}

/// `Lake.Module.clearIROutputArtifacts`: the `.ltar`, `.ir.sig`, `.ir` and `.c` removed; v4.37
/// then (`finally`) clears their hashes (`clearIROutputHashes`), ordered as in
/// `clearOutputArtifacts`.
#[lean_obj::lean_export("Lake.Module.clearIROutputArtifacts", io, boxed)]
pub fn clear_ir_output_artifacts(m: Obj) -> Result<(), IoError> {
    let files = [
        md::module_ltar_file(m.clone()),
        md::ir_sig_file(m.clone()),
        md::ir_file(m.clone()),
        md::c_file(m.clone()),
    ];
    wrap_finally(
        remove_all(&files),
        "failed to remove IR output artifacts",
        || clear_ir_output_hashes(m),
    )
}

fn clear_hashes(files: Vec<FilePath>) -> Result<(), IoError> {
    clear_hashes_of(files, true)
}

/// As [`clear_hashes`], but for a module that was never built (`built_before` false) a `.hash`
/// file whose name no filesystem takes is one that isn't there. Stock Lake clears those hashes
/// before it makes the module's directories, so on a first build the missing directory answers
/// first and a module with 237 characters in its name builds; here the job has made the
/// directories before the module's turn (spec 031 FR66), a sibling module may have made the
/// shared one in any case, and the same removal would fail on the name alone. Once the module
/// has been built the error is stock Lake's own, which refuses to rebuild such a module, and it
/// stays.
fn clear_hashes_of(files: Vec<FilePath>, built_before: bool) -> Result<(), IoError> {
    use lean_types::init::system::file_path::FilePathApi as _;
    for f in files {
        let long = std::path::Path::new(f.to_string().as_str())
            .file_name()
            .is_some_and(|n| n.len() + ".hash".len() > 255);
        if long && !built_before {
            continue;
        }
        crate::build::common::clear_file_hash(f)?;
    }
    Ok(())
}

/// The outputs but the `.ltar`: the oleans, ilean, IR, C and bitcode.
fn core_outputs(m: &Obj) -> Vec<FilePath> {
    vec![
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

/// The files that a build of the module `m` by stock Lake makes, but for its records.
pub(crate) fn all_outputs(m: &Obj) -> Vec<FilePath> {
    let mut files = vec![md::module_ltar_file(m.clone())];
    files.extend(core_outputs(m));
    files
}

/// `Lake.Module.clearOutputHashesCore` (new in v4.37): every output's `.hash` file removed but the
/// `.ltar`'s.
#[lean_obj::lean_export("Lake.Module.clearOutputHashesCore", io, boxed)]
pub fn clear_output_hashes_core(m: Obj) -> Result<(), IoError> {
    wrap(
        clear_hashes(core_outputs(&m)),
        "failed to remove output hashes",
    )
}

/// `Lake.Module.clearOutputHashes`: every output's `.hash` file removed, the `.ltar`'s first
/// (v4.37: its own error, "failed to remove ltar hash"), then the rest (`clearOutputHashesCore`).
#[lean_obj::lean_export("Lake.Module.clearOutputHashes", io, boxed)]
pub fn clear_output_hashes(m: Obj) -> Result<(), IoError> {
    clear_output_hashes_of(m, true)
}

/// As [`clear_output_hashes`], for the build of a module that may never have been built (see
/// [`clear_hashes_of`]).
pub(crate) fn clear_output_hashes_of(m: Obj, built_before: bool) -> Result<(), IoError> {
    wrap(
        clear_hashes_of(vec![md::module_ltar_file(m.clone())], built_before),
        "failed to remove ltar hash",
    )?;
    wrap(
        clear_hashes_of(core_outputs(&m), built_before),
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

/// The outputs' `.hash` files removed, where they are files: what a pack says that's there by now is another build's (spec 017 FR77). (`built_before` as for [`clear_hashes_of`].)
pub(crate) fn clear_hash_files(m: &Obj, built_before: bool) -> Result<(), IoError> {
    use lean_types::init::system::file_path::FilePathApi as _;
    let clear = |file: FilePath| {
        let hash = crate::build::common::hash_file(&file);
        let is_long = std::path::Path::new(hash.to_string().as_str())
            .file_name()
            .is_some_and(|name| name.len() > 255);
        match is_long && !built_before {
            true => Ok(()),
            false => crate::util::io::remove_file_if_exists(&hash),
        }
    };
    // (v4.37: the ltar's first, with an error of its own, as in [`clear_output_hashes`])
    let ltar = clear(md::module_ltar_file(m.clone()));
    wrap(ltar, "failed to remove ltar hash")?;
    wrap(
        core_outputs(m).into_iter().try_for_each(clear),
        "failed to remove output hashes",
    )
}

/// `Lake.Module.clearIROutputHashes`: the IR outputs' `.hash` files removed.
#[lean_obj::lean_export("Lake.Module.clearIROutputHashes", io, boxed)]
pub fn clear_ir_output_hashes(m: Obj) -> Result<(), IoError> {
    let files = vec![
        md::module_ltar_file(m.clone()),
        md::ir_sig_file(m.clone()),
        md::ir_file(m.clone()),
        md::c_file(m),
    ];
    wrap(clear_hashes(files), "failed to remove IR output hashes")
}

/// `Lake.Module.cacheOutputHashes`: a `.hash` file for every output that exists.
#[lean_obj::lean_export("Lake.Module.cacheOutputHashes", io, boxed)]
pub fn cache_output_hashes(m: Obj) -> Result<(), IoError> {
    let r = (|| {
        for f in all_outputs(&m) {
            crate::build::common::cache_file_hash_if_exists(f, false)?;
        }
        Ok(())
    })();
    wrap(r, "failed to save output hashes")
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
        opt_with_mtime(c.field(6), &t),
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
        nil("imports (leanir)".into()),
        nil(format!("{name} transitive imports (leanir)")),
    ];
    Obj::new_ctor(0, fields, 0).finish()
}

/// `_private.Lake.Build.Module.0.Lake.Package.discriminant self`: the pretty name, with
/// `@<version>` unless the version is `0.0.0`.
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Package.discriminant")]
pub fn discriminant(pkg: Obj) -> LString {
    let pretty = crate::config::package::pretty_name(pkg.clone());
    let version = field(field(&pkg, 6), 17);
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

/// `_private.Lake.Build.Module.0.Lake.ModuleMetaExportInfo.disambiguationHash self nonModule
/// imp`: the transitive and artifact traces' hashes mixed for the kind of import. The info
/// extends its `ModuleExportInfo` (field 0: `srcTrace`, `arts`, `artsTrace`, `transTrace`) with
/// `metaArtsTrace` (1), `irSigArtsTrace`, `allArts`, `allArtsTrace` (4), `metaTransTrace` (5),
/// `allTransTrace` (6), `legacyTransTrace` (7) and `irSigTransTrace`; an `Import` holds its module,
/// then the bytes `importAll`, `isExported` and `isMeta`.
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.ModuleMetaExportInfo.disambiguationHash",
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
    let base = field(info, 0);
    let mix = crate::build::trace::mix;
    if non_module {
        mix(h(7), h(4))
    } else if import_all {
        mix(h(6), h(4))
    } else if is_meta {
        mix(h(5), h(1))
    } else {
        mix(trace_hash(field(base, 3)), trace_hash(field(base, 2)))
    }
}

/// `_private.Lake.Build.Module.0.Lake.ModuleImportInfo.addImport info nonModule imp expInfo`:
/// the import's artifacts in `directArts` (its full artifacts for a non-module importer or
/// `import all`; never demoting an `import all`) and its traces mixed into the importer's. A
/// `ModuleImportInfo` holds `directArts`, `trace`, `transTrace`, `metaTransTrace`,
/// `allTransTrace`, `legacyTransTrace`, `irSigTrace` and `irSigTransTrace`.
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.ModuleImportInfo.addImport", boxed)]
pub fn add_import(
    info: Obj,
    non_module: bool,
    imp: lean_types::lean::setup::Import,
    exp: Obj,
) -> Obj {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt;
    // The fields moved out of an exclusive `info` (cloned out of a shared one), as Lean's compiled
    // `addImport` reuses them: a trace mixed into is then exclusive and its `inputs` grow in place
    // (cloned, every push copied the whole array: a fold over a module's imports was quadratic).
    let mut info = info;
    let mut f: [Obj; 8] = {
        let mut m = info.make_mut().expect("a ModuleImportInfo");
        std::array::from_fn(|i| m.take(i))
    };
    drop(info);
    let take = |o: &mut Obj| std::mem::replace(o, Obj::boxed(0));
    let ic = imp.as_obj().ctor().expect("an Import");
    let module = Name::cast_ref(ic.field(0)).clone();
    let (import_all, is_exported, is_meta) = (ic.u8(0) != 0, ic.u8(1) != 0, ic.u8(2) != 0);
    let e = |i: usize| field(&exp, i).clone();
    let base = |i: usize| field(field(&exp, 0), i).clone();
    let mix = crate::build::trace::build_trace_mix;
    let wo = crate::build::trace::without_inputs;
    let cmp = slean_rt::containers::name::quick_cmp;
    let dir = || TreeMap::<Name, Obj>::from_obj(f[0].clone());
    if non_module || import_all {
        f[0] = TreeMap::<Name, Obj>::from_obj(take(&mut f[0]))
            .insert(cmp, module.clone(), e(3))
            .into_obj();
        let trans = if non_module { e(7) } else { e(6) };
        f[1] = mix(mix(take(&mut f[1]), trans), wo(e(4)));
    } else {
        if !dir().contains(cmp, &module) {
            f[0] = TreeMap::<Name, Obj>::from_obj(take(&mut f[0]))
                .insert(cmp, module.clone(), base(1))
                .into_obj();
        }
        f[1] = if is_meta {
            mix(mix(take(&mut f[1]), e(5)), wo(e(1)))
        } else {
            mix(mix(take(&mut f[1]), base(3)), wo(base(2)))
        };
    }
    f[5] = wo(mix(mix(take(&mut f[5]), e(7)), wo(e(4))));
    f[4] = if import_all {
        wo(mix(mix(take(&mut f[4]), e(6)), wo(e(4))))
    } else if is_meta {
        wo(mix(mix(take(&mut f[4]), e(5)), wo(e(1))))
    } else {
        wo(mix(mix(take(&mut f[4]), base(3)), wo(base(2))))
    };
    f[3] = wo(mix(mix(take(&mut f[3]), e(5)), wo(e(1))));
    f[6] = if non_module || import_all {
        mix(mix(take(&mut f[6]), e(6)), wo(e(4)))
    } else {
        mix(mix(take(&mut f[6]), e(8)), wo(e(2)))
    };
    if is_exported {
        f[2] = if is_meta {
            wo(mix(mix(take(&mut f[2]), e(5)), wo(e(1))))
        } else {
            wo(mix(mix(take(&mut f[2]), base(3)), wo(base(2))))
        };
        f[7] = wo(mix(mix(take(&mut f[7]), e(8)), wo(e(2))));
    }
    Obj::new_ctor(0, f, 0).finish()
}

/// spec 031 FR138: `info` with `its`, the trace of files that an import reads and nothing builds, in each of its traces.
pub(crate) fn add_files(info: Obj, its: Obj) -> Obj {
    let mix = crate::build::trace::build_trace_mix;
    let wo = crate::build::trace::without_inputs;
    let mut info = info;
    let mut m = info.make_mut().expect("a ModuleImportInfo");
    for i in 1..8 {
        let t = mix(m.take(i), its.clone());
        // (as [`add_import`] keeps them)
        m.set(i, if matches!(i, 1 | 6) { t } else { wo(t) });
    }
    info
}

/// `Lake.Module.clearOutputArtifacts mod`: every output file removed (the archive, oleans,
/// ilean, IR, C and bitcode), else "failed to remove output artifacts: <error>"; v4.37 then
/// (`finally`) clears their hashes (`clearOutputHashes`), after the artifacts so that a racing
/// process does not recreate them in between. Also the module's own `.slean`, which a native build
/// writes in place of its `.olean` files (spec 017 FR45): a rebuild that fails leaves none, as
/// Lake's leaves no `.olean` (tests/pkg/ver_clash kept phase 1's `.slean` of a module whose
/// phase-2 rebuild failed); nor its version in its package's pack to be read again (spec 017
/// DEC-12).
#[lean_obj::lean_export("Lake.Module.clearOutputArtifacts", io, boxed)]
pub fn clear_output_artifacts(m: Obj) -> Result<(), IoError> {
    clear_output_artifacts_of(m, true)
}

/// As [`clear_output_artifacts`], for the build of a module that may never have been built (see
/// [`clear_hashes_of`]).
pub(crate) fn clear_output_artifacts_of(m: Obj, built_before: bool) -> Result<(), IoError> {
    let mut files = all_outputs(&m);
    files.push(crate::build::native_slean::output_file(&md::olean_file(
        m.clone(),
    )));
    crate::build::native_slean::let_go(&m);
    let cleared = remove_all(&files).and_then(|()| {
        crate::build::native_slean::hide(&m)
            .map_err(|e| IoError::user_error(LString::new(&format!("{e}"))))
    });
    wrap_finally(cleared, "failed to remove output artifacts", || {
        clear_output_hashes_of(m, built_before)
    })
}
