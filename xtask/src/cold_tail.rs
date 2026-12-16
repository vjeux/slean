//! `cargo xtask cold-tail` (spec 002 FR30, DEC-15): Init's and Std's modules compiled from their IR
//! by slean's own AOT backend (spec 015 FR18's shim compiler), into one archive,
//! `<out>/lib/libInitStdIR.a`, which `cargo xtask slean --cold-tail` links in place of the C
//! archives `libInit.a`, `libStd.a` and `libInitStdOriginals.a`: Lean's own code, and no C.
//!
//! Every module is compiled whole, with the C archives' symbols: a module no Rust port replaces
//! under its own names; a ported module (stdlib's `orig/<Module>.objcopy` and `.syms` list the
//! symbols Rust defines) with each such definition named `slean_lean_<symbol>` (its initializer
//! `slean_lean_initialize_<Module>`), the forwarders' and the port's initializer's target, while
//! the module's own references keep `<symbol>` and bind to Rust's, as the C original's weak alias
//! does (spec 002 DEC-8). Functions get sections of their own. The archive is rebuilt only when
//! the compiler, a module's IR or a rename changed (`<out>/cold-tail/key`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::util::{self, Args};

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["out", "jobs", "ar", "packages", "ir-from"])?;
    args.check(&["out", "jobs", "ar", "packages", "ir-from", "trace"])?;
    let root = util::repo_root();
    let out = args
        .value("out")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean"));
    let ar = args.value("ar").unwrap_or("ar").to_string();
    let pkgs = packages(args.value("packages"));
    // Standalone, the swapped modules are those with files in `orig/` (stdlib's build passes its own).
    let trace = args.has("trace");
    let archive = build(
        &out,
        &ir_source(args.value("ir-from").map(Path::new), &pkgs)?,
        &pkgs,
        None,
        None,
        trace,
        &ar,
        util::jobs(&args),
    )?;
    eprintln!("cold-tail: {}", archive.display());
    Ok(())
}

/// spec 002 FR30: the modules of `pkgs` (Init, Std, ...) a library built by slean holds in `dir` as
/// `.slean` files: its own files and its store's modules.
pub fn slean_modules(dir: &Path, pkgs: &[String]) -> Vec<String> {
    let in_pkgs = |m: &str| {
        pkgs.iter().any(|p| {
            m == p
                || m.strip_prefix(p.as_str())
                    .is_some_and(|r| r.starts_with('.'))
        })
    };
    let mut out: BTreeSet<String> = slean_db::native::store_modules(&dir.to_string_lossy())
        .into_iter()
        .filter(|m| in_pkgs(m))
        .collect();
    for pkg in pkgs {
        if dir.join(format!("{pkg}.slean")).is_file() {
            out.insert(pkg.to_string());
        }
        let mut files = vec![];
        util::walk(&dir.join(pkg), &mut files);
        for f in files {
            let Ok(rel) = f.strip_prefix(dir) else {
                continue;
            };
            if let Some(m) = rel.to_string_lossy().strip_suffix(".slean") {
                out.insert(m.replace(['/', '\\'], "."));
            }
        }
    }
    out.into_iter().collect()
}

/// spec 002 FR30: the directory of IR the archive is compiled from: the release's `lib/lean`, or
/// with `ir_from` the IR of the library built by slean there (`xtask bootstrap`'s B1), written out
/// of its `.slean` files.
pub fn ir_source(ir_from: Option<&Path>, pkgs: &[String]) -> Result<PathBuf, String> {
    let Some(dir) = ir_from else {
        return lib_lean();
    };
    let mods = slean_modules(dir, pkgs);
    if mods.is_empty() {
        return Err(format!(
            "cold-tail: {}: no {} module in a .slean",
            dir.display(),
            pkgs.join(", ")
        ));
    }
    slean_ir::jit::shim::slean_ir_dir(&[dir.to_path_buf()], &mods)
}

/// The tools' drivers, each a module of its own defining `main`: compiled from their IR as drivers,
/// never as members of a package's archive (spec 002 FR30).
pub const DRIVERS: [&str; 3] = ["LakeMain", "LeanChecker", "LeanExport"];

/// The stock toolchain's `lib/lean`, whose IR the archive is compiled from (`LEAN_SYSROOT`, else
/// the default Lean version's elan toolchain).
pub fn lib_lean() -> Result<PathBuf, String> {
    let sysroot = std::env::var_os("LEAN_SYSROOT")
        .map(PathBuf::from)
        .or_else(|| {
            let home = PathBuf::from(std::env::var_os("HOME")?);
            Some(home.join(".elan/toolchains/leanprover--lean4---v4.36.0"))
        })
        .ok_or("cold-tail: no LEAN_SYSROOT and no HOME")?;
    let lib = sysroot.join("lib").join("lean");
    if !lib.join("Init.ir").is_file() {
        return Err(format!("cold-tail: {}: no Init.ir", lib.display()));
    }
    Ok(lib)
}

/// The packages compiled from IR: a comma-separated list (`--packages Init,Std,Lake`), else Init and
/// Std (spec 002 FR30's archive; Lake's modules can follow its ports out of the link).
pub fn packages(list: Option<&str>) -> Vec<String> {
    list.unwrap_or("Init,Std")
        .split(',')
        .map(|p| p.trim().to_string())
        .filter(|p| !p.is_empty())
        .collect()
}

/// The modules of `pkgs` whose IR `lib_lean` holds (`<Pkg>` and `<Pkg>.*`): those their C archives
/// hold.
pub fn package_modules(lib_lean: &Path, pkgs: &[String]) -> Vec<String> {
    let mut out = BTreeSet::new();
    for pkg in pkgs {
        // A tool's driver (`LeanExport`'s, which defines `main`) is no member of its package's
        // archive: stdlib links it as a driver (spec 002 FR30).
        if lib_lean.join(format!("{pkg}.ir")).is_file() && !DRIVERS.contains(&pkg.as_str()) {
            out.insert(pkg.to_string());
        }
        let mut files = vec![];
        util::walk(&lib_lean.join(pkg), &mut files);
        for f in files {
            let Ok(rel) = f.strip_prefix(lib_lean) else {
                continue;
            };
            let s = rel.to_string_lossy();
            if let Some(m) = s.strip_suffix(".ir") {
                out.insert(m.replace(['/', '\\'], "."));
            }
        }
    }
    out.into_iter().collect()
}

/// The symbols a ported module's original defines as `slean_lean_<symbol>`: those stdlib's
/// objcopy options weaken (functions and zero-initialized data, aliased) and its `.syms` map
/// renames (initialized data), by module (spec 002 DEC-8).
pub fn renames(
    orig: &Path,
    modules: &[String],
    ported: Option<&BTreeSet<&str>>,
) -> BTreeMap<String, BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    for m in modules {
        // Only the modules swapped in this build: a module swapped once and no longer leaves its
        // files in `orig/`, and its definitions must keep their own names.
        if ported.is_some_and(|p| !p.contains(m.as_str())) {
            continue;
        }
        let mut map = BTreeMap::new();
        if let Ok(text) = std::fs::read_to_string(orig.join(format!("{m}.objcopy"))) {
            for w in text.split_whitespace() {
                if let Some(s) = w.strip_prefix("--weaken-symbol=") {
                    map.insert(s.to_string(), format!("slean_lean_{s}"));
                }
            }
        }
        if let Ok(text) = std::fs::read_to_string(orig.join(format!("{m}.syms"))) {
            for line in text.lines() {
                if let Some((from, to)) = line.split_once(' ') {
                    map.insert(from.to_string(), to.to_string());
                }
            }
        }
        if !map.is_empty() {
            out.insert(m.clone(), map);
        }
    }
    out
}

/// spec 002 FR30: the renames of the modules `infos` computed from their IR, no C object: for each
/// module, the symbols its object code defines ([`slean_ir::jit::aot::module_symbols`]) that Rust
/// defines (`replaced`), each named `slean_lean_<symbol>`. A module with none is not swapped.
pub fn renames_from_ir(
    env: &slean_ir::fileenv::FileEnv,
    infos: &[Arc<slean_ir::fileenv::ModuleInfo>],
    replaced: &BTreeSet<String>,
) -> BTreeMap<String, BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    for info in infos {
        let map: BTreeMap<String, String> = slean_ir::jit::aot::module_symbols(env, info)
            .into_iter()
            .filter(|s| replaced.contains(s))
            .map(|s| {
                let to = format!("slean_lean_{s}");
                (s, to)
            })
            .collect();
        if !map.is_empty() {
            out.insert(info.name.to_string(), map);
        }
    }
    out
}

/// How the IR's renames compare with the C originals': agreeing, or the symbols only one renames
/// (the first few, by module).
pub fn compare_renames(
    c: &BTreeMap<String, BTreeMap<String, String>>,
    ir: &BTreeMap<String, BTreeMap<String, String>>,
) -> String {
    let flat =
        |m: &BTreeMap<String, BTreeMap<String, String>>| -> BTreeSet<(String, String, String)> {
            m.iter()
                .flat_map(|(module, map)| {
                    map.iter()
                        .map(move |(a, b)| (module.clone(), a.clone(), b.clone()))
                })
                .collect()
        };
    let (c, ir) = (flat(c), flat(ir));
    let only_c: Vec<String> = c
        .difference(&ir)
        .take(8)
        .map(|(m, a, _)| format!("{m}:{a}"))
        .collect();
    let only_ir: Vec<String> = ir
        .difference(&c)
        .take(8)
        .map(|(m, a, _)| format!("{m}:{a}"))
        .collect();
    if only_c.is_empty() && only_ir.is_empty() {
        format!(
            "renames from the IR agree with the C originals' ({} symbols)",
            c.len()
        )
    } else {
        format!(
            "renames from the IR differ from the C originals': {} only from C (e.g. {}), {} only from the IR (e.g. {})",
            c.difference(&ir).count(),
            only_c.join(" "),
            ir.difference(&c).count(),
            only_ir.join(" ")
        )
    }
}

/// The code-generation passes `SLEAN_OFF` switches off for the archive's compiler (spec 015 FR23-FR27),
/// as `-off=<pass>` items: part of the compiler's key, so that an archive compiled with all of them
/// is never reused for a build that switches one off, nor the other way round.
pub fn codegen_off() -> String {
    CODEGEN_PASSES
        .iter()
        .filter(|p| slean_config::env::off(p))
        .map(|p| format!(" -off={p}"))
        .collect()
}

/// The passes of slean-ir's object code that `SLEAN_OFF` can switch off.
const CODEGEN_PASSES: [&str; 5] = [
    "aot-inline",
    "aot-scalar-replace",
    "aot-stack-alloc",
    "apply-n-direct",
    "int-inline",
];

/// What the archive depends on: the compiler, every module's IR and the renames.
pub fn cache_key(
    compiler: &str,
    irs: &[(String, Vec<u8>)],
    renamed: &BTreeMap<String, BTreeMap<String, String>>,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"slean cold-tail 1\0");
    h.update(compiler.as_bytes());
    h.update(b"\0");
    for (m, ir) in irs {
        h.update(m.as_bytes());
        h.update(b"\0");
        h.update(blake3::hash(ir).as_bytes());
    }
    for (m, map) in renamed {
        h.update(m.as_bytes());
        for (a, b) in map {
            h.update(b"\0");
            h.update(a.as_bytes());
            h.update(b" ");
            h.update(b.as_bytes());
        }
        h.update(b"\n");
    }
    h.finalize().to_hex().to_string()
}

/// The IR archive of `pkgs` (`lib<Pkg><Pkg>...IR.a`: `libInitStdIR.a` for Init and Std).
pub fn archive_name(pkgs: &[String]) -> String {
    format!("lib{}IR.a", pkgs.concat())
}

/// Builds `<out>/lib/<archive_name>` from `lib_lean`'s IR of `pkgs` unless it is current; its path.
pub fn build(
    out: &Path,
    lib_lean: &Path,
    pkgs: &[String],
    ported: Option<&BTreeSet<&str>>,
    replaced: Option<&BTreeSet<String>>,
    trace: bool,
    ar: &str,
    jobs: usize,
) -> Result<PathBuf, String> {
    let modules = package_modules(lib_lean, pkgs);
    if modules.is_empty() {
        return Err(format!(
            "cold-tail: no Init or Std IR in {}",
            lib_lean.display()
        ));
    }
    let name = pkgs.concat();
    let (objs, key) = compile_modules(
        out, lib_lean, &name, &modules, ported, replaced, trace, jobs,
    )?;
    let dir = out.join("cold-tail").join(&name);
    let archive = out.join("lib").join(archive_name(pkgs));
    // Current when made from these objects: the archive's key is theirs.
    let archive_key = dir.join("archive-key");
    if archive.is_file() && std::fs::read_to_string(&archive_key).is_ok_and(|k| k.trim() == key) {
        return Ok(archive);
    }
    // The members in a response file: a thousand paths overflow no command line.
    let rsp = dir.join("members.rsp");
    let list: String = objs
        .iter()
        .map(|o| format!("\"{}\"\n", o.display()))
        .collect();
    std::fs::write(&rsp, list).map_err(|e| format!("{}: {e}", rsp.display()))?;
    let tmp = archive.with_extension("a.tmp");
    let _ = std::fs::remove_file(&tmp);
    if let Some(parent) = archive.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    let st = std::process::Command::new(ar)
        .arg("rcs")
        .arg(&tmp)
        .arg(format!("@{}", rsp.display()))
        .status()
        .map_err(|e| format!("{ar}: {e}"))?;
    if !st.success() {
        return Err(format!("cold-tail: {ar} failed ({st})"));
    }
    std::fs::rename(&tmp, &archive).map_err(|e| format!("{}: {e}", archive.display()))?;
    std::fs::write(&archive_key, format!("{key}\n"))
        .map_err(|e| format!("{}: {e}", archive_key.display()))?;
    Ok(archive)
}

/// The file holding module `m`'s IR in `lib_lean`: its `.ir`, else (a non-module file, such as the
/// `leanchecker` and `leanexport` drivers) its `.olean`.
pub fn ir_file(lib_lean: &Path, m: &str) -> PathBuf {
    let stem = lib_lean.join(m.replace('.', "/"));
    let ir = stem.with_extension("ir");
    if ir.is_file() {
        return ir;
    }
    let olean = stem.with_extension("olean");
    if olean.is_file() { olean } else { ir }
}

/// spec 002 FR30: the object code of `modules`, compiled from `lib_lean`'s IR by slean's AOT backend,
/// one object per module in `<out>/cold-tail/<name>/o`, unless current: the objects (in `modules`'
/// order) and their key, which covers the compiler, the IRs and the renames' inputs. A swapped
/// module's definitions of the symbols Rust defines are named `slean_lean_<symbol>`: from the IR
/// with Rust's symbols at hand (`replaced`), else from the C originals' `orig/` files.
#[allow(clippy::too_many_arguments)]
pub fn compile_modules(
    out: &Path,
    lib_lean: &Path,
    name: &str,
    modules: &[String],
    ported: Option<&BTreeSet<&str>>,
    replaced: Option<&BTreeSet<String>>,
    trace: bool,
    jobs: usize,
) -> Result<(Vec<PathBuf>, String), String> {
    // The C originals' renames: the archive's when Rust's symbols are not at hand (`xtask cold-tail`
    // alone), and the check of the IR's while C originals are still made.
    let from_orig = renames(&out.join("lib").join("orig"), modules, ported);
    let mut irs = vec![];
    for m in modules {
        let p = ir_file(lib_lean, m);
        irs.push((
            m.clone(),
            std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?,
        ));
    }
    // A traced archive (each function records its first run) is another archive, and so is one
    // compiled with a code-generation pass switched off.
    let compiler = format!(
        "{}{}{} +native",
        slean_ir::jit::aot::compiler_key(),
        if trace { "+trace" } else { "" },
        codegen_off()
    );
    // With Rust's symbols at hand the renames are the IR's, a function of the IR and of `replaced`,
    // which the key covers in their place (so a cache hit opens no IR).
    let key_renames = match replaced {
        Some(r) => BTreeMap::from([(
            "\0replaced".to_string(),
            r.iter().map(|s| (s.clone(), String::new())).collect(),
        )]),
        None => from_orig.clone(),
    };
    let key = cache_key(&compiler, &irs, &key_renames);
    drop(irs);
    let dir = out.join("cold-tail").join(name);
    let objs_dir = dir.join("o");
    let key_file = dir.join("key");
    let objs: Vec<PathBuf> = modules
        .iter()
        .map(|m| objs_dir.join(format!("{m}.o")))
        .collect();
    if std::fs::read_to_string(&key_file).is_ok_and(|k| k.trim() == key)
        && objs.iter().all(|o| o.is_file())
    {
        return Ok((objs, key));
    }
    // This process only compiles: no Lean code runs here (slean-ir's heartbeat bookkeeping).
    slean_ir::abi::set_compile_only();
    slean_ir::jit::aot::set_trace_entries(trace);
    let started = std::time::Instant::now();
    let names: Vec<slean_ir::Name> = modules
        .iter()
        .map(|m| slean_ir::Name::from_dotted(m))
        .collect();
    let env = slean_ir::fileenv::FileEnv::open_modules(&names, &[lib_lean.to_path_buf()])?;
    let wanted: BTreeSet<&str> = modules.iter().map(String::as_str).collect();
    let infos: Vec<Arc<slean_ir::fileenv::ModuleInfo>> = env
        .module_infos()
        .into_iter()
        .filter(|m| wanted.contains(m.name.to_string().as_str()))
        .map(Arc::new)
        .collect();
    // spec 002 FR30: the renames as the IR gives them (no C object): the symbols each module's object
    // code defines that Rust defines. Checked against the C originals' while those are made.
    let renamed = match replaced {
        Some(replaced) => {
            let from_ir = renames_from_ir(&env, &infos, replaced);
            if !from_orig.is_empty() {
                eprintln!("cold-tail: {}", compare_renames(&from_orig, &from_ir));
            }
            from_ir
        }
        None => from_orig,
    };
    let opts = slean_ir::jit::aot::CompileOptions {
        renamed: renamed
            .iter()
            .map(|(m, map)| {
                let map: HashMap<String, String> =
                    map.iter().map(|(a, b)| (a.clone(), b.clone())).collect();
                (slean_ir::Name::from_dotted(m), map)
            })
            .collect(),
        function_sections: true,
        // The reference runs Lean's own code natively: no interpreter heartbeats (spec 002 FR30).
        native: true,
    };
    let _ = std::fs::remove_dir_all(&objs_dir);
    let _ = std::fs::remove_file(&key_file);
    let (_, stats) =
        slean_ir::jit::aot::compile_modules_with(Arc::new(env), &infos, &objs_dir, jobs, &opts)?;
    if let Some(o) = objs.iter().find(|o| !o.is_file()) {
        return Err(format!("cold-tail: {} was not compiled", o.display()));
    }
    std::fs::write(&key_file, format!("{key}\n"))
        .map_err(|e| format!("{}: {e}", key_file.display()))?;
    eprintln!(
        "cold-tail: {} modules ({} renamed), {} functions, {} constants in {:.1}s",
        infos.len(),
        renamed.len(),
        stats.functions,
        stats.constants,
        started.elapsed().as_secs_f64()
    );
    Ok((objs, key))
}

/// spec 002 FR30: `link-args.txt` with the C archives of `pkgs` (`lib<Pkg>.a` and the originals,
/// `lib<Pkg>Originals.a` or Init's and Std's `libInitStdOriginals.a`) replaced by `archive`, in the
/// first one's place.
pub fn replace_archives(link_args: &str, archive: &Path, pkgs: &[String]) -> String {
    let mut c: Vec<String> = vec![];
    for p in pkgs {
        c.push(format!("/lib{p}.a"));
        c.push(format!("/lib{p}Originals.a"));
        if p == "Init" || p == "Std" {
            c.push("/libInitStdOriginals.a".to_string());
        }
    }
    let mut out = vec![];
    let mut placed = false;
    for line in link_args.lines() {
        let is_c = c.iter().any(|l| line.ends_with(l.as_str()));
        if is_c {
            if !placed {
                out.push(archive.display().to_string());
                placed = true;
            }
            continue;
        }
        out.push(line.to_string());
    }
    out.join("\n") + "\n"
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR30: a package's modules are those its IR files name, `<Pkg>` and `<Pkg>.*`, but a
    /// tool's driver of the package's name (`LeanExport.lean`, defining `main`), which stdlib links
    /// as a driver: in the package's archive too, its initializer would be defined twice.
    #[test]
    fn a_driver_is_no_member_of_its_package() {
        let lib = std::env::temp_dir().join(format!("slean-ct-drivers-{}", std::process::id()));
        for f in [
            "Init.ir",
            "Init/Core.ir",
            "LeanExport.ir",
            "LeanExport/Parse.ir",
        ] {
            std::fs::create_dir_all(lib.join(f).parent().unwrap()).unwrap();
            std::fs::write(lib.join(f), b"").unwrap();
        }
        let pkgs = |v: &[&str]| -> Vec<String> { v.iter().map(|s| s.to_string()).collect() };
        assert_eq!(
            package_modules(&lib, &pkgs(&["Init"])),
            ["Init", "Init.Core"]
        );
        assert_eq!(
            package_modules(&lib, &pkgs(&["LeanExport"])),
            ["LeanExport.Parse"]
        );
        let _ = std::fs::remove_dir_all(&lib);
    }

    /// spec 002 FR30: a ported module's symbols Rust defines (stdlib's weakened functions and
    /// renamed data) are defined as `slean_lean_<symbol>`; a module without a port renames
    /// nothing.
    #[test]
    fn forwarder_targets_are_named_slean_lean() {
        let d = std::env::temp_dir().join(format!("slean-cold-tail-orig-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        std::fs::write(
            d.join("Std.P.objcopy"),
            "--redefine-syms=/x/Std.P.syms\n--weaken-symbol=initialize_Std_P\n--add-symbol=slean_lean_initialize_Std_P=.text.initialize_Std_P:0x0,global,function\n--weaken-symbol=l_Std_P_f\n",
        )
        .unwrap();
        std::fs::write(d.join("Std.P.syms"), "l_Std_P_c slean_lean_l_Std_P_c\n").unwrap();
        let r = renames(&d, &["Std.P".into(), "Std.Q".into()], None);
        assert_eq!(r.len(), 1);
        let p = &r["Std.P"];
        assert_eq!(p["initialize_Std_P"], "slean_lean_initialize_Std_P");
        assert_eq!(p["l_Std_P_f"], "slean_lean_l_Std_P_f");
        assert_eq!(p["l_Std_P_c"], "slean_lean_l_Std_P_c");
        assert_eq!(p.len(), 3);
        // spec 002 FR30: stdlib's build passes the modules it swaps now; files left in `orig/` by a
        // module swapped once (elaborator core's Init.Prelude, Dec 14: 520 undefined symbols) rename
        // nothing.
        let swapped: BTreeSet<&str> = ["Std.Q"].into_iter().collect();
        assert!(renames(&d, &["Std.P".into(), "Std.Q".into()], Some(&swapped)).is_empty());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 002 FR30: a swapped module's renames come from its IR: the symbols its object code defines
    /// (its functions' and constants' C names, its initializers) that Rust defines, each named
    /// `slean_lean_<symbol>`; a module none of whose symbols Rust defines is not renamed.
    #[test]
    fn renames_come_from_the_ir() {
        let Ok(lib) = lib_lean() else {
            eprintln!("skipped: no stock Lean (LEAN_SYSROOT, elan)");
            return;
        };
        let env = slean_ir::fileenv::FileEnv::open_modules(
            &[slean_ir::Name::from_dotted("Init.Prelude")],
            &[lib],
        )
        .unwrap();
        let infos: Vec<Arc<slean_ir::fileenv::ModuleInfo>> = env
            .module_infos()
            .into_iter()
            .filter(|m| m.name.to_string() == "Init.Prelude")
            .map(Arc::new)
            .collect();
        let syms = slean_ir::jit::aot::module_symbols(&env, &infos[0]);
        assert!(syms.contains("initialize_Init_Prelude"));
        let one = syms.iter().find(|s| s.starts_with("l_")).unwrap().clone();
        let replaced: BTreeSet<String> = [one.clone(), "l_not_a_prelude_symbol".to_string()].into();
        let r = renames_from_ir(&env, &infos, &replaced);
        assert_eq!(r.len(), 1);
        assert_eq!(
            r["Init.Prelude"],
            BTreeMap::from([(one.clone(), format!("slean_lean_{one}"))])
        );
        assert!(renames_from_ir(&env, &infos, &BTreeSet::new()).is_empty());
    }

    /// spec 002 FR30: `--ir-from` lists a slean-built library's modules of the packages from their
    /// `.slean` files, nothing else (no `.olean`, no other package).
    #[test]
    fn slean_files_list_the_packages_modules() {
        let d = std::env::temp_dir().join(format!("slean-cold-tail-slean-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        for f in [
            "Init.slean",
            "Init/A.slean",
            "Init/A.olean",
            "Std/B/C.slean",
            "Lake/X.slean",
        ] {
            let p = d.join(f);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, b"").unwrap();
        }
        let pkgs = vec!["Init".to_string(), "Std".to_string()];
        assert_eq!(slean_modules(&d, &pkgs), vec!["Init", "Init.A", "Std.B.C"]);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 002 FR30: an archive compiled with a code-generation pass switched off is another
    /// archive: every pass `SLEAN_OFF` can switch off for object code is in the compiler's key.
    #[test]
    fn the_key_names_the_passes_switched_off() {
        for p in CODEGEN_PASSES {
            assert!(
                slean_config::env::OFF_FEATURES.iter().any(|f| f.name == p),
                "{p} is a SLEAN_OFF feature"
            );
        }
        assert_eq!(
            codegen_off().contains("-off=aot-inline"),
            slean_config::env::off("aot-inline")
        );
    }

    /// spec 002 FR30: the archive's key moves with the compiler, a module's IR or a rename, and
    /// only then: an unchanged list is not recompiled.
    #[test]
    fn an_unchanged_list_is_not_recompiled() {
        let irs = vec![("Init.A".to_string(), b"ir a".to_vec())];
        let none = BTreeMap::new();
        let k = cache_key("c1", &irs, &none);
        assert_eq!(k, cache_key("c1", &irs, &none));
        assert_ne!(k, cache_key("c2", &irs, &none));
        let other = vec![("Init.A".to_string(), b"ir b".to_vec())];
        assert_ne!(k, cache_key("c1", &other, &none));
        let mut r = BTreeMap::new();
        r.insert(
            "Init.A".to_string(),
            [("l_x".to_string(), "slean_lean_l_x".to_string())]
                .into_iter()
                .collect(),
        );
        assert_ne!(k, cache_key("c1", &irs, &r));
    }

    /// spec 002 FR30: the three C archives give way to the IR archive, in the first one's place;
    /// every other link argument stays.
    #[test]
    fn the_ir_archive_replaces_the_c_archives() {
        let link = "a.o\n-Wl,--whole-archive\n/t/lib/libStd.a\n/t/lib/libInit.a\n/t/lib/libInitStdOriginals.a\n-Wl,--no-whole-archive\n-lm\n";
        assert_eq!(
            replace_archives(link, Path::new("/t/lib/libInitStdIR.a"), &packages(None)),
            "a.o\n-Wl,--whole-archive\n/t/lib/libInitStdIR.a\n-Wl,--no-whole-archive\n-lm\n"
        );
    }
}

#[cfg(test)]
mod package_tests {
    use super::*;

    /// spec 002 FR30: another package's modules (Lake's) can join the archive: its C archive and
    /// its originals give way too, and the archive is named after the packages.
    #[test]
    fn a_package_list_replaces_each_packages_archives() {
        let pkgs = packages(Some("Init, Std,Lake"));
        assert_eq!(pkgs, ["Init", "Std", "Lake"]);
        assert_eq!(archive_name(&pkgs), "libInitStdLakeIR.a");
        assert_eq!(archive_name(&packages(None)), "libInitStdIR.a");
        let link = "-Wl,--whole-archive\n/t/libLake.a\n/t/libStd.a\n/t/libInit.a\n/t/libInitStdOriginals.a\n/t/libLakeOriginals.a\n/t/libLeanOriginals.a\n-Wl,--no-whole-archive\n";
        assert_eq!(
            replace_archives(link, Path::new("/t/libInitStdLakeIR.a"), &pkgs),
            "-Wl,--whole-archive\n/t/libInitStdLakeIR.a\n/t/libLeanOriginals.a\n-Wl,--no-whole-archive\n"
        );
        let d = std::env::temp_dir().join(format!("slean-cold-tail-pkgs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("Lake/Util")).unwrap();
        for f in ["Lake.ir", "Lake/Util/Log.ir", "Init.ir", "Other.ir"] {
            std::fs::write(d.join(f), b"").unwrap();
        }
        assert_eq!(
            package_modules(&d, &packages(Some("Lake"))),
            ["Lake", "Lake.Util.Log"]
        );
        let _ = std::fs::remove_dir_all(&d);
    }
}
