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
    let args = Args::parse(args, &["out", "jobs", "ar"])?;
    args.check(&["out", "jobs", "ar"])?;
    let root = util::repo_root();
    let out = args
        .value("out")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean"));
    let ar = args.value("ar").unwrap_or("ar").to_string();
    let archive = build(&out, &lib_lean()?, &ar, util::jobs(&args))?;
    eprintln!("cold-tail: {}", archive.display());
    Ok(())
}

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

/// The modules of Init and Std whose IR `lib_lean` holds (`Init`, `Init.*`, `Std`, `Std.*`):
/// those the C archives hold.
pub fn init_std_modules(lib_lean: &Path) -> Vec<String> {
    let mut out = BTreeSet::new();
    for pkg in ["Init", "Std"] {
        if lib_lean.join(format!("{pkg}.ir")).is_file() {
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
                out.insert(m.replace('/', "."));
            }
        }
    }
    out.into_iter().collect()
}

/// The symbols a ported module's original defines as `slean_lean_<symbol>`: those stdlib's
/// objcopy options weaken (functions and zero-initialized data, aliased) and its `.syms` map
/// renames (initialized data), by module (spec 002 DEC-8).
pub fn renames(orig: &Path, modules: &[String]) -> BTreeMap<String, BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    for m in modules {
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

/// Builds `<out>/lib/libInitStdIR.a` from `lib_lean`'s IR unless it is current; its path.
pub fn build(out: &Path, lib_lean: &Path, ar: &str, jobs: usize) -> Result<PathBuf, String> {
    let modules = init_std_modules(lib_lean);
    if modules.is_empty() {
        return Err(format!(
            "cold-tail: no Init or Std IR in {}",
            lib_lean.display()
        ));
    }
    let renamed = renames(&out.join("lib").join("orig"), &modules);
    let mut irs = vec![];
    for m in &modules {
        let p = lib_lean.join(format!("{}.ir", m.replace('.', "/")));
        irs.push((
            m.clone(),
            std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?,
        ));
    }
    let key = cache_key(&slean_ir::jit::aot::compiler_key(), &irs, &renamed);
    drop(irs);
    let dir = out.join("cold-tail");
    let archive = out.join("lib").join("libInitStdIR.a");
    let key_file = dir.join("key");
    if archive.is_file() && std::fs::read_to_string(&key_file).is_ok_and(|k| k.trim() == key) {
        return Ok(archive);
    }
    // This process only compiles: no Lean code runs here (slean-ir's heartbeat bookkeeping).
    slean_ir::abi::set_compile_only();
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
    };
    let objs_dir = dir.join("o");
    let _ = std::fs::remove_dir_all(&objs_dir);
    let (objs, stats) =
        slean_ir::jit::aot::compile_modules_with(Arc::new(env), &infos, &objs_dir, jobs, &opts)?;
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
    Ok(archive)
}

/// spec 002 FR30: `link-args.txt` with the C archives of Init and Std (`libInit.a`, `libStd.a`,
/// `libInitStdOriginals.a`) replaced by `archive`, in the first one's place.
pub fn replace_archives(link_args: &str, archive: &Path) -> String {
    let mut out = vec![];
    let mut placed = false;
    for line in link_args.lines() {
        let is_c = ["/libInit.a", "/libStd.a", "/libInitStdOriginals.a"]
            .iter()
            .any(|l| line.ends_with(l));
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
        let r = renames(&d, &["Std.P".into(), "Std.Q".into()]);
        assert_eq!(r.len(), 1);
        let p = &r["Std.P"];
        assert_eq!(p["initialize_Std_P"], "slean_lean_initialize_Std_P");
        assert_eq!(p["l_Std_P_f"], "slean_lean_l_Std_P_f");
        assert_eq!(p["l_Std_P_c"], "slean_lean_l_Std_P_c");
        assert_eq!(p.len(), 3);
        let _ = std::fs::remove_dir_all(&d);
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
            replace_archives(link, Path::new("/t/lib/libInitStdIR.a")),
            "a.o\n-Wl,--whole-archive\n/t/lib/libInitStdIR.a\n-Wl,--no-whole-archive\n-lm\n"
        );
    }
}
