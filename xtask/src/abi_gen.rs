//! `cargo xtask abi-gen`: the attributed crates' module tables and attributes from the IR
//! (`--module-init`), and their check with lean-types' items' (`cargo xtask abi-verify`), with
//! the abi module.

use crate::abi::types::TypeDb;
use slean_term::{ExprId, ExprView, Terms};
use std::path::PathBuf;

pub const USAGE: &str = "  abi-gen --module-init [--crate NAME]...
      spec 016: rewrites what the IR decides for the attributed crates (each named crate):
      their module-initializer tables (src/module_init.rs), their generated attributes' ABI
      arguments, and ports/slean-init/gen/noop-initializers.txt. `cargo xtask abi-verify`
      checks the same, and lean-types' items against the IR, writing nothing. With
      `--keep-going`, either reports every group of mismatches before failing, and
      --module-init writes the tables of every port the IR backs.
  abi-gen --stats TYPE... [--lean-version V]
      Prints the layout data read from Lean's .olean files ($LEAN_SYSROOT or elan's toolchain
      for --lean-version) and the Rust type of each field of the named types.
  abi-gen --scan-symbols --mathlib <mathlib4 checkout> [--out porting/symbols]
      The symbol inventory: every symbol of Lean's implementation that other
      modules' compiled code references, from the IR of Init, Std, Lean, Lake ($LEAN_SYSROOT)
      and the checkout's built libraries: <out>/<Module>.json per module of Lean and Lake, and
      <out>/summary.json for every defining module.
  abi-gen --check-init-order <dir of Lean's generated C, e.g. a build's stage1/lib/temp>
      Checks the init order (abi::calls::init_order) against the initializers of Lean's generated C, for
      every module of Init, Std, Lean and Lake.
";

/// The sysroot abi-gen generates from: `LEAN_SYSROOT` if set, else elan's stock toolchain for
/// this branch's Lean version (spec 036 DEC-4).
pub(crate) fn resolve_sysroot() -> Result<PathBuf, String> {
    if let Some(env) = std::env::var_os("LEAN_SYSROOT") {
        return Ok(PathBuf::from(env));
    }
    if let Some(p) = crate::stdlib::official_toolchain()
        && p.join("lib/lean").is_dir()
    {
        return Ok(p);
    }
    Err(format!(
        "no Lean {} toolchain found in elan; install with `elan toolchain install leanprover/lean4:v{}` or set LEAN_SYSROOT",
        crate::lean_src::DEFAULT_LEAN_VERSION,
        crate::lean_src::DEFAULT_LEAN_VERSION
    ))
}

/// The package of a module of Init's or Std's (spec 002 FR29), whose compiled original stays
/// linked.
fn init_std_package(module: &str) -> Option<&'static str> {
    ["Init", "Std"]
        .into_iter()
        .find(|p| module == *p || module.strip_prefix(p).is_some_and(|r| r.starts_with('.')))
}

/// The release's compiled objects of Init and Std (spec 002 FR29): one directory per package
/// holding each module's member of `lib/lean/lib<Package>.a` at its module path, and every symbol
/// the release's compiled modules (Lean's, Lake's and LeanExport's too, which `xtask stdlib`'s
/// check counts) reference: what a swapped module must keep defining.
struct InitStdObjects {
    dirs: std::collections::BTreeMap<&'static str, PathBuf>,
    referenced: std::collections::BTreeSet<String>,
}

fn init_std_objects(stock: &std::path::Path) -> Result<InitStdObjects, String> {
    let modules = crate::stock_lean::modules(stock, &["Init", "Std"])?;
    let mut dirs = std::collections::BTreeMap::new();
    let mut referenced = std::collections::BTreeSet::new();
    for pkg in ["Init", "Std"] {
        let dir = PathBuf::from("target/lean-abi/stock-obj").join(pkg);
        let archive = stock.join("lib/lean").join(format!("lib{pkg}.a"));
        crate::stock_lean::extract(&archive, &dir, &modules)?;
        dirs.insert(pkg, dir);
    }
    for pkg in ["Init", "Std", "Lean", "Lake", "LeanExport"] {
        let archive = stock.join("lib/lean").join(format!("lib{pkg}.a"));
        if archive.is_file() {
            for m in crate::symbols::Library::read(&archive)?.members {
                referenced.extend(m.undefined);
            }
        }
    }
    Ok(InitStdObjects { dirs, referenced })
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let raw: Vec<String> = args.collect();
    let mut args = Vec::with_capacity(raw.len());
    let mut lean_version_flag: Option<String> = None;
    let mut library_dir_flag: Option<PathBuf> = None;
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == "--lean-version" {
            let v = raw
                .get(i + 1)
                .ok_or("--lean-version requires a version (e.g. 4.35.0)")?;
            lean_version_flag = Some(v.clone());
            i += 2;
            continue;
        }
        if let Some(v) = raw[i].strip_prefix("--lean-version=") {
            lean_version_flag = Some(v.to_string());
            i += 1;
            continue;
        }
        if raw[i] == "--library-dir" {
            let d = raw
                .get(i + 1)
                .ok_or("--library-dir requires a directory (e.g. target/slean-library/4.37)")?;
            library_dir_flag = Some(PathBuf::from(d));
            i += 2;
            continue;
        }
        if let Some(d) = raw[i].strip_prefix("--library-dir=") {
            library_dir_flag = Some(PathBuf::from(d));
            i += 1;
            continue;
        }
        args.push(raw[i].clone());
        i += 1;
    }
    if let Some(v) = lean_version_flag.as_deref() {
        let pin = crate::lean_src::source_tarball_for(v)?;
        if pin.version != crate::lean_src::DEFAULT_LEAN_VERSION {
            return Err(format!(
                "abi-gen targets Lean v{} only on this branch (spec 036 DEC-4)",
                crate::lean_src::DEFAULT_LEAN_VERSION
            ));
        }
    }
    let sysroot = match library_dir_flag {
        Some(dir) => {
            // Accept either `<root>` (containing `lib/lean`) or `<root>/lib/lean` directly.
            if dir.join("lib").join("lean").is_dir() {
                dir
            } else if dir.file_name().is_some_and(|n| n == "lean")
                && dir
                    .parent()
                    .and_then(|p| p.file_name())
                    .is_some_and(|n| n == "lib")
                && let Some(root) = dir.parent().and_then(|p| p.parent())
            {
                root.to_path_buf()
            } else {
                dir
            }
        }
        None => resolve_sysroot()?,
    };
    if args.iter().any(|a| a == "--scan-symbols") {
        return scan_symbols(&args, &sysroot);
    }
    if args.iter().any(|a| a == "--check-init-order") {
        return check_init_order(&args, &sysroot);
    }
    if args.iter().any(|a| a == "--skeleton") {
        let search = vec![sysroot.join("lib").join("lean")];
        let mut tdb = TypeDb::load(&search[0])?;
        let _ = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
        let i = args.iter().position(|a| a == "--skeleton").unwrap_or(0);
        let env = slean_ir::fileenv::FileEnv::open_modules(
            &["Init", "Std", "Lean", "Lake", "LeanExport"].map(slean_ir::name::Name::from_dotted),
            &search,
        )?;
        let mut st = slean_term::Local::new(tdb.db.terms());
        let (mut functions, mut skipped) = (0, 0);
        for m in &args[i + 1..] {
            let ir = crate::abi::calls::module_ir(&search, m)?;
            let sk = crate::abi::calls::skeleton::module_skeleton(&tdb, &env, &mut st, &ir.decls);
            println!(
                "// ===== {m}: {} functions, {} skipped",
                sk.functions,
                sk.skipped.len()
            );
            println!("{}", sk.code);
            for (d, why) in &sk.skipped {
                println!("// skipped {d}: {why}");
            }
            functions += sk.functions;
            skipped += sk.skipped.len();
        }
        eprintln!("abi-gen: {functions} functions, {skipped} skipped");
        return Ok(());
    }
    if args.iter().any(|a| a == "--red-args") {
        let search = vec![sysroot.join("lib").join("lean")];
        let tdb = TypeDb::load(&search[0])?;
        let i = args.iter().position(|a| a == "--red-args").unwrap_or(0);
        let mut st = slean_term::Local::new(tdb.db.terms());
        for m in &args[i + 1..] {
            let ir = crate::abi::calls::module_ir(&search, m)?;
            let reds = crate::abi::calls::skeleton::red_args(&ir.decls);
            let total = ir
                .decls
                .iter()
                .filter(|d| d.name().to_string().ends_with("._redArg"))
                .count();
            println!("{m}: {} of {total} _redArg forms read", reds.len());
            if args.iter().any(|a| a == "--unread") {
                for d in &ir.decls {
                    let n = d.name().to_string();
                    let Some(full) = n.strip_suffix("._redArg") else {
                        continue;
                    };
                    if reds.iter().any(|r| r.name == *d.name()) {
                        continue;
                    }
                    match ir.decls.iter().find(|f| f.name().to_string() == full) {
                        Some(slean_ir::types::Decl::Fdecl { params, body, .. }) => {
                            let mut s = String::new();
                            slean_ir::format::write_body(&mut s, body, 4);
                            println!("  unread {n}: full form ({} params):", params.len());
                            for line in s.lines().take(12) {
                                println!("{line}");
                            }
                        }
                        Some(_) => println!("  unread {n}: full form is an extern"),
                        None => println!("  unread {n}: no full form in the module's IR"),
                    }
                }
            }
            for r in &reds {
                let full = ir.decls.iter().find(|d| d.name() == &r.full);
                let names: Vec<String> = match (full, tdb.record(&r.full.to_string())) {
                    (Some(d), Some(rec)) => {
                        let ty = ExprId(tdb.db.consts()[rec as usize].ty);
                        crate::abi::calls::sig::signature(&tdb, &mut st, ty, d.params().len())
                            .map(|s| {
                                let own = s.params.iter().filter(|p| !p.from_monad).count();
                                s.params
                                    .iter()
                                    .enumerate()
                                    .map(|(i, p)| {
                                        let n = tdb.name(p.name);
                                        let n = n.split("._@").next().unwrap_or(&n).to_string();
                                        if p.from_monad {
                                            format!("[slot {}]", i - own)
                                        } else {
                                            n
                                        }
                                    })
                                    .collect()
                            })
                            .unwrap_or_default()
                    }
                    _ => Vec::new(),
                };
                let kept: Vec<String> = r
                    .kept
                    .iter()
                    .map(|k| match k {
                        Some((k, b)) => {
                            let n = names.get(*k).cloned().unwrap_or_else(|| format!("#{k}"));
                            format!("{}{n}", if *b { "@&" } else { "" })
                        }
                        None => "◾".to_string(),
                    })
                    .collect();
                println!(
                    "  {} keeps {} of {}: {}",
                    r.full,
                    r.kept.len(),
                    full.map_or(0, |d| d.params().len()),
                    kept.join(", ")
                );
            }
        }
        return Ok(());
    }
    if args.iter().any(|a| a == "--schedule") {
        let search = vec![sysroot.join("lib").join("lean")];
        let i = args.iter().position(|a| a == "--schedule").unwrap_or(0);
        for m in &args[i + 1..] {
            for s in crate::abi::calls::init_schedule(&search, m)? {
                match s {
                    crate::abi::calls::Step::Init(e) => println!(
                        "init {}{} {}",
                        if e.meta { "[meta] " } else { "" },
                        e.decl,
                        e.init_fn.map(|f| format!("<- {f}")).unwrap_or_default()
                    ),
                    crate::abi::calls::Step::Constant { name, meta } => {
                        println!("const {}{name}", if meta { "[meta] " } else { "" })
                    }
                }
            }
        }
        return Ok(());
    }
    if args.iter().any(|a| a == "--sync-lean-types") {
        return sync_lean_types(&sysroot);
    }
    if args.iter().any(|a| a == "--sync-ports") {
        let krate = args
            .windows(2)
            .find(|w| w[0] == "--crate")
            .map(|w| w[1].as_str());
        return crate::sync_ports::run(&sysroot, krate);
    }
    if args.iter().any(|a| a == "--verify" || a == "--module-init") {
        let keep_going = args.iter().any(|a| a == "--keep-going");
        // `--lean-types-only`: lean-types' check alone.
        let tables = if args.iter().any(|a| a == "--lean-types-only") {
            Ok(())
        } else {
            module_tables(&args, &sysroot)
        };
        if !args.iter().any(|a| a == "--verify") {
            return tables;
        }
        // `--keep-going` runs lean-types' check after failed tables, to report both.
        if tables.is_err() && !keep_going {
            return tables;
        }
        let types = verify_lean_types(&sysroot, keep_going);
        return match (tables, types) {
            (Err(a), Err(b)) => Err(format!("{a}\n{b}")),
            (Err(e), Ok(())) | (Ok(()), Err(e)) => Err(e),
            (Ok(()), Ok(())) => Ok(()),
        };
    }
    if args.iter().any(|a| a == "--sig") {
        let search = vec![sysroot.join("lib").join("lean")];
        let tdb = TypeDb::load(&search[0])?;
        let i = args.iter().position(|a| a == "--sig").unwrap_or(0);
        let env = slean_ir::fileenv::FileEnv::open_modules(
            &["Init", "Std", "Lean", "Lake", "LeanExport"].map(slean_ir::name::Name::from_dotted),
            &search,
        )?;
        let mut st = slean_term::Local::new(tdb.db.terms());
        for name in &args[i + 1..] {
            print_sig(&tdb, &env, &mut st, name);
        }
        return Ok(());
    }
    if args.iter().any(|a| a == "--without-symbol") {
        let search = vec![sysroot.join("lib").join("lean")];
        let tdb = TypeDb::load(&search[0])?;
        let modules: Vec<String> = tdb
            .modules
            .iter()
            .filter(|m| {
                m.starts_with("Lean.") || m.starts_with("Lake.") || *m == "Lean" || *m == "Lake"
            })
            .cloned()
            .collect();
        let out = PathBuf::from(
            args.iter()
                .position(|a| a == "--out")
                .and_then(|i| args.get(i + 1).cloned())
                .unwrap_or_else(|| "porting/without-symbol.json".into()),
        );
        let list = crate::abi::calls::without_symbol(&search, &tdb, &modules)?;
        let total: usize = list.values().map(Vec::len).sum();
        let mut text = String::from("{\n");
        for (k, (m, names)) in list.iter().enumerate() {
            text.push_str(&format!(
                "{}: {}{}\n",
                serde_json::json!(m),
                serde_json::json!(names),
                if k + 1 < list.len() { "," } else { "" }
            ));
        }
        text.push_str("}\n");
        std::fs::write(&out, text).map_err(|e| format!("{}: {e}", out.display()))?;
        eprintln!(
            "abi-gen: {total} definitions without a compiled symbol in {} modules, written to {}",
            list.len(),
            out.display()
        );
        return Ok(());
    }
    if args.iter().any(|a| a == "--skeleton-stats") {
        let search = vec![sysroot.join("lib").join("lean")];
        let tdb = TypeDb::load(&search[0])?;
        let modules: Vec<String> = tdb
            .modules
            .iter()
            .filter(|m| {
                m.starts_with("Lean.") || m.starts_with("Lake.") || *m == "Lean" || *m == "Lake"
            })
            .cloned()
            .collect();
        let stats = crate::abi::calls::signature_stats(&search, &tdb, &modules)?;
        let mut v: Vec<(&String, &usize)> = stats.iter().collect();
        v.sort_by(|a, b| b.1.cmp(a.1));
        println!("{} modules", modules.len());
        for (shape, n) in v.iter().take(60) {
            println!("{n:>7}  {shape}");
        }
        return Ok(());
    }
    let start = std::time::Instant::now();
    let tdb = TypeDb::load(&sysroot.join("lib").join("lean"))?;
    eprintln!(
        "abi-gen: {} modules, {} constructor layouts, {} IR types, {} trivial structures ({:.1} s)",
        tdb.modules.len(),
        tdb.layouts.len(),
        tdb.impure.len(),
        tdb.trivial.len(),
        start.elapsed().as_secs_f64()
    );
    if let Some(i) = args.iter().position(|a| a == "--registrations") {
        return registrations_report(
            &sysroot.join("lib").join("lean"),
            &tdb.modules,
            args.get(i + 1).map(|s| s.as_str()),
        );
    }
    if let Some(i) = args.iter().position(|a| a == "--ir") {
        return dump_ir(
            &sysroot.join("lib").join("lean"),
            &args[i + 1],
            &args[i + 2],
        );
    }
    if let Some(i) = args.iter().position(|a| a == "--grep") {
        grep_layouts(&tdb, &args[i + 1]);
    }
    if let Some(i) = args.iter().position(|a| a == "--stats") {
        for name in &args[i + 1..] {
            print_type(&tdb, name);
        }
        return Ok(());
    }
    if args.iter().any(|a| a == "--grep") {
        return Ok(());
    }
    // lean-abi, the views a plain `abi-gen` wrote, is gone (Dec 11, vjeux: "Please fix
    // everything"): ported code reads lean-types' safe views (`--safe`).
    Err(format!(
        "abi-gen: name a mode (lean-abi's views are no longer generated)\n\nusage:\n{USAGE}"
    ))
}

fn print_type(tdb: &TypeDb, name: &str) {
    let Some(ind) = tdb.inductive(name) else {
        println!("{name}: not an inductive type");
        return;
    };
    println!(
        "{name} (module {}, {} params, {} indices, IR type {:?}, trivial {:?}) -> {}",
        ind.module,
        ind.num_params,
        ind.num_indices,
        tdb.impure.get(name),
        tdb.trivial.get(name),
        tdb.view_path(name).unwrap_or_default()
    );
    let t = tdb.db.terms();
    for c in &ind.ctors {
        let layout = tdb.layouts.get(c);
        println!(
            "  {c}: {}",
            layout.map_or("no layout".to_string(), |l| format!(
                "tag {}, {} objs, {} usize, {} scalar bytes",
                l.cidx, l.num_objs, l.num_usize, l.scalar_size
            ))
        );
        let Some(rec) = tdb.record(c) else { continue };
        let mut e = ExprId(tdb.db.consts()[rec as usize].ty);
        let mut k = 0u32;
        while let ExprView::Pi(b, dom, body, _) = t.expr_view(e) {
            if k >= ind.num_params {
                let fi = (k - ind.num_params) as usize;
                println!(
                    "    {} : {}   [{:?}]",
                    tdb.name(b),
                    tdb.rust_type(dom, k, ind.num_params).rust(),
                    layout.and_then(|l| l.fields.get(fi))
                );
            }
            k += 1;
            e = body;
        }
    }
}

/// Layout keys matching `pat` (debugging aid for `--grep`).
pub fn grep_layouts(tdb: &TypeDb, pat: &str) {
    let mut v: Vec<&String> = tdb.layouts.keys().filter(|k| k.contains(pat)).collect();
    v.sort();
    for k in v.iter().take(40) {
        let l = &tdb.layouts[*k];
        println!(
            "{k}: tag {}, {} objs, {} usize, {} scalar bytes, fields {:?}",
            l.cidx, l.num_objs, l.num_usize, l.scalar_size, l.fields
        );
    }
}

/// Whether `lib` holds root module `r` as a loose `.ir`/`.olean`/`.slean` file or inside
/// `lib/.store.slean` (spec 017 FR46, spec 036 FR2).
fn lib_has_root(lib: &std::path::Path, r: &str) -> bool {
    lib.join(format!("{r}.ir")).is_file()
        || lib.join(format!("{r}.olean")).is_file()
        || lib.join(format!("{r}.slean")).is_file()
        || slean_db::native::store_modules(&lib.to_string_lossy())
            .iter()
            .any(|m| m == r)
}

/// Path to `lean.h`: prefer the toolchain's `include/lean/lean.h` if present, else slean's own
/// repo header `engines/slean-rt/include/lean/lean.h` (for zero-elan `--library-dir` runs, spec
/// 035 DEC-9).
fn resolve_lean_h(base: &std::path::Path) -> PathBuf {
    let from_base = base.join("include/lean/lean.h");
    if from_base.is_file() {
        from_base
    } else {
        crate::util::repo_root().join("engines/slean-rt/include/lean/lean.h")
    }
}

/// The module roots of a build directory: its top-level `.olean`/`.slean` files or `.store.slean`
/// top-level entries.
fn roots_of(lib: &std::path::Path) -> Vec<String> {
    let mut v: Vec<String> = std::fs::read_dir(lib)
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|e| {
            let p = e.path();
            let name = e.file_name().to_string_lossy().into_owned();
            if name == slean_db::native::STORE_FILE {
                return None;
            }
            (p.extension().is_some_and(|x| x == "olean" || x == "slean"))
                .then(|| p.file_stem().map(|s| s.to_string_lossy().into_owned()))
                .flatten()
        })
        .collect();
    for m in slean_db::native::store_modules(&lib.to_string_lossy()) {
        if !m.contains('.') {
            v.push(m);
        }
    }
    v.sort();
    v.dedup();
    v
}

/// The inputs of the scans: the module search path (Lean's library, then the checkout's build
/// directory and its packages'), the root modules, and a description of the inputs.
fn scan_inputs(
    args: &[String],
    sysroot: &std::path::Path,
    command: &str,
) -> Result<(Vec<PathBuf>, Vec<String>, serde_json::Value), String> {
    let opt = |key: &str| {
        args.iter()
            .position(|a| a == key)
            .and_then(|i| args.get(i + 1).cloned())
    };
    let mathlib = PathBuf::from(opt("--mathlib").ok_or("the scans need --mathlib <dir>")?);
    let core = sysroot.join("lib").join("lean");
    let mut search = vec![core, mathlib.join(".lake/build/lib/lean")];
    let packages = mathlib.join(".lake/packages");
    let mut pkgs: Vec<PathBuf> = std::fs::read_dir(&packages)
        .map_err(|e| format!("{}: {e}", packages.display()))?
        .flatten()
        .map(|e| e.path().join(".lake/build/lib/lean"))
        .filter(|p| p.is_dir())
        .collect();
    pkgs.sort();
    search.extend(pkgs);
    let mut roots: Vec<String> = ["Init", "Std", "Lean", "Lake", "LeanExport"]
        .map(String::from)
        .to_vec();
    for dir in &search[1..] {
        roots.extend(roots_of(dir));
    }
    roots.dedup();
    let rev = std::process::Command::new("git")
        .arg("-C")
        .arg(&mathlib)
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    let libraries: Vec<String> = search[1..]
        .iter()
        .filter_map(|d| d.ancestors().nth(4))
        .filter_map(|p| p.file_name().map(|n| n.to_string_lossy().into_owned()))
        .collect();
    let source = serde_json::json!({
        "lean": slean_base::lean_release::TAG,
        "mathlib_commit": rev,
        "libraries": libraries,
        "command": format!("cargo xtask abi-gen {command} --mathlib <mathlib4 at mathlib_commit>"),
    });
    Ok((search, roots, source))
}

fn out_dir(args: &[String], default: &str) -> PathBuf {
    PathBuf::from(
        args.iter()
            .position(|a| a == "--out")
            .and_then(|i| args.get(i + 1).cloned())
            .unwrap_or_else(|| default.to_string()),
    )
}

/// `--scan-symbols`: the symbol inventory of [`crate::abi::calls::scan_symbols`].
fn scan_symbols(args: &[String], sysroot: &std::path::Path) -> Result<(), String> {
    let (search, roots, source) = scan_inputs(args, sysroot, "--scan-symbols")?;
    let out = out_dir(args, "porting/symbols");
    let start = std::time::Instant::now();
    let inv = crate::abi::calls::scan_symbols(&roots, &search)?;
    let symbols: usize = inv.by_module.values().map(|m| m.len()).sum();
    eprintln!(
        "abi-gen: {} modules, {} IR declarations, {} referenced symbols in {} defining modules ({:.1} s)",
        inv.modules.len(),
        inv.decls,
        symbols,
        inv.by_module.len(),
        start.elapsed().as_secs_f64()
    );
    let written = inv.write(&out, &["Lean", "Lake"], source)?;
    eprintln!(
        "abi-gen: wrote {written} module files and summary.json to {}",
        out.display()
    );
    Ok(())
}

/// The calls a C module initializer makes for its init declarations, in order: the `res = f();`
/// lines of function `fname` in `text` (Lean's generated C), without the imports' initializers
/// (`res = <init>(builtin);`). `None` when `text` has no such function.
/// The imports' initializers a module's C initializer `fname` calls (`res = <f>(builtin);`), in
/// order, as their stems (`initialize_<stem>`).
fn c_import_calls(text: &str, fname: &str) -> Vec<String> {
    let header = format!("LEAN_EXPORT lean_object* {fname}(uint8_t builtin) {{");
    let Some(start) = text.find(&header) else {
        return Vec::new();
    };
    let body = &text[start..];
    let body = &body[..body.find("\n}\n").unwrap_or(body.len())];
    body.lines()
        .filter_map(|l| l.trim_start().strip_prefix("res = "))
        .filter_map(|r| r.strip_suffix("(builtin);"))
        .map(|f| {
            f.trim_start_matches("runtime_")
                .trim_start_matches("initialize_")
                .to_string()
        })
        .collect()
}

fn c_init_calls(text: &str, fname: &str) -> Option<Vec<String>> {
    let header = format!("LEAN_EXPORT lean_object* {fname}(uint8_t builtin) {{");
    let start = text.find(&header)?;
    let body = &text[start..];
    let body = &body[..body.find("\n}\n").unwrap_or(body.len())];
    let mut out = Vec::new();
    for l in body.lines().map(str::trim_start) {
        if let Some(r) = l.strip_prefix("res = ") {
            // An init entry's call (not an import's initializer, which takes `builtin`).
            if !r.ends_with("(builtin);")
                && let Some((f, _)) = r.split_once('(')
            {
                out.push(f.to_string());
            }
        } else if let Some((g, rest)) = l.split_once(" = _init_")
            && rest.ends_with("();")
            && !g.contains(' ')
        {
            // An eager constant: `l_X = _init_l_X();`, marked `=`.
            out.push(format!("={g}"));
        }
    }
    Some(out)
}

/// `--exports [--obj <dir>]`: each porting crate's `src/gen/exports.rs` from its
/// `ports.txt` (`Lean.Decl.name = rust::path`). For every module with a ported function: the
/// typed entries of its ported functions (`calls::exports`), and forwarders to the original for
/// the module's other required symbols, its globals and its initializers (port-sigs' raw port), so
/// the module swaps whole. The required symbols come from the compiled objects (`--obj`, default
/// `target/slean/obj`, from `cargo xtask slean`) and the stock toolchain's C++ archives (`LEAN_SYSROOT`).
/// spec 002 FR19: the registry kind of a hygienic `declare_N` registration, by the function its
/// init entry calls: a simproc's declaration with its keys (`registerBuiltinSimproc`,
/// `registerBuiltinDSimproc`) or the attribute adding it to the `simp` or `seval` set; a cbv
/// simproc's (`registerBuiltinCbvSimproc`, `addCbvSimprocBuiltinAttr`); a grind propagator's, per
/// direction.
fn declared_registration_kind(callee: &str) -> Option<&'static str> {
    Some(match callee {
        "Lean.Meta.Simp.registerBuiltinSimproc" | "Lean.Meta.Simp.registerBuiltinDSimproc" => {
            "SimprocDecl"
        }
        "Lean.Meta.Simp.addSimprocBuiltinAttr" => "SimprocAttr",
        "Lean.Meta.Simp.addSEvalprocBuiltinAttr" => "SEvalprocAttr",
        "Lean.Meta.Tactic.Cbv.registerBuiltinCbvSimproc" => "CbvSimprocDecl",
        "Lean.Meta.Tactic.Cbv.addCbvSimprocBuiltinAttr" => "CbvSimprocAttr",
        "Lean.Meta.Grind.registerBuiltinUpwardPropagator" => "GrindUpPropagator",
        "Lean.Meta.Grind.registerBuiltinDownwardPropagator" => "GrindDownPropagator",
        _ => return None,
    })
}

/// The registration function an init entry's body calls among those of
/// [`declared_registration_kind`], if any.
fn declared_registration_callee(d: &slean_ir::types::Decl) -> Option<String> {
    let slean_ir::types::Decl::Fdecl { body, .. } = d else {
        return None;
    };
    let mut callees = Vec::new();
    body.callees(&mut callees);
    callees
        .iter()
        .map(|c| c.to_string())
        .find(|c| declared_registration_kind(c).is_some())
}

/// spec 002 FR19: the builtin registration an init entry `<…>._regBuiltin.<decl><suffix>` performs:
/// the attribute's own (`<decl>_N`; a parser's `X.formatter_N`/`X.parenthesizer_N` included), its
/// doc string (`<decl>.docString_N`) or its declaration ranges (`<decl>.declRange_N`), as the
/// declaration's name and the registry kind; `None` for any other entry (a bare `declare`). A
/// hygienic `<decl>.declare_N._@…` entry is a registration of spec 002 FR19 when `callee`, the
/// registration function its body calls, is one ([`declared_registration_kind`]); other hygienic
/// entries are not registry entries.
fn builtin_registration(init: &str, callee: Option<&str>) -> Option<(String, &'static str)> {
    let (_, rest) = init.split_once("._regBuiltin.")?;
    if rest.contains("._@.") {
        let (decl, after) = rest.split_once(".declare_")?;
        let (n, _) = after.split_once("._@.")?;
        if decl.is_empty() || decl.contains("._@.") || !n.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        return Some((decl.to_string(), declared_registration_kind(callee?)?));
    }
    if rest.contains('«') {
        return None;
    }
    let numbered = |s: &str| {
        s.rsplit_once('_')
            .filter(|(_, n)| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
            .map(|(pre, _)| pre.to_string())
    };
    if let Some((decl, last)) = rest.rsplit_once('.') {
        if let Some(kind) = numbered(last) {
            match kind.as_str() {
                "docString" => return Some((decl.to_string(), "DocString")),
                "declRange" => return Some((decl.to_string(), "DeclRange")),
                _ => {}
            }
        }
    }
    let decl = numbered(rest)?;
    let last = decl.rsplit('.').next().unwrap_or_default();
    if last == "declare" {
        return None;
    }
    Some((decl, "Declare"))
}

/// A computed constant whose IR body boxes an integer literal (`let x : T := n; let y := box x;
/// ret y`, the boxing pass's `_boxed_const_` constants): its Rust type and the literal, which
/// `init!` boxes natively instead of interpreting the body (spec 002 FR5).
fn boxed_literal(d: &slean_ir::types::Decl) -> Option<(&'static str, u64)> {
    use slean_ir::types::{Arg, Decl, Expr, Instr, IrType, LitVal, Nat, Terminal};
    let Decl::Fdecl { params, body, .. } = d else {
        return None;
    };
    let [
        Instr::Vdecl(x, t, Expr::Lit(LitVal::Num(Nat::Small(n)), _)),
        Instr::Vdecl(y, _, Expr::Box(_, bx)),
    ] = body.instrs.as_slice()
    else {
        return None;
    };
    if !params.is_empty() || bx != x || body.term != Terminal::Ret(Arg::Var(*y)) {
        return None;
    }
    let t = match t {
        IrType::UInt8 => "u8",
        IrType::UInt16 => "u16",
        IrType::UInt32 => "u32",
        IrType::UInt64 => "u64",
        IrType::USize => "usize",
        _ => return None,
    };
    Some((t, *n))
}

/// FNV-1a over `bytes`: the fingerprint of a crate's `ports.txt` that `--exports` records in the
/// exports it generates (spec 016).
/// The declaration a specialization `f._at_.g.spec_N…` (its `_redArg`, `_lam_N`, … included) was
/// made in, `g`: LCNF's Specialize names it `f._at_.g.spec_N` in `g`'s module.
/// spec 016: the name a `ports.txt` line's declaration is looked up under, and the hygienic
/// macro scopes it carries (`X._lam_N._@.M._hyg.N`, looked up as `X._lam_N` then `X` with them).
/// A specialization is made in the declaration it specializes in; one made in a hygienic
/// declaration (`f._at_.g._@.M._hyg.2.spec_0._redArg`) has its own components after the scopes'
/// `_hyg.N`.
fn made_in(lean: &str) -> (&str, Option<&str>) {
    let (base, scopes) = match lean.split_once("._@.") {
        Some((base, scopes)) => (base, Some(scopes)),
        None => (lean, None),
    };
    let scopes = scopes.map(|s| match s.find("._hyg.") {
        Some(i) => {
            let end = i + "._hyg.".len();
            &s[..end + s[end..].chars().take_while(char::is_ascii_digit).count()]
        }
        None => s,
    });
    let name = specialization_owner(base)
        .or_else(|| scopes.and(base.split_once("._at_.").map(|(_, g)| g)))
        .unwrap_or(base);
    (name, scopes)
}

fn specialization_owner(name: &str) -> Option<&str> {
    let (_, rest) = name.split_once("._at_.")?;
    let end = rest.rfind(".spec_")?;
    let owner = &rest[..end];
    // A specialization made inside another (`f._at_.g._at_.h.spec_0.spec_1`) is made in the
    // innermost one's module.
    Some(specialization_owner(owner).unwrap_or(owner))
}

/// Derived-instances section markers of an attributed crate's port list (spec 016).
pub(crate) const DERIVED_SECTION: Section = Section {
    begin: "# ---- derived instances: generated by `cargo xtask abi-gen --safe` (spec 002 FR17); do not edit ----",
    end: "# ---- end of derived instances ----",
};

/// spec 016: the module tables of each attributed crate's swapped modules, derived from the
/// IR (each module's imports and phases, the globals its init entries set, its init steps and its
/// `@[extern]` declarations' boxed forms), with every #[lean_export] attribute checked against its
/// declaration's IR (FR70). Two modes, `--crate X` (repeatable) limiting either to those crates:
/// - `--verify` (`cargo xtask abi-verify`) writes nothing: it fails on an attribute whose ABI is
///   not the IR's, a module-initializer table (`src/module_init.rs`) that does not say what the
///   IR does, or a stale [`NOOP_INITIALIZERS`].
/// - `--module-init` rewrites what the IR decides: the tables, the generated attributes' ABI
///   arguments and [`NOOP_INITIALIZERS`].
///
/// `--init-gaps` also prints, for each module whose compiled initializer runs, the computed
/// constants that have no Rust behind them (spec 016's condition). `--keep-going` reports every
/// import!'s and every crate's mismatches before failing, instead of stopping at the first group
/// (a Lean version bump's whole worklist, spec 036 FR5); with `--module-init` it also writes each
/// crate's table from the ports the IR backs, the stale ones skipped and reported.
fn module_tables(args: &[String], sysroot: &std::path::Path) -> Result<(), String> {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fmt::Write as _;
    let stock = sysroot.to_path_buf();
    let only: Vec<std::ffi::OsString> = args
        .windows(2)
        .filter(|w| w[0] == "--crate")
        .map(|w| std::ffi::OsString::from(&w[1]))
        .collect();
    let module_init = args.iter().any(|a| a == "--module-init");
    let mode = if module_init { "abi-gen" } else { "abi-verify" };
    // With `--module-init` too: the tables are written for every port the IR backs.
    let keep_going = args.iter().any(|a| a == "--keep-going");
    if keep_going {
        *crate::lean_export::DEFERRED_FAILURES.lock().unwrap() = Some(Vec::new());
    }
    // `--keep-going`'s failures so far, reported together at the end.
    let mut failures: Vec<String> = Vec::new();
    let mut fail = |e: String| -> Result<(), String> {
        if keep_going {
            eprintln!("{e}");
            failures.push(e);
            Ok(())
        } else {
            Err(e)
        }
    };
    let init_gaps = args.iter().any(|a| a == "--init-gaps");
    let mut crates = Vec::new();
    for e in crate::util::read_crate_dirs(std::path::Path::new(".")).map_err(|e| e.to_string())? {
        let dir = e.map_err(|e| e.to_string())?.path();
        if crate::lean_export::is_attributed(&dir) {
            crates.push(dir);
        }
    }
    crates.sort();
    crate::lean_export::check_derived_unique(std::path::Path::new("."))?;
    if !only.is_empty() {
        crates.retain(|d| d.file_name().is_some_and(|n| only.iter().any(|c| c == n)));
        if crates.is_empty() {
            return Err(format!(
                "--crate {}: no crate with #[lean_export] attributes",
                only.iter()
                    .map(|c| c.to_string_lossy())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
    }
    // The modules as the linked objects were compiled: the Lean build's own .oleans and .ir, with
    // slean's lean-patches (a patch can add an import, as 0040 does to Lean.Elab.Import).
    // `SLEAN_ABI_GEN_TIMES=1` prints each phase's time.
    let times = std::env::var_os("SLEAN_ABI_GEN_TIMES").is_some();
    let t0 = std::time::Instant::now();
    let stamp = |what: &str, since: std::time::Instant| {
        if times {
            eprintln!(
                "abi-gen time: {what}: {:.2} s",
                since.elapsed().as_secs_f64()
            );
        }
    };
    let search = vec![stock.join("lib").join("lean")];
    let mut tdb = TypeDb::load(&search[0])?;
    stamp("TypeDb::load", t0);
    let t1 = std::time::Instant::now();
    let _ = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
    stamp("emit_views", t1);
    let t1 = std::time::Instant::now();
    // LakeMain: Lake.CLI.Main's modules are imported only from there.
    let env_roots: Vec<slean_ir::name::Name> =
        ["Init", "Std", "Lean", "Lake", "LakeMain", "LeanExport"]
            .into_iter()
            .filter(|r| lib_has_root(&search[0], r))
            .map(slean_ir::name::Name::from_dotted)
            .collect();
    let env = slean_ir::fileenv::FileEnv::open_modules(&env_roots, &search)?;
    stamp("FileEnv::open_modules", t1);
    let t1 = std::time::Instant::now();
    // Each module's imports in emitInitFn's order (`lean_patches::import_order`), from one
    // `module_infos`: that sorts every module's declarations, so calling it per swapped module
    // cost a run most of its time.
    let import_orders: std::collections::HashMap<String, Vec<(String, bool)>> = env
        .module_infos()?
        .iter()
        .map(|m| (m.name.to_string(), crate::ir_skeleton::import_order_of(m)))
        .collect();
    stamp("import orders", t1);
    // spec 002 FR29: the initializer chains the tables list skip the Init and Std modules that
    // have nothing to initialize (see `flatten_inits`).
    let mut init_chains = InitChains::new(&env, &search_for_inits(sysroot))?;
    let rust_named = crate::glue_symbols::rust_referenced_symbols(&crate::util::repo_root());
    let t1 = std::time::Instant::now();
    let mut st = slean_term::Local::new(tdb.db.terms());
    let lean_h_inline: rustc_hash::FxHashSet<String> = {
        let lean_h = resolve_lean_h(&stock);
        crate::abi::calls::skeleton::lean_h_inline_functions(
            &std::fs::read_to_string(&lean_h).map_err(|e| format!("{}: {e}", lean_h.display()))?,
        )
    };
    // spec 016: the C symbols slean's Rust imports (`import!`, `global!`, `pap`).
    let rust_refs: std::collections::BTreeSet<String> =
        crate::util::crate_roots(std::path::Path::new("."))
            .iter()
            .flat_map(|r| rust_referenced_symbols(r))
            .collect();
    stamp("referenced_symbols", t1);
    // spec 002 FR29: the release's objects of Init and Std, read once a crate swaps one of their
    // modules.
    let mut init_std_objs: Option<InitStdObjects> = None;
    let sync_borrows = args.iter().any(|a| a == "--sync-borrows");
    if sync_borrows {
        let n_imp = crate::lean_export::sync_imports(std::path::Path::new("."), &env, &search)?;
        eprintln!("abi-gen --sync-borrows: updated {n_imp} import!/pap item(s)");
    }
    // spec 016: every import!'s ownership annotations against the IR.
    if !module_init && !sync_borrows {
        let (n, errors, undefined) =
            crate::lean_export::check_imports(std::path::Path::new("."), &env, &search)?;
        if errors.is_empty() {
            eprintln!("abi-verify: {n} import! items match the IR");
        } else {
            fail(format!(
                "abi-verify: {} import! argument(s) whose ownership is not the IR's (spec 016):\n  {}",
                errors.len(),
                errors.join("\n  ")
            ))?;
        }
        // spec 016: and every Lean symbol they name is one the IR declares.
        if !undefined.is_empty() {
            fail(format!(
                "abi-verify: {} import!/pap/global! symbol(s) that no declaration of the IR has (spec 016; the link leaves them unresolved, bug-log #43):\n  {}",
                undefined.len(),
                undefined.join("\n  ")
            ))?;
        }
    }
    for dir in crates {
        // `--keep-going`: a crate whose check fails is reported, and the next one checked.
        let checked = (|| -> Result<(), String> {
            let tc = std::time::Instant::now();
            let text = crate::lean_export::ports_text(&dir).map_err(|e| e.to_string())?;
            // spec 016: the crate's ports are its functions' #[lean_export] attributes, each
            // checked here against the IR.
            let src = crate::lean_export::scan(&dir)?;
            // spec 004 FR20: a table mark one of the crate's attributes contradicts.
            let stale = crate::lean_export::stale_marks(&src);
            if !stale.is_empty() {
                return Err(format!(
                    "{mode}: {}: {} lean_ports! mark(s) contradict an attribute (spec 004 FR20):\n  {}",
                    dir.display(),
                    stale.len(),
                    stale.join("\n  ")
                ));
            }
            // spec 002 FR5: the constants whose #[lean_export] defines their global (and whose
            // module's initializer stores it): no `global` line and no init step of the module table.
            let attributed_constants: std::collections::HashSet<String> = src
                .exports()
                .filter(|f| {
                    let a = f.args();
                    f.sig.inputs.is_empty() && a.erased.is_empty() && !a.io && !a.world
                })
                .map(|f| f.args().symbol())
                .collect();
            let mut check = crate::lean_export::Check::default();
            check.sync_borrows = sync_borrows;
            // spec 016: the declarations this crate records unreferenced keep no forward.
            let dead = unreferenced_symbols(&text);
            let krate = dir
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_default();
            let ports = crate::abi::calls::exports::read_ports(&text)?;
            let mut by_module: BTreeMap<String, Vec<crate::abi::calls::exports::Port>> =
                BTreeMap::new();
            let mut pending_by_module: BTreeMap<String, Vec<crate::abi::calls::exports::Port>> =
                BTreeMap::new();
            let mut module_only: BTreeSet<String> = BTreeSet::new();
            let find_rec = |lean: &str| -> Option<u32> {
                let (mut name, scopes) = made_in(lean);
                loop {
                    let full = match scopes {
                        Some(s) => format!("{name}._@.{s}"),
                        None => name.to_string(),
                    };
                    if let Some(r) = tdb.record(&full) {
                        return Some(r);
                    }
                    match name.rsplit_once('.') {
                        Some((pre, last)) if last.starts_with('_') => name = pre,
                        _ => return None,
                    }
                }
            };
            // `--keep-going`: the ports naming no constant or module of the IR, reported together.
            let mut missing: Vec<String> = Vec::new();
            for p in ports {
                // spec 016: `M = module` swaps module `M` whole with no ported function (a module
                // of imports only, such as `Lean`): its block forwards every required symbol.
                if crate::abi::calls::exports::is_module_only(&p) {
                    if let Err(e) = crate::abi::calls::module_ir(&search, &p.lean) {
                        let e = format!("{}: `{} = module`: {e}", dir.display(), p.lean);
                        if !keep_going {
                            return Err(e);
                        }
                        missing.push(e);
                        continue;
                    }
                    module_only.insert(p.lean.clone());
                    by_module.entry(p.lean.clone()).or_default();
                    continue;
                }
                // A compiler-made declaration (`X._lam_N`, ...) has no constant: its module is that of the
                // nearest constant it is named under (a hygienic name's macro scopes, `X._lam_N._@.M._hyg.N`,
                // kept after its stripped components). A specialization `f._at_.g.spec_N…` is made in
                // `g`'s module (LCNF's Specialize names it after the declaration it specializes in).
                let Some(rec) = find_rec(&p.lean) else {
                    let e = format!(
                        "{}: a #[lean_export] names no constant {}",
                        dir.display(),
                        p.lean
                    );
                    if !keep_going {
                        return Err(e);
                    }
                    missing.push(e);
                    continue;
                };
                let module = tdb
                    .db
                    .module_name(tdb.db.consts()[rec as usize].module)
                    .to_string();
                if p.pending {
                    pending_by_module.entry(module).or_default().push(p);
                } else {
                    by_module.entry(module).or_default().push(p);
                }
            }
            if !missing.is_empty() {
                fail(format!(
                    "{mode}: {}: {} port(s) name no constant or module of the IR:\n  {}",
                    dir.display(),
                    missing.len(),
                    missing.join("\n  ")
                ))?;
            }
            let mut out = String::new();
            // spec 016: compiler-made functions slean's Rust names that no port provides.
            let mut unported: Vec<String> = Vec::new();
            for (module, ports) in &by_module {
                // `--keep-going`: a module whose check fails is reported, and the next one
                // checked (a stale port of one module hid every later module's attributes).
                let checked_module = (|| -> Result<(), String> {
                    let ir = crate::abi::calls::module_ir(&search, module)?;
                    let sched = crate::abi::calls::init_schedule(&search, module)?;
                    // Each port's C symbols, and whether a port is not an `@[extern]` declaration's.
                    let (all_module_symbols, had_non_native_ports) = {
                        use slean_ir::interp::Env as _;
                        let ir_by_name: std::collections::HashMap<String, &slean_ir::types::Decl> =
                            ir.decls.iter().map(|d| (d.name().to_string(), d)).collect();
                        let mut all_syms = Vec::with_capacity(ports.len() * 2);
                        let mut non_native = false;
                        for p in ports {
                            let decl = ir_by_name.get(&p.lean).copied().or_else(|| {
                                let n = slean_ir::name::Name::from_dotted(&p.lean);
                                ir.decls.iter().find(|d| d.name() == &n)
                            });
                            let is_extern =
                                matches!(decl, Some(slean_ir::types::Decl::Extern { .. }));
                            if !is_extern && !p.pending {
                                non_native = true;
                            }
                            if let Some(d) = decl {
                                let s = env
                                    .export_name(d.name())
                                    .unwrap_or_else(|| env.symbol_stem(d.name()));
                                all_syms.push(format!("{s}___boxed"));
                                all_syms.push(s);
                            }
                        }
                        (all_syms, non_native)
                    };
                    let pi = crate::abi::calls::exports::port_items(
                        &tdb, &env, &mut st, module, &ir.decls, ports,
                    )?;
                    if !pi.natives.is_empty() {
                        // spec 016: the `@[extern]` declarations Rust defines are their attributes'
                        // glue (`symbol = "<C symbol>"`), checked here; the module tables have no place for
                        // any other.
                        let natives =
                            crate::lean_export::check_natives(&pi.natives, &src, &mut check);
                        if !natives.is_empty() {
                            return Err(format!(
                                "{mode}: {}: {module}: `@[extern]` declaration(s) Rust defines without their #[lean_export(.., symbol = \"<C symbol>\")] attribute (spec 016):\n{natives}",
                                dir.display()
                            ));
                        }
                    }
                    let (items, symbols) = (pi.code, pi.symbols);
                    if items.is_empty() && !module_only.contains(module) && !had_non_native_ports {
                        // Every port is an `@[extern]`: the module itself is not swapped.
                        return Ok(());
                    }
                    let mut skip: BTreeSet<String> = symbols.iter().cloned().collect();
                    skip.extend(all_module_symbols.iter().cloned());
                    let import_order = import_orders
                        .get(module.as_str())
                        .cloned()
                        .unwrap_or_default();
                    // spec 002 FR29: a module of Init's or Std's keeps its compiled original linked, so its
                    // block forwards every required symbol to it, required as the release's own objects
                    // say (its member of `lib/lean/libInit.a` or `libStd.a`).
                    let parts = if let Some(pkg) = init_std_package(module) {
                        if init_std_objs.is_none() {
                            init_std_objs = Some(init_std_objects(&stock)?);
                        }
                        let objs = init_std_objs.as_ref().expect("just set");
                        crate::ir_skeleton::skeleton_parts(
                            module,
                            &ir,
                            &env,
                            &objs.dirs[pkg],
                            &objs.referenced,
                            &skip,
                            &import_order,
                        )?
                    } else {
                        crate::ir_skeleton::skeleton_parts_from_ir(
                            &ir,
                            &env,
                            &skip,
                            &import_order,
                            &lean_h_inline,
                            &sched,
                        )
                    };
                    if !parts.todo.is_empty() {
                        return Err(format!(
                            "{module}: required symbols the forwarders cannot express: {}",
                            parts.todo.join("; ")
                        ));
                    }
                    let name = module.replace('.', "_").to_lowercase();
                    let init = module.replace('.', "_");
                    let _ = writeln!(out, "lean_obj::export! {{");
                    let _ = writeln!(out, "    module {name} = \"{module}\";");
                    let _ = writeln!(
                        out,
                        "    initializers runtime_initialize_{init}, meta_initialize_{init}, initialize_{init};"
                    );
                    let _ = writeln!(out, "    imports [");
                    for m in &init_chains.flatten(&parts.imports, false) {
                        let _ =
                            writeln!(out, "        {m}: runtime_initialize_{m}, initialize_{m};");
                    }
                    let _ = writeln!(out, "    ];");
                    let phase = |l: &[String]| {
                        l.iter()
                            .map(|m| format!("runtime_initialize_{m}"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    };
                    let _ = writeln!(
                        out,
                        "    phases runtime [{}] meta [{}];",
                        phase(&init_chains.flatten(&parts.phase_runtime, true)),
                        phase(&init_chains.flatten(&parts.phase_meta, true))
                    );
                    let _ = writeln!(out, "    forward [");
                    // spec 016: a declaration recorded unreferenced keeps no forward, unless the link
                    // references its symbol (a compiled original of another module still calls it).
                    // spec 002 FR28: no original is linked at all, so a forward of a declaration's `l_`
                    // symbol is kept only when Rust names it (link-check's pure-Rust worklist); any other
                    // would only shadow the declaration from the interpreter, which runs its IR instead.
                    // An `@[export]` name (`lean_string_intercalate`) stays.
                    for (s, params, ret, comment) in parts
                        .fns
                        .iter()
                        .filter(|f| !dead_forward(&f.0, &dead))
                        .filter(|f| !f.0.starts_with("l_") || rust_named.contains(&f.0))
                    {
                        let _ = writeln!(
                            out,
                            "        {s}({}) -> {ret}; // {comment}",
                            params.join(", ")
                        );
                    }
                    let _ = writeln!(out, "    ];");
                    if !parts.extern_boxed.is_empty() {
                        // spec 016: the boxed forms of `@[extern]` declarations, over their C symbols.
                        let _ = writeln!(out, "    extern_boxed [");
                        for (b, c, ps, r, comment) in &parts.extern_boxed {
                            let ps: Vec<String> = ps
                                .iter()
                                .map(|(t, borrowed)| {
                                    if *borrowed {
                                        format!("{t} borrowed")
                                    } else {
                                        t.to_string()
                                    }
                                })
                                .collect();
                            let _ = writeln!(
                                out,
                                "        {b} = {c}({}) -> {r}; // {comment}",
                                ps.join(", ")
                            );
                        }
                        let _ = writeln!(out, "    ];");
                    }
                    let _ = writeln!(out, "    aliases [{}];", parts.aliases.join(", "));
                    let _ = writeln!(out, "    globals [{}];", parts.globals.join(", "));
                    let _ = writeln!(
                        out,
                        "    scalar_globals [{}];",
                        parts
                            .scalars
                            .iter()
                            .map(|(g, t)| format!("{g}: {t}"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    );
                    // init!: a module with a ported constant that its compiled initializer computes (and
                    // would register) initializes through `init!` steps instead (spec 002 FR5), and so does
                    // a module whose every computed constant has Rust behind it (FR37).
                    let ported: BTreeSet<&str> = items
                        .lines()
                        .filter_map(|l| l.trim().strip_prefix("global "))
                        .filter_map(|r| r.split(' ').next())
                        // A scalar global's port reads `global <sym>: u8 = …`.
                        .map(|s| s.trim_end_matches(':'))
                        .collect();
                    {
                        use crate::abi::calls::Step;
                        use slean_ir::interp::Env as _;
                        let schedule = crate::abi::calls::init_schedule(&search, module)?;
                        let c = |n: &slean_ir::name::Name| {
                            env.export_name(n).unwrap_or_else(|| env.symbol_stem(n))
                        };
                        // spec 002 FR5: the steps only when one of the module's own init entries reads a
                        // ported computed constant (its function's IR, through the module's functions).
                        // Other modules reach the Rust globals through the swapped symbols, so a module
                        // whose registrations read none runs its compiled initializer, with the Rust values
                        // stored after it and no constant interpreted.
                        let ported_consts: std::collections::HashSet<slean_ir::name::Name> =
                            schedule
                                .iter()
                                .filter_map(|s| match s {
                                    Step::Constant { name, .. }
                                        if ported.contains(c(name).as_str()) =>
                                    {
                                        Some(name.clone())
                                    }
                                    _ => None,
                                })
                                .collect();
                        let by_name: std::collections::HashMap<
                            &slean_ir::name::Name,
                            &slean_ir::types::Decl,
                        > = ir.decls.iter().map(|d| (d.name(), d)).collect();
                        let reads_ported = |root: &slean_ir::name::Name| {
                            let mut seen = std::collections::HashSet::new();
                            let mut stack = vec![root.clone()];
                            while let Some(n) = stack.pop() {
                                if ported_consts.contains(&n) {
                                    return true;
                                }
                                if !seen.insert(n.clone()) {
                                    continue;
                                }
                                if let Some(slean_ir::types::Decl::Fdecl { body, .. }) =
                                    by_name.get(&n)
                                {
                                    let mut out = Vec::new();
                                    body.callees(&mut out);
                                    stack.extend(out);
                                }
                            }
                            false
                        };
                        let computed = !ported_consts.is_empty()
                            && schedule.iter().any(|s| match s {
                                Step::Init(e) => {
                                    reads_ported(e.init_fn.as_ref().unwrap_or(&e.decl))
                                }
                                Step::Constant { .. } => false,
                            });
                        // spec 016: init! with no interpreter once every computed constant has Rust
                        // behind it (a global port or a boxed literal; no step at all included): the init
                        // entries call their functions through their symbols, ported or not.
                        let all_rust = schedule.iter().all(|s| match s {
                            Step::Constant { name, .. } => {
                                ported.contains(c(name).as_str())
                                    || by_name.get(name).copied().and_then(boxed_literal).is_some()
                            }
                            Step::Init(_) => true,
                        });
                        if !(computed || all_rust) {
                            let gaps: Vec<String> = schedule
                                .iter()
                                .filter_map(|s| match s {
                                    Step::Constant { name, .. }
                                        if !ported.contains(c(name).as_str())
                                            && by_name
                                                .get(name)
                                                .copied()
                                                .and_then(boxed_literal)
                                                .is_none() =>
                                    {
                                        Some(name.to_string())
                                    }
                                    _ => None,
                                })
                                .collect();
                            if init_gaps {
                                eprintln!(
                                    "init-gaps: {module}: {} ({})",
                                    gaps.len(),
                                    gaps.join(", ")
                                );
                            }
                            // spec 016, spec 036 FR5: a module whose initializer reads a computed
                            // constant with no Rust gets no table row, so none of its initializers
                            // (extensions, options, attributes) would run: a failure, never a silent
                            // omission.
                            fail(format!(
                                "{mode}: {module}: its initializer is left out of the table: {} computed constant(s) it reads have no Rust (port each): {}",
                                gaps.len(),
                                gaps.join(", ")
                            ))?;
                        }
                        if computed || all_rust {
                            // spec 016: a closed term the port leaves to the original (only ported
                            // code reads it) gets no step either.
                            let defined = |sym: &str| {
                                ported.contains(sym)
                                    || parts.globals.iter().any(|g| g == sym)
                                    || parts.aliases.iter().any(|a| a == sym)
                                    || parts.scalars.iter().any(|(s, _)| s == sym)
                            };
                            let render = |meta: bool| -> Result<String, String> {
                                let mut steps = Vec::new();
                                for s in
                                    schedule
                                        .iter()
                                        .filter(|s| s.meta() == meta)
                                        .filter(|s| match s {
                                            Step::Constant { name, .. } => {
                                                let sym = c(name);
                                                defined(sym.as_str())
                                                    || attributed_constants.contains(&sym)
                                            }
                                            Step::Init(_) => true,
                                        })
                                {
                                    steps.push(match s {
                                    Step::Init(e) => {
                                        // Lean's own modules are compiled as builtin: every entry
                                        // runs (LCNF/EmitC.lean's emitDeclInit).
                                        match &e.init_fn {
                                            // spec 002 FR5: a global whose #[lean_export] defines it
                                            // has its entry run, then its own value stored there.
                                            Some(f) if attributed_constants.contains(&c(&e.decl)) => {
                                                format!("init {}, exported {}", c(f), c(&e.decl))
                                            }
                                            Some(f) => {
                                                let g = c(&e.decl);
                                                match parts.scalars.iter().find(|(s, _)| *s == g) {
                                                    Some((_, t)) => format!("init {} -> {g} {t}", c(f)),
                                                    None => format!("init {} -> {g}", c(f)),
                                                }
                                            }
                                            None => match builtin_registration(
                                                &e.decl.to_string(),
                                                ir.decls
                                                    .iter()
                                                    .find(|d| d.name() == &e.decl)
                                                    .and_then(declared_registration_callee)
                                                    .as_deref(),
                                            ) {
                                                // spec 002 FR19: a builtin attribute's registration, run
                                                // from the registry when a port carries its attribute.
                                                Some((decl, kind)) => {
                                                    format!("builtin {} \"{decl}\" {kind}", c(&e.decl))
                                                }
                                                None => format!("init {}", c(&e.decl)),
                                            },
                                        }
                                    }
                                    // spec 002 FR5: a constant whose #[lean_export] defines its
                                    // global, stored at its place.
                                    Step::Constant { name, .. }
                                        if attributed_constants.contains(&c(name)) =>
                                    {
                                        format!("exported {}", c(name))
                                    }
                                    Step::Constant { name, .. } => {
                                        let sym = c(name);
                                        let decl = ir.decls.iter().find(|d| d.name() == name);
                                        if let Some((t, n)) = decl.and_then(boxed_literal) {
                                            format!("constant {sym} \"{name}\" box {t} {n}")
                                        } else {
                                            // spec 002 FR5: a scalar or object constant with no
                                            // Rust port would be evaluated from the IR at run
                                            // time, which a compiled program has none of.
                                            return Err(format!(
                                                "{module}: init!: the computed constant {name} has no Rust port, so its value would come from the IR at run time (a compiled program has none): port it as a #[lean_export] constant (spec 002 FR5)"
                                            ));
                                        }
                                    }
                                });
                                }
                                Ok(steps.join(", "))
                            };
                            let _ = writeln!(
                                out,
                                "    init_steps runtime [{}] meta [{}];",
                                render(false)?,
                                render(true)?
                            );
                        }
                    }
                    out.push_str(&crate::lean_export::check_items(
                        &items, &src, module, &mut check,
                    ));
                    let _ = writeln!(out, "}}\n");
                    // spec 016: a compiler-made function slean's Rust names is a hand-written port
                    // (nothing translates one from its IR).
                    {
                        use slean_ir::interp::Env as _;
                        for d in &ir.decls {
                            let s = env
                                .export_name(d.name())
                                .unwrap_or_else(|| env.symbol_stem(d.name()));
                            if crate::abi::calls::compiler_made(&s)
                                && (rust_refs.contains(&s)
                                    || rust_refs.contains(&format!("{s}___boxed")))
                                && !symbols.contains(&s)
                            {
                                unported.push(format!("{module}: {}", d.name()));
                            }
                        }
                    }
                    Ok(())
                })();
                if let Err(e) = checked_module {
                    fail(e)?;
                }
            }
            if !unported.is_empty() {
                fail(format!(
                    "{mode}: {}: slean's Rust names compiler-made function(s) no port provides (spec 016: port each by hand, or call the public declaration): {}",
                    dir.display(),
                    unported.join(", ")
                ))?;
            }
            // spec 016: a pending #[lean_export] type-checks its own glue.
            for (module, ports) in &pending_by_module {
                let ir = crate::abi::calls::module_ir(&search, module)?;
                let pi = crate::abi::calls::exports::port_items(
                    &tdb, &env, &mut st, module, &ir.decls, ports,
                )?;
                crate::lean_export::check_items(&pi.code, &src, module, &mut check);
            }
            // spec 016: a generated function's attribute follows its IR; a hand-written one that
            // does not is an error.
            if sync_borrows {
                let n_attr = check.fixes.len();
                crate::lean_export::set_attributes(&check.fixes)?;
                let n_flips = crate::lean_export::apply_borrow_flips(&check.borrow_flips)?;
                eprintln!(
                    "abi-gen --sync-borrows: {}: updated {n_attr} #[lean_export] attribute(s) and {n_flips} parameter borrow(s)",
                    dir.display()
                );
            }
            if !check.errors.is_empty() {
                fail(format!(
                    "{mode}: {}: {} #[lean_export] attribute(s) do not match the IR (spec 016):\n  {}",
                    dir.display(),
                    check.errors.len(),
                    check.errors.join("\n  ")
                ))?;
                if !module_init {
                    return Ok(());
                }
            }
            if module_init {
                crate::lean_export::set_attributes(&check.fixes)?;
                write_module_init_table(&dir, &out, &init_chains.module_of_stem)?;
            } else {
                eprintln!(
                    "abi-verify: {}: {} #[lean_export] attributes match the IR",
                    dir.display(),
                    src.exports().count()
                );
                if let Err(e) =
                    check_module_init_table(&dir, &out, &init_chains.module_of_stem, &krate)
                {
                    fail(e)?;
                }
                if !check.fixes.is_empty() {
                    fail(format!(
                        "abi-verify: {}: {} generated attribute(s) differ from the IR's (cargo xtask abi-gen --module-init --crate {krate} rewrites them): {}",
                        dir.display(),
                        check.fixes.len(),
                        check
                            .fixes
                            .iter()
                            .map(|(f, _)| f.args().lean.clone())
                            .collect::<Vec<_>>()
                            .join(", ")
                    ))?;
                }
            }
            stamp(&dir.display().to_string(), tc);
            Ok(())
        })();
        if let Err(e) = checked {
            fail(e)?;
        }
        // The crate's ports the IR cannot back (`--keep-going` only).
        let derived = crate::lean_export::DEFERRED_FAILURES
            .lock()
            .unwrap()
            .as_mut()
            .map(std::mem::take)
            .unwrap_or_default();
        if !derived.is_empty() {
            fail(format!(
                "{mode}: {}: {} port(s) the IR cannot back:\n  {}",
                dir.display(),
                derived.len(),
                derived.join("\n  ")
            ))?;
        }
    }
    // spec 002 FR29: the no-op initializers follow the tables' imports, as just written.
    if module_init {
        init_chains.reread_tables();
    }
    let noop = init_chains.noop_initializers();
    // spec 002 FR29: and every initializer the tables call is defined, by a row or a no-op.
    let missing = init_chains.uninitialized_imports(&noop);
    if !missing.is_empty() {
        fail(format!(
            "abi-verify: {} module(s) whose initializer a module-init table calls have no row in any crate's table and are no no-op initializer (spec 002 FR29), so the toolchain's link leaves `initialize_<M>` unresolved:\n  {}",
            missing.len(),
            missing.join("\n  ")
        ))?;
    }
    // spec 002 FR29: each no-op module's initializers run its imports' (a compiled program, or
    // `runModInit`, calls them by name and expects its imports initialized).
    let chains = match init_chains.noop_chains(&noop) {
        Ok(c) => c,
        Err(e) => {
            fail(e)?;
            String::new()
        }
    };
    let chains_path = std::path::Path::new(NOOP_CHAINS);
    if std::fs::read_to_string(chains_path).ok().as_deref() != Some(chains.as_str()) {
        if module_init {
            std::fs::write(chains_path, &chains).map_err(|e| format!("{NOOP_CHAINS}: {e}"))?;
        } else {
            fail(format!(
                "abi-verify: {NOOP_CHAINS} is not the tables' (cargo xtask abi-gen --module-init rewrites it)"
            ))?;
        }
    }
    let noop_path = std::path::Path::new(NOOP_INITIALIZERS);
    if std::fs::read_to_string(noop_path).ok().as_deref() != Some(noop.as_str()) {
        if module_init {
            std::fs::write(noop_path, noop).map_err(|e| format!("{NOOP_INITIALIZERS}: {e}"))?;
            // A module that leaves the list (or joins it) changes the rows importing it in every
            // crate: a run limited to some crates leaves the others' tables stale (7918ffe96).
            if !only.is_empty() {
                fail(format!(
                    "abi-gen: {NOOP_INITIALIZERS} changed, so every crate's rows may import differently: run `cargo xtask abi-gen --module-init` again without --crate"
                ))?;
            }
        } else {
            fail(format!(
                "abi-verify: {NOOP_INITIALIZERS} is not the tables' (cargo xtask abi-gen --module-init rewrites it)"
            ))?;
        }
    }
    stamp("total", t0);
    drop(fail);
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "abi-verify --keep-going: {} group(s) of mismatches (above)",
            failures.len()
        ))
    }
}

/// spec 016: checks crate `dir`'s module-initializer table against the module tables
/// `exports` (as abi-gen derives them from the IR) holds.
fn check_module_init_table(
    dir: &std::path::Path,
    exports: &str,
    module_of_stem: &std::collections::HashMap<String, String>,
    krate: &str,
) -> Result<(), String> {
    let table = dir.join(crate::module_init::FILE);
    let rewrite = format!("cargo xtask abi-gen --module-init --crate {krate} rewrites it");
    let text = std::fs::read_to_string(&table)
        .map_err(|e| format!("{}: {e} ({rewrite})", table.display()))?;
    let expected = crate::module_init::from_exports(exports, module_of_stem)?;
    let actual =
        crate::module_init::parse(&text).map_err(|e| format!("{}: {e}", table.display()))?;
    match crate::module_init::diff(&expected, &actual) {
        None => Ok(()),
        Some(d) => Err(format!(
            "{}: the module-initializer table differs from the IR (spec 016): {d}\n  ({rewrite})",
            table.display()
        )),
    }
}

/// spec 016: writes crate `dir`'s module-initializer table from the module tables of
/// `exports`.
fn write_module_init_table(
    dir: &std::path::Path,
    exports: &str,
    module_of_stem: &std::collections::HashMap<String, String>,
) -> Result<(), String> {
    let entries = crate::module_init::from_exports(exports, module_of_stem)?;
    let table = dir.join(crate::module_init::FILE);
    std::fs::write(&table, crate::module_init::render(&entries))
        .map_err(|e| format!("{}: {e}", table.display()))?;
    eprintln!("abi-gen: {}: {} modules", table.display(), entries.len());
    Ok(())
}

/// spec 002 FR29: the initializers the module tables call that pure Rust needs none of (an Init
/// or Std module no crate swaps whose initializer only computes constants nothing native reads,
/// `pure_rust_needs_init`), and the modules it flattens into their importers' calls, one C symbol
/// a line, each module's three phases: slean-init defines them ([`NOOP_CHAINS`]), and the link
/// keeps each. `abi-gen --module-init` writes it and abi-verify checks it.
pub(crate) const NOOP_INITIALIZERS: &str = "ports/slean-init/gen/noop-initializers.txt";

/// spec 002 FR29: the initializers of the no-op modules ([`NOOP_INITIALIZERS`]), each running its
/// imports' initializers.
pub(crate) const NOOP_CHAINS: &str = "ports/slean-init/src/noop_chains.rs";

pub(crate) const CONSTANTS_BEGIN: &str =
    "# ---- closed constants: each in its module's `lean_consts` (spec 016) ----";
pub(crate) const CONSTANTS_END: &str = "# ---- end of closed constants ----";

/// A generated section of a ports.txt: its header and end lines.
pub(crate) struct Section {
    pub(crate) begin: &'static str,
    pub(crate) end: &'static str,
}

/// `--check-init-order`: [`crate::abi::calls::init_order`] against Lean's generated C.
fn check_init_order(args: &[String], sysroot: &std::path::Path) -> Result<(), String> {
    use slean_ir::interp::Env;
    use slean_ir::name::{IrPhases, Name, module_init_fn_name};
    let dir = args
        .iter()
        .position(|a| a == "--check-init-order")
        .and_then(|i| args.get(i + 1))
        .map(PathBuf::from)
        .ok_or("--check-init-order needs the directory of Lean's generated C")?;
    // The .oleans of the same build as the C (`<build>/lib/temp` → `<build>/lib/lean`), so that
    // slean's lean-patches are on both sides; the sysroot's otherwise.
    let built = dir.parent().map(|p| p.join("lean")).filter(|p| p.is_dir());
    let search = vec![built.unwrap_or_else(|| sysroot.join("lib").join("lean"))];
    let roots: Vec<Name> = ["Init", "Std", "Lean", "Lake", "LeanExport"]
        .map(Name::from_dotted)
        .to_vec();
    let env = slean_ir::fileenv::FileEnv::open_modules(&roots, &search)?;
    let (mut modules, mut entries, mut bad, mut no_c) = (0, 0, 0, 0);
    let (mut set_diffs, mut constants, mut reordered) = (0, 0, 0);
    let (mut import_diffs, mut imports) = (0, 0);
    for m in env.module_infos()? {
        let module = m.name.to_string();
        let order = match crate::abi::calls::init_schedule(&search, &module) {
            Ok(o) => o,
            Err(e) => {
                println!("{module}: {e}");
                bad += 1;
                continue;
            }
        };
        let mut rel = PathBuf::new();
        for c in module.split('.') {
            rel.push(c);
        }
        rel.set_extension("c");
        let Ok(text) = std::fs::read_to_string(dir.join(&rel)) else {
            no_c += 1;
            continue;
        };
        let runtime = module_init_fn_name(&m.name, None, IrPhases::Runtime);
        let comptime = module_init_fn_name(&m.name, None, IrPhases::Comptime);
        let all = module_init_fn_name(&m.name, None, IrPhases::All);
        let c_name = |f: &Name| env.export_name(f).unwrap_or_else(|| env.symbol_stem(f));
        use crate::abi::calls::Step;
        let expect = |keep: &dyn Fn(&Step) -> bool| -> Vec<String> {
            order
                .iter()
                .filter(|s| keep(s))
                .map(|s| match s {
                    Step::Init(e) => c_name(e.init_fn.as_ref().unwrap_or(&e.decl)),
                    Step::Constant { name, .. } => format!("={}", c_name(name)),
                })
                .collect()
        };
        // `emitInitFn`: a module-system module's runtime initializer runs its non-`meta`
        // declarations, its comptime one the `meta` ones with `isBuiltin := false` (so no builtin
        // `IO Unit` action); another module's single initializer runs all of them.
        let phases = match c_init_calls(&text, &runtime) {
            Some(calls) => vec![
                ("runtime", calls, expect(&|s| !s.meta())),
                (
                    "comptime",
                    c_init_calls(&text, &comptime).unwrap_or_default(),
                    expect(&|s| match s {
                        Step::Init(e) => e.meta && (!e.builtin || e.init_fn.is_some()),
                        Step::Constant { meta, .. } => *meta,
                    }),
                ),
            ],
            None => match c_init_calls(&text, &all) {
                Some(calls) => vec![("all", calls, expect(&|_| true))],
                None => {
                    println!("{module}: no initializer in {}", rel.display());
                    bad += 1;
                    continue;
                }
            },
        };
        modules += 1;
        let mut differs = false;
        // spec 002 FR5: the generated initializers run the imports `ordered_imports` lists, from
        // the header; C's initializers run exactly those, in that order.
        {
            let header = crate::ir_skeleton::import_order_of(&m);
            let stems: std::collections::BTreeSet<&str> =
                header.iter().map(|(s, _)| s.as_str()).collect();
            let lists = crate::ir_skeleton::ordered_imports(&module, &header, &stems, &stems)?;
            let phases: Vec<(&str, Vec<String>, &Vec<&str>)> =
                if c_init_calls(&text, &runtime).is_some() {
                    vec![
                        ("runtime", c_import_calls(&text, &runtime), &lists.runtime),
                        ("comptime", c_import_calls(&text, &comptime), &lists.meta),
                    ]
                } else {
                    vec![("all", c_import_calls(&text, &all), &lists.all)]
                };
            for (phase, c_imports, mine) in phases {
                imports += c_imports.len();
                // An import the header lists twice is initialized twice by C; the second call
                // returns at once (each initializer runs once), so first occurrences decide.
                let mut firsts: Vec<&str> = Vec::new();
                for c in &c_imports {
                    if !firsts.contains(&c.as_str()) {
                        firsts.push(c);
                    }
                }
                if firsts != *mine {
                    differs = true;
                    import_diffs += 1;
                    println!(
                        "{module} ({phase}): C runs the imports as {c_imports:?}; the generated initializer as {mine:?}"
                    );
                }
            }
        }
        for (phase, calls, expected) in phases {
            entries += expected.len();
            constants += calls.iter().filter(|c| c.starts_with('=')).count();
            if expected != calls {
                let mine: std::collections::BTreeSet<&String> =
                    expected.iter().filter(|c| c.starts_with('=')).collect();
                let theirs: std::collections::BTreeSet<&String> =
                    calls.iter().filter(|c| c.starts_with('=')).collect();
                let inits = |v: &[String]| -> Vec<String> {
                    v.iter().filter(|c| !c.starts_with('=')).cloned().collect()
                };
                if mine != theirs {
                    differs = true;
                    set_diffs += 1;
                    let extra: Vec<_> = mine.difference(&theirs).take(3).collect();
                    let missing: Vec<_> = theirs.difference(&mine).take(3).collect();
                    println!(
                        "{module} ({phase}): constants differ: {} extra {extra:?}, {} missing {missing:?}",
                        mine.difference(&theirs).count(),
                        theirs.difference(&mine).count()
                    );
                } else if inits(&expected) != inits(&calls) {
                    differs = true;
                    println!("{module} ({phase}): the init entries' order differs");
                } else {
                    // The same steps, init entries in the same order: only independent steps
                    // (constants a step does not read) are ordered differently.
                    reordered += 1;
                    if args.iter().any(|a| a == "--verbose") {
                        let k = expected
                            .iter()
                            .zip(&calls)
                            .position(|(a, b)| a != b)
                            .unwrap_or(0);
                        println!(
                            "{module} ({phase}): independent steps reordered, first at {k}: {:?} vs {:?}",
                            expected.get(k),
                            calls.get(k)
                        );
                    }
                }
            }
        }
        if differs {
            bad += 1;
        }
    }
    println!(
        "init schedule: {modules} modules with C checked ({entries} steps, {constants} eager constants in C, {imports} import initializer calls); {bad} differ (init entries out of order, other constants, or imports out of header order: {set_diffs} phases with different constant sets, {import_diffs} modules with imports out of order); {reordered} phases order independent steps differently; {no_c} without a C file"
    );
    if bad > 0 {
        return Err(format!("{bad} modules differ"));
    }
    Ok(())
}

/// `--sig`: a compiled function's IR parameters with the Lean binders they match and their Rust
/// types (debugging aid for the skeleton generator).
fn print_sig(
    tdb: &TypeDb,
    env: &slean_ir::fileenv::FileEnv,
    st: &mut slean_term::Local,
    name: &str,
) {
    // `parse_escaped`: a private name's `0` is a numeric component (`_private.M.0.f`).
    let Some(decl) = env
        .decl(&slean_ir::name::Name::parse_escaped(name))
        .and_then(|d| d.ok())
    else {
        println!("{name}: no IR declaration");
        return;
    };
    let Some(rec) = tdb.record(name) else {
        println!("{name}: no constant");
        return;
    };
    let ty = ExprId(tdb.db.consts()[rec as usize].ty);
    let Some(sig) = crate::abi::calls::sig::signature(tdb, st, ty, decl.params().len()) else {
        println!(
            "{name}: the type does not unfold to {} parameters",
            decl.params().len()
        );
        return;
    };
    println!(
        "{name}: {} IR parameters, monad {:?}",
        decl.params().len(),
        sig.monad_name(&tdb)
    );
    for (p, ir) in sig.params.iter().zip(decl.params()) {
        println!(
            "  {:>12} {}{:?}: {}{}",
            tdb.name(p.name),
            if ir.borrow { "@& " } else { "" },
            ir.ty,
            tdb.rust_type_in(st, p.ty, p.depth, 0).rust(),
            if p.from_monad { "   [monad]" } else { "" }
        );
    }
    println!(
        "  -> {:?}: {}",
        decl.result_type(),
        tdb.rust_type_in(st, sig.result, sig.params.len() as u32, 0)
            .rust()
    );
}

/// Prints the IR declarations of `module` whose names contain `pat` (debugging aid).
pub fn dump_ir(lib: &std::path::Path, module: &str, pat: &str) -> Result<(), String> {
    let rel: PathBuf = module.split('.').collect();
    let ir = slean_ir::load::read_ir_file(&lib.join(rel).with_extension("ir"))
        .map_err(|e| e.to_string())?;
    println!(
        "init_decls: {:?}",
        ir.init_decls
            .iter()
            .map(|(a, b)| format!("{a} <- {b}"))
            .collect::<Vec<_>>()
    );
    for d in &ir.decls {
        if let slean_ir::types::Decl::Fdecl {
            name, params, body, ..
        } = d
            && name.to_string().contains(pat)
        {
            println!(
                "def {name} {}:\n{body}",
                params
                    .iter()
                    .map(|p| p.to_string())
                    .collect::<Vec<_>>()
                    .join(" ")
            );
        }
    }
    Ok(())
}

/// A Lean module's initialization code ([`crate::abi::builtins::translate`]): its eagerly
/// evaluated constants and built-in registrations.
fn module_init_code(
    env: &slean_ir::fileenv::FileEnv,
    search: &[PathBuf],
    module: &str,
) -> Result<Option<crate::abi::builtins::Registrations>, String> {
    use crate::abi::calls::Step;
    use slean_ir::name::Name;
    // The eagerly evaluated constants and the init entries, in Lean's order.
    let (mut constants, mut regs): (Vec<Name>, Vec<Name>) = (Vec::new(), Vec::new());
    for step in crate::abi::calls::init_schedule(search, module)? {
        match step {
            Step::Constant { name, .. } => constants.push(name),
            Step::Init(e) => regs.push(e.decl),
        }
    }
    let ir = crate::abi::calls::module_ir(search, module)?;
    if constants.is_empty() && !regs.iter().any(crate::abi::builtins::is_registration) {
        return Ok(None);
    }
    Ok(Some(crate::abi::builtins::translate(
        env, &ir, &constants, &regs,
    )))
}

/// The file environment of Lean's modules, for the callees' signatures.
fn lean_file_env(
    lib: &std::path::Path,
    modules: &[String],
) -> Result<slean_ir::fileenv::FileEnv, String> {
    let roots: Vec<slean_ir::name::Name> = modules
        .iter()
        .filter(|m| m.starts_with("Lean"))
        .map(|m| slean_ir::name::Name::from_dotted(m))
        .collect();
    slean_ir::fileenv::FileEnv::open_modules(&roots, &[lib.to_path_buf()])
}

/// `--registrations [MODULE]`: translates every Lean module's initialization code (eager
/// constants and built-in registrations) to Rust and reports what the translator does not handle
/// (with MODULE, prints that module's code).
pub fn registrations_report(
    lib: &std::path::Path,
    modules: &[String],
    show: Option<&str>,
) -> Result<(), String> {
    let search = vec![lib.to_path_buf()];
    let env = lean_file_env(lib, modules)?;
    let (mut ok, mut bad) = (0usize, 0usize);
    let mut reasons: std::collections::BTreeMap<String, usize> = Default::default();
    for m in modules.iter().filter(|m| m.starts_with("Lean")) {
        if show.is_some_and(|s| s != m.as_str()) {
            continue;
        }
        let Some(r) = module_init_code(&env, &search, m)? else {
            continue;
        };
        ok += r.translated.len();
        bad += r.unsupported.len();
        for (_, why) in &r.unsupported {
            *reasons.entry(why.chars().take(80).collect()).or_default() += 1;
        }
        if show.is_some() {
            println!("{}", r.code);
        }
    }
    println!("initialization code: {ok} constants and registrations translated, {bad} not handled");
    for (why, n) in reasons.iter().take(20) {
        println!("  {n} x {why}");
    }
    Ok(())
}

fn sync_lean_types(sysroot: &std::path::Path) -> Result<(), String> {
    let lib = sysroot.join("lib").join("lean");
    let mut tdb = TypeDb::load(&lib)?;
    tdb.find_derived(&[lib.clone()])?;
    let updates_file = std::path::Path::new("xtask/src/abi/updates.txt");
    if let Ok(text) = std::fs::read_to_string(updates_file) {
        tdb.updates = text
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(String::from)
            .collect();
    }
    let list = |path: &str| -> rustc_hash::FxHashSet<String> {
        std::fs::read_to_string(path)
            .unwrap_or_default()
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(String::from)
            .collect()
    };
    let (withs, types) = (list(WITH_USED), list(TYPES_USED));
    if !withs.is_empty() {
        tdb.keep_withs = Some(withs);
    }
    if !types.is_empty() {
        tdb.keep_types = Some(types);
    }
    let (views, markers) = tdb.emit_safe_views(&|_: &str| true);
    let mut code = views.files.clone();
    derived_hash_eq(&tdb, &lib, &markers, &mut code)?;
    for (m, k) in &markers {
        code.entry(m.clone()).or_default().push_str(&format!(
            "/// The kind markers of this module's types (`lean_obj::Kind`).\npub mod kinds {{\n{k}}}\n"
        ));
    }
    let mut synced = 0usize;
    for m in &tdb.modules {
        let gen_code = code.get(m).map_or("", String::as_str);
        let has_types = gen_code.contains("lean_structure!")
            || gen_code.contains("lean_inductive!")
            || gen_code.contains("lean_enum!")
            || gen_code.contains(", represented by its field `");
        if crate::lean_types_check::migrated_file(m).is_some() || has_types {
            if crate::lean_types_check::sync_module(m, gen_code)? {
                synced += 1;
                eprintln!("abi-gen --sync-lean-types: synced {m}");
            }
        }
    }
    eprintln!("abi-gen --sync-lean-types: updated {synced} modules");
    Ok(())
}

/// spec 016: lean-types' items against the IR (`cargo xtask abi-verify`): every module's
/// `#[lean_struct]`/`#[lean_enum]` items in `ports/lean-types/src/<module path>.rs` against the
/// module's view from its .olean (nothing regenerates them; lean-types' prelude and lean-glue are
/// hand-maintained too, the compiler checking them).
fn verify_lean_types(sysroot: &std::path::Path, keep_going: bool) -> Result<(), String> {
    let lib = sysroot.join("lib").join("lean");
    let mut tdb = TypeDb::load(&lib)?;
    // The instances Lean's deriving handlers generated, which lean-derive derives (spec 002 FR17).
    tdb.find_derived(&[lib.clone()])?;
    // spec 016: the in-place field updates asked for, one `<structure>.<field>` a line.
    let updates_file = std::path::Path::new("xtask/src/abi/updates.txt");
    if let Ok(text) = std::fs::read_to_string(updates_file) {
        tdb.updates = text
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(String::from)
            .collect();
    }
    // spec 016: the views are only of the types the workspace names and the ones they reach,
    // with the updates it calls.
    let list = |path: &str| -> rustc_hash::FxHashSet<String> {
        std::fs::read_to_string(path)
            .unwrap_or_default()
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(String::from)
            .collect()
    };
    let (withs, types) = (list(WITH_USED), list(TYPES_USED));
    if !withs.is_empty() {
        tdb.keep_withs = Some(withs);
    }
    if !types.is_empty() {
        tdb.keep_types = Some(types);
    }
    let (views, markers) = tdb.emit_safe_views(&|_: &str| true);
    let emitted = tdb.updates_emitted.lock().unwrap().clone();
    let mut unknown: Vec<&String> = tdb
        .updates
        .iter()
        .filter(|u| !emitted.contains(*u))
        .collect();
    if !unknown.is_empty() {
        unknown.sort();
        return Err(format!(
            "abi-verify: {} names no object field of a structure with a safe view: {}",
            updates_file.display(),
            unknown
                .iter()
                .map(|u| u.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    let mut code = views.files.clone();
    // The derived instances' impls join their modules' views.
    derived_hash_eq(&tdb, &lib, &markers, &mut code)?;
    for (m, k) in &markers {
        code.entry(m.clone()).or_default().push_str(&format!(
            "/// The kind markers of this module's types (`lean_obj::Kind`).\npub mod kinds {{\n{k}}}\n"
        ));
    }
    let mut checked = 0;
    // `--keep-going`: every module's mismatch, not only the first.
    let mut failures = Vec::new();
    for m in &tdb.modules {
        let r = match crate::lean_types_check::migrated_file(m) {
            Some(_) => {
                checked += 1;
                crate::lean_types_check::verify(m, code.get(m).map_or("", String::as_str))
            }
            None if code.get(m).is_some_and(|c| {
                c.contains("lean_structure!")
                    || c.contains("lean_inductive!")
                    || c.contains("lean_enum!")
            }) =>
            {
                Err(format!(
                    "abi-verify: {m} has types but no file in ports/lean-types/src"
                ))
            }
            None => Ok(()),
        };
        match r {
            Err(e) if keep_going => {
                eprintln!("{e}");
                failures.push(m.clone());
            }
            r => r?,
        }
    }
    if !failures.is_empty() {
        return Err(format!(
            "abi-verify: ports/lean-types: {} of {checked} modules' items differ from the IR (above)",
            failures.len()
        ));
    }
    eprintln!("abi-verify: ports/lean-types: {checked} modules' items match the IR");
    Ok(())
}

/// Whether the kind marker `pub struct {rust};` in a module's markers carries every one of
/// `derives` in its attributes (those between the previous marker and it).
fn marker_derives(markers: &str, rust: &str, derives: &[&str]) -> bool {
    let end = format!("pub struct {rust};");
    let mut attrs = String::new();
    for l in markers.lines().map(str::trim) {
        if l == end {
            return derives.iter().all(|d| attrs.contains(d));
        }
        if l.starts_with("pub struct ") {
            attrs.clear();
        } else {
            attrs.push_str(l);
            attrs.push('\n');
        }
    }
    false
}

/// Hash/Eq from derived instances (spec 016): for every non-generic emitted type `N` whose
/// module compiles `<ns>.instHashable<L>.hash` and `<ns>.instBEq<L>.beq` (what `deriving
/// Hashable, BEq` names them), a `HashEq` impl in the type's module: lean-derive's `Hashable`
/// and `BEq` when Lean derives both, else calling the instances through lean-glue, whose imports
/// are slots (spec 016): the port that exports an instance registers its Rust function, called
/// directly from the first lookup on, without the C entry and its dispatch. Returns the glue lines.
fn derived_hash_eq(
    tdb: &TypeDb,
    lib: &std::path::Path,
    markers: &std::collections::BTreeMap<String, String>,
    code: &mut std::collections::BTreeMap<String, String>,
) -> Result<String, String> {
    use slean_ir::types::{Decl, IrType};
    let search = vec![lib.to_path_buf()];
    // Hand-written in lean-types' hash_eq.rs (their instances are externs or computed fields), the
    // Name ids (their derived instances written out natively: a call through lean-glue per key
    // otherwise), and the Meta caches' keys and `DiscrTree.Key`, read in place through the derive
    // traits (a probe per `isDefEq`/`whnf`/`inferType` cache lookup and per discrimination tree edge).
    let hand = [
        "Lean.Name",
        "Lean.Level",
        "Lean.Expr",
        "Lean.FVarId",
        "Lean.MVarId",
        "Lean.LevelMVarId",
        "Lean.Meta.Sym.ExprPtr",
        "Lean.Meta.ExprConfigCacheKey",
        "Lean.Meta.InfoCacheKey",
        "Lean.Meta.DefEqCacheKey",
        "Lean.Meta.DiscrTree.Key",
        "Lean.Meta.Origin",
    ];
    let mut glue = String::new();
    let mut decls_of: std::collections::BTreeMap<String, rustc_hash::FxHashMap<String, Decl>> =
        Default::default();
    let mut names: Vec<String> = tdb.emitted.iter().flatten().cloned().collect();
    names.sort();
    for n in names {
        if hand.contains(&n.as_str()) || n.contains("_@") || n.starts_with("_private") {
            continue;
        }
        let Some(ind) = tdb.inductive(&n) else {
            continue;
        };
        // Lake's compiled instances are not in every binary that links lean-glue.
        if ind.module.starts_with("Lake") {
            continue;
        }
        let Some(path) = tdb.view_path(&n) else {
            continue;
        };
        let rust = path.rsplit("::").next().unwrap_or_default().to_string();
        let non_generic = markers
            .get(&ind.module)
            .is_some_and(|m| m.lines().any(|l| l.trim() == format!("pub struct {rust};")));
        if !non_generic {
            continue;
        }
        let (ns, last) = match n.rsplit_once('.') {
            Some((ns, last)) => (format!("{ns}."), last.to_string()),
            None => (String::new(), n.clone()),
        };
        if !decls_of.contains_key(&ind.module) {
            let ir = crate::abi::calls::module_ir(&search, &ind.module)?;
            decls_of.insert(
                ind.module.clone(),
                ir.decls
                    .into_iter()
                    .map(|d| (d.name().to_string(), d))
                    .collect(),
            );
        }
        let decls = &decls_of[&ind.module];
        // The instance's function: `<inst>.hash` / `<inst>.beq` when derived, or its single
        // `<inst>._private_N` when the instance's body is a private definition.
        let find = |inst: String, field: &str, arity: usize, ret: IrType| -> Option<String> {
            let prefix = format!("{inst}.");
            let found: Vec<&String> = decls
                .iter()
                .filter(|(name, d)| {
                    name.strip_prefix(prefix.as_str()).is_some_and(|rest| {
                        rest == field
                            || rest.strip_prefix("_private_").is_some_and(|k| !k.is_empty() && k.bytes().all(|c| c.is_ascii_digit()))
                    }) && matches!(d, Decl::Fdecl { params, ty, .. } if params.len() == arity && *ty == ret)
                })
                .map(|(name, _)| name)
                .collect();
            if found.len() == 1 {
                return Some(found[0].clone());
            }
            // `instance : Hashable T := ⟨T.hash⟩`: the instance's closed term is a partial
            // application of the function (its `_boxed` form) to no arguments.
            let closed = decls
                .get(&format!("{inst}._closed_0"))
                .or_else(|| decls.get(&inst))?;
            let Decl::Fdecl { body, .. } = closed else {
                return None;
            };
            let [slean_ir::types::Instr::Vdecl(_, _, slean_ir::types::Expr::Pap(f, args))] =
                body.instrs.as_slice()
            else {
                return None;
            };
            let f = f.to_string();
            let f = f.strip_suffix("._boxed").unwrap_or(&f).to_string();
            (args.is_empty()
                && matches!(decls.get(&f), Some(Decl::Fdecl { params, ty, .. }) if params.len() == arity && *ty == ret))
                .then_some(f)
        };
        let (Some(hash_fn), Some(beq_fn)) = (
            find(format!("{ns}instHashable{last}"), "hash", 1, IrType::UInt64),
            find(format!("{ns}instBEq{last}"), "beq", 2, IrType::UInt8),
        ) else {
            continue;
        };
        let (
            Some(Decl::Fdecl {
                params: hp, ty: ht, ..
            }),
            Some(Decl::Fdecl {
                params: bp, ty: bt, ..
            }),
        ) = (decls.get(&hash_fn), decls.get(&beq_fn))
        else {
            continue;
        };
        if hp.len() != 1 || *ht != IrType::UInt64 || bp.len() != 2 || *bt != IrType::UInt8 {
            continue;
        }
        // spec 016: Lean derives both instances (the kind marker carries lean-derive's `BEq`
        // and `Hashable`), so the derive traits lean-types implements are the instances compiled
        // code calls (the derived pass exports exactly them, spec 002 FR17): `HashEq` calls them
        // in place, with no C call through lean-glue (PLAN Phase 1 #4: lean-glue keeps only what
        // it can't reach in Rust).
        if marker_derives(
            &markers[&ind.module],
            &rust,
            &["lean_derive::BEq", "lean_derive::Hashable"],
        ) {
            code.entry(ind.module.clone()).or_default().push_str(&format!(
                "/// `Hash`/`Eq` of [`{rust}`] from Lean's derived instances, lean-derive's (spec 016).\nimpl lean_obj::HashEq for kinds::{rust} {{\n    fn lean_hash(o: &lean_obj::Obj) -> u64 {{\n        crate::derive::Hashable::hash(<{rust} as lean_obj::Value>::cast_ref(o))\n    }}\n    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {{\n        crate::derive::BEq::beq(\n            <{rust} as lean_obj::Value>::cast_ref(a),\n            <{rust} as lean_obj::Value>::cast_ref(b),\n        )\n    }}\n}}\n\n"
            ));
            continue;
        }
        let arg = |borrow: bool, x: &str| {
            if borrow {
                format!("{x}: &lean_obj::Obj")
            } else {
                format!("{x}: lean_obj::Obj")
            }
        };
        let pass = |borrow: bool, x: &str| {
            if borrow {
                x.to_string()
            } else {
                format!("{x}.clone()")
            }
        };
        let hsym = slean_ir::name::Name::from_dotted(&hash_fn).mangle("l_");
        let bsym = slean_ir::name::Name::from_dotted(&beq_fn).mangle("l_");
        glue.push_str(&format!(
            "    /// `{hash_fn}`\n    #[slot]\n    pub fn {hsym}({}) -> u64 = \"{hsym}\";\n    /// `{beq_fn}`\n    #[slot]\n    pub fn {bsym}({}, {}) -> bool = \"{bsym}\";\n",
            arg(hp[0].borrow, "x"),
            arg(bp[0].borrow, "a"),
            arg(bp[1].borrow, "b")
        ));
        code.entry(ind.module.clone()).or_default().push_str(&format!(
            "/// `Hash`/`Eq` of [`{rust}`] from Lean's instances (spec 016).\nimpl lean_obj::HashEq for kinds::{rust} {{\n    fn lean_hash(o: &lean_obj::Obj) -> u64 {{\n        lean_glue::instances::{hsym}({})\n    }}\n    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {{\n        lean_glue::instances::{bsym}({}, {})\n    }}\n}}\n\n",
            pass(hp[0].borrow, "o"),
            pass(bp[0].borrow, "a"),
            pass(bp[1].borrow, "b")
        ));
    }
    Ok(glue)
}

/// spec 016: the C symbols of the declarations a crate's ports.txt records unreferenced
/// (`# unreferenced (…): NAME`, spec 040).
fn unreferenced_symbols(ports: &str) -> std::collections::HashSet<String> {
    ports
        .lines()
        .map(str::trim)
        .filter_map(|l| {
            let (_, name) = l.strip_prefix("# unreferenced (")?.split_once("): ")?;
            Some(slean_ir::name::Name::parse_escaped(name.trim()).mangle("l_"))
        })
        .collect()
}

/// spec 016: whether forward `sym` is a declaration recorded unreferenced, or its boxed or
/// `_redArg` form: nothing calls the original, and the IR interpreter compiles a declaration with
/// no native symbol from its IR.
fn dead_forward(sym: &str, dead: &std::collections::HashSet<String>) -> bool {
    let s = sym.strip_suffix("___boxed").unwrap_or(sym);
    let s = s.strip_suffix("___redArg").unwrap_or(s);
    dead.contains(s)
}
/// The search path whose IR gives Init's and Std's init schedules.
fn search_for_inits(sysroot: &std::path::Path) -> Vec<PathBuf> {
    vec![sysroot.join("lib").join("lean")]
}

/// spec 002 FR29: the C symbols of the Lean globals Rust code reads, in every crate
/// (`static X: T = "l_x";`: `import!` statics, generated constants' globals).
pub(crate) fn rust_read_globals() -> std::collections::HashSet<String> {
    let mut rust_read = std::collections::HashSet::new();
    let mut stack = crate::util::crate_roots(&crate::util::repo_root());
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                if p.file_name().is_some_and(|n| n != "target" && n != "tests") {
                    stack.push(p);
                }
                continue;
            }
            if p.extension().is_none_or(|x| x != "rs") {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(&p) else {
                continue;
            };
            for line in text.lines() {
                let t = line.trim();
                if !(t.starts_with("static ") || t.starts_with("pub static ")) {
                    continue;
                }
                if let Some((_, rest)) = t.split_once("= \"l_")
                    && let Some((sym, _)) = rest.split_once('"')
                {
                    rust_read.insert(format!("l_{sym}"));
                }
            }
        }
    }
    rust_read
}

/// spec 002 FR29: whether pure Rust needs `module`'s initializer: an `[init]` step of its own
/// (in all of Init and Std, only Init.Data.Random's), or a global Rust reads. A module whose
/// initializer only computes constants nothing native reads needs none (its constants are
/// computed where they are used).
pub(crate) fn pure_rust_needs_init(
    search: &[PathBuf],
    module: &str,
    rust_read: &std::collections::HashSet<String>,
) -> bool {
    let steps = crate::abi::calls::init_schedule(search, module).unwrap_or_default();
    if steps
        .iter()
        .any(|s| matches!(s, crate::abi::calls::Step::Init(_)))
    {
        return true;
    }
    crate::abi::calls::module_ir(search, module)
        .map(|ir| {
            ir.decls.iter().any(|d| {
                matches!(d, slean_ir::types::Decl::Fdecl { params, .. } if params.is_empty())
                    && rust_read.contains(&d.name().mangle("l_"))
            })
        })
        .unwrap_or(true)
}

/// spec 002 FR29: the imports of the module-init tables' rows (`(module, imports)`) whose
/// initializer `defined` says nothing defines, each with the rows importing it.
fn undefined_initializers(
    rows: &[(String, Vec<String>)],
    defined: impl Fn(&str) -> bool,
) -> Vec<String> {
    let mut importers: std::collections::BTreeMap<&str, Vec<&str>> = Default::default();
    for (module, imports) in rows {
        for m in imports {
            if !defined(m) {
                importers.entry(m).or_default().push(module);
            }
        }
    }
    importers
        .into_iter()
        .map(|(m, by)| format!("{m} (imported by {})", by.join(", ")))
        .collect()
}

/// spec 002 FR29: which Init and Std modules have something to initialize, for the initializer
/// chains of the export glue. A module's compiled initializer runs its imports' initializers and
/// then its own steps (`[init]`, `builtin_initialize`, the constants it computes); one with no
/// steps that no crate swaps initializes nothing of its own, so a call to it is replaced, in
/// place, by calls to its imports, recursively and in the same order (a plain omission would skip
/// the `[init]` modules behind it: perf-jit's caveat). A swapped module (Rust initializer) and an
/// unswapped one with steps are called as before.
struct InitChains {
    /// stem (`Init_Data_List_Lemmas`) -> module name
    module_of_stem: std::collections::HashMap<String, String>,
    /// module name -> its imports' stems, with their `meta` flag, in header order
    imports: std::collections::HashMap<String, Vec<(String, bool)>>,
    /// the modules the crates' module-initializer tables swap (initialized in Rust)
    rust: std::collections::BTreeSet<String>,
    search: Vec<PathBuf>,
    /// the C symbols of Lean globals Rust code reads (`static X: T = "l_x";`, in every crate)
    rust_read: std::collections::HashSet<String>,
    work: std::cell::RefCell<std::collections::HashMap<String, bool>>,
    reach_memo:
        std::cell::RefCell<std::collections::HashMap<String, std::collections::BTreeSet<String>>>,
}

/// spec 016: the modules the crates' module-initializer tables swap.
pub(crate) fn swapped_modules() -> std::collections::BTreeSet<String> {
    let mut rust = std::collections::BTreeSet::new();
    if let Ok(dirs) = crate::util::read_crate_dirs(std::path::Path::new(".")) {
        for d in dirs.flatten() {
            rust.extend(
                crate::module_init::tables_of(&d.path())
                    .into_iter()
                    .map(|e| e.module),
            );
        }
    }
    rust
}

impl InitChains {
    fn new(env: &slean_ir::fileenv::FileEnv, search: &[PathBuf]) -> Result<Self, String> {
        use slean_ir::name::{IrPhases, module_init_fn_name};
        let mut module_of_stem = std::collections::HashMap::new();
        let mut imports = std::collections::HashMap::new();
        for m in env.module_infos()?.iter() {
            let stem = module_init_fn_name(&m.name, m.package.as_deref(), IrPhases::All)
                .trim_start_matches("initialize_")
                .to_string();
            module_of_stem.insert(stem, m.name.to_string());
            imports.insert(m.name.to_string(), crate::ir_skeleton::import_order_of(m));
        }
        let rust_read = rust_read_globals();
        let chains = InitChains {
            module_of_stem,
            imports,
            rust: swapped_modules(),
            rust_read,
            search: search.to_vec(),
            work: Default::default(),
            reach_memo: Default::default(),
        };
        if let Ok(path) = std::env::var("SLEAN_INIT_REPORT") {
            chains.write_report(std::path::Path::new(&path));
        }
        Ok(chains)
    }

    /// The swapped modules read again from the tables, which `--module-init` writes before the
    /// no-op list is computed: a module given its first row leaves the list in the same run.
    fn reread_tables(&mut self) {
        self.rust = swapped_modules();
        self.work.borrow_mut().clear();
        self.reach_memo.borrow_mut().clear();
    }

    /// Whether `module`'s compiled initializer has steps of its own (`init_schedule`); an
    /// unreadable schedule counts as steps.
    fn has_steps(&self, module: &str) -> bool {
        if let Some(&w) = self.work.borrow().get(module) {
            return w;
        }
        // Steps of its own (`[init]`, computed constants), or a global Rust reads: a closed term
        // or a simple ground value is no init step of slean's (Rust computes its own on demand),
        // but Lean's C initializer stores it, and a Rust reader of the global (a swapped module's
        // generated constant, an `import!` static) needs it stored first. A compiled reader is
        // safe either way: its own initializer runs its imports'.
        let w = crate::abi::calls::init_schedule(&self.search, module)
            .map(|s| !s.is_empty())
            .unwrap_or(true)
            || crate::abi::calls::module_ir(&self.search, module)
                .map(|ir| {
                    ir.decls.iter().any(|d| {
                        matches!(d, slean_ir::types::Decl::Fdecl { params, .. } if params.is_empty())
                            && self.rust_read.contains(&d.name().mangle("l_"))
                    })
                })
                .unwrap_or(true);
        self.work.borrow_mut().insert(module.to_string(), w);
        w
    }

    /// [`NOOP_INITIALIZERS`]' text: every initializer the crates' module-initializer tables call
    /// (their modules' imports) of a module no crate swaps that pure Rust needs no initializer of,
    /// and transitively the imports of such a module that are such modules too, in each of its
    /// three phases. A flattened module's initializer is called by nothing (its importers call its
    /// imports' instead), but `runModInit` looks every imported module's up by name: one it
    /// finds none of makes every module importing it non-native, and slean defined none for 812
    /// Init and Std modules, which put `Lean.Elab.Tactic.RCases` and its `register_option` among
    /// the non-native ones of every `import Lean`. `meta_initialize_<M>` too, though no table calls it:
    /// `runInitAttrs` looks a module's phase initializers up by name (`runModInit`), the comptime
    /// one for a module-system file's plain imports, and since v4.37 a module it finds none of
    /// makes every module importing it non-native (`noNative`). A missing no-op `meta_initialize_`
    /// had `Lean.Elab.Tactic.RCases`' `register_option` run a second time, interpreted, in every
    /// module-system file importing it ("Option already exists").
    fn noop_initializers(&self) -> String {
        let mut stems = std::collections::BTreeSet::new();
        if let Ok(dirs) = crate::util::read_crate_dirs(std::path::Path::new(".")) {
            for d in dirs.flatten() {
                for e in crate::module_init::tables_of(&d.path()) {
                    stems.extend(e.imports.iter().map(|m| lean_abi::module_initializer(m)));
                }
            }
        }
        let rust_read = rust_read_globals();
        let mut noop = std::collections::BTreeSet::new();
        let mut seen = std::collections::HashSet::new();
        // The tables' calls are flattened (a module with nothing to initialize is replaced by its
        // imports), so the walk starts from the swapped modules' header imports too.
        let mut work: Vec<String> = stems.into_iter().collect();
        for m in &self.rust {
            if let Some(imports) = self.imports.get(m) {
                work.extend(imports.iter().map(|(s, _)| s.clone()));
            }
        }
        while let Some(stem) = work.pop() {
            if !seen.insert(stem.clone()) {
                continue;
            }
            let Some(m) = self.module_of_stem.get(&stem) else {
                continue;
            };
            let init_std =
                m == "Init" || m == "Std" || m.starts_with("Init.") || m.starts_with("Std.");
            if !init_std
                || self.rust.contains(m)
                || pure_rust_needs_init(&self.search, m, &rust_read)
            {
                continue;
            }
            if let Some(imports) = self.imports.get(m) {
                work.extend(imports.iter().map(|(s, _)| s.clone()));
            }
            noop.insert(stem);
        }
        let mut out = String::from(
            "# Generated by `cargo xtask abi-gen --module-init` (spec 002 FR29); do not edit.\n",
        );
        for stem in &noop {
            out.push_str(&format!(
                "initialize_{stem}\nruntime_initialize_{stem}\nmeta_initialize_{stem}\n"
            ));
        }
        out
    }

    /// [`NOOP_CHAINS`]' text: for each no-op module of `noop` ([`NOOP_INITIALIZERS`]' text), its
    /// initializers (`lean_obj::export!` with no steps) running its imports' in emitInitFn's order:
    /// all of them in `initialize_<M>`, the non-`meta` ones in its runtime phase and the `meta` ones
    /// in its comptime phase, each once (the macro's guard). A compiled program's initializer, or
    /// `runModInit`, calls a module's by name and expects its imports initialized (the bare no-op
    /// left Std.Time.Zoned.TimeZone's `GMT` NULL in compiled http tests). Every import must have an
    /// initializer: a table row or another no-op module.
    fn noop_chains(&self, noop: &str) -> Result<String, String> {
        let stems: Vec<&str> = noop
            .lines()
            .filter_map(|l| l.strip_prefix("initialize_"))
            .collect();
        let noop_stems: std::collections::BTreeSet<&str> = stems.iter().copied().collect();
        let defined = |s: &str| {
            noop_stems.contains(s)
                || self
                    .module_of_stem
                    .get(s)
                    .is_some_and(|m| self.rust.contains(m))
        };
        let mut out = String::from(
            "//! Generated by `cargo xtask abi-gen --module-init` (spec 002 FR29); do not edit.\n\
             //! The initializers of the Init and Std modules pure Rust needs none of (gen/noop-initializers.txt):\n\
             //! each runs its imports' initializers, once, as Lean's compiled initializer does.\n\n",
        );
        let mut undefined = Vec::new();
        for stem in &stems {
            let Some(m) = self.module_of_stem.get(*stem) else {
                continue;
            };
            let (mut all, mut runtime, mut meta) = (Vec::new(), Vec::new(), Vec::new());
            for (s, is_meta) in self.imports.get(m).map(Vec::as_slice).unwrap_or_default() {
                if !defined(s) {
                    undefined.push(format!(
                        "{m} imports {}",
                        self.module_of_stem.get(s).unwrap_or(s)
                    ));
                    continue;
                }
                if !all.contains(s) {
                    all.push(s.clone());
                }
                let phase = if *is_meta { &mut meta } else { &mut runtime };
                if !phase.contains(s) {
                    phase.push(s.clone());
                }
            }
            let ident = m.replace('.', "_").to_lowercase();
            out.push_str(&format!(
                "lean_obj::export! {{\n    module {ident} = {m:?};\n    initializers runtime_initialize_{stem}, meta_initialize_{stem}, initialize_{stem};\n    imports [\n"
            ));
            for s in &all {
                out.push_str(&format!(
                    "        {s}: runtime_initialize_{s}, initialize_{s};\n"
                ));
            }
            let phase = |l: &[String]| {
                l.iter()
                    .map(|s| format!("runtime_initialize_{s}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            out.push_str(&format!(
                "    ];\n    phases runtime [{}] meta [{}];\n    globals [];\n    scalar_globals [];\n    init_steps runtime [] meta [];\n}}\n",
                phase(&runtime),
                phase(&meta)
            ));
        }
        if !undefined.is_empty() {
            return Err(format!(
                "abi-gen: {} import(s) of no-op modules have no initializer (no row, no no-op; spec 002 FR29):\n  {}",
                undefined.len(),
                undefined.join("\n  ")
            ));
        }
        Ok(out)
    }

    /// spec 002 FR29: the modules whose initializer a table row calls (an import of a swapped module)
    /// that nothing defines: no crate's table has a row for it and `noop` ([`NOOP_INITIALIZERS`]'
    /// text) does not provide it. Each, with the rows importing it, would be an unresolved
    /// `initialize_<M>` at the toolchain's link (bug-log #43: new v4.37 modules no table had yet).
    fn uninitialized_imports(&self, noop: &str) -> Vec<String> {
        let provided: std::collections::BTreeSet<&str> = noop
            .lines()
            .filter_map(|l| l.strip_prefix("initialize_"))
            .filter_map(|stem| self.module_of_stem.get(stem).map(String::as_str))
            .collect();
        let mut rows = Vec::new();
        if let Ok(dirs) = crate::util::read_crate_dirs(std::path::Path::new(".")) {
            for d in dirs.flatten() {
                rows.extend(
                    crate::module_init::tables_of(&d.path())
                        .into_iter()
                        .map(|e| (e.module, e.imports)),
                );
            }
        }
        undefined_initializers(&rows, |m| self.rust.contains(m) || provided.contains(m))
    }

    /// Diagnostics (`SLEAN_INIT_REPORT=<file>`): each Init and Std module's `[init]` steps,
    /// computed constants, and globals Rust reads (hand-written code, generated code).
    fn write_report(&self, path: &std::path::Path) {
        use std::fmt::Write as _;
        let mut hand = std::collections::HashSet::new();
        let mut stack = crate::util::crate_roots(std::path::Path::new("."));
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            for e in entries.flatten() {
                let p = e.path();
                if p.is_dir() {
                    if p.file_name()
                        .is_some_and(|n| n != "target" && n != "tests" && n != "gen")
                    {
                        stack.push(p);
                    }
                    continue;
                }
                if p.extension().is_none_or(|x| x != "rs") {
                    continue;
                }
                let Ok(text) = std::fs::read_to_string(&p) else {
                    continue;
                };
                for line in text.lines() {
                    let t = line.trim();
                    if !(t.starts_with("static ") || t.starts_with("pub static ")) {
                        continue;
                    }
                    if let Some((_, rest)) = t.split_once("= \"l_")
                        && let Some((sym, _)) = rest.split_once('"')
                    {
                        hand.insert(format!("l_{sym}"));
                    }
                }
            }
        }
        let mut out = String::from(
            "module\tinit_steps\tconstant_steps\thand_read\tgen_read\trust_initialized\tpublic_constants\n",
        );
        let mut modules: Vec<&String> = self.imports.keys().collect();
        modules.sort();
        for m in modules {
            if !(m == "Init" || m == "Std" || m.starts_with("Init.") || m.starts_with("Std.")) {
                continue;
            }
            let (mut inits, mut consts) = (0, 0);
            // The computed constants compiled code outside the module can name (not its closed
            // terms, not private ones).
            let mut public = Vec::new();
            if let Ok(steps) = crate::abi::calls::init_schedule(&self.search, m) {
                for st in &steps {
                    match st {
                        crate::abi::calls::Step::Init(_) => inits += 1,
                        crate::abi::calls::Step::Constant { name, .. } => {
                            consts += 1;
                            let n = name.to_string();
                            if !n.contains("._closed_") && !n.starts_with("_private.") {
                                public.push(n);
                            }
                        }
                    }
                }
            }
            let (mut h, mut g) = (0, 0);
            if let Ok(ir) = crate::abi::calls::module_ir(&self.search, m) {
                for d in &ir.decls {
                    if !matches!(d, slean_ir::types::Decl::Fdecl { params, .. } if params.is_empty())
                    {
                        continue;
                    }
                    let sym = d.name().mangle("l_");
                    if hand.contains(&sym) {
                        h += 1;
                    } else if self.rust_read.contains(&sym) {
                        g += 1;
                    }
                }
            }
            let _ = writeln!(
                out,
                "{m}\t{inits}\t{consts}\t{h}\t{g}\t{}\t{}",
                self.rust.contains(m),
                public.join(",")
            );
        }
        let _ = std::fs::write(path, out);
    }

    /// `stems` with each call to an Init or Std module that has nothing to initialize replaced
    /// by calls to its imports (`runtime`: its non-`meta` imports, as `runtime_initialize` runs).
    fn flatten(&self, stems: &[String], runtime: bool) -> Vec<String> {
        let mut out = vec![];
        let mut seen = std::collections::BTreeSet::new();
        for s in stems {
            self.visit(s, runtime, &mut seen, &mut out);
        }
        // A module an earlier call's initializer reaches (one of its transitive imports, through
        // the edges that phase follows) is initialized by then: its own call does nothing. Only
        // an earlier call counts: initialization order decides the environment extensions'
        // order, which the modules a build writes record.
        let reach: Vec<std::collections::BTreeSet<String>> =
            out.iter().map(|s| self.reach(s, runtime)).collect();
        out.iter()
            .enumerate()
            .filter(|(i, s)| !reach[..*i].iter().any(|r| r.contains(*s)))
            .map(|(_, s)| s.clone())
            .collect()
    }

    /// The stems of every module `stem`'s module transitively imports (`runtime`: through
    /// non-`meta` imports only, as `runtime_initialize` runs).
    fn reach(&self, stem: &str, runtime: bool) -> std::collections::BTreeSet<String> {
        let key = format!("{runtime}:{stem}");
        if let Some(r) = self.reach_memo.borrow().get(&key) {
            return r.clone();
        }
        let mut out = std::collections::BTreeSet::new();
        let mut stack = vec![stem.to_string()];
        while let Some(s) = stack.pop() {
            let Some(m) = self.module_of_stem.get(&s) else {
                continue;
            };
            for (imp, meta) in self.imports.get(m).map(Vec::as_slice).unwrap_or(&[]) {
                if runtime && *meta {
                    continue;
                }
                if out.insert(imp.clone()) {
                    stack.push(imp.clone());
                }
            }
        }
        self.reach_memo.borrow_mut().insert(key, out.clone());
        out
    }

    fn visit(
        &self,
        stem: &str,
        runtime: bool,
        seen: &mut std::collections::BTreeSet<String>,
        out: &mut Vec<String>,
    ) {
        if !seen.insert(stem.to_string()) {
            return;
        }
        let Some(module) = self.module_of_stem.get(stem) else {
            out.push(stem.to_string());
            return;
        };
        let init_std = module == "Init"
            || module == "Std"
            || module.starts_with("Init.")
            || module.starts_with("Std.");
        if !init_std || self.rust.contains(module) || self.has_steps(module) {
            out.push(stem.to_string());
            return;
        }
        for (imp, meta) in self.imports.get(module).map(Vec::as_slice).unwrap_or(&[]) {
            if runtime && *meta {
                continue;
            }
            self.visit(imp, runtime, seen, out);
        }
    }
}

#[cfg(test)]
mod tests {

    /// spec 002 FR29: an import of a module-init table's row that no row defines and no no-op
    /// initializer provides is reported with every row importing it (bug-log #43).
    #[test]
    fn an_imported_module_without_a_row_or_a_noop_is_reported() {
        let rows = vec![
            (
                "A".to_string(),
                vec!["B".to_string(), "N".to_string(), "X".to_string()],
            ),
            ("C".to_string(), vec!["X".to_string(), "B".to_string()]),
        ];
        let defined = |m: &str| matches!(m, "A" | "B" | "C" | "N");
        assert_eq!(
            super::undefined_initializers(&rows, defined),
            vec!["X (imported by A, C)".to_string()]
        );
        assert!(super::undefined_initializers(&rows, |_| true).is_empty());
    }
    /// spec 002 FR29: an initializer call to an Init module with nothing to initialize is replaced
    /// in place by its imports (in order, `meta` ones left out of a runtime phase), and a call an
    /// earlier call already reaches is dropped; a later one never reorders an earlier call.
    #[test]
    fn empty_init_modules_are_flattened_in_order() {
        let map = |v: &[(&str, &str)]| -> std::collections::HashMap<String, String> {
            v.iter()
                .map(|(a, b)| (a.to_string(), b.to_string()))
                .collect()
        };
        let chains = super::InitChains {
            module_of_stem: map(&[
                ("Init_A", "Init.A"),
                ("Init_B", "Init.B"),
                ("Init_P", "Init.P"),
                ("Init_Q", "Init.Q"),
                ("Init_M", "Init.M"),
            ]),
            imports: [
                (
                    "Init.A",
                    vec![("Init_P".to_string(), false), ("Init_B".to_string(), false)],
                ),
                (
                    "Init.B",
                    vec![("Init_Q".to_string(), false), ("Init_M".to_string(), true)],
                ),
                ("Init.P", vec![]),
                ("Init.Q", vec![("Init_P".to_string(), false)]),
                ("Init.M", vec![]),
            ]
            .into_iter()
            .map(|(m, v)| (m.to_string(), v))
            .collect(),
            rust: std::collections::BTreeSet::new(),
            rust_read: Default::default(),
            search: vec![],
            work: std::cell::RefCell::new(
                [
                    ("Init.A", false),
                    ("Init.B", false),
                    ("Init.P", true),
                    ("Init.Q", true),
                    ("Init.M", true),
                ]
                .into_iter()
                .map(|(m, w)| (m.to_string(), w))
                .collect(),
            ),
            reach_memo: Default::default(),
        };
        // A -> P, B; B -> Q, M (meta); Q imports P, which an earlier call (P) already ran.
        assert_eq!(
            chains.flatten(&["Init_A".to_string()], false),
            vec!["Init_P", "Init_Q", "Init_M"]
        );
        assert_eq!(
            chains.flatten(&["Init_A".to_string()], true),
            vec!["Init_P", "Init_Q"]
        );
        // Q first reaches P: P's later call is dropped; P first stays first.
        assert_eq!(
            chains.flatten(&["Init_Q".to_string(), "Init_P".to_string()], false),
            vec!["Init_Q"]
        );
    }

    /// spec 016: a kind marker's derives are read off the attributes between the previous
    /// marker and it, so a type gets lean-derive's `HashEq` only when Lean derives both instances.
    #[test]
    fn kind_markers_name_their_derives() {
        let markers = "#[derive(lean_derive::BEq, lean_derive::Hashable, lean_derive::Repr)]\n#[lean(name = \"Lean.IR.VarId\")]\npub struct VarId;\n#[derive(lean_derive::BEq, lean_derive::Inhabited)]\npub struct LitVal;\npub struct Param;\n";
        let both = ["lean_derive::BEq", "lean_derive::Hashable"];
        assert!(super::marker_derives(markers, "VarId", &both));
        assert!(!super::marker_derives(markers, "LitVal", &both));
        assert!(super::marker_derives(
            markers,
            "LitVal",
            &["lean_derive::BEq"]
        ));
        assert!(!super::marker_derives(
            markers,
            "Param",
            &["lean_derive::BEq"]
        ));
        assert!(!super::marker_derives(markers, "Missing", &[]));
    }

    /// spec 002 FR29: Init's and Std's modules, whose originals stay linked, take the forwarding
    /// skeleton; another package's module (`Init_` mangled names, `Lean.Init`) does not.
    #[test]
    fn init_and_std_modules_forward_to_their_originals() {
        assert_eq!(super::init_std_package("Init"), Some("Init"));
        assert_eq!(super::init_std_package("Init.Prelude"), Some("Init"));
        assert_eq!(
            super::init_std_package("Std.Data.HashMap.Basic"),
            Some("Std")
        );
        for m in ["Initial", "Lean.Init", "Lean.Elab.Init", "Lake", "Stdx.Foo"] {
            assert_eq!(super::init_std_package(m), None, "{m}");
        }
    }

    /// spec 016: a declaration recorded unreferenced keeps no forward, nor do its boxed and
    /// `_redArg` forms; other declarations keep theirs.
    #[test]
    fn unreferenced_declarations_keep_no_forward() {
        let dead = super::unreferenced_symbols(
            "A.f = x::f\n# unreferenced (oracle refscan 1: no reference in slean or Mathlib's compiled code): A.g\n",
        );
        for s in [
            "l_A_g",
            "l_A_g___boxed",
            "l_A_g___redArg",
            "l_A_g___redArg___boxed",
        ] {
            assert!(super::dead_forward(s, &dead), "{s}");
        }
        for s in ["l_A_f", "l_A_gg", "l_A_g___lam__0"] {
            assert!(!super::dead_forward(s, &dead), "{s}");
        }
    }

    /// spec 016: a specialization's names (`f._at_.g.spec_N` and its `_redArg`/`_lam_N`
    /// forms) resolve to the declaration it was made in, `g`; other names have no owner.
    #[test]
    fn specializations_belong_to_the_declaration_they_were_made_in() {
        assert_eq!(
            super::specialization_owner(
                "List.mapTR.loop._at_.Lean.registerEnumAttributes.spec_2._redArg._lam_2"
            ),
            Some("Lean.registerEnumAttributes")
        );
        assert_eq!(
            super::specialization_owner("Array.foldlMUnsafe.fold._at_.Lean.Foo._lam_0.spec_11"),
            Some("Lean.Foo._lam_0")
        );
        assert_eq!(super::specialization_owner("Lean.Foo._lam_0"), None);
        // A specialization made inside another belongs to the innermost declaration.
        assert_eq!(
            super::specialization_owner(
                "Lean.throwError._at_.Lean.throwErrorAt._at_.Lean.Elab.liftMacroM._at_._private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.elabTermAux.spec_0.spec_3.spec_9"
            ),
            Some("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.elabTermAux")
        );
        // A lambda: looked up under its own name with its macro scopes.
        assert_eq!(
            super::made_in(
                "_private.Lean.ProjFns.0.Lean.initFn._lam_0._@.Lean.ProjFns.2949225815._hygCtx._hyg.2"
            ),
            (
                "_private.Lean.ProjFns.0.Lean.initFn._lam_0",
                Some("Lean.ProjFns.2949225815._hygCtx._hyg.2")
            )
        );
        // A specialization made in a hygienic declaration: its `.spec_N._redArg` follows the scopes.
        assert_eq!(
            super::made_in(
                "Lean.PersistentHashMap.contains._at_._private.Lean.ExtraModUses.0.Lean.initFn._@.Lean.ExtraModUses.231983239._hygCtx._hyg.2.spec_0._redArg"
            ),
            (
                "_private.Lean.ExtraModUses.0.Lean.initFn",
                Some("Lean.ExtraModUses.231983239._hygCtx._hyg.2")
            )
        );
        assert_eq!(
            super::made_in("List.mapTR.loop._at_.Lean.registerEnumAttributes.spec_2._redArg"),
            ("Lean.registerEnumAttributes", None)
        );
    }

    /// spec 002 FR19: the builtin registrations init entries perform, by their names: the
    /// attribute's own (a parser's formatter and parenthesizer included), the doc string and the
    /// declaration ranges; hygienic `declare` entries other than spec 002 FR19's are not registry
    /// entries.
    #[test]
    fn builtin_registrations_are_read_from_init_entry_names() {
        use super::builtin_registration;
        let p =
            "_private.Lean.Elab.Tactic.AsAuxLemma.0.Lean.Elab.Tactic.elabAsAuxLemma._regBuiltin.";
        let reg = |s: &str| builtin_registration(&format!("{p}{s}"), None);
        assert_eq!(
            reg("Lean.Elab.Tactic.elabAsAuxLemma_1"),
            Some(("Lean.Elab.Tactic.elabAsAuxLemma".to_string(), "Declare"))
        );
        assert_eq!(
            reg("Lean.Elab.Tactic.elabAsAuxLemma.docString_2"),
            Some(("Lean.Elab.Tactic.elabAsAuxLemma".to_string(), "DocString"))
        );
        assert_eq!(
            reg("Lean.Elab.Tactic.elabAsAuxLemma.declRange_3"),
            Some(("Lean.Elab.Tactic.elabAsAuxLemma".to_string(), "DeclRange"))
        );
        assert_eq!(
            reg("Lean.Parser.Term.app.formatter_9"),
            Some(("Lean.Parser.Term.app.formatter".to_string(), "Declare"))
        );
        assert_eq!(reg("X.declare_1._@.M._hyg.354"), None);
        assert_eq!(builtin_registration("Lean.initFn._@.M._hyg.2", None), None);
    }

    /// spec 002 FR19: the hygienic `<decl>.declare_N._@…` init entries of simprocs, cbv simprocs
    /// and grind propagators are registry entries of the kind their registration function names;
    /// a hygienic entry calling anything else, or with no known callee, is still not one.
    #[test]
    fn simproc_registrations_are_read_from_hygienic_declare_entries() {
        use super::builtin_registration;
        let m = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat";
        let decl_entry = format!(
            "_private.{m}.0._regBuiltin.Nat.reduceAdd.declare_34._@.{m}.2577847471._hygCtx._hyg.26"
        );
        let attr_entry = format!(
            "_private.{m}.0.Nat.reduceAdd._regBuiltin.Nat.reduceAdd.declare_1._@.{m}.2577847471._hygCtx._hyg.28"
        );
        let kind =
            |e: &str, c: &str| builtin_registration(e, Some(c)).map(|(d, k)| (d, k.to_string()));
        let reduce_add = |k: &str| Some(("Nat.reduceAdd".to_string(), k.to_string()));
        assert_eq!(
            kind(&decl_entry, "Lean.Meta.Simp.registerBuiltinDSimproc"),
            reduce_add("SimprocDecl")
        );
        assert_eq!(
            kind(&decl_entry, "Lean.Meta.Simp.registerBuiltinSimproc"),
            reduce_add("SimprocDecl")
        );
        assert_eq!(
            kind(&attr_entry, "Lean.Meta.Simp.addSimprocBuiltinAttr"),
            reduce_add("SimprocAttr")
        );
        assert_eq!(
            kind(&attr_entry, "Lean.Meta.Simp.addSEvalprocBuiltinAttr"),
            reduce_add("SEvalprocAttr")
        );
        assert_eq!(
            kind(
                &decl_entry,
                "Lean.Meta.Tactic.Cbv.registerBuiltinCbvSimproc"
            ),
            reduce_add("CbvSimprocDecl")
        );
        assert_eq!(
            kind(&attr_entry, "Lean.Meta.Tactic.Cbv.addCbvSimprocBuiltinAttr"),
            reduce_add("CbvSimprocAttr")
        );
        assert_eq!(
            kind(
                &attr_entry,
                "Lean.Meta.Grind.registerBuiltinUpwardPropagator"
            ),
            reduce_add("GrindUpPropagator")
        );
        assert_eq!(
            kind(
                &attr_entry,
                "Lean.Meta.Grind.registerBuiltinDownwardPropagator"
            ),
            reduce_add("GrindDownPropagator")
        );
        assert_eq!(kind(&decl_entry, "Lean.Parser.addBuiltinParser"), None);
        assert_eq!(builtin_registration(&decl_entry, None), None);
        assert_eq!(
            kind(
                &format!("_private.{m}.0._regBuiltin.Nat.reduceAdd.formatter._@.{m}._hyg.3"),
                "Lean.Meta.Simp.addSimprocBuiltinAttr"
            ),
            None
        );
    }
}

/// spec 016: the Lean C symbols (`l_…`) slean's Rust names as string literals under `crates`
/// (the symbols of `import!`, `global!` and `pap` declarations, hand-written and generated): what
/// the all-Rust binary must provide besides Lean's runtime.
fn rust_referenced_symbols(crates: &std::path::Path) -> std::collections::BTreeSet<String> {
    let mut files = Vec::new();
    crate::util::walk(crates, &mut files);
    let mut out = std::collections::BTreeSet::new();
    // Hand-written code only: not generated files (`src/gen/`): this generator's own output
    // (gen/constants.rs, whose callees it closes over in the same run) and the export blocks.
    for f in files.iter().filter(|f| {
        f.extension().is_some_and(|e| e == "rs") && !f.components().any(|c| c.as_os_str() == "gen")
    }) {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        let Ok(tokens) = text.parse::<proc_macro2::TokenStream>() else {
            continue;
        };
        symbol_literals(tokens, &mut out);
    }
    out
}

/// The `"l_…"` symbol literals of `tokens`, in every group.
fn symbol_literals(tokens: proc_macro2::TokenStream, out: &mut std::collections::BTreeSet<String>) {
    use proc_macro2::TokenTree;
    for t in tokens {
        match t {
            TokenTree::Group(g) => symbol_literals(g.stream(), out),
            TokenTree::Literal(l) => {
                let lit = l.to_string();
                if let Some(sym) = lit.strip_prefix('"').and_then(|l| l.strip_suffix('"'))
                    && sym.starts_with("l_")
                    && sym.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
                {
                    out.insert(sym.to_string());
                }
            }
            _ => {}
        }
    }
}

/// spec 016: the Lean types the workspace names, from which `abi-gen --safe` prunes the
/// checked-in safe views (written by `abi-gen --safe --prune-types`).
const TYPES_USED: &str = "xtask/src/abi/types-used.txt";

/// spec 016: the functional updates the workspace calls (written by `abi-gen --safe
/// --prune-types`).
const WITH_USED: &str = "xtask/src/abi/with-used.txt";
