//! `cargo xtask abi-gen`: the generated glue (lean-calls, lean-types' safe views, the port exports
//! and constants) with crates/lean-abi-gen.

use lean_abi_gen::types::TypeDb;
use slean_term::{ExprId, ExprView, Terms};
use std::path::PathBuf;

pub const USAGE: &str = "  abi-gen --calls [--prune | --all] [--lean-version V]
      lean-calls (crates/lean-calls/src for 4.36, target/lean-abi/<minor>/lean-calls/src for
      other versions) from crates/lean-abi-gen/calls.txt and calls-aux.txt: only the items
      crates/lean-abi-gen/calls-used.txt lists (spec 016 FR47). --prune rewrites that list
      first from what the workspace's Rust reaches, and drops the calls-aux.txt entries nothing
      reaches; --all generates every item.
  abi-gen --safe [--prune-types] [--lean-version V]
      Safe views (lean-types), lean-glue, and derived exports for Lean V (default 4.36.0);
      non-4.36 versions write under target/lean-abi/<minor>/ so git status stays clean. 4.36's
      views hold only the types crates/lean-abi-gen/types-used.txt lists and those they reach,
      and the `with_<field>` updates with-used.txt lists (spec 016 FR60); --prune-types rewrites
      both lists from the workspace first (run it when new code names a type or update lean-types
      lacks).
  abi-gen --stats TYPE... [--lean-version V]
      Prints the layout data read from Lean's .olean files ($LEAN_SYSROOT or elan's toolchain
      for --lean-version) and the Rust type of each field of the named types.
  abi-gen --scan-symbols --mathlib <mathlib4 checkout> [--out porting/symbols]
      The symbol inventory (PORT-DESIGN.md 2): every symbol of Lean's implementation that other
      modules' compiled code references, from the IR of Init, Std, Lean, Lake ($LEAN_SYSROOT)
      and the checkout's built libraries: <out>/<Module>.json per module of Lean and Lake, and
      <out>/summary.json for every defining module.
  abi-gen --scan-layouts --mathlib <mathlib4 checkout> [--out porting/layouts]
      The fixed-layout inventory (PORT-DESIGN.md 2): per type of Init, Std, Lean and Lake and per
      constructor, the modules building it, matching on it and reading each field, from the
      mono-phase LCNF of the same modules: <out>/<Module>.json per module of Lean and Lake
      defining used types, and <out>/summary.json.
  abi-gen --check-init-order <dir of Lean's generated C, e.g. a build's stage1/lib/temp>
      Checks lean_abi_gen::calls::init_order against the initializers of Lean's generated C, for
      every module of Init, Std, Lean and Lake.
";

/// The sysroot abi-gen generates from: `LEAN_SYSROOT` if set, else elan's stock toolchain for
/// `minor` (spec 036 FR2).
pub(crate) fn resolve_abi_sysroot(
    minor: slean_version::LeanMinor,
    explicit_version: bool,
) -> Result<PathBuf, String> {
    resolve_sysroot(minor, explicit_version)
}

/// Resolve the Lean toolchain sysroot for `minor` (spec 036 FR2):
/// 1. explicit `LEAN_SYSROOT` (caller chose a specific sysroot),
/// 2. elan's installed stock toolchain for `minor`.
pub(crate) fn resolve_sysroot(
    minor: slean_version::LeanMinor,
    _explicit_version: bool,
) -> Result<PathBuf, String> {
    if let Some(env) = std::env::var_os("LEAN_SYSROOT") {
        return Ok(PathBuf::from(env));
    }
    let elan = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")));
    if let Some(elan) = elan {
        for dir in minor.elan_toolchain_dirs() {
            let p = elan.join("toolchains").join(dir);
            if p.join("lib/lean").is_dir() {
                return Ok(p);
            }
        }
    }
    Err(format!(
        "no Lean {} toolchain found in elan ({:?}); install with `elan toolchain install leanprover/lean4:v{}` or set LEAN_SYSROOT",
        minor.default_version_str(),
        minor.elan_toolchain_dirs(),
        minor.default_version_str()
    ))
}

fn abi_out_dir(minor: slean_version::LeanMinor) -> PathBuf {
    PathBuf::from("target/lean-abi").join(minor.minor_str())
}

/// The module of a `ports.txt` entry's declaration (spec 002 FR17's owners): an auxiliary
/// definition the compiler made (`._lam_0`, `._closed_3`, `._redArg`, `._boxed`, `._spec_1`) is no
/// environment constant, so its trailing `_` components are dropped until one is (perf-sat's
/// `instToStringBVBit._lam_0` made its module slean-init's only through generated-constants lines,
/// which pruning removed).
fn module_of_entry(decl: &str, module_of: impl Fn(&str) -> Option<String>) -> Option<String> {
    let mut name = decl;
    loop {
        if let Some(m) = module_of(name) {
            return Some(m);
        }
        let (head, last) = name.rsplit_once('.')?;
        if !last.starts_with('_') {
            return None;
        }
        name = head;
    }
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
/// check counts) and lean-calls reference: what a swapped module must keep defining.
struct InitStdObjects {
    dirs: std::collections::BTreeMap<&'static str, PathBuf>,
    referenced: std::collections::BTreeSet<String>,
}

fn init_std_objects(
    stock: &std::path::Path,
    minor: slean_version::LeanMinor,
) -> Result<InitStdObjects, String> {
    let modules = crate::stock_lean::modules(stock, &["Init", "Std"])?;
    let mut dirs = std::collections::BTreeMap::new();
    let mut referenced = std::collections::BTreeSet::new();
    for pkg in ["Init", "Std"] {
        let dir = abi_out_dir(minor).join("stock-obj").join(pkg);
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
    referenced.extend(lean_calls_symbols(std::path::Path::new(
        "crates/lean-calls/src",
    )));
    Ok(InitStdObjects { dirs, referenced })
}

/// The C symbols lean-calls' generated calls name (`= "l_...";`): Rust's references into compiled
/// Lean.
fn lean_calls_symbols(root: &std::path::Path) -> Vec<String> {
    let mut files = Vec::new();
    crate::util::walk(root, &mut files);
    let mut out = Vec::new();
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "rs"))
    {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for (i, _) in text.match_indices("= \"l_") {
            let rest = &text[i + 3..];
            if let Some(end) = rest.find('"') {
                out.push(rest[..end].to_string());
            }
        }
    }
    out
}

fn write_abi_stamp(
    minor: slean_version::LeanMinor,
    sysroot: &std::path::Path,
) -> Result<(), String> {
    let dir = abi_out_dir(minor);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let stamp = dir.join("stamp.txt");
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    std::fs::write(
        &stamp,
        format!(
            "minor={}\nsysroot={}\nunix={now}\n",
            minor.minor_str(),
            sysroot.display()
        ),
    )
    .map_err(|e| format!("{}: {e}", stamp.display()))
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
                .ok_or("--library-dir requires a directory (e.g. target/slean-library/4.36)")?;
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
    let explicit_version = lean_version_flag.is_some();
    let minor = match lean_version_flag.as_deref() {
        Some(v) => slean_version::LeanMinor::parse(v)?,
        None => slean_version::LeanMinor::V4_36,
    };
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
        None => resolve_abi_sysroot(minor, explicit_version)?,
    };
    if args.iter().any(|a| a == "--scan-symbols") {
        return scan_symbols(&args, &sysroot);
    }
    if args.iter().any(|a| a == "--scan-layouts") {
        return scan_layouts(&args, &sysroot);
    }
    if args.iter().any(|a| a == "--check-init-order") {
        return check_init_order(&args, &sysroot);
    }
    let do_safe = args.iter().any(|a| a == "--safe");
    let do_calls = args.iter().any(|a| a == "--calls");
    if do_calls && args.iter().any(|a| a == "--write-globals-compat") {
        return write_globals_compat_overlays(&args);
    }
    if do_calls && args.iter().any(|a| a == "--write-compat-overlays") {
        write_calls_compat_overlays(&args)?;
        return write_globals_compat_overlays(&args);
    }
    if do_safe && args.iter().any(|a| a == "--write-compat-overlays") {
        return write_types_compat_overlays(&args);
    }
    if do_safe || do_calls {
        if do_safe {
            safe_views(
                &sysroot,
                minor,
                args.iter().any(|a| a == "--prune-types"),
                false,
            )?;
        }
        if do_calls {
            write_calls(&sysroot, &args, minor)?;
        }
        return Ok(());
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
            let ir = lean_abi_gen::calls::module_ir(&search, m)?;
            let sk = lean_abi_gen::calls::skeleton::module_skeleton(&tdb, &env, &mut st, &ir.decls);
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
            let ir = lean_abi_gen::calls::module_ir(&search, m)?;
            let reds = lean_abi_gen::calls::skeleton::red_args(&ir.decls);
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
                        lean_abi_gen::calls::sig::signature(&tdb, &mut st, ty, d.params().len())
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
            for s in lean_abi_gen::calls::init_schedule(&search, m)? {
                match s {
                    lean_abi_gen::calls::Step::Init(e) => println!(
                        "init {}{} {}",
                        if e.meta { "[meta] " } else { "" },
                        e.decl,
                        e.init_fn.map(|f| format!("<- {f}")).unwrap_or_default()
                    ),
                    lean_abi_gen::calls::Step::Constant { name, meta } => {
                        println!("const {}{name}", if meta { "[meta] " } else { "" })
                    }
                }
            }
        }
        return Ok(());
    }
    if args.iter().any(|a| a == "--exports") {
        return write_exports(&args, &sysroot, minor);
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
        let list = lean_abi_gen::calls::without_symbol(&search, &tdb, &modules)?;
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
        let stats = lean_abi_gen::calls::signature_stats(&search, &tdb, &modules)?;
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
    // everything"): ported code reads lean-types' safe views (`--safe`) and calls Lean through
    // lean-calls (`--calls`).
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
/// `lib/.store.slean` (spec 038 FR3, spec 036 FR2).
fn lib_has_root(lib: &std::path::Path, r: &str) -> bool {
    lib.join(format!("{r}.ir")).is_file()
        || lib.join(format!("{r}.olean")).is_file()
        || lib.join(format!("{r}.slean")).is_file()
        || slean_db::native::store_modules(&lib.to_string_lossy())
            .iter()
            .any(|m| m == r)
}

/// Path to `lean.h`: prefer the toolchain's `include/lean/lean.h` if present, else slean's own
/// repo header `crates/slean-rt/include/lean/lean.h` (for zero-elan `--library-dir` runs, spec
/// 035 DEC-9).
fn resolve_lean_h(base: &std::path::Path) -> PathBuf {
    let from_base = base.join("include/lean/lean.h");
    if from_base.is_file() {
        from_base
    } else {
        crate::util::repo_root().join("crates/slean-rt/include/lean/lean.h")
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
        "lean": "v4.36.0",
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

/// `--scan-symbols`: the symbol inventory of [`lean_abi_gen::calls::scan_symbols`].
fn scan_symbols(args: &[String], sysroot: &std::path::Path) -> Result<(), String> {
    let (search, roots, source) = scan_inputs(args, sysroot, "--scan-symbols")?;
    let out = out_dir(args, "porting/symbols");
    let start = std::time::Instant::now();
    let inv = lean_abi_gen::calls::scan_symbols(&roots, &search)?;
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
/// spec 016 FR44: the registry kind of a hygienic `declare_N` registration, by the function its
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
/// hygienic `<decl>.declare_N._@…` entry is a registration of spec 016 FR44 when `callee`, the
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
/// `init!` boxes natively instead of interpreting the body (spec 016 FR22).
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
/// exports it generates (spec 016 FR28).
/// The declaration a specialization `f._at_.g.spec_N…` (its `_redArg`, `_lam_N`, … included) was
/// made in, `g`: LCNF's Specialize names it `f._at_.g.spec_N` in `g`'s module.
/// spec 016 FR38: the name a `ports.txt` line's declaration is looked up under, and the hygienic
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

/// spec 016 FR39: module names in the order rustfmt gives `pub mod` lines, which sorts a raw
/// identifier (`r#do`) by its name: the generated files then need no formatting to match the
/// checked-in ones.
fn rustfmt_mod_order(kids: &std::collections::BTreeSet<String>) -> Vec<&String> {
    let mut v: Vec<&String> = kids.iter().collect();
    v.sort_by_key(|k| k.trim_start_matches("r#").to_string());
    v
}

/// spec 016 FR40: whether the type of `decl` (or of the constant a compiler-made `decl` is named
/// under) mentions one of `monads`, so that its port's glue depends on their handle rows.
fn type_mentions(tdb: &TypeDb, decl: &str, monads: &std::collections::BTreeSet<String>) -> bool {
    let mut name = specialization_owner(decl).unwrap_or(decl);
    let rec = loop {
        if let Some(r) = tdb.record(name) {
            break r;
        }
        match name.rsplit_once('.') {
            Some((pre, last)) if last.starts_with('_') => name = pre,
            _ => return false,
        }
    };
    let t = tdb.db.terms();
    let mut stack = vec![ExprId(tdb.db.consts()[rec as usize].ty)];
    let mut seen = std::collections::HashSet::new();
    while let Some(e) = stack.pop() {
        if !seen.insert(e.0) {
            continue;
        }
        match t.expr_view(e) {
            ExprView::Const(n, _) => {
                if monads.contains(&tdb.name(n)) {
                    return true;
                }
            }
            ExprView::App(f, a) => stack.extend([f, a]),
            ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => stack.extend([d, b]),
            ExprView::Let(_, ty, v, b, _) => stack.extend([ty, v, b]),
            ExprView::MData(_, e) | ExprView::Proj(_, _, e) => stack.push(e),
            _ => {}
        }
    }
    false
}

fn ports_fingerprint(bytes: &[u8]) -> u64 {
    slean_hash::fnv1a(slean_hash::FNV1A_OFFSET, bytes)
}

/// The header line recording a `ports.txt` fingerprint (spec 016 FR28).
fn fingerprint_line(fp: u64) -> String {
    format!("//! ports.txt fingerprint: {fp:016x}")
}

/// Whether `dir`'s generated exports record its current `ports.txt`'s fingerprint, so that
/// `--exports` can leave them (spec 016 FR28).
fn exports_up_to_date(dir: &std::path::Path) -> bool {
    let (Ok(ports), Ok(out)) = (
        crate::lean_export::ports_text(dir),
        std::fs::read_to_string(dir.join("src").join("gen").join("exports.rs")),
    ) else {
        return false;
    };
    out.lines()
        .any(|l| l == fingerprint_line(ports_fingerprint(ports.as_bytes())))
}

/// Derived-instances section markers shared between `derived_exports` and `write_exports` (and an
/// attributed crate's port list, spec 016 FR67).
pub(crate) const DERIVED_SECTION: Section = Section {
    begin: "# ---- derived instances: generated by `cargo xtask abi-gen --safe` (spec 002 FR17); do not edit ----",
    end: "# ---- end of derived instances ----",
};

/// Extract the Lean module name embedded inside a hygienic `initFn._@.<Mod>.<digits>._hygCtx._hyg.<k>`
/// declaration name (returns `None` for non-`initFn` names).
fn init_fn_hyg_module(name: &str) -> Option<String> {
    let (_, after) = name.split_once("initFn._@.")?;
    let mut parts = Vec::new();
    for seg in after.split('.') {
        if !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_digit()) {
            break;
        }
        parts.push(seg);
    }
    (!parts.is_empty()).then(|| parts.join("."))
}

/// Remap a `v4.36` hygienic `initFn._@.<Mod>.<hash>...` name (or a specialization `_at_<initFn>.spec_N`)
/// to its counterpart in `target_search` by joining `v4.36` and target `init_schedule` on target
/// global name `decl` (or anonymous registration index).
fn remap_init_fn(
    lean_name: &str,
    target_search: &[PathBuf],
    v36_search: Option<&[PathBuf]>,
    cache: &mut std::collections::HashMap<String, std::collections::HashMap<String, String>>,
) -> Option<String> {
    if !lean_name.contains("initFn._@.") {
        return None;
    }
    let v36_search = v36_search?;
    let module = init_fn_hyg_module(lean_name)?;
    let map = cache.entry(module.clone()).or_insert_with(|| {
        let mut m = std::collections::HashMap::new();
        let (Ok(old), Ok(new)) = (
            lean_abi_gen::calls::init_schedule(v36_search, &module),
            lean_abi_gen::calls::init_schedule(target_search, &module),
        ) else {
            return m;
        };
        let mut new_by_decl: std::collections::HashMap<String, String> = Default::default();
        let mut new_anon: Vec<String> = Vec::new();
        for s in &new {
            if let lean_abi_gen::calls::Step::Init(e) = s {
                match &e.init_fn {
                    Some(f) => {
                        new_by_decl.insert(e.decl.to_string(), f.to_string());
                    }
                    None => new_anon.push(e.decl.to_string()),
                }
            }
        }
        let mut old_anon_idx = 0usize;
        for s in &old {
            if let lean_abi_gen::calls::Step::Init(e) = s {
                match &e.init_fn {
                    Some(f) => {
                        if let Some(nf) = new_by_decl.get(&e.decl.to_string()) {
                            m.insert(f.to_string(), nf.clone());
                        }
                    }
                    None => {
                        if let Some(nf) = new_anon.get(old_anon_idx) {
                            m.insert(e.decl.to_string(), nf.clone());
                        }
                        old_anon_idx += 1;
                    }
                }
            }
        }
        m
    });
    if let Some(mapped) = map.get(lean_name) {
        return Some(mapped.clone());
    }
    for (old_fn, new_fn) in map.iter() {
        if lean_name.contains(old_fn.as_str()) {
            return Some(lean_name.replace(old_fn.as_str(), new_fn.as_str()));
        }
    }
    None
}

/// Extract hand-written compiler-lambda (`._lam_`) `port "..." = ... { ... }` blocks from a
/// crate's checked-in `v4.36` `src/gen/exports.rs`, keyed by `(module, lean_decl_name)`.
/// Internal compiler lambdas are only called by the crate's own `pap fn` imports (never external
/// Lean/Init/Std code), so keeping `v4.36`'s wrapper block when their compiler-lifted arity
/// differs in another Lean minor keeps both the hand-written Rust function and its `pap fn` in sync
/// (spec 036 FR2).
fn read_v36_lam_port_blocks(
    exports_path: &std::path::Path,
) -> std::collections::HashMap<(String, String), (String, Vec<String>)> {
    let mut out = std::collections::HashMap::new();
    let Ok(text) = std::fs::read_to_string(exports_path) else {
        return out;
    };
    let lines: Vec<&str> = text.lines().collect();
    let mut current_module = String::new();
    let mut i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if let Some(rest) = trimmed.strip_prefix("module ")
            && let Some((_, m)) = rest.split_once(" = \"")
        {
            current_module = m.trim_end_matches(';').trim_end_matches('"').to_string();
            i += 1;
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("port \"")
            && let Some((decl, rhs)) = rest.split_once("\" = ")
            && decl.contains("._lam_")
            && !rhs.starts_with("crate::derived::")
            && !rhs.starts_with("crate::gen_constants::")
            && !current_module.is_empty()
        {
            let mut block = String::new();
            let mut syms = Vec::new();
            let mut depth = 0i32;
            while i < lines.len() {
                let l = lines[i];
                block.push_str(l);
                block.push('\n');
                let lt = l.trim();
                if let Some(r) = lt.strip_prefix("fn ")
                    && let Some((sym, _)) = r.split_once('(')
                {
                    syms.push(sym.trim().to_string());
                } else if let Some(r) = lt.strip_prefix("boxed ") {
                    syms.push(r.trim_end_matches(';').trim().to_string());
                } else if let Some(r) = lt.strip_prefix("red_arg ")
                    && let Some((sym, _)) = r.split_once('(')
                {
                    syms.push(sym.trim().to_string());
                }
                for ch in l.chars() {
                    if ch == '{' {
                        depth += 1;
                    } else if ch == '}' {
                        depth -= 1;
                    }
                }
                i += 1;
                if depth <= 0 {
                    break;
                }
            }
            out.insert((current_module.clone(), decl.to_string()), (block, syms));
            continue;
        }
        i += 1;
    }
    out
}

/// Parse optional `crates/<crate>/ports-compat.txt` overrides for non-default Lean minors
/// (spec 036 FR2, FR4). Each non-comment line has the form:
///   `<pred> <Lean.Decl.Name> = <rust::path>`
/// where `<pred>` is one of `<=4.3X`, `<4.3X`, `>=4.3X`, `>4.3X`, `==4.3X`.
/// Matching overrides replace the Rust target path for `<Lean.Decl.Name>` on that minor while
/// leaving `ports.txt` and default `v4.36.0` `src/gen/exports.rs` byte-for-byte untouched.
/// spec 036 FR2: another version's ports text with its generated constants (`entries`, its
/// `.entries.txt`) merged in. A declaration the crate ports by hand keeps its hand entry (that
/// version's generated constants may include it: a lambda its compiler made a closed term), unless
/// the version holds it (`held`): then the generated constant replaces the hand line, which the
/// version's compat would drop anyway (two entries for one declaration are refused).
/// The declaration of a `ports.txt` entry `Lean.Name = rust::path`: before its last ` = `, since
/// a declaration's name may hold `=` (`Lean.Parser.Tactic.Grind.grind_filterGen!=_`).
fn port_decl(l: &str) -> Option<&str> {
    l.rsplit_once(" = ")
        .or_else(|| l.split_once('='))
        .map(|(d, _)| d.trim())
}

fn merge_version_constants(
    base: &str,
    entries: &str,
    held: &std::collections::BTreeSet<String>,
) -> String {
    let decl_of = |l: &str| port_decl(l).map(str::to_owned);
    let generated: std::collections::BTreeSet<String> =
        entries.lines().filter_map(decl_of).collect();
    let hand: std::collections::BTreeSet<String> = base.lines().filter_map(decl_of).collect();
    let mut out = String::new();
    for l in base.lines() {
        if decl_of(l).is_some_and(|d| held.contains(&d) && generated.contains(&d)) {
            continue;
        }
        out.push_str(l);
        out.push('\n');
    }
    out.push('\n');
    for l in entries.lines() {
        if decl_of(l).is_some_and(|d| hand.contains(&d) && !held.contains(&d)) {
            continue;
        }
        out.push_str(l);
        out.push('\n');
    }
    out
}

/// spec 036 FR2: whether another version has the declaration a port names: one of its module's IR
/// declarations, or a constant generated from that version (`gen_constants::`), which may be no IR
/// declaration (a `._boxed_const_N` closed term EmitC makes).
fn version_port_exists(
    ir_names: &std::collections::BTreeSet<String>,
    lean: &str,
    rust: &str,
) -> bool {
    ir_names.contains(lean) || rust.starts_with("gen_constants::")
}

/// spec 036 FR2: a version's ports-compat applied to its ports: `pending` drops a port (but not that
/// version's own generated constant, [`compat_drops`], which keeps its path), any other target
/// retargets it. The declarations a line matched go to `matched`.
fn apply_ports_compat(
    ports: &mut Vec<lean_abi_gen::calls::exports::Port>,
    compat: &std::collections::HashMap<String, String>,
    generated: &std::collections::BTreeSet<String>,
    matched: &mut std::collections::BTreeSet<String>,
) {
    ports.retain(|p| {
        if compat_drops(&p.rust, compat.get(&p.lean), generated.contains(&p.lean)) {
            matched.insert(p.lean.clone());
            false
        } else {
            true
        }
    });
    for p in ports.iter_mut() {
        if let Some(rust) = compat.get(&p.lean) {
            matched.insert(p.lean.clone());
            if !matches!(rust.as_str(), "pending" | "hold") {
                p.rust = rust.clone();
            }
        }
    }
}

/// spec 036 FR2: whether a crate's hand-written port of `decl` makes the module of `decl` the crate's
/// in a version whose ports-compat holds `held`: a held declaration is not ported there, so it
/// claims nothing (v4.37 moved slean-data's held `Lean.Name.hasNum` into slean-init's
/// Init.Meta.Defs).
fn claims_module(decl: &str, held: &std::collections::BTreeSet<String>) -> bool {
    !held.contains(decl)
}

/// spec 036 FR2: the declarations a version's ports-compat holds (`<pred> <decl> = pending | hold`).
fn held_by_compat(
    compat: &std::collections::HashMap<String, String>,
) -> std::collections::BTreeSet<String> {
    compat
        .iter()
        .filter(|(_, r)| matches!(r.as_str(), "pending" | "hold"))
        .map(|(d, _)| d.clone())
        .collect()
}

/// spec 036 FR2: whether a version's ports-compat target drops a port: `pending`/`hold` does, except for
/// a constant generated from that version's own IR (`generated_here`: in its `.entries.txt`), which is
/// that version's by construction. A held constant left without a native value runs on the IR
/// interpreter at start-up (v4.37: 10 constants, `lean --version` 1.39 s and 674 MB).
fn compat_drops(rust: &str, target: Option<&String>, generated_here: bool) -> bool {
    target.is_some_and(|r| matches!(r.as_str(), "pending" | "hold"))
        && !(generated_here && rust.starts_with("gen_constants::"))
}

fn read_ports_compat(
    dir: &std::path::Path,
    minor: slean_version::LeanMinor,
) -> Result<std::collections::HashMap<String, String>, String> {
    let path = dir.join("ports-compat.txt");
    let Ok(text) = std::fs::read_to_string(&path) else {
        return Ok(Default::default());
    };
    parse_ports_compat(&text, &path, minor)
}

/// [`read_ports_compat`] on the text of a ports-compat file (`path` names it in errors).
pub(crate) fn parse_ports_compat(
    text: &str,
    path: &std::path::Path,
    minor: slean_version::LeanMinor,
) -> Result<std::collections::HashMap<String, String>, String> {
    let mut out = std::collections::HashMap::new();
    let cur = minor.minor();
    for (lineno, raw) in text.lines().enumerate() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        let Some((pred, rest)) = line.split_once(char::is_whitespace) else {
            return Err(format!(
                "{}:{}: expected `<pred> <lean> = <rust>`",
                path.display(),
                lineno + 1
            ));
        };
        let rest = rest.trim();
        let Some((lean, rust)) = rest.split_once('=') else {
            return Err(format!("{}:{}: missing `=`", path.display(), lineno + 1));
        };
        let (op, ver) = if let Some(v) = pred.strip_prefix("<=") {
            ("<=", v)
        } else if let Some(v) = pred.strip_prefix(">=") {
            (">=", v)
        } else if let Some(v) = pred.strip_prefix("==") {
            ("==", v)
        } else if let Some(v) = pred.strip_prefix('<') {
            ("<", v)
        } else if let Some(v) = pred.strip_prefix('>') {
            (">", v)
        } else {
            return Err(format!(
                "{}:{}: unknown predicate `{pred}`",
                path.display(),
                lineno + 1
            ));
        };
        let target = slean_version::LeanMinor::parse(ver)
            .map_err(|e| format!("{}:{}: {e}", path.display(), lineno + 1))?
            .minor();
        let matches = match op {
            "<=" => cur <= target,
            ">=" => cur >= target,
            "==" => cur == target,
            "<" => cur < target,
            ">" => cur > target,
            _ => false,
        };
        if matches {
            out.insert(lean.trim().to_string(), rust.trim().to_string());
        }
    }
    Ok(out)
}

/// Automatically remap `builtin_initialize` `initFn` hygiene hashes between checked-in `v4.36`
/// (`crates/<krate>/src/gen/exports.rs`) and the target Lean version's IR by matching each
/// `init <fn> -> <global>` entry on `<global>` (spec 036 FR2, FR4).
///
/// Rewrites matching `p.lean` entries in `ports` (both the `initFn` and all its `_lam_K` helpers)
/// to the target version's exact hygiene suffix, and returns `(v436_c_sym, target_c_sym)` alias
/// pairs so `lean_obj::import!` paps referencing `v4.36`'s hash resolve at link time via
/// `PROVIDE_HIDDEN(v436 = target)`.
///
/// A release can number an initFn's lambdas differently: v4.34.1's `univ_out_params` initFn has
/// its `add` at `_lam_0` and its "not a class" error at `_lam_1`, where v4.36's `add` is `_lam_1`.
/// A renamed port (or alias) whose target declaration takes another number of parameters than the
/// v4.36 one is therefore no rename: the port keeps its v4.36 name, which the target lacks, so no
/// export is generated and the compiled original runs; no alias is made. A `ports-compat.txt`
/// entry naming the renamed declaration (which routes it to a Rust function of the target's
/// shape) still renames it.
fn rewrite_init_fn_hashes(
    v36_exports: &std::path::Path,
    search: &[PathBuf],
    env: &slean_ir::fileenv::FileEnv,
    compat: &std::collections::HashMap<String, String>,
    ports: &mut [lean_abi_gen::calls::exports::Port],
) -> Vec<(String, String)> {
    use lean_abi_gen::calls::Step;
    use slean_ir::interp::Env as _;
    use std::collections::BTreeMap;

    let Ok(text) = std::fs::read_to_string(v36_exports) else {
        return Vec::new();
    };
    let mut modules: Vec<String> = Vec::new();
    let mut cur_mod: Option<String> = None;
    let mut v36_init_by_decl: BTreeMap<String, String> = BTreeMap::new();
    let mut v36_unnamed_by_mod: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut v36_lean_by_csym: BTreeMap<String, String> = BTreeMap::new();
    let mut v36_csym_by_lean: BTreeMap<String, String> = BTreeMap::new();
    let mut v36_arity_by_lean: BTreeMap<String, usize> = BTreeMap::new();
    let mut pending_port_lean: Option<String> = None;

    for line in text.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("module ") {
            if let Some((_, rhs)) = rest.split_once("= \"") {
                if let Some((m, _)) = rhs.split_once('"') {
                    modules.push(m.to_string());
                    cur_mod = Some(m.to_string());
                }
            }
        } else if t.starts_with("init_steps ") {
            // Scan all `init <init_sym> [-> <decl_sym>]` occurrences in this line.
            let mut rest = t;
            while let Some(pos) = rest.find("init ") {
                rest = &rest[pos + 5..];
                let init_sym = rest
                    .split(|ch: char| ch == ',' || ch == ']' || ch.is_whitespace())
                    .next()
                    .unwrap_or("");
                if !init_sym.starts_with("l_") {
                    continue;
                }
                let after = rest[init_sym.len()..].trim_start();
                if let Some(after_arrow) = after.strip_prefix("-> ") {
                    let decl_sym = after_arrow
                        .split(|ch: char| ch == ',' || ch == ']' || ch.is_whitespace())
                        .next()
                        .unwrap_or("");
                    if decl_sym.starts_with("l_") {
                        v36_init_by_decl.insert(decl_sym.to_string(), init_sym.to_string());
                    }
                } else if init_sym.contains("_00___x40_") {
                    if let Some(m) = &cur_mod {
                        v36_unnamed_by_mod
                            .entry(m.clone())
                            .or_default()
                            .push(init_sym.to_string());
                    }
                }
            }
        } else if let Some(rest) = t.strip_prefix("port \"") {
            if let Some((lean_name, _)) = rest.split_once('"') {
                pending_port_lean = Some(lean_name.to_string());
            }
        } else if let Some(lean_name) = pending_port_lean.take() {
            if let Some(rest) = t.strip_prefix("fn ") {
                if let Some((csym, params)) = rest.split_once('(') {
                    // the compiled parameters, `x0: …, x1: …` up to the closing parenthesis
                    let params = params.split(')').next().unwrap_or("");
                    let arity = params
                        .split(", ")
                        .filter(|p| {
                            p.strip_prefix('x')
                                .and_then(|r| r.split_once(':'))
                                .is_some_and(|(n, _)| {
                                    !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit())
                                })
                        })
                        .count();
                    v36_arity_by_lean.insert(lean_name.clone(), arity);
                    v36_lean_by_csym.insert(csym.to_string(), lean_name.clone());
                    v36_csym_by_lean.insert(lean_name, csym.to_string());
                }
            }
        }
    }

    let c = |n: &slean_ir::name::Name| env.export_name(n).unwrap_or_else(|| env.symbol_stem(n));
    // Maps v4.36 Lean suffix (`._@.<Mod>.<H36>._hygCtx._hyg.<N>`) ->
    // (target Lean suffix, v4.36 C suffix `_00___x40_...`, target C suffix `_00___x40_...`).
    let mut suffix_map: BTreeMap<String, (String, String, String)> = BTreeMap::new();
    let mut record_pair = |v36_init_csym: &str, target_init_lean: &str, target_init_csym: &str| {
        let Some(v36_init_lean) = v36_lean_by_csym.get(v36_init_csym) else {
            return;
        };
        let (Some(i36), Some(it)) = (v36_init_lean.find("._@."), target_init_lean.find("._@."))
        else {
            return;
        };
        let (Some(c36), Some(ct)) = (
            v36_init_csym.find("_00___x40_"),
            target_init_csym.find("_00___x40_"),
        ) else {
            return;
        };
        let s36 = &v36_init_lean[i36..];
        let st = &target_init_lean[it..];
        if s36 != st {
            suffix_map.insert(
                s36.to_string(),
                (
                    st.to_string(),
                    v36_init_csym[c36..].to_string(),
                    target_init_csym[ct..].to_string(),
                ),
            );
        }
    };
    for m in &modules {
        let Ok(schedule) = lean_abi_gen::calls::init_schedule(search, m) else {
            continue;
        };
        let mut target_unnamed: Vec<(String, String)> = Vec::new();
        for step in schedule {
            let Step::Init(e) = step else { continue };
            match &e.init_fn {
                Some(f) => {
                    let decl_sym = c(&e.decl);
                    if let Some(v36_init_csym) = v36_init_by_decl.get(&decl_sym) {
                        record_pair(v36_init_csym, &f.to_string(), &c(f));
                    }
                }
                None => {
                    let target_lean = e.decl.to_string();
                    let target_csym = c(&e.decl);
                    if target_csym.contains("_00___x40_") {
                        target_unnamed.push((target_lean, target_csym));
                    }
                }
            }
        }
        if let Some(v36_list) = v36_unnamed_by_mod.get(m) {
            if v36_list.len() == target_unnamed.len() {
                for (v36_csym, (t_lean, t_csym)) in v36_list.iter().zip(target_unnamed.iter()) {
                    record_pair(v36_csym, t_lean, t_csym);
                }
            }
        }
    }
    // Also collect module IR decl lists on demand so hygienic non-`initFn` ports (such as
    // `UInt8.reduceEq._@.<Mod>.<hash>._hygCtx._hyg.<N>` in `BuiltinSimprocs/{UInt,SInt}.lean`)
    // match their target-version hygiene hash + suffix when absent under v4.36's hash (spec 036 FR4).
    let mut mod_ir_decls: BTreeMap<String, Vec<(String, String, usize)>> = BTreeMap::new();
    let mut aliases: Vec<(String, String)> = Vec::new();
    for p in ports.iter_mut() {
        if let Some(idx) = p.lean.find("._@.") {
            let suf = &p.lean[idx..];
            if let Some((new_suf, c36_suf, ct_suf)) = suffix_map.get(suf) {
                let old_lean = p.lean.clone();
                let new_lean = format!("{}{}", &p.lean[..idx], new_suf);
                // the target declaration must take as many parameters as the v4.36 one
                let target_arity = env
                    .decl(&slean_ir::name::Name::parse_escaped(&new_lean))
                    .and_then(Result::ok)
                    .map(|d| d.params().len());
                if let (Some(a36), Some(at)) = (v36_arity_by_lean.get(&old_lean), target_arity)
                    && *a36 != at
                    && !compat.contains_key(&new_lean)
                {
                    eprintln!(
                        "abi-gen: {new_lean} takes {at} parameters, {old_lean} {a36}: its port is \
                         not renamed (the compiled original runs)"
                    );
                    continue;
                }
                if let Some(old_c) = v36_csym_by_lean.get(&old_lean) {
                    let new_c = old_c.replace(c36_suf.as_str(), ct_suf.as_str());
                    if *old_c != new_c {
                        aliases.push((old_c.clone(), new_c.clone()));
                        aliases.push((format!("{old_c}___boxed"), format!("{new_c}___boxed")));
                    }
                }
                p.lean = new_lean;
            } else if env
                .decl(&slean_ir::name::Name::parse_escaped(&p.lean))
                .and_then(Result::ok)
                .is_none()
            {
                // Extract `<Mod>` from `<base>._@.<Mod>.<digits>._hygCtx._hyg.<n>`.
                let after_at = &p.lean[idx + 4..];
                let mod_parts: Vec<&str> = after_at
                    .split('.')
                    .take_while(|seg| !seg.bytes().all(|b| b.is_ascii_digit()))
                    .collect();
                if mod_parts.is_empty() {
                    continue;
                }
                let mod_name = mod_parts.join(".");
                let decls = mod_ir_decls.entry(mod_name.clone()).or_insert_with(|| {
                    lean_abi_gen::calls::module_ir(search, &mod_name)
                        .ok()
                        .map(|ir| {
                            ir.decls
                                .iter()
                                .map(|d| {
                                    let n = d.name();
                                    (n.to_string(), c(n), d.params().len())
                                })
                                .collect()
                        })
                        .unwrap_or_default()
                });
                let prefix = format!("{}._@.{mod_name}.", &p.lean[..idx]);
                let mut matches: Vec<&(String, String, usize)> = decls
                    .iter()
                    .filter(|(name, _, _)| {
                        name.starts_with(&prefix)
                            && !name.contains("._redArg")
                            && !name.contains("._lam_")
                            && !name.contains("._spec_")
                            && !name.contains("._closed_")
                            && !name.contains(".__regBuiltin_")
                    })
                    .collect();
                if matches.len() == 1 {
                    let (new_lean, new_c, at) = matches.pop().unwrap();
                    let old_lean = p.lean.clone();
                    if let Some(a36) = v36_arity_by_lean.get(&old_lean)
                        && *a36 != *at
                        && !compat.contains_key(new_lean)
                    {
                        continue;
                    }
                    if let Some(old_c) = v36_csym_by_lean.get(&old_lean) {
                        if old_c != new_c {
                            aliases.push((old_c.clone(), new_c.clone()));
                            aliases.push((format!("{old_c}___boxed"), format!("{new_c}___boxed")));
                        }
                    }
                    p.lean = new_lean.clone();
                }
            }
        }
    }
    aliases
}

/// Convert `//!` inner doc comments to `//` so leaf files under `target/lean-abi/<minor>/` can be
/// loaded via `include!` inside `slean_version::abi_non_default_leaf_mod!`.
fn strip_inner_doc_comments(text: &str) -> String {
    text.lines()
        .map(|l| match l.strip_prefix("//!") {
            Some(rest) => format!("//{rest}"),
            None => l.to_string(),
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n"
}

fn write_exports(
    args: &[String],
    sysroot: &std::path::Path,
    minor: slean_version::LeanMinor,
) -> Result<(), String> {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fmt::Write as _;
    let is_default = minor.is_default();
    let flag = |f: &str| {
        args.iter()
            .position(|a| a == f)
            .and_then(|i| args.get(i + 1))
            .map(PathBuf::from)
    };
    let obj = flag("--obj").unwrap_or_else(|| PathBuf::from("target/slean/obj"));
    let stock = sysroot.to_path_buf();
    // spec 016 FR46: a generated constant may call the runtime's own C symbols.
    lean_abi_gen::calls::constants::set_runtime_symbols(crate::port_sigs::runtime_c_symbols());
    let only: Vec<std::ffi::OsString> = args
        .windows(2)
        .filter(|w| w[0] == "--crate")
        .map(|w| std::ffi::OsString::from(&w[1]))
        .collect();
    let force = args.iter().any(|a| a == "--force") || !is_default;
    // spec 016 FR70: `--verify` (`cargo xtask abi-verify`): check the attributed crates' every
    // #[lean_export] against the IR, writing nothing.
    let verify = args.iter().any(|a| a == "--verify");
    // spec 016 FR67: `--keep-internal`: no FR62 pruning, so every entry has its port block (the
    // migration to attributes reads them).
    let keep_internal = args.iter().any(|a| a == "--keep-internal");
    // `--init-gaps`: for each generated module left without `init_steps` (its compiled
    // initializer runs: `xtask originals`' "original initializers"), print the computed constants
    // that have no Rust behind it (spec 016 FR37's condition), the ports its init! steps wait for.
    let init_gaps = args.iter().any(|a| a == "--init-gaps");
    // spec 016 FR46: `--constants` writes each crate's generated closed constants (src/gen/
    // constants.rs and ports.txt's generated section) instead of its exports, from every crate;
    // `--on` switches every generated entry on (the landing gate's switch).
    let constants = args.iter().any(|a| a == "--constants");
    // spec 016 FR46: the initializer-computed constants join the alias statics (`--aliases-only`:
    // the alias statics alone).
    let computed_mode = !args.iter().any(|a| a == "--aliases-only");
    // Each module's coverage of its computed constants, printed (`--report`).
    let report = args.iter().any(|a| a == "--report");
    // spec 016 FR50/FR51: slean-lake's configuration generators run whatever the exports' state.
    let lake_gen = args.iter().any(|a| a == "--encoders" || a == "--decoders");
    let constants_on = constants && args.iter().any(|a| a == "--on");
    // spec 016 FR40: `--monads A,B` adds the crates with a port in one of those monads (a changed
    // row of handles.txt or import-handles.txt), decided once Lean's declarations are loaded.
    let monads: BTreeSet<String> = args
        .windows(2)
        .filter(|w| w[0] == "--monads")
        .flat_map(|w| w[1].split(',').map(String::from).collect::<Vec<_>>())
        .filter(|m| !m.is_empty())
        .collect();
    let mut crates = Vec::new();
    for e in std::fs::read_dir("crates").map_err(|e| e.to_string())? {
        let dir = e.map_err(|e| e.to_string())?.path();
        // spec 016 FR67: a crate whose ports are #[lean_export] attributes has no ports.txt.
        if crate::lean_export::has_ports(&dir) {
            crates.push(dir);
        }
    }
    crates.sort();
    if verify {
        crates.retain(|d| crate::lean_export::is_attributed(d));
    }
    if is_default {
        crate::lean_export::check_derived_unique(std::path::Path::new("."))?;
    }
    if crates.is_empty() && !verify {
        eprintln!("abi-gen: no crates/*/ports.txt");
        return Ok(());
    }
    // spec 016 FR28: `--crate X` (repeatable) regenerates those crates; otherwise only the crates
    // whose exports do not record their `ports.txt`'s fingerprint, decided before anything is
    // loaded (`--force`: every crate). With `--monads`, every crate stays a candidate until then.
    if monads.is_empty() && !only.is_empty() {
        crates.retain(|d| d.file_name().is_some_and(|n| only.iter().any(|c| c == n)));
        if crates.is_empty() {
            return Err(format!(
                "--crate {}: no crates/<dir>/ports.txt",
                only.iter()
                    .map(|c| c.to_string_lossy())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
    } else if monads.is_empty() && !force && !constants && !lake_gen {
        crates.retain(|d| !exports_up_to_date(d));
        if crates.is_empty() {
            eprintln!(
                "abi-gen: every crate's exports match its ports.txt (--force regenerates them)"
            );
            return Ok(());
        }
    }
    // The modules as the linked objects were compiled: the Lean build's own .oleans and .ir, with
    // slean's lean-patches (a patch can add an import, as 0040 does to Lean.Elab.Import).
    // `SLEAN_ABI_GEN_TIMES=1` prints each phase's time (the lander's generation step).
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
    // spec 016 FR50: `--encoders` writes slean-lake's configuration encoders instead of exports;
    // FR51: `--decoders` its configuration TOML decoders.
    if args.iter().any(|a| a == "--encoders") {
        let enc = tdb.lake_encoders(&env)?;
        return write_lake_gen(&ENCODERS_GEN, &enc, args.iter().any(|a| a == "--on"), minor);
    }
    if args.iter().any(|a| a == "--decoders") {
        let dec = tdb.lake_decoders(&env)?;
        return write_lake_gen(&DECODERS_GEN, &dec, args.iter().any(|a| a == "--on"), minor);
    }
    let t1 = std::time::Instant::now();
    // Each module's imports in emitInitFn's order (`lean_patches::import_order`), from one
    // `module_infos`: that sorts every module's declarations, so calling it per swapped module
    // cost a run most of its time.
    let import_orders: std::collections::HashMap<String, Vec<(String, bool)>> = env
        .module_infos()
        .iter()
        .map(|m| (m.name.to_string(), crate::port_sigs::import_order_of(m)))
        .collect();
    stamp("import orders", t1);
    // spec 002 FR29: the initializer chains the glue writes skip the Init and Std modules that have
    // nothing to initialize (see `flatten_inits`).
    let init_chains = InitChains::new(&env, &search_for_inits(sysroot));
    let rust_named = crate::link_check::rust_referenced_symbols(&crate::util::repo_root());
    let t1 = std::time::Instant::now();
    let mut st = slean_term::Local::new(tdb.db.terms());
    let _ = &obj;
    let lean_h_inline: rustc_hash::FxHashSet<String> = {
        let lean_h = resolve_lean_h(&stock);
        lean_abi_gen::calls::skeleton::lean_h_inline_functions(
            &std::fs::read_to_string(&lean_h).map_err(|e| format!("{}: {e}", lean_h.display()))?,
        )
    };
    let v36_search: Option<Vec<PathBuf>> = if is_default {
        None
    } else {
        resolve_sysroot(slean_version::LeanMinor::V4_36, true)
            .ok()
            .map(|p| vec![p.join("lib/lean")])
    };
    let mut init_remap_cache: std::collections::HashMap<
        String,
        std::collections::HashMap<String, String>,
    > = Default::default();
    // spec 016 FR53: the Lean-core symbols compiled code downstream calls, by module.
    let downstream = downstream_refs(std::path::Path::new("porting/downstream-refs.tsv"))?;
    // spec 016 FR53: the C symbols slean's Rust imports (`import!`, `global!`, `pap`).
    let rust_refs = rust_referenced_symbols(std::path::Path::new("crates"));
    // spec 016 FR62: internal symbols (private / `_lam_` / `spec_` / `_hyg`) that MUST remain
    // C-ABI exported in `exports.rs` (referenced by Rust crates, generated constants/derived/
    // encoders/decoders/lean-calls, `#[lean_obj::builtin_*]` attributes, `downstream-refs.tsv`,
    // or cross-module `.ir` calls).
    let (live_internal_syms, live_internal_decls) = if is_default && !constants {
        collect_live_internal_symbols(
            std::path::Path::new("crates"),
            &search[0],
            &env,
            &downstream,
        )?
    } else {
        Default::default()
    };
    stamp("referenced_symbols", t1);
    if !monads.is_empty() {
        // spec 016 FR41/FR42: a port is in a changed monad's crate when its type mentions every
        // name of that monad's group: a named monad itself; an unnamed stack's key (`StateRefT
        // <σ> <m>`, `ReaderT <ρ> <m>`) both its state or context type's head and its inner monad
        // (either alone, `Std.HashSet` or `Lean.Meta.MetaM`, is mentioned by far more ports).
        let groups: Vec<BTreeSet<String>> = monads
            .iter()
            .map(|m| {
                match m
                    .strip_prefix("StateRefT ")
                    .or_else(|| m.strip_prefix("ReaderT "))
                {
                    Some(rest) => {
                        let head = rest.split(' ').next().unwrap_or(rest);
                        let inner = rest.rsplit(' ').next().unwrap_or(rest);
                        [head.trim_start_matches('(').to_string(), inner.to_string()].into()
                    }
                    None => [m.clone()].into(),
                }
            })
            .collect();
        crates.retain(|d| {
            d.file_name().is_some_and(|n| only.iter().any(|c| c == n))
                || crate::lean_export::ports_text(d)
                    .ok()
                    .and_then(|text| lean_abi_gen::calls::exports::read_ports(&text).ok())
                    .is_some_and(|ports| {
                        ports.iter().any(|p| {
                            p.via.as_ref().is_some_and(|v| monads.contains(v))
                                || groups.iter().any(|g| {
                                    g.iter()
                                        .all(|n| type_mentions(&tdb, &p.lean, &[n.clone()].into()))
                                })
                        })
                    })
        });
        eprintln!(
            "abi-gen: --monads {}: {} crate(s)",
            monads.iter().cloned().collect::<Vec<_>>().join(","),
            crates.len()
        );
    }
    // spec 002 FR29: the release's objects of Init and Std, read once a crate swaps one of their
    // modules.
    let mut init_std_objs: Option<InitStdObjects> = None;
    // spec 016 FR70: `--verify` also checks every import!'s ownership annotations against the IR.
    if verify {
        let (n, errors) =
            crate::lean_export::check_imports(std::path::Path::new("."), &env, &search)?;
        if !errors.is_empty() {
            return Err(format!(
                "abi-verify: {} import! argument(s) whose ownership is not the IR's (spec 016 FR70):\n  {}",
                errors.len(),
                errors.join("\n  ")
            ));
        }
        eprintln!("abi-verify: {n} import! items match the IR");
    }
    for dir in crates {
        let tc = std::time::Instant::now();
        let text = crate::lean_export::ports_text(&dir).map_err(|e| e.to_string())?;
        // spec 016 FR67: the crate's ports are its functions' #[lean_export] attributes: their
        // glue is the attribute's, each checked here against the IR (on the default version;
        // another version's build generates its own glue from the same port list).
        let attributed = is_default && crate::lean_export::is_attributed(&dir);
        let source = if attributed {
            Some(crate::lean_export::scan(&dir)?)
        } else {
            None
        };
        let mut check = crate::lean_export::Check::default();
        // spec 016 FR52: the declarations this crate records unreferenced keep no forward.
        let dead = unreferenced_symbols(&text);
        // spec 016 FR46: the derived defaults lean-derive leaves to the constants generator.
        let left_out = derived_left_out(
            &std::fs::read_to_string(dir.join("derived-left-out.txt")).unwrap_or_default(),
        );
        let krate = dir
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        // The constants are computed from the other ports, so a constant ported in the generated
        // section stays a candidate (the generation is a fixpoint). On non-4.36 builds, replace
        // v4.36's generated sections in `ports.txt` with the target version's `.entries.txt`
        // generated under `target/lean-abi/<minor>/`.
        let ports_text = if is_default {
            if constants {
                without_constants_section(&text)
            } else {
                text.clone()
            }
        } else {
            let mut base = without_section(&text, &DERIVED_SECTION);
            base = without_section(&base, &CONSTANTS);
            base = without_section(&base, &ENCODERS);
            base = without_section(&base, &DECODERS);
            let compat = read_ports_compat(&dir, minor)?;
            let mut base_decls: std::collections::HashSet<String> = base
                .lines()
                .filter_map(|l| {
                    let s = l.split('#').next().unwrap_or("").trim();
                    let s = s.strip_prefix("pending ").unwrap_or(s);
                    s.split('=').next().map(|d| d.trim().to_string())
                })
                .filter(|d| !d.is_empty())
                .collect();
            for (d, v) in &compat {
                if v == "hold" || v == "pending" {
                    base_decls.insert(d.clone());
                }
            }
            let append_filtered =
                |dst: &mut String, src: &str, seen: &mut std::collections::HashSet<String>| {
                    dst.push('\n');
                    for l in src.lines() {
                        let s = l.split('#').next().unwrap_or("").trim();
                        let s = s.strip_prefix("pending ").unwrap_or(s);
                        if let Some(d) = port_decl(s) {
                            if !seen.insert(d.to_string()) {
                                continue;
                            }
                        }
                        dst.push_str(l);
                        dst.push('\n');
                    }
                };
            let abi_base = abi_out_dir(minor);
            // The declarations this version's ports-compat holds (`= pending`).
            let held = held_by_compat(&read_ports_compat(&dir, minor)?);
            if let Ok(d) =
                std::fs::read_to_string(abi_base.join(format!("derived/{krate}.entries.txt")))
            {
                append_filtered(&mut base, &d, &mut base_decls);
            }
            if !constants {
                if let Ok(c) =
                    std::fs::read_to_string(abi_base.join(format!("constants/{krate}.entries.txt")))
                {
                    base = merge_version_constants(&base, &c, &held);
                }
                if krate == "slean-lake" {
                    for f in ["lake/encoders.entries.txt", "lake/decoders.entries.txt"] {
                        if let Ok(e) = std::fs::read_to_string(abi_base.join(f)) {
                            append_filtered(&mut base, &e, &mut base_decls);
                        }
                    }
                }
            }
            base
        };
        let mut ports = lean_abi_gen::calls::exports::read_ports(&ports_text)?;
        if !is_default {
            let compat = read_ports_compat(&dir, minor)?;
            // The declarations this version's own generated constants port (its `.entries.txt`).
            let version_generated: std::collections::BTreeSet<String> = if constants {
                Default::default()
            } else {
                std::fs::read_to_string(
                    abi_out_dir(minor).join(format!("constants/{krate}.entries.txt")),
                )
                .unwrap_or_default()
                .lines()
                .filter_map(|l| port_decl(l).map(str::to_owned))
                .collect()
            };
            let mut compat_matched: BTreeSet<String> = BTreeSet::new();
            let apply_compat = |ports: &mut Vec<lean_abi_gen::calls::exports::Port>,
                                matched: &mut BTreeSet<String>| {
                apply_ports_compat(ports, &compat, &version_generated, matched)
            };
            apply_compat(&mut ports, &mut compat_matched);
            let init_aliases = rewrite_init_fn_hashes(
                &dir.join("src/gen/exports.rs"),
                &search,
                &env,
                &compat,
                &mut ports,
            );
            if !constants {
                let alias_dir = abi_out_dir(minor).join("init-aliases");
                std::fs::create_dir_all(&alias_dir)
                    .map_err(|e| format!("{}: {e}", alias_dir.display()))?;
                let alias_text: String = init_aliases
                    .iter()
                    .map(|(old_c, new_c)| format!("{old_c} {new_c}\n"))
                    .collect();
                std::fs::write(alias_dir.join(format!("{krate}.txt")), &alias_text)
                    .map_err(|e| e.to_string())?;
            }
            apply_compat(&mut ports, &mut compat_matched);
            let unmatched: Vec<&String> = compat
                .keys()
                .filter(|k| !compat_matched.contains(*k))
                .collect();
            if !unmatched.is_empty() {
                eprintln!(
                    "abi-gen ({}): {krate}/ports-compat.txt: {} line(s) name no port of this version, e.g. `{}`",
                    minor.minor_str(),
                    unmatched.len(),
                    unmatched[0]
                );
            }
        }
        let mut generated = lean_abi_gen::calls::constants::Generated::default();
        // spec 016 FR46: the generated initializer-computed constants of modules whose constant
        // set is not wholly covered, kept pending (a module with some of them ported would run
        // the rest on the IR interpreter at start-up).
        let mut forced: std::collections::BTreeSet<String> = Default::default();
        let mut auto_on: std::collections::BTreeSet<String> = Default::default();
        let (mut covered_modules, mut pending_modules) = (0usize, 0usize);
        let v36_lam_blocks = if is_default {
            Default::default()
        } else {
            read_v36_lam_port_blocks(&dir.join("src/gen/exports.rs"))
        };
        let mut by_module: BTreeMap<String, Vec<lean_abi_gen::calls::exports::Port>> =
            BTreeMap::new();
        let mut v36_lam_by_module: BTreeMap<String, Vec<(String, Vec<String>)>> = BTreeMap::new();
        let mut pending_by_module: BTreeMap<String, Vec<lean_abi_gen::calls::exports::Port>> =
            BTreeMap::new();
        let mut module_only: BTreeSet<String> = BTreeSet::new();
        let mut skipped_missing = 0usize;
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
        for mut p in ports {
            // On non-4.36 builds, hand-written internal `._lam_` ports keep their v4.36 wrapper
            // block when their enclosing declaration exists in the target version, so the crate's
            // own Rust function and `pap fn` arity stay matched even when the target Lean compiler
            // lifted a different capture set.
            if !is_default
                && !p.pending
                && p.lean.contains("._lam_")
                && !p.rust.starts_with("derived::")
                && !p.rust.starts_with("gen_constants::")
                && !p.rust.contains("compat_entries::")
                && find_rec(&p.lean).is_some()
                && let Some(((m, _), (blk, syms))) =
                    v36_lam_blocks.iter().find(|((_, decl), _)| decl == &p.lean)
                // A lambda ports-compat retargets (redone for this version) takes its signature
                // from the target's IR instead.
                && blk.contains(&format!("= crate::{} {{", p.rust))
                && lean_abi_gen::calls::module_ir(&search, m).is_ok()
            {
                v36_lam_by_module
                    .entry(m.clone())
                    .or_default()
                    .push((blk.clone(), syms.clone()));
                by_module.entry(m.clone()).or_default();
                continue;
            }
            // spec 016 FR31: `M = module` swaps module `M` whole with no ported function (a module
            // of imports only, such as `Lean`): its block forwards every required symbol.
            if lean_abi_gen::calls::exports::is_module_only(&p) {
                if lean_abi_gen::calls::module_ir(&search, &p.lean).is_err() {
                    if !is_default {
                        skipped_missing += 1;
                        continue;
                    }
                    lean_abi_gen::calls::module_ir(&search, &p.lean)
                        .map_err(|e| format!("{}: `{} = module`: {e}", dir.display(), p.lean))?;
                }
                module_only.insert(p.lean.clone());
                by_module.entry(p.lean.clone()).or_default();
                continue;
            }
            // A compiler-made declaration (`X._lam_N`, ...) has no constant: its module is that of the
            // nearest constant it is named under (a hygienic name's macro scopes, `X._lam_N._@.M._hyg.N`,
            // kept after its stripped components). A specialization `f._at_.g.spec_N…` is made in
            // `g`'s module (LCNF's Specialize names it after the declaration it specializes in).
            let rec = match find_rec(&p.lean) {
                Some(r) => r,
                None if !is_default => {
                    if let Some(remapped) = remap_init_fn(
                        &p.lean,
                        &search,
                        v36_search.as_deref(),
                        &mut init_remap_cache,
                    ) && let Some(r) = find_rec(&remapped)
                    {
                        p.lean = remapped;
                        r
                    } else {
                        skipped_missing += 1;
                        continue;
                    }
                }
                None => {
                    return Err(format!(
                        "{}: ports.txt names no constant {}",
                        dir.display(),
                        p.lean
                    ));
                }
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
        if !is_default && minor.minor() <= 35 {
            // Modules that underwent a wholesale data/syntax rewrite between v4.35 and v4.36:
            // - `Lean.DocString.Parser` + `Lean.DocString.Add` + `Lean.Elab.DocString*`: Verso
            //   syntax kinds changed from `Lean.Doc.Syntax.*` to `Lean.Doc.Parser.*`.
            // - `Lean.Meta.Tactic.Grind.Order.StructId`: v4.36 moved order classification into
            //   `Sym.Arith`; v4.35 classifies inline into `Order.State.structs`.
            // - `Lake.Build.Module` + `Lake.Build.Library`: v4.36 split `leanArts` into
            //   `elabArts`/`irArts`, added `metaExportInfo` / `postponeCompile` / `irSigTrace`,
            //   and changed `ModuleExportInfo`/`ModuleImportInfo`/`ModuleOutputArtifacts` layouts.
            // Keep v4.35's compiled pure-Lean modules on <= v4.35 (spec 036 FR4).
            for skip in [
                "Lean.DocString",
                "Lean.DocString.Parser",
                "Lean.DocString.Add",
                "Lean.DocString.DeferredCheck",
                "Lean.Elab.DocString",
                "Lean.Elab.DocString.Builtin",
                "Lean.Elab.DocString.Builtin.Keywords",
                "Lean.Elab.DocString.Builtin.Parsing",
                "Lean.Elab.DocString.Builtin.Postponed",
                "Lean.Elab.DocString.Builtin.Scopes",
                "Lean.Meta.Tactic.Grind.Order.StructId",
                "Lake.Build.Module",
                "Lake.Build.Library",
                "Lake.Build.Actions",
                "Lake.Build.ModuleArtifacts",
                "Lean.Compiler.LCNF.ExplicitRC",
                "Lean.Compiler.LCNF.ToImpure",
            ] {
                by_module.remove(skip);
                v36_lam_by_module.remove(skip);
                module_only.remove(skip);
            }
            // In <= v4.35, `Lean.LocalDeclKind.ofBinderName` lived in `Lean.Elab.BindersUtil`
            // (owned by `slean-elab`) before moving to `Lean.LocalContext` (`slean-data`) in v4.36.
            if krate == "slean-data" {
                by_module.remove("Lean.Elab.BindersUtil");
                v36_lam_by_module.remove("Lean.Elab.BindersUtil");
                module_only.remove("Lean.Elab.BindersUtil");
            }
            // `Lean.Elab.Tactic.VCGen.*` + `Lean.Elab.Tactic.Do.*` (`slean-tactic-do`) underwent
            // a wholesale lemma/WP rewrite between v4.35 and v4.36 (`Std.WP` / `Lean.Order`).
            let vcgen_do: Vec<String> = by_module
                .keys()
                .filter(|m| {
                    m.starts_with("Lean.Elab.Tactic.VCGen") || m.starts_with("Lean.Elab.Tactic.Do")
                })
                .cloned()
                .collect();
            for m in vcgen_do {
                by_module.remove(&m);
                v36_lam_by_module.remove(&m);
                module_only.remove(&m);
            }
        }
        if !is_default && minor.minor() <= 34 {
            // `Lean.Meta.Tactic.BVDecide.*` (pre-SymM) and `Lean.Compiler.LCNF.ToLCNF` (51 diffs
            // in 4.35 vs 4.34) and `slean-lake` (106 drifted Lake decls; compiled `libLake.a`
            // runs via `lake_main`) run as compiled originals on <= v4.34 (spec 036 FR4).
            // So does the `do` elaborator (slean-elab-decl's Lean.Elab.Do and Lean.Elab.BuiltinDo, the
            // former slean-elab-do): v4.35 reworked it (erased projections, loop invariants, `MutVar`
            // state, forwarders); 32 of its ports differ in v4.34.1 (31 in v4.33.1), 20 are gone, and
            // Rust callers reach the changed ones from nearly every other `do` module (port-drift
            // --base 4.36, --callers).
            let skip_34: Vec<String> = by_module
                .keys()
                .filter(|m| {
                    m.starts_with("Lean.Meta.Tactic.BVDecide")
                        || m.as_str() == "Lean.Compiler.LCNF.ToLCNF"
                        || m.as_str() == "Lean.Linter.CodeQuality.Frontend"
                        || (krate == "slean-elab"
                            && matches!(
                                m.as_str(),
                                "Lean.Server.InfoUtils" | "Lean.Server.Requests"
                            ))
                        || krate == "slean-lake"
                        || (krate == "slean-elab-decl" && is_do_elaborator_module(m))
                })
                .cloned()
                .collect();
            for m in skip_34 {
                by_module.remove(&m);
                v36_lam_by_module.remove(&m);
                module_only.remove(&m);
            }
        }
        if !is_default && minor.minor() >= 37 {
            // spec 036 FR4: Lake, grind's tactic frontend (slean-tactic-meta's grind_elab, the former
            // slean-grind-elab) and Tactic-Do run as compiled originals on >= v4.37 (their Rust
            // modules are gated behind `if_lt_4_37!`), and SemanticHighlighting is
            // gated out of `slean-server`. slean-grind's ports run there except the ones its
            // ports-compat.txt holds (cutsat, CommRing, start-up, port-drift).
            let skip_37: Vec<String> = by_module
                .keys()
                .filter(|m| {
                    (krate == "slean-lake" && m.as_str() != "Lake.Build.Actions")
                        || krate == "slean-tactic-do"
                        || (krate == "slean-tactic-meta"
                            && is_module_tree(m, "Lean.Elab.Tactic.Grind"))
                        || m.as_str() == "Lean.Server.FileWorker.SemanticHighlighting"
                        || m.as_str()
                            == "Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Substructure"
                        || m.as_str() == "Std.Time.Format.Basic"
                })
                .cloned()
                .collect();
            for m in skip_37 {
                by_module.remove(&m);
                v36_lam_by_module.remove(&m);
                module_only.remove(&m);
            }
        }
        let mut out = String::new();
        if attributed {
            // spec 016 FR67: the ported functions' entries are their attributes'; the module
            // tables stay here.
            let _ = writeln!(
                out,
                "//! Generated by `cargo xtask abi-gen --exports` from this crate's #[lean_export]\n//! attributes; do not edit. For each module with a ported function, one `lean_obj::export!`\n//! table: its globals, its initializers and forwarders to the original for its other required\n//! symbols, so the module swaps whole (spec 016), and the C entries its attributed functions\n//! define (`keep`, spec 016 FR67).\n{}\n",
                fingerprint_line(ports_fingerprint(text.as_bytes()))
            );
        } else {
            let _ = writeln!(
                out,
                "//! Generated by `cargo xtask abi-gen --exports` from this crate's `ports.txt`; do not\n//! edit. For each module with a ported function, one `lean_obj::export!`: the entries of its\n//! ported functions, and forwarders to the original for its other required symbols, its globals\n//! and its initializers, so the module swaps whole (spec 016). Pending ports get their glue\n//! type-checked only (spec 016 FR27).\n{}\n",
                fingerprint_line(ports_fingerprint(text.as_bytes()))
            );
        }
        let mut mods = Vec::new();
        let mut entries = 0;
        let mut pruned_internal = 0usize;
        for (module, ports) in &by_module {
            let ir = lean_abi_gen::calls::module_ir(&search, module)?;
            let sched = lean_abi_gen::calls::init_schedule(&search, module)?;
            let filtered_ports: Vec<lean_abi_gen::calls::exports::Port>;
            let all_module_symbols: Vec<String>;
            let had_non_native_ports: bool;
            let active_ports: &[lean_abi_gen::calls::exports::Port] = if is_default && !constants {
                use slean_ir::interp::Env as _;
                let mut sched_syms: std::collections::HashSet<String> = Default::default();
                let mut sched_decls: std::collections::HashSet<String> = Default::default();
                for step in &sched {
                    match step {
                        lean_abi_gen::calls::Step::Init(e) => {
                            sched_syms.insert(
                                env.export_name(&e.decl)
                                    .unwrap_or_else(|| env.symbol_stem(&e.decl)),
                            );
                            if let Some(f) = &e.init_fn {
                                sched_syms.insert(
                                    env.export_name(f).unwrap_or_else(|| env.symbol_stem(f)),
                                );
                            } else if let Some((reg_decl, _)) = builtin_registration(
                                &e.decl.to_string(),
                                ir.decls
                                    .iter()
                                    .find(|d| d.name() == &e.decl)
                                    .and_then(declared_registration_callee)
                                    .as_deref(),
                            ) {
                                sched_decls.insert(reg_decl);
                            }
                        }
                        lean_abi_gen::calls::Step::Constant { name, .. } => {
                            sched_syms.insert(
                                env.export_name(name)
                                    .unwrap_or_else(|| env.symbol_stem(name)),
                            );
                        }
                    }
                }
                let ir_by_name: std::collections::HashMap<String, &slean_ir::types::Decl> =
                    ir.decls.iter().map(|d| (d.name().to_string(), d)).collect();
                let mut kept = Vec::with_capacity(ports.len());
                let mut all_syms = Vec::with_capacity(ports.len() * 2);
                let mut non_native = false;
                for p in ports {
                    let decl = ir_by_name.get(&p.lean).copied().or_else(|| {
                        let n = slean_ir::name::Name::from_dotted(&p.lean);
                        ir.decls.iter().find(|d| d.name() == &n)
                    });
                    let is_extern = matches!(decl, Some(slean_ir::types::Decl::Extern { .. }));
                    if !is_extern && !p.pending {
                        non_native = true;
                    }
                    let c_sym = decl.map(|d| {
                        env.export_name(d.name())
                            .unwrap_or_else(|| env.symbol_stem(d.name()))
                    });
                    if let Some(s) = &c_sym {
                        all_syms.push(s.clone());
                        all_syms.push(format!("{s}___boxed"));
                    }
                    let has_explicit_export =
                        decl.is_some_and(|d| env.export_name(d.name()).is_some());
                    let keep = should_keep_export(
                        &p.lean,
                        attributed
                            || keep_internal
                            || p.pending
                            || is_extern
                            || has_explicit_export
                            || init_std_package(module).is_some()
                            || sched_decls.contains(&p.lean),
                        c_sym.as_deref(),
                        &sched_syms,
                        &live_internal_syms,
                        &live_internal_decls,
                    );
                    if keep {
                        kept.push(p.clone());
                    } else {
                        pruned_internal += 1;
                    }
                }
                filtered_ports = kept;
                all_module_symbols = all_syms;
                had_non_native_ports = non_native;
                &filtered_ports
            } else if is_default {
                all_module_symbols = Vec::new();
                had_non_native_ports = false;
                ports
            } else {
                let ir_names: BTreeSet<String> =
                    ir.decls.iter().map(|d| d.name().to_string()).collect();
                let mut seen_lean: BTreeSet<String> = BTreeSet::new();
                filtered_ports = ports
                    .iter()
                    .filter(|p| {
                        let ok = version_port_exists(&ir_names, &p.lean, &p.rust)
                            && seen_lean.insert(p.lean.clone());
                        if !ok {
                            skipped_missing += 1;
                        }
                        ok
                    })
                    .cloned()
                    .collect();
                all_module_symbols = Vec::new();
                had_non_native_ports = false;
                &filtered_ports
            };
            let pi = match lean_abi_gen::calls::exports::port_items(
                &tdb,
                &env,
                &mut st,
                module,
                &ir.decls,
                active_ports,
            ) {
                Ok(pi) => pi,
                // spec 036 FR2: on another Lean version, a port whose v4.36 signature that version
                // changed (a lambda lifted over other captures) is left out, logged, and the
                // module's other ports are kept.
                Err(_) if !is_default => {
                    let mut kept = Vec::new();
                    for p in active_ports.iter() {
                        let one = std::slice::from_ref(p);
                        match lean_abi_gen::calls::exports::port_items(
                            &tdb, &env, &mut st, module, &ir.decls, one,
                        ) {
                            Ok(_) => kept.push(p.clone()),
                            Err(e) => {
                                skipped_missing += 1;
                                eprintln!(
                                    "abi-gen ({}): {}: left out `{}`: {e}",
                                    minor.minor_str(),
                                    dir.display(),
                                    p.lean
                                );
                            }
                        }
                    }
                    lean_abi_gen::calls::exports::port_items(
                        &tdb, &env, &mut st, module, &ir.decls, &kept,
                    )?
                }
                Err(e) => return Err(e),
            };
            if !pi.natives.is_empty() {
                // The `@[extern]` declarations named: entries under their C symbols.
                let nname = format!("{}_natives", module.replace('.', "_").to_lowercase());
                let _ = writeln!(
                    out,
                    "lean_obj::export! {{\n    natives {nname};\n{}}}\n",
                    pi.natives
                );
                entries += pi.natives.lines().count();
                mods.push(nname);
            }
            let (mut items, mut symbols) = (pi.code, pi.symbols);
            if let Some(lams) = v36_lam_by_module.get(module) {
                for (blk, syms) in lams {
                    items.push_str(blk);
                    symbols.extend(syms.iter().cloned());
                }
            }
            if items.is_empty() && !module_only.contains(module) && !had_non_native_ports {
                // Every port is an `@[extern]`: the module itself is not swapped.
                continue;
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
                    init_std_objs = Some(init_std_objects(&stock, minor)?);
                }
                let objs = init_std_objs.as_ref().expect("just set");
                crate::port_sigs::skeleton_parts(
                    module,
                    &ir,
                    &env,
                    &objs.dirs[pkg],
                    &objs.referenced,
                    &skip,
                    &import_order,
                )?
            } else {
                crate::port_sigs::skeleton_parts_from_ir(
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
            if constants {
                // Every entry of the module, active or pending: a hand or derived port keeps its
                // declaration (the initializer-computed constants come from the init schedule,
                // not from the alias statics the skeleton already filters).
                let ported: BTreeSet<String> = ports
                    .iter()
                    .chain(pending_by_module.get(module).into_iter().flatten())
                    .map(|p| p.lean.clone())
                    .collect();
                // The alias statics only (spec 016 FR46): a module with a ported global its
                // initializer computes gets its initializer replaced by `init!` steps (FR22), and
                // each global left unported then runs on the IR interpreter, which loads the IR of
                // the module's whole import closure at startup (+776% `lean` startup for
                // TermElabM's, Dec 11). An instance named like a derived one that an `instance`
                // command wrote is this generator's (`Lean.KVMap.instBEq`), lean-derive's
                // otherwise.
                let candidates: Vec<slean_ir::name::Name> = ir
                    .decls
                    .iter()
                    .filter(|d| {
                        lean_abi_gen::calls::constants::is_derived_instance(&d.name().to_string())
                    })
                    .map(|d| d.name().clone())
                    .collect();
                let mut hand = lean_abi_gen::calls::hand_written(&search, module, &candidates)?;
                // spec 016 FR46: the derived defaults lean-derive leaves to this generator
                // (`derived-left-out.txt`, written by `abi-gen --safe`: closures in their fields).
                hand.extend(left_out.iter().cloned());
                // A derived instance at a proposition (`instInhabitedTrue`): lean-derive has no
                // view of it.
                hand.extend(
                    candidates
                        .iter()
                        .filter(|n| tdb.instance_of_prop(&n.to_string()))
                        .cloned(),
                );
                // spec 016 FR46 (initializer-computed constants): the
                // module's init schedule's constant steps join the alias statics as targets, and
                // each module's coverage is reported (generated, ported by hand or lean-derive,
                // uncovered).
                let mut targets = parts.aliases.clone();
                // Every 0-parameter public `Fdecl` (and its `_redArg`) in `ir.decls` that is not
                // already ported is a static-data constant candidate (equivalent to `skeleton_parts`'
                // non-zeroed data symbols, without needing compiled `.o` files).
                for d in &ir.decls {
                    if let slean_ir::types::Decl::Fdecl { name, params, .. } = d
                        && params.is_empty()
                    {
                        let sym = lean_abi_gen::calls::constants::Callees::symbol(&env, name);
                        let base = sym.strip_suffix("___boxed").unwrap_or(&sym);
                        let base = base.strip_suffix("___redArg").unwrap_or(base);
                        let is_public = base.starts_with("l_")
                            && !base.starts_with("l___private")
                            && !base.contains("___");
                        let is_needed = is_public
                            || sym.ends_with("___proj")
                            || rust_refs.contains(&sym)
                            || downstream
                                .get(module.as_str())
                                .is_some_and(|v| v.iter().any(|s| s == &sym))
                            || name.to_string().contains(".instImpl._@.");
                        if is_needed && !skip.contains(&sym) && !targets.contains(&sym) {
                            targets.push(sym);
                        }
                    }
                }
                targets.sort();
                // The globals the module's initializer computes that no entry ports (the glue's
                // `globals` and `scalar_globals`, and the init schedule's constant steps): every
                // one must have a Rust value before any of them switches on.
                let mut must: Vec<String> = vec![];
                let mut by_init: BTreeSet<String> = BTreeSet::new();
                if computed_mode {
                    must.extend(parts.globals.iter().cloned());
                    must.extend(parts.scalars.iter().map(|(s, _)| s.clone()));
                    for step in lean_abi_gen::calls::init_schedule(&search, module)? {
                        match step {
                            lean_abi_gen::calls::Step::Constant { name, .. } => {
                                let sym =
                                    lean_abi_gen::calls::constants::Callees::symbol(&env, &name);
                                if !must.contains(&sym) {
                                    must.push(sym);
                                }
                            }
                            // A global an init entry sets is covered once its `initFn` is ported:
                            // the init step runs the Rust function.
                            lean_abi_gen::calls::Step::Init(e) => {
                                if let Some(f) = &e.init_fn
                                    && skip.contains(
                                        &lean_abi_gen::calls::constants::Callees::symbol(&env, f),
                                    )
                                {
                                    by_init.insert(
                                        lean_abi_gen::calls::constants::Callees::symbol(
                                            &env, &e.decl,
                                        ),
                                    );
                                }
                            }
                        }
                    }
                    for s in &must {
                        if !targets.contains(s) {
                            targets.push(s.clone());
                        }
                    }
                }
                let before = generated.ports.len();
                let before_skipped = generated.skipped.len();
                lean_abi_gen::calls::constants::translate(
                    &mut generated,
                    &ir.decls,
                    &env,
                    &targets,
                    &ported,
                    &hand,
                );
                if computed_mode && !must.is_empty() {
                    let new = &generated.port_symbols[before..];
                    let miss: Vec<&String> = must
                        .iter()
                        .filter(|s| !new.contains(s) && !skip.contains(*s) && !by_init.contains(*s))
                        .collect();
                    if miss.is_empty() {
                        covered_modules += 1;
                        // A wholly covered module's computed constants are on, whatever `--on` says
                        // (the lander's regeneration passes none): coverage alone decides.
                        for ((d, f), s) in generated.ports[before..].iter().zip(new) {
                            if must.contains(s) {
                                auto_on.insert(format!("{d} = gen_constants::{f}"));
                            }
                        }
                    } else {
                        pending_modules += 1;
                        for ((d, f), s) in generated.ports[before..].iter().zip(new) {
                            if must.contains(s) {
                                forced.insert(format!("{d} = gen_constants::{f}"));
                            }
                        }
                    }
                    if report {
                        eprintln!(
                            "computed: {module} must={} generated={} uncovered={} {}",
                            must.len(),
                            must.iter().filter(|s| new.contains(s)).count(),
                            miss.len(),
                            miss.iter()
                                .map(|s| s.as_str())
                                .collect::<Vec<_>>()
                                .join(" ")
                        );
                        // Why the translator left them out (all of this module's pass).
                        if !miss.is_empty() {
                            for (n, why) in &generated.skipped[before_skipped..] {
                                eprintln!("computed-skip: {module}: {n}: {why}");
                            }
                        }
                    }
                }
                // spec 016 FR53: the functions compiled code downstream of Lean calls (Mathlib's
                // and its packages': `porting/downstream-refs.tsv`) that nothing else of the
                // module provides (a port with its boxed and `_redArg` forms, an extern's boxed
                // form, a generated constant) are translated from their IR and ported, always on.
                // ... and the compiler-made functions of the module that slean's Rust (hand-written or
                // generated glue) imports by symbol, which the all-Rust binary has no other provider
                // for.
                let mut syms: Vec<String> =
                    downstream.get(module.as_str()).cloned().unwrap_or_default();
                {
                    use lean_abi_gen::calls::constants::Callees as _;
                    for d in &ir.decls {
                        let s = env.symbol(d.name());
                        if lean_abi_gen::calls::constants::compiler_made(&s)
                            && (rust_refs.contains(&s)
                                || rust_refs.contains(&format!("{s}___boxed")))
                        {
                            syms.push(s);
                        }
                    }
                }
                if !syms.is_empty() {
                    let syms = &syms;
                    let mut provided: BTreeSet<String> = skip.clone();
                    provided.extend(parts.extern_boxed.iter().map(|e| e.0.clone()));
                    // A declaration this crate's ports.txt holds (a commented entry: `# compiled (hot
                    // …)`, `# pending (…)`, `# draft …`) stays off on purpose (e.g. Parser.Basic's
                    // start-up lambdas, whose compiled originals are cheaper than the export wrapper):
                    // it is never translated over the hold, and a translated function imports it.
                    let held: BTreeSet<String> = text
                        .lines()
                        .filter_map(crate::perf_ports::classify)
                        .filter_map(|(_, e)| e.split_once(" = ").map(|(n, _)| n.trim().to_string()))
                        .collect();
                    {
                        use lean_abi_gen::calls::constants::Callees as _;
                        for d in &ir.decls {
                            if held.contains(&d.name().to_string()) {
                                provided.insert(env.symbol(d.name()));
                            }
                        }
                    }
                    provided.extend(generated.port_symbols.iter().cloned());
                    provided.extend(parts.aliases.iter().cloned());
                    provided.extend(parts.globals.iter().cloned());
                    provided.extend(parts.scalars.iter().map(|s| s.0.clone()));
                    let mut fn_targets: Vec<String> = vec![];
                    for s in syms {
                        let base = s.strip_suffix("___boxed").unwrap_or(s);
                        if provided.contains(s) || provided.contains(base) {
                            continue;
                        }
                        // The compiler-made functions (specializations, lambdas, `_redArg` forms);
                        // a declaration of the source is its owner's port.
                        if !lean_abi_gen::calls::constants::compiler_made(base) {
                            continue;
                        }
                        if !fn_targets.iter().any(|t| t == base) {
                            fn_targets.push(base.to_string());
                        }
                    }
                    if !fn_targets.is_empty() {
                        // Every `@[extern]` C symbol reachable from this module's IR that is not
                        // one of lean.h's `static inline` functions is linkable (no `target/slean/obj`
                        // needed).
                        let linkable = if is_default {
                            let mut syms = BTreeSet::new();
                            let mut seen = std::collections::HashSet::new();
                            let mut queue: Vec<slean_ir::name::Name> =
                                ir.decls.iter().map(|d| d.name().clone()).collect();
                            fn collect_callees(
                                b: &slean_ir::types::FnBody,
                                out: &mut Vec<slean_ir::name::Name>,
                            ) {
                                use slean_ir::types::{Alt, Expr, Instr, Terminal};
                                for i in &b.instrs {
                                    match i {
                                        Instr::Vdecl(_, _, Expr::Fap(f, _) | Expr::Pap(f, _)) => {
                                            out.push(f.clone());
                                        }
                                        Instr::Jdecl(_, _, jb) => collect_callees(jb, out),
                                        _ => {}
                                    }
                                }
                                if let Terminal::Case { alts, .. } = &b.term {
                                    for a in alts {
                                        match a {
                                            Alt::Ctor(_, b) | Alt::Default(b) => {
                                                collect_callees(b, out);
                                            }
                                        }
                                    }
                                }
                            }
                            let by_name: std::collections::HashMap<_, _> =
                                ir.decls.iter().map(|d| (d.name(), d)).collect();
                            while let Some(name) = queue.pop() {
                                if !seen.insert(name.clone()) {
                                    continue;
                                }
                                let decl = if let Some(d) = by_name.get(&name) {
                                    Some((*d).clone())
                                } else {
                                    env.decl(&name).and_then(Result::ok)
                                };
                                match decl {
                                    Some(slean_ir::types::Decl::Extern { ext, .. }) => {
                                        if let Some(slean_ir::types::ExternEntry::Standard(_, c)) =
                                            slean_ir::jit::c_extern_entry(&ext)
                                            && !lean_h_inline.contains(c)
                                        {
                                            syms.insert(c.to_string());
                                        }
                                    }
                                    Some(slean_ir::types::Decl::Fdecl { body, .. })
                                        if by_name.contains_key(&name) =>
                                    {
                                        collect_callees(&body, &mut queue);
                                    }
                                    _ => {}
                                }
                            }
                            syms
                        } else {
                            // All-Rust non-default build: every `l_` / `lean_` symbol in IR is
                            // linkable from `Init`/`Std` or Rust ports.
                            BTreeSet::new()
                        };
                        let before = generated.ports.len();
                        let before_skipped = generated.skipped.len();
                        lean_abi_gen::calls::constants::translate_functions(
                            &mut generated,
                            &ir.decls,
                            &env,
                            &fn_targets,
                            &ported,
                            &linkable,
                            &provided,
                        );
                        for (d, f) in &generated.ports[before..] {
                            auto_on.insert(format!("{d} = gen_constants::{f}"));
                        }
                        if report {
                            for (n, why) in &generated.skipped[before_skipped..] {
                                eprintln!("downstream-skip: {module}: {n}: {why}");
                            }
                        }
                    }
                }
                continue;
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
                let _ = writeln!(out, "        {m}: runtime_initialize_{m}, initialize_{m};");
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
            // spec 016 FR52: a declaration recorded unreferenced keeps no forward, unless the link
            // references its symbol (a compiled original of another module still calls it).
            // spec 002 FR28: the default version links no original at all, so a forward of a
            // declaration's `l_` symbol is kept only when Rust names it (link-check's pure-Rust
            // worklist); any other would only shadow the declaration from the interpreter, which
            // runs its IR instead. An `@[export]` name (`lean_string_intercalate`) stays.
            for (s, params, ret, comment) in parts
                .fns
                .iter()
                .filter(|f| !dead_forward(&f.0, &dead))
                .filter(|f| !is_default || !f.0.starts_with("l_") || rust_named.contains(&f.0))
            {
                let _ = writeln!(
                    out,
                    "        {s}({}) -> {ret}; // {comment}",
                    params.join(", ")
                );
            }
            let _ = writeln!(out, "    ];");
            if !parts.extern_boxed.is_empty() {
                // spec 016 FR35: the boxed forms of `@[extern]` declarations, over their C symbols.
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
            // would register) initializes through `init!` steps instead (spec 016 FR22), and so does
            // a module whose every computed constant has Rust behind it (FR37).
            let ported: BTreeSet<&str> = items
                .lines()
                .filter_map(|l| l.trim().strip_prefix("global "))
                .filter_map(|r| r.split(' ').next())
                // A scalar global's port reads `global <sym>: u8 = …`.
                .map(|s| s.trim_end_matches(':'))
                .collect();
            // spec 016 FR36: the scalar constants ported in Rust, with their C types (no longer
            // among the scalar globals copied from the original).
            let ported_scalars: std::collections::BTreeMap<&str, &str> = items
                .lines()
                .filter_map(|l| l.trim().strip_prefix("global "))
                .filter_map(|r| {
                    let (sym, rest) = r.split_once(": ")?;
                    Some((sym, rest.split(' ').next()?))
                })
                .collect();
            {
                use lean_abi_gen::calls::Step;
                use slean_ir::interp::Env as _;
                let schedule = lean_abi_gen::calls::init_schedule(&search, module)?;
                let c = |n: &slean_ir::name::Name| {
                    env.export_name(n).unwrap_or_else(|| env.symbol_stem(n))
                };
                // spec 016 FR22: the steps only when one of the module's own init entries reads a
                // ported computed constant (its function's IR, through the module's functions).
                // Other modules reach the Rust globals through the swapped symbols, so a module
                // whose registrations read none runs its compiled initializer, with the Rust values
                // stored after it and no constant interpreted.
                let ported_consts: std::collections::HashSet<slean_ir::name::Name> = schedule
                    .iter()
                    .filter_map(|s| match s {
                        Step::Constant { name, .. } if ported.contains(c(name).as_str()) => {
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
                        if let Some(slean_ir::types::Decl::Fdecl { body, .. }) = by_name.get(&n) {
                            let mut out = Vec::new();
                            body.callees(&mut out);
                            stack.extend(out);
                        }
                    }
                    false
                };
                let computed = !ported_consts.is_empty()
                    && schedule.iter().any(|s| match s {
                        Step::Init(e) => reads_ported(e.init_fn.as_ref().unwrap_or(&e.decl)),
                        Step::Constant { .. } => false,
                    });
                // spec 016 FR37: init! with no interpreter once every computed constant has Rust
                // behind it (a global port or a boxed literal; no step at all included): the init
                // entries call their functions through their symbols, ported or not.
                let all_rust = schedule.iter().all(|s| match s {
                    Step::Constant { name, .. } => {
                        ported.contains(c(name).as_str())
                            || by_name.get(name).copied().and_then(boxed_literal).is_some()
                    }
                    Step::Init(_) => true,
                });
                if init_gaps && !(computed || all_rust) {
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
                    eprintln!("init-gaps: {module}: {} ({})", gaps.len(), gaps.join(", "));
                }
                if computed || all_rust {
                    // spec 016 FR17: a closed term the port leaves to the original (only ported
                    // code reads it) gets no step either.
                    let defined = |sym: &str| {
                        ported.contains(sym)
                            || parts.globals.iter().any(|g| g == sym)
                            || parts.aliases.iter().any(|a| a == sym)
                            || parts.scalars.iter().any(|(s, _)| s == sym)
                    };
                    let render = |meta: bool| -> Result<String, String> {
                        let mut steps = Vec::new();
                        for s in schedule
                            .iter()
                            .filter(|s| s.meta() == meta)
                            .filter(|s| match s {
                                Step::Constant { name, .. } => defined(c(name).as_str()),
                                Step::Init(_) => true,
                            })
                        {
                            steps.push(match s {
                                Step::Init(e) => {
                                    // Lean's own modules are compiled as builtin: every entry
                                    // runs (LCNF/EmitC.lean's emitDeclInit).
                                    match &e.init_fn {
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
                                            // On <= v4.35, keep v4.35's compiled `DocString`
                                            // initializers (v4.35 retained trailing whitespace
                                            // inside builtin docstrings; spec 036 FR4).
                                            Some((decl, kind))
                                                if !(kind == "DocString"
                                                    && !is_default
                                                    && minor.minor() <= 35) =>
                                            {
                                                format!("builtin {} \"{decl}\" {kind}", c(&e.decl))
                                            }
                                            _ => format!("init {}", c(&e.decl)),
                                        },
                                    }
                                }
                                Step::Constant { name, .. } => {
                                    let sym = c(name);
                                    let decl = ir.decls.iter().find(|d| d.name() == name);
                                    let scalar =
                                        decl.is_some_and(|d| d.result_type().is_scalar());
                                    if let Some((t, n)) = decl.and_then(boxed_literal) {
                                        format!("constant {sym} \"{name}\" box {t} {n}")
                                    } else if scalar {
                                        let Some(t) = parts
                                            .scalars
                                            .iter()
                                            .find(|(g, _)| *g == sym)
                                            .map(|(_, t)| t.to_string())
                                            .or_else(|| {
                                                ported_scalars
                                                    .get(sym.as_str())
                                                    .map(|t| t.to_string())
                                            })
                                        else {
                                            return Err(format!(
                                                "{module}: init!: the scalar constant {name} is not among the scalar globals"
                                            ));
                                        };
                                        format!("constant {sym} \"{name}\" {t}")
                                    } else {
                                        format!("constant {sym} \"{name}\"")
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
            out.push_str(&match &source {
                Some(src) => crate::lean_export::check_items(&items, src, &mut check),
                None => items.clone(),
            });
            let _ = writeln!(out, "}}\n");
            entries += symbols.len();
            mods.push(name);
        }
        if constants {
            if covered_modules + pending_modules > 0 {
                eprintln!(
                    "abi-gen --constants: {}: initializer-computed constants of {covered_modules} module(s) wholly covered, {pending_modules} pending ({} entries)",
                    dir.display(),
                    forced.len()
                );
            }
            let krate = dir
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_default();
            // The registrations are the init steps of the crate's glue (from the IR's init entries,
            // the same before and after this run regenerates it).
            let glue = std::fs::read_to_string(dir.join("src").join("gen").join("exports.rs"))
                .unwrap_or_default();
            let attrs = crate::builtin_attrs::fr19_constant_attributes(
                &search,
                &glue,
                &krate,
                &generated.ports,
            );
            // The section rewrite works on the port list as written (its `derived` lines unexpanded).
            let raw = crate::lean_export::ports_text_raw(&dir).map_err(|e| e.to_string())?;
            write_constants(
                &dir,
                &raw,
                &generated,
                constants_on,
                &forced,
                &auto_on,
                &attrs,
                minor,
            )?;
            stamp(&dir.display().to_string(), tc);
            continue;
        }
        // spec 016 FR27: each module's pending ports, their glue type-checked only.
        let mut pending = 0;
        if is_default {
            for (module, ports) in &pending_by_module {
                let ir = lean_abi_gen::calls::module_ir(&search, module)?;
                let pi = lean_abi_gen::calls::exports::port_items(
                    &tdb, &env, &mut st, module, &ir.decls, ports,
                )?;
                if pi.code.is_empty() {
                    continue;
                }
                pending += pi.symbols.len();
                // spec 016 FR67: a pending #[lean_export] type-checks its own glue.
                if let Some(src) = &source {
                    crate::lean_export::check_items(&pi.code, src, &mut check);
                    continue;
                }
                let name = format!("{}_pending", module.replace('.', "_").to_lowercase());
                let _ = writeln!(
                    out,
                    "lean_obj::export! {{\n    pending {name};\n{}}}\n",
                    pi.code
                );
            }
        }
        if let Some(src) = &source {
            // spec 016 FR70: a generated function's attribute follows its IR; a hand-written one
            // that does not is an error.
            if !check.errors.is_empty() {
                return Err(format!(
                    "abi-gen: {}: {} #[lean_export] attribute(s) do not match the IR (spec 016 FR70):\n  {}",
                    dir.display(),
                    check.errors.len(),
                    check.errors.join("\n  ")
                ));
            }
            if verify {
                eprintln!(
                    "abi-verify: {}: {} #[lean_export] attributes match the IR",
                    dir.display(),
                    src.exports().count()
                );
                if !check.fixes.is_empty() {
                    return Err(format!(
                        "abi-verify: {}: {} generated attribute(s) differ from the IR's (regenerate: cargo xtask abi-gen --exports --crate {krate}): {}",
                        dir.display(),
                        check.fixes.len(),
                        check
                            .fixes
                            .iter()
                            .map(|(f, _)| f.args().lean.clone())
                            .collect::<Vec<_>>()
                            .join(", ")
                    ));
                }
                continue;
            }
            crate::lean_export::set_attributes(&check.fixes)?;
        } else if verify {
            continue;
        }
        let _ = writeln!(
            out,
            "lean_obj::export! {{\n    entry_points [{}];\n}}",
            mods.join(", ")
        );
        let path = if is_default {
            dir.join("src").join("gen").join("exports.rs")
        } else {
            abi_out_dir(minor).join(format!("exports/{krate}.rs"))
        };
        std::fs::create_dir_all(path.parent().unwrap()).map_err(|e| e.to_string())?;
        let final_out = if is_default {
            out
        } else {
            strip_inner_doc_comments(&out)
        };
        std::fs::write(&path, final_out).map_err(|e| e.to_string())?;
        if is_default {
            eprintln!(
                "abi-gen: {}: {} modules, {entries} port entries, {pending} pending{}",
                path.display(),
                mods.len(),
                if pruned_internal > 0 {
                    format!(" ({pruned_internal} unreferenced internal C-ABI exports pruned)")
                } else {
                    String::new()
                }
            );
        } else {
            eprintln!(
                "abi-gen ({}): {}: {} modules, {entries} port entries ({skipped_missing} absent/unmatched skipped)",
                minor.minor_str(),
                path.display(),
                mods.len()
            );
        }
        stamp(&dir.display().to_string(), tc);
    }
    if is_default {
        init_chains.write_noop_initializers(std::path::Path::new(NOOP_INITIALIZERS))?;
    }
    if !is_default {
        write_abi_stamp(minor, sysroot)?;
    }
    stamp("total", t0);
    Ok(())
}

/// spec 002 FR29: the initializers the export glue calls that pure Rust needs none of (an Init or
/// Std module no crate swaps whose initializer only computes constants nothing native reads,
/// `pure_rust_needs_init`), one C symbol a line: a pure-Rust (`xtask slean --no-stock`) link
/// PROVIDEs each as `slean_noop_module_initializer`.
pub(crate) const NOOP_INITIALIZERS: &str = "crates/slean-init/gen/noop-initializers.txt";

/// spec 036 FR2: generate checked-in deduplicated `crates/lean-calls/compat/{v4_33,v4_34,v4_35,v4_37}.rs`
/// overlays from each non-default minor's generated `lean-calls` tree so building `lean-calls` on
/// any of the 5 supported Lean versions requires zero `target/lean-abi/<V>/lean-calls` generation.
fn write_calls_compat_overlays(args: &[String]) -> Result<(), String> {
    use std::collections::{BTreeMap, BTreeSet, HashMap};
    use std::fmt::Write as _;

    let minors = [
        slean_version::LeanMinor::V4_35,
        slean_version::LeanMinor::V4_34,
        slean_version::LeanMinor::V4_33,
        slean_version::LeanMinor::V4_37,
    ];
    if !args.iter().any(|a| a == "--from-existing") {
        for minor in minors {
            let sysroot = resolve_abi_sysroot(minor, true)?;
            write_calls(&sysroot, &[], minor)?;
        }
    }

    let compat_root = PathBuf::from("crates/lean-calls/compat");
    let files_root = compat_root.join("files");
    if compat_root.exists() {
        std::fs::remove_dir_all(&compat_root)
            .map_err(|e| format!("{}: {e}", compat_root.display()))?;
    }
    std::fs::create_dir_all(&files_root).map_err(|e| format!("{}: {e}", files_root.display()))?;

    let base_src = PathBuf::from("crates/lean-calls/src");
    let mut dedup: HashMap<String, String> = HashMap::new();
    let mut total_reused = 0usize;
    let mut total_overlays = 0usize;

    fn strip_child_mods(text: &str) -> String {
        let mut out = String::with_capacity(text.len());
        for line in text.lines() {
            let t = line.trim();
            if t.starts_with("pub mod ") && t.ends_with(';') {
                continue;
            }
            out.push_str(line);
            out.push('\n');
        }
        out
    }

    fn emit_tree(
        node: &[String],
        children: &BTreeMap<Vec<String>, BTreeSet<String>>,
        leaves: &BTreeMap<Vec<String>, String>,
        indent: usize,
        out: &mut String,
    ) {
        let pad = " ".repeat(indent);
        if let Some(kids) = children.get(&node.to_vec()) {
            for k in kids {
                let mut child = node.to_vec();
                child.push(k.clone());
                let has_kids = children.contains_key(&child);
                let has_leaf = leaves.get(&child);
                if has_kids {
                    let _ = writeln!(out, "{pad}#[path = \".\"]");
                    let _ = writeln!(out, "{pad}pub mod {k} {{");
                    if let Some(inc) = has_leaf {
                        let _ = writeln!(out, "{pad}    include!(\"{inc}\");");
                    }
                    emit_tree(&child, children, leaves, indent + 4, out);
                    let _ = writeln!(out, "{pad}}}");
                } else if let Some(path) = has_leaf {
                    let _ = writeln!(out, "{pad}#[path = \"{path}\"]");
                    let _ = writeln!(out, "{pad}pub mod {k};");
                }
            }
        }
    }

    for minor in minors {
        let tag = format!("v{}", minor.minor_str().replace('.', "_"));
        let src_dir = abi_out_dir(minor).join("lean-calls/src");
        let mut all_files = Vec::new();
        crate::util::walk(&src_dir, &mut all_files);
        all_files.sort();

        let mut children: BTreeMap<Vec<String>, BTreeSet<String>> = BTreeMap::new();
        let mut raw_bodies: BTreeMap<Vec<String>, (PathBuf, String)> = BTreeMap::new();
        for f in all_files {
            if f.extension().and_then(|e| e.to_str()) != Some("rs") {
                continue;
            }
            let rel = f
                .strip_prefix(&src_dir)
                .map_err(|e| e.to_string())?
                .to_path_buf();
            if rel == PathBuf::from("mod.rs") {
                continue;
            }
            let segs: Vec<String> = rel
                .with_extension("")
                .components()
                .map(|c| {
                    let s = c.as_os_str().to_string_lossy().into_owned();
                    if matches!(
                        s.as_str(),
                        "do" | "type"
                            | "match"
                            | "loop"
                            | "in"
                            | "ref"
                            | "mod"
                            | "fn"
                            | "use"
                            | "where"
                            | "impl"
                            | "async"
                            | "await"
                            | "try"
                            | "abstract"
                            | "final"
                            | "override"
                            | "macro"
                            | "let"
                            | "if"
                            | "else"
                            | "for"
                            | "while"
                            | "const"
                            | "struct"
                            | "enum"
                            | "trait"
                            | "as"
                            | "break"
                            | "continue"
                            | "extern"
                            | "false"
                            | "move"
                            | "mut"
                            | "pub"
                            | "return"
                            | "static"
                            | "true"
                            | "unsafe"
                            | "box"
                            | "dyn"
                            | "gen"
                            | "yield"
                    ) {
                        format!("r#{s}")
                    } else {
                        s
                    }
                })
                .collect();
            for depth in 0..segs.len() {
                children
                    .entry(segs[..depth].to_vec())
                    .or_default()
                    .insert(segs[depth].clone());
            }
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            raw_bodies.insert(segs, (rel, text));
        }

        let mut leaves: BTreeMap<Vec<String>, String> = BTreeMap::new();
        let mut reused = 0usize;
        let mut unique_for_ver = 0usize;
        for (segs, (rel, text)) in raw_bodies {
            let has_kids = children.contains_key(&segs);
            let stripped = strip_child_mods(&text);
            let has_items = stripped.lines().any(|l| {
                let t = l.trim();
                !t.is_empty() && !t.starts_with("//")
            });
            if !has_items {
                continue;
            }
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            if !has_kids {
                let base_file = base_src.join(&rel);
                if let Ok(base_text) = std::fs::read_to_string(&base_file)
                    && base_text == text
                {
                    leaves.insert(segs, format!("../src/{rel_str}"));
                    reused += 1;
                    continue;
                }
            }
            let body = if has_kids { stripped } else { text };
            let target_rel = if let Some(existing) = dedup.get(&body) {
                existing.clone()
            } else {
                let out_rel = if has_kids {
                    format!(
                        "files/{tag}/{}_items.rs",
                        rel.with_extension("").to_string_lossy().replace('\\', "/")
                    )
                } else {
                    format!("files/{tag}/{rel_str}")
                };
                let dst = compat_root.join(&out_rel);
                std::fs::create_dir_all(dst.parent().unwrap()).map_err(|e| e.to_string())?;
                std::fs::write(&dst, &body).map_err(|e| format!("{}: {e}", dst.display()))?;
                dedup.insert(body, out_rel.clone());
                unique_for_ver += 1;
                out_rel
            };
            leaves.insert(segs, target_rel);
        }

        let mut idx = format!(
            "// Generated by `cargo xtask abi-gen --calls --write-compat-overlays` for Lean {}; do not edit (spec 036 FR2).\n",
            minor.minor_str()
        );
        emit_tree(&[], &children, &leaves, 0, &mut idx);
        let idx_path = compat_root.join(format!("{tag}.rs"));
        std::fs::write(&idx_path, idx).map_err(|e| format!("{}: {e}", idx_path.display()))?;
        total_reused += reused;
        total_overlays += unique_for_ver;
        eprintln!(
            "abi-gen --calls overlay ({}): {reused} identical modules reused via #[path], {unique_for_ver} new overlay files",
            minor.minor_str()
        );
    }
    eprintln!(
        "abi-gen --calls --write-compat-overlays: {total_reused} reused references, {total_overlays} deduplicated overlay files under {}",
        compat_root.display()
    );
    Ok(())
}

/// spec 036 FR2: generate checked-in deduplicated `crates/slean-version/compat/v4_3X/lean_globals/<krate>.rs`
/// overlays from each non-default minor's generated `lean_globals` files so building all 24 ported
/// crates on any of the 5 supported Lean versions requires zero `target/lean-abi/<V>/lean_globals`.
fn write_globals_compat_overlays(args: &[String]) -> Result<(), String> {
    use std::collections::HashMap;

    let minors = [
        slean_version::LeanMinor::V4_35,
        slean_version::LeanMinor::V4_34,
        slean_version::LeanMinor::V4_33,
        slean_version::LeanMinor::V4_37,
    ];
    if !args.iter().any(|a| a == "--from-existing") {
        for minor in minors {
            let sysroot = resolve_abi_sysroot(minor, true)?;
            write_calls(&sysroot, &[], minor)?;
        }
    }

    let compat_root = PathBuf::from("crates/slean-version/compat");
    let files_root = compat_root.join("files/lean_globals");
    if compat_root.exists() {
        std::fs::remove_dir_all(&compat_root)
            .map_err(|e| format!("{}: {e}", compat_root.display()))?;
    }
    std::fs::create_dir_all(&files_root).map_err(|e| format!("{}: {e}", files_root.display()))?;

    let mut dedup: HashMap<String, String> = HashMap::new();
    let mut unique_files = 0usize;
    let mut stubs = 0usize;
    for minor in minors {
        let tag = format!("v{}", minor.minor_str().replace('.', "_"));
        let src_dir = abi_out_dir(minor).join("lean_globals");
        let dst_dir = compat_root.join(&tag).join("lean_globals");
        std::fs::create_dir_all(&dst_dir).map_err(|e| format!("{}: {e}", dst_dir.display()))?;
        let mut entries: Vec<PathBuf> = std::fs::read_dir(&src_dir)
            .map_err(|e| format!("{}: {e}", src_dir.display()))?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|e| e == "rs"))
            .collect();
        entries.sort();
        for f in entries {
            let fname = f.file_name().unwrap().to_string_lossy().into_owned();
            let body = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            let rel_in_files = if let Some(existing) = dedup.get(&body) {
                stubs += 1;
                existing.clone()
            } else {
                let rel = format!("{tag}/{fname}");
                let dst = files_root.join(&rel);
                std::fs::create_dir_all(dst.parent().unwrap()).map_err(|e| e.to_string())?;
                std::fs::write(&dst, &body).map_err(|e| format!("{}: {e}", dst.display()))?;
                dedup.insert(body, rel.clone());
                unique_files += 1;
                rel
            };
            let stub = format!(
                "// Generated by `cargo xtask abi-gen --calls --write-globals-compat`; do not edit (spec 036 FR2).\ninclude!(\"../../files/lean_globals/{rel_in_files}\");\n"
            );
            std::fs::write(dst_dir.join(&fname), stub).map_err(|e| e.to_string())?;
        }
    }
    eprintln!(
        "abi-gen --calls --write-globals-compat: {unique_files} unique files, {stubs} deduplicated stubs under {}",
        compat_root.display()
    );
    Ok(())
}

/// `--calls`: the lean-calls crate (SAFETY.md tier 2): for each module of
/// `crates/lean-abi-gen/calls.txt`, `src/<module path>.rs` with its compiled declarations as one
/// `lean_obj::import!` (`calls::skeleton::module_imports`), at the module paths of lean-types;
/// parent modules' files hold `pub mod` lines only.
fn write_calls(
    sysroot: &std::path::Path,
    args: &[String],
    minor: slean_version::LeanMinor,
) -> Result<(), String> {
    use std::collections::{BTreeMap, BTreeSet};
    let is_default = minor.is_default();
    let list =
        std::fs::read_to_string("crates/lean-abi-gen/calls.txt").map_err(|e| e.to_string())?;
    let modules: Vec<&str> = list
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect();
    // spec 016 FR47: only the items the workspace reaches, as crates/lean-abi-gen/calls-used.txt
    // lists them; `--prune` rewrites the list from the workspace's Rust first, `--all` generates
    // every item (as does a checkout without the list).
    let used_file = std::path::Path::new("crates/lean-abi-gen/calls-used.txt");
    let all = args.iter().any(|a| a == "--all");
    let prune = is_default && !all && args.iter().any(|a| a == "--prune");
    let usage = prune.then(|| crate::calls_usage::workspace(std::path::Path::new(".")));
    let listed: Option<BTreeSet<String>> = if all || prune {
        None
    } else {
        std::fs::read_to_string(used_file).ok().map(|t| {
            t.lines()
                .map(str::trim)
                .filter(|l| !l.is_empty() && !l.starts_with('#'))
                .map(String::from)
                .collect()
        })
    };
    let pruned = usage.is_some() || listed.is_some();
    // The declarations crates' generated code calls directly (their direct-calls.txt records).
    let recorded: BTreeSet<String> = crate::direct_calls::recorded_decls(std::path::Path::new("."));
    // spec 016 FR59: the globals each crate's glue defines storage for, and the readers the
    // workspace reaches through the crates' own `lean_globals` modules (`--prune` rescans them).
    let abi_dir = (!is_default).then(|| abi_out_dir(minor));
    let storage =
        crate::globals_gen::version_storage(std::path::Path::new("."), abi_dir.as_deref());
    let globals_used_file = std::path::Path::new("crates/lean-abi-gen/globals-used.txt");
    let globals_used: BTreeSet<String> = if prune {
        crate::calls_usage::globals_workspace(std::path::Path::new("."))
    } else {
        std::fs::read_to_string(globals_used_file)
            .map(|t| {
                t.lines()
                    .map(str::trim)
                    .filter(|l| !l.is_empty() && !l.starts_with('#'))
                    .map(String::from)
                    .collect()
            })
            .unwrap_or_default()
    };
    // Each crate's readers: module path → rendered `own_global!` items.
    let mut owned: BTreeMap<String, BTreeMap<Vec<String>, Vec<String>>> = BTreeMap::new();
    let kept: std::cell::RefCell<BTreeSet<String>> = Default::default();
    // Every listed item a module offered (to report the listed ones none did).
    let offered: std::cell::RefCell<BTreeSet<String>> = Default::default();
    let search = vec![sysroot.join("lib").join("lean")];
    let mut tdb = TypeDb::load(&search[0])?;
    let _ = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
    let env_roots: Vec<slean_ir::name::Name> = ["Init", "Std", "Lean", "Lake", "LeanExport"]
        .into_iter()
        .filter(|r| lib_has_root(&search[0], r))
        .map(slean_ir::name::Name::from_dotted)
        .collect();
    let env = slean_ir::fileenv::FileEnv::open_modules(&env_roots, &search)?;
    let mut st = slean_term::Local::new(tdb.db.terms());
    let root = if is_default {
        PathBuf::from("crates/lean-calls/src")
    } else {
        abi_out_dir(minor).join("lean-calls/src")
    };
    // Each module's items, and the children of every module path (all generated before the old
    // files are removed, so a failure leaves them in place).
    let mut items: BTreeMap<Vec<String>, String> = BTreeMap::new();
    let mut children: BTreeMap<Vec<String>, BTreeSet<String>> = BTreeMap::new();
    let (mut functions, mut skipped, mut missing_modules) = (0, 0, 0);
    // lean.h's `static inline` functions have no symbol: externs implemented by one are skipped.
    let lean_h = resolve_lean_h(sysroot);
    let inline = lean_abi_gen::calls::skeleton::lean_h_inline_functions(
        &std::fs::read_to_string(&lean_h).map_err(|e| format!("{}: {e}", lean_h.display()))?,
    );
    for m in &modules {
        let ir = match lean_abi_gen::calls::module_ir(&search, m) {
            Ok(ir) => ir,
            Err(_) if !is_default => {
                missing_modules += 1;
                continue;
            }
            Err(e) => return Err(e),
        };
        // spec 016 FR26: the imports of the modules being ported (not `Init`'s or `Std`'s) get slots.
        lean_abi_gen::calls::skeleton::set_slot_module(
            !(m.starts_with("Init.") || m.starts_with("Std.")),
        );
        let mpath = lean_abi_gen::types::module_path(m);
        let path: Vec<String> = mpath.split("::").map(String::from).collect();
        // spec 036 FR2: another Lean version keeps the default version's item names (the
        // checked-in crates/lean-calls), new declarations taking the names left.
        lean_abi_gen::calls::skeleton::set_preferred_names(if is_default {
            Default::default()
        } else {
            let file = format!("crates/lean-calls/src/{}.rs", mpath.replace("::", "/"));
            std::fs::read_to_string(file)
                .map(|t| lean_abi_gen::calls::skeleton::names_of_generated(&t))
                .unwrap_or_default()
        });
        // spec 036 FR4: in <= v4.34 `InfoTree.deepestNodes`, `foldInfo` and the other
        // `Lean.Elab.InfoTree.Util` declarations (v4.35) live in `Lean.Server.InfoUtils`; an item
        // the workspace names at the v4.35 path is generated there and re-exported below.
        let moved_from: Option<&str> =
            (!is_default && minor.minor() <= 34 && mpath == "lean::server::info_utils")
                .then_some("lean::elab::info_tree::util");
        // Whether lean-calls keeps an item: the workspace reaches it through lean-calls.
        let lean_calls_keeps = |name: &str, lean: &str| -> bool {
            let item = format!("{mpath}::{name}");
            recorded.contains(lean)
                || match (&usage, &listed) {
                    (Some(u), _) => u.reaches(&mpath, name),
                    (None, Some(l)) => {
                        l.contains(&item)
                            || moved_from.is_some_and(|p| l.contains(&format!("{p}::{name}")))
                    }
                    (None, None) => true,
                }
        };
        // A constant's item is its name upper-cased.
        let is_static = |name: &str| {
            name.chars().any(|c| c.is_ascii_uppercase())
                && !name.chars().any(|c| c.is_ascii_lowercase())
        };
        let keep = |name: &str, lean: &str| {
            let item = format!("{mpath}::{name}");
            // spec 016 FR54: a declaration a crate's generated code calls directly (its
            // direct-calls.txt record) keeps its item: its generator reads the callee's signature
            // here (grammar-gen's `lean_calls_paths`), even though no Rust names it any more.
            let k = lean_calls_keeps(name, lean);
            if k && prune {
                kept.borrow_mut().insert(item.clone());
            }
            if k {
                offered.borrow_mut().insert(item.clone());
            }
            // spec 016 FR59: a constant read through its crate's own `globals` is rendered too.
            k || (is_static(name) && globals_used.contains(&item))
        };
        let mut sk = lean_abi_gen::calls::skeleton::module_imports_kept(
            &tdb, &env, &mut st, &ir.decls, &inline, &keep,
        );
        // spec 016 FR59: each constant whose storage a crate's glue defines also gets that
        // crate's own reader, if the workspace reads it through either path; lean-calls keeps the
        // ones it reads through lean-calls.
        if !sk.globals.is_empty() {
            let block = format!("lean_obj::global! {{\n{}}}\n", sk.globals);
            if let Some(code) = sk.code.strip_suffix(block.as_str()) {
                sk.code = code.to_string();
            }
            let mut lean_calls_items = String::new();
            for it in crate::globals_gen::parse_items(&sk.globals) {
                let item = format!("{mpath}::{}", it.name);
                let lean = it.doc.trim_start_matches("/// `").trim_end_matches('`');
                let in_lean_calls = lean_calls_keeps(&it.name, lean);
                if in_lean_calls {
                    lean_calls_items.push_str(&it.lean_calls());
                }
                if let Some((krate, module)) = storage.get(&it.symbol)
                    && (in_lean_calls || globals_used.contains(&item))
                {
                    // calls.txt may list a module twice (`Lean.Meta.Coe`): one reader each.
                    let v = owned
                        .entry(krate.clone())
                        .or_default()
                        .entry(path.clone())
                        .or_default();
                    let own = if is_default {
                        it.own(module)
                    } else {
                        it.lean_calls()
                    };
                    if !v.contains(&own) {
                        v.push(own);
                    }
                }
            }
            if !lean_calls_items.is_empty() {
                sk.code
                    .push_str(&format!("lean_obj::global! {{\n{lean_calls_items}}}\n"));
            }
        }
        functions += sk.functions;
        skipped += sk.skipped.len();
        // A pruned module nothing reaches has no file.
        if pruned && sk.code.is_empty() {
            continue;
        }
        for k in 1..path.len() {
            children
                .entry(path[..k].to_vec())
                .or_default()
                .insert(path[k].clone());
        }
        children
            .entry(Vec::new())
            .or_default()
            .insert(path[0].clone());
        let mut text = format!("// `{m}`: {} imports.\n", sk.functions);
        // The full generation lists what it skipped and why; a pruned one only what it has.
        if !pruned {
            for (d, why) in &sk.skipped {
                text.push_str(&format!("// skipped `{d}`: {why}\n"));
            }
        }
        text.push_str(&sk.code);
        items.insert(path, text);
    }
    let header = "// Generated by `cargo xtask abi-gen --calls` from crates/lean-abi-gen/calls.txt; do not edit.\n";
    // calls-aux.txt: declarations without a Lean type, their signatures checked against the IR
    // (spec 016 FR14), appended to their module's file.
    let aux_file = std::path::Path::new("crates/lean-abi-gen/calls-aux.txt");
    if aux_file.exists() {
        use slean_ir::interp::Env as _;
        let mut text = std::fs::read_to_string(aux_file).map_err(|e| e.to_string())?;
        // spec 016 FR47: `--prune` drops the entries the workspace's Rust no longer reaches (each
        // one's extern is an unresolved symbol of the all-Rust link otherwise).
        if let Some(u) = &usage {
            text = lean_abi_gen::calls::aux::prune_aux(&text, |l| {
                u.reaches(&lean_abi_gen::types::module_path(&l.module), l.item_name())
            })?;
            std::fs::write(aux_file, &text).map_err(|e| e.to_string())?;
        }
        let mut by_module: BTreeMap<String, Vec<lean_abi_gen::calls::aux::AuxLine>> =
            BTreeMap::new();
        for l in lean_abi_gen::calls::aux::read_aux(&text)? {
            by_module.entry(l.module.clone()).or_default().push(l);
        }
        for (m, lines) in by_module {
            let ir = match lean_abi_gen::calls::module_ir(&search, &m) {
                Ok(ir) => ir,
                Err(_) if !is_default => {
                    missing_modules += 1;
                    continue;
                }
                Err(e) => return Err(e),
            };
            let mut block = String::new();
            for l in &lines {
                let Some(d) = ir.decls.iter().find(|d| d.name().to_string() == l.decl) else {
                    if !is_default {
                        skipped += 1;
                        continue;
                    }
                    return Err(format!(
                        "calls-aux.txt: {}: not a compiled declaration of {m}",
                        l.decl
                    ));
                };
                let symbol = env
                    .export_name(d.name())
                    .unwrap_or_else(|| env.symbol_stem(d.name()));
                let params: Vec<(slean_ir::types::IrType, bool)> = d
                    .params()
                    .iter()
                    .map(|p| (p.ty.clone(), p.borrow))
                    .collect();
                match lean_abi_gen::calls::aux::aux_item(l, &symbol, &params, d.result_type()) {
                    Ok(item) => {
                        block.push_str(&item);
                        functions += 1;
                    }
                    Err(_) if !is_default => {
                        skipped += 1;
                    }
                    Err(e) => return Err(e),
                }
            }
            if block.is_empty() {
                continue;
            }
            let path: Vec<String> = lean_abi_gen::types::module_path(&m)
                .split("::")
                .map(String::from)
                .collect();
            for k in 1..path.len() {
                children
                    .entry(path[..k].to_vec())
                    .or_default()
                    .insert(path[k].clone());
            }
            children
                .entry(Vec::new())
                .or_default()
                .insert(path[0].clone());
            let t = items
                .entry(path)
                .or_insert_with(|| format!("// `{m}`: calls-aux.txt imports only.\n"));
            t.push_str(&format!(
                "// From calls-aux.txt, checked against the IR:\nlean_obj::import! {{\n{block}}}\n"
            ));
        }
    }
    // spec 036 FR4: in <= v4.34, `Lean.Elab.InfoTree.Util` lived in `Lean.Server.InfoUtils`;
    // re-export `lean::server::info_utils::*` at `lean::elab::info_tree::util` when absent.
    if !is_default && minor.minor() <= 34 {
        let util_path: Vec<String> = ["lean", "elab", "info_tree", "util"]
            .into_iter()
            .map(String::from)
            .collect();
        if !items.contains_key(&util_path)
            && items.contains_key(
                &["lean", "server", "info_utils"]
                    .into_iter()
                    .map(String::from)
                    .collect::<Vec<_>>(),
            )
        {
            for k in 1..util_path.len() {
                children
                    .entry(util_path[..k].to_vec())
                    .or_default()
                    .insert(util_path[k].clone());
            }
            children
                .entry(Vec::new())
                .or_default()
                .insert(util_path[0].clone());
            items.insert(
                util_path,
                "pub use crate::lean::server::info_utils::*;\n".to_string(),
            );
        }
    }
    let mut paths: BTreeSet<Vec<String>> = items.keys().cloned().collect();
    let _ = std::fs::remove_dir_all(&root);
    paths.extend(children.keys().filter(|k| !k.is_empty()).cloned());
    // spec 016 FR39: the `pub mod` lines in rustfmt's order.
    for p in &paths {
        let mut text = String::from(header);
        if let Some(kids) = children.get(p) {
            for k in rustfmt_mod_order(kids) {
                text.push_str(&format!("pub mod {k};\n"));
            }
        }
        if let Some(t) = items.get(p) {
            text.push_str(t);
        }
        // `crates/slean-grammar/src/command.rs` is generated for v4.36 by `grammar-gen` and
        // checked verbatim by `gen-check`; `contractDeclVal` (v4.36+) references `ENSURES_CLAUSE`
        // and `THROWS_CLAUSE`, which are absent (and unreachable) on <= v4.35 (spec 036 FR2, FR4).
        if !is_default
            && minor.minor() <= 35
            && p.len() == 3
            && p[0] == "lean"
            && p[1] == "parser"
            && p[2] == "command"
        {
            for sym in [
                "GIVEN_CLAUSE",
                "REQUIRES_CLAUSE",
                "ENSURES_CLAUSE",
                "THROWS_CLAUSE",
                "CONTRACT_DECL_VAL",
                "DEF_TYPE_SPEC",
                "MONOTONICITY_BY",
            ] {
                if !text.contains(sym) {
                    text.push_str(&format!(
                        "pub static {sym}: lean_obj::LeanLazy<lean_types::lean::parser::types::Parser> = lean_obj::LeanLazy::new(|| unreachable!(\"v4.36+ parser global\"));\n"
                    ));
                }
            }
        }
        if !is_default
            && minor.minor() <= 34
            && p.len() == 3
            && p[0] == "lean"
            && p[1] == "parser"
            && p[2] == "r#do"
        {
            for sym in ["DO_LOOP_INVARIANT", "DO_LOOP_DECREASING"] {
                if !text.contains(sym) {
                    text.push_str(&format!(
                        "pub static {sym}: lean_obj::LeanLazy<lean_types::lean::parser::types::Parser> = lean_obj::LeanLazy::new(|| unreachable!(\"v4.35+ do loop parser global\"));\n"
                    ));
                }
            }
        }
        // spec 036 FR4: `ST.Prim.Ref.put` (`lean_st_ref_put`) was added in v4.35; `slean-rt-core`
        // exports `lean_st_ref_set` (exact same C ABI, unlocking a `take`n ref) on every version.
        if !is_default
            && minor.minor() <= 34
            && p.len() == 3
            && p[0] == "init"
            && p[1] == "system"
            && p[2] == "st"
            && !text.contains("pub fn r_ref_put_")
        {
            text.push_str(concat!(
                "\nlean_obj::import! {\n",
                "    /// spec 036 FR4: `ST.Prim.Ref.put` on <= v4.34 (`lean_st_ref_put`, unlocks a `take`n ref).\n",
                "    pub fn r_ref_put_<T0: lean_obj::Value, T1: lean_obj::Value>(r2: &lean_types::init::system::st::Ref<T0, T1>, a3: T1) -> lean_obj::Obj = \"lean_st_ref_put\";\n",
                "}\n",
            ));
        }
        // spec 036 FR4: `term_throw_error` in `calls-aux.txt` binds a `spec_N` symbol whose
        // mangled suffix differs on <= v4.34; provide a version-independent implementation when
        // absent from that version's IR.
        if !is_default
            && minor.minor() <= 34
            && p.len() == 4
            && p[0] == "lean"
            && p[1] == "elab"
            && p[2] == "term"
            && p[3] == "term_elab_m"
            && !text.contains("pub fn term_throw_error(")
        {
            text.push_str(concat!(
                "\n/// spec 036 FR4: version-independent `Lean.throwError` at `TermM` for <= v4.34.\n",
                "pub fn term_throw_error(\n",
                "    m: &mut lean_types::monad::TermM<'_>,\n",
                "    msg: lean_types::lean::message::MessageData,\n",
                ") -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {\n",
                "    use lean_types::lean::core_m::{ContextApi as _, StateApi as _};\n",
                "    use lean_types::lean::exception::{Exception, ExceptionApi as _};\n",
                "    use lean_types::lean::message::{MessageData, MessageDataApi as _, MessageDataContext, MessageDataContextApi as _};\n",
                "    use lean_types::lean::meta::basic::{ContextApi as _, StateApi as _};\n",
                "    let meta = m.inner();\n",
                "    let core = meta.inner();\n",
                "    let r = core.ctx().r#ref().clone();\n",
                "    let opts = core.ctx().options().clone();\n",
                "    let env = core.with_state(|s| s.env().clone());\n",
                "    let mctx = meta.with_state(|s| s.mctx().clone());\n",
                "    let lctx = meta.ctx().lctx().clone();\n",
                "    let msg = MessageData::with_context(MessageDataContext::mk(env, mctx, lctx, opts), msg);\n",
                "    Err(Exception::error(r, msg))\n",
                "}\n",
            ));
        }
        let mut file = root.clone();
        for c in p {
            // a raw identifier (`r#do`) names the file without its `r#`
            file.push(c.trim_start_matches("r#"));
        }
        file.set_extension("rs");
        std::fs::create_dir_all(file.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::write(&file, text).map_err(|e| e.to_string())?;
    }
    if is_default {
        let mut mods = String::from(
            "//! Calls into compiled Lean (SAFETY.md tier 2): for each module of\n//! `crates/lean-abi-gen/calls.txt`, the compiled declarations the workspace reaches\n//! (`crates/lean-abi-gen/calls-used.txt`, spec 016 FR47) as safe functions, at the module\n//! paths of lean-types (`lean_calls::lean::meta::infer_type::infer_type`). Every file is\n//! generated by `cargo xtask abi-gen --calls` and holds `lean_obj::import!` invocations only.\n\n",
        );
        for k in children.get(&Vec::new()).into_iter().flatten() {
            mods.push_str(&format!(
                "#[cfg(not(slean_non_default_abi))]\npub mod {k};\n"
            ));
        }
        mods.push_str("slean_version::lean_calls_non_default_abi_mods!();\n");
        std::fs::write(root.join("lib.rs"), mods).map_err(|e| e.to_string())?;
    } else {
        let mut mods = String::from(header);
        for k in children.get(&Vec::new()).into_iter().flatten() {
            mods.push_str(&format!("pub mod {k};\n"));
        }
        std::fs::write(root.join("mod.rs"), mods).map_err(|e| e.to_string())?;
        write_abi_stamp(minor, sysroot)?;
    }
    // spec 016 FR59: each crate's readers of the globals its glue defines (`lean_globals` module, its
    // lib.rs lines written once); a crate whose module exists keeps a file, empty or not.
    let crates_with_storage: BTreeSet<String> = storage.values().map(|(k, _)| k.clone()).collect();
    let mut readers = 0usize;
    for krate in &crates_with_storage {
        let tree = owned.remove(krate).unwrap_or_default();
        let lib = PathBuf::from("crates").join(krate).join("src/lib.rs");
        let Ok(lib_text) = std::fs::read_to_string(&lib) else {
            continue;
        };
        let mut wired = lib_text.contains("pub mod lean_globals;");
        if tree.is_empty() && !wired {
            continue;
        }
        if is_default
            && !wired
            && let Some(t) = crate::globals_gen::wire_lib(&lib_text, krate)
        {
            std::fs::write(&lib, t).map_err(|e| format!("{}: {e}", lib.display()))?;
            wired = true;
        }
        if !wired {
            continue;
        }
        readers += tree.values().map(Vec::len).sum::<usize>();
        let file = match &abi_dir {
            None => PathBuf::from("crates")
                .join(krate)
                .join("src/gen/lean_globals.rs"),
            Some(d) => d.join("lean_globals").join(format!("{krate}.rs")),
        };
        if let Some(p) = file.parent() {
            std::fs::create_dir_all(p).map_err(|e| e.to_string())?;
        }
        // Another version's file is `include!`d (`abi_non_default_leaf_mod!`): no inner doc comments,
        // and uses `lean_obj::global!` (C symbols) so held/unported globals still resolve to
        // `libLean.a` / `orig/*.o` (spec 036 FR4).
        let rendered = if is_default {
            crate::globals_gen::render_file(&tree)
        } else {
            let mut extra: BTreeMap<Vec<String>, Vec<String>> = BTreeMap::new();
            if krate == "slean-grammar" && minor.minor() <= 35 {
                let cmd_path: Vec<String> = ["lean", "parser", "command"]
                    .into_iter()
                    .map(String::from)
                    .collect();
                let do_path: Vec<String> = ["lean", "parser", "r#do"]
                    .into_iter()
                    .map(String::from)
                    .collect();
                let existing_cmd: String =
                    tree.get(&cmd_path).map(|v| v.concat()).unwrap_or_default();
                let existing_do: String =
                    tree.get(&do_path).map(|v| v.concat()).unwrap_or_default();
                let mk_stub = |name: &str| -> String {
                    format!(
                        "/// Absent in <= v4.35; unreachable stub for generated grammar (spec 036 FR4).\n\
                         pub static {name}: lean_obj::LeanLazy<lean_types::lean::parser::types::Parser> = \
                         lean_obj::LeanLazy::new(|| panic!(\"Parser.{name} is not present in this Lean version\"));\n"
                    )
                };
                for name in [
                    "THROWS_CLAUSE",
                    "GIVEN_CLAUSE",
                    "REQUIRES_CLAUSE",
                    "ENSURES_CLAUSE",
                    "CONTRACT_DECL_VAL",
                    "DEF_TYPE_SPEC",
                    "MONOTONICITY_BY",
                ] {
                    if !existing_cmd.contains(&format!("pub static {name}:")) {
                        extra
                            .entry(cmd_path.clone())
                            .or_default()
                            .push(mk_stub(name));
                    }
                }
                for name in ["DO_LOOP_INVARIANT", "DO_LOOP_DECREASING"] {
                    if !existing_do.contains(&format!("pub static {name}:")) {
                        extra
                            .entry(do_path.clone())
                            .or_default()
                            .push(mk_stub(name));
                    }
                }
            }
            let r = crate::globals_gen::render_file_with(&tree, "lean_obj::global!", &extra);
            strip_inner_doc_comments(&r)
        };
        std::fs::write(&file, rendered).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    eprintln!(
        "abi-gen: globals ({}): {readers} readers in their crates' globals modules",
        minor.minor_str()
    );
    if prune {
        let mut text = String::from(
            "# The globals readers the workspace reaches through the crates' own `lean_globals` modules, one\n# `<module path>::<NAME>` per line (spec 016 FR59): `cargo xtask abi-gen --calls` generates\n# these into the crate whose glue defines each. Rewritten by `cargo xtask abi-gen --calls --prune`.\n",
        );
        for item in &globals_used {
            text.push_str(item);
            text.push('\n');
        }
        std::fs::write(globals_used_file, text)
            .map_err(|e| format!("{}: {e}", globals_used_file.display()))?;
    }
    if prune {
        let mut text = String::from(
            "# The lean-calls items the workspace's Rust reaches, one `<module path>::<item>` per line:\n# `cargo xtask abi-gen --calls` generates only these (spec 016 FR47). Rewritten by\n# `cargo xtask abi-gen --calls --prune`; add a line (or rerun it) for a new call.\n",
        );
        for item in kept.borrow().iter() {
            text.push_str(item);
            text.push('\n');
        }
        std::fs::write(used_file, text).map_err(|e| format!("{}: {e}", used_file.display()))?;
        eprintln!(
            "abi-gen: {}: {} items",
            used_file.display(),
            kept.borrow().len()
        );
    }
    // A listed item no module offered: absent in this Lean version, skipped, or named otherwise
    // (Dec 13: 4.37 named MacroM imports after their wrappers, and calls-used dropped them all).
    if let Some(l) = &listed {
        let offered = offered.borrow();
        let missing: Vec<&String> = l.iter().filter(|i| !offered.contains(*i)).collect();
        if !missing.is_empty() {
            let shown: Vec<&str> = missing.iter().take(12).map(|s| s.as_str()).collect();
            eprintln!(
                "abi-gen: {} of {}'s {} items not generated (absent in this Lean version, skipped or named otherwise): {}{}",
                missing.len(),
                used_file.display(),
                l.len(),
                shown.join(", "),
                if missing.len() > shown.len() {
                    ", ..."
                } else {
                    ""
                }
            );
        }
    }
    eprintln!(
        "abi-gen: lean-calls ({}): {} modules, {functions} imports, {skipped} skipped, {missing_modules} absent in this Lean version -> {}",
        minor.minor_str(),
        modules.len(),
        root.display()
    );
    Ok(())
}

pub(crate) const CONSTANTS_BEGIN: &str = "# ---- generated constants: `cargo xtask abi-gen --constants` (spec 016 FR46); do not edit ----";
pub(crate) const CONSTANTS_END: &str = "# ---- end of generated constants ----";
const CONSTANTS_PENDING: &str = "# pending (generated constants, off until their landing gate): ";
/// The module a crate's generated constants are in, as its `src/lib.rs` declares it.
const CONSTANTS_MOD: &str = "#[path = \"gen/constants.rs\"]\npub mod gen_constants;\n";

/// A generated section of a ports.txt: its header and end lines.
pub(crate) struct Section {
    pub(crate) begin: &'static str,
    pub(crate) end: &'static str,
}

const CONSTANTS: Section = Section {
    begin: CONSTANTS_BEGIN,
    end: CONSTANTS_END,
};

/// spec 016 FR50: slean-lake's generated configuration encoders.
const ENCODERS: Section = Section {
    begin: "# ---- generated encoders: `cargo xtask abi-gen --exports --encoders` (spec 016 FR50); do not edit ----",
    end: "# ---- end of generated encoders ----",
};
const ENCODERS_PENDING: &str = "# pending (generated encoders, off until their landing gate): ";
const ENCODERS_MOD: &str = "#[path = \"gen/encoders.rs\"]\npub mod gen_encoders;\n";

/// spec 016 FR51: slean-lake's generated configuration TOML decoders.
const DECODERS: Section = Section {
    begin: "# ---- generated decoders: `cargo xtask abi-gen --exports --decoders` (spec 016 FR51); do not edit ----",
    end: "# ---- end of generated decoders ----",
};
const DECODERS_PENDING: &str = "# pending (generated decoders, off until their landing gate): ";
const DECODERS_MOD: &str = "#[path = \"gen/decoders.rs\"]\npub mod gen_decoders;\n";

/// Where a generator of slean-lake's writes: its ports.txt section and pending prefix, its
/// module (declared by `src/lib.rs`) and file, and its log line's name.
struct LakeGen {
    section: &'static Section,
    pending: &'static str,
    module_decl: &'static str,
    module: &'static str,
    file: &'static str,
    what: &'static str,
}

const ENCODERS_GEN: LakeGen = LakeGen {
    section: &ENCODERS,
    pending: ENCODERS_PENDING,
    module_decl: ENCODERS_MOD,
    module: "gen_encoders",
    file: "encoders.rs",
    what: "encoders",
};

const DECODERS_GEN: LakeGen = LakeGen {
    section: &DECODERS,
    pending: DECODERS_PENDING,
    module_decl: DECODERS_MOD,
    module: "gen_decoders",
    file: "decoders.rs",
    what: "decoders",
};

/// A ports.txt without a generated section.
fn without_section(text: &str, s: &Section) -> String {
    match text.split_once(s.begin) {
        Some((head, rest)) => match rest.split_once(s.end) {
            Some((_, tail)) => format!("{}{}", head.trim_end(), tail),
            None => head.to_string(),
        },
        None => text.to_string(),
    }
}

/// A ports.txt without its generated-constants section.
fn without_constants_section(text: &str) -> String {
    without_section(text, &CONSTANTS)
}

/// `text` with a generated section rewritten to `entries` (the lines before and after it kept as
/// they are, a missing section appended): an entry the old section had switched on stays on, a
/// new one is `pending` until its landing gate.
/// `forced` entries are written behind `forced_prefix` (pending) whatever their state or `pending`;
/// `auto_on` entries are written active whatever `pending` says.
fn rewrite_section(
    text: &str,
    s: &Section,
    pending: &str,
    entries: &[String],
    forced: &std::collections::BTreeSet<String>,
    forced_prefix: &str,
    auto_on: &std::collections::BTreeSet<String>,
) -> String {
    // An existing section is rewritten in place, the text around it kept byte for byte (a
    // regeneration changes nothing else); a missing one is appended after a blank line.
    let (head, old, tail) = match text.split_once(s.begin) {
        Some((h, rest)) => {
            let (block, tail) = rest.split_once(s.end).map_or((rest, ""), |(b, t)| (b, t));
            (h.to_string(), block, tail)
        }
        None => (format!("{}\n\n", text.trim_end()), "", ""),
    };
    let active: std::collections::HashSet<&str> = old
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .collect();
    let mut section = format!("{head}{}\n", s.begin);
    for e in entries {
        if forced.contains(e.as_str()) {
            section.push_str(&format!("{forced_prefix}{e}\n"));
        } else if active.contains(e.as_str()) || auto_on.contains(e.as_str()) {
            section.push_str(&format!("{e}\n"));
        } else {
            section.push_str(&format!("{pending}{e}\n"));
        }
    }
    section.push_str(s.end);
    if tail.is_empty() {
        section.push('\n');
    } else {
        section.push_str(tail);
    }
    section
}

/// `text` with its generated-constants section rewritten to `entries`.
fn rewrite_constants_section(
    text: &str,
    pending: &str,
    entries: &[String],
    forced: &std::collections::BTreeSet<String>,
    auto_on: &std::collections::BTreeSet<String>,
) -> String {
    rewrite_section(
        text,
        &CONSTANTS,
        pending,
        entries,
        forced,
        CONSTANTS_PENDING,
        auto_on,
    )
}

/// spec 016 FR50: slean-lake's generated encoders written: `src/gen/encoders.rs` (declared by its
/// `src/lib.rs`) and their ports in ports.txt's generated section, new ones pending until their
/// landing gate (`on`: every one switched on).
/// spec 016 FR50/FR51: one of slean-lake's configuration generators' output written: its
/// `src/gen/<file>` (declared by `src/lib.rs`) and its entries in ports.txt's generated section,
/// new ones pending until their landing gate (`on`: every one switched on).
fn write_lake_gen(
    g: &LakeGen,
    enc: &lean_abi_gen::encoders::Encoders,
    on: bool,
    minor: slean_version::LeanMinor,
) -> Result<(), String> {
    let entries: Vec<String> = enc
        .fns
        .iter()
        .map(|(lean, rust, _)| format!("{lean} = {}::{rust}", g.module))
        .collect();
    if !minor.is_default() {
        let out_dir = abi_out_dir(minor).join("lake");
        std::fs::create_dir_all(&out_dir).map_err(|e| e.to_string())?;
        let file = out_dir.join(g.file);
        std::fs::write(&file, strip_inner_doc_comments(&enc.file(g.what)))
            .map_err(|e| format!("{}: {e}", file.display()))?;
        let entries_file = out_dir.join(format!("{}.entries.txt", g.what));
        std::fs::write(&entries_file, entries.join("\n") + "\n")
            .map_err(|e| format!("{}: {e}", entries_file.display()))?;
        eprintln!(
            "abi-gen --{} ({}): {} {} -> {}",
            g.what,
            minor.minor_str(),
            enc.fns.len(),
            g.what,
            file.display()
        );
        return Ok(());
    }
    let dir = std::path::Path::new("crates/slean-lake");
    let path = dir.join("ports.txt");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let pending = if on { "" } else { g.pending };
    let ports = rewrite_section(
        &text,
        g.section,
        pending,
        &entries,
        &Default::default(),
        g.pending,
        &Default::default(),
    );
    if ports != text {
        std::fs::write(&path, &ports).map_err(|e| e.to_string())?;
    }
    let file = dir.join("src").join("gen").join(g.file);
    std::fs::write(&file, enc.file(g.what)).map_err(|e| format!("{}: {e}", file.display()))?;
    let lib = dir.join("src").join("lib.rs");
    let lib_text = std::fs::read_to_string(&lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    if !lib_text.contains(g.module_decl) {
        std::fs::write(
            &lib,
            format!("{}\n\n{}", lib_text.trim_end(), g.module_decl),
        )
        .map_err(|e| e.to_string())?;
    }
    eprintln!(
        "abi-gen --{}: {} {}, {} imports, {} globals",
        g.what,
        enc.fns.len(),
        g.what,
        enc.imports.len(),
        enc.globals.len()
    );
    Ok(())
}

/// spec 016 FR46: a crate's generated constants written: `src/gen/constants.rs` (declared by its
/// `src/lib.rs`) and their entries in ports.txt's generated section, new ones pending until their
/// landing gate (`on`: every one switched on). A crate with none has neither. A constant whose
/// declaration Lean registers (a parser, a doc string: init steps in the crate's glue `exports`)
/// carries the attributes `builtin-attrs --fr19` writes on a port (spec 002 FR19): `attrs`, by its
/// function (`builtin_attrs::fr19_constant_attributes`).
fn write_constants(
    dir: &std::path::Path,
    text: &str,
    g: &lean_abi_gen::calls::constants::Generated,
    on: bool,
    forced: &std::collections::BTreeSet<String>,
    auto_on: &std::collections::BTreeSet<String>,
    attrs: &std::collections::HashMap<String, (String, bool)>,
    minor: slean_version::LeanMinor,
) -> Result<(), String> {
    let entries: Vec<String> = g
        .ports
        .iter()
        .map(|(d, f)| format!("{d} = gen_constants::{f}"))
        .collect();
    if !minor.is_default() {
        let krate = dir
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        let out_dir = abi_out_dir(minor).join("constants");
        std::fs::create_dir_all(&out_dir).map_err(|e| e.to_string())?;
        let file = out_dir.join(format!("{krate}.rs"));
        let content = if entries.is_empty() {
            "// No generated constants for this crate/version.\n".to_string()
        } else {
            strip_inner_doc_comments(&with_fr19_attributes(&g.file(), attrs))
        };
        std::fs::write(&file, content).map_err(|e| format!("{}: {e}", file.display()))?;
        let entries_file = out_dir.join(format!("{krate}.entries.txt"));
        std::fs::write(&entries_file, entries.join("\n") + "\n")
            .map_err(|e| format!("{}: {e}", entries_file.display()))?;
        eprintln!(
            "abi-gen --constants ({}): {krate}: {} constants, {} left out -> {}",
            minor.minor_str(),
            g.ports.len(),
            g.skipped.len(),
            file.display()
        );
        if std::env::var_os("SLEAN_ABI_GEN_CONSTANTS").is_some() {
            for (d, why) in &g.skipped {
                eprintln!("  left out: {d}: {why}");
            }
        }
        return Ok(());
    }
    let pending = if on { "" } else { CONSTANTS_PENDING };
    let ports = if entries.is_empty() {
        let t = without_constants_section(text);
        format!("{}\n", t.trim_end())
    } else {
        rewrite_constants_section(text, pending, &entries, forced, auto_on)
    };
    // spec 016 FR67: an attributed crate's section is its generated functions' attributes.
    let attributed = crate::lean_export::is_attributed(dir);
    let old = if attributed {
        Some(crate::lean_export::scan(dir)?)
    } else {
        None
    };
    if ports != text && !attributed {
        std::fs::write(dir.join("ports.txt"), &ports).map_err(|e| e.to_string())?;
    }
    let file = dir.join("src").join("gen").join("constants.rs");
    let lib = dir.join("src").join("lib.rs");
    let lib_text = std::fs::read_to_string(&lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    if entries.is_empty() {
        if file.exists() {
            std::fs::remove_file(&file).map_err(|e| e.to_string())?;
        }
        if lib_text.contains(CONSTANTS_MOD) {
            std::fs::write(&lib, lib_text.replace(CONSTANTS_MOD, "")).map_err(|e| e.to_string())?;
        }
    } else {
        std::fs::create_dir_all(file.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::write(&file, with_fr19_attributes(&g.file(), attrs)).map_err(|e| e.to_string())?;
        if !lib_text.contains(CONSTANTS_MOD) && !lib_text.contains("pub mod gen_constants;") {
            std::fs::write(&lib, format!("{}\n\n{CONSTANTS_MOD}", lib_text.trim_end()))
                .map_err(|e| e.to_string())?;
        }
        if let Some(old) = &old {
            crate::lean_export::write_section(dir, &ports, CONSTANTS_BEGIN, CONSTANTS_END, old)?;
        }
    }
    eprintln!(
        "abi-gen --constants: {}: {} constants, {} left out",
        dir.display(),
        g.ports.len(),
        g.skipped.len()
    );
    if std::env::var_os("SLEAN_ABI_GEN_CONSTANTS").is_some() {
        for (d, why) in &g.skipped {
            eprintln!("  left out: {d}: {why}");
        }
    }
    Ok(())
}

/// spec 002 FR19 on spec 016 FR46's file: each registered constant's attribute block (by its
/// function's name) above its `pub fn`, in place of its doc comment when the block carries Lean's
/// doc string (as `builtin-attrs --fr19` writes it on a port).
fn with_fr19_attributes(
    text: &str,
    attrs: &std::collections::HashMap<String, (String, bool)>,
) -> String {
    if attrs.is_empty() {
        return text.to_string();
    }
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    let mut i = 0;
    while i < lines.len() {
        let name = lines[i]
            .strip_prefix("pub fn ")
            .and_then(|r| r.split('(').next())
            .map(str::to_string);
        match name.and_then(|n| attrs.get(&n)) {
            Some((block, doc)) => {
                let mut top = i;
                if *doc {
                    while top > 0 && lines[top - 1].starts_with("///") {
                        top -= 1;
                    }
                }
                let new: Vec<String> = block.lines().map(str::to_string).collect();
                let n = new.len();
                lines.splice(top..i, new);
                i = top + n + 1;
            }
            None => i += 1,
        }
    }
    let mut out = lines.join("\n");
    if text.ends_with('\n') {
        out.push('\n');
    }
    out
}

/// `--check-init-order`: [`lean_abi_gen::calls::init_order`] against Lean's generated C.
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
    for m in env.module_infos() {
        let module = m.name.to_string();
        let order = match lean_abi_gen::calls::init_schedule(&search, &module) {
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
        use lean_abi_gen::calls::Step;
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
        // spec 016 FR3: the generated initializers run the imports `ordered_imports` lists, from
        // the header; C's initializers run exactly those, in that order.
        {
            let header = crate::port_sigs::import_order_of(&m);
            let stems: std::collections::BTreeSet<&str> =
                header.iter().map(|(s, _)| s.as_str()).collect();
            let lists = crate::port_sigs::ordered_imports(&module, &header, &stems, &stems)?;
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
    let Some(sig) = lean_abi_gen::calls::sig::signature(tdb, st, ty, decl.params().len()) else {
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

/// `--scan-layouts`: the fixed-layout inventory of [`lean_abi_gen::calls::scan_layouts`].
fn scan_layouts(args: &[String], sysroot: &std::path::Path) -> Result<(), String> {
    let (search, roots, source) = scan_inputs(args, sysroot, "--scan-layouts")?;
    let out = out_dir(args, "porting/layouts");
    let start = std::time::Instant::now();
    let tdb = TypeDb::load(&sysroot.join("lib").join("lean"))?;
    let inv = lean_abi_gen::calls::scan_layouts(&roots, &search, &tdb)?;
    let ctors: usize = inv.types.values().map(|c| c.len()).sum();
    eprintln!(
        "abi-gen: {} modules, {} LCNF declarations, {} types and {} constructors used ({:.1} s)",
        inv.modules,
        inv.decls,
        inv.types.len(),
        ctors,
        start.elapsed().as_secs_f64()
    );
    let written = inv.write(&out, &["Lean", "Lake"], &tdb, source)?;
    eprintln!(
        "abi-gen: wrote {written} module files and summary.json to {}",
        out.display()
    );
    Ok(())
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

/// A Lean module's initialization code ([`lean_abi_gen::builtins::translate`]): its eagerly
/// evaluated constants and built-in registrations.
fn module_init_code(
    env: &slean_ir::fileenv::FileEnv,
    search: &[PathBuf],
    module: &str,
) -> Result<Option<lean_abi_gen::builtins::Registrations>, String> {
    use lean_abi_gen::calls::Step;
    use slean_ir::name::Name;
    // The eagerly evaluated constants and the init entries, in Lean's order.
    let (mut constants, mut regs): (Vec<Name>, Vec<Name>) = (Vec::new(), Vec::new());
    for step in lean_abi_gen::calls::init_schedule(search, module)? {
        match step {
            Step::Constant { name, .. } => constants.push(name),
            Step::Init(e) => regs.push(e.decl),
        }
    }
    let ir = lean_abi_gen::calls::module_ir(search, module)?;
    if constants.is_empty() && !regs.iter().any(lean_abi_gen::builtins::is_registration) {
        return Ok(None);
    }
    Ok(Some(lean_abi_gen::builtins::translate(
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

/// `--safe`: the safe views of every Lean module into crates/lean-types/src/gen (SAFETY.md tier
/// 3), with each module's kind markers in its `kinds` submodule, and the prelude bringing every
/// `<T>Api` trait into scope.
/// The API traits a generated views module declares: `pub trait <T>Api` lines, and the trait a
/// `lean_structure!`/`lean_inductive!` invocation names (spec 016 FR61: its first line after the
/// opening is `"<Lean name>" <T> <T>View <T>Api [..]`).
fn api_traits(text: &str) -> Vec<String> {
    let ident = |s: &str| -> String {
        s.chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_')
            .collect()
    };
    let mut out = vec![];
    let mut after_macro = false;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("pub trait ") {
            out.push(ident(rest));
        } else if after_macro
            && let Some(rest) = line.trim_start().strip_prefix('"')
            && let Some(q) = rest.find('"')
        {
            if let Some(api) = rest[q + 1..].split_whitespace().nth(2) {
                out.push(ident(api));
            }
        }
        after_macro = line == "lean_structure! {" || line == "lean_inductive! {";
    }
    out
}

/// spec 036 FR2: generate checked-in deduplicated `crates/lean-types/compat/{v4_33,v4_34,v4_35,v4_37}.rs`
/// and `prelude_v4_3X.rs` overlays from each non-default minor's pruned `lean-types` tree so
/// building `lean-types` on any of the 5 supported Lean versions requires zero
/// `target/lean-abi/<V>/lean-types` generation.
fn write_types_compat_overlays(args: &[String]) -> Result<(), String> {
    use std::collections::{BTreeMap, BTreeSet, HashMap};
    use std::fmt::Write as _;

    let minors = [
        slean_version::LeanMinor::V4_35,
        slean_version::LeanMinor::V4_34,
        slean_version::LeanMinor::V4_33,
        slean_version::LeanMinor::V4_37,
    ];
    if !args.iter().any(|a| a == "--from-existing") {
        for minor in minors {
            let sysroot = resolve_abi_sysroot(minor, true)?;
            safe_views(&sysroot, minor, false, true)?;
        }
    }

    let compat_root = PathBuf::from("crates/lean-types/compat");
    let files_root = compat_root.join("files");
    if compat_root.exists() {
        std::fs::remove_dir_all(&compat_root)
            .map_err(|e| format!("{}: {e}", compat_root.display()))?;
    }
    std::fs::create_dir_all(&files_root).map_err(|e| format!("{}: {e}", files_root.display()))?;

    let base_src = PathBuf::from("crates/lean-types/src/gen");
    let mut dedup: HashMap<String, String> = HashMap::new();
    let mut total_reused = 0usize;
    let mut total_overlays = 0usize;

    fn norm_ws(s: &str) -> String {
        s.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    fn strip_child_mods_and_inner_docs(text: &str) -> String {
        let mut out = String::with_capacity(text.len());
        let lines: Vec<&str> = text.lines().collect();
        let mut i = 0;
        while i < lines.len() {
            let t = lines[i].trim();
            if t == "#[cfg(feature = \"lake\")]"
                && lines
                    .get(i + 1)
                    .is_some_and(|n| n.trim().starts_with("pub mod ") && n.trim().ends_with(';'))
            {
                i += 2;
                continue;
            }
            if t.starts_with("pub mod ") && t.ends_with(';') {
                i += 1;
                continue;
            }
            if let Some(rest) = lines[i].strip_prefix("//!") {
                out.push_str("//");
                out.push_str(rest);
            } else {
                out.push_str(lines[i]);
            }
            out.push('\n');
            i += 1;
        }
        out
    }

    fn emit_tree(
        node: &[String],
        children: &BTreeMap<Vec<String>, BTreeSet<String>>,
        leaves: &BTreeMap<Vec<String>, String>,
        indent: usize,
        out: &mut String,
    ) {
        let pad = " ".repeat(indent);
        if let Some(kids) = children.get(&node.to_vec()) {
            for k in kids {
                let mut child = node.to_vec();
                child.push(k.clone());
                let has_kids = children.contains_key(&child);
                let has_leaf = leaves.get(&child);
                if node.is_empty() && k == "lake" {
                    let _ = writeln!(out, "{pad}#[cfg(feature = \"lake\")]");
                }
                if has_kids {
                    let _ = writeln!(out, "{pad}#[path = \".\"]");
                    let _ = writeln!(out, "{pad}pub mod {k} {{");
                    if let Some(inc) = has_leaf {
                        let _ = writeln!(out, "{pad}    include!(\"{inc}\");");
                    }
                    emit_tree(&child, children, leaves, indent + 4, out);
                    let _ = writeln!(out, "{pad}}}");
                } else if let Some(path) = has_leaf {
                    let _ = writeln!(out, "{pad}#[path = \"{path}\"]");
                    let _ = writeln!(out, "{pad}pub mod {k};");
                }
            }
        }
    }

    for minor in minors {
        let tag = format!("v{}", minor.minor_str().replace('.', "_"));
        let src_dir = abi_out_dir(minor).join("lean-types/gen");
        let prelude_src = abi_out_dir(minor).join("lean-types/prelude.rs");
        let prelude_text = std::fs::read_to_string(&prelude_src)
            .map_err(|e| format!("{}: {e}", prelude_src.display()))?;
        std::fs::write(compat_root.join(format!("prelude_{tag}.rs")), prelude_text)
            .map_err(|e| e.to_string())?;

        let mut all_files = Vec::new();
        crate::util::walk(&src_dir, &mut all_files);
        all_files.sort();

        let mut children: BTreeMap<Vec<String>, BTreeSet<String>> = BTreeMap::new();
        let mut raw_bodies: BTreeMap<Vec<String>, (PathBuf, String)> = BTreeMap::new();
        for f in all_files {
            if f.extension().and_then(|e| e.to_str()) != Some("rs") {
                continue;
            }
            let rel = f
                .strip_prefix(&src_dir)
                .map_err(|e| e.to_string())?
                .to_path_buf();
            if rel == PathBuf::from("mod.rs") {
                continue;
            }
            let segs: Vec<String> = rel
                .with_extension("")
                .components()
                .map(|c| {
                    let s = c.as_os_str().to_string_lossy().into_owned();
                    if matches!(
                        s.as_str(),
                        "do" | "type"
                            | "match"
                            | "loop"
                            | "in"
                            | "ref"
                            | "mod"
                            | "fn"
                            | "use"
                            | "where"
                            | "impl"
                            | "async"
                            | "await"
                            | "try"
                            | "abstract"
                            | "final"
                            | "override"
                            | "macro"
                            | "let"
                            | "if"
                            | "else"
                            | "for"
                            | "while"
                            | "const"
                            | "struct"
                            | "enum"
                            | "trait"
                            | "as"
                            | "break"
                            | "continue"
                            | "extern"
                            | "false"
                            | "move"
                            | "mut"
                            | "pub"
                            | "return"
                            | "static"
                            | "true"
                            | "unsafe"
                            | "box"
                            | "dyn"
                            | "gen"
                            | "yield"
                    ) {
                        format!("r#{s}")
                    } else {
                        s
                    }
                })
                .collect();
            for depth in 0..segs.len() {
                children
                    .entry(segs[..depth].to_vec())
                    .or_default()
                    .insert(segs[depth].clone());
            }
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            raw_bodies.insert(segs, (rel, text));
        }

        let mut leaves: BTreeMap<Vec<String>, String> = BTreeMap::new();
        let mut reused = 0usize;
        let mut unique_for_ver = 0usize;
        for (segs, (rel, text)) in raw_bodies {
            let has_kids = children.contains_key(&segs);
            let stripped = strip_child_mods_and_inner_docs(&text);
            let has_items = stripped.lines().any(|l| {
                let t = l.trim();
                !t.is_empty() && !t.starts_with("//")
            });
            if !has_items {
                continue;
            }
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            if !has_kids {
                let base_file = base_src.join(&rel);
                if let Ok(base_text) = std::fs::read_to_string(&base_file)
                    && norm_ws(&base_text) == norm_ws(&text)
                {
                    leaves.insert(segs, format!("../src/gen/{rel_str}"));
                    reused += 1;
                    continue;
                }
            }
            let body = if has_kids { stripped } else { text };
            let key = norm_ws(&body);
            let target_rel = if let Some(existing) = dedup.get(&key) {
                existing.clone()
            } else {
                let out_rel = if has_kids {
                    format!(
                        "files/{tag}/{}_items.rs",
                        rel.with_extension("").to_string_lossy().replace('\\', "/")
                    )
                } else {
                    format!("files/{tag}/{rel_str}")
                };
                let dst = compat_root.join(&out_rel);
                std::fs::create_dir_all(dst.parent().unwrap()).map_err(|e| e.to_string())?;
                std::fs::write(&dst, &body).map_err(|e| format!("{}: {e}", dst.display()))?;
                dedup.insert(key, out_rel.clone());
                unique_for_ver += 1;
                out_rel
            };
            leaves.insert(segs, target_rel);
        }

        let mut idx = format!(
            "// Generated by `cargo xtask abi-gen --safe --write-compat-overlays` for Lean {}; do not edit (spec 036 FR2).\n",
            minor.minor_str()
        );
        emit_tree(&[], &children, &leaves, 0, &mut idx);
        let idx_path = compat_root.join(format!("{tag}.rs"));
        std::fs::write(&idx_path, idx).map_err(|e| format!("{}: {e}", idx_path.display()))?;
        total_reused += reused;
        total_overlays += unique_for_ver;
        eprintln!(
            "abi-gen --safe overlay ({}): {reused} identical modules reused via #[path], {unique_for_ver} new overlay files",
            minor.minor_str()
        );
    }
    eprintln!(
        "abi-gen --safe --write-compat-overlays: {total_reused} reused references, {total_overlays} deduplicated overlay files under {}",
        compat_root.display()
    );
    Ok(())
}

fn safe_views(
    sysroot: &std::path::Path,
    minor: slean_version::LeanMinor,
    prune_types: bool,
    prune_compat: bool,
) -> Result<(), String> {
    let t0 = std::time::Instant::now();
    let is_default = minor.is_default();
    let lib = sysroot.join("lib").join("lean");
    let mut tdb = TypeDb::load(&lib)?;
    // The instances Lean's deriving handlers generated, which lean-derive derives (spec 002 FR17).
    tdb.find_derived(&[lib.clone()])?;
    // spec 016 FR49: the in-place field updates asked for, one `<structure>.<field>` a line.
    let updates_file = std::path::Path::new("crates/lean-abi-gen/updates.txt");
    if let Ok(text) = std::fs::read_to_string(updates_file) {
        tdb.updates = text
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(String::from)
            .collect();
    }
    // spec 016 FR60: the checked-in views (the default version's) are only the types the workspace
    // names and the ones they reach; `--safe --write-compat-overlays` (`prune_compat`) prunes
    // non-default versions identically using the union of `types-used.txt` and every type named in
    // the workspace (including `crates/lean-calls/compat/`) for that minor.
    if is_default || prune_compat {
        let used_file = std::path::Path::new(TYPES_USED);
        if is_default && prune_types {
            let names = tdb.safe_view_names();
            let views = crate::types_used::Views::new(&names);
            let named = crate::types_used::named_in_workspace(std::path::Path::new("."), &views)?;
            let withs = crate::types_used::withs_in_workspace(std::path::Path::new("."))?;
            let mut wtext = String::from(
                "# spec 016 FR60: the functional updates (`with_<field>`) the workspace calls (written by\n# `cargo xtask abi-gen --safe --prune-types`): lean-types' safe views get only these.\n",
            );
            for w in &withs {
                wtext.push_str(w);
                wtext.push('\n');
            }
            std::fs::write(WITH_USED, wtext).map_err(|e| format!("{WITH_USED}: {e}"))?;
            let mut used: Vec<&str> = named.iter().map(String::as_str).collect();
            used.sort_unstable();
            used.dedup();
            let mut text = String::from(
                "# spec 016 FR60: the Lean types the workspace names (written by `cargo xtask abi-gen --safe\n# --prune-types`): lean-types gets safe views of these and of the types they reach.\n",
            );
            for u in &used {
                text.push_str(u);
                text.push('\n');
            }
            std::fs::write(used_file, text).map_err(|e| format!("{}: {e}", used_file.display()))?;
            println!(
                "abi-gen --safe --prune-types: {} of {} types named -> {}",
                used.len(),
                names.len(),
                used_file.display()
            );
        }
        let mut with_set: rustc_hash::FxHashSet<String> = Default::default();
        if let Ok(text) = std::fs::read_to_string(WITH_USED) {
            with_set.extend(
                text.lines()
                    .map(str::trim)
                    .filter(|l| !l.is_empty() && !l.starts_with('#'))
                    .map(String::from),
            );
        }
        if prune_compat {
            with_set.extend(crate::types_used::withs_in_workspace(
                std::path::Path::new("."),
            )?);
        }
        if !with_set.is_empty() {
            tdb.keep_withs = Some(with_set);
        }
        let mut type_set: rustc_hash::FxHashSet<String> = Default::default();
        if let Ok(text) = std::fs::read_to_string(used_file) {
            type_set.extend(
                text.lines()
                    .map(str::trim)
                    .filter(|l| !l.is_empty() && !l.starts_with('#'))
                    .map(String::from),
            );
        }
        if prune_compat {
            let names = tdb.safe_view_names();
            let views = crate::types_used::Views::new(&names);
            type_set.extend(crate::types_used::named_in_workspace(
                std::path::Path::new("."),
                &views,
            )?);
        }
        if !type_set.is_empty() {
            tdb.keep_types = Some(type_set);
        }
    }
    // Lake's modules too, behind lean-types' `lake` feature (only slean-lake enables it): the views
    // its derived instances need (spec 002 FR17). The export glue keeps Lake types untyped.
    let (views, markers) = tdb.emit_safe_views(&|_: &str| true);
    let emitted = tdb.updates_emitted.lock().unwrap().clone();
    let mut unknown: Vec<&String> = tdb
        .updates
        .iter()
        .filter(|u| !emitted.contains(*u))
        .collect();
    if !unknown.is_empty() {
        unknown.sort();
        let list = unknown
            .iter()
            .map(|u| u.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        if is_default {
            return Err(format!(
                "abi-gen --safe: {} names no object field of a structure with a safe view: {list}",
                updates_file.display()
            ));
        }
        eprintln!(
            "abi-gen --safe ({}): skipping {} updates.txt entries absent in this Lean version: {list}",
            minor.minor_str(),
            unknown.len()
        );
    }
    let mut code = views.files.clone();
    // spec 036 FR4: in <= v4.34, `Lean.Core.Context` holds its cold fields flat (`Lean.Core.Cold`
    // was split out in v4.35). Expose a zero-cost `Cold = Context` alias, `ColdApi` marker trait,
    // and `to_cold`/`with_to_cold` methods on `ContextApi` so all ~200 `ctx.to_cold().*` call sites
    // compile unchanged with zero overhead.
    if !is_default && minor.minor() <= 34 {
        if let Some(core_m) = code.get_mut("Lean.CoreM")
            && !core_m.contains("pub struct Cold")
        {
            let needle = "pub trait ContextApi: Sized {\n";
            if let Some(pos) = core_m.find(needle) {
                let insert_at = pos + needle.len();
                let methods = concat!(
                    "    /// spec 036 FR4: <= v4.34 zero-cost `to_cold` view (flat `Core.Context`).\n",
                    "    fn to_cold(&self) -> &Self { self }\n",
                    "    /// spec 036 FR4: <= v4.34 `with_to_cold` (preserves `self`'s hot fields).\n",
                    "    fn with_to_cold(self, v: Self) -> Self {\n",
                    "        let d = self.curr_rec_depth().clone();\n",
                    "        let r = self.r#ref().clone();\n",
                    "        let diag = self.diag();\n",
                    "        let sup = self.suppress_elab_errors();\n",
                    "        v.with_curr_rec_depth(d).with_ref(r).with_diag(diag).with_suppress_elab_errors(sup)\n",
                    "    }\n",
                );
                core_m.insert_str(insert_at, methods);
            }
            core_m.push_str(concat!(
                "\n/// spec 036 FR4: <= v4.34 compatibility alias (`Core.Cold` was split out in v4.35).\n",
                "pub type Cold = Context;\n",
                "/// spec 036 FR4: <= v4.34 marker trait re-exporting `ContextApi` as `ColdApi`.\n",
                "pub trait ColdApi: ContextApi {}\n",
                "impl ColdApi for Context {}\n",
            ));
        }
        // spec 036 FR4: in <= v4.34, `InfoWithCtx`/`GoalsAtResult`/`HoverableInfoPrio` lived in
        // `Lean.Server.InfoUtils` (moved to `Lean.Elab.InfoTree.Util` in v4.35), and
        // `SnapshotTree.foldSnaps.Control` lived in `Lean.Server.Requests` (moved to
        // `Lean.Language.Lean.Util` in v4.35). Re-export them at the v4.35+ module paths.
        code.entry("Lean.Elab.InfoTree.Util".to_string())
            .or_insert_with(|| {
                "//! spec 036 FR4: <= v4.34 re-export from `Lean.Server.InfoUtils`.\npub use crate::lean::server::info_utils::*;\n"
                    .to_string()
            });
        code.entry("Lean.Language.Lean.Util".to_string())
            .or_insert_with(|| {
                "//! spec 036 FR4: <= v4.34 re-export from `Lean.Server.Requests`.\npub use crate::lean::server::requests::*;\n"
                    .to_string()
            });
    }
    let derived = derived_hash_eq(&tdb, &lib, &markers, &mut code)?;
    for (m, k) in &markers {
        code.entry(m.clone()).or_default().push_str(&format!(
            "/// The kind markers of this module's types (`lean_obj::Kind`).\npub mod kinds {{\n{k}}}\n"
        ));
    }
    // Every module's code refers to `kinds::T`: modules without markers get none.
    let mut modules: Vec<String> = tdb.modules.iter().cloned().collect();
    if !is_default && minor.minor() <= 34 {
        for m in ["Lean.Elab.InfoTree.Util", "Lean.Language.Lean.Util"] {
            if !modules.iter().any(|x| x == m) {
                modules.push(m.to_string());
            }
        }
    }
    let mut files = lean_abi_gen::views::module_files(&code, &modules);
    // Lake's views compile only with lean-types' `lake` feature.
    if let Some(root) = files.get_mut("mod.rs") {
        *root = root.replace(
            "\npub mod lake;\n",
            "\n#[cfg(feature = \"lake\")]\npub mod lake;\n",
        );
    }
    // spec 016 FR68: a module `cargo xtask migrate-types-to-macro` moved to `#[lean_struct]`/
    // `#[lean_enum]` items is its own file outside `src/gen`: a leaf module's parent names it by
    // `#[path]`; a module with child modules keeps its generated file for them, which mounts the
    // migrated items and re-exports them (`kinds::T` included) at the module's path.
    if is_default {
        for m in &modules {
            let Some(hand) = crate::migrate_types::migrated_file(m) else {
                continue;
            };
            // Nothing regenerates its file: its items are checked against this view instead.
            crate::migrate_types::verify(m, code.get(m).map_or("", String::as_str))?;
            let rel = lean_abi_gen::types::module_path(m);
            let parts: Vec<&str> = rel
                .split("::")
                .map(|p| p.trim_start_matches("r#"))
                .collect();
            let n = parts.len();
            let own = parts.join("/") + ".rs";
            let target = hand
                .strip_prefix("crates/lean-types/src")
                .map_err(|e| e.to_string())?
                .display()
                .to_string();
            let text = files.get(&own).cloned().unwrap_or_default();
            let kids: Vec<&str> = text
                .lines()
                .filter(|l| {
                    l.starts_with("#[path = ") || l.starts_with("pub mod ") && l.ends_with(';')
                })
                .collect();
            if !kids.is_empty() {
                let head: String = text
                    .lines()
                    .take_while(|l| l.starts_with("//"))
                    .map(|l| format!("{l}\n"))
                    .collect();
                let path = format!("{}{target}", "../".repeat(n));
                files.insert(
                    own,
                    format!(
                        "{head}\n#[path = \"{path}\"]\nmod migrated;\npub use migrated::*;\n\n{}\n",
                        kids.join("\n")
                    ),
                );
                continue;
            }
            files.remove(&own);
            let parent_file = if n == 1 {
                "mod.rs".to_string()
            } else {
                parts[..n - 1].join("/") + ".rs"
            };
            let path = format!("{}{target}", "../".repeat((n - 1).max(1)));
            let leaf = rel.rsplit("::").next().unwrap_or_default();
            let decl = format!("pub mod {leaf};\n");
            let parent = files
                .get_mut(&parent_file)
                .ok_or(format!("abi-gen --safe: no parent module file for {m}"))?;
            if !parent.contains(&decl) {
                return Err(format!(
                    "abi-gen --safe: {parent_file} declares no module {leaf}"
                ));
            }
            *parent = parent.replace(&decl, &format!("#[path = \"{path}\"]\n{decl}"));
        }
    }
    let (out, prelude_path, glue_dir) = if is_default {
        (
            PathBuf::from("crates/lean-types/src/gen"),
            PathBuf::from("crates/lean-types/src/prelude.rs"),
            PathBuf::from("crates/lean-glue/src"),
        )
    } else {
        let base = abi_out_dir(minor);
        (
            base.join("lean-types/gen"),
            base.join("lean-types/prelude.rs"),
            base.join("lean-glue"),
        )
    };
    if out.exists() {
        std::fs::remove_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    }
    let mut lines = 0usize;
    for (rel, text) in &files {
        let p = out.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))?;
        lines += text.lines().count();
    }
    // `Lean.DocString.View` is a pure-syntax view layer added in v4.36 that never crosses any
    // <= v4.35 Lean C-ABI boundary; keeping its generated views available lets `slean-parser::view`
    // and `slean-doc` elaborate Verso docstrings identically on <= v4.35 (spec 036 FR2, FR4).
    let mut extra_view_prelude = String::new();
    if !is_default && !out.join("lean/doc_string/view.rs").exists() {
        let src_view = std::path::Path::new("crates/lean-types/src/gen/lean/doc_string/view.rs");
        if let Ok(view_text) = std::fs::read_to_string(src_view) {
            let dst_view = out.join("lean/doc_string/view.rs");
            std::fs::create_dir_all(dst_view.parent().unwrap()).map_err(|e| e.to_string())?;
            std::fs::write(&dst_view, &view_text)
                .map_err(|e| format!("{}: {e}", dst_view.display()))?;
            let ds_mod = out.join("lean/doc_string.rs");
            if let Ok(mut mod_text) = std::fs::read_to_string(&ds_mod) {
                if !mod_text.contains("pub mod view;") {
                    mod_text.push_str("pub mod view;\n");
                    std::fs::write(&ds_mod, mod_text)
                        .map_err(|e| format!("{}: {e}", ds_mod.display()))?;
                }
            }
            for name in api_traits(&view_text) {
                {
                    extra_view_prelude.push_str(&format!(
                        "pub use crate::generated::lean::doc_string::view::{name} as _;\n"
                    ));
                }
            }
        }
    }
    // The prelude: every API trait, imported anonymously (names repeat across modules).
    let mut prelude = String::from(
        "//! Every generated type's API trait (`<T>Api`: constructors, getters, updates) and the\n//! hand-written containers', in scope with `use lean_types::prelude::*`. Generated by\n//! `cargo xtask abi-gen --safe`; do not edit.\n\npub use crate::containers::{BoxedApi as _, ListApi as _, OptionApi as _, ProdApi as _};\npub use crate::expr_data::ExprDataApi as _;\n",
    );
    for (m, text) in &views.files {
        let path = lean_abi_gen::types::module_path(m);
        for name in api_traits(text) {
            {
                if m.starts_with("Lake") {
                    prelude.push_str("#[cfg(feature = \"lake\")]\n");
                }
                prelude.push_str(&format!("pub use crate::generated::{path}::{name} as _;\n"));
            }
        }
    }
    prelude.push_str(&extra_view_prelude);
    std::fs::create_dir_all(prelude_path.parent().unwrap()).map_err(|e| e.to_string())?;
    std::fs::write(&prelude_path, prelude).map_err(|e| e.to_string())?;
    // The glue: computed-field constructors (`_override`) and the globals lean-types reads.
    // Non-default versions share checked-in `crates/lean-glue/src/` + `compat_*.rs` directly
    // (zero `target/lean-abi/<V>/lean-glue`, spec 036 FR2).
    if is_default {
        let header =
            "// Generated by `cargo xtask abi-gen --safe` (crates/lean-abi-gen); do not edit.\n";
        let glue_lines = tdb.override_glue_lines(&|m: &str| !m.starts_with("Lake"));
        let (glue_globals, glue_fns): (Vec<_>, Vec<_>) =
            glue_lines.into_iter().partition(|(g, _)| *g);
        let global_block = if glue_globals.is_empty() {
            "lean_obj::global! {}\n".to_string()
        } else {
            format!(
                "lean_obj::global! {{\n{}}}\n",
                glue_globals.into_iter().map(|(_, l)| l).collect::<String>()
            )
        };
        let overrides = format!(
            "{header}//! Constructors of computed-field types (`<ctor>._override`, which computes the cached data);\n//! a nullary constructor's is a data global of the compiled code.\n\nlean_obj::import! {{\n{}}}\n\n{global_block}",
            glue_fns.into_iter().map(|(_, l)| l).collect::<String>(),
        );
        std::fs::create_dir_all(&glue_dir).map_err(|e| e.to_string())?;
        std::fs::write(glue_dir.join("overrides.rs"), overrides).map_err(|e| e.to_string())?;
        let globals = format!(
            "{header}//! Globals of compiled Lean that lean-types reads.\n\nlean_obj::global! {{\n    /// `Lean.interruptExceptionId` (an `InternalExceptionId`, represented by its index).\n    pub static INTERRUPT_EXCEPTION_ID: lean_obj::Obj = \"l_Lean_interruptExceptionId\";\n    /// `Lean.LocalContext.empty`.\n    pub static LOCAL_CONTEXT_EMPTY: lean_obj::Obj = \"l_Lean_LocalContext_empty\";\n    /// `Lean.eagerReflBoolTrue` (an `Expr`).\n    pub static EAGER_REFL_BOOL_TRUE: lean_obj::Obj = \"l_Lean_eagerReflBoolTrue\";\n}}\n"
        );
        std::fs::write(glue_dir.join("globals.rs"), globals).map_err(|e| e.to_string())?;
        // Lean's Hashable/BEq instances of the key types (spec 026 FR8), for lean-types' HashEq impls.
        let instances = format!(
            "{header}//! Lean's `Hashable` and `BEq` instances that lean-types' `HashEq` impls call (spec 026 FR8).\n\nlean_obj::import! {{\n{}}}\n",
            [
                (
                    "Lean.Level.beq",
                    "lean_level_eq",
                    "a: &lean_obj::Obj, b: &lean_obj::Obj",
                    "bool"
                ),
                (
                    "Lean.Expr.eqv",
                    "lean_expr_eqv",
                    "a: &lean_obj::Obj, b: &lean_obj::Obj",
                    "bool"
                ),
                (
                    "Lean.Expr.equal",
                    "lean_expr_equal",
                    "a: &lean_obj::Obj, b: &lean_obj::Obj",
                    "bool"
                ),
                (
                    "Lean.Name.beq",
                    "lean_name_eq",
                    "a: &lean_obj::Obj, b: &lean_obj::Obj",
                    "bool"
                ),
            ]
            .iter()
            .map(|(d, s, ps, r)| {
                format!("    /// `{d}`\n    pub fn {s}({ps}) -> {r} = \"{s}\";\n")
            })
            .collect::<String>()
                + &derived
        );
        std::fs::write(glue_dir.join("instances.rs"), instances).map_err(|e| e.to_string())?;
    }
    if is_default {
        let status = std::process::Command::new("cargo")
            .args(["fmt", "-p", "lean-types", "-p", "lean-glue"])
            .status()
            .map_err(|e| format!("cargo fmt: {e}"))?;
        if !status.success() {
            return Err("cargo fmt -p lean-types failed".into());
        }
    }
    eprintln!(
        "abi-gen --safe ({}): {} types in {} files ({lines} lines before formatting) under {} in {:.1} s",
        minor.minor_str(),
        views.types,
        files.len(),
        out.display(),
        t0.elapsed().as_secs_f64()
    );
    derived_exports(&tdb, &lib, minor)?;
    if !is_default {
        write_abi_stamp(minor, sysroot)?;
    }
    Ok(())
}

/// `Lean.Lsp.instToJsonLocation.toJson` -> `lean_lsp_inst_to_json_location_to_json`.
fn snake_decl(n: &str) -> String {
    let mut out = String::new();
    for (i, part) in n.split('.').enumerate() {
        if i > 0 {
            out.push('_');
        }
        let mut prev_lower = false;
        for ch in part.chars() {
            if ch.is_ascii_uppercase() {
                if prev_lower {
                    out.push('_');
                }
                out.push(ch.to_ascii_lowercase());
                prev_lower = false;
            } else if ch.is_ascii_alphanumeric() {
                out.push(ch);
                prev_lower = true;
            } else {
                out.push('_');
                prev_lower = false;
            }
        }
    }
    out
}

/// The exported functions of the derived instances (spec 002 FR17), per crate with a `derived`
/// module (`#[path = "gen/derived/mod.rs"]` in its lib.rs): `src/gen/derived/<module>.rs` (each instance function through lean-derive's impl
/// over slean-data's JSON runtime) and their entries, in a generated section of the crate's
/// ports.txt, pending until their landing gate switches them on (an entry switched on stays on).
/// A module's exports all live in one crate, so a derived instance goes to the crate with the
/// module's hand-written ports (slean-data when none has them; for Init and Std, slean-init once a
/// lane ports the module, spec 002 FR29); one whose crate has no `derived` module is listed and
/// left out.
/// spec 002 FR17: the declarations Lean's deriving handlers made, each derived instance function
/// (`<namespace>.inst<Class><Type>.<method>`, an Inhabited default included) and its instance object.
fn fr17_derived_decls<'a>(fns: impl Iterator<Item = &'a str>) -> std::collections::HashSet<String> {
    let mut s = std::collections::HashSet::new();
    for f in fns {
        s.insert(f.to_string());
        if let Some((inst, _)) = f.rsplit_once('.') {
            s.insert(inst.to_string());
        }
    }
    s
}

/// spec 002 FR17: the hand-written entries, as `crate: declaration`, that name a derived declaration.
fn fr17_violations(
    hand: &[(String, String)],
    derived: &std::collections::HashSet<String>,
) -> Vec<String> {
    hand.iter()
        .filter(|(_, d)| derived.contains(d))
        .map(|(c, d)| format!("{c}: {d}"))
        .collect()
}

fn derived_exports(
    tdb: &TypeDb,
    lib: &std::path::Path,
    minor: slean_version::LeanMinor,
) -> Result<(), String> {
    let is_default = minor.is_default();
    {
        let skipped = tdb.inhabited_skipped.lock().expect("inhabited");
        if !skipped.is_empty() {
            eprintln!(
                "abi-gen --safe: {} derived Inhabited defaults left out (their kernel value has no Rust translation yet): {}",
                skipped.len(),
                skipped.join(", ")
            );
        }
        // spec 002 FR17: the instances lean-derive cannot generate yet stay compiled; listed so a
        // port that needs one (a slean-init lane's, spec 002 FR29) knows why it is missing.
        let mut skipped = tdb.derive_skipped.lock().expect("derive_skipped").clone();
        skipped.sort();
        skipped.dedup();
        if !skipped.is_empty() {
            eprintln!(
                "abi-gen --safe: {} derived instances lean-derive cannot generate yet (they stay compiled): {}",
                skipped.len(),
                skipped.join(", ")
            );
        }
    }
    const BEGIN: &str = "# ---- derived instances: generated by `cargo xtask abi-gen --safe` (spec 002 FR17); do not edit ----";
    const END: &str = "# ---- end of derived instances ----";
    const PENDING: &str = "# pending (derived instances, off until their landing gate): ";
    // A `global` port makes init! interpret its module's other computed constants (spec 016
    // FR22; about 0.6 s a module at startup): the instance objects and defaults stay off until
    // that is fixed or their module's computed constants are all Rust.
    const PENDING_GLOBAL: &str = "# pending (init! would interpret): ";
    let mut globals: std::collections::HashSet<String> = Default::default();
    // Module -> the crate with hand-written ports in it.
    let mut owners: std::collections::BTreeMap<String, String> = Default::default();
    let mut ports_text: std::collections::BTreeMap<String, String> = Default::default();
    let mut derived_crates: Vec<String> = Vec::new();
    // Declarations with a hand-written entry (a derived instance ported by hand stays so until its
    // owner drops the entry).
    let mut hand_ported: std::collections::HashSet<String> = Default::default();
    // (crate, declaration) of each hand-written entry, for the FR17 check below.
    let mut hand_entries: Vec<(String, String)> = Vec::new();
    // Declarations another generator's section of a ports.txt names (FR46's `gen_constants`).
    let mut other_gen: std::collections::HashSet<String> = Default::default();
    let mut dirs: Vec<PathBuf> = std::fs::read_dir("crates")
        .map_err(|e| format!("crates: {e}"))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .collect();
    dirs.sort();
    for dir in dirs {
        let crate_name = dir
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default()
            .to_string();
        if std::fs::read_to_string(dir.join("src/lib.rs"))
            .is_ok_and(|t| t.contains("#[path = \"gen/derived/mod.rs\"]"))
        {
            derived_crates.push(crate_name.clone());
        }
        // The section rewrite below keeps `derived ::module` lines as written (spec 016 FR69).
        let Ok(text) = crate::lean_export::ports_text_raw(&dir) else {
            continue;
        };
        let hand = text.split(BEGIN).next().unwrap_or_default();
        // spec 036 FR2: a declaration this version's ports-compat holds (`= pending | hold`) is not
        // ported here, so it claims no module: v4.37 moved `Lean.Name.hasNum` (slean-data's, held
        // there) into Init.Meta.Defs, whose derived instances then went to slean-data, which swapped
        // the module slean-init swaps too (381 duplicate symbols at the link).
        let held: std::collections::BTreeSet<String> = if is_default {
            Default::default()
        } else {
            held_by_compat(&read_ports_compat(&dir, minor)?)
        };
        for line in hand.lines() {
            // `# owns: <module>`: a module with no hand-written entry (only derived instances) is
            // this crate's (spec 002 FR17).
            if let Some(m) = line.strip_prefix("# owns: ") {
                owners
                    .entry(m.trim().to_string())
                    .or_insert_with(|| crate_name.clone());
                continue;
            }
            let line = match line.strip_prefix('#') {
                Some(rest) => match rest.split_once("): ") {
                    Some((head, entry)) if head.trim_start().starts_with("pending") => entry,
                    _ => continue,
                },
                None => line,
            };
            let Some((decl, path)) = line.split_once(" = ") else {
                continue;
            };
            // spec 016 FR46's generated constants (a derived-left-out.txt default among them)
            // are generated, not hand-written.
            if path.trim_start().starts_with("gen_constants::") {
                other_gen.insert(decl.trim().to_string());
                if let Some(m) = module_of_entry(decl.trim(), |d| tdb.module_of(d)) {
                    owners.entry(m).or_insert_with(|| crate_name.clone());
                }
                continue;
            }
            if !claims_module(decl.trim(), &held) {
                continue;
            }
            hand_ported.insert(decl.trim().to_string());
            hand_entries.push((crate_name.clone(), decl.trim().to_string()));
            if let Some(m) = module_of_entry(decl.trim(), |d| tdb.module_of(d)) {
                owners.entry(m).or_insert_with(|| crate_name.clone());
            }
        }
        if let Some((_, rest)) = text.split_once(END) {
            for line in rest.lines() {
                let line = line
                    .strip_prefix("# pending (")
                    .and_then(|r| r.split_once("): "))
                    .map_or(line, |(_, e)| e);
                if let Some((decl, _)) = line.split_once(" = ") {
                    other_gen.insert(decl.trim().to_string());
                }
            }
        }
        ports_text.insert(crate_name, text);
    }
    // spec 002 FR17: a derived instance is never hand-ported. Its function, its instance object and
    // its `deriving Inhabited` default come from lean-derive, or stay compiled until lean-derive
    // covers the type.
    let derived_decls = fr17_derived_decls(tdb.derived_fns.keys().map(|s| s.as_str()));
    let violations = fr17_violations(&hand_entries, &derived_decls);
    if !violations.is_empty() {
        if is_default {
            return Err(format!(
                "spec 002 FR17: derived instances are never hand-ported (lean-derive generates them, or they stay compiled until it covers their type); remove these hand-written ports.txt entries:\n  {}",
                violations.join("\n  ")
            ));
        }
        eprintln!(
            "abi-gen --safe ({}): ignoring {} FR17 hand/derived overlaps from v4.36 ports.txt",
            minor.minor_str(),
            violations.len()
        );
    }
    // A module a crate's exports already define is that crate's (another crate defining it too
    // would duplicate its forwards).
    let mut exported: Vec<(String, String)> = Vec::new();
    for (crate_name, _) in &ports_text {
        let Ok(text) = std::fs::read_to_string(format!("crates/{crate_name}/src/gen/exports.rs"))
        else {
            continue;
        };
        for line in text.lines() {
            let Some(rest) = line.trim_start().strip_prefix("module ") else {
                continue;
            };
            if let Some((_, m)) = rest.split_once(" = \"") {
                let m = m.trim_end_matches(';').trim_end_matches('"');
                exported.push((crate_name.clone(), m.to_string()));
            }
        }
    }
    // slean-data's exports also hold the modules it swaps only for derived instances, so its
    // own modules come from its hand-written entries (above) and the share rule (below).
    for (c, m) in exported.into_iter().filter(|(c, _)| c != "slean-data") {
        owners.entry(m).or_insert(c);
    }
    // Each derived instance's crate (or why it is left out), then a `derived` module in every
    // crate that takes one (its lib.rs line and the slean-data dependency of the derived code's
    // runtime, added when missing: the set comes from the data, spec 002 FR17).
    let in_share = |m: &str| {
        ["Lean.Data.", "Lean.Util.", "Lean.PostprocessTraces"]
            .iter()
            .any(|p| m.starts_with(p))
            || m.strip_prefix("Lean.").is_some_and(|r| !r.contains('.'))
    };
    let mut rows = tdb.derive_emitted.clone();
    rows.sort();
    let mut plan: Vec<(usize, String, Result<String, String>)> = Vec::new();
    for (i, (name, _, class, _)) in rows.iter().enumerate() {
        // `RpcEncodable`'s two functions are the block below's.
        if *class == "RpcEncodable" {
            continue;
        }
        let (ns, last) = match name.rsplit_once('.') {
            Some((ns, last)) => (format!("{ns}."), last.to_string()),
            None => (String::new(), name.clone()),
        };
        let method = lean_abi_gen::derive_attrs::CLASSES
            .iter()
            .find(|(c, _)| c == class)
            .map_or("", |(_, m)| *m);
        // The instance's own name when a `deriving instance` command named it after its namespace.
        let inst = tdb
            .derived_inst
            .get(&(name.clone(), *class))
            .cloned()
            .unwrap_or_else(|| format!("{ns}inst{class}{last}"));
        let decl = tdb
            .derived_decl
            .get(&(name.clone(), *class))
            .cloned()
            .unwrap_or_else(|| format!("{inst}.{method}"));
        let module = tdb.module_of(&decl).unwrap_or_default();
        let owner = if hand_ported.contains(&decl) {
            Err(format!("{decl} (hand-ported)"))
        } else if init_std_package(&module).is_some() {
            // spec 002 FR29: a module of Init's or Std's is slean-init's once one of its lanes
            // ports it (its derived instances join its hand-written ports); until then it waits
            // for that lane, its compiled original running.
            match owners.get(&module) {
                Some(c) => Ok(c.clone()),
                None => Err(format!("{decl} (no slean-init lane ports {module} yet)")),
            }
        } else {
            // A module no crate defines yet goes to slean-data only within olean/db's share
            // (Lean.Data.*, Lean.Util.*, Lean.PostprocessTraces.*, Lean.<M>): swapping another
            // track's module for its derived instances would forward all its other declarations
            // from slean-data. Such a module waits for its owner's crate.
            match owners.get(&module) {
                Some(c) => Ok(c.clone()),
                None if in_share(&module) => Ok("slean-data".to_string()),
                None => Err(format!("{decl} (no crate defines {module} yet)")),
            }
        };
        plan.push((i, decl, owner));
    }
    let needed: std::collections::BTreeSet<String> = plan
        .iter()
        .filter_map(|(_, _, o)| o.as_ref().ok().cloned())
        .collect();
    for c in &needed {
        if !derived_crates.contains(c) {
            if is_default {
                add_derived_module(c)?;
            }
            derived_crates.push(c.clone());
        }
    }
    // Each crate's derived code by Lean module (`derived_text`, `write_derived`): one file per
    // module under `src/gen/derived/`; the module `""` is crate-level code, in its mod.rs.
    let mut code: DerivedCode<'_> = Default::default();
    let mut runtime: std::collections::BTreeMap<&str, &str> = Default::default();
    let mut entries: std::collections::BTreeMap<&str, Vec<String>> = Default::default();
    for c in derived_crates.iter().map(|s| s.as_str()) {
        // slean-init's derived code runs on its own runtime (spec 002 FR29: it depends on no crate
        // that calls Init or Std, slean-data included).
        let rt = if c == "slean-data" || c == "slean-init" {
            "crate"
        } else {
            "slean_data"
        };
        code.insert(c, Default::default());
        runtime.insert(c, rt);
        entries.insert(c, Vec::new());
    }
    // spec 002 FR17: per crate, the instance objects its derived `Repr`s take for fields
    // (`TypeDb::repr_via`, `ReprRt::inst`).
    let mut repr_insts: std::collections::BTreeMap<&str, std::collections::BTreeSet<String>> =
        Default::default();
    let mut skipped = Vec::new();
    let mut extra_params: Vec<(String, usize)> = Vec::new();
    // spec 016 FR69: the derived instances a migrated module's `#[derive(Lean..)]` exports itself
    // (lean-export-abi's `derived`): left out here, its crate's section names the module instead
    // (`derived ::lean_types::<module path>`), one line for all of them.
    let covered = crate::migrate_types::derived_exports_of_migrated(tdb.modules.iter())?;
    // The IR translation pass treats them as another generator's (it must not re-add them).
    other_gen.extend(
        covered
            .iter()
            .filter(|(_, (_, f))| *f)
            .map(|(d, _)| d.clone()),
    );
    let mut derived_lines: std::collections::BTreeMap<
        &str,
        std::collections::BTreeMap<String, Vec<String>>,
    > = Default::default();
    for (i, decl, owner) in &plan {
        let (name, path, class, borrow) = &rows[*i];
        let decl = decl.clone();
        let c: &str = match owner {
            Ok(o) => match derived_crates.iter().map(|s| s.as_str()).find(|c| c == o) {
                Some(c) => c,
                None => {
                    skipped.push(format!("{decl} ({o})"));
                    continue;
                }
            },
            Err(why) => {
                skipped.push(why.clone());
                continue;
            }
        };
        let f = snake_decl(&decl);
        // The method (or `Inhabited`'s default) the derive defines: its port is the module's line;
        // an instance that is the closure over it is still built here, over its C entry.
        let skip_method = matches!(covered.get(&decl), Some((_, true)));
        if let Some((module, true)) = covered.get(&decl) {
            derived_lines
                .entry(c)
                .or_default()
                .entry(format!("derived ::lean_types::{module}"))
                .or_default()
                .push(decl.clone());
            if *class == "Inhabited" {
                continue;
            }
        }
        // The instance object: its own name (`derived_inst`), else `<ns>.inst<Class><Last>`, the
        // private one of a private type even when its `.default` is public.
        let row_inst = tdb
            .derived_inst
            .get(&(name.clone(), *class))
            .cloned()
            .unwrap_or_else(|| match name.rsplit_once('.') {
                Some((ns, last)) => format!("{ns}.inst{class}{last}"),
                None => format!("inst{class}{name}"),
            });
        // A one-field structure's row names its field's Rust type (compiled code holds the field).
        // `trivial:<field type>|<view>|<field name>` (the name for a scalar field's JSON).
        let trivial_parts = path
            .strip_prefix(lean_abi_gen::derive_attrs::TRIVIAL_PATH)
            .map(|t| {
                let mut it = t.splitn(3, '|');
                (
                    it.next().unwrap_or(""),
                    it.next().unwrap_or(""),
                    it.next().unwrap_or(""),
                )
            });
        let trivial = trivial_parts.map(|(f, v, _)| (f, v));
        let tfield = trivial_parts.map_or("", |(_, _, n)| n);
        // `hand-derived:<view>`: the export calls derive_hand.rs's function for the instance.
        let hand_derived = path
            .strip_prefix(lean_abi_gen::derive_attrs::HAND_DERIVED_PATH)
            .and_then(|p| lean_abi_gen::derive_attrs::hand_derived_fn(class, p).map(|f| (p, f)));
        let ty = match (trivial, hand_derived) {
            (Some((_, view)), _) if !view.is_empty() => format!("lean_types::{view}"),
            (Some((field, _)), _) => field.to_string(),
            (None, Some((p, _))) => format!("lean_types::{p}"),
            (None, None) => format!("lean_types::{path}"),
        };
        // A one-field structure's value read as its field (the same object).
        let as_field = |x: &str| match trivial {
            Some((field, view)) if !view.is_empty() => {
                format!("<{field} as lean_obj::Value>::cast_ref({x}.obj())")
            }
            _ => x.to_string(),
        };
        // A structure over a scalar (OptionFlags): its values are the scalar, boxed inside objects.
        let scalar = matches!(trivial, Some((f, v)) if v.is_empty() && !f.contains("::"));
        let json = "lean_types::lean::data::json::basic::Json";
        let enumeration = tdb
            .impure
            .get(name)
            .copied()
            .and_then(|i| i.scalar())
            .is_some();
        // Leading parameters before the instance's own (the type's value parameters: LCNF's
        // `Param (pu : Purity)`): taken and unused, as the derived code ignores them.
        let base = match *class {
            "Hashable" | "ToJson" | "FromJson" => 1,
            "Inhabited" => 0,
            _ => 2,
        };
        let extra = if *class == "Inhabited" {
            0
        } else {
            tdb.derived_fns
                .get(&decl)
                .map_or(0, |d| d.arity.saturating_sub(base))
        };
        if extra > 0 {
            extra_params.push((f.clone(), extra));
        }
        let b0 = borrow.get(extra).copied().unwrap_or(false);
        // Lake's types reach the glue untyped (slean-lake's ports are written over `Obj`, IR's word):
        // the function takes what the glue passes (`u8` for an enumeration, `Obj` otherwise) and
        // reads it as the view (spec 002 FR17).
        let lake = trivial.is_none()
            && tdb
                .inductive(name)
                .is_some_and(|i| i.module.starts_with("Lake"));
        let param = match (lake, enumeration, b0) {
            (true, true, _) => "u8".to_string(),
            (true, false, true) => "&lean_obj::Obj".to_string(),
            (true, false, false) => "lean_obj::Obj".to_string(),
            (false, true, _) | (false, false, false) => ty.clone(),
            (false, false, true) => format!("&{ty}"),
        };
        // The parameter `v` as a `&` of the view.
        let arg_of = |v: &str| -> String {
            match (lake, enumeration, b0) {
                (true, true, _) => format!("&<{ty}>::from_repr({v})"),
                (true, false, true) => format!("<{ty} as lean_obj::Value>::cast_ref({v})"),
                (true, false, false) => format!("<{ty} as lean_obj::Value>::cast_ref(&{v})"),
                (false, false, true) => v.to_string(),
                (false, _, _) => format!("&{v}"),
            }
        };
        let arg = arg_of("x");
        let arg = arg.as_str();
        let s = derived_text(&mut code, c, &derived_module(tdb, &decl));
        let method_start = s.len();
        if *class == "BEq" {
            let (a, b) = (as_field(&arg_of("a")), as_field(&arg_of("b")));
            s.push_str(&format!(
                "/// `{decl}`.\npub fn {f}(a: {param}, b: {param}) -> bool {{\n    BEq::beq({a}, {b})\n}}\n"
            ));
        } else if *class == "Hashable" && trivial.is_some() {
            // A structure's hash mixes its fields' into 0 (lean-derive's structure `Hashable`).
            s.push_str(&format!(
                "/// `{decl}`: its one field's hash mixed into 0.\npub fn {f}(x: {param}) -> u64 {{\n    lean_types::derive::mix_hash(0, Hashable::hash({}))\n}}\n",
                as_field(arg)
            ));
        } else if *class == "DecidableEq" {
            // `Decidable` is a `Bool` at run time.
            let (a, b) = (as_field(&arg_of("a")), as_field(&arg_of("b")));
            s.push_str(&format!(
                "/// `{decl}`.\npub fn {f}(a: {param}, b: {param}) -> bool {{\n    DecEq::dec_eq({a}, {b})\n}}\n"
            ));
        } else if *class == "Ord" {
            let (a, b) = (as_field(&arg_of("a")), as_field(&arg_of("b")));
            s.push_str(&format!(
                "/// `{decl}`.\npub fn {f}(a: {param}, b: {param}) -> lean_types::init::data::ord::basic::Ordering {{\n    lean_types::derive::lean_ordering(LeanOrd::ord({a}, {b}))\n}}\n"
            ));
        } else if *class == "Hashable" {
            s.push_str(&format!(
                "/// `{decl}`.\npub fn {f}(x: {param}) -> u64 {{\n    Hashable::hash({arg})\n}}\n"
            ));
        } else if let Some((srust, sval)) = path
            .strip_prefix(lean_abi_gen::derive_attrs::SCALAR_DEFAULT_PATH)
            .and_then(|r| r.split_once('|'))
        {
            // A one-field structure over a scalar's default, and its instance (a one-field class is
            // its field): scalar constants, `global sym: u16 = path` (spec 016 FR36); a `Bool` is a
            // `u8` there.
            let (srust, sval) = if srust == "bool" {
                ("u8", format!("{sval} as u8"))
            } else {
                (srust, sval.to_string())
            };
            s.push_str(&format!(
                "/// `{decl}`: a scalar constant.\npub fn {f}() -> {srust} {{\n    {sval}\n}}\n"
            ));
            globals.insert(format!("{decl} = derived::{f}"));
            let inst = row_inst.clone();
            if hand_ported.contains(&inst) {
                skipped.push(format!("{inst} (hand-ported)"));
            } else if tdb.derived_fns.get(&decl).is_some_and(|d| d.inst_const) {
                let fi = snake_decl(&inst);
                s.push_str(&format!(
                    "/// `{inst}`: its default (a one-field class is its field), a scalar constant.\npub fn {fi}() -> {srust} {{\n    {f}()\n}}\n"
                ));
                entries
                    .get_mut(c)
                    .expect("a derived crate")
                    .push(format!("{inst} = derived::{fi}"));
                globals.insert(format!("{inst} = derived::{fi}"));
            }
        } else if *class == "Inhabited" && enumeration {
            // An enumeration's default, and its instance (a one-field class is its field), are
            // scalar constants: `global sym: u8 = path` (spec 016 FR36).
            let repr = tdb
                .impure
                .get(name)
                .copied()
                .and_then(|i| i.scalar())
                .map_or("u8", |s| s.rust());
            s.push_str(&format!(
                "/// `{decl}`: a scalar constant.\npub fn {f}() -> {repr} {{\n    <{ty} as Inhabited>::default_value() as {repr}\n}}\n"
            ));
            globals.insert(format!("{decl} = derived::{f}"));
            let inst = row_inst.clone();
            if hand_ported.contains(&inst) {
                skipped.push(format!("{inst} (hand-ported)"));
            } else if tdb.derived_fns.get(&decl).is_some_and(|d| d.inst_const) {
                let fi = snake_decl(&inst);
                s.push_str(&format!(
                    "/// `{inst}`: its default (a one-field class is its field), a scalar constant.\npub fn {fi}() -> {repr} {{\n    {f}()\n}}\n"
                ));
                entries
                    .get_mut(c)
                    .expect("a derived crate")
                    .push(format!("{inst} = derived::{fi}"));
                globals.insert(format!("{inst} = derived::{fi}"));
            }
        } else if *class == "Inhabited" {
            // `<inst>.default`: a constant, the default value; over a type's value parameters
            // (LCNF's `pu : Purity`, `MatchAltView k`), a function taking them unread.
            s.push_str(&format!(
                "/// `{decl}`.\npub fn {f}() -> {ty} {{\n    <{ty} as Inhabited>::default_value()\n}}\n"
            ));
            let arity = tdb.derived_fns.get(&decl).map_or(0, |d| d.arity);
            if arity > 0 {
                extra_params.push((f.clone(), arity));
            } else {
                globals.insert(format!("{decl} = derived::{f}"));
            }
            let inst = row_inst.clone();
            if hand_ported.contains(&inst) {
                skipped.push(format!("{inst} (hand-ported)"));
            } else if tdb.derived_fns.get(&decl).is_some_and(|d| d.inst_const) {
                let fi = snake_decl(&inst);
                let (ity, val) = if enumeration {
                    (
                        format!("lean_types::Boxed<{ty}>"),
                        format!(
                            "<lean_types::Boxed<{ty}> as lean_types::BoxedApi<{ty}>>::new(<{ty} as Inhabited>::default_value())"
                        ),
                    )
                } else {
                    (ty.clone(), format!("<{ty} as Inhabited>::default_value()"))
                };
                let cty = format!("lean_types::init::prelude::Inhabited<{ity}>");
                s.push_str(&format!(
                    "/// `{inst}`: its default (a one-field class is its field).\npub fn {fi}() -> {cty} {{\n    <{cty} as lean_types::init::prelude::InhabitedApi<{ity}>>::mk({val})\n}}\n"
                ));
                entries
                    .get_mut(c)
                    .expect("a derived crate")
                    .push(format!("{inst} = derived::{fi}"));
                globals.insert(format!("{inst} = derived::{fi}"));
            }
        } else if *class == "Repr" {
            // `reprPrec x prec`: the precedence is a `Nat`.
            if let Some(vs) = tdb.repr_via.lock().expect("repr_via").get(path.as_str()) {
                if runtime.get(c).copied() != Some("crate") {
                    return Err(format!(
                        "{decl}: its fields' instance objects ({}) need a crate with its own derive runtime",
                        vs.iter()
                            .map(|(_, i)| i.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    ));
                }
                repr_insts
                    .entry(c)
                    .or_default()
                    .extend(vs.iter().map(|(_, i)| i.clone()));
            }
            let (pparam, parg) = if borrow.get(extra + 1).copied().unwrap_or(false) {
                ("&lean_obj::Nat", "prec")
            } else {
                ("lean_obj::Nat", "&prec")
            };
            let call = match hand_derived {
                Some((_, hf)) => format!("lean_types::derive_hand::{hf}::<Rt>"),
                None => "Repr::repr_prec::<Rt>".to_string(),
            };
            s.push_str(&format!(
                "/// `{decl}`.\npub fn {f}(x: {param}, prec: {pparam}) -> lean_types::init::data::format::basic::Format {{\n    {call}({arg}, lean_types::derive::prec_of({parg}))\n}}\n"
            ));
        } else if *class == "ToJson" && scalar {
            // A structure over a scalar: the object with its one field, as the structure's derive.
            s.push_str(&format!(
                "/// `{decl}`: its one field\x27s property.\npub fn {f}(x: {param}) -> {json} {{\n    <Rt as lean_types::derive::JsonRt>::mk_obj(vec![(lean_obj::LString::new(\"{key}\"), ToJson::to_json::<Rt>(&x))])\n}}\n",
                key = tfield.trim_end_matches('?')
            ));
        } else if *class == "FromJson" && scalar {
            let (jparam, jarg) = if b0 {
                (format!("&{json}"), "x")
            } else {
                (json.to_string(), "&x")
            };
            s.push_str(&format!(
                "/// `{decl}`: its one field\x27s property.\npub fn {f}(x: {jparam}) -> lean_types::init::prelude::Except<lean_obj::LString, lean_types::Boxed<{ty}>> {{\n    except(lean_types::derive::field_error(lean_types::derive::get_obj_val_as::<Rt, {ty}>({jarg}, \"{key}\"), \"{name}\", \"{tfield}\").map(<lean_types::Boxed<{ty}> as lean_types::BoxedApi<{ty}>>::new))\n}}\n",
                key = tfield.trim_end_matches('?')
            ));
        } else if *class == "ToJson" {
            s.push_str(&format!(
                "/// `{decl}`.\npub fn {f}(x: {param}) -> {json} {{\n    ToJson::to_json::<Rt>({arg})\n}}\n"
            ));
        } else {
            let (jparam, jarg) = if b0 {
                (format!("&{json}"), "x")
            } else {
                (json.to_string(), "&x")
            };
            let out = if enumeration {
                format!("lean_types::Boxed<{ty}>")
            } else {
                ty.clone()
            };
            if lake {
                // The same object as `Except String Obj`, the glue's type.
                s.push_str(&format!(
                    "/// `{decl}`.\npub fn {f}(x: {jparam}) -> lean_types::init::prelude::Except<lean_obj::LString, lean_obj::Obj> {{\n    lean_obj::Value::from_obj(lean_obj::Value::into_obj(except(<{out} as FromJson>::from_json::<Rt>({jarg}))))\n}}\n"
                ));
            } else {
                s.push_str(&format!(
                    "/// `{decl}`.\npub fn {f}(x: {jparam}) -> lean_types::init::prelude::Except<lean_obj::LString, {out}> {{\n    except(<{out} as FromJson>::from_json::<Rt>({jarg}))\n}}\n"
                ));
            }
        }
        if skip_method {
            s.truncate(method_start);
        } else {
            entries
                .get_mut(c)
                .expect("a derived crate")
                .push(format!("{decl} = derived::{f}"));
        }
        // The instance object, when the instance is a constant: a one-field class is its field,
        // so compiled code's global is the closure over the instance function (`pap`, no fixed
        // arguments), built the same way here.
        if let Some(df) = tdb
            .derived_fns
            .get(&decl)
            .filter(|d| d.inst_const && d.arity > 0)
        {
            let inst = row_inst.clone();
            if hand_ported.contains(&inst) {
                // The crate builds this instance object itself (a hand-written `global`).
                skipped.push(format!("{inst} (hand-ported)"));
                continue;
            }
            let class_name = match *class {
                "ToJson" => "Lean.ToJson",
                "FromJson" => "Lean.FromJson",
                k => k,
            };
            if let Some(cp) = tdb.view_path(class_name) {
                let fi = snake_decl(&inst);
                let ity = if enumeration || scalar {
                    format!("lean_types::Boxed<{ty}>")
                } else {
                    ty.clone()
                };
                let cty = format!("lean_types::{cp}<{ity}>");
                let s = derived_text(&mut code, c, &derived_module(tdb, &decl));
                s.push_str(&format!(
                    "lean_obj::import! {{\n    /// The closure compiled code builds over `{decl}`.\n    pap fn {fi}_closure() -> lean_obj::closure::Closure = \"{}\" / {};\n}}\n/// `{inst}`: the closure over its one method.\npub fn {fi}() -> {cty} {{\n    <{cty} as lean_types::{cp}Api<{ity}>>::mk(lean_obj::Value::into_obj({fi}_closure()))\n}}\n",
                    df.closure_sym, df.arity
                ));
                entries
                    .get_mut(c)
                    .expect("a derived crate")
                    .push(format!("{inst} = derived::{fi}"));
                globals.insert(format!("{inst} = derived::{fi}"));
            }
        }
    }
    // `deriving TypeName`: the instance and its `instImpl` are the type's `Name`.
    for (decl, ty) in &tdb.type_names {
        let module = tdb.module_of(decl).unwrap_or_default();
        let owner = match owners.get(&module) {
            Some(c) => c.clone(),
            None if in_share(&module) => "slean-data".to_string(),
            None => {
                skipped.push(format!("{decl} (no crate defines {module} yet)"));
                continue;
            }
        };
        if hand_ported.contains(decl) || other_gen.contains(decl) {
            skipped.push(format!("{decl} (hand-ported or generated elsewhere)"));
            continue;
        }
        let Some(c) = derived_crates
            .iter()
            .map(|s| s.as_str())
            .find(|c| *c == owner)
        else {
            skipped.push(format!("{decl} ({owner})"));
            continue;
        };
        let name_api = "<lean_types::init::prelude::Name as lean_types::init::prelude::NameApi>";
        let mut v = format!("{name_api}::anonymous()");
        for part in ty.split('.') {
            v = match part.parse::<u64>() {
                Ok(n) => format!("{name_api}::num({v}, lean_obj::Nat::from_u64({n}))"),
                Err(_) => format!("{name_api}::str({v}, lean_obj::LString::new({part:?}))"),
            };
        }
        // `instImpl._@.M.123._hygCtx._hyg.4`: one underscore between words (snake case).
        let f = snake_decl(decl)
            .split('_')
            .enumerate()
            .filter(|(i, w)| *i == 0 || !w.is_empty())
            .map(|(_, w)| w)
            .collect::<Vec<_>>()
            .join("_");
        derived_text(&mut code, c, &derived_module(tdb, decl)).push_str(&format!(
            "/// `{decl}`: `deriving TypeName`\x27s name of `{ty}`.\npub fn {f}() -> lean_types::init::prelude::Name {{\n    {v}\n}}\n"
        ));
        entries
            .get_mut(c)
            .expect("a derived crate")
            .push(format!("{decl} = derived::{f}"));
        globals.insert(format!("{decl} = derived::{f}"));
    }
    // spec 002 FR17: a parametric type's derived instance whose method reaches a parameter's values
    // through its instance object (`[BEq α]`), which lean-derive's `#[derive]` cannot take: its
    // export calls lean-types' hand-written function for it (derive_hand.rs).
    for (decl, f, params, ret) in lean_abi_gen::derive_attrs::PARAMETRIC_HAND_DERIVED {
        let Some(module) = tdb.module_of(decl) else {
            continue;
        };
        let Some(owner) = owners.get(&module) else {
            continue;
        };
        let Some(c) = derived_crates
            .iter()
            .map(|s| s.as_str())
            .find(|d| d == owner)
        else {
            continue;
        };
        if hand_ported.contains(*decl) {
            skipped.push(format!("{decl} (hand-ported)"));
            continue;
        }
        let fname = snake_decl(decl);
        let sig: Vec<String> = params.iter().map(|(n, t)| format!("{n}: {t}")).collect();
        let args: Vec<String> = params.iter().map(|(n, _)| format!("&{n}")).collect();
        derived_text(&mut code, c, &derived_module(tdb, decl)).push_str(&format!(
            "/// `{decl}`: lean-types' `derive_hand::{f}`.\npub fn {fname}({}) -> {ret} {{\n    lean_types::derive_hand::{f}({})\n}}\n",
            sig.join(", "),
            args.join(", ")
        ));
        entries
            .get_mut(c)
            .expect("a derived crate")
            .push(format!("{decl} = derived::{fname}"));
        // Its instance, as the monomorphic loop above builds it: a constant instance
        // (`instHashableBVBit := ⟨instHashableBVBit.hash⟩`) is the closure over its one method; a
        // `DecidableEq` instance is a function with the method's parameters (`fun a b => decEq a
        // b`, the class being the function type), so it is the method's export itself. A
        // parametric instance object (a function of the parameter's instance returning the
        // closure) stays compiled.
        let Some((inst, method)) = decl.rsplit_once('.') else {
            continue;
        };
        if hand_ported.contains(inst) {
            skipped.push(format!("{inst} (hand-ported)"));
            continue;
        }
        let Some(df) = tdb.derived_fns.get(*decl) else {
            continue;
        };
        if method == "decEq" && df.arity == params.len() {
            // Its own function (two entries naming one function in one module collide in the
            // glue).
            let fi = snake_decl(inst);
            let names: Vec<&str> = params.iter().map(|(n, _)| *n).collect();
            derived_text(&mut code, c, &derived_module(tdb, decl)).push_str(&format!(
                "/// `{inst}`: `fun a b => decEq a b`, the class being the function type.\npub fn {fi}({}) -> {ret} {{\n    {fname}({})\n}}\n",
                sig.join(", "),
                names.join(", ")
            ));
            entries
                .get_mut(c)
                .expect("a derived crate")
                .push(format!("{inst} = derived::{fi}"));
        } else if df.inst_const && df.arity > 0 {
            let class_name = match method {
                "hash" => "Hashable",
                "beq" => "BEq",
                "repr" => "Repr",
                _ => continue,
            };
            let (Some(cp), Some((_, ity))) = (tdb.view_path(class_name), params.first()) else {
                continue;
            };
            let ity = ity.trim_start_matches('&');
            let fi = snake_decl(inst);
            let cty = format!("lean_types::{cp}<{ity}>");
            derived_text(&mut code, c, &derived_module(tdb, decl)).push_str(&format!(
                "lean_obj::import! {{\n    /// The closure compiled code builds over `{decl}`.\n    pap fn {fi}_closure() -> lean_obj::closure::Closure = \"{}\" / {};\n}}\n/// `{inst}`: the closure over its one method.\npub fn {fi}() -> {cty} {{\n    <{cty} as lean_types::{cp}Api<{ity}>>::mk(lean_obj::Value::into_obj({fi}_closure()))\n}}\n",
                df.closure_sym, df.arity
            ));
            entries
                .get_mut(c)
                .expect("a derived crate")
                .push(format!("{inst} = derived::{fi}"));
            globals.insert(format!("{inst} = derived::{fi}"));
        }
    }
    // spec 002 FR17 with spec 016 FR46: a derived default of a type without parameters whose
    // kernel value has no Rust translation (its value holds closures: "a function", a monadic
    // default past its lambdas; or it reduces through a recursor, a platform's path) is left
    // out above; its crate's derived-left-out.txt names it and its instance object for FR46,
    // which generates its closed term from its IR, closures over the compiled lambdas
    // `<default>._lam_N` included, and each lambda whose IR is straight-line is written here
    // (derive_lams.rs), a derived entry.
    let mut left_out: std::collections::BTreeMap<String, Vec<String>> = Default::default();
    // Module IR, read once each; a closed term a lambda reads may be another module's.
    let irs: std::cell::RefCell<
        std::collections::HashMap<String, Option<std::rc::Rc<slean_ir::load::ModuleIr>>>,
    > = Default::default();
    let module_ir = |module: &str| -> Option<std::rc::Rc<slean_ir::load::ModuleIr>> {
        irs.borrow_mut()
            .entry(module.to_string())
            .or_insert_with(|| {
                let rel: PathBuf = module.split('.').collect();
                slean_ir::load::read_ir_file(&lib.join(rel).with_extension("ir"))
                    .ok()
                    .map(std::rc::Rc::new)
            })
            .clone()
    };
    // A declaration's IR by name: its module is the nearest constant's it is named under.
    let lookup = |n: &slean_ir::name::Name| -> Option<slean_ir::types::Decl> {
        let full = n.to_string();
        // A hygienic name (`instImpl._closed_1._@.Lean.Data.Html.Basic.2686543190._hygCtx…`)
        // names its module after `_@`, up to the numeric hash.
        let hygienic = full.split_once("._@.").map(|(_, rest)| {
            rest.split('.')
                .take_while(|c| !c.bytes().all(|b| b.is_ascii_digit()))
                .collect::<Vec<_>>()
                .join(".")
        });
        // A specialization is in the module of the declaration it was made in (spec 016
        // FR38's `made_in`: `f._at_.g.spec_0` in `g`'s).
        let mut base = made_in(&full).0;
        let module = match hygienic.filter(|m| module_ir(m).is_some()) {
            Some(m) => m,
            None => loop {
                if let Some(m) = tdb.module_of(base) {
                    break m;
                }
                base = base.rsplit_once('.')?.0;
            },
        };
        module_ir(&module)?
            .decls
            .iter()
            .find(|d| matches!(d, slean_ir::types::Decl::Fdecl { name, .. } if name == n))
            .cloned()
    };
    let is_constant = |n: &slean_ir::name::Name| tdb.record(&n.to_string()).is_some();
    // A type's constructors' tags and object field counts, from their layouts.
    let ctor_sizes = |ty: &slean_ir::name::Name| -> Option<Vec<(u32, u32)>> {
        let ind = tdb.inductive(&ty.to_string())?;
        ind.ctors
            .iter()
            .map(|c| tdb.layouts.get(c).map(|l| (l.cidx, l.num_objs)))
            .collect()
    };
    let mut lams: std::collections::BTreeMap<String, lean_abi_gen::derive_lams::Lams<'_>> =
        Default::default();
    let skipped_defaults = tdb.inhabited_skipped.lock().expect("inhabited").clone();
    for s in &skipped_defaults {
        let Some((name, reason)) = s.split_once(" (") else {
            continue;
        };
        let reason = reason.strip_suffix(')').unwrap_or(reason);
        // The derived `Inhabited` instance of a parametric type (`EnvExtension σ`) is a function
        // of its parameters: the instance and its default are written from their IR too.
        let parametric = reason == "a parametric type";
        // A default that mentions its type's indices ("a free bound variable") is a function
        // too, and one that no constant holds has nothing to generate.
        if reason == "a free bound variable" || reason.starts_with("no ") {
            continue;
        }
        let (ns, last) = match name.rsplit_once('.') {
            Some((ns, last)) => (format!("{ns}."), last.to_string()),
            None => (String::new(), name.to_string()),
        };
        let default = tdb
            .derived_decl
            .get(&(name.to_string(), "Inhabited"))
            .cloned()
            .unwrap_or_else(|| format!("{ns}instInhabited{last}.default"));
        let inst = tdb
            .derived_inst
            .get(&(name.to_string(), "Inhabited"))
            .cloned()
            .unwrap_or_else(|| format!("{ns}instInhabited{last}"));
        let Some(module) = tdb.module_of(&default) else {
            continue;
        };
        // An Init or Std module's default goes to the crate that ports the module (slean-init,
        // spec 002 DEC-14), like any other's: FR46 generates it there from its IR. A parametric
        // type's instance stays compiled there: its typed signature needs views of Init's
        // parametric types (`String.Slice`'s searchers) that lean-types does not have yet.
        if parametric
            && ["Init", "Std"]
                .iter()
                .any(|l| module == *l || module.starts_with(&format!("{l}.")))
        {
            continue;
        }
        let Some(c) = owners
            .get(&module)
            .cloned()
            .or_else(|| in_share(&module).then(|| "slean-data".to_string()))
        else {
            continue;
        };
        let Some(c) = derived_crates.iter().map(|s| s.as_str()).find(|d| *d == c) else {
            continue;
        };
        let Some(ir) = module_ir(&module) else {
            continue;
        };
        let l = lams.entry(c.to_string()).or_insert_with(|| {
            lean_abi_gen::derive_lams::Lams::new(&lookup, &is_constant).with_ctor_sizes(&ctor_sizes)
        });
        let mut prefixes = vec![format!("{default}._lam_")];
        // A default with parameters (a structure's own, `PackageConfig (p n : Name)`) is a
        // function too: FR46 generates nullary constants only.
        let has_params = lookup(&slean_ir::name::Name::from_dotted(&default)).is_some_and(
            |d| matches!(d, slean_ir::types::Decl::Fdecl { params, .. } if !params.is_empty()),
        );
        if parametric || has_params {
            for decl in [&inst, &default] {
                if hand_ported.contains(decl) || other_gen.contains(decl) {
                    continue;
                }
                let Some(d) = lookup(&slean_ir::name::Name::from_dotted(decl)) else {
                    continue;
                };
                let f = snake_decl(decl)
                    .split('_')
                    .enumerate()
                    .filter(|(i, w)| *i == 0 || !w.is_empty())
                    .map(|(_, w)| w)
                    .collect::<Vec<_>>()
                    .join("_");
                match l.lambda_fn(&d, &f, true) {
                    Ok(src) => {
                        derived_text(&mut code, c, &derived_module(tdb, decl)).push_str(&src);
                        entries
                            .get_mut(c)
                            .expect("a derived crate")
                            .push(format!("{decl} = derived::{f}"));
                    }
                    Err(why) => {
                        if std::env::var_os("SLEAN_DERIVE_DEBUG").is_some() {
                            eprintln!("derive parametric instance left compiled: {why}");
                        }
                    }
                }
            }
            prefixes.push(format!("{default}._redArg._lam_"));
        } else {
            let names = left_out.entry(c.to_string()).or_default();
            names.push(default.clone());
            names.push(inst);
        }
        for d in &ir.decls {
            let slean_ir::types::Decl::Fdecl { name: n, .. } = d else {
                continue;
            };
            let lam = n.to_string();
            let is_lam = prefixes.iter().any(|prefix| {
                lam.strip_prefix(prefix.as_str())
                    .is_some_and(|k| !k.is_empty() && k.chars().all(|ch| ch.is_ascii_digit()))
            });
            if !is_lam || hand_ported.contains(&lam) {
                continue;
            }
            // `default._lam_0`: one underscore between words (snake case).
            let f = snake_decl(&lam)
                .split('_')
                .enumerate()
                .filter(|(i, w)| *i == 0 || !w.is_empty())
                .map(|(_, w)| w)
                .collect::<Vec<_>>()
                .join("_");
            match l.lambda_fn(d, &f, false) {
                Ok(src) => {
                    derived_text(&mut code, c, &derived_module(tdb, &lam)).push_str(&src);
                    entries
                        .get_mut(c)
                        .expect("a derived crate")
                        .push(format!("{lam} = derived::{f}"));
                }
                Err(why) => {
                    if std::env::var_os("SLEAN_DERIVE_DEBUG").is_some() {
                        eprintln!("derive lambda left compiled: {why}");
                    }
                }
            }
        }
    }
    // spec 002 FR17: `declare_config_elab`'s derived `EvalExpr` instances (`ensureEvalExpr`).
    // Each `evalExpr` is config_eval's reader over the configuration's descriptor (slean-elab's
    // engine, the one the configuration elaborators run), and the instance object the closure
    // over it; a crate without slean-elab keeps them compiled.
    let config_types = tdb.config_types();
    // `ensureEvalTerm`'s `EvalTerm` instances likewise read through the engine's term reader;
    // their instance objects (the reader and the type's `Expr`) are FR46's closed terms.
    let readers = tdb
        .eval_expr_instances()
        .into_iter()
        .map(|i| (false, i))
        .chain(tdb.eval_term_instances().into_iter().map(|i| (true, i)));
    for (term, (ty, inst, eval)) in readers {
        let module = tdb.module_of(&inst).unwrap_or_default();
        if ["Init", "Std"]
            .iter()
            .any(|l| module == *l || module.starts_with(&format!("{l}.")))
            || !config_types.contains(&ty)
            || hand_ported.contains(&eval)
            || other_gen.contains(&eval)
        {
            continue;
        }
        let Some(owner) = owners
            .get(&module)
            .cloned()
            .or_else(|| in_share(&module).then(|| "slean-data".to_string()))
        else {
            skipped.push(format!("{eval} (no crate defines {module} yet)"));
            continue;
        };
        let Some(c) = derived_crates
            .iter()
            .map(|s| s.as_str())
            .find(|c| *c == owner)
        else {
            skipped.push(format!("{eval} ({owner})"));
            continue;
        };
        let elab = if c == "slean-elab" {
            "crate"
        } else if std::fs::read_to_string(format!("crates/{c}/Cargo.toml"))
            .is_ok_and(|t| t.lines().any(|l| l.starts_with("slean-elab ")))
        {
            "slean_elab"
        } else {
            skipped.push(format!("{eval} ({c} does not depend on slean-elab)"));
            continue;
        };
        let Some(path) = tdb.view_path(&ty) else {
            skipped.push(format!("{eval} (no view of {ty})"));
            continue;
        };
        // A one-field structure over a `Bool` is a `bool` to the glue, its descriptor its
        // `<Type>Cfg`'s (safe_views); an enumeration is its scalar.
        let (rust, ret, conv) = if tdb.trivial.contains_key(&ty)
            && tdb.trivial_field_rust(&ty) == Some("bool")
        {
            (
                format!("lean_types::{path}Cfg"),
                "bool".to_string(),
                ".map(|o| o.unbox() == Some(1))".to_string(),
            )
        } else if tdb.is_enumeration(&ty) {
            (
                format!("lean_types::{path}"),
                format!("lean_types::{path}"),
                format!(
                    ".map(|o| <lean_types::Boxed<lean_types::{path}> as lean_types::BoxedApi<lean_types::{path}>>::get(&lean_obj::Value::from_obj(o)))"
                ),
            )
        } else {
            (
                format!("lean_types::{path}"),
                format!("lean_types::{path}"),
                ".map(lean_obj::Value::from_obj)".to_string(),
            )
        };
        let snake = |d: &str| {
            snake_decl(d)
                .split('_')
                .enumerate()
                .filter(|(i, w)| *i == 0 || !w.is_empty())
                .map(|(_, w)| w)
                .collect::<Vec<_>>()
                .join("_")
        };
        let f = snake(&eval);
        let fi = snake(&inst);
        let sym = slean_ir::name::Name::from_dotted(&eval).mangle("l_");
        if term {
            // The glue gives the `Term` view (generic here) and converts the `α × Expr` object.
            derived_text(&mut code, c, &derived_module(tdb, &eval)).push_str(&format!(
                "/// `{eval}`: the derived `EvalTerm {ty}` (`ensureEvalTerm`), config_eval's term reader over\n/// the type's descriptor.\npub fn {f}<S: lean_obj::Value>(\n    m: &mut lean_types::monad::TermM<'_>,\n    stx: S,\n) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {{\n    {elab}::config_eval::engine::derived_eval_term(\n        m,\n        &<{rust} as lean_types::derive_config::LeanConfigTy>::TY,\n        &lean_obj::Value::from_obj(lean_obj::Value::into_obj(stx)),\n    )\n    .map(|(v, e)| lean_obj::Obj::new_ctor(0, [v, lean_obj::Value::into_obj(e)], 0).finish())\n}}\n"
            ));
            entries
                .get_mut(c)
                .expect("a derived crate")
                .push(format!("{eval} = derived::{f}"));
            // The instance object (a one-method class: the closure itself), unless another
            // generator or a hand port writes it.
            let arity = lookup(&slean_ir::name::Name::from_dotted(&eval)).and_then(|d| match d {
                slean_ir::types::Decl::Fdecl { params, .. } => Some(params.len()),
                _ => None,
            });
            if let Some(n) = arity
                && !other_gen.contains(&inst)
                && !hand_ported.contains(&inst)
            {
                derived_text(&mut code, c, &derived_module(tdb, &eval)).push_str(&format!(
                    "lean_obj::import! {{\n    /// The closure compiled code builds over `{eval}`.\n    pap fn {fi}_closure() -> lean_obj::closure::Closure = \"{sym}___boxed\" / {n};\n}}\n/// `{inst}`: the closure over its one method.\npub fn {fi}() -> lean_obj::Obj {{\n    lean_obj::Value::into_obj({fi}_closure())\n}}\n"
                ));
                entries
                    .get_mut(c)
                    .expect("a derived crate")
                    .push(format!("{inst} = derived::{fi}"));
            }
            continue;
        }
        derived_text(&mut code, c, &derived_module(tdb, &eval)).push_str(&format!(
            "/// `{eval}`: `declare_config_elab`'s derived `EvalExpr {ty}` (`ensureEvalExpr`), config_eval's\n/// reader over the configuration's descriptor.\npub fn {f}(\n    m: &mut lean_types::monad::MetaM<'_>,\n    e: lean_types::lean::expr::Expr,\n) -> Result<{ret}, lean_types::lean::exception::Exception> {{\n    {elab}::config_eval::engine::derived_eval_expr(\n        m,\n        &<{rust} as lean_types::derive_config::LeanConfigTy>::TY,\n        &e,\n    ){conv}\n}}\n"
        ));
        let es = entries.get_mut(c).expect("a derived crate");
        es.push(format!("{eval} = derived::{f}"));
        // The instance object, unless FR46 generates it (a closed term over `evalExpr._boxed`).
        if !other_gen.contains(&inst) && !hand_ported.contains(&inst) {
            derived_text(&mut code, c, &derived_module(tdb, &eval)).push_str(&format!(
                "lean_obj::import! {{\n    /// The closure compiled code builds over `{eval}`.\n    pap fn {fi}_closure() -> lean_obj::closure::Closure = \"{sym}___boxed\" / 6;\n}}\n/// `{inst}`: the closure over its one method.\npub fn {fi}() -> lean_obj::Obj {{\n    lean_obj::Value::into_obj({fi}_closure())\n}}\n"
            ));
            let es = entries.get_mut(c).expect("a derived crate");
            es.push(format!("{inst} = derived::{fi}"));
            globals.insert(format!("{inst} = derived::{fi}"));
        }
    }
    // The declarations with an entry so far (a derived row, a lambda, a parametric instance).
    let emitted: std::collections::HashSet<String> = entries
        .values()
        .flatten()
        .filter_map(|e| e.split_once(" = ").map(|(d, _)| d.to_string()))
        .collect();
    let snake_of = |d: &str| {
        snake_decl(d)
            .split('_')
            .enumerate()
            .filter(|(i, w)| *i == 0 || !w.is_empty())
            .map(|(_, w)| w)
            .collect::<Vec<_>>()
            .join("_")
    };
    // spec 002 FR17: a derived `Inhabited` instance nothing above writes (a mutual block's,
    // one over a type with value parameters such as LCNF's `Code (pu : Purity)`): its instance
    // and default from their IR when straight-line, functions of their parameters.
    let mut ir_decls: Vec<(String, String)> = Vec::new();
    for (ty, classes) in &tdb.derived {
        if !classes.iter().any(|(c, _)| *c == "Inhabited") {
            continue;
        }
        let (ns, last) = match ty.rsplit_once('.') {
            Some((ns, last)) => (format!("{ns}."), last.to_string()),
            None => (String::new(), ty.to_string()),
        };
        let inst = tdb
            .derived_inst
            .get(&(ty.to_string(), "Inhabited"))
            .cloned()
            .unwrap_or_else(|| format!("{ns}instInhabited{last}"));
        let default = tdb
            .derived_decl
            .get(&(ty.to_string(), "Inhabited"))
            .cloned()
            .unwrap_or_else(|| format!("{inst}.default"));
        for d in [inst, default] {
            ir_decls.push((d, "a derived instance".to_string()));
        }
    }
    // The module of each declaration a pass below finds in a module's IR (the compiler's
    // `_redArg`, `_lam_N` and `_at_` forms have no environment record to name it).
    let mut aux_module: std::collections::HashMap<String, String> = Default::default();
    // The compiler's eliminators (`T.ctorElim`, `T.<c>.elim`): a `case` on the tag applying `k`
    // to the matched constructor's fields, the same for every inductive type.
    for module in owners.keys() {
        if ["Init", "Std"]
            .iter()
            .any(|l| module == *l || module.starts_with(&format!("{l}.")))
        {
            continue;
        }
        let Some(ir) = module_ir(module) else {
            continue;
        };
        for d in &ir.decls {
            let slean_ir::types::Decl::Fdecl { name: n, .. } = d else {
                continue;
            };
            let s = n.to_string_escaped(false);
            if s.ends_with(".ctorElim") || s.ends_with(".elim") {
                ir_decls.push((s, "an eliminator".to_string()));
            } else {
                // A compiler-made function an entry below may call (written then, no
                // environment record to name its module).
                aux_module.insert(s.clone(), module.clone());
            }
        }
    }
    // Every other derived instance: a parametric one (taking its parameters' instances), an
    // enumeration's `DecidableEq` and the `T.ofNat` its handler writes, and their `_redArg`
    // and lambda forms, from their IR. A derived instance is the one whose method the handler
    // wrote as `<instance>.<method>` (a hand-written `instance … where` has no such
    // declaration).
    const METHODS: &[&str] = &[
        "beq",
        "hash",
        "repr",
        "decEq",
        "ord",
        "toJson",
        "fromJson",
        "toExpr",
        "toTypeExpr",
        "default",
        // `declare_config_elab`'s `EvalExpr`/`EvalTerm` instances, in a crate without the
        // config engine (spec 002 FR17's derived `evalExpr`, `evalTerm`).
        "evalExpr",
        "evalTerm",
    ];
    for module in owners.keys() {
        if ["Init", "Std"]
            .iter()
            .any(|l| module == *l || module.starts_with(&format!("{l}.")))
        {
            continue;
        }
        let Some(ir) = module_ir(module) else {
            continue;
        };
        let names: std::collections::BTreeSet<String> = ir
            .decls
            .iter()
            .filter_map(|d| match d {
                // ports.txt's form: a private name's `0` unescaped.
                slean_ir::types::Decl::Fdecl { name, .. } => Some(name.to_string_escaped(false)),
                _ => None,
            })
            .collect();
        let mut roots: std::collections::BTreeSet<String> = Default::default();
        // Roots written as their instance object alone: the handler's `_aux_1` is a monadic
        // definition (typed `eio` glue), and the object reaches its lambda through the callee
        // closure below.
        let mut object_roots: std::collections::BTreeSet<String> = Default::default();
        for s in &names {
            if let Some((root, m)) = s.rsplit_once('.') {
                let last = root.rsplit('.').next().unwrap_or(root);
                if METHODS.contains(&m) && last.starts_with("inst") {
                    roots.insert(root.to_string());
                }
            }
            // `deriving instance Inhabited for D` over a definition (a function type such as
            // `CodeActionProvider`): the handler's default `inst…._aux_1` beside the instance
            // object, with no `default` method.
            if let Some(inst) = s.strip_suffix("._aux_1") {
                let last = inst.rsplit('.').next().unwrap_or(inst);
                if last.starts_with("instInhabited") && names.contains(inst) {
                    roots.insert(inst.to_string());
                    object_roots.insert(inst.to_string());
                }
            }
            // `declare_config_elab elabXConfig X`'s elaborator beside its `def_eval_config_item`
            // evaluator `elabXConfig.evalConfigItem`: generated code, in a crate without the
            // config engine.
            if let Some(elab) = s.strip_suffix(".evalConfigItem") {
                if names.contains(elab) {
                    roots.insert(elab.to_string());
                }
            }
            // `T.ofNat` beside `instDecidableEqT`: an enumeration's derived `DecidableEq`.
            if let Some(ty) = s.strip_suffix(".ofNat") {
                let (ns, last) = match ty.rsplit_once('.') {
                    Some((ns, last)) => (format!("{ns}."), last.to_string()),
                    None => (String::new(), ty.to_string()),
                };
                let inst = format!("{ns}instDecidableEq{last}");
                if names.contains(&inst) {
                    roots.insert(inst);
                    ir_decls.push((s.clone(), "a derived enumeration's ofNat".to_string()));
                    aux_module.insert(s.clone(), module.clone());
                }
            }
        }
        for s in &names {
            let under = roots.iter().any(|r| {
                s == r
                    || (!object_roots.contains(r)
                        && s.strip_prefix(r.as_str())
                            .is_some_and(|rest| rest.starts_with('.')))
            });
            // `_boxed` forms are the exports' own.
            if under && !s.ends_with("._boxed") {
                // The instance object itself is a constant (an alias static to compiled code).
                let why = if roots.contains(s) {
                    "a derived instance object"
                } else {
                    "a derived instance"
                };
                ir_decls.push((s.clone(), why.to_string()));
                aux_module.insert(s.clone(), module.clone());
            }
        }
    }
    // Each crate's derived function names so far.
    let mut fn_names: std::collections::HashMap<String, std::collections::HashSet<String>> =
        Default::default();
    for (c, es) in &entries {
        let names = fn_names.entry(c.to_string()).or_default();
        for e in es {
            if let Some((_, p)) = e.split_once(" = derived::") {
                names.insert(p.split_whitespace().next().unwrap_or(p).to_string());
            }
        }
    }
    let debug = std::env::var_os("SLEAN_DERIVE_DEBUG").is_some();
    // A declaration two passes above found (a derived `Inhabited` instance is both) is written
    // once.
    let mut seen: std::collections::HashSet<String> = Default::default();
    let mut own_red_arg: Vec<(String, String, String)> = Vec::new();
    // Each written function's crate, Rust name and the compiler-made functions it calls.
    let mut callees: std::collections::HashMap<String, (String, String, Vec<String>)> =
        Default::default();
    for (decl, why) in ir_decls {
        if !seen.insert(decl.clone()) {
            continue;
        }
        let aux = aux_module.get(&decl).cloned();
        if emitted.contains(&decl)
            || hand_ported.contains(&decl)
            || other_gen.contains(&decl)
            || (tdb.record(&decl).is_none() && aux.is_none())
        {
            if debug && !emitted.contains(&decl) && !hand_ported.contains(&decl) {
                eprintln!(
                    "derive from IR skipped: {decl}: {}",
                    if other_gen.contains(&decl) {
                        "generated elsewhere"
                    } else {
                        "no environment record"
                    }
                );
            }
            continue;
        }
        let Some(module) = aux.clone().or_else(|| tdb.module_of(&decl)) else {
            continue;
        };
        if ["Init", "Std"]
            .iter()
            .any(|l| module == *l || module.starts_with(&format!("{l}.")))
        {
            continue;
        }
        let Some(c) = owners
            .get(&module)
            .cloned()
            .or_else(|| in_share(&module).then(|| "slean-data".to_string()))
        else {
            continue;
        };
        let Some(c) = derived_crates.iter().map(|s| s.as_str()).find(|d| *d == c) else {
            continue;
        };
        // Functions only: a nullary default is a constant, FR46's (derived-left-out.txt).
        let in_module = || {
            module_ir(&module).and_then(|ir| {
                ir.decls
                    .iter()
                    .find(|d| matches!(d, slean_ir::types::Decl::Fdecl { name, .. } if name.to_string_escaped(false) == decl))
                    .cloned()
            })
        };
        let Some(d) = lookup(&slean_ir::name::Name::parse_escaped(&decl)).or_else(in_module) else {
            continue;
        };
        let nullary =
            matches!(&d, slean_ir::types::Decl::Fdecl { params, .. } if params.is_empty());
        // A derived instance object (a closure over its method, or a structure of them): a
        // global built once from its IR (spec 002 FR17's alias statics).
        if nullary && why == "a derived instance object" {
            let names = fn_names.entry(c.to_string()).or_default();
            let mut f = snake_of(&decl);
            let base = f.clone();
            let mut k = 1;
            while names.contains(&f) {
                f = format!("{base}_{k}");
                k += 1;
            }
            let l = lams.entry(c.to_string()).or_insert_with(|| {
                lean_abi_gen::derive_lams::Lams::new(&lookup, &is_constant)
                    .with_ctor_sizes(&ctor_sizes)
            });
            match l.constant_fn(&slean_ir::name::Name::parse_escaped(&decl), &f) {
                Ok(src) => {
                    callees.insert(
                        decl.clone(),
                        (
                            c.to_string(),
                            f.clone(),
                            l.called_now
                                .iter()
                                .map(|n| n.to_string_escaped(false))
                                .collect(),
                        ),
                    );
                    derived_text(&mut code, c, &derived_module(tdb, &decl)).push_str(&src);
                    entries
                        .get_mut(c)
                        .expect("a derived crate")
                        .push(format!("{decl} = derived::{f}"));
                    globals.insert(format!("{decl} = derived::{f}"));
                    names.insert(f);
                }
                Err(why) => {
                    if debug {
                        eprintln!("derive from IR left compiled: {why}");
                    }
                }
            }
            continue;
        }
        if nullary {
            continue;
        }
        // `T.ctorElim` and the constructor `ctor`'s `T.ctor.elim` are both `t_ctor_elim`:
        // numbered apart.
        let names = fn_names.entry(c.to_string()).or_default();
        let mut f = snake_of(&decl);
        let base = f.clone();
        let mut k = 1;
        while names.contains(&f) {
            f = format!("{base}_{k}");
            k += 1;
        }
        let l = lams.entry(c.to_string()).or_insert_with(|| {
            lean_abi_gen::derive_lams::Lams::new(&lookup, &is_constant).with_ctor_sizes(&ctor_sizes)
        });
        // A declaration with a type and a world parameter (a monadic one): its typed glue would
        // want a monad handle, so its entry takes the IR signature's glue (`(ir)`), returning the
        // `EST.Out` object as the C symbol does.
        let ir_glue = matches!(&d, slean_ir::types::Decl::Fdecl { name, params, .. }
            if is_constant(name) && params.iter().any(|p| p.ty == slean_ir::types::IrType::Void));
        l.bool_ret = !ir_glue && tdb.returns_bool(&decl);
        let r = l.lambda_fn(&d, &f, true);
        l.bool_ret = false;
        match r {
            Ok(src) => {
                // A body calling its own `_redArg` through its symbol: when that `_redArg` gets
                // no entry of its own, the glue's `red_arg` export of this entry answers the
                // symbol with this very function, a loop; checked once every entry is known.
                let red = slean_ir::name::Name::parse_escaped(&format!("{decl}._redArg"));
                let words: Vec<String> = red
                    .mangle("l_")
                    .to_ascii_lowercase()
                    .split('_')
                    .filter(|w| !w.is_empty())
                    .map(str::to_string)
                    .collect();
                if src.contains(&format!("call_{}(", words.join("_"))) {
                    own_red_arg.push((c.to_string(), decl.clone(), f.clone()));
                }
                // spec 016 FR63: a regular eliminator whose translation inlined its `_redArg` is
                // written as one `lean_types::lean_elim!` invocation instead: the same function,
                // its `case` as its layout (the entries and callees stay the translation's).
                let src = if why == "an eliminator"
                    && !ir_glue
                    && !src.contains(&format!("call_{}(", words.join("_")))
                    && let Some((m, _)) = lean_abi_gen::derive_lams::elim_macro(&d, &f, &lookup)
                {
                    m
                } else {
                    src
                };
                callees.insert(
                    decl.clone(),
                    (
                        c.to_string(),
                        f.clone(),
                        l.called_now
                            .iter()
                            .map(|n| n.to_string_escaped(false))
                            .collect(),
                    ),
                );
                derived_text(&mut code, c, &derived_module(tdb, &decl)).push_str(&src);
                entries.get_mut(c).expect("a derived crate").push(format!(
                    "{decl} = derived::{f}{}",
                    if ir_glue { " (ir)" } else { "" }
                ));
                names.insert(f);
            }
            Err(why) => {
                if std::env::var_os("SLEAN_DERIVE_DEBUG").is_some() {
                    eprintln!("derive from IR left compiled: {why}");
                }
            }
        }
    }
    for (c, decl, f) in own_red_arg {
        let red_decl = format!("{decl}._redArg");
        let red = format!("{red_decl} = ");
        if entries[c.as_str()].iter().any(|e| e.starts_with(&red)) {
            continue;
        }
        // The `_redArg` written now from its IR, or else the entry stays compiled too.
        let found = aux_module
            .get(&red_decl)
            .and_then(|m| module_ir(m))
            .and_then(|ir| {
                ir.decls
                    .iter()
                    .find(|d| matches!(d, slean_ir::types::Decl::Fdecl { name, params, .. } if !params.is_empty() && name.to_string_escaped(false) == red_decl))
                    .cloned()
            });
        let names = fn_names.entry(c.clone()).or_default();
        let mut g = snake_of(&red_decl);
        let base = g.clone();
        let mut k = 1;
        while names.contains(&g) {
            g = format!("{base}_{k}");
            k += 1;
        }
        let l = lams.entry(c.clone()).or_insert_with(|| {
            lean_abi_gen::derive_lams::Lams::new(&lookup, &is_constant).with_ctor_sizes(&ctor_sizes)
        });
        match found.map(|d| l.lambda_fn(&d, &g, true)) {
            Some(Ok(src)) => {
                callees.insert(
                    red_decl.clone(),
                    (
                        c.clone(),
                        g.clone(),
                        l.called_now
                            .iter()
                            .map(|n| n.to_string_escaped(false))
                            .collect(),
                    ),
                );
                derived_text(&mut code, c.as_str(), &derived_module(tdb, &red_decl)).push_str(&src);
                entries
                    .get_mut(c.as_str())
                    .expect("a derived crate")
                    .push(format!("{red_decl} = derived::{g}"));
                names.insert(g);
            }
            _ => {
                entries
                    .get_mut(c.as_str())
                    .expect("a derived crate")
                    .retain(|e| *e != format!("{decl} = derived::{f}"));
                if debug {
                    eprintln!(
                        "derive from IR left compiled: {decl}: its own _redArg stays compiled"
                    );
                }
            }
        }
    }
    // The compiler-made functions the written ones call (a specialization like
    // `Array.isEqvAux._at_….spec_5._redArg`, a lambda, a `_redArg`) need a provider in the
    // all-Rust link too: each one in an owner module is written from its IR in turn, until
    // nothing new is called; an entry whose callee still has none stays compiled.
    // A compiler-made declaration's module: where a pass above found it, else the module of the
    // declaration it was made in (FR38's `made_in`, a hygienic name's `_@` module), as `lookup`
    // resolves it; `None` when nothing names one.
    let module_for = |s: &str| -> Option<String> {
        if let Some(m) = aux_module.get(s) {
            return Some(m.clone());
        }
        let full = slean_ir::name::Name::parse_escaped(s).to_string();
        if let Some((_, rest)) = full.split_once("._@.") {
            let m = rest
                .split('.')
                .take_while(|c| !c.bytes().all(|b| b.is_ascii_digit()))
                .collect::<Vec<_>>()
                .join(".");
            if module_ir(&m).is_some() {
                return Some(m);
            }
        }
        let mut base = made_in(&full).0;
        loop {
            if let Some(m) = tdb.module_of(base) {
                return Some(m);
            }
            base = base.rsplit_once('.')?.0;
        }
    };
    let in_init_or_std = |m: &str| {
        ["Init", "Std"]
            .iter()
            .any(|l| m == *l || m.starts_with(&format!("{l}.")))
    };
    let provided = |s: &str, entries: &std::collections::BTreeMap<&str, Vec<String>>| {
        // A boxed form is its declaration's port's glue.
        let s = s.strip_suffix("._boxed").unwrap_or(s);
        let key = format!("{s} = ");
        emitted.contains(s)
            || hand_ported.contains(s)
            || other_gen.contains(s)
            || entries.values().flatten().any(|e| e.starts_with(&key))
            // A typed port's glue exports its `_redArg` form too; a compiler-made declaration's
            // (IR-signature glue) does not, so its `_redArg` needs an entry of its own.
            || s.strip_suffix("._redArg").is_some_and(|b| {
                let key = format!("{b} = ");
                tdb.record(&slean_ir::name::Name::parse_escaped(b).to_string())
                    .is_some()
                    && (hand_ported.contains(b)
                        || entries.values().flatten().any(|e| e.starts_with(&key)))
            })
            // Init's and Std's compiled code stays (a declaration of any other module, owner or
            // not, needs a provider).
            || module_for(s).is_some_and(|m| in_init_or_std(&m))
    };
    for _round in 0..8 {
        // Each callee with the crate of its first caller (where it goes when its module has no
        // crate of its own).
        let mut todo: std::collections::BTreeMap<String, String> = Default::default();
        for (caller, _, cs) in callees.values() {
            for s in cs {
                // A boxed form comes with its declaration's entry.
                let s = s.strip_suffix("._boxed").unwrap_or(s).to_string();
                if !seen.contains(&s) && !provided(&s, &entries) {
                    todo.entry(s).or_insert_with(|| caller.clone());
                }
            }
        }
        if todo.is_empty() {
            break;
        }
        for (s, caller) in todo {
            seen.insert(s.clone());
            let Some(module) = module_for(&s) else {
                continue;
            };
            let c = owners
                .get(&module)
                .cloned()
                .or_else(|| in_share(&module).then(|| "slean-data".to_string()))
                .unwrap_or(caller);
            let Some(c) = derived_crates.iter().find(|d| **d == c).cloned() else {
                continue;
            };
            let found = module_ir(&module).and_then(|ir| {
                ir.decls
                    .iter()
                    .find(|d| matches!(d, slean_ir::types::Decl::Fdecl { name, params, .. } if !params.is_empty() && name.to_string_escaped(false) == s))
                    .cloned()
            });
            let Some(d) = found else {
                continue;
            };
            let names = fn_names.entry(c.clone()).or_default();
            let mut g = snake_of(&s);
            let base = g.clone();
            let mut k = 1;
            while names.contains(&g) {
                g = format!("{base}_{k}");
                k += 1;
            }
            let l = lams.entry(c.clone()).or_insert_with(|| {
                lean_abi_gen::derive_lams::Lams::new(&lookup, &is_constant)
                    .with_ctor_sizes(&ctor_sizes)
            });
            match l.lambda_fn(&d, &g, true) {
                Ok(src) => {
                    callees.insert(
                        s.clone(),
                        (
                            c.clone(),
                            g.clone(),
                            l.called_now
                                .iter()
                                .map(|n| n.to_string_escaped(false))
                                .collect(),
                        ),
                    );
                    derived_text(&mut code, c.as_str(), &module).push_str(&src);
                    entries
                        .get_mut(c.as_str())
                        .expect("a derived crate")
                        .push(format!("{s} = derived::{g}"));
                    names.insert(g);
                }
                Err(why) => {
                    if debug {
                        eprintln!("derive from IR left compiled: a callee: {why}");
                    }
                }
            }
        }
    }
    // The guard: drop entries calling a function nothing provides, until none does.
    if let Ok(t) = std::env::var("SLEAN_DERIVE_TRACE") {
        for (decl, (c, f, cs)) in &callees {
            if decl.contains(&t) || cs.iter().any(|s| s.contains(&t)) {
                eprintln!(
                    "trace: {decl} [{c}::{f}] calls {:?}",
                    cs.iter()
                        .map(|s| (s.clone(), provided(s, &entries), seen.contains(s)))
                        .collect::<Vec<_>>()
                );
            }
        }
    }
    loop {
        let mut dropped = false;
        let keys: Vec<String> = callees.keys().cloned().collect();
        for decl in keys {
            let (c, f, cs) = callees[&decl].clone();
            let base = format!("{decl} = derived::{f}");
            let ir = format!("{base} (ir)");
            let Some(line) = entries[c.as_str()]
                .iter()
                .find(|e| **e == base || **e == ir)
                .cloned()
            else {
                continue;
            };
            if let Some(s) = cs.iter().find(|s| !provided(s, &entries)) {
                entries
                    .get_mut(c.as_str())
                    .expect("a derived crate")
                    .retain(|e| *e != line);
                globals.remove(&line);
                // Its code goes too: a function nothing exports still names its callees' symbols.
                // In whichever module file holds it.
                for text in code
                    .get_mut(c.as_str())
                    .into_iter()
                    .flat_map(|m| m.values_mut())
                {
                    remove_fn(text, &f);
                }
                dropped = true;
                if debug {
                    eprintln!(
                        "derive from IR left compiled: {decl}: calls {s}, which nothing provides"
                    );
                }
            }
        }
        if !dropped {
            break;
        }
    }
    // spec 016 FR64: a compiler-made function written above (a `_redArg` form, an `_at_`
    // specialization) that nothing in the all-Rust link calls goes, entry and code: no kept
    // written function's callee, no symbol slean's Rust names outside the derived functions and
    // the export blocks (an `import!`, a `global!`, a string), no symbol downstream compiled code
    // calls (porting/downstream-refs.tsv). Its IR stays in its module's .olean, which interpreted
    // code calling it runs. Lambdas stay: an image's serialized closure finds its function by
    // symbol.
    {
        let named = derived_free_references(std::path::Path::new("crates"));
        let downstream: std::collections::BTreeSet<String> =
            downstream_refs(std::path::Path::new("porting/downstream-refs.tsv"))?
                .into_values()
                .flatten()
                .collect();
        let needed = |sym: &str| {
            let boxed = format!("{sym}___boxed");
            named.contains(sym)
                || named.contains(&boxed)
                || downstream.contains(sym)
                || downstream.contains(&boxed)
        };
        let mut decls: Vec<String> = callees.keys().cloned().collect();
        decls.sort();
        loop {
            let line_of = |entries: &std::collections::BTreeMap<&str, Vec<String>>,
                           decl: &str,
                           c: &str,
                           f: &str| {
                let base = format!("{decl} = derived::{f}");
                let ir = format!("{base} (ir)");
                entries[c]
                    .iter()
                    .find(|e| **e == base || **e == ir)
                    .cloned()
            };
            let called: std::collections::BTreeSet<String> = decls
                .iter()
                .filter(|d| {
                    let (c, f, _) = &callees[d.as_str()];
                    line_of(&entries, d, c, f).is_some()
                })
                .flat_map(|d| callees[d.as_str()].2.iter())
                .map(|s| s.strip_suffix("._boxed").unwrap_or(s).to_string())
                .collect();
            let mut dropped = false;
            for decl in &decls {
                let (c, f, _) = callees[decl.as_str()].clone();
                let sym = slean_ir::name::Name::parse_escaped(decl).mangle("l_");
                if !lean_abi_gen::calls::constants::compiler_made(&sym)
                    || sym.contains("___lam__")
                    || called.contains(decl)
                    || needed(&sym)
                {
                    continue;
                }
                let Some(line) = line_of(&entries, decl, &c, &f) else {
                    continue;
                };
                entries
                    .get_mut(c.as_str())
                    .expect("a derived crate")
                    .retain(|e| *e != line);
                globals.remove(&line);
                for text in code
                    .get_mut(c.as_str())
                    .into_iter()
                    .flat_map(|m| m.values_mut())
                {
                    remove_fn(text, &f);
                }
                dropped = true;
                if debug {
                    eprintln!("derive from IR dropped: {decl}: nothing calls it");
                }
            }
            if !dropped {
                break;
            }
        }
    }
    // `deriving RpcEncodable` (spec 002 FR17, lean_abi_gen::derive_rpc): the instance's `enc`
    // (`α → StateM RpcObjectStore Json`) and `dec` (`Json → ExceptT String (ReaderT RpcObjectStore
    // Id) α`) over lean-derive's impl and slean-server's RPC runtime; the instance object is FR46's.
    for (name, path, class, _) in &rows {
        if *class != "RpcEncodable" {
            continue;
        }
        let Some(fns) = tdb.rpc_fns.get(name) else {
            continue;
        };
        let module = tdb.module_of(&fns.enc).unwrap_or_default();
        if hand_ported.contains(&fns.enc) || hand_ported.contains(&fns.dec) {
            skipped.push(format!("{} (hand-ported)", fns.enc));
            continue;
        }
        let Some(c) = owners
            .get(&module)
            .and_then(|o| derived_crates.iter().map(|s| s.as_str()).find(|c| c == o))
        else {
            skipped.push(format!("{} (no crate defines {module} yet)", fns.enc));
            continue;
        };
        let rt = if c == "slean-server" {
            "crate::derive_rpc_rt::Rt"
        } else {
            "slean_server::derive_rpc_rt::Rt"
        };
        let ty = format!("lean_types::{path}");
        let store = "lean_types::lean::server::rpc::basic::RpcObjectStore";
        // The glue passes each parameter typed, borrowed per its IR flag.
        let param = |b: &[bool], i: usize, t: &str| {
            if b.get(i).copied().unwrap_or(false) {
                format!("&{t}")
            } else {
                t.to_string()
            }
        };
        let json = "lean_types::lean::data::json::basic::Json";
        let borrowed = |b: &[bool], i: usize| b.get(i).copied().unwrap_or(false);
        // A macro-scoped name's empty words dropped (snake case).
        let clean = |s: String| {
            s.split('_')
                .enumerate()
                .filter(|(i, w)| *i == 0 || !w.is_empty())
                .map(|(_, w)| w)
                .collect::<Vec<_>>()
                .join("_")
        };
        let fe = clean(snake_decl(&fns.enc));
        let (pa, ps) = (
            param(&fns.enc_borrow, 0, &ty),
            param(&fns.enc_borrow, 1, store),
        );
        let a_ref = if borrowed(&fns.enc_borrow, 0) {
            "a"
        } else {
            "&a"
        };
        let st_own = if borrowed(&fns.enc_borrow, 1) {
            "st.clone()"
        } else {
            "st"
        };
        derived_text(&mut code, c, &derived_module(tdb, &fns.enc)).push_str(&format!(
            "/// `{enc}`: the derived `RpcEncodable {name}`'s `enc`.\npub fn {fe}(a: {pa}, st: {ps}) -> lean_obj::Obj {{\n    let mut st: {store} = {st_own};\n    let j = <{ty} as lean_types::derive_rpc::RpcEncodable>::rpc_encode::<{rt}>({a_ref}, &mut st);\n    lean_obj::Obj::new_ctor(0, [lean_obj::Value::into_obj(j), lean_obj::Value::into_obj(st)], 0).finish()\n}}\n",
            enc = fns.enc
        ));
        let fd = clean(snake_decl(&fns.dec));
        let (pj, ps) = (
            param(&fns.dec_borrow, 0, json),
            param(&fns.dec_borrow, 1, store),
        );
        let j_ref = if borrowed(&fns.dec_borrow, 0) {
            "j"
        } else {
            "&j"
        };
        let st_ref = if borrowed(&fns.dec_borrow, 1) {
            "st"
        } else {
            "&st"
        };
        derived_text(&mut code, c, &derived_module(tdb, &fns.dec)).push_str(&format!(
            "/// `{dec}`: the derived `RpcEncodable {name}`'s `dec`.\npub fn {fd}(j: {pj}, st: {ps}) -> lean_obj::Obj {{\n    let r = <{ty} as lean_types::derive_rpc::RpcEncodable>::rpc_decode::<{rt}>({j_ref}, {st_ref});\n    lean_obj::Value::into_obj(except(r))\n}}\n",
            dec = fns.dec
        ));
        let es = entries.get_mut(c).expect("a derived crate");
        es.push(format!("{} = derived::{fe}", fns.enc));
        es.push(format!("{} = derived::{fd}", fns.dec));
    }
    // spec 002 FR17: each crate with its own derive runtime answers `ReprRt::inst` with the
    // globals of the instance objects its derived `Repr`s take for fields: the Rust value of each
    // one's entry in its ports.txt (a generated constant's or a derived object's, pending or not).
    for (c, rt) in &runtime {
        if *rt != "crate" {
            continue;
        }
        let ports = std::fs::read_to_string(format!("crates/{c}/ports.txt")).unwrap_or_default();
        let value = |decl: &str| {
            ports.lines().find_map(|l| {
                let l = l
                    .strip_prefix("# pending (")
                    .and_then(|r| r.split_once("): "))
                    .map_or(l, |(_, r)| r);
                let (d, p) = l.split_once(" = ")?;
                (d.trim() == decl).then(|| p.split_whitespace().next().unwrap_or("").to_string())
            })
        };
        let mut arms = String::new();
        for d in repr_insts.get(c).into_iter().flatten() {
            // An instance applied to literals (`Std.Time.Second.instReprOrdinal true`, `Bounded.instRepr
            // int:1 int:365`: `TypeDb::repr_type_insts`): its port called with them, a number borrowed.
            let (decl, args) = d.split_once(' ').unwrap_or((d.as_str(), ""));
            let args = args
                .split_whitespace()
                .map(|a| match a.split_once(':') {
                    Some(("int", n)) => format!("&lean_obj::Int::from_i64({n})"),
                    Some(("nat", n)) => format!("&lean_obj::Nat::from_u64({n})"),
                    _ => a.to_string(),
                })
                .collect::<Vec<_>>()
                .join(", ");
            match value(decl) {
                Some(p) => arms.push_str(&format!(
                    "        \"{d}\" => lean_obj::Value::into_obj(crate::{p}({args})),\n"
                )),
                None => eprintln!(
                    "abi-gen --safe: {c}: the instance object {d} has no global yet (its constant is generated by `abi-gen --exports --constants`; run gen-check again)"
                ),
            }
        }
        derived_text(&mut code, c, "").push_str(&format!(
            "/// spec 002 FR17: the instance objects this crate's derived `Repr`s take for fields (`ReprRt::inst`).\npub fn repr_inst(decl: &str) -> lean_obj::Obj {{\n    match decl {{\n{arms}        _ => panic!(\"no instance object {{decl}} (abi-gen --safe)\"),\n    }}\n}}\n"
        ));
    }
    // The statics are crate-level (mod.rs): kept by what all of the crate's module files read.
    for (c, l) in &lams {
        if let Some(files) = code.get_mut(c.as_str()) {
            let all: String = files.values().map(String::as_str).collect();
            let block = l.statics_block_for(&all);
            files.entry(String::new()).or_default().push_str(&block);
        }
    }
    if is_default {
        for c in &derived_crates {
            let path = PathBuf::from(format!("crates/{c}/derived-left-out.txt"));
            match left_out.get_mut(c) {
                Some(names) => {
                    names.sort();
                    names.dedup();
                    let text = format!(
                        "# Generated by `cargo xtask abi-gen --safe`; do not edit. Derived `Inhabited` defaults whose\n# kernel values have no Rust translation (closures, recursors, platform paths), and their\n# instance objects (spec 002 FR17): spec 016 FR46 generates them from their IR, closures over\n# the lambdas lean-derive writes.\n{}\n",
                        names.join("\n")
                    );
                    std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
                }
                None => {
                    if path.exists() {
                        std::fs::remove_file(&path)
                            .map_err(|e| format!("{}: {e}", path.display()))?;
                    }
                }
            }
        }
    }
    for text in code.values_mut().flat_map(|m| m.values_mut()) {
        for (f, extra) in &extra_params {
            let gens: Vec<String> = (0..*extra).map(|i| format!("P{i}")).collect();
            let params: String = (0..*extra).map(|i| format!("_p{i}: P{i}, ")).collect();
            *text = text.replacen(
                &format!("pub fn {f}("),
                &format!("pub fn {f}<{}>({params}", gens.join(", ")),
                1,
            );
        }
    }
    if !is_default {
        let derived_dir = abi_out_dir(minor).join("derived");
        std::fs::create_dir_all(&derived_dir)
            .map_err(|e| format!("{}: {e}", derived_dir.display()))?;
        for c in derived_crates.iter().map(|s| s.as_str()) {
            let out = derived_dir.join(format!("{c}.rs"));
            // Leaf files included via `slean_version::abi_non_default_leaf_mod!` cannot carry
            // inner `//!` doc comments.
            let body = derived_single_file(runtime[c], &code[c]);
            std::fs::write(&out, strip_inner_doc_comments(&body))
                .map_err(|e| format!("{}: {e}", out.display()))?;
            let entries_out = derived_dir.join(format!("{c}.entries.txt"));
            std::fs::write(&entries_out, entries[c].join("\n") + "\n")
                .map_err(|e| format!("{}: {e}", entries_out.display()))?;
            eprintln!(
                "abi-gen --safe ({}): {} derived instance functions -> {}",
                minor.minor_str(),
                entries[c].len(),
                out.display()
            );
        }
        return Ok(());
    }
    // spec 016 FR22: a module whose computed constants all have Rust (a derived entry, a hand
    // port, a generated constant) interprets nothing at init, so its derived globals are not held
    // for init!'s sake (Grind.Arith.Types: `instInhabitedState` and its `default` are all of it).
    let is_provided = |s: &str| {
        let key = format!("{s} = ");
        emitted.contains(s)
            || hand_ported.contains(s)
            || other_gen.contains(s)
            || entries.values().flatten().any(|e| e.starts_with(&key))
    };
    let mut no_init_interp: std::collections::HashSet<String> = Default::default();
    for e in &globals {
        let decl = e.split(" = ").next().unwrap_or_default();
        let Some(module) = aux_module
            .get(decl)
            .cloned()
            .or_else(|| tdb.module_of(decl))
        else {
            continue;
        };
        let Some(ir) = module_ir(&module) else {
            continue;
        };
        // The constants init! would compute are those the module's initializer computes (its
        // schedule's constant steps, FR46's `must`), not every nullary declaration: a closed term
        // or static datum is never interpreted at init, and counting one held the module's derived
        // globals while its generated constants waited on them in turn (Init.Core).
        let constants: Vec<String> =
            match lean_abi_gen::calls::init_schedule(&[lib.to_path_buf()], &module) {
                Ok(steps) => init_computed_constants(steps),
                Err(_) => ir
                    .decls
                    .iter()
                    .filter_map(|d| match d {
                        slean_ir::types::Decl::Fdecl { name, params, .. } if params.is_empty() => {
                            Some(name.to_string_escaped(false))
                        }
                        _ => None,
                    })
                    .collect(),
            };
        if !interprets_at_init(&constants, &is_provided) {
            no_init_interp.insert(e.clone());
        }
    }
    for c in derived_crates.iter().map(|s| s.as_str()) {
        // spec 016 FR67: an attributed crate's section is its derived functions' attributes, each
        // keeping the ABI arguments it had.
        let crate_dir = PathBuf::from(format!("crates/{c}"));
        let old_source = if minor.is_default() && crate::lean_export::is_attributed(&crate_dir) {
            Some(crate::lean_export::scan(&crate_dir)?)
        } else {
            None
        };
        write_derived(std::path::Path::new("crates"), c, runtime[c], &code[c])?;
        let ports = PathBuf::from(format!("crates/{c}/ports.txt"));
        let text = ports_text.get(c).cloned().unwrap_or_default();
        // The section is replaced in place; what follows it (another generator's section) stays.
        // An existing section keeps the text around it byte for byte (a merge of the hand part
        // must not read as drift); a new one goes after a blank line.
        let (head, old, tail) = match text.split_once(BEGIN) {
            Some((h, rest)) => {
                let (old, tail) = rest.split_once(END).unwrap_or((rest, ""));
                (
                    h.to_string(),
                    old.to_string(),
                    tail.trim_start_matches('\n').to_string(),
                )
            }
            None => (
                format!("{}\n\n", text.trim_end()),
                String::new(),
                String::new(),
            ),
        };
        let active: std::collections::HashSet<&str> = old
            .lines()
            .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
            .collect();
        // An entry switched off for a reason of its own (`# pending (perf: …): <entry>`, the 2%
        // rule) keeps that line; only the generator's own pending reasons are rewritten.
        let kept: std::collections::HashMap<&str, &str> = old
            .lines()
            .filter(|l| !l.starts_with(PENDING) && !l.starts_with(PENDING_GLOBAL))
            .filter_map(|l| {
                let rest = l.strip_prefix("# pending (")?;
                let (_, entry) = rest.split_once("): ")?;
                Some((entry, l))
            })
            .collect();
        let mut section = format!("{head}{BEGIN}\n");
        // A migrated module's line is always on: the derive always exports (a pending line would
        // define its symbols twice; the port-list reader rejects one, spec 016 FR69).
        for line in derived_lines.get(c).into_iter().flat_map(|m| m.keys()) {
            section.push_str(&format!("{line}\n"));
        }
        for e in &entries[c] {
            if active.contains(e.as_str()) {
                section.push_str(&format!("{e}\n"));
            } else if let Some(l) = kept.get(e.as_str()) {
                section.push_str(&format!("{l}\n"));
            } else {
                let p = if globals.contains(e.as_str()) && !no_init_interp.contains(e.as_str()) {
                    PENDING_GLOBAL
                } else {
                    PENDING
                };
                section.push_str(&format!("{p}{e}\n"));
            }
        }
        section.push_str(&format!("{END}\n"));
        if !tail.is_empty() {
            section.push('\n');
            section.push_str(&tail);
        }
        match &old_source {
            Some(old) => crate::lean_export::write_section(&crate_dir, &section, BEGIN, END, old)?,
            None => {
                std::fs::write(&ports, section).map_err(|e| format!("{}: {e}", ports.display()))?
            }
        }
        eprintln!(
            "abi-gen --safe: {} derived instance functions exported from {c}",
            entries[c].len()
        );
    }
    if !skipped.is_empty() {
        eprintln!(
            "abi-gen --safe: {} derived instance functions left out (Init and Std modules, hand-ported, or in a crate without a derived module): {}",
            skipped.len(),
            skipped.join(", ")
        );
    }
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

/// Hash/Eq from derived instances (spec 026 FR8): for every non-generic emitted type `N` whose
/// module compiles `<ns>.instHashable<L>.hash` and `<ns>.instBEq<L>.beq` (what `deriving
/// Hashable, BEq` names them), a `HashEq` impl in the type's module: lean-derive's `Hashable`
/// and `BEq` when Lean derives both, else calling the instances through lean-glue, whose imports
/// are slots (spec 016 FR26): the port that exports an instance registers its Rust function, called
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
            let ir = lean_abi_gen::calls::module_ir(&search, &ind.module)?;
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
        // spec 026 FR8: Lean derives both instances (the kind marker carries lean-derive's `BEq`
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
                "/// `Hash`/`Eq` of [`{rust}`] from Lean's derived instances, lean-derive's (spec 026 FR8).\nimpl lean_obj::HashEq for kinds::{rust} {{\n    fn lean_hash(o: &lean_obj::Obj) -> u64 {{\n        crate::derive::Hashable::hash(<{rust} as lean_obj::Value>::cast_ref(o))\n    }}\n    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {{\n        crate::derive::BEq::beq(\n            <{rust} as lean_obj::Value>::cast_ref(a),\n            <{rust} as lean_obj::Value>::cast_ref(b),\n        )\n    }}\n}}\n\n"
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
            "/// `Hash`/`Eq` of [`{rust}`] from Lean's instances (spec 026 FR8).\nimpl lean_obj::HashEq for kinds::{rust} {{\n    fn lean_hash(o: &lean_obj::Obj) -> u64 {{\n        lean_glue::instances::{hsym}({})\n    }}\n    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {{\n        lean_glue::instances::{bsym}({}, {})\n    }}\n}}\n\n",
            pass(hp[0].borrow, "o"),
            pass(bp[0].borrow, "a"),
            pass(bp[1].borrow, "b")
        ));
    }
    Ok(glue)
}

/// spec 016 FR52: the C symbols of the declarations a crate's ports.txt records unreferenced
/// (`# unreferenced (…): NAME`, spec 040 FR33).
fn unreferenced_symbols(ports: &str) -> std::collections::HashSet<String> {
    ports
        .lines()
        .map(str::trim)
        .filter_map(|l| {
            let (_, name) = l.strip_prefix("# unreferenced (")?.split_once("): ")?;
            Some(crate::refscan::c_symbol(name.trim()))
        })
        .collect()
}

/// spec 016 FR46: the declarations a crate's `derived-left-out.txt` lists (one Lean name per
/// line, `#` comments): derived defaults lean-derive leaves to the constants generator.
fn derived_left_out(text: &str) -> Vec<slean_ir::name::Name> {
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(slean_ir::name::Name::parse_escaped)
        .collect()
}

/// spec 016 FR52: whether forward `sym` is a declaration recorded unreferenced, or its boxed or
/// `_redArg` form: nothing calls the original, and the IR interpreter compiles a declaration with
/// no native symbol from its IR.
fn dead_forward(sym: &str, dead: &std::collections::HashSet<String>) -> bool {
    let s = sym.strip_suffix("___boxed").unwrap_or(sym);
    let s = s.strip_suffix("___redArg").unwrap_or(s);
    dead.contains(s)
}
/// spec 002 FR17: each derived crate's code by Lean module (its `src/gen/derived/` files); the
/// module `""` is crate-level code, in the directory's mod.rs.
type DerivedCode<'a> =
    std::collections::BTreeMap<&'a str, std::collections::BTreeMap<String, String>>;

/// The text of crate `c`'s derived file for Lean module `module`.
fn derived_text<'a>(code: &'a mut DerivedCode<'_>, c: &str, module: &str) -> &'a mut String {
    code.get_mut(c)
        .expect("a derived crate")
        .entry(module.to_string())
        .or_default()
}

/// The Lean module whose derived file holds `decl`'s function: the declaration's module, else its
/// nearest prefix's (an auxiliary declaration's parent), else `""` (crate-level).
fn derived_module(tdb: &TypeDb, decl: &str) -> String {
    let mut d = decl;
    loop {
        if let Some(m) = tdb.module_of(d) {
            return m;
        }
        match d.rsplit_once('.') {
            Some((p, _)) => d = p,
            None => return String::new(),
        }
    }
}

/// A Lean module's derived file and Rust module name: `Lean.Meta.Basic` is `lean_meta_basic`.
fn derived_file_name(module: &str) -> String {
    module
        .chars()
        .map(|ch| {
            if ch.is_ascii_alphanumeric() {
                ch.to_ascii_lowercase()
            } else {
                '_'
            }
        })
        .collect()
}

/// Crate `c`'s derived code as one file (the layout before the per-module split): the header, every
/// module's code, then the crate-level code. spec 036's non-default Lean versions write it as a
/// leaf file under target/lean-abi/.
fn derived_single_file(rt: &str, files: &std::collections::BTreeMap<String, String>) -> String {
    let mut s = format!(
        "// Generated by `cargo xtask abi-gen --safe`; do not edit.\n//! The exported functions of Lean's derived instances in this crate's modules (spec 002\n//! FR17): lean-derive's impls on lean-types over slean-data's JSON runtime.\n\n#[allow(unused_imports)]\nuse {rt}::derive_rt::{{Rt, except}};\n#[allow(unused_imports)]\nuse lean_types::derive::{{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson}};\n"
    );
    for (_, text) in files.iter().filter(|(m, _)| !m.is_empty()) {
        s.push_str(text);
    }
    s.push_str(files.get("").map(String::as_str).unwrap_or_default());
    s
}

/// spec 002 FR17: writes crate `c`'s derived code as `src/gen/derived/<module>.rs`, one file per Lean
/// module, under `src/gen/derived/mod.rs`, which declares and re-exports them (`derived::f` paths
/// stay) and holds the crate-level code. A module's edits recompile its file alone (a 90,000-line
/// file recompiled whole). The old `src/gen/derived.rs` and stale module files go.
fn write_derived(
    crates: &std::path::Path,
    c: &str,
    rt: &str,
    files: &std::collections::BTreeMap<String, String>,
) -> Result<(), String> {
    let io = |p: &std::path::Path, e: std::io::Error| format!("{}: {e}", p.display());
    let old = crates.join(format!("{c}/src/gen/derived.rs"));
    if old.exists() {
        std::fs::remove_file(&old).map_err(|e| io(&old, e))?;
    }
    let dir = crates.join(format!("{c}/src/gen/derived"));
    if dir.exists() {
        std::fs::remove_dir_all(&dir).map_err(|e| io(&dir, e))?;
    }
    std::fs::create_dir_all(&dir).map_err(|e| io(&dir, e))?;
    let uses = format!(
        "#[allow(unused_imports)]\nuse {rt}::derive_rt::{{Rt, except}};\n#[allow(unused_imports)]\nuse lean_types::derive::{{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson}};\n"
    );
    let mut mods = String::new();
    let mut names: std::collections::BTreeMap<String, &str> = Default::default();
    for (module, text) in files.iter().filter(|(m, _)| !m.is_empty()) {
        let f = derived_file_name(module);
        if let Some(other) = names.insert(f.clone(), module) {
            return Err(format!(
                "abi-gen --safe: {c}: modules {other} and {module} both name derived/{f}.rs"
            ));
        }
        mods.push_str(&format!("mod {f};\npub use {f}::*;\n"));
        let p = dir.join(format!("{f}.rs"));
        let text = compact_items(text);
        let body = format!(
            "// Generated by `cargo xtask abi-gen --safe`; do not edit.\n//! The exported functions of `{module}`'s derived instances (spec 002 FR17).\n\n#[allow(unused_imports)]\nuse super::*;\n{uses}{text}"
        );
        std::fs::write(&p, body).map_err(|e| io(&p, e))?;
    }
    let p = dir.join("mod.rs");
    let rest = compact_items(files.get("").map(String::as_str).unwrap_or_default());
    let body = format!(
        "// Generated by `cargo xtask abi-gen --safe`; do not edit.\n//! The exported functions of Lean's derived instances in this crate's modules (spec 002\n//! FR17): lean-derive's impls on lean-types over slean-data's JSON runtime, one file per Lean\n//! module.\n\n{uses}{mods}{rest}"
    );
    std::fs::write(&p, body).map_err(|e| io(&p, e))
}

/// spec 016 FR65: a derived file's items inside one `lean_types::lean_items!` invocation, as the
/// generator lays them out (one statement a line, broken past 120 columns): rustfmt leaves a
/// macro invocation as written, and the macro expands to the items unchanged.
fn compact_items(text: &str) -> String {
    if text.trim().is_empty() {
        return text.to_string();
    }
    format!(
        "lean_types::lean_items! {{\n{}}}\n",
        crate::grammar_gen_pp::wrap_long_lines_with(text, 120, true)
    )
}

/// Removes the top-level function `f` (its doc comment included) from generated code.
fn remove_fn(text: &mut String, f: &str) {
    let Some(at) = [format!("\npub fn {f}("), format!("\npub fn {f}<")]
        .iter()
        .filter_map(|p| text.find(p.as_str()))
        .min()
    else {
        return;
    };
    let mut start = at + 1;
    while let Some(prev) = text[..start - 1].rfind('\n').map(|i| i + 1) {
        if text[prev..start].starts_with("///") {
            start = prev;
        } else {
            break;
        }
        if prev == 0 {
            break;
        }
    }
    let end = text[at..].find("\n}\n").map_or(text.len(), |i| at + i + 3);
    text.replace_range(start..end, "");
}

/// spec 016 FR22: the constants a module's initializer computes (its schedule's constant steps),
/// the ones init! would interpret without Rust; init entries are not among them.
fn init_computed_constants(steps: Vec<lean_abi_gen::calls::Step>) -> Vec<String> {
    steps
        .into_iter()
        .filter_map(|step| match step {
            lean_abi_gen::calls::Step::Constant { name, .. } => Some(name.to_string_escaped(false)),
            lean_abi_gen::calls::Step::Init(_) => None,
        })
        .collect()
}

/// spec 016 FR22: whether a module's init! interprets: a computed constant (a nullary
/// declaration) without Rust. A `global` port makes init! compute the module's other constants,
/// so derived globals wait (`# pending (init! would interpret)`) only where this holds.
fn interprets_at_init(constants: &[String], provided: &dyn Fn(&str) -> bool) -> bool {
    constants
        .iter()
        .filter(|s| !s.ends_with("._boxed"))
        .any(|s| !provided(s))
}

/// The search path whose IR gives Init's and Std's init schedules.
fn search_for_inits(sysroot: &std::path::Path) -> Vec<PathBuf> {
    vec![sysroot.join("lib").join("lean")]
}

/// spec 002 FR29: the C symbols of the Lean globals Rust code reads, in every crate
/// (`static X: T = "l_x";`: `import!` statics, generated constants' globals).
pub(crate) fn rust_read_globals() -> std::collections::HashSet<String> {
    let mut rust_read = std::collections::HashSet::new();
    let mut stack = vec![crate::util::repo_root().join("crates")];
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
    let steps = lean_abi_gen::calls::init_schedule(search, module).unwrap_or_default();
    if steps
        .iter()
        .any(|s| matches!(s, lean_abi_gen::calls::Step::Init(_)))
    {
        return true;
    }
    lean_abi_gen::calls::module_ir(search, module)
        .map(|ir| {
            ir.decls.iter().any(|d| {
                matches!(d, slean_ir::types::Decl::Fdecl { params, .. } if params.is_empty())
                    && rust_read.contains(&d.name().mangle("l_"))
            })
        })
        .unwrap_or(true)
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
    /// modules a crate's export glue initializes in Rust (its previous generation's blocks)
    rust: std::collections::BTreeSet<String>,
    search: Vec<PathBuf>,
    /// the C symbols of Lean globals Rust code reads (`static X: T = "l_x";`, in every crate)
    rust_read: std::collections::HashSet<String>,
    work: std::cell::RefCell<std::collections::HashMap<String, bool>>,
    reach_memo:
        std::cell::RefCell<std::collections::HashMap<String, std::collections::BTreeSet<String>>>,
}

impl InitChains {
    fn new(env: &slean_ir::fileenv::FileEnv, search: &[PathBuf]) -> Self {
        use slean_ir::name::{IrPhases, module_init_fn_name};
        let mut module_of_stem = std::collections::HashMap::new();
        let mut imports = std::collections::HashMap::new();
        for m in env.module_infos().iter() {
            let stem = module_init_fn_name(&m.name, m.package.as_deref(), IrPhases::All)
                .trim_start_matches("initialize_")
                .to_string();
            module_of_stem.insert(stem, m.name.to_string());
            imports.insert(m.name.to_string(), crate::port_sigs::import_order_of(m));
        }
        let mut rust = std::collections::BTreeSet::new();
        if let Ok(dirs) = std::fs::read_dir("crates") {
            for d in dirs.flatten() {
                let text = std::fs::read_to_string(d.path().join("src/gen/exports.rs"))
                    .unwrap_or_default();
                for line in text.lines() {
                    if let Some(rest) = line.trim().strip_prefix("module ")
                        && let Some((_, m)) = rest.split_once(" = \"")
                    {
                        rust.insert(m.trim_end_matches(';').trim_end_matches('"').to_string());
                    }
                }
            }
        }
        let rust_read = rust_read_globals();
        let chains = InitChains {
            module_of_stem,
            imports,
            rust,
            rust_read,
            search: search.to_vec(),
            work: Default::default(),
            reach_memo: Default::default(),
        };
        if let Ok(path) = std::env::var("SLEAN_INIT_REPORT") {
            chains.write_report(std::path::Path::new(&path));
        }
        chains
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
        let w = lean_abi_gen::calls::init_schedule(&self.search, module)
            .map(|s| !s.is_empty())
            .unwrap_or(true)
            || lean_abi_gen::calls::module_ir(&self.search, module)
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

    /// Writes [`NOOP_INITIALIZERS`]: every initializer the crates' export glue calls (their
    /// `imports [...]` entries) of a module no crate swaps that pure Rust needs no initializer of.
    fn write_noop_initializers(&self, path: &std::path::Path) -> Result<(), String> {
        let mut stems = std::collections::BTreeSet::new();
        if let Ok(dirs) = std::fs::read_dir("crates") {
            for d in dirs.flatten() {
                let text = std::fs::read_to_string(d.path().join("src/gen/exports.rs"))
                    .unwrap_or_default();
                for line in text.lines() {
                    let t = line.trim();
                    if let Some((stem, rest)) = t.split_once(": runtime_initialize_")
                        && rest.contains(", initialize_")
                        && !stem.contains(' ')
                    {
                        stems.insert(stem.to_string());
                    }
                }
            }
        }
        let rust_read = rust_read_globals();
        let mut out = String::from(
            "# Generated by `cargo xtask abi-gen --exports` (spec 002 FR29); do not edit.\n",
        );
        for stem in &stems {
            let Some(m) = self.module_of_stem.get(stem) else {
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
            out.push_str(&format!("initialize_{stem}\nruntime_initialize_{stem}\n"));
        }
        if std::fs::read_to_string(path).ok().as_deref() != Some(out.as_str()) {
            if let Some(dir) = path.parent() {
                std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            }
            std::fs::write(path, out).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        Ok(())
    }

    /// Diagnostics (`SLEAN_INIT_REPORT=<file>`): each Init and Std module's `[init]` steps,
    /// computed constants, and globals Rust reads (hand-written code, generated code).
    fn write_report(&self, path: &std::path::Path) {
        use std::fmt::Write as _;
        let mut hand = std::collections::HashSet::new();
        let mut stack = vec![PathBuf::from("crates")];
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
            "module\tinit_steps\tconstant_steps\thand_read\tgen_read\trust_initialized\n",
        );
        let mut modules: Vec<&String> = self.imports.keys().collect();
        modules.sort();
        for m in modules {
            if !(m == "Init" || m == "Std" || m.starts_with("Init.") || m.starts_with("Std.")) {
                continue;
            }
            let (mut inits, mut consts) = (0, 0);
            if let Ok(steps) = lean_abi_gen::calls::init_schedule(&self.search, m) {
                for st in &steps {
                    match st {
                        lean_abi_gen::calls::Step::Init(_) => inits += 1,
                        lean_abi_gen::calls::Step::Constant { .. } => consts += 1,
                    }
                }
            }
            let (mut h, mut g) = (0, 0);
            if let Ok(ir) = lean_abi_gen::calls::module_ir(&self.search, m) {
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
                "{m}\t{inits}\t{consts}\t{h}\t{g}\t{}",
                self.rust.contains(m)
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
    /// spec 036 FR2: a crate's generated constants follow the Lean version like its exports: every
    /// crate with a `gen_constants` module declares the non-default version's file too (v4.37's
    /// slean-core exports named constants only v4.37's file defines).
    #[test]
    fn every_crate_s_generated_constants_follow_the_lean_version() {
        let root = crate::util::repo_root().join("crates");
        let mut missing = vec![];
        for e in std::fs::read_dir(&root).expect("crates") {
            let lib = e.expect("entry").path().join("src/lib.rs");
            let Ok(text) = std::fs::read_to_string(&lib) else {
                continue;
            };
            if text.contains("pub mod gen_constants;")
                && !text.contains("abi_non_default_leaf_mod!(pub mod gen_constants")
            {
                missing.push(lib.display().to_string());
            }
        }
        assert!(
            missing.is_empty(),
            "no non-default gen_constants: {missing:?}"
        );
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

    /// spec 016 FR22: the constants init! would interpret are the schedule's constant steps (a
    /// module's derived globals wait on these alone, not on every nullary declaration).
    #[test]
    fn a_module_s_init_computed_constants_are_its_schedule_s_constant_steps() {
        let steps = vec![
            lean_abi_gen::calls::Step::Constant {
                name: slean_ir::name::Name::from_dotted("Task.Priority.default"),
                meta: false,
            },
            lean_abi_gen::calls::Step::Constant {
                name: slean_ir::name::Name::from_dotted("instInhabitedPUnit"),
                meta: true,
            },
        ];
        assert_eq!(
            super::init_computed_constants(steps),
            vec![
                "Task.Priority.default".to_string(),
                "instInhabitedPUnit".to_string()
            ]
        );
    }

    /// spec 016 FR59: another Lean version's `lean_globals` file is `include!`d by
    /// `abi_non_default_leaf_mod!`, where inner doc comments do not compile (E0753).
    #[test]
    fn another_versions_globals_have_no_inner_doc_comments() {
        let tree: std::collections::BTreeMap<Vec<String>, Vec<String>> = [(
            vec!["lean".to_string(), "util".to_string()],
            vec!["/// `Lean.x`\npub static X: lean_obj::Obj = crate::exports::m::l_x;".to_string()],
        )]
        .into();
        let text = super::strip_inner_doc_comments(&crate::globals_gen::render_file(&tree));
        assert!(
            text.lines().all(|l| !l.trim_start().starts_with("//!")),
            "{text}"
        );
        assert!(text.contains("pub static X"));
    }

    /// spec 036 FR2: a version's `pending` holds a hand or v4.36 port, never the constant generated
    /// from that version's IR, so a held constant keeps a native value on it.
    /// spec 036 FR2: a declaration a version's ports-compat holds claims no module there (v4.37
    /// moved slean-data's held `Lean.Name.hasNum` into slean-init's Init.Meta.Defs, whose derived
    /// instances then went to slean-data: 381 duplicate symbols), another one does.
    #[test]
    fn a_held_declaration_claims_no_module() {
        let held: std::collections::BTreeSet<String> = ["Lean.Name.hasNum".to_string()].into();
        assert!(!super::claims_module("Lean.Name.hasNum", &held));
        assert!(super::claims_module("Lean.Name.appendAfter", &held));
        assert!(super::claims_module(
            "Lean.Name.hasNum",
            &Default::default()
        ));
    }

    #[test]
    fn pending_keeps_the_versions_generated_constants() {
        let pending = "pending".to_string();
        let other = "do_::term_do_return_v437".to_string();
        assert!(super::compat_drops(
            "do_::term_do_return",
            Some(&pending),
            false
        ));
        assert!(!super::compat_drops(
            "gen_constants::lean_parser_term_do_return",
            Some(&pending),
            true
        ));
        // A `gen_constants::` entry that is not this version's own (a v4.36 one) is held.
        assert!(super::compat_drops(
            "gen_constants::lean_parser_term_do_return",
            Some(&pending),
            false
        ));
        assert!(!super::compat_drops(
            "do_::term_do_return",
            Some(&other),
            false
        ));
        assert!(!super::compat_drops("do_::term_do_return", None, false));
        let compat: std::collections::HashMap<String, String> = [
            ("Lean.Parser.Term.doReturn".to_string(), pending.clone()),
            ("Lean.Parser.Term.termReturn".to_string(), other.clone()),
        ]
        .into();
        assert_eq!(
            super::held_by_compat(&compat)
                .into_iter()
                .collect::<Vec<_>>(),
            ["Lean.Parser.Term.doReturn".to_string()]
        );
        // The version's own generated constant survives its `pending` with its path; a held hand
        // port goes; another target retargets.
        let mut ports = lean_abi_gen::calls::exports::read_ports(
            "A.c = gen_constants::c_a_c\nA.h = a::h\nA.r = a::r\nA.k = a::k\n",
        )
        .unwrap();
        let compat: std::collections::HashMap<String, String> = [
            ("A.c".to_string(), "pending".to_string()),
            ("A.h".to_string(), "pending".to_string()),
            ("A.r".to_string(), "a::r_v437".to_string()),
        ]
        .into();
        let generated: std::collections::BTreeSet<String> = ["A.c".to_string()].into();
        let mut matched = Default::default();
        super::apply_ports_compat(&mut ports, &compat, &generated, &mut matched);
        let got: Vec<(String, String)> = ports
            .iter()
            .map(|p| (p.lean.clone(), p.rust.clone()))
            .collect();
        assert_eq!(
            got,
            [
                ("A.c".to_string(), "gen_constants::c_a_c".to_string()),
                ("A.r".to_string(), "a::r_v437".to_string()),
                ("A.k".to_string(), "a::k".to_string()),
            ]
        );
        assert_eq!(matched.len(), 3);
        // A generated `._boxed_const_N` (no IR declaration) is ported on the version.
        let ir: std::collections::BTreeSet<String> = ["A.f".to_string()].into();
        assert!(super::version_port_exists(&ir, "A.f", "a::f"));
        assert!(super::version_port_exists(
            &ir,
            "A.f._boxed_const_1",
            "gen_constants::c_a_f_boxed_const_1"
        ));
        assert!(!super::version_port_exists(&ir, "A.g", "a::g"));
        // A held hand entry gives way to the version's generated constant; an active one keeps it.
        let base = "A.held = do_::held\nA.kept = lcnf::kept_entry\nA.other = x::y\n";
        let entries = "A.held = gen_constants::c_a_held\nA.kept = gen_constants::c_a_kept\nA.new = gen_constants::c_a_new\n";
        let held: std::collections::BTreeSet<String> = ["A.held".to_string()].into();
        let merged = super::merge_version_constants(base, entries, &held);
        let lines: Vec<&str> = merged.lines().filter(|l| !l.is_empty()).collect();
        assert_eq!(
            lines,
            [
                "A.kept = lcnf::kept_entry",
                "A.other = x::y",
                "A.held = gen_constants::c_a_held",
                "A.new = gen_constants::c_a_new"
            ]
        );
    }
    /// spec 016 FR22: a module whose computed constants are all derived globals (Grind.Arith.Types)
    /// interprets nothing at init, so `abi-gen --safe` does not hold its globals; one constant
    /// without Rust holds them.
    /// spec 002 FR17: an entry the callee guard drops loses its code, doc comment included, and
    /// nothing else.
    #[test]
    fn a_dropped_entrys_function_is_removed() {
        let mut text = "/// `a`.\npub fn a() -> u8 {\n    1\n}\n/// `b`, from its IR.\n/// More.\npub fn b(x: u8) -> u8 {\n    x\n}\n/// `c`.\npub fn c() {}\n".to_string();
        super::remove_fn(&mut text, "b");
        assert_eq!(
            text,
            "/// `a`.\npub fn a() -> u8 {\n    1\n}\n/// `c`.\npub fn c() {}\n"
        );
    }

    /// spec 002 FR17: a crate's derived code is written one file per Lean module under
    /// `src/gen/derived/`, whose mod.rs declares and re-exports each and holds the crate-level
    /// code; the old single `derived.rs` and stale module files go, and two modules naming the same
    /// file are refused.
    #[test]
    fn derived_code_is_written_one_file_per_module() {
        let root = std::env::temp_dir().join(format!("slean-derived-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let gdir = root.join("c/src/gen");
        std::fs::create_dir_all(gdir.join("derived")).unwrap();
        std::fs::write(gdir.join("derived.rs"), "old").unwrap();
        std::fs::write(gdir.join("derived/stale.rs"), "old").unwrap();
        let files: std::collections::BTreeMap<String, String> = [
            ("Lean.Meta.Basic".to_string(), "pub fn f() {}\n".to_string()),
            ("Lean.Data.Json".to_string(), "pub fn g() {}\n".to_string()),
            (String::new(), "static K: u8 = 0;\n".to_string()),
        ]
        .into();
        super::write_derived(&root, "c", "slean_data", &files).unwrap();
        assert!(!gdir.join("derived.rs").exists());
        assert!(!gdir.join("derived/stale.rs").exists());
        let m = std::fs::read_to_string(gdir.join("derived/mod.rs")).unwrap();
        assert!(m.contains("mod lean_data_json;\npub use lean_data_json::*;\nmod lean_meta_basic;\npub use lean_meta_basic::*;\n"), "{m}");
        // spec 016 FR65: the items inside one `lean_items!`, as written.
        assert!(
            m.ends_with("lean_types::lean_items! {\nstatic K: u8 = 0;\n}\n"),
            "{m}"
        );
        let b = std::fs::read_to_string(gdir.join("derived/lean_meta_basic.rs")).unwrap();
        assert!(
            b.contains("use super::*;")
                && b.ends_with("lean_types::lean_items! {\npub fn f() {}\n}\n"),
            "{b}"
        );
        let clash: std::collections::BTreeMap<String, String> = [
            ("Lean.A".to_string(), String::new()),
            ("Lean.a".to_string(), String::new()),
        ]
        .into();
        assert!(super::write_derived(&root, "c", "slean_data", &clash).is_err());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 026 FR8: a kind marker's derives are read off the attributes between the previous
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
    #[test]
    fn derived_globals_that_are_all_of_a_modules_constants_stay_on() {
        let constants = vec![
            "Lean.Meta.Grind.Arith.instInhabitedState".to_string(),
            "Lean.Meta.Grind.Arith.instInhabitedState.default".to_string(),
        ];
        let derived = |s: &str| s.starts_with("Lean.Meta.Grind.Arith.instInhabitedState");
        assert!(!super::interprets_at_init(&constants, &derived));
        let mut more = constants.clone();
        more.push("Lean.Meta.Grind.Arith.someTable".to_string());
        assert!(super::interprets_at_init(&more, &derived));
    }

    /// spec 016 FR46: `derived-left-out.txt` lists Lean names, one per line, `#` comments and blank
    /// lines skipped.
    #[test]
    fn derived_left_out_lists_names() {
        let names = super::derived_left_out(
            "# from abi-gen --safe\nLean.TagAttribute.instInhabited.default\n\n  Lake.instInhabitedPackage.default  \n",
        );
        let names: Vec<String> = names.iter().map(|n| n.to_string()).collect();
        assert_eq!(
            names,
            [
                "Lean.TagAttribute.instInhabited.default",
                "Lake.instInhabitedPackage.default"
            ]
        );
    }

    /// spec 016 FR46: without `--on` (the lander's regeneration), a wholly covered module's
    /// computed constant (`auto_on`) is written active, a forced one pending, and any other new
    /// entry pending; an entry already active stays active.
    #[test]
    fn covered_computed_constants_switch_on_without_on() {
        let text = "A.x = y\n";
        let entries = vec![
            "M.a = gen_constants::a".to_string(),
            "M.b = gen_constants::b".to_string(),
            "M.c = gen_constants::c".to_string(),
        ];
        let forced: std::collections::BTreeSet<String> =
            ["M.b = gen_constants::b".to_string()].into();
        let auto_on: std::collections::BTreeSet<String> =
            ["M.a = gen_constants::a".to_string()].into();
        let out = super::rewrite_constants_section(
            text,
            super::CONSTANTS_PENDING,
            &entries,
            &forced,
            &auto_on,
        );
        assert!(out.contains("\nM.a = gen_constants::a\n"), "{out}");
        assert!(
            out.contains(&format!(
                "{}M.b = gen_constants::b\n",
                super::CONSTANTS_PENDING
            )),
            "{out}"
        );
        assert!(
            out.contains(&format!(
                "{}M.c = gen_constants::c\n",
                super::CONSTANTS_PENDING
            )),
            "{out}"
        );
        // A second pass with M.c already active keeps it active.
        let active = out.replace(&format!("{}M.c", super::CONSTANTS_PENDING), "M.c");
        let again = super::rewrite_constants_section(
            &active,
            super::CONSTANTS_PENDING,
            &entries,
            &forced,
            &auto_on,
        );
        assert!(again.contains("\nM.c = gen_constants::c\n"), "{again}");
    }

    /// spec 002 FR17: a `ports.txt` entry for a compiler-made auxiliary definition (a lambda, a
    /// closed term, a `_redArg` form) makes its declaration's module the crate's.
    #[test]
    fn an_auxiliary_entry_names_its_declaration_s_module() {
        let module_of = |d: &str| {
            (d == "Std.Tactic.BVDecide.instToStringBVBit")
                .then(|| "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic".to_string())
        };
        for d in [
            "Std.Tactic.BVDecide.instToStringBVBit",
            "Std.Tactic.BVDecide.instToStringBVBit._lam_0",
            "Std.Tactic.BVDecide.instToStringBVBit._closed_3._redArg",
        ] {
            assert_eq!(
                super::module_of_entry(d, module_of).as_deref(),
                Some("Std.Tactic.BVDecide.Bitblast.BVExpr.Basic"),
                "{d}"
            );
        }
        // A trailing component that is no auxiliary one is not dropped.
        assert_eq!(
            super::module_of_entry("Std.Tactic.BVDecide.instToStringBVBit.foo", module_of),
            None
        );
        assert_eq!(super::module_of_entry("Nope._lam_0", module_of), None);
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

    /// spec 002 FR29: the symbols lean-calls' generated calls name, which a swapped Init or Std
    /// module keeps defining.
    #[test]
    fn lean_calls_name_the_symbols_rust_calls() {
        let dir = std::env::temp_dir().join(format!("slean-lean-calls-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("init")).unwrap();
        std::fs::write(
            dir.join("init/prelude.rs"),
            "lean_obj::import! {\n    pub fn mk_null_node(a: X) -> Y = \"l_Lean_mkNullNode\";\n    \
             pub fn p() -> Z = \"l___private_Init_Prelude_0__p\";\n    pub fn q() -> Z = \"lean_q\";\n}\n",
        )
        .unwrap();
        std::fs::write(dir.join("init/notes.txt"), "= \"l_Not_Rust\"").unwrap();
        let mut found = super::lean_calls_symbols(&dir);
        found.sort();
        assert_eq!(
            found,
            ["l_Lean_mkNullNode", "l___private_Init_Prelude_0__p"]
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 016 FR52: a declaration recorded unreferenced keeps no forward, nor do its boxed and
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

    /// spec 002 FR17: a hand-written ports.txt entry naming a derived instance function, its instance
    /// object or its Inhabited default is refused; an entry naming anything else passes.
    #[test]
    fn fr17_hand_ported_derived_instances_are_refused() {
        let derived = super::fr17_derived_decls(
            [
                "Lean.instBEqInternalExceptionId.beq",
                "Lean.Json.instInhabitedJson.default",
            ]
            .into_iter(),
        );
        let hand = |d: &str| ("slean-env".to_string(), d.to_string());
        // Positive controls: the function, the instance object and the default.
        for d in [
            "Lean.instBEqInternalExceptionId.beq",
            "Lean.instBEqInternalExceptionId",
            "Lean.Json.instInhabitedJson.default",
        ] {
            assert_eq!(
                super::fr17_violations(&[hand(d)], &derived),
                vec![format!("slean-env: {d}")]
            );
        }
        // Hand-written code that is not a derived instance passes.
        for d in [
            "Lean.InternalExceptionId.toString",
            "Lean.instToStringInternalExceptionId",
            "Lean.instBEqInternalExceptionIdOther.beq",
        ] {
            assert!(super::fr17_violations(&[hand(d)], &derived).is_empty());
        }
    }
    /// spec 016 FR38: a specialization's names (`f._at_.g.spec_N` and its `_redArg`/`_lam_N`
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

    /// spec 016 FR39: lean-calls' `pub mod` lines come in rustfmt's order (a raw identifier by its
    /// name), as the checked-in lean/elab.rs has them: `deriving`, `r#do`, `doc_string`.
    #[test]
    fn module_lines_come_in_rustfmt_order() {
        let kids: std::collections::BTreeSet<String> = [
            "doc_string",
            "r#do",
            "deriving",
            "r#match",
            "match_alt_view",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        let got: Vec<&str> = super::rustfmt_mod_order(&kids)
            .iter()
            .map(|s| s.as_str())
            .collect();
        assert_eq!(
            got,
            [
                "deriving",
                "r#do",
                "doc_string",
                "r#match",
                "match_alt_view"
            ]
        );
    }

    /// spec 002 FR19: the builtin registrations init entries perform, by their names: the
    /// attribute's own (a parser's formatter and parenthesizer included), the doc string and the
    /// declaration ranges; hygienic `declare` entries other than spec 016 FR44's are not registry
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

    /// spec 016 FR44: the hygienic `<decl>.declare_N._@…` init entries of simprocs, cbv simprocs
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
    /// spec 016 FR28: exports that record their `ports.txt`'s fingerprint are up to date; any edit
    /// of `ports.txt` (here, a pending line) makes them stale.
    #[test]
    fn exports_record_their_ports_fingerprint() {
        let dir = std::env::temp_dir().join(format!("slean-exports-fp-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src").join("gen")).unwrap();
        let ports = "A.f = crate::f\n";
        std::fs::write(dir.join("ports.txt"), ports).unwrap();
        let fp = super::fingerprint_line(super::ports_fingerprint(ports.as_bytes()));
        std::fs::write(
            dir.join("src").join("gen").join("exports.rs"),
            format!("//! Generated.\n{fp}\n"),
        )
        .unwrap();
        assert!(super::exports_up_to_date(&dir));
        std::fs::write(
            dir.join("ports.txt"),
            "A.f = crate::f\n# pending: B.g = crate::g\n",
        )
        .unwrap();
        assert!(!super::exports_up_to_date(&dir));
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Gives crate `c` a `derived` module (spec 002 FR17): the `#[path = "gen/derived/mod.rs"]` line in
/// its lib.rs, after its generated exports, and the slean-data dependency the derived code's
/// runtime needs. An interface line in another track's crate, written once.
fn add_derived_module(c: &str) -> Result<(), String> {
    let lib = PathBuf::from(format!("crates/{c}/src/lib.rs"));
    let text = std::fs::read_to_string(&lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    const EXPORTS: &str = "#[path = \"gen/exports.rs\"]\npub mod exports;\n";
    const DERIVED: &str = "/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).\n#[path = \"gen/derived/mod.rs\"]\npub mod derived;\n";
    // Right after the crate's inner attributes (`#![forbid(unsafe_code)]` and any other), near the
    // top: the module lists and the end of lib.rs, where other tracks add modules, never touch the
    // lines this adds (a merge conflict otherwise). Without any, before the exports module.
    let mut attrs_end = None;
    let mut pos = 0;
    for line in text.split_inclusive('\n') {
        pos += line.len();
        if line.starts_with("#![") {
            attrs_end = Some(pos);
        }
    }
    let text = if let Some(end) = attrs_end {
        let (a, b) = text.split_at(end);
        format!("{a}\n{DERIVED}{b}")
    } else {
        match text.split_once(EXPORTS) {
            Some((a, b)) => format!("{a}{DERIVED}{EXPORTS}{b}"),
            None => format!("{}\n\n{DERIVED}", text.trim_end()),
        }
    };
    std::fs::write(&lib, text).map_err(|e| format!("{}: {e}", lib.display()))?;
    let gen_dir = PathBuf::from(format!("crates/{c}/src/gen"));
    std::fs::create_dir_all(&gen_dir).map_err(|e| format!("{}: {e}", gen_dir.display()))?;
    if c != "slean-data" && c != "slean-init" {
        let toml = PathBuf::from(format!("crates/{c}/Cargo.toml"));
        let t = std::fs::read_to_string(&toml).map_err(|e| format!("{}: {e}", toml.display()))?;
        if !t.lines().any(|l| l.starts_with("slean-data ")) {
            let t = t.replacen(
                "[dependencies]\n",
                "[dependencies]\nslean-data = { path = \"../slean-data\" }\n",
                1,
            );
            std::fs::write(&toml, t).map_err(|e| format!("{}: {e}", toml.display()))?;
        }
    }
    eprintln!("abi-gen --safe: {c} gets a derived module (lib.rs, Cargo.toml)");
    Ok(())
}

/// spec 016 FR53: `porting/downstream-refs.tsv`, the Lean-core symbols compiled code downstream of
/// Lean (Mathlib and its packages) calls, `module<TAB>symbol` a line (`#` comments), by module; no
/// file is no symbols.
fn downstream_refs(
    path: &std::path::Path,
) -> Result<std::collections::BTreeMap<String, Vec<String>>, String> {
    let mut out: std::collections::BTreeMap<String, Vec<String>> = Default::default();
    let Ok(text) = std::fs::read_to_string(path) else {
        return Ok(out);
    };
    for (i, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (m, s) = line
            .split_once('\t')
            .ok_or_else(|| format!("{}:{}: not `module<TAB>symbol`", path.display(), i + 1))?;
        out.entry(m.trim().to_string())
            .or_default()
            .push(s.trim().to_string());
    }
    Ok(out)
}

/// spec 016 FR64: the Lean C symbols (`l_…`) slean's Rust names as string literals under `crates`
/// outside the derived functions (`src/gen/derived/`, whose calls the derived pass knows) and the
/// export blocks (`src/gen/exports.rs`, which define them): hand-written code and the other
/// generated files (closed constants, globals, encoders).
fn derived_free_references(crates: &std::path::Path) -> std::collections::BTreeSet<String> {
    let mut files = Vec::new();
    crate::util::walk(crates, &mut files);
    let mut out = std::collections::BTreeSet::new();
    for f in files.iter().filter(|f| {
        let p = f.to_string_lossy().replace('\\', "/");
        f.extension().is_some_and(|e| e == "rs")
            && !p.contains("/src/gen/derived/")
            && !p.ends_with("/src/gen/exports.rs")
    }) {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for piece in text.split("\"l_").skip(1) {
            let sym: String = piece
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if piece[sym.len()..].starts_with('"') {
                out.insert(format!("l_{sym}"));
            }
        }
    }
    out
}

/// spec 016 FR53: the Lean C symbols (`l_…`) slean's Rust names as string literals under `crates`
/// (the symbols of `import!`, `global!` and `pap` declarations, hand-written and generated): what
/// the all-Rust binary must provide besides Lean's runtime.
fn rust_referenced_symbols(crates: &std::path::Path) -> std::collections::BTreeSet<String> {
    let mut files = Vec::new();
    crate::util::walk(crates, &mut files);
    let mut out = std::collections::BTreeSet::new();
    // Hand-written code only: not generated files (`src/gen/`): this generator's own output
    // (gen/constants.rs, whose callees it closes over in the same run), lean-derive's (gen/derived/,
    // whose compiler-made callees its derived pass translates) and the export blocks.
    for f in files.iter().filter(|f| {
        f.extension().is_some_and(|e| e == "rs") && !f.components().any(|c| c.as_os_str() == "gen")
    }) {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for piece in text.split("\"l_").skip(1) {
            let sym: String = piece
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if piece[sym.len()..].starts_with('"') {
                out.insert(format!("l_{sym}"));
            }
        }
    }
    out
}

/// spec 016 FR62: whether `decl` is a module-internal Lean declaration whose C-ABI export in
/// `exports.rs` can be omitted when nothing outside its own module references its C symbol.
/// Excludes `._auto` / `._autoParam` (elaborated by name) and `initFn` (module initialization).
fn is_internal_export_decl(decl: &str) -> bool {
    decl.starts_with("_private.")
        || decl.contains("._lam_")
        || decl.contains(".spec_")
        || decl.contains("._at_.")
        || decl.contains("._hyg")
        || decl.contains("._@.")
        || decl.contains("._closed_")
        || decl.contains("._boxed_const_")
}

/// spec 016 FR62: whether a `ports.txt` entry should emit a C-ABI `port`/`global` export in
/// `exports.rs`. Public declarations, explicit `@[export]`/`@[extern]`/pending entries, `initFn`,
/// `._auto*`, `init_schedule` steps, and any internal symbol referenced by Rust crates,
/// `#[lean_obj::builtin_*]`, `downstream-refs.tsv`, or cross-module `.ir` stay.
fn should_keep_export(
    decl: &str,
    always_keep: bool,
    c_sym: Option<&str>,
    sched_syms: &std::collections::HashSet<String>,
    live_internal_syms: &std::collections::HashSet<String>,
    live_internal_decls: &std::collections::HashSet<String>,
) -> bool {
    if always_keep
        || !is_internal_export_decl(decl)
        || decl.contains("initFn")
        || decl.contains("._auto")
        || live_internal_decls.contains(decl)
    {
        return true;
    }
    let Some(sym) = c_sym else {
        return true;
    };
    let base = sym.strip_suffix("___boxed").unwrap_or(sym);
    sched_syms.contains(sym)
        || sched_syms.contains(base)
        || live_internal_syms.contains(sym)
        || live_internal_syms.contains(base)
}

/// spec 016 FR62: collect every base C symbol (`___boxed` and `___redArg` stripped) and dotted
/// Lean declaration name that internal C-ABI exports must preserve across `crates/` (excluding
/// `src/gen/exports.rs`), `downstream-refs.tsv` and cross-module `.ir` calls in
/// `lib_dir`.
fn collect_live_internal_symbols(
    crates: &std::path::Path,
    lib_dir: &std::path::Path,
    env: &slean_ir::fileenv::FileEnv,
    downstream: &std::collections::BTreeMap<String, Vec<String>>,
) -> Result<
    (
        std::collections::HashSet<String>,
        std::collections::HashSet<String>,
    ),
    String,
> {
    use slean_ir::interp::Env as _;
    let mut live_syms: std::collections::HashSet<String> = Default::default();
    let mut live_decls: std::collections::HashSet<String> = Default::default();
    let mut add_sym = |s: &str| {
        let base = s.strip_suffix("___boxed").unwrap_or(s);
        live_syms.insert(base.to_string());
        if let Some(r) = base.strip_suffix("___redArg") {
            live_syms.insert(r.to_string());
        }
    };

    // 1. Downstream (Mathlib + packages) symbols.
    for s in downstream.values().flatten() {
        add_sym(s);
    }

    // 2. All `.rs` files under `crates/` EXCEPT `src/gen/exports.rs`:
    //    - `"l_..."`, `"lean_..."`, `"lake_..."` C symbol string literals (imports, globals, PAPs,
    //      constants.rs, derived/, encoders.rs, decoders.rs, lean-calls/, hand code),
    //    - `::l_...` direct Rust paths (`src/gen/lean_globals.rs`, spec 016 FR59),
    //    - `"_private...."` Lean name literals (evalConst / registerBuiltin / builtin_*),
    //    - `decl = "..."` and `value = "..."` attributes in `#[lean_obj::builtin_*]`.
    let mut files = Vec::new();
    crate::util::walk(crates, &mut files);
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "rs") && !f.ends_with("src/gen/exports.rs"))
    {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for prefix in ["\"l_", "\"lean_", "\"lake_"] {
            let lead = &prefix[1..];
            for piece in text.split(prefix).skip(1) {
                let sym: String = piece
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if !sym.is_empty() && piece[sym.len()..].starts_with('"') {
                    let full = format!("{lead}{sym}");
                    add_sym(&full);
                }
            }
        }
        // spec 016 FR59: `src/gen/lean_globals.rs` (and any direct Rust path) references
        // `crate::exports::<mod>::l_…` without string quotes.
        for piece in text.split("::l_").skip(1) {
            let sym: String = piece
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if !sym.is_empty() {
                let full = format!("l_{sym}");
                add_sym(&full);
            }
        }
        for piece in text.split("\"_private.").skip(1) {
            if let Some(end) = piece.find('"') {
                let name = format!("_private.{}", &piece[..end]);
                if !name.contains(char::is_whitespace) {
                    live_decls.insert(name);
                }
            }
        }
        for key in ["decl = \"", "value = \""] {
            for piece in text.split(key).skip(1) {
                if let Some(end) = piece.find('"') {
                    let name = &piece[..end];
                    if !name.is_empty() && !name.contains(char::is_whitespace) {
                        live_decls.insert(name.to_string());
                    }
                }
            }
        }
    }

    // 3. `.ir` callees across all modules in `lib_dir`:
    //    - Cross-module callees (e.g. `@[inline]` public functions inlined into another Lean/Lake
    //      module's IR).
    //    - Same-module callees of public declarations (plus transitive callees through small
    //      `<= 64`-instruction internal helpers): Lean's LCNF compiler auto-inlines small or
    //      `@[inline]` public definitions (such as `Lean.Meta.getFunInfo -> getFunInfoAux`) into
    //      downstream user / `#eval` IR; keeping their callees exported prevents the IR
    //      interpreter from falling back to stock `.ir` against Rust-owned `External` caches.
    let jobs = std::thread::available_parallelism()
        .map(|n| n.get().min(16))
        .unwrap_or(8);
    let per_file = crate::port_sigs::for_each_ir(lib_dir, jobs, ir_exposed_callees)?;
    for names in per_file {
        for n in names {
            let s = env.export_name(&n).unwrap_or_else(|| env.symbol_stem(&n));
            add_sym(&s);
        }
    }

    Ok((live_syms, live_decls))
}

/// spec 016 FR62: every C-ABI callee in one module's `.ir` that external or freshly elaborated
/// user/downstream `.ir` can reach directly — all cross-module callees, every direct callee of a
/// public declaration in the same module, and transitive callees through small (`<= 64`-instr)
/// same-module internal helpers that Lean's compiler may inline.
fn ir_exposed_callees(decls: &[slean_ir::types::Decl]) -> Vec<slean_ir::name::Name> {
    use slean_ir::types::{Alt, Decl, Expr, FnBody, Instr, Terminal};
    const SMALL_INTERNAL_INSTRS: usize = 64;

    fn body_instrs(b: &FnBody) -> usize {
        let mut n = b.instrs.len();
        for i in &b.instrs {
            if let Instr::Jdecl(_, _, jb) = i {
                n += body_instrs(jb);
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                match a {
                    Alt::Ctor(_, b) | Alt::Default(b) => n += body_instrs(b),
                }
            }
        }
        n
    }

    fn walk_calls(b: &FnBody, out: &mut Vec<slean_ir::name::Name>) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::Fap(f, _) | Expr::Pap(f, _)) => out.push(f.clone()),
                Instr::Jdecl(_, _, jb) => walk_calls(jb, out),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                match a {
                    Alt::Ctor(_, b) | Alt::Default(b) => walk_calls(b, out),
                }
            }
        }
    }

    let mut by_name: std::collections::HashMap<&slean_ir::name::Name, &FnBody> =
        std::collections::HashMap::with_capacity(decls.len());
    for d in decls {
        if let Decl::Fdecl { name, body, .. } = d {
            by_name.insert(name, body);
        }
    }
    let defined: std::collections::HashSet<&slean_ir::name::Name> =
        decls.iter().map(|d| d.name()).collect();

    let mut out: Vec<slean_ir::name::Name> = Vec::new();
    let mut visited_small: std::collections::HashSet<slean_ir::name::Name> = Default::default();
    let mut queue: std::collections::VecDeque<slean_ir::name::Name> = Default::default();

    for d in decls {
        let Decl::Fdecl { name, body, .. } = d else {
            continue;
        };
        let is_public = !is_internal_export_decl(&name.to_string());
        let mut calls = Vec::new();
        walk_calls(body, &mut calls);
        for f in calls {
            if !defined.contains(&f) {
                out.push(f);
            } else if is_public {
                out.push(f.clone());
                if visited_small.insert(f.clone()) {
                    queue.push_back(f);
                }
            }
        }
    }

    while let Some(cur) = queue.pop_front() {
        let Some(&body) = by_name.get(&cur) else {
            continue;
        };
        if body_instrs(body) > SMALL_INTERNAL_INSTRS {
            continue;
        }
        let mut calls = Vec::new();
        walk_calls(body, &mut calls);
        for f in calls {
            if defined.contains(&f) {
                out.push(f.clone());
                if visited_small.insert(f.clone()) {
                    queue.push_back(f);
                }
            }
        }
    }

    out
}

#[cfg(test)]
mod fr62_tests {
    use super::{ir_exposed_callees, is_internal_export_decl, should_keep_export};
    use std::collections::HashSet;

    /// spec 016 FR62: private helpers called directly by a public declaration (e.g. auto-inlined
    /// `getFunInfo -> getFunInfoAux`) or transitively through a small internal wrapper stay
    /// exposed so freshly elaborated user/`#eval` IR never falls back to stock `.ir`; deep
    /// internal helpers only called by large private bodies stay prunable.
    #[test]
    fn public_inline_caller_keeps_private_callee() {
        use slean_ir::name::Name;
        use slean_ir::types::{Arg, Decl, Expr, FnBody, Instr, IrType, Param, Terminal};

        let parse_name = |s: &str| {
            s.split('.').fold(Name::anonymous(), |acc, part| {
                if let Ok(n) = part.parse::<u64>() {
                    acc.num(n)
                } else {
                    acc.str(part)
                }
            })
        };
        let mk_fn = |name: &str, instrs: Vec<Instr>| Decl::Fdecl {
            name: parse_name(name),
            params: vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::Object,
            }],
            ty: IrType::Object,
            body: FnBody {
                instrs,
                term: Terminal::Ret(Arg::Var(1)),
            },
            info: Default::default(),
        };
        let call = |x: u32, f: &str| {
            Instr::Vdecl(
                x,
                IrType::Object,
                Expr::Fap(parse_name(f), vec![Arg::Var(1)]),
            )
        };

        let pub_fn = mk_fn(
            "Lean.Meta.getFunInfo",
            vec![call(
                2,
                "_private.Lean.Meta.FunInfo.0.Lean.Meta.getFunInfoAux",
            )],
        );
        // Large private helper (> 64 instrs) calling a deeper internal helper: `getFunInfoAux`
        // itself is kept (direct callee of public `getFunInfo`), while `collectDeps` is not.
        let mut big_instrs: Vec<Instr> = (2..70)
            .map(|x| Instr::Vdecl(x, IrType::Object, Expr::Proj(0, 1)))
            .collect();
        big_instrs.push(call(
            70,
            "_private.Lean.Meta.FunInfo.0.Lean.Meta.collectDeps",
        ));
        let priv_aux = mk_fn(
            "_private.Lean.Meta.FunInfo.0.Lean.Meta.getFunInfoAux",
            big_instrs,
        );
        let deep_priv = mk_fn("_private.Lean.Meta.FunInfo.0.Lean.Meta.collectDeps", vec![]);
        let uncalled = mk_fn("_private.Lean.Meta.FunInfo.0.Lean.Meta.deadHelper", vec![]);

        let exposed: HashSet<String> = ir_exposed_callees(&[pub_fn, priv_aux, deep_priv, uncalled])
            .into_iter()
            .map(|n| n.to_string())
            .collect();
        assert!(exposed.contains("_private.Lean.Meta.FunInfo.0.Lean.Meta.getFunInfoAux"));
        assert!(!exposed.contains("_private.Lean.Meta.FunInfo.0.Lean.Meta.collectDeps"));
        assert!(!exposed.contains("_private.Lean.Meta.FunInfo.0.Lean.Meta.deadHelper"));
    }

    /// spec 016 FR62: unreferenced internal C-ABI exports are pruned while public declarations,
    /// `initFn`, `._auto*`, explicit `@[export]`, `init_schedule` steps, `#[lean_obj::builtin_*]`
    /// decls, and referenced internal symbols stay exported.
    #[test]
    fn unreferenced_internal_exports_are_pruned_safely() {
        let sched: HashSet<String> = ["l___private_M_0__M_step".into()].into();
        let live_syms: HashSet<String> = ["l___private_M_0__M_used".into()].into();
        let live_decls: HashSet<String> = ["_private.M.0.M.builtinElab".into()].into();
        assert!(!is_internal_export_decl("Lean.Expr.app"));
        assert!(is_internal_export_decl("_private.M.0.M.helper"));
        assert!(is_internal_export_decl("Lean.M.f._lam_0"));
        assert!(is_internal_export_decl("Lean.M.f.spec_0"));
        assert!(is_internal_export_decl("Lean.M.f._@.M.123._hyg.4"));

        // Public, initFn, _auto, always_keep (@[export]/@[extern]/pending), scheduled, builtin decl, and live stay.
        assert!(should_keep_export(
            "Lean.Expr.app",
            false,
            Some("l_Lean_Expr_app"),
            &sched,
            &live_syms,
            &live_decls
        ));
        assert!(should_keep_export(
            "_private.M.0.M.initFn",
            false,
            Some("l___private_M_0__M_initFn"),
            &sched,
            &live_syms,
            &live_decls
        ));
        assert!(should_keep_export(
            "_private.M.0.M.f._auto_1",
            false,
            Some("l___private_M_0__M_f___auto__1"),
            &sched,
            &live_syms,
            &live_decls
        ));
        assert!(should_keep_export(
            "_private.M.0.M.fmt",
            true,
            Some("lean_ir_format_fn_body_head"),
            &sched,
            &live_syms,
            &live_decls
        ));
        assert!(should_keep_export(
            "_private.M.0.M.step",
            false,
            Some("l___private_M_0__M_step"),
            &sched,
            &live_syms,
            &live_decls
        ));
        assert!(should_keep_export(
            "_private.M.0.M.used",
            false,
            Some("l___private_M_0__M_used___boxed"),
            &sched,
            &live_syms,
            &live_decls
        ));
        assert!(should_keep_export(
            "_private.M.0.M.builtinElab",
            false,
            Some("l___private_M_0__M_builtinElab"),
            &sched,
            &live_syms,
            &live_decls
        ));

        // Unreferenced internal helpers, lambdas, specializations, and hygienic decls are pruned.
        assert!(!should_keep_export(
            "_private.M.0.M.dead",
            false,
            Some("l___private_M_0__M_dead"),
            &sched,
            &live_syms,
            &live_decls
        ));
        assert!(!should_keep_export(
            "Lean.M.f._lam_0",
            false,
            Some("l_Lean_M_f___lam__0"),
            &sched,
            &live_syms,
            &live_decls
        ));
        assert!(!should_keep_export(
            "Lean.M.f.spec_0",
            false,
            Some("l_Lean_M_f_spec__0"),
            &sched,
            &live_syms,
            &live_decls
        ));
    }
}

/// spec 016 FR60: the Lean types the workspace names, from which `abi-gen --safe` prunes the
/// checked-in safe views (written by `abi-gen --safe --prune-types`).
const TYPES_USED: &str = "crates/lean-abi-gen/types-used.txt";

/// spec 016 FR60: the functional updates the workspace calls (written by `abi-gen --safe
/// --prune-types`).
const WITH_USED: &str = "crates/lean-abi-gen/with-used.txt";

/// spec 036 FR4: the modules of Lean's `do` elaborator (`Lean.Elab.Do`, `Lean.Elab.BuiltinDo` and
/// their submodules), which run as compiled originals on <= v4.34.
fn is_do_elaborator_module(m: &str) -> bool {
    is_module_tree(m, "Lean.Elab.Do") || is_module_tree(m, "Lean.Elab.BuiltinDo")
}

/// Whether `m` is the module `root` or one of its submodules.
fn is_module_tree(m: &str, root: &str) -> bool {
    m == root || m.strip_prefix(root).is_some_and(|r| r.starts_with('.'))
}
