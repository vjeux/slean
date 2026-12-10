//! `cargo xtask abi-gen`: generates lean-abi (PORT-DESIGN.md) with crates/lean-abi-gen.

use lean_abi_gen::types::TypeDb;
use slean_term::{ExprId, ExprView, Terms};
use std::path::PathBuf;

pub const USAGE: &str = "  abi-gen [--stats TYPE...]
      Generate crates/lean-abi from Lean v4.36.0's .olean files ($LEAN_SYSROOT); --stats prints
      the layout data read and the Rust type of each field of the named types.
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

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let sysroot = PathBuf::from(
        std::env::var_os("LEAN_SYSROOT").ok_or("set LEAN_SYSROOT to Lean v4.36.0's toolchain")?,
    );
    if args.iter().any(|a| a == "--scan-symbols") {
        return scan_symbols(&args, &sysroot);
    }
    if args.iter().any(|a| a == "--scan-layouts") {
        return scan_layouts(&args, &sysroot);
    }
    if args.iter().any(|a| a == "--check-init-order") {
        return check_init_order(&args, &sysroot);
    }
    if args.iter().any(|a| a == "--safe") {
        return safe_views(&sysroot);
    }
    if args.iter().any(|a| a == "--skeleton") {
        let search = vec![sysroot.join("lib").join("lean")];
        let mut tdb = TypeDb::load(&search[0])?;
        let _ = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
        let i = args.iter().position(|a| a == "--skeleton").unwrap_or(0);
        let env = slean_ir::fileenv::FileEnv::open_modules(
            &["Init", "Std", "Lean", "Lake"].map(slean_ir::name::Name::from_dotted),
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
        return write_exports(&args);
    }
    if args.iter().any(|a| a == "--calls") {
        return write_calls(&sysroot);
    }
    if args.iter().any(|a| a == "--sig") {
        let search = vec![sysroot.join("lib").join("lean")];
        let tdb = TypeDb::load(&search[0])?;
        let i = args.iter().position(|a| a == "--sig").unwrap_or(0);
        let env = slean_ir::fileenv::FileEnv::open_modules(
            &["Init", "Std", "Lean", "Lake"].map(slean_ir::name::Name::from_dotted),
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
    let mut tdb = TypeDb::load(&sysroot.join("lib").join("lean"))?;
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
    if let Some(i) = args.iter().position(|a| a == "--ir-resolve") {
        return dump_ir_resolved(
            &sysroot.join("lib").join("lean"),
            &args[i + 1],
            &args[i + 2],
            args.iter().any(|a| a == "--rust"),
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
    // Lake gets its views with slean-lake (build track).
    let views = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
    let modules: Vec<String> = tdb
        .modules
        .iter()
        .filter(|m| !m.starts_with("Lake"))
        .cloned()
        .collect();
    // Each Lean module's built-in registrations, translated to Rust, after its views.
    let mut code = views.files.clone();
    let regs = registration_code(&sysroot.join("lib").join("lean"), &modules)?;
    let nregs: usize = regs.values().map(|(_, n)| n).sum();
    for (m, (r, _)) in regs {
        code.entry(m).or_default().push_str(&format!(
            "/// The module's initialization code: its eagerly evaluated constants and built-in registrations (lean-abi-gen's builtins).\npub mod init {{\n    #![allow(unused_unsafe, unused_variables, non_snake_case, clippy::all)]\n    use slean_rt::lean::*;\n\n{r}}}\n"
        ));
    }
    eprintln!("abi-gen: {nregs} eager constants and built-in registrations translated");
    // The skeletons (calls, IR track) of the modules listed in crates/lean-abi-gen/skeletons.txt
    // (or named after --skeletons), after their views.
    let listed: Vec<String> = match args.iter().position(|a| a == "--skeletons") {
        Some(i) => args[i + 1..]
            .iter()
            .take_while(|a| !a.starts_with("--"))
            .cloned()
            .collect(),
        None => std::fs::read_to_string("crates/lean-abi-gen/skeletons.txt")
            .map_err(|e| format!("crates/lean-abi-gen/skeletons.txt: {e}"))?
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(String::from)
            .collect(),
    };
    if !listed.is_empty() {
        let search = vec![sysroot.join("lib").join("lean")];
        let env = slean_ir::fileenv::FileEnv::open_modules(
            &["Init", "Std", "Lean", "Lake"].map(slean_ir::name::Name::from_dotted),
            &search,
        )?;
        let mut st = slean_term::Local::new(tdb.db.terms());
        let (mut functions, mut skipped) = (0, Vec::new());
        for m in &listed {
            let ir = lean_abi_gen::calls::module_ir(&search, m)?;
            let sk = lean_abi_gen::calls::skeleton::module_skeleton(&tdb, &env, &mut st, &ir.decls);
            code.entry(m.clone()).or_default().push_str(&format!(
                "// The module's compiled definitions, typed (lean-abi-gen's calls).\n{}",
                sk.code
            ));
            functions += sk.functions;
            skipped.extend(sk.skipped);
        }
        eprintln!(
            "abi-gen: {functions} skeleton functions, {} skipped",
            skipped.len()
        );
        for (d, why) in &skipped {
            eprintln!("  skipped {d}: {why}");
        }
    }
    let files = lean_abi_gen::views::module_files(&code, &modules);
    let out = PathBuf::from("crates/lean-abi/src/gen");
    if out.exists() {
        std::fs::remove_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    }
    let mut lines = 0usize;
    for (rel, code) in &files {
        let path = out.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::write(&path, code).map_err(|e| format!("{}: {e}", path.display()))?;
        lines += code.lines().count();
    }
    // Checked in formatted, so that regenerating is a no-op under `cargo fmt --check`.
    let status = std::process::Command::new("cargo")
        .args(["fmt", "-p", "lean-abi"])
        .status()
        .map_err(|e| format!("cargo fmt: {e}"))?;
    if !status.success() {
        return Err("cargo fmt -p lean-abi failed".into());
    }
    eprintln!(
        "abi-gen: {} views in {} files ({lines} lines) under {}; skipped: {} without a layout for every constructor, {} with spilled fields",
        views.types,
        files.len(),
        out.display(),
        views.skipped.no_layout.len(),
        views.skipped.spilled.len()
    );
    if args.iter().any(|a| a == "--skipped") {
        println!("{}", views.skipped.no_layout.join("\n"));
    }
    Ok(())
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

/// The module roots of a build directory: its top-level `.olean` files.
fn roots_of(lib: &std::path::Path) -> Vec<String> {
    let mut v: Vec<String> = std::fs::read_dir(lib)
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|e| {
            let p = e.path();
            (p.extension().is_some_and(|x| x == "olean"))
                .then(|| p.file_stem().map(|s| s.to_string_lossy().into_owned()))
                .flatten()
        })
        .collect();
    v.sort();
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
    let mut roots: Vec<String> = ["Init", "Std", "Lean", "Lake"].map(String::from).to_vec();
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

/// `--exports --lean-build <dir> [--obj <dir>]`: each porting crate's `src/gen/exports.rs` from its
/// `ports.txt` (`Lean.Decl.name = rust::path`). For every module with a ported function: the
/// typed entries of its ported functions (`calls::exports`), and forwarders to the original for
/// the module's other required symbols, its globals and its initializers (port-sigs' raw port), so
/// the module swaps whole. The required symbols come from the compiled objects (`--obj`, default
/// `target/slean/obj`, from `cargo xtask slean`) and Lean's build (`--lean-build`, the directory
/// with `lib/temp/libleanshell.a`).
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

fn write_exports(args: &[String]) -> Result<(), String> {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fmt::Write as _;
    let flag = |f: &str| {
        args.iter()
            .position(|a| a == f)
            .and_then(|i| args.get(i + 1))
            .map(PathBuf::from)
    };
    let obj = flag("--obj").unwrap_or_else(|| PathBuf::from("target/slean/obj"));
    let lean_build = flag("--lean-build").ok_or(
        "--exports needs --lean-build <dir>: Lean's build directory, with lib/temp/libleanshell.a",
    )?;
    let mut crates = Vec::new();
    for e in std::fs::read_dir("crates").map_err(|e| e.to_string())? {
        let dir = e.map_err(|e| e.to_string())?.path();
        if dir.join("ports.txt").exists() {
            crates.push(dir);
        }
    }
    crates.sort();
    if crates.is_empty() {
        eprintln!("abi-gen: no crates/*/ports.txt");
        return Ok(());
    }
    // The modules as the linked objects were compiled: the Lean build's own .oleans and .ir, with
    // slean's lean-patches (a patch can add an import, as 0040 does to Lean.Elab.Import).
    let search = vec![lean_build.join("lib").join("lean")];
    let mut tdb = TypeDb::load(&search[0])?;
    let _ = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
    // LakeMain: Lake.CLI.Main's modules are imported only from there.
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &["Init", "Std", "Lean", "Lake", "LakeMain"].map(slean_ir::name::Name::from_dotted),
        &search,
    )?;
    let mut st = slean_term::Local::new(tdb.db.terms());
    let referenced = crate::lean_patches::referenced_symbols(&obj, &lean_build)?;
    for dir in crates {
        let text = std::fs::read_to_string(dir.join("ports.txt")).map_err(|e| e.to_string())?;
        let ports = lean_abi_gen::calls::exports::read_ports(&text)?;
        let mut by_module: BTreeMap<String, Vec<lean_abi_gen::calls::exports::Port>> =
            BTreeMap::new();
        for p in ports {
            // A compiler-made declaration (`X._lam_N`, ...) has no constant: its module is that of the
            // nearest constant it is named under.
            let mut name = p.lean.as_str();
            let rec = loop {
                if let Some(r) = tdb.record(name) {
                    break r;
                }
                match name.rsplit_once('.') {
                    Some((pre, last)) if last.starts_with('_') => name = pre,
                    _ => {
                        return Err(format!(
                            "{}: ports.txt names no constant {}",
                            dir.display(),
                            p.lean
                        ));
                    }
                }
            };
            let module = tdb
                .db
                .module_name(tdb.db.consts()[rec as usize].module)
                .to_string();
            by_module.entry(module).or_default().push(p);
        }
        let mut out = String::new();
        let _ = writeln!(
            out,
            "//! Generated by `cargo xtask abi-gen --exports` from this crate's `ports.txt`; do not\n//! edit. For each module with a ported function, one `lean_obj::export!`: the entries of its\n//! ported functions, and forwarders to the original for its other required symbols, its globals\n//! and its initializers, so the module swaps whole (spec 016).\n"
        );
        let mut mods = Vec::new();
        let mut entries = 0;
        for (module, ports) in &by_module {
            let ir = lean_abi_gen::calls::module_ir(&search, module)?;
            let pi = lean_abi_gen::calls::exports::port_items(
                &tdb, &env, &mut st, module, &ir.decls, ports,
            )?;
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
            if pi.code.is_empty() {
                // Every port is an `@[extern]`: the module itself is not swapped.
                continue;
            }
            let (items, symbols) = (pi.code, pi.symbols);
            let skip: BTreeSet<String> = symbols.iter().cloned().collect();
            let parts = crate::lean_patches::skeleton_parts(
                module,
                &ir,
                &env,
                &obj,
                &referenced,
                &skip,
                &crate::lean_patches::import_order(&env, module),
            )?;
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
            for m in &parts.imports {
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
                phase(&parts.phase_runtime),
                phase(&parts.phase_meta)
            );
            let _ = writeln!(out, "    forward [");
            for (s, params, ret, comment) in &parts.fns {
                let _ = writeln!(
                    out,
                    "        {s}({}) -> {ret}; // {comment}",
                    params.join(", ")
                );
            }
            let _ = writeln!(out, "    ];");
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
            // would register) initializes through `init!` steps instead (spec 016 FR22).
            let ported: BTreeSet<&str> = items
                .lines()
                .filter_map(|l| l.trim().strip_prefix("global "))
                .filter_map(|r| r.split(' ').next())
                .collect();
            if !ported.is_empty() {
                use lean_abi_gen::calls::Step;
                use slean_ir::interp::Env as _;
                let schedule = lean_abi_gen::calls::init_schedule(&search, module)?;
                let c = |n: &slean_ir::name::Name| {
                    env.export_name(n).unwrap_or_else(|| env.symbol_stem(n))
                };
                let computed = schedule.iter().any(|s| {
                    matches!(s, Step::Constant { name, .. } if ported.contains(c(name).as_str()))
                });
                if computed {
                    let render = |meta: bool| -> Result<String, String> {
                        let mut steps = Vec::new();
                        for s in schedule.iter().filter(|s| s.meta() == meta) {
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
                                        None => format!("init {}", c(&e.decl)),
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
                                        let Some((_, t)) =
                                            parts.scalars.iter().find(|(g, _)| *g == sym)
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
            out.push_str(&items);
            let _ = writeln!(out, "}}\n");
            entries += symbols.len();
            mods.push(name);
        }
        let _ = writeln!(
            out,
            "lean_obj::export! {{\n    entry_points [{}];\n}}",
            mods.join(", ")
        );
        let path = dir.join("src").join("gen").join("exports.rs");
        std::fs::create_dir_all(path.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::write(&path, out).map_err(|e| e.to_string())?;
        eprintln!(
            "abi-gen: {}: {} modules, {entries} port entries",
            path.display(),
            mods.len()
        );
    }
    Ok(())
}

/// `--calls`: the lean-calls crate (SAFETY.md tier 2): for each module of
/// `crates/lean-abi-gen/calls.txt`, `src/<module path>.rs` with its compiled declarations as one
/// `lean_obj::import!` (`calls::skeleton::module_imports`), at the module paths of lean-types;
/// parent modules' files hold `pub mod` lines only.
fn write_calls(sysroot: &std::path::Path) -> Result<(), String> {
    use std::collections::{BTreeMap, BTreeSet};
    let list =
        std::fs::read_to_string("crates/lean-abi-gen/calls.txt").map_err(|e| e.to_string())?;
    let modules: Vec<&str> = list
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect();
    let search = vec![sysroot.join("lib").join("lean")];
    let mut tdb = TypeDb::load(&search[0])?;
    let _ = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &["Init", "Std", "Lean", "Lake"].map(slean_ir::name::Name::from_dotted),
        &search,
    )?;
    let mut st = slean_term::Local::new(tdb.db.terms());
    let root = PathBuf::from("crates/lean-calls/src");
    // Each module's items, and the children of every module path (all generated before the old
    // files are removed, so a failure leaves them in place).
    let mut items: BTreeMap<Vec<String>, String> = BTreeMap::new();
    let mut children: BTreeMap<Vec<String>, BTreeSet<String>> = BTreeMap::new();
    let (mut functions, mut skipped) = (0, 0);
    // lean.h's `static inline` functions have no symbol: externs implemented by one are skipped.
    let lean_h = search[0]
        .parent()
        .and_then(|lib| lib.parent())
        .map(|root| root.join("include").join("lean").join("lean.h"))
        .ok_or("the toolchain has no include/lean/lean.h")?;
    let inline = lean_abi_gen::calls::skeleton::lean_h_inline_functions(
        &std::fs::read_to_string(&lean_h).map_err(|e| format!("{}: {e}", lean_h.display()))?,
    );
    for m in &modules {
        let ir = lean_abi_gen::calls::module_ir(&search, m)?;
        // spec 016 FR26: the imports of the modules being ported (not `Init`'s or `Std`'s) get slots.
        lean_abi_gen::calls::skeleton::set_slot_module(
            !(m.starts_with("Init.") || m.starts_with("Std.")),
        );
        let sk =
            lean_abi_gen::calls::skeleton::module_imports(&tdb, &env, &mut st, &ir.decls, &inline);
        functions += sk.functions;
        skipped += sk.skipped.len();
        let path: Vec<String> = lean_abi_gen::types::module_path(m)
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
        let mut text = format!("// `{m}`: {} imports.\n", sk.functions);
        for (d, why) in &sk.skipped {
            text.push_str(&format!("// skipped `{d}`: {why}\n"));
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
        let text = std::fs::read_to_string(aux_file).map_err(|e| e.to_string())?;
        let mut by_module: BTreeMap<String, Vec<lean_abi_gen::calls::aux::AuxLine>> =
            BTreeMap::new();
        for l in lean_abi_gen::calls::aux::read_aux(&text)? {
            by_module.entry(l.module.clone()).or_default().push(l);
        }
        for (m, lines) in by_module {
            let ir = lean_abi_gen::calls::module_ir(&search, &m)?;
            let mut block = String::new();
            for l in &lines {
                let d = ir
                    .decls
                    .iter()
                    .find(|d| d.name().to_string() == l.decl)
                    .ok_or_else(|| {
                        format!(
                            "calls-aux.txt: {}: not a compiled declaration of {m}",
                            l.decl
                        )
                    })?;
                let symbol = env
                    .export_name(d.name())
                    .unwrap_or_else(|| env.symbol_stem(d.name()));
                let params: Vec<(slean_ir::types::IrType, bool)> = d
                    .params()
                    .iter()
                    .map(|p| (p.ty.clone(), p.borrow))
                    .collect();
                block.push_str(&lean_abi_gen::calls::aux::aux_item(
                    l,
                    &symbol,
                    &params,
                    d.result_type(),
                )?);
                functions += 1;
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
    let mut paths: BTreeSet<Vec<String>> = items.keys().cloned().collect();
    let _ = std::fs::remove_dir_all(&root);
    paths.extend(children.keys().filter(|k| !k.is_empty()).cloned());
    for p in &paths {
        let mut text = String::from(header);
        if let Some(kids) = children.get(p) {
            for k in kids {
                text.push_str(&format!("pub mod {k};\n"));
            }
        }
        if let Some(t) = items.get(p) {
            text.push_str(t);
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
    let mut mods = String::from(
        "//! Calls into compiled Lean (SAFETY.md tier 2): for each module of\n//! `crates/lean-abi-gen/calls.txt`, its compiled declarations as safe functions, at the module\n//! paths of lean-types (`lean_calls::lean::meta::infer_type::infer_type`). Every file is\n//! generated by `cargo xtask abi-gen --calls` and holds `lean_obj::import!` invocations only.\n\n",
    );
    for k in children.get(&Vec::new()).into_iter().flatten() {
        mods.push_str(&format!("pub mod {k};\n"));
    }
    std::fs::write(root.join("lib.rs"), mods).map_err(|e| e.to_string())?;
    eprintln!(
        "abi-gen: lean-calls: {} modules, {functions} imports, {skipped} skipped",
        modules.len()
    );
    Ok(())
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
    let roots: Vec<Name> = ["Init", "Std", "Lean", "Lake"]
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
            let header = crate::lean_patches::import_order_of(&m);
            let stems: std::collections::BTreeSet<&str> =
                header.iter().map(|(s, _)| s.as_str()).collect();
            let lists = crate::lean_patches::ordered_imports(&module, &header, &stems, &stems)?;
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
    let Some(decl) = env
        .decl(&slean_ir::name::Name::from_dotted(name))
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
        sig.monad.map(|m| tdb.name(m))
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

/// Per Lean module with initialization code: its Rust code and the number of functions.
fn registration_code(
    lib: &std::path::Path,
    modules: &[String],
) -> Result<std::collections::BTreeMap<String, (String, usize)>, String> {
    let search = vec![lib.to_path_buf()];
    let env = lean_file_env(lib, modules)?;
    let mut out = std::collections::BTreeMap::new();
    for m in modules.iter().filter(|m| m.starts_with("Lean")) {
        let Some(r) = module_init_code(&env, &search, m)? else {
            continue;
        };
        if let Some((n, why)) = r.unsupported.first() {
            return Err(format!("{m}: {n} not translated: {why}"));
        }
        // Positional names for the registrations (`registrations::reg_<k>`, in initialization
        // order), which ports written before the by-symbol names use.
        let mut code = r.code;
        if !r.reg_fns.is_empty() {
            code.push_str("}\n\n/// The registrations by position in initialization order.\npub mod registrations {\n");
            for (k, f) in r.reg_fns.iter().enumerate() {
                code.push_str(&format!("    pub use super::init::{f} as reg_{k};\n"));
            }
        }
        out.insert(m.clone(), (code, r.translated.len()));
    }
    Ok(out)
}

/// `--safe`: the safe views of every Lean module into crates/lean-types/src/gen (SAFETY.md tier
/// 3), with each module's kind markers in its `kinds` submodule, and the prelude bringing every
/// `<T>Api` trait into scope.
fn safe_views(sysroot: &std::path::Path) -> Result<(), String> {
    let t0 = std::time::Instant::now();
    let lib = sysroot.join("lib").join("lean");
    let mut tdb = TypeDb::load(&lib)?;
    let (views, markers) = tdb.emit_safe_views(&|m: &str| !m.starts_with("Lake"));
    let mut code = views.files.clone();
    let derived = derived_hash_eq(&tdb, &lib, &markers, &mut code)?;
    for (m, k) in &markers {
        code.entry(m.clone()).or_default().push_str(&format!(
            "/// The kind markers of this module's types (`lean_obj::Kind`).\npub mod kinds {{\n{k}}}\n"
        ));
    }
    // Every module's code refers to `kinds::T`: modules without markers get none.
    let modules: Vec<String> = tdb
        .modules
        .iter()
        .filter(|m| !m.starts_with("Lake"))
        .cloned()
        .collect();
    let files = lean_abi_gen::views::module_files(&code, &modules);
    let out = PathBuf::from("crates/lean-types/src/gen");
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
    // The prelude: every API trait, imported anonymously (names repeat across modules).
    let mut prelude = String::from(
        "//! Every generated type's API trait (`<T>Api`: constructors, getters, updates) and the\n//! hand-written containers', in scope with `use lean_types::prelude::*`. Generated by\n//! `cargo xtask abi-gen --safe`; do not edit.\n\npub use crate::containers::{BoxedApi as _, ListApi as _, OptionApi as _, ProdApi as _};\npub use crate::expr_data::ExprDataApi as _;\n",
    );
    for (m, text) in &views.files {
        let path = lean_abi_gen::types::module_path(m);
        for line in text.lines() {
            if let Some(rest) = line.strip_prefix("pub trait ") {
                let name: String = rest
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect();
                prelude.push_str(&format!("pub use crate::generated::{path}::{name} as _;\n"));
            }
        }
    }
    std::fs::write("crates/lean-types/src/prelude.rs", prelude).map_err(|e| e.to_string())?;
    // The glue: computed-field constructors (`_override`) and the globals lean-types reads.
    let header =
        "// Generated by `cargo xtask abi-gen --safe` (crates/lean-abi-gen); do not edit.\n";
    let glue_lines = tdb.override_glue_lines(&|m: &str| !m.starts_with("Lake"));
    let (glue_globals, glue_fns): (Vec<_>, Vec<_>) = glue_lines.into_iter().partition(|(g, _)| *g);
    let overrides = format!(
        "{header}//! Constructors of computed-field types (`<ctor>._override`, which computes the cached data);\n//! a nullary constructor's is a data global of the compiled code.\n\nlean_obj::import! {{\n{}}}\n\nlean_obj::global! {{\n{}}}\n",
        glue_fns.into_iter().map(|(_, l)| l).collect::<String>(),
        glue_globals.into_iter().map(|(_, l)| l).collect::<String>()
    );
    std::fs::write("crates/lean-glue/src/overrides.rs", overrides).map_err(|e| e.to_string())?;
    let globals = format!(
        "{header}//! Globals of compiled Lean that lean-types reads.\n\nlean_obj::global! {{\n    /// `Lean.interruptExceptionId` (an `InternalExceptionId`, represented by its index).\n    pub static INTERRUPT_EXCEPTION_ID: lean_obj::Obj = \"l_Lean_interruptExceptionId\";\n    /// `Lean.LocalContext.empty`.\n    pub static LOCAL_CONTEXT_EMPTY: lean_obj::Obj = \"l_Lean_LocalContext_empty\";\n    /// `Lean.eagerReflBoolTrue` (an `Expr`).\n    pub static EAGER_REFL_BOOL_TRUE: lean_obj::Obj = \"l_Lean_eagerReflBoolTrue\";\n}}\n"
    );
    std::fs::write("crates/lean-glue/src/globals.rs", globals).map_err(|e| e.to_string())?;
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
        ]
        .iter()
        .map(|(d, s, ps, r)| format!("    /// `{d}`\n    pub fn {s}({ps}) -> {r} = \"{s}\";\n"))
        .collect::<String>()
            + &derived
    );
    std::fs::write("crates/lean-glue/src/instances.rs", instances).map_err(|e| e.to_string())?;
    let status = std::process::Command::new("cargo")
        .args(["fmt", "-p", "lean-types", "-p", "lean-glue"])
        .status()
        .map_err(|e| format!("cargo fmt: {e}"))?;
    if !status.success() {
        return Err("cargo fmt -p lean-types failed".into());
    }
    eprintln!(
        "abi-gen --safe: {} types in {} files ({lines} lines before formatting) under {} in {:.1} s",
        views.types,
        files.len(),
        out.display(),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

/// Hash/Eq from derived instances (spec 026 FR8): for every non-generic emitted type `N` whose
/// module compiles `<ns>.instHashable<L>.hash` and `<ns>.instBEq<L>.beq` (what `deriving
/// Hashable, BEq` names them), a `HashEq` impl in the type's module calling them through
/// lean-glue. Returns the glue lines.
fn derived_hash_eq(
    tdb: &TypeDb,
    lib: &std::path::Path,
    markers: &std::collections::BTreeMap<String, String>,
    code: &mut std::collections::BTreeMap<String, String>,
) -> Result<String, String> {
    use slean_ir::types::{Decl, IrType};
    let search = vec![lib.to_path_buf()];
    // Hand-written in lean-types' hash_eq.rs (their instances are externs or computed fields).
    let hand = [
        "Lean.Name",
        "Lean.Level",
        "Lean.Expr",
        "Lean.Meta.Sym.ExprPtr",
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
            "    /// `{hash_fn}`\n    pub fn {hsym}({}) -> u64 = \"{hsym}\";\n    /// `{beq_fn}`\n    pub fn {bsym}({}, {}) -> bool = \"{bsym}\";\n",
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

/// A closed constant's value as far as `dump_ir --resolve` decodes it: the strings, numbers and
/// names quotations and parser descriptions are built from, constructor applications of them,
/// and other calls left symbolic. A constructor's scalar fields follow its object fields.
#[derive(Clone)]
enum ClosedVal {
    Str(String),
    Num(String),
    Name(Vec<String>),
    Ctor(String, Vec<ClosedVal>),
    Call(String, Vec<ClosedVal>),
    Opaque(String),
}

impl std::fmt::Display for ClosedVal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let list = |f: &mut std::fmt::Formatter<'_>, h: &str, xs: &[ClosedVal]| {
            write!(f, "{h}(")?;
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{x}")?;
            }
            write!(f, ")")
        };
        match self {
            ClosedVal::Str(s) => write!(f, "{s:?}"),
            ClosedVal::Num(n) => write!(f, "{n}"),
            ClosedVal::Name(cs) if cs.is_empty() => write!(f, "`[anonymous]"),
            ClosedVal::Name(cs) => write!(f, "`{}", cs.join(".")),
            ClosedVal::Ctor(c, xs) => list(f, c, xs),
            ClosedVal::Call(c, xs) => list(f, c, xs),
            ClosedVal::Opaque(s) => write!(f, "{s}"),
        }
    }
}

/// The value of the closed constant `name` (a parameterless declaration of `decls`).
fn eval_closed(
    name: &str,
    decls: &std::collections::HashMap<String, &slean_ir::types::Decl>,
    depth: usize,
) -> ClosedVal {
    use slean_ir::types::{Arg, Decl, Expr, Instr, LitVal, Terminal};
    let Some(Decl::Fdecl { params, body, .. }) = decls.get(name).copied() else {
        return ClosedVal::Opaque(name.to_string());
    };
    if !params.is_empty() || depth > 64 {
        return ClosedVal::Opaque(name.to_string());
    }
    let mut env: std::collections::HashMap<u32, ClosedVal> = std::collections::HashMap::new();
    let arg = |env: &mut std::collections::HashMap<u32, ClosedVal>, a: &Arg| match a {
        Arg::Var(x) => env
            .get(x)
            .cloned()
            .unwrap_or(ClosedVal::Opaque(format!("x_{x}"))),
        Arg::Erased => ClosedVal::Opaque("◾".into()),
    };
    for i in &body.instrs {
        if let Instr::SSet(x, _, _, y, _) = i {
            let v = env.get(y).cloned();
            if let (Some(ClosedVal::Ctor(_, args)), Some(v)) = (env.get_mut(x), v) {
                args.push(v);
            }
            continue;
        }
        let Instr::Vdecl(x, _, e) = i else { continue };
        let v = match e {
            Expr::Lit(LitVal::Str(s), _) => ClosedVal::Str(s.clone()),
            Expr::Lit(LitVal::Num(n), _) => ClosedVal::Num(n.to_string()),
            Expr::Fap(f, args) => {
                let f = f.to_string();
                let mut vs: Vec<ClosedVal> = args.iter().map(|a| arg(&mut env, a)).collect();
                let comp = |v: &ClosedVal| match v {
                    ClosedVal::Str(s) | ClosedVal::Num(s) => s.clone(),
                    other => other.to_string(),
                };
                if args.is_empty() {
                    eval_closed(&f, decls, depth + 1)
                } else if f.starts_with("Lean.Name.mkStr") && f.len() == "Lean.Name.mkStr".len() + 1
                {
                    ClosedVal::Name(vs.iter().map(comp).collect())
                } else if (f == "Lean.Name.str._override"
                    || f == "Lean.Name.mkStr"
                    || f == "Lean.Name.num._override"
                    || f == "Lean.Name.mkNum")
                    && vs.len() == 2
                {
                    let s = comp(&vs[1]);
                    match vs.swap_remove(0) {
                        ClosedVal::Name(mut cs) => {
                            cs.push(s);
                            ClosedVal::Name(cs)
                        }
                        p => ClosedVal::Call(f, vec![p, ClosedVal::Str(s)]),
                    }
                } else {
                    ClosedVal::Call(f, vs)
                }
            }
            Expr::Ctor(info, args) => {
                let c = info.name.to_string();
                if c.starts_with("Lean.Name.anonymous") {
                    ClosedVal::Name(Vec::new())
                } else {
                    let vs = args.iter().map(|a| arg(&mut env, a)).collect();
                    ClosedVal::Ctor(c, vs)
                }
            }
            other => ClosedVal::Opaque(format!("{other:?}").chars().take(60).collect()),
        };
        env.insert(*x, v);
    }
    match &body.term {
        Terminal::Ret(Arg::Var(x)) => env.remove(x).unwrap_or(ClosedVal::Opaque(format!("x_{x}"))),
        _ => ClosedVal::Opaque(name.to_string()),
    }
}

/// `abi-gen --ir-resolve <module> <pattern>`: the IR of the matching declarations, each
/// followed by the values of the closed constants it reads (names, strings, parser
/// descriptions), to port quotations and syntax definitions against their compiled kinds.
pub fn dump_ir_resolved(
    lib: &std::path::Path,
    module: &str,
    pat: &str,
    rust: bool,
) -> Result<(), String> {
    use slean_ir::types::{Decl, Expr, FnBody, Instr, Terminal};
    let rel: PathBuf = module.split('.').collect();
    let ir = slean_ir::load::read_ir_file(&lib.join(rel).with_extension("ir"))
        .map_err(|e| e.to_string())?;
    let decls: std::collections::HashMap<String, &Decl> =
        ir.decls.iter().map(|d| (d.name().to_string(), d)).collect();
    fn closed_refs(b: &FnBody, out: &mut Vec<String>) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::Fap(f, args)) if args.is_empty() => {
                    let f = f.to_string();
                    if f.contains("._closed_") && !out.contains(&f) {
                        out.push(f);
                    }
                }
                Instr::Jdecl(_, _, b) => closed_refs(b, out),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                closed_refs(a.body(), out);
            }
        }
    }
    for d in &ir.decls {
        if let Decl::Fdecl {
            name, params, body, ..
        } = d
        {
            let n = name.to_string();
            if !n.contains(pat) || n.contains("._closed_") {
                continue;
            }
            println!(
                "def {name} {}:\n{body}",
                params
                    .iter()
                    .map(|p| p.to_string())
                    .collect::<Vec<_>>()
                    .join(" ")
            );
            let mut refs = Vec::new();
            closed_refs(body, &mut refs);
            for r in refs {
                let v = eval_closed(&r, &decls, 0);
                println!("  -- {r} = {v}");
                if rust {
                    println!("  -- rust: {}", closed_rust(&v));
                }
            }
        }
    }
    Ok(())
}

/// A closed parser description as the builder calls of a Rust port (`pd::…`, see slean-lake's
/// `dsl::decl_util::pd`); other values as they print.
fn closed_rust(v: &ClosedVal) -> String {
    let name = |v: &ClosedVal| match v {
        ClosedVal::Name(cs) => format!("{:?}", cs.join(".")),
        other => format!("/* {other} */"),
    };
    let s = |v: &ClosedVal| match v {
        ClosedVal::Str(s) => format!("{s:?}"),
        other => format!("/* {other} */"),
    };
    let n = |v: &ClosedVal| match v {
        ClosedVal::Num(n) => n.clone(),
        other => format!("/* {other} */"),
    };
    let b = |v: &ClosedVal| match v {
        ClosedVal::Num(n) => (n != "0").to_string(),
        other => format!("/* {other} */"),
    };
    let r = closed_rust;
    match v {
        ClosedVal::Ctor(c, xs) => {
            let c = c.strip_prefix("Lean.ParserDescr.").unwrap_or(c);
            match (c, xs.as_slice()) {
                ("const", [a]) => format!("pd::constant({})", name(a)),
                ("unary", [f, p]) => match f {
                    ClosedVal::Name(cs) if cs.join(".") == "optional" => {
                        format!("pd::optional({})", r(p))
                    }
                    _ => format!("pd::unary({}, {})", name(f), r(p)),
                },
                ("binary", [f, p, q]) => match f {
                    ClosedVal::Name(cs) if cs.join(".") == "andthen" => {
                        format!("pd::and_then({}, {})", r(p), r(q))
                    }
                    ClosedVal::Name(cs) if cs.join(".") == "orelse" => {
                        format!("pd::or_else({}, {})", r(p), r(q))
                    }
                    _ => format!("pd::binary({}, {}, {})", name(f), r(p), r(q)),
                },
                ("node", [k, prec, p]) => format!("pd::node({}, {}, {})", name(k), n(prec), r(p)),
                ("trailingNode", [k, prec, lhs, p]) => format!(
                    "pd::trailing_node({}, {}, {}, {})",
                    name(k),
                    n(prec),
                    n(lhs),
                    r(p)
                ),
                ("symbol", [a]) => format!("pd::symbol({})", s(a)),
                ("nonReservedSymbol", [a, i]) => {
                    format!("pd::non_reserved_symbol({}, {})", s(a), b(i))
                }
                ("cat", [c, prec]) => format!("pd::cat({}, {})", name(c), n(prec)),
                ("parser", [d]) => format!("pd::parser({})", name(d)),
                ("nodeWithAntiquot", [a, k, p]) => {
                    format!("pd::node_aq({}, {}, {})", s(a), name(k), r(p))
                }
                ("sepBy", [p, sep, psep, t]) => {
                    format!("pd::sep_by({}, {}, {}, {})", r(p), s(sep), r(psep), b(t))
                }
                ("sepBy1", [p, sep, psep, t]) => {
                    format!("pd::sep_by1({}, {}, {}, {})", r(p), s(sep), r(psep), b(t))
                }
                ("unicodeSymbol", [a, ascii, pa]) => {
                    format!("pd::unicode_symbol({}, {}, {})", s(a), s(ascii), b(pa))
                }
                _ => format!("/* {v} */"),
            }
        }
        ClosedVal::Opaque(o) => {
            // Another parser description: the port's function of the same (last) name.
            let last = o.rsplit('.').next().unwrap_or(o);
            let mut snake = String::new();
            for (i, ch) in last.chars().enumerate() {
                if ch.is_uppercase() {
                    if i > 0 {
                        snake.push('_');
                    }
                    snake.extend(ch.to_lowercase());
                } else {
                    snake.push(ch);
                }
            }
            format!("{snake}() /* {o} */")
        }
        other => format!("/* {other} */"),
    }
}
