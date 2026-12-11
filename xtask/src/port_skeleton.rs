//! `cargo xtask port-skeleton --module <Module>`: the symbols a Rust port of a compiled Lean module must
//! define (PORTING.md, "How a port plugs in": those other linked objects reference, its
//! initializers, and its public declarations' `l_<name>` and `l_<name>___boxed`), with their C
//! signatures from the generated C, written as a forwarding skeleton: every entry point calls the
//! renamed original (`slean_lean_<symbol>`, resolved once), and every exported global is copied
//! from the original after its initializers ran. A port starts from it and replaces forwarders
//! with Rust one by one.

use crate::util;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  port-skeleton --module <Module> [--out FILE] [--port-dir DIR --crate PKG] [--lean-build DIR] [--obj DIR]
      The required symbols of a compiled Lean module with their C signatures, as a Rust
      forwarding skeleton for its port (defaults: target/lean4/build/release/stage1 for the
      generated C, target/slean/obj for `cargo xtask stdlib`'s objects). With --port-dir,
      the symbols that package PKG defines outside FILE (its other files, one `mod` each for
      DIR's files) are left out, so regenerating keeps the real Rust entry points.
";

/// A required symbol: a function (return type, parameter types) or a global (type).
enum Sym {
    Fn { ret: String, params: Vec<String> },
    Global { ty: String },
}

fn rust_type(c: &str) -> Result<&'static str, String> {
    Ok(match c.trim() {
        "lean_object*" | "lean_obj_arg" | "b_lean_obj_arg" | "lean_obj_res" | "b_lean_obj_res" => {
            "*mut lean_object"
        }
        "const lean_object*" => "*const lean_object",
        "uint8_t" => "u8",
        "uint16_t" => "u16",
        "uint32_t" => "u32",
        "uint64_t" => "u64",
        "size_t" => "usize",
        "double" => "f64",
        "float" => "f32",
        other => return Err(format!("unsupported C type `{other}`")),
    })
}

/// `LEAN_EXPORT` declarations of the generated C: name -> symbol.
fn parse_c(c: &str) -> BTreeMap<String, Sym> {
    let mut out = BTreeMap::new();
    for line in c.lines() {
        let Some(rest) = line.strip_prefix("LEAN_EXPORT ") else {
            continue;
        };
        if let Some(open) = rest.find('(')
            && (rest.ends_with(");") || rest.ends_with("){") || rest.ends_with(") {"))
            && !rest[..open].contains('=')
        {
            let head = &rest[..open];
            let Some(sp) = head.rfind([' ', '*']) else {
                continue;
            };
            let name = head[sp + 1..].to_string();
            let ret = head[..=sp].trim().to_string();
            let close = rest.rfind(')').unwrap();
            let params: Vec<String> = rest[open + 1..close]
                .split(',')
                .map(|p| p.trim())
                .filter(|p| !p.is_empty() && *p != "void")
                .map(|p| {
                    // Drop the parameter name of a definition (`uint8_t builtin`): keep what
                    // maps to a type.
                    let p = p.trim();
                    if rust_type(p).is_ok() {
                        return p.to_string();
                    }
                    match p.rfind([' ', '*']) {
                        Some(i) => p[..=i].trim().to_string(),
                        None => p.to_string(),
                    }
                })
                .collect();
            out.entry(name).or_insert(Sym::Fn { ret, params });
        } else {
            let decl = rest
                .split('=')
                .next()
                .unwrap()
                .trim()
                .trim_end_matches(';')
                .trim();
            let Some(sp) = decl.rfind([' ', '*']) else {
                continue;
            };
            let name = decl[sp + 1..].to_string();
            let ty = decl[..=sp].trim().to_string();
            out.entry(name).or_insert(Sym::Global { ty });
        }
    }
    out
}

fn opt(args: &[String], key: &str) -> Option<String> {
    args.iter()
        .position(|a| a == key)
        .and_then(|i| args.get(i + 1).cloned())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let module = opt(&args, "--module").ok_or(USAGE)?;
    let lean_build = PathBuf::from(
        opt(&args, "--lean-build").unwrap_or("target/lean4/build/release/stage1".into()),
    );
    let obj_dir = PathBuf::from(opt(&args, "--obj").unwrap_or("target/slean/obj".into()));
    let rel: PathBuf = module.split('.').collect();
    let c_file = lean_build.join("lib/temp").join(&rel).with_extension("c");
    let o_file = obj_dir.join(&rel).with_extension("o");
    let c = std::fs::read_to_string(&c_file).map_err(|e| format!("{}: {e}", c_file.display()))?;
    let defs = crate::symbols::object_definitions(&o_file)?;

    // Everything else that is linked: the other modules, Lean's C++, Lake's driver.
    let mut referenced: BTreeSet<String> = BTreeSet::new();
    let mut objs = Vec::new();
    util::walk(&obj_dir, &mut objs);
    for o in objs
        .iter()
        .filter(|o| o.extension().is_some_and(|e| e == "o") && **o != o_file)
    {
        referenced.extend(crate::symbols::object_undefined(o)?);
    }
    for l in [
        "lib/temp/libleanshell.a",
        "lib/lean/libleancpp.a",
        "lib/lean/libleanrt.a",
        "lib/lean/libcadical.a",
    ] {
        let p = lean_build.join(l);
        if p.is_file() {
            for m in crate::symbols::Library::read(&p)?.members {
                referenced.extend(m.undefined);
            }
        }
    }
    let init = module.replace('.', "_");
    let is_init = |s: &str| {
        s == format!("initialize_{init}")
            || s == format!("runtime_initialize_{init}")
            || s == format!("meta_initialize_{init}")
    };
    let is_public_decl = |s: &str| {
        let base = s.strip_suffix("___boxed").unwrap_or(s);
        base.starts_with("l_") && !base.starts_with("l___private") && !base.contains("___")
    };
    let required: Vec<&String> = defs
        .iter()
        .filter(|s| referenced.contains(*s) || is_init(s) || is_public_decl(s))
        .collect();
    let required_names: BTreeSet<String> = required.iter().map(|s| s.to_string()).collect();
    let syms = parse_c(&c);
    // Symbols the port's other files define: what its crate's rlib defines, minus what the
    // current skeleton (`--out`) defines.
    let mut ported: BTreeSet<String> = BTreeSet::new();
    let mut submodules: Vec<String> = Vec::new();
    if let Some(dir) = opt(&args, "--port-dir") {
        let out_file = opt(&args, "--out")
            .map(PathBuf::from)
            .ok_or("--port-dir needs --out")?;
        let krate = opt(&args, "--crate").ok_or("--port-dir needs --crate (the port's package)")?;
        let mut files = Vec::new();
        util::walk(Path::new(&dir), &mut files);
        for f in files
            .iter()
            .filter(|f| f.extension().is_some_and(|e| e == "rs"))
        {
            if let Some(stem) = f.file_stem().and_then(|s| s.to_str()) {
                if f.parent() == Some(Path::new(&dir)) && stem != "mod" && *f != out_file {
                    submodules.push(stem.to_string());
                }
            }
        }
        let skeleton = std::fs::read_to_string(&out_file).unwrap_or_default();
        let mut own: BTreeSet<String> = BTreeSet::new();
        for line in skeleton.lines() {
            let l = line.trim_start();
            let l = l.strip_prefix("pub unsafe extern \"C\" ").unwrap_or(l);
            let name = l
                .strip_prefix("fn ")
                .or_else(|| l.strip_prefix("pub static mut "))
                .map(|r| {
                    r.split(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_'))
                        .next()
                        .unwrap_or("")
                });
            if let Some(n) = name.filter(|n| !n.is_empty()) {
                own.insert(n.to_string());
            }
        }
        // A crate that does not build (a file defines what the skeleton still forwards) leaves the
        // text scan below alone.
        ported = match crate_defined_symbols(&krate) {
            Ok(defined) => defined.into_iter().filter(|s| !own.contains(s)).collect(),
            Err(e) => {
                // What the current skeleton does not define was ported before.
                eprintln!(
                    "port-skeleton: {e}; keeping what {} does not forward",
                    out_file.display()
                );
                required_names
                    .iter()
                    .filter(|s| !own.contains(*s))
                    .cloned()
                    .collect()
            }
        };
        // `fn` definitions in the port's files (those the rlib lacks: files not declared yet, or a
        // crate that does not build); macro-generated ones come from the rlib.
        for f in files
            .iter()
            .filter(|f| f.extension().is_some_and(|e| e == "rs") && **f != out_file)
        {
            let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
            let text = strip_extern_blocks(&text);
            for piece in text.split("fn ").skip(1) {
                let name: String = piece
                    .chars()
                    .take_while(|ch| ch.is_ascii_alphanumeric() || *ch == '_')
                    .collect();
                if piece[name.len()..].starts_with('(') && required_names.contains(&name) {
                    ported.insert(name);
                }
            }
        }
    }

    let mut out = String::new();
    writeln!(
        out,
        "//! Port of Lean v4.36.0's `{module}` (forwarding skeleton from `cargo xtask port-skeleton`): \
         {} required symbols.",
        required.len()
    )
    .unwrap();
    writeln!(out, "\nuse slean_rt::lean::*;\n").unwrap();
    submodules.sort();
    for m in &submodules {
        writeln!(out, "mod {m};").unwrap();
    }
    writeln!(out, "\npub(crate) const MODULE: &str = \"{module}\";\n").unwrap();
    let mut globals = Vec::new();
    let mut entry = Vec::new();
    let mut inits = Vec::new();
    writeln!(
        out,
        "/// The symbols this port must define.\npub const REQUIRED: usize = {};\n",
        required.len()
    )
    .unwrap();
    writeln!(out, "slean_leanobj::forward! {{").unwrap();
    let mut real = 0;
    for s in &required {
        if ported.contains(s.as_str()) {
            real += 1;
            continue;
        }
        match syms.get(s.as_str()) {
            Some(Sym::Fn { ret, params }) => {
                let ps: Vec<&str> = params
                    .iter()
                    .map(|p| rust_type(p))
                    .collect::<Result<_, _>>()
                    .map_err(|e| format!("{s}: {e}"))?;
                let r = if ret == "void" {
                    "()"
                } else {
                    rust_type(ret).map_err(|e| format!("{s}: {e}"))?
                };
                if is_init(s) {
                    inits.push(s.to_string());
                    continue;
                }
                let args: Vec<String> = (0..ps.len()).map(|i| format!("a{i}: {}", ps[i])).collect();
                writeln!(out, "    fn {s}({}) -> {r};", args.join(", ")).unwrap();
            }
            Some(Sym::Global { ty }) => {
                let t = rust_type(ty).map_err(|e| format!("{s}: {e}"))?;
                let zero = if t.starts_with('*') {
                    "std::ptr::null_mut()".to_string()
                } else {
                    "0".to_string()
                };
                let zero = if t == "*const lean_object" {
                    "std::ptr::null()".to_string()
                } else {
                    zero
                };
                globals.push((s.to_string(), t, zero));
                entry.push(format!("&raw const {s} as *const ()"));
            }
            None => {
                return Err(format!(
                    "{s}: no LEAN_EXPORT declaration in {}",
                    c_file.display()
                ));
            }
        }
    }
    writeln!(out, "}}\n").unwrap();
    for (g, t, zero) in &globals {
        writeln!(
            out,
            "#[unsafe(no_mangle)]\npub static mut {g}: {t} = {zero};\n"
        )
        .unwrap();
    }
    writeln!(
        out,
        "/// Copies the original's exported globals after its initializers ran.\n\
         unsafe fn copy_globals() {{\n    unsafe {{"
    )
    .unwrap();
    for (g, t, _) in &globals {
        writeln!(
            out,
            "        {g} = slean_leanobj::port::original_global_value::<{t}>(\"{g}\");"
        )
        .unwrap();
    }
    writeln!(out, "    }}\n}}\n").unwrap();
    for s in &inits {
        writeln!(
            out,
            "#[unsafe(no_mangle)]\npub unsafe extern \"C\" fn {s}(builtin: u8) -> *mut lean_object {{\n    \
             type F = unsafe extern \"C\" fn(u8) -> *mut lean_object;\n    \
             let r = unsafe {{ slean_leanobj::original!(F, \"{s}\")(builtin) }};\n    \
             unsafe {{ copy_globals() }};\n    r\n}}\n"
        )
        .unwrap();
        entry.push(format!("{s} as *const ()"));
    }
    writeln!(
        out,
        "/// Initializers and globals still taken from the original.\n\
         pub const FROM_ORIGINAL: usize = {};\n\n\
         /// Real Rust entry points over required ones, for `slean --slean-ported`.\n\
         pub fn status() -> (&'static str, usize, usize) {{\n    \
         (MODULE, REQUIRED - FORWARDED - FROM_ORIGINAL, REQUIRED)\n}}\n",
        inits.len() + globals.len()
    )
    .unwrap();
    writeln!(
        out,
        "/// Every entry point, referenced from the binary so the linker keeps them.\n\
         pub fn entry_points() -> Vec<*const ()> {{\n    let mut v = forwarders();\n{}    v.extend([\n        {}\n    ]);\n    v\n}}",
        submodules.iter().map(|m| format!("    v.extend({m}::entry_points());\n")).collect::<String>(),
        entry.join(",\n        ")
    )
    .unwrap();
    match opt(&args, "--out") {
        Some(f) => std::fs::write(&f, out).map_err(|e| format!("{f}: {e}"))?,
        None => print!("{out}"),
    }
    eprintln!(
        "port-skeleton: {module}: {} required symbols ({} globals) of {} defined; {real} already in Rust",
        required.len(),
        globals.len(),
        defs.len()
    );
    let _ = Path::new("");
    Ok(())
}

/// The C symbols the rlib of workspace package `krate` defines, from a dev-profile build (the
/// release profile's LTO leaves rlibs without symbol tables).
fn crate_defined_symbols(krate: &str) -> Result<BTreeSet<String>, String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let out = std::process::Command::new(&cargo)
        .current_dir(util::repo_root())
        .args([
            "build",
            "-p",
            krate,
            "--message-format=json-render-diagnostics",
        ])
        .env_remove("SLEAN_LINK_ARGS")
        .stderr(std::process::Stdio::inherit())
        .output()
        .map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(format!("cargo build -p {krate} failed"));
    }
    let mut symbols = BTreeSet::new();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let Ok(msg) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if msg["reason"] != "compiler-artifact"
            || msg["target"]["name"].as_str() != Some(&krate.replace('-', "_"))
        {
            continue;
        }
        for f in msg["filenames"].as_array().into_iter().flatten() {
            if let Some(f) = f.as_str().filter(|f| f.ends_with(".rlib")) {
                symbols.extend(crate::symbols::Library::read_lenient(Path::new(f))?.defined());
            }
        }
    }
    Ok(symbols)
}

/// `text` without its `extern "C" { ... }` blocks, which declare the symbols a port calls.
fn strip_extern_blocks(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find("extern \"C\" {") {
        out.push_str(&rest[..i]);
        let body = &rest[i + "extern \"C\" {".len()..];
        let mut depth = 1;
        let mut end = body.len();
        for (j, ch) in body.char_indices() {
            match ch {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        end = j + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        rest = &body[end..];
    }
    out.push_str(rest);
    out
}
