//! `cargo xtask downstream-api`: which declarations of Lean's implementation (modules under
//! `Lean.` and `Lake.`) the libraries built with Mathlib use, from their declarations' types
//! and values (proofs included) and from their compiled IR, written to
//! `porting/downstream-api.json` for PORTING.md (the frontend's `cargo xtask porting` renders
//! it).

use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};
use slean_db::Db;
use slean_db::format::{ConstRec, kind, vis};
use slean_olean::closure::{SearchPath, mod_name};
use slean_term::{ExprId, ExprView, NameId, NameView, Terms, TermsMut};
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  downstream-api --mathlib <mathlib4 checkout> [--out FILE]
      Count the uses of Lean's implementation (Lean.*, Lake.*) by Mathlib and the libraries it
      builds with, from declaration values and from compiled IR, into
      porting/downstream-api.json (needs the checkout's built .olean files and
      $LEAN_SYSROOT).
";

/// A library: the module root names it holds, its revision.
struct Library {
    name: String,
    rev: String,
}

fn opt(args: &[String], key: &str) -> Option<String> {
    args.iter()
        .position(|a| a == key)
        .and_then(|i| args.get(i + 1).cloned())
}

fn git_rev(dir: &Path) -> Result<String, String> {
    let out = std::process::Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(["rev-parse", "HEAD"])
        .output()
        .map_err(|e| format!("git: {e}"))?;
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

/// The root module names of a build directory (`Foo.olean` or `Foo/`).
fn roots_of(lib: &Path) -> Vec<String> {
    let mut v: Vec<String> = std::fs::read_dir(lib)
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|e| {
            let p = e.path();
            if p.extension().is_some_and(|x| x == "olean") {
                p.file_stem().map(|s| s.to_string_lossy().into_owned())
            } else if p.is_dir() {
                p.file_name().map(|s| s.to_string_lossy().into_owned())
            } else {
                None
            }
        })
        .collect();
    v.sort();
    v.dedup();
    v
}

/// The components of a name, numbers in decimal.
fn comps(t: &impl Terms, mut n: NameId) -> Vec<String> {
    let mut v = Vec::new();
    loop {
        match t.name_view(n) {
            NameView::Anonymous => break,
            NameView::Str(p, s) => {
                v.push(t.str(s).to_string());
                n = p;
            }
            NameView::Num(p, k) => {
                v.push(k.to_string());
                n = p;
            }
        }
    }
    v.reverse();
    v
}

/// The constants an expression mentions (`Expr.getUsedConstants`, unordered).
fn used_constants(t: &impl Terms, e: ExprId, out: &mut FxHashSet<NameId>) {
    let mut seen: FxHashSet<ExprId> = FxHashSet::default();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        match t.expr_view(e) {
            ExprView::Const(c, _) => {
                out.insert(c);
            }
            ExprView::Proj(s, _, b) => {
                out.insert(s);
                stack.push(b);
            }
            ExprView::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => {
                stack.push(d);
                stack.push(b);
            }
            ExprView::Let(_, ty, v, b, _) => {
                stack.push(ty);
                stack.push(v);
                stack.push(b);
            }
            ExprView::MData(_, b) => stack.push(b),
            _ => {}
        }
    }
}

/// The functions an IR body calls (`Expr.fap`, `Expr.pap`).
fn ir_callees(b: &slean_ir::types::FnBody, out: &mut Vec<slean_ir::name::Name>) {
    use slean_ir::types::{Alt, Expr, Instr, Terminal};
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Fap(f, _) | Expr::Pap(f, _)) => out.push(f.clone()),
            Instr::Jdecl(_, _, body) => ir_callees(body, out),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            match a {
                Alt::Ctor(_, body) | Alt::Default(body) => ir_callees(body, out),
            }
        }
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let mathlib = PathBuf::from(opt(&args, "--mathlib").ok_or(USAGE)?);
    let out = PathBuf::from(opt(&args, "--out").unwrap_or("porting/downstream-api.json".into()));
    let sysroot = PathBuf::from(
        std::env::var_os("LEAN_SYSROOT").ok_or("set LEAN_SYSROOT to Lean v4.36.0's toolchain")?,
    );

    // Libraries: Mathlib's build directory and every package's, by module root.
    let mut libs: Vec<Library> = Vec::new();
    let mut lib_of_root: FxHashMap<String, usize> = FxHashMap::default();
    let mut dirs: Vec<PathBuf> = Vec::new();
    let manifest: Value = serde_json::from_str(
        &std::fs::read_to_string(mathlib.join("lake-manifest.json"))
            .map_err(|e| format!("lake-manifest.json: {e}"))?,
    )
    .map_err(|e| format!("lake-manifest.json: {e}"))?;
    let mut builds: Vec<(PathBuf, String)> =
        vec![(mathlib.join(".lake/build/lib/lean"), git_rev(&mathlib)?)];
    for p in manifest["packages"].as_array().into_iter().flatten() {
        let name = p["name"].as_str().unwrap_or_default();
        let rev = p["rev"].as_str().unwrap_or_default().to_string();
        builds.push((
            mathlib
                .join(".lake/packages")
                .join(name)
                .join(".lake/build/lib/lean"),
            rev,
        ));
    }
    for (dir, rev) in builds {
        for root in roots_of(&dir) {
            lib_of_root.entry(root.clone()).or_insert_with(|| {
                libs.push(Library {
                    name: root.clone(),
                    rev: rev.clone(),
                });
                libs.len() - 1
            });
        }
        dirs.push(dir);
    }
    dirs.push(sysroot.join("lib").join("lean"));
    let search = SearchPath::new(dirs.clone());

    eprintln!("downstream-api: building the database of Mathlib's closure");
    let (bytes, _) = slean_db::build(&search, &[mod_name("Mathlib")]).map_err(|e| e.to_string())?;
    let db = Db::from_vec(bytes).map_err(|e| e.to_string())?;
    let t = db.terms();

    // Module kinds: a downstream library, Lean's implementation, or neither (Init, Std, ...).
    let nmods = db.modules().len();
    let module_names: Vec<String> = (0..nmods as u32).map(|m| db.module_name(m)).collect();
    let root_of = |m: usize| module_names[m].split('.').next().unwrap_or("").to_string();
    let lib_of_module: Vec<Option<usize>> = (0..nmods)
        .map(|m| lib_of_root.get(&root_of(m)).copied())
        .collect();
    let is_lean_impl: Vec<bool> = (0..nmods)
        .map(|m| matches!(root_of(m).as_str(), "Lean" | "Lake"))
        .collect();
    // The module that defines each name (the environment's first copy).
    let consts = db.consts();
    let mut defining: FxHashMap<NameId, u32> = FxHashMap::default();
    for c in consts {
        defining.entry(NameId(c.name)).or_insert(c.module);
    }

    // Value references: per downstream declaration, the Lean declarations its type and value
    // mention.
    eprintln!("downstream-api: declaration values");
    let private: Vec<(u32, &ConstRec)> = consts
        .iter()
        .enumerate()
        .filter(|(_, c)| c.vis & vis::PRIVATE != 0 && lib_of_module[c.module as usize].is_some())
        .map(|(i, c)| (i as u32, c))
        .collect();
    use rayon::prelude::*;
    let per_decl: Vec<(usize, Vec<NameId>)> = private
        .par_iter()
        .map_init(
            || t.local(),
            |local, &(i, c)| {
                let mut used = FxHashSet::default();
                used_constants(t, ExprId(c.ty), &mut used);
                if c.kind == kind::THM {
                    if let Ok(p) = db.load_proof(i, local) {
                        used_constants(&*local, p, &mut used);
                    }
                    local.clear();
                } else if let Ok(ci) = db.constant(i)
                    && let Some(v) = ci.value()
                {
                    used_constants(t, *v, &mut used);
                }
                let lean: Vec<NameId> = used
                    .into_iter()
                    .filter(|n| defining.get(n).is_some_and(|&m| is_lean_impl[m as usize]))
                    .collect();
                (lib_of_module[c.module as usize].unwrap(), lean)
            },
        )
        .collect();
    let mut value_refs: FxHashMap<NameId, FxHashMap<usize, u64>> = FxHashMap::default();
    for (lib, names) in per_decl {
        for n in names {
            *value_refs.entry(n).or_default().entry(lib).or_default() += 1;
        }
    }

    // IR references: per downstream IR declaration, the Lean declarations it calls.
    eprintln!("downstream-api: compiled IR");
    let lookup = |n: &slean_ir::name::Name| -> Option<NameId> {
        // The longest prefix that is a constant of Lean's implementation (auxiliary IR
        // declarations such as `f._boxed` or `f._lam_1` count for `f`).
        let mut l = t.local();
        let mut ids = Vec::new();
        let mut cur = NameId::ANONYMOUS;
        for c in n.comps() {
            cur = match c {
                slean_ir::name::Comp::Str(s) => l.mk_name_str(cur, s),
                slean_ir::name::Comp::Num(k) => l.mk_name_num(cur, *k),
            };
            if cur.is_local() {
                break;
            }
            ids.push(cur);
        }
        ids.into_iter()
            .rev()
            .find(|n| defining.get(n).is_some())
            .filter(|n| is_lean_impl[defining[n] as usize])
    };
    let per_module: Vec<(usize, Vec<NameId>)> = (0..nmods)
        .into_par_iter()
        .filter_map(|m| {
            let lib = lib_of_module[m]?;
            let rel: PathBuf = module_names[m].split('.').collect();
            let olean = dirs
                .iter()
                .map(|d| d.join(&rel).with_extension("olean"))
                .find(|p| p.is_file())?;
            let ir_file = olean.with_extension("ir");
            let ir = if ir_file.is_file() {
                slean_ir::load::read_ir_file(&ir_file)
            } else {
                slean_ir::load::read_olean(&olean)
            }
            .ok()?;
            let mut names = Vec::new();
            for d in &ir.decls {
                if let slean_ir::types::Decl::Fdecl { body, .. } = d {
                    let mut callees = Vec::new();
                    ir_callees(body, &mut callees);
                    let set: FxHashSet<NameId> = callees.iter().filter_map(lookup).collect();
                    names.extend(set);
                }
            }
            Some((lib, names))
        })
        .collect();
    let mut ir_refs: FxHashMap<NameId, FxHashMap<usize, u64>> = FxHashMap::default();
    for (lib, names) in per_module {
        for n in names {
            *ir_refs.entry(n).or_default().entry(lib).or_default() += 1;
        }
    }

    // Output, most used first.
    let mut all: Vec<NameId> = value_refs.keys().chain(ir_refs.keys()).copied().collect();
    all.sort_unstable();
    all.dedup();
    let total = |n: &NameId| -> u64 {
        value_refs.get(n).map_or(0, |m| m.values().sum())
            + ir_refs.get(n).map_or(0, |m| m.values().sum())
    };
    let mut rows: Vec<(u64, String, NameId)> = all
        .iter()
        .map(|n| (total(n), comps(t, *n).join("."), *n))
        .collect();
    rows.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let counts = |m: Option<&FxHashMap<usize, u64>>| -> Value {
        let mut v: Vec<(&str, u64)> = m
            .into_iter()
            .flatten()
            .map(|(&l, &c)| (libs[l].name.as_str(), c))
            .collect();
        v.sort();
        Value::Object(
            v.into_iter()
                .map(|(k, c)| (k.to_string(), json!(c)))
                .collect(),
        )
    };
    let decls: Vec<Value> = rows
        .iter()
        .map(|(_, name, n)| {
            json!({
                "name": name,
                "module": module_names[defining[n] as usize],
                "value_refs": counts(value_refs.get(n)),
                "ir_refs": counts(ir_refs.get(n)),
            })
        })
        .collect();
    // The libraries with modules in the closure.
    let present: FxHashSet<usize> = lib_of_module.iter().flatten().copied().collect();
    let mut libraries = serde_json::Map::new();
    for (i, l) in libs.iter().enumerate() {
        if present.contains(&i) {
            libraries.insert(l.name.clone(), json!(l.rev));
        }
    }
    let doc = json!({
        "lean": "v4.36.0",
        "libraries": libraries,
        "declarations": decls,
    });
    if let Some(parent) = out.parent() {
        std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    let text = serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())? + "\n";
    std::fs::write(&out, text).map_err(|e| format!("{}: {e}", out.display()))?;
    eprintln!(
        "downstream-api: {} declarations of Lean's implementation used ({} by values, {} by IR) -> {}",
        rows.len(),
        value_refs.len(),
        ir_refs.len(),
        out.display()
    );
    Ok(())
}
