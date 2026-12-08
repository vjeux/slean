//! Typed calls, module skeletons and symbol forms from Lean's compiled IR (IR track; see the
//! crate documentation). Parameter and result types come from [`crate::types::TypeDb::rust_type`].
//!
//! [`scan_symbols`] is the symbol inventory (PORT-DESIGN.md §2, "Symbols"): every C symbol of one
//! module that another module's compiled code references, read from the IR of every module in the
//! import closure of the given roots (Mathlib and its dependencies, `Init`, `Std`, `Lean`, `Lake`).
//! A module's compiled code can leave the binary only once each of its referenced symbols is
//! defined in Rust. References inside a module are not counted: the module's code is replaced as a
//! whole.

use rayon::prelude::*;
use rustc_hash::FxHashMap;
use slean_ir::fileenv::FileEnv;
use slean_ir::interp::Env;
use slean_ir::name::{IrPhases, Name, module_init_fn_name};
use slean_ir::types::{Decl, Expr, ExternEntry, FnBody, Instr, Terminal};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// How compiled code reaches a symbol.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Form {
    /// A full application of a function: its entry point (its `@[export]` name, else its symbol
    /// stem; `_redArg` and other auxiliary declarations are functions of their own).
    Call,
    /// A partial application: the closure's code. After `ExplicitBoxing` the IR names the boxed
    /// declaration (`X._boxed`) wherever the function has one.
    Closure,
    /// A nullary declaration (a constant or closed term): the global variable holding its value.
    Global,
    /// An imported module's initializer, called by the importer's.
    Init,
    /// The C function implementing an `@[extern]` declaration (the runtime's, or a library's),
    /// called directly by compiled code; no Lean module defines it.
    Extern,
}

impl Form {
    pub fn as_str(self) -> &'static str {
        match self {
            Form::Call => "call",
            Form::Closure => "closure",
            Form::Global => "global",
            Form::Init => "init",
            Form::Extern => "extern",
        }
    }
}

/// One referenced symbol.
#[derive(Clone, Debug)]
pub struct SymbolUse {
    pub symbol: String,
    pub form: Form,
    /// The declaration it belongs to (the module, for [`Form::Init`]).
    pub decl: String,
    /// For a call: the boxed entry point (`<symbol>___boxed`) the interpreter calls instead when
    /// it exists (`lookup_symbol` prefers it), so an interpreted caller references it too.
    pub boxed: Option<String>,
    /// References, by referencing module.
    pub refs: BTreeMap<String, u32>,
}

/// The inventory: by defining module, its referenced symbols.
pub struct Inventory {
    /// The modules scanned, in import order.
    pub modules: Vec<String>,
    /// Defining module → symbol → use.
    pub by_module: BTreeMap<String, BTreeMap<String, SymbolUse>>,
    /// The number of IR declarations read.
    pub decls: usize,
}

/// The C entry of an `@[extern]` declaration for the C backend, if any.
fn c_extern_entry(ext: &[ExternEntry]) -> Option<&ExternEntry> {
    ext.iter().find(|e| match e {
        ExternEntry::Adhoc(b) | ExternEntry::Inline(b, _) | ExternEntry::Standard(b, _) => {
            let s = b.to_string();
            s == "c" || s == "all"
        }
        ExternEntry::Opaque => false,
    })
}

/// A reference found in a body: the declaration and how it is used.
enum Use {
    Full(Name),
    Nullary(Name),
    Partial(Name),
}

fn uses(b: &FnBody, out: &mut Vec<Use>) {
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Fap(f, ys)) if ys.is_empty() => {
                out.push(Use::Nullary(f.clone()))
            }
            Instr::Vdecl(_, _, Expr::Fap(f, _)) => out.push(Use::Full(f.clone())),
            Instr::Vdecl(_, _, Expr::Pap(f, _)) => out.push(Use::Partial(f.clone())),
            Instr::Jdecl(_, _, v) => uses(v, out),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            uses(a.body(), out);
        }
    }
}

/// The modules of `roots`' import closure on `search_path` (each root a module whose `.olean` is
/// on it), their IR read, and every cross-module symbol reference resolved.
pub fn scan_symbols(roots: &[String], search_path: &[PathBuf]) -> Result<Inventory, String> {
    let roots: Vec<Name> = roots.iter().map(|r| Name::from_dotted(r)).collect();
    let env = FileEnv::open_modules(&roots, search_path)?;
    let infos = env.module_infos();
    let module_of: FxHashMap<&Name, usize> = infos
        .iter()
        .enumerate()
        .flat_map(|(i, m)| m.decls.iter().map(move |d| (d, i)))
        .collect();
    let index_of: FxHashMap<&Name, usize> = infos
        .iter()
        .enumerate()
        .map(|(i, m)| (&m.name, i))
        .collect();
    let decl_count: usize = infos.iter().map(|m| m.decls.len()).sum();
    // Per referencing module: (defining module, symbol use) pairs.
    let found: Vec<Vec<(usize, SymbolUse)>> = (0..infos.len())
        .into_par_iter()
        .map(|i| -> Result<Vec<(usize, SymbolUse)>, String> {
            let me = infos[i].name.to_string();
            let mut out = Vec::new();
            let mut add = |target: usize, symbol: String, form: Form, decl: String, boxed| {
                let mut refs = BTreeMap::new();
                refs.insert(me.clone(), 1);
                out.push((
                    target,
                    SymbolUse {
                        symbol,
                        form,
                        decl,
                        boxed,
                        refs,
                    },
                ));
            };
            for (imp, _, pkg) in &infos[i].imports {
                if let Some(&j) = index_of.get(imp) {
                    let sym = module_init_fn_name(imp, pkg.as_deref(), IrPhases::All);
                    add(j, sym, Form::Init, imp.to_string(), None);
                }
            }
            let mut found = Vec::new();
            for d in &infos[i].decls {
                if let Decl::Fdecl { body, .. } =
                    env.decl(d).ok_or("indexed declaration missing")??
                {
                    uses(&body, &mut found);
                }
            }
            for u in found {
                let (f, form) = match u {
                    Use::Full(f) => (f, Form::Call),
                    Use::Nullary(f) => (f, Form::Global),
                    Use::Partial(f) => (f, Form::Closure),
                };
                let Some(&j) = module_of.get(&f) else {
                    continue;
                };
                if j == i {
                    continue;
                }
                let decl = env.decl(&f).ok_or("indexed declaration missing")??;
                let (symbol, form) = match &decl {
                    Decl::Extern { ext, .. } if form != Form::Closure => {
                        match c_extern_entry(ext) {
                            Some(ExternEntry::Standard(_, c)) => (c.clone(), Form::Extern),
                            // Inline C: no symbol.
                            Some(ExternEntry::Inline(..)) => continue,
                            _ => (c_name(&env, &f), form),
                        }
                    }
                    _ => (c_name(&env, &f), form),
                };
                let boxed = (form == Form::Call)
                    .then(|| f.str("_boxed"))
                    .filter(|b| module_of.contains_key(b))
                    .map(|b| c_name(&env, &b));
                add(j, symbol, form, f.to_string(), boxed);
            }
            Ok(out)
        })
        .collect::<Result<_, _>>()?;
    let mut by_module: BTreeMap<String, BTreeMap<String, SymbolUse>> = BTreeMap::new();
    for (target, u) in found.into_iter().flatten() {
        let entry = by_module
            .entry(infos[target].name.to_string())
            .or_default()
            .entry(u.symbol.clone())
            .or_insert_with(|| SymbolUse {
                refs: BTreeMap::new(),
                ..u.clone()
            });
        for (m, n) in u.refs {
            *entry.refs.entry(m).or_insert(0) += n;
        }
    }
    Ok(Inventory {
        modules: infos.iter().map(|m| m.name.to_string()).collect(),
        by_module,
        decls: decl_count,
    })
}

/// The C symbol of a declaration's entry point: its `@[export]` name, else its symbol stem.
fn c_name(env: &FileEnv, f: &Name) -> String {
    env.export_name(f).unwrap_or_else(|| env.symbol_stem(f))
}

/// The first component of a module name (its library: `Mathlib`, `Lean`, `Init`, ...).
pub fn library_of(module: &str) -> &str {
    module.split('.').next().unwrap_or(module)
}

impl Inventory {
    /// Writes `dir/<Module>.json` for each defining module whose library is in `libraries` (one
    /// symbol per line), and `dir/summary.json`: every defining module of those libraries and of
    /// `Init`/`Std` with its counts, and the totals by defining library. `source` describes the
    /// inputs (recorded in the summary).
    pub fn write(
        &self,
        dir: &Path,
        libraries: &[&str],
        source: serde_json::Value,
    ) -> Result<usize, String> {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let mut summary = Vec::new();
        let mut totals: BTreeMap<&str, (usize, u64)> = BTreeMap::new();
        let mut written = 0;
        for (module, syms) in &self.by_module {
            let lib = library_of(module);
            let mut by_form: BTreeMap<&str, usize> = BTreeMap::new();
            let mut by_lib: BTreeMap<&str, u64> = BTreeMap::new();
            for u in syms.values() {
                *by_form.entry(u.form.as_str()).or_insert(0) += 1;
                for (m, n) in &u.refs {
                    *by_lib.entry(library_of(m)).or_insert(0) += *n as u64;
                }
            }
            let t = totals.entry(lib).or_insert((0, 0));
            t.0 += syms.len();
            t.1 += by_lib.values().sum::<u64>();
            if libraries.contains(&lib) || lib == "Init" || lib == "Std" {
                summary.push(serde_json::json!({
                    "module": module,
                    "symbols": syms.len(),
                    "by_form": by_form,
                    "references_by_library": by_lib,
                }));
            }
            if !libraries.contains(&lib) {
                continue;
            }
            let mut list: Vec<&SymbolUse> = syms.values().collect();
            list.sort_by(|a, b| a.symbol.cmp(&b.symbol));
            let mut text = format!(
                "{{\"module\": {}, \"symbols\": [\n",
                serde_json::json!(module)
            );
            for (k, u) in list.iter().enumerate() {
                let mut by_lib: BTreeMap<&str, u32> = BTreeMap::new();
                for (m, n) in &u.refs {
                    *by_lib.entry(library_of(m)).or_insert(0) += n;
                }
                let line = serde_json::json!({
                    "symbol": u.symbol,
                    "form": u.form.as_str(),
                    "decl": u.decl,
                    "boxed": u.boxed,
                    "references": u.refs.values().map(|n| *n as u64).sum::<u64>(),
                    "modules": u.refs.len(),
                    "by_library": by_lib,
                });
                text.push_str(&line.to_string());
                text.push_str(if k + 1 < list.len() { ",\n" } else { "\n" });
            }
            text.push_str("]}\n");
            let path = dir.join(format!("{module}.json"));
            std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
            written += 1;
        }
        let totals: BTreeMap<&str, serde_json::Value> = totals
            .into_iter()
            .map(|(l, (s, r))| (l, serde_json::json!({ "symbols": s, "references": r })))
            .collect();
        let doc = serde_json::json!({
            "source": source,
            "scanned_modules": self.modules.len(),
            "ir_declarations": self.decls,
            "totals_by_defining_library": totals,
            "defining_modules": summary,
        });
        let path = dir.join("summary.json");
        let text = serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())? + "\n";
        std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(written)
    }
}
