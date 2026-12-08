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
use rustc_hash::{FxHashMap, FxHashSet};
use slean_ir::decode::{Decoder, View};
use slean_ir::fileenv::FileEnv;
use slean_ir::interp::Env;
use slean_ir::load::{FileObj, ext_entries, find_module_file};
use slean_ir::name::{IrPhases, Name, module_init_fn_name};
use slean_ir::types::{Decl, Expr, ExternEntry, FnBody, Instr, Terminal};
use slean_olean::{Image, ModuleData};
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

// ---------------------------------------------------------------------------------------------
// The fixed-layout inventory (PORT-DESIGN.md §2, "Layouts"): which constructors and fields compiled
// code builds, matches and reads, from the mono-phase LCNF the .olean files keep for every compiled
// declaration (`Lean.Compiler.LCNF.monoExt`, whose private entries hold all of them; IR drops the
// type name of a projection, LCNF keeps it). LCNF objects, v4.36.0's `LCNF/Basic.lean` (proof fields
// erased, `FVarId` a single-field structure, so a `Name`):
// - `Decl`: `[toSignature, value, inlineAttr?]`; `Signature`: `[name, levelParams, type, params]`;
//   `DeclValue`: `code [c]` (0), `extern` (1).
// - `Code`: `let [decl, k]` (0), `fun [decl, k]` (1), `jp [decl, k]` (2), `jmp [fvar, args]` (3),
//   `cases [cases]` (4), `return [fvar]` (5), `unreach [type]` (6).
// - `LetDecl`: `[fvarId, binderName, type, value]`; `FunDecl.mk`: `[fvarId, binderName, params,
//   type, value]`; `Param`: `[fvarId, binderName, type]` + `borrow`.
// - `LetValue`: `lit` (0), `erased` (1), `proj [typeName, idx, struct]` (2), `const [declName, us,
//   args]` (3), `fvar [fvarId, args]` (4).
// - `Cases.mk`: `[typeName, resultType, discr, alts]`; `Alt`: `alt [ctorName, params, code]` (0),
//   `default [code]` (2). `Arg`: `erased` (0), `fvar [fvarId]` (1), `type [e]` (2).

/// What one module's code does with one layout, before names are resolved.
enum LayoutEvent {
    /// `proj typeName idx`.
    Proj(String, u32),
    /// A `cases` alternative on a constructor, with the indices of the fields it binds and uses.
    Match(String, String, Vec<u32>),
    /// An application of a constructor (a `const` of a name with a constructor layout).
    Build(String),
}

/// A `cases` alternative seen before the code's variable uses are all known: type, constructor,
/// and the fields it binds (index, variable).
type PendingMatch = (String, String, Vec<(u32, Name)>);

/// How modules use one constructor's layout.
#[derive(Clone, Debug, Default)]
pub struct CtorUse {
    /// Modules applying the constructor (every field built).
    pub built: BTreeMap<String, u32>,
    /// Modules matching on it (`cases` alternatives).
    pub matched: BTreeMap<String, u32>,
    /// Per field (index among the constructor's fields, parameters excluded): the modules
    /// reading it, by projection or as a field a match binds and uses.
    pub reads: BTreeMap<u32, BTreeMap<String, u32>>,
}

/// The fixed-layout inventory: by type, by constructor, how compiled code uses it.
pub struct LayoutInventory {
    pub modules: usize,
    /// LCNF declarations read.
    pub decls: usize,
    pub types: BTreeMap<String, BTreeMap<String, CtorUse>>,
}

fn arg_fvar<V: View>(a: V, d: &mut Decoder, used: &mut FxHashSet<Name>) -> Result<(), String> {
    if !a.is_scalar() && a.tag().map_err(|e| e.to_string())? == 1 {
        used.insert(
            d.name(a.field(0).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?,
        );
    }
    Ok(())
}

/// The layout events of one LCNF declaration's code (`code`, a `Code` object).
fn lcnf_events<V: View>(
    code: V,
    d: &mut Decoder,
    is_ctor: &dyn Fn(&str) -> bool,
    out: &mut Vec<LayoutEvent>,
) -> Result<(), String> {
    let err = |e: slean_ir::decode::DecodeError| e.to_string();
    // First the variables the code uses, so that a match counts only the fields it uses.
    let mut used: FxHashSet<Name> = FxHashSet::default();
    // Matches found: type, constructor, and the fields bound (index, variable).
    let mut matches: Vec<PendingMatch> = Vec::new();
    let mut stack = vec![code];
    while let Some(c) = stack.pop() {
        match c.tag().map_err(err)? {
            0 => {
                let v = c.field(0).map_err(err)?.field(3).map_err(err)?;
                if !v.is_scalar() {
                    match v.tag().map_err(err)? {
                        2 => {
                            let ty = d.name(v.field(0).map_err(err)?).map_err(err)?.to_string();
                            let idx = v.field(1).map_err(err)?;
                            let idx = if idx.is_scalar() {
                                idx.unbox() as u32
                            } else {
                                u32::MAX
                            };
                            used.insert(d.name(v.field(2).map_err(err)?).map_err(err)?);
                            out.push(LayoutEvent::Proj(ty, idx));
                        }
                        3 => {
                            let f = d.name(v.field(0).map_err(err)?).map_err(err)?.to_string();
                            if is_ctor(&f) {
                                out.push(LayoutEvent::Build(f));
                            }
                            for a in v.field(2).map_err(err)?.array().map_err(err)? {
                                arg_fvar(a, d, &mut used)?;
                            }
                        }
                        4 => {
                            used.insert(d.name(v.field(0).map_err(err)?).map_err(err)?);
                            for a in v.field(1).map_err(err)?.array().map_err(err)? {
                                arg_fvar(a, d, &mut used)?;
                            }
                        }
                        _ => {}
                    }
                }
                stack.push(c.field(1).map_err(err)?);
            }
            1 | 2 => {
                stack.push(c.field(0).map_err(err)?.field(4).map_err(err)?);
                stack.push(c.field(1).map_err(err)?);
            }
            3 => {
                used.insert(d.name(c.field(0).map_err(err)?).map_err(err)?);
                for a in c.field(1).map_err(err)?.array().map_err(err)? {
                    arg_fvar(a, d, &mut used)?;
                }
            }
            4 => {
                let cs = c.field(0).map_err(err)?;
                let ty = d.name(cs.field(0).map_err(err)?).map_err(err)?.to_string();
                used.insert(d.name(cs.field(2).map_err(err)?).map_err(err)?);
                for alt in cs.field(3).map_err(err)?.array().map_err(err)? {
                    match alt.tag().map_err(err)? {
                        0 => {
                            let ctor = d.name(alt.field(0).map_err(err)?).map_err(err)?.to_string();
                            let mut bound = Vec::new();
                            for (i, p) in alt
                                .field(1)
                                .map_err(err)?
                                .array()
                                .map_err(err)?
                                .into_iter()
                                .enumerate()
                            {
                                bound.push((
                                    i as u32,
                                    d.name(p.field(0).map_err(err)?).map_err(err)?,
                                ));
                            }
                            matches.push((ty.clone(), ctor, bound));
                            stack.push(alt.field(2).map_err(err)?);
                        }
                        2 => stack.push(alt.field(0).map_err(err)?),
                        _ => stack.push(alt.field(1).map_err(err)?),
                    }
                }
            }
            5 => {
                used.insert(d.name(c.field(0).map_err(err)?).map_err(err)?);
            }
            _ => {}
        }
    }
    for (ty, ctor, bound) in matches {
        let fields = bound
            .into_iter()
            .filter(|(_, x)| used.contains(x))
            .map(|(i, _)| i)
            .collect();
        out.push(LayoutEvent::Match(ty, ctor, fields));
    }
    Ok(())
}

/// The layout events of a module: its LCNF declarations (`monoExt` in the deepest part of its
/// `.olean` chain), and how many there were.
fn module_layout_events(
    olean: &Path,
    is_ctor: &dyn Fn(&str) -> bool,
) -> Result<(Vec<LayoutEvent>, usize), String> {
    let img = Image::open_module(olean).map_err(|e| e.to_string())?;
    let md = ModuleData::read(&img, img.root()).map_err(|e| e.to_string())?;
    let Some(arr) =
        ext_entries(&img, &md, "Lean.Compiler.LCNF.monoExt").map_err(|e| e.to_string())?
    else {
        return Ok((Vec::new(), 0));
    };
    let decls = FileObj {
        img: &img,
        ptr: arr,
    }
    .array()
    .map_err(|e| e.to_string())?;
    let mut d = Decoder::new();
    let mut out = Vec::new();
    for decl in &decls {
        let value = decl.field(1).map_err(|e| e.to_string())?;
        if !value.is_scalar() && value.tag().map_err(|e| e.to_string())? == 0 {
            lcnf_events(
                value.field(0).map_err(|e| e.to_string())?,
                &mut d,
                is_ctor,
                &mut out,
            )?;
        }
    }
    Ok((out, decls.len()))
}

/// The fixed-layout inventory of the modules in `roots`' import closure on `search_path`, for
/// the types of `tdb` (Init, Std, Lean, Lake).
pub fn scan_layouts(
    roots: &[String],
    search_path: &[PathBuf],
    tdb: &crate::types::TypeDb,
) -> Result<LayoutInventory, String> {
    let roots: Vec<Name> = roots.iter().map(|r| Name::from_dotted(r)).collect();
    let env = FileEnv::open_modules(&roots, search_path)?;
    let infos = env.module_infos();
    let is_ctor = |f: &str| tdb.layouts.contains_key(f);
    let per_module: Vec<(String, Vec<LayoutEvent>, usize)> = infos
        .par_iter()
        .map(|m| -> Result<_, String> {
            let Some(olean) = find_module_file(search_path, &m.name, "olean") else {
                return Ok((m.name.to_string(), Vec::new(), 0));
            };
            let (ev, n) = module_layout_events(&olean, &is_ctor)
                .map_err(|e| format!("{}: {e}", olean.display()))?;
            Ok((m.name.to_string(), ev, n))
        })
        .collect::<Result<_, _>>()?;
    let decls = per_module.iter().map(|(_, _, n)| n).sum();
    // The constructor of a structure (the only one), for projections; `None` for other types.
    let mut struct_ctor: FxHashMap<String, Option<String>> = FxHashMap::default();
    let mut known: FxHashMap<String, bool> = FxHashMap::default();
    let mut types: BTreeMap<String, BTreeMap<String, CtorUse>> = BTreeMap::new();
    for (module, events, _) in per_module {
        for ev in events {
            match ev {
                LayoutEvent::Proj(ty, idx) => {
                    let c = struct_ctor
                        .entry(ty.clone())
                        .or_insert_with(|| {
                            tdb.inductive(&ty)
                                .filter(|i| i.ctors.len() == 1)
                                .map(|i| i.ctors[0].clone())
                        })
                        .clone();
                    let Some(c) = c else { continue };
                    let u = types.entry(ty).or_default().entry(c).or_default();
                    *u.reads
                        .entry(idx)
                        .or_default()
                        .entry(module.clone())
                        .or_insert(0) += 1;
                }
                LayoutEvent::Match(ty, ctor, fields) => {
                    let is_known = *known
                        .entry(ty.clone())
                        .or_insert_with(|| tdb.inductive(&ty).is_some());
                    if !is_known {
                        continue;
                    }
                    let u = types.entry(ty).or_default().entry(ctor).or_default();
                    *u.matched.entry(module.clone()).or_insert(0) += 1;
                    for i in fields {
                        *u.reads
                            .entry(i)
                            .or_default()
                            .entry(module.clone())
                            .or_insert(0) += 1;
                    }
                }
                LayoutEvent::Build(ctor) => {
                    let ty = ctor
                        .rsplit_once('.')
                        .map(|(t, _)| t.to_string())
                        .unwrap_or_default();
                    let u = types.entry(ty).or_default().entry(ctor).or_default();
                    *u.built.entry(module.clone()).or_insert(0) += 1;
                }
            }
        }
    }
    Ok(LayoutInventory {
        modules: infos.len(),
        decls,
        types,
    })
}

/// The names of a constructor's fields (its binders after the type's parameters).
fn ctor_field_names(tdb: &crate::types::TypeDb, ctor: &str, num_params: u32) -> Vec<String> {
    use slean_term::{ExprId, ExprView, Terms};
    let Some(rec) = tdb.record(ctor) else {
        return Vec::new();
    };
    let t = tdb.db.terms();
    let mut e = ExprId(tdb.db.consts()[rec as usize].ty);
    let mut k = 0u32;
    let mut out = Vec::new();
    while let ExprView::Pi(b, _, body, _) = t.expr_view(e) {
        if k >= num_params {
            out.push(tdb.name(b));
        }
        k += 1;
        e = body;
    }
    out
}

impl LayoutInventory {
    /// Writes `dir/<Module>.json` per module of `libraries` defining used types (one type per
    /// line: per constructor, its fields and the modules building, matching and reading them),
    /// and `dir/summary.json` (per used type of those libraries and of Init/Std: the number of
    /// modules building, matching and reading it, and its fields read outside its own library).
    pub fn write(
        &self,
        dir: &Path,
        libraries: &[&str],
        tdb: &crate::types::TypeDb,
        source: serde_json::Value,
    ) -> Result<usize, String> {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let mut by_module: BTreeMap<String, Vec<serde_json::Value>> = BTreeMap::new();
        let mut summary = Vec::new();
        for (ty, ctors) in &self.types {
            let Some(ind) = tdb.inductive(ty) else {
                continue;
            };
            let lib = library_of(&ind.module);
            let mut cs = Vec::new();
            let (mut builders, mut matchers, mut readers) = (
                FxHashSet::default(),
                FxHashSet::default(),
                FxHashSet::default(),
            );
            let mut outside: BTreeMap<String, BTreeMap<&str, u32>> = BTreeMap::new();
            for (ctor, u) in ctors {
                let names = ctor_field_names(tdb, ctor, ind.num_params);
                let field = |i: u32| {
                    names
                        .get(i as usize)
                        .cloned()
                        .unwrap_or_else(|| format!("#{i}"))
                };
                builders.extend(u.built.keys().cloned());
                matchers.extend(u.matched.keys().cloned());
                let mut reads = serde_json::Map::new();
                for (i, mods) in &u.reads {
                    readers.extend(mods.keys().cloned());
                    for (m, n) in mods {
                        if library_of(m) != lib {
                            *outside
                                .entry(field(*i))
                                .or_default()
                                .entry(library_of(m))
                                .or_insert(0) += n;
                        }
                    }
                    reads.insert(field(*i), serde_json::json!(mods));
                }
                cs.push(serde_json::json!({
                    "ctor": ctor,
                    "fields": names,
                    "built_by": u.built,
                    "matched_by": u.matched,
                    "field_reads": reads,
                }));
            }
            if libraries.contains(&lib) || lib == "Init" || lib == "Std" {
                summary.push(serde_json::json!({
                    "type": ty,
                    "module": ind.module,
                    "building_modules": builders.len(),
                    "matching_modules": matchers.len(),
                    "reading_modules": readers.len(),
                    "fields_read_outside_its_library": outside,
                }));
            }
            if libraries.contains(&lib) {
                by_module
                    .entry(ind.module.clone())
                    .or_default()
                    .push(serde_json::json!({ "type": ty, "ctors": cs }));
            }
        }
        for (module, types) in &by_module {
            let mut text = format!(
                "{{\"module\": {}, \"types\": [\n",
                serde_json::json!(module)
            );
            for (k, t) in types.iter().enumerate() {
                text.push_str(&t.to_string());
                text.push_str(if k + 1 < types.len() { ",\n" } else { "\n" });
            }
            text.push_str("]}\n");
            let path = dir.join(format!("{module}.json"));
            std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        let doc = serde_json::json!({
            "source": source,
            "scanned_modules": self.modules,
            "lcnf_declarations": self.decls,
            "types": summary,
        });
        let path = dir.join("summary.json");
        let text = serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())? + "\n";
        std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(by_module.len())
    }
}
