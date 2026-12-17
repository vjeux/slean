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

/// Resolves `name`'s `.olean` path on `search_path`: an `.olean` file directly, else a `.slean`
/// module or `.store.slean` entry materialized through `slean_db::native::resolve` (spec 038 FR3,
/// spec 036 FR2).
pub(crate) fn resolve_olean(search_path: &[PathBuf], name: &Name) -> Option<PathBuf> {
    if let Some(p) = find_module_file(search_path, name, "olean") {
        return Some(p);
    }
    let comps: Vec<String> = name
        .comps()
        .iter()
        .map(|c| match c {
            slean_ir::name::Comp::Str(s) => s.to_string(),
            slean_ir::name::Comp::Num(n) => n.to_string(),
        })
        .collect();
    search_path
        .iter()
        .find_map(|dir| slean_db::native::resolve(search_path, dir, &comps))
        .and_then(Result::ok)
}

/// Resolves `name`'s `.ir` path on `search_path`: a loose `.ir` file, else the `.ir` part stored
/// beside `resolve_olean` in the content-addressed `.slean-regions` cache.
pub(crate) fn resolve_ir(search_path: &[PathBuf], name: &Name) -> Option<PathBuf> {
    if let Some(p) = find_module_file(search_path, name, "ir") {
        return Some(p);
    }
    let olean = resolve_olean(search_path, name)?;
    let ir = olean.with_extension("ir");
    (ir.is_file() || slean_olean::archive::read_content_addressed(&ir).is_some()).then_some(ir)
}

/// The IR of `module` on `search_path`: its `.ir` for a module-system module (the full IR), else
/// its `.olean` (or `.slean` / `.store.slean` equivalent).
pub fn module_ir(
    search_path: &[PathBuf],
    module: &str,
) -> Result<slean_ir::load::ModuleIr, String> {
    let name = Name::from_dotted(module);
    if let Some(ir) = resolve_ir(search_path, &name) {
        return slean_ir::load::read_ir_file(&ir).map_err(|e| format!("{}: {e}", ir.display()));
    }
    let olean =
        resolve_olean(search_path, &name).ok_or_else(|| format!("module {module} not found"))?;
    slean_ir::load::read_olean(&olean).map_err(|e| format!("{}: {e}", olean.display()))
}

/// A declaration a module's initializer runs (`emitDeclInit` in `LCNF/EmitC.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitEntry {
    /// An `IO Unit` action (when `init_fn` is `None`), else the global receiving `init_fn`'s
    /// result.
    pub decl: Name,
    pub init_fn: Option<Name>,
    /// `[builtin_init]` (run by the compiled initializer only) rather than `[init]`.
    pub builtin: bool,
    /// A `meta` declaration: a module-system module runs it in its comptime initializer
    /// (`meta_initialize_<M>`), the others in its runtime one (`runtime_initialize_<M>`).
    pub meta: bool,
}

/// `(decl, initFn)` pairs of an init attribute's entries; an anonymous `initFn` is `None`.
fn init_pairs<V: View>(entries: Vec<V>, builtin: bool) -> Result<Vec<InitEntry>, String> {
    let mut d = Decoder::new();
    let err = |e: slean_ir::decode::DecodeError| e.to_string();
    entries
        .into_iter()
        .map(|e| {
            let decl = d.name(e.field(0).map_err(err)?).map_err(err)?;
            let f = d.name(e.field(1).map_err(err)?).map_err(err)?;
            let init_fn = (!f.is_anonymous()).then_some(f);
            Ok(InitEntry {
                decl,
                init_fn,
                builtin,
                meta: false,
            })
        })
        .collect()
}

/// The entries of extension `ext` in a module's `.olean` chain (empty when it has none).
fn olean_entries<'a>(
    img: &'a Image,
    md: &ModuleData,
    ext: &str,
) -> Result<Vec<FileObj<'a>>, String> {
    match ext_entries(img, md, ext).map_err(|e| e.to_string())? {
        Some(arr) => FileObj { img, ptr: arr }.array().map_err(|e| e.to_string()),
        None => Ok(Vec::new()),
    }
}

/// A source position: line, column.
pub type Position = (usize, usize);

/// The start of each declaration's range (`Lean.declRangeExt`: `(Name × DeclarationRanges)`
/// pairs; `DeclarationRanges` is `[range, selectionRange]`, `DeclarationRange` is `[pos, ...]`,
/// `Position` is `[line, column]`).
fn decl_positions(img: &Image, md: &ModuleData) -> Result<FxHashMap<Name, (usize, usize)>, String> {
    let err = |e: slean_ir::decode::DecodeError| e.to_string();
    let mut d = Decoder::new();
    let mut out = FxHashMap::default();
    for e in olean_entries(img, md, "Lean.declRangeExt")? {
        let pos = e
            .field(1)
            .map_err(err)?
            .field(0)
            .map_err(err)?
            .field(0)
            .map_err(err)?;
        let (line, col) = (pos.field(0).map_err(err)?, pos.field(1).map_err(err)?);
        if line.is_scalar() && col.is_scalar() {
            let n = d.name(e.field(0).map_err(err)?).map_err(err)?;
            out.insert(n, (line.unbox(), col.unbox()));
        }
    }
    Ok(out)
}

/// spec 016 FR46: which of `names`, instances of `module` named like a derived instance
/// (`calls::constants::is_derived_instance`), an `instance` command wrote by hand. A
/// `deriving` clause's instance has its range (`Lean.declRangeExt`) on the clause (`deriving
/// Inhabited, BEq`); a hand-written one's starts at its command (`instance : BEq KVMap where`,
/// after any docstring, attributes and modifiers). A clause on a `def` or `abbrev` (delta
/// deriving) counts as hand-written: lean-derive's handlers derive inductive types and
/// structures. The source is the module's `.lean` next to its `.olean`'s toolchain
/// (`<root>/src/lean/…`, Lake's under `src/lean/lake/`) or the Lean checkout's
/// (`<root>/../../../src/…`, `src/lake/…`). A declaration with no range of its own takes its
/// parent's (`instBEqFoo.beq`); one with none, or a module with no source, is not counted
/// hand-written, so it stays lean-derive's.
pub fn hand_written(
    search_path: &[PathBuf],
    module: &str,
    names: &[Name],
) -> Result<FxHashSet<Name>, String> {
    let mut out = FxHashSet::default();
    if names.is_empty() {
        return Ok(out);
    }
    let name = Name::from_dotted(module);
    let olean =
        resolve_olean(search_path, &name).ok_or_else(|| format!("module {module} not found"))?;
    let img = Image::open_module(&olean).map_err(|e| format!("{}: {e}", olean.display()))?;
    let md = ModuleData::read(&img, img.root()).map_err(|e| e.to_string())?;
    let pos = decl_positions(&img, &md)?;
    // `<root>/lib/lean/<path>.olean`, or a `.slean` search_path root `<root>/lib/lean`.
    let rel = module.replace('.', "/") + ".lean";
    let mut candidate_roots: Vec<PathBuf> = Vec::new();
    if let Some(r) = olean
        .ancestors()
        .nth(module.split('.').count())
        .and_then(|lib| lib.parent())
        .and_then(|p| p.parent())
    {
        candidate_roots.push(r.to_path_buf());
    }
    for dir in search_path {
        if let Some(r) = dir.parent().and_then(|p| p.parent()) {
            candidate_roots.push(r.to_path_buf());
        }
    }
    let Some(source) = candidate_roots.iter().find_map(|root| {
        [
            root.join("src/lean").join(&rel),
            root.join("src/lean/lake").join(&rel),
            root.join("../../../src").join(&rel),
            root.join("../../../src/lake").join(&rel),
        ]
        .into_iter()
        .find_map(|p| std::fs::read_to_string(p).ok())
    }) else {
        return Ok(out);
    };
    let lines: Vec<&str> = source.lines().collect();
    for n in names {
        let mut at = Some(n.clone());
        let p = loop {
            match at {
                Some(a) if !a.is_anonymous() => match pos.get(&a) {
                    Some(&p) => break Some(p),
                    None => at = Some(a.prefix()),
                },
                _ => break None,
            }
        };
        let Some((line, col)) = p else { continue };
        let rest: String = lines
            .iter()
            .skip(line.saturating_sub(1))
            .take(40)
            .enumerate()
            .map(|(i, l)| {
                if i == 0 {
                    l.chars().skip(col).collect::<String>()
                } else {
                    (*l).to_string()
                }
            })
            .collect::<Vec<_>>()
            .join("\n");
        // A delta-derived instance (`def SuggestionStyle := Json deriving Inhabited, ToJson`):
        // its clause sits on a `def`/`abbrev` command, which lean-derive's handlers do not cover,
        // on the command's line or on a line of its own under it, indented (`def LMVarIdSet := …`
        // then `  deriving Inhabited, EmptyCollection`) or at column 0 (Std.Time's units:
        // `@[expose] def Offset : Type := UnitVal 86400` then `deriving Repr, Inhabited, …`): the
        // command a `deriving` clause continues is the nearest line above that starts at column 0.
        // A `deriving instance … for T` command is a command of its own and stays lean-derive's.
        let line_text = lines.get(line.saturating_sub(1)).copied().unwrap_or("");
        let clause = command_keyword(line_text) == Some("deriving")
            && !line_text
                .trim_start()
                .strip_prefix("deriving")
                .is_some_and(|r| r.trim_start().starts_with("instance"));
        let owner = if clause {
            lines[..line.saturating_sub(1)]
                .iter()
                .rev()
                .find(|l| !l.is_empty() && !l.starts_with(char::is_whitespace))
                .and_then(|l| command_keyword(l))
        } else {
            command_keyword(line_text)
        };
        if command_keyword(&rest).is_some_and(|k| matches!(k, "instance" | "def" | "abbrev"))
            || owner.is_some_and(|k| matches!(k, "def" | "abbrev"))
        {
            out.insert(n.clone());
        }
    }
    Ok(out)
}

/// The keyword of the command starting `text`, after its docstring, attributes and modifiers
/// (`/-- … -/ @[simp] private instance …` → `instance`).
fn command_keyword(text: &str) -> Option<&str> {
    const MODIFIERS: [&str; 10] = [
        "private",
        "protected",
        "public",
        "noncomputable",
        "partial",
        "unsafe",
        "nonrec",
        "scoped",
        "local",
        "meta",
    ];
    let mut t = text.trim_start();
    loop {
        if let Some(r) = t.strip_prefix("/--") {
            t = r.split_once("-/")?.1.trim_start();
        } else if let Some(r) = t.strip_prefix("@[") {
            // Attributes nest brackets (`@[implemented_by f, inline]`).
            let mut depth = 1usize;
            let mut end = None;
            for (i, ch) in r.char_indices() {
                match ch {
                    '[' => depth += 1,
                    ']' => {
                        depth -= 1;
                        if depth == 0 {
                            end = Some(i);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            t = r[end? + 1..].trim_start();
        } else {
            let word = t
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .next()
                .unwrap_or("");
            if word.is_empty() {
                return None;
            }
            if MODIFIERS.contains(&word) {
                t = t[word.len()..].trim_start();
                continue;
            }
            return Some(word);
        }
    }
}

/// Each declaration of `module` with a range (`Lean.declRangeExt`, in any part of its `.olean`
/// chain): its range's start and end positions, (line, codepoint column) each
/// (`DeclarationRanges` is `[range, selectionRange]`, `DeclarationRange` is `[pos, charUtf16,
/// endPos, endCharUtf16]`, `Position` is `[line, column]`), for `xtask port-drift`.
pub fn decl_ranges(
    search_path: &[PathBuf],
    module: &str,
) -> Result<BTreeMap<String, (Position, Position)>, String> {
    let name = Name::from_dotted(module);
    let olean =
        resolve_olean(search_path, &name).ok_or_else(|| format!("module {module} not found"))?;
    let img = Image::open_module(&olean).map_err(|e| format!("{}: {e}", olean.display()))?;
    let err = |e: slean_ir::decode::DecodeError| e.to_string();
    let pos = |o: FileObj| -> Result<Option<Position>, String> {
        let (line, col) = (o.field(0).map_err(err)?, o.field(1).map_err(err)?);
        Ok((line.is_scalar() && col.is_scalar()).then(|| (line.unbox(), col.unbox())))
    };
    let mut d = Decoder::new();
    let mut out = BTreeMap::new();
    for part in img.parts() {
        let md = ModuleData::read(&img, part.root()).map_err(|e| e.to_string())?;
        for e in olean_entries(&img, &md, "Lean.declRangeExt")? {
            let range = e.field(1).map_err(err)?.field(0).map_err(err)?;
            let start = pos(range.field(0).map_err(err)?)?;
            let end = pos(range.field(2).map_err(err)?)?;
            if let (Some(start), Some(end)) = (start, end) {
                let n = d.name(e.field(0).map_err(err)?).map_err(err)?;
                out.insert(n.to_string(), (start, end));
            }
        }
    }
    Ok(out)
}

/// The source line of each declaration of `module` with a range (`Lean.declRangeExt`), for a
/// generator naming a declaration's source (grammar-gen's `lean_src`).
pub fn decl_lines(
    search_path: &[PathBuf],
    module: &str,
) -> Result<BTreeMap<String, usize>, String> {
    let name = Name::from_dotted(module);
    let olean =
        resolve_olean(search_path, &name).ok_or_else(|| format!("module {module} not found"))?;
    let img = Image::open_module(&olean).map_err(|e| format!("{}: {e}", olean.display()))?;
    let md = ModuleData::read(&img, img.root()).map_err(|e| e.to_string())?;
    Ok(decl_positions(&img, &md)?
        .into_iter()
        .map(|(n, (line, _))| (n.to_string(), line))
        .collect())
}

/// The declarations `module`'s initializers run, in their order: the `[builtin_init]` entries
/// (all exported to the `.olean`) and the `[init]` entries (in the IR). Both attributes keep
/// their entries in the order they were applied (`preserveOrder` in `registerInitAttrUnsafe`,
/// `Compiler/InitAttr.lean`), which is the order `emitInitFn` runs them in (`declOrderExt`, the
/// order the declarations were compiled). When a module has both kinds, the two lists are merged
/// by source position (`Lean.declRangeExt`); an entry without a range of its own, such as a
/// `_regBuiltin` registration, follows the entry before it in its list.
pub fn init_order(search_path: &[PathBuf], module: &str) -> Result<Vec<InitEntry>, String> {
    let name = Name::from_dotted(module);
    let olean =
        resolve_olean(search_path, &name).ok_or_else(|| format!("module {module} not found"))?;
    let img = Image::open_module(&olean).map_err(|e| format!("{}: {e}", olean.display()))?;
    let md = ModuleData::read(&img, img.root()).map_err(|e| e.to_string())?;
    let builtin = init_pairs(olean_entries(&img, &md, "Lean.builtinInitAttr")?, true)?;
    let regular: Vec<InitEntry> = module_ir(search_path, module)?
        .init_decls
        .into_iter()
        .map(|(decl, f)| InitEntry {
            decl,
            init_fn: (!f.is_anonymous()).then_some(f),
            builtin: false,
            meta: false,
        })
        .collect();
    let mut out: Vec<InitEntry> = if builtin.is_empty() || regular.is_empty() {
        builtin.into_iter().chain(regular).collect()
    } else {
        let pos = decl_positions(&img, &md)?;
        // A `_regBuiltin` registration (`<parent>._regBuiltin.<...>`, `declareBuiltin`) has no
        // range: it sits at its parent declaration's.
        let parent_pos = |n: &Name| -> Option<(usize, usize)> {
            let comps = n.comps();
            let i = comps
                .iter()
                .position(|c| matches!(c, slean_ir::name::Comp::Str(s) if &**s == "_regBuiltin"))?;
            let mut p = Name::anonymous();
            for c in &comps[..i] {
                p = match c {
                    slean_ir::name::Comp::Str(s) => p.str(s),
                    slean_ir::name::Comp::Num(k) => p.num(*k),
                };
            }
            // The registration is private even when its parent is not: `_private.<M>.0.<parent>`.
            let public = || -> Option<Name> {
                let cs = p.comps();
                matches!(cs.first(), Some(slean_ir::name::Comp::Str(s)) if &**s == "_private")
                    .then_some(())?;
                let z = cs
                    .iter()
                    .position(|c| matches!(c, slean_ir::name::Comp::Num(_)))?;
                let mut q = Name::anonymous();
                for c in &cs[z + 1..] {
                    q = match c {
                        slean_ir::name::Comp::Str(s) => q.str(s),
                        slean_ir::name::Comp::Num(k) => q.num(*k),
                    };
                }
                Some(q)
            };
            pos.get(&p)
                .copied()
                .or_else(|| public().and_then(|q| pos.get(&q).copied()))
        };
        let keyed = |list: Vec<InitEntry>| -> Result<Vec<(Position, InitEntry)>, String> {
            let mut last = None;
            list.into_iter()
                .map(|e| {
                    let own = pos
                        .get(&e.decl)
                        .or_else(|| e.init_fn.as_ref().and_then(|f| pos.get(f)))
                        .copied()
                        .or_else(|| parent_pos(&e.decl));
                    last = own.or(last);
                    let k = last.ok_or_else(|| {
                        format!("{module}: no source position to order {}", e.decl)
                    })?;
                    Ok((k, e))
                })
                .collect()
        };
        let mut a = keyed(builtin)?.into_iter().peekable();
        let mut b = keyed(regular)?.into_iter().peekable();
        let mut merged = Vec::new();
        loop {
            let take_a = match (a.peek(), b.peek()) {
                (Some((ka, _)), Some((kb, _))) => ka <= kb,
                (Some(_), None) => true,
                (None, Some(_)) => false,
                (None, None) => break,
            };
            let next = if take_a { a.next() } else { b.next() };
            merged.extend(next.map(|(_, e)| e));
        }
        merged
    };
    let mut d = Decoder::new();
    let mut metas = FxHashSet::default();
    for e in olean_entries(&img, &md, "Lean.metaExt")? {
        metas.insert(d.name(e).map_err(|e| e.to_string())?);
    }
    for e in &mut out {
        e.meta = metas.contains(&e.decl);
    }
    Ok(out)
}

/// A step of a module's initializer (`emitInitFn` in `LCNF/EmitC.lean`).
#[derive(Clone, Debug)]
pub enum Step {
    /// An init entry (`[builtin_init]`, `[init]`).
    Init(InitEntry),
    /// A nullary declaration the initializer computes (`l_X = _init_l_X()`): neither a closed
    /// term (computed on first use) nor simple ground (static data) nor an init entry's global.
    Constant { name: Name, meta: bool },
}

impl Step {
    /// Whether a module-system module runs this step in its comptime initializer.
    pub fn meta(&self) -> bool {
        match self {
            Step::Init(e) => e.meta,
            Step::Constant { meta, .. } => *meta,
        }
    }
}

/// The steps of `module`'s initializers after its imports: its init entries ([`init_order`]) and
/// the constants they compute, in Lean's order (`declOrderExt`, the compile order, which follows
/// the source: steps are merged by source position, `Lean.declRangeExt`, a declaration without a
/// range taking the position of the step before it).
pub fn init_schedule(search_path: &[PathBuf], module: &str) -> Result<Vec<Step>, String> {
    let entries = init_order(search_path, module)?;
    let ir = module_ir(search_path, module)?;
    let name = Name::from_dotted(module);
    let olean =
        resolve_olean(search_path, &name).ok_or_else(|| format!("module {module} not found"))?;
    let img = Image::open_module(&olean).map_err(|e| format!("{}: {e}", olean.display()))?;
    let md = ModuleData::read(&img, img.root()).map_err(|e| e.to_string())?;
    let pos = decl_positions(&img, &md)?;
    let mut d = Decoder::new();
    let mut metas = FxHashSet::default();
    for e in olean_entries(&img, &md, "Lean.metaExt")? {
        metas.insert(d.name(e).map_err(|e| e.to_string())?);
    }
    let globals: FxHashSet<&Name> = entries.iter().map(|e| &e.decl).collect();
    let ground = ground::simple_ground(&ir.decls);
    // A closed term is `<decl>._closed_<n>`: its last component, after removing macro scopes that
    // end the name (`f._closed_1._@.M._hyg.3`; a specialization's name can carry another
    // declaration's macro scopes in its middle). A boxed constant of a closed term,
    // `<decl>._closed_<n>._boxed_const_<m>`, is computed eagerly.
    let closed = |n: &Name| {
        let comps = n.comps();
        let scoped_suffix = matches!(comps.last(), Some(slean_ir::name::Comp::Num(_)))
            && comps
                .iter()
                .any(|c| matches!(c, slean_ir::name::Comp::Str(s) if &**s == "_hyg"));
        let end = if scoped_suffix {
            comps
                .iter()
                .rposition(|c| matches!(c, slean_ir::name::Comp::Str(s) if &**s == "_@"))
                .unwrap_or(comps.len())
        } else {
            comps.len()
        };
        comps[..end]
            .iter()
            .filter_map(|c| match c {
                slean_ir::name::Comp::Str(s) => Some(s.starts_with("_closed")),
                slean_ir::name::Comp::Num(_) => None,
            })
            .next_back()
            .unwrap_or(false)
    };
    let constants: Vec<&Name> = ir
        .decls
        .iter()
        .filter_map(|d| match d {
            Decl::Fdecl { name, params, .. } if params.is_empty() => Some(name),
            _ => None,
        })
        .filter(|n| !closed(n) && !ground.contains(*n) && !globals.contains(*n))
        .collect();
    // Merge by position: a declaration's own range, else its init function's, else the nearest
    // enclosing name's (an auxiliary `X._autoParam` sits at `X`), each also under its public name
    // (`_private.<M>.0.X` is ranged as `X`).
    let public = |n: &Name| -> Option<Name> {
        let cs = n.comps();
        if !matches!(cs.first(), Some(slean_ir::name::Comp::Str(s)) if &**s == "_private") {
            return None;
        }
        let z = cs
            .iter()
            .position(|c| matches!(c, slean_ir::name::Comp::Num(_)))?;
        let mut q = Name::anonymous();
        for c in &cs[z + 1..] {
            q = match c {
                slean_ir::name::Comp::Str(s) => q.str(s),
                slean_ir::name::Comp::Num(k) => q.num(*k),
            };
        }
        Some(q)
    };
    let at = |n: &Name| -> Option<Position> {
        pos.get(n)
            .copied()
            .or_else(|| public(n).and_then(|q| pos.get(&q).copied()))
    };
    let key_of = |n: &Name, f: Option<&Name>| -> Option<Position> {
        if let Some(p) = at(n).or_else(|| f.and_then(at)) {
            return Some(p);
        }
        let comps = n.comps();
        (1..comps.len()).rev().find_map(|k| {
            let mut p = Name::anonymous();
            for c in &comps[..k] {
                p = match c {
                    slean_ir::name::Comp::Str(s) => p.str(s),
                    slean_ir::name::Comp::Num(i) => p.num(*i),
                };
            }
            at(&p)
        })
    };
    let mut keyed: Vec<(Option<Position>, usize, Step)> = Vec::new();
    for (i, e) in entries.into_iter().enumerate() {
        keyed.push((key_of(&e.decl, e.init_fn.as_ref()), i, Step::Init(e)));
    }
    let base = keyed.len();
    for (i, n) in constants.into_iter().enumerate() {
        keyed.push((
            key_of(n, None),
            base + i,
            Step::Constant {
                name: n.clone(),
                meta: metas.contains(n),
            },
        ));
    }
    // Init entries keep their (exact) order: each takes at least the key of the one before it
    // (the start of the file for the first ones without a position), and the constants go to
    // their positions among them.
    let mut last: Position = (0, 0);
    for k in keyed.iter_mut().take(base) {
        let p = k.0.unwrap_or(last).max(last);
        k.0 = Some(p);
        last = p;
    }
    keyed.sort_by(|a, b| match (a.0, b.0) {
        (Some(x), Some(y)) => x.cmp(&y).then_with(|| tie(&a.2, &b.2, a.1, b.1)),
        (None, None) => a.1.cmp(&b.1),
        (None, Some(_)) => std::cmp::Ordering::Greater,
        (Some(_), None) => std::cmp::Ordering::Less,
    });
    let mut steps: Vec<Step> = keyed.into_iter().map(|(_, _, s)| s).collect();
    order_by_dependencies(&mut steps, &ir.decls);
    Ok(steps)
}

/// The order of two steps at the same source position: init entries in their own order; a
/// constant before the constants whose names extend its name's prefix... more precisely, a
/// declaration's children (`X.default`) before it (Lean compiles them first), and siblings in
/// natural order (`X._boxed_const_2` before `X._boxed_const_10`: aux declarations are numbered as
/// they are made).
fn tie(a: &Step, b: &Step, ia: usize, ib: usize) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    let (Step::Constant { name: x, .. }, Step::Constant { name: y, .. }) = (a, b) else {
        return ia.cmp(&ib);
    };
    let (xs, ys) = (x.comps(), y.comps());
    let common = xs.iter().zip(ys).take_while(|(p, q)| p == q).count();
    match (xs.len() == common, ys.len() == common) {
        // `x` is a prefix of `y`: `y` is its child, first.
        (true, false) => Ordering::Greater,
        (false, true) => Ordering::Less,
        _ => match (xs.get(common), ys.get(common)) {
            (Some(p), Some(q)) => {
                let s = |c: &slean_ir::name::Comp| match c {
                    slean_ir::name::Comp::Str(s) => s.to_string(),
                    slean_ir::name::Comp::Num(n) => n.to_string(),
                };
                natural(&s(p), &s(q)).then(ia.cmp(&ib))
            }
            _ => ia.cmp(&ib),
        },
    }
}

/// Compares strings with their digit runs as numbers (`_auto_2` < `_auto_10`).
fn natural(a: &str, b: &str) -> std::cmp::Ordering {
    let split = |s: &str| -> Vec<(String, u64)> {
        let mut out = Vec::new();
        let mut text = String::new();
        let mut num: Option<u64> = None;
        for c in s.chars() {
            if let Some(d) = c.to_digit(10) {
                num = Some(num.unwrap_or(0).saturating_mul(10).saturating_add(d as u64));
            } else {
                if let Some(n) = num.take() {
                    out.push((std::mem::take(&mut text), n));
                }
                text.push(c);
            }
        }
        out.push((text, num.unwrap_or(0)));
        out
    };
    split(a).cmp(&split(b))
}

/// Moves each step after the steps it depends on: the constants its code references, directly or
/// through declarations that are not steps (closed terms, computed on first use). Lean compiles a
/// declaration after those it references, so its initializer runs them first.
fn order_by_dependencies(steps: &mut Vec<Step>, decls: &[Decl]) {
    use slean_ir::types::{Expr as IrExpr, Instr as IrInstr, Terminal as IrTerminal};
    fn refs(b: &FnBody, out: &mut Vec<Name>) {
        for i in &b.instrs {
            match i {
                IrInstr::Vdecl(_, _, IrExpr::Fap(f, _) | IrExpr::Pap(f, _)) => out.push(f.clone()),
                IrInstr::Jdecl(_, _, v) => refs(v, out),
                _ => {}
            }
        }
        if let IrTerminal::Case { alts, .. } = &b.term {
            for a in alts {
                refs(a.body(), out);
            }
        }
    }
    let bodies: FxHashMap<&Name, &FnBody> = decls
        .iter()
        .filter_map(|d| match d {
            Decl::Fdecl { name, body, .. } => Some((name, body)),
            _ => None,
        })
        .collect();
    let step_name = |s: &Step| -> Name {
        match s {
            Step::Init(e) => e.init_fn.clone().unwrap_or_else(|| e.decl.clone()),
            Step::Constant { name, .. } => name.clone(),
        }
    };
    let is_step: FxHashMap<Name, usize> = steps
        .iter()
        .enumerate()
        .map(|(i, s)| (step_name(s), i))
        .collect();
    // The constants each step depends on, through declarations that are not steps. Init entries
    // are never moved: their order is exact.
    let deps: Vec<Vec<Name>> = steps
        .iter()
        .map(|s| {
            let mut out = Vec::new();
            let mut seen = FxHashSet::default();
            let mut todo = vec![step_name(s)];
            let me = step_name(s);
            while let Some(n) = todo.pop() {
                let Some(b) = bodies.get(&n) else { continue };
                let mut rs = Vec::new();
                refs(b, &mut rs);
                for r in rs {
                    if !seen.insert(r.clone()) || r == me {
                        continue;
                    }
                    match is_step.get(&r).map(|&j| &steps[j]) {
                        Some(Step::Constant { .. }) => out.push(r),
                        Some(Step::Init(_)) => {}
                        None => todo.push(r),
                    }
                }
            }
            out
        })
        .collect();
    // A depth-first walk in the current order, emitting each step's dependencies first.
    let mut done = FxHashSet::default();
    let mut out = Vec::with_capacity(steps.len());
    fn visit(
        i: usize,
        deps: &[Vec<Name>],
        is_step: &FxHashMap<Name, usize>,
        done: &mut FxHashSet<usize>,
        out: &mut Vec<usize>,
    ) {
        if !done.insert(i) {
            return;
        }
        for d in &deps[i] {
            if let Some(&j) = is_step.get(d) {
                visit(j, deps, is_step, done, out);
            }
        }
        out.push(i);
    }
    for i in 0..steps.len() {
        visit(i, &deps, &is_step, &mut done, &mut out);
    }
    let mut old: Vec<Option<Step>> = std::mem::take(steps).into_iter().map(Some).collect();
    *steps = out.into_iter().filter_map(|i| old[i].take()).collect();
}

/// The modules of `roots`' import closure on `search_path` (each root a module whose `.olean` is
/// on it), their IR read, and every cross-module symbol reference resolved.
pub fn scan_symbols(roots: &[String], search_path: &[PathBuf]) -> Result<Inventory, String> {
    let roots: Vec<Name> = roots.iter().map(|r| Name::from_dotted(r)).collect();
    let env = FileEnv::open_modules(&roots, search_path)?;
    let infos = env.module_infos()?;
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
    let infos = env.module_infos()?;
    let is_ctor = |f: &str| tdb.layouts.contains_key(f);
    let per_module: Vec<(String, Vec<LayoutEvent>, usize)> = infos
        .par_iter()
        .map(|m| -> Result<_, String> {
            let Some(olean) = resolve_olean(search_path, &m.name) else {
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

// ---------------------------------------------------------------------------------------------
// Signature shapes, for the skeleton generator.

// Windows reserves `aux.*` as a DOS device name; keep the Rust module name `aux` while storing it
// in `aux_calls.rs` so Windows checkouts succeed (spec 035 FR11).
#[path = "calls/aux_calls.rs"]
pub mod aux;
pub mod constants;
pub mod exports;
pub mod ground;
pub mod sig;
pub mod skeleton;

/// The head constant of `e` under applications and metadata, if any.
pub(crate) fn head_const(
    t: &impl slean_term::Terms,
    mut e: slean_term::ExprId,
) -> Option<slean_term::NameId> {
    use slean_term::ExprView;
    loop {
        match t.expr_view(e) {
            ExprView::App(f, _) => e = f,
            ExprView::MData(_, b) => e = b,
            ExprView::Const(n, _) => return Some(n),
            _ => return None,
        }
    }
}

/// How the compiled functions of `modules` relate to their types: per shape, the number of
/// functions. `fits` when the IR takes at most the type's binders; `monad <head>` when it takes
/// more (the codomain left after the binders unfolds to functions: a monad's contexts, state cells
/// and world), with `head` the codomain's head constant; `aux` for IR declarations with no
/// constant (`_boxed`, `_redArg`, specializations, lambdas, closed terms).
pub fn signature_stats(
    search_path: &[PathBuf],
    tdb: &crate::types::TypeDb,
    modules: &[String],
) -> Result<BTreeMap<String, usize>, String> {
    use slean_term::{ExprId, ExprView, Terms};
    let t = tdb.db.terms();
    let mut out: BTreeMap<String, usize> = BTreeMap::new();
    for m in modules {
        for d in module_ir(search_path, m)?.decls {
            let Some(rec) = tdb.record(&d.name().to_string()) else {
                *out.entry("aux".into()).or_insert(0) += 1;
                continue;
            };
            let n = d.params().len();
            let mut e = ExprId(tdb.db.consts()[rec as usize].ty);
            let mut k = 0;
            while let ExprView::Pi(_, _, body, _) = t.expr_view(e) {
                if k == n {
                    break;
                }
                k += 1;
                e = body;
            }
            let shape = if k == n {
                "fits".to_string()
            } else {
                match head_const(t, e) {
                    Some(h) => format!("monad {}", tdb.name(h)),
                    None => "monad ?".to_string(),
                }
            };
            *out.entry(shape).or_insert(0) += 1;
        }
    }
    Ok(out)
}

/// Suffixes of the auxiliary definitions the elaborator and compiler generate (recursors,
/// matchers, structural recursion and equation machinery): never translated by hand.
const AUX_SUFFIXES: &[&str] = &[
    "casesOn",
    "recOn",
    "brecOn",
    "binductionOn",
    "below",
    "ibelow",
    "noConfusion",
    "noConfusionType",
    "ctorIdx",
    "sizeOf_spec",
    "_unsafe_rec",
    "_sunfold",
    "_cstage1",
    "_cstage2",
];

/// Per module of `modules`, its computationally relevant definitions that have no compiled
/// symbol (`@[inline]`, `@[macro_inline]`, reducible instances, `abbrev`s, noncomputable
/// definitions): a port must translate them before their callers (PORT-DESIGN.md §3). Type
/// formers and the elaborator's auxiliary definitions (recursors, matchers, ...) are left out.
pub fn without_symbol(
    search_path: &[PathBuf],
    tdb: &crate::types::TypeDb,
    modules: &[String],
) -> Result<BTreeMap<String, Vec<String>>, String> {
    use slean_db::format::kind;
    use slean_term::{ExprId, ExprView, NameId, Terms};
    let t = tdb.db.terms();
    let wanted: FxHashSet<&str> = modules.iter().map(String::as_str).collect();
    let mut by_module: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for r in tdb.db.consts() {
        if r.kind != kind::DEFN && r.kind != kind::OPAQUE {
            continue;
        }
        let module = tdb.db.module_name(r.module);
        if !wanted.contains(module.as_str()) {
            continue;
        }
        let name = tdb.name(NameId(r.name));
        let last = name.rsplit('.').next().unwrap_or(&name);
        if AUX_SUFFIXES.contains(&last)
            || last.starts_with("match_")
            || last.starts_with("proof_")
            || last.starts_with("unsafe_impl")
            || last.starts_with('_')
            || name.contains("._@.")
            || name
                .split('.')
                .any(|c| c == "brecOn" || c.starts_with("brecOn_"))
        {
            continue;
        }
        // A structure's projection (`S.field`): ports read fields through the views.
        if let Some((s, field)) = name.rsplit_once('.')
            && let Some(ind) = tdb.inductive(s)
            && ind.ctors.len() == 1
            && ctor_field_names(tdb, &ind.ctors[0], ind.num_params)
                .iter()
                .any(|f| f == field)
        {
            continue;
        }
        // A type former's type ends in a sort.
        let mut e = ExprId(r.ty);
        while let ExprView::Pi(_, _, body, _) = t.expr_view(e) {
            e = body;
        }
        if matches!(t.expr_view(e), ExprView::Sort(_)) {
            continue;
        }
        by_module.entry(module).or_default().push(name);
    }
    for (m, names) in by_module.iter_mut() {
        let ir: FxHashSet<String> = module_ir(search_path, m)?
            .decls
            .iter()
            .map(|d| d.name().to_string())
            .collect();
        names.retain(|n| !ir.contains(n));
        names.sort();
    }
    by_module.retain(|_, v| !v.is_empty());
    Ok(by_module)
}
