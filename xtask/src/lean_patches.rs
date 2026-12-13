//! `cargo xtask lean-patches-check`: checks that a Lean built with slean's `lean-patches/` keeps
//! the compiled ABI that code compiled against the unpatched Lean relies on (INCREMENTAL.md,
//! section 11).
//!
//! Code compiled against the release (Mathlib's cached `.ir` and native code) calls Lean's
//! functions by name, including the `_redArg` and `_boxed` variants the compiler generates. A
//! patch may change function bodies, but each such function must still exist with the same
//! parameter types, borrow annotations and result type: a parameter turning from owned to
//! borrowed, for example, would make every precompiled caller's reference counting wrong.
//!
//! Two Lean builds also differ where the compiler's output depends on elaboration order, which
//! patches do not control: which module first realizes a `match` splitter, how closed terms are
//! numbered. Those declarations are private to their module (`_private.` names, `._closed_`
//! terms), so no other module can call them; they are listed apart.

use slean_ir::types::{Alt, Decl, Expr, FnBody, Instr, Terminal};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  lean-patches-check --base <lib/lean> --patched <lib/lean> [--callers <dir>]... [--jobs N]
      Compare the IR declarations of two Lean library directories (for example the release
      toolchain's lib/lean and a `lean-build --patches lean-patches/` stage1 lib/lean): every
      declaration other modules can call must exist in --patched with the signature it has in
      --base (parameter types, borrow annotations, result type, extern or not). With --callers
      (directories of .ir files, such as Mathlib's .lake/build/lib/lean and its packages'), every
      Lean function those files call is checked too. Lists declarations the patches add.
      --allocs instead lists the functions whose allocation sites differ (hook calls aside).
  lean-patches-check --heartbeats <base bin/lean> <patched bin/lean> --sample <file>...
      [--lean-path P]
      Elaborate each sample command by command under both (Elab.async off) and fail unless
      every command takes the same heartbeats.
";

/// A declaration's ABI as a printable string: kind, parameters with borrow marks, result type.
pub(crate) fn signature(d: &Decl) -> String {
    let kind = match d {
        Decl::Fdecl { .. } => "def",
        Decl::Extern { .. } => "extern",
    };
    let params: Vec<String> = d
        .params()
        .iter()
        .map(|p| format!("{}{:?}", if p.borrow { "@& " } else { "" }, p.ty))
        .collect();
    format!("{kind} ({}) : {:?}", params.join(", "), d.result_type())
}

/// Whether only the declaring module refers to the declaration: private declarations and the
/// compiler's auxiliaries (closed terms, lifted lambdas, specializations), which other modules
/// only reach by inlining the function that uses them, and `--callers` checks every call that
/// compiled code really makes.
fn module_internal(name: &str) -> bool {
    name.starts_with("_private.")
        || name.contains("._closed_")
        || name.contains("._lam_")
        || name.contains("._at_.")
}

/// What a function body can allocate, site by site: heap constructors, constructors that reuse
/// a cell, closures, boxed 64-bit scalars and floats, and the functions it calls (by name; the
/// compiler's module-internal helpers counted together, the slean hooks left out). Heartbeats
/// count small allocations, so a patch is heartbeat-neutral on a function only if this is
/// unchanged, callees included.
#[derive(Default, PartialEq, Eq, Debug, Clone)]
struct Allocs {
    ctor: u32,
    reuse: u32,
    closure: u32,
    boxed: u32,
    calls: BTreeMap<String, u32>,
}

fn is_hook(f: &str) -> bool {
    f.contains(".sleanHook") || f.ends_with(".sleanHooksWantOutputs")
}

fn allocs(body: &FnBody, a: &mut Allocs) {
    use slean_ir::types::IrType;
    for i in &body.instrs {
        match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(c, _) if c.is_ref() => a.ctor += 1,
                Expr::Reuse(..) => a.reuse += 1,
                Expr::Pap(f, _) => {
                    a.closure += 1;
                    let f = f.to_string();
                    let k = if module_internal(&f) {
                        "<internal>".into()
                    } else {
                        f
                    };
                    *a.calls.entry(k).or_default() += 1;
                }
                Expr::Box(IrType::UInt64 | IrType::USize | IrType::Float | IrType::Float32, _) => {
                    a.boxed += 1
                }
                Expr::Fap(f, _) => {
                    let f = f.to_string();
                    if !is_hook(&f) {
                        let k = if module_internal(&f) {
                            "<internal>".into()
                        } else {
                            f
                        };
                        *a.calls.entry(k).or_default() += 1;
                    }
                }
                _ => {}
            },
            Instr::Jdecl(_, _, b) => allocs(b, a),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &body.term {
        for alt in alts {
            allocs(alt.body(), a);
        }
    }
}

fn callees(body: &FnBody, out: &mut BTreeSet<String>) {
    for i in &body.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Fap(f, _) | Expr::Pap(f, _)) => {
                out.insert(f.to_string());
            }
            Instr::Jdecl(_, _, b) => callees(b, out),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &body.term {
        for a in alts {
            match a {
                Alt::Ctor(_, b) | Alt::Default(b) => callees(b, out),
            }
        }
    }
}

/// Every `.ir` file under `dir`, decoded on `jobs` threads with large stacks (the IR decoder
/// recurses on nested bodies), passed to `f`.
pub(crate) fn for_each_ir<T: Send>(
    dir: &Path,
    jobs: usize,
    f: impl Fn(&[Decl]) -> T + Sync,
) -> Result<Vec<T>, String> {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};
    let mut files = Vec::new();
    crate::util::walk(dir, &mut files);
    files.retain(|f| f.extension().is_some_and(|e| e == "ir"));
    files.sort();
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<Result<T, String>>> = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..jobs.max(1) {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(s, || {
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(file) = files.get(i) else { break };
                        let r = slean_ir::load::read_ir_file(file)
                            .map(|m| f(&m.decls))
                            .map_err(|e| format!("{}: {e}", file.display()));
                        results.lock().unwrap().push(r);
                    }
                })
                .expect("spawn");
        }
    });
    results.into_inner().unwrap().into_iter().collect()
}

fn signatures(dir: &Path, jobs: usize) -> Result<BTreeMap<String, String>, String> {
    let per_file = for_each_ir(dir, jobs, |decls| {
        decls
            .iter()
            .map(|d| (d.name().to_string(), signature(d)))
            .collect::<Vec<_>>()
    })?;
    let out: BTreeMap<String, String> = per_file.into_iter().flatten().collect();
    if out.is_empty() {
        return Err(format!("{}: no IR declarations found", dir.display()));
    }
    Ok(out)
}

/// Every function's allocation sites (see [`Allocs`]).
fn alloc_sites(dir: &Path, jobs: usize) -> Result<BTreeMap<String, Allocs>, String> {
    let per_file = for_each_ir(dir, jobs, |decls| {
        decls
            .iter()
            .filter_map(|d| match d {
                Decl::Fdecl { body, .. } => {
                    let mut a = Allocs::default();
                    allocs(body, &mut a);
                    Some((d.name().to_string(), a))
                }
                Decl::Extern { .. } => None,
            })
            .collect::<Vec<_>>()
    })?;
    Ok(per_file.into_iter().flatten().collect())
}

/// A module's allocation sites, summed: heap constructors, reuses, closures, boxed scalars.
type SiteTotals = (u32, u32, u32, u32);

/// The allocation sites of each module (by `.ir` path under `dir`), summed over all its
/// functions, the compiler's specializations and lifted lambdas included (whose names a patch can
/// renumber).
fn module_alloc_sites(dir: &Path, _jobs: usize) -> Result<BTreeMap<String, SiteTotals>, String> {
    let mut files = Vec::new();
    crate::util::walk(dir, &mut files);
    files.retain(|f| f.extension().is_some_and(|e| e == "ir"));
    let mut out = BTreeMap::new();
    let results: std::sync::Mutex<Vec<(String, SiteTotals)>> = Default::default();
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..16 {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(s, || {
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(f) = files.get(i) else { break };
                        let Ok(m) = slean_ir::load::read_ir_file(f) else {
                            continue;
                        };
                        let mut t = (0, 0, 0, 0);
                        for d in &m.decls {
                            if let Decl::Fdecl { body, .. } = d {
                                let mut a = Allocs::default();
                                allocs(body, &mut a);
                                t.0 += a.ctor;
                                t.1 += a.reuse;
                                t.2 += a.closure;
                                t.3 += a.boxed;
                            }
                        }
                        let rel = f.strip_prefix(dir).unwrap_or(f).display().to_string();
                        results.lock().unwrap().push((rel, t));
                    }
                })
                .expect("spawn");
        }
    });
    out.extend(results.into_inner().unwrap());
    Ok(out)
}

pub const PORT_SIGS_USAGE: &str =
    "  port-sigs --lib <lib/lean> [--all | --required | --skeleton] [--obj <dir>] <Module>...
      For porting a module: its declarations that other modules can call (not private, not the
      compiler's closed terms, lambdas or specializations), with their compiled signatures
      (parameter types, borrow marks: `@&` is borrowed, result type), read from <Module>.ir in
      --lib (for example a stage1 build's lib/lean). --all lists every declaration with its
      allocation sites.
      --required instead lists the C symbols a port of the module must define, as
      `cargo xtask slean` decides (its initializers, the native code of its public
      declarations and of their `_redArg` forms, whatever other linked code references, and the
      `___boxed` wrapper of each, which the interpreter calls first; a port that replaces any
      other function defines its `___boxed` wrapper too), each with the declaration's
      signature: --obj is `cargo xtask slean`'s object directory (default target/slean/obj),
      and the C++ archives are read from the Lean build that holds --lib.
      --skeleton prints a Rust port of the module that defines every required symbol and
      forwards each to the compiled original (`forward!`; static objects are the original's,
      the initializers run the original's and copy its globals): the starting point of a port,
      whose forwards are then replaced by real ports function by function.
";

/// The undefined symbols of everything `cargo xtask slean` links besides the module objects'
/// own definitions: every compiled Lean object under `obj` (`LakeMain.o` included) and Lean's
/// C++ archives in `lean_build`.
pub(crate) fn referenced_symbols(
    obj: &Path,
    lean_build: &Path,
) -> Result<BTreeSet<String>, String> {
    let mut files = Vec::new();
    crate::util::walk(obj, &mut files);
    let mut referenced = BTreeSet::new();
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "o"))
    {
        referenced.extend(crate::symbols::object_undefined(f)?);
    }
    for l in [
        "lib/temp/libleanshell.a",
        "lib/lean/libleancpp.a",
        "lib/lean/libleanrt.a",
        "lib/lean/libcadical.a",
    ] {
        for m in crate::symbols::Library::read(&lean_build.join(l))?.members {
            referenced.extend(m.undefined);
        }
    }
    Ok(referenced)
}

/// The symbols a port of `module` must define (see `stdlib`'s ported modules): among the
/// object's definitions, its initializers, the native code of its public declarations and the
/// symbols other linked code references.
fn required_symbols(
    module: &str,
    obj: &Path,
    referenced: &BTreeSet<String>,
) -> Result<Vec<String>, String> {
    let o = obj.join(module.replace('.', "/")).with_extension("o");
    let defs = crate::symbols::object_definitions(&o)?;
    let init = module.replace('.', "_");
    let is_init = |s: &str| {
        s == format!("initialize_{init}")
            || s == format!("runtime_initialize_{init}")
            || s == format!("meta_initialize_{init}")
    };
    // A public declaration and its `_redArg` form: other modules call `_redArg` functions directly,
    // from C and from IR.
    let is_public_decl = |s: &str| {
        let base = s.strip_suffix("___boxed").unwrap_or(s);
        let base = base.strip_suffix("___redArg").unwrap_or(base);
        base.starts_with("l_") && !base.starts_with("l___private") && !base.contains("___")
    };
    let mut required: BTreeSet<String> = defs
        .iter()
        .filter(|s| referenced.contains(*s) || is_init(s) || is_public_decl(s))
        .cloned()
        .collect();
    // The `___boxed` wrapper of every required function: the interpreter calls a declaration's
    // `___boxed` symbol first, and the original's wrapper would run the renamed original.
    let boxed: Vec<String> = required
        .iter()
        .map(|s| format!("{s}___boxed"))
        .filter(|b| defs.contains(b))
        .collect();
    required.extend(boxed);
    Ok(required.into_iter().collect())
}

/// The Rust type of a compiled parameter or result, for a port's `extern "C"` signatures.
pub(crate) fn rust_type(t: &slean_ir::types::IrType) -> Option<&'static str> {
    use slean_ir::types::IrType::*;
    Some(match t {
        Object | TObject | Tagged | Erased => "O",
        UInt8 => "u8",
        UInt16 => "u16",
        UInt32 => "u32",
        UInt64 => "u64",
        USize => "usize",
        Float => "f64",
        Float32 => "f32",
        Void => "()",
        Struct(..) | Union(..) => return None,
    })
}

/// `port-sigs --skeleton`: a Rust port of `module` in which every symbol the port must define
/// is there and forwards to the compiled original (`forward!`), static objects are the
/// original's (`aliases`), and the initializers run the original's and copy its globals; the
/// porter then replaces forwards by real ports, function by function, and drops the copied
/// globals as they get computed natively.
/// The imports a generated initializer runs, in the module's header order (`header`: each
/// import's initializer stem and `meta` flag), as Lean's initializer runs them (`emitInitFn`): the
/// order in which modules register environment extensions, attributes and builtins, which images
/// of environments depend on. The combined initializer runs every import's `initialize_`
/// (`all`), the runtime one the non-`meta` imports' `runtime_initialize_` (`runtime`), the
/// comptime one the `meta` imports' `runtime_initialize_` (`meta`); each import once, and only
/// those whose initializer the object calls (`referenced_init`, `referenced_rt`). One it calls
/// that the header lacks is an error.
#[derive(Debug, PartialEq)]
pub(crate) struct ImportLists<'a> {
    pub all: Vec<&'a str>,
    pub runtime: Vec<&'a str>,
    pub meta: Vec<&'a str>,
}

pub(crate) fn ordered_imports<'a>(
    module: &str,
    header: &'a [(String, bool)],
    referenced_init: &BTreeSet<&str>,
    referenced_rt: &BTreeSet<&str>,
) -> Result<ImportLists<'a>, String> {
    let pick = |keep: &dyn Fn(bool) -> bool, referenced: &BTreeSet<&str>| -> Vec<&'a str> {
        let mut out: Vec<&'a str> = Vec::new();
        for (m, meta) in header {
            if keep(*meta) && referenced.contains(m.as_str()) && !out.contains(&m.as_str()) {
                out.push(m);
            }
        }
        out
    };
    let lists = ImportLists {
        all: pick(&|_| true, referenced_init),
        runtime: pick(&|meta| !meta, referenced_rt),
        meta: pick(&|meta| meta, referenced_rt),
    };
    if let Some(m) = referenced_init.iter().find(|m| !lists.all.contains(m)) {
        return Err(format!(
            "{module}: the object calls initialize_{m}, which is not one of the header's imports"
        ));
    }
    if let Some(m) = referenced_rt
        .iter()
        .find(|m| !lists.runtime.contains(m) && !lists.meta.contains(m))
    {
        return Err(format!(
            "{module}: the object calls runtime_initialize_{m}, which is not one of the header's imports"
        ));
    }
    Ok(lists)
}

/// The initializer stems (`initialize_<stem>`) and `meta` flags of `module`'s imports, in its
/// header's order.
pub(crate) fn import_order(env: &slean_ir::fileenv::FileEnv, module: &str) -> Vec<(String, bool)> {
    env.module_infos()
        .into_iter()
        .find(|m| m.name.to_string() == module)
        .map(|m| import_order_of(&m))
        .unwrap_or_default()
}

/// [`import_order`] of one module's information.
pub(crate) fn import_order_of(m: &slean_ir::fileenv::ModuleInfo) -> Vec<(String, bool)> {
    use slean_ir::name::{IrPhases, module_init_fn_name};
    m.imports
        .iter()
        .map(|(imp, meta, pkg)| {
            let stem = module_init_fn_name(imp, pkg.as_deref(), IrPhases::All)
                .trim_start_matches("initialize_")
                .to_string();
            (stem, *meta)
        })
        .collect()
}

/// A raw port of `module`: forwarders to the original for every required symbol but those in
/// `skip` (the ported functions' entries, generated by `abi-gen` from `ports.txt`), its globals and
/// its initializers: running its imports' as [`ordered_imports`] lists them (from `import_order`,
/// [`import_order`]), then the original's initializer, and copying its globals.
/// A swapped module's glue other than its ports: forwarders of its required symbols to the
/// original, its globals and its import lists (emitInitFn's order).
pub(crate) struct SkeletonParts {
    /// Forwarded symbols: (symbol, parameter C types, result C type, comment).
    pub fns: Vec<(String, Vec<&'static str>, &'static str, String)>,
    /// The boxed forms of `@[extern]` declarations, built in Rust over the extern's C symbol
    /// (spec 016 FR35): (boxed symbol, C symbol, parameter C types with their borrows, result C
    /// type, comment).
    pub extern_boxed: Vec<(
        String,
        String,
        Vec<(&'static str, bool)>,
        &'static str,
        String,
    )>,
    /// Initialized object globals (`SyncPtr`, aliased to the original's).
    pub aliases: Vec<String>,
    /// Zero-initialized object globals (copied from the original's after its initializer).
    pub globals: Vec<String>,
    pub scalars: Vec<(String, &'static str)>,
    /// Required symbols the forwarders cannot express.
    pub todo: Vec<String>,
    /// Every import (module id), header order, each once.
    pub imports: Vec<String>,
    pub phase_runtime: Vec<String>,
    pub phase_meta: Vec<String>,
}

/// [`SkeletonParts`] of `module`.
/// Whether `n` is a closed term the compiler extracted (`X._closed_N`).
fn is_closed_term(n: &slean_ir::name::Name) -> bool {
    n.last_str().is_some_and(|c| c.starts_with("_closed_"))
}

/// spec 016 FR17: the extracted closed terms (`X._closed_N`) that code the module still runs
/// compiled reaches: an unported declaration's body, then the closed terms those read in turn.
/// Only ported (Rust) code reads the others.
fn reached_closed_terms(
    decls: &[Decl],
    ported: impl Fn(&slean_ir::name::Name) -> bool,
) -> std::collections::HashSet<slean_ir::name::Name> {
    let by_name: std::collections::HashMap<&slean_ir::name::Name, &Decl> =
        decls.iter().map(|d| (d.name(), d)).collect();
    let callees = |d: &Decl| {
        let mut out = Vec::new();
        if let Decl::Fdecl { body, .. } = d {
            body.callees(&mut out);
        }
        out
    };
    let mut stack: Vec<slean_ir::name::Name> = decls
        .iter()
        .filter(|d| !is_closed_term(d.name()) && !ported(d.name()))
        .flat_map(callees)
        .collect();
    let mut reached = std::collections::HashSet::new();
    while let Some(n) = stack.pop() {
        if is_closed_term(&n)
            && reached.insert(n.clone())
            && let Some(d) = by_name.get(&n)
        {
            stack.extend(callees(d));
        }
    }
    reached
}

/// All-Rust `SkeletonParts` derived purely from a module's `.ir`, `FileEnv` import order,
/// `lean.h` inline set, and `init_schedule` — no stage-1 Lean C `.o` objects needed
/// (used for non-default `--lean-version` builds; spec 036 FR2).
pub(crate) fn skeleton_parts_from_ir(
    ir: &slean_ir::load::ModuleIr,
    env: &slean_ir::fileenv::FileEnv,
    skip: &BTreeSet<String>,
    import_order: &[(String, bool)],
    lean_h_inline: &rustc_hash::FxHashSet<String>,
    schedule: &[lean_abi_gen::calls::Step],
) -> SkeletonParts {
    use slean_ir::interp::Env as _;
    let mut decls: BTreeMap<String, &Decl> = ir
        .decls
        .iter()
        .map(|d| (d.name().mangle("l_"), d))
        .collect();
    for d in &ir.decls {
        if let Some(s) = env.export_name(d.name()) {
            decls.insert(s, d);
        }
    }
    let mut extern_boxed = vec![];
    for d in &ir.decls {
        let Decl::Extern { name, ext, .. } = d else {
            continue;
        };
        let boxed = format!("{}___boxed", env.symbol_stem(name));
        if skip.contains(&boxed) {
            continue;
        }
        let Some(c) = ext.iter().find_map(|e| match e {
            slean_ir::types::ExternEntry::Standard(_, c) => Some(c.clone()),
            _ => None,
        }) else {
            continue;
        };
        if lean_h_inline.contains(&c) {
            continue;
        }
        let ps: Option<Vec<(&'static str, bool)>> = d
            .params()
            .iter()
            .map(|p| {
                if p.ty == slean_ir::types::IrType::Void || p.ty == slean_ir::types::IrType::Erased
                {
                    Some(("void", false))
                } else {
                    rust_type(&p.ty).map(|t| (t, p.borrow))
                }
            })
            .collect();
        if let (Some(ps), Some(r)) = (ps, rust_type(d.result_type())) {
            let comment = format!("{name} (boxed, over its extern symbol)");
            extern_boxed.push((boxed, c, ps, r, comment));
        }
    }
    let mut globals = vec![];
    let mut scalars: Vec<(String, &str)> = vec![];
    let mut seen_globals: BTreeSet<String> = BTreeSet::new();
    let mut add_global = |sym: String| {
        if skip.contains(&sym) || !seen_globals.insert(sym.clone()) {
            return;
        }
        let scalar = decls
            .get(&sym)
            .and_then(|d| rust_type(d.result_type()))
            .filter(|t| *t != "O");
        match scalar {
            Some(t) => scalars.push((sym, t)),
            None => globals.push(sym),
        }
    };
    let c_sym = |n: &slean_ir::name::Name| env.export_name(n).unwrap_or_else(|| env.symbol_stem(n));
    for step in schedule {
        match step {
            lean_abi_gen::calls::Step::Init(e) if e.init_fn.is_some() => {
                add_global(c_sym(&e.decl));
            }
            lean_abi_gen::calls::Step::Constant { name, .. } => {
                add_global(c_sym(name));
            }
            _ => {}
        }
    }
    let mut imports = Vec::new();
    let mut phase_runtime = Vec::new();
    let mut phase_meta = Vec::new();
    for (m, meta) in import_order {
        if !imports.contains(m) {
            imports.push(m.clone());
        }
        if *meta {
            if !phase_meta.contains(m) {
                phase_meta.push(m.clone());
            }
        } else if !phase_runtime.contains(m) {
            phase_runtime.push(m.clone());
        }
    }
    SkeletonParts {
        fns: vec![],
        extern_boxed,
        aliases: vec![],
        globals,
        scalars,
        todo: vec![],
        imports,
        phase_runtime,
        phase_meta,
    }
}

pub(crate) fn skeleton_parts(
    module: &str,
    ir: &slean_ir::load::ModuleIr,
    env: &slean_ir::fileenv::FileEnv,
    obj: &Path,
    referenced: &BTreeSet<String>,
    skip: &BTreeSet<String>,
    import_order: &[(String, bool)],
) -> Result<SkeletonParts, String> {
    use slean_ir::interp::Env as _;
    let o = obj.join(module.replace('.', "/")).with_extension("o");
    let data = crate::symbols::object_data_symbols(&o)?;
    let undefined = crate::symbols::object_undefined(&o)?;
    let init = module.replace('.', "_");
    // Each declaration under its C name: the mangled `l_` one, and an `@[export]` definition's
    // export name too (`lean_environment_find`), which other objects reference.
    let mut decls: BTreeMap<String, &Decl> = ir
        .decls
        .iter()
        .map(|d| (d.name().mangle("l_"), d))
        .collect();
    for d in &ir.decls {
        if let Some(s) = env.export_name(d.name()) {
            decls.insert(s, d);
        }
    }
    let (mut fns, mut aliases, mut globals, mut todo) = (vec![], vec![], vec![], vec![]);
    let mut extern_boxed = vec![];
    // Scalar globals (`uint8_t l_M_flag`, say) and their types.
    let mut scalars: Vec<(String, &str)> = vec![];
    for s in required_symbols(module, obj, referenced)? {
        if s.ends_with(&format!("initialize_{init}")) || skip.contains(&s) {
            continue;
        }
        if let Some(&zeroed) = data.get(&s) {
            let scalar = decls
                .get(&s)
                .and_then(|d| rust_type(d.result_type()))
                .filter(|t| *t != "O");
            match (zeroed, scalar) {
                (_, Some(t)) => scalars.push((s, t)),
                (true, None) => globals.push(s),
                (false, None) => aliases.push(s),
            }
            continue;
        }
        let base = s.strip_suffix("___boxed").unwrap_or(&s);
        let Some(d) = decls.get(base) else {
            todo.push(format!("{s}: no declaration in {module}.ir"));
            continue;
        };
        // spec 016 FR35: an `@[extern]` declaration's boxed form only calls its C symbol: built in
        // Rust over that symbol (whichever side defines it), not forwarded to the original's.
        if base != s
            && let Decl::Extern { ext, .. } = d
            && let Some(c) = ext.iter().find_map(|e| match e {
                slean_ir::types::ExternEntry::Standard(_, c) => Some(c.clone()),
                _ => None,
            })
            // A C symbol the original's wrapper references: a linkable function, not one of
            // lean.h's `static inline` ones (`lean_uint8_to_uint64`), which only the original's
            // compiled wrapper has.
            && undefined.contains(&c)
        {
            let ps: Option<Vec<(&'static str, bool)>> = d
                .params()
                .iter()
                .map(|p| {
                    // EmitC passes an extern's C symbol only the relevant arguments: the world
                    // and irrelevant ones (type arguments, instances: `Idbg.idbgClientLoop`'s `α`)
                    // stay in the boxed signature only.
                    if p.ty == slean_ir::types::IrType::Void
                        || p.ty == slean_ir::types::IrType::Erased
                    {
                        Some(("void", false))
                    } else {
                        rust_type(&p.ty).map(|t| (t, p.borrow))
                    }
                })
                .collect();
            if let (Some(ps), Some(r)) = (ps, rust_type(d.result_type())) {
                let comment = format!("{} (boxed, over its extern symbol)", d.name());
                extern_boxed.push((s.clone(), c, ps, r, comment));
                continue;
            }
        }
        let (params, result): (Vec<&str>, &str) = if base != s {
            (d.params().iter().map(|_| "O").collect(), "O")
        } else {
            let p: Option<Vec<&str>> = d
                .params()
                .iter()
                .filter(|p| p.ty != slean_ir::types::IrType::Void)
                .map(|p| rust_type(&p.ty))
                .collect();
            match (p, rust_type(d.result_type())) {
                (Some(p), Some(r)) => (p, r),
                _ => {
                    todo.push(format!("{s}: {}", signature(d)));
                    continue;
                }
            }
        };
        let comment = format!(
            "{} {}",
            d.name(),
            if base != s {
                "(boxed)".to_string()
            } else {
                signature(d)
            }
        );
        fns.push((s.clone(), params, result, comment));
    }
    // Every zero-initialized global of the original object, referenced elsewhere or not (a private
    // constant only the original's own code reads, which the interpreter can also read by name):
    // the port's initializer sets each from the original's, the set `cargo xtask slean`'s
    // unset-globals check requires (spec 016 FR17).
    let listed: BTreeSet<String> = globals
        .iter()
        .chain(&aliases)
        .cloned()
        .chain(scalars.iter().map(|(s, _)| s.clone()))
        .collect();
    // spec 016 FR17: an extracted closed term (or a boxed constant of one, or of a ported
    // declaration) that no code the module still runs compiled reaches is read by ported code
    // only, so the port neither copies nor aliases it.
    let reached = reached_closed_terms(&ir.decls, |n| skip.contains(&n.mangle("l_")));
    let unread = |s: &str| {
        let (owner, boxed) = match s.split_once("___boxed__const__") {
            Some((o, _)) => (o, true),
            None => (s, false),
        };
        match decls.get(owner) {
            Some(d) if is_closed_term(d.name()) => !reached.contains(d.name()),
            Some(_) => boxed && skip.contains(owner),
            None => false,
        }
    };
    for (s, &zeroed) in &data {
        if !zeroed || !s.starts_with("l_") || skip.contains(s) || listed.contains(s) || unread(s) {
            continue;
        }
        let scalar = decls
            .get(s)
            .and_then(|d| rust_type(d.result_type()))
            .filter(|t| *t != "O");
        match scalar {
            Some(t) => scalars.push((s.clone(), t)),
            None => globals.push(s.clone()),
        }
    }
    let referenced_init: BTreeSet<&str> = undefined
        .iter()
        .filter_map(|u| u.strip_prefix("initialize_"))
        .filter(|m| *m != init)
        .collect();
    let referenced_rt: BTreeSet<&str> = undefined
        .iter()
        .filter_map(|u| u.strip_prefix("runtime_initialize_"))
        .filter(|m| *m != init)
        .collect();
    let lists = ordered_imports(module, import_order, &referenced_init, &referenced_rt)?;
    let own = |l: &[&str]| l.iter().map(|m| m.to_string()).collect::<Vec<_>>();
    Ok(SkeletonParts {
        fns,
        extern_boxed,
        aliases,
        globals,
        scalars,
        todo,
        imports: own(&lists.all),
        phase_runtime: own(&lists.runtime),
        phase_meta: own(&lists.meta),
    })
}

/// The raw glue text of `module` (port-sigs): [`SkeletonParts`] as `forward!` and `module_init!`.
pub(crate) fn skeleton(
    module: &str,
    ir: &slean_ir::load::ModuleIr,
    env: &slean_ir::fileenv::FileEnv,
    obj: &Path,
    referenced: &BTreeSet<String>,
    skip: &BTreeSet<String>,
    import_order: &[(String, bool)],
) -> Result<String, String> {
    use std::fmt::Write;
    let SkeletonParts {
        mut fns,
        extern_boxed,
        aliases,
        globals,
        scalars,
        todo,
        imports,
        phase_runtime,
        phase_meta,
    } = skeleton_parts(module, ir, env, obj, referenced, skip, import_order)?;
    // The raw glue has no `extern_boxed` form: those boxed forms are forwarded, as objects.
    fns.extend(
        extern_boxed
            .into_iter()
            .map(|(b, _, ps, _, comment)| (b, ps.iter().map(|_| "O").collect(), "O", comment)),
    );
    let init = module.replace('.', "_");
    let fns: Vec<String> = fns
        .iter()
        .map(|(s, params, result, comment)| {
            let args: Vec<String> = params
                .iter()
                .enumerate()
                .map(|(i, t)| format!("a{i}: {t}"))
                .collect();
            format!("    fn {s}({}) -> {result}; // {comment}", args.join(", "))
        })
        .collect();
    let phase = |l: &[String]| {
        l.iter()
            .map(|m| format!("runtime_initialize_{m}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let phases = format!(
        "    phases: runtime [{}], meta [{}];\n",
        phase(&phase_runtime),
        phase(&phase_meta)
    );
    let imports: Vec<String> = imports
        .iter()
        .map(|m| format!("        {m}: runtime_initialize_{m}, initialize_{m},"))
        .collect();
    let mut out = String::new();
    let path = module.replace('.', "/");
    let _ = writeln!(out, "//! Port of `{module}` (`src/lake/{path}.lean`).\n");
    let _ = writeln!(out, "use slean_leanobj::port;");
    if !aliases.is_empty() {
        let _ = writeln!(out, "use slean_leanobj::statics::SyncPtr;");
    }
    let _ = writeln!(out, "use slean_rt::lean::*;\n");
    let _ = writeln!(out, "const MODULE: &str = \"{module}\";\n");
    let _ = writeln!(out, "type O = *mut lean_object;\n");
    for t in &todo {
        let _ = writeln!(out, "// TODO {t}");
    }
    let _ = writeln!(out, "slean_leanobj::forward! {{");
    for f in &fns {
        let _ = writeln!(out, "{f}");
    }
    let _ = writeln!(out, "}}\n");
    for a in &aliases {
        let _ = writeln!(
            out,
            "#[unsafe(no_mangle)]\npub static mut {a}: SyncPtr = SyncPtr::boxed(0);"
        );
    }
    for g in &globals {
        let _ = writeln!(
            out,
            "#[unsafe(no_mangle)]\npub static mut {g}: O = std::ptr::null_mut();"
        );
    }
    for (g, t) in &scalars {
        let _ = writeln!(
            out,
            "#[unsafe(no_mangle)]\npub static mut {g}: {t} = 0 as {t};"
        );
    }
    let scalar_globals = if scalars.is_empty() {
        String::new()
    } else {
        format!(
            "\n    scalar_globals: [{}];",
            scalars
                .iter()
                .map(|(g, t)| format!("{g}: {t}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let copy: Vec<String> = globals
        .iter()
        .map(|g| format!("            {g} = port::original_global(\"{g}\");"))
        .collect();
    let original_init = |which: &str| {
        format!(
            "|builtin| unsafe {{\n        type Init = unsafe extern \"C\" fn(u8) -> O;\n        let res = port::original::<Init>(\"{which}initialize_{init}\")(builtin);\n        if lean_io_result_is_error(res) {{\n            return Some(res);\n        }}\n        lean_dec_ref(res);\n{}\n        None\n    }}",
            copy.join("\n")
        )
    };
    let (runtime_body, meta_body) = (original_init("runtime_"), original_init("meta_"));
    let _ = writeln!(
        out,
        "\nslean_leanobj::module_init! {{\n    module: MODULE,\n    names: runtime_initialize_{init}, meta_initialize_{init}, initialize_{init};\n    imports: [\n{}\n    ];\n{phases}    globals: [{}];{scalar_globals}\n    aliases: [{}];\n    runtime: {};\n    meta: {};\n}}\n",
        imports.join("\n"),
        globals.join(", "),
        aliases.join(", "),
        runtime_body,
        meta_body,
    );
    let mut addrs: Vec<String> = aliases
        .iter()
        .chain(&globals)
        .chain(scalars.iter().map(|(g, _)| g))
        .map(|a| format!("        &raw const {a} as *const (),"))
        .collect();
    for i in ["runtime_initialize_", "meta_initialize_", "initialize_"] {
        addrs.push(format!("        {i}{init} as *const (),"));
    }
    let _ = writeln!(
        out,
        "/// Every entry point of the port, referenced from the binary so the linker keeps them.\npub fn entry_points() -> Vec<*const ()> {{\n    let mut v = forwarders();\n    v.extend([\n{}\n    ]);\n    v\n}}",
        addrs.join("\n")
    );
    Ok(out)
}

/// `cargo xtask port-sigs`: see [`PORT_SIGS_USAGE`].
pub fn port_sigs(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut lib = None;
    let mut obj = PathBuf::from("target/slean/obj");
    let mut required = false;
    let mut skeleton_mode = false;
    let mut modules = Vec::new();
    let mut all = false;
    let mut args = args;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lib" => lib = Some(PathBuf::from(args.next().ok_or("--lib needs a value")?)),
            "--all" => all = true,
            "--obj" => obj = PathBuf::from(args.next().ok_or("--obj needs a value")?),
            "--required" => required = true,
            "--skeleton" => {
                required = true;
                skeleton_mode = true;
            }
            m if !m.starts_with('-') => modules.push(m.to_string()),
            _ => return Err(format!("unknown argument {a}\n{PORT_SIGS_USAGE}")),
        }
    }
    let lib = lib.ok_or_else(|| format!("--lib is required\n{PORT_SIGS_USAGE}"))?;
    let referenced = if required {
        let lean_build = lib
            .parent()
            .and_then(Path::parent)
            .ok_or_else(|| format!("{}: not a Lean build's lib/lean", lib.display()))?;
        Some(referenced_symbols(&obj, lean_build)?)
    } else {
        None
    };
    for m in &modules {
        let file = lib.join(m.replace('.', "/")).with_extension("ir");
        let ir =
            slean_ir::load::read_ir_file(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        if skeleton_mode {
            let env = slean_ir::fileenv::FileEnv::open_modules(
                &[slean_ir::name::Name::from_dotted(m)],
                std::slice::from_ref(&lib),
            )?;
            print!(
                "{}",
                skeleton(
                    m,
                    &ir,
                    &env,
                    &obj,
                    referenced.as_ref().unwrap(),
                    &BTreeSet::new(),
                    &import_order(&env, m),
                )?
            );
            continue;
        }
        println!("{m}:");
        if let Some(referenced) = &referenced {
            let sigs: BTreeMap<String, (String, String)> = ir
                .decls
                .iter()
                .map(|d| (d.name().mangle("l_"), (d.name().to_string(), signature(d))))
                .collect();
            for s in required_symbols(m, &obj, referenced)? {
                let base = s.strip_suffix("___boxed").unwrap_or(&s);
                match sigs.get(base) {
                    Some((name, sig)) if base == s => println!("  {s}  {name} {sig}"),
                    Some((name, _)) => println!("  {s}  {name} (boxed: every argument owned)"),
                    None => println!("  {s}"),
                }
            }
            continue;
        }
        for d in &ir.decls {
            let name = d.name().to_string();
            if all {
                // Every declaration, with its allocation sites (for heartbeat bisection).
                let mut a = Allocs::default();
                if let Decl::Fdecl { body, .. } = d {
                    allocs(body, &mut a);
                }
                println!(
                    "  {name} {} [ctor {} reuse {} closure {} boxed {}]",
                    signature(d),
                    a.ctor,
                    a.reuse,
                    a.closure,
                    a.boxed
                );
            } else if !module_internal(&name) {
                println!("  {name} {}", signature(d));
            }
        }
    }
    Ok(())
}

/// A Lean program that elaborates a file command by command, as Lean's frontend does
/// (`Frontend.processCommand`, with `Elab.async` off so everything runs on this thread), and
/// prints each command's line and heartbeats. Run by each `lean` under test with `--run`.
const HEARTBEATS_DRIVER: &str = r#"import Lean
open Lean Elab Frontend

def loop (fileMap : FileMap) : FrontendM Unit := do
  repeat
    let pos := (← get).parserState.pos
    let h0 ← IO.getNumHeartbeats
    let done ← processCommand
    let h1 ← IO.getNumHeartbeats
    IO.println s!"{(fileMap.toPosition pos).line} {h1 - h0}"
    if done then break

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: lean --run heartbeats.lean FILE"; return 2
  let input ← IO.FS.readFile file
  initSearchPath (← findSysroot)
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := Elab.async.set {} false
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
  let commandState := Command.mkState env messages opts
  let _ ← ((loop inputCtx.fileMap).run { inputCtx }).run
    { commandState, parserState, cmdPos := parserState.pos }
  return 0
"#;

/// Per-command heartbeats of `file` under `lean` (lines "LINE HEARTBEATS").
fn command_heartbeats(
    lean: &Path,
    driver: &Path,
    file: &Path,
    lean_path: Option<&str>,
) -> Result<Vec<(u64, u64)>, String> {
    let mut cmd = std::process::Command::new(lean);
    cmd.arg("--run").arg(driver).arg(file);
    if let Some(p) = lean_path {
        cmd.env("LEAN_PATH", p);
    }
    let out = cmd
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    if !out.status.success() {
        return Err(format!(
            "{} --run on {}: {}\n{}",
            lean.display(),
            file.display(),
            out.status,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let mut rows = Vec::new();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let mut it = line.split(' ');
        if let (Some(l), Some(h), None) = (it.next(), it.next(), it.next())
            && let (Ok(l), Ok(h)) = (l.parse(), h.parse())
        {
            rows.push((l, h));
        }
    }
    Ok(rows)
}

/// `--heartbeats`: every command of every sample file must take as many heartbeats under the
/// patched `lean` as under the base one.
fn check_heartbeats(
    base: &Path,
    patched: &Path,
    samples: &[PathBuf],
    lean_path: Option<&str>,
) -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!("slean-heartbeats-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let driver = dir.join("heartbeats.lean");
    std::fs::write(&driver, HEARTBEATS_DRIVER).map_err(|e| e.to_string())?;
    let mut differ = 0;
    let mut commands = 0;
    for f in samples {
        let b = command_heartbeats(base, &driver, f, lean_path)?;
        let p = command_heartbeats(patched, &driver, f, lean_path)?;
        commands += b.len();
        if b.len() != p.len() {
            differ += 1;
            println!(
                "{}: {} commands under base, {} patched",
                f.display(),
                b.len(),
                p.len()
            );
            continue;
        }
        let diffs: Vec<String> = b
            .iter()
            .zip(&p)
            .filter(|(x, y)| x != y)
            .map(|((l, hb), (_, hp))| format!("line {l}: {hb} base, {hp} patched"))
            .collect();
        if !diffs.is_empty() {
            differ += 1;
            println!("{}: {} commands differ", f.display(), diffs.len());
            for d in diffs.iter().take(5) {
                println!("  {d}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    println!(
        "{} sample files, {commands} commands: {differ} files with heartbeat differences",
        samples.len()
    );
    if differ == 0 {
        Ok(())
    } else {
        Err(format!("{differ} files differ in heartbeats"))
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut base = None;
    let mut patched = None;
    let mut callers = Vec::new();
    let mut show_allocs = false;
    let mut heartbeats: Option<(PathBuf, PathBuf)> = None;
    let mut samples: Vec<PathBuf> = Vec::new();
    let mut lean_path: Option<String> = None;
    let mut jobs = std::thread::available_parallelism().map_or(8, |n| n.get());
    let mut args = args;
    while let Some(a) = args.next() {
        let mut val = || args.next().ok_or_else(|| format!("{a} needs a value"));
        match a.as_str() {
            "--base" => base = Some(PathBuf::from(val()?)),
            "--patched" => patched = Some(PathBuf::from(val()?)),
            "--callers" => callers.push(PathBuf::from(val()?)),
            "--allocs" => show_allocs = true,
            "--heartbeats" => {
                let b = PathBuf::from(val()?);
                let p = PathBuf::from(args.next().ok_or("--heartbeats needs two lean binaries")?);
                heartbeats = Some((b, p));
            }
            "--sample" => samples.push(PathBuf::from(val()?)),
            "--lean-path" => lean_path = Some(val()?),
            "--jobs" => jobs = val()?.parse().map_err(|e| format!("--jobs: {e}"))?,
            _ => return Err(format!("unknown argument {a}\n{USAGE}")),
        }
    }
    if let Some((b, p)) = &heartbeats {
        if samples.is_empty() {
            return Err(format!("--heartbeats needs --sample files\n{USAGE}"));
        }
        return check_heartbeats(b, p, &samples, lean_path.as_deref());
    }
    let base = base.ok_or_else(|| format!("--base is required\n{USAGE}"))?;
    let patched = patched.ok_or_else(|| format!("--patched is required\n{USAGE}"))?;
    if show_allocs {
        // Functions whose allocation sites differ (hooks aside): where heartbeats can move.
        let b = alloc_sites(&base, jobs)?;
        let p = alloc_sites(&patched, jobs)?;
        let mut n = 0;
        for (name, a) in &b {
            if let Some(pa) = p.get(name)
                && pa != a
            {
                n += 1;
                println!("{name}");
                println!("  base:    {a:?}");
                println!("  patched: {pa:?}");
            }
        }
        println!("{n} functions whose allocation sites differ");
        // Per module, every function included (specializations and lambdas a patch renumbers).
        let bm = module_alloc_sites(&base, jobs)?;
        let pm = module_alloc_sites(&patched, jobs)?;
        let mut m = 0;
        for (name, t) in &bm {
            if let Some(pt) = pm.get(name)
                && pt != t
            {
                m += 1;
                println!("{name}: (ctor, reuse, closure, boxed) base {t:?}, patched {pt:?}");
            }
        }
        println!("{m} modules whose allocation sites differ in total");
        return Ok(());
    }
    let b = signatures(&base, jobs)?;
    let p = signatures(&patched, jobs)?;
    let mut called: BTreeSet<String> = BTreeSet::new();
    for dir in &callers {
        let per_file = for_each_ir(dir, jobs, |decls| {
            let mut out = BTreeSet::new();
            for d in decls {
                if let Decl::Fdecl { body, .. } = d {
                    callees(body, &mut out);
                }
            }
            out
        })?;
        called.extend(per_file.into_iter().flatten());
    }
    let called_lean: BTreeSet<&String> = called.iter().filter(|n| b.contains_key(*n)).collect();
    let mut errors = Vec::new();
    let mut internal = Vec::new();
    for (name, sig) in &b {
        let problem = match p.get(name) {
            None => format!("missing in the patched library: {name} {sig}"),
            Some(s) if s != sig => {
                format!("signature changed: {name}\n  base:    {sig}\n  patched: {s}")
            }
            Some(_) => continue,
        };
        if module_internal(name) && !called_lean.contains(name) {
            internal.push(problem);
        } else {
            errors.push(problem);
        }
    }
    let added: Vec<&String> = p.keys().filter(|n| !b.contains_key(*n)).collect();
    println!(
        "{} declarations in the base library, {} in the patched one",
        b.len(),
        p.len()
    );
    if !callers.is_empty() {
        println!(
            "{} distinct functions called by the --callers code, {} of them Lean's",
            called.len(),
            called_lean.len()
        );
    }
    let (internal_added, added): (Vec<&String>, Vec<&String>) =
        added.into_iter().partition(|n| module_internal(n));
    println!("{} declarations added:", added.len());
    for n in &added {
        println!("  {n} {}", p[*n]);
    }
    println!(
        "module-internal differences (no other module can call these): {} changed or missing, {} added",
        internal.len(),
        internal_added.len()
    );
    for e in &internal {
        println!("  {}", e.replace('\n', "\n  "));
    }
    if errors.is_empty() {
        println!("every declaration other modules can call keeps its signature");
        Ok(())
    } else {
        for e in &errors {
            eprintln!("{e}");
        }
        Err(format!("{} declarations differ", errors.len()))
    }
}

pub const DECL_SIGS_USAGE: &str = "  decl-sigs --lib <lib/lean> <Decl>...
      For calling compiled Lean functions from a Rust port: each declaration's C entry point as a
      Rust `extern` line (`Void` parameters dropped, as in the unboxed C signature; scalars as
      Rust integers, everything else `O`), its borrowed parameters marked, read from every .ir file
      in --lib. A declaration's `_redArg` form is its own name (`Lean.f._redArg`).
";

/// The Rust type of an IR type in a C signature.
pub(crate) fn rust_ty(t: &slean_ir::types::IrType) -> &'static str {
    use slean_ir::types::IrType;
    match t {
        IrType::UInt8 => "u8",
        IrType::UInt16 => "u16",
        IrType::UInt32 => "u32",
        IrType::UInt64 => "u64",
        IrType::USize => "usize",
        IrType::Float => "f64",
        IrType::Float32 => "f32",
        _ => "O",
    }
}

/// `cargo xtask decl-sigs`: see [`DECL_SIGS_USAGE`].
/// The C symbol a call of `d` links against: an `extern`'s C entry (`@[extern "lean_io_realpath"]`;
/// its `l_` name does not exist), else the mangled `l_` name. An inline C extern has no symbol:
/// the line says so and names its boxed wrapper.
pub(crate) fn c_symbol(d: &Decl) -> String {
    use slean_ir::types::ExternEntry;
    let mangled = d.name().mangle("l_");
    let Decl::Extern { ext, .. } = d else {
        return mangled;
    };
    let c = |b: &slean_ir::name::Name| matches!(b.to_string().as_str(), "c" | "all");
    match ext.iter().find(|e| match e {
        ExternEntry::Adhoc(b) | ExternEntry::Inline(b, _) | ExternEntry::Standard(b, _) => c(b),
        ExternEntry::Opaque => false,
    }) {
        Some(ExternEntry::Standard(_, sym)) => sym.clone(),
        Some(ExternEntry::Inline(_, expr)) => {
            format!("{mangled}___boxed /* inline C `{expr}`, no symbol of its own */")
        }
        _ => mangled,
    }
}

pub fn decl_sigs(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut lib = None;
    let mut names = Vec::new();
    let mut args = args;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lib" => lib = Some(PathBuf::from(args.next().ok_or("--lib needs a value")?)),
            n if !n.starts_with('-') => names.push(n.to_string()),
            _ => return Err(format!("unknown argument {a}\n{DECL_SIGS_USAGE}")),
        }
    }
    let lib = lib.ok_or_else(|| format!("--lib is required\n{DECL_SIGS_USAGE}"))?;
    let want: BTreeSet<String> = names.iter().cloned().collect();
    let found = for_each_ir(&lib, 16, |decls| {
        decls
            .iter()
            .filter(|d| want.contains(&d.name().to_string()))
            .map(|d| {
                use slean_ir::types::IrType;
                let params: Vec<String> = d
                    .params()
                    .iter()
                    .filter(|p| p.ty != IrType::Void)
                    .enumerate()
                    .map(|(i, p)| {
                        let b = if p.borrow { " /* @& */" } else { "" };
                        format!("a{i}: {}{b}", rust_ty(&p.ty))
                    })
                    .collect();
                let line = format!(
                    "    fn {}({}) -> {}; // {} {}",
                    c_symbol(d),
                    params.join(", "),
                    rust_ty(d.result_type()),
                    d.name(),
                    signature(d)
                );
                (d.name().to_string(), line)
            })
            .collect::<Vec<_>>()
    })?;
    let found: BTreeMap<String, String> = found.into_iter().flatten().collect();
    // A symbol no library under --lib defines would fail only at the final link of `cargo
    // xtask slean` (an `@[export]` declaration has another C name; lean.h inlines have none).
    let defined = defined_symbols(&lib);
    for n in &names {
        match found.get(n) {
            Some(l) => {
                let sym = l
                    .trim_start()
                    .strip_prefix("fn ")
                    .and_then(|s| s.split('(').next())
                    .unwrap_or_default();
                if !defined.is_empty() && !defined.contains(sym) {
                    println!(
                        "{l}\n    // ^ {sym} is not defined in {}: an @[export] declaration (its C name is in its source), a lean.h inline, or a symbol of another library",
                        lib.display()
                    );
                } else {
                    println!("{l}");
                }
            }
            None => println!("    // {n}: not found"),
        }
    }
    Ok(())
}

/// The global symbols the static libraries in `lib` define (`nm -g --defined-only`); empty when
/// `nm` is unavailable.
pub(crate) fn defined_symbols(lib: &Path) -> BTreeSet<String> {
    let mut libs: Vec<PathBuf> = std::fs::read_dir(lib)
        .map(|d| {
            d.filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().is_some_and(|x| x == "a"))
                .collect()
        })
        .unwrap_or_default();
    libs.sort();
    let Ok(o) = std::process::Command::new("nm")
        .args(["-g", "--defined-only"])
        .args(&libs)
        .output()
    else {
        return BTreeSet::new();
    };
    String::from_utf8_lossy(&o.stdout)
        .lines()
        .filter_map(|l| {
            let mut w = l.split_whitespace();
            match (w.next(), w.next(), w.next()) {
                (Some(_), Some(_), Some(s)) => Some(s.to_string()),
                _ => None,
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::ordered_imports;
    use std::collections::BTreeSet;

    /// spec 016 FR17: the port keeps an extracted closed term only when code the module still runs
    /// compiled reaches it. Here `f` (unported) reads `f._closed_0`, which reads `f._closed_1`;
    /// `g` (ported) alone reads `g._closed_0`.
    #[test]
    fn only_closed_terms_compiled_code_reaches_are_kept() {
        use slean_ir::name::Name;
        use slean_ir::types::{Arg, Decl, DeclInfo, Expr, FnBody, Instr, IrType, Terminal};
        let n = |s: &str| s.split('.').fold(Name::from_comps(vec![]), |n, c| n.str(c));
        let decl = |name: &str, reads: &[&str]| Decl::Fdecl {
            name: n(name),
            params: vec![],
            ty: IrType::Object,
            body: FnBody {
                instrs: reads
                    .iter()
                    .enumerate()
                    .map(|(i, r)| Instr::Vdecl(i as u32, IrType::Object, Expr::Fap(n(r), vec![])))
                    .collect(),
                term: Terminal::Ret(Arg::Var(0)),
            },
            info: DeclInfo::default(),
        };
        let decls = vec![
            decl("M.f", &["M.f._closed_0"]),
            decl("M.f._closed_0", &["M.f._closed_1"]),
            decl("M.f._closed_1", &[]),
            decl("M.g", &["M.g._closed_0"]),
            decl("M.g._closed_0", &[]),
        ];
        let reached = super::reached_closed_terms(&decls, |d| *d == n("M.g"));
        let mut got: Vec<String> = reached.iter().map(|d| d.to_string()).collect();
        got.sort();
        assert_eq!(got, ["M.f._closed_0", "M.f._closed_1"]);
    }

    /// spec 004 FR14: `decl-sigs` names the symbol a call links against: an extern's C entry
    /// (`IO.FS.realPath` is `lean_io_realpath`; `l_IO_FS_realPath` does not exist), the mangled
    /// name otherwise.
    #[test]
    fn decl_sigs_name_an_externs_c_symbol() {
        use slean_ir::name::Name;
        use slean_ir::types::{Decl, ExternEntry, IrType};
        let n = |s: &str| s.split('.').fold(Name::from_comps(vec![]), |n, c| n.str(c));
        let ext = |e: ExternEntry| Decl::Extern {
            name: n("IO.FS.realPath"),
            params: vec![],
            ty: IrType::Object,
            ext: vec![e],
        };
        assert_eq!(
            super::c_symbol(&ext(ExternEntry::Standard(
                n("all"),
                "lean_io_realpath".into()
            ))),
            "lean_io_realpath"
        );
        assert!(
            super::c_symbol(&ext(ExternEntry::Inline(n("c"), "#1 + #2".into())))
                .starts_with("l_IO_FS_realPath___boxed")
        );
        assert_eq!(
            super::c_symbol(&ext(ExternEntry::Opaque)),
            "l_IO_FS_realPath"
        );
    }

    fn header(entries: &[(&str, bool)]) -> Vec<(String, bool)> {
        entries.iter().map(|(s, m)| (s.to_string(), *m)).collect()
    }

    fn set<'a>(names: &[&'a str]) -> BTreeSet<&'a str> {
        names.iter().copied().collect()
    }

    /// spec 016 FR3: a generated initializer runs its imports in the header's order, not sorted.
    /// Lean.Compiler.LCNF.Basic's header order is not alphabetical; running its imports sorted
    /// registered environment extensions in another order than the original, and an
    /// environment image restored under the other order crashed `#eval 1 + 1`.
    #[test]
    fn imports_run_in_header_order() {
        let names = [
            "Lean_Meta_Instances",
            "Lean_Compiler_ExternAttr",
            "Lean_Compiler_Specialize",
            "Lean_Compiler_LCNF_Types",
            "Init_Omega",
            "Lean_Runtime",
        ];
        let h = header(&names.map(|n| (n, false)));
        let got =
            ordered_imports("Lean.Compiler.LCNF.Basic", &h, &set(&names), &set(&names)).unwrap();
        assert_eq!(got.all, names.to_vec());
        assert_eq!(got.runtime, names.to_vec());
        assert!(got.meta.is_empty());
        let mut sorted = got.all.clone();
        sorted.sort();
        assert_ne!(
            got.all, sorted,
            "the case must distinguish header order from sorted order"
        );
    }

    /// spec 016 FR3: as `emitInitFn`, the runtime initializer runs the non-`meta` imports, the
    /// comptime one the `meta` imports' runtime initializers, each import once (a module imported
    /// both ways, as Init.Coe imports Init.Prelude, appears in both phases' lists once).
    #[test]
    fn meta_imports_run_in_the_comptime_initializer() {
        let h = header(&[
            ("Prelude", false),
            ("Prelude", true),
            ("Syntax", true),
            ("Defs", false),
        ]);
        let names = ["Prelude", "Syntax", "Defs"];
        let got = ordered_imports("M", &h, &set(&names), &set(&names)).unwrap();
        assert_eq!(got.all, vec!["Prelude", "Syntax", "Defs"]);
        assert_eq!(got.runtime, vec!["Prelude", "Defs"]);
        assert_eq!(got.meta, vec!["Prelude", "Syntax"]);
    }

    /// spec 016 FR3: imports whose initializer the object never calls are left out, in order.
    #[test]
    fn imports_keep_order_when_filtered() {
        let h = header(&[("C", false), ("A", false), ("B", false)]);
        let got = ordered_imports("M", &h, &set(&["B", "C"]), &set(&["B", "C"])).unwrap();
        assert_eq!(got.all, vec!["C", "B"]);
        assert_eq!(got.runtime, vec!["C", "B"]);
    }

    /// spec 016 FR3: an import initializer the object calls but the header lacks is an error,
    /// never appended in some other order.
    #[test]
    fn unknown_import_initializer_is_an_error() {
        let h = header(&[("A", false)]);
        let err = ordered_imports("M", &h, &set(&["A", "Z"]), &set(&["A"])).unwrap_err();
        assert!(err.contains("initialize_Z"), "{err}");
        let err = ordered_imports("M", &h, &set(&["A"]), &set(&["A", "Z"])).unwrap_err();
        assert!(err.contains("runtime_initialize_Z"), "{err}");
    }
}
