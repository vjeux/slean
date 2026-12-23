//! The IR and skeleton helpers of `abi-gen`: declarations' signatures and Rust types, a module's
//! imports in its initializer's order, the parts of a module's skeleton (its forwarders, aliases and
//! closed terms), and the C symbols Lean's runtime defines.

use slean_ir::types::Decl;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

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
    let init = slean_ir::name::Name::from_dotted(module).mangle("");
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
        .map(|s| slean_base::symbol::boxed(s))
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

/// The skeleton of a Rust port of `module`, in which every symbol the port must define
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
    /// (spec 016): (boxed symbol, C symbol, parameter C types with their borrows, result C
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

/// spec 016: the extracted closed terms (`X._closed_N`) that code the module still runs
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
    lean_h_inline: &slean_base::hash::table::FxHashSet<String>,
    schedule: &[crate::abi::calls::Step],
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
        let boxed = slean_base::symbol::boxed(&env.symbol_stem(name));
        if skip.contains(&boxed) {
            continue;
        }
        let Some(c) = ext.iter().find_map(|e| match e {
            slean_ir::types::ExternEntry::Standard(_, c) => Some(c.clone()),
            _ => None,
        }) else {
            continue;
        };
        // lean.h's `static inline` functions have no symbol, but those the runtime exports do.
        if lean_h_inline.contains(&c) && !runtime_lean_h_exports().contains(&c) {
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
        if let (Some(ps), Some(r)) = (ps, rust_type(d.result_type()).filter(|r| *r != "()")) {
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
            crate::abi::calls::Step::Init(e) if e.init_fn.is_some() => {
                add_global(c_sym(&e.decl));
            }
            crate::abi::calls::Step::Constant { name, .. } => {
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

/// spec 016, spec 002 FR30: lean.h's `static inline` functions the runtime exports as
/// symbols (slean-rt-core's `lean_h_exports.rs`, for the object code compiled from Init's and Std's
/// IR), over which an `@[extern]` declaration's boxed form can be built in Rust.
pub(crate) fn runtime_lean_h_exports() -> &'static BTreeSet<String> {
    static EXPORTS: std::sync::OnceLock<BTreeSet<String>> = std::sync::OnceLock::new();
    EXPORTS.get_or_init(|| {
        let path = crate::util::repo_root().join("engines/slean-rt-core/src/lean_h_exports.rs");
        lean_h_export_names(&std::fs::read_to_string(path).unwrap_or_default())
    })
}

/// [`runtime_c_symbols`], read once.
fn runtime_symbols() -> &'static BTreeSet<String> {
    static SYMS: std::sync::OnceLock<BTreeSet<String>> = std::sync::OnceLock::new();
    SYMS.get_or_init(runtime_c_symbols)
}

/// spec 002 FR30: the C symbols slean's runtime crates define: slean-rt-core's `lean.h` exports
/// ([`runtime_lean_h_exports`]), its `extern "C"` functions and `export_name`s, and slean-rt-std's
/// `native fn` exports.
fn runtime_c_symbols() -> BTreeSet<String> {
    let root = crate::util::repo_root();
    let mut out: BTreeSet<String> = runtime_lean_h_exports().clone();
    let mut files: Vec<PathBuf> = std::fs::read_dir(root.join("engines/slean-rt-core/src"))
        .map(|d| d.filter_map(|e| e.ok().map(|e| e.path())).collect())
        .unwrap_or_default();
    files.retain(|p| p.extension().is_some_and(|e| e == "rs"));
    files.sort();
    for f in &files {
        out.extend(runtime_defined_symbols(
            &std::fs::read_to_string(f).unwrap_or_default(),
        ));
    }
    let std_exports = root.join("engines/slean-rt/src/exports.rs");
    for line in std::fs::read_to_string(std_exports)
        .unwrap_or_default()
        .lines()
    {
        if let Some(rest) = line.trim_start().strip_prefix("native fn ")
            && let Some(name) = rest.split('(').next()
            && name.starts_with("lean_")
        {
            out.insert(name.trim().to_string());
        }
    }
    out
}

/// The `lean_` symbols a runtime source file defines: `extern "C"` (or `"C-unwind"`) functions,
/// `#[abi(frame)]` entries (a safe `fn` the attribute exports under its name, spec 003 FR19) and
/// `export_name = "lean_..."` attributes (an `extern` block's imports are not definitions).
fn runtime_defined_symbols(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    // after an `#[abi(frame)]` attribute, until its function (past other attributes and comments)
    let mut framed = false;
    for line in text.lines() {
        let line = line.trim_start();
        if line.starts_with("#[abi(frame)]") {
            framed = true;
            continue;
        }
        if framed {
            if let Some(rest) = line.strip_prefix("pub fn ").or(line.strip_prefix("fn ")) {
                let end = rest
                    .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .unwrap_or(rest.len());
                if rest[..end].starts_with("lean_") && rest[end..].starts_with('(') {
                    out.insert(rest[..end].to_string());
                }
                framed = false;
            } else if !line.starts_with("#[") && !line.starts_with("//") {
                framed = false;
            }
        }
        if let Some(i) = line.find("export_name = \"lean_") {
            let rest = &line[i + "export_name = \"".len()..];
            if let Some(end) = rest.find('"') {
                out.insert(rest[..end].to_string());
            }
        }
        for abi in ["extern \"C\" fn ", "extern \"C-unwind\" fn "] {
            if let Some(i) = line.find(abi) {
                let rest = &line[i + abi.len()..];
                let end = rest
                    .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .unwrap_or(rest.len());
                if rest[..end].starts_with("lean_") && rest[end..].starts_with('(') {
                    out.insert(rest[..end].to_string());
                }
            }
        }
    }
    out
}

/// The `lean_` functions `lean_h_exports.rs`'s text exports: its `fn lean_<name>(` items (its
/// definitions, the `obj_exports!` and `twin_exports!` items), and the names its list macros
/// (`float_exports!`, `uint_exports!`, `sint_exports!`, ...: an invocation of one of its own macros
/// with no `fn` item) each expand into a `#[no_mangle]` function.
fn lean_h_export_names(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for line in text.lines() {
        let mut rest = line;
        while let Some(i) = rest.find("fn lean_") {
            let tail = &rest[i + 3..];
            let end = tail
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(tail.len());
            if tail[end..].trim_start().starts_with('(') {
                out.insert(tail[..end].to_string());
            }
            rest = &tail[end..];
        }
    }
    let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
    // The file's own macros: an invocation of another (`assert_eq!` in its tests) exports nothing.
    let local: BTreeSet<&str> = text
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("macro_rules! "))
        .map(|r| r.split(|c: char| !ident(c)).next().unwrap_or(""))
        .filter(|n| !n.is_empty())
        .collect();
    let mut at = 0;
    while at < text.len() {
        let line_end = text[at..].find('\n').map_or(text.len(), |i| at + i);
        let line = &text[at..line_end];
        let start = at + (line.len() - line.trim_start().len());
        at = line_end + 1;
        // An invocation of one of the file's macros opening a line: `name!(` or `name! {`.
        let s = &text[start..line_end];
        let Some(bang) = s.find('!') else { continue };
        if !local.contains(&s[..bang]) {
            continue;
        }
        let Some(open) = s[bang + 1..].trim_start().chars().next() else {
            continue;
        };
        let close = match open {
            '(' => ')',
            '{' => '}',
            _ => continue,
        };
        let body_start = start + bang + 1 + s[bang + 1..].find(open).unwrap_or(0) + 1;
        let mut depth = 1usize;
        let mut body_end = text.len();
        for (k, c) in text[body_start..].char_indices() {
            if c == open {
                depth += 1;
            } else if c == close {
                depth -= 1;
                if depth == 0 {
                    body_end = body_start + k;
                    break;
                }
            }
        }
        let body = &text[body_start..body_end];
        if body.split(|c: char| !ident(c)).any(|w| w == "fn") {
            continue;
        }
        for w in body.split(|c: char| !ident(c)) {
            if w.starts_with("lean_") {
                out.insert(w.to_string());
            }
        }
        at = at.max(body_end);
    }
    out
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
    let init = slean_ir::name::Name::from_dotted(module).mangle("");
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
        // spec 016: an `@[extern]` declaration's boxed form only calls its C symbol: built in
        // Rust over that symbol (whichever side defines it), not forwarded to the original's.
        if base != s
            && let Decl::Extern { ext, .. } = d
            && let Some(c) = ext.iter().find_map(|e| match e {
                slean_ir::types::ExternEntry::Standard(_, c) => Some(c.clone()),
                _ => None,
            })
            // A C symbol the original's wrapper references: a linkable function, not one of
            // lean.h's `static inline` ones (`lean_uint8_to_uint64`), which only the original's
            // compiled wrapper has; or one the runtime defines as a symbol (slean-rt-core's
            // `lean_h_exports`: `lean_thunk_get_own`, `lean_mk_thunk`, ...; its other C entries:
            // `lean_uint64_mix_hash`); or one of the C library's math functions, which a compiler
            // may turn into an instruction in the original's (`fabs`, spec 010 FR67).
            && (undefined.contains(&c)
                || runtime_symbols().contains(&c)
                || crate::c_math::is_c_math(&c))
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
            if let (Some(ps), Some(r)) = (ps, rust_type(d.result_type()).filter(|r| *r != "()")) {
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
    // unset-globals check requires (spec 016).
    let listed: BTreeSet<String> = globals
        .iter()
        .chain(&aliases)
        .cloned()
        .chain(scalars.iter().map(|(s, _)| s.clone()))
        .collect();
    // spec 016: an extracted closed term (or a boxed constant of one, or of a ported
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

#[cfg(test)]
mod tests {
    /// spec 016: the runtime's `extern "C"` functions, `#[abi(frame)]` entries and `export_name`s
    /// count, its imports and its other functions do not.
    #[test]
    fn the_runtime_s_defined_symbols_are_read() {
        let text = "#[unsafe(no_mangle)]\n\
                    pub extern \"C-unwind\" fn lean_version_get_major(u: lean_obj_arg) -> lean_obj_res {\n\
                    #[unsafe(export_name = \"lean_nat_to_int\")]\n\
                    unsafe extern \"C\" {\n    fn lean_imported(x: u8) -> u8;\n}\n\
                    #[abi(frame)]\n/// a doc line\n#[inline(never)]\n\
                    pub fn lean_internal_is_stage0(_unit: Owned) -> bool {\n\
                    fn lean_helper(x: u8) -> u8 {\n";
        let names = super::runtime_defined_symbols(text);
        assert!(names.contains("lean_version_get_major") && names.contains("lean_nat_to_int"));
        assert!(names.contains("lean_internal_is_stage0"));
        assert!(!names.contains("lean_imported") && !names.contains("lean_helper"));
    }

    /// spec 016: the runtime's exported lean.h functions are read from every form
    /// `lean_h_exports.rs` writes them in: its functions, its `fn` item macros and its list macros
    /// (spec 002 FR29: `Float.add`'s and `UInt8.log2`'s boxed forms are built over
    /// `lean_float_add` and `lean_uint8_log2`, which `float_exports!` and `uint_exports!` define).
    #[test]
    fn the_runtime_s_lean_h_exports_are_read() {
        let text = "    fn lean_thunk_get_own(t: b_lean_obj_arg) -> lean_obj_res {\n\
                    twin_exports! {\n    fn lean_mk_thunk(c: lean_obj_arg) -> lean_obj_res;\n}\n\
                    // fn lean_not_a_fn\n\
                    macro_rules! float_exports {\n    ($t:ty, $($n:ident),*) => { lean_in_a_rule };\n}\n\
                    macro_rules! uint_exports {\n    ($($t:ty: $($n:ident),*;)*) => {};\n}\n\
                    float_exports!(f64, lean_float_add,\n    lean_float_to_uint8: u8);\n\
                    uint_exports! {\n    u8: lean_uint8_log2, lean_uint8_to_float;\n}\n\
                    obj_exports! {\n    fn lean_int8_of_int(a: b_lean_obj_arg) -> u8 {\n        \
                    lean_int8_of_big_int(a) as u8\n    }\n}\n\
                    #[test]\nfn t() {\n    assert_eq!(lean_not_exported(0), 0);\n}\n";
        let names = super::lean_h_export_names(text);
        assert!(names.contains("lean_thunk_get_own") && names.contains("lean_mk_thunk"));
        assert!(!names.contains("lean_not_a_fn"));
        for n in [
            "lean_float_add",
            "lean_float_to_uint8",
            "lean_uint8_log2",
            "lean_uint8_to_float",
            "lean_int8_of_int",
        ] {
            assert!(names.contains(n), "{n}: {names:?}");
        }
        for n in [
            "lean_in_a_rule",
            "lean_int8_of_big_int",
            "lean_obj_arg",
            "lean_not_exported",
        ] {
            assert!(!names.contains(n), "{n}: {names:?}");
        }
    }

    use super::ordered_imports;
    use std::collections::BTreeSet;

    /// spec 016: the port keeps an extracted closed term only when code the module still runs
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

    fn header(entries: &[(&str, bool)]) -> Vec<(String, bool)> {
        entries.iter().map(|(s, m)| (s.to_string(), *m)).collect()
    }

    fn set<'a>(names: &[&'a str]) -> BTreeSet<&'a str> {
        names.iter().copied().collect()
    }

    /// spec 002 FR5: a generated initializer runs its imports in the header's order, not sorted.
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

    /// spec 002 FR5: as `emitInitFn`, the runtime initializer runs the non-`meta` imports, the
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

    /// spec 002 FR5: imports whose initializer the object never calls are left out, in order.
    #[test]
    fn imports_keep_order_when_filtered() {
        let h = header(&[("C", false), ("A", false), ("B", false)]);
        let got = ordered_imports("M", &h, &set(&["B", "C"]), &set(&["B", "C"])).unwrap();
        assert_eq!(got.all, vec!["C", "B"]);
        assert_eq!(got.runtime, vec!["C", "B"]);
    }

    /// spec 002 FR5: an import initializer the object calls but the header lacks is an error,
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
