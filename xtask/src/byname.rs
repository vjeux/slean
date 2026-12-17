//! `cargo xtask byname-check [--root DIR] [--tsv FILE] [--dynamic FILE] [--check]`: every place
//! where slean's code reaches a symbol BY NAME at run time (compiled Lean's code or data, or
//! anything else the process or a library defines), with the names each site can reach (spec 040
//! FR37; the coordinator, Dec 12: one exhaustive list of the calls from the all-Rust binary into
//! compiled Lean, "stop the whack-a-mole").
//!
//! Two kinds of sites:
//! - direct calls of a by-name API in hand-written code: `dlsym`, `dlopen`, lean-obj's
//!   `dynsym::{lookup, find, dlsym_addr}`, slean-leanobj's `port::{original, resolve,
//!   original_addr, original_addr_if_linked, original_cached, original_global,
//!   original_global_value, set_original_global, register_init_constant, eval_constant,
//!   eval_constant_bits, local_symbols}` and its `original!` macro, slean-ir's `lookup_symbol`,
//!   and every `"slean_lean_…"` string literal. A site whose name argument is a literal is
//!   enumerated; one whose name is computed is listed apart, with its expression, unless it is a
//!   reviewed site of [`DYNAMIC`] (the wrappers whose names come from their callers, the IR
//!   interpreter and JIT, user dynlibs);
//! - the names the generated glue passes to those APIs, read from each `src/gen/exports.rs`'s
//!   `export!` inputs: `forward` entries (`original!`), port symbols (`original_cached`, when
//!   the port is switched off or checked), `globals`/`aliases`/`scalar_globals` and global ports
//!   (`original_global`, `set_original_global`, `original_addr(_if_linked)`), initializers (the
//!   original's, when the module's port is off), and `init_steps` (`resolve` of each init entry,
//!   the builtin fallback, and each constant's store and `eval_constant` of its declaration).
//!   Pending ports are type-checked only: no run-time glue, no names.
//!
//! The templates the APIs are called from in macros (lean-obj-macros' `export!`, slean-leanobj's
//! `macro_rules!`) take their names from the invocations, enumerated as above.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  byname-check [--root DIR] [--tsv FILE] [--dynamic FILE] [--check]
      Every run-time by-name lookup site in crates/ (dlsym, dlopen, lean_obj::dynsym, the port
      machinery's original/resolve/original_global/..., the export! glue's names, the IR
      interpreter's native lookups, \"slean_lean_\" literals) with each name it can reach, as TSV
      rows crate<TAB>file:line<TAB>api<TAB>symbol (--tsv, default stdout); the sites whose names
      are computed, with their expressions (--dynamic, default stderr). --check: fail on a
      computed-name site that is not one of the reviewed ones (spec 040 FR40).
";

/// A site and one name it can reach.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Row {
    pub krate: String,
    pub loc: String,
    pub api: String,
    pub symbol: String,
}

/// A site whose names are computed at run time.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Dynamic {
    pub krate: String,
    pub loc: String,
    pub api: String,
    pub expr: String,
    /// What feeds it, for a reviewed site ([`DYNAMIC`]); empty otherwise.
    pub fed_by: String,
}

/// By-name functions: (name as called, index of the name argument). A name with `::` matches
/// the qualified call only.
const CALLS: &[(&str, usize)] = &[
    ("dlsym", 1),
    ("dlopen", 0),
    ("dlsym_addr", 0),
    ("dynsym::lookup", 0),
    ("dynsym::find", 0),
    ("lookup_symbol", 0),
    ("lookup_native", 0),
    ("port::original", 0),
    ("port::resolve", 0),
    ("original_addr", 0),
    ("original_addr_if_linked", 0),
    ("original_cached", 1),
    ("original_global", 0),
    ("original_global_value", 0),
    ("set_original_global", 0),
    ("register_init_constant", 1),
    ("eval_constant", 1),
    ("eval_constant_bits", 1),
    ("local_symbols", 1),
];

/// The reviewed computed-name sites: (file suffix, API, what feeds it). A site matches on its
/// file and API; `--check` fails on any other computed-name site.
pub const DYNAMIC: &[(&str, &str, &str)] = &[
    (
        "crates/slean-rt-core/src/os.rs",
        "dlsym",
        "spec 035 FR11: slean-rt-core's cross-platform process symbol lookup wrapper (`dlsym(RTLD_DEFAULT, …)` on Unix; `slean_win_symtab_lookup` / `GetProcAddress` on Windows); names come from its callers",
    ),
    (
        "crates/slean-rt-core/src/startup.rs",
        "dlsym",
        "spec 035 FR10: `lean_initialize`'s shim initializers in a program on slean's libleanshared, the two literals its loop names (`slean_bundled_shim_initialize`, `slean_exe_shim_initialize`)",
    ),
    (
        "crates/slean-image/src/lib.rs",
        "dynsym::lookup",
        "an import image's closure code (spec 003 FR14, spec 011 FR11): the names of its authenticated code table, each an exported Lean function (`l_…`, `verify::is_code_name`), resolved to check its closures",
    ),
    (
        "crates/slean-image/src/lib.rs",
        "dlsym_addr",
        "an import image's closure code (spec 003 FR14): the same names as `dynsym::lookup` there (`l_…`, or `lp_…` for a Lake package's ahead-of-time compiled library), for a function a loaded library exports; a save names such a function only when this lookup gives back its address",
    ),
    (
        "crates/slean-image/src/init_state.rs",
        "dynsym::lookup",
        "spec 011 FR19: an import image's initializers' state, the `l_…` names of the exported object globals whose slots held the reference cells the imports' initializers wrote (found by walking the exported slots at the save, `dynsym::object_slots`), looked up again on a hit to restore each cell",
    ),
    (
        "crates/slean-leanobj/src/port.rs",
        "*",
        "the port machinery's own wrappers: the name is their caller's (export! glue, macros), enumerated at the call sites",
    ),
    (
        "crates/lean-obj/src/dynsym.rs",
        "*",
        "lean-obj's dynsym wrappers: the name is their caller's",
    ),
    (
        "crates/slean-ir/src/abi.rs",
        "*",
        "slean-ir's lookup_symbol/dlopen wrappers: names from its callers (interpreter, JIT, AOT)",
    ),
    (
        "crates/slean-ir/src/interp.rs",
        "lookup_symbol",
        "the IR interpreter: the C symbol of a declaration it calls natively (its IR's extern/native name, or the mangled name of a compiled declaration: any declaration of the loaded modules)",
    ),
    (
        "crates/slean-ir/src/jit/mod.rs",
        "lookup_symbol",
        "the JIT: C symbols of the declarations its IR calls (extern names, mangled compiled names)",
    ),
    (
        "crates/slean-ir/src/jit/aot.rs",
        "lookup_symbol",
        "AOT: C symbols of the declarations a package's code calls",
    ),
    (
        "crates/slean-ir/src/interp.rs",
        "lookup_native",
        "the IR interpreter: the C symbol of a declaration it calls natively (boxed or mangled name, or its @[export] name), found only in slean's executable or a library slean-ir opened or the user named (spec 003 FR14)",
    ),
    (
        "crates/slean-ir/src/jit/mod.rs",
        "lookup_native",
        "the JIT: C symbols of the declarations its IR calls (extern names, boxed wrappers, mangled compiled names), found only where spec 003 FR14 allows",
    ),
    (
        "crates/slean-ir/src/jit/aot.rs",
        "lookup_native",
        "AOT: C symbols of the declarations a package's code calls, found only where spec 003 FR14 allows",
    ),
    (
        "crates/slean-ir/src/precompile.rs",
        "lookup_native",
        "spec 015 FR21: whether slean may call the C function a library's @[extern] names (from its built IR or its source), asked, never called",
    ),
    (
        "crates/slean-ir/src/jit/aot.rs",
        "dlopen",
        "AOT: the ahead-of-time libraries next to the Lean files (paths from their manifests)",
    ),
    (
        "crates/slean-ir/src/capi.rs",
        "lookup_symbol",
        "slean-ir's C API: `slean_cpp_<symbol>` for the C++ symbol its caller names; boxed forms of IR declarations",
    ),
    (
        "crates/slean-ir/src/main.rs",
        "lookup_symbol",
        "slean-ir's test driver: the symbol given on its command line",
    ),
    (
        "crates/slean-ir/tests/runtime_imports.rs",
        "lookup_symbol",
        "slean-ir's spec 015 FR15 test: each name of JIT_RUNTIME_IMPORTS (listed as jit-import rows)",
    ),
    (
        "crates/slean-ir/src/jit/shim.rs",
        "lookup_symbol",
        "the plugin shim (spec 015 FR18): the symbols a library Dynlib.load opens imports (its ELF dynamic symbols), checked against this process",
    ),
    (
        "crates/slean-ir/tests/plugin_shim.rs",
        "lookup_symbol",
        "slean-ir's spec 015 FR18 test: the symbols Lean's prebuilt Beam plugin imports",
    ),
    (
        "crates/slean-ir/tests/plugin_shim.rs",
        "lookup_native",
        "slean-ir's spec 003 FR14 test: a function the loaded shim defines (one of its dynamic symbols)",
    ),
    (
        "crates/slean-frontend/src/cpp/dynlib.rs",
        "*",
        "Lean's loadDynlib / Symbol.runAsInit: user dynlibs and the init symbols Lean's code names",
    ),
    (
        "crates/lean-obj/src/builtin.rs",
        "*",
        "the builtin registry's fallback: the init function or global of a registered declaration (from its registry entry)",
    ),
    (
        "crates/slean-kernel-lean/tests/libstdcxx_rehash_policy.rs",
        "dlsym",
        "libstdc++'s rehash-policy symbols (C++ runtime, not Lean), compared with the kernel's port",
    ),
    (
        "crates/lean-obj/tests/dynsym.rs",
        "dlsym_addr",
        "lean-obj's dynsym test: symbols of its own test binary",
    ),
];

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let mut root = PathBuf::from(".");
    let (mut tsv, mut dynamic_out, mut check) = (None, None, false);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--root" => {
                i += 1;
                root = PathBuf::from(args.get(i).ok_or("--root needs a value")?);
            }
            "--tsv" => {
                i += 1;
                tsv = Some(PathBuf::from(args.get(i).ok_or("--tsv needs a value")?));
            }
            "--dynamic" => {
                i += 1;
                dynamic_out = Some(PathBuf::from(args.get(i).ok_or("--dynamic needs a value")?));
            }
            "--check" => check = true,
            a => return Err(format!("byname-check: unknown argument {a}\n{USAGE}")),
        }
        i += 1;
    }
    let (rows, dynamic, rec) = scan(&root)?;
    let mut out = String::from("crate\tfile:line\tapi\tsymbol\n");
    for r in &rows {
        out.push_str(&format!(
            "{}\t{}\t{}\t{}\n",
            r.krate, r.loc, r.api, r.symbol
        ));
    }
    match &tsv {
        Some(p) => std::fs::write(p, &out).map_err(|e| format!("{}: {e}", p.display()))?,
        None => print!("{out}"),
    }
    let mut dyn_text = String::from("crate\tfile:line\tapi\texpression\tfed by\n");
    for d in &dynamic {
        dyn_text.push_str(&format!(
            "{}\t{}\t{}\t{}\t{}\n",
            d.krate,
            d.loc,
            d.api,
            d.expr,
            if d.fed_by.is_empty() {
                "UNREVIEWED"
            } else {
                &d.fed_by
            }
        ));
    }
    match &dynamic_out {
        Some(p) => std::fs::write(p, &dyn_text).map_err(|e| format!("{}: {e}", p.display()))?,
        None => eprint!("{dyn_text}"),
    }
    for r in &rec {
        eprintln!(
            "recursion\t{}\t{}\t{}\t{}\t{}\t{}",
            r.kind,
            r.loc,
            r.port,
            r.via,
            r.symbol,
            if r.back.is_empty() { "itself" } else { &r.back }
        );
    }
    let symbols: BTreeSet<&str> = rows.iter().map(|r| r.symbol.as_str()).collect();
    eprintln!(
        "byname-check: {} rows ({} distinct names), {} computed-name sites ({} unreviewed), {} self-recursive delegations",
        rows.len(),
        symbols.len(),
        dynamic.len(),
        dynamic.iter().filter(|d| d.fed_by.is_empty()).count(),
        rec.len()
    );
    let new = new_recursions(&rec);
    if check && !new.is_empty() {
        let mut msg = format!(
            "byname-check: {} new self-recursive delegations (spec 040 FR41):\n",
            new.len()
        );
        for r in new {
            msg.push_str(&format!(
                "  {} {} calls {} ({})\n",
                r.loc, r.port, r.via, r.symbol
            ));
        }
        return Err(msg);
    }
    if check {
        let bad: Vec<&Dynamic> = dynamic.iter().filter(|d| d.fed_by.is_empty()).collect();
        if !bad.is_empty() {
            let mut msg = String::from(
                "byname-check: computed-name lookups that cannot be enumerated statically (use a literal name, or review the site in xtask/src/byname.rs's DYNAMIC with what feeds it):\n",
            );
            for d in bad {
                msg.push_str(&format!("  {} {} {}\n", d.loc, d.api, d.expr));
            }
            return Err(msg);
        }
    }
    Ok(())
}

/// spec 040 FR40: fails on a computed-name site that is not a reviewed one ([`DYNAMIC`]).
pub fn check(root: &Path) -> Result<(), String> {
    let (_, dynamic, rec) = scan(root)?;
    let bad: Vec<&Dynamic> = dynamic.iter().filter(|d| d.fed_by.is_empty()).collect();
    if bad.is_empty() && new_recursions(&rec).is_empty() {
        return Ok(());
    }
    let rec: Vec<&Recursion> = new_recursions(&rec);
    if !rec.is_empty() {
        let mut msg = String::from(
            "byname-check: ports whose call into compiled Lean is their own symbol: in the all-Rust binary they recurse until the stack overflows (spec 040 FR41; call the Rust code, or fix the fallback):\n",
        );
        for r in &rec {
            msg.push_str(&format!(
                "  {} {} calls {} ({}){}\n",
                r.loc,
                r.port,
                r.via,
                r.symbol,
                if r.back.is_empty() {
                    String::new()
                } else {
                    format!(": {}", r.back)
                }
            ));
        }
        return Err(msg);
    }
    let mut msg = String::from(
        "byname-check: by-name lookups whose names cannot be enumerated statically (name a literal, or review the site in xtask/src/byname.rs's DYNAMIC with what feeds it; spec 040 FR40):\n",
    );
    for d in bad {
        msg.push_str(&format!("  {} {} {}\n", d.loc, d.api, d.expr));
    }
    Err(msg)
}

/// Every `.rs` file under `root/crates`, sorted.
fn rust_files(root: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![root.join("crates")];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            let name = e.file_name().to_string_lossy().into_owned();
            if p.is_dir() {
                if name != "target" && !name.starts_with('.') {
                    stack.push(p);
                }
            } else if name.ends_with(".rs") {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

/// The sites of the tree at `root`.
pub fn scan(root: &Path) -> Result<(Vec<Row>, Vec<Dynamic>, Vec<Recursion>), String> {
    let mut rows = Vec::new();
    let mut dynamic = Vec::new();
    let files = rust_files(root);
    // The typed originals every export! defines (`<module>::originals::<port fn>`), and the
    // crate-wide names `pub use` re-exports an originals module or function under.
    let mut table = Originals::default();
    let mut texts = Vec::new();
    for path in &files {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        if text.contains("lean_obj::export!") {
            originals_of_exports(&text, &mut table);
        }
        texts.push(text);
    }
    for (path, text) in files.iter().zip(&texts) {
        if !path.to_string_lossy().contains("/gen/") {
            let krate = crate_of(root, path);
            for (name, target) in use_bindings(&blank_comments(text)) {
                if target.public {
                    table
                        .reexports
                        .entry(krate.clone())
                        .or_default()
                        .insert(name, target);
                }
            }
        }
    }
    for path in files {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        let krate = rel
            .strip_prefix("crates/")
            .and_then(|r| r.split('/').next())
            .unwrap_or("")
            .to_string();
        let text = std::fs::read_to_string(&path).map_err(|e| format!("{rel}: {e}"))?;
        if !rel.contains("/gen/") && krate != "lean-obj-macros" {
            scan_originals(&krate, &rel, &text, &table, &mut rows, &mut dynamic);
        }
        // spec 016 FR67: a crate's module-initializer table, the generated glue's module tables.
        if rel.ends_with(&format!("/{}", crate::module_init::FILE)) {
            scan_module_init(&krate, &rel, &text, &mut rows);
            continue;
        }
        // The `export!` inputs: the generated glue, and hand-written blocks (self-tests, natives).
        if text.contains("lean_obj::export!") {
            scan_exports(&krate, &rel, &text, &mut rows);
            if rel.ends_with("/src/gen/exports.rs") {
                continue;
            }
        }
        // Proc-macro templates take their names from the macro inputs (the export! inputs read
        // above), and so do macro_rules! templates (`stringify!($x)`): both skipped.
        if krate == "lean-obj-macros" {
            continue;
        }
        scan_code(&krate, &rel, &text, &mut rows, &mut dynamic);
    }
    jit_imports(root, &mut rows);
    rows.sort();
    rows.dedup();
    dynamic.sort();
    dynamic.dedup();
    let rec = recursions(root, &table);
    Ok((rows, dynamic, rec))
}

/// `text` with comments blanked (newlines kept, so offsets and line numbers stay), string and
/// char literals intact.
fn blank_comments(text: &str) -> String {
    let b = text.as_bytes();
    let mut out = b.to_vec();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'/' if b.get(i + 1) == Some(&b'/') => {
                while i < b.len() && b[i] != b'\n' {
                    out[i] = b' ';
                    i += 1;
                }
            }
            b'/' if b.get(i + 1) == Some(&b'*') => {
                let mut depth = 0;
                while i < b.len() {
                    if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
                        depth += 1;
                        out[i] = b' ';
                        out[i + 1] = b' ';
                        i += 2;
                        continue;
                    }
                    if b[i] == b'*' && b.get(i + 1) == Some(&b'/') {
                        depth -= 1;
                        out[i] = b' ';
                        out[i + 1] = b' ';
                        i += 2;
                        if depth == 0 {
                            break;
                        }
                        continue;
                    }
                    if b[i] != b'\n' {
                        out[i] = b' ';
                    }
                    i += 1;
                }
            }
            b'r' if b.get(i + 1) == Some(&b'"') || b.get(i + 1) == Some(&b'#') => {
                // A raw string: skip to its end.
                let start = i;
                let mut j = i + 1;
                let mut hashes = 0;
                while b.get(j) == Some(&b'#') {
                    hashes += 1;
                    j += 1;
                }
                if b.get(j) != Some(&b'"') || (start > 0 && is_ident(b[start - 1])) {
                    i += 1;
                    continue;
                }
                j += 1;
                loop {
                    if j >= b.len() {
                        break;
                    }
                    if b[j] == b'"' && (0..hashes).all(|k| b.get(j + 1 + k) == Some(&b'#')) {
                        j += 1 + hashes;
                        break;
                    }
                    j += 1;
                }
                i = j;
            }
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    if b[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
                i += 1;
            }
            b'\'' => {
                // A char literal ('x', '\n', '\u{..}') or a lifetime: skip a char literal only.
                if b.get(i + 1) == Some(&b'\\') {
                    i += 2;
                    while i < b.len() && b[i] != b'\'' {
                        i += 1;
                    }
                    i += 1;
                } else if b.get(i + 2) == Some(&b'\'') {
                    i += 3;
                } else {
                    i += 1;
                }
            }
            _ => i += 1,
        }
    }
    String::from_utf8(out).unwrap_or_default()
}

fn is_ident(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

fn line_of(text: &str, off: usize) -> usize {
    text[..off].bytes().filter(|&c| c == b'\n').count() + 1
}

/// The arguments of the call whose `(` is at `open`: the top-level comma-separated pieces.
fn call_args(code: &str, open: usize) -> Vec<String> {
    let b = code.as_bytes();
    let mut depth = 0i32;
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut i = open;
    while i < b.len() {
        let c = b[i];
        match c {
            b'"' => {
                let s = i;
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    if b[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
                cur.push_str(&code[s..=i.min(b.len() - 1)]);
                i += 1;
                continue;
            }
            b'(' | b'[' | b'{' => {
                depth += 1;
                if depth > 1 {
                    cur.push(c as char);
                }
            }
            b')' | b']' | b'}' => {
                depth -= 1;
                if depth == 0 {
                    if !cur.trim().is_empty() {
                        out.push(cur.trim().to_string());
                    }
                    return out;
                }
                cur.push(c as char);
            }
            b',' if depth == 1 => {
                out.push(cur.trim().to_string());
                cur.clear();
            }
            _ => {
                if depth >= 1 {
                    cur.push(c as char);
                }
            }
        }
        i += 1;
    }
    out
}

/// The string a name argument names, if it is a literal (`"x"`, `c"x"`, `&"x"`, a
/// `CString::new("x")`, a `concat!` of literals).
fn literal(arg: &str) -> Option<String> {
    let a = arg.trim().trim_start_matches('&').trim();
    let a = a
        .strip_prefix("CString::new(")
        .or_else(|| a.strip_prefix("std::ffi::CString::new("))
        .map(|r| {
            r.trim_end_matches(".unwrap()")
                .trim_end_matches(".expect(\"a C symbol\")")
                .trim_end_matches(')')
        })
        .unwrap_or(a);
    let a = a.strip_suffix(".as_ptr()").unwrap_or(a);
    let a = a
        .strip_prefix('c')
        .filter(|r| r.starts_with('"'))
        .unwrap_or(a);
    if a.starts_with('"') && a.ends_with('"') && a.len() >= 2 && !a[1..a.len() - 1].contains('"') {
        return Some(a[1..a.len() - 1].to_string());
    }
    None
}

fn reviewed(rel: &str, api: &str) -> Option<&'static str> {
    DYNAMIC
        .iter()
        .find(|(f, a, _)| rel.ends_with(f) && (*a == "*" || *a == api))
        .map(|(_, _, why)| *why)
}

/// The direct by-name calls of hand-written code, and its `"slean_lean_…"` literals.
fn scan_code(krate: &str, rel: &str, text: &str, rows: &mut Vec<Row>, dynamic: &mut Vec<Dynamic>) {
    let code = blank_comments(text);
    let b = code.as_bytes();
    // Calls (and the `original!` macro).
    for &(name, argi) in CALLS {
        let mut from = 0;
        while let Some(k) = code[from..].find(name) {
            let at = from + k;
            from = at + name.len();
            // The name starts an identifier (or its qualified path).
            if at > 0 && is_ident(b[at - 1]) {
                continue;
            }
            // `port::original` must not match `port::original_addr`.
            let mut j = at + name.len();
            if j < b.len() && is_ident(b[j]) {
                continue;
            }
            // A definition (`fn name(`) or an import (`use ...`) is no call.
            let before = code[..at].trim_end();
            if before.ends_with("fn")
                || before.ends_with("::{")
                || before.ends_with(',') && is_use_line(&code, at)
            {
                continue;
            }
            // Turbofish.
            if code[j..].starts_with("::<") {
                let mut depth = 0;
                while j < b.len() {
                    if b[j] == b'<' {
                        depth += 1;
                    } else if b[j] == b'>' {
                        depth -= 1;
                        if depth == 0 {
                            j += 1;
                            break;
                        }
                    }
                    j += 1;
                }
            }
            while j < b.len() && b[j] == b' ' {
                j += 1;
            }
            if b.get(j) != Some(&b'(') {
                continue;
            }
            let args = call_args(&code, j);
            let api = name.rsplit("::").next().unwrap_or(name).to_string();
            let api = if name.contains("::") {
                name.to_string()
            } else {
                api
            };
            let loc = format!("{rel}:{}", line_of(&code, at));
            let Some(arg) = args.get(argi) else {
                continue;
            };
            push_site(krate, rel, &loc, &api, arg, rows, dynamic);
        }
    }
    // `original!(F, name)`.
    let mut from = 0;
    while let Some(k) = code[from..].find("original!(") {
        let at = from + k;
        from = at + 10;
        if at > 0 && is_ident(b[at - 1]) {
            continue;
        }
        let args = call_args(&code, at + 9);
        let loc = format!("{rel}:{}", line_of(&code, at));
        if let Some(arg) = args.get(1) {
            push_site(krate, rel, &loc, "original!", arg, rows, dynamic);
        }
    }
    // The builtin attributes: the registry resolves the registered value by name at startup
    // (`lean_obj::builtin::decl_closure`/`decl_pap` of its boxed entry, `decl_global` of its global).
    let mut from = 0;
    while let Some(k) = code[from..].find("#[lean_obj::builtin_") {
        let at = from + k;
        from = at + 1;
        let name_start = at + "#[lean_obj::".len();
        let name_end = code[name_start..]
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .map(|e| name_start + e)
            .unwrap_or(name_start);
        let kind = &code[name_start..name_end];
        if kind == "builtin_doc" || b.get(name_end) != Some(&b'(') {
            continue;
        }
        let args = call_args(&code, name_end);
        let named = |key: &str| {
            args.iter().find_map(|a| {
                let (k, v) = a.split_once('=')?;
                (k.trim() == key).then(|| literal(v.trim())).flatten()
            })
        };
        let Some(of) = named("value").or_else(|| named("decl")) else {
            continue;
        };
        let loc = format!("{rel}:{}", line_of(&code, at));
        // Which form the registry resolves (lean-obj-macros' builtin.rs `expand`): a parser's or
        // a descriptor's global, or the boxed entry of a closure; a registrar's per its `arity`.
        let form = match kind {
            "builtin_parser" | "builtin_inductive_elab" => Some(false),
            "builtin_registrar" => named("arity").map(|a| a != "0"),
            "builtin_simproc"
            | "builtin_dsimproc"
            | "builtin_cbv_simproc"
            | "builtin_grind_propagator" => Some(true),
            _ => Some(true),
        };
        let decl_for = |boxed: bool| {
            if boxed {
                (mangle::boxed_symbol(&of), "decl_closure: the boxed entry")
            } else {
                (mangle::symbol(&of), "decl_global: the constant's global")
            }
        };
        if let Some(boxed) = form {
            let (s, what) = decl_for(boxed);
            rows.push(Row {
                krate: krate.to_string(),
                loc: loc.clone(),
                api: format!("#[{kind}] (builtin registry, {what})"),
                symbol: s,
            });
        }
        if let Some(w) = named("wrap") {
            rows.push(Row {
                krate: krate.to_string(),
                loc: loc.clone(),
                api: format!("#[{kind}] wrap (builtin registry: decl_pap of the wrapper)"),
                symbol: mangle::boxed_symbol(&w),
            });
        }
    }
    // `"slean_lean_…"` literals (in strings: comments are blanked).
    let mut from = 0;
    while let Some(k) = code[from..].find("\"slean_lean_") {
        let at = from + k;
        from = at + 1;
        let end = code[at + 1..]
            .find('"')
            .map(|e| at + 1 + e)
            .unwrap_or(at + 1);
        let s = &code[at + 1..end];
        let loc = format!("{rel}:{}", line_of(&code, at));
        rows.push(Row {
            krate: krate.to_string(),
            loc,
            api: "\"slean_lean_\" literal".to_string(),
            symbol: s.to_string(),
        });
    }
}

fn is_use_line(code: &str, at: usize) -> bool {
    let start = code[..at].rfind(';').map(|p| p + 1).unwrap_or(0);
    code[start..at].trim_start().starts_with("use ") || code[start..at].contains(" use ")
}

fn push_site(
    krate: &str,
    rel: &str,
    loc: &str,
    api: &str,
    arg: &str,
    rows: &mut Vec<Row>,
    dynamic: &mut Vec<Dynamic>,
) {
    let arg = arg.split_whitespace().collect::<Vec<_>>().join(" ");
    if let Some(s) = literal(&arg) {
        rows.push(Row {
            krate: krate.to_string(),
            loc: loc.to_string(),
            api: api.to_string(),
            symbol: s,
        });
        return;
    }
    // A macro_rules! template: its names are the invocations' (enumerated there).
    if arg.contains("stringify!($") || arg.starts_with('$') {
        return;
    }
    dynamic.push(Dynamic {
        krate: krate.to_string(),
        loc: loc.to_string(),
        api: api.to_string(),
        expr: arg.clone(),
        fed_by: reviewed(rel, api.rsplit("::").next().unwrap_or(api))
            .or_else(|| reviewed(rel, api))
            .unwrap_or("")
            .to_string(),
    });
}

/// spec 016 FR67: the names a crate's module-initializer table hands to the by-name APIs: its
/// modules' initializers, their globals and their steps' symbols, as a module table's.
fn scan_module_init(krate: &str, rel: &str, text: &str, rows: &mut Vec<Row>) {
    let Ok(entries) = crate::module_init::parse(text) else {
        return;
    };
    let line_of = |needle: &str| {
        text.lines()
            .position(|l| l.contains(needle))
            .map_or(0, |i| i + 1)
    };
    let mut push = |needle: &str, api: &str, symbol: &str| {
        rows.push(Row {
            krate: krate.to_string(),
            loc: format!("{rel}:{}", line_of(needle)),
            api: api.to_string(),
            symbol: symbol.to_string(),
        });
    };
    for e in &entries {
        let stem = lean_export_abi::module_initializer(&e.module);
        let header = format!("{:?} {{", e.module);
        for s in [
            format!("runtime_initialize_{stem}"),
            format!("meta_initialize_{stem}"),
            format!("initialize_{stem}"),
        ] {
            push(
                &header,
                "module_init! (the original's initializer when the port is off)",
                &s,
            );
        }
        for g in &e.globals {
            push(g, "global (original_global, set_original_global)", g);
        }
        for g in &e.scalar_globals {
            let s = g.split(':').next().unwrap_or(g).trim();
            push(
                g,
                "scalar global (original_addr, original_addr_if_linked)",
                s,
            );
        }
        for item in e.steps.iter().chain(&e.meta_steps) {
            let toks: Vec<&str> = item.split_whitespace().collect();
            match toks.first().copied() {
                Some("init") => {
                    if let Some(sym) = toks.get(1) {
                        push(item, "init step (resolve: the init entry's function)", sym);
                    }
                    if let (Some(&"->"), Some(g)) = (toks.get(2), toks.get(3)) {
                        let api = if toks.len() > 4 {
                            "init step scalar global (original_addr_if_linked)"
                        } else {
                            "init step global (set_original_global)"
                        };
                        push(item, api, g);
                    }
                }
                Some("builtin") => {
                    if let Some(sym) = toks.get(1) {
                        push(
                            item,
                            "builtin step (resolve: the registration's original, checked or unported)",
                            sym,
                        );
                    }
                }
                Some("constant") => {
                    if let Some(sym) = toks.get(1) {
                        push(
                            item,
                            "constant step (set_original_global / original_addr_if_linked)",
                            sym,
                        );
                    }
                    if let Some(d) = toks.get(2) {
                        push(
                            item,
                            "constant step (eval_constant: the declaration's IR, interpreted)",
                            d.trim_matches('"'),
                        );
                    }
                }
                _ => {}
            }
        }
    }
}

/// The names a generated `src/gen/exports.rs` hands to the by-name APIs, from its `export!`
/// inputs.
fn scan_exports(krate: &str, rel: &str, text: &str, rows: &mut Vec<Row>) {
    let mut inside = false;
    let mut pending = false;
    let mut in_forward = false;
    let mut in_port: Option<String> = None;
    let mut push = |line: usize, api: &str, symbol: &str| {
        rows.push(Row {
            krate: krate.to_string(),
            loc: format!("{rel}:{line}"),
            api: api.to_string(),
            symbol: symbol.to_string(),
        });
    };
    for (n, raw) in text.lines().enumerate() {
        let line = n + 1;
        let l = raw.trim();
        if l.starts_with("lean_obj::export!") {
            inside = true;
            pending = false;
            in_forward = false;
            in_port = None;
            continue;
        }
        // A block ends with its closing brace at the start of a line.
        if raw == "}" {
            inside = false;
            continue;
        }
        if !inside {
            continue;
        }
        if l.starts_with("pending ") {
            pending = true;
        }
        if pending || l.starts_with("//") {
            continue;
        }
        if in_forward {
            if l.starts_with("];") {
                in_forward = false;
            } else if let Some(sym) = fn_symbol(l) {
                push(line, "forward! (original!: the original's code)", &sym);
            }
            continue;
        }
        if in_port.is_some() {
            if l == "}" {
                in_port = None;
            } else if let Some(sym) = fn_symbol(l) {
                push(
                    line,
                    "port (original_cached: the original when off or checked)",
                    &sym,
                );
            } else if let Some(r) = l.strip_prefix("boxed ") {
                push(
                    line,
                    "port boxed (original_cached when off or checked)",
                    r.trim_end_matches(';').trim(),
                );
            } else if let Some(r) = l.strip_prefix("red_arg ") {
                let sym = r
                    .split('(')
                    .next()
                    .unwrap_or(r)
                    .trim()
                    .trim_end_matches(';');
                push(
                    line,
                    "port _redArg (original_cached: the original when off or checked)",
                    sym,
                );
            }
            continue;
        }
        if let Some(r) = l.strip_prefix("initializers ") {
            for s in r.trim_end_matches(';').split(',') {
                push(
                    line,
                    "module_init! (the original's initializer when the port is off)",
                    s.trim(),
                );
            }
        } else if l.starts_with("forward [") {
            in_forward = !l.ends_with("];");
        } else if let Some(r) = l.strip_prefix("aliases [") {
            for s in list(r) {
                push(line, "alias (original_global)", &s);
            }
        } else if let Some(r) = l.strip_prefix("globals [") {
            for s in list(r) {
                push(line, "global (original_global, set_original_global)", &s);
            }
        } else if let Some(r) = l.strip_prefix("scalar_globals [") {
            for s in list(r) {
                let s = s.split(':').next().unwrap_or(&s).trim().to_string();
                push(
                    line,
                    "scalar global (original_addr, original_addr_if_linked)",
                    &s,
                );
            }
        } else if let Some(r) = l.strip_prefix("init_steps ") {
            for item in step_items(r) {
                let toks: Vec<&str> = item.split_whitespace().collect();
                match toks.first().copied() {
                    Some("init") => {
                        if let Some(sym) = toks.get(1) {
                            push(line, "init step (resolve: the init entry's function)", sym);
                        }
                        if let (Some(&"->"), Some(g)) = (toks.get(2), toks.get(3)) {
                            let api = if toks.len() > 4 {
                                "init step scalar global (original_addr_if_linked)"
                            } else {
                                "init step global (set_original_global)"
                            };
                            push(line, api, g);
                        }
                    }
                    Some("builtin") => {
                        if let Some(sym) = toks.get(1) {
                            push(
                                line,
                                "builtin step (resolve: the registration's original, checked or unported)",
                                sym,
                            );
                        }
                    }
                    Some("constant") => {
                        if let Some(sym) = toks.get(1) {
                            push(
                                line,
                                "constant step (set_original_global / original_addr_if_linked)",
                                sym,
                            );
                        }
                        if let Some(d) = toks.get(2) {
                            push(
                                line,
                                "constant step (eval_constant: the declaration's IR, interpreted)",
                                d.trim_matches('"'),
                            );
                        }
                    }
                    _ => {}
                }
            }
        } else if let Some(r) = l.strip_prefix("port \"") {
            in_port = Some(r.split('"').next().unwrap_or("").to_string());
        } else if let Some(r) = l.strip_prefix("hook fn ") {
            let sym = r.split('(').next().unwrap_or("").trim();
            push(
                line,
                "hook (original_cached: the original when off or checked)",
                sym,
            );
        } else if let Some(r) = l.strip_prefix("global ") {
            let sym = r
                .split(|c: char| c == ':' || c == '=' || c.is_whitespace())
                .next()
                .unwrap_or("");
            if r.contains(':') && r.find(':') < r.find('=') {
                push(line, "scalar global port (original_addr_if_linked)", sym);
            } else {
                push(line, "global port (set_original_global)", sym);
            }
        }
    }
}

/// The C symbol of a `fn sym(...)` line.
fn fn_symbol(l: &str) -> Option<String> {
    let r = l.strip_prefix("fn ")?;
    Some(r.split('(').next()?.trim().to_string())
}

/// The comma-separated identifiers of `a, b, c];`.
fn list(r: &str) -> Vec<String> {
    r.trim_end_matches(';')
        .trim_end_matches(']')
        .split(',')
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .collect()
}

/// The items of `runtime [a, b] meta [c];`, both lists.
fn step_items(r: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0;
    let mut cur = String::new();
    let mut in_str = false;
    for c in r.chars() {
        match c {
            '"' => {
                in_str = !in_str;
                cur.push(c);
            }
            '[' if !in_str => {
                depth += 1;
                cur.clear();
            }
            ']' if !in_str => {
                depth -= 1;
                if !cur.trim().is_empty() {
                    out.push(cur.trim().to_string());
                }
                cur.clear();
            }
            ',' if depth == 1 && !in_str => {
                out.push(cur.trim().to_string());
                cur.clear();
            }
            _ => {
                if depth >= 1 {
                    cur.push(c);
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR40: a literal name is enumerated, a computed one listed apart, and a
    /// macro_rules! template skipped (its invocations are scanned).
    #[test]
    fn literal_and_computed_names() {
        let mut rows = Vec::new();
        let mut dynamic = Vec::new();
        let text = r#"
fn f(name: &str) {
    // dlsym(h, "commented_out");
    let p = unsafe { libc::dlsym(libc::RTLD_DEFAULT, c"slean_kernel_reset_heartbeat".as_ptr()) };
    let q = slean_leanobj::port::original_global("l_Lean_foo");
    let r = slean_leanobj::port::original_global(&format!("l_{name}"));
    let s = "slean_lean_l_bar";
}
macro_rules! m { ($g:ident) => { $crate::port::original_global(stringify!($g)) } }
"#;
        scan_code("x", "crates/x/src/a.rs", text, &mut rows, &mut dynamic);
        let names: Vec<&str> = rows.iter().map(|r| r.symbol.as_str()).collect();
        assert!(names.contains(&"slean_kernel_reset_heartbeat"), "{names:?}");
        assert!(names.contains(&"l_Lean_foo"), "{names:?}");
        assert!(names.contains(&"slean_lean_l_bar"), "{names:?}");
        assert!(!names.contains(&"commented_out"), "{names:?}");
        assert_eq!(dynamic.len(), 1, "one computed name");
        assert!(dynamic[0].expr.contains("format!"));
        assert!(dynamic[0].fed_by.is_empty(), "unreviewed");
    }

    /// spec 040 FR41: a port whose fallback calls its own symbol through lean_calls is found (it
    /// recurses in the all-Rust binary), and one calling another port's symbol is not.
    #[test]
    fn a_port_calling_its_own_symbol_is_found() {
        let root = std::env::temp_dir().join(format!("byname-rec-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let w = |p: &str, t: &str| {
            let p = root.join(p);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, t).unwrap();
        };
        crate::lean_export::attributed_crate_for_test(
            &root.join("crates/slean-x"),
            "pub mod vocab;\n",
        );
        w(
            "crates/slean-x/src/vocab.rs",
            "#[lean_obj::lean_export(\"Lean.Expr.foo!\")]\npub fn foo_bang(e: &Expr) -> Expr { match e { _ => lean_calls::lean::expr::foo_bang(e) } }\n#[lean_obj::lean_export(\"Lean.Expr.bar\")]\npub fn bar(e: &Expr) -> Expr { lean_calls::lean::expr::foo_bang(e) }\n",
        );
        w(
            "crates/lean-calls/src/lean/expr.rs",
            "lean_obj::import! {\n    pub fn foo_bang(a0: &Expr) -> Expr = \"l_Lean_Expr_foo_x21\";\n}\n",
        );
        let rec = recursions(&root, &Originals::default());
        let _ = std::fs::remove_dir_all(&root);
        assert_eq!(rec.len(), 1, "only foo_bang calls itself");
        assert_eq!(rec[0].port, "vocab::foo_bang");
        assert_eq!(rec[0].symbol, "l_Lean_Expr_foo_x21");
        assert_eq!(rec[0].kind, KIND_SELF);
    }

    /// spec 040 FR40: calls into a typed originals module are found through a path, an alias,
    /// a named or glob import, and a macro_rules! template, and map to the ports' symbols.
    #[test]
    fn originals_through_aliases_imports_and_macros() {
        let exports = r#"lean_obj::export! {
    module lean_m = "Lean.M";
    port "Lean.M.f" = crate::m::f {
        fn l_Lean_M_f(x0: &lean_obj::Obj) -> lean_obj::Obj;
    }
    port "Lean.M.g" = crate::m::g {
        fn l_Lean_M_g(x0: &lean_obj::Obj) -> lean_obj::Obj;
    }
}
"#;
        let mut table = Originals::default();
        originals_of_exports(exports, &mut table);
        let code = r#"
use crate::exports::lean_m::originals as orig;
use crate::exports::lean_m::originals::{g as gg};
macro_rules! o { ($f:ident($($a:expr),*)) => { crate::exports::lean_m::originals::$f($($a),*) }; }
fn a(x: &Obj) { orig::f(x); }
fn b(x: &Obj) { gg(x); }
fn c(x: &Obj) { o!(f(x)); }
fn d(x: &Obj) { crate::exports::lean_m::originals::g(x); }
fn e() { run(orig::g); }
"#;
        let (mut rows, mut dynamic) = (Vec::new(), Vec::new());
        scan_originals(
            "k",
            "crates/k/src/a.rs",
            code,
            &table,
            &mut rows,
            &mut dynamic,
        );
        let hows: BTreeSet<(String, String)> = rows
            .iter()
            .map(|r| {
                (
                    r.api.split(':').next().unwrap_or("").to_string(),
                    r.symbol.clone(),
                )
            })
            .collect();
        for (how, sym) in [
            ("originals (alias", "l_Lean_M_f"),
            ("originals (import", "l_Lean_M_g"),
            ("originals (macro template", "l_Lean_M_f"),
            ("originals (path", "l_Lean_M_g"),
            ("originals (alias", "l_Lean_M_g"),
        ] {
            assert!(
                hows.contains(&(how.to_string(), sym.to_string())),
                "{how} {sym}: {hows:?}"
            );
        }
        assert!(dynamic.is_empty());
    }

    /// spec 040 FR40: the export! glue's names come from its inputs; pending ports have none.
    #[test]
    fn export_inputs() {
        let text = r#"lean_obj::export! {
    module m = "Lean.M";
    initializers runtime_initialize_Lean_M, meta_initialize_Lean_M, initialize_Lean_M;
    forward [
        fn l_Lean_M_fwd(a0: O) -> O;
    ];
    aliases [l_Lean_M_alias];
    globals [l_Lean_M_glob];
    scalar_globals [l_Lean_M_sc: u8];
    init_steps runtime [init l_Lean_M_init -> l_Lean_M_ext, constant l_Lean_M_c "Lean.M.c", builtin l_reg "Lean.M.elab" TermElab] meta [];
    port "Lean.M.f" = crate::m::f {
        fn l_Lean_M_f(x0: &lean_obj::Obj) -> lean_obj::Obj;
        boxed l_Lean_M_f___boxed;
        red_arg l_Lean_M_f___redArg(x0);
    }
    global l_Lean_M_k = crate::m::k;
}
lean_obj::export! {
    pending m_pending;
    port "Lean.M.p" = crate::m::p {
        fn l_Lean_M_p(x0: &lean_obj::Obj) -> lean_obj::Obj;
    }
}
"#;
        let mut rows = Vec::new();
        scan_exports("c", "crates/c/src/gen/exports.rs", text, &mut rows);
        let names: BTreeSet<&str> = rows.iter().map(|r| r.symbol.as_str()).collect();
        for n in [
            "initialize_Lean_M",
            "l_Lean_M_fwd",
            "l_Lean_M_alias",
            "l_Lean_M_glob",
            "l_Lean_M_sc",
            "l_Lean_M_init",
            "l_Lean_M_ext",
            "l_Lean_M_c",
            "Lean.M.c",
            "l_reg",
            "l_Lean_M_f",
            "l_Lean_M_f___boxed",
            "l_Lean_M_f___redArg",
            "l_Lean_M_k",
        ] {
            assert!(names.contains(n), "{n} missing: {names:?}");
        }
        assert!(
            !names.contains("l_Lean_M_p"),
            "a pending port has no run-time glue"
        );
    }
}

/// Lean's name mangling, as lean-obj-macros' builtin attributes compute the symbols they
/// register (a copy of crates/lean-obj-macros/src/builtin.rs's: a proc-macro crate cannot be
/// imported; keep the two in step).
mod mangle {

    /// A name's components: a component of digits only is a number (how Lean prints one).
    enum Part {
        Str(String),
        Num(u64),
    }

    fn parts(name: &str) -> Vec<Part> {
        name.split('.')
            .map(|p| match p.parse::<u64>() {
                Ok(n) if !p.is_empty() => Part::Num(n),
                _ => Part::Str(p.to_string()),
            })
            .collect()
    }

    /// `String.Internal.mangle`.
    fn mangle_str(s: &str, out: &mut String) {
        for c in s.chars() {
            if c.is_ascii_alphanumeric() {
                out.push(c);
            } else if c == '_' {
                out.push_str("__");
            } else if (c as u32) < 0x100 {
                out.push_str(&format!("_x{:02x}", c as u32));
            } else if (c as u32) < 0x10000 {
                out.push_str(&format!("_u{:04x}", c as u32));
            } else {
                out.push_str(&format!("_U{:08x}", c as u32));
            }
        }
    }

    /// `Lean.checkDisambiguation`: whether a mangled component could be read as an escape.
    fn check_disambiguation(s: &str) -> bool {
        let hex = |k: usize, rest: &str| {
            rest.len() >= k
                && rest[..k]
                    .chars()
                    .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c))
        };
        let mut rest = s;
        loop {
            let Some(b) = rest.chars().next() else {
                return true;
            };
            let after = &rest[b.len_utf8()..];
            match b {
                '_' => rest = after,
                'x' => return hex(2, after),
                'u' => return hex(4, after),
                'U' => return hex(8, after),
                _ => return b.is_ascii_digit(),
            }
        }
    }

    /// `Lean.Name.mangle n "l_"`: the C symbol of the declaration `name`, a constant's global.
    pub fn symbol(name: &str) -> String {
        let mut out = String::from("l_");
        let mut prev: Option<String> = None;
        for (i, p) in parts(name).into_iter().enumerate() {
            match p {
                Part::Str(s) => {
                    let mut m = String::new();
                    mangle_str(&s, &mut m);
                    if i == 0 {
                        if check_disambiguation(&m) {
                            out.push_str("00");
                        }
                    } else {
                        let prev_underscore = prev.as_ref().is_some_and(|p| p.ends_with('_'));
                        out.push_str(if prev_underscore || check_disambiguation(&m) {
                            "_00"
                        } else {
                            "_"
                        });
                    }
                    out.push_str(&m);
                    prev = Some(s);
                }
                Part::Num(k) => {
                    if i == 0 {
                        out.push_str(&format!("{k}_"));
                    } else {
                        out.push_str(&format!("_{k}_"));
                    }
                    prev = None;
                }
            }
        }
        out
    }

    /// [`symbol`], then `mkMangledBoxedName`: the C symbol of the declaration's boxed entry, which the
    /// export of its port defines.
    pub fn boxed_symbol(name: &str) -> String {
        let mut out = symbol(name);
        if out.ends_with("__") {
            out.push_str("_00__boxed");
        } else {
            out.push_str("___boxed");
        }
        out
    }
}

fn crate_of(root: &Path, path: &Path) -> String {
    let rel = path
        .strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/");
    rel.strip_prefix("crates/")
        .and_then(|r| r.split('/').next())
        .unwrap_or("")
        .to_string()
}

/// The typed originals of the export! blocks: module ident → Rust function name → the C symbols
/// of the ports it is (`slean_orig_<symbol>` calls each by name), and the crate-wide re-exports.
#[derive(Default)]
pub struct Originals {
    pub fns: std::collections::BTreeMap<String, std::collections::BTreeMap<String, Vec<String>>>,
    pub reexports:
        std::collections::BTreeMap<String, std::collections::BTreeMap<String, UseTarget>>,
}

/// What a name a `use` binds stands for, when it is an originals module or function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UseTarget {
    /// The export! module ident.
    pub module: String,
    /// `Some(f)`: the function `f` of its originals; `None`: the originals module itself; a glob
    /// is `Some("*")`.
    pub item: Option<String>,
    pub public: bool,
}

/// Records the switched-on ports of each export! block (pending blocks have no originals).
fn originals_of_exports(text: &str, table: &mut Originals) {
    let mut module: Option<String> = None;
    let mut pending = false;
    let mut port_fn: Option<String> = None;
    for raw in text.lines() {
        let l = raw.trim();
        if l.starts_with("lean_obj::export!") {
            module = None;
            pending = false;
            port_fn = None;
            continue;
        }
        if l.starts_with("pending ") {
            pending = true;
        }
        if pending {
            continue;
        }
        if let Some(r) = l.strip_prefix("module ") {
            module = r
                .split(|c: char| c == '=' || c.is_whitespace())
                .next()
                .map(str::to_string);
        } else if let Some(r) = l.strip_prefix("port \"") {
            // `port "Decl" = crate::path::rust_fn {`: the originals function is the last segment.
            let path = r.split_once('=').map(|(_, p)| p).unwrap_or("");
            let path = path.trim().trim_end_matches('{').trim();
            port_fn = path.rsplit("::").next().map(|s| s.trim().to_string());
        } else if l == "}" {
            port_fn = None;
        } else if let (Some(m), Some(f), Some(sym)) = (&module, &port_fn, fn_symbol(l)) {
            table
                .fns
                .entry(m.clone())
                .or_default()
                .entry(f.clone())
                .or_default()
                .push(sym);
        }
    }
}

/// Every name a file's `use` declarations bind to an originals module or function, with what it
/// stands for: `use a::m::originals [as x];`, `use a::m::originals::{f, g as h};`,
/// `use a::m::originals::*;`, nested groups, `pub use` (a re-export).
fn use_bindings(code: &str) -> Vec<(String, UseTarget)> {
    let mut out = Vec::new();
    let b = code.as_bytes();
    let mut from = 0;
    while let Some(k) = code[from..].find("use ") {
        let at = from + k;
        from = at + 4;
        if at > 0 && is_ident(b[at - 1]) {
            continue;
        }
        let public = code[..at].trim_end().ends_with("pub")
            || code[..at].trim_end().ends_with(')') && code[..at].contains("pub(");
        let Some(end) = code[at..].find(';') else {
            continue;
        };
        let tree: String = code[at + 4..at + end]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
        if !tree.contains("originals") {
            continue;
        }
        for (path, alias) in flatten_use(&tree) {
            let segs: Vec<&str> = path.split("::").map(str::trim).collect();
            let Some(oi) = segs.iter().position(|s| *s == "originals") else {
                continue;
            };
            if oi == 0 {
                continue;
            }
            let module = segs[oi - 1].to_string();
            let item = segs.get(oi + 1).map(|s| s.to_string());
            let name = match (&alias, &item) {
                (Some(a), _) => a.clone(),
                (None, Some(i)) if i != "*" => i.clone(),
                (None, Some(_)) => "*".to_string(),
                (None, None) => "originals".to_string(),
            };
            out.push((
                name,
                UseTarget {
                    module,
                    item,
                    public,
                },
            ));
        }
    }
    out
}

/// The paths of a use tree (`a::{b, c::{d as e}}`), each with its alias.
fn flatten_use(tree: &str) -> Vec<(String, Option<String>)> {
    fn go(prefix: &str, t: &str, out: &mut Vec<(String, Option<String>)>) {
        let t = t.trim();
        if let Some(open) = t.find('{') {
            let head = t[..open].trim().trim_end_matches("::");
            let inner = &t[open + 1..t.rfind('}').unwrap_or(t.len())];
            let p = join(prefix, head);
            let mut depth = 0;
            let mut cur = String::new();
            for c in inner.chars() {
                match c {
                    '{' => {
                        depth += 1;
                        cur.push(c);
                    }
                    '}' => {
                        depth -= 1;
                        cur.push(c);
                    }
                    ',' if depth == 0 => {
                        go(&p, &cur, out);
                        cur.clear();
                    }
                    _ => cur.push(c),
                }
            }
            if !cur.trim().is_empty() {
                go(&p, &cur, out);
            }
        } else if let Some((p, a)) = t.split_once(" as ") {
            out.push((join(prefix, p.trim()), Some(a.trim().to_string())));
        } else if !t.is_empty() {
            out.push((join(prefix, t), None));
        }
    }
    fn join(a: &str, b: &str) -> String {
        if a.is_empty() {
            b.to_string()
        } else if b.is_empty() || b == "self" {
            a.to_string()
        } else {
            format!("{a}::{b}")
        }
    }
    let mut out = Vec::new();
    go("", tree, &mut out);
    out
}

/// The calls of a file into a typed originals module: `…::m::originals::f(…)`, through an alias
/// (`use …::m::originals as o;` then `o::f(…)`), a named or glob import of its functions, a
/// crate-wide re-export, or a `macro_rules!` template (`originals::$f(…)`, enumerated from the
/// macro's invocations in the file).
fn scan_originals(
    krate: &str,
    rel: &str,
    text: &str,
    table: &Originals,
    rows: &mut Vec<Row>,
    dynamic: &mut Vec<Dynamic>,
) {
    let code = blank_comments(text);
    let b = code.as_bytes();
    let mut bindings: Vec<(String, UseTarget)> = use_bindings(&code);
    if let Some(re) = table.reexports.get(krate) {
        for (n, t) in re {
            bindings.push((n.clone(), t.clone()));
        }
    }
    let mut emit = |at: usize, module: &str, f: &str, how: &str| {
        let loc = format!("{rel}:{}", line_of(&code, at));
        match table.fns.get(module).and_then(|m| m.get(f)) {
            Some(syms) => {
                for s in syms {
                    rows.push(Row {
                        krate: krate.to_string(),
                        loc: loc.clone(),
                        api: format!(
                            "originals ({how}: slean_orig_<symbol> -> the compiled original)"
                        ),
                        symbol: s.clone(),
                    });
                }
            }
            None => dynamic.push(Dynamic {
                krate: krate.to_string(),
                loc,
                api: format!("originals ({how})"),
                expr: format!("{module}::originals::{f}"),
                fed_by: String::new(),
            }),
        }
    };
    // The identifier at `i` (and its end).
    let ident_at = |i: usize| -> Option<(String, usize)> {
        let mut j = i;
        while j < b.len() && is_ident(b[j]) {
            j += 1;
        }
        (j > i).then(|| (code[i..j].to_string(), j))
    };
    let is_call = |j: usize| {
        let mut k = j;
        if code[k..].starts_with("::<") {
            return true;
        }
        while k < b.len() && b[k] == b' ' {
            k += 1;
        }
        b.get(k) == Some(&b'(')
    };
    // Paths through `originals::` (the module named before it, or an alias `originals`).
    let mut from = 0;
    while let Some(k) = code[from..].find("originals::") {
        let at = from + k;
        from = at + 11;
        if at > 0 && is_ident(b[at - 1]) {
            continue;
        }
        let module = if code[..at].ends_with("::") {
            let s = &code[..at - 2];
            let start = s
                .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .map(|p| p + 1)
                .unwrap_or(0);
            s[start..].to_string()
        } else {
            match bindings
                .iter()
                .find(|(n, t)| n == "originals" && t.item.is_none())
            {
                Some((_, t)) => t.module.clone(),
                None => continue,
            }
        };
        // In a `use` declaration: bindings, not calls.
        let stmt_start = code[..at]
            .rfind([';', '{', '}'])
            .map(|p| p + 1)
            .unwrap_or(0);
        if code[stmt_start..at].trim_start().starts_with("use ")
            || code[stmt_start..at].contains("use ")
        {
            continue;
        }
        if code[at + 11..].starts_with('$') {
            // A macro_rules! template: `originals::$f(..)`; its invocations name `f`.
            let mstart = code[..at].rfind("macro_rules!");
            if let Some(ms) = mstart {
                let name: String = code[ms + 12..]
                    .trim_start()
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                let pat = format!("{name}!(");
                let mut f2 = 0;
                while let Some(k2) = code[f2..].find(&pat) {
                    let at2 = f2 + k2;
                    f2 = at2 + pat.len();
                    if at2 > 0 && is_ident(b[at2 - 1]) {
                        continue;
                    }
                    let mut i = at2 + pat.len();
                    while i < b.len() && b[i] == b' ' {
                        i += 1;
                    }
                    if let Some((f, _)) = ident_at(i) {
                        emit(at2, &module, &f, "macro template");
                    }
                }
            }
            continue;
        }
        // A call, or a reference passed on (`core_lookup(.., orig::f)`): both reach the original.
        if let Some((f, _)) = ident_at(at + 11) {
            emit(at, &module, &f, "path");
        }
    }
    // Aliases of an originals module (`o::f(..)`), named imports (`f(..)`), globs.
    for (name, t) in &bindings {
        if name == "originals" && t.item.is_none() {
            continue;
        }
        match &t.item {
            None => {
                let pat = format!("{name}::");
                let mut from = 0;
                while let Some(k) = code[from..].find(&pat) {
                    let at = from + k;
                    from = at + pat.len();
                    if at > 0 && (is_ident(b[at - 1]) || code[..at].ends_with("::")) {
                        continue;
                    }
                    if let Some((f, _)) = ident_at(at + pat.len()) {
                        emit(at, &t.module, &f, "alias");
                    }
                }
            }
            Some(item) => {
                let names: Vec<(String, String)> = if item == "*" {
                    table
                        .fns
                        .get(&t.module)
                        .map(|m| m.keys().map(|k| (k.clone(), k.clone())).collect())
                        .unwrap_or_default()
                } else {
                    vec![(name.clone(), item.clone())]
                };
                for (local, f) in names {
                    let mut from = 0;
                    while let Some(k) = code[from..].find(local.as_str()) {
                        let at = from + k;
                        from = at + local.len();
                        if at > 0
                            && (is_ident(b[at - 1])
                                || b[at - 1] == b'.'
                                || code[..at].ends_with("::"))
                        {
                            continue;
                        }
                        if code[..at].trim_end().ends_with("fn") {
                            continue;
                        }
                        let j = at + local.len();
                        if j < b.len() && is_ident(b[j]) {
                            continue;
                        }
                        if is_call(j) {
                            emit(
                                at,
                                &t.module,
                                &f,
                                if item == "*" { "glob import" } else { "import" },
                            );
                        }
                    }
                }
            }
        }
    }
}

/// A port whose call into compiled Lean comes back to itself in the finish tree (every port on,
/// held ones included): the call's target symbol is provided by the port, or by a port that calls
/// back into it (spec 040 FR41; the coordinator, Dec 12, found by perf-meta: `Expr.*!`
/// accessors whose panic path called `lean_calls::lean::expr::*_bang`, their own symbol).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Recursion {
    pub krate: String,
    pub loc: String,
    /// The port (crate-relative Rust path).
    pub port: String,
    /// How it calls (`lean_calls::…`, an `import!` item, `originals::…`) and the symbol.
    pub via: String,
    pub symbol: String,
    /// The port providing the symbol, and how it comes back (empty: the port itself).
    pub back: String,
    /// What happens in the all-Rust binary: [`KIND_SELF`], [`KIND_ORIGINAL`] or [`KIND_MUTUAL`].
    pub kind: &'static str,
}

/// A call into compiled Lean (`lean_calls`, an `import!` item) whose symbol the port itself
/// provides: it recurses until the stack overflows.
pub const KIND_SELF: &str = "self: recurses until the stack overflows";
/// A typed original (`originals::f`, `slean_orig_<symbol>`) of the port's own symbol: the
/// all-Rust binary has no `slean_lean_<symbol>`, so the call aborts.
pub const KIND_ORIGINAL: &str =
    "own original: aborts (no slean_lean_<symbol> in the all-Rust binary)";
/// A call into compiled Lean whose symbol another port provides, which calls back: Rust
/// recursion through the C symbol (terminates as the Lean recursion does; call it directly).
pub const KIND_MUTUAL: &str = "mutual: Rust recursion through the C symbol";

/// The finish tree's providers: C symbol → (crate, crate-relative path of the Rust function), from
/// every `ports.txt` entry with a Rust function (on, pending or held), and the exact symbols of
/// the export! port blocks.
fn providers(root: &Path) -> std::collections::BTreeMap<String, (String, String)> {
    let mut out = std::collections::BTreeMap::new();
    let Ok(rd) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for e in rd.flatten() {
        let krate = e.file_name().to_string_lossy().into_owned();
        let Ok(text) = crate::lean_export::ports_text(&e.path()) else {
            continue;
        };
        for line in text.lines() {
            let l = line.trim();
            let entry = if let Some(rest) = l.strip_prefix("# ") {
                if rest.starts_with("unreferenced") || !rest.contains("): ") {
                    continue;
                }
                rest.split_once("): ").map(|(_, e)| e).unwrap_or("")
            } else {
                l
            };
            let Some((decl, path)) = entry.split_once(" = ") else {
                continue;
            };
            let decl = decl.trim();
            if decl.is_empty() || decl.contains(' ') {
                continue;
            }
            let path = path.split(" (via ").next().unwrap_or(path).trim();
            let path = path.strip_prefix("crate::").unwrap_or(path).to_string();
            for s in [mangle::symbol(decl), mangle::boxed_symbol(decl)] {
                out.entry(s)
                    .or_insert_with(|| (krate.clone(), path.clone()));
            }
        }
        // The exact symbols of the glue's port blocks (switched on or pending).
        if let Ok(glue) = std::fs::read_to_string(e.path().join("src/gen/exports.rs")) {
            let mut cur: Option<String> = None;
            for raw in glue.lines() {
                let l = raw.trim();
                if let Some(r) = l.strip_prefix("port \"") {
                    cur = r.split_once("= ").map(|(_, p)| {
                        let p = p.trim().trim_end_matches('{').trim();
                        p.strip_prefix("crate::").unwrap_or(p).to_string()
                    });
                } else if l == "}" {
                    cur = None;
                } else if let Some(p) = &cur {
                    let sym = fn_symbol(l)
                        .or_else(|| {
                            l.strip_prefix("boxed ")
                                .map(|r| r.trim_end_matches(';').trim().to_string())
                        })
                        .or_else(|| {
                            l.strip_prefix("red_arg ").map(|r| {
                                r.split('(')
                                    .next()
                                    .unwrap_or(r)
                                    .trim()
                                    .trim_end_matches(';')
                                    .to_string()
                            })
                        });
                    if let Some(s) = sym {
                        out.insert(s, (krate.clone(), p.clone()));
                    }
                }
            }
        }
        // spec 016 FR67: an attributed crate's port entries are its functions' attributes.
        if crate::lean_export::is_attributed(&e.path())
            && let Ok(src) = crate::lean_export::scan(&e.path())
        {
            for f in src.exports() {
                for s in crate::lean_export::entry_symbols(f) {
                    out.insert(s, (krate.clone(), f.rust.clone()));
                }
            }
        }
    }
    out
}

/// lean-calls' typed calls: `lean_calls::<module path>::<fn>` → C symbol.
fn lean_calls_symbols(root: &Path) -> std::collections::BTreeMap<String, String> {
    let mut out = std::collections::BTreeMap::new();
    let base = root.join("crates/lean-calls/src");
    let mut stack = vec![base.clone()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
                continue;
            }
            let rel = p
                .strip_prefix(&base)
                .unwrap_or(&p)
                .to_string_lossy()
                .replace('\\', "/");
            let Some(stem) = rel.strip_suffix(".rs") else {
                continue;
            };
            let stem = stem.strip_suffix("/mod").unwrap_or(stem);
            if stem == "lib" {
                continue;
            }
            let module = format!("lean_calls::{}", stem.replace('/', "::"));
            let Ok(text) = std::fs::read_to_string(&p) else {
                continue;
            };
            for (name, sym) in import_items(&text) {
                out.insert(format!("{module}::{name}"), sym);
            }
        }
    }
    out
}

/// The `fn NAME(…) … = "SYMBOL"` items of a file's `import!` blocks (not `pap fn`s, which make
/// closures, not calls).
fn import_items(text: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for l in text.lines() {
        let t = l.trim();
        let t = t
            .strip_prefix("pub(crate) ")
            .or_else(|| t.strip_prefix("pub "))
            .unwrap_or(t);
        let Some(r) = t.strip_prefix("fn ") else {
            continue;
        };
        let Some(name) = r.split('(').next() else {
            continue;
        };
        let name = name.split('<').next().unwrap_or(name).trim();
        // The symbol: the string literal after the signature's ` = `.
        let Some(eq) = r.rfind("= \"") else {
            continue;
        };
        let after = &r[eq + 3..];
        let Some(end) = after.find('"') else {
            continue;
        };
        out.push((name.to_string(), after[..end].to_string()));
    }
    out
}

/// The body of `fn name` in `code` (comments blanked): its offset and text, braces included.
fn fn_body<'a>(code: &'a str, name: &str) -> Option<(usize, &'a str)> {
    let b = code.as_bytes();
    let pat = format!("fn {name}");
    let mut from = 0;
    while let Some(k) = code[from..].find(&pat) {
        let at = from + k;
        from = at + pat.len();
        let end = at + pat.len();
        if (at > 0 && is_ident(b[at - 1])) || (end < b.len() && is_ident(b[end])) {
            continue;
        }
        // The body's opening brace: the first `{` after the signature at depth 0 of parens.
        let mut i = end;
        let mut paren = 0i32;
        while i < b.len() {
            match b[i] {
                b'(' | b'<' if paren >= 0 => paren += 1,
                b')' | b'>' => paren -= 1,
                b';' if paren <= 0 => break,
                b'{' if paren <= 0 => {
                    let start = i;
                    let mut depth = 0;
                    while i < b.len() {
                        match b[i] {
                            b'{' => depth += 1,
                            b'}' => {
                                depth -= 1;
                                if depth == 0 {
                                    return Some((at, &code[start..=i]));
                                }
                            }
                            _ => {}
                        }
                        i += 1;
                    }
                    return None;
                }
                _ => {}
            }
            i += 1;
        }
    }
    None
}

/// The source file of a crate-relative module path's items.
fn module_file(root: &Path, krate: &str, segs: &[&str]) -> Option<PathBuf> {
    let src = root.join("crates").join(krate).join("src");
    if segs.is_empty() {
        return Some(src.join("lib.rs")).filter(|p| p.is_file());
    }
    let joined = segs.join("/");
    [
        src.join(format!("{joined}.rs")),
        src.join(format!("{joined}/mod.rs")),
    ]
    .into_iter()
    .find(|p| p.is_file())
}

/// The calls into compiled Lean in `body` (from file `code`): (offset, how, target symbol).
fn delegations(
    code: &str,
    body_at: usize,
    body: &str,
    calls: &std::collections::BTreeMap<String, String>,
    table: &Originals,
) -> Vec<(usize, String, String)> {
    let mut out = Vec::new();
    let b = body.as_bytes();
    let ident_end = |i: usize| {
        let mut j = i;
        while j < b.len() && (is_ident(b[j]) || (b[j] == b':' && b.get(j + 1) == Some(&b':'))) {
            if b[j] == b':' {
                j += 2;
            } else {
                j += 1;
            }
        }
        j
    };
    let next_is_call = |j: usize| {
        let mut k = j;
        while k < b.len() && b[k] == b' ' {
            k += 1;
        }
        b.get(k) == Some(&b'(') || body[k.min(body.len())..].starts_with("::<")
    };
    // Qualified `lean_calls::a::b::f(`.
    let mut from = 0;
    while let Some(k) = body[from..].find("lean_calls::") {
        let at = from + k;
        from = at + 12;
        if at > 0 && is_ident(b[at - 1]) {
            continue;
        }
        let end = ident_end(at);
        let path = body[at..end].trim_end_matches(':');
        if next_is_call(end) {
            if let Some(sym) = calls.get(path) {
                out.push((body_at + at, path.to_string(), sym.clone()));
            }
        }
    }
    // `use lean_calls::…` bindings of the file, and its own `import!` items.
    let mut aliases: Vec<(String, String)> = Vec::new();
    let mut from = 0;
    while let Some(k) = code[from..].find("use lean_calls::") {
        let at = from + k;
        from = at + 4;
        let Some(end) = code[at..].find(';') else {
            continue;
        };
        let tree: String = code[at + 4..at + end]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
        for (path, alias) in flatten_use(&tree) {
            let last = path.rsplit("::").next().unwrap_or(&path).to_string();
            aliases.push((alias.unwrap_or(last), path));
        }
    }
    for (name, sym) in import_items(code) {
        aliases.push((name.clone(), format!("import! {name} = {sym}")));
    }
    for (alias, path) in &aliases {
        let mut from = 0;
        while let Some(k) = body[from..].find(alias.as_str()) {
            let at = from + k;
            from = at + alias.len();
            if at > 0 && (is_ident(b[at - 1]) || body[..at].ends_with("::") || b[at - 1] == b'.') {
                continue;
            }
            let end = at + alias.len();
            if end < b.len() && is_ident(b[end]) {
                continue;
            }
            if let Some(sym) = path
                .strip_prefix("import! ")
                .and_then(|r| r.split_once(" = "))
                .map(|(_, s)| s)
            {
                if next_is_call(end) {
                    out.push((body_at + at, format!("import! {alias}"), sym.to_string()));
                }
                continue;
            }
            // A function binding (`f(`) or a module alias (`m::f(`).
            if next_is_call(end) {
                if let Some(sym) = calls.get(path.as_str()) {
                    out.push((body_at + at, path.clone(), sym.clone()));
                }
            } else if body[end..].starts_with("::") {
                let fend = ident_end(end + 2);
                let full = format!("{path}{}", &body[end..fend]);
                if next_is_call(fend) {
                    if let Some(sym) = calls.get(full.trim_end_matches(':')) {
                        out.push((body_at + at, full.clone(), sym.clone()));
                    }
                }
            }
        }
    }
    // Typed originals (`slean_orig_<symbol>`).
    let (mut rows, mut dynamic) = (Vec::new(), Vec::new());
    let file_bindings_code = format!("{}\n{}", &code[..body_at.min(code.len())], body);
    scan_originals("", "", &file_bindings_code, table, &mut rows, &mut dynamic);
    let base_lines = code[..body_at].bytes().filter(|&c| c == b'\n').count();
    for r in rows {
        // Keep only the calls inside the body (the prefix carries the file's `use`s).
        let line: usize = r
            .loc
            .rsplit(':')
            .next()
            .and_then(|n| n.parse().ok())
            .unwrap_or(0);
        if line > base_lines {
            let off = body_at; // reported at the body's start line
            out.push((off, format!("originals ({})", r.api), r.symbol));
        }
    }
    out
}

/// Blanks out `slean_version::if_*!` arms that are compiled out on the default Lean version
/// (v4.36.0), preserving newlines so reported line numbers stay exact (spec 036 FR4, spec 040 FR41).
/// A port that forwards to a version's compiled original inside `if_ge_4_37!` or the then-arm of
/// `if_else_ge_4_37!` (or inside `if_lt_4_36!` / `if_lt_4_35!` / `if_lt_4_34!` / the else-arm of
/// `if_else_ge_4_36!`) does not recurse in the default all-Rust binary (and is held on that version).
fn blank_non_default_version_arms(code: &str) -> String {
    let mut out = code.as_bytes().to_vec();
    let blank_span = |buf: &mut [u8], start: usize, end: usize| {
        for c in &mut buf[start..end] {
            if *c != b'\n' {
                *c = b' ';
            }
        }
    };
    let matching_close = |buf: &[u8], open: usize| -> Option<usize> {
        let (o, c) = match buf.get(open).copied()? {
            b'{' => (b'{', b'}'),
            b'(' => (b'(', b')'),
            b'[' => (b'[', b']'),
            _ => return None,
        };
        let mut depth = 0usize;
        for (idx, &ch) in buf.iter().enumerate().skip(open) {
            if ch == o {
                depth += 1;
            } else if ch == c {
                depth -= 1;
                if depth == 0 {
                    return Some(idx + 1);
                }
            }
        }
        None
    };
    let skip_ws = |buf: &[u8], mut i: usize| -> usize {
        while i < buf.len() && buf[i].is_ascii_whitespace() {
            i += 1;
        }
        i
    };
    // Single-arm macros compiled out on default v4.36.0.
    for pat in ["if_ge_4_37!", "if_lt_4_36!", "if_lt_4_35!", "if_lt_4_34!"] {
        let mut pos = 0;
        while let Some(k) = std::str::from_utf8(&out[pos..])
            .ok()
            .and_then(|s| s.find(pat))
        {
            let at = pos + k;
            pos = at + pat.len();
            if at > 0 && is_ident(out[at - 1]) {
                continue;
            }
            let open = skip_ws(&out, pos);
            if let Some(end) = matching_close(&out, open) {
                blank_span(&mut out, open + 1, end - 1);
                pos = end;
            }
        }
    }
    // Two-arm macros: `if_else_ge_4_37!({ <blank> } else { <keep> })` (then-arm compiled out)
    // and `if_else_ge_4_36!({ <keep> } else { <blank> })` (else-arm compiled out).
    for (pat, blank_then) in [("if_else_ge_4_37!", true), ("if_else_ge_4_36!", false)] {
        let mut pos = 0;
        while let Some(k) = std::str::from_utf8(&out[pos..])
            .ok()
            .and_then(|s| s.find(pat))
        {
            let at = pos + k;
            pos = at + pat.len();
            if at > 0 && is_ident(out[at - 1]) {
                continue;
            }
            let outer = skip_ws(&out, pos);
            let Some(outer_end) = matching_close(&out, outer) else {
                continue;
            };
            let then_open = skip_ws(&out, outer + 1);
            let Some(then_end) = matching_close(&out, then_open) else {
                continue;
            };
            if blank_then {
                blank_span(&mut out, then_open + 1, then_end - 1);
            } else {
                let after_then = skip_ws(&out, then_end);
                if out.get(after_then..after_then + 4) == Some(b"else") {
                    let else_open = skip_ws(&out, after_then + 4);
                    if let Some(else_end) = matching_close(&out, else_open) {
                        blank_span(&mut out, else_open + 1, else_end - 1);
                    }
                }
            }
            pos = outer_end.min(out.len());
        }
    }
    String::from_utf8(out).unwrap_or_default()
}

/// The finish tree's self-recursive delegations (spec 040 FR41).
pub fn recursions(root: &Path, table: &Originals) -> Vec<Recursion> {
    let provs = providers(root);
    let calls = lean_calls_symbols(root);
    // Each port function's delegations: (krate, path) → [(loc, via, symbol)].
    let mut edges: std::collections::BTreeMap<(String, String), Vec<(String, String, String)>> =
        std::collections::BTreeMap::new();
    let mut bodies: std::collections::BTreeMap<(String, String), String> =
        std::collections::BTreeMap::new();
    let mut seen: BTreeSet<(String, String)> = BTreeSet::new();
    let mut files: std::collections::BTreeMap<PathBuf, String> = std::collections::BTreeMap::new();
    for (krate, path) in provs.values() {
        if !seen.insert((krate.clone(), path.clone())) {
            continue;
        }
        let segs: Vec<&str> = path.split("::").collect();
        let Some((name, modsegs)) = segs.split_last() else {
            continue;
        };
        let Some(file) = module_file(root, krate, modsegs) else {
            continue;
        };
        let code = files
            .entry(file.clone())
            .or_insert_with(|| {
                std::fs::read_to_string(&file)
                    .map(|t| blank_non_default_version_arms(&blank_comments(&t)))
                    .unwrap_or_default()
            })
            .clone();
        let Some((at, body)) = fn_body(&code, name) else {
            continue;
        };
        let rel = file
            .strip_prefix(root)
            .unwrap_or(&file)
            .to_string_lossy()
            .replace('\\', "/");
        let body_at = code[..at].len() + (body.as_ptr() as usize - code[at..].as_ptr() as usize);
        let ds = delegations(&code, body_at, body, &calls, table);
        let list: Vec<(String, String, String)> = ds
            .into_iter()
            .map(|(off, via, sym)| (format!("{rel}:{}", line_of(&code, off)), via, sym))
            .collect();
        bodies.insert((krate.clone(), path.clone()), body.to_string());
        edges.insert((krate.clone(), path.clone()), list);
    }
    let mut out = Vec::new();
    for ((krate, path), list) in &edges {
        for (loc, via, sym) in list {
            let Some((pk, pp)) = provs.get(sym) else {
                continue;
            };
            if pk == krate && pp == path {
                out.push(Recursion {
                    krate: krate.clone(),
                    loc: loc.clone(),
                    port: path.clone(),
                    via: via.clone(),
                    symbol: sym.clone(),
                    back: String::new(),
                    kind: if via.starts_with("originals") {
                        KIND_ORIGINAL
                    } else {
                        KIND_SELF
                    },
                });
                continue;
            }
            // The provider calls back: by a delegation to one of this port's symbols, or by
            // naming this port's function.
            let mine: BTreeSet<&String> = provs
                .iter()
                .filter(|(_, (k, p))| k == krate && p == path)
                .map(|(s, _)| s)
                .collect();
            let back_deleg = edges
                .get(&(pk.clone(), pp.clone()))
                .and_then(|l| l.iter().find(|(_, _, s)| mine.contains(s)));
            // (A direct call back by name is not looked for: function names repeat across modules.)
            let back_direct = false;
            let fname = "";
            if let Some((bl, bv, bs)) = back_deleg {
                out.push(Recursion {
                    krate: krate.clone(),
                    loc: loc.clone(),
                    port: path.clone(),
                    via: via.clone(),
                    symbol: sym.clone(),
                    back: format!("{pk}::{pp} calls back through {bv} ({bs}) at {bl}"),
                    kind: KIND_MUTUAL,
                });
            } else if back_direct {
                out.push(Recursion {
                    krate: krate.clone(),
                    loc: loc.clone(),
                    port: path.clone(),
                    via: via.clone(),
                    symbol: sym.clone(),
                    back: format!("{pk}::{pp} calls {fname} back directly"),
                    kind: KIND_MUTUAL,
                });
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The self-recursive delegations known when the check landed (spec 040 FR41), each its port's
/// owner's to fix: `port<TAB>symbol` lines. The check fails on any other; delete a line when its
/// site is fixed.
const KNOWN_RECURSIONS: &str = include_str!("byname_known_recursions.txt");

/// The [`KIND_SELF`] sites not in [`KNOWN_RECURSIONS`].
fn new_recursions(rec: &[Recursion]) -> Vec<&Recursion> {
    let known: BTreeSet<(&str, &str)> = KNOWN_RECURSIONS
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .filter_map(|l| l.split_once('\t'))
        .collect();
    rec.iter()
        .filter(|r| r.kind == KIND_SELF && !known.contains(&(r.port.as_str(), r.symbol.as_str())))
        .collect()
}

/// The runtime functions slean-ir's JIT and AOT code import by name (`JIT_RUNTIME_IMPORTS` in
/// crates/slean-ir/src/jit/mod.rs, kept complete by slean-ir's own test; spec 040 FR40): the
/// JIT module resolves each through its symbol lookup (`dlsym`), an AOT library through a
/// dynamic relocation, so the binary must export each.
fn jit_imports(root: &Path, rows: &mut Vec<Row>) {
    let rel = "crates/slean-ir/src/jit/mod.rs";
    let Ok(text) = std::fs::read_to_string(root.join(rel)) else {
        return;
    };
    let Some(start) = text.find("pub const JIT_RUNTIME_IMPORTS") else {
        return;
    };
    let Some(end) = text[start..].find("];").map(|e| start + e) else {
        return;
    };
    for (i, line) in text.lines().enumerate() {
        let off = text.lines().take(i).map(|l| l.len() + 1).sum::<usize>();
        if off < start || off > end {
            continue;
        }
        let t = line.trim().trim_end_matches(',');
        if let Some(name) = t.strip_prefix('"').and_then(|r| r.strip_suffix('"')) {
            rows.push(Row {
                krate: "slean-ir".to_string(),
                loc: format!("{rel}:{}", i + 1),
                api: "jit-import (Cranelift import: JITModule symbol lookup / AOT dynamic relocation)".to_string(),
                symbol: name.to_string(),
            });
        }
    }
}

#[cfg(test)]
mod version_arm_tests {
    use super::blank_non_default_version_arms;

    /// spec 036 FR4, spec 040 FR41: version-gated branches compiled out on default v4.36.0 are
    /// blanked for the self-recursion check while preserving line numbers and v4.36.0's own calls.
    #[test]
    fn non_default_version_arms_are_blanked_for_recursion_check() {
        let src = "\
fn f() {
    slean_version::if_ge_4_37! {
        return v437_orig();
    }
    slean_version::if_else_ge_4_37!({
        v437_held()
    } else {
        v436_port()
    });
    slean_version::if_else_ge_4_36!({
        v436_kept()
    } else {
        v435_held()
    });
}
";
        let out = blank_non_default_version_arms(src);
        assert_eq!(out.lines().count(), src.lines().count());
        assert!(!out.contains("v437_orig"));
        assert!(!out.contains("v437_held"));
        assert!(!out.contains("v435_held"));
        assert!(out.contains("v436_port"));
        assert!(out.contains("v436_kept"));
    }
}
