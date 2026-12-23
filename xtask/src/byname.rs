//! `cargo xtask byname-check [--root DIR] [--tsv FILE] [--dynamic FILE] [--check]`: every place
//! where slean's code reaches a symbol BY NAME at run time (compiled Lean's code or data, or
//! anything else the process or a library defines), with the names each site can reach (spec 040
//! FR37; the coordinator, Dec 12: one exhaustive list of the calls from the all-Rust binary into
//! compiled Lean, "stop the whack-a-mole").
//!
//! Two kinds of sites:
//! - direct calls of a by-name API in hand-written code: `dlsym`, `dlopen`, lean-obj's
//!   `dynsym::{lookup, find, dlsym_addr}`, slean-leanobj's `port::{resolve,
//!   register_init_constant, eval_constant, eval_constant_bits, local_symbols}`, slean-ir's
//!   `lookup_symbol`, and the builtin attributes' registrations. A site whose name argument is a
//!   literal is enumerated; one whose name is computed is listed apart, with its expression,
//!   unless it is a reviewed site of [`DYNAMIC`] (the wrappers whose names come from their
//!   callers, the IR interpreter and JIT, user dynlibs);
//! - the names the glue passes to those APIs, read from the module-initializer tables (spec 016
//!   FR67, [`scan_module_init`]): each init step's function and each builtin step's registration
//!   (`resolve`), and each constant's declaration (`eval_constant`).
//!
//! The templates the APIs are called from in macros (lean-obj-macros' `export!`, slean-leanobj's
//! `macro_rules!`) take their names from the invocations, enumerated as above.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  byname-check [--root DIR] [--tsv FILE] [--dynamic FILE] [--check]
      Every run-time by-name lookup site in crates/ (dlsym, dlopen, lean_obj::dynsym, the port
      machinery's resolve and eval_constant, the module tables' names, the IR interpreter's
      native lookups, the builtin registrations) with each name it can reach, as TSV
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
    ("lookup_library", 0),
    ("port::resolve", 0),
    ("register_init_constant", 1),
    ("eval_constant", 1),
    ("eval_constant_bits", 1),
    ("local_symbols", 1),
];

/// The reviewed computed-name sites: (file suffix, API, what feeds it). A site matches on its
/// file and API; `--check` fails on any other computed-name site.
pub const DYNAMIC: &[(&str, &str, &str)] = &[
    (
        "engines/slean-rt-core/src/os.rs",
        "dlsym",
        "spec 035 FR11: slean-rt-core's cross-platform process symbol lookup wrapper (`dlsym(RTLD_DEFAULT, …)` on Unix; `slean_win_symtab_lookup` / `GetProcAddress` on Windows); names come from its callers",
    ),
    (
        "engines/slean-rt-core/src/startup.rs",
        "dlsym",
        "spec 035 FR10: `lean_initialize`'s shim initializers in a program on slean's libleanshared, the two literals its loop names (`slean_bundled_shim_initialize`, `slean_exe_shim_initialize`)",
    ),
    (
        "ports/slean-leanobj/src/port.rs",
        "*",
        "the port machinery's own wrappers: the name is their caller's (export! glue, macros), enumerated at the call sites",
    ),
    (
        "engines/lean-obj/src/dynsym.rs",
        "*",
        "lean-obj's dynsym wrappers: the name is their caller's",
    ),
    (
        "engines/slean-ir/src/abi.rs",
        "*",
        "slean-ir's lookup_symbol/dlopen wrappers: names from its callers (interpreter, JIT, object code)",
    ),
    (
        "ports/slean-ir-capi/src/lib.rs",
        "dynsym::lookup",
        "spec 004 FR36: the executable-symbol check slean-ir-capi registers into slean-ir (`abi::set_own_symbols_lack`), a wrapper: the name is its caller's (slean-ir's `surely_not_native`, a native declaration's symbol)",
    ),
    (
        "engines/slean-ir/src/interp.rs",
        "lookup_symbol",
        "the IR interpreter: the C symbol of a declaration it calls natively (its IR's extern/native name, or the mangled name of a compiled declaration: any declaration of the loaded modules)",
    ),
    (
        "engines/slean-ir/src/jit/mod.rs",
        "lookup_symbol",
        "the JIT: C symbols of the declarations its IR calls (extern names, mangled compiled names)",
    ),
    (
        "engines/slean-ir/src/jit/aot.rs",
        "lookup_symbol",
        "object code: C symbols of the declarations a module calls",
    ),
    (
        "engines/slean-ir/src/exe_object.rs",
        "lookup_symbol",
        "spec 015 FR80: whether this process has the functions that a module's C names, which its C compiler may compute itself; none is called",
    ),
    (
        "engines/slean-ir/src/fileenv/linked.rs",
        "lookup_symbol",
        "spec 015 FR77: which function the process has under the name of a shared library's module's initializer, or under one that such a library calls (its ELF dynamic symbols), compared with the module's own; none is called",
    ),
    (
        "engines/slean-ir/src/interp.rs",
        "lookup_native",
        "the IR interpreter: the C symbol of a declaration it calls natively (boxed or mangled name, or its @[export] name), found only in slean's executable or a library slean-ir opened or the user named (spec 003 FR14)",
    ),
    (
        "engines/slean-ir/src/jit/mod.rs",
        "lookup_native",
        "the JIT: C symbols of the declarations its IR calls (extern names, boxed wrappers, mangled compiled names), found only where spec 003 FR14 allows",
    ),
    (
        "engines/slean-ir/src/interp.rs",
        "lookup_library",
        "the IR interpreter: `lookup_native`'s names, for a function of Lean's own library: found only in slean's own code (spec 015 FR74)",
    ),
    (
        "engines/slean-ir/src/jit/mod.rs",
        "lookup_library",
        "the JIT: `lookup_native`'s names, for a function of Lean's own library: found only in slean's own code (spec 015 FR74)",
    ),
    (
        "engines/slean-ir/src/jit/aot.rs",
        "lookup_native",
        "object code: C symbols of the declarations a module calls, found only where spec 003 FR14 allows",
    ),
    (
        "ports/slean-ir-capi/src/lib.rs",
        "lookup_symbol",
        "slean-ir's C API: `slean_cpp_<symbol>` for the C++ symbol its caller names; boxed forms of IR declarations; which function the process has under a name that a library calls (its ELF dynamic symbols), compared with the module's own, none called (spec 003 FR25)",
    ),
    (
        "engines/slean-ir/src/main.rs",
        "lookup_symbol",
        "slean-ir's test driver: the symbol given on its command line",
    ),
    (
        "engines/slean-ir/tests/runtime_imports.rs",
        "lookup_symbol",
        "slean-ir's spec 015 FR15 test: each name of JIT_RUNTIME_IMPORTS (listed as jit-import rows)",
    ),
    (
        "engines/slean-ir/src/jit/shim.rs",
        "lookup_symbol",
        "the plugin shim (spec 015 FR18): the symbols a library Dynlib.load opens imports (its ELF dynamic symbols), checked against this process",
    ),
    (
        "engines/slean-ir/tests/plugin_shim.rs",
        "lookup_symbol",
        "slean-ir's spec 015 FR18 test: the symbols Lean's prebuilt Beam plugin imports",
    ),
    (
        "engines/slean-ir/tests/plugin_shim.rs",
        "lookup_native",
        "slean-ir's spec 003 FR14 test: a function the loaded shim defines (one of its dynamic symbols)",
    ),
    (
        "ports/slean-ir-capi/src/dynlib.rs",
        "*",
        "Lean's loadDynlib / Symbol.runAsInit: user dynlibs and the init symbols Lean's code names",
    ),
    (
        "engines/lean-obj/src/builtin.rs",
        "*",
        "the builtin registry's fallback: the init function or global of a registered declaration (from its registry entry)",
    ),
    (
        "ports/slean-kernel-lean/tests/libstdcxx_rehash_policy.rs",
        "dlsym",
        "libstdc++'s rehash-policy symbols (C++ runtime, not Lean), compared with the kernel's port",
    ),
    (
        "engines/lean-obj/tests/dynsym.rs",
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
            "byname-check: {} new self-recursive delegations (spec 040):\n",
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

/// The reviewed places that join strings with dots ([`joined_names`]): (file suffix, what the text is for).
const JOINED: &[(&str, &str)] = &[
    ("engines/slean-driver/src/export.rs", "an error's text"),
    (
        "engines/slean-term/src/terms.rs",
        "`name_to_string`: a message's text, as Lean prints a name without escaping",
    ),
    (
        "ports/slean-lean/src/data/names.rs",
        "`lean_constant_text`: `None` for a component that holds a dot",
    ),
    ("ports/slean-lean/src/elab/app.rs", "a suggestion's `2.2.1`"),
    (
        "ports/slean-lean/src/elab/term/term_elab_m.rs",
        "the raw text of an identifier of a quotation in slean's own code",
    ),
    (
        "ports/slean-lean/src/server/server/completion/completion_collectors.rs",
        "a completion's text",
    ),
];

/// spec 040 FR40: the places that join strings with dots and are not reviewed ([`JOINED`]): the text of a
/// name's components joined so is another name's text too (`«LT.lt»`, one component, reads as `LT.lt`), and
/// code that knew a constant by it proved `False`. (A quoted name's text, `` `{} ``, is made of components
/// already escaped.) So is a text made one component at a time.
fn joined_names(rel: &str, text: &str) -> Vec<usize> {
    if JOINED.iter().any(|(f, _)| rel.ends_with(f)) {
        return Vec::new();
    }
    let lines = blank_comments(text);
    let joins = |l: &str| {
        l.contains(".join(\".\")") && !l.contains("\"`{}\"")
            || l.contains("format!(\"{p}.{}\"")
            || l.contains("format!(\"{}.rec\"")
    };
    let found = lines.lines().zip(1..).filter(|(l, _)| joins(l));
    found.map(|(_, n)| n).collect()
}

/// spec 040 FR40: fails on a computed-name site that is not a reviewed one ([`DYNAMIC`]), and on a name's
/// text made by joining its components ([`joined_names`]).
pub fn check(root: &Path) -> Result<(), String> {
    let mut joined = Vec::new();
    for p in rust_files(root) {
        let rel = p.strip_prefix(root).unwrap_or(&p).display().to_string();
        let product =
            rel.contains("/src/") && !rel.contains("slean-oracle") && !rel.contains("slean-fuzz");
        if product && let Ok(text) = std::fs::read_to_string(&p) {
            joined.extend(
                joined_names(&rel, &text)
                    .into_iter()
                    .map(|n| format!("  {rel}:{n}\n")),
            );
        }
    }
    if !joined.is_empty() {
        return Err(format!(
            "byname-check: strings joined with dots. If they are a name's components, compare the name, or use the one text that escapes them (`Name`'s `Display` in slean-ir, `name_to_string(n, true)`, `lean_constant_text`): `«LT.lt»` is not `LT.lt`. If they are not, review the place in xtask/src/byname.rs's JOINED (spec 040 FR40):\n{}",
            joined.concat()
        ));
    }
    let (_, dynamic, rec) = scan(root)?;
    let bad: Vec<&Dynamic> = dynamic.iter().filter(|d| d.fed_by.is_empty()).collect();
    if bad.is_empty() && new_recursions(&rec).is_empty() {
        return Ok(());
    }
    let rec: Vec<&Recursion> = new_recursions(&rec);
    if !rec.is_empty() {
        let mut msg = String::from(
            "byname-check: ports whose call into compiled Lean is their own symbol: in the all-Rust binary they recurse until the stack overflows (spec 040; call the Rust code, or fix the fallback):\n",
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
    let mut stack = crate::util::crate_roots(&root);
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
    for path in rust_files(root) {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        let krate = crate::util::strip_crate_root(&rel)
            .and_then(|r| r.split('/').next())
            .unwrap_or("")
            .to_string();
        let text = std::fs::read_to_string(&path).map_err(|e| format!("{rel}: {e}"))?;
        // spec 016: a crate's module-initializer table, the generated glue's module tables.
        if rel.ends_with(&format!("/{}", crate::module_init::FILE)) {
            scan_module_init(&krate, &rel, &text, &mut rows);
            continue;
        }
        // Proc-macro templates take their names from the macro inputs (the module tables read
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
    let rec = recursions(root);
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

/// The direct by-name calls of hand-written code, and its builtin attributes' registrations.
fn scan_code(krate: &str, rel: &str, text: &str, rows: &mut Vec<Row>, dynamic: &mut Vec<Dynamic>) {
    let code = blank_comments(text);
    let b = code.as_bytes();
    // Calls.
    for &(name, argi) in CALLS {
        let mut from = 0;
        while let Some(k) = code[from..].find(name) {
            let at = from + k;
            from = at + name.len();
            // The name starts an identifier (or its qualified path).
            if at > 0 && is_ident(b[at - 1]) {
                continue;
            }
            // A longer identifier is another API (`dlsym` in `dlsym_addr`).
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

/// spec 016: the names a crate's module-initializer table hands to the by-name APIs: its init
/// steps' functions (`resolve`), its builtin steps' registrations the registry lacks (`resolve`),
/// and its constants' declarations (`eval_constant`). Its initializers, globals and boxed forms
/// are linked statics, reached by no name.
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
        for item in e.steps.iter().chain(&e.meta_steps) {
            let toks: Vec<&str> = item.split_whitespace().collect();
            match (toks.first().copied(), toks.get(1), toks.get(2)) {
                (Some("init"), Some(sym), _) => {
                    push(item, "init step (resolve: the init entry's function)", sym);
                }
                (Some("builtin"), Some(sym), _) => push(
                    item,
                    "builtin step (resolve: a registration the builtin registry lacks)",
                    sym,
                ),
                (Some("constant"), _, Some(d)) => push(
                    item,
                    "constant step (eval_constant: the declaration's IR, interpreted)",
                    d.trim_matches('"'),
                ),
                _ => {}
            }
        }
    }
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
    let q = unsafe { slean_leanobj::port::resolve::<F>("l_Lean_foo") };
    let r = unsafe { slean_leanobj::port::resolve::<F>(&format!("l_{name}")) };
}
macro_rules! m { ($g:ident) => { $crate::port::resolve::<F>(stringify!($g)) } }
"#;
        scan_code("x", "crates/x/src/a.rs", text, &mut rows, &mut dynamic);
        let names: Vec<&str> = rows.iter().map(|r| r.symbol.as_str()).collect();
        assert!(names.contains(&"slean_kernel_reset_heartbeat"), "{names:?}");
        assert!(names.contains(&"l_Lean_foo"), "{names:?}");
        assert!(!names.contains(&"commented_out"), "{names:?}");
        assert_eq!(dynamic.len(), 1, "one computed name");
        assert!(dynamic[0].expr.contains("format!"));
        assert!(dynamic[0].fed_by.is_empty(), "unreviewed");
    }

    /// spec 040: a port whose fallback calls its own symbol through an `import!` item is found
    /// (it recurses in the all-Rust binary), and one calling another port's symbol is not.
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
            "lean_obj::import! {\n    fn compiled_foo_bang(a0: &Expr) -> Expr = \"l_Lean_Expr_foo_x21\";\n}\n#[lean_obj::lean_export(\"Lean.Expr.foo!\")]\npub fn foo_bang(e: &Expr) -> Expr { match e { _ => compiled_foo_bang(e) } }\n#[lean_obj::lean_export(\"Lean.Expr.bar\")]\npub fn bar(e: &Expr) -> Expr { compiled_foo_bang(e) }\n",
        );
        let rec = recursions(&root);
        let _ = std::fs::remove_dir_all(&root);
        assert_eq!(rec.len(), 1, "only foo_bang calls itself");
        assert_eq!(rec[0].port, "vocab::foo_bang");
        assert_eq!(rec[0].symbol, "l_Lean_Expr_foo_x21");
        assert_eq!(rec[0].kind, KIND_SELF);
    }

    /// spec 040 FR40: a module-initializer table's names are its init steps' functions and builtin
    /// steps' registrations (`resolve`) and its constants' declarations (`eval_constant`); its
    /// initializers, globals and boxed forms are linked statics, reached by no name.
    #[test]
    fn module_init_names() {
        let text = r#"lean_obj::lean_module_init! {
    "Lean.M" {
        imports ["Init.Prelude"];
        globals [l_Lean_M_glob];
        scalar_globals [l_Lean_M_sc: u8];
        steps [init l_Lean_M_init -> l_Lean_M_ext, constant l_Lean_M_c "Lean.M.c", builtin l_reg "Lean.M.elab" TermElab];
    }
}
"#;
        let mut rows = Vec::new();
        scan_module_init("c", "crates/c/src/module_init.rs", text, &mut rows);
        let names: BTreeSet<&str> = rows.iter().map(|r| r.symbol.as_str()).collect();
        assert_eq!(
            names,
            BTreeSet::from(["l_Lean_M_init", "Lean.M.c", "l_reg"]),
            "{names:?}"
        );
    }
}

/// Lean's name mangling, as lean-obj-macros' builtin attributes compute the symbols they
/// register (a copy of engines/lean-obj-macros/src/builtin.rs's: a proc-macro crate cannot be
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

/// A port whose call into compiled Lean comes back to itself in the finish tree (every port on,
/// held ones included): the call's target symbol is provided by the port, or by a port that calls
/// back into it (spec 040; the coordinator, Dec 12, found by perf-meta: `Expr.*!`
/// accessors whose panic path called `lean_calls::lean::expr::*_bang`, their own symbol).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Recursion {
    pub krate: String,
    pub loc: String,
    /// The port (crate-relative Rust path).
    pub port: String,
    /// How it calls (an `import!` item) and the symbol.
    pub via: String,
    pub symbol: String,
    /// The port providing the symbol, and how it comes back (empty: the port itself).
    pub back: String,
    /// What happens in the all-Rust binary: [`KIND_SELF`] or [`KIND_MUTUAL`].
    pub kind: &'static str,
}

/// A call into compiled Lean (an `import!` item) whose symbol the port itself
/// provides: it recurses until the stack overflows.
pub const KIND_SELF: &str = "self: recurses until the stack overflows";
/// A call into compiled Lean whose symbol another port provides, which calls back: Rust
/// recursion through the C symbol (terminates as the Lean recursion does; call it directly).
pub const KIND_MUTUAL: &str = "mutual: Rust recursion through the C symbol";

/// The finish tree's providers: C symbol → (crate, crate-relative path of the Rust function), from
/// every `ports.txt` entry with a Rust function (on, pending or held), and the exact symbols of
/// the export! port blocks.
fn providers(root: &Path) -> std::collections::BTreeMap<String, (String, String)> {
    let mut out = std::collections::BTreeMap::new();
    let Ok(rd) = crate::util::read_crate_dirs(&root) else {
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
        // spec 016: an attributed crate's port entries are its functions' attributes.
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
    let src = crate::util::crate_dir(&root, krate).join("src");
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
fn delegations(code: &str, body_at: usize, body: &str) -> Vec<(usize, String, String)> {
    let mut out = Vec::new();
    let b = body.as_bytes();
    let next_is_call = |j: usize| {
        let mut k = j;
        while k < b.len() && b[k] == b' ' {
            k += 1;
        }
        b.get(k) == Some(&b'(') || body[k.min(body.len())..].starts_with("::<")
    };
    // The file's own `import!` items.
    let mut aliases: Vec<(String, String)> = Vec::new();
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
            }
        }
    }
    out
}

/// Blanks out `slean_version::if_*!` arms that are compiled out on the default Lean version
/// (v4.36.0), preserving newlines so reported line numbers stay exact (spec 036 FR4, spec 040).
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

/// The finish tree's self-recursive delegations (spec 040).
pub fn recursions(root: &Path) -> Vec<Recursion> {
    let provs = providers(root);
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
        let ds = delegations(&code, body_at, body);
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
                    kind: KIND_SELF,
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

/// The self-recursive delegations known when the check landed (spec 040), each its port's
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

/// The runtime functions slean-ir's JIT and object code import by name (`JIT_RUNTIME_IMPORTS` in
/// engines/slean-ir/src/jit/mod.rs, kept complete by slean-ir's own test; spec 040 FR40): the
/// JIT module resolves each through its symbol lookup (`dlsym`), a shim through a
/// dynamic relocation, so the binary must export each.
fn jit_imports(root: &Path, rows: &mut Vec<Row>) {
    let rel = "engines/slean-ir/src/jit/mod.rs";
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
                api: "jit-import (Cranelift import: JITModule symbol lookup / a shim's dynamic relocation)".to_string(),
                symbol: name.to_string(),
            });
        }
    }
}

#[cfg(test)]
mod joined_names_tests {
    use super::joined_names;

    /// spec 040 FR40: a name's components joined with dots are found, but not a quoted name's, a comment's, or
    /// a reviewed place's.
    #[test]
    fn components_joined_with_dots_are_found() {
        let text = "fn a() { parts.join(\".\") }\n// parts.join(\".\")\nlet l = format!(\"`{}\", ss.join(\".\"));\nSome(format!(\"{p}.{}\", s))\n";
        assert_eq!(joined_names("engines/slean-ir/src/x.rs", text), [1, 4]);
        assert!(joined_names("engines/slean-term/src/terms.rs", text).is_empty());
    }
}

#[cfg(test)]
mod version_arm_tests {
    use super::blank_non_default_version_arms;

    /// spec 036 FR4, spec 040: version-gated branches compiled out on default v4.36.0 are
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
