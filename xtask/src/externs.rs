//! `cargo xtask externs`: the inventory of every C/C++ function Lean's own Lean code relies on,
//! written to `crates/slean-frontend/EXTERNS.md`.
//!
//! Sources of truth, all from a Lean checkout and its build:
//! - `@[extern]`/`@[export]` attributes scanned from the Lean sources (`lean_scan`);
//! - function definitions scanned from the C/C++ sources (`c_scan`);
//! - the symbol tables of the static libraries of the build (`symbols`): what the compiled Lean
//!   libraries need from C/C++, what the C++ libraries need from compiled Lean, and what
//!   `libleancpp.a` (kernel, library, util) needs from `libleanrt.a` (runtime).

use crate::c_scan::{self, CDef};
use crate::lean_scan::{self, ExternEntry, LeanItem};
use crate::symbols::Library;
use crate::util::{self, Args};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// The Lean source roots whose code is compiled into `slean` (and Lean's other executables).
const LEAN_ROOTS: &[&str] = &[
    "Init",
    "Init.lean",
    "Std",
    "Std.lean",
    "Lean",
    "Lean.lean",
    "lake/Lake",
    "lake/Lake.lean",
    "lake/LakeMain.lean",
    "LeanIR.lean",
    "Leanc.lean",
    "LeanChecker.lean",
    "LeanExport",
    "LeanExport.lean",
];

/// Libraries compiled from Lean code that `slean` links (Lean's `lean` and `lake`).
const LEAN_LIBS: &[&str] = &[
    "libInit.a",
    "libStd.a",
    "libLean.a",
    "libLeanExport.a",
    "libLake.a",
];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Owner {
    Runtime,
    Kernel,
    Ir,
    Olean,
    Frontend,
    /// Implemented in Lean itself by an `@[export]` of the same symbol.
    Lean,
    /// External C library (libc, libm, GMP, libuv, OpenSSL, CaDiCaL, ...).
    External,
    Unknown,
}

impl Owner {
    fn title(self) -> &'static str {
        match self {
            Owner::Runtime => "runtime (slean-rt)",
            Owner::Kernel => "kernel (slean-kernel)",
            Owner::Ir => "IR (slean-ir)",
            Owner::Olean => "olean/db (slean-olean, slean-db)",
            Owner::Frontend => "frontend (slean-frontend)",
            Owner::Lean => "implemented in Lean (`@[export]` of the same symbol)",
            Owner::External => "external C libraries",
            Owner::Unknown => "not found",
        }
    }
    fn short(self) -> &'static str {
        match self {
            Owner::Runtime => "runtime",
            Owner::Kernel => "kernel",
            Owner::Ir => "IR",
            Owner::Olean => "olean/db",
            Owner::Frontend => "frontend",
            Owner::Lean => "Lean",
            Owner::External => "external",
            Owner::Unknown => "?",
        }
    }
}

/// Which track implements a function, from the C/C++ file defining it (with a few overrides).
pub fn owner_of(file: &str, sym: &str) -> Owner {
    // The kernel API proper: checking and adding declarations, kernel whnf/defeq.
    if matches!(
        sym,
        "lean_add_decl"
            | "lean_add_decl_without_checking"
            | "lean_kernel_whnf"
            | "lean_kernel_is_def_eq"
    ) {
        return Owner::Kernel;
    }
    let base = file.rsplit('/').next().unwrap_or(file);
    if file.starts_with("src/include/lean/") || file.starts_with("src/runtime/") {
        Owner::Runtime
    } else if file.starts_with("src/kernel/") {
        match base {
            "type_checker.cpp" | "inductive.cpp" | "quot.cpp" | "environment.cpp" | "trace.cpp"
            | "local_ctx.cpp" | "declaration.cpp" => Owner::Kernel,
            _ => Owner::Frontend,
        }
    } else if file == "src/library/ir_interpreter.cpp" || file == "src/library/llvm.cpp" {
        Owner::Ir
    } else if file == "src/library/elab_environment.cpp" {
        Owner::Kernel
    } else if file == "src/library/module.cpp" {
        Owner::Olean
    } else if file.starts_with("src/") {
        Owner::Frontend
    } else {
        Owner::Unknown
    }
}

/// Hand-written notes on what each C/C++ file does, shown above its table.
fn file_note(file: &str) -> Option<&'static str> {
    Some(match file {
        "src/include/lean/lean.h" => {
            "Lean's C ABI: object layout, reference counting, allocation, boxing, constructors, closures, arrays, strings, thunks, tasks, scalar arithmetic. These are `static inline`, compiled into every C file, so slean's `lean.h` must keep them source-compatible."
        }
        "src/runtime/object.cpp" => {
            "The object model's out-of-line half: allocation and freeing (`lean_del`, `lean_dec_ref_cold`, `lean_mark_persistent`, `lean_mark_mt`), closures and `lean_apply_*`, arrays, byte/float arrays, strings (UTF-8), `Nat`/`Int` bignum slow paths, thunks, tasks and promises, `ST.Ref`, `dbgTrace*`, panics."
        }
        "src/runtime/io.cpp" => {
            "`IO`: files and handles, processes, time, environment, random bytes, `IO.Error` construction, `IO.Ref`, initialization flags, `IO.getNumHeartbeats`, cancellation, `IO.Process.exit`."
        }
        "src/runtime/compact.cpp" => {
            "Compacted regions: the serializer (`lean_compactor`) that writes an object graph to an .olean byte image, and the region reader that maps an .olean back to objects (with pointer relocation)."
        }
        "src/runtime/sharecommon.cpp" => {
            "`ShareCommon`: maximal sharing of an object graph (hash-consing), used before writing .olean files and by `shareCommon'`."
        }
        "src/runtime/hash.cpp" => {
            "MurmurHash2-based `hash` for strings, byte arrays and `mixHash`."
        }
        "src/runtime/platform.cpp" => {
            "Platform queries (`System.Platform.*`: number of bits, target triple, emscripten/windows/osx flags)."
        }
        "src/runtime/thread.cpp" => "Thread stack sizes, thread finalizers.",
        "src/runtime/libuv.cpp" => "libuv glue (event loop, version).",
        "src/runtime/process.cpp" => {
            "`IO.Process.spawn`, `wait`, `kill`, pipes, `getPID`, current directory."
        }
        "src/runtime/utf8.cpp" => "UTF-8 encoding helpers used by `String` primitives.",
        "src/runtime/mutex.cpp" => {
            "`Std.Mutex`, `Std.Condvar`, `BaseMutex` (`IO.Mutex`) primitives."
        }
        "src/runtime/stack_overflow.cpp" => "Stack guard pages and the stack-overflow handler.",
        "src/runtime/interrupt.cpp" => {
            "Heartbeats, interruption and cancellation checks (`IO.checkCanceled`, `IO.addHeartbeats`)."
        }
        "src/runtime/memory.cpp" => "Memory limits and RSS queries.",
        "src/runtime/openssl.cpp" => "OpenSSL glue (TLS) for `Std.Internal` networking.",
        "src/runtime/cadical.cpp" => "In-process CaDiCaL SAT solver binding (used by `bv_decide`).",
        "src/runtime/byteslice.cpp" => "`ByteSlice` primitives.",
        "src/kernel/instantiate.cpp" => {
            "`Expr.instantiate`, `instantiate1`, `instantiateRev`, `instantiateRange`, `instantiateRevRange`: substitute loose bound variables (de Bruijn), skipping subterms whose cached loose-bvar range shows they are closed, with a cache keyed by (subterm, binder offset) so shared subterms are rebuilt once. The C++ kernel also uses its level-parameter instantiation internally."
        }
        "src/kernel/abstract.cpp" => {
            "`Expr.abstract`, `abstractRange`: replace free variables or metavariables by loose bound variables (inverse of instantiate)."
        }
        "src/kernel/expr.cpp" => {
            "`Expr.mkData`/`mkAppData` (hash, loose-bvar range, approximate depth and has-fvar/mvar/param flags packed into the cached `Expr.Data` word, with overflow checks), `hasLooseBVar`, `lowerLooseBVars`, `liftLooseBVars`. The rest of the file wraps Lean's exported `Expr` constructors and accessors for the C++ kernel (section 3)."
        }
        "src/kernel/expr_eq_fn.cpp" => {
            "Structural equality of `Expr` (`Expr.eqv`, `Expr.equal`), with a pointer-pair cache for shared subterms."
        }
        "src/kernel/level.cpp" => {
            "`Level.mkData` (hash, depth and has-mvar/param flags packed into the cached `Level.Data` word) and `Level.beq`. The C++ kernel's level normalization and comparison (`is_equivalent`, `is_geq`) are internal to the kernel."
        }
        "src/kernel/replace_fn.cpp" => {
            "`Expr.replace` with a sharing-aware cache (`replaceImpl`): rebuild a term by a callback on each subterm."
        }
        "src/kernel/for_each_fn.cpp" => {
            "`Expr.forEach`-style traversals (`find?`, `findExt?`) visiting each shared subterm once."
        }
        "src/kernel/local_ctx.cpp" => "C++ view of `LocalContext` used by the kernel type checker.",
        "src/kernel/declaration.cpp" => {
            "C++ view of `Declaration`/`ConstantInfo` objects (accessors built from Lean exports)."
        }
        "src/kernel/type_checker.cpp" => {
            "The kernel type checker: `whnf`, `isDefEq`, inference; reached from Lean through `Kernel.whnf`, `Kernel.isDefEq` and declaration checking."
        }
        "src/kernel/environment.cpp" => {
            "Kernel environment: `addDecl` (type check then add), quotient and inductive initialization, kernel exceptions."
        }
        "src/kernel/inductive.cpp" => {
            "Inductive types: checking inductive declarations, generating recursors, nested/mutual elaboration in the kernel."
        }
        "src/kernel/quot.cpp" => "Quotient type initialization.",
        "src/library/instantiate_mvars.cpp" => {
            "`instantiateMVars` for expressions and levels: substitutes assigned metavariables (with delayed assignments), caching on shared subterms; the elaborator's hottest C++ entry point."
        }
        "src/library/module.cpp" => {
            "Reading and writing .olean files: `saveModuleData`, `readModuleData` (mmap, compacted region), and the module data layout."
        }
        "src/library/ir_interpreter.cpp" => {
            "The IR interpreter: runs `IR.Decl`s of the environment, calls native code for compiled declarations, `evalConst`, `runInit`/`[init]` execution."
        }
        "src/library/llvm.cpp" => "LLVM C API bindings used by the LLVM backend (`EmitLLVM`).",
        "src/library/elab_environment.cpp" => {
            "The kernel entry points of the elaborator's `Environment`: adding a declaration through the kernel (with heartbeat, recursion-depth and cancellation limits), `Kernel.check`, `Kernel.whnf`, `Kernel.isDefEq`. It converts with the exported `Environment.toKernelEnv` and `updateBaseAfterKernelAdd` (section 3)."
        }
        "src/library/expr_lt.cpp" => "Total orders on expressions (`Expr.lt`, `Expr.quickLt`).",
        "src/library/constructions/cases_on.cpp" => {
            "Auxiliary construction `casesOn` from a recursor (`mkCasesOn`)."
        }
        "src/library/dynlib.cpp" => {
            "Loading shared libraries into the process (`Lean.loadDynlib`)."
        }
        "src/library/print.cpp" => {
            "C++ pretty printer fallback for expressions (kernel error messages)."
        }
        "src/library/time_task.cpp" => {
            "Profiling: timing of tasks and categories (`profileitIOUnsafe`)."
        }
        "src/library/profiling.cpp" => "Profiler thresholds and reporting.",
        "src/library/util.cpp" => {
            "Misc: Lean version/githash strings, `getBuildDir`-like queries, system utilities."
        }
        "src/library/init_attribute.cpp" => {
            "`[init]`/`builtin_init` execution state (`isIOUnitInitFn`, run initializers)."
        }
        "src/util/name.cpp" => "C++ `Name` helpers (hash, comparison) mirrored from Lean.",
        "src/util/options.cpp" => "C++ view of `Options` (`KVMap`).",
        "src/util/shell.cpp" => {
            "`lean_main`: process initialization, command-line option parsing (delegated to `Lean.Shell`), task manager, running the shell on a big stack."
        }
        "src/util/ffi.cpp" => "FFI helpers for build information (`Lean.Internal` flags).",
        "src/initialize/init.cpp" => {
            "`lean_initialize`: initializes the runtime, `Init`/`Std`/`Lean` modules and the C++ modules in order."
        }
        _ => return None,
    })
}

/// First sentence (or line) of a docstring, one line, `|` escaped for tables.
fn summarize_doc(doc: &str) -> String {
    let para = doc.trim().split("\n\n").next().unwrap_or("");
    let one: String = para.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut s = match one.find(". ") {
        Some(p) if p < 240 => one[..=p].to_string(),
        _ => one,
    };
    if s.chars().count() > 240 {
        s = s.chars().take(237).collect::<String>() + "...";
    }
    table_escape(&s)
}

fn table_escape(s: &str) -> String {
    s.replace('|', "\\|").replace('\n', " ")
}

fn code(s: &str) -> String {
    if s.contains('`') {
        format!("`` {} ``", s.replace('|', "\\|"))
    } else {
        format!("`{}`", s.replace('|', "\\|"))
    }
}

fn semantics(item: &LeanItem) -> String {
    match &item.doc {
        Some(d) if !d.trim().is_empty() => summarize_doc(d),
        _ => {
            let mut sig = item.signature.clone();
            if sig.chars().count() > 160 {
                sig = sig.chars().take(157).collect::<String>() + "...";
            }
            if sig.is_empty() {
                if item.kind == "attribute" {
                    "(attached to an existing declaration by `attribute [...]`)".to_string()
                } else {
                    String::new()
                }
            } else {
                code(&sig)
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Needed {
    /// Referenced by the compiled Lean libraries.
    Yes,
    /// `static inline` in `lean.h`: compiled into the C, never a symbol reference.
    Inline,
    No,
}

struct Externs {
    lean_src: PathBuf,
    items: Vec<LeanItem>,
    warnings: Vec<String>,
    cdefs: BTreeMap<String, Vec<CDef>>,
    lean_libs: Library,
    leancpp: Library,
    leanrt: Library,
    lean_commit: String,
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["lean-src", "lean-lib", "out"])?;
    args.check(&["lean-src", "lean-lib", "out", "check"])?;
    let lean_src = PathBuf::from(args.value("lean-src").ok_or(
        "usage: cargo xtask externs --lean-src <lean4 checkout> [--lean-lib <dir with libInit.a, libleancpp.a, ...>] [--out FILE] [--check]",
    )?);
    let lean_lib = args
        .value("lean-lib")
        .map(PathBuf::from)
        .unwrap_or_else(|| lean_src.join("build/release/stage1/lib/lean"));
    let out = args
        .value("out")
        .map(PathBuf::from)
        .unwrap_or_else(|| util::repo_root().join("crates/slean-frontend/EXTERNS.md"));
    let ex = Externs::load(&lean_src, &lean_lib)?;
    for w in &ex.warnings {
        eprintln!("warning: {w}");
    }
    let report = ex.report();
    if args.has("check") {
        let current = std::fs::read_to_string(&out).unwrap_or_default();
        if current != report {
            return Err(format!(
                "{} is out of date; run `cargo xtask externs`",
                out.display()
            ));
        }
        return Ok(());
    }
    std::fs::write(&out, report).map_err(|e| format!("{}: {e}", out.display()))?;
    eprintln!("wrote {}", out.display());
    Ok(())
}

impl Externs {
    fn load(lean_src_root: &Path, lean_lib: &Path) -> Result<Externs, String> {
        let src = lean_src_root.join("src");
        if !src.join("Init/Prelude.lean").exists() {
            return Err(format!(
                "{} is not a Lean 4 checkout (no src/Init/Prelude.lean)",
                lean_src_root.display()
            ));
        }
        let mut files = Vec::new();
        for r in LEAN_ROOTS {
            let p = src.join(r);
            if p.is_dir() {
                util::walk(&p, &mut files);
            } else if p.is_file() {
                files.push(p);
            }
        }
        files.retain(|f| f.extension().is_some_and(|e| e == "lean"));
        files.sort();
        let mut items = Vec::new();
        let mut warnings = Vec::new();
        for f in &files {
            let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
            let rel = format!("src/{}", f.strip_prefix(&src).unwrap().display());
            let (its, ws) = lean_scan::scan(&rel, &text);
            items.extend(its);
            warnings.extend(ws);
        }
        let cdefs = c_scan::scan_tree(&src);
        let mut lean_libs = Library::default();
        for l in LEAN_LIBS {
            let lib = Library::read(&lean_lib.join(l))?;
            lean_libs.members.extend(lib.members);
        }
        let leancpp = Library::read(&lean_lib.join("libleancpp.a"))?;
        let leanrt = Library::read(&lean_lib.join("libleanrt.a"))?;
        let lean_commit = std::process::Command::new("git")
            .args([
                "-C",
                &lean_src_root.display().to_string(),
                "rev-parse",
                "HEAD",
            ])
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .unwrap_or_else(|| "unknown".into());
        Ok(Externs {
            lean_src: lean_src_root.to_path_buf(),
            items,
            warnings,
            cdefs,
            lean_libs,
            leancpp,
            leanrt,
            lean_commit,
        })
    }

    /// Where a C symbol is implemented: (owner, file, line, static inline in `lean.h`).
    /// The libraries' symbol tables decide between same-named definitions (a C++ method
    /// `mpz::pow` is not the C `pow`).
    fn resolve(
        &self,
        s: &str,
        rt_def: &BTreeMap<String, String>,
        cpp_def: &BTreeMap<String, String>,
        exports: &BTreeMap<String, &LeanItem>,
    ) -> (Owner, String, usize, bool) {
        let member = rt_def.get(s).or_else(|| cpp_def.get(s));
        let defs = self.cdefs.get(s).map(Vec::as_slice).unwrap_or(&[]);
        if let Some(m) = member {
            let base = m.trim_end_matches(".o");
            let d = defs
                .iter()
                .find(|d| d.file.ends_with(&format!("/{base}")))
                .or_else(|| defs.first());
            return match d {
                Some(d) => (owner_of(&d.file, s), d.file.clone(), d.line, false),
                None => (
                    owner_of(&format!("src/runtime/{base}"), s),
                    format!("({m})"),
                    0,
                    false,
                ),
            };
        }
        if let Some(d) = defs
            .iter()
            .find(|d| d.inline && d.file.starts_with("src/include/lean/"))
        {
            return (Owner::Runtime, d.file.clone(), d.line, true);
        }
        if let Some(ex) = exports.get(s) {
            return (Owner::Lean, ex.file.clone(), ex.line, false);
        }
        if !s.starts_with("lean_") {
            return (Owner::External, "libm / libc".into(), 0, false);
        }
        (Owner::Unknown, String::new(), 0, false)
    }

    fn version(&self) -> String {
        let p = self.lean_src.join("src/CMakeLists.txt");
        let text = std::fs::read_to_string(p).unwrap_or_default();
        let get = |k: &str| {
            text.lines()
                .find_map(|l| {
                    l.trim()
                        .strip_prefix(&format!("set(LEAN_VERSION_{k} "))
                        .map(|r| r.trim_end_matches(')').to_string())
                })
                .unwrap_or_default()
        };
        format!("{}.{}.{}", get("MAJOR"), get("MINOR"), get("PATCH"))
    }

    fn report(&self) -> String {
        let mut out = String::new();
        let lean_defined = self.lean_libs.defined();
        let lean_undef: BTreeSet<String> = self
            .lean_libs
            .undefined()
            .difference(&lean_defined)
            .cloned()
            .collect();
        let rt_def = self.leanrt.definer();
        let cpp_def = self.leancpp.definer();
        let cpp_users = self.leancpp.users();
        let rt_users = self.leanrt.users();

        // Exports: symbol -> item.
        let mut exports: BTreeMap<String, &LeanItem> = BTreeMap::new();
        for it in &self.items {
            if let Some(e) = &it.export {
                exports.entry(e.clone()).or_insert(it);
            }
        }

        // Extern rows.
        struct Row<'a> {
            item: &'a LeanItem,
            sym: Option<String>,
            inline_pattern: Option<String>,
            owner: Owner,
            file: String,
            line: usize,
            needed: Needed,
        }
        let mut rows: Vec<Row> = Vec::new();
        for it in &self.items {
            for e in &it.externs {
                let (sym, pat) = match e {
                    ExternEntry::Standard { backend, sym }
                        if backend.as_deref().is_none_or(|b| b == "c" || b == "all") =>
                    {
                        (Some(sym.clone()), None)
                    }
                    ExternEntry::Standard { .. } => continue,
                    ExternEntry::Inline { backend, pattern }
                        if backend.as_deref().is_none_or(|b| b == "c" || b == "all") =>
                    {
                        (None, Some(pattern.clone()))
                    }
                    ExternEntry::Inline { .. } => continue,
                    ExternEntry::Adhoc => (None, None),
                };
                let (owner, file, line, inline) = match &sym {
                    Some(s) => self.resolve(s, &rt_def, &cpp_def, &exports),
                    None => (Owner::Runtime, "src/include/lean/lean.h".into(), 0, true),
                };
                let needed = if inline {
                    Needed::Inline
                } else if sym.as_ref().is_some_and(|s| lean_undef.contains(s)) {
                    Needed::Yes
                } else {
                    Needed::No
                };
                rows.push(Row {
                    item: it,
                    sym,
                    inline_pattern: pat,
                    owner,
                    file,
                    line,
                    needed,
                });
            }
        }
        let extern_syms: BTreeSet<String> = rows.iter().filter_map(|r| r.sym.clone()).collect();

        // Header.
        let n_decls = rows.len();
        let n_syms = extern_syms.len();
        let _ = writeln!(
            out,
            "# C and C++ functions that Lean {}'s Lean code relies on\n",
            self.version()
        );
        let _ = writeln!(
            out,
            "Generated by `cargo xtask externs --lean-src <lean4 checkout>` from Lean {} (commit `{}`) and the static libraries of its clang release build. Do not edit by hand: change `xtask/src/externs.rs` (owners, notes) and regenerate.\n",
            self.version(),
            self.lean_commit
        );
        let _ = writeln!(
            out,
            "Lean's frontend, standard library and Lake are Lean code compiled to C. That C calls three kinds of functions that are not Lean code, and slean must provide all of them:\n"
        );
        let _ = writeln!(
            out,
            "1. **`@[extern]` declarations** ({n_decls} declarations, {n_syms} distinct C symbols): Lean declarations implemented in C or C++ (or by a C expression for `@[extern c inline]`). Section 1, by owner track and implementing file."
        );
        let _ = writeln!(
            out,
            "2. **The rest of the runtime ABI**: functions the generated C calls directly (allocation, closures, panics, initialization, ...), beyond the `static inline` part of `lean.h`. Section 2."
        );
        let _ = writeln!(
            out,
            "3. **External C libraries** (libc, libm, GMP, libuv, OpenSSL, CaDiCaL). Section 2.\n"
        );
        let _ = writeln!(
            out,
            "In the other direction, Lean functions marked `@[export sym]` are called by the C++ code (kernel, library, runtime): a Rust replacement of a C++ file must call the same Lean functions. Section 3. Section 4 lists what Lean's C++ kernel and library (`libleancpp.a`) need from its C++ runtime (`libleanrt.a`), which decides when slean-rt can replace the runtime under the C++ kernel.\n"
        );
        let _ = writeln!(
            out,
            "Columns: *needed* = referenced by the compiled `Init`, `Std`, `Lean` and `Lake` libraries (an `@[extern]` that is not needed by compiled code can still be called by interpreted code, so all of them must exist). Semantics: the declaration's docstring (first sentence), else its signature; the C/C++ file note above each table describes the group. Owners: runtime = slean-rt, kernel = slean-kernel (the kernel API, K3), IR = slean-ir, olean/db = slean-olean/slean-db, frontend = slean-frontend (Rust replacements of the remaining C++ behind the same Lean API).\n"
        );

        // Summary table.
        let mut by_owner: BTreeMap<Owner, (usize, BTreeSet<String>, BTreeSet<String>)> =
            BTreeMap::new();
        for r in &rows {
            let e = by_owner.entry(r.owner).or_default();
            e.0 += 1;
            if let Some(s) = &r.sym {
                e.1.insert(s.clone());
            }
            if !r.file.is_empty() {
                e.2.insert(r.file.clone());
            }
        }
        let _ = writeln!(out, "## Summary\n");
        let _ = writeln!(
            out,
            "| Owner | `@[extern]` declarations | Distinct C symbols | Implementing files |"
        );
        let _ = writeln!(out, "|---|--:|--:|--:|");
        for (o, (n, syms, files)) in &by_owner {
            let _ = writeln!(
                out,
                "| {} | {} | {} | {} |",
                o.title(),
                n,
                syms.len(),
                files.len()
            );
        }
        let _ = writeln!(out, "| **total** | **{}** | **{}** | |\n", n_decls, n_syms);

        // Section 1.
        let _ = writeln!(out, "## 1. `@[extern]` declarations\n");
        let mut groups: BTreeMap<(Owner, String), Vec<&Row>> = BTreeMap::new();
        for r in &rows {
            groups.entry((r.owner, r.file.clone())).or_default().push(r);
        }
        let mut last_owner = None;
        for ((owner, file), rs) in &groups {
            if last_owner != Some(*owner) {
                let _ = writeln!(out, "### {}\n", owner.title());
                last_owner = Some(*owner);
            }
            let title = if file.is_empty() {
                "(no definition found)".to_string()
            } else {
                format!("`{file}`")
            };
            let _ = writeln!(out, "#### {title} ({})\n", rs.len());
            if let Some(n) = file_note(file) {
                let _ = writeln!(out, "{n}\n");
            }
            let _ = writeln!(
                out,
                "| Lean declaration | C symbol | Line | Needed | Semantics |"
            );
            let _ = writeln!(out, "|---|---|--:|:-:|---|");
            let mut rs = rs.clone();
            rs.sort_by(|a, b| (a.line, &a.item.decl).cmp(&(b.line, &b.item.decl)));
            for r in rs {
                let sym = match (&r.sym, &r.inline_pattern) {
                    (Some(s), _) => code(s),
                    (None, Some(p)) => format!("inline {}", code(p)),
                    (None, None) => "(adhoc)".into(),
                };
                let decl = format!(
                    "{}{} <sub>{}:{}</sub>",
                    code(&r.item.decl),
                    if r.item.private { " (private)" } else { "" },
                    r.item.file.trim_start_matches("src/"),
                    r.item.line
                );
                let line = if r.line > 0 {
                    r.line.to_string()
                } else {
                    String::new()
                };
                let needed = match r.needed {
                    Needed::Yes => "yes",
                    Needed::Inline => "inline",
                    Needed::No => "",
                };
                let _ = writeln!(
                    out,
                    "| {decl} | {sym} | {line} | {needed} | {} |",
                    semantics(r.item)
                );
            }
            let _ = writeln!(out);
        }

        // Section 2: other symbols the compiled Lean libraries need.
        let _ = writeln!(out, "## 2. Other functions the compiled Lean code calls\n");
        let _ = writeln!(
            out,
            "Undefined symbols of the compiled `Init`, `Std`, `Lean` and `Lake` libraries that no `@[extern]` names, by the library and file that defines them.\n"
        );
        let mut other: BTreeMap<(Owner, String), Vec<String>> = BTreeMap::new();
        for s in &lean_undef {
            if extern_syms.contains(s) {
                continue;
            }
            let (owner, file) = if rt_def.contains_key(s) || cpp_def.contains_key(s) {
                let (o, f, _, _) = self.resolve(s, &rt_def, &cpp_def, &exports);
                (o, f)
            } else {
                (
                    Owner::External,
                    "external libraries (libc, libm, GMP, libuv, OpenSSL, CaDiCaL)".to_string(),
                )
            };
            other.entry((owner, file)).or_default().push(s.clone());
        }
        let _ = writeln!(out, "| Owner | Defined in | Count | Symbols |");
        let _ = writeln!(out, "|---|---|--:|---|");
        for ((owner, file), syms) in &other {
            let list: Vec<String> = syms.iter().map(|s| code(s)).collect();
            let _ = writeln!(
                out,
                "| {} | `{}` | {} | {} |",
                owner.short(),
                file,
                syms.len(),
                list.join(", ")
            );
        }
        let _ = writeln!(out);

        // Section 3: exports called from C++.
        let _ = writeln!(out, "## 3. `@[export]` Lean functions\n");
        let _ = writeln!(
            out,
            "Lean functions with a fixed C name. *C++ callers* are the members of `libleancpp.a`/`libleanrt.a` that reference the symbol: a Rust replacement of those files calls these Lean functions instead. *Extern pair*: an `@[extern]` with the same symbol exists, so Lean code reaches this implementation through an opaque declaration (to break an import cycle).\n"
        );
        let _ = writeln!(
            out,
            "| C symbol | Lean declaration | C++ callers | Extern pair | Semantics |"
        );
        let _ = writeln!(out, "|---|---|---|:-:|---|");
        let mut n_called = 0;
        for (sym, it) in &exports {
            let mut callers: BTreeSet<String> = BTreeSet::new();
            if let Some(u) = cpp_users.get(sym) {
                callers.extend(
                    u.iter()
                        .map(|m| format!("cpp:{}", m.trim_end_matches(".o"))),
                );
            }
            if let Some(u) = rt_users.get(sym) {
                callers.extend(u.iter().map(|m| format!("rt:{}", m.trim_end_matches(".o"))));
            }
            if !callers.is_empty() {
                n_called += 1;
            }
            let decl = format!(
                "{} <sub>{}:{}</sub>",
                code(&it.decl),
                it.file.trim_start_matches("src/"),
                it.line
            );
            let pair = if extern_syms.contains(sym) { "yes" } else { "" };
            let callers: Vec<String> = callers.into_iter().collect();
            let _ = writeln!(
                out,
                "| {} | {decl} | {} | {pair} | {} |",
                code(sym),
                callers.join(", "),
                semantics(it)
            );
        }
        let _ = writeln!(
            out,
            "\n{} exports, {} of them called from C++.\n",
            exports.len(),
            n_called
        );

        // Section 4: libleancpp -> libleanrt.
        let _ = writeln!(
            out,
            "## 4. What Lean's C++ kernel and library need from its C++ runtime\n"
        );
        let cpp_undef: BTreeSet<String> = self
            .leancpp
            .undefined()
            .difference(&self.leancpp.defined())
            .cloned()
            .collect();
        let rt_defined = self.leanrt.defined();
        let need: Vec<&String> = cpp_undef
            .iter()
            .filter(|s| rt_defined.contains(*s))
            .collect();
        let (mangled, plain): (Vec<&String>, Vec<&String>) =
            need.iter().partition(|s| s.starts_with("_Z"));
        let _ = writeln!(
            out,
            "`libleancpp.a` (kernel, library, util, initialize) references {} symbols defined by `libleanrt.a` (runtime): {} with C names (`lean.h` ABI, which slean-rt provides) and {} C++ (mangled) symbols, which slean-rt does not provide. The C++ symbols, demangled:\n",
            need.len(),
            plain.len(),
            mangled.len()
        );
        let mut demangled: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for s in &mangled {
            let d = demangle(s);
            let head = d.split('(').next().unwrap_or(&d);
            let key = head
                .rsplit_once("::")
                .map(|(scope, _)| scope)
                .unwrap_or("")
                .to_string();
            demangled.entry(key).or_default().push(d);
        }
        let _ = writeln!(out, "| C++ scope | Count | Symbols |");
        let _ = writeln!(out, "|---|--:|---|");
        for (k, v) in &demangled {
            let list: Vec<String> = v.iter().map(|s| code(s)).collect();
            let _ = writeln!(
                out,
                "| `{}` | {} | {} |",
                if k.is_empty() { "(global)" } else { k },
                v.len(),
                list.join(", ")
            );
        }
        let _ = writeln!(
            out,
            "\nC-named runtime symbols used by `libleancpp.a`: {}\n",
            plain.iter().map(|s| code(s)).collect::<Vec<_>>().join(", ")
        );

        // Section 5: not found.
        let unknown: Vec<&Row> = rows.iter().filter(|r| r.owner == Owner::Unknown).collect();
        if !unknown.is_empty() {
            let _ = writeln!(
                out,
                "## 5. `@[extern]` symbols without a definition in Lean's sources\n"
            );
            for r in unknown {
                let _ = writeln!(
                    out,
                    "- {} ({}:{})",
                    code(r.sym.as_deref().unwrap_or("?")),
                    r.item.file,
                    r.item.line
                );
            }
            let _ = writeln!(out);
        }
        out
    }
}

/// Demangles an Itanium C++ symbol; returns it unchanged if that fails.
pub fn demangle(s: &str) -> String {
    cpp_demangle::Symbol::new(s.as_bytes())
        .ok()
        .and_then(|sym| sym.demangle(&cpp_demangle::DemangleOptions::default()).ok())
        .unwrap_or_else(|| s.to_string())
}
