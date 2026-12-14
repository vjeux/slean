//! `cargo xtask unsafe-report [--files] [--json] [--check] [CRATE...]`: the `unsafe` code of the porting
//! crates (PORT-DESIGN.md's subsystem crates by default), per crate and per kind of operation,
//! for the memory-safety work: every `unsafe { }` block and `unsafe fn`, each block classified
//! by what it does (raw field access, reference counts, handles from or to raw pointers, calls
//! of compiled Lean, building objects, closures, state cells, globals, runtime/IO). Generated
//! code (`src/gen/`) and the first attempt's files (`src/legacy/`) are counted apart.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The porting crates (PORT-DESIGN.md section 6).
const PORTING_CRATES: &[&str] = &[
    "slean-core",
    "slean-meta",
    "slean-meta-match",
    "slean-simp",
    "slean-elab",
    "slean-tactic",
    "slean-tactic-meta",
    "slean-tactic-do",
    "slean-grind",
    "slean-grind-elab",
    "slean-sym",
    "slean-doc",
    "slean-elab-decl",
    "slean-parser",
    "slean-pp",
    "slean-linter",
    "slean-compiler",
    "slean-compiler-ir",
    "slean-lake",
    "slean-server",
    "slean-oracle",
    "slean-env",
    "slean-data",
    "lean-containers",
];

/// The kinds of operation, in classification priority (a block's kind is its first match).
const KINDS: &[(&str, &[&str])] = &[
    (
        "compiled call",
        &["l_", "original", "slean_lean_", "lean_apply_"],
    ),
    ("state cell", &["lean_st_ref_", "StateRef", ".st."]),
    ("global", &["static mut", "addr_of", "&raw "]),
    (
        "field access",
        &[
            "lean_ctor_get",
            "lean_ctor_set",
            ".field",
            "lean_ctor_num_objs",
            "lean_obj_tag",
            "lean_ptr_tag",
            "lean_ctor_obj_cptr",
            "lean_ctor_scalar_cptr",
            "lean_get_",
        ],
    ),
    (
        "build object",
        &[
            "lean_alloc_ctor",
            "lean_alloc_closure",
            "Obj::ctor",
            "lean_mk_",
            "lean_box",
            "lean_alloc_",
            "lean_array_",
            "lean_string_",
        ],
    ),
    ("closure", &["lean_closure", "closure"]),
    (
        "reference count",
        &[
            "lean_inc",
            "lean_dec",
            "forget(",
            "inc_ref",
            "dec_ref",
            "lean_mark_persistent",
        ],
    ),
    (
        "raw handle",
        &[
            "from_raw",
            "into_raw",
            "as_raw",
            "transmute",
            "as *const",
            "as *mut",
            "&*(",
        ],
    ),
    ("runtime/IO", &["lean_io_", "lean_", "dlsym", "libc::"]),
];

#[derive(Default, Clone)]
struct Counts {
    blocks: usize,
    unsafe_fns: usize,
    kinds: BTreeMap<String, usize>,
}

impl Counts {
    fn add(&mut self, o: &Counts) {
        self.blocks += o.blocks;
        self.unsafe_fns += o.unsafe_fns;
        for (k, n) in &o.kinds {
            *self.kinds.entry(k.clone()).or_default() += n;
        }
    }
}

/// The text of the block whose `{` is at byte `open` (braces matched outside strings, chars and
/// comments).
fn block_at(text: &str, open: usize) -> &str {
    let b = text.as_bytes();
    let (mut depth, mut i) = (0usize, open);
    while i < b.len() {
        match b[i] {
            b'/' if b.get(i + 1) == Some(&b'/') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if b.get(i + 1) == Some(&b'*') => {
                i += 2;
                while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                i += 1;
            }
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    if b[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
            }
            b'\''
                if b.get(i + 2) == Some(&b'\'')
                    || (b.get(i + 1) == Some(&b'\\') && b.get(i + 3) == Some(&b'\'')) =>
            {
                i += if b.get(i + 1) == Some(&b'\\') { 3 } else { 2 };
            }
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return &text[open..=i];
                }
            }
            _ => {}
        }
        i += 1;
    }
    &text[open..]
}

fn kind_of(block: &str) -> &'static str {
    KINDS
        .iter()
        .find(|(_, pats)| pats.iter().any(|p| block.contains(p)))
        .map_or("other", |(k, _)| k)
}

/// The `unsafe` code of one file. Doc and line comments are skipped by matching on code lines
/// only.
fn scan_file(text: &str) -> Counts {
    let mut c = Counts::default();
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        let code = line.split("//").next().unwrap_or("");
        let mut search = 0;
        while let Some(p) = code[search..].find("unsafe") {
            let at = search + p;
            let rest = code[at + 6..].trim_start();
            let before_ok = at == 0
                || !code.as_bytes()[at - 1].is_ascii_alphanumeric()
                    && code.as_bytes()[at - 1] != b'_';
            if before_ok {
                if rest.starts_with('{') {
                    c.blocks += 1;
                    let open = offset + at + 6 + (code[at + 6..].len() - rest.len());
                    *c.kinds
                        .entry(kind_of(block_at(text, open)).to_string())
                        .or_default() += 1;
                } else if rest.starts_with("fn")
                    || rest.starts_with("extern \"C") && rest.contains("fn ")
                {
                    c.unsafe_fns += 1;
                }
            }
            search = at + 6;
        }
        offset += line.len();
    }
    c
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            rust_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// Which part of a crate a file is in: `gen` (generated), `legacy` (first attempt) or `ported`.
fn part(path: &Path) -> &'static str {
    let s = path.to_string_lossy();
    if s.contains("/src/gen/") {
        "generated"
    } else if s.contains("/src/legacy/") {
        "legacy"
    } else {
        "ported"
    }
}

/// Tier-1 crates outside the object core (SAFETY.md, spec 003 FR2), with their budgets: the
/// `unsafe` blocks each may hold. Their `unsafe` is region and arena reads, allocation and
/// mapped files. Raising a budget is a reviewed change.
pub(crate) const TIER1_BUDGETS: &[(&str, usize)] = &[
    ("slean-kernel", 11),
    ("slean-term", 37),
    // +2 (Dec 10, frontend's OK): the builtin registry's section read and declaration closure
    // (spec 002 FR19).
    // +4 (Dec 11, frontend's OK): the executable's GNU hash table (`lean_obj::dynsym`, spec 002
    // FR22), moved from slean-leanobj's 6 blocks.
    // +1 (Dec 12, coordinator's OK: reset/reuse setTag): `CtorMut::set_tag`, the tag of an
    // exclusive cell reused for a constructor of its own layout (checked).
    // +1 (Dec 12, IR, the coordinator's FR19 registration assignment): `builtin::decl_global`,
    // a parser constant's global read by its symbol for `#[builtin_parser]`'s registration.
    // -3 (Dec 12, spec 003 DEC-4): `LArray::as_slice` reads an array's slots once (`len`, `get`
    // and `iter` on it), and `Obj::rc` (public, 0 for a scalar) serves `is_exclusive` and two
    // test-only reads.
    // +1 (Dec 12, runtime, Phase 2, coordinator-approved): `ArrayMut::as_mut_slice`, whose
    // `rotate_right` makes `ArrayMut::insert` one memmove (DiscrTree insertion at import).
    // +2 (Dec 13, perf-elab-kernel, v4.37 Milestone 2; coordinator-approved): `LThunk::get`
    // and `LThunk::pure`, a safe `Thunk` view as `LTask`'s, for v4.37's lazy constant-tree nodes.
    // +7 (main's 1283949c2, coordinator-approved there): `lean_obj::external`, brought onto this
    // branch as main has it for v4.37's lookup cache (`LookupCache`).
    ("lean-obj", 146),
    // Development-only instrumentation (sanitizer-coverage callbacks), not linked into slean.
    ("slean-coverage", 7),
    // perf-sat (Dec 12, coordinator's OK): CaDiCaL in process for bv_decide (spec 028 FR5): the
    // solver's C++ API and libc's memory streams.
    ("slean-cadical", 19),
    // spec 003 DEC-4 (Dec 12, coordinator's decision): the pthread stack-bounds read of the
    // kernel's stack check (`interrupt::stack_threshold`), C FFI.
    ("slean-kernel-lean", 1),
    // spec 003 DEC-4 (Dec 12, coordinator's decision): `Lean.Dynlib`'s dlopen/dlsym/dlclose
    // and module-initializer call (`cpp::dynlib`, 8) and the call of Lean's C++ shell main
    // (`lean_main`, 1), C FFI.
    ("slean-frontend", 9),
    // spec 003 DEC-4 (Dec 12, coordinator's decision): the swap/check runtime export!'s generated
    // glue calls (port.rs: compiled originals called by address, local ELF symbols, module
    // initializers and their static aliases; crosscheck_m.rs: check mode's run-both driver;
    // statics.rs: static Lean objects in Rust memory), kept apart from lean-obj's object core.
    ("slean-leanobj", 62),
    // spec 003 DEC-4 (Dec 12, the coordinator's sweep): mimalloc as Rust's global allocator in
    // builds linking Lean's C runtime (the `GlobalAlloc` impl and its 3 calls).
    ("slean-cli", 4),
    // spec 003 DEC-4: the export loader's bulk expression-store writes and reads (one owner per
    // id during a pass, published after).
    ("slean-export", 3),
    // spec 003 DEC-4: `lean_initialize_runtime_module`, once per `slean build` process.
    ("slean-build", 1),
    // spec 003 DEC-4 (Dec 12, the coordinator's sweep; perf-daemon's go-ahead): the raw recording
    // readers slean-hooks runs inside the reference Lean, without lean-obj (entry and diff
    // fingerprints, a command's syntax fingerprint, the command hooks); the dead raw state path
    // (StateFns, write_ext_state, drop_noop_writes, obj_eq) deleted for keyed's typed one.
    ("slean-record", 24),
    // spec 003 DEC-4 (Dec 12, olean/db's OK): region archives' system calls (the tables' private
    // read-only mapping, a region mapped at its base address, `copy_file_range`, two `FICLONE`
    // ioctls) and image.rs's file mapping; stat/pread/pwrite went to std.
    ("slean-olean", 6),
    // spec 003 DEC-4 (Dec 12, olean/db's OK): the database file's mapping and its DONTNEED advice,
    // and the record sections read and written in place (`#[repr(C)]` integer records); the owned
    // buffer became an anonymous mapping.
    ("slean-db", 4),
    // spec 003 DEC-4 (Dec 12, perf-jit's OK): the IR interpreter's and JIT's object handling and
    // native calls (SAFETY.md tier 1: JIT/AOT execution).
    ("slean-ir", 87),
    // spec 003 DEC-4 (Dec 12, runtime's OK): image mapping and relocation (tier 1: region mapping).
    ("slean-image", 12),
];

/// Crates with `unsafe` not yet audited to the tier-1 standard (no SAFETY comment required yet),
/// and the porting crates migrating onto lean-types: budgets that may only go down (spec 003 FR2,
/// FR1). A crate leaves this list for TIER1_BUDGETS once audited, or for FORBID once at zero.
pub(crate) const PENDING_BUDGETS: &[(&str, usize)] = &[
    // -6 (Dec 12, the Darwin port): timespecs built as literals, the libc structs zeroed by one
    // `os::zeroed`, `pipe2` behind `os::pipe_cloexec`.
    // +13 (Dec 13, runtime, spec 036 FR3): the v4.37 C ABI, each entry whose signature changed defined
    // per version around one shared body (both definitions count), and the new entries (deep copy,
    // renameIfNew, alloc_memory/dealloc, lean_nat_hash); +10 (Dec 13, runtime, spec 036 FR3, the
    // v4.37 runtime's behavior): spawn's start-failure error and NUL check, TCP close and its close
    // callback, task priorities from a Nat, the 32-bit send limits, the pid/priority range errors,
    // and lean_openssl_linked_version.
    // +2 runtime (Dec 13, coordinator-approved, spec 036 FR3): v4.37's child process model, its
    // process object's finalizer and the reaping thread's waitid/waitpid.
    ("slean-rt-core", 963),
    // +1 (Dec 12, coordinator's OK: AlreadyImported for Rust callers); +1 (Dec 13, runtime, spec 036
    // FR3): `save_part` over `save_part_as`, which lays out format 4 or 3.
    ("slean-olean-abi", 60),
    ("slean-hooks", 46),
    ("lean-abi-gen", 26),
];

/// Tier-3 crates: their lib.rs (a bin-only crate's main.rs) MUST say `#![forbid(unsafe_code)]`
/// (spec 003 FR1).
pub(crate) const FORBID: &[&str] = &[
    "slean-leanchecker-bin",
    "slean-elab",
    "slean-doc",
    "slean-lean-core",
    "lean-types",
    "slean-grammar",
    "slean-parser",
    "slean-rt-std",
    "slean-compiler",
    "slean-compiler-ir",
    "slean-tactic",
    "slean-tactic-meta",
    "slean-tactic-do",
    "slean-simp",
    "slean-pp",
    "slean-linter",
    "slean-server",
    "slean-oracle",
    "slean-env",
    "slean-data",
    "lean-containers",
    "slean-sym",
    "slean-grind-elab",
    "slean-meta-match",
    "slean-elab-decl",
    "slean-sat",
    "slean-sat-lean",
    "slean-lake-bin",
    "slean-leanexport-bin",
    // spec 003 DEC-4: no hand-written unsafe, forbid(unsafe_code) already in their lib.rs
    "slean-core",
    "slean-elab-do",
    "slean-grind",
    "slean-lake",
    "slean-meta",
    "slean-version",
];

/// Tier-2 glue crates: files of lean-obj macro invocations only (spec 003 FR3).
pub(crate) const GLUE: &[&str] = &["lean-glue", "lean-calls"];

/// The lines (1-based) of `unsafe` blocks and `unsafe impl`s in `text` with no `SAFETY:`
/// comment (or `# Safety` doc) on their line or in the 8 lines before.
fn undocumented(text: &str) -> Vec<usize> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let code = line.split("//").next().unwrap_or("");
        let is_unsafe = code.match_indices("unsafe").any(|(at, _)| {
            let before_ok = at == 0 || {
                let c = code.as_bytes()[at - 1];
                !c.is_ascii_alphanumeric() && c != b'_'
            };
            let rest = code[at + 6..].trim_start();
            before_ok && (rest.starts_with('{') || rest.starts_with("impl"))
        });
        if is_unsafe
            && !lines[i.saturating_sub(8)..=i]
                .iter()
                .any(|l| l.contains("SAFETY") || l.contains("# Safety"))
        {
            out.push(i + 1);
        }
    }
    out
}

/// `--check`: every tier-1 crate within its budget, every block documented.
fn check_tier1() -> Result<(), String> {
    let mut errors = Vec::new();
    for &(c, budget) in TIER1_BUDGETS {
        let mut files = Vec::new();
        rust_files(&Path::new("crates").join(c).join("src"), &mut files);
        files.sort();
        let mut blocks = 0;
        for f in files {
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            blocks += scan_file(&text).blocks;
            for l in undocumented(&text) {
                errors.push(format!(
                    "{}:{l}: unsafe without a SAFETY comment",
                    f.display()
                ));
            }
        }
        if blocks > budget {
            errors.push(format!(
                "{c}: {blocks} unsafe blocks, over its tier-1 budget of {budget} (xtask/src/unsafe_report.rs)"
            ));
        }
        println!("{c}: {blocks} unsafe blocks (budget {budget})");
    }
    for &(c, budget) in PENDING_BUDGETS {
        let mut files = Vec::new();
        rust_files(&Path::new("crates").join(c).join("src"), &mut files);
        let mut blocks = 0;
        for f in files {
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            blocks += scan_file(&text).blocks;
        }
        if blocks > budget {
            errors.push(format!(
                "{c}: {blocks} unsafe blocks, over its budget of {budget}: new unsafe code goes into lean-obj behind a safe API (SAFETY.md; budgets in xtask/src/unsafe_report.rs only go down)"
            ));
        }
    }
    for c in FORBID {
        let src = Path::new("crates").join(c).join("src");
        let lib = if src.join("lib.rs").exists() {
            src.join("lib.rs")
        } else {
            src.join("main.rs")
        };
        let text = std::fs::read_to_string(&lib).map_err(|e| format!("{}: {e}", lib.display()))?;
        if !text.lines().any(|l| l.trim() == "#![forbid(unsafe_code)]") {
            errors.push(format!(
                "{}: a tier-3 crate must say #![forbid(unsafe_code)]",
                lib.display()
            ));
        }
    }
    for c in GLUE {
        let mut files = Vec::new();
        rust_files(&Path::new("crates").join(c).join("src"), &mut files);
        for f in files {
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            for (l, why) in glue_violations(&text) {
                errors.push(format!(
                    "{}:{l}: {why} (glue files hold lean-obj macro invocations only)",
                    f.display()
                ));
            }
        }
    }
    if errors.is_empty() {
        println!("unsafe-report --check: OK");
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}

pub fn run(args: &[String]) -> Result<(), String> {
    if args.iter().any(|a| a == "--check") {
        return check_tier1();
    }
    let files_flag = args.iter().any(|a| a == "--files");
    let json = args.iter().any(|a| a == "--json");
    let named: Vec<&str> = args
        .iter()
        .filter(|a| !a.starts_with("--"))
        .map(|s| s.as_str())
        .collect();
    let crates: Vec<&str> = if named.is_empty() {
        PORTING_CRATES.to_vec()
    } else {
        named
    };
    let mut per: BTreeMap<String, BTreeMap<&'static str, Counts>> = BTreeMap::new();
    let mut per_file: Vec<(String, Counts)> = Vec::new();
    for c in &crates {
        let mut files = Vec::new();
        rust_files(&Path::new("crates").join(c).join("src"), &mut files);
        files.sort();
        for f in files {
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            let counts = scan_file(&text);
            if counts.blocks + counts.unsafe_fns == 0 {
                continue;
            }
            per.entry(c.to_string())
                .or_default()
                .entry(part(&f))
                .or_default()
                .add(&counts);
            per_file.push((f.display().to_string(), counts));
        }
    }
    if json {
        let v: serde_json::Map<String, serde_json::Value> = per
            .iter()
            .map(|(c, parts)| {
                let ps: serde_json::Map<String, serde_json::Value> = parts
                    .iter()
                    .map(|(p, n)| {
                        (p.to_string(), serde_json::json!({"blocks": n.blocks, "unsafe_fns": n.unsafe_fns, "kinds": n.kinds}))
                    })
                    .collect();
                (c.clone(), serde_json::Value::Object(ps))
            })
            .collect();
        println!(
            "{}",
            serde_json::to_string_pretty(&v).map_err(|e| e.to_string())?
        );
        return Ok(());
    }
    let mut total = Counts::default();
    println!("| crate | part | unsafe blocks | unsafe fn | by kind (blocks) |");
    println!("|---|---|---|---|---|");
    for (c, parts) in &per {
        for (p, n) in parts {
            let mut kinds: Vec<(&String, &usize)> = n.kinds.iter().collect();
            kinds.sort_by(|a, b| b.1.cmp(a.1));
            let ks: Vec<String> = kinds.iter().map(|(k, v)| format!("{k} {v}")).collect();
            println!(
                "| {c} | {p} | {} | {} | {} |",
                n.blocks,
                n.unsafe_fns,
                ks.join(", ")
            );
            if *p == "ported" {
                total.add(n);
            }
        }
    }
    let mut kinds: Vec<(&String, &usize)> = total.kinds.iter().collect();
    kinds.sort_by(|a, b| b.1.cmp(a.1));
    let ks: Vec<String> = kinds.iter().map(|(k, v)| format!("{k} {v}")).collect();
    println!(
        "| all | ported | {} | {} | {} |",
        total.blocks,
        total.unsafe_fns,
        ks.join(", ")
    );
    if files_flag {
        per_file.sort_by(|a, b| b.1.blocks.cmp(&a.1.blocks));
        println!();
        for (f, n) in per_file {
            println!("{:5} {:4} {f}", n.blocks, n.unsafe_fns);
        }
    }
    Ok(())
}

/// The lines of a glue file that are not lean-obj macro invocations (or comments, attributes and
/// `pub mod` lines): (line, why).
fn glue_violations(text: &str) -> Vec<(usize, &'static str)> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    for (i, line) in text.lines().enumerate() {
        let t = line.trim();
        let code = t.split("//").next().unwrap_or("").trim();
        if depth == 0 {
            let ok = code.is_empty()
                || code.starts_with("#![")
                || code == "#[cfg(not(slean_non_default_abi))]"
                || code == "#[cfg(slean_non_default_abi)]"
                || (code.starts_with("pub mod ") && code.ends_with(';'))
                || code.starts_with("lean_obj::import!")
                || code.starts_with("lean_obj::global!")
                || code.starts_with("lean_obj::export!")
                || code.starts_with("lean_obj::trampoline!")
                || code.starts_with("slean_version::lean_glue_non_default_abi_mods!")
                || code.starts_with("slean_version::lean_calls_non_default_abi_mods!");
            if !ok {
                out.push((i + 1, "not a macro invocation"));
            }
        } else if code
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|w| w == "unsafe")
        {
            out.push((i + 1, "unsafe inside a glue file"));
        }
        for c in code.chars() {
            match c {
                '{' => depth += 1,
                '}' => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::glue_violations;

    /// spec 003 FR3: glue files hold lean-obj macro invocations only.
    #[test]
    fn glue_files_hold_macro_invocations_only() {
        let ok = "// generated\n//! doc\n\nlean_obj::import! {\n    /// d\n    pub fn f(a: lean_obj::Obj) -> lean_obj::Obj = \"l_f\";\n}\n";
        assert!(glue_violations(ok).is_empty());
        let bad = "pub fn g() {}\nlean_obj::global! {\n    unsafe { x }\n}\n";
        assert_eq!(
            glue_violations(bad).iter().map(|v| v.0).collect::<Vec<_>>(),
            [1, 3]
        );
    }
}
