//! `cargo xtask unsafe-report [--files] [--json] [--check] [CRATE...]`: the `unsafe` code of the porting
//! crates (the subsystem crates by default), per crate and per kind of operation,
//! for the memory-safety work: every `unsafe { }` block and `unsafe fn`, each block classified
//! by what it does (raw field access, reference counts, handles from or to raw pointers, calls
//! of compiled Lean, building objects, closures, state cells, globals, runtime/IO). Generated
//! code (`src/gen/`) and the first attempt's files (`src/legacy/`) are counted apart.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The porting crates.
const PORTING_CRATES: &[&str] = &["slean-lean", "slean-lake", "slean-oracle"];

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

/// Tier-1 crates (SAFETY.md, spec 003 FR2): the only crates that may hold `unsafe` code, every
/// block under a `SAFETY:` comment (or its function's `# Safety` contract). Their counts are
/// reported, not capped (spec 003 DEC-7); a crate joins this list by review.
pub(crate) const TIER1: &[&str] = &[
    // The NbE kernel's arenas (`nbe::arena`, its only unsafe): the unchecked reads of its value,
    // memo and environment arenas, whose ids only the arenas make (its zeroed tables are
    // slean-term's, its huge-page allocator slean-rt-core's).
    "slean-kernel",
    // The term store: chunked arrays and their zeroed pointer tables, expression rows read in
    // place (spec 003 FR14), the bulk load's writes behind `BulkWriter` and `Held` (spec 014 FR8,
    // FR21), and zeroed atomic tables (`zeroed_atomics`: the kernel's constant orders).
    "slean-term",
    // The object core: handles and checked access, external objects, Rust closures, thunks,
    // `Obj::make_mut`, the executable's symbol tables (SAFETY.md tier 1).
    "lean-obj",
    // CaDiCaL in process for bv_decide (spec 028 FR5): the solver's C++ API and libc's memory
    // streams.
    "slean-cadical",
    // The runtime export!'s generated glue calls and static Lean objects in Rust memory.
    "slean-leanobj",
    // The raw recording readers (command fingerprints).
    "slean-record",
    // Memory whose bytes are made when they're first read (spec 017 FR83): its mapping, the file in memory below it.
    "slean-pages",
    // Files' leases and mappings, Windows region mapping, and the NDJSON
    // reader's SSE4.1 number reads (`digits`, spec 014 FR11).
    "slean-olean",
    // The IR interpreter's and JIT's object handling and native calls, Windows unwind tables.
    "slean-ir",
    // slean-ir's C entry points and `Lean.Dynlib`'s loading (spec 004 FR36).
    "slean-ir-capi",
    // The runtime core: object layouts, the allocator (and the huge-page allocator of the plain
    // builds, `HugePageAlloc`), tasks, IO, the lean.h mirrors, libuv, Win32 FFI (SAFETY.md tier 1).
    "slean-rt-core",
    // What only the system can say, as plain numbers, below slean-base (spec 010 FR65, FR21).
    "slean-os",
    // The .olean reader, writer, import maps and compactor (region mapping, object layouts).
    "slean-olean-abi",
    // The tools of a Windows toolchain, which start its `lean.exe` (spec 035 FR38): Win32's process,
    // console and job calls.
    "slean-start",
];

/// Tier-3 crates: their lib.rs (a bin-only crate's main.rs) MUST say `#![forbid(unsafe_code)]`
/// (spec 003 FR1).
pub(crate) const FORBID: &[&str] = &[
    // spec 016: what #[lean_export]'s macro and xtask share (parsing, mangling, the port
    // block an attribute stands for): no unsafe code.
    "lean-abi",
    // The `slean` binary (Dec 15, vjeux's unsafe cleanup): its global allocator is slean-rt's, its
    // library setup entry a lean-obj-macros `#[c_entry]`.
    "slean-cli",
    // The same as a shared library, where that is a build of its own (spec 035 FR10).
    "slean-shared",
    // perf-jit: environment variables, cache directories and the per-user secret (spec 007).
    "slean-base",
    // The shared hash functions (Lean's mixHash and String.hash, FNV-1a): a leaf crate.
    // Step 3: the native Meta engines (isDefEq, SynthInstance, DiscrTree) on the kernel's arena.
    "slean-meta-arena",
    // The table of an import's copies of functions (spec 017 FR101).
    "slean-tables",
    // The published register allocator as it is, shown to whoever compiles (spec 048 FR11).
    "regalloc2",
    // perf-kernel: the slean pack, the pointer-free storage format (spec 017 DEC-9): every
    // reference checked where it is read, no unsafe code.
    "slean-pack",
    // olean/db: the lean4export NDJSON codec and reader (Dec 15: its bulk expression writes go
    // through slean-term's `BulkWriter` and `Held`).
    // Init and Std in Rust (spec 002 FR29): ported code, on lean-types.
    "slean-init",
    // perf-db: the CDN fetcher and the bootstrapper (spec 035).
    "slean-install",
    "slean-lean",
    // What of a file stays below an edit, over slean-lean's elaborator (spec 043).
    "slean-reuse",
    "lean-types",
    "slean-rt",
    "slean-oracle",
    "slean-sat",
    "slean-sat-lean",
    "slean-driver",
    // Dec 15 (vjeux, through the coordinator): its last block, the thread stack-bounds read of the
    // kernel's stack check, is slean-rt-core's `init::current_thread_stack_low`, and the runtime's
    // heartbeat-reset hook a registered function instead of an exported symbol.
    "slean-kernel-lean",
    // spec 003 DEC-4: no hand-written unsafe, forbid(unsafe_code) already in their lib.rs
    "slean-lake",
    // spec 003 DEC-4 (Dec 12): every crate is on a list. These already said
    // forbid(unsafe_code) (now checked), and slean-panic, slean-rt-macros and lean-obj-macros do now
    // (the proc-macro crates' own code is safe; the `unsafe` in their expansions belongs to the crate
    // they expand in).
    // Lean's constructor layout for #[lean_struct]/#[lean_enum] (spec 016): arithmetic only.
    "lean-obj-macros",
    "slean-leanexport",
    // Lake's module archive tool (leangz v0.1.22-pre2's port): files read whole, not memory-mapped.
    "slean-rt-static",
    // perf-sat: the adversarial suites of the untrusted-input readers (spec 003 FR18).
    "slean-fuzz",
    // oracle: what tests need beside the tree (spec 004 FR71): paths and processes only.
    "slean-test-env",
    // Lean's frontend, its tools and the C++ functions ported (Dec 19, vjeux through the
    // coordinator): the shell's C entry is slean-rt's `startup::lean_main_args`.
    "slean-frontend",
];

/// Tier-2 glue crates: files of lean-obj macro invocations only (spec 003), or of what lean-abi writes from slean-lean's
/// `#[lean_export]` attributes, as the macro does (spec 016 FR19).
pub(crate) const GLUE: &[&str] = &["lean-glue", "slean-lean-capi"];

/// The crate roots of `crate_dir` that must say `#![forbid(unsafe_code)]`: `src/lib.rs`, and the
/// binaries' roots (`src/main.rs` and `src/bin/*.rs`, unless the manifest says `autobins = false`,
/// and the `path` of each `[[bin]]`).
fn crate_roots(crate_dir: &Path) -> Vec<PathBuf> {
    let src = crate_dir.join("src");
    let manifest = std::fs::read_to_string(crate_dir.join("Cargo.toml")).unwrap_or_default();
    let mut roots = Vec::new();
    if src.join("lib.rs").exists() {
        roots.push(src.join("lib.rs"));
    }
    if !manifest.lines().any(|l| l.trim() == "autobins = false") {
        if src.join("main.rs").exists() {
            roots.push(src.join("main.rs"));
        }
        let mut bins = Vec::new();
        if let Ok(rd) = std::fs::read_dir(src.join("bin")) {
            for e in rd.flatten() {
                if e.path().extension().is_some_and(|x| x == "rs") {
                    bins.push(e.path());
                }
            }
        }
        bins.sort();
        roots.extend(bins);
    }
    for l in manifest.lines() {
        if let Some(p) = l.trim().strip_prefix("path = \"") {
            let p = crate_dir.join(p.trim_end_matches('"'));
            if p.starts_with(&src)
                && !roots.contains(&p)
                && p.extension().is_some_and(|x| x == "rs")
            {
                roots.push(p);
            }
        }
    }
    roots
}

/// spec 003 FR1: the crates (directory names under crates/) on none of the lists, or on more
/// than one: each crate is tier 1 (TIER1), tier 3 (FORBID) or glue (GLUE), so that a new crate
/// cannot skip the forbid check.
fn unlisted<'a>(crates: &[&'a str]) -> Vec<(&'a str, usize)> {
    crates
        .iter()
        .map(|&c| {
            let n = TIER1.iter().filter(|t| **t == c).count()
                + FORBID.iter().filter(|t| **t == c).count()
                + GLUE.iter().filter(|t| **t == c).count();
            (c, n)
        })
        .filter(|&(_, n)| n != 1)
        .collect()
}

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

/// The crates SAFETY.md's tier-1 list names (the first backticked word of each row between its
/// `tier1-crates` markers), or `None` when the markers are missing.
fn tier1_doc_crates(doc: &str) -> Option<Vec<String>> {
    let begin = doc.find("<!-- tier1-crates:begin -->")?;
    let end = begin + doc[begin..].find("<!-- tier1-crates:end -->")?;
    Some(
        doc[begin..end]
            .lines()
            .filter_map(|l| l.trim().strip_prefix("| `"))
            .filter_map(|l| l.split('`').next())
            .map(str::to_string)
            .collect(),
    )
}

/// What SAFETY.md's tier-1 list gets wrong about `tier1` (spec 003 FR2): a crate missing from
/// it, or one it names that is not tier 1.
fn tier1_doc_errors(doc: &str, tier1: &[&str]) -> Vec<String> {
    let Some(listed) = tier1_doc_crates(doc) else {
        return vec!["SAFETY.md: no tier-1 crate list (its tier1-crates markers)".to_string()];
    };
    let mut errors = Vec::new();
    for &c in tier1 {
        if !listed.iter().any(|l| l == c) {
            errors.push(format!(
                "SAFETY.md: tier-1 crate {c} (TIER1) is missing from its tier-1 crate list"
            ));
        }
    }
    for l in &listed {
        if !tier1.contains(&l.as_str()) {
            errors.push(format!(
                "SAFETY.md: its tier-1 crate list names {l}, which is not tier 1 (TIER1 in xtask/src/unsafe_report.rs)"
            ));
        }
    }
    errors
}

#[cfg(test)]
mod tier1_doc_tests {
    use super::*;

    /// spec 003 FR2: SAFETY.md's tier-1 crate list names exactly the tier-1 crates, so that the
    /// documented safety claim matches the code: a crate missing from either side is an error,
    /// and the repository's own SAFETY.md passes.
    #[test]
    fn safety_md_lists_exactly_the_tier1_crates() {
        let doc = "x\n<!-- tier1-crates:begin -->\n| Crate | What |\n|---|---|\n| `a` | one |\n| `b` | two |\n<!-- tier1-crates:end -->\n";
        assert!(tier1_doc_errors(doc, &["a", "b"]).is_empty());
        let e = tier1_doc_errors(doc, &["a"]);
        assert!(e.len() == 1 && e[0].contains("names b"), "{e:?}");
        let e = tier1_doc_errors(doc, &["a", "b", "c"]);
        assert!(e.len() == 1 && e[0].contains("tier-1 crate c"), "{e:?}");
        assert_eq!(tier1_doc_errors("no list", &[]).len(), 1);
        let ours =
            std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../SAFETY.md")).unwrap();
        assert_eq!(tier1_doc_errors(&ours, TIER1), Vec::<String>::new());
    }
}

/// `--check`: every `unsafe` block of a tier-1 crate documented, SAFETY.md's tier-1 list exact,
/// every other crate forbidding unsafe code (or glue).
fn check_tier1() -> Result<(), String> {
    let mut errors = Vec::new();
    // SAFETY.md's list of tier-1 crates names exactly TIER1's crates (the safety claim matches
    // the code).
    let doc = std::fs::read_to_string("SAFETY.md").map_err(|e| format!("SAFETY.md: {e}"))?;
    errors.extend(tier1_doc_errors(&doc, TIER1));
    for &c in TIER1 {
        let mut files = Vec::new();
        rust_files(
            &crate::util::crate_dir(std::path::Path::new("."), c).join("src"),
            &mut files,
        );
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
        println!("{c}: {blocks} unsafe blocks");
    }
    for c in FORBID {
        let roots = crate_roots(&crate::util::crate_dir(std::path::Path::new("."), c));
        if roots.is_empty() {
            errors.push(format!("crates/{c}: a tier-3 crate with no crate root"));
        }
        for root in roots {
            let text =
                std::fs::read_to_string(&root).map_err(|e| format!("{}: {e}", root.display()))?;
            if !text.lines().any(|l| l.trim() == "#![forbid(unsafe_code)]") {
                errors.push(format!(
                    "{}: a tier-3 crate must say #![forbid(unsafe_code)]",
                    root.display()
                ));
            }
        }
    }
    let mut dirs: Vec<String> = crate::util::read_crate_dirs(std::path::Path::new("."))
        .map_err(|e| format!("crates: {e}"))?
        .flatten()
        .filter(|e| e.path().join("Cargo.toml").exists())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    dirs.sort();
    let names: Vec<&str> = dirs.iter().map(|s| s.as_str()).collect();
    for (c, n) in unlisted(&names) {
        errors.push(if n == 0 {
            format!(
                "crates/{c}: on no list of xtask/src/unsafe_report.rs: a crate without unsafe code goes on FORBID with #![forbid(unsafe_code)] (spec 003 FR1)"
            )
        } else {
            format!("crates/{c}: on {n} lists of xtask/src/unsafe_report.rs (one only)")
        });
    }
    for c in GLUE {
        let mut files = Vec::new();
        rust_files(
            &crate::util::crate_dir(std::path::Path::new("."), c).join("src"),
            &mut files,
        );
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
    // spec 003 FR11: ported code catches Lean exceptions only through Lean's combinators.
    errors.extend(crate::catch_check::check(Path::new("."))?);
    // spec 003 FR21: manual Send/Sync implementations are listed, with why each may cross threads.
    errors.extend(crate::send_sync_check::check(Path::new("."))?);
    // spec 002 FR34: the ports hand on what they own.
    errors.extend(crate::handed_on::check(Path::new("."))?);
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
        rust_files(
            &crate::util::crate_dir(std::path::Path::new("."), c).join("src"),
            &mut files,
        );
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
                || (code.starts_with("pub mod ") && code.ends_with(';'))
                || code.starts_with("lean_obj::import!")
                || code.starts_with("lean_obj::global!")
                || code.starts_with("lean_obj::export!")
                || code.starts_with("lean_obj::trampoline!")
                || code == "include!(concat!(env!(\"OUT_DIR\"), \"/entries.rs\"));";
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
    use super::{crate_roots, glue_violations, unlisted};

    /// spec 003 FR1: every crate is on exactly one list, so a new crate cannot skip the forbid
    /// check.
    #[test]
    fn every_crate_is_on_one_list() {
        assert!(unlisted(&["lean-obj", "slean-lean", "lean-glue", "slean-olean-abi"]).is_empty());
        assert_eq!(unlisted(&["slean-new-crate"]), [("slean-new-crate", 0)]);
    }

    /// spec 003 FR1: a tier-3 crate's binaries are checked too, unless their `main.rs` is a module
    /// (`autobins = false`).
    #[test]
    fn crate_roots_include_binaries() {
        let dir = std::env::temp_dir().join(format!("unsafe-report-roots-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src/bin")).unwrap();
        for f in [
            "src/lib.rs",
            "src/main.rs",
            "src/bin/tool.rs",
            "src/other.rs",
        ] {
            std::fs::write(dir.join(f), "").unwrap();
        }
        std::fs::write(
            dir.join("Cargo.toml"),
            "[package]\nname = \"x\"\n\n[[bin]]\nname = \"y\"\npath = \"src/other.rs\"\n",
        )
        .unwrap();
        let rel = |v: Vec<std::path::PathBuf>| {
            v.iter()
                .map(|p| p.strip_prefix(&dir).unwrap().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            rel(crate_roots(&dir)),
            [
                "src/lib.rs",
                "src/main.rs",
                "src/bin/tool.rs",
                "src/other.rs"
            ]
        );
        std::fs::write(
            dir.join("Cargo.toml"),
            "[package]\nname = \"x\"\nautobins = false\n",
        )
        .unwrap();
        assert_eq!(rel(crate_roots(&dir)), ["src/lib.rs"]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 003: glue files hold lean-obj macro invocations only.
    #[test]
    fn glue_files_hold_macro_invocations_only() {
        let ok = "// generated\n//! doc\n\nlean_obj::import! {\n    /// d\n    pub fn f(a: lean_obj::Obj) -> lean_obj::Obj = \"l_f\";\n}\n";
        assert!(glue_violations(ok).is_empty());
        let written =
            "#![allow(non_snake_case)]\n\ninclude!(concat!(env!(\"OUT_DIR\"), \"/entries.rs\"));\n";
        assert!(glue_violations(written).is_empty());
        assert_eq!(glue_violations("include!(\"mine.rs\");\n").len(), 1);
        let bad = "pub fn g() {}\nlean_obj::global! {\n    unsafe { x }\n}\n";
        assert_eq!(
            glue_violations(bad).iter().map(|v| v.0).collect::<Vec<_>>(),
            [1, 3]
        );
    }
}
