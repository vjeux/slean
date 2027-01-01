//! spec 043 FR3: every function Lean code can call in `IO` either tells that it reaches outside Lean
//! ([`slean_rt_core::observe`]) or is listed here as one that does not, with the reason. A function
//! that does neither makes a command that calls it look as if it depended on its text and imports
//! alone, and the language server gives it back after an edit where Lean runs it again.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// The `extern`s in `IO` of Lean's library that reach nothing outside Lean: why, and their C names
/// (`*` at the end: every name with that prefix).
const NOT_OUTSIDE: &[(&str, &[&str])] = &[
    (
        "tasks and promises; what is done to another command's is told as of a cell (slean_rt_core::cell_reads)",
        &[
            "lean_io_as_task",
            "lean_io_map_task",
            "lean_io_bind_task",
            "lean_io_wait",
            "lean_io_wait_any",
            "lean_io_cancel",
            "lean_io_check_canceled",
            "lean_io_get_task_state",
            "lean_io_promise_new",
            "lean_io_promise_resolve",
        ],
    ),
    ("references", &["lean_st_*"]),
    (
        "locks, told as of a cell",
        &[
            "lean_io_basemutex_*",
            "lean_io_condvar_*",
            "lean_io_baserecmutex_*",
            "lean_io_basesharedmutex_*",
        ],
    ),
    (
        "the thread's standard streams, objects a command's run sets and puts back; the process's own \
         are written through their handles, which tell",
        &[
            "lean_get_stdin",
            "lean_get_stdout",
            "lean_get_stderr",
            "lean_get_set_*",
        ],
    ),
    (
        "the thread's count of its allocations",
        &["lean_io_get_num_heartbeats", "lean_io_set_heartbeats"],
    ),
    (
        "whether the process is starting: false by the first command",
        &["lean_io_initializing"],
    ),
    (
        "marks on an object, and its life (one that's made persistent is told of: it looks like an imported one then)",
        &[
            "lean_runtime_mark_multi_threaded",
            "lean_runtime_hold",
            "lean_runtime_forget",
            "lean_compacted_region_free",
        ],
    ),
    (
        "CaDiCaL's solver, an object, told as of a cell; what would print is compiled out",
        &["lean_cadical_solver_*"],
    ),
    (
        "slean has no LLVM: these fail",
        &["lean_llvm_*", "llvm_*", "lean_init_llvm", "lean_emit_llvm"],
    ),
    (
        "the end of the process",
        &["lean_io_exit", "lean_io_force_exit"],
    ),
    (
        "the environment, whose reads slean-record records",
        &[
            "lean_add_decl",
            "lean_elab_add_decl",
            "lean_update_env_attributes",
            "lean_get_num_attributes",
            "lean_run_init_attrs",
        ],
    ),
    (
        "Lean code, whose own calls tell",
        &["lean_eval_main", "lean_run_init", "lean_run_mod_init_core"],
    ),
    (
        "does nothing",
        &["lean_internal_enable_debug", "lean_mark_non_native_module"],
    ),
    (
        "comparisons of two expressions, by a budget of steps",
        &["lean_expr_equal_budgeted", "lean_expr_eqv_budgeted"],
    ),
    (
        "a new table, an object",
        &["lean_imported_consts_cache_new"],
    ),
    (
        "a copy of an object, of new ones that are looked through as any others",
        &["lean_runtime_deep_copy"],
    ),
];

fn files(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap().flatten() {
        let p = e.path();
        if p.is_dir() {
            files(&p, ext, out);
        } else if p.extension().is_some_and(|x| x == ext) {
            out.push(p);
        }
    }
}

/// The C names of the `extern` declarations of the Lean source `text` whose type is in `IO`.
fn io_externs(text: &str) -> Vec<String> {
    let mut out = vec![];
    for (at, _) in text.match_indices("extern \"") {
        let line = text[..at].rfind('\n').map_or(0, |i| i + 1);
        let rest = &text[at + "extern \"".len()..];
        let Some(symbol) = rest.split('"').next() else {
            continue;
        };
        if !text[line..at].contains("@[") {
            continue;
        }
        // The declaration: from the attribute's end to the next blank line, attribute or comment.
        let decl = rest.split_once(']').map_or("", |(_, d)| d);
        let end = ["\n\n", "\n@[", "\n/--"]
            .iter()
            .filter_map(|s| decl.find(s))
            .min()
            .unwrap_or(decl.len());
        let in_io = decl[..end]
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .any(|w| matches!(w, "IO" | "BaseIO" | "EIO" | "ST" | "EST"));
        if in_io {
            out.push(symbol.to_string());
        }
    }
    out
}

/// The C names of `symbols` whose Rust function in `text` tells an effect.
fn telling<'a>(text: &'a str, symbols: &BTreeSet<String>) -> Vec<&'a str> {
    ["fn ", "symbol = \""]
        .iter()
        .flat_map(|before| text.match_indices(before).map(|(at, s)| at + s.len()))
        .filter_map(|at| {
            let rest = &text[at..];
            let name = &rest[..rest.find(['(', '"', '<', ' '])?];
            if !symbols.contains(name) {
                return None;
            }
            let body = &rest[..rest.find("\n}\n").unwrap_or(rest.len())];
            // (these tell that the thread's own count was asked for, that a program made a task or asked if one had ended, and that it looks at what may be otherwise in a moment: nothing outside)
            let body = [
                "observe::counted()",
                "observe::races()",
                "observe::about_tasks()",
                "observe::reads(crate::observe::Reads::Ended)",
                "observe::looks_or_sleeps()",
            ]
            .iter()
            .fold(body.to_string(), |body, told| body.replace(told, ""));
            body.contains("observe::").then_some(name)
        })
        .collect()
}

#[test]
fn every_io_function_is_classified() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut lean = vec![];
    files(&root.join("stdlib/src"), "lean", &mut lean);
    let read = |p: &PathBuf| std::fs::read_to_string(p).unwrap();
    let symbols: BTreeSet<String> = lean.iter().flat_map(|p| io_externs(&read(p))).collect();
    // Positive controls: the parser finds Lean's.
    for known in ["lean_io_getenv", "lean_uv_os_getenv", "lean_io_wait"] {
        assert!(symbols.contains(known), "{known}");
    }
    assert!(symbols.len() > 300, "{}", symbols.len());
    let listed = |s: &str| {
        NOT_OUTSIDE.iter().any(|(_, names)| {
            names.iter().any(|n| match n.strip_suffix('*') {
                Some(prefix) => s.starts_with(prefix),
                None => s == *n,
            })
        })
    };
    let mut rust = vec![];
    for d in ["engines", "ports"] {
        files(&root.join(d), "rs", &mut rust);
    }
    let told: BTreeSet<String> = rust
        .iter()
        .filter(|p| !p.components().any(|c| c.as_os_str() == "tests"))
        .flat_map(|p| {
            let text = read(p);
            let names = telling(&text, &symbols);
            names.into_iter().map(String::from).collect::<Vec<_>>()
        })
        .collect();
    let unclassified: Vec<&String> = symbols
        .iter()
        .filter(|s| !listed(s) && !told.contains(*s))
        .collect();
    assert!(
        unclassified.is_empty(),
        "neither tells that it reaches outside Lean (slean_rt_core::observe::outside) nor is listed as \
         reaching nothing there: {unclassified:?}"
    );
    let both: Vec<&String> = symbols
        .iter()
        .filter(|s| listed(s) && told.contains(*s))
        .collect();
    assert!(
        both.is_empty(),
        "tells, and is listed as reaching nothing: {both:?}"
    );
}
