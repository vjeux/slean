//! Development tasks: `cargo xtask <task>`. All slean tooling lives here, in Rust.

mod abi;
mod abi_gen;
mod alike;
mod alloc_stress;
mod any_cpu;
mod aot_bench;
mod border_check;
mod builtin_attr_check;
mod builtin_attrs;
mod byname;
mod c_calls;
mod c_functions;
mod c_math;
mod c_scan;
mod canary;
mod catch_check;
mod cdn;
mod cdn_consumer_check;
mod checker_fuzz;
mod checks;
mod commands_check;
mod commits;
mod compiler_diff;
mod concurrency_check;
mod const_check;
mod const_emit;
mod core_modules;
mod core_selftest;
mod corpus;
mod costs;
mod coverage;
mod cycle;
mod damage_check;
mod dead_code;
mod decide_runs;
mod determinism;
mod dev_core;
mod edit_plans;
mod edit_replay;
mod elab_prof;
mod elab_smoke;
mod elsewhere;
mod elsewhere_lines;
mod env_check;
mod errors_alone;
mod every_platform;
mod export_diff;
mod export_fuzz;
mod externs;
mod git;
mod global_state;
mod glue_symbols;
mod grammar_gen;
mod grammar_gen_init;
mod grammar_gen_pp;
mod handed_on;
mod ide_smoke;
mod import_doors;
mod import_plans;
mod incr_check;
mod incr_lake;
mod ir_fuzz;
mod ir_ownership;
mod ir_skeleton;
mod journal_check;
mod kbench;
mod kernel_fuzz;
mod kernel_rules;
mod kit;
mod lake_archive_check;
mod lake_catalog_check;
mod lake_cdn_check;
mod lake_custom_check;
mod lake_plan_check;
mod lake_plan_fuzz;
mod lake_precompile_c;
mod lake_precompile_check;
#[cfg(target_os = "linux")]
mod lake_precompile_libraries;
mod lake_precompile_packages;
mod lake_precompile_plugin;
mod lake_precompile_turns;
mod lake_ram_check;
mod lake_repeats;
mod lake_slean_check;
mod lake_smoke;
mod lake_tests;
mod lake_upgrade;
mod land;
mod lcnf;
mod lean_export;
mod lean_scan;
mod lean_src;
mod lean_types_check;
mod lean_types_derives;
mod library_src;
mod limits;
mod lints;
mod lossy_check;
mod lowering_diff;
mod lsp_diff;
mod lsp_replay;
mod lsp_wait;
mod mac_doors;
mod macho;
mod mathlib_edits;
mod merge_lines;
mod module_ab;
mod module_init;
mod moved_numbers;
mod mutant_fuzz;
mod new_toolchain;
mod older_c;
mod one_answer;
mod op_bench;
mod oracle;
mod orders;
mod other_systems;
mod own_files;
mod owners;
mod pack;
mod pack_package;
mod pack_stats;
mod pack_toolchain;
mod panic_positions;
mod pantograph;
#[cfg(test)]
mod pap_check;
mod parallel_places;
mod perf;
mod perf_tests;
mod platform;
mod port_drift;
mod prepush;
mod proof_cache_check;
mod proof_check;
mod rebuilds;
mod record_report;
mod registers;
mod relay;
mod release;
mod release_cut;
mod release_gate;
mod release_server;
mod release_src;
mod release_user;
mod repl_diff;
mod repl_serve_mem;
mod rt;
mod rt_names;
mod same_but_release;
mod scoreboard;
mod send_sync_check;
mod session_stress;
mod shared_lib;
mod skip_cases;
mod skip_plans;
mod skip_replay;
mod slean_check;
mod slean_format;
mod small_modules;
mod soundness_corpus;
mod soundness_packages;
mod specs;
mod stage5_ratchet;
mod stale_code_check;
mod stale_native;
mod startup;
mod stdlib;
mod stock_exports;
mod stock_lean;
mod stock_names;
mod symbols;
mod sync_engines;
mod systems;
mod tactic_prof;
mod tcb;
mod terms_check;
mod training;
mod undone;
mod unsafe_report;
mod upstream_audit;
mod util;
mod whole_library;
mod whole_mathlib;
mod win_dll;

/// Each task's own usage text, concatenated: a list rather than a format string with one
/// placeholder per task, so that tasks added concurrently cannot leave the two out of step.
const EXTERNS_USAGE: &str =
    "  externs --lean-src <lean4 checkout> [--lean-lib DIR] [--out FILE] [--check]
      Regenerate ports/slean-frontend/EXTERNS.md: every C/C++ function Lean's Lean code
      relies on, with its owner track. --lean-lib defaults to the checkout's
      build/release/stage1/lib/lean.
";

fn usage() -> String {
    let tasks = [
        lean_src::USAGE,
        stock_names::USAGE,
        c_functions::USAGE,
        compiler_diff::USAGE,
        export_diff::USAGE,
        stdlib::USAGE,
        stock_exports::USAGE,
        EXTERNS_USAGE,
        oracle::USAGE,
        corpus::USAGE,
        perf::USAGE,
        lean_export::VERIFY_USAGE,
        prepush::USAGE,
        checks::USAGE,
        checks::reds::USAGE,
        land::USAGE,
        tcb::USAGE,
        core_selftest::USAGE,
        proof_cache_check::USAGE,
        determinism::USAGE,
        other_systems::USAGE,
        stage5_ratchet::USAGE,
        undone::USAGE,
        same_but_release::USAGE,
        merge_lines::USAGE,
        release::USAGE,
        release_cut::USAGE,
        every_platform::USAGE,
        elsewhere::USAGE,
        elsewhere_lines::USAGE,
        orders::USAGE,
        release_gate::USAGE,
        cdn::USAGE,
        pack::USAGE,
        pack_package::USAGE,
        pack_stats::USAGE,
        slean_format::USAGE,
        pack_toolchain::PACK_TOOLCHAIN_USAGE,
        upstream_audit::USAGE,
        port_drift::USAGE,
        const_check::USAGE,
        startup::USAGE,
        border_check::USAGE,
        damage_check::USAGE,
        byname::USAGE,
        one_answer::USAGE,
        core_modules::USAGE,
        perf_tests::USAGE,
        global_state::USAGE,
        lints::USAGE,
        lake_archive_check::USAGE,
        grammar_gen::USAGE,
        lake_custom_check::USAGE,
        lowering_diff::USAGE,
        lsp_replay::USAGE,
        edit_plans::USAGE,
        lsp_diff::USAGE,
        mutant_fuzz::USAGE,
        incr_check::USAGE,
        moved_numbers::USAGE,
        commands_check::USAGE,
        journal_check::USAGE,
        ide_smoke::USAGE,
        module_ab::USAGE,
        alike::USAGE,
        lsp_replay::OPEN_USAGE,
        lsp_wait::USAGE,
        record_report::USAGE,
        pantograph::USAGE,
        cdn_consumer_check::USAGE,
        lake_cdn_check::USAGE,
        lake_slean_check::USAGE,
        stale_code_check::USAGE,
        own_files::USAGE,
        new_toolchain::USAGE,
        terms_check::USAGE,
        stale_native::USAGE,
        mathlib_edits::USAGE,
        import_doors::USAGE,
        skip_replay::USAGE,
        skip_cases::USAGE,
        skip_plans::USAGE,
        small_modules::USAGE,
        whole_mathlib::USAGE,
        lake_tests::USAGE,
        errors_alone::USAGE,
        lake_smoke::USAGE,
        session_stress::USAGE,
        lake_plan_check::USAGE,
        lake_catalog_check::USAGE,
        lake_precompile_check::USAGE,
        lake_repeats::USAGE,
        lake_upgrade::USAGE,
        import_plans::USAGE,
        lake_ram_check::USAGE,
        coverage::USAGE,
        cycle::USAGE,
        dead_code::USAGE,
        alloc_stress::USAGE,
        proof_check::USAGE,
        elab_smoke::USAGE,
        specs::USAGE,
        sync_engines::USAGE,
        slean_check::USAGE,
        repl_diff::USAGE,
        abi_gen::USAGE,
        kbench::USAGE,
        kbench::BUILD_USAGE,
        elab_prof::USAGE,
        tactic_prof::USAGE,
        rt::USAGE,
        rt::BENCH_USAGE,
        aot_bench::USAGE,
        op_bench::USAGE,
        parallel_places::USAGE,
    ];
    format!(
        "usage: cargo xtask <task> [args]\n\ntasks:\n{}",
        tasks
            .iter()
            .map(|t| format!("{}\n", t.trim_end_matches('\n')))
            .collect::<String>()
    )
}

/// spec 004 FR73: the tasks that push or run suites: a flag their usage does not
/// name stops them before they do anything.
const ACTING: &[&str] = &[
    "aot-bench",
    "op-bench",
    "core-modules",
    "coverage",
    "full-check",
    "incr-check",
    "lake-smoke",
    "land",
    "mathlib-edit-check",
    "skip-replay",
    "skip-cases",
    "skip-plans",
    "import-doors",
    "small-modules-over-mathlib",
    "whole-mathlib",
    "module-ab",
    "moved-numbers",
    "commands-check",
    "journal-check",
    "alike",
    "parallel-places",
    "pre-push",
    "undone",
    "session-stress",
    "stage5-ratchet",
];

/// The tasks whose parser (clap's) answers `--help` and refuses an unknown flag itself.
const CLAP: &[&str] = &["kbench", "oracle", "perf"];

/// spec 004 FR73: what `task` answers before it does anything: its usage to `--help` or `-h`, and an
/// error to a flag its usage does not name when it is one of [`ACTING`] (Dec 21: a task asked for
/// `--help` ran every suite). What follows a lone `--` is not the task's.
fn before(task: &str, args: &[String], usage: &str) -> Option<Result<String, String>> {
    if CLAP.contains(&task) {
        return None;
    }
    let own = || args.iter().take_while(|a| *a != "--");
    let section = section(usage, task);
    if own().any(|a| a == "--help" || a == "-h") {
        return Some(Ok(section.unwrap_or_else(|| usage.to_string())));
    }
    if !ACTING.contains(&task) {
        return None;
    }
    let section = section.unwrap_or_default();
    let known = |flag: &str| {
        section
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '-'))
            .any(|w| w == flag)
    };
    let unknown = own()
        .filter(|a| a.starts_with("--"))
        .map(|a| a.split('=').next().unwrap_or(a))
        .find(|f| !known(f))?;
    Some(Err(format!(
        "{task}: unknown flag {unknown}; nothing was run\nusage: cargo xtask <task> [args]\n{section}"
    )))
}

/// spec 004 FR71: an error where `task` compares slean with stock Lean and one of the ways to say where that
/// is, `LEAN_SYSROOT`, `--reference` or `--stock`, names slean's toolchain or another version's: asked before
/// the task does anything, so that none can forget it, or find it out after an hour. (Each task still asks for
/// itself where it looks for stock Lean, `slean_test_env::stock_toolchain`.)
fn wrong_stock(task: &str, args: &[String], sysroot: Option<std::path::PathBuf>) -> Option<String> {
    if !checks::compares(task) || args.iter().any(|a| a == "--allow-other-reference") {
        return None;
    }
    let mut given: Vec<std::path::PathBuf> = sysroot.into_iter().collect();
    let mut args = args.iter();
    while let Some(a) = args.next() {
        let (flag, value) = a
            .split_once('=')
            .map_or((a.as_str(), None), |(f, v)| (f, Some(v)));
        if matches!(flag, "--reference" | "--stock" | "--reference-toolchain") {
            let value = value.map(str::to_string).or_else(|| args.next().cloned());
            given.extend(value.map(std::path::PathBuf::from));
        }
    }
    // (a toolchain, or a program in its `bin`, or a link to one)
    let toolchain = |p: std::path::PathBuf| match p.canonicalize() {
        Ok(f) if !f.is_dir() => f
            .parent()
            .and_then(std::path::Path::parent)
            .map_or(p, std::path::Path::to_path_buf),
        _ => p,
    };
    let wrong = |p: std::path::PathBuf| slean_test_env::is_stock(&toolchain(p)).err();
    given.into_iter().find_map(wrong)
}

/// The tasks that read what they're given and nothing of a checkout. Git starts `merge-lines` in whichever worktree merges, by the path of one
/// worktree's `xtask`, which all of them have in their configuration (`merge_lines::register`); if it refused, the file would keep one side alone.
const OF_NO_CHECKOUT: &[&str] = &["merge-lines", "help"];

/// spec 004 FR90: an error where this `xtask` is started for `task` in another checkout than its own, `root`. It reads
/// the files of the one that it was built in, wherever it's started, so what it says of those would be taken for what
/// the ones around it are.
fn another_checkout(task: &str, here: &std::path::Path, root: &std::path::Path) -> Option<String> {
    if OF_NO_CHECKOUT.contains(&task) {
        return None;
    }
    let around = here
        .ancestors()
        .find(|d| d.join("xtask/src/main.rs").is_file())?;
    let real = |d: &std::path::Path| d.canonicalize().ok();
    (real(around) != real(root)).then(|| {
        format!(
            "this xtask was built in {} and checks that checkout; it's started in another one, {} (its own: `cargo xtask`)",
            root.display(),
            around.display()
        )
    })
}

/// `task`'s part of [`usage`]: the line that starts with its name and the deeper ones after it.
fn section(usage: &str, task: &str) -> Option<String> {
    let heads = |l: &str| l.starts_with("  ") && !l[2..].starts_with(' ');
    let mut lines = usage
        .lines()
        .skip_while(|l| !(heads(l) && l[2..].split([' ', '[']).next() == Some(task)));
    let mut out = format!("{}\n", lines.next()?);
    for l in lines.take_while(|l| !heads(l)) {
        out.push_str(l);
        out.push('\n');
    }
    Some(out)
}

fn main() {
    // spec 035 FR10: started as rustc's linker for the multi-call binary (`slean-cc`, a link to
    // this binary), it links the binary and slean's shared library.
    if shared_lib::invoked_as_wrapper() {
        shared_lib::wrapper_main();
    }
    // spec 035 FR42: started as the compiler, the linker or the archiver of a build for another platform.
    if let Some((tool, kit, platform)) = kit::started_as() {
        kit::tool_main(tool, &kit, platform);
    }
    // spec 004 FR74: started by cargo as the `rustdoc` of the crates' examples.
    tcb::if_started_as_rustdoc();
    // The oracle's exec helper (a child applying a stack limit or a private /etc/hosts before
    // running its program): first, while this process has one thread.
    slean_oracle::process::exec_helper_if_requested();
    checks::no_cores();
    checks::few_open_files();
    // spec 016: the generators read an attributed crate's port list from its attributes.
    let mut args = std::env::args().skip(1);
    let task = args.next();
    let mut rest: Vec<String> = args.collect();
    // spec 004 FR99: what `main` is asked all the time isn't a commit's to wait for.
    let cycle = checks::is_of_the_cycle() || rest.iter().any(|a| a == "--cycle");
    rest.retain(|a| a != "--cycle");
    if let Some(answer) = task.as_deref().and_then(|t| before(t, &rest, &usage())) {
        match answer {
            Ok(text) => print!("{text}"),
            Err(e) => {
                eprintln!("error: {e}");
                std::process::exit(2);
            }
        }
        return;
    }
    let sysroot = std::env::var_os(slean_test_env::STOCK_AT).map(std::path::PathBuf::from);
    if let Some(e) = task.as_deref().and_then(|t| wrong_stock(t, &rest, sysroot)) {
        eprintln!("error: {e}; nothing was run");
        std::process::exit(2);
    }
    let big = |t: &str| checks::too_big(t, &rest).filter(|_| !cycle);
    if let Some(e) = task.as_deref().and_then(big) {
        eprintln!("error: {e}; nothing was run");
        std::process::exit(2);
    }
    let here = std::env::current_dir().unwrap_or_default();
    let other = |t: &str| another_checkout(t, &here, &util::repo_root());
    if let Some(e) = task.as_deref().and_then(other) {
        eprintln!("error: {e}; nothing was run");
        std::process::exit(2);
    }
    let args = rest.into_iter();
    let result = match task.as_deref() {
        None | Some("help" | "--help" | "-h") => {
            print!("{}", usage());
            Ok(())
        }
        Some("lean-src") => lean_src::run(args),
        Some("compiler-diff") => compiler_diff::run(args),
        Some("export-diff") => export_diff::run_cmd(args),
        Some("slean") => stdlib::build_slean(args),
        Some("externs") => externs::run(args),
        Some("oracle") => oracle::run(args),
        Some("corpus") => corpus::run(args),
        Some("perf") => perf::run(args),
        Some("canary") => canary::run(args),
        Some("pre-push") => prepush::run(args),
        Some("full-check") => checks::run(args),
        Some("reds") => checks::reds::run(args),
        Some("land") => land::run(args),
        Some("crate-tests") => tcb::crate_tests(args),
        Some("kernel-exports") => tcb::exports_cmd(args),
        Some("selftests") => core_selftest::run(args),
        Some("proof-cache-check") => proof_cache_check::run_cmd(args),
        Some("determinism") => determinism::run(args),
        Some("other-systems") => other_systems::run(args),
        Some("elsewhere") => elsewhere_lines::run(args),
        Some("undone") => undone::run(args),
        Some("same-but-release") => same_but_release::run(args),
        Some("merge-lines") => merge_lines::run(args),
        Some("upstream-audit") => upstream_audit::run(args),
        Some("stage5-ratchet") => stage5_ratchet::run(args),
        Some("startup") => startup::run(args),
        Some("border-check") => border_check::run(args),
        Some("damage-check") => damage_check::run_cmd(args),
        Some("byname-check") => byname::run(args),
        Some("stock-names") => stock_names::run(args),
        Some("c-functions") => c_functions::run(args),
        Some("perf-tests") => perf_tests::run(args),
        Some("env-check") => env_check::run(args),
        Some("errors-alone") => errors_alone::run(args),
        Some("concurrency-check") => concurrency_check::run(args),
        Some("lints") => lints::run(args),
        Some("lossy-check") => lossy_check::run(args),
        Some("import-doors") => import_doors::run_cmd(args),
        Some("one-answer") => one_answer::run(args),
        Some("lowering-diff") => lowering_diff::run(args),
        Some("global-state") => global_state::run(args),
        Some("core-modules") => core_modules::run(args),
        Some("lake-archive-check") => lake_archive_check::run(args),
        Some("grammar-gen") => grammar_gen::run(args),
        Some("lsp-replay") => lsp_replay::run_cmd(args),
        Some("edit-plans") => edit_plans::run_cmd(args),
        Some("lsp-diff") => lsp_diff::run_cmd(args),
        Some("mutant-fuzz") => mutant_fuzz::run_cmd(args),
        Some("incr-check") => incr_check::run_cmd(args),
        Some("moved-numbers") => moved_numbers::run_cmd(args),
        Some("commands-check") => commands_check::run_cmd(args),
        Some("journal-check") => journal_check::run_cmd(args),
        Some("module-ab") => module_ab::run_cmd(args),
        Some("alike") => alike::run_cmd(args),
        Some("lsp-open") => lsp_replay::open_cmd(args),
        Some("lsp-wait") => lsp_wait::run_cmd(args),
        Some("ide-smoke") => ide_smoke::run_cmd(args),
        Some("record-report") => record_report::run_cmd(args),
        Some("pantograph") => pantograph::run_cmd(args),
        Some("cdn-consumer-check") => cdn_consumer_check::run_cmd(args),
        Some("lake-cdn-check") => lake_cdn_check::run_cmd(args),
        Some("lake-custom-check") => lake_custom_check::run_cmd(args),
        Some("lake-plan-check") => lake_plan_check::run_cmd(args),
        Some("lake-catalog-check") => lake_catalog_check::run_cmd(args),
        Some("lake-precompile-check") => lake_precompile_check::run_cmd(args),
        Some("lake-repeats") => lake_repeats::run_cmd(args),
        Some("import-plans") => import_plans::run_cmd(args),
        Some("lake-upgrade") => lake_upgrade::run_cmd(args),
        Some("lake-ram-check") => lake_ram_check::run_cmd(args),
        Some("lake-slean-check") => lake_slean_check::run_cmd(args),
        Some("stale-code-check") => stale_code_check::run_cmd(args),
        Some("own-files-check") => own_files::run_cmd(args),
        Some("new-toolchain-check") => new_toolchain::run_cmd(args),
        Some("terms-check") => terms_check::run_cmd(args),
        Some("stale-native-check") => stale_native::run_cmd(args),
        Some("mathlib-edit-check") => mathlib_edits::run_cmd(args),
        Some("skip-replay") => skip_replay::run_cmd(args),
        Some("skip-cases") => skip_cases::run_cmd(args),
        Some("skip-plans") => skip_plans::run_cmd(args),
        Some("small-modules-over-mathlib") => small_modules::run_cmd(args),
        Some("whole-mathlib") => whole_mathlib::run_cmd(args),
        Some("lake-tests-check") => lake_tests::run_cmd(args),
        Some("lake-smoke") => lake_smoke::cli(args),
        Some("session-stress") => session_stress::run_cmd(args),
        Some("coverage") => coverage::run(args),
        Some("cycle") => cycle::run(args),
        Some("dead-code") => dead_code::run_cmd(args),
        Some("alloc-stress") => alloc_stress::run_cmd(args),
        Some("proof-check") => proof_check::run_cmd(args),
        Some("elab-smoke") => elab_smoke::run_cmd(args),
        Some("spec-check") => specs::run(args),
        Some("sync-engines") => sync_engines::run(args),
        Some("slean-check") => slean_check::run_cmd(args),
        Some("repl") => repl_diff::run_cmd(args),
        Some("abi-gen") => abi_gen::run(args),
        Some("abi-verify") => lean_export::verify_cmd(args),
        Some("unsafe-report") => unsafe_report::run(&args.collect::<Vec<_>>()),
        Some("panic-positions") => panic_positions::run(args),
        Some("builtin-attrs") => builtin_attr_check::run(args),
        Some("port-drift") => port_drift::run(args),
        Some("const-check") => const_check::run(args),
        Some("stock-exports") => stock_exports::run(args),
        Some("elab-prof") => elab_prof::run(args),
        Some("tactic-prof") => tactic_prof::run(args),
        Some("kbench") => kbench::run(args),
        Some("kbench-build") => kbench::build(args),
        Some("rt-tests") => rt::run(args),
        Some("rt-bench") => rt::bench(args),
        Some("aot-bench") => aot_bench::run(args),
        Some("op-bench") => op_bench::run(args),
        Some("parallel-places") => parallel_places::run(args),
        Some("release") => release::run(args),
        Some("cdn") => cdn::run(args),
        Some("pack-convert") => pack::convert(args),
        Some("pack-package") => pack_package::run(args),
        Some("pack-stats") => pack_stats::run(args),
        Some("slean-format-check") => slean_format::run(args),
        Some("slean-pack-toolchain") => pack_toolchain::pack_toolchain(args),
        Some(task) => Err(format!("unknown task: {task}\n\n{}", usage())),
    };
    if let Err(e) = result {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::{ACTING, another_checkout, before, section, usage};

    fn args(a: &[&str]) -> Vec<String> {
        a.iter().map(|x| x.to_string()).collect()
    }

    /// spec 004 FR90: an `xtask` started in another checkout than its own, or below it, is refused, by both paths; one that's
    /// started in its own, by a link to it, or outside of any isn't, and neither is a task that reads nothing of a checkout.
    #[test]
    fn an_xtask_of_another_checkout_is_refused() {
        let dir = std::env::temp_dir().join(format!("slean-two-checkouts-{}", std::process::id()));
        let [own, other] = ["own", "other"].map(|n| dir.join(n));
        for d in [&own, &other] {
            std::fs::create_dir_all(d.join("xtask/src")).unwrap();
            std::fs::create_dir_all(d.join("target/x")).unwrap();
            std::fs::write(d.join("xtask/src/main.rs"), "").unwrap();
        }
        let task = "spec-check";
        for here in [other.clone(), other.join("target/x")] {
            let e = another_checkout(task, &here, &own).unwrap();
            assert!(e.contains(&own.display().to_string()), "{e}");
            assert!(e.contains(&other.display().to_string()), "{e}");
            assert_eq!(another_checkout("merge-lines", &here, &own), None);
        }
        for here in [own.clone(), own.join("target/x"), dir.clone()] {
            assert_eq!(another_checkout(task, &here, &own), None);
        }
        // (one that was built in a directory that's gone since)
        assert!(another_checkout(task, &own, &dir.join("gone")).is_some());
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&own, dir.join("link")).unwrap();
            assert_eq!(another_checkout(task, &dir.join("link"), &own), None);
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 004 FR73: `--help` prints a task's own usage, whatever stands beside it, and a flag the
    /// usage of a task that pushes or runs suites does not name (a known flag's prefix too) is
    /// refused, both before the task runs; the flags the tools give each other pass, and so does what
    /// follows a lone `--` (positive controls).
    #[test]
    fn asking_for_help_or_an_unknown_flag_runs_nothing() {
        let usage = usage();
        for task in ACTING {
            for help in ["--help", "-h"] {
                let text = before(task, &args(&["--no-such-flag", help]), &usage);
                let text = text.unwrap().unwrap();
                assert!(text.starts_with(&format!("  {task}")), "{task}: {text}");
            }
            let e = before(task, &args(&["--no-such-flag=1"]), &usage);
            let e = e.unwrap().unwrap_err();
            assert!(
                e.contains("unknown flag --no-such-flag; nothing was run"),
                "{task}: {e}"
            );
            assert_eq!(before(task, &[], &usage), None, "{task}");
            assert_eq!(before(task, &args(&["--", "--x"]), &usage), None, "{task}");
        }
        assert!(
            before("pre-push", &args(&["--no-fet"]), &usage)
                .unwrap()
                .is_err()
        );
        for (task, known) in [
            ("pre-push", &["--no-fetch", "--base", "x", "--tests"][..]),
            ("full-check", &["--release", "--only", "a", "--again"]),
            ("full-check", &["--landing", "--part", "1/2"]),
            ("land", &["--branch", "lean-4.0.0", "--checked", "a"]),
            ("session-stress", &["--tsan"]),
        ] {
            assert_eq!(before(task, &args(known), &usage), None, "{task}");
        }
        let whole = before("env-check", &args(&["--help"]), &usage);
        assert!(whole.unwrap().unwrap().starts_with("usage: cargo xtask"));
        assert_eq!(before("oracle", &args(&["--help"]), &usage), None);
    }

    /// spec 004 FR71: every task that compares slean with stock Lean is refused another version's toolchain and
    /// slean's, whichever way it is named, before it does anything; a tool and `spec-check`-like tasks with none
    /// named go on (positive control: the stock toolchain is taken).
    #[test]
    #[cfg(unix)]
    fn a_wrong_stock_lean_stops_every_check() {
        let dir = std::env::temp_dir().join(format!("slean-wrong-stock-{}", std::process::id()));
        let toolchain = |name: &str, version: &str| {
            let bin = dir.join(name).join("bin");
            std::fs::create_dir_all(&bin).unwrap();
            let commit = slean_base::lean_release::GITHASH;
            let text = format!(
                "#!/bin/sh\ncase $1 in --version) echo \"Lean (version {version}, x, commit {commit}, Release)\";; --print-prefix) dirname $(dirname $0);; *) echo 'Unknown command line option' >&2; exit 1;; esac\n"
            );
            slean_test_env::script(&bin.join("lean"), &text);
            dir.join(name)
        };
        let (own, other) = (
            toolchain("own", slean_base::lean_release::VERSION),
            toolchain("other", "4.1.0"),
        );
        let program = |d: &std::path::Path| d.join("bin/lean").display().to_string();
        let ways = |d: &std::path::Path| {
            let of = |flag: &str, value: String| (vec![flag.to_string(), value], None);
            [
                (vec![], Some(d.to_path_buf())),
                of("--reference", program(d)),
                of("--stock", d.display().to_string()),
                (vec![format!("--reference={}", program(d))], None),
            ]
        };
        let mut asked = 0;
        for (row, runs) in super::checks::TABLE {
            let task = row.split(' ').next().unwrap();
            if !super::checks::compares(task) {
                assert!(
                    matches!(runs, super::checks::Runs::Tool) || task == "slean",
                    "{row}"
                );
                continue;
            }
            asked += 1;
            for (args, sysroot) in ways(&other) {
                let e = super::wrong_stock(task, &args, sysroot).unwrap_or_default();
                assert!(e.contains("4.1.0"), "{task} {args:?}: {e}");
            }
            for (args, sysroot) in ways(&own) {
                assert_eq!(
                    super::wrong_stock(task, &args, sysroot),
                    None,
                    "{task} {args:?}"
                );
            }
        }
        assert!(asked > 60, "{asked} rows");
        let any = ["--allow-other-reference".to_string()];
        assert_eq!(
            super::wrong_stock("oracle", &any, Some(other.clone())),
            None
        );
        assert_eq!(super::wrong_stock("land", &[], Some(other)), None);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 004 FR73: each task that pushes or runs suites has a usage saying what it does.
    #[test]
    fn every_acting_task_has_a_usage() {
        let usage = usage();
        for task in ACTING {
            let lines = section(&usage, task).map_or(0, |s| s.lines().count());
            assert!(lines > 1, "{task}: {lines} line(s) of usage");
        }
        assert_eq!(section(&usage, "no-such-task"), None);
    }
}
