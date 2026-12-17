//! Development tasks: `cargo xtask <task>`. All slean tooling lives here, in Rust.

mod abi_gen;
mod batch_check;
mod bench_summary;
mod bootstrap;
mod builtin_attrs;
mod byname;
mod c_scan;
mod calls_usage;
mod cdn;
mod ci_watch;
mod closure_audit;
mod compiler_diff;
mod core_modules;
mod core_selftest;
mod corpus;
mod dead_code;
mod direct_calls;
mod direct_calls_classify;
mod direct_calls_unwrap;
mod downstream;
mod downstream_summary;
mod edit_replay;
mod elab_prof;
mod env_check;
mod export_diff;
mod externs;
mod fast_gate;
mod gen_check;
mod globals_gen;
mod grammar_gen;
mod grammar_gen_init;
mod grammar_gen_pp;
mod ide_mem;
mod ide_smoke;
mod images_aot_check;
mod import_drift;
mod ir;
mod kbench;
mod kimina;
mod lake_archive_check;
mod lake_bench;
mod lake_cdn_check;
mod lake_custom_check;
mod lake_precompile_check;
mod lake_slean_check;
mod lander;
mod layout_fields;
mod lean_export;
mod lean_scan;
mod lean_src;
mod library_src;
mod link_check;
mod lint_exceptions;
mod lsp_replay;
mod mbe;
mod merge_lines;
mod merge_queue;
mod migrate_types;
mod module_ab;
mod nightly;
mod oracle;
mod originals;
mod pantograph;
#[cfg(test)]
mod pap_check;
mod perf;
mod perf_bisect;
mod perf_ports;
mod perf_tests;
mod port_context;
mod port_drift;
mod port_reach;
mod port_sigs;
mod porting;
mod ports_check;
mod post_merge;
mod prepush;
mod push;
mod push_stats;
mod ra;
mod record_added;
mod record_report;
mod refscan;
mod release;
mod release_src;
mod remaining;
mod repl_bench;
mod repl_diff;
mod repl_serve_mem;
mod rt;
mod rust_bisect;
mod scoreboard;
mod shared_lib;
mod slean_format;
mod slean_native;
mod slean_native_corpus;
mod snapshot;
mod specs;
mod stall;
mod startup;
mod stdlib;
mod stock_lean;
mod symbols;
mod sync_engines;
mod tactic_prof;
mod types_used;
mod unsafe_report;
mod util;
mod verify_batch;
mod version_diff;
mod win_dll;

/// Each task's own usage text, concatenated: a list rather than a format string with one
/// placeholder per task, so that tasks added concurrently cannot leave the two out of step.
const EXTERNS_USAGE: &str =
    "  externs --lean-src <lean4 checkout> [--lean-lib DIR] [--out FILE] [--check]
      Regenerate crates/slean-frontend/EXTERNS.md: every C/C++ function Lean's Lean code
      relies on, with its owner track. --lean-lib defaults to the checkout's
      build/release/stage1/lib/lean.
";

fn usage() -> String {
    let tasks = [
        lean_src::USAGE,
        compiler_diff::USAGE,
        export_diff::USAGE,
        lint_exceptions::USAGE,
        migrate_types::USAGE,
        port_sigs::PORT_SIGS_USAGE,
        port_sigs::DECL_SIGS_USAGE,
        stdlib::USAGE,
        stdlib::CPP_USAGE,
        EXTERNS_USAGE,
        oracle::USAGE,
        corpus::USAGE,
        perf::USAGE,
        porting::USAGE,
        lean_export::VERIFY_USAGE,
        lean_export::MIGRATE_USAGE,
        prepush::USAGE,
        ra::USAGE,
        push::USAGE,
        merge_queue::USAGE,
        port_context::USAGE,
        release::USAGE,
        cdn::USAGE,
        slean_format::USAGE,
        slean_native::USAGE,
        slean_native_corpus::USAGE,
        slean_native_corpus::STORE_TOOLCHAIN_USAGE,
        remaining::USAGE,
        port_drift::USAGE,
        version_diff::USAGE,
        import_drift::USAGE,
        builtin_attrs::USAGE,
        stall::USAGE,
        startup::USAGE,
        byname::USAGE,
        closure_audit::USAGE,
        push_stats::USAGE,
        merge_lines::USAGE,
        link_check::USAGE,
        bootstrap::USAGE,
        core_modules::USAGE,
        originals::USAGE,
        perf_ports::USAGE,
        fast_gate::USAGE,
        ports_check::USAGE,
        post_merge::USAGE,
        perf_tests::USAGE,
        direct_calls::USAGE,
        images_aot_check::USAGE,
        lake_archive_check::USAGE,
        gen_check::USAGE,
        grammar_gen::USAGE,
        batch_check::USAGE,
        ci_watch::USAGE,
        lake_custom_check::USAGE,
        lsp_replay::USAGE,
        ide_smoke::USAGE,
        module_ab::USAGE,
        lsp_replay::OPEN_USAGE,
        record_report::USAGE,
        kimina::USAGE,
        pantograph::USAGE,
        lake_cdn_check::USAGE,
        lake_slean_check::USAGE,
        lake_bench::USAGE,
        lake_precompile_check::USAGE,
        dead_code::USAGE,
        nightly::USAGE,
        bench_summary::USAGE,
        scoreboard::USAGE,
        specs::USAGE,
        sync_engines::USAGE,
        snapshot::USAGE,
        verify_batch::USAGE,
        repl_diff::USAGE,
        repl_bench::USAGE,
        downstream::USAGE,
        abi_gen::USAGE,
        kbench::USAGE,
        kbench::BUILD_USAGE,
        core_selftest::USAGE,
        core_selftest::ABI_USAGE,
        core_selftest::TACTIC_USAGE,
        core_selftest::ELAB_DECL_USAGE,
        layout_fields::USAGE,
        downstream_summary::USAGE,
        ir::USAGE,
        elab_prof::USAGE,
        tactic_prof::USAGE,
        rt::USAGE,
        rt::BENCH_USAGE,
        rt::REGIONS_USAGE,
    ];
    format!(
        "usage: cargo xtask <task> [args]\n\ntasks:\n{}",
        tasks.concat()
    )
}

fn main() {
    // spec 035 FR10: started as rustc's linker for the multi-call binary (`slean-cc`, a link to
    // this binary), it links the binary and slean's shared library.
    if shared_lib::invoked_as_wrapper() {
        shared_lib::wrapper_main();
    }
    // The oracle's exec helper (a child applying a stack limit or a private /etc/hosts before
    // running its program): first, while this process has one thread.
    slean_oracle::process::exec_helper_if_requested();
    // spec 016 FR67: the generators read an attributed crate's port list from its attributes.
    lean_abi_gen::set_port_list_reader(|dir| crate::lean_export::ports_text_raw(dir).ok());
    let mut args = std::env::args().skip(1);
    let task = args.next();
    let result = match task.as_deref() {
        None | Some("help" | "--help" | "-h") => {
            print!("{}", usage());
            Ok(())
        }
        Some("lean-src") => lean_src::run(args),
        Some("compiler-diff") => compiler_diff::run(args),
        Some("export-diff") => export_diff::run_cmd(args),
        Some("port-sigs") => port_sigs::port_sigs(args),
        Some("decl-sigs") => port_sigs::decl_sigs(args),
        Some("slean") => stdlib::build_slean(args),
        Some("cpp-usage") => stdlib::cpp_usage(args),
        Some("externs") => externs::run(args),
        Some("oracle") => oracle::run(args),
        Some("corpus") => corpus::run(args),
        Some("perf") => perf::run(args),
        Some("porting") => porting::run(args),
        Some("pre-push") => prepush::run(args),
        Some("push") => push::run(args),
        Some("merge-queue") => merge_queue::run(args),
        Some("port-context") => port_context::run(args),
        Some("remaining") => remaining::run(args),
        Some("port-drift") => port_drift::run(args),
        Some("version-diff") => version_diff::run(args),
        Some("import-drift") => import_drift::run(args),
        Some("stall-check") => stall::run(args),
        Some("startup") => startup::run(args),
        Some("byname-check") => byname::run(args),
        Some("closure-audit") => closure_audit::run(args),
        Some("push-stats") => push_stats::run(args),
        Some("merge-lines") => merge_lines::run(args),
        Some("push-reserve") => push::reserve_cmd(args),
        Some("submit") => lander::submit(args),
        Some("lander") => lander::lander(args),
        Some("refscan") => refscan::run(args),
        Some("builtin-attrs") => builtin_attrs::run(args),
        Some("link-check") => link_check::run(args),
        Some("originals") => originals::run(args),
        Some("fast-gate") => fast_gate::run(args),
        Some("ports-check") => ports_check::run(args),
        Some("post-merge") => post_merge::run(args),
        Some("perf-ports") => perf_ports::run(args),
        Some("perf-tests") => perf_tests::run(args),
        Some("ra") => ra::main(&args.collect::<Vec<_>>()),
        Some("direct-calls") => direct_calls::run(args),
        Some("env-check") => env_check::run(args),
        Some("bootstrap") => bootstrap::run(args),
        Some("core-modules") => core_modules::run(args),
        Some("images-aot-check") => images_aot_check::run(args),
        Some("lake-archive-check") => lake_archive_check::run(args),
        Some("gen-check") => gen_check::run(args),
        Some("grammar-gen") => grammar_gen::run(args),
        Some("batch-check") => batch_check::run(args),
        Some("ci-watch") => ci_watch::run(args),
        Some("lsp-replay") => lsp_replay::run_cmd(args),
        Some("module-ab") => module_ab::run_cmd(args),
        Some("lsp-open") => lsp_replay::open_cmd(args),
        Some("ide-smoke") => ide_smoke::run_cmd(args),
        Some("ide-mem") => ide_mem::run_cmd(args),
        Some("record-report") => record_report::run_cmd(args),
        Some("kimina") => kimina::run_cmd(args),
        Some("pantograph") => pantograph::run_cmd(args),
        Some("lake-cdn-check") => lake_cdn_check::run_cmd(args),
        Some("lake-custom-check") => lake_custom_check::run_cmd(args),
        Some("lake-bench") => lake_bench::run_cmd(args),
        Some("lake-precompile-check") => lake_precompile_check::run_cmd(args),
        Some("lake-slean-check") => lake_slean_check::run_cmd(args),
        Some("dead-code") => dead_code::run_cmd(args),
        Some("nightly") => nightly::run(args),
        Some("bench-summary") => bench_summary::run(args),
        Some("scoreboard") => scoreboard::run(args),
        Some("spec-check") => specs::run(args),
        Some("sync-engines") => sync_engines::run(args),
        Some("snapshot") => snapshot::run_cmd(args),
        Some("verify-batch") => verify_batch::run_cmd(args),
        Some("repl") => repl_diff::run_cmd(args),
        Some("lint-exceptions") => lint_exceptions::run(args),
        Some("downstream-api") => downstream::run(args),
        Some("abi-gen") => abi_gen::run(args),
        Some("migrate-types-to-macro") => migrate_types::run(args),
        Some("abi-verify") => lean_export::verify_cmd(args),
        Some("migrate-ports-to-macro") => lean_export::migrate_cmd(args),
        Some("unsafe-report") => unsafe_report::run(&args.collect::<Vec<_>>()),
        Some("core-selftest") => core_selftest::run(args),
        Some("abi-selftest") => core_selftest::run_abi(args),
        Some("tactic-selftest") => core_selftest::run_tactic(args),
        Some("elab-decl-selftest") => core_selftest::run_elab_decl(args),
        Some("layout-fields") => layout_fields::run(args),
        Some("downstream-summary") => downstream_summary::run(args),
        Some("port-reach") => port_reach::run(&args.collect::<Vec<_>>()),
        Some("record-added") => record_added::run(&args.collect::<Vec<_>>()),
        Some("elab-prof") => elab_prof::run(args),
        Some("tactic-prof") => tactic_prof::run(args),
        Some("kbench") => kbench::run(args),
        Some("kbench-build") => kbench::build(args),
        Some("ir-tests") => ir::run(args),
        Some("ir-heartbeats") => ir::heartbeats(args),
        Some("rt-tests") => rt::run(args),
        Some("rt-bench") => rt::bench(args),
        Some("regions-archive") => rt::regions_archive(args),
        Some("release") => release::run(args),
        Some("cdn") => cdn::run(args),
        Some("slean-format-check") => slean_format::run(args),
        Some("slean-native-check") => slean_native::run(args),
        Some("slean-native-corpus") => slean_native_corpus::run(args),
        Some("slean-store-toolchain") => slean_native_corpus::store_toolchain(args),
        Some(task) => Err(format!("unknown task: {task}\n\n{}", usage())),
    };
    if let Err(e) = result {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}
