//! slean-lean's unit tests: its library has no unit-test target, so `cargo check
//! --all-targets` type-checks the crate once (spec 004 FR34). One module per source file
//! whose tests moved here.

use slean_cadical as _;
use slean_frontend as _;
use slean_init as _;
use slean_rt as _;

mod compiler_ir_compiler_init_attr;
mod compiler_ir_compiler_ir_compiler_m;
mod compiler_ir_compiler_ir_emit_util;
mod compiler_ir_compiler_ir_llvm_natives;
mod compiler_ir_compiler_two_of_a_name;
mod compiler_lcnf_lctx_store;
mod core_forked_state;
mod core_rt_defaults;
mod data_arrays_as_pushed;
mod data_big_numbers;
mod data_data_json;
mod data_data_json_pretty;
mod data_data_options;
mod data_editor_positions;
mod data_monad_traversals;
mod data_names;
mod data_specializations;
mod data_util_collect_fvars;
#[cfg(unix)]
mod data_util_path;
mod data_util_profiler_server;
mod elab_error_nobody_reads;
mod elab_error_utils;
mod elab_guard_msgs;
mod elab_import;
mod elab_info_tree_batch;
mod elab_linter_info_summary;
mod elab_linter_registries;
mod elab_parse_imports_fast;
mod elab_proof_cache;
mod elab_quotation_elab;
mod elab_scoped;
mod env_digest_of;
mod env_folds_of_an_import;
mod env_fs_view;
mod env_import_needs;
mod env_import_walk;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod env_late_terms;
mod env_native_slean;
mod env_pack_read;
mod env_raw_fields;
mod env_session_base;
mod env_session_registries;
mod env_tables_of_files;
mod env_where_a_module_is;
mod grind_heartbeats;
mod grind_own_names;
mod grind_pool_safety;
mod kernel_codec;
mod meta_discr_tree;
mod meta_form;
mod parser_safe_units;
mod reuse_fast;
mod reuse_lean;
mod reuse_shift;
mod server_file_worker_fast_report;
mod server_references;
mod server_snapshot_rpc_protocol;
mod server_snapshot_rpc_store;
mod server_tagged_text;
mod server_utils;
mod server_watchdog;
mod session;
mod sym_bv_decide_external_in_process;

/// Whether the test `test` is in a process of its own; else it has just run in one and was right: for one that sees what others leave in the process.
fn goes_on_alone(test: &str) -> bool {
    let alone = slean_base::env::SLEAN_INTERNAL_TEST_ALONE;
    if alone.is_set() {
        return true;
    }
    let ran = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture"])
        .env(alone.name, "1")
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&ran.stdout);
    assert!(ran.status.success() && said.contains("1 passed"), "{ran:?}");
    false
}
