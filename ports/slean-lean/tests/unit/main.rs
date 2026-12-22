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
mod compiler_ir_compiler_name_mangling;
mod compiler_lcnf_lctx_store;
<<<<<<< branch
||||||| base
mod core_rt_compat;
=======
mod core_rt_compat;
mod core_rt_defaults;
mod data_big_numbers;
>>>>>>> main
mod data_data_json_parse;
mod data_data_json_pretty;
mod data_names;
mod data_specializations;
mod data_util_path;
mod data_util_profiler_server;
mod elab_arena_ported;
mod elab_error_utils;
mod elab_guard_msgs;
mod elab_import;
mod elab_info_tree_batch;
mod elab_linter_info_summary;
mod elab_linter_registries;
mod elab_parse_imports_fast;
mod elab_proof_cache;
mod elab_scoped;
<<<<<<< branch
mod env_const_trie;
||||||| base
=======
mod env_digest_of;
>>>>>>> main
mod env_fs_view;
mod env_lazy_import;
mod env_native_slean;
mod env_pack_read;
mod env_session_base;
mod env_session_registries;
mod env_v4_37_layouts;
mod grind_pool_safety;

mod meta_exact_index;
mod parser_safe_units;
mod reuse_fast;
mod reuse_lean;
mod server_file_worker_fast_report;
mod server_references;
mod server_snapshot_rpc_protocol;
mod server_snapshot_rpc_store;
mod server_tagged_text;
mod server_watchdog;
mod session;
mod sym_bv_decide_external_in_process;
