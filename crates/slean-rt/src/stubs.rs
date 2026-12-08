//! Runtime functions of Lean v4.36.0 that slean-rt does not implement yet. Each one aborts with a
//! message naming itself, so a program that needs one fails loudly instead of misbehaving.

use crate::abi;

fn not_implemented(name: &str) -> ! {
    crate::object::raw_stderr(
        format!("INTERNAL PANIC: slean-rt does not implement `{name}` yet\n").as_bytes(),
    );
    std::process::exit(1)
}

macro_rules! stubs {
    ($($name:ident),* $(,)?) => {$(
        #[abi]
        pub extern "C-unwind" fn $name() -> ! { not_implemented(stringify!($name)) }
    )*};
}

stubs! {
    // share-common (R2)
    lean_sharecommon_eq, lean_sharecommon_hash, lean_sharecommon_quick, lean_state_sharecommon,
    // byte slices
    lean_byteslice_beq,
    // file system and processes (R2)
    lean_chmod, lean_io_allocprof, lean_io_create_dir, lean_io_create_tempdir, lean_io_create_tempfile,
    lean_io_get_tid, lean_io_hard_link, lean_io_metadata, lean_io_read_dir, lean_io_realpath,
    lean_io_remove_dir, lean_io_remove_file, lean_io_rename, lean_io_symlink_metadata,
    lean_io_process_child_kill, lean_io_process_child_pid, lean_io_process_child_take_stdin,
    lean_io_process_child_try_wait, lean_io_process_child_wait, lean_io_process_get_current_dir,
    lean_io_process_get_pid, lean_io_process_set_current_dir, lean_io_process_spawn,
    lean_get_windows_local_timezone_id_at, lean_windows_get_next_transition,
    // mutexes and condition variables (R2)
    lean_io_basemutex_new, lean_io_basemutex_lock, lean_io_basemutex_try_lock, lean_io_basemutex_unlock,
    lean_io_baserecmutex_new, lean_io_baserecmutex_lock, lean_io_baserecmutex_try_lock,
    lean_io_baserecmutex_unlock, lean_io_basesharedmutex_new, lean_io_basesharedmutex_read,
    lean_io_basesharedmutex_try_read, lean_io_basesharedmutex_try_write, lean_io_basesharedmutex_unlock_read,
    lean_io_basesharedmutex_unlock_write, lean_io_basesharedmutex_write, lean_io_condvar_new,
    lean_io_condvar_notify_all, lean_io_condvar_notify_one, lean_io_condvar_wait,
    // CaDiCaL SAT solver bindings
    lean_cadical_signature, lean_cadical_solver_active, lean_cadical_solver_add, lean_cadical_solver_assume,
    lean_cadical_solver_clause, lean_cadical_solver_conclude, lean_cadical_solver_configurations,
    lean_cadical_solver_configure, lean_cadical_solver_constrain, lean_cadical_solver_constraint_failed,
    lean_cadical_solver_failed, lean_cadical_solver_fixed, lean_cadical_solver_flip, lean_cadical_solver_flippable,
    lean_cadical_solver_freeze, lean_cadical_solver_frozen, lean_cadical_solver_get, lean_cadical_solver_inconsistent,
    lean_cadical_solver_irredundant, lean_cadical_solver_is_preprocessing_option,
    lean_cadical_solver_is_valid_configuration, lean_cadical_solver_is_valid_limit,
    lean_cadical_solver_is_valid_long_option, lean_cadical_solver_is_valid_option, lean_cadical_solver_limit,
    lean_cadical_solver_lookahead, lean_cadical_solver_melt, lean_cadical_solver_new, lean_cadical_solver_optimize,
    lean_cadical_solver_phase, lean_cadical_solver_redundant, lean_cadical_solver_reset_assumptions,
    lean_cadical_solver_reset_constraint, lean_cadical_solver_resize, lean_cadical_solver_resources,
    lean_cadical_solver_set, lean_cadical_solver_set_long_option, lean_cadical_solver_simplify,
    lean_cadical_solver_solve, lean_cadical_solver_state, lean_cadical_solver_statistics, lean_cadical_solver_status,
    lean_cadical_solver_terminate, lean_cadical_solver_unphase, lean_cadical_solver_usage, lean_cadical_solver_val,
    lean_cadical_solver_vars,
    // libuv-based `Std.Internal.UV` (R2)
    lean_uv_chdir, lean_uv_cpu_info, lean_uv_cwd, lean_uv_dns_get_info, lean_uv_dns_get_name,
    lean_uv_event_loop_alive, lean_uv_event_loop_configure, lean_uv_exepath, lean_uv_get_available_memory,
    lean_uv_get_constrained_memory, lean_uv_get_free_memory, lean_uv_get_process_title, lean_uv_getrusage,
    lean_uv_get_total_memory, lean_uv_hrtime, lean_uv_interface_addresses, lean_uv_ntop_v4, lean_uv_ntop_v6,
    lean_uv_os_environ, lean_uv_os_getenv, lean_uv_os_get_group, lean_uv_os_gethostname, lean_uv_os_get_passwd,
    lean_uv_os_getpid, lean_uv_os_getppid, lean_uv_os_getpriority, lean_uv_os_homedir, lean_uv_os_setenv,
    lean_uv_os_setpriority, lean_uv_os_tmpdir, lean_uv_os_uname, lean_uv_os_unsetenv, lean_uv_pton_v4,
    lean_uv_pton_v6, lean_uv_random, lean_uv_set_process_title, lean_uv_signal_cancel, lean_uv_signal_mk,
    lean_uv_signal_next, lean_uv_signal_stop, lean_uv_tcp_accept, lean_uv_tcp_bind, lean_uv_tcp_cancel_accept,
    lean_uv_tcp_cancel_recv, lean_uv_tcp_connect, lean_uv_tcp_getpeername, lean_uv_tcp_getsockname,
    lean_uv_tcp_keepalive, lean_uv_tcp_listen, lean_uv_tcp_new, lean_uv_tcp_nodelay, lean_uv_tcp_recv,
    lean_uv_tcp_send, lean_uv_tcp_shutdown, lean_uv_tcp_try_accept, lean_uv_tcp_wait_acceptable,
    lean_uv_tcp_wait_readable, lean_uv_timer_cancel, lean_uv_timer_mk, lean_uv_timer_next, lean_uv_timer_reset,
    lean_uv_timer_stop, lean_uv_udp_bind, lean_uv_udp_cancel_recv, lean_uv_udp_connect, lean_uv_udp_getpeername,
    lean_uv_udp_getsockname, lean_uv_udp_new, lean_uv_udp_recv, lean_uv_udp_send, lean_uv_udp_set_broadcast,
    lean_uv_udp_set_membership, lean_uv_udp_set_multicast_interface, lean_uv_udp_set_multicast_loop,
    lean_uv_udp_set_multicast_ttl, lean_uv_udp_set_ttl, lean_uv_udp_wait_readable, lean_uv_uptime,
}
