//! Threads of a system that doesn't say how large their stacks are (spec 010 FR65). glibc asks for a thread's
//! processors too where it is asked for the stack, and says nothing where a sandbox refuses it those.
#![cfg(target_os = "linux")]

use std::process::Command;

/// From now on the calling thread, and every thread and process that it starts, is refused `sched_getaffinity` (EPERM),
/// as in a sandbox whose list of allowed calls doesn't have it.
fn refuse_affinity() {
    let op = |parts: &[u32]| parts.iter().sum::<u32>() as u16;
    let ret = op(&[libc::BPF_RET, libc::BPF_K]);
    // SAFETY: these two only put their arguments into a `sock_filter`.
    let mut filter = unsafe {
        [
            // the call's number, `seccomp_data`'s first field
            libc::BPF_STMT(op(&[libc::BPF_LD, libc::BPF_W, libc::BPF_ABS]), 0),
            libc::BPF_JUMP(
                op(&[libc::BPF_JMP, libc::BPF_JEQ, libc::BPF_K]),
                libc::SYS_sched_getaffinity as u32,
                0,
                1,
            ),
            libc::BPF_STMT(ret, libc::SECCOMP_RET_ERRNO | libc::EPERM as u32),
            libc::BPF_STMT(ret, libc::SECCOMP_RET_ALLOW),
        ]
    };
    let program = libc::sock_fprog {
        len: filter.len() as u16,
        filter: filter.as_mut_ptr(),
    };
    // SAFETY: the calling thread's own settings; the kernel copies the program, which lives until then.
    unsafe {
        assert_eq!(libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0), 0);
        let mode = libc::SECCOMP_MODE_FILTER;
        assert_eq!(
            libc::prctl(libc::PR_SET_SECCOMP, mode, &raw const program),
            0
        );
    }
    assert_eq!(slean_os::stack(), None, "the system still says");
}

/// spec 010 FR65: a thread of Lean's has the stack that it was started with where the system doesn't say so, and nobody
/// takes that for the system's word.
#[test]
fn a_thread_knows_the_stack_that_it_was_started_with() {
    refuse_affinity();
    let asked = || (slean_base::stack::left(), slean_base::stack::noted_low());
    let thread = slean_rt_core::init::spawn_lean_thread(None, asked).expect("a thread");
    let (left, said) = thread.join().expect("no panic");
    let size = slean_rt_core::init::thread_stack_size();
    let most = size - slean_base::stack::MARGIN;
    assert!(left.abs_diff(most) < 64 << 10, "{left} of {size}");
    assert_eq!(said, None);
}

/// spec 010 FR65, spec 014 FR94: the kernel checks a file there as anywhere: on the threads that elaborate, and where
/// those have less stack than a check starts with, on threads of its own. (It took 8 MiB for granted on both, and
/// refused every declaration with "deep recursion detected". Stock Lean takes the size that a thread was started with.)
#[test]
fn a_file_is_checked_where_the_system_does_not_say_how_large_a_stack_is() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let file = format!("slean-no-stack-size-{}.lean", std::process::id());
    let file = std::env::temp_dir().join(file);
    std::fs::write(&file, "theorem t : 2 + 2 = 4 := rfl\n#eval 6 * 7\n").expect("the file");
    refuse_affinity();
    for kib in [None, Some("8192")] {
        let mut lean = Command::new(toolchain.join("bin/lean"));
        lean.arg(&file).env_remove("LEAN_STACK_SIZE_KB");
        if let Some(kib) = kib {
            lean.env("LEAN_STACK_SIZE_KB", kib);
        }
        let out = lean.output().expect("lean starts");
        let said = String::from_utf8_lossy(&out.stdout);
        assert_eq!((out.status.code(), &*said), (Some(0), "42\n"), "{kib:?}");
    }
    let _ = std::fs::remove_file(&file);
}
