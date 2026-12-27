//! Unit tests of `slean_lean::compiler_ir::compiler::ir::llvm_natives`, moved from `src/compiler_ir/compiler/ir/llvm_natives.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use slean_lean::compiler_ir::compiler::ir::llvm_natives::*;

// a child's death by a signal (Unix)
#[cfg(unix)]
mod tests {
    use std::os::unix::process::ExitStatusExt as _;

    const CHILD: &str = "SLEAN_INTERNAL_LLVM_NATIVES_CHILD";

    /// Runs `test` of this module in a child process of the test binary with `CHILD=mode`.
    fn child(test: &str, mode: &str) -> std::process::Output {
        std::process::Command::new(std::env::current_exe().expect("the test binary"))
            .args([
                "--exact",
                &format!("compiler_ir_compiler_ir_llvm_natives::tests::{test}"),
                "--nocapture",
                "--test-threads=1",
            ])
            .env(CHILD, mode)
            .output()
            .expect("the child runs")
    }

    /// The child's side: with `CHILD` set, call `createContext` (in Lean's shell if `shell`).
    fn call_create_context_in_child() {
        let Some(mode) = std::env::var_os(CHILD) else {
            return;
        };
        let create = || {
            super::create_context();
        };
        match mode == "shell" {
            true => slean_base::panic::in_shell(slean_rt::ending::by_the_shell, create),
            false => create(),
        }
        unreachable!("createContext returned");
    }

    /// `lean_always_assert`'s report at `createContext`'s line of the release's `llvm.cpp`.
    const REPORT: &str = concat!(
        "LEAN ASSERTION VIOLATION\nFile: /var/cache/private/github-runner/chonk-1/lean4/lean4",
        "/src/library/llvm.cpp\nLine: 246\n",
        "false && (\"Please build a version of Lean4 with -DLLVM=ON to invoke \" ",
        "\"the LLVM backend function.\")\n",
    );

    /// spec 023 FR74: outside Lean's shell (a task, a compiled program), a binding fails as v4.36.0's
    /// release does: the assertion report, the C++ runtime's report of the uncaught
    /// `unreachable_reached`, and `SIGABRT` (exit 134 in a shell).
    #[test]
    fn a_binding_aborts_as_leans_release_does() {
        call_create_context_in_child();
        let out = child("a_binding_aborts_as_leans_release_does", "program");
        assert_eq!(
            out.status.signal(),
            Some(6),
            "SIGABRT, not {:?}",
            out.status
        );
        let expected = format!(
            "{REPORT}libc++abi: terminating due to uncaught exception of type \
             lean::unreachable_reached: 'unreachable' code was reached\n"
        );
        assert_eq!(String::from_utf8_lossy(&out.stderr), expected);
    }

    /// spec 023 FR74: on the thread of Lean's shell (`lean --run`, `lean --bc`), whose `catch` prints
    /// the exception: the assertion report, the exception's message, exit code 1.
    #[test]
    fn a_binding_in_leans_shell_exits_as_leans_release_does() {
        call_create_context_in_child();
        let out = child(
            "a_binding_in_leans_shell_exits_as_leans_release_does",
            "shell",
        );
        assert_eq!(
            out.status.code(),
            Some(1),
            "exit code 1, not {:?}",
            out.status
        );
        let expected = format!("{REPORT}'unreachable' code was reached\n");
        assert_eq!(String::from_utf8_lossy(&out.stderr), expected);
    }
}
