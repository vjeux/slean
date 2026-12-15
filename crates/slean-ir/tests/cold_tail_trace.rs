//! spec 002 FR30: `xtask slean --cold-tail-trace`'s object code records each function's first run.
//! In a test binary of its own: `aot::set_trace_entries` is process-wide.

use slean_ir::abi;

/// spec 002 FR30: with entries traced, a compiled function calls `slean_cold_tail_hit` (behind its
/// own first-run byte); without, none does.
#[test]
fn traced_functions_report_their_first_run() {
    use cranelift_object::object::read::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
    use slean_ir::fileenv::FileEnv;
    use slean_ir::jit::aot;
    use std::sync::Arc;
    let tc = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-cold-trace-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Tr.lean"),
        "def Tr.f (n : Nat) : Nat := n * 7 + 1\n",
    )
    .unwrap();
    let out = std::process::Command::new(tc.join("bin").join("lean"))
        .args(["-o", "Tr.olean", "Tr.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let search = [dir.clone(), tc.join("lib/lean")];
    let name = slean_ir::Name::from_dotted("Tr");
    let calls_hit = |trace: bool, sub: &str| -> bool {
        aot::set_trace_entries(trace);
        let env = FileEnv::open_modules(std::slice::from_ref(&name), &search).unwrap();
        let info = env
            .module_infos()
            .into_iter()
            .find(|m| m.name == name)
            .expect("Tr");
        let (objs, _) = aot::compile_modules_with(
            Arc::new(env),
            &[Arc::new(info)],
            &dir.join(sub),
            1,
            &aot::CompileOptions::default(),
        )
        .unwrap();
        aot::set_trace_entries(false);
        let data = std::fs::read(&objs[0]).unwrap();
        let file = cranelift_object::object::File::parse(&*data).unwrap();
        file.sections().any(|s| {
            s.relocations().any(|(_, r)| match r.target() {
                RelocationTarget::Symbol(i) => file
                    .symbol_by_index(i)
                    .is_ok_and(|y| y.name() == Ok("slean_cold_tail_hit")),
                _ => false,
            })
        })
    };
    assert!(calls_hit(true, "traced"));
    assert!(!calls_hit(false, "plain"));
    let _ = std::fs::remove_dir_all(&dir);
}
