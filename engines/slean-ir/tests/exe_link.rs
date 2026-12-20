//! spec 017 FR64: on Linux an executable is linked by the toolchain's `ld.lld` itself
//! (`slean_ir::exe_link::lld_link`), with the arguments its clang would pass it.

use std::path::Path;
use std::process::Command;

/// spec 017 FR64: an executable's link as the toolchain's `ld.lld` runs it itself
/// (`exe_link::lld_link`) is the one its clang runs for the same driver arguments (the command
/// `clang -###` prints): the same start files, runtime, search directories and inputs, in order.
#[test]
fn ld_lld_runs_the_link_clang_would_run() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let cc = sysroot.join("bin").join("clang");
    let s = |p: &Path| p.to_string_lossy().into_owned();
    // Inputs the driver finds (it leaves out those it does not).
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-lld-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (main_o, a_o) = (dir.join("Main.o"), dir.join("A.o"));
    std::fs::write(&main_o, b"").unwrap();
    std::fs::write(&a_o, b"").unwrap();
    let args: Vec<String> = [
        "-o",
        "/nonexistent/prog",
        &s(&main_o),
        &s(&a_o),
        "-L",
        &s(&sysroot.join("lib").join("lean")),
        "--sysroot",
        &s(&sysroot),
        "-L",
        &s(&sysroot.join("lib").join("glibc")),
        "-lc",
        "-Wl,--as-needed",
        "-l:ld.so",
        "-Wl,--no-as-needed",
        "-fuse-ld=lld",
        "-lStd",
        "-Wl,--start-group",
        "-lInit",
        "-lleanrt",
        "-Wl,--end-group",
        "-Wl,-rpath,/nonexistent/rpath",
        "-rdynamic",
        "-lm",
        "-pthread",
    ]
    .iter()
    .map(|a| a.to_string())
    .collect();
    let ours = slean_ir::exe_link::lld_link(&cc, &args).expect("a link ld.lld runs");
    let out = Command::new(&cc)
        .arg("-###")
        .args(&args)
        .output()
        .unwrap_or_else(|e| panic!("{}: {e}", cc.display()));
    // The commands, one a line, each argument quoted; the link is the last.
    let text = String::from_utf8_lossy(&out.stderr);
    let line = text
        .lines()
        .last()
        .expect("clang printed its commands")
        .trim();
    let theirs: Vec<String> = line
        .trim_matches('"')
        .split("\" \"")
        .map(str::to_string)
        .collect();
    assert_eq!(ours, theirs);
    let _ = std::fs::remove_dir_all(&dir);
}
