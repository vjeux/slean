//! spec 040 FR57: a program the oracle's exec helper starts with `--die-with` is killed by the
//! kernel when the thread that started it ends (`PR_SET_PDEATHSIG`), as when `xtask` is killed;
//! without the flag it keeps running (the positive control).

#[cfg(target_os = "linux")]
#[test]
fn a_program_dies_with_the_thread_that_started_it() {
    use std::os::unix::process::ExitStatusExt;
    use std::process::{Child, Command};
    use std::time::{Duration, Instant};

    let xtask = env!("CARGO_BIN_EXE_xtask");
    // Starts `sleep 60` through the helper from a thread that ends once the helper has become
    // `sleep` (by then it has asked for the signal).
    let start = |die_with: bool| -> Child {
        std::thread::spawn(move || {
            let mut c = Command::new(xtask);
            c.arg(slean_oracle::process::EXEC_HELPER);
            if die_with {
                c.arg("--die-with").arg(std::process::id().to_string());
            }
            let child = c.args(["--", "sleep", "60"]).spawn().unwrap();
            let comm = format!("/proc/{}/comm", child.id());
            let t = Instant::now();
            while std::fs::read_to_string(&comm).unwrap_or_default().trim() != "sleep" {
                assert!(
                    t.elapsed() < Duration::from_secs(20),
                    "the helper never ran sleep"
                );
                std::thread::sleep(Duration::from_millis(10));
            }
            child
        })
        .join()
        .unwrap()
    };
    let mut doomed = start(true);
    let status = doomed.wait().unwrap();
    assert_eq!(status.signal(), Some(9), "{status:?}");
    let mut kept = start(false);
    std::thread::sleep(Duration::from_millis(500));
    assert!(kept.try_wait().unwrap().is_none(), "the control exited");
    kept.kill().unwrap();
    let _ = kept.wait();
}
