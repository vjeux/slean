//! What becomes of what a process has printed and not written yet, where the C library's `abort` ends it.

/// spec 044 FR10: whether that writes the streams is what [`slean_os::ABORT_WRITES_STREAMS`] says of this system. What a flush has written is there on each.
#[test]
fn an_abort_writes_what_its_streams_hold_where_that_is_said() {
    const ABORTS: &str = "ABORTS_WITH_TEXT_HELD";
    if std::env::var_os(ABORTS).is_some() {
        // SAFETY: NUL-terminated strings, and the end of the process.
        unsafe {
            libc::puts(c"written".as_ptr());
            slean_os::flush_stdout();
            libc::puts(c"held".as_ptr());
            libc::abort()
        }
    }
    let test = "an_abort_writes_what_its_streams_hold_where_that_is_said";
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture"])
        .env(ABORTS, "1")
        .output()
        .unwrap();
    assert!(!out.status.success(), "{out:?}");
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(said.contains("written"), "{said}");
    assert_eq!(said.contains("held"), slean_os::ABORT_WRITES_STREAMS);
}
