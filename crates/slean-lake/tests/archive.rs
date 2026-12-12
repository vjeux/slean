//! spec 031 FR18 (spec 003 FR14): a downloaded build archive unpacked into a build directory loses
//! its native binaries. The module is std only and included here on its own, so this test needs no
//! Lean runtime.

#[path = "../src/build/archive.rs"]
mod archive;
use archive::*;

/// spec 031 FR18: an unpacked archive's shared libraries (versioned too), static libraries
/// and object files are removed, nothing else is, a symbolic link is removed without
/// following it, and the marker records the URL.
#[test]
fn unpacked_archives_lose_their_native_binaries() {
    let root = std::env::temp_dir().join(format!("slean-archive-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let outside = root.join("outside");
    let dir = root.join("build");
    for d in [&outside, &dir.join("lib/lean/Foo"), &dir.join("ir")] {
        std::fs::create_dir_all(d).unwrap();
    }
    let write = |p: &std::path::Path| std::fs::write(p, b"x").unwrap();
    let native = [
        "lib/lean/libFoo.so",
        "lib/lean/Foo.dylib",
        "lib/libfoo.a",
        "lib/libfoo.so.1",
        "ir/Foo.o",
        "lib/foo.dll",
    ];
    let kept = [
        "lib/lean/Foo.olean",
        "lib/lean/Foo.ilean",
        "ir/Foo.c",
        "lib/lean/Foo/Bar.olean",
        "lib/lean/Foo.trace",
    ];
    for f in native.iter().chain(kept.iter()) {
        write(&dir.join(f));
    }
    // A link named like a library to a file outside: the link goes, the file stays.
    write(&outside.join("libsystem.so"));
    std::os::unix::fs::symlink(outside.join("libsystem.so"), dir.join("lib/libsys.so")).unwrap();
    // A link to a directory outside is not entered.
    std::os::unix::fs::symlink(&outside, dir.join("lib/out")).unwrap();
    assert_eq!(
        mark_archive(&dir, "https://example/x.tgz").unwrap(),
        native.len() + 1
    );
    for f in native {
        assert!(!dir.join(f).exists(), "{f}");
    }
    for f in kept {
        assert!(dir.join(f).exists(), "{f}");
    }
    assert!(std::fs::symlink_metadata(dir.join("lib/libsys.so")).is_err());
    assert!(outside.join("libsystem.so").exists());
    assert_eq!(
        std::fs::read_to_string(dir.join(ARCHIVE_MARKER)).unwrap(),
        "https://example/x.tgz\n"
    );
    let _ = std::fs::remove_dir_all(&root);
}
