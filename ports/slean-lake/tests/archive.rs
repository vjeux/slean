//! spec 031 FR18 (spec 003 FR14): a downloaded build archive unpacked into a build directory loses
//! its native binaries. The module is std only and included here on its own, so this test needs no
//! Lean runtime.

#[path = "../src/build/archive.rs"]
mod archive;
use archive::*;

/// spec 031 FR18: an unpacked archive's shared libraries (versioned too), static libraries,
/// object files (a module's too, whose name ends otherwise) and programs (of any system, whatever their names) are removed, and so
/// is the trace by which slean would take the C of a module for its own; nothing else is (the text files Lake
/// writes beside a library, its `.hash` and `.rsp`, included; its `.trace` stands under another name, where nothing that slean makes writes one, or is gone where that name is too long for the disk), a
/// symbolic link is removed without following it, and the marker records the URL.
#[cfg(unix)]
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
        "ir/Foo.c.o.export",
        "lib/foo.dll",
    ];
    let kept = [
        "lib/lean/Foo.olean",
        "lib/lean/Foo.ilean",
        "ir/Foo.c",
        "lib/lean/Foo/Bar.olean",
        "lib/lean/Foo.trace",
        "lib/lean/libFoo.so.hash",
        "lib/libfoo.so.rsp",
        "ir/Foo.o.hash",
        "ir/Foo.c.hash",
    ];
    let own = "ir/Foo.c.trace";
    for f in native.iter().chain(kept.iter()).chain([&own]) {
        write(&dir.join(f));
    }
    let recorded = ["lib/lean/libFoo.so", "ir/Foo.c.o.export"];
    for f in recorded {
        write(&dir.join(format!("{f}.trace")));
    }
    // One whose name is as long as a name may be with its `.trace`: there's no room for more, and the archive is unpacked all the same.
    let longest = format!("lib/lib{}.so.trace", "n".repeat(255 - 3 - 3 - 6));
    write(&dir.join(&longest));
    // Programs: Linux's, macOS's (one architecture, two) and Windows'; not a script, nor an empty file.
    let programs: [(&str, &[u8]); 4] = [
        ("bin/tool", b"\x7fELF\x02\x01"),
        ("bin/for-mac", b"\xcf\xfa\xed\xfe\x0c"),
        ("lib/lean/Foo.data", b"\xca\xfe\xba\xbe\0\0\0\x02"),
        ("bin/tool.exe", b"MZ\x90\0"),
    ];
    let texts: [(&str, &[u8]); 3] = [
        ("bin/run.sh", b"#!/bin/sh\n"),
        ("bin/empty", b""),
        ("bin/M", b"M"),
    ];
    std::fs::create_dir_all(dir.join("bin")).unwrap();
    for (f, first) in programs.iter().chain(&texts) {
        std::fs::write(dir.join(f), first).unwrap();
    }
    // A link named like a library to a file outside: the link goes, the file stays.
    write(&outside.join("libsystem.so"));
    std::os::unix::fs::symlink(outside.join("libsystem.so"), dir.join("lib/libsys.so")).unwrap();
    // A link to a directory outside is not entered.
    std::os::unix::fs::symlink(&outside, dir.join("lib/out")).unwrap();
    assert_eq!(
        mark_archive(&dir, "https://example/x.tgz").unwrap(),
        native.len() + programs.len() + 1
    );
    let gone = programs.map(|(f, _)| f).into_iter().chain([own]);
    for f in native.into_iter().chain(gone) {
        assert!(!dir.join(f).exists(), "{f}");
    }
    for f in kept.into_iter().chain(texts.map(|(f, _)| f)) {
        assert!(dir.join(f).exists(), "{f}");
    }
    for f in recorded {
        let trace = dir.join(format!("{f}.trace"));
        let at = record_of(&dir.join(f));
        assert!(
            !trace.exists() && std::fs::read(&at).unwrap() == b"x",
            "{f}"
        );
        assert!(!is_native_binary(&at.to_string_lossy()));
    }
    assert!(!dir.join(&longest).exists());
    assert!(std::fs::symlink_metadata(dir.join("lib/libsys.so")).is_err());
    assert!(outside.join("libsystem.so").exists());
    let marker = || std::fs::read_to_string(dir.join(ARCHIVE_MARKER)).unwrap();
    let whole = marker();
    assert_eq!(whole.lines().next(), Some("https://example/x.tgz"));
    // What is made here stays; but in a directory that an older slean unpacked, whose marker is the URL alone, a module's object is
    // still the archive's, and goes.
    let made = dir.join("lib/lean/libFoo.so");
    write(&made);
    bring_up_to_date(&dir).unwrap();
    assert!(made.exists() && marker() == whole);
    std::fs::write(dir.join(ARCHIVE_MARKER), "https://example/x.tgz\n").unwrap();
    write(&dir.join("ir/Foo.c.o.export"));
    bring_up_to_date(&dir).unwrap();
    assert!(!made.exists() && !dir.join("ir/Foo.c.o.export").exists() && marker() == whole);
    // (nobody's archive)
    bring_up_to_date(&outside).unwrap();
    assert_eq!(std::fs::read_dir(&outside).unwrap().count(), 1);
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR18: a file is in an archive's build directory when the marker is in a directory
/// above it, up to the build directory (a module's library, `lib/lean/M.so`, is three levels
/// below it).
#[test]
fn files_under_a_marked_build_directory_are_the_archives() {
    let root = std::env::temp_dir().join(format!("slean-archive-in-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let build = root.join("pkg/.lake/build");
    std::fs::create_dir_all(build.join("lib/lean/Foo")).unwrap();
    let files = [
        build.join("lib/libpkg_Foo.so"),
        build.join("lib/lean/pkg_Foo.so"),
        build.join("lib/lean/Foo/x"),
    ];
    for f in &files {
        assert!(!in_archive(f), "{}", f.display());
    }
    std::fs::write(build.join(ARCHIVE_MARKER), "https://example/x.tgz\n").unwrap();
    for f in &files {
        assert!(in_archive(f), "{}", f.display());
    }
    assert!(!in_archive(&root.join("other/.lake/build/lib/libother.so")));
    let _ = std::fs::remove_dir_all(&root);
}
