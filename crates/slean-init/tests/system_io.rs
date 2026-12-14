//! `Init.System.IO` and `Init.System.FilePath`'s ports (slean-init's system lane) on slean-rt
//! alone: files written, read back, split into lines and removed through the ported functions.

use lean_obj::{LByteArray, LString, Value as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::{ByteArray, OptionApi as _};
use slean_init::system::init::system::{file_path, io, io_error};

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

/// The runtime initialized once (its handles' class, its standard streams through the ported
/// `IO.FS.Stream.ofHandle`).
fn init() {
    static INIT: std::sync::Once = std::sync::Once::new();
    // SAFETY: initializes slean-rt once for the test process, before any test uses it.
    INIT.call_once(|| unsafe { slean_rt::lean::lean_initialize_runtime_module() });
}

fn path(p: &std::path::Path) -> FilePath {
    init();
    FilePath::mk(LString::new(p.to_str().expect("a UTF-8 path")))
}

fn scratch(name: &str) -> std::path::PathBuf {
    let d = std::env::temp_dir().join(format!("slean-init-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    d
}

/// spec 002 FR29: `IO.FS.writeFile`/`readFile`/`readBinFile`, `Handle.readToEnd` and
/// `Stream.lines` (over `Stream.ofHandle`) as Init/System/IO.lean defines them: lines lose their
/// `\n` or `\r\n`, a last line without one is kept, and a file that is not UTF-8 is a user error
/// naming it.
#[test]
fn files_read_and_write_as_lean_reads_and_writes_them() {
    let d = scratch("files");
    std::fs::create_dir_all(&d).unwrap();
    let f = d.join("a.txt");
    io::write_file(&path(&f), &LString::new("one\ntwo\r\nthree")).unwrap();
    assert_eq!(
        io::read_file(&path(&f)).unwrap().as_str(),
        "one\ntwo\r\nthree"
    );
    let bytes = io::read_bin_file(&path(&f)).unwrap();
    assert_eq!(
        LByteArray::cast_ref(bytes.as_obj()).as_slice(),
        b"one\ntwo\r\nthree"
    );

    let h = lean_calls::init::system::io::mk(&path(&f), 0).unwrap();
    let lines = io::stream_lines(io::of_handle(h)).unwrap();
    let lines: Vec<&str> = lines.iter().map(|l| l.as_str()).collect();
    assert_eq!(lines, ["one", "two", "three"]);

    let h = lean_calls::init::system::io::mk(&path(&f), 0).unwrap();
    assert_eq!(
        io::handle_read_to_end(&h).unwrap().as_str(),
        "one\ntwo\r\nthree"
    );

    // through the stream's `read`, whose `USize` argument arrives boxed (`lean_box_usize`)
    let h = lean_calls::init::system::io::mk(&path(&f), 0).unwrap();
    let all = io::stream_read_bin_to_end(io::of_handle(h)).unwrap();
    assert_eq!(
        LByteArray::cast_ref(all.as_obj()).as_slice(),
        b"one\ntwo\r\nthree"
    );

    let bad = d.join("bad.bin");
    let invalid = ByteArray::from_obj(LByteArray::from_slice(&[0xff, 0xfe]).into_obj());
    io::write_bin_file(&path(&bad), &invalid).unwrap();
    let e = io::read_file(&path(&bad)).unwrap_err();
    assert_eq!(
        io_error::to_string(e).as_str(),
        format!(
            "Tried to read file '{}' containing non UTF-8 data.",
            bad.display()
        )
    );
    let e = io::read_file(&path(&d.join("missing"))).unwrap_err();
    assert_eq!(
        io_error::to_string(e).as_str(),
        format!(
            "no such file or directory (error code: 2)\n  file: {}",
            d.join("missing").display()
        )
    );
    std::fs::remove_dir_all(&d).unwrap();
}

/// spec 002 FR29: `IO.FS.createDirAll` makes the missing parents, `removeDirAll` removes a tree
/// (its symlinks not followed), and `isDir`/`pathExists` see the result.
#[test]
fn directory_trees_are_made_and_removed() {
    let d = scratch("dirs");
    let deep = d.join("x").join("y").join("z");
    io::create_dir_all(path(&deep)).unwrap();
    assert!(io::is_dir(&path(&deep)));
    // again: an existing directory is no error
    io::create_dir_all(path(&deep)).unwrap();
    std::fs::write(deep.join("f"), "f").unwrap();
    let outside = scratch("dirs-outside");
    std::fs::create_dir_all(&outside).unwrap();
    std::fs::write(outside.join("kept"), "kept").unwrap();
    std::os::unix::fs::symlink(&outside, d.join("x").join("link")).unwrap();
    io::remove_dir_all(&path(&d)).unwrap();
    assert!(!io::path_exists(&path(&d)));
    assert!(
        outside.join("kept").exists(),
        "a symlink's target is not followed"
    );
    std::fs::remove_dir_all(&outside).unwrap();
}

/// spec 002 FR29: the path functions on Lean objects (`System.FilePath.parent`, `fileName`,
/// `withExtension`, `join`).
#[test]
fn paths_split_and_join_as_lean_objects() {
    let p = FilePath::mk(LString::new("/a/b/file.tar.gz"));
    let parent = file_path::parent(p.clone()).get().cloned().unwrap();
    assert_eq!(parent.to_string().as_str(), "/a/b");
    assert_eq!(
        file_path::file_name(p.clone()).get().unwrap().as_str(),
        "file.tar.gz"
    );
    assert_eq!(
        file_path::with_extension(p.clone(), &LString::new("xz"))
            .to_string()
            .as_str(),
        "/a/b/file.tar.xz"
    );
    let abs = FilePath::mk(LString::new("/c"));
    assert_eq!(file_path::join(p, abs).to_string().as_str(), "/c");
}
