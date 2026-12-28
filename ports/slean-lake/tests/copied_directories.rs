//! spec 017 FR45: what Lake copies, removes and hashes of a directory where slean serves files that the disk lacks. On slean-rt alone.
#![cfg(unix)]

// The C entries that the crates below call, as the binary links them.
use slean_cadical as _;
use slean_ir_capi as _;
use slean_lean_capi as _;

use lean_obj::LString;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use slean_lake::util::io::{copy_dir_all, files_below, remove_dir_all_if_exists};
use slean_rt::io::{VirtualFile, set_virtual_file_hook, set_virtual_names_hook};
use std::path::Path;

/// spec 017 FR45: `copyDirAll` copies what's on the disk, the file that holds the modules among it, `inputDir` has that as an input, and
/// `removeDirAllIfExists` deletes it: none asks for a file that's only served. Red first: the copy and a build with the folder as an input ended at the
/// first of them, "no such file or directory".
#[test]
fn what_is_served_is_neither_copied_nor_removed_by_its_name() {
    // SAFETY: initializes slean-rt once for the test process, which has this test alone.
    unsafe { slean_rt::lean::lean_initialize_runtime_module() };
    set_virtual_names_hook(|path| {
        path.ends_with(b"/lean")
            .then(|| vec![("Init".into(), true), ("Init.olean".into(), false)])
    });
    set_virtual_file_hook(|path, _| {
        let is_dir = path.ends_with(b"/lean/Init");
        let file = VirtualFile {
            size: 0,
            mtime_sec: 0,
            mtime_nsec: 0,
            is_dir,
        };
        (is_dir || path.ends_with(b"/lean/Init.olean")).then_some(file)
    });
    let of = |p: &Path| FilePath::mk(LString::new(p.to_str().unwrap()));
    let top = std::env::temp_dir().join(format!("slean-lake-served-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&top);
    let (from, to) = (top.join("from"), top.join("to"));
    std::fs::create_dir_all(from.join("lib/lean")).unwrap();
    std::fs::write(from.join("lib/lean/core.slean"), "modules").unwrap();
    // (they are there for who asks)
    let init = of(&from.join("lib/lean/Init"));
    assert!(slean_init::system::init::system::io::is_dir(&init));
    copy_dir_all(of(&from), of(&to)).unwrap();
    let names = |dir: &str| -> Vec<String> {
        let all = std::fs::read_dir(to.join(dir)).unwrap();
        all.map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect()
    };
    assert_eq!(
        (names("lib"), names("lib/lean")),
        (vec!["lean".into()], vec!["core.slean".into()])
    );
    std::fs::create_dir_all(to.join("below")).unwrap();
    std::fs::write(to.join("below/file"), "").unwrap();
    let mut inputs: Vec<String> = files_below(&of(&to))
        .unwrap()
        .iter()
        .map(|p| p.to_string().as_str().to_string())
        .collect();
    inputs.sort();
    let want = ["below/file", "lib/lean/core.slean"].map(|p| to.join(p).display().to_string());
    assert_eq!(inputs, want);
    remove_dir_all_if_exists(&of(&to)).unwrap();
    assert!(!to.exists() && from.join("lib/lean/core.slean").exists());
    std::fs::remove_dir_all(&top).unwrap();
}
