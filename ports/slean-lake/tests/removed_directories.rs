//! spec 010 FR94: what Lake's commands remove (`Lake.removeDirAllIfExists`). On slean-rt alone.
#![cfg(unix)]

// The C entries of Lean's CaDiCaL bindings, which the binary links from slean-cadical, and those of slean-lean's functions.
use slean_cadical as _;
use slean_lean_capi as _;

use lean_obj::LString;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use slean_lake::util::io::remove_dir_all_if_exists;
use std::os::unix::fs::symlink;
use std::path::Path;

/// spec 010 FR94: `removeDirAllIfExists` removes a link and leaves what it leads to, where the build directory, the cache or
/// a package is one, and where it's in one. What isn't there is no error. Red first: what a link led to was emptied.
#[test]
fn what_lake_removes_is_never_what_a_link_leads_to() {
    // SAFETY: initializes slean-rt once for the test process, which has this test alone.
    unsafe { slean_rt::lean::lean_initialize_runtime_module() };
    let remove = |p: &str| remove_dir_all_if_exists(&FilePath::mk(LString::new(p))).is_ok();
    let top = std::env::temp_dir().join(format!("slean-lake-links-{}", std::process::id()));
    let (there, build) = (top.join("there"), top.join("build"));
    std::fs::create_dir_all(&there).unwrap();
    std::fs::write(there.join("file"), "kept").unwrap();
    symlink(&there, top.join("another")).unwrap();
    let is_there = || std::fs::read_to_string(there.join("file")).is_ok_and(|text| text == "kept");
    let is_gone = |p: &Path| p.symlink_metadata().is_err();
    for to in ["there", "another", "there/file", "nowhere", "."] {
        for end in ["", "/", "///"] {
            symlink(to, &build).unwrap();
            let done = remove(&format!("{}{end}", build.display()));
            assert!(done && is_gone(&build) && is_there(), "{to}, {end:?}");
        }
        std::fs::create_dir_all(build.join("lib")).unwrap();
        symlink(top.join(to), build.join("lib/link")).unwrap();
        let done = remove(build.to_str().unwrap());
        assert!(done && is_gone(&build) && is_there(), "{to}, inside");
    }
    assert!(remove(build.to_str().unwrap()), "what isn't there");
    std::fs::remove_dir_all(&top).unwrap();
}
