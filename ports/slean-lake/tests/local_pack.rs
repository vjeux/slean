//! spec 017 FR61, DEC-13: standalone unit tests for `slean-lake`'s local package pack driver
//! (`note_module_built`, `compact_touched_packages`, `flush_on_exit`, `end_at_signals`).

#[path = "../src/build/local_pack.rs"]
mod local_pack;

use slean_olean::image::{Image, Part};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_pack::{adapter, local_pack as sp_local, mem_store, records};
use std::path::{Path, PathBuf};

struct Empty;
impl ObjGraph for Empty {
    type Id = usize;
    fn node(&self, id: usize) -> slean_olean::Result<Node<'_, usize>> {
        Ok(match id {
            0 => Node::Ctor {
                tag: 0,
                fields: vec![Child::Obj(1); 5],
                scalars: &[0; 8],
            },
            _ => Node::Array(vec![]),
        })
    }
}

fn make_pack(dotted: &str, tag: u8) -> Vec<u8> {
    let githash = format!("{:040x}", tag as u64 + 1);
    let bytes = Compactor::new(0x1000_0000)
        .write_part(
            &Empty,
            Child::Obj(0),
            "4.36.0",
            &githash,
            slean_olean::header::FLAG_GMP,
            2,
        )
        .unwrap();
    let img = Image::from_parts(vec![
        Part::from_vec(PathBuf::from(format!("{dotted}.olean")), bytes.clone()).unwrap(),
    ])
    .unwrap();
    let extra = vec![adapter::part_hashes_section(records::part_hashes_record(
        &[(".olean".to_string(), bytes)],
    ))];
    adapter::module_pack(dotted, &img, None, extra).unwrap()
}

/// spec 017 FR61: `package_of_slean` extracts `(lib_dir, pkg_name)` from `.lake/build/lib/lean/`.
#[test]
fn package_of_slean_extracts_lib_dir_and_pkg_name() {
    let p = Path::new("/ws/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Nat.slean");
    let (lib, pkg) = sp_local::package_of_slean(p).unwrap();
    assert_eq!(
        lib,
        Path::new("/ws/.lake/packages/mathlib/.lake/build/lib/lean")
    );
    assert_eq!(pkg, "mathlib");
    assert!(sp_local::package_of_slean(Path::new("/tmp/plain/Foo.slean")).is_none());
}

/// spec 017 FR61: `compact_touched_packages` compacts packages recorded via `note_module_built`
/// once loose overlays exceed `threshold`.
#[test]
fn compact_touched_packages_compacts_past_threshold() {
    let root = std::env::temp_dir().join(format!("slean-lake-lp-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lib = root.join("MyPkg/.lake/build/lib/lean");
    std::fs::create_dir_all(lib.join("MyPkg")).unwrap();
    for i in 0..3u8 {
        let p = lib.join(format!("MyPkg/M{i}.slean"));
        std::fs::write(&p, make_pack(&format!("MyPkg.M{i}"), i)).unwrap();
        local_pack::note_module_built(&p);
    }
    let compacted = local_pack::compact_touched_packages(2);
    assert_eq!(compacted.len(), 1);
    assert_eq!(compacted[0].overlays_compacted, 3);
    assert!(sp_local::package_pack_path(&lib, "MyPkg").is_file());
    assert!(sp_local::list_loose_overlays(&lib).is_empty());
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 017 FR61: `flush_on_exit` flushes buffered in-memory modules from `mem_store::global()`
/// into `<Pkg>.package.slean` and is idempotent on repeat calls.
#[test]
fn flush_on_exit_flushes_mem_store_once_and_is_idempotent() {
    let root = std::env::temp_dir().join(format!("slean-lake-flush-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lib = root.join("FlushPkg/.lake/build/lib/lean");
    std::fs::create_dir_all(&lib).unwrap();
    mem_store::global()
        .put_module(&lib, "FlushPkg", "FlushPkg.A", make_pack("FlushPkg.A", 1))
        .unwrap();
    assert!(mem_store::global().total_bytes() > 0);
    local_pack::flush_on_exit();
    assert_eq!(mem_store::global().total_bytes(), 0);
    assert!(sp_local::package_pack_path(&lib, "FlushPkg").is_file());
    // Second call is a no-op.
    local_pack::flush_on_exit();
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 017 FR61, DEC-13, spec 031 FR125: receiving `SIGTERM` while compiled modules are buffered in
/// RAM flushes them into `<Pkg>.package.slean` before the signal ends the process.
#[cfg(unix)]
#[test]
fn signal_flush_persists_in_memory_pack_on_sigterm() {
    use std::io::{BufRead, BufReader};
    use std::process::{Command, Stdio};

    const CHILD_ENV: &str = "LOCAL_PACK_SIG_CHILD_LIB";
    if let Ok(lib_str) = std::env::var(CHILD_ENV) {
        let lib = PathBuf::from(lib_str);
        std::fs::create_dir_all(&lib).unwrap();
        mem_store::global()
            .put_module(&lib, "SigPkg", "SigPkg.M", make_pack("SigPkg.M", 7))
            .unwrap();
        local_pack::end_at_signals(|| {});
        println!("READY");
        std::thread::sleep(std::time::Duration::from_secs(30));
        panic!("child was not terminated by SIGTERM");
    }

    let root = std::env::temp_dir().join(format!("slean-lake-sigterm-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lib = root.join("SigPkg/.lake/build/lib/lean");
    let exe = std::env::current_exe().unwrap();
    let mut child = Command::new(exe)
        .args([
            "--exact",
            "signal_flush_persists_in_memory_pack_on_sigterm",
            "--nocapture",
        ])
        .env(CHILD_ENV, &lib)
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .unwrap();

    let mut reader = BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();
    loop {
        line.clear();
        let n = reader.read_line(&mut line).unwrap();
        assert!(n > 0, "child exited before signaling READY");
        if line.trim() == "READY" {
            break;
        }
    }
    assert!(
        !sp_local::package_pack_path(&lib, "SigPkg").exists(),
        "must still be RAM-only before SIGTERM"
    );

    let status = Command::new("kill")
        .args(["-TERM", &child.id().to_string()])
        .status()
        .unwrap();
    assert!(status.success());

    let exit = child.wait().unwrap();
    use std::os::unix::process::ExitStatusExt as _;
    assert_eq!(exit.signal(), Some(15), "SIGTERM ends it after the flush");
    let pkg_path = sp_local::package_pack_path(&lib, "SigPkg");
    assert!(pkg_path.is_file(), "SIGTERM flushed SigPkg.package.slean");
    let pack = adapter::open_mapped(&pkg_path).unwrap();
    assert_eq!(adapter::module_names(&pack).unwrap(), vec!["SigPkg.M"]);
    let _ = std::fs::remove_dir_all(&root);
}
