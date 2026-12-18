//! spec 017 FR45: a store-only toolchain's core module part files read as the files would, at their
//! stock paths (`native::held_part`, what `realPath`, `metadata` and `readModuleData` ask).

use slean_db::native::{STORE_FILE, held_part, held_part_bytes, held_part_meta};
use slean_db::values;
use slean_olean::closure::{SearchPath, mod_name, open_closure};
use std::path::PathBuf;

fn lib_lean() -> PathBuf {
    let root = match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    };
    root.join("lib").join("lean")
}

/// spec 017 FR45: in a directory whose `.store.slean` holds part of the Lean core and no module
/// file, a held module part's stock path is served: by the store, with the stock file's size and
/// the store's modification time, its bytes the stock file's (byte for byte, spec 017 FR41); the
/// IR parts too; a module the store does not hold, or a file that is not a part, is not served.
#[test]
fn a_store_held_part_reads_as_its_file() {
    let stock = lib_lean();
    let tmp = std::env::temp_dir().join(format!("slean-db-held-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let dir = tmp.join("lib");
    std::fs::create_dir_all(&dir).unwrap();
    let closure = open_closure(
        &SearchPath::new(vec![stock.clone()]),
        &[mod_name("Init.Core")],
    )
    .unwrap();
    let store = values::to_file(values::encode(&closure).unwrap()).unwrap();
    let store_path = dir.join(STORE_FILE);
    std::fs::write(&store_path, store).unwrap();
    let mtime = std::fs::metadata(&store_path).unwrap().modified().unwrap();
    let search = || vec![dir.clone()];
    let mut served = 0;
    for part in [
        "Init/Core.olean",
        "Init/Prelude.olean",
        "Init/Core.ir",
        "Init/Core.ir.sig",
    ] {
        let want = match std::fs::read(stock.join(part)) {
            Ok(b) => b,
            // A toolchain without IR files for the module: nothing to compare.
            Err(_) if part.contains(".ir") => continue,
            Err(e) => panic!("{part}: {e}"),
        };
        let path = dir.join(part);
        let (held, module, suffix) = held_part(&path, &search).expect("held by the store");
        assert_eq!(held.path(), store_path.as_path());
        let stem = part.split('.').next().unwrap();
        assert_eq!(module, stem.replace('/', "."));
        assert_eq!(suffix, &part[stem.len()..]);
        let bytes = held_part_bytes(&path, &search).expect("its bytes");
        assert!(*bytes == *want, "{part}: the stock file's bytes");
        assert_eq!(
            held_part_meta(&path, true, &search),
            Some((want.len() as u64, mtime))
        );
        assert_eq!(held_part_meta(&path, false, &search), Some((0, mtime)));
        served += 1;
    }
    assert!(served >= 2);
    assert!(held_part(&dir.join("Init/NotAModule.olean"), &search).is_none());
    assert!(
        held_part(&dir.join("Init/Core.lean"), &search).is_none(),
        "not a part"
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

/// spec 017 FR46 (a library slean built from source, `xtask slean --library-from-source`: each
/// module's own `.slean` where its `.olean` would be, and no module part file): a module's part paths
/// are served by its own `.slean`, with the stock file's size and the `.slean`'s modification time,
/// its bytes the stock file's; a module with no `.slean` is not served. Red first: TorchLean's
/// floatlib checked `realPath (← findOLean m)` under the toolchain's `lib/lean`, and every core
/// module read as missing.
#[test]
fn an_own_slean_part_reads_as_its_file() {
    let stock = lib_lean();
    let tmp = std::env::temp_dir().join(format!("slean-db-held-own-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let dir = tmp.join("lib");
    std::fs::create_dir_all(dir.join("Init")).unwrap();
    // `Init.Coe` imports `Init.Prelude` alone: its closure is the two, `Init.Coe` last.
    let closure = open_closure(
        &SearchPath::new(vec![stock.clone()]),
        &[mod_name("Init.Coe")],
    )
    .unwrap();
    let own_path = dir.join("Init/Coe.slean");
    std::fs::write(
        &own_path,
        values::to_file(values::encode(&closure[1..]).unwrap()).unwrap(),
    )
    .unwrap();
    let mtime = std::fs::metadata(&own_path).unwrap().modified().unwrap();
    let search = || vec![dir.clone()];
    let mut served = 0;
    // `.olean` twice while `.ir` waits (Lake reads a module's `.olean` again after an import read
    // it: tests/lake/tests/builtin-lint-module).
    for part in ["Init/Coe.olean", "Init/Coe.olean", "Init/Coe.ir"] {
        let want = match std::fs::read(stock.join(part)) {
            Ok(b) => b,
            // A toolchain without IR files for the module: nothing to compare.
            Err(_) if part.contains(".ir") => continue,
            Err(e) => panic!("{part}: {e}"),
        };
        let path = dir.join(part);
        let (held, _, suffix) = held_part(&path, &search).expect("held by its own .slean");
        assert_eq!(held.path(), own_path.as_path());
        assert_eq!(suffix, &part[part.find('.').unwrap()..]);
        let bytes = held_part_bytes(&path, &search).expect("its bytes");
        assert!(*bytes == *want, "{part}: the stock file's bytes");
        assert_eq!(
            held_part_meta(&path, true, &search),
            Some((want.len() as u64, mtime))
        );
        served += 1;
    }
    assert!(served >= 1);
    assert!(
        held_part(&dir.join("Init/Prelude.olean"), &search).is_none(),
        "no .slean of its own, no store"
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

/// spec 017 FR50: a module's own `.slean` that is a module pack serves its part paths as its
/// value store does: every part read one by one (the module decoded once for its parts, each part
/// handed out once), and a part read again, its bytes the stock file's.
#[test]
fn an_own_module_pack_part_reads_as_its_file() {
    let stock = lib_lean();
    let tmp = std::env::temp_dir().join(format!("slean-db-held-pack-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let dir = tmp.join("lib");
    std::fs::create_dir_all(dir.join("Init")).unwrap();
    let olean = stock.join("Init/Coe.olean");
    let img = slean_olean::image::Image::open_module(&olean).unwrap();
    let sig = olean.with_extension("ir.sig");
    let ir = sig.exists().then(|| {
        slean_olean::image::Image::open_chain(&[sig.clone(), olean.with_extension("ir")]).unwrap()
    });
    let pack = slean_pack::adapter::module_pack("Init.Coe", &img, ir.as_ref(), Vec::new()).unwrap();
    let own_path = dir.join("Init/Coe.slean");
    std::fs::write(&own_path, pack).unwrap();
    let search = || vec![dir.clone()];
    let mut parts: Vec<String> = Vec::new();
    for s in [
        ".olean",
        ".olean.server",
        ".olean.private",
        ".ir.sig",
        ".ir",
    ] {
        if stock.join(format!("Init/Coe{s}")).exists() {
            parts.push(format!("Init/Coe{s}"));
        }
    }
    // The first part twice while the others wait (Lake reads a module's `.olean` again after an
    // import read it: tests/lake/tests/builtin-lint-module), then each part once, then the first
    // again.
    let mut order = vec![parts[0].clone()];
    order.extend(parts.iter().cloned());
    order.push(parts[0].clone());
    for part in &order {
        let want = std::fs::read(stock.join(part)).unwrap();
        let path = dir.join(part);
        let (held, _, _) = held_part(&path, &search).expect("held by its own .slean");
        assert_eq!(held.path(), own_path.as_path());
        let bytes = held_part_bytes(&path, &search).expect("its bytes");
        assert!(*bytes == *want, "{part}: the stock file's bytes");
    }
    let _ = std::fs::remove_dir_all(&tmp);
}

/// spec 017 FR45: a module pack written without its IR (its compilation postponed:
/// `leanir` writes the `.ir` beside it) holds no `.ir` file, so that Lake rebuilds the IR when that
/// file is gone; its `.olean` is held, nothing decoded.
#[test]
fn a_module_pack_without_its_ir_holds_no_ir_file() {
    let stock = lib_lean();
    let tmp = std::env::temp_dir().join(format!("slean-db-held-noir-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let dir = tmp.join("lib");
    std::fs::create_dir_all(dir.join("Init")).unwrap();
    let img = slean_olean::image::Image::open_module(&stock.join("Init/Coe.olean")).unwrap();
    let pack = slean_pack::adapter::module_pack("Init.Coe", &img, None, Vec::new()).unwrap();
    std::fs::write(dir.join("Init/Coe.slean"), pack).unwrap();
    let search = || vec![dir.clone()];
    assert!(held_part_meta(&dir.join("Init/Coe.olean"), false, &search).is_some());
    assert!(held_part_meta(&dir.join("Init/Coe.ir"), false, &search).is_none());
    assert!(held_part_meta(&dir.join("Init/Coe.ir.sig"), false, &search).is_none());
    let _ = std::fs::remove_dir_all(&tmp);
}

/// spec 017 FR45, FR44: a part held in its module's own `.slean` exists, with the `.slean`'s
/// modification time, without the module being decoded (not a `.slean` at all there still
/// answers): `System.FilePath.pathExists` asks only this. Its size decodes the module (refused for
/// bytes that are no `.slean`): only `IO.FS.metadata` asks it. An import checks the file system
/// itself before reading the module natively (slean-lean's `module_data::on_disk`), never through
/// these served files, which decoded the module in every process (gruszka-verify, Dec 17: an EthLib
/// import 0.9 s to 309-453 s).
#[test]
fn an_own_slean_part_exists_without_a_decode() {
    let tmp = std::env::temp_dir().join(format!("slean-db-own-exists-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let dir = tmp.join("A");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("B.slean"), b"not a .slean").unwrap();
    let olean = dir.join("B.olean");
    let none = || Vec::new();
    let (size, mtime) = held_part_meta(&olean, false, &none).expect("held by its own .slean");
    assert_eq!(size, 0);
    assert_eq!(
        mtime,
        std::fs::metadata(dir.join("B.slean"))
            .unwrap()
            .modified()
            .unwrap()
    );
    assert!(
        held_part_meta(&olean, true, &none).is_none(),
        "the size decodes"
    );
    assert!(held_part_meta(&dir.join("C.olean"), false, &none).is_none());
    std::fs::remove_dir_all(&tmp).unwrap();
}
