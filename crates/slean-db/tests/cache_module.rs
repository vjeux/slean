//! spec 038 FR7: a module's writer puts its part files in the region cache as it has them, so
//! that the modules importing it map them with nothing decoded.

use slean_db::values;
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

/// spec 038 FR7: `native::cache_module` writes a module's parts, as given, as its cache entry
/// under its content id (one archive, each part read back byte for byte), once.
#[test]
fn a_written_module_is_cached_as_written() {
    let tmp = std::env::temp_dir().join(format!("slean-cache-module-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    // A cache home of the test's own; `cache` is its region cache.
    let home = tmp.join("cache-home");
    let cache = slean_config::cache_dir_in(&home, "regions");
    // SAFETY: the test's only thread at this point; the cache root is read once, after this.
    unsafe { std::env::set_var("XDG_CACHE_HOME", &home) };
    let stem = lib_lean().join("Init").join("Prelude");
    let parts: Vec<(String, Vec<u8>)> = values::DATA_SUFFIXES
        .iter()
        .chain(values::IR_SUFFIXES.iter())
        .filter_map(|s| {
            let b = std::fs::read(format!("{}{s}", stem.display())).ok()?;
            Some((s.to_string(), b))
        })
        .collect();
    assert!(parts.iter().any(|(s, _)| s == ".olean"));
    let enc = values::encode_parts(vec![values::PartsModule {
        name: vec!["Init".into(), "Prelude".into()],
        path: stem.with_extension("olean"),
        parts: parts.clone(),
    }])
    .unwrap();
    let id = values::modules(&enc).unwrap()[0].id;
    assert!(slean_db::native::cache_module(&id, &parts));
    let hex: String = id.iter().map(|b| format!("{b:02x}")).collect();
    let dir = cache.join(&hex);
    let archive = dir.join(".slean-regions");
    let names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(names, vec![".slean-regions".to_string()]);
    for (s, b) in &parts {
        let got = slean_olean::archive::read_content_addressed(&dir.join(format!("m{s}")));
        assert_eq!(got.as_deref(), Some(&b[..]), "{s}");
    }
    // Once: a second writer of the same module finds it cached.
    let written = std::fs::metadata(&archive).unwrap().modified().unwrap();
    assert!(slean_db::native::cache_module(&id, &parts));
    assert_eq!(
        std::fs::metadata(&archive).unwrap().modified().unwrap(),
        written
    );
    std::fs::remove_dir_all(&tmp).unwrap();
}
