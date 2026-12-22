//! spec 015 FR4: the files holding the IR of a package's modules, for the ahead-of-time library
//! (`aot::AotWorkspace::scan`). On its own (std and slean-pack's header test), so that a test
//! needs no Lean runtime (tests/aot_scan.rs).

use std::collections::HashMap;
use std::path::{Path, PathBuf};

/// Whether `path` is a module pack (spec 017 FR50), from its first bytes.
pub fn is_module_pack(path: &Path) -> bool {
    let mut magic = [0u8; 16];
    std::fs::File::open(path)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut magic))
        .is_ok()
        && slean_pack::raw::is_pack(&magic)
        && magic[12] == slean_pack::format::Profile::Module as u8
}

/// Whether `path` is a package pack (spec 017 DEC-13: `<Pkg>.package.slean`, a package's module
/// packs compacted into one), from its first bytes.
fn is_package_pack(path: &Path) -> bool {
    let mut magic = [0u8; 16];
    std::fs::File::open(path)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut magic))
        .is_ok()
        && slean_pack::raw::is_pack(&magic)
        && magic[12] == slean_pack::format::Profile::Package as u8
}

/// The modules under `lib_dir` with the file holding each one's IR (spec 015 FR4): its `.ir`,
/// else its `.olean`, else, for a module pack, the `.olean` path the pack stands for, else, for a
/// module a package pack holds (spec 017 DEC-13: every module of a package past 64 once its build
/// compacts them), the `.olean` path it stands for too.
pub fn module_ir_files(lib_dir: &Path) -> HashMap<String, PathBuf> {
    let mut found: HashMap<String, PathBuf> = HashMap::new();
    let mut package_packs = Vec::new();
    let mut stack = vec![lib_dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let path = e.path();
            if path.is_dir() {
                stack.push(path);
                continue;
            }
            let Ok(rel) = path.strip_prefix(lib_dir) else {
                continue;
            };
            let rel = rel.to_string_lossy().replace('\\', "/");
            // A module's `.ir` wins over its `.olean` (the module system's IR file). A
            // module pack (`lean -o M.slean`, spec 017 FR50: what slean's `lake build`
            // writes, with no `.olean` and no `.ir`) holds the module's IR: it stands
            // for the `.olean` path its imports report (`note_olean_read`), whose IR
            // hash is the pack's identity (FR4).
            if let Some(stem) = rel.strip_suffix(".ir") {
                found.insert(stem.to_string(), path.clone());
            } else if let Some(stem) = rel.strip_suffix(".olean") {
                found.entry(stem.to_string()).or_insert(path.clone());
            } else if let Some(stem) = rel.strip_suffix(".slean")
                && is_module_pack(&path)
            {
                found
                    .entry(stem.to_string())
                    .or_insert(path.with_extension("olean"));
            } else if rel.ends_with(".slean") && is_package_pack(&path) {
                package_packs.push(path);
            }
        }
    }
    // A package pack's modules, after the files: a module rebuilt since the compaction (its own
    // module pack, its files) is held by those, which win.
    for pack in package_packs {
        let Some(names) = slean_pack::adapter::open_mapped(&pack)
            .and_then(|p| slean_pack::adapter::module_names(&p).ok())
        else {
            continue;
        };
        for key in names {
            let stem = slean_base::modname::stem(&key);
            let olean = lib_dir.join(format!("{stem}.olean"));
            found.entry(stem).or_insert(olean);
        }
    }
    found
}
