//! `cargo xtask slean-pack-toolchain` (spec 035 FR8, spec 017 FR53): a toolchain with its Lean
//! core held as released, one package pack.

use std::path::{Path, PathBuf};

pub const PACK_TOOLCHAIN_USAGE: &str = "  slean-pack-toolchain [--toolchain DIR] [--out DIR]
      spec 035 FR8, spec 017 FR53: OUT (default target/slean-pack-toolchain), the toolchain DIR
      (default target/slean-toolchain) with its Lean core held as released: its files hard links
      to DIR's (copies across file systems), lib/lean's module files replaced by one package
      pack, lib/lean/core.slean, compact as the release ships it (about 3.3 GB of memory and two
      minutes). `oracle lean-tests --slean OUT/bin/lean` then runs the corpus with every core
      import read from it, its first run making it raw.
";

pub fn pack_toolchain(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let mut from = root.join("target/slean-toolchain");
    let mut out = root.join("target/slean-pack-toolchain");
    while let Some(a) = args.next() {
        match a.as_str() {
            "--toolchain" => from = PathBuf::from(args.next().ok_or("--toolchain DIR")?),
            "--out" => out = PathBuf::from(args.next().ok_or("--out DIR")?),
            _ => {
                return Err(format!(
                    "slean-pack-toolchain: unknown argument {a}\n{PACK_TOOLCHAIN_USAGE}"
                ));
            }
        }
    }
    let summary = pack_toolchain_into(&from, &out)?;
    println!("slean-pack-toolchain: {summary}");
    Ok(())
}

/// spec 035 FR8, spec 017 FR53: `out` made `from`'s toolchain with its Lean core held as
/// released: its files hard links to `from`'s (slean_oracle::fetch::link_tree), lib/lean's
/// module files replaced by one package pack, lib/lean/core.slean, compact (release::core_pack);
/// a line saying what was replaced and how long it took. The default-path canary's release
/// layout (spec 004 FR49) is made by it.
pub(crate) fn pack_toolchain_into(from: &Path, out: &Path) -> Result<String, String> {
    if !from.join("bin/lean").is_file() {
        return Err(format!(
            "{}: no toolchain: run `cargo xtask slean` first",
            from.display()
        ));
    }
    let _ = std::fs::remove_dir_all(out);
    slean_oracle::fetch::link_tree(from, out)?;
    // spec 004 FR31: a `cargo xtask slean` toolchain holds its core as released already (one pack,
    // no module file); its files are links to `from`'s, which a pack written here would overwrite.
    let lib = out.join("lib/lean");
    if lib.join(slean_pack::install::CORE).is_file() && !has_module_files(&lib) {
        return Ok(format!(
            "{}: {} holds its Lean core as released already ({}): nothing to pack",
            out.display(),
            from.display(),
            slean_pack::install::CORE
        ));
    }
    let started = std::time::Instant::now();
    let c = crate::release::core_pack(out, None)?;
    Ok(format!(
        "{}: {} modules' files ({} MB) replaced by {} ({} MB raw, {} MB compact) in {:.0} s",
        out.display(),
        c.modules,
        c.files / 1_000_000,
        slean_pack::install::CORE,
        c.raw / 1_000_000,
        c.compact / 1_000_000,
        started.elapsed().as_secs_f64()
    ))
}

/// Whether `lib` (a toolchain's `lib/lean`) holds a module's files: Lean's parts, or a module's
/// `.slean` (but the core's pack).
fn has_module_files(lib: &Path) -> bool {
    let mut files = Vec::new();
    crate::util::walk(lib, &mut files);
    files.iter().any(|f| {
        let name = f
            .file_name()
            .map(|n| n.to_string_lossy())
            .unwrap_or_default();
        name != slean_pack::install::CORE && [".olean", ".slean"].iter().any(|x| name.ends_with(x))
    })
}

#[cfg(test)]
mod tests {
    /// spec 004 FR31, spec 035 FR8: a toolchain that holds its core as released (one pack, no module
    /// file) is linked as it is, its pack never written (its files are links to the toolchain's, and
    /// a cached core's); one with a module's files is packed.
    #[test]
    fn a_packed_toolchain_is_linked_as_it_is() {
        let d = std::env::temp_dir().join(format!("slean-pack-tc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (from, out) = (d.join("tc"), d.join("out"));
        std::fs::create_dir_all(from.join("bin")).unwrap();
        std::fs::write(from.join("bin/lean"), "lean").unwrap();
        let lib = from.join("lib/lean");
        std::fs::create_dir_all(lib.join("Init")).unwrap();
        std::fs::write(lib.join(slean_pack::install::CORE), "pack").unwrap();
        std::fs::write(lib.join("Init/Prelude.ilean"), "ilean").unwrap();
        let said = super::pack_toolchain_into(&from, &out).unwrap();
        assert!(said.contains("nothing to pack"), "{said}");
        assert_eq!(
            std::fs::read_to_string(out.join("lib/lean").join(slean_pack::install::CORE)).unwrap(),
            "pack"
        );
        assert!(!super::has_module_files(&lib));
        std::fs::write(lib.join("Init/Prelude.slean"), "module").unwrap();
        assert!(super::has_module_files(&lib));
        let _ = std::fs::remove_dir_all(&d);
    }
}
