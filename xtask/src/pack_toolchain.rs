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
