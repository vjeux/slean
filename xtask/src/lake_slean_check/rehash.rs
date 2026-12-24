//! Step 135 (spec 017 FR50): a module's file that is another build's, under the hash of the one it
//! replaces. `lake build` believes the record and replays what imports it, and `lake build --rehash` reads the file and builds
//! that again, both as stock Lake.

use super::{comparable, reference_lake, run_in, write};
use slean_pack::{adapter, format::SectionKind, install, lake_traces, raw::Pack};
use std::path::Path;

/// A workspace whose module `B` imports `A`, where `A.x` is `n`.
fn sources(ws: &Path, n: u32) -> Result<(), String> {
    let toml = "name = \"w\"\ndefaultTargets = [\"W\"]\n[[lean_lib]]\nname = \"W\"\nroots = [\"A\", \"B\"]\n";
    for (name, text) in [
        ("lean-toolchain", crate::util::TOOLCHAIN_FILE.to_string()),
        ("lakefile.toml", toml.to_string()),
        ("A.lean", format!("def A.x := {n}\n")),
        ("B.lean", "import A\n#eval A.x\n".to_string()),
    ] {
        write(&ws.join(name), &text)?;
    }
    Ok(())
}

/// The module pack at `other` with the hashes and Lake's records of the one at `own`, in the place of that one: a whole pack,
/// whose content id is right.
fn stand_in(own: &Path, other: &Path) -> Result<(), String> {
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", own.display());
    let of = |f: &Path| install::open(f).map_err(|e| at(&e));
    let (as_own, as_other) = (of(own)?, of(other)?);
    let hashes = |p| -> Result<Vec<u8>, String> {
        let (bytes, _) = Pack::section(p, SectionKind::PartHashes).map_err(|e| at(&e))?;
        Ok(bytes.to_vec())
    };
    let (its, others) = (hashes(&as_own)?, hashes(&as_other)?);
    if adapter::part_hashes(&as_own) == adapter::part_hashes(&as_other) || its.len() != others.len()
    {
        return Err("the two builds' parts have the same hashes".into());
    }
    let mut bytes = std::fs::read(other).map_err(|e| at(&e))?;
    let place = bytes.windows(others.len()).position(|w| w == others);
    let place = place.ok_or("a pack without its hashes")?;
    bytes[place..place + its.len()].copy_from_slice(&its);
    let records = lake_traces::read_pack(own).ok_or("a pack without Lake's records")?;
    std::fs::remove_file(own).map_err(|e| at(&e))?;
    std::fs::write(own, crate::damage_check::sealed_again(bytes)).map_err(|e| at(&e))?;
    of(own)?;
    lake_traces::fill_pack(own, &records).map_err(|e| at(&e))?;
    Ok(())
}

/// What is wrong.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let said_by = |side: &str, lake: &Path, env: &[(&str, &str)]| -> Result<_, String> {
        let (one, two) = (
            scratch.join(side).join("one/w"),
            scratch.join(side).join("two/w"),
        );
        for (ws, n) in [(&one, 1), (&two, 2)] {
            sources(ws, n)?;
            let o = run_in(ws, lake, &["build"], env)?;
            if o.code != 0 {
                return Err(format!("{side}: {}{}", o.out, o.err));
            }
        }
        let lib = |ws: &Path, f: &str| ws.join(".lake/build/lib/lean").join(f);
        let pack = lib(&one, "A.slean");
        if pack.is_file() {
            stand_in(&pack, &lib(&two, "A.slean"))?;
        } else {
            let file = lib(&one, "A.olean");
            std::fs::remove_file(&file)
                .and_then(|()| std::fs::copy(lib(&two, "A.olean"), &file))
                .map_err(|e| format!("{}: {e}", file.display()))?;
        }
        [&["build"][..], &["build", "--rehash"], &["build"]]
            .map(|args| run_in(&one, lake, args, env).map(|o| comparable(&o, &one)))
            .into_iter()
            .collect::<Result<Vec<_>, String>>()
    };
    let stock = said_by("stock", &reference_lake()?, &[super::REFERENCE])?;
    let printed = |i: usize, x: &str| stock[i].1.iter().any(|l| l.ends_with(&format!(": {x}")));
    if !(printed(0, "1") && printed(1, "2") && printed(2, "2")) {
        return Err(format!(
            "stock Lake's builds say something else: {stock:#?}"
        ));
    }
    let mut wrong = Vec::new();
    for (side, pack) in [("packs", "1"), ("no-packs", "0")] {
        let own = said_by(side, lake, &[sysroot, ("SLEAN_PACK", pack)])?;
        for (i, (own, stock)) in own.iter().zip(&stock).enumerate() {
            if own != stock {
                wrong.push(format!(
                    "SLEAN_PACK={pack}, build {}: slean {own:#?}\nstock Lake {stock:#?}",
                    i + 1
                ));
            }
        }
    }
    Ok(wrong)
}
