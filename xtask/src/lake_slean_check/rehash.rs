//! Step 135 (spec 017 FR50): a module's file that somebody has put another build's in the place of. With `.olean` files `lake build` believes the
//! `.hash` file beside it and replays what imports the module, and `lake build --rehash` reads the file and builds
//! that again, both as stock Lake. A `.slean` says itself what stands for the module, so each build sees that it's another. And one that was damaged is built
//! again, by `--rehash` too.

use super::{comparable, reference_lake, run_in, write};
use slean_pack::lake_traces;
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

/// The module pack at `other` with Lake's records of the one at `own`, in the place of that one.
fn stand_in(own: &Path, other: &Path) -> Result<(), String> {
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", own.display());
    let records = lake_traces::read_pack(own).ok_or("a pack without Lake's records")?;
    std::fs::remove_file(own).map_err(|e| at(&e))?;
    std::fs::copy(other, own).map_err(|e| at(&e))?;
    lake_traces::fill_pack(own, &records).map_err(|e| at(&e))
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
    // (with `.slean` files the first build builds `B` again, too, and says what the second one of stock Lake says)
    let sees_it = [&stock[1], &stock[2], &stock[2]];
    let believes = [&stock[0], &stock[1], &stock[2]];
    for (side, pack, stock) in [("packs", "1", sees_it), ("no-packs", "0", believes)] {
        let own = said_by(side, lake, &[sysroot, ("SLEAN_PACK", pack)])?;
        for (i, (own, stock)) in own.iter().zip(stock).enumerate() {
            if own != stock {
                wrong.push(format!(
                    "SLEAN_PACK={pack}, build {}: slean {own:#?}\nstock Lake {stock:#?}",
                    i + 1
                ));
            }
        }
    }
    let ws = scratch.join("packs/one/w");
    let file = ws.join(".lake/build/lib/lean/A.slean");
    let at = |e: std::io::Error| format!("{}: {e}", file.display());
    let mut bytes = std::fs::read(&file).map_err(at)?;
    let whole = lake_traces::without_lake_records(bytes.clone()).len();
    bytes[whole - 1] ^= 1;
    std::fs::write(&file, bytes).map_err(at)?;
    let o = run_in(&ws, lake, &["build", "--rehash"], &[sysroot])?;
    if o.code != 0 || !o.out.contains("Built A ") || !slean_pack::install::is_whole(&file) {
        wrong.push(format!(
            "a damaged module with --rehash: {}{}",
            o.out, o.err
        ));
    }
    Ok(wrong)
}
