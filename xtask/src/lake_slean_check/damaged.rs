//! Step 148 (spec 017 FR22, FR74): a module's own file that was damaged after its build, by a disk or by hand, its size kept or not:
//! `lake build` builds that module again and no other, and it's what it was. As `.slean` files and as `.olean` files.
//! (Stock Lake looks at whether a file is there, and stock Lean at what it begins with. So what's right here is written down.)

use super::{Outcome, run_in, write};
use std::path::Path;

/// What is wrong with what `lake`, whose toolchain `sysroot` names, does with damaged files.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    for (form, pack) in [("slean", "1"), ("olean", "0")] {
        let ws = scratch.join(form);
        let _ = std::fs::remove_dir_all(&ws);
        write(
            &ws.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"W\"]\n\n[[lean_lib]]\nname = \"W\"\n",
        )?;
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(&ws.join("W.lean"), "import W.A\nimport W.B\n")?;
        write(
            &ws.join("W/A.lean"),
            "theorem W.a (n : Nat) : n + 0 = n := rfl\n",
        )?;
        write(&ws.join("W/B.lean"), "def W.b := 2\n")?;
        let build = || run_in(&ws, lake, &["build"], &[sysroot, ("SLEAN_PACK", pack)]);
        let said = |o: &Outcome| format!("exit {}\n{}{}", o.code, o.out, o.err);
        let first = build()?;
        if first.code != 0 {
            return Err(format!("the first build: {}", said(&first)));
        }
        let file = ws.join(format!(".lake/build/lib/lean/W/A.{form}"));
        let read = || std::fs::read(&file).map_err(|e| format!("{}: {e}", file.display()));
        let whole = read()?;
        // (a `.slean` file has Lake's records too, with the times when they were written: its content id names the rest)
        let content = |bytes: &[u8]| match form {
            "slean" => bytes.get(48..80).map(<[u8]>::to_vec),
            _ => Some(bytes.to_vec()),
        };
        // (one that its content id covers: not between two of its sections, for one)
        let middle = match form {
            "slean" => middle_of_names(&whole)?,
            _ => whole.len() * 3 / 5,
        };
        let with_another_byte = |at: usize| {
            let mut b = whole.clone();
            b[at] ^= 1;
            b
        };
        for (what, now) in [
            ("another first byte", with_another_byte(0)),
            ("another byte in the middle", with_another_byte(middle)),
            ("cut in half", whole[..whole.len() / 2].to_vec()),
            ("empty", Vec::new()),
        ] {
            // (in a file of its own, as a copy that went wrong is)
            std::fs::remove_file(&file).map_err(|e| format!("{}: {e}", file.display()))?;
            std::fs::write(&file, &now).map_err(|e| format!("{}: {e}", file.display()))?;
            let (after, again) = (build()?, build()?);
            let builds = |o: &Outcome, m: &str| o.out.contains(&format!("Built {m} "));
            // An `.olean` file is asked whether its structure holds, no more: a byte in the middle can go unseen (FR22).
            let unseen = form == "olean" && what == "another byte in the middle" && read()? == now;
            let right = after.code == 0
                && builds(&after, "W.A")
                && !builds(&after, "W.B")
                && content(&read()?) == content(&whole)
                && slean_pack_opens(&file, form)
                && again.code == 0
                && !builds(&again, "W.A");
            if !right && !unseen {
                let (after, again) = (said(&after), said(&again));
                wrong.push(format!("A.{form}, {what}: {after}then again: {again}"));
            }
            if unseen {
                std::fs::remove_file(&file).map_err(|e| format!("{}: {e}", file.display()))?;
                build()?;
            }
        }
    }
    Ok(wrong)
}

/// A place in the middle of the names that the pack `bytes` has.
fn middle_of_names(bytes: &[u8]) -> Result<usize, String> {
    use slean_pack::{format::SectionKind, raw::Pack};
    let pack = Pack::of_bytes(bytes.to_vec()).map_err(|e| format!("the built pack: {e}"))?;
    let names = pack.sections.iter().find(|s| s.kind == SectionKind::Name);
    let names = names.ok_or("a pack without names")?;
    Ok(names.range.start + names.range.len() / 2)
}

/// Whether the file `file` is a pack that opens, where it's to be one: it holds what its content id names.
fn slean_pack_opens(file: &Path, form: &str) -> bool {
    form != "slean" || slean_pack::install::open(file).is_ok()
}
