//! Step 131 (spec 044 FR50): a module whose own `unsafe` code goes to memory that isn't there ends by itself, as with
//! stock Lake, which gives every module a process: what doesn't need it is built.

use super::{REFERENCE, run_in, write};
use std::path::Path;

/// How many modules are built beside the ones of [`WILD`].
const WELL: usize = 12;

/// What one of them says besides: words that aren't `unsafe` code.
const WORDS: &str =
    "/-- As in `@[aesop unsafe 90%]`, and `aesop (add unsafe Nat.le_trans)`: is_unsafe. -/\n";

/// The modules that take a number for a string's address, each in `unsafe` code in another place of its text.
const WILD: [(&str, &str); 4] = [
    (
        "Definition",
        "unsafe def wild : Nat := (unsafeCast (8 : Nat) : String).length\n#eval wild\n",
    ),
    (
        "Behind",
        "private unsafe def wild : Nat := (unsafeCast (8 : Nat) : String).length\n@[implemented_by wild] opaque length : Nat\n#eval length\n",
    ),
    (
        "Term",
        "def length (n : Nat) : Nat := unsafe (unsafeCast n : String).length\nexample : length 8 = 8 := by native_decide\n",
    ),
    (
        "Elaborator",
        "import Lean\nopen Lean Elab Term\nelab \"length\" : term => do\n  let n ← unsafe do return (unsafeCast (8 : Nat) : String).length\n  return mkNatLit n\n#eval length\n",
    ),
];

/// The modules that each side builds, and those that end: where slean's `lake build` differs from stock Lake's, and which
/// modules had a process of their own, if not those of [`WILD`].
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let said = |side: &str, env: &[(&str, &str)]| -> Result<Vec<String>, String> {
        let ws = scratch.join(side);
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(
            &ws.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"M\"]\n\n[[lean_lib]]\nname = \"M\"\nglobs = [\"M.+\"]\n",
        )?;
        for k in 0..WELL {
            let text = format!("{WORDS}theorem t : (List.range {k}).length = {k} := by decide\n");
            write(&ws.join(format!("M/Well{k}.lean")), &text)?;
        }
        for (name, text) in WILD {
            write(&ws.join(format!("M/{name}.lean")), text)?;
        }
        let built = run_in(&ws, lake, &["build"], env)?;
        // (`✔ [3/34] Built M.Well1 (120ms)`, and `✖ [4/34] Building M.Term` with `error: Lean exited with code 139`)
        let mut lines: Vec<String> = Vec::new();
        for l in built.out.lines() {
            let words: Vec<&str> = l.split_whitespace().collect();
            match words[..] {
                [_, _, what @ ("Built" | "Building"), module, ..] => {
                    lines.push(format!("{what} {module}"));
                }
                ["error:", "Lean", "exited", ..] => lines.push(l.to_string()),
                _ => {}
            }
        }
        lines.push(format!("exit {}", built.code));
        lines.sort();
        Ok(lines)
    };
    let stock = said("stock", &[REFERENCE, sysroot])?;
    let own = scratch.join("own.log");
    let log = format!("own-process={}", own.display());
    let slean = said("slean", &[sysroot, ("SLEAN_LOG", &log)])?;
    // (else this says nothing: each module, the error of those that end, and the exit code)
    if stock.len() != WELL + 2 * WILD.len() + 1 {
        return Err(format!("stock Lake says {stock:?}"));
    }
    let mut wrong: Vec<String> = Vec::new();
    for (side, lines, other) in [("slean", &slean, &stock), ("stock Lake", &stock, &slean)] {
        let only = lines.iter().filter(|l| !other.contains(l));
        wrong.extend(only.map(|l| format!("{side} only: {l}")));
    }
    let own = std::fs::read_to_string(&own).unwrap_or_default();
    let had = |name: &str| {
        let file = format!("{name}.lean: ");
        own.lines().any(|l| l.contains(&file))
    };
    let wild = WILD.iter().filter(|(name, _)| !had(name));
    wrong.extend(wild.map(|(name, _)| format!("{name} had no process of its own")));
    let well = (0..WELL).filter(|k| had(&format!("Well{k}")));
    wrong.extend(well.map(|k| format!("Well{k} had a process of its own")));
    Ok(wrong)
}
