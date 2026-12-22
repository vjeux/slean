//! Step 116 (spec 017 FR2): a module that another Lean built is refused, in stock Lean's words, by all that
//! reads one. Each file of a module that this Lean built is given another Lean's commit in its turn, stock
//! Lean's first: where stock Lean reads the module all the same, slean does too.

use super::{REFERENCE, run_in, write};
use std::path::{Path, PathBuf};

/// The words stock Lean has for a file that another Lean wrote.
const REFUSED: &str = "incompatible header";

/// Where a module file names the commit of the Lean that wrote it.
const COMMIT: std::ops::Range<usize> = 40..80;

const PROGRAM: &str = "a program";

/// What reads the module `Old`: what a file imports, what a program reads, the checkers and the exporter.
const READERS: [(&str, &[&str]); 5] = [
    ("lean", &["env", "lean", "New.lean"]),
    ("a module that imports it", &["env", "lean", "Next.lean"]),
    (PROGRAM, &["env", "lean", "--run", "Reads.lean"]),
    ("leanchecker", &["env", "leanchecker", "Old"]),
    (
        "leanchecker, of what imports it",
        &["env", "leanchecker", "Mid"],
    ),
];

/// What a reader makes of the module: refuses it in the words above, fails otherwise, or reads it.
fn says(ws: &Path, lake: &Path, args: &[&str], env: &[(&str, &str)]) -> Result<String, String> {
    let r = run_in(ws, lake, args, env)?;
    let text = format!("{}{}", r.out, r.err);
    Ok(match (r.code, text.contains(REFUSED)) {
        (0, false) => "reads it".to_string(),
        (0, true) => format!("exit 0, and says {REFUSED}"),
        (_, true) => "refuses it".to_string(),
        (code, false) => format!("exit {code}: {text}"),
    })
}

fn workspace(ws: &Path) -> Result<(), String> {
    let _ = std::fs::remove_dir_all(ws);
    write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(
        &ws.join("lakefile.toml"),
        "name = \"w\"\ndefaultTargets = [\"Old\", \"Mid\"]\n[[lean_lib]]\nname = \"Old\"\n[[lean_lib]]\nname = \"Mid\"\n",
    )?;
    write(
        &ws.join("Old.lean"),
        "module\npublic theorem old : 1 + 1 = 2 := rfl\npublic def f (n : Nat) : Nat := n + 1\n",
    )?;
    write(
        &ws.join("Mid.lean"),
        "import Old\ntheorem mid : f 1 = 1 + 1 := rfl\n",
    )?;
    write(
        &ws.join("New.lean"),
        "import Old\n#eval f 1\n#print axioms old\n",
    )?;
    write(&ws.join("Next.lean"), "module\nimport all Old\n#eval f 1\n")?;
    write(
        &ws.join("Reads.lean"),
        "import Lean\nopen Lean\ndef main : IO Unit := do\n  initSearchPath (← findSysroot)\n  let (d, _) ← readModuleData (← findOLean `Old)\n  IO.println d.constNames\n",
    )
}

/// See the module's words: what's wrong.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let olean = [("SLEAN_PACK", "0"), sysroot];
    let (ws, kept) = (scratch.join("olean"), scratch.join("kept"));
    workspace(&ws)?;
    let built = run_in(&ws, lake, &["build"], &olean)?;
    if built.code != 0 {
        return Err(format!("lake build:\n{}{}", built.out, built.err));
    }
    let lib = ws.join(".lake/build/lib/lean");
    let files = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];
    let files: Vec<PathBuf> = files.iter().map(|e| lib.join(format!("Old.{e}"))).collect();
    let failed = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    std::fs::create_dir_all(&kept).map_err(|e| failed(&kept, e))?;
    let mut wrong = Vec::new();
    let mut refused = 0;
    let mut compare = |what: &str, wrong: &mut Vec<String>| -> Result<(), String> {
        for (reader, args) in READERS {
            let stock = says(&ws, lake, args, &[sysroot, REFERENCE])?;
            let ours = says(&ws, lake, args, &olean)?;
            refused += usize::from(stock == "refuses it");
            if stock != ours {
                wrong.push(format!("{what}, {reader}: {ours}; stock Lean: {stock}"));
            }
        }
        Ok(())
    };
    compare("this Lean's module", &mut wrong)?;
    for f in files.iter().filter(|f| f.is_file()) {
        let mut bytes = std::fs::read(f).map_err(|e| failed(f, e))?;
        let right = bytes.clone();
        for b in &mut bytes[COMMIT] {
            *b = if *b == b'0' { b'1' } else { b'0' };
        }
        // (a new file each time: the one there may be mapped)
        let put = |bytes: &[u8]| {
            let _ = std::fs::remove_file(f);
            std::fs::write(f, bytes).map_err(|e| failed(f, e))
        };
        put(&bytes)?;
        let name = f
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        compare(&format!("another Lean's {name}"), &mut wrong)?;
        put(&right)?;
    }
    // (that stock Lean refused some, or nothing was asked)
    if refused < 5 {
        wrong.push(format!("stock Lean refused only {refused}"));
    }
    // A `.slean`, which says its Lean by its number.
    let ws = scratch.join("slean");
    workspace(&ws)?;
    let built = run_in(&ws, lake, &["build"], &[sysroot])?;
    if built.code != 0 {
        return Err(format!("lake build:\n{}{}", built.out, built.err));
    }
    for (reader, args) in READERS {
        let ours = says(&ws, lake, args, &[sysroot])?;
        if ours != "reads it" {
            wrong.push(format!("this Lean's Old.slean, {reader}: {ours}"));
        }
    }
    let pack = ws.join(".lake/build/lib/lean/Old.slean");
    let mut bytes = std::fs::read(&pack).map_err(|e| failed(&pack, e))?;
    let number = slean_base::made::number_of(&"0".repeat(40), slean_base::made::REBUILDS);
    let at = slean_pack::format::MADE_AT;
    bytes[at..at + number.len()].copy_from_slice(&number);
    std::fs::remove_file(&pack).map_err(|e| failed(&pack, e))?;
    std::fs::write(&pack, bytes).map_err(|e| failed(&pack, e))?;
    for (reader, args) in READERS {
        let ours = says(&ws, lake, args, &[sysroot])?;
        // (the program asks for a file, and there is none)
        let none = reader == PROGRAM && ours.contains("Old.olean': No such file");
        if ours != "refuses it" && !none {
            wrong.push(format!("another Lean's Old.slean, {reader}: {ours}"));
        }
    }
    Ok(wrong)
}
