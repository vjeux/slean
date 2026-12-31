//! Step 171 (spec 043 FR34): a module above an edit stays as it was only where all that a program can ask for the place of lies where it did: the workspace, which is moved here, and its packages, of which there's one
//! more then. Each build says of the modules above the edit what stock Lake's says of the same workspace. (Lake runs all of them above an edit, and names none of these places in a module's trace.)
//!
//! And a build that looks at all that it would leave (`SLEAN_DEBUG=all-again`) calls none of them wrong whose `lean` was started by another command and came to the same.

use super::{Outcome, REFERENCE, comparable, run_in, write};
use std::path::Path;

/// The modules above `P.A`: each says where something lies, but the last one. (Until Dec 30, 2026 what `P.Sources` is told was asked by nobody again, and it ran above every edit.)
const MODULES: [(&str, &str); 5] = [
    (
        "File",
        "import Lean\n#eval show Lean.Elab.Command.CommandElabM Unit from do IO.println (← Lean.MonadLog.getFileName)\n",
    ),
    (
        "Search",
        "import Lean\n#eval do IO.println s!\"{← Lean.searchPathRef.get}\"\n",
    ),
    ("Program", "#eval do IO.println s!\"{← IO.appPath}\"\n"),
    (
        "Sources",
        "import Lean\n#eval do IO.println s!\"{← Lean.getSrcSearchPath}, {← IO.currentDir}\"\n",
    ),
    ("Nothing", "def nothing : Nat := 3\n#print axioms nothing\n"),
];

/// The workspace `dir`, whose `P.A` has the theorems of the edits up to `edit`; with one more package that nobody imports from the edit `more` on.
fn workspace(dir: &Path, edit: usize, more: usize) -> Result<(), String> {
    let needs = |is: bool| match is {
        true => "[[require]]\nname = \"more\"\npath = \"more\"\n",
        false => "",
    };
    let own = format!(
        "name = \"where\"\ndefaultTargets = [\"P\"]\n{}[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n",
        needs(edit >= more)
    );
    write(&dir.join("lakefile.toml"), &own)?;
    write(&dir.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(
        &dir.join("more/lakefile.toml"),
        "name = \"more\"\n[[lean_lib]]\nname = \"More\"\n",
    )?;
    write(&dir.join("more/More.lean"), "def more := 1\n")?;
    let theorems: String = (0..edit)
        .map(|n| format!("theorem n{n} : {n} = {n} := rfl\n"))
        .collect();
    write(&dir.join("P/A.lean"), &format!("def a := 1\n{theorems}"))?;
    MODULES.iter().try_for_each(|(name, text)| {
        write(
            &dir.join(format!("P/{name}.lean")),
            &format!("import P.A\n{text}"),
        )
    })
}

/// What is wrong with what `lake`, whose toolchain `sysroot` names, leaves where something lies elsewhere.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    for all_again in [false, true] {
        let own = [
            sysroot,
            (
                "SLEAN_DEBUG",
                if all_again { "all-again" } else { "none-again" },
            ),
        ];
        // (both Lakes build in directories of the same names, each below its own)
        let mut said: Vec<Vec<(i32, Vec<String>)>> = Vec::new();
        for (side, env) in [("stock", &[sysroot, REFERENCE][..]), ("slean", &own[..])] {
            let top = scratch.join(format!("{side}-{all_again}")).join("w");
            let mut says = Vec::new();
            let mut at = top.join("one");
            for edit in 0..4 {
                // the third build is of the workspace under another name, the fourth of one with one more package
                if edit == 2 {
                    let to = top.join("two");
                    std::fs::rename(&at, &to).map_err(|e| format!("{}: {e}", to.display()))?;
                    at = to;
                }
                workspace(&at, edit, 3)?;
                if edit == 3 {
                    run_in(&at, lake, &["update"], env)?;
                }
                let o = run_in(&at, lake, &["build"], env)?;
                if o.code != 0 {
                    let Outcome { code, out, err } = &o;
                    wrong.push(format!(
                        "{side}, all again: {all_again}, build {edit}: exit {code}\n{out}{err}"
                    ));
                }
                says.push(comparable(&o, &at));
            }
            said.push(says);
        }
        let [stock, slean] = &said[..] else {
            return Err("two Lakes".to_string());
        };
        for (edit, (stock, slean)) in stock.iter().zip(slean).enumerate() {
            // (which module is built, and which one's last words are said again, is what slean does otherwise)
            let lines = |(_, all): &(i32, Vec<String>)| {
                let mut lines: Vec<String> = all
                    .iter()
                    .filter(|l| l.starts_with("info: P/"))
                    .cloned()
                    .collect();
                lines.sort();
                lines
            };
            if lines(stock) != lines(slean) {
                wrong.push(format!(
                    "all again: {all_again}, build {edit}: slean says\n{}\nand stock Lake\n{}",
                    lines(slean).join("\n"),
                    lines(stock).join("\n")
                ));
            }
        }
        // where all lies as before, those above the edit stay (on `main`; here each is built again, as `looks_elsewhere.rs` says)
        let ran = ran(&said[1][1].1);
        if !all_again && ran != ["File", "Search", "Program", "Sources", "Nothing"] {
            wrong.push(format!(
                "build 1: above `P.A` ran {ran:?}, and not all of them"
            ));
        }
    }
    Ok(wrong)
}

/// The modules above `P.A` that a build ran, by what it said.
fn ran(said: &[String]) -> Vec<&'static str> {
    let is_built = |name: &&str| {
        let built = format!("Built P.{name}");
        said.iter().any(|l| l.contains(&built))
    };
    let names = MODULES.iter().map(|(name, _)| *name);
    names.filter(is_built).collect()
}
