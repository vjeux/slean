//! Step 153 (spec 015 FR107): the objects of a `lake build` are made of modules that are read once for all of them, and each is what it is
//! when nothing else is made beside it: of all at once, of one after the other, each in a process of its own, and of two builds in one
//! process, between which somebody edits a module.

use super::{Outcome, run_in, write};
use std::path::Path;

/// The modules `S.M0` to `S.M<n>`, each importing the one before.
const MODULES: usize = 6;

/// Builds two objects in one process and edits `S.M0` between them. What's in the first and in the second goes to the files `first` and
/// `second`: `lake build` in a new process finds what the second build left.
const LAKEFILE: &str = r#"import Lake
open Lake DSL
package together
@[default_target] lean_lib S
lean_exe app where
  root := `Main
script twice do
  let last := `S.M5
  let some m ← findModule? last | return 1
  for (text, copy) in [("before", "first"), ("edited", "second")] do
    IO.FS.writeFile "S/M0.lean" (← IO.FS.readFile text)
    let object ← runBuild m.co.fetch
    IO.FS.writeBinFile copy (← IO.FS.readBinFile object)
  return 0
"#;

/// `S.M<i>`. The number `k` of the first one is in the code of all: each has a copy of its constant.
fn module(i: usize, k: usize) -> String {
    match i {
        0 => format!("def S.k : Nat := {k}\ndef S.g0 (n : Nat) : Nat := n + S.k\n"),
        _ => format!(
            "import S.M{}\n@[noinline] def S.far{i} (n : Nat) : Nat := n * {i}\n\
             def S.g{i} (n : Nat) : Nat := S.g{} (S.far{i} n) + S.k\n",
            i - 1,
            i - 1
        ),
    }
}

fn objects(ws: &Path) -> Result<Vec<Vec<u8>>, String> {
    let object = |i: usize| {
        let object = ws.join(format!(".lake/build/ir/S/M{i}.c.o.export"));
        std::fs::read(&object).map_err(|e| format!("{}: {e}", object.display()))
    };
    (0..MODULES).map(object).collect()
}

/// What is wrong with the objects that `lake` makes, whose toolchain `sysroot` names.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let workspace = |name: &str| {
        let ws = scratch.join(name);
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(&ws.join("lakefile.lean"), LAKEFILE)?;
        write(
            &ws.join("Main.lean"),
            "import S.M5\ndef main : IO Unit := IO.println (S.g5 0)\n",
        )?;
        write(&ws.join("S.lean"), "import S.M5\n")?;
        write(&ws.join("before"), &module(0, 41))?;
        write(&ws.join("edited"), &module(0, 1000))?;
        for i in 0..MODULES {
            write(&ws.join(format!("S/M{i}.lean")), &module(i, 41))?;
        }
        Ok::<_, String>(ws)
    };
    let lake = |ws: &Path, args: &[&str]| match run_in(ws, lake, args, &[sysroot])? {
        Outcome { code: 0, out, .. } => Ok(out),
        o => Err(format!(
            "lake {args:?}: exit {}\n{}{}",
            o.code, o.out, o.err
        )),
    };
    let target = |i: usize| format!("+S.M{i}:c.o");
    let all: Vec<String> = (0..MODULES).map(target).collect();
    let all: Vec<&str> = std::iter::once("build")
        .chain(all.iter().map(String::as_str))
        .collect();
    // one after the other, each by a process that has read nothing before
    let single = workspace("single")?;
    lake(&single, &["build"])?;
    let one_by_one = |ws: &Path| {
        for i in 0..MODULES {
            lake(ws, &["build", &target(i)])?;
        }
        objects(ws)
    };
    let alone = one_by_one(&single)?;
    let mut wrong = Vec::new();
    let mut same = |what: &str, got: &[Vec<u8>], want: &[Vec<u8>]| {
        let others = (0..MODULES).filter(|&i| got[i] != want[i]);
        wrong.extend(others.map(|i| format!("{what}: the object of `S.M{i}` is another")));
    };
    // all at once, the modules there already; and with the modules built meanwhile
    let there = workspace("there")?;
    lake(&there, &["build"])?;
    lake(&there, &all)?;
    same("all objects at once", &objects(&there)?, &alone);
    let meanwhile = workspace("meanwhile")?;
    lake(&meanwhile, &all)?;
    same("modules and objects", &objects(&meanwhile)?, &alone);
    // and again after an edit
    write(&single.join("S/M0.lean"), &module(0, 1000))?;
    let edited = one_by_one(&single)?;
    if (0..MODULES).any(|i| edited[i] == alone[i]) {
        return Err("the edit is to be in each module's object".to_string());
    }
    for ws in [&there, &meanwhile] {
        write(&ws.join("S/M0.lean"), &module(0, 1000))?;
        lake(ws, &all)?;
        same("after an edit", &objects(ws)?, &edited);
    }
    // two builds in one process
    lake(&there, &["script", "run", "twice"])?;
    let last = MODULES - 1;
    for (copy, want) in [("first", &alone[last]), ("second", &edited[last])] {
        let made = std::fs::read(there.join(copy)).map_err(|e| format!("{copy}: {e}"))?;
        if made != *want {
            wrong.push(format!("the {copy} of two builds in one process: another"));
        }
    }
    let said = lake(&there, &["exe", "app"])?;
    if said.trim() != "6000" {
        wrong.push(format!("the program says {said:?}"));
    }
    Ok(wrong)
}
