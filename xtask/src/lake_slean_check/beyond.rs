//! Step 178 (spec 031 FR150): a module whose own code puts another import into its environment, so that its files name a module that its source doesn't. Lake builds
//! that one before it, and builds it and whatever is above it again when that one changes. Stock Lake knows nothing of such an import: after the edit below its
//! build "completes successfully" with a proof of `False` that rests on no axiom. So what's right here is what a build from nothing gives.

use super::{Outcome, REFERENCE, run_in, write};
use std::path::{Path, PathBuf};

/// A workspace, built as `.slean` files or as `.olean` files.
struct Ws<'a> {
    dir: PathBuf,
    lake: &'a Path,
    env: [(&'a str, &'a str); 2],
    wrong: &'a mut Vec<String>,
}

const LAKEFILE: &str =
    "name = \"p\"\ndefaultTargets = [\"P\"]\n\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n";

/// The command by which a file goes on in an import of its own, with `name` besides.
const NEWER: &str = "\
module
public meta import Lean.Elab.Command
public meta section
open Lean Elab Command
elab \"newer_import \" name:ident : command => do
  let env ← getEnv
  let newer : Import := { module := name.getId }
  let imports := env.header.imports ++ #[newer, { newer with importAll := true, isExported := false }]
  setEnv ((← importModules imports {} (level := .exported)).setMainModule env.mainModule)
";

/// What `P.G`'s source says, and what its files import then.
const G: &str = "module\nimport P.Pre\nnewer_import P.Extra\n";

const FOUND: &str = "imports `P.Extra` besides what its source says";

/// What Lake says as it doesn't go by an earlier build's word any more.
const GONE: &str = "besides what its source says, in an earlier build";

/// A theorem of `P.Z`'s that's proved from both, once they don't belong together.
const WRONG: &str = "theorem wrong : False := absurd is_one (by decide)\n#print axioms wrong\n";

/// A module that says that `one` is `number`.
fn one(number: u32) -> String {
    format!("module\n@[expose] public section\ndef one : Nat := {number}\n")
}

/// One that says nothing of it, and imports `P.G`.
const ABOVE: &str = "module\nimport P.G\n";

/// `P.Y`, which proves that.
fn y(number: u32) -> String {
    format!("module\npublic import P.G\npublic theorem is_one : one = {number} := rfl\n")
}

/// `P.Pre` with a command besides by which a file goes on in an import of its own with `module` in it.
fn by(module: &str) -> String {
    let name = format!("newer_import $(mkIdent `{module})");
    format!("{NEWER}elab \"another\" : command => do\n  Elab.Command.elabCommand (← `({name}))\n")
}

impl Ws<'_> {
    fn write(&self, file: &str, text: &str) -> Result<(), String> {
        write(&self.dir.join(file), text)
    }

    fn extra(&self, number: u32) -> Result<(), String> {
        self.write("P/Extra.lean", &one(number))
    }

    /// The modules above it: `P.Y` proves something of what `P.G` imports, and `P.Z` sees both. `P.Extra` is built, or `P.G`'s own code finds no file of it: that's so
    /// with stock Lake, too.
    fn begin(&mut self) -> Result<(), String> {
        self.write("lakefile.toml", LAKEFILE)?;
        self.write("P/Pre.lean", NEWER)?;
        self.write("P/G.lean", G)?;
        self.extra(1)?;
        self.write("P/Y.lean", &y(1))?;
        self.write(
            "P/Z.lean",
            &format!("module\nimport P.Y\nimport P.Extra\n{WRONG}"),
        )?;
        self.builds("what it imports", "P.Extra")
    }

    /// `lake build module` ends right, and has built that.
    fn builds(&mut self, what: &str, module: &str) -> Result<(), String> {
        let says = format!("Built {module}");
        self.says(what, &["build", module], true, &[&says], &["error"])
    }

    /// The same, and it has found that `P.G` imports `P.Extra` besides.
    fn is_found(&mut self, what: &str, module: &str) -> Result<(), String> {
        let says = format!("Built {module}");
        self.says(what, &["build", module], true, &[&says, FOUND], &["error"])
    }

    fn lake(&self, args: &[&str]) -> Result<Outcome, String> {
        run_in(&self.dir, self.lake, args, &self.env)
    }

    /// What `lake args` comes to: whether it ends right, with `says` in what it prints and `not` nowhere.
    fn says(
        &mut self,
        what: &str,
        args: &[&str],
        right: bool,
        says: &[&str],
        not: &[&str],
    ) -> Result<(), String> {
        let env = self.env;
        self.says_with(what, &env, args, right, says, not)
    }

    /// The same with the variables `env`.
    fn says_with(
        &mut self,
        what: &str,
        env: &[(&str, &str)],
        args: &[&str],
        right: bool,
        says: &[&str],
        not: &[&str],
    ) -> Result<(), String> {
        let o = run_in(&self.dir, self.lake, args, env)?;
        let said = format!("{}{}", o.out, o.err);
        let there = says.iter().all(|s| said.contains(s)) && !not.iter().any(|s| said.contains(s));
        if (o.code == 0) != right || !there {
            self.wrong.push(format!(
                "{what} (SLEAN_PACK={}): `lake {}` ends with {} and says\n{said}where {} was to come of it, with {says:?} and not {not:?}",
                self.env[1].1,
                args.join(" "),
                o.code,
                if right { "a build" } else { "an error" }
            ));
        }
        Ok(())
    }

    /// The notes that slean's Lake has of such modules.
    fn notes(&self) -> usize {
        let dir = self.dir.join(".lake/build/slean-imports");
        std::fs::read_dir(dir).map_or(0, |files| files.flatten().count())
    }

    fn has_notes(&mut self, what: &str, many: usize) {
        let there = self.notes();
        if there != many {
            self.wrong
                .push(format!("{what}: {there} notes, not {many}"));
        }
    }
}

/// What is wrong with what `lake`, whose toolchain `sysroot` names, makes of such modules.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    for pack in ["1", "0"] {
        type Case = fn(&mut Ws<'_>) -> Result<(), String>;
        let cases: [(&str, Case); 8] = [
            ("edit", an_edit_of_what_it_imports),
            ("text", another_text),
            ("stock", what_stock_lake_built),
            ("circle", a_circle),
            ("beside", a_circle_beside_it),
            ("code", what_another_module_has_it_import),
            ("broken", what_cant_be_built_any_more),
            ("cache", what_the_artifact_cache_has),
        ];
        for (name, case) in cases {
            let dir = scratch.join(format!("{name}-{pack}"));
            let _ = std::fs::remove_dir_all(&dir);
            write(&dir.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            let wrong = &mut wrong;
            case(&mut Ws {
                dir,
                lake,
                env: [sysroot, ("SLEAN_PACK", pack)],
                wrong,
            })?;
        }
    }
    Ok(wrong)
}

/// What such a module imports is built before it, and it's built again when that changes, with whatever is above it.
fn an_edit_of_what_it_imports(ws: &mut Ws<'_>) -> Result<(), String> {
    ws.begin()?;
    ws.is_found("from nothing", "P.Y")?;
    ws.has_notes("from nothing", 1);
    let not = ["Built", FOUND];
    ws.says("again", &["build", "--no-build", "P.Y"], true, &[], &not)?;
    // (the first of these writes a plan, and the second one goes by that: spec 031 FR106)
    for _ in 0..2 {
        let says = ["completed successfully"];
        ws.says("nothing to do", &["build", "P.Y"], true, &says, &not)?;
    }
    let not = ["does not depend", FOUND];
    // (it's true yet)
    ws.says("both", &["build"], false, &["error: P/Z.lean:4"], &not)?;
    ws.extra(2)?;
    // (stock Lake builds `P.Z` alone, and says that `wrong` rests on no axiom)
    let says = ["error: P/Y.lean:3", "Built P.G"];
    ws.says("another `one`", &["build", "P.Y"], false, &says, &not)?;
    let says = ["error: P/Y.lean:3"];
    ws.says("and all of it", &["build"], false, &says, &not)?;
    ws.write("P/Y.lean", &y(2))?;
    let not = ["Built P.G", FOUND];
    ws.says(
        "a right proof",
        &["build", "P.Y"],
        true,
        &["Built P.Y"],
        &not,
    )?;
    let gone = ws.lake(&["clean"])?;
    if gone.code != 0 {
        return Err(format!("`lake clean`: {}{}", gone.out, gone.err));
    }
    ws.has_notes("after `lake clean`", 0);
    ws.builds("what it imports", "P.Extra")?;
    ws.is_found("once more from nothing", "P.Y")
}

/// A note is of one text: without the command the module imports what its source says, and nothing is left of it.
fn another_text(ws: &mut Ws<'_>) -> Result<(), String> {
    ws.begin()?;
    ws.is_found("from nothing", "P.G")?;
    ws.write("P/G.lean", "module\nimport P.Pre\n")?;
    let (says, not) = (["Built P.G"], ["P.Extra"]);
    ws.says("without it", &["build", "P.G"], true, &says, &not)?;
    // (no circle: the note is of the text before)
    ws.write("P/Extra.lean", ABOVE)?;
    let (says, not) = (["Built P.Extra"], ["Built P.G", "cycle"]);
    ws.says(
        "the other way round",
        &["build", "P.Extra"],
        true,
        &says,
        &not,
    )
}

/// Of files that stock Lake has made it's found, too, though they're up to date by their traces.
fn what_stock_lake_built(ws: &mut Ws<'_>) -> Result<(), String> {
    ws.begin()?;
    let stock = |ws: &Ws<'_>, targets: &[&str]| -> Result<(), String> {
        let args = [&["build"], targets].concat();
        let o = run_in(&ws.dir, ws.lake, &args, &[ws.env[0], REFERENCE])?;
        let said = || format!("stock Lake: {}{}", o.out, o.err);
        (o.code == 0).then_some(()).ok_or_else(said)
    };
    stock(ws, &["P.Extra"])?;
    stock(ws, &["P.Y"])?;
    ws.extra(2)?;
    // (it has nothing to build but `P.Extra`)
    stock(ws, &["P.Y", "P.Extra"])?;
    let says = ["error: P/Y.lean:3", FOUND];
    ws.says("behind it", &["build", "P.Y"], false, &says, &[])?;
    ws.extra(1)?;
    ws.builds("back", "P.Y")?;
    ws.has_notes("back", 1);
    Ok(())
}

/// With Lake's artifact cache, which stock Lake fills as well: nothing comes into it, or out of it, as if the module imported what its source says. (The files are put into the
/// package, too: where they're in the cache alone, `P.G`'s own code finds none of them as soon as it has to run, with stock Lake as well.)
fn what_the_artifact_cache_has(ws: &mut Ws<'_>) -> Result<(), String> {
    let cache = ws.dir.join("cache").to_string_lossy().into_owned();
    let env = [
        ws.env[0],
        ws.env[1],
        ("LAKE_ARTIFACT_CACHE", "true"),
        ("LAKE_RESTORE_ARTIFACTS", "true"),
        ("LAKE_CACHE_DIR", &*cache),
    ];
    let begins = |ws: &mut Ws<'_>| -> Result<(), String> {
        let _ = std::fs::remove_dir_all(ws.dir.join(".lake"));
        let o = run_in(&ws.dir, ws.lake, &["build", "P.Extra"], &env)?;
        let said = || format!("P.Extra: {}{}", o.out, o.err);
        (o.code == 0).then_some(()).ok_or_else(said)
    };
    ws.begin()?;
    begins(ws)?;
    // (stock Lake knows its outputs by the source's imports alone)
    let stock = [env[0], env[2], env[3], env[4], REFERENCE];
    let o = run_in(&ws.dir, ws.lake, &["build", "P.Extra", "P.Y"], &stock)?;
    if o.code != 0 {
        return Err(format!("stock Lake: {}{}", o.out, o.err));
    }
    let says = |ws: &mut Ws<'_>, what: &str, right: bool, says: &[&str], not: &[&str]| {
        ws.says_with(what, &env, &["build", "P.Y"], right, says, not)
    };
    begins(ws)?;
    says(
        ws,
        "what stock Lake has put there",
        true,
        &[FOUND],
        &["error"],
    )?;
    begins(ws)?;
    let not = ["error", "Built P.G", "Built P.Y"];
    says(ws, "what slean has put there", true, &[FOUND], &not)?;
    ws.extra(2)?;
    begins(ws)?;
    says(ws, "another `one`", false, &["error: P/Y.lean:3"], &[])?;
    ws.extra(1)?;
    begins(ws)?;
    says(ws, "back", true, &[FOUND], &not)
}

/// Two modules that need one another, one of them by its own code: Lake says so, as it does of two sources. Once the other one doesn't any more, they're built.
fn a_circle(ws: &mut Ws<'_>) -> Result<(), String> {
    ws.begin()?;
    ws.is_found("from nothing", "P.G")?;
    ws.write("P/Extra.lean", ABOVE)?;
    // (it's asked anew: the note is of an earlier build)
    let says = [GONE, FOUND, "build cycle detected"];
    ws.says("one behind the other", &["build", "P.G"], false, &says, &[])?;
    ws.extra(1)?;
    ws.builds("no more", "P.G")
}

/// A target of the user's for a module can need itself. That's its own circle, and the module is there with what its note says.
fn a_circle_beside_it(ws: &mut Ws<'_>) -> Result<(), String> {
    ws.begin()?;
    ws.is_found("from nothing", "P.G")?;
    std::fs::remove_file(ws.dir.join("lakefile.toml")).map_err(|e| e.to_string())?;
    let lakefile = "\
import Lake
open Lake DSL
package p
@[default_target] lean_lib P where
  globs := #[.submodules `P]
module_facet loops mod : Unit := do
  discard <| (mod.facet `loops).fetch
  return .pure ()
";
    ws.write("lakefile.lean", lakefile)?;
    let (says, not) = (["build cycle detected"], ["Built P.G", GONE, FOUND]);
    let args = ["build", "P.G", "P.G:loops"];
    ws.says("a target that needs itself", &args, false, &says, &not)?;
    ws.has_notes("beside it", 1);
    Ok(())
}

/// What a module's code imports besides can come of another module's: it's that one's as it is now that counts.
fn what_another_module_has_it_import(ws: &mut Ws<'_>) -> Result<(), String> {
    ws.begin()?;
    ws.write("P/Other.lean", &one(1))?;
    ws.builds("another one", "P.Other")?;
    ws.write("P/Pre.lean", &by("P.Extra"))?;
    ws.write("P/G.lean", "module\nimport P.Pre\nanother\n")?;
    ws.is_found("by another module's code", "P.Y")?;
    ws.write("P/Pre.lean", &by("P.Other"))?;
    let says = ["Built P.Y", "imports `P.Other` besides"];
    ws.says("another one", &["build", "P.Y"], true, &says, &["error"])?;
    // (no circle: that one is no import of `P.G`'s any more)
    ws.write("P/Extra.lean", ABOVE)?;
    let (says, not) = (["Built P.Extra"], ["error", GONE]);
    ws.says(
        "what it was before",
        &["build", "P.Extra", "P.Y"],
        true,
        &says,
        &not,
    )?;
    // And one that stands between: `P.G` imported `P.Other` by the note, which imports `P.G` now, and `P.G` something else.
    ws.write("P/Pre.lean", &by("P.Last"))?;
    ws.write("P/Last.lean", &one(1))?;
    ws.builds("a third one", "P.Last")?;
    ws.write("P/Other.lean", ABOVE)?;
    let says = [
        "Built P.Y",
        GONE,
        "imports `P.Last` besides",
        "completed successfully",
    ];
    ws.says(
        "no circle any more",
        &["build", "P.Y", "P.Other"],
        true,
        &says,
        &[],
    )?;
    // And in the end it's none: then the next build has nothing to do.
    let none = format!("{NEWER}elab \"another\" : command => pure ()\n");
    ws.write("P/Pre.lean", &none)?;
    let says = [
        "Built P.G",
        "imports `P.Last` besides what its source says no more",
    ];
    ws.says("none any more", &["build", "P.G"], true, &says, &["error"])?;
    ws.has_notes("none any more", 0);
    ws.says(
        "again",
        &["build", "--no-build", "P.G"],
        true,
        &[],
        &["Built"],
    )
}

/// What a module's code has imported can't be built any more. Where the code asks for something else by now, that's no matter; and where it still does, it's an error, and
/// once that's repaired it's built first again.
fn what_cant_be_built_any_more(ws: &mut Ws<'_>) -> Result<(), String> {
    const OLD: &str = "\n[[lean_lib]]\nname = \"Old\"\n";
    ws.begin()?;
    ws.write("lakefile.toml", &format!("{LAKEFILE}{OLD}"))?;
    ws.write("P/Other.lean", &one(1))?;
    ws.write("Old.lean", &one(1))?;
    ws.builds("another one", "P.Other")?;
    ws.builds("one of another library", "Old")?;
    ws.write("P/Pre.lean", &by("P.Extra"))?;
    ws.write("P/G.lean", "module\nimport P.Pre\nanother\n")?;
    ws.is_found("by another module's code", "P.Y")?;
    ws.write("P/Extra.lean", "module\ntheorem broken : 1 = 2 := rfl\n")?;
    let says = ["error: P/Extra.lean:2", "error: P/G.lean:3"];
    ws.says(
        "one that's broken",
        &["build", "P.Y"],
        false,
        &says,
        &["Built P."],
    )?;
    // One that isn't built, as something that it imports is broken: its old file is there still, and `P.G`'s own code finds that. No module is made of it.
    ws.write("P/Sub.lean", "module\n")?;
    let extra = |sub: &str| {
        format!("module\npublic import P.Sub\n@[expose] public section\ndef one : Nat := 1\n{sub}")
    };
    ws.write("P/Extra.lean", &extra(""))?;
    let (says, not) = (["Built P.Extra", "completed successfully"], ["error"]);
    ws.says("and repaired", &["build", "P.Y"], true, &says, &not)?;
    ws.write("P/Sub.lean", "module\ntheorem broken : 1 = 2 := rfl\n")?;
    let (says, not) = (["error: P/Sub.lean:2"], ["Built P."]);
    for what in ["one behind a broken one", "and once more"] {
        ws.says(what, &["build", "P.Y"], false, &says, &not)?;
    }
    ws.write("P/Sub.lean", "module\n-- repaired\n")?;
    let (says, not) = (["Built P.G", "completed successfully"], ["error"]);
    ws.says("which is repaired", &["build", "P.Y"], true, &says, &not)?;
    ws.write("P/Extra.lean", "module\ntheorem broken : 1 = 2 := rfl\n")?;
    ws.write("P/Pre.lean", &by("Old"))?;
    let says = ["Built P.Y", GONE, "imports `Old` besides"];
    ws.says(
        "nobody needs it any more",
        &["build", "P.Y"],
        true,
        &says,
        &[],
    )?;
    // (no library has it from now on)
    ws.write("lakefile.toml", LAKEFILE)?;
    ws.write("P/Pre.lean", &by("P.Other"))?;
    let says = ["Built P.Y", GONE, "imports `P.Other` besides"];
    ws.says(
        "one that nobody builds",
        &["build", "P.Y"],
        true,
        &says,
        &[],
    )?;
    ws.has_notes("in the end", 1);
    ws.says(
        "again",
        &["build", "--no-build", "P.Y"],
        true,
        &[],
        &["Built", GONE],
    )
}
