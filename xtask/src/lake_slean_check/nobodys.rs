//! Step 149 (spec 031 FR138): modules that a library's module imports and no library has. The root of an executable is built before
//! its importer, which is built again with it. Of a module that nothing builds any more, no file of an earlier build is taken; a
//! file that Lake never built is an input. Stock Lake looks at neither, so what's right here is what a build from nothing gives.

use super::{Outcome, run_in, write};
use std::path::{Path, PathBuf};

/// A workspace, built as `.slean` files or as `.olean` files.
struct Ws<'a> {
    dir: PathBuf,
    lake: &'a Path,
    env: [(&'a str, &'a str); 2],
    wrong: &'a mut Vec<String>,
}

const LIB: &str = "\n[[lean_lib]]\nname = \"Lib\"\n";
const APP: &str = "\n[[lean_exe]]\nname = \"app\"\nroot = \"Main\"\n";

/// The lakefile of `test` with these targets.
fn lakefile(targets: &[&str]) -> String {
    format!(
        "name = \"test\"\ndefaultTargets = [\"Lib\"]\n{}",
        targets.concat()
    )
}

impl Ws<'_> {
    fn write(&self, file: &str, text: &str) -> Result<(), String> {
        write(&self.dir.join(file), text)
    }

    fn lake(&self, args: &[&str]) -> Result<Outcome, String> {
        run_in(&self.dir, self.lake, args, &self.env)
    }

    /// The module `name` of the source `text`, compiled by hand into the package's library directory.
    fn by_hand(&self, name: &str, text: &str) -> Result<(), String> {
        let file = format!("{name}.lean");
        self.write(&file, text)?;
        let to = format!(".lake/build/lib/lean/{name}.olean");
        let o = self.lake(&["env", "lean", "-o", &to, &file])?;
        let said = || format!("{file}: {}{}", o.out, o.err);
        (o.code == 0).then_some(()).ok_or_else(said)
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
        let o = self.lake(args)?;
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
}

/// What is wrong with what `lake`, whose toolchain `sysroot` names, makes of such imports.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    for pack in ["1", "0"] {
        let new = |name: &str| -> Result<PathBuf, String> {
            let dir = scratch.join(format!("{name}-{pack}"));
            let _ = std::fs::remove_dir_all(&dir);
            write(&dir.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            Ok(dir)
        };
        let env = [sysroot, ("SLEAN_PACK", pack)];
        type Case = fn(&mut Ws<'_>) -> Result<(), String>;
        let cases: [(&str, Case); 8] = [
            ("stock", what_stock_lake_built),
            ("root", an_executable_s_root),
            ("module", an_executable_s_root_as_a_module),
            ("native", its_code),
            ("left", what_nothing_builds),
            ("mine", what_lake_never_built),
            ("both", two_packages_roots),
            ("program", a_program_with_two_roots),
        ];
        for (name, case) in cases {
            let dir = new(name)?;
            let wrong = &mut wrong;
            case(&mut Ws {
                dir,
                lake,
                env,
                wrong,
            })?;
        }
    }
    Ok(wrong)
}

/// `Main` is the root of an executable, and `Lib` imports it.
fn an_executable_s_root(ws: &mut Ws<'_>) -> Result<(), String> {
    let main = |answer: &str| {
        format!(
            "import Other\ndef answer : Nat := {answer}\ntheorem w_eq : w = 1 := rfl\n\ndef main : IO Unit := IO.println s!\"answer {{answer}}\"\n"
        )
    };
    let other = "\n[[lean_lib]]\nname = \"Other\"\n";
    ws.write("lakefile.toml", &lakefile(&[LIB, other, APP]))?;
    ws.write("Other.lean", "def w : Nat := 1\n")?;
    ws.write("Main.lean", &main("1"))?;
    ws.write("Lib.lean", "import Main\n#eval answer\n")?;
    let built = ["Built Main", "Built Lib", "Lib.lean:2:0: 1"];
    ws.says("from nothing", &["build"], true, &built, &[])?;
    ws.says("again", &["build", "--no-build"], true, &[], &["Built"])?;
    ws.says(
        "the program",
        &["exe", "app"],
        true,
        &["answer 1"],
        &["Built Main (", "Built Lib ("],
    )?;
    // One build, and the importer alone asked for.
    ws.write("Main.lean", &main("2"))?;
    let built = ["Built Main", "Built Lib", "Lib.lean:2:0: 2"];
    ws.says("another `answer`", &["build"], true, &built, &[])?;
    // What the root itself is out of date with.
    ws.write("Other.lean", "def w : Nat := 2\n")?;
    let why = ["Built Other", "error: Main.lean:3"];
    ws.says(
        "a root that no longer builds",
        &["build"],
        false,
        &why,
        &["Built Lib", "Replayed Lib"],
    )?;
    ws.write("Other.lean", "def w : Nat := 1\n")?;
    ws.says("as it was", &["build"], true, &[], &[])?;
    // A file of no module, as an editor's.
    ws.write("Outside.lean", "import Main\n#eval answer + 40\n")?;
    ws.write("Main.lean", &main("3"))?;
    ws.says(
        "a file outside",
        &["lean", "Outside.lean"],
        true,
        &["43", "Built Main"],
        &[],
    )?;
    // Its importer has to be built before it: a circle.
    ws.write("Main.lean", "import Lib\ndef main : IO Unit := pure ()\n")?;
    ws.says(
        "a circle",
        &["build"],
        false,
        &["build cycle detected"],
        &["Built Lib"],
    )?;
    Ok(())
}

/// The same as stock Lake built it, which doesn't look for `Main`: `Lib` is built again, once.
fn what_stock_lake_built(ws: &mut Ws<'_>) -> Result<(), String> {
    ws.write("lakefile.toml", &lakefile(&[LIB, APP]))?;
    ws.write(
        "Main.lean",
        "def answer : Nat := 1\ndef main : IO Unit := pure ()\n",
    )?;
    ws.write("Lib.lean", "import Main\n#eval answer\n")?;
    for target in ["app", "Lib"] {
        let o = run_in(
            &ws.dir,
            ws.lake,
            &["build", target],
            &[ws.env[0], super::REFERENCE],
        )?;
        if o.code != 0 {
            return Err(format!(
                "stock Lake's build of {target}: {}{}",
                o.out, o.err
            ));
        }
    }
    ws.says(
        "what stock Lake built",
        &["build"],
        true,
        &["Built Lib"],
        &["Built Main ("],
    )?;
    ws.says("again", &["build", "--no-build"], true, &[], &["Built"])?;
    Ok(())
}

/// The same, both of the module system: `Lib` sees what `Main` makes public.
fn an_executable_s_root_as_a_module(ws: &mut Ws<'_>) -> Result<(), String> {
    let main = |answer: &str| {
        format!(
            "module\npublic section\ndef answer : Nat := {answer}\nmeta def twice (n : Nat) : Nat := 2 * n\ndef main : IO Unit := pure ()\n"
        )
    };
    ws.write("lakefile.toml", &lakefile(&[LIB, APP]))?;
    ws.write("Main.lean", &main("1"))?;
    ws.write("Lib.lean", "module\nimport all Main\nmeta import Main\ntheorem one : answer = 1 := rfl\n#eval twice 4\n")?;
    ws.says(
        "from nothing",
        &["build"],
        true,
        &["Built Main", "Built Lib", "Lib.lean:5:0: 8"],
        &[],
    )?;
    ws.says("again", &["build", "--no-build"], true, &[], &["Built"])?;
    ws.write("Main.lean", &main("2"))?;
    ws.says(
        "another `answer`",
        &["build"],
        false,
        &["Built Main", "error: Lib.lean:4"],
        &["Built Lib"],
    )?;
    Ok(())
}

/// `Lib`'s own code calls that of `Main`: in a program that has both, and as a precompiled library.
fn its_code(ws: &mut Ws<'_>) -> Result<(), String> {
    let two = "\n[[lean_exe]]\nname = \"two\"\nroot = \"Two\"\n";
    let using = "\n[[lean_lib]]\nname = \"Use\"\nprecompileModules = true\n";
    let lib = "\n[[lean_lib]]\nname = \"Lib\"\nprecompileModules = true\n";
    ws.write("lakefile.toml", &lakefile(&[lib, using, APP, two]))?;
    let of = |n: &str| format!("@[noinline] def two (n : Nat) : Nat := n + {n}\n");
    ws.write("Two.lean", &of("2"))?;
    ws.write(
        "Lib.lean",
        "import Two\n@[noinline] def lib (n : Nat) : Nat := two n * 10\n",
    )?;
    ws.write("Use.lean", "import Lib\n#eval lib 1\n")?;
    ws.write(
        "Main.lean",
        "import Lib\ndef main : IO Unit := IO.println s!\"app {lib 1}\"\n",
    )?;
    ws.says(
        "precompiled",
        &["build", "Use"],
        true,
        &["Use.lean:2:0: 30"],
        &[],
    )?;
    ws.says("in a program", &["exe", "app"], true, &["app 30"], &[])?;
    ws.write("Two.lean", &of("3"))?;
    ws.says(
        "precompiled, after an edit",
        &["build", "Use"],
        true,
        &["Use.lean:2:0: 40"],
        &[],
    )?;
    ws.says(
        "in a program, after an edit",
        &["exe", "app"],
        true,
        &["app 40"],
        &[],
    )?;
    Ok(())
}

/// `Old` had a library, and `Lib` still imports it.
fn what_nothing_builds(ws: &mut Ws<'_>) -> Result<(), String> {
    let old = "\n[[lean_lib]]\nname = \"Old\"\nroots = [\"Old\", \"Older\"]\n";
    ws.write("lakefile.toml", &lakefile(&[LIB, old]))?;
    ws.write("Older.lean", "def w : Nat := 1\n")?;
    ws.write("Old.lean", "import Older\ntheorem old : w = 1 := rfl\n")?;
    ws.write("Lib.lean", "import Old\ntheorem lib : w = 1 := old\n")?;
    ws.says(
        "with its library",
        &["build"],
        true,
        &["Built Old", "Built Lib"],
        &[],
    )?;
    ws.write("lakefile.toml", &lakefile(&[LIB]))?;
    let why = [
        "Lib.lean: imports `Old`, which no library or executable of the workspace has",
        "is from an earlier build",
    ];
    ws.says(
        "without it",
        &["build"],
        false,
        &why,
        &["Built", "Replayed"],
    )?;
    ws.says(
        "without it, again",
        &["build"],
        false,
        &why,
        &["Built", "Replayed"],
    )?;
    ws.write("Outside.lean", "import Old\n#check old\n")?;
    let why = ["Outside.lean: imports `Old`, which no library or executable of the workspace has"];
    ws.says(
        "a file outside",
        &["lean", "Outside.lean"],
        false,
        &why,
        &["old : w = 1"],
    )?;
    // `lean`'s own error, where no file is there.
    let build = ws.dir.join(".lake/build");
    std::fs::remove_dir_all(&build).map_err(|e| format!("{}: {e}", build.display()))?;
    ws.says(
        "from nothing",
        &["build"],
        false,
        &["unknown module prefix 'Old'"],
        &["Built"],
    )?;
    Ok(())
}

/// `Mine` and `Deep` are compiled by hand into the package's library directory. `Mine` imports the other, and one that Lake builds.
fn what_lake_never_built(ws: &mut Ws<'_>) -> Result<(), String> {
    let base = "\n[[lean_lib]]\nname = \"Base\"\n";
    ws.write("lakefile.toml", &lakefile(&[LIB, base]))?;
    ws.write("Base.lean", "def base : Nat := 1\n")?;
    ws.write("Lib.lean", "import Mine\n#eval (mine, deep, base)\n")?;
    let deep = |n: u32| format!("def deep : Nat := {n}\n");
    let mine = |n: u32| format!("import Base\nimport Deep\ndef mine : Nat := {n}\n");
    ws.says(
        "what it imports",
        &["build", "Base"],
        true,
        &["Built Base"],
        &[],
    )?;
    ws.by_hand("Deep", &deep(100))?;
    ws.by_hand("Mine", &mine(10))?;
    ws.says(
        "a file of one's own",
        &["build"],
        true,
        &["Built Lib", "(10, 100, 1)"],
        &[],
    )?;
    ws.says("again", &["build", "--no-build"], true, &[], &["Built"])?;
    ws.by_hand("Mine", &mine(20))?;
    ws.says(
        "another file",
        &["build"],
        true,
        &["Built Lib", "(20, 100, 1)"],
        &[],
    )?;
    // Of what it imports, the importer sees each change, as if it imported that itself: a file, and what Lake builds.
    ws.by_hand("Deep", &deep(200))?;
    ws.says(
        "a file that it imports",
        &["build"],
        true,
        &["Built Lib", "(20, 200, 1)"],
        &[],
    )?;
    ws.write("Base.lean", "def base : Nat := 2\n")?;
    let built = ["Built Base", "Built Lib", "(20, 200, 2)"];
    ws.says("a module that it imports", &["build"], true, &built, &[])?;
    // Whoever is above the importer is given what Lake builds of it, though it's found only through `Mine`.
    let above = "\n[[lean_lib]]\nname = \"Above\"\n";
    ws.write("lakefile.toml", &lakefile(&[LIB, base, above]))?;
    ws.write("Above.lean", "import Lib\n#eval (mine, deep, base)\n")?;
    let built = ["Built Above", "(20, 200, 2)"];
    ws.says("above it", &["build", "Above"], true, &built, &[])?;
    let o = ws.lake(&["setup-file", "Above.lean"])?;
    if !o.out.contains("\"Base\":") {
        let said = format!("{}{}", o.out, o.err);
        ws.wrong.push(format!(
            "above it: `lake setup-file` says nothing of `Base`: {said}"
        ));
    }
    Ok(())
}

/// Two packages have an executable with the root `Main`: each one's modules mean their own.
fn two_packages_roots(ws: &mut Ws<'_>) -> Result<(), String> {
    let needs = "\n[[require]]\nname = \"dep\"\npath = \"dep\"\n";
    ws.write("lakefile.toml", &lakefile(&[LIB, APP, needs]))?;
    ws.write(
        "Main.lean",
        "def here := \"here\"\ndef main : IO Unit := IO.println here\n",
    )?;
    ws.write("Lib.lean", "import Main\n#eval here\n")?;
    let dep = "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n\n[[lean_exe]]\nname = \"dep-app\"\nroot = \"Main\"\n";
    ws.write("dep/lakefile.toml", dep)?;
    ws.write(
        "dep/Main.lean",
        "def there := \"there\"\ndef main : IO Unit := IO.println there\n",
    )?;
    ws.write("dep/Dep.lean", "import Main\n#eval there\n")?;
    ws.says(
        "one's own root",
        &["build"],
        true,
        &["\"here\""],
        &["\"there\""],
    )?;
    ws.says(
        "a dependency's",
        &["build", "Dep"],
        true,
        &["\"there\""],
        &["\"here\""],
    )?;
    // Both in one module: `lean` can read one `Main` alone.
    ws.write("Lib.lean", "import Main\nimport Dep\n#eval here\n")?;
    let why = ["could not disambiguate the module `Main`", "\n  dep"];
    ws.says("both", &["build"], false, &why, &["Built Lib"])?;
    // A file compiled by hand doesn't say whose `Main` it means, and whoever is above its importer would be given another.
    let above = "\n[[lean_lib]]\nname = \"Above\"\n";
    ws.write("lakefile.toml", &lakefile(&[LIB, above, APP, needs]))?;
    let targets = ["build", "app", "dep/dep-app"];
    ws.says("both programs", &targets, true, &[], &["Built Lib"])?;
    ws.by_hand("Mine", "theorem mine : 1 = 1 := rfl\n")?;
    ws.write("Lib.lean", "import Mine\n#check mine\n")?;
    ws.write("Above.lean", "import Lib\n#check mine\n")?;
    let built = ["Built Lib", "Built Above"];
    ws.says(
        "by hand, without a root",
        &["build", "Above"],
        true,
        &built,
        &[],
    )?;
    ws.by_hand("Mine", "import Main\ntheorem mine : 1 = 1 := rfl\n")?;
    let why = ["Lib.lean: could not disambiguate the module `Main`, which `Mine` imports"];
    ws.says(
        "by hand, with one",
        &["build", "Above"],
        false,
        &why,
        &built,
    )?;
    Ok(())
}

/// A program of modules of the module system, with a dependency's root beside its own: `lean` never meets both, the linker does.
fn a_program_with_two_roots(ws: &mut Ws<'_>) -> Result<(), String> {
    let needs = "\n[[require]]\nname = \"dep\"\npath = \"dep\"\n";
    ws.write("lakefile.toml", &lakefile(&[LIB, APP, needs]))?;
    let main = "module\nimport Dep\npublic def main : IO Unit := IO.println s!\"dep {dep}\"\n";
    ws.write("Main.lean", main)?;
    ws.write("Lib.lean", "def lib : Nat := 1\n")?;
    let dep = "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n\n[[lean_exe]]\nname = \"dep-app\"\nroot = \"Main\"\n";
    ws.write("dep/lakefile.toml", dep)?;
    let root = "module\npublic def there : Nat := 7\npublic def main : IO Unit := IO.println s!\"{there}\"\n";
    ws.write("dep/Main.lean", root)?;
    ws.write("dep/Dep.lean", "module\npublic def dep : Nat := 7\n")?;
    ws.says("a program", &["exe", "app"], true, &["dep 7"], &[])?;
    ws.write(
        "dep/Dep.lean",
        "module\nimport Main\npublic def dep : Nat := there\n",
    )?;
    let why = ["could not disambiguate the module `Main`", "\n  dep"];
    ws.says(
        "with two roots",
        &["build", "app"],
        false,
        &why,
        &["multiple definition"],
    )?;
    Ok(())
}
