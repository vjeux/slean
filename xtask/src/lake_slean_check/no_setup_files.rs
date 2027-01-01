//! Step 188 (spec 017 FR102): a module's setup, which names every module below it with its files, stays in no file. Every way in which a build runs a module, and the code of one: in Lake's own process,
//! in one of its own from the start, in one that it turns out to need, in a worker, ahead of its turn, and once more for its C alone. Each module says which setup files are there while
//! it runs, but for the one ahead of its turn, none of whose own code runs then. A setup that Lean can't read back is refused as by stock Lean, and one that it reads otherwise is that other one. Where stock Lake has one on purpose, slean has it, too: of a module that fails, whose command Lake shows; where a lakefile asks for the file; and where the modules are Lean's files.

use super::{Outcome, REFERENCE, run_in, write};
use std::path::{Path, PathBuf};

const LAKEFILE: &str = "import Lake
open Lake DSL System
package w where
  leanOptions := #[⟨`experimental.module, true⟩]
require dep from \"dep\"
lean_lib Here
lean_lib Apart where
  moreLeanArgs := #[\"--tstack=2097152\"]
lean_lib Needs
lean_lib Small
target loads pkg : Unit := do
  let some small := pkg.findLeanLib? `Small | error \"no library\"
  (← small.shared.fetch).mapM fun lib => Lean.loadDynlib lib.path
lean_lib Worked where
  needs := #[loads]
lean_lib Above
target waits : Unit := Job.async do IO.sleep 1500
lean_exe ahead where
  root := `Ahead
  needs := #[Above, waits]
lean_lib Later where
  leanOptions := #[⟨`compiler.postponeCompile, true⟩]
lean_lib Above2 where
  leanOptions := #[⟨`compiler.postponeCompile, true⟩]
lean_lib Wrong
lean_lib WrongApart where
  moreLeanArgs := #[\"--tstack=2097152\"]
lean_lib Odd where
  globs := #[.submodules `Odd]
lean_lib OddApart where
  globs := #[.submodules `OddApart]
  moreLeanArgs := #[\"--tstack=2097152\"]
lean_lib Reread where
  globs := #[.submodules `Reread]
target own pkg : Unit := Job.async do
  let dir := pkg.buildDir / \"ir\"
  let setup : Lean.ModuleSetup :=
    { name := `Own, package? := none, isModule := false, importArts := {}, dynlibs := #[], plugins := #[], options := {} }
  compileLeanModule (pkg.dir / \"Own.lean\") \"Own.lean\" setup (dir / \"Own.setup.json\") { olean? := some (dir / \"Own.olean\") } #[] [] (← getLean)
";

/// What the modules write into the workspace: which setup files of their package are there, a line each.
const SEEN: &str = "seen.txt";

/// A module's line that writes [`SEEN`]. (What one says that runs for its C alone, Lake doesn't show.)
fn sees(package: &str) -> String {
    format!(
        "#eval show IO Unit from do
  let dir : System.FilePath := {package:?} / \".lake\" / \"build\" / \"ir\"
  let seen ← IO.FS.Handle.mk {SEEN:?} .append
  seen.putStrLn \"\"
  if ← dir.pathExists then
    for f in ← dir.readDir do
      if (f.fileName.splitOn \"setup.json\").length > 1 then seen.putStrLn f.fileName
"
    )
}

/// A program's root that runs ahead of its turn. (It says nothing of what's there: none of a file's own code runs then.)
const AHEAD: &str = "import Here\ndef main : IO Unit := IO.println s!\"{here}\"\n";

/// A way in which a module runs: its name, its text before it says what it sees, what makes it, and whether its own setup is in a file meanwhile.
struct Way {
    module: &'static str,
    text: &'static str,
    target: &'static str,
    in_a_file: bool,
}

const WAYS: [Way; 4] = [
    Way {
        module: "Here",
        text: "def here : Nat := 1\n",
        target: "Here",
        in_a_file: false,
    },
    Way {
        module: "Apart",
        text: "import Here\ntheorem apart : here = 1 := rfl\n",
        target: "Apart",
        in_a_file: true,
    },
    // (a function of an import asks for what nobody has in a process that others share, so that it begins in Lake's and leaves)
    Way {
        module: "Needs",
        text: "import Here\nimport Small\n#eval loads\n",
        target: "Needs",
        in_a_file: true,
    },
    Way {
        module: "Worked",
        text: "import Here\n",
        target: "Worked",
        in_a_file: true,
    },
];

const WRONG: [&str; 2] = ["Wrong", "WrongApart"];

/// Libraries with a module [`UNREAD`], whose name Lean doesn't read back from its setup's text: in Lake's process, and in one of its own.
const ODD: [&str; 2] = ["Odd", "OddApart"];
const UNREAD: &str = "a»b";

/// A module whose name Lean reads from its setup's text as another one, with a part more.
const REREAD: &str = "Reread/a.b/_inaccessible.lean";

/// The module whose `:c` runs its `lean` once more, for the C alone: one that came in an archive, whose C is nobody's (spec 031 FR18).
const DEP: &str = "def dep : Nat := 1\n";

struct Side<'a> {
    ws: PathBuf,
    lake: &'a Path,
    env: Vec<(&'a str, &'a str)>,
}

impl Side<'_> {
    fn run(&self, args: &[&str]) -> Result<Outcome, String> {
        run_in(&self.ws, self.lake, args, &self.env)
    }

    fn built(&self, args: &[&str]) -> Result<String, String> {
        let o = self.run(args)?;
        match o.code {
            0 => Ok(o.out + &o.err),
            code => Err(format!("{args:?} exits with {code}:\n{}{}", o.out, o.err)),
        }
    }

    /// The setup files of the package's `package`, by their names.
    fn files(&self, package: &str) -> Vec<String> {
        let ir = self.ws.join(package).join(".lake/build/ir");
        let all = std::fs::read_dir(ir).into_iter().flatten().flatten();
        let names = all.map(|f| f.file_name().to_string_lossy().into_owned());
        let mut names: Vec<String> = names.filter(|n| n.contains("setup.json")).collect();
        names.sort();
        names
    }

    fn write(&self, file: &str, text: &str) -> Result<(), String> {
        write(&self.ws.join(file), text)
    }

    /// The names that the module saw that `args` runs.
    fn seen(&self, args: &[&str]) -> Result<Vec<String>, String> {
        let file = self.ws.join(SEEN);
        let _ = std::fs::remove_file(&file);
        let said = self.built(args)?;
        let all = std::fs::read_to_string(&file);
        let all = all.map_err(|_| format!("{args:?} runs no module that looks:\n{said}"))?;
        let names = all.lines().filter(|l| !l.is_empty());
        let mut names: Vec<String> = names.map(String::from).collect();
        names.sort();
        Ok(names)
    }
}

/// The workspace in `ws`.
fn made<'a>(ws: PathBuf, lake: &'a Path, env: &[(&'a str, &'a str)]) -> Result<Side<'a>, String> {
    let _ = std::fs::remove_dir_all(&ws);
    let env = env.to_vec();
    let side = Side { ws, lake, env };
    side.write("lakefile.lean", LAKEFILE)?;
    side.write("lean-toolchain", crate::util::TOOLCHAIN_FILE)?;
    let none = "def loads : IO Unit := try Lean.loadDynlib \"none.so\" catch _ => pure ()\n";
    side.write("Small.lean", &format!("import Lean.LoadDynlib\n{none}"))?;
    for way in &WAYS {
        let text = format!("{}{}", way.text, sees("."));
        side.write(&format!("{}.lean", way.module), &text)?;
    }
    side.write("Above.lean", "import Here\ndef above : Nat := here\n")?;
    side.write("Ahead.lean", AHEAD)?;
    side.write("Later.lean", "module\npublic def later : Nat := 2\n")?;
    let of_it = "module\npublic import Later\npublic def more : Nat := later + 1\n";
    side.write("Above2.lean", of_it)?;
    side.write("Own.lean", "def own : Nat := 3\n")?;
    for name in WRONG {
        let text = "import Here\ntheorem wrong : here = 2 := by decide\n";
        side.write(&format!("{name}.lean"), text)?;
    }
    for name in ODD {
        side.write(&format!("{name}/{UNREAD}.lean"), "def odd : Nat := 1\n")?;
    }
    let parts = "#eval show Lean.Elab.Command.CommandElabM Unit from do
  Lean.logInfo s!\"{(← Lean.getEnv).mainModule.getNumParts} parts\"\n";
    side.write(REREAD, &format!("import Lean.Elab.Command\n{parts}"))?;
    let dep = "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n";
    side.write("dep/lakefile.toml", dep)?;
    side.write("dep/lean-toolchain", crate::util::TOOLCHAIN_FILE)?;
    side.write("dep/Dep.lean", &format!("{DEP}{}", sees("dep")))?;
    Ok(side)
}

/// What's wrong with the builds by `lake`, whose toolchain `sysroot` names.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    let mut is = |what: &str, got: Vec<String>, right: &[&str]| {
        if got != right {
            wrong.push(format!("{what}: {got:?}, not {right:?}"));
        }
    };
    // (each name that nobody else has, without what makes it so)
    let whose = |names: Vec<String>| -> Vec<String> {
        let plain = |n: String| match n.rsplit_once(".setup.json.") {
            Some((of, rest)) if rest.len() == 21 && rest.ends_with(".part") => {
                format!("{of}'s own")
            }
            _ => n,
        };
        names.into_iter().map(plain).collect()
    };
    let stock = made(scratch.join("stock"), lake, &[sysroot, REFERENCE])?;
    let side = made(scratch.join("slean"), lake, &[sysroot])?;
    // Each way by itself: a module that runs sees its own setup's file, if that's in one, and no other module's, and afterwards there's none.
    for way in &WAYS {
        let (what, own) = (way.module, format!("{}'s own", way.module));
        let build = ["build", way.target];
        let right = if way.in_a_file { vec![&*own] } else { vec![] };
        is(&format!("{what} sees"), whose(side.seen(&build)?), &right);
        is(&format!("{what} leaves"), side.files("."), &[]);
        // (the control: with stock Lake it's there)
        let (seen, its) = (stock.seen(&build)?, format!("{what}.setup.json"));
        if !seen.contains(&its) || !stock.files(".").contains(&its) {
            return Err(format!(
                "{what}, by stock Lake, sees {seen:?}, and no {its}"
            ));
        }
    }
    let env = [&side.env[..], &[("SLEAN_LOG", "lake-ahead")]].concat();
    let o = run_in(&side.ws, side.lake, &["build", "ahead"], &env)?;
    let said = o.out + &o.err;
    if o.code != 0 || !said.contains("Ahead.slean: its early run: taken") {
        return Err(format!(
            "the program's root doesn't run early, exit {}:\n{said}",
            o.code
        ));
    }
    is("a program's root leaves", side.files("."), &[]);
    side.built(&["build", "Later"])?;
    is("code generated later leaves", side.files("."), &[]);
    // `leanir` fails over the code of an import, which nobody else has read by then.
    let code = side.ws.join(".lake/build/lib/lean/Later.ir");
    let io = |e: std::io::Error| format!("{}: {e}", code.display());
    let (was, time) = (
        std::fs::read(&code).map_err(io)?,
        std::fs::metadata(&code)
            .and_then(|md| md.modified())
            .map_err(io)?,
    );
    let holds = |bytes: &[u8]| -> Result<(), String> {
        std::fs::write(&code, bytes).map_err(io)?;
        let file = std::fs::File::options()
            .write(true)
            .open(&code)
            .map_err(io)?;
        file.set_modified(time).map_err(io)
    };
    holds(&[b'x'; 200])?;
    let o = side.run(&["build", "Above2"])?;
    // (up to v4.35 it runs in the module's own job, and reads the setup that `lean` has read)
    let of_code = "Above2.setup.json";
    if o.code == 0 || !(o.out.contains("leanir") && o.out.contains(of_code)) {
        let said = o.out + &o.err;
        return Err(format!("no command of `leanir`'s that fails:\n{said}"));
    }
    is(
        "code that can't be generated leaves",
        side.files("."),
        &[of_code],
    );
    holds(&was)?;
    side.built(&["build", "Above2"])?;
    is("once it can be", side.files("."), &[]);
    // For the C alone.
    let its = whose(side.seen(&["build", "dep/Dep"])?);
    is("the dependency sees", its, &[]);
    side.write(
        "dep/.lake/build/.slean-archive",
        "https://a.invalid/dep.tgz\n",
    )?;
    let its = whose(side.seen(&["build", "dep/+Dep:c"])?);
    is("a module that runs for its C sees", its, &["Dep's own"]);
    is("a module that ran for its C leaves", side.files("dep"), &[]);
    // A lakefile that has a module made, and reads the file that it named.
    side.built(&["build", "own"])?;
    is("a lakefile finds", side.files("."), &["Own.setup.json"]);
    std::fs::remove_file(side.ws.join(".lake/build/ir/Own.setup.json"))
        .map_err(|e| e.to_string())?;
    // Modules that fail: the command that Lake shows can be run as it's shown, and says the same.
    let all = [&["build"][..], &WRONG].concat();
    let o = side.run(&all)?;
    let named = WRONG.map(|name| format!("{name}.setup.json"));
    let named = named.each_ref().map(|name| &**name);
    is("modules that fail leave", side.files("."), &named);
    let said = o.out + &o.err;
    if said.contains(".part") {
        is(
            "they say",
            vec![said.clone()],
            &["no name that nobody else has"],
        );
    }
    for name in WRONG {
        // (by the name alone: each system has its own way to write what's before it)
        let of_it = |l: &&str| l.starts_with("trace: .> ") && l.contains(&format!("{name}.lean "));
        let shown = said.lines().find(of_it);
        let shown = shown.ok_or_else(|| format!("no command of {name}:\n{said}"))?;
        let mut words = shown["trace: .> ".len()..].split(' ');
        let path = words.next().and_then(|w| w.strip_prefix("LEAN_PATH="));
        let (Some(path), Some(lean)) = (path, words.next()) else {
            return Err(format!("no command of Lean's: {shown}"));
        };
        let args: Vec<&str> = words.filter(|w| *w != "--json").collect();
        let env = [sysroot, ("LEAN_PATH", path)];
        let o = run_in(&side.ws, Path::new(lean), &args, &env)?;
        let errors = |text: &str| text.matches("error: ").count();
        let found = errors(&o.out) + errors(&o.err);
        let ends = format!("exit {}, {found} errors", o.code);
        let what = format!("{name}'s command, run as it's shown");
        is(&what, vec![ends], &["exit 1, 1 errors"]);
    }
    for name in WRONG {
        let right = "import Here\ntheorem right : here = 1 := by decide\n";
        side.write(&format!("{name}.lean"), right)?;
    }
    side.built(&all)?;
    is("once they're right", side.files("."), &[]);
    // A setup that can't be read back is refused in stock Lean's words, which name its file.
    let refusals = |side: &Side<'_>| -> Result<Vec<String>, String> {
        let o = side.run(&[&["build"][..], &ODD].concat())?;
        let said = o.out + &o.err;
        let refusal = |l: &str| {
            let of = l.strip_prefix("failed to load header from ")?;
            // (without the workspace's path)
            Some(of[of.find(UNREAD)?..].to_string())
        };
        let mut all: Vec<String> = said.lines().filter_map(refusal).collect();
        all.sort();
        match o.code != 0 && all.len() == ODD.len() {
            true => Ok(all),
            false => Err(format!("no refusal of each of {ODD:?}:\n{said}")),
        }
    };
    let right = refusals(&stock)?;
    let right: Vec<&str> = right.iter().map(|l| &**l).collect();
    is("setups that can't be read back", refusals(&side)?, &right);
    let parts = |side: &Side<'_>| -> Result<Vec<String>, String> {
        let said = side.built(&["build", "Reread"])?;
        let all = said.lines().filter(|l| l.contains(" parts"));
        Ok(all.map(String::from).collect())
    };
    let right = parts(&stock)?;
    if !matches!(&right[..], [one] if one.contains("4 parts")) {
        return Err(format!(
            "stock Lake: {right:?}, where a name of three parts is read as one of four"
        ));
    }
    is("a setup that reads otherwise", parts(&side)?, &[&*right[0]]);
    // What stock Lake has left goes as slean makes the module.
    let mut by_stock = made(scratch.join("after-stock"), lake, &[sysroot, REFERENCE])?;
    by_stock.built(&["build", "Here"])?;
    is(
        "stock Lake leaves",
        by_stock.files("."),
        &["Here.setup.json"],
    );
    by_stock.env = vec![sysroot];
    by_stock.write("Here.lean", "def here : Nat := 1\ndef more : Nat := 2\n")?;
    by_stock.built(&["build", "Here"])?;
    is("after stock Lake", by_stock.files("."), &[]);
    // And what an older slean has left goes as the module comes out of Lake's artifact cache.
    let cache = scratch.join("cache");
    let _ = std::fs::remove_dir_all(&cache);
    let cache = cache.display().to_string();
    let env = [
        sysroot,
        ("LAKE_ARTIFACT_CACHE", "true"),
        ("LAKE_CACHE_DIR", cache.as_str()),
    ];
    let cached = made(scratch.join("cached"), lake, &env)?;
    cached.built(&["build", "Here"])?;
    let pack = cached.ws.join(".lake/build/lib/lean/Here.slean");
    std::fs::remove_file(&pack).map_err(|e| format!("{}: {e}", pack.display()))?;
    let setup = slean_base::made::signed("{}\n");
    cached.write(".lake/build/ir/Here.setup.json", &setup)?;
    let said = cached.built(&["build", "Here"])?;
    if said.contains("Built Here") || !pack.is_file() {
        return Err(format!("Here doesn't come out of the cache:\n{said}"));
    }
    is("a module out of the cache leaves", cached.files("."), &[]);
    // In Lean's files all is as with stock Lake.
    let olean = made(scratch.join("olean"), lake, &[sysroot, ("SLEAN_PACK", "0")])?;
    for side in [&olean, &stock] {
        side.built(&["build", "Here", "Needs", "Later"])?;
    }
    let files = |side: &Side<'_>| {
        let all = side.files(".").into_iter();
        all.filter(|f| !["A", "Worked"].iter().any(|n| f.starts_with(n)))
            .collect::<Vec<_>>()
    };
    let right = files(&stock);
    let right: Vec<&str> = right.iter().map(|f| &**f).collect();
    is("in Lean's files", files(&olean), &right);
    Ok(wrong)
}
