//! Step 152 (spec 017 FR77): two `lake build`s of one workspace at the same time, as an editor beside a terminal starts them. Each makes what
//! the other one needs too: an object and an archive of C code, and the module's library, which `lean` loads. Its C compiler and archiver
//! write their files in two halves, with a moment between, so that whoever else reads one meanwhile finds the first. (The system's own do so
//! in some microseconds: 9 of 24 times one of the two builds ended with "file too short", and each time something was made again after both.)
//!
//! And one build that makes them again: what each of its tools finds as it starts ([`made_again`]). That needs no other build to come at the right moment.
//!
//! And two builds of many small modules ([`of_small_modules`]): each comes all the time to modules that the other one makes or has just made. (Until Dec 30, 2026 a module's file and its setup file were gone while it was
//! made: with these 300 modules one of the two builds failed 24 times of 24.)

use super::killed_compiler::COMPILERS;
use super::{Outcome, write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// How often, each time with the second build a little later behind the first one.
const TIMES: u64 = 6;
const LATER_MS: u64 = 150;

const LAKEFILE: &str = r#"import Lake
open Lake DSL System
package two

target c.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c.c"
  buildO (pkg.buildDir / "c.o") src #[] #["-fPIC"] "cc" getLeanTrace

target libtwo pkg : FilePath := do
  buildStaticLib (pkg.buildDir / nameToStaticLib "two") #[← c.o.fetch]

lean_lib Dep where
  precompileModules := true
  moreLinkObjs := #[libtwo]

lean_lib Uses
lean_lib More
"#;

/// `tool`, which makes its file `$out` as the system's own does, and then writes it again in two halves.
fn slowly(tool: &str) -> String {
    let out = match tool {
        "ar" => "case $1 in *c*) shift; [ \"$1\" = --thin ] && shift; out=$1 ;; esac",
        _ => "for a in \"$@\"; do [ \"$before\" = -o ] && out=$a; before=$a; done",
    };
    format!(
        "#!/bin/sh\nkept=$(echo \"$@\")\n{out}\n[ -z \"$SEEN\" ] || echo \"$out\" .lake/build/*.* .lake/build/lib/*.* >> \"$SEEN\"\n\
         PATH=$REST {tool} $kept || exit\ncase $out in *.o|*.a*|*.so) ;; *) exit 0 ;; esac\n\
         cat \"$out\" > \"$HALF.$$\"; n=$(wc -c < \"$out\")\nhead -c $((n / 2)) \"$HALF.$$\" > \"$out\"; sleep 0.2\n\
         tail -c +$((n / 2 + 1)) \"$HALF.$$\" >> \"$out\"; rm \"$HALF.$$\"\n"
    )
}

/// A package whose targets make files by code of their own, each of which shows whether there was one before: by a program that adds to it, by asking, by a task that asks,
/// by a thread that asks once it's told, by one that was there before and that the maker waits for or asks whether it has ended, and one of those that Lake doesn't take away
/// first.
const OF_THEIR_OWN: &str = r#"import Lake
open Lake DSL System
package own

def says (file : FilePath) : IO Unit := do
  createParentDirs file
  IO.FS.writeFile file s!"{← file.pathExists}"

def after (pkg : Package) (name : String) (make : FilePath → JobM Unit) :
    FetchM (Job FilePath) := do
  let src ← inputTextFile <| pkg.dir / "c.c"
  buildFileAfterDep (pkg.buildDir / name) src fun _ => make (pkg.buildDir / name)

target added pkg : FilePath := after pkg.toPackage "added" fun file => do
  createParentDirs file
  proc {cmd := "sh", args := #["-c", s!"echo a line >> {file}"]}
target asked pkg : FilePath := after pkg.toPackage "asked" fun file => says file
target inATask pkg : FilePath := after pkg.toPackage "in-a-task" fun file => do
  IO.ofExcept (← IO.wait (← IO.asTask (says file)))
target onceTold pkg : FilePath := after pkg.toPackage "once-told" fun file => do
  let told ← IO.Promise.new (α := Unit)
  let task ← IO.mapTask (fun _ => says file) told.result!
  told.resolve ()
  IO.ofExcept (← IO.wait task)
def waitsFor (pkg : Package) (name : String) (wait : Task (Except IO.Error Bool) → IO Unit) :
    FetchM (Job FilePath) := do
  let file := pkg.buildDir / name
  let gone ← IO.asTask do
    for _ in [0:1000] do
      unless ← file.pathExists do return true
      IO.sleep 10
    return false
  after pkg name fun file => do
    wait gone
    createParentDirs file
    IO.FS.writeFile file s!"{← IO.ofExcept (← IO.wait gone)}"
target waited pkg : FilePath := waitsFor pkg.toPackage "waited" fun gone => discard <| IO.wait gone
target polled pkg : FilePath := waitsFor pkg.toPackage "polled" fun gone => do
  while !(← IO.hasFinished gone) do pure ()
target added.stays pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c.c"
  let file := pkg.buildDir / "stays"
  src.mapM fun _ => do
    buildFileUnlessUpToDate' file do
      createParentDirs file
      proc {cmd := "sh", args := #["-c", s!"echo a line >> {file}"]}
    return file
"#;

/// The files of [`OF_THEIR_OWN`]'s targets.
const ITS_FILES: [(&str, &str); 7] = [
    ("added", "added"),
    ("asked", "asked"),
    ("inATask", "in-a-task"),
    ("onceTold", "once-told"),
    ("waited", "waited"),
    ("polled", "polled"),
    ("added.stays", "stays"),
];

/// What is wrong with the files that a target's own code makes again, two times after the first: whoever looks, however, finds of the one before what stock Lake's finds.
/// (Red with `goes::now` taken out of the runtime: each said that there's one, and the first two had a line more each time.)
fn of_their_own(ws: &Path, lake: &Path, sysroot: &str) -> Result<Vec<String>, String> {
    let made = |who: &str, more: &[(&str, &str)]| -> Result<Vec<String>, String> {
        let ws = ws.join(who);
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(&ws.join("lakefile.lean"), OF_THEIR_OWN)?;
        let targets = ITS_FILES.map(|(target, _)| target);
        let args = [&["build"][..], &targets].concat();
        let env = [&[("SLEAN_CDN", "0"), ("LEAN_SYSROOT", sysroot)], more].concat();
        let mut each = Vec::new();
        for more in [2, 5, 7] {
            write(&ws.join("c.c"), &code(more))?;
            let o = super::run_in(&ws, lake, &args, &env)?;
            if o.code != 0 {
                return Err(format!("{who}: {}{}", o.out, o.err));
            }
            for (target, file) in ITS_FILES {
                let there = std::fs::read_to_string(ws.join(".lake/build").join(file));
                each.push(format!("`{target}`, version {more}: {there:?}"));
            }
        }
        Ok(each)
    };
    let (stock, slean) = (made("stock", &[super::REFERENCE])?, made("slean", &[])?);
    // (each kind shows what it's to: that there was none, or that one stayed)
    let last = &stock[stock.len() - ITS_FILES.len()..];
    let shows = [
        "a line\\n\")",
        "false",
        "false",
        "false",
        "true",
        "true",
        "a line\\na line\\na line\\n\")",
    ];
    if let Some((said, _)) = last.iter().zip(shows).find(|(s, k)| !s.contains(k)) {
        return Err(format!("stock Lake: {said}"));
    }
    let differ = stock.iter().zip(&slean).filter(|(a, b)| a != b);
    Ok(differ
        .map(|(a, b)| format!("stock Lake: {a}\nslean: {b}"))
        .collect())
}

/// The C code: `two n` is `n + more`.
fn code(more: u32) -> String {
    format!("#include <stdint.h>\nuint32_t two(uint32_t n) {{ return n + {more}; }}\n")
}

/// A workspace at `ws`: where its tools are ([`slowly`]).
fn workspace(ws: &Path) -> Result<PathBuf, String> {
    let dep =
        "@[extern \"two\"] opaque two (n : UInt32) : UInt32\ndef three (n : UInt32) := two n + 1\n";
    for (file, text) in [
        ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
        ("lakefile.lean", LAKEFILE),
        ("c.c", &code(2)),
        ("Dep.lean", dep),
        ("Uses.lean", "import Dep\n#eval three 3\n"),
        ("More.lean", "import Dep\n#eval three 4\n"),
    ] {
        write(&ws.join(file), text)?;
    }
    let bin = ws.join("slow");
    std::fs::create_dir_all(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    // (a `clang` goes before `cc` where the host has one, and one more than it has would be another choice of slean's)
    let rest = std::env::var_os("PATH").unwrap_or_default();
    let has = |tool: &&str| std::env::split_paths(&rest).any(|d| d.join(tool).is_file());
    for tool in COMPILERS.into_iter().filter(has).chain(["ar"]) {
        slean_test_env::script(&bin.join(tool), &slowly(tool));
    }
    Ok(bin)
}

/// What is wrong with a build that makes the object, the archive and the library again, after another one: until the new one is there, the one of before is, for whoever
/// else comes for it. (Red first: each tool found the file gone that it was to make.)
fn made_again(ws: &Path, lake: &Path, sysroot: &str) -> Result<Vec<String>, String> {
    let bin = workspace(ws)?;
    let rest = std::env::var("PATH").unwrap_or_default();
    let (seen, half) = (ws.join("seen"), bin.join("half"));
    let mut wrong = Vec::new();
    for (more, says) in [(2, "6"), (5, "9")] {
        write(&ws.join("c.c"), &code(more))?;
        let _ = std::fs::remove_file(&seen);
        let o = Command::new(lake)
            .args(["build", "Uses"])
            .current_dir(ws)
            .env("PATH", format!("{}:{rest}", bin.display()))
            .envs([("REST", Path::new(&rest)), ("HALF", &half), ("SEEN", &seen)])
            .envs([("SLEAN_CDN", "0"), ("LEAN_SYSROOT", sysroot)])
            .stdin(Stdio::null())
            .output()
            .map_err(|e| e.to_string())?;
        let out = String::from_utf8_lossy(&o.stdout);
        if !o.status.success() || !out.contains(says) {
            let err = String::from_utf8_lossy(&o.stderr);
            wrong.push(format!("a build beside none: {}\n{out}{err}", o.status));
            return Ok(wrong);
        }
        // the first build finds nothing
        if more == 2 {
            continue;
        }
        let seen =
            std::fs::read_to_string(&seen).map_err(|e| format!("{}: {e}", seen.display()))?;
        let made: Vec<&str> = seen.lines().collect();
        for file in ["c.o", "libtwo.a", "lib/libtwo_Dep.so"] {
            let name = file.rsplit('/').next().unwrap_or(file);
            let is_its = |line: &&&str| {
                let out = line.split(' ').next().unwrap_or("");
                out.split('/').any(|part| part.starts_with(name))
            };
            let there = format!(".lake/build/{file}");
            match made.iter().find(is_its) {
                None => wrong.push(format!("nobody has made {file} again:\n{seen}")),
                Some(line) if !line.split(' ').any(|f| f == there) => {
                    wrong.push(format!("{file} was gone while it was made again: {line}"));
                }
                Some(_) => {}
            }
        }
    }
    Ok(wrong)
}

/// How many small modules there are in a layer, how many layers, and how long after the first build the second one begins.
const MODULES: usize = 60;
const LAYERS: usize = 5;
const BEHIND_MS: [u64; 4] = [0, 100, 300, 1000];

/// What a build that has been started comes to.
fn ended(what: &str, child: std::process::Child) -> Result<Outcome, String> {
    let o = child
        .wait_with_output()
        .map_err(|e| format!("{what}: {e}"))?;
    Ok(Outcome {
        code: o.status.code().unwrap_or(-1),
        out: String::from_utf8_lossy(&o.stdout).into_owned(),
        err: String::from_utf8_lossy(&o.stderr).into_owned(),
    })
}

/// What's wrong with two builds of a workspace of small modules, each of which imports three of the layer below, one after the other and all pairs at once.
fn of_small_modules(scratch: &Path, lake: &Path, sysroot: &str) -> Result<Vec<String>, String> {
    let pair = |behind: u64| -> Result<Vec<String>, String> {
        let ws = scratch.join(behind.to_string());
        let lakefile = "name = \"small\"\ndefaultTargets = [\"M\"]\n\n[[lean_lib]]\nname = \"M\"\n";
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(&ws.join("lakefile.toml"), lakefile)?;
        let mut all = String::new();
        for (layer, k) in (0..LAYERS).flat_map(|l| (0..MODULES).map(move |k| (l, k))) {
            let below =
                |q: usize| format!("import M.L{}_{}\n", layer - 1, (k * 7 + q * 13) % MODULES);
            let imports: String = (0..3).filter(|_| layer > 0).map(below).collect();
            let text = format!(
                "{imports}def x{layer}_{k} : Nat := {k}\ntheorem t{layer}_{k} : x{layer}_{k} = {k} := rfl\n"
            );
            write(&ws.join(format!("M/L{layer}_{k}.lean")), &text)?;
            all += &format!("import M.L{layer}_{k}\n");
        }
        write(&ws.join("M.lean"), &all)?;
        let build = |args: &[&str]| {
            Command::new(lake)
                .args(args)
                .current_dir(&ws)
                .envs([("SLEAN_CDN", "0"), ("LEAN_SYSROOT", sysroot)])
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .map_err(|e| e.to_string())
        };
        let one = build(&["build"])?;
        std::thread::sleep(std::time::Duration::from_millis(behind));
        let other = build(&["build"])?;
        // (and nothing is left to do then)
        let ends = [
            ("the first", ended("the first", one)?),
            ("the second", ended("the second", other)?),
            (
                "one behind them",
                ended("one behind them", build(&["build", "--no-build"])?)?,
            ),
        ];
        let failed = ends.into_iter().filter(|(_, o)| o.code != 0);
        let says = |(what, o): (&str, Outcome)| {
            let errors: Vec<&str> = o
                .out
                .lines()
                .filter(|l| l.starts_with("error"))
                .take(5)
                .collect();
            format!(
                "{what} of two builds of {} small modules, {behind} ms apart: exit {}\n{}\n{}",
                MODULES * LAYERS,
                o.code,
                errors.join("\n"),
                o.err
            )
        };
        Ok(failed.map(says).collect())
    };
    let pair = &pair;
    let all: Vec<Result<Vec<String>, String>> = slean_base::sync::scope(|s| {
        let all = BEHIND_MS.map(|behind| s.spawn(move || pair(behind)));
        let ended = |t: slean_base::thread::ScopedJoinHandle<'_, _>| {
            t.join().unwrap_or_else(|_| Err("a thread ended".into()))
        };
        all.into_iter().map(ended).collect()
    });
    Ok(all.into_iter().collect::<Result<Vec<_>, _>>()?.concat())
}

/// What is wrong with the builds by `lake`, whose toolchain is at `sysroot`.
pub(super) fn wrong(scratch: &Path, lake: &Path, sysroot: &str) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = made_again(&scratch.join("again"), lake, sysroot)?;
    wrong.extend(of_their_own(&scratch.join("own"), lake, sysroot)?);
    wrong.extend(of_small_modules(&scratch.join("small"), lake, sysroot)?);
    let rest = std::env::var("PATH").unwrap_or_default();
    for time in 0..TIMES {
        let ws = scratch.join(time.to_string());
        let bin = workspace(&ws)?;
        let path = format!("{}:{rest}", bin.display());
        let half = bin.join("half").display().to_string();
        let build = |args: &[&str]| {
            Command::new(lake)
                .args(args)
                .current_dir(&ws)
                .envs([("PATH", &path), ("REST", &rest), ("HALF", &half)])
                .envs([("SLEAN_CDN", "0"), ("LEAN_SYSROOT", sysroot)])
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .map_err(|e| e.to_string())
        };
        let one = build(&["build", "Uses"])?;
        std::thread::sleep(std::time::Duration::from_millis(LATER_MS * time));
        let other = build(&["build", "More"])?;
        for (what, child, says) in [("the first", one, "6"), ("the second", other, "7")] {
            let o = ended(what, child)?;
            if o.code != 0 || !o.out.contains(says) {
                wrong.push(format!(
                    "{what} of two builds, {} ms apart: exit {}\n{}{}",
                    LATER_MS * time,
                    o.code,
                    o.out,
                    o.err
                ));
            }
        }
        // and what's there is what both made: nothing is left to do, and nothing is left behind
        let o = ended(
            "up to date",
            build(&["build", "--no-build", "Uses", "More"])?,
        )?;
        if o.code != 0 {
            wrong.push(format!(
                "after two builds {} ms apart something is to be made again: exit {}\n{}{}",
                LATER_MS * time,
                o.code,
                o.out,
                o.err
            ));
        }
        for dir in [".lake/build", ".lake/build/lib"] {
            for file in std::fs::read_dir(ws.join(dir))
                .into_iter()
                .flatten()
                .flatten()
            {
                let name = file.file_name().to_string_lossy().into_owned();
                if slean_base::replace::is_part(&name) {
                    wrong.push(format!("{dir}/{name} is left behind"));
                }
            }
        }
    }
    Ok(wrong)
}
