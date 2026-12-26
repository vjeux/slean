//! Step 155 (spec 031 FR18): a package that needs C code and whose release is fetched (`preferReleaseBuild`), as cvc5's is, on which
//! lean-smt rests. Its library is precompiled and has an object of C code of its own, and a module above it calls that
//! code while it's elaborated. Stock Lake packs the release and builds the same workspace with the library that is in it.
//! slean runs none of its machine code: it makes the library here, of the package's C and of its modules' source, the modules
//! themselves staying the release's.

use super::{Outcome, REFERENCE, git, lean_target, run_in, write};
use std::path::{Path, PathBuf};

/// The package: `Dep` calls the C code, `Dep.Low` has a function in C that it calls back, and `Other` is a library that nothing
/// needs C code for, though its package has it.
const LAKEFILE: &str = "import Lake
open Lake DSL System

package dep where
  preferReleaseBuild := true
  releaseRepo := \"file://@REPO\"

input_file dep.c where
  path := \"dep.c\"
  text := true

target dep.o pkg : FilePath := do
  let o := pkg.buildDir / \"c\" / \"dep.o\"
  buildO (compiler := (← IO.getEnv \"DEP_CC\").getD \"cc\") o (← dep.c.fetch) #[\"-I\", (← getLeanIncludeDir).toString, \"-fPIC\"]

@[default_target]
lean_lib Dep where
  precompileModules := true
  moreLinkObjs := #[dep.o]

@[default_target]
lean_lib Proved
";

const C: &str = "#include <lean/lean.h>
extern lean_object *dep_twice(lean_object *);
LEAN_EXPORT lean_object *dep_answer(lean_object *n) { return dep_twice(lean_nat_add(n, lean_box(1))); }
";

const LOW: &str = "@[export dep_twice] def twice (n : Nat) : Nat := 2 * n\n";
const DEP: &str = "import Dep.Low
@[extern \"dep_answer\"] opaque answer (n : @& Nat) : Nat
initialize where_ : IO.Ref Nat ← IO.mkRef 5
";

/// A module of the package beside the library, with a proof of what the C code gives.
const PROVED: &str = "import Dep\ntheorem proved : answer 1 = 4 := by native_decide\n";
const PROOF: &str = "import Proved\n";
const PROG: &str = "import Dep\ndef main : IO Unit := IO.println s!\"{answer 1}\"\n";

/// What calls it, in a run of its own each: at compile time, and by a library in memory that imports it.
const USES: &str = "import Dep
#eval answer 20
theorem t : answer 1 = 4 := by native_decide
#eval where_.get
";
const MIDDLE: &str = "import Dep\ndef middle (n : Nat) : Nat := answer n + 1\n";
const TOP: &str = "import Middle\n#eval middle 20\n";
/// What needs none of the C code.
const FREE: &str =
    "import Dep\ndef free (n : Nat) : Nat := twice n\ntheorem f : twice 3 = 6 := rfl\n";

const ROOT: &str = "name = \"root\"\ndefaultTargets = [\"Free\", \"Use\", \"Top\"]\n\n[[require]]\nname = \"dep\"\ngit = \"@DEP\"\nrev = \"v1\"\n\n[[lean_lib]]\nname = \"Free\"\n\n[[lean_lib]]\nname = \"Use\"\n\n[[lean_lib]]\nname = \"Top\"\n\n[[lean_lib]]\nname = \"Middle\"\nprecompileModules = true\n\n[[require]]\nname = \"closed\"\ngit = \"@CLOSED\"\nrev = \"v1\"\n\n[[lean_lib]]\nname = \"Shut\"\n\n[[lean_lib]]\nname = \"Either\"\n\n[[lean_lib]]\nname = \"Proof\"\n\n[[lean_exe]]\nname = \"prog\"\nroot = \"Prog\"\n";

/// What goes another way where the code isn't there.
const EITHER: &str = "import Dep
theorem e : answer 1 = 4 ∨ True := by first | exact .inl (by native_decide) | exact .inr trivial
#print axioms e
";

/// A package whose library was linked with one of C code that only the release has, as CanonicalLean's is, `closed.c` being nobody's
/// here: the build that uses it gets the reason, and what uses only its modules is built.
const CLOSED_LAKEFILE: &str = "import Lake
open Lake DSL System

package closed where
  preferReleaseBuild := true
  releaseRepo := \"file://@REPO\"

target own pkg : Dynlib := do
  let lib : Dynlib := { path := pkg.sharedLibDir / nameToSharedLib \"closed_own\", name := \"closed_own\" }
  if ← FilePath.pathExists (pkg.dir / \"closed.c\") then
    createParentDirs lib.path
    proc { cmd := \"cc\", args := #[\"-shared\", \"-fPIC\", \"-o\", lib.path.toString, \"closed.c\", \"-I\",
      (← getLeanIncludeDir).toString], cwd := pkg.dir }
  if ← lib.path.pathExists then
    return Job.pure lib
  (← pkg.gitHubRelease.fetch).mapM fun _ => pure lib

@[default_target]
lean_lib Closed where
  precompileModules := true
  moreLinkLibs := #[own]
";
const CLOSED_C: &str = "#include <lean/lean.h>
LEAN_EXPORT lean_object *closed_secret(lean_object *n) { return lean_nat_add(n, lean_box(7)); }
";
const CLOSED: &str = "@[extern \"closed_secret\"] opaque secret (n : @& Nat) : Nat\ndef open_ (n : Nat) : Nat := n + 2\n";
const SHUT: &str = "import Closed\n#eval open_ 5\n#eval secret 5\n";

/// A package that has its C code in an `extern_lib`, and three libraries that share an object besides.
const MANY_LAKEFILE: &str = "import Lake
open Lake DSL System

package many where
  preferReleaseBuild := true
  releaseRepo := \"file://@REPO\"

input_file own.c where
  path := \"own.c\"
  text := true

target own.o pkg : FilePath := do
  buildO (compiler := (← IO.getEnv \"DEP_CC\").getD \"cc\") (pkg.buildDir / \"c\" / \"own.o\") (← own.c.fetch)
    #[\"-I\", (← getLeanIncludeDir).toString, \"-fPIC\"]

extern_lib own pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"own\") #[← own.o.fetch]

@[default_target]
lean_lib A where
  precompileModules := true

@[default_target]
lean_lib B where
  precompileModules := true

@[default_target]
lean_lib C where
  precompileModules := true
";
const MANY_C: &str = "#include <lean/lean.h>
LEAN_EXPORT lean_object *many_a(lean_object *n) { return lean_nat_add(n, lean_box(1)); }
LEAN_EXPORT lean_object *many_b(lean_object *n) { return lean_nat_add(n, lean_box(2)); }
LEAN_EXPORT lean_object *many_c(lean_object *n) { return lean_nat_add(n, lean_box(3)); }
";
const MANY_ROOT: &str = "name = \"uses\"\ndefaultTargets = [\"UA\", \"UB\", \"UC\"]\n\n[[require]]\nname = \"many\"\ngit = \"@MANY\"\nrev = \"v1\"\n\n[[lean_lib]]\nname = \"UA\"\n\n[[lean_lib]]\nname = \"UB\"\n\n[[lean_lib]]\nname = \"UC\"\n\n[[lean_exe]]\nname = \"prog\"\nroot = \"Prog\"\n";

/// What slean says where the C code can't be compiled, in the build and where a module calls the code.
///
/// (Lean 4.37.0 tells of a program that isn't there where it starts it, "failed to execute", and no longer by what the child says. slean 1.21.0
/// doesn't read out of that what is missing: so it says all of it, and not how to install it. The other versions say that `no-such-compiler`
/// isn't installed.)
const WHY: &str = "the native part of the package `dep` can't be made here, as its build fails:\n  dep/dep.o: failed to execute 'no-such-compiler': no such file or directory (error code: 2)";

/// A compiler that isn't there.
const NONE: (&str, &str) = ("DEP_CC", "no-such-compiler");

struct Case<'a> {
    dir: PathBuf,
    lake: &'a Path,
    env: Vec<(&'a str, &'a str)>,
    wrong: Vec<String>,
}

impl Case<'_> {
    /// `lake build` of `target`s in the workspace, with `more` in its environment.
    fn build(&self, targets: &[&str], more: &[(&str, &str)]) -> Result<Outcome, String> {
        let args: Vec<&str> = ["build"].iter().chain(targets).copied().collect();
        let env: Vec<(&str, &str)> = self.env.iter().chain(more).copied().collect();
        run_in(&self.dir, self.lake, &args, &env)
    }

    fn holds(&mut self, what: &str, holds: bool, o: &Outcome) {
        if !holds {
            let said = format!("{what} (exit {}):\n{}{}", o.code, o.out, o.err);
            self.wrong.push(said);
        }
    }

    /// The build directory of the package.
    fn release(&self) -> PathBuf {
        self.dir.join(".lake/packages/dep/.lake/build")
    }
}

/// The file of the shared library `name`.
fn library_file(name: &str) -> String {
    let (prefix, suffix) = (std::env::consts::DLL_PREFIX, std::env::consts::DLL_SUFFIX);
    format!("{prefix}{name}{suffix}")
}

fn says(o: &Outcome, what: &str) -> bool {
    format!("{}{}", o.out, o.err).contains(what)
}

/// The lines that name a target of the package's as built, but for its native code's.
fn modules_built(o: &Outcome) -> Vec<String> {
    let all = format!("{}{}", o.out, o.err);
    let its = all.lines().filter(|l| l.contains("Built Dep"));
    let native = |l: &&str| [":c.o", ":shared", ":dynlib"].iter().any(|t| l.contains(t));
    its.filter(|l| !native(l)).map(String::from).collect()
}

/// A package: its directory, its name, which its archive's has too, and its files.
struct Package<'a> {
    dir: PathBuf,
    name: &'a str,
    files: Vec<(&'a str, String)>,
}

impl Package<'_> {
    /// It written, committed as `v1`, and its release in the directory `repo` as stock Lake packs it, `added` a file that's there only
    /// while it does.
    fn release(
        &self,
        repo: &Path,
        added: Option<(&str, &str)>,
        (lake, env): (&Path, (&str, &str)),
    ) -> Result<(), String> {
        for (file, text) in &self.files {
            write(
                &self.dir.join(file),
                &text.replace("@REPO", &repo.to_string_lossy()),
            )?;
        }
        write(&self.dir.join(".gitignore"), "/.lake\n")?;
        let commit = ["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm"];
        let commit: Vec<&str> = commit.into_iter().chain([self.name]).collect();
        for args in [&["init", "-q"][..], &["add", "-A"], &commit, &["tag", "v1"]] {
            git(&self.dir, args)?;
        }
        if let Some((file, text)) = added {
            write(&self.dir.join(file), text)?;
        }
        let archive = repo.join("releases/download/v1").join(format!(
            "{}-{}.tar.gz",
            self.name,
            lean_target()
        ));
        let above = archive.parent().expect("a directory");
        std::fs::create_dir_all(above).map_err(|e| e.to_string())?;
        let archive = archive.to_string_lossy().into_owned();
        for args in [&["build"][..], &["pack", &archive]] {
            let o = run_in(&self.dir, lake, args, &[env, REFERENCE])?;
            if o.code != 0 {
                return Err(format!("stock `lake {}`:\n{}{}", args[0], o.out, o.err));
            }
        }
        match added {
            Some((file, _)) => std::fs::remove_file(self.dir.join(file)).map_err(|e| e.to_string()),
            None => Ok(()),
        }
    }
}

/// What is wrong.
pub(super) fn wrong(scratch: &Path, lake: &Path, env: (&str, &str)) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let repo = scratch.join("repo");
    let dep = Package {
        dir: scratch.join("dep"),
        name: "dep",
        files: vec![
            ("lakefile.lean", LAKEFILE.into()),
            ("dep.c", C.into()),
            ("Dep.lean", DEP.into()),
            ("Dep/Low.lean", LOW.into()),
            ("Proved.lean", PROVED.into()),
        ],
    };
    dep.release(&repo, None, (lake, env))?;
    let closed = Package {
        dir: scratch.join("closed"),
        name: "closed",
        files: vec![
            ("lakefile.lean", CLOSED_LAKEFILE.into()),
            ("Closed/Low.lean", CLOSED.into()),
            // (the library is made for a module that imports one of its own: so the release has it)
            ("Closed.lean", "import Closed.Low\n".into()),
        ],
    };
    closed.release(&repo, Some(("closed.c", CLOSED_C)), (lake, env))?;
    let case = |name: &str, own: bool| -> Result<Case<'_>, String> {
        let dir = scratch.join(name);
        let files = [
            (
                "lakefile.toml",
                ROOT.replace("@DEP", &dep.dir.to_string_lossy())
                    .replace("@CLOSED", &closed.dir.to_string_lossy()),
            ),
            ("Use.lean", USES.into()),
            ("Middle.lean", MIDDLE.into()),
            ("Top.lean", TOP.into()),
            ("Free.lean", FREE.into()),
            ("Shut.lean", SHUT.into()),
            ("Either.lean", EITHER.into()),
            ("Proof.lean", PROOF.into()),
            ("Prog.lean", PROG.into()),
        ];
        for (file, text) in files {
            write(&dir.join(file), &text)?;
        }
        let env: Vec<_> = [env].into_iter().chain(own.then_some(REFERENCE)).collect();
        run_in(&dir, lake, &["update"], &env)?;
        let wrong = Vec::new();
        Ok(Case {
            dir,
            lake,
            env,
            wrong,
        })
    };
    let values = ["Use.lean:2:0: 42", "Use.lean:4:0: 5", "Top.lean:2:0: 43"];
    let is_right = |o: &Outcome| o.code == 0 && values.iter().all(|v| says(o, v));
    // Stock Lake runs the release's library, slean its own, and both say the same.
    let mut stock = case("stock", true)?;
    let o = stock.build(&[], &[])?;
    stock.holds("stock Lake", is_right(&o), &o);
    let o = stock.build(&["Either"], &[])?;
    stock.holds(
        "stock Lake, the first of two ways",
        says(&o, "'e' depends on axioms: "),
        &o,
    );

    let mut from_nothing = case("from-nothing", false)?;
    let o = from_nothing.build(&[], &[])?;
    from_nothing.holds("from nothing", is_right(&o), &o);
    // (`Dep` loads the module below it, whose library has C code: it's built here once, as what it says has to be said of the code
    // that runs here)
    let again = modules_built(&o);
    let what = format!("only what loads the C code is built again: {again:?}");
    let only_dep = matches!(&again[..], [one] if one.contains("Built Dep "));
    from_nothing.holds(&what, only_dep, &o);
    let library = from_nothing
        .release()
        .join("lib")
        .join(library_file("dep_Dep"));
    from_nothing.holds("the library is made here", library.is_file(), &o);
    let o = from_nothing.build(&[], &[])?;
    let nothing = !["Built Dep", "Built Use", "Built Top", "Built Free"]
        .iter()
        .any(|b| says(&o, b));
    from_nothing.holds(
        "a second build has nothing to do",
        is_right(&o) && nothing,
        &o,
    );
    // An edit above it: the library is there, and loaded.
    write(
        &from_nothing.dir.join("Use.lean"),
        &USES.replace("answer 20", "answer 30"),
    )?;
    let o = from_nothing.build(&["Use"], &[])?;
    from_nothing.holds(
        "after an edit",
        o.code == 0 && says(&o, "Use.lean:2:0: 62"),
        &o,
    );

    // An edit of the package's own C code: what a proof said of it holds no longer, with stock Lake as here.
    write(&from_nothing.dir.join("Use.lean"), USES)?;
    for of in [&mut stock, &mut from_nothing] {
        let o = of.build(&["Use"], &[])?;
        of.holds("before an edit of the C code", o.code == 0, &o);
        let c = of.dir.join(".lake/packages/dep/dep.c");
        write(&c, &C.replace("lean_box(1)", "lean_box(2)"))?;
        let o = of.build(&["Use"], &[])?;
        let is_false = o.code == 1 && says(&o, "Use.lean:2:0: 44") && says(&o, "is false");
        of.holds("after an edit of the C code", is_false, &o);
        let o = of.build(&["Top"], &[])?;
        of.holds(
            "the same, through a library",
            says(&o, "Top.lean:2:0: 45"),
            &o,
        );
        write(&c, C)?;
    }

    // The same of a module of the release itself, whose proof by `native_decide` was made of the release's C code.
    let mut below = case("a-proof-in-the-release", false)?;
    let o = below.build(&["Proof"], &[])?;
    below.holds(
        "a proof in the release",
        o.code == 0 && says(&o, "Built Proved"),
        &o,
    );
    let o = below.build(&["Proof"], &[])?;
    below.holds(
        "it isn't made once more",
        o.code == 0 && !says(&o, "Built"),
        &o,
    );
    let c = below.dir.join(".lake/packages/dep/dep.c");
    write(&c, &C.replace("lean_box(1)", "lean_box(2)"))?;
    let o = below.build(&["Proof"], &[])?;
    let is_false = o.code == 1 && says(&o, "Building Proved") && says(&o, "is false");
    below.holds(
        "a proof in the release, once its C code is another",
        is_false,
        &o,
    );

    // The same where there's no compiler: what the release says of that code can't be said here.
    let mut unproved = case("a-proof-without-a-compiler", false)?;
    for once_more in ["", ", once more"] {
        let o = unproved.build(&["Proof"], &[NONE])?;
        let said = says(&o, "Building Proved") && says(&o, WHY) && !says(&o, "Built Proved");
        let what = format!("a proof in the release, without a compiler{once_more}");
        unproved.holds(&what, o.code == 1 && said, &o);
    }

    // Without a compiler: what needs no C code is built, and the build says what is missing; what calls it says why, and doesn't crash.
    let mut without = case("without-a-compiler", false)?;
    let o = without.build(&["Free"], &[NONE])?;
    without.holds(
        "without a compiler, what needs none",
        o.code == 0 && says(&o, WHY),
        &o,
    );
    // (as with stock Lake, which has the release's library, and says nothing of it)
    let o = without.build(&["Free", "--wfail"], &[NONE])?;
    without.holds(
        "the same, where a warning is a failure",
        o.code == 0 && says(&o, WHY),
        &o,
    );
    let o = without.build(&["Use"], &[NONE])?;
    let said = says(&o, &format!("can't call `answer`: {WHY}"));
    let crashed = ["terminating", "code 134", "Could not find native"]
        .iter()
        .any(|c| says(&o, c));
    without.holds(
        "without a compiler, what calls it",
        o.code == 1 && said && !crashed,
        &o,
    );
    // Where another target needs the same, the build fails, and what loads the library says why all the same.
    for asked in ["prog", "@dep/Dep:shared"] {
        let o = without.build(&["Use", asked], &[NONE])?;
        let why = "can't call `answer`:";
        // (what's before the first one is another job's, and which job is shown first is the machine's to say)
        let each = [&o.err, &o.out]
            .into_iter()
            .flat_map(|s| s.split(why).skip(1));
        let mut each = each.map(|s| s.lines().take(4));
        let said = each.all(|mut lines| lines.any(|l| l.contains("no-such-compiler")));
        let is_said = says(&o, why) && said && !says(&o, "likely a bug");
        without.holds(
            &format!("without a compiler, beside {asked}"),
            o.code == 1 && is_said,
            &o,
        );
    }
    let o = without.build(&["Either"], &[NONE])?;
    let other_way = o.code == 0 && says(&o, "'e' does not depend on any axioms");
    without.holds("without a compiler, what has another way", other_way, &o);
    // The same workspace once there is one.
    let o = without.build(&[], &[])?;
    without.holds("after a build that had failed", is_right(&o), &o);
    let o = without.build(&["Either"], &[])?;
    let first_way = o.code == 0 && says(&o, "'e' depends on axioms: ");
    without.holds("what had gone another way is built again", first_way, &o);
    let o = without.build(&["Either"], &[])?;
    without.holds(
        "and not once more",
        !says(&o, "Built Either") && says(&o, "'e' depends"),
        &o,
    );

    // A build directory that 1.16 or an older slean unpacked: the marker has the archive's URL alone, and the modules' objects of the
    // archive are there still. None of them is linked.
    let mut old = case("unpacked-before", false)?;
    let o = old.build(&["Free"], &[NONE])?;
    old.holds("its first build", o.code == 0, &o);
    let marker = old.release().join(".slean-archive");
    let said =
        std::fs::read_to_string(&marker).map_err(|e| format!("{}: {e}", marker.display()))?;
    write(
        &marker,
        &format!("{}\n", said.lines().next().unwrap_or_default()),
    )?;
    let object = old.release().join("ir/Dep.c.o.export");
    write(&object, "no object")?;
    let o = old.build(&[], &[])?;
    old.holds(
        "in a directory that an older slean unpacked",
        is_right(&o),
        &o,
    );

    // A library that only the release had. (What stock Lean gets from it: 5 + 7.)
    let o = stock.build(&["Shut"], &[])?;
    let is_right = o.code == 0 && says(&o, "Shut.lean:3:0: 12");
    stock.holds(
        "stock Lake, a library that only the release has",
        is_right,
        &o,
    );
    let mut closed = case("only-the-release", false)?;
    let o = closed.build(&["Shut"], &[])?;
    let why = [
        "Shut.lean:2:0: 7",
        "can't call `secret`: the native part of the package `closed` can't be made here, as only its download has `",
        "ℹ",
    ];
    // (`Closed` loads the library, of which nothing was there when its module was built elsewhere: it's built here, once)
    let said = why.iter().all(|w| says(&o, w)) && !says(&o, "terminating");
    closed.holds(
        "a library that only the release has",
        o.code == 1 && said,
        &o,
    );
    // (of the library once, however many of its modules' own libraries fail for the same reason)
    let times = format!("{}{}", o.out, o.err)
        .matches("The build goes on without it")
        .count();
    closed.holds(&format!("said {times} times"), times == 1, &o);
    write(
        &closed.dir.join("Shut.lean"),
        &SHUT.replace("#eval secret 5\n", ""),
    )?;
    for (what, built) in [("without a call of it", true), ("the same again", false)] {
        let o = closed.build(&["Shut"], &[])?;
        let only_that = says(&o, "Built Shut") == built && !says(&o, "Built Closed ");
        closed.holds(
            what,
            o.code == 0 && only_that && says(&o, "Shut.lean:2:0: 7"),
            &o,
        );
    }

    let mut files = vec![
        ("lakefile.lean", MANY_LAKEFILE.to_string()),
        ("own.c", MANY_C.to_string()),
    ];
    let modules = ["a", "b", "c"].map(|l| (l, l.to_uppercase()));
    let paths = modules
        .each_ref()
        .map(|(_, m)| (format!("{m}.lean"), format!("{m}/Low.lean")));
    for ((l, m), (top, low)) in modules.iter().zip(&paths) {
        let of = format!("import {m}.Low\n@[extern \"many_{l}\"] opaque {l} (n : @& Nat) : Nat\n");
        files.push((top, of));
        files.push((low, format!("def low_{l} := 1\n")));
    }
    let many = Package {
        dir: scratch.join("many"),
        name: "many",
        files,
    };
    many.release(&repo, None, (lake, env))?;
    let uses = |name: &str| -> Result<Case<'_>, String> {
        let dir = scratch.join(name);
        let root = MANY_ROOT.replace("@MANY", &many.dir.to_string_lossy());
        write(&dir.join("lakefile.toml"), &root)?;
        for (l, m) in &modules {
            let text = format!("import {m}\n#eval {l} 100\n");
            write(&dir.join(format!("U{m}.lean")), &text)?;
        }
        let prog = "import A\nimport B\ndef main : IO Unit := IO.println s!\"{a 1} {b 1}\"\n";
        write(&dir.join("Prog.lean"), prog)?;
        run_in(&dir, lake, &["update"], &[env])?;
        Ok(Case {
            dir,
            lake,
            env: vec![env],
            wrong: Vec::new(),
        })
    };
    let answers = |o: &Outcome| {
        ["2:0: 101", "2:0: 102", "2:0: 103"]
            .iter()
            .all(|a| says(o, a))
    };
    // A directory that an older slean unpacked and in which the package's C code was made since, as a user has one on the day of the
    // update: it loses what the archive left before any job of the build holds what is made there.
    let mut updated = uses("updated")?;
    let o = updated.build(&["prog"], &[])?;
    updated.holds("its C code made", o.code == 0, &o);
    let its = updated.dir.join(".lake/packages/many/.lake/build");
    let marker = its.join(".slean-archive");
    let url = std::fs::read_to_string(&marker).map_err(|e| format!("{}: {e}", marker.display()))?;
    let url = format!("{}\n", url.lines().next().unwrap_or_default());
    for round in 0..4 {
        write(&marker, &url)?;
        write(&its.join("ir/A.c.o.export"), "no object")?;
        let more: &[&str] = if round % 2 == 0 {
            &[]
        } else {
            &["UA", "UB", "UC", "prog"]
        };
        let o = updated.build(more, &[])?;
        let what = format!("the first build after an update, round {round}");
        updated.holds(&what, o.code == 0 && answers(&o), &o);
        let library = its.join("lib").join(library_file("many_A"));
        updated.holds("and its library is there", library.is_file(), &o);
    }
    // One object that all need and that can't be made: each says why, whoever asked first.
    let mut shared = uses("one-object-for-all")?;
    for round in 0..4 {
        let o = shared.build(&[], &[NONE])?;
        let said = format!("{}{}", o.out, o.err);
        let ends = |w: &str| said.lines().filter(|l| l.trim_end().ends_with(w)).count();
        let why = WHY
            .replace("dep/dep.o", "many/own.o")
            .replace("`dep`", "`many`");
        let why = said.matches(&why).count();
        // (three notes, and three modules that call it)
        let is_said = o.code == 1 && why == 6 && ends("its build fails:") == 6;
        shared.holds(
            &format!("each library says why, round {round}: {why}"),
            is_said,
            &o,
        );
    }
    // A run that may not build, as the editor's: told to build where nobody tried, as anything that isn't up to date; else the reason.
    let mut editor = uses("the-editor")?;
    let o = editor.build(&["A.Low"], &[NONE])?;
    editor.holds("a module alone", o.code == 0, &o);
    let setup = ["setup-file", "UA.lean", "--no-build"];
    let o = run_in(&editor.dir, lake, &setup, &[env, NONE])?;
    editor.holds("told to build", o.code == 3, &o);
    let o = editor.build(&["UA"], &[NONE])?;
    editor.holds("a build without a compiler", o.code == 1, &o);
    let o = run_in(&editor.dir, lake, &setup, &[env, NONE])?;
    editor.holds("nothing to build that could be", o.code == 0, &o);
    // (but a program can't do without)
    let o = editor.build(&["UA", "prog", "--no-build"], &[NONE])?;
    editor.holds("a program told to build", o.code == 3, &o);
    // A program that needs what only optional jobs were asked for: its failure has their words.
    let mut late = uses("a-program-after-it")?;
    for targets in [&["UA", "prog"][..], &["prog", "UA"]] {
        let o = late.build(targets, &[NONE])?;
        let said = says(&o, "no-such-compiler")
            && says(&o, "Some required targets logged failures")
            && !says(&o, "likely a bug")
            && !says(&o, "Build completed successfully");
        late.holds(&format!("{targets:?}"), o.code == 1 && said, &o);
    }

    let mut wrong = Vec::new();
    let all = [
        stock,
        from_nothing,
        below,
        unproved,
        without,
        old,
        closed,
        updated,
        shared,
        editor,
        late,
    ];
    for case in all {
        let name = case
            .dir
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        wrong.extend(case.wrong.into_iter().map(|w| format!("{name}: {w}")));
    }
    Ok(wrong)
}
