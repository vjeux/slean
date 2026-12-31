//! Step 156 (spec 031 FR140): the code that a precompiled library is linked with, and isn't part of, becomes another one: the package's C
//! code (`extern_lib`, `moreLinkLibs`), or the modules of a library below it. No byte of the library itself changes then, and no
//! `.olean` that the proof reads. A proof by `native_decide` of what a function gives that runs that code must be made again, as in
//! a build from nothing, which each case is held against. Nor is a module built again where the code is the same: after a build, or an
//! edit of a comment in the C file.

use super::{Outcome, copy_tree, run_in, write};
use std::path::{Path, PathBuf};

/// The C file `dep.c` and its object. (By the toolchain's own C compiler, which each system has. It hides what isn't exported by name, and `LEAN_EXPORT` does that where
/// `LEAN_EXPORTING` is defined alone.)
const OBJECT: &str = "input_file dep.c where
  path := \"dep.c\"
  text := true
target dep.o pkg : FilePath := do
  let o := pkg.buildDir / \"c\" / \"dep.o\"
  buildLeanO o (← dep.c.fetch) #[] #[\"-fPIC\", \"-DLEAN_EXPORTING\"]
";
/// The same in a library, as an `extern_lib` and as a shared one that a library names.
const EXTERN: &str = "extern_lib dep pkg := do\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"dep\") #[← dep.o.fetch]\n";
const NAMED: &str = "target own pkg : Dynlib := do
  let lib := pkg.sharedLibDir / nameToSharedLib \"own\"
  buildLeanSharedLib \"own\" lib #[← dep.o.fetch] #[]
";

const C: &str = "#include <lean/lean.h>
LEAN_EXPORT lean_object *dep_answer(lean_object *n) { return lean_nat_add(n, lean_box(1)); }
";
const ANSWER: &str = "@[extern \"dep_answer\"] public opaque answer (n : @& Nat) : Nat\n";

/// `f`, whose code is `body`, in a module that has the C code's function, too.
fn low(body: &str) -> String {
    format!("module\n{ANSWER}public def f (n : Nat) : Nat := {body}\n")
}

/// `f`, whose code is `body`, alone in a module.
fn pure(body: &str) -> String {
    format!("module\npublic def f (n : Nat) : Nat := {body}\n")
}

/// (`lean` doesn't look for what a plugin of the lakefile's is linked with, nor does stock Lean: it's named before it)
const PLUGIN: &str = " where\n  dynlibs := #[own]\n  plugins := #[`@/Low:shared]";
const MID: &str = "module\npublic import Low\npublic def g (n : Nat) : Nat := f n\n";

/// What proves `False` where a proof stayed that is wrong now, and what the build says then. (Step 154 has them, too, and what follows.)
pub(super) const FALSE: &str = "theorem other : h = 3 := by native_decide\ntheorem no : False := by have p := proved; rw [other] at p; contradiction\n#print axioms no\n";
pub(super) const PROVES: &str = "'no' depends on axioms";

/// The module that proves, by `via` of the module `of`, what `f 1` is.
pub(super) fn proved(of: &str, via: &str) -> String {
    format!(
        "module\npublic import {of}\n@[expose] public def h : Nat := {via} 1\npublic theorem proved : h = 2 := by native_decide\n"
    )
}

pub(super) fn said(o: &Outcome) -> String {
    format!("exit {}:\n{}{}", o.code, o.out, o.err)
}

/// What a build says that went wrong: its exit code and its error lines.
pub(super) fn errors(o: &Outcome) -> (i32, Vec<String>) {
    let all = format!("{}{}", o.out, o.err);
    let mut lines: Vec<String> = all
        .lines()
        .filter(|l| l.starts_with("error: "))
        .map(String::from)
        .collect();
    lines.sort();
    (o.code, lines)
}

struct Case {
    name: &'static str,
    /// What its lakefile has.
    lakefile: String,
    files: Vec<(&'static str, String)>,
    /// The file that changes, and to what.
    edit: (&'static str, String),
    /// Whether the libraries and the C code are a package's of their own.
    apart: bool,
    /// What the library of the module that proves `False` has in the lakefile after its name.
    user: &'static str,
}

fn cases() -> Vec<Case> {
    let c = || ("dep.c", C.to_string());
    let edit_c = || ("dep.c", C.replace("lean_box(1)", "lean_box(2)"));
    let edit_lean = || ("Low.lean", low("n + 2"));
    let one = |more: &str, has: &str| {
        format!(
            "{OBJECT}{more}lean_lib Low where\n  precompileModules := true\n{has}lean_lib Proved\n"
        )
    };
    let of_one = || {
        vec![
            c(),
            ("Low.lean", low("answer n")),
            ("Proved.lean", proved("Low", "f")),
        ]
    };
    // `Low` isn't precompiled itself; it's linked to `Mid`, as that one's modules import it.
    let two = |of_mid: &str| {
        format!(
            "{OBJECT}lean_lib Low where\n  moreLinkObjs := #[dep.o]\nlean_lib Mid where\n  precompileModules := true\n{of_mid}lean_lib Proved\n"
        )
    };
    let of_two = |body: &str| {
        vec![
            c(),
            ("Low.lean", low(body)),
            ("Mid.lean", MID.into()),
            ("Proved.lean", proved("Mid", "g")),
        ]
    };
    let case = |name, lakefile, files, edit| Case {
        name,
        lakefile,
        files,
        edit,
        apart: false,
        user: "",
    };
    let named = "  moreLinkLibs := #[own]\n";
    vec![
        case("an extern_lib", one(EXTERN, ""), of_one(), edit_c()),
        Case {
            apart: true,
            ..case(
                "an extern_lib of a dependency",
                one(EXTERN, ""),
                of_one(),
                edit_c(),
            )
        },
        case(
            "a library of moreLinkLibs",
            one(NAMED, named),
            of_one(),
            edit_c(),
        ),
        Case {
            apart: true,
            ..case(
                "a library of moreLinkLibs of a dependency",
                one(NAMED, named),
                of_one(),
                edit_c(),
            )
        },
        // (in the library's own file: right without anything of slean's)
        case(
            "an object of moreLinkObjs",
            one("", "  moreLinkObjs := #[dep.o]\n"),
            of_one(),
            edit_c(),
        ),
        case(
            "Lean code in a library below",
            two("  moreLinkArgs := #[\"-L.\"]\n"),
            of_two("n + 1"),
            edit_lean(),
        ),
        // (slean loads both in memory: the trace has the modules of each)
        case(
            "Lean code in a library below, no C code anywhere",
            "lean_lib Low\nlean_lib Mid where\n  precompileModules := true\nlean_lib Proved\n"
                .into(),
            vec![
                ("Low.lean", pure("n + 1")),
                ("Mid.lean", MID.into()),
                ("Proved.lean", proved("Mid", "g")),
            ],
            ("Low.lean", pure("n + 2")),
        ),
        case(
            "C code of a library below",
            two("  moreLinkArgs := #[\"-L.\"]\n"),
            of_two("answer n"),
            edit_c(),
        ),
        case(
            "C code of a library below one in memory",
            two(""),
            of_two("answer n"),
            edit_c(),
        ),
        case(
            "an extern_lib, the proof in the library itself",
            format!(
                "{OBJECT}{EXTERN}lean_lib All where\n  precompileModules := true\n  roots := #[`Low, `Mid, `Proved]\n"
            ),
            of_two("answer n"),
            edit_c(),
        ),
        Case {
            user: PLUGIN,
            ..case(
                "a plugin's, which the lakefile names",
                format!("{OBJECT}{NAMED}lean_lib Low where\n{named}lean_lib Proved{PLUGIN}\n"),
                of_one(),
                edit_c(),
            )
        },
    ]
}

impl Case {
    fn wrong(&self, scratch: &Path, lake: &Path, env: (&str, &str)) -> Result<Vec<String>, String> {
        let ws = scratch.join("ws");
        let of = if self.apart {
            ws.join("dep")
        } else {
            ws.clone()
        };
        let head = |name: &str| format!("import Lake\nopen Lake DSL System\npackage {name}\n");
        let user = format!("lean_lib Use{}\n", self.user);
        write(
            &of.join("lakefile.lean"),
            &format!(
                "{}{}{}",
                head("dep"),
                self.lakefile,
                if self.apart { "" } else { &user }
            ),
        )?;
        if self.apart {
            write(
                &ws.join("lakefile.lean"),
                &format!("{}require dep from \"dep\"\n{user}", head("ws")),
            )?;
        }
        for (file, text) in &self.files {
            write(&of.join(file), text)?;
        }
        write(&ws.join("Use.lean"), &format!("import Proved\n{FALSE}"))?;
        let home = scratch.join("home");
        std::fs::create_dir_all(&home).map_err(|e| e.to_string())?;
        let home = home.to_string_lossy().into_owned();
        let env = [
            env,
            ("HOME", &home),
            ("XDG_CACHE_HOME", &home),
            ("SLEAN_CDN", "0"),
        ];
        let build = |dir: &PathBuf, target: &str| run_in(dir, lake, &["build", target], &env);
        let built = |o: &Outcome| format!("{}{}", o.out, o.err).contains("Built Proved ");
        let mut wrong = Vec::new();
        let mut holds = |what: &str, holds: bool, o: &Outcome| {
            if !holds {
                wrong.push(format!("{}: {what}: {}", self.name, said(o)));
            }
        };
        let o = build(&ws, "Proved")?;
        holds("the first build", o.code == 0 && built(&o), &o);
        let o = build(&ws, "Proved")?;
        holds("the same again", o.code == 0 && !built(&o), &o);
        // (another file for the C compiler, and the same object)
        if self.edit.0 == "dep.c" {
            write(&of.join("dep.c"), &format!("{C}/* a comment */\n"))?;
            let o = build(&ws, "Proved")?;
            holds(
                "after an edit of a comment in the C file",
                o.code == 0 && !built(&o),
                &o,
            );
        }
        write(&of.join(self.edit.0), &self.edit.1)?;
        let bare = scratch.join("bare");
        copy_tree(&ws, &bare)?;
        for made in [".lake/build", "dep/.lake"] {
            let _ = std::fs::remove_dir_all(bare.join(made));
        }
        let (after, from_nothing) = (build(&ws, "Use")?, build(&bare, "Use")?);
        let proves = |o: &Outcome| o.code == 0 || format!("{}{}", o.out, o.err).contains(PROVES);
        if proves(&from_nothing) {
            return Err(format!(
                "{}: from nothing `False` is proved: {}",
                self.name,
                said(&from_nothing)
            ));
        }
        let same = !proves(&after) && errors(&after) == errors(&from_nothing);
        holds(
            &format!(
                "after the change, where a build from nothing says {}",
                said(&from_nothing)
            ),
            same,
            &after,
        );
        Ok(wrong)
    }
}

/// What is wrong.
pub(super) fn wrong(scratch: &Path, lake: &Path, env: (&str, &str)) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let cases = cases();
    let of = |case: &Case| {
        let dir = scratch.join(case.name.replace([' ', ',', '\''], "-"));
        case.wrong(&dir, lake, env)
            .map_err(|e| format!("{}: {e}", case.name))
    };
    let said = crate::util::par_map(&cases, cases.len(), of);
    Ok(said.into_iter().collect::<Result<Vec<_>, _>>()?.concat())
}
