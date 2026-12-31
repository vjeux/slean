//! Step 111 (spec 031 FR112): after an edit `lake build` says and does what stock Lake's does, whatever way
//! the edit reaches a job: by an import, by what a library names in `needs`, `plugins` or `dynlibs`, or by
//! what the code of a lakefile reads, writes, prints or needs. Each of these workspaces is built with stock
//! Lake and slean, `W.lean` edited before some of the builds.
//!
//! Most of them were found in review on Dec 22 2026: each gave an old answer while slean took from the last
//! build the jobs it judged an edit not to reach. The worst: a file with an error, and `Build completed
//! successfully` from then on.

use super::{Outcome, STAY, comparable, write};
use slean_oracle::toolchain::users_command;
use std::path::Path;
use std::process::Command;

/// A workspace whose `W.lean` is edited. The packages `w` and `p` are the root and its dependency, in `dep`.
struct Workspace {
    name: &'static str,
    /// What is built.
    targets: &'static [&'static str],
    files: &'static [(&'static str, &'static str)],
    /// The text `W.lean` gets before each build, when it gets one.
    edits: [Option<&'static str>; 6],
    /// Variables, each with its value at each build.
    env: &'static [(&'static str, [&'static str; 6])],
    /// Links in the workspace: a name, the file or directory it leads to, and whether it is a hard link.
    links: &'static [(&'static str, &'static str, bool)],
    /// Files made before the build of this number (from 0).
    later: &'static [(usize, &'static str)],
    /// The jobs of stock Lake's that slean has none for: the shared library of a plugin of Lean code alone, which slean loads in
    /// memory (spec 015 FR77).
    in_memory: &'static [&'static str],
    /// The module that needs the edited one, or what's made of it, and asks nothing of it: slean leaves it as it was (spec 043 FR34), where modules stay at all ([`STAY`]).
    stays: Option<&'static str>,
}

const NUMBERS: [Option<&str>; 6] = [
    Some("def w := 1\n#eval w\n"),
    None,
    Some("def w := 22\n#eval w\n"),
    Some("def w := 333\n#eval w\n"),
    None,
    Some("def w := 4444\n#eval w\n"),
];

/// The second text is wrong: the third and fourth build fail.
const PROOFS: [Option<&str>; 6] = [
    Some("theorem w : 1 + 1 = 2 := rfl\n"),
    None,
    Some("theorem w : 1 + 1 = 3 := rfl\n"),
    None,
    Some("theorem w : 1 + 1 = 2 := by rfl\n"),
    None,
];

/// One with nothing but its files.
const fn plain(
    name: &'static str,
    targets: &'static [&'static str],
    files: &'static [(&'static str, &'static str)],
) -> Workspace {
    Workspace {
        name,
        targets,
        files,
        edits: NUMBERS,
        env: &[],
        links: &[],
        later: &[],
        in_memory: &[],
        stays: None,
    }
}

/// One whose plugin slean loads in memory.
const fn in_memory(jobs: &'static [&'static str], of: Workspace) -> Workspace {
    Workspace {
        in_memory: jobs,
        ..of
    }
}

/// One whose module `m` stays.
const fn stays(m: &'static str, of: Workspace) -> Workspace {
    Workspace {
        stays: Some(m),
        ..of
    }
}

/// One in which `W.lean` gets a wrong theorem.
const fn proofs(
    name: &'static str,
    targets: &'static [&'static str],
    files: &'static [(&'static str, &'static str)],
) -> Workspace {
    Workspace {
        edits: PROOFS,
        ..plain(name, targets, files)
    }
}

/// `$HEAD`, `$PUT` and the rest in a workspace's lakefiles.
const PARTS: &[(&str, &str)] = &[
    (
        "$ROOT",
        "$HEAD\npackage w\nrequire p from \"dep\"\nlean_lib W\n",
    ),
    ("$DEP", "$HEAD\npackage p\n"),
    (
        "$HEAD",
        "import Lake\nimport Std.Internal.UV\nopen Lake DSL System",
    ),
    // A generator that writes only what differs, as careful ones do.
    (
        "$PUT",
        "def put (f : FilePath) (s : String) : IO Unit := do\n  let old ← (try IO.FS.readFile f catch _ => pure \"\")\n  if old != s then IO.FS.writeFile f s\n",
    ),
    (
        "$W ",
        "let some m := (← getRootPackage).findTargetModule? `W | error \"no W\"\n  ",
    ),
];

/// A module that says a number.
const G: (&str, &str) = ("G.lean", "def g := 0\n#eval g\n");
/// A module that proves something.
const T: (&str, &str) = ("G.lean", "theorem g : 2 + 2 = 4 := rfl\n");

/// The dependency's target `t` prints the content of `out.txt`, or `real/x`, or `hard2`.
const READS_OUT: (&str, &str) = (
    "dep/lakefile.lean",
    "$DEPtarget t : Unit := do\n  logInfo s!\"read: {(← IO.FS.readFile \"out.txt\").trimAscii}\"\n  return .nil\n",
);

const WORKSPACES: &[Workspace] = &[
    // What a library or an executable names without an import.
    in_memory(
        &["W:shared"],
        proofs(
            "a library with the edited one as its plugin",
            &[],
            &[
                (
                    "lakefile.lean",
                    "$HEAD\npackage w\nlean_lib W\n@[default_target] lean_lib G where\n  plugins := #[`@/W:shared]\n",
                ),
                T,
            ],
        ),
    ),
    proofs(
        "a library with the edited one, linked with one of C's, as its plugin",
        &[],
        &[
            (
                "lakefile.lean",
                "$HEAD\npackage w\nlean_lib W where\n  moreLinkArgs := #[\"-L.\"]\n@[default_target] lean_lib G where\n  plugins := #[`@/W:shared]\n",
            ),
            T,
        ],
    ),
    proofs(
        "a library that loads the edited one",
        &[],
        &[
            (
                "lakefile.lean",
                "$HEAD\npackage w\nlean_lib W\n@[default_target] lean_lib G where\n  dynlibs := #[`@/W:shared]\n",
            ),
            T,
        ],
    ),
    stays(
        "G",
        proofs(
            "a library that needs the edited one",
            &[],
            &[
                (
                    "lakefile.lean",
                    "$HEAD\npackage w\nlean_lib W\n@[default_target] lean_lib G where\n  needs := #[W]\n",
                ),
                T,
            ],
        ),
    ),
    stays(
        "G",
        proofs(
            "an executable that needs the edited library",
            &[],
            &[
                (
                    "lakefile.lean",
                    "$HEAD\npackage w\nlean_lib W\n@[default_target] lean_exe G where\n  needs := #[W]\n",
                ),
                (
                    "G.lean",
                    "theorem g : 2 + 2 = 4 := rfl\ndef main : IO Unit := pure ()\n",
                ),
            ],
        ),
    ),
    plain(
        "a package that needs the edited library",
        &["G"],
        &[
            (
                "lakefile.lean",
                "$HEAD\npackage w where\n  extraDepTargets := #[`W]\nlean_lib W\nlean_lib G\n",
            ),
            G,
        ],
    ),
    stays(
        "G",
        plain(
            "a library that needs the edited one, with what it says",
            &["W", "G"],
            &[
                (
                    "lakefile.lean",
                    "$HEAD\npackage w\nlean_lib W\nlean_lib G where\n  needs := #[W]\n",
                ),
                G,
            ],
        ),
    ),
    in_memory(
        &["W:shared"],
        plain(
            "a library with the edited one as its plugin, right",
            &["G"],
            &[
                (
                    "lakefile.lean",
                    "$HEAD\npackage w\nlean_lib W\nlean_lib G where\n  plugins := #[`@/W:shared]\n",
                ),
                G,
            ],
        ),
    ),
    plain(
        "a library with the edited one, linked with one of C's, as its plugin, right",
        &["G"],
        &[
            (
                "lakefile.lean",
                "$HEAD\npackage w\nlean_lib W where\n  moreLinkArgs := #[\"-L.\"]\nlean_lib G where\n  plugins := #[`@/W:shared]\n",
            ),
            G,
        ],
    ),
    plain(
        "a library with the edited module as its plugin",
        &["G"],
        &[
            (
                "lakefile.lean",
                "$HEAD\npackage w\nlean_lib W\nlean_lib G where\n  plugins := #[`@/+W:dynlib]\n",
            ),
            G,
        ],
    ),
    plain(
        "a library that loads the edited one, right",
        &["G"],
        &[
            (
                "lakefile.lean",
                "$HEAD\npackage w\nlean_lib W\nlean_lib G where\n  dynlibs := #[`@/W:shared]\n",
            ),
            G,
        ],
    ),
    stays(
        "G",
        plain(
            "a library that needs the text of the edited module",
            &["W", "G"],
            &[
                (
                    "lakefile.lean",
                    "$HEAD\npackage w\nlean_lib W\nlean_lib G where\n  needs := #[`@/+W:lean]\n",
                ),
                G,
            ],
        ),
    ),
    stays(
        "G",
        plain(
            "a library that needs the input of the edited module",
            &["W", "G"],
            &[
                (
                    "lakefile.lean",
                    "$HEAD\npackage w\nlean_lib W\nlean_lib G where\n  needs := #[`@/+W:input]\n",
                ),
                G,
            ],
        ),
    ),
    stays(
        "B",
        plain(
            "a library that needs a target that reads the edited file",
            &["W", "B"],
            &[
                (
                    "lakefile.lean",
                    "$HEAD\npackage w\ntarget gen : Unit := do\n  (← inputTextFile \"W.lean\").mapM fun _ => pure ()\nlean_lib W\nlean_lib B where\n  needs := #[gen]\n",
                ),
                ("B.lean", "def b := 1\n#eval b\n"),
            ],
        ),
    ),
    stays(
        "B",
        plain(
            "a library that needs an input file that is the edited one",
            &["W", "B"],
            &[
                (
                    "lakefile.lean",
                    "$HEAD\npackage w\ninput_file gen where\n  path := \"W.lean\"\n  text := true\nlean_lib W\nlean_lib B where\n  needs := #[gen]\n",
                ),
                ("B.lean", "def b := 1\n#eval b\n"),
            ],
        ),
    ),
    plain(
        "a library that needs a file a target writes",
        &["W", "B"],
        &[
            (
                "lakefile.lean",
                "$HEAD\npackage w\ntarget gen : System.FilePath := Job.async do\n  let f : System.FilePath := \"data.txt\"\n  IO.FS.writeFile f (toString (← IO.FS.readFile \"W.lean\").length)\n  addTrace (← computeTrace f)\n  return f\nlean_lib W\nlean_lib B where\n  needs := #[gen]\n",
            ),
            ("B.lean", "#eval IO.println (include_str \"data.txt\")\n"),
        ],
    ),
    // What a dependency's code reads, writes, prints or needs.
    plain(
        "a dependency's target that writes in the workspace",
        &["W", "p/t"],
        &[
            ("lakefile.lean", "$ROOT"),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := Job.async do\n  let h ← IO.FS.Handle.mk \"log\" .append\n  h.putStrLn \"x\"\n  h.flush\n  logInfo s!\"read: {(← IO.FS.readFile \"log\").length}\"\n",
            ),
        ],
    ),
    plain(
        "a dependency's target that prints by itself",
        &["W", "p/t"],
        &[
            ("lakefile.lean", "$ROOT"),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := Job.async do\n  IO.println \"said\"\n",
            ),
        ],
    ),
    plain(
        "a dependency's target that reads the edited file",
        &["W", "p/t"],
        &[
            ("lakefile.lean", "$ROOT"),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := Job.async do\n  logInfo s!\"read: {(← IO.FS.readFile \"W.lean\").length}\"\n",
            ),
        ],
    ),
    plain(
        "a dependency's target that reads the edited file by Lake's path",
        &["W", "p/t"],
        &[
            ("lakefile.lean", "$ROOT"),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := do\n  $W let f := m.leanFile\n  Job.async do logInfo s!\"read: {(← IO.FS.readFile f).length}\"\n",
            ),
        ],
    ),
    plain(
        "a dependency's target that asks git about the package",
        &["W", "p/t"],
        &[
            ("lakefile.lean", "$ROOT"),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := Job.async do\n  let o ← IO.Process.output { cmd := \"git\", args := #[\"diff\", \"--exit-code\", \"HEAD\"] }\n  logInfo s!\"changes: {o.exitCode}\"\n",
            ),
        ],
    ),
    plain(
        "a dependency's input file that is the edited one",
        &["W", "p/t"],
        &[
            ("lakefile.lean", "$ROOT"),
            (
                "dep/lakefile.lean",
                "$DEPinput_file src where\n  path := \"../W.lean\"\n  text := true\ntarget t : Unit := do\n  (← src.fetch).mapM fun _ => do logInfo s!\"trace: {(← getTrace).hash}\"\n",
            ),
        ],
    ),
    plain(
        "a dependency's target that needs the edited module",
        &["W", "p/t"],
        &[
            ("lakefile.lean", "$ROOT"),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := do\n  $W (← m.input.fetch).mapM fun i => do logInfo s!\"trace: {i.trace.hash}\"\n",
            ),
        ],
    ),
    plain(
        "a dependency's target that reads what the package's own writes",
        &["W", "w/r", "p/t"],
        &[
            (
                "lakefile.lean",
                "$ROOTtarget r : Unit := Job.async do\n  IO.FS.writeFile \"out.txt\" (toString (← IO.FS.readFile \"W.lean\").length)\n",
            ),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := Job.async do\n  IO.sleep 1500\n  logInfo s!\"read: {← IO.FS.readFile \"out.txt\"}\"\n",
            ),
        ],
    ),
    plain(
        "a dependency's target that lists what the package's own makes",
        &["W", "w/r", "p/t"],
        &[
            (
                "lakefile.lean",
                "$ROOTtarget r : Unit := Job.async do\n  IO.FS.createDirAll \"made\"\n  IO.FS.writeFile s!\"made/{(← IO.FS.readFile \"W.lean\").length}\" \"\"\n",
            ),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := Job.async do\n  IO.sleep 1500\n  logInfo s!\"files: {(← System.FilePath.readDir \"made\").size}\"\n",
            ),
        ],
    ),
    plain(
        "a dependency built in the build before the edit",
        &["W", "P"],
        &[
            ("lakefile.lean", "$ROOT"),
            ("dep/lakefile.lean", "$DEPlean_lib P\n"),
            ("dep/P.lean", "theorem p : 1 = 2 := by sorry\n"),
        ],
    ),
    plain(
        "a dependency's target that panics",
        &["W", "p/t"],
        &[
            ("lakefile.lean", "$ROOT"),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := do\n  let n : Nat := panic! s!\"no {(← IO.FS.readFile \"x.txt\").length}\"\n  logInfo s!\"read: {n}\"\n  return .nil\n",
            ),
            ("x.txt", "x"),
        ],
    ),
    Workspace {
        env: &[("ADV", ["1", "1", "1", "2", "2", "3"])],
        ..plain(
            "a dependency's target that traces",
            &["W", "p/t"],
            &[
                ("lakefile.lean", "$ROOT"),
                (
                    "dep/lakefile.lean",
                    "$DEPtarget t : Unit := do\n  let n ← dbgTrace \"traced here\" fun _ => IO.getEnv \"ADV\"\n  logInfo s!\"read: {n}\"\n  return .nil\n",
                ),
            ],
        )
    },
    plain(
        "a dependency's target that draws numbers",
        &["W", "p/t"],
        &[
            ("lakefile.lean", "$ROOT"),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := do\n  logInfo s!\"read: {decide ((← IO.rand 0 1000000000) ≤ 1000000000)}\"\n  let h ← IO.FS.Handle.mk \"numbers.txt\" .append\n  h.putStrLn s!\"{← IO.rand 0 1000000000}\"\n  h.flush\n  logInfo s!\"drawn: {(← IO.FS.lines \"numbers.txt\").size}\"\n  return .nil\n",
            ),
        ],
    ),
    plain(
        "a dependency's target that asks the store",
        &["W", "p/t"],
        &[
            ("lakefile.lean", "$ROOT"),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := do\n  let s ← (← readThe BuildStoreRef).get\n  let js : Array (Job ModuleOutputArtifacts) := s.toArray.filterMap fun ⟨k, v⟩ => match k with\n    | .facet (.module _) f | .facet (.packageModule _ _) f => if h : f = Module.leanArtsFacet then some (cast (by unfold BuildData; simp [h]) v) else none\n    | _ => none\n  for j in js do let _ ← j.await\n  logInfo s!\"read: {js.size}\"\n  return .nil\n",
            ),
        ],
    ),
    // What the package's own code does, and what else that reaches.
    plain(
        "a module facet of the package's own",
        &["W", "U:seen_all"],
        &[
            (
                "lakefile.lean",
                "$HEAD\npackage w\nlean_lib W\nlean_lib U\nmodule_facet seen (_mod) : Unit := Job.async do\n  logInfo s!\"read: {(← IO.FS.readFile \"W.lean\").length}\"\nlibrary_facet seen_all (lib) : Unit := do\n  let mods ← (← lib.modules.fetch).await\n  return Job.mixArray (← mods.mapM (fetch <| ·.facet `seen))\n",
            ),
            ("U.lean", "def u := 1\n"),
        ],
    ),
    plain(
        "the package's own target that reads the clock",
        &["W", "w/r", "P"],
        &[
            (
                "lakefile.lean",
                "$ROOTtarget r : Unit := Job.async do\n  logInfo s!\"read: {decide ((← IO.monoMsNow) > 0)} {(← IO.FS.readFile \"W.lean\").length}\"\n",
            ),
            ("dep/lakefile.lean", "$DEPlean_lib P\n"),
            ("dep/P.lean", "theorem p : 1 = 2 := by sorry\n"),
        ],
    ),
    plain(
        "own target writes a module from the edited one",
        &["w/gen", "W", "G"],
        &[
            (
                "lakefile.lean",
                "$HEAD\n$PUTpackage w\nlean_lib W\nlean_lib G\ntarget gen : Unit := do\n  put \"G.lean\" s!\"def g := {(← IO.FS.readFile \"W.lean\").length}\\n#eval g\\n\"\n  return .nil\n",
            ),
            G,
        ],
    ),
    plain(
        "own target writes a module from the edited one, by Lake's path",
        &["w/gen", "W", "G"],
        &[
            (
                "lakefile.lean",
                "$HEAD\n$PUTpackage w\nlean_lib W\nlean_lib G\ntarget gen : Unit := do\n  $W put \"G.lean\" s!\"def g := {(← IO.FS.readFile m.leanFile).length}\\n#eval g\\n\"\n  return .nil\n",
            ),
            G,
        ],
    ),
    plain(
        "own target writes a module from the edited one's trace",
        &["w/gen", "G"],
        &[
            (
                "lakefile.lean",
                "$HEAD\n$PUTpackage w\nlean_lib W\nlean_lib G\ntarget gen : Unit := do\n  $W let h := match (← (← m.input.fetch).wait) with | .ok _ s => s.trace.hash.val | .error _ _ => 0\n  put \"G.lean\" s!\"def g := {h % 7}\\n#eval g\\n\"\n  return .nil\n",
            ),
            G,
        ],
    ),
    Workspace {
        env: &[("ADV", ["1", "1", "1", "2", "2", "3"])],
        ..plain(
            "own target writes a module from a variable",
            &["w/gen", "W", "G"],
            &[
                (
                    "lakefile.lean",
                    "$HEAD\n$PUTpackage w\nlean_lib W\nlean_lib G\ntarget gen : Unit := do\n  put \"G.lean\" s!\"def g := {(← Std.Internal.UV.System.osGetenv \"ADV\").getD \"0\"}\\n#eval g\\n\"\n  return .nil\n",
                ),
                G,
            ],
        )
    },
    plain(
        "own target that awaits the edited module writes another",
        &["w/gen", "G"],
        &[
            (
                "lakefile.lean",
                "$HEAD\n$PUTpackage w\nlean_lib W\nlean_lib G\ntarget gen : Unit := do\n  $W let _ ← (← m.leanArts.fetch).await\n  put \"G.lean\" s!\"def g := {(← IO.FS.readFile \"len.txt\").trimAscii}\\n#eval g\\n\"\n  return .nil\n",
            ),
            G,
            ("len.txt", "0"),
        ],
    ),
    plain(
        "own target writes what a dependency reads",
        &["w/gen", "W", "p/t"],
        &[
            (
                "lakefile.lean",
                "$ROOT$PUTtarget gen : Unit := do\n  put \"out.txt\" s!\"{(← IO.FS.readFile \"W.lean\").length}\"\n  return .nil\n",
            ),
            ("out.txt", "0"),
            READS_OUT,
        ],
    ),
    plain(
        "own target writes what a dependency reads, by Lake's path",
        &["w/gen", "W", "p/t"],
        &[
            (
                "lakefile.lean",
                "$ROOT$PUTtarget gen : Unit := do\n  $W put \"out.txt\" s!\"{(← IO.FS.readFile m.leanFile).length}\"\n  return .nil\n",
            ),
            ("out.txt", "0"),
            READS_OUT,
        ],
    ),
    plain(
        "own target writes what a dependency reads, from the edited one's trace",
        &["w/gen", "p/t"],
        &[
            (
                "lakefile.lean",
                "$ROOT$PUTtarget gen : Unit := do\n  $W let h := match (← (← m.input.fetch).wait) with | .ok _ s => s.trace.hash.val | .error _ _ => 0\n  put \"out.txt\" s!\"{h % 97}\"\n  return .nil\n",
            ),
            ("out.txt", "0"),
            READS_OUT,
        ],
    ),
    Workspace {
        env: &[("ADV", ["1", "1", "1", "2", "2", "3"])],
        ..plain(
            "own target writes what a dependency reads, from a variable",
            &["w/gen", "W", "p/t"],
            &[
                (
                    "lakefile.lean",
                    "$ROOT$PUTtarget gen : Unit := do\n  put \"out.txt\" s!\"{(← Std.Internal.UV.System.osGetenv \"ADV\").getD \"0\"}\"\n  return .nil\n",
                ),
                ("out.txt", "0"),
                READS_OUT,
            ],
        )
    },
    Workspace {
        links: &[("ln", "real", false)],
        ..plain(
            "own target writes through a link",
            &["w/gen", "W", "p/t"],
            &[
                (
                    "lakefile.lean",
                    "$ROOTtarget gen : Unit := do\n  IO.FS.writeFile \"ln/x\" s!\"{(← IO.FS.readFile \"W.lean\").length}\"\n  return .nil\n",
                ),
                ("real/x", "0"),
                (
                    "dep/lakefile.lean",
                    "$DEPtarget t : Unit := do\n  logInfo s!\"read: {(← IO.FS.readFile \"real/x\").trimAscii}\"\n  return .nil\n",
                ),
            ],
        )
    },
    Workspace {
        links: &[("hard1", "hard2", true)],
        ..plain(
            "own target writes a file with two names",
            &["w/gen", "W", "p/t"],
            &[
                (
                    "lakefile.lean",
                    "$ROOTtarget gen : Unit := do\n  IO.FS.writeFile \"hard1\" s!\"{(← IO.FS.readFile \"W.lean\").length}\"\n  return .nil\n",
                ),
                ("hard2", "0"),
                (
                    "dep/lakefile.lean",
                    "$DEPtarget t : Unit := do\n  logInfo s!\"read: {(← IO.FS.readFile \"hard2\").trimAscii}\"\n  return .nil\n",
                ),
            ],
        )
    },
    Workspace {
        later: &[(4, "sub/flag")],
        ..plain(
            "own target changes directory",
            &["w/cd", "W", "p/t"],
            &[
                (
                    "lakefile.lean",
                    "$ROOTtarget cd : Unit := do\n  IO.Process.setCurrentDir \"sub\"\n  return .nil\n",
                ),
                ("sub/keep", ""),
                (
                    "dep/lakefile.lean",
                    "$DEPtarget t : Unit := do\n  logInfo s!\"read: {← FilePath.pathExists \"flag\"} {← FilePath.pathExists \"sub/flag\"}\"\n  return .nil\n",
                ),
            ],
        )
    },
    plain(
        "own target sets a variable",
        &["w/set", "W", "p/t"],
        &[
            (
                "lakefile.lean",
                "$ROOTtarget set : Unit := do\n  Std.Internal.UV.System.osSetenv \"ADV2\" s!\"{(← IO.FS.readFile \"W.lean\").length}\"\n  return .nil\n",
            ),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := do\n  logInfo s!\"read: {← IO.getEnv \"ADV2\"}\"\n  return .nil\n",
            ),
        ],
    ),
    plain(
        "own target sets a variable for some texts",
        &["w/set", "W", "p/t"],
        &[
            (
                "lakefile.lean",
                "$ROOTtarget set : Unit := do\n  $W if (← IO.FS.readFile m.leanFile).length % 2 == 0 then Std.Internal.UV.System.osSetenv \"ADV2\" \"even\"\n  return .nil\n",
            ),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := do\n  logInfo s!\"read: {← IO.getEnv \"ADV2\"}\"\n  return .nil\n",
            ),
        ],
    ),
    plain(
        "own target chooses by the edited file which of a dependency's it needs",
        &["w/r", "W"],
        &[
            (
                "lakefile.lean",
                "$ROOTtarget r : Unit := do\n  let some t ← findPackageByName? `p | error \"no p\"\n  $W let s ← IO.FS.readFile m.leanFile\n  let _ ← (← t.fetchTargetJob (if s.length % 2 == 0 then `t else `u)).await\n  return .nil\n",
            ),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := do\n  logInfo \"read: even\"\n  return .nil\ntarget u : Unit := do\n  logInfo \"read: odd\"\n  return .nil\n",
            ),
        ],
    ),
    plain(
        "own target makes what a dependency lists",
        &["w/gen", "W", "p/t"],
        &[
            (
                "lakefile.lean",
                "$ROOTtarget gen : Unit := do\n  let f : FilePath := s!\"made/{(← IO.FS.readFile \"W.lean\").length}\"\n  unless ← f.pathExists do IO.FS.writeFile f \"\"\n  return .nil\n",
            ),
            ("made/keep", ""),
            (
                "dep/lakefile.lean",
                "$DEPtarget t : Unit := do\n  logInfo s!\"read: {(← FilePath.readDir \"made\").size}\"\n  return .nil\n",
            ),
        ],
    ),
    Workspace {
        env: &[("SLEAN_PACK", ["0"; 6])],
        ..plain(
            "a dependency's target reads the edited module's artifacts, after it",
            &["w/r"],
            &[
                (
                    "lakefile.lean",
                    "$ROOTtarget r : Unit := do\n  $W let _ ← (← m.leanArts.fetch).await\n  let some t ← findPackageByName? `p | error \"no p\"\n  let _ ← (← t.fetchTargetJob `t).await\n  return .nil\n",
                ),
                (
                    "dep/lakefile.lean",
                    "$DEPtarget t : Unit := do\n  logInfo s!\"read: {decide ((← IO.FS.readBinFile \".lake/build/lib/lean/W.olean\").size > 0)} {hash (← IO.FS.readFile \".lake/build/lib/lean/W.olean.hash\")}\"\n  return .nil\n",
                ),
            ],
        )
    },
];

/// `text` with [`PARTS`] in it.
fn whole(text: &str) -> String {
    PARTS
        .iter()
        .fold(text.to_string(), |text, (part, is)| text.replace(part, is))
}

/// What each build of the workspace says.
fn builds(
    lake: &Path,
    dir: &Path,
    of: &Workspace,
    sysroot: Option<(&str, &str)>,
) -> Result<Vec<(i32, Vec<String>)>, String> {
    let _ = std::fs::remove_dir_all(dir);
    let w = dir.join("w");
    let io = |e: std::io::Error| format!("{}: {e}", w.display());
    write(&w.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(&w.join(".gitignore"), "/.lake\n")?;
    for (f, text) in of.files {
        write(&w.join(f), &whole(text))?;
    }
    for (name, to, hard) in of.links {
        #[cfg(unix)]
        let soft = std::os::unix::fs::symlink;
        #[cfg(not(unix))]
        let soft = |from: &str, to: std::path::PathBuf| std::os::windows::fs::symlink_dir(from, to);
        if *hard {
            std::fs::hard_link(w.join(to), w.join(name)).map_err(io)?;
        } else {
            soft(to, w.join(name)).map_err(io)?;
        }
    }
    write(&w.join("W.lean"), of.edits[0].unwrap_or_default())?;
    for args in [
        &["init", "-q"][..],
        &["add", "."],
        &[
            "-c",
            "user.name=a",
            "-c",
            "user.email=a@b",
            "commit",
            "-qm",
            "one",
        ],
    ] {
        let o = Command::new("git").args(args).current_dir(&w).output();
        if !o.is_ok_and(|o| o.status.success()) {
            return Err(format!("git {args:?} in {}", w.display()));
        }
    }
    let mut out = Vec::new();
    for (i, edit) in of.edits.iter().enumerate() {
        if let Some(text) = edit {
            write(&w.join("W.lean"), text)?;
        }
        for (at, f) in of.later {
            if *at == i {
                write(&w.join(f), "")?;
            }
        }
        // (a build keeps nothing it knows of a file changed just before it)
        std::thread::sleep(std::time::Duration::from_millis(2_100));
        let o = users_command(lake)
            .arg("build")
            .args(of.targets)
            .current_dir(&w)
            .env("SLEAN_CDN", "0")
            .env("XDG_CACHE_HOME", dir.join("cache"))
            .envs(of.env.iter().map(|(name, values)| (*name, values[i])))
            // (else one that stays is drawn now and then, to be built all the same)
            .envs(of.stays.map(|_| ("SLEAN_DEBUG", "none-again")))
            .envs(sysroot)
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        let o = Outcome {
            code: o.status.code().unwrap_or(-1),
            out: String::from_utf8_lossy(&o.stdout).into_owned(),
            err: String::from_utf8_lossy(&o.stderr).into_owned(),
        };
        let (code, lines) = comparable(&o, &w);
        let mut lines: Vec<String> = lines
            .iter()
            // (a panic's backtrace, where the program's code lies; a failed module's command, which names
            // the toolchain and the files it writes; an object, which slean compiles from the module's IR
            // and its imports', so also where its C stays the same: spec 017 FR64)
            .filter(|l| !is_a_frame(l) && !l.starts_with("trace: .> ") && !l.ends_with(":c.o"))
            .map(|l| without_total(l))
            .collect();
        lines.sort();
        out.push((code, lines));
    }
    Ok(out)
}

/// Whether `l` is of a panic's backtrace: `lean(f+0x12) [0x34]`, or `3   lean   0x0000000000000034 f + 18` on a Mac.
fn is_a_frame(l: &str) -> bool {
    let mut words = l.split_whitespace();
    let is_numbered = words.next().is_some_and(|n| n.parse::<usize>().is_ok());
    l.contains("[0x") || is_numbered && words.nth(1).is_some_and(|at| at.starts_with("0x"))
}

/// The line `l` of Lake's monitor, `[_/total]` without its total: how many jobs there are is known only
/// as they start.
pub(super) fn without_total(l: &str) -> String {
    match l
        .split_once("[_/")
        .and_then(|(a, b)| Some((a, b.split_once(']')?.1)))
    {
        Some((mark, job)) => format!("{mark}{job}"),
        None => l.to_string(),
    }
}

/// What stock Lake's build `b` says, where the module `m` that ran in it stays in slean's: that's no job that did something, and one that had said something says it again.
fn as_it_stays((code, lines): (i32, Vec<String>), m: &str) -> (i32, Vec<String>) {
    let ran = |sign: &str| format!("{sign}  Built {m}");
    let said = |l: String| match l == ran("ℹ") {
        true => format!("ℹ  Replayed {m}"),
        false => l,
    };
    let lines = lines.into_iter().filter(|l| *l != ran("✔"));
    let mut lines: Vec<String> = lines.map(said).collect();
    lines.sort();
    (code, lines)
}

/// What the build `b` says, but for the lines of `jobs`, and where there are any for how many jobs there were.
fn without((code, lines): &(i32, Vec<String>), jobs: &[&str]) -> (i32, Vec<String>) {
    let is_one = |l: &str| jobs.iter().any(|j| l.ends_with(&format!(" Built {j}")));
    let counts = |l: &str| l.starts_with("Build completed successfully (");
    let of = |l: &&String| !is_one(l) && (jobs.is_empty() || !counts(l));
    (*code, lines.iter().filter(of).cloned().collect())
}

/// What slean's builds of [`WORKSPACES`] say that stock Lake's do not.
pub(super) fn wrong(
    root: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let stock = super::reference_lake()?;
    let of = |workspace: &Workspace| -> Result<Vec<String>, String> {
        let name = workspace.name;
        let dir = root.join(name.replace([' ', '\'', ','], "-"));
        let (right, ours) = slean_base::sync::scope(|s| {
            let right = s.spawn(|| builds(&stock, &dir.join("stock"), workspace, None));
            let ours = builds(lake, &dir.join("slean"), workspace, Some(sysroot));
            (right.join().expect("stock Lake's builds"), ours)
        });
        let (right, ours) = (right?, ours?);
        let mut wrong = Vec::new();
        let codes: Vec<i32> = right.iter().map(|b| b.0).collect();
        let must = match workspace.edits == PROOFS {
            true => [0, 0, 1, 1, 0, 0],
            false => [0; 6],
        };
        if codes != must {
            wrong.push(format!("{name}: stock Lake's builds: {right:?}"));
        }
        for (i, (a, b)) in right.iter().zip(&ours).enumerate() {
            // (the first one builds all, and so does one behind another that failed before it came to the module)
            let a = &match workspace.stays.filter(|_| STAY && i > 0) {
                Some(m) => as_it_stays(a.clone(), m),
                None => a.clone(),
            };
            if without(a, workspace.in_memory) != without(b, workspace.in_memory) {
                wrong.push(format!(
                    "{name}: build {}: slean {b:?}, stock Lake {a:?}",
                    i + 1
                ));
            }
        }
        Ok(wrong)
    };
    let next = std::sync::atomic::AtomicUsize::new(0);
    let wrong = std::sync::Mutex::new(Vec::new());
    // (one of the check's steps that run beside each other, each within its own room)
    let threads = slean_oracle::machine::cpus().div_ceil(4);
    slean_base::sync::scope(|s| {
        for _ in 0..threads.min(16) {
            s.spawn(|| {
                while let Some(w) =
                    WORKSPACES.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                {
                    let found = of(w).unwrap_or_else(|e| vec![format!("{}: {e}", w.name)]);
                    wrong
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .extend(found);
                }
            });
        }
    });
    let mut wrong = wrong.into_inner().unwrap_or_else(|e| e.into_inner());
    wrong.sort();
    Ok(wrong)
}
