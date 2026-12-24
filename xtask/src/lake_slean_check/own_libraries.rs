//! Step 112 (spec 044 FR43): modules that load a native library while they are elaborated, by turns one of
//! two that define the same function, in a build that runs many modules in one process; modules that
//! load none, for which there is no such function (with another's, one proved `False`); Lake's own
//! code loading one while modules run; and the files that one `verify-batch` and one REPL server
//! check.

use slean_oracle::toolchain::users_command;
use std::path::Path;
use std::process::Command;

/// A library's one function, `which`, at the symbol the interpreter looks for: `K` thousands plus how
/// often it was called, which only the library's own variable knows.
const LIBRARY: &str = "static unsigned long calls = 0;
void *lp_own_which___boxed(void *n) {
    (void)n;
    calls += 1;
    return (void *)(((@K * 1000 + calls) << 1) | 1);
}
";

/// What each module does once its library is loaded.
const USES: &str = "@[extern \"own_which\"] opaque which (n : Nat) : Nat
#eval which 0
#eval which 1
theorem t : which 2 / 1000 = @K := by native_decide
";

/// The modules, by name, each made for both libraries: `@K` is the library's number, `@D` the directory
/// of the libraries and of the files the modules write.
const MODULES: &[(&str, &str)] = &[
    // its text names the function that loads
    (
        "Named",
        "import Lean.LoadDynlib\n#eval show IO Unit from Lean.loadDynlib \"@D/lib@K.so\"\n",
    ),
    // a function of an import does
    ("Hidden", "import Own.Loader\n#eval load @K\n"),
    // the same, once the module has changed something: it can't run again in this build
    (
        AFTER,
        "import Own.Loader\n#eval ran \"@N\"\n#eval load @K\n#eval ran \"@N\"\n",
    ),
    // an import's initializer does
    ("Start", "import Own.AtStart@K\n"),
];

/// The modules whose first run is refused the library.
const AFTER: &str = "After";
const REFUSED: &str =
    "a module that loads a library runs in a process of its own, and this one has already";

const LOADER: &str = "import Lean.LoadDynlib
def load (k : Nat) : IO Unit := Lean.loadDynlib s!\"@D/lib{k}.so\"
def ran (what : String) : IO Unit := do
  let h ← IO.FS.Handle.mk s!\"@D/ran/{what}\" .append
  h.putStrLn \"ran\"
";

/// A module that loads no library: the function it declares is in none that it has. Another's gives 1000
/// at least for 0, which this one's own definition says is 0.
const NONE: &str = "#eval IO.sleep @T
@[extern \"own_which\"] def which (n : Nat) : Nat := n
#eval which 0
theorem big : which 0 ≥ 1000 := by native_decide
theorem wrong : False := absurd big (by decide)
#print axioms wrong
";

/// How many modules of each kind.
const EACH: usize = 6;

/// A lakefile, and what is built.
struct Workspace {
    name: &'static str,
    lakefile: (&'static str, &'static str),
    targets: &'static [&'static str],
    threads: Option<&'static str>,
}

const TOML: (&str, &str) = (
    "lakefile.toml",
    "name = \"own\"\ndefaultTargets = [\"Own\"]\n\n[[lean_lib]]\nname = \"Own\"\nglobs = [\"Own.+\"]\n",
);

const WORKSPACES: &[Workspace] = &[
    Workspace {
        name: "toml",
        lakefile: TOML,
        targets: &[],
        threads: None,
    },
    Workspace {
        name: "one-thread",
        lakefile: TOML,
        targets: &[],
        threads: Some("1"),
    },
    // Lake's own process has a library too, as a lakefile that is elaborated may load one
    Workspace {
        name: "lakefile-loads",
        lakefile: (
            "lakefile.lean",
            "import Lake\nopen Lake DSL\nrun_cmd (Lean.loadDynlib \"@D/lib1.so\" : IO Unit)\npackage own\n@[default_target]\nlean_lib Own where\n  globs := #[.submodules `Own]\n",
        ),
        targets: &[],
        threads: None,
    },
    // … or a target, while modules run
    Workspace {
        name: "target-loads",
        lakefile: (
            "lakefile.lean",
            "import Lake\nopen Lake DSL\npackage own\nlean_lib Own where\n  globs := #[.submodules `Own]\ntarget late : Unit := Job.async do\n  IO.sleep 400\n  Lean.loadDynlib \"@D/lib1.so\"\n",
        ),
        targets: &["late", "Own"],
        threads: None,
    },
    Workspace {
        name: "target-loads-one-thread",
        lakefile: (
            "lakefile.lean",
            "import Lake\nopen Lake DSL\npackage own\nlean_lib Own where\n  globs := #[.submodules `Own]\ntarget late : Unit := Job.async do\n  Lean.loadDynlib \"@D/lib1.so\"\n",
        ),
        targets: &["Own", "late"],
        threads: Some("1"),
    },
];

/// Writes the workspace and compiles its libraries.
fn make(dir: &Path, workspace: &Workspace) -> Result<(), String> {
    let at = |e: std::io::Error| format!("{}: {e}", dir.display());
    std::fs::create_dir_all(dir.join("ran")).map_err(at)?;
    let d = dir.display().to_string();
    for k in ["1", "2"] {
        let source = dir.join(format!("lib{k}.c"));
        super::write(&source, &LIBRARY.replace("@K", k))?;
        let made = Command::new("cc")
            .args(["-shared", "-fPIC", "-o"])
            .arg(dir.join(format!("lib{k}.so")))
            .arg(&source)
            .status()
            .map_err(at)?;
        if !made.success() {
            return Err(format!("cc of {}: {made}", source.display()));
        }
        let start = format!("import Own.Loader\ninitialize load {k}\n");
        super::write(&dir.join(format!("Own/AtStart{k}.lean")), &start)?;
    }
    let (name, text) = workspace.lakefile;
    super::write(&dir.join(name), &text.replace("@D", &d))?;
    super::write(&dir.join("Own/Loader.lean"), &LOADER.replace("@D", &d))?;
    for i in 0..EACH {
        let k = (i % 2 + 1).to_string();
        for (name, text) in MODULES {
            let name = format!("{name}{i}");
            let text = format!("{text}{USES}")
                .replace("@D", &d)
                .replace("@K", &k)
                .replace("@N", &name);
            super::write(&dir.join(format!("Own/{name}.lean")), &text)?;
        }
        // (they look for the function at different times, before and after the others load theirs)
        let none = NONE.replace("@T", &(300 * i).to_string());
        super::write(&dir.join(format!("Own/None{i}.lean")), &none)?;
    }
    Ok(())
}

/// What `lake build` says of the modules, a line each.
fn build(
    dir: &Path,
    workspace: &Workspace,
    lake: &Path,
    env: &[(&str, &str)],
) -> Result<Vec<String>, String> {
    let out = users_command(lake)
        .arg("build")
        .args(workspace.targets)
        .current_dir(dir)
        .env("SLEAN_CDN", "0")
        .envs(workspace.threads.map(|n| ("LEAN_NUM_THREADS", n)))
        .envs(env.iter().copied())
        .output()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let of_a_module = |l: &&str| {
        l.split_once(": ")
            .is_some_and(|(_, l)| l.starts_with("Own/"))
    };
    let mut said: Vec<String> = text
        .lines()
        .filter(of_a_module)
        .map(str::to_string)
        .collect();
    said.sort_unstable();
    said.push(format!("exit {:?}", out.status.code()));
    Ok(said)
}

/// Two files, of which only the first loads a library, whose function the second's own declaration names.
const LOADS: &str = "import Lean.LoadDynlib
#eval show IO Unit from Lean.loadDynlib \"@D/lib.so\"
@[extern \"which\"] opaque which (n : Nat) : Nat
#eval which 0
";
const DOES_NOT: &str = "import Lean.LoadDynlib
@[extern \"which\"] def which (n : Nat) : Nat := n
theorem big : which 0 ≥ 1000 := by native_decide
theorem wrong : False := absurd big (by decide)
";

/// The same with many files that one `verify-batch` checks, and one REPL server: the first finds its
/// library's function, and no other does.
fn for_many_wrong(dir: &Path, lean: &Path) -> Result<Vec<String>, String> {
    use std::io::Write as _;
    use std::process::Stdio;
    let at = |e: std::io::Error| format!("{}: {e}", dir.display());
    let library = LIBRARY
        .replace("@K", "1")
        .replace("lp_own_which", "l_which");
    super::write(&dir.join("lib.c"), &library)?;
    let made = Command::new("cc")
        .args(["-shared", "-fPIC", "-o", "lib.so", "lib.c"])
        .current_dir(dir)
        .status()
        .map_err(at)?;
    if !made.success() {
        return Err(format!("cc of lib.c: {made}"));
    }
    let files = [LOADS, DOES_NOT, DOES_NOT].map(|f| f.replace("@D", &dir.display().to_string()));
    let mut wrong = Vec::new();
    let mut look = |who: &str, i: usize, said: &str| {
        let right = match i {
            0 => said.contains("1001"),
            _ => said.contains("Could not find native implementation"),
        };
        if !right {
            wrong.push(format!("{who}, file {i}: {said}"));
        }
    };
    let run = |mut command: Command, input: String| -> Result<String, String> {
        let command = command.current_dir(dir);
        let piped = command.stdin(Stdio::piped()).stdout(Stdio::piped());
        let mut child = piped.stderr(Stdio::null()).spawn().map_err(at)?;
        let mut stdin = child.stdin.take().ok_or("no input")?;
        stdin.write_all(input.as_bytes()).map_err(at)?;
        drop(stdin);
        let out = child.wait_with_output().map_err(at)?;
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    };
    let line = |code: &String| serde_json::json!({"id": 0, "code": code}).to_string() + "\n";
    let mut batch = users_command(lean);
    batch.args(["verify-batch", "-", "--jobs", "1"]);
    let said = run(batch, files.iter().map(line).collect())?;
    for i in 0..files.len() {
        look("verify-batch", i, said.lines().nth(i).unwrap_or_default());
    }
    let socket = dir.join("repl.sock");
    let mut server = users_command(lean);
    server
        .args(["repl", "--serve"])
        .arg(&socket)
        .current_dir(dir);
    let server = server
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    let mut server = crate::util::own_process_group(server).spawn().map_err(at)?;
    let started = std::time::Instant::now();
    while !crate::util::socket_ready(&socket) && started.elapsed().as_secs() < 60 {
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    let answers = files.each_ref().map(|code| {
        let mut client = users_command(lean);
        client.arg("repl").env("SLEAN_REPL_SERVER", &socket);
        run(
            client,
            serde_json::json!({"cmd": code}).to_string() + "\n\n",
        )
    });
    // the server, and those it started for its clients' headers
    crate::util::kill_process_group(&mut server);
    let _ = server.wait();
    for (i, said) in answers.into_iter().enumerate() {
        look("a REPL server", i, &said?);
    }
    Ok(wrong)
}

/// What differs from stock Lean's Lake, where each module has a process of its own. The modules that
/// changed something before they load are refused it once, and right in the next build.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stock = super::reference_lake()?;
    let many = scratch.join("many");
    std::fs::create_dir_all(&many).map_err(|e| format!("{}: {e}", many.display()))?;
    let mut wrong = for_many_wrong(&many, &lake.with_file_name("lean"))?;
    for workspace in WORKSPACES {
        let dirs = [
            scratch.join(workspace.name).join("stock"),
            scratch.join(workspace.name).join("slean"),
        ];
        for dir in &dirs {
            make(dir, workspace)?;
        }
        let right = build(&dirs[0], workspace, &stock, &[])?;
        let first = build(&dirs[1], workspace, lake, &[sysroot])?;
        let next = build(&dirs[1], workspace, lake, &[sysroot])?;
        let late = |l: &&String| l.contains(&format!("Own/{AFTER}"));
        let of = |said: &[String], late_too: bool| -> Vec<String> {
            let said = said.iter().filter(|l| late_too || !late(l));
            said.map(|l| l.replace("/slean/", "/stock/")).collect()
        };
        for (which, own, right) in [
            ("first", of(&first, false), of(&right, false)),
            ("next", of(&next, true), of(&right, true)),
        ] {
            // (what was right in the first build isn't built again)
            let missing = right
                .iter()
                .filter(|l| !own.contains(l) && !of(&first, true).contains(l));
            let more = own.iter().filter(|l| !right.contains(l));
            wrong.extend(more.map(|l| format!("{}, {which} build: {l}", workspace.name)));
            wrong.extend(
                missing.map(|l| format!("{}, {which} build, stock's only: {l}", workspace.name)),
            );
        }
        let refused = first.iter().filter(|l| l.contains(REFUSED)).count();
        if refused != EACH {
            wrong.push(format!(
                "{}: {refused} of {EACH} were refused",
                workspace.name
            ));
        }
        // each run of a module changed what it changes once
        for (dir, times) in dirs.iter().zip([2, 4]) {
            for i in 0..EACH {
                let ran = std::fs::read_to_string(dir.join(format!("ran/{AFTER}{i}")));
                let ran = ran.unwrap_or_default().lines().count();
                if ran != times {
                    wrong.push(format!("{}: {AFTER}{i} wrote {ran} lines", dir.display()));
                }
            }
        }
    }
    Ok(wrong)
}
