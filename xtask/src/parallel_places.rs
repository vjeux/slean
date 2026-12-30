//! spec 010 FR105: `cargo xtask parallel-places`: every place at which slean's programs work on several threads, or could, with two
//! inputs for each: one that should gain from more threads, and one that must not lose by them. Each is run with 4, 16 and all of the
//! machine's threads, alone and beside threads that never rest, and what's said of a run is the same everywhere: the clock, the
//! processor time, the memory at its peak, and how long how many of its threads were at work.
//!
//! What a place is and where its code lies stands in [`PLACES`], and a person reads it by `--list`.

#[path = "parallel_places/edits.rs"]
mod edits;
#[path = "parallel_places/inputs.rs"]
mod inputs;
#[path = "parallel_places/own.rs"]
mod own;
#[path = "parallel_places/server.rs"]
mod server;
#[path = "parallel_places/watch.rs"]
mod watch;

use std::path::{Path, PathBuf};
use std::time::Duration;

pub const USAGE: &str = "  parallel-places [--list] [--only TEXT]... [--threads N,N,...] [--busy N,N,...] [--runs N] [--toolchain DIR]
                  [--stock DIR] [--mathlib DIR] [--tsv FILE] [--most-threads N] [--own-pieces]
      spec 010 FR105: the places at which slean works on several threads, or could, each with an input that should gain from more
      threads (`gains`) and one that must not lose by them (`loses`): the clock, the processor time and the peak memory (Pss_Anon of
      the whole tree) of each, and for how much of the time how many of its threads were at work, with 4, 16 and all of the
      machine's threads (--threads), alone and beside as many threads that never rest as the machine has processors (--busy 0,176).
      The best of --runs (3). The inputs are written to target/parallel-places. --list says what the places are, where
      their code is and what one piece of their work is. --only: the places whose name has the text. --stock: a stock Lean toolchain,
      which runs the same inputs (but for the packs, which it has none of). --most-threads: a run of slean's in which one process is seen with more
      than N threads for each that it was given (--threads, and no more than there are processors), and 16 besides, fails. --mathlib: a Mathlib that this toolchain built, for the places that need one.
      --own-pieces: something else instead, what handing out costs those who need nobody: each of 1, 16 and all threads (--threads) has
      pieces of its own of 1, 10 and 100 microseconds, and nobody is idle: the processor time of a piece, by each way to come to the
      next one, and how much more that is than in a loop. (--own-pieces-here, --edits-here, --server-here:
      one such measurement, one of an editor's sessions and one of a web server's, each in a process of its own.)
";

/// A place.
struct Place {
    name: &'static str,
    /// Where its code is.
    code: &'static str,
    /// What one piece of its work is, and how pieces are handed out.
    piece: &'static str,
    /// What isn't handed out, though it could be.
    left: &'static str,
    gains: Input,
    loses: Input,
}

/// What a place is run on: a program of the toolchain's with its arguments.
struct Input {
    what: &'static str,
    run: Run,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Run {
    /// `lean` on the file of this name ([`inputs::write`]), its module's file written.
    Module(&'static str),
    /// `lean --run` of it.
    Program(&'static str),
    /// `lean` on it, with Mathlib's modules to import.
    OverMathlib(&'static str),
    /// `lake build` in the package of this name, from nothing.
    Build(&'static str),
    /// `lake build` of it a second time: all of it is there.
    BuildAgain(&'static str),
    /// `leanchecker` of these modules.
    Check(&'static str),
    /// `leanexport` of these modules.
    Export(&'static str),
    /// `leanchecker --from-export` of the export of these modules, which is made before.
    CheckExport(&'static str),
    /// This tree's `xtask pack-package` of the modules that the package of this name has built.
    Packs(&'static str),
    /// A web server in Lean, built before, that answers so many requests on so many connections, with so much work for each (bytes to hash).
    Server {
        connections: usize,
        requests: usize,
        bytes: usize,
    },
    /// An editor's session on this file: opened, then edited ten times at the line of this number (counted from its end, if it's negative),
    /// each time as soon as all is said of the edit before.
    Edits(&'static str, isize),
}

const PLACES: &[Place] = &[
    Place {
        name: "lake-modules",
        code: "slean-lake build/lake_workers.rs (`modules`, `Slot`), build/schedule.rs; slean-driver lake_worker.rs",
        piece: "a module, once its imports are built; the one with the longest chain of importers first; as many at once as there are threads, \
                each begun once there's room for it (`room.rs`), each a piece of work of slean's threads (`desks::later`)",
        left: "nothing of one module is given to a thread that has no module: at a build's end one chain of modules runs alone",
        gains: Input {
            what: "300 modules that import nothing of each other, each with some theorems and programs",
            run: Run::Build("wide"),
        },
        loses: Input {
            what: "40 modules, each importing the one before",
            run: Run::Build("chain"),
        },
    },
    Place {
        name: "lake-modules-deep",
        code: "as lake-modules; slean-lean env/session_base.rs (what modules with the same imports share); slean-kernel-lean (the records of an \
               environment's constants)",
        piece: "as lake-modules; an import that another module makes just now is waited for",
        left: "most of a module's time is its import, which it makes for itself",
        gains: Input {
            what: "915 modules in 30 layers, each importing `Lean` and one to six of the layers before",
            run: Run::Build("web"),
        },
        loses: Input {
            what: "200 modules that import `Lean` and nothing of each other: what they import is made once",
            run: Run::Build("alike"),
        },
    },
    Place {
        name: "lake-up-to-date",
        code: "slean-lake plan/check.rs, plan/git.rs, plan/record.rs, util/git_prefetch.rs",
        piece: "a file whose stamp is asked for (some microseconds); a git repository; a query to git",
        left: "the plan's own reading, and what follows it",
        gains: Input {
            what: "a second `lake build` of 300 modules",
            run: Run::BuildAgain("wide"),
        },
        loses: Input {
            what: "a second `lake build` of 40",
            run: Run::BuildAgain("chain"),
        },
    },
    Place {
        name: "import",
        code: "slean-lean env/pack_read.rs, env/parallel_import.rs; slean-olean-abi import.rs, reader.rs; slean-olean prevalidate.rs",
        piece: "a module's parts out of a pack; an extension's state (from 1,000 entries on, on idle processors only); a run of one of the \
                environment's maps; a file that nobody has validated yet",
        left: "the walk over the modules, which one thread does; what waits for a table that another thread fills",
        gains: Input {
            what: "`import Lean` alone",
            run: Run::Module("import_lean"),
        },
        loses: Input {
            what: "an empty file",
            run: Run::Module("empty"),
        },
    },
    Place {
        name: "import-mathlib",
        code: "as import",
        piece: "as import, from modules' own files",
        left: "as import: one thread is at work for most of it",
        gains: Input {
            what: "`import Mathlib` alone",
            run: Run::OverMathlib("import_mathlib"),
        },
        loses: Input {
            what: "`import Mathlib.Order.Basic` alone",
            run: Run::OverMathlib("import_basic"),
        },
    },
    Place {
        name: "theorems",
        code: "slean-kernel-lean ahead.rs (`Theorems::begin`, `check_next`); slean-lean env/add_decl.rs (`hand_over`)",
        piece: "a theorem's check, ahead of its turn: 16 at most, where those that wait take 3 ms together and processors are idle",
        left: "definitions, and what waits for one",
        gains: Input {
            what: "24 theorems by `decide`, each half a second to check",
            run: Run::Module("theorems"),
        },
        loses: Input {
            what: "20,000 theorems that one command adds, each some 40 microseconds to check",
            run: Run::Module("small_theorems"),
        },
    },
    Place {
        name: "decided",
        code: "slean-kernel-lean ahead.rs (`found`), slean-lean env/add_decl.rs; slean-rt-core task.rs (`lending`)",
        piece: "a theorem's check, as in `theorems`; but whoever adds the theorem waits for its turn, and another worker goes on for him",
        left: "what one that waits could do himself: a check that nobody has begun",
        gains: Input {
            what: "100 modules, each with 200 facts by `decide +kernel`, as a project that writes down tables has them",
            run: Run::Build("laws"),
        },
        loses: Input {
            what: "1,000 such facts in one file",
            run: Run::Module("decided"),
        },
    },
    Place {
        name: "one-check",
        code: "slean-kernel nbe/",
        piece: "none: a check runs on one thread",
        left: "the parts of a conjunction, of a constructor's arguments, of two terms that are compared",
        gains: Input {
            what: "one theorem by `decide` that is 24 parts under `&&`, half a second each",
            run: Run::Module("one_check"),
        },
        loses: Input {
            what: "300 theorems of eight parts, each some microseconds",
            run: Run::Module("small_checks"),
        },
    },
    Place {
        name: "elaboration",
        code: "slean-rt-core task.rs; Lean's Elab/MutualDef.lean, AddDecl.lean, CoreM.lean and Language/Lean.lean, which make the tasks",
        piece: "a theorem's proof; a command's linters; what reports a snapshot. Lean says what a task is, the task manager's workers \
                take them, as many as threads, and none of them has one of the places of slean's own work",
        left: "a definition's body and its compilation, which the next command waits for",
        gains: Input {
            what: "400 theorems, each found by tactics in some milliseconds",
            run: Run::Module("proofs"),
        },
        loses: Input {
            what: "800 definitions, each using the one before",
            run: Run::Module("definitions"),
        },
    },
    Place {
        name: "library-search",
        code: "slean-rt-core task.rs; Lean's Meta/LazyDiscrTree.lean (`createImportedDiscrTree`)",
        piece: "the constants of some modules, a thousand at a time",
        left: "the candidates that are tried one after another",
        gains: Input {
            what: "`exact?` over all that `import Lean` brings",
            run: Run::Module("library_search"),
        },
        loses: Input {
            what: "`exact?` where a hypothesis answers",
            run: Run::Module("library_search_small"),
        },
    },
    Place {
        name: "tasks",
        code: "slean-rt-core task.rs",
        piece: "a task of the program's own",
        left: "nothing: the program says what's a task",
        gains: Input {
            what: "256 tasks of some 40 ms each, in the runtime's own code",
            run: Run::Program("tasks"),
        },
        loses: Input {
            what: "430,000 tasks that do next to nothing: a chain, a crowd, a tree",
            run: Run::Program("small_tasks"),
        },
    },
    Place {
        name: "one-module-written",
        code: "slean-lean env/module_data.rs (`write_module_slean`); slean-olean-abi module_files; slean-pack adapter.rs",
        piece: "none: what a module's file holds is gathered, laid out and compressed on one thread, after the last command",
        left: "its parts (`.olean`, `.olean.server`, `.olean.private`, the IR, the `.ilean`), and the pages of each",
        gains: Input {
            what: "a module with 1,500 lists of 400 numbers, 62 MB",
            run: Run::Module("tables"),
        },
        loses: Input {
            what: "a module with nothing in it",
            run: Run::Module("empty"),
        },
    },
    Place {
        name: "machine-code",
        code: "Lake's jobs (`leanc` for each module); slean-ir jit/aot.rs (`compile_modules`), main.rs",
        piece: "a module's object file; then one link",
        left: "a module's functions, which one thread compiles; the link",
        gains: Input {
            what: "a program over one module of 600 functions",
            run: Run::Build("one_big_module"),
        },
        loses: Input {
            what: "a program of one line",
            run: Run::Build("hello"),
        },
    },
    Place {
        name: "sat",
        code: "slean-driver cadical_search.rs; slean-sat; Lean's Meta/Tactic/BVDecide",
        piece: "none: the solver runs on a thread of its own while the proof waits for it, and its proof is checked after it",
        left: "several of the solver's configurations side by side; the check of the proof while it's made",
        gains: Input {
            what: "one question that takes the solver some seconds",
            run: Run::Module("sat"),
        },
        loses: Input {
            what: "150 questions of a millisecond each",
            run: Run::Module("small_sat"),
        },
    },
    Place {
        name: "leanchecker",
        code: "slean-frontend leanchecker/fast.rs, driver.rs; slean-kernel nbe/run.rs",
        piece: "a module, as it's read; a declaration, as it's checked, in the files' order",
        left: "a long check at the end",
        gains: Input {
            what: "`leanchecker Init`",
            run: Run::Check("Init"),
        },
        loses: Input {
            what: "`leanchecker Init.Prelude`",
            run: Run::Check("Init.Prelude"),
        },
    },
    Place {
        name: "exports",
        code: "slean-olean ndjson/read.rs; slean-term bulk.rs; slean-kernel nbe/run.rs",
        piece: "a stretch of the file; a declaration",
        left: "the lines' own order, which one thread keeps",
        gains: Input {
            what: "the export of `Init.Data.List.Lemmas`, checked",
            run: Run::CheckExport("Init.Data.List.Lemmas"),
        },
        loses: Input {
            what: "the export of `Init.Prelude`, checked",
            run: Run::CheckExport("Init.Prelude"),
        },
    },
    Place {
        name: "export-written",
        code: "slean-leanexport",
        piece: "none: one thread writes one line after another",
        left: "the constants' lines, whose numbers go by what came before",
        gains: Input {
            what: "`leanexport Init`",
            run: Run::Export("Init"),
        },
        loses: Input {
            what: "`leanexport Init.Prelude`",
            run: Run::Export("Init.Prelude"),
        },
    },
    Place {
        name: "just-in-time",
        code: "slean-ir jit/mod.rs (`compile_hot`), interp.rs (`note_run`)",
        piece: "none: the thread that runs a function for the 1,536th time compiles it, in half a millisecond mostly",
        left: "the second, thorough compilation while the quick one runs",
        gains: Input {
            what: "256 tasks that run one loop",
            run: Run::Program("one_loop"),
        },
        loses: Input {
            what: "a program that runs nothing often",
            run: Run::Program("runs_once"),
        },
    },
    Place {
        name: "packs",
        code: "slean-pack compact.rs, write.rs, ilean.rs, cdn/install.rs",
        piece: "a section's stretch of 8 MiB, compressed or taken apart; a million rows; a file that's written",
        left: "some passes over all rows, one after another",
        gains: Input {
            what: "the packs of 915 modules in one, and that compressed",
            run: Run::Packs("web"),
        },
        loses: Input {
            what: "the packs of 40 modules",
            run: Run::Packs("chain"),
        },
    },
    Place {
        name: "web-server",
        code: "slean-rt-core task.rs, uv/event_loop.rs, uv/tcp.rs; Lean's Std/Http and Std/Async",
        piece: "what a request does after the event loop has its bytes: a task of the manager's; the loop is one thread",
        left: "the loop's own work, one connection after the other",
        gains: Input {
            what: "64,000 requests on 200 connections, each some 100 microseconds of work",
            run: Run::Server {
                connections: 200,
                requests: 64_000,
                bytes: 500_000,
            },
        },
        loses: Input {
            what: "10,000 requests one after the other on one connection, with nothing to do",
            run: Run::Server {
                connections: 1,
                requests: 10_000,
                bytes: 1,
            },
        },
    },
    Place {
        name: "editor",
        code: "slean-rt-core task.rs; Lean's Server/FileWorker.lean and Server/Requests.lean; slean-lean server/snapshot_rpc.rs",
        piece: "a request; what's elaborated behind the cursor. Both are tasks of the same manager, and none goes first but by its priority",
        left: "that somebody waits at the screen for the one and nobody for the other",
        gains: Input {
            what: "ten edits at the top of a file with 400 theorems, each waited for",
            run: Run::Edits("proofs", 0),
        },
        loses: Input {
            what: "ten edits in the last of them",
            run: Run::Edits("proofs", -1),
        },
    },
];

/// Where everything is.
struct Kit {
    toolchain: PathBuf,
    dir: PathBuf,
    mathlib: Option<PathBuf>,
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = [
        "own-pieces",
        "own-pieces-here",
        "edits-here",
        "server-here",
        "list",
        "only",
        "threads",
        "busy",
        "runs",
        "toolchain",
        "stock",
        "mathlib",
        "tsv",
        "most-threads",
    ];
    let args = crate::util::Args::parse(args, &known[5..])?;
    args.check(&known)?;
    if args.has("own-pieces-here") {
        return own::here(&args.positional);
    }
    if args.has("edits-here") {
        return edits::here(&args.positional);
    }
    if args.has("server-here") {
        return server::here(&args.positional);
    }
    if args.has("list") {
        PLACES.iter().for_each(|p| println!("{}", described(p)));
        return Ok(());
    }
    if !cfg!(target_os = "linux") {
        return Err("parallel-places: what a run's threads do is read from Linux's /proc".into());
    }
    let root = crate::util::repo_root();
    let all = slean_oracle::machine::cpus();
    let threads = numbers(args.value("threads"), &[4, 16, all])?;
    let busy = numbers(args.value("busy"), &[0, all])?;
    let runs = numbers(args.value("runs"), &[3])?[0].max(1);
    let most = numbers(args.value("most-threads"), &[usize::MAX])?[0];
    let only: Vec<&str> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "only")
        .filter_map(|(_, v)| v.as_deref())
        .collect();
    let dir = root.join("target/parallel-places");
    inputs::write(&dir)?;
    std::fs::create_dir_all(dir.join("home")).map_err(|e| e.to_string())?;
    let given = args.value("toolchain").map(PathBuf::from);
    let own = given.unwrap_or_else(|| root.join("target/slean-toolchain"));
    let mut sides = vec![("slean", own)];
    let lean = slean_base::lean_release::VERSION;
    sides.extend(crate::util::stock_option(&args, lean)?.map(|d| ("stock", d)));
    if args.has("own-pieces") {
        let threads = numbers(args.value("threads"), &[1, 16, all])?;
        let programs: Result<Vec<_>, String> = sides
            .iter()
            .map(|(side, toolchain)| {
                let kit = Kit {
                    toolchain: std::path::absolute(toolchain).map_err(|e| e.to_string())?,
                    dir: dir.clone(),
                    mathlib: None,
                };
                let build = command(&kit, Run::Build("own_pieces"), all)?;
                whole(build?)?;
                let to = dir.join(format!("own_pieces.{side}"));
                let made = dir.join("own_pieces/.lake/build/bin/main");
                std::fs::copy(&made, &to).map_err(|e| format!("{}: {e}", made.display()))?;
                Ok((*side, to))
            })
            .collect();
        return own::table(&threads, runs, &programs?);
    }
    let mathlib = args.value("mathlib").map(PathBuf::from);
    let (mut lines, mut wrong) = (vec![watch::Seen::HEAD.to_string()], vec![]);
    println!("{}", lines[0]);
    for p in PLACES {
        if !only.is_empty() && !only.iter().any(|t| p.name.contains(t)) {
            continue;
        }
        for (way, input) in [("gains", &p.gains), ("loses", &p.loses)] {
            for (side, toolchain) in &sides {
                let kit = Kit {
                    toolchain: std::path::absolute(toolchain).map_err(|e| e.to_string())?,
                    dir: dir.clone(),
                    mathlib: mathlib.clone(),
                };
                for &beside in &busy {
                    for &n in &threads {
                        let name = format!("{}.{way}\t{side}\t{n}\t{beside}", p.name);
                        let line = match best(&kit, input.run, n, beside, runs)? {
                            Ok(seen) => {
                                if seen.exit != Some(0) {
                                    let said = slean_oracle::process::tail(&dir.join(SAID), 20);
                                    let how = format!("{name}: ended with {:?}: {said}", seen.exit);
                                    wrong.push(how);
                                }
                                let (had, given) = (seen.most[0], n.min(all));
                                if *side == "slean" && too_many(had, most, given) {
                                    wrong.push(format!("{name}: {had} threads in one process, more than {most} for each of {given}, and {OTHERS}"));
                                }
                                format!("{name}\t{}", seen.line(n.min(all)))
                            }
                            Err(why) => format!("{name}\t({why})"),
                        };
                        println!("{line}");
                        lines.push(line);
                    }
                }
            }
        }
    }
    if let Some(to) = args.value("tsv") {
        std::fs::write(to, lines.join("\n") + "\n").map_err(|e| format!("{to}: {e}"))?;
    }
    // (how long something takes that fails is no measure of it)
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(format!("parallel-places: {}", wrong.join("\n"))),
    }
}

/// The threads that a process of slean's may have besides those that go by how many it was given: the first one, the ones that write files, watch or wait
/// for the end, and those that a wait inside of a wait calls for. (With one worker the law project's build has 9.)
const OTHERS: usize = 16;

/// spec 010 FR105: whether a process that had `had` threads had more than `most` for each of the `given` ones, and [`OTHERS`].
fn too_many(had: usize, most: usize, given: usize) -> bool {
    had > most.saturating_mul(given).saturating_add(OTHERS)
}

/// `4,16,176`.
fn numbers(given: Option<&str>, or: &[usize]) -> Result<Vec<usize>, String> {
    let Some(given) = given else {
        return Ok(or.to_vec());
    };
    let number = |n: &str| (n.trim().parse()).map_err(|e| format!("{given}: {n:?}: {e}"));
    given.split(',').map(number).collect()
}

fn described(p: &Place) -> String {
    format!(
        "{}\n  code:  {}\n  piece: {}\n  left:  {}\n  gains: {}\n  loses: {}",
        p.name, p.code, p.piece, p.left, p.gains.what, p.loses.what
    )
}

/// The file in the inputs' directory with what the last run said.
const SAID: &str = "said";

/// What's seen of `run` with `threads` threads beside `beside` that never rest, in the quickest of `runs` runs. The inner error: why it isn't
/// run here.
fn best(
    kit: &Kit,
    run: Run,
    threads: usize,
    beside: usize,
    runs: usize,
) -> Result<Result<watch::Seen, String>, String> {
    let _others = watch::Restless::start(beside);
    let mut best: Option<watch::Seen> = None;
    for _ in 0..runs {
        let command = match command(kit, run, threads)? {
            Ok(c) => c,
            Err(why) => return Ok(Err(why)),
        };
        let of = watch::Of {
            within: Duration::from_secs(1800),
            said: &kit.dir.join(SAID),
            silent: matches!(run, Run::Export(_)),
            asks: matches!(run, Run::Edits(..) | Run::Server { .. }),
        };
        let seen = watch::run(command, &of)?;
        // (one that ends badly is the last: what it says is told)
        if seen.exit != Some(0) {
            return Ok(Ok(seen));
        }
        if best.as_ref().is_none_or(|b| seen.clock < b.clock) {
            best = Some(seen);
        }
    }
    Ok(Ok(best.expect("one run at least")))
}

/// The command of `run`, what it needs made before.
fn command(
    kit: &Kit,
    run: Run,
    threads: usize,
) -> Result<Result<std::process::Command, String>, String> {
    let users = |program: PathBuf| {
        let mut c = slean_test_env::tools::users_command(program);
        // (a proof that's kept from an earlier run isn't made)
        c.env("SLEAN_PROOF_CACHE", "0").env("SLEAN_CDN", "0");
        c.env("LAKE_NO_CACHE", "1");
        // (Lake reads a configuration in `HOME`)
        c.env("HOME", kit.dir.join("home"));
        c.env("XDG_CACHE_HOME", kit.dir.join("cache"));
        c.env("LEAN_NUM_THREADS", threads.to_string());
        c.current_dir(&kit.dir);
        c
    };
    let program = |name: &str| users(kit.toolchain.join("bin").join(name));
    let own = |task: &str| -> Result<std::process::Command, String> {
        let mut c = users(std::env::current_exe().map_err(|e| e.to_string())?);
        c.arg(task);
        Ok(c)
    };
    // (`lean` has as many workers for tasks as the machine has processors, whatever the variable says)
    let workers = format!("-j{threads}");
    let lean = |file: &str| {
        let mut c = program("lean");
        c.arg(&workers);
        c.arg("-o").arg(kit.dir.join(format!("{file}.out.olean")));
        c.arg(format!("{file}.lean"));
        c
    };
    let lake = |package: &str| {
        let mut c = program("lake");
        c.arg("build").current_dir(kit.dir.join(package));
        c
    };
    Ok(Ok(match run {
        Run::Module(file) => lean(file),
        Run::Program(file) => {
            let mut c = program("lean");
            c.arg(&workers).arg("--run").arg(format!("{file}.lean"));
            c
        }
        Run::OverMathlib(file) => {
            let Some(at) = &kit.mathlib else {
                return Ok(Err("needs --mathlib".into()));
            };
            let mut c = lean(file);
            c.env("LEAN_PATH", modules_of(at)?);
            c
        }
        Run::Build(package) => {
            let _ = std::fs::remove_dir_all(kit.dir.join(package).join(".lake"));
            lake(package)
        }
        Run::BuildAgain(package) => {
            whole(lake(package))?;
            lake(package)
        }
        Run::Check(modules) => {
            let mut c = program("leanchecker");
            c.args(modules.split(' '));
            c
        }
        Run::Export(modules) => {
            let mut c = program("leanexport");
            c.args(modules.split(' '));
            c
        }
        Run::CheckExport(modules) => {
            let to = kit.dir.join(format!("{modules}.export"));
            if !to.is_file() {
                let mut c = program("leanexport");
                c.args(modules.split(' '));
                let out = c.output().map_err(|e| format!("{c:?}: {e}"))?;
                if !out.status.success() {
                    return Err(format!("{c:?}: {}", out.status));
                }
                std::fs::write(&to, out.stdout).map_err(|e| e.to_string())?;
            }
            let mut c = program("leanchecker");
            c.arg("--from-export").arg(to);
            c
        }
        Run::Packs(_) if !kit.toolchain.join("lib/lean/core.slean").is_file() => {
            return Ok(Err("it writes no packs".into()));
        }
        Run::Packs(package) => {
            whole(lake(package))?;
            let mut c = own("pack-package")?;
            c.arg(kit.dir.join(package).join(".lake/build/lib/lean"));
            c.arg(kit.dir.join("one.slean"))
                .arg("--compact")
                .arg(kit.dir.join("one.compact"));
            c
        }
        Run::Server {
            connections,
            requests,
            bytes,
        } => {
            whole(lake("web_server"))?;
            let mut c = own("parallel-places")?;
            c.arg("--server-here");
            c.arg(kit.dir.join("web_server/.lake/build/bin/main"));
            c.args([connections, requests, bytes].map(|n| n.to_string()));
            c
        }
        Run::Edits(file, line) => {
            let mut c = own("parallel-places")?;
            c.arg("--edits-here").arg(kit.toolchain.join("bin/lean"));
            c.arg(kit.dir.join(format!("{file}.lean")))
                .arg(format!("at {line}"))
                .arg(&workers);
            c
        }
    }))
}

/// Runs `c` to its end, which has to be a good one.
fn whole(mut c: std::process::Command) -> Result<(), String> {
    let out = c.output().map_err(|e| format!("{c:?}: {e}"))?;
    match out.status.success() {
        true => Ok(()),
        false => {
            let said = String::from_utf8_lossy(&out.stderr).into_owned();
            Err(format!("{c:?}: {}\n{said}", out.status))
        }
    }
}

/// `LEAN_PATH` of the modules of the package at `root` and of its packages.
fn modules_of(root: &Path) -> Result<std::ffi::OsString, String> {
    let lib = |p: PathBuf| p.join(".lake/build/lib/lean");
    let packages = std::fs::read_dir(root.join(".lake/packages"));
    let mut all: Vec<PathBuf> = packages
        .into_iter()
        .flatten()
        .flatten()
        .map(|p| lib(p.path()))
        .collect();
    all.sort();
    all.push(lib(root.to_path_buf()));
    all.retain(|p| p.is_dir());
    std::env::join_paths(all).map_err(|e| format!("{}: {e}", root.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR105: every place has its two inputs, and each input is one that's written.
    #[test]
    fn every_place_has_its_two_inputs() {
        let dir =
            std::env::temp_dir().join(format!("slean-parallel-places-{}", std::process::id()));
        inputs::write(&dir).unwrap();
        let mut names = std::collections::BTreeSet::new();
        for p in PLACES {
            assert!(names.insert(p.name), "{} is there twice", p.name);
            for input in [&p.gains, &p.loses] {
                let there = match input.run {
                    Run::Module(f) | Run::Program(f) | Run::OverMathlib(f) => {
                        dir.join(format!("{f}.lean")).is_file()
                    }
                    Run::Edits(f, _) => dir.join(format!("{f}.lean")).is_file(),
                    Run::Build(p) | Run::BuildAgain(p) | Run::Packs(p) => {
                        dir.join(p).join("lakefile.toml").is_file()
                    }
                    _ => true,
                };
                assert!(there, "{}: {:?}", p.name, input.run);
            }
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 010 FR105: a run is held to its bound of threads by the process that had most, and to none where nobody asked for one.
    #[test]
    fn too_many_threads_are_seen() {
        assert!(!too_many(720, 4, 176) && too_many(721, 4, 176));
        assert!(!too_many(9, 4, 1) && too_many(209, 4, 1));
        assert!(!too_many(60_000, usize::MAX, 176));
    }

    /// spec 010 FR105: a place whose code has moved is found by its files' names.
    #[test]
    fn the_places_code_is_there() {
        let root = crate::util::repo_root();
        let mut files = vec![];
        crate::util::walk_crates(&root, &mut files);
        let files: Vec<String> = files.iter().map(|f| f.display().to_string()).collect();
        for p in PLACES {
            let named = p.code.split([' ', ',', ';', '(', ')']);
            let ours = named.filter(|w| w.ends_with(".rs"));
            for name in ours {
                let end = format!("/{name}");
                assert!(
                    files.iter().any(|f| f.ends_with(&end)),
                    "{}: {name} isn't there any more",
                    p.name
                );
            }
        }
    }

    /// spec 010 FR105: a run finds nothing in the user's own directory, neither a program's nor one that a process of this one starts.
    #[test]
    fn a_runs_home_is_its_own() {
        let kit = Kit {
            toolchain: "/t".into(),
            dir: "/d".into(),
            mathlib: None,
        };
        for run in [Run::Module("a"), Run::Edits("a", 0)] {
            let c = command(&kit, run, 4).unwrap().unwrap();
            let homes = c.get_envs().filter(|(k, _)| *k == "HOME");
            let homes: Vec<_> = homes.map(|(_, v)| v.map(Path::new)).collect();
            assert_eq!(homes, [Some(Path::new("/d/home"))], "{run:?}");
        }
    }

    #[test]
    fn numbers_are_read() {
        assert_eq!(numbers(None, &[1, 2]).unwrap(), [1, 2]);
        assert_eq!(numbers(Some("4, 16"), &[]).unwrap(), [4, 16]);
        assert!(numbers(Some("4,x"), &[]).is_err());
    }
}
