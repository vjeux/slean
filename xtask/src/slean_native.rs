//! `cargo xtask slean-native-check` (spec 017 FR44, DEC-7): the gated toolchain's `lean` imports
//! modules held natively, in a module's own `.slean` and in a directory's `.store.slean`, through
//! the region cache and in memory, as it imports their `.olean` files.

use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  slean-native-check [--lean PATH]
      spec 017 FR44, DEC-7: compiles three modules (a plain one, a `module` file with IR, and one
      kept as `.olean`) and a file importing them, then checks that the importing file prints
      what it prints over `.olean` files when the modules are held in their own `.slean` files
      (written by `lean -o M.slean`) and in a directory's `.store.slean`: read through the region
      cache (filled on the first run, mapped on the next) and in memory (a cache home that cannot be made),
      and through --setup import artifacts in the shape Lake writes for .olean files (each path
      the module's .slean, as many parts read as listed); that SLEAN_OLEAN=1 reads a module's
      .olean when it exists and a module held only natively from its store or own .slean; that a
      module whose root resolves to a package directory holding only Lake files is read from
      another directory's store holding it (a CDN install's layout); that leanexport exports the
      modules of a store as it exports their .olean files; that a process importing a module
      again after a collection removed its cache entry fills it again; that eight processes
      reading the same uncached modules at once each print the same; and that the `.slean`
      directories hold no `.olean` file afterwards; and that a native `lake build` writes no
      region archive while `lake build --olean` leaves the archives of the library directories
      it wrote current, after a build and after a rebuild, and writes none for a dependency's
      directory it did not write. PATH defaults to target/slean-toolchain/bin/lean.
";

/// Imports A twice in one process, running its code and freeing its regions each time, its region
/// cache entries (the directory `REMOVE`) removed in between.
const REIMPORT: &str = "import Lean
open Lean

unsafe def once (n : Nat) : IO Unit := do
  let env ← importModules #[{ module := `A }] {}
  let v ← IO.ofExcept (env.evalConst String {} `greetSlean)
  IO.println s!\"{n}: {env.contains `a} {v}\"
  env.freeRegions

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  once 1
  if let some d ← IO.getEnv \"REMOVE\" then
    for e in ← System.FilePath.readDir d do
      if e.fileName.length == 32 then IO.FS.removeDirAll e.path
  once 2
";

const SOURCES: [(&str, &str); 4] = [
    (
        "A",
        "def a : Nat := 42\ndef greet (s : String) : String := s!\"hello {s}\"\ndef greetSlean : String := greet \"slean\"\n",
    ),
    (
        "M",
        "module\n\n@[expose] public def answer : Nat := 6 * 7\n\npublic theorem answer_eq : answer = 42 := rfl\n\npublic def twice (n : Nat) : Nat := n + n\n",
    ),
    ("C", "def c : Nat := 7\n"),
    (
        "B",
        "import A\nimport M\nimport C\n#eval a + c\n#eval greet \"slean\"\n#eval twice answer\ntheorem t : a = 42 := rfl\n#check answer_eq\n",
    ),
];

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut lean = crate::util::repo_root().join("target/slean-toolchain/bin/lean");
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lean" => lean = PathBuf::from(args.next().ok_or("--lean PATH")?),
            _ => return Err(format!("slean-native-check: unknown argument {a}\n{USAGE}")),
        }
    }
    if !lean.is_file() {
        return Err(format!(
            "{}: no lean: run `cargo xtask slean` first",
            lean.display()
        ));
    }
    let dir = std::env::temp_dir().join(format!("slean-native-check-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let result = check(&lean, &dir);
    let _ = std::fs::remove_dir_all(&dir);
    result?;
    println!("slean-native-check: ok");
    Ok(())
}

/// Runs `lean` in `dir` with `args` and the environment `env` (SLEAN_OLEAN cleared first, the region
/// cache the check's own): its stdout, or its failure with stdout and stderr.
fn lean_run(
    lean: &Path,
    dir: &Path,
    args: &[&str],
    env: &[(&str, &str)],
) -> Result<String, String> {
    let mut cmd = Command::new(lean);
    cmd.args(args)
        .current_dir(dir)
        .env_remove("SLEAN_OLEAN")
        // A cache home (and so region cache) of the check's own unless a case names one (`lean -o
        // M.slean` fills it too): the user's is never written.
        .env("XDG_CACHE_HOME", dir.join("cache-default"))
        .env_remove("LEAN_PATH");
    crate::util::without_log_area(&mut cmd, "region-stats");
    for (k, v) in env {
        cmd.env(k, v);
    }
    let o = cmd
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    let out = String::from_utf8_lossy(&o.stdout).into_owned();
    if !o.status.success() {
        return Err(format!(
            "lean {}: {}\n{out}{}",
            args.join(" "),
            o.status,
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok(out)
}

fn mkdir(p: &Path) -> Result<(), String> {
    std::fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))
}

/// The `.olean` files (of any part) under `d`.
fn oleans(d: &Path) -> Vec<String> {
    let mut found = Vec::new();
    if let Ok(rd) = std::fs::read_dir(d) {
        for e in rd.flatten() {
            let n = e.file_name().to_string_lossy().into_owned();
            if n.contains(".olean") {
                found.push(n);
            }
        }
    }
    found
}

fn check(lean: &Path, dir: &Path) -> Result<(), String> {
    for (m, src) in SOURCES {
        std::fs::write(dir.join(format!("{m}.lean")), src).map_err(|e| format!("{m}.lean: {e}"))?;
    }
    // The reference: every module as `.olean` files.
    let reference = dir.join("ref");
    mkdir(&reference)?;
    for m in ["A", "M", "C"] {
        let out = format!("ref/{m}.olean");
        lean_run(
            lean,
            dir,
            &[&format!("{m}.lean"), "-o", &out],
            &[("SLEAN_OLEAN", "1")],
        )?;
    }
    let expected = lean_run(
        lean,
        dir,
        &["B.lean"],
        &[("LEAN_PATH", "ref"), ("SLEAN_OLEAN", "1")],
    )?;
    if !expected.contains("49") || !expected.contains("hello slean") || !expected.contains("84") {
        return Err(format!("the reference run printed:\n{expected}"));
    }
    let same = |what: &str, got: Result<String, String>| -> Result<(), String> {
        let got = got?;
        if got != expected {
            return Err(format!(
                "{what}: printed\n{got}\nwhere the .olean files give\n{expected}"
            ));
        }
        Ok(())
    };
    // (b) Each module's own `.slean` (`lean -o M.slean`), C kept as `.olean` (a mixed directory).
    let own = dir.join("own");
    mkdir(&own)?;
    for m in ["A", "M"] {
        lean_run(
            lean,
            dir,
            &[&format!("{m}.lean"), "-o", &format!("own/{m}.slean")],
            &[],
        )?;
    }
    lean_run(lean, dir, &["C.lean", "-o", "own/C.olean"], &[])?;
    if oleans(&own) != vec!["C.olean".to_string()] {
        return Err(format!("own/: {:?} besides C.olean", oleans(&own)));
    }
    // A cache home of its own; `cache` is its region cache.
    let cache_home = dir.join("cache");
    let cache_s = cache_home.to_string_lossy().into_owned();
    let cache = slean_base::cache_dir_in(&cache_home, "regions");
    // In memory: a cache home that cannot be made (under a file) is no cache (spec 017 FR49).
    let no_cache = dir
        .join("B.lean")
        .join("cache")
        .to_string_lossy()
        .into_owned();
    let with_cache = [("LEAN_PATH", "own"), ("XDG_CACHE_HOME", cache_s.as_str())];
    same(
        "own files, the cache filled",
        lean_run(lean, dir, &["B.lean"], &with_cache),
    )?;
    // Each entry is one content-addressed archive of its module's parts, nothing beside it.
    let entries = std::fs::read_dir(&cache)
        .map(|rd| {
            rd.flatten()
                .filter(|e| {
                    let names: Vec<String> = std::fs::read_dir(e.path())
                        .map(|d| {
                            d.flatten()
                                .map(|f| f.file_name().to_string_lossy().into_owned())
                                .collect()
                        })
                        .unwrap_or_default();
                    names == [".slean-regions"]
                })
                .count()
        })
        .unwrap_or(0);
    if entries != 2 {
        return Err(format!(
            "the region cache holds {entries} modules as one archive each, not A and M"
        ));
    }
    same(
        "own files, the cache mapped",
        lean_run(lean, dir, &["B.lean"], &with_cache),
    )?;
    same(
        "own files, in memory",
        lean_run(
            lean,
            dir,
            &["B.lean"],
            &[("LEAN_PATH", "own"), ("XDG_CACHE_HOME", no_cache.as_str())],
        ),
    )?;
    // `SLEAN_OLEAN=1` prefers a module's `.olean` (C here) and reads one held only natively (A, M)
    // from its own `.slean`.
    same(
        "own files under SLEAN_OLEAN=1",
        lean_run(
            lean,
            dir,
            &["B.lean"],
            &[
                ("LEAN_PATH", "own"),
                ("SLEAN_OLEAN", "1"),
                ("XDG_CACHE_HOME", cache_s.as_str()),
            ],
        ),
    )?;
    // `--setup` (Lake's native mode): import artifacts in the shape Lake writes for `.olean` files
    // (a module file's three data parts and its IR for this non-module importer, one part for a
    // plain module), each path the module's `.slean`; the reference lists the `.olean` files the
    // same way.
    let setup = |a: &str, m: &str, c: &str| {
        format!(
            "{{\"name\": \"B\", \"isModule\": false, \"dynlibs\": [], \"plugins\": [], \"options\": {{}}, \"importArts\": {{\"A\": [[\"{a}\"]], \"M\": [[\"{m}\", \"{m}\", \"{m}\"], [\"{m}\", \"{m}\"]], \"C\": [[\"{c}\"]]}}}}"
        )
    };
    let p = |s: &str| dir.join(s).to_string_lossy().into_owned();
    std::fs::write(
        dir.join("setup-ref.json"),
        format!(
            "{{\"name\": \"B\", \"isModule\": false, \"dynlibs\": [], \"plugins\": [], \"options\": {{}}, \"importArts\": {{\"A\": [[\"{}\"]], \"M\": [[\"{}\", \"{}\", \"{}\"], [\"{}\", \"{}\"]], \"C\": [[\"{}\"]]}}}}",
            p("ref/A.olean"),
            p("ref/M.olean"),
            p("ref/M.olean.server"),
            p("ref/M.olean.private"),
            p("ref/M.ir.sig"),
            p("ref/M.ir"),
            p("ref/C.olean")
        ),
    )
    .map_err(|e| format!("setup-ref.json: {e}"))?;
    std::fs::write(
        dir.join("setup-own.json"),
        setup(&p("own/A.slean"), &p("own/M.slean"), &p("own/C.olean")),
    )
    .map_err(|e| format!("setup-own.json: {e}"))?;
    let via_setup = lean_run(
        lean,
        dir,
        &["--setup", "setup-ref.json", "B.lean"],
        &[("SLEAN_OLEAN", "1")],
    )?;
    if via_setup != expected {
        return Err(format!(
            "the reference through --setup printed\n{via_setup}"
        ));
    }
    same(
        "--setup naming own .slean files",
        lean_run(
            lean,
            dir,
            &["--setup", "setup-own.json", "B.lean"],
            &[("XDG_CACHE_HOME", cache_s.as_str())],
        ),
    )?;
    same(
        "--setup naming own .slean files, in memory",
        lean_run(
            lean,
            dir,
            &["--setup", "setup-own.json", "B.lean"],
            &[("XDG_CACHE_HOME", no_cache.as_str())],
        ),
    )?;
    // (a) A directory's store holding all three modules, made of their `.olean` files.
    let store_dir = dir.join("store");
    mkdir(&store_dir)?;
    let modules = ["A", "M", "C"]
        .iter()
        .map(|m| {
            let olean = reference.join(format!("{m}.olean"));
            let parts = slean_db::values::DATA_SUFFIXES
                .iter()
                .chain(slean_db::values::IR_SUFFIXES.iter())
                .filter_map(|s| {
                    std::fs::read(reference.join(format!("{m}{s}")))
                        .ok()
                        .map(|b| (s.to_string(), b))
                })
                .collect();
            slean_db::values::PartsModule {
                name: vec![m.to_string()],
                path: olean,
                parts,
            }
        })
        .collect();
    let enc = slean_db::values::encode_parts(modules).map_err(|e| e.to_string())?;
    let bytes = slean_db::values::to_file(enc).map_err(|e| e.to_string())?;
    let store = store_dir.join(slean_db::native::STORE_FILE);
    std::fs::write(&store, bytes).map_err(|e| format!("{}: {e}", store.display()))?;
    let cache2_home = dir.join("cache2");
    let cache2_s = cache2_home.to_string_lossy().into_owned();
    let cache2 = slean_base::cache_dir_in(&cache2_home, "regions");
    let store_env = [
        ("LEAN_PATH", "store"),
        ("XDG_CACHE_HOME", cache2_s.as_str()),
    ];
    same(
        "a store, the cache filled",
        lean_run(lean, dir, &["B.lean"], &store_env),
    )?;
    same(
        "a store, the cache mapped",
        lean_run(lean, dir, &["B.lean"], &store_env),
    )?;
    // spec 017 FR44: a warm import reads each held module's parts once, at their base addresses
    // (asking `read_store` whether a store held a module read its parts, and the second read could
    // not map them where the first had: every part of a store-only toolchain's core relocated,
    // +1.7 GB mapped on an `import Lean` hit).
    let stats = dir.join("stats-store");
    let stats_log = format!("region-stats={}", stats.display());
    let _ = std::fs::remove_file(&stats);
    let mut stats_env = store_env.to_vec();
    stats_env.push(("SLEAN_LOG", stats_log.as_str()));
    same(
        "a store, the cache mapped, its reads counted",
        lean_run(lean, dir, &["B.lean"], &stats_env),
    )?;
    let line = std::fs::read_to_string(&stats).map_err(|e| format!("{}: {e}", stats.display()))?;
    let reads: Vec<u64> = line
        .lines()
        .find_map(|l| l.strip_prefix("region-reads "))
        .map(|l| {
            l.split_whitespace()
                .filter_map(|v| v.parse().ok())
                .collect()
        })
        .unwrap_or_default();
    // (one region placed elsewhere because its range was taken is a rare chance; the store's five
    // parts read twice were five). The line's fourth count, the reads an earlier read's region
    // served (spec 011 FR32), is not this check's.
    if reads.len() < 3 || reads[0] == 0 || reads[1] > 2 || reads[2] != 0 {
        return Err(format!(
            "a store, the cache mapped: a warm import read its regions as {reads:?} (read, \
             relocated, walked): expected some, at most two relocated, none walked"
        ));
    }
    // An entry cut short (a crash during a fill: archives are written without fsync) is written
    // again by the next run, which prints the same.
    let first = std::fs::read_dir(&cache2)
        .map_err(|e| format!("{}: {e}", cache2.display()))?
        .flatten()
        .map(|e| e.path().join(".slean-regions"))
        .find(|p| p.is_file())
        .ok_or("the store's cache holds no entry")?;
    let whole = std::fs::read(&first).map_err(|e| format!("{}: {e}", first.display()))?;
    std::fs::write(&first, &whole[..whole.len() / 2])
        .map_err(|e| format!("{}: {e}", first.display()))?;
    same(
        "a store, an entry of the cache cut short",
        lean_run(lean, dir, &["B.lean"], &store_env),
    )?;
    if std::fs::read(&first).ok().as_deref() != Some(&whole[..]) {
        return Err(format!(
            "{}: an entry cut short was not written again",
            first.display()
        ));
    }
    same(
        "a store, in memory",
        lean_run(
            lean,
            dir,
            &["B.lean"],
            &[
                ("LEAN_PATH", "store"),
                ("XDG_CACHE_HOME", no_cache.as_str()),
            ],
        ),
    )?;
    // `SLEAN_OLEAN=1` with modules only in a store (a release toolchain's core): read from it.
    same(
        "a store under SLEAN_OLEAN=1",
        lean_run(
            lean,
            dir,
            &["B.lean"],
            &[
                ("LEAN_PATH", "store"),
                ("SLEAN_OLEAN", "1"),
                ("XDG_CACHE_HOME", cache2_s.as_str()),
            ],
        ),
    )?;
    // spec 017 FR49: a process that imports A (its own `.slean`), runs its code (each region of its
    // entry mapped, so that the entry's archive closes its file), frees its regions, and imports
    // it again after a collection removed the entry: the entry is filled again and read.
    std::fs::write(dir.join("Reimport.lean"), REIMPORT)
        .map_err(|e| format!("Reimport.lean: {e}"))?;
    let reimport_home = dir.join("cache-reimport");
    let reimport_cache = slean_base::cache_dir_in(&reimport_home, "regions");
    let reimport_cache = reimport_cache.to_string_lossy();
    let reimport_home = reimport_home.to_string_lossy();
    let bin_path = std::env::join_paths(lean.parent().map(Path::to_path_buf).into_iter().chain(
        std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()),
    ))
    .map_err(|e| e.to_string())?;
    let reimported = lean_run(
        lean,
        dir,
        &["--run", "Reimport.lean"],
        &[
            ("LEAN_PATH", "own"),
            ("XDG_CACHE_HOME", &reimport_home),
            ("REMOVE", &reimport_cache),
            ("PATH", &bin_path.to_string_lossy()),
        ],
    )?;
    if reimported != "1: true hello slean\n2: true hello slean\n" {
        return Err(format!(
            "importing A again after its cache entry was removed printed\n{reimported}"
        ));
    }
    // spec 017 FR46: `leanexport` exports the modules a store holds (no `.olean` file beside them)
    // as it exports their `.olean` files. It runs `lean` from PATH: the toolchain's first.
    let bin = lean.parent().ok_or("the directory of lean")?;
    let path = std::env::join_paths(std::iter::once(bin.to_path_buf()).chain(
        std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()),
    ))
    .map_err(|e| e.to_string())?;
    let path = path.to_string_lossy();
    let export = |lean_path: &str| {
        lean_run(
            &bin.join("leanexport"),
            dir,
            &["A", "M", "C", "--", "greet", "answer_eq", "twice", "c"],
            &[("LEAN_PATH", lean_path), ("PATH", &path)],
        )
    };
    let (over_store, over_oleans) = (export("store")?, export("ref")?);
    if over_store != over_oleans || !over_store.contains("answer_eq") {
        return Err(format!(
            "leanexport over a store printed\n{over_store}\nwhere over .olean files it prints\n{over_oleans}"
        ));
    }
    // A package directory holding only its Lake files (a directory named after its root, as a CDN
    // install leaves it), its modules in another directory's store: `findOLean` resolves A into the
    // package's directory, and A is read from the store that holds it.
    let pkg = dir.join("pkg");
    mkdir(&pkg.join("A"))?;
    std::fs::write(pkg.join("A").join("trace"), b"").map_err(|e| format!("pkg/A/trace: {e}"))?;
    same(
        "a package's directory without its modules, a store elsewhere holding them",
        lean_run(lean, dir, &["B.lean"], &[("LEAN_PATH", "pkg:store")]),
    )?;
    if !oleans(&store_dir).is_empty() {
        return Err(format!("store/: {:?}", oleans(&store_dir)));
    }
    // Lake's native build: many `lean` processes reading modules nobody cached yet at once (a
    // store's, and own files'), each printing what one alone prints; one fill each (its fill lock),
    // the cache left with one archive a module and nothing half written.
    for (what, path, n) in [("a store", "store", 3), ("own files", "own", 2)] {
        let cache_home = dir.join(format!("cache-parallel-{path}"));
        let cache_s = cache_home.to_string_lossy().into_owned();
        let cache = slean_base::cache_dir_in(&cache_home, "regions");
        let env = [("LEAN_PATH", path), ("XDG_CACHE_HOME", cache_s.as_str())];
        let outs: Vec<Result<String, String>> = std::thread::scope(|s| {
            let runs: Vec<_> = (0..8)
                .map(|_| s.spawn(|| lean_run(lean, dir, &["B.lean"], &env)))
                .collect();
            runs.into_iter()
                .map(|r| r.join().unwrap_or_else(|_| Err("a run panicked".into())))
                .collect()
        });
        for out in outs {
            same(&format!("{what}, read by 8 processes at once"), out)?;
        }
        let mut entries = 0;
        for e in std::fs::read_dir(&cache)
            .map_err(|e| format!("{}: {e}", cache.display()))?
            .flatten()
        {
            let name = e.file_name().to_string_lossy().into_owned();
            if name.starts_with(".fill-") || name == ".gc" {
                continue;
            }
            let files: Vec<String> = std::fs::read_dir(e.path())
                .map_err(|err| format!("{}: {err}", e.path().display()))?
                .flatten()
                .map(|f| f.file_name().to_string_lossy().into_owned())
                .collect();
            if files != [".slean-regions"] {
                return Err(format!(
                    "{what}, read by 8 processes at once: cache entry {name} holds {files:?}"
                ));
            }
            entries += 1;
        }
        if entries != n {
            return Err(format!(
                "{what}, read by 8 processes at once: {entries} cache entries, not {n}"
            ));
        }
    }
    check_lazy_proofs(lean, dir)?;
    check_lake_archives(lean, dir)
}

/// spec 017 FR49: a build brings the region archive of each library directory whose region files it
/// writes up to date, and no other directory's (here under `SLEAN_TUNE=region-archives=build`, which
/// every file system honours; by default only where copies share blocks). A native `lake build`
/// writes `.slean` files and no region file: no archive. `lake build --olean` (Lake's `.olean`
/// files) archives the project's and its path dependency's library directories, both of which it
/// wrote; after a module of the project changes, it brings the project's archive up to date and
/// leaves the dependency's directory, which it did not write, as it was (its archive removed
/// before: none written again). Archiving every package's directory after every build wrote
/// Mathlib's 6 GB archive on the first build of each fresh copy of a tree (perf-daemon, Dec 17).
fn check_lake_archives(lean: &Path, dir: &Path) -> Result<(), String> {
    let lake = lean.with_file_name("lake");
    let proj = dir.join("lake-archive");
    mkdir(&proj.join("Proj"))?;
    mkdir(&proj.join("dep").join("Dep"))?;
    let write = |p: &str, s: &str| {
        std::fs::write(proj.join(p), s).map_err(|e| format!("{}: {e}", proj.join(p).display()))
    };
    write(
        "lakefile.toml",
        "name = \"proj\"\ndefaultTargets = [\"Proj\"]\n\n[[require]]\nname = \"dep\"\npath = \"dep\"\n\n[[lean_lib]]\nname = \"Proj\"\n",
    )?;
    write(
        "dep/lakefile.toml",
        "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    write("dep/Dep.lean", "def d : Nat := 0\n")?;
    write("Proj/A.lean", "import Dep\ndef a : Nat := d + 1\n")?;
    write("Proj.lean", "import Proj.A\ndef b : Nat := a + 1\n")?;
    let path = std::env::join_paths(lean.parent().map(Path::to_path_buf).into_iter().chain(
        std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()),
    ))
    .map_err(|e| e.to_string())?;
    let build = |args: &[&str]| -> Result<(), String> {
        let o = Command::new(&lake)
            .args(args)
            .current_dir(&proj)
            .env("PATH", &path)
            .env("SLEAN_TUNE", "region-archives=build")
            .env("XDG_CACHE_HOME", dir.join("cache-default"))
            .env_remove("LEAN_PATH")
            .env_remove("SLEAN_OLEAN")
            // This toolchain's own (a `LEAN_SYSROOT` naming Lean's makes every build an `.olean` one).
            .env_remove("LEAN_SYSROOT")
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        if !o.status.success() {
            return Err(format!(
                "lake {}: {}{}",
                args.join(" "),
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        Ok(())
    };
    let lib = proj.join(".lake").join("build").join("lib").join("lean");
    let dep_lib = proj
        .join("dep")
        .join(".lake")
        .join("build")
        .join("lib")
        .join("lean");
    let archive = |d: &Path| d.join(slean_olean::archive::FILE_NAME);
    build(&["build"])?;
    for d in [&lib, &dep_lib] {
        if archive(d).exists() {
            return Err(format!(
                "a native `lake build` (no region file written) left {}",
                archive(d).display()
            ));
        }
    }
    build(&["build", "--olean"])?;
    for d in [&lib, &dep_lib] {
        if !slean_olean::archive::is_current(d) {
            return Err(format!(
                "after `lake build --olean`, {} is missing or does not hold the directory's region \
                 files",
                archive(d).display()
            ));
        }
    }
    std::fs::remove_file(archive(&dep_lib))
        .map_err(|e| format!("{}: {e}", archive(&dep_lib).display()))?;
    write("Proj/A.lean", "import Dep\ndef a : Nat := d + 2\n")?;
    build(&["build", "--olean"])?;
    if !slean_olean::archive::is_current(&lib) {
        return Err(format!(
            "after a module changed and `lake build --olean` rebuilt it, {} does not hold the \
             directory's region files",
            archive(&lib).display()
        ));
    }
    if archive(&dep_lib).exists() {
        return Err(format!(
            "`lake build --olean` wrote {}, though it wrote none of that directory's region files",
            archive(&dep_lib).display()
        ));
    }
    Ok(())
}

/// spec 017 FR47: a module's proofs stay on disk when its importers do not read them. Its region is
/// mapped whole from the region cache: a warm run that uses only its interface (`#eval p`) leaves
/// the region mostly unread (a theorem holding a 1 MiB string), and a run that prints the proof
/// (`#print big`) reads it, the positive control that the measurement sees reads. Linux only (the
/// residency is read from `/proc/self/smaps`, `SLEAN_LOG=region-stats`).
fn check_lazy_proofs(lean: &Path, dir: &Path) -> Result<(), String> {
    if !Path::new("/proc/self/smaps").exists() {
        return Ok(());
    }
    let lazy = dir.join("lazy");
    mkdir(&lazy)?;
    let big = "a".repeat(1 << 20);
    let write = |name: &str, src: &str| {
        std::fs::write(dir.join(name), src).map_err(|e| format!("{name}: {e}"))
    };
    write(
        "P.lean",
        &format!(
            "def p : Nat := 3\n\ntheorem big : p = 3 :=\n  have _s : String := \"{big}\"\n  rfl\n"
        ),
    )?;
    write("Q.lean", "import P\n#eval p\n")?;
    write("R.lean", "import P\n#print big\n")?;
    let cache_home = dir.join("cache-lazy");
    let cache_s = cache_home.to_string_lossy().into_owned();
    lean_run(
        lean,
        dir,
        &["P.lean", "-o", "lazy/P.slean"],
        &[("XDG_CACHE_HOME", cache_s.as_str())],
    )?;
    let stats = dir.join("stats-lazy");
    let stats_s = stats.to_string_lossy().into_owned();
    let stats_log = format!("region-stats={stats_s}");
    // (mapped, resident) of a warm run of `file`, after one run that may fill and validate.
    let measure = |file: &str| -> Result<(u64, u64, String), String> {
        let env = [
            ("LEAN_PATH", "lazy"),
            ("XDG_CACHE_HOME", cache_s.as_str()),
            ("SLEAN_LOG", stats_log.as_str()),
        ];
        lean_run(lean, dir, &[file], &env)?;
        let _ = std::fs::remove_file(&stats);
        let out = lean_run(lean, dir, &[file], &env)?;
        let line = std::fs::read_to_string(&stats).map_err(|e| format!("{stats_s}: {e}"))?;
        // spec 017 FR47: the regions it read, at their base addresses on Linux (but for one placed
        // elsewhere because its range was taken, a rare chance: at most one in a hundred), and
        // vouched for by the record its first run filled (none walked).
        let reads: Vec<u64> = line
            .lines()
            .find_map(|l| l.strip_prefix("region-reads "))
            .map(|l| {
                l.split_whitespace()
                    .filter_map(|v| v.parse().ok())
                    .collect()
            })
            .unwrap_or_default();
        if reads.len() < 3 || reads[0] == 0 || reads[1] * 100 > reads[0] || reads[2] != 0 {
            return Err(format!(
                "{file}: a warm import read its regions as {reads:?} (read, relocated, walked): \
                 expected some, at most one in a hundred relocated, none walked"
            ));
        }
        let mut w = line.split_whitespace().skip(1).map(|v| v.parse::<u64>());
        match (w.next(), w.next()) {
            (Some(Ok(m)), Some(Ok(r))) => Ok((m, r, out)),
            _ => Err(format!("{stats_s}: {line:?}")),
        }
    };
    let (mapped, resident, out) = measure("Q.lean")?;
    if !out.contains('3') {
        return Err(format!("Q.lean printed {out:?}"));
    }
    if mapped < 1 << 20 || resident * 4 > mapped {
        return Err(format!(
            "a warm import that does not read P's proof has {resident} of the {mapped} bytes of \
             its region resident (more than a quarter)"
        ));
    }
    // spec 017 FR22: an import that walks P's region (a fresh record of validated files: P not in
    // it) gives back the pages the walk touched once read, so they are not all counted resident.
    // The cache home's record of validated files, removed: P is in none.
    if let Ok(rd) = std::fs::read_dir(cache_home.join("slean")) {
        for e in rd.flatten() {
            if e.file_name()
                .to_string_lossy()
                .starts_with("olean-validated-")
            {
                let _ = std::fs::remove_file(e.path());
            }
        }
    }
    let _ = std::fs::remove_file(&stats);
    lean_run(
        lean,
        dir,
        &["Q.lean"],
        &[
            ("LEAN_PATH", "lazy"),
            ("XDG_CACHE_HOME", cache_s.as_str()),
            ("SLEAN_LOG", stats_log.as_str()),
        ],
    )?;
    let line = std::fs::read_to_string(&stats).map_err(|e| format!("{stats_s}: {e}"))?;
    let mut w = line.split_whitespace().skip(1).map(|v| v.parse::<u64>());
    let (Some(Ok(mapped3)), Some(Ok(resident3))) = (w.next(), w.next()) else {
        return Err(format!("{stats_s}: {line:?}"));
    };
    if mapped3 < 1 << 20 || resident3 * 4 > mapped3 {
        return Err(format!(
            "an import that walked P's region kept {resident3} of its {mapped3} bytes resident \
             (more than a quarter): the walk's pages were not given back"
        ));
    }
    let (mapped2, resident2, out2) = measure("R.lean")?;
    if !out2.contains(&big[..64]) || resident2 * 10 < mapped2 * 9 {
        return Err(format!(
            "printing P's proof left {resident2} of the {mapped2} bytes of its region resident \
             (less than nine tenths): the measurement does not see reads"
        ));
    }
    Ok(())
}
