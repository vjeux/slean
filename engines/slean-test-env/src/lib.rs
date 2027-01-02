//! What a test needs beside the tree (spec 004 FR71): the toolchain `cargo xtask slean` built from
//! the tree's sources, stock Lean, Lean's own sources. A test that does not find what it needs
//! fails. One that returned early instead was counted as passed: 31 of the kernel's tests passed
//! without a toolchain, or ran an older kernel's (Dec 21).
//!
//! `SLEAN_TESTS_MAY_SKIP=1` makes such a test skip instead. Only a run that lists what it skipped
//! sets it (CI's, whose machines have none of these): each skipped test prints `SKIPPED <test>` and
//! adds its line to `target/skipped-tests.txt`.
#![forbid(unsafe_code)]

pub mod tools;
pub mod versions;

use slean_base::sync::OnceLock;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The variable that lets a test skip when it is `1`.
pub const MAY_SKIP: &str = "SLEAN_TESTS_MAY_SKIP";

/// The lines of the tests that skipped, one each, from the tree's root.
pub const SKIPPED: &str = "target/skipped-tests.txt";

/// The version of stock Lean the tests compare with, and its name as a project's `lean-toolchain` and elan
/// have it.
use slean_base::lean_release::GITHASH;
pub use slean_base::lean_release::{MINOR, TOOLCHAIN, VERSION as LEAN_VERSION};

/// The file in a slean toolchain that `cargo xtask slean` writes last, naming the sources it was
/// built from (spec 040 FR19): a failed build leaves none, and the oracle refuses a toolchain
/// without it or built from other sources.
pub const BUILD_STAMP: &str = "slean-build.json";

/// The tree's root, as a process started from it names it: a test compares such names.
pub fn root() -> PathBuf {
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    root.canonicalize().unwrap_or_else(|_| root.to_path_buf())
}

/// What `found` holds. When it is missing the calling test fails, or, where a run allows it
/// ([`MAY_SKIP`]), is recorded as skipped: `None`, and the test returns.
pub fn need<T>(what: &str, found: Result<T, String>) -> Option<T> {
    let why = match found {
        Ok(t) => return Some(t),
        Err(why) => why,
    };
    let may_skip = std::env::var_os(MAY_SKIP).is_some_and(|v| v == "1");
    assert!(
        may_skip,
        "this test needs {what}: {why} (spec 004 FR71; {MAY_SKIP}=1 skips it)"
    );
    // libtest names a test's thread after the test.
    let thread = std::thread::current();
    let line = format!(
        "SKIPPED {}: it needs {what}: {why}\n",
        thread.name().unwrap_or("a test")
    );
    eprint!("{line}");
    record(&root().join(SKIPPED), &line)
        .unwrap_or_else(|e| panic!("a skipped test must be recorded: {SKIPPED}: {e}"));
    None
}

/// `f`, with so many threads for all that it hands in (spec 010 FR116).
pub fn on_threads<T>(threads: usize, f: impl FnOnce() -> T) -> T {
    use slean_base::desks::{Run, in_run};
    let run = Run::new(|| None);
    run.keep_to(threads);
    let before = in_run(Some(run));
    let r = f();
    in_run(before);
    r
}

/// What stock Lean answers to `ask`, which runs it: asked again where its process died of a signal, as `crashed` says of an
/// answer, `most` times in all; and how many of them died, which whoever compares with the answer has to tell. If that's `most`,
/// the answer is the last one's, a crash that comes each time.
///
/// For stock Lean alone: its `leanchecker` dies now and then of a segmentation fault where it checks more than one module, and it
/// takes those below the name that it's given, too. Of two where one imports the other that's leanprover/lean4#17082; of two that
/// don't, 12 of 3,000 runs died with 170 at once (whether of the same fault isn't known), and of one alone none did. A crash of
/// slean's is always an answer (spec 004 FR86).
pub fn again_after_a_crash<T, E>(
    most: usize,
    mut ask: impl FnMut() -> Result<T, E>,
    crashed: impl Fn(&T) -> bool,
) -> Result<(T, usize), E> {
    let mut died = 0;
    loop {
        let answer = ask()?;
        died += usize::from(crashed(&answer));
        if !crashed(&answer) || died >= most {
            return Ok((answer, died));
        }
    }
}

/// Adds `line` to `file` in one write, so that tests running at once do not mix theirs.
fn record(file: &Path, line: &str) -> std::io::Result<()> {
    use std::io::Write;
    std::fs::create_dir_all(file.parent().unwrap_or(Path::new(".")))?;
    std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(file)?
        .write_all(line.as_bytes())
}

/// Writes the shell script `text` to `path`, ready to run. A child writes it: a file that this process has open
/// for writing is open in the child that another test starts at that moment too, and until that one runs its
/// program, running the script fails with "Text file busy". (Windows has no shell for one: a caller there is told so.)
pub fn script(path: &Path, text: &str) {
    use std::io::Write as _;
    let mut sh = Command::new("/bin/sh")
        .args(["-c", "cat > \"$0\" && chmod 755 \"$0\""])
        .arg(path)
        .stdin(std::process::Stdio::piped())
        .spawn()
        .expect("/bin/sh runs");
    let mut input = sh.stdin.take().expect("its input");
    input.write_all(text.as_bytes()).expect("written");
    drop(input);
    assert!(sh.wait().expect("its end").success(), "{}", path.display());
}

/// Copies the program at `from` to `to`, ready to run, though other threads start processes at the same time: a child does it, since a
/// file that this process writes is open for writing in each child that's started then too, until that one runs its own program,
/// and to run the copy fails until then ("Text file busy").
pub fn copy_program(from: &Path, to: &Path) -> std::io::Result<()> {
    if cfg!(windows) {
        return std::fs::copy(from, to).map(drop);
    }
    let mut cp = Command::new("cp");
    let copied = cp.arg(from).arg(to).output()?;
    if copied.status.success() {
        return Ok(());
    }
    let said = String::from_utf8_lossy(&copied.stderr);
    Err(std::io::Error::other(said.trim().to_string()))
}

/// What this process has in the machine's memory, in bytes, without what it has given back. (macOS goes on counting that as resident until somebody needs the pages, but not as the process's own.
/// Windows calls its own what it has asked for, in memory or not.)
pub fn in_memory() -> usize {
    let held = slean_base::mem::held();
    let now = match cfg!(target_os = "macos") {
        true => held.own,
        false => held.resident,
    };
    // fits: less than the address space
    now as usize
}

/// Whether this is a program of Windows' that runs in wine. Its memory is Linux' there, which may give 2 MiB where a page is written: so more of it is there than Windows itself would say.
pub fn in_wine() -> bool {
    cfg!(windows) && !slean_os::objects::symbol(c"wine_get_version").is_null()
}

/// Writes `bytes`, as many as are there, over the file at `path` in place, and puts its modification time back: only the
/// time of its last change, which nobody can set, tells that it holds something else (spec 011 FR33).
pub fn store_over(path: &Path, bytes: &[u8]) {
    let before = std::fs::metadata(path).expect("the file");
    assert_eq!(before.len(), bytes.len() as u64, "{}", path.display());
    // (past the step of the clock that changes are dated by)
    std::thread::sleep(std::time::Duration::from_millis(20));
    std::fs::write(path, bytes).expect("written");
    let file = std::fs::File::options().append(true).open(path);
    let time = before.modified().expect("its time");
    file.and_then(|f| f.set_modified(time)).expect("put back");
}

/// What [`std::process::ExitStatus::code`] says of a process that has aborted: nothing on Linux and macOS, where a signal ends it, and the number of an exception on Windows.
pub const ABORTED: Option<i32> = match cfg!(windows) {
    true => Some(slean_os::fault::ABORT),
    false => None,
};

/// The toolchain at `target/slean-toolchain`, of the tree's sources ([`of_the_tree`]).
pub fn slean_toolchain() -> Option<PathBuf> {
    static FOUND: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    let found = FOUND.get_or_init(|| {
        let dir = root().join("target/slean-toolchain");
        of_the_tree(&dir, &root()).map(|()| dir)
    });
    need("slean's toolchain of these sources", found.clone())
}

/// The variable that says where stock Lean's toolchain is.
pub const STOCK_AT: &str = "LEAN_SYSROOT";

/// Stock Lean's toolchain, of the version slean targets ([`stock_toolchain`]).
pub fn stock_lean() -> Option<PathBuf> {
    need(&format!("stock Lean v{LEAN_VERSION}"), stock_toolchain())
}

/// Stock Lean's toolchain, of the version slean targets: `$LEAN_SYSROOT`, else elan's. Never slean's
/// ([`refuse_slean`]).
pub fn stock_toolchain() -> Result<PathBuf, String> {
    static FOUND: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    let found = FOUND.get_or_init(|| {
        let dir = match std::env::var_os(STOCK_AT) {
            Some(dir) => PathBuf::from(dir),
            None => elans(TOOLCHAIN)?,
        };
        is_stock(&dir).map(|()| dir)
    });
    found.clone()
}

/// Stock Lean's toolchain of another release, `4.30.0`, where elan has it.
pub fn stock_that_elan_has(release: &str) -> Option<PathBuf> {
    let dir = elans(&format!("leanprover/lean4:v{release}")).ok()?;
    (dir.is_dir() && is_stock_of(&dir, release).is_ok()).then_some(dir)
}

/// What ties the proof in `proofs/<name>` to the code that it's about (spec 006 FR19): stock Lean builds it from its sources, and its
/// program `tie` does again what the code did, which `trace` tells. Gives what Lean prints of each theorem's axioms, a line each, and what
/// `tie` says, which has to end well. Each rests on Lean's own three axioms at the most: no proof is one that ends in `sorry`.
pub fn tied(name: &str, trace: &str) -> (Vec<String>, String) {
    let lean = stock_toolchain().expect("stock Lean's toolchain");
    let dir = root().join("target/proofs").join(name);
    let built = built(&lean, &root().join("proofs").join(name), &dir);
    let built = built.unwrap_or_else(|e| panic!("{name}: {e}"));
    let says = |l: &&str| {
        l.contains("' depends on axioms: ") || l.ends_with("' does not depend on any axioms")
    };
    let theorems: Vec<String> = built.lines().filter(says).map(str::to_owned).collect();
    let others = theorems.iter().filter(|l| !rests_on_leans(l));
    let others: Vec<&String> = others.collect();
    assert!(
        !theorems.is_empty() && others.is_empty(),
        "{name}: {others:?}"
    );
    // (A proof can have two tests, which run at once.)
    let told = std::env::temp_dir().join(format!("slean-{name}.trace"));
    let told = slean_base::replace::beside(&told);
    std::fs::write(&told, trace).expect("the trace");
    let mut tie = Command::new(dir.join(".lake/build/bin/tie"));
    let said = ends_well(tie.arg(&told).current_dir(&dir));
    let _ = std::fs::remove_file(&told);
    (theorems, said.unwrap_or_else(|e| panic!("{name}: {e}")))
}

/// The program that ties a proof to its code ([`tied`]), kept running: it's asked about one text after the other.
pub struct Tie {
    program: std::process::Child,
    says: std::io::BufReader<std::process::ChildStdout>,
}

impl Tie {
    /// Starts `program`, which stock Lean built of the proof's sources, with `--pipe`.
    pub fn start(program: &Path) -> std::io::Result<Tie> {
        let mut cmd = Command::new(program);
        let (gets, gives) = (std::process::Stdio::piped(), std::process::Stdio::piped());
        let mut program = cmd.arg("--pipe").stdin(gets).stdout(gives).spawn()?;
        let says = std::io::BufReader::new(program.stdout.take().expect("piped"));
        Ok(Tie { program, says })
    }

    /// The line that it says of `text`; an empty one where it has ended.
    pub fn says_of(&mut self, text: &str) -> std::io::Result<String> {
        use std::io::{BufRead as _, Write as _};
        let gets = self.program.stdin.as_mut().expect("piped");
        gets.write_all(text.as_bytes())?;
        let mut said = String::new();
        self.says.read_line(&mut said)?;
        Ok(said.trim_end().to_string())
    }
}

impl Drop for Tie {
    /// It ends when nobody has a question any more.
    fn drop(&mut self) {
        drop(self.program.stdin.take());
        let _ = self.program.wait();
    }
}

/// Builds the package at `from` by the `lake` of the toolchain `lean`, and gives what that says, of each module, whether it had to build it or not. It's
/// built in `dir`, which stays (spec 004 FR96), from the sources of `from` as they are now and no others: Lake builds again there what isn't what these make.
///
/// What a build left stays only where the package is of the same files ([`of_sources`]): Lake asks for what its configuration has now, and an output under
/// `.lake` that no source makes any more is one that `lean` still finds by `LEAN_PATH` (perf-db, Dec 29, 2026: a library taken out of `lakefile.toml` with
/// its file, and an `import` of it left, was built from what lay there).
fn built(lean: &Path, from: &Path, dir: &Path) -> Result<String, String> {
    let sources = || -> std::io::Result<std::fs::File> {
        std::fs::create_dir_all(dir)?;
        // (whoever asks for the same proof meanwhile waits, and finds it built)
        let lock = std::fs::File::create(dir.with_extension("lock"))?;
        slean_base::sync::lock_file(&lock, false)?;
        let of = of_sources(from)?;
        let says = dir.with_extension("of");
        if std::fs::read_to_string(&says).ok() != Some(of.clone()) {
            let _ = std::fs::remove_file(&says);
            std::fs::remove_dir_all(dir)?;
            std::fs::create_dir_all(dir)?;
        }
        for f in std::fs::read_dir(dir)? {
            let (name, f) = f.map(|f| (f.file_name(), f.path()))?;
            if f.is_file() {
                std::fs::remove_file(&f)?;
            } else if name != ".lake" {
                std::fs::remove_dir_all(&f)?;
            }
        }
        copy_sources(from, dir)?;
        std::fs::write(&says, &of)?;
        Ok(lock)
    };
    let _lock = sources().map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut path = vec![lean.join("bin")];
    path.extend(
        std::env::var_os("PATH")
            .iter()
            .flat_map(std::env::split_paths),
    );
    let path = std::env::join_paths(path).map_err(|e| e.to_string())?;
    let mut lake = Command::new(lean.join("bin/lake"));
    ends_well(lake.arg("build").current_dir(dir).env("PATH", path))
}

/// What `cmd` says, which has to end well.
fn ends_well(cmd: &mut Command) -> Result<String, String> {
    let out = cmd.env_remove("LEAN_PATH").output();
    let program = Path::new(cmd.get_program()).display();
    let out = out.map_err(|e| format!("{program}: {e}"))?;
    let said = [out.stdout, out.stderr].map(|o| String::from_utf8_lossy(&o).into_owned());
    let said = said.concat();
    if out.status.success() {
        Ok(said)
    } else {
        Err(format!("{program}: {said}"))
    }
}

/// What a package is made of: its files' paths, in one order, and the text of its configuration, whose libraries and programs say what a build asks for.
fn of_sources(from: &Path) -> std::io::Result<String> {
    let mut paths = Vec::new();
    let mut walk = vec![from.to_path_buf()];
    while let Some(dir) = walk.pop() {
        for f in std::fs::read_dir(&dir)? {
            let (name, f) = f.map(|f| (f.file_name(), f.path()))?;
            if f.is_dir() {
                if name != ".lake" {
                    walk.push(f);
                }
            } else {
                paths.push(
                    f.strip_prefix(from)
                        .unwrap_or(&f)
                        .to_string_lossy()
                        .into_owned(),
                );
            }
        }
    }
    paths.sort();
    let config = std::fs::read_to_string(from.join("lakefile.toml"))?;
    Ok(format!("{}\n{config}", paths.join("\n")))
}

/// The files of `from` in the directory `to`, without what a build left there (`.lake`).
fn copy_sources(from: &Path, to: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(to)?;
    for f in std::fs::read_dir(from)? {
        let (name, f) = f.map(|f| (f.file_name(), f.path()))?;
        if f.is_file() {
            std::fs::copy(&f, to.join(&name))?;
        } else if name != ".lake" {
            copy_sources(&f, &to.join(&name))?;
        }
    }
    Ok(())
}

/// Whether the theorem of which Lean's `#print axioms` says `line` rests on none but Lean's own three.
fn rests_on_leans(line: &str) -> bool {
    let of_lean = |a: &str| ["propext", "Classical.choice", "Quot.sound"].contains(&a);
    match line.rsplit_once("' depends on axioms: [") {
        Some((_, all)) => (all.strip_suffix(']')).is_some_and(|all| all.split(", ").all(of_lean)),
        None => line.ends_with("' does not depend on any axioms"),
    }
}

/// An error where the toolchain at `dir` is not stock Lean's of the version slean targets: what another one
/// says is no reference, and a check that takes it for one compares with it and says nothing of it.
pub fn is_stock(dir: &Path) -> Result<(), String> {
    is_stock_of(dir, LEAN_VERSION)
}

/// [`is_stock`] for the release `wanted`. Its `lean` is asked three things: its version (with the release's
/// commit, where that is slean's own: one built from changed sources says the same number), whether it is slean
/// ([`refuse_slean`]), and where its toolchain is: elan's `bin/lean` answers all for the toolchain of
/// the directory it runs in, which need not be that of the check.
pub fn is_stock_of(dir: &Path, wanted: &str) -> Result<(), String> {
    let lean = lean_of(dir);
    let (_, version) = ask(dir, "--version").map_err(|e| format!("{e} (set LEAN_SYSROOT)"))?;
    let commit = wanted != LEAN_VERSION || version.contains(&format!("commit {GITHASH},"));
    if !version.contains(&format!("version {wanted},")) || !commit {
        return Err(format!(
            "{} says {version}: stock Lean {wanted}'s is wanted",
            lean.display()
        ));
    }
    refuse_slean(dir)?;
    let (_, prefix) = ask(dir, "--print-prefix")?;
    let whole = |p: &Path| {
        p.canonicalize()
            .map_err(|e| format!("{}: {e}", p.display()))
    };
    if whole(Path::new(&prefix))? != whole(dir)? {
        return Err(format!(
            "{} is of the toolchain at {prefix}: give that one",
            lean.display()
        ));
    }
    Ok(())
}

/// The stock toolchain that a program of it given by hand is of (`--reference DIR/bin/lake`), as
/// [`is_stock`] has it.
pub fn stock_program(program: &Path) -> Result<PathBuf, String> {
    let at = |e: std::io::Error| format!("{}: {e}", program.display());
    let program = program.canonicalize().map_err(at)?;
    let dir = program.parent().and_then(Path::parent);
    let dir = dir.ok_or_else(|| format!("{}: not a toolchain's bin/…", program.display()))?;
    is_stock(dir).map(|()| program)
}

/// The `leanc` of stock Lean's toolchain at `sysroot`, to link object files of slean's with stock Lean's runtime, which gets the
/// function that this version's lacks beside them ([`small_objects`], made in `dir`).
pub fn stock_linker(sysroot: &Path, dir: &Path) -> Command {
    let mut leanc = Command::new(sysroot.join("bin").join("leanc"));
    leanc.arg(small_objects(sysroot, dir, "-c", "small_objects.o"));
    leanc
}

/// `lean_alloc_small_object_core` for a program or a process that has stock Lean's runtime and not slean's: slean's machine code
/// calls it, and Lean's runtime has it from v4.35.0 on. Before that, `lean.h` has all of it inline, as here. Stock Lean's `leanc`
/// makes it as `dir/file`, an object file (`how`: `-c`) or a library (`-shared`).
pub fn small_objects(sysroot: &Path, dir: &Path, how: &str, file: &str) -> PathBuf {
    let (c, made) = (dir.join("small_objects.c"), dir.join(file));
    let text = "#include <lean/lean.h>\n\
        LEAN_EXPORT lean_object * lean_alloc_small_object_core(unsigned sz) { return lean_alloc_small_object(sz); }\n";
    std::fs::write(&c, text).unwrap_or_else(|e| panic!("{}: {e}", c.display()));
    let mut leanc = Command::new(sysroot.join("bin").join("leanc"));
    leanc.args([how, "-fPIC", "-O2", "-DLEAN_EXPORTING", "-o"]);
    leanc.arg(&made).arg(&c);
    let ended = leanc.output().unwrap_or_else(|e| panic!("{leanc:?}: {e}"));
    let said = String::from_utf8_lossy(&ended.stderr);
    assert!(ended.status.success(), "{leanc:?}: {said}");
    made
}

/// Where elan keeps the toolchain `name` (`leanprover/lean4:v4.33.1` in `leanprover--lean4---v4.33.1`).
fn elans(name: &str) -> Result<PathBuf, String> {
    let elan = match std::env::var_os("ELAN_HOME") {
        Some(dir) => PathBuf::from(dir),
        None => {
            PathBuf::from(std::env::var_os("HOME").ok_or("LEAN_SYSROOT is not set")?).join(".elan")
        }
    };
    let dir = name.replace('/', "--").replace(':', "---");
    Ok(elan.join("toolchains").join(dir))
}

/// An error where the toolchain at `dir` is slean's and stock Lean's is wanted: both say the same version, and a
/// check that compares slean with itself finds everything equal. Its `lean` is asked: stock Lean's, of any
/// version, says that it does not know the option `--slean-version`; one that says nothing of the kind, or
/// crashes, is not known to be stock Lean's.
pub fn refuse_slean(dir: &Path) -> Result<(), String> {
    let (known, said) = ask(dir, "--slean-version")?;
    let lean = lean_of(dir);
    if known {
        return Err(format!(
            "{} is slean's ({said}): stock Lean's is wanted",
            lean.display()
        ));
    }
    // (Lean's own words, not those of the system's C library, which differ)
    if !said.contains("Unknown command line option") {
        return Err(format!(
            "{} does not say, as stock Lean's does, that it does not know --slean-version: {said:?}",
            lean.display()
        ));
    }
    Ok(())
}

/// The `lean` of the toolchain at `dir`.
fn lean_of(dir: &Path) -> PathBuf {
    let lean = if cfg!(windows) { "lean.exe" } else { "lean" };
    dir.join("bin").join(lean)
}

/// Whether the `lean` of the toolchain at `dir` knows `option`, and what it prints (where it doesn't, its error
/// too).
fn ask(dir: &Path, option: &str) -> Result<(bool, String), String> {
    let lean = lean_of(dir);
    let out = Command::new(&lean).arg(option).output();
    let out = out.map_err(|e| format!("{}: {e}", lean.display()))?;
    let known = out.status.success();
    let mut said = out.stdout;
    if !known {
        said.extend(out.stderr);
    }
    Ok((known, String::from_utf8_lossy(&said).trim().to_string()))
}

/// spec 004 FR53: the tool `name` of slean's toolchain `toolchain` ([`slean_toolchain`]), as a user starts it
/// ([`tools::users_command`]): on its own library, whatever `LEAN_SYSROOT` says to this test.
pub fn slean_tool(toolchain: &Path, name: &str) -> Command {
    let file = format!("{name}{}", std::env::consts::EXE_SUFFIX);
    tools::users_command(toolchain.join("bin").join(file))
}

/// Fails the calling test where `got` isn't what stock Lean prints for the program at `program` (from the
/// tree's root), run with `lean --run`: asked each time, so that nothing recorded can be slean's own.
pub fn as_in_stock(program: &str, got: &str) {
    let Some(stock) = stock_lean() else {
        return;
    };
    let out = Command::new(stock.join("bin").join("lean"))
        .arg("--run")
        .arg(root().join(program))
        .env_remove("LEAN_PATH")
        .output()
        .expect("stock Lean runs");
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success() && said.is_empty(), "{program}: {said}");
    let want = String::from_utf8_lossy(&out.stdout);
    for (n, (g, w)) in got.lines().zip(want.lines()).enumerate() {
        assert_eq!(g, w, "slean's and stock Lean's line {} of {program}", n + 1);
    }
    let lines = |text: &str| text.lines().count();
    assert_eq!(lines(got), lines(&want), "the lines of {program}");
}

/// Lean's own sources, its test suite included, at `target/lean4`.
pub fn lean_sources() -> Option<PathBuf> {
    let dir = root().join("target/lean4");
    let found = if dir.join("tests/elab").is_dir() {
        Ok(dir)
    } else {
        Err(format!(
            "{} is not there (link a checkout of the pinned tag, such as the oracle's src/lean4)",
            dir.display()
        ))
    };
    need("Lean's own sources", found)
}

/// Whether the toolchain at `dir` is of the tree at `root`: built from its sources, or unpacked from
/// a release archive made from its commit, with no uncommitted change on either side.
pub fn of_the_tree(dir: &Path, root: &Path) -> Result<(), String> {
    let key = source_key(root)?;
    check_build_stamp(dir, &key).or_else(|built| {
        let release: serde_json::Value = std::fs::read_to_string(dir.join("slean-release.json"))
            .ok()
            .and_then(|text| serde_json::from_str(&text).ok())
            .ok_or_else(|| built.clone())?;
        let head = String::from_utf8_lossy(&git(root, &["rev-parse", "HEAD"])?)
            .trim()
            .to_string();
        let changed = !git(
            root,
            &[
                "status",
                "--porcelain",
                "--",
                "crates",
                "engines",
                "ports",
                "Cargo.toml",
                "Cargo.lock",
            ],
        )?
        .is_empty();
        if release["commit"].as_str() == Some(&head) && release["clean"] == true && !changed {
            Ok(())
        } else {
            Err(built)
        }
    })
}

/// A fingerprint of the files that slean is built with in the tree at `root` ([`is_built_with`]): the committed ones by their git object ids,
/// so a new commit of the same contents keeps it, the uncommitted changes to them, and the untracked ones with what's in them. A crate's own
/// tests, the oracle's harness, documentation, specs and tools don't change it.
pub fn source_key(root: &Path) -> Result<String, String> {
    key_without(root, &[])
}

/// The oracle's harness and this crate, which slean doesn't link: changing them must not make the
/// oracle refuse the toolchain it is about to test.
const NOT_LINKED: &[&str] = &["engines/slean-oracle", "engines/slean-test-env"];

/// Whether a release's archive is built with `file`, by its path in the tree: two commits that differ in no such file make the same
/// programs and the same library ([`source_key`]). They are the crates' files, without a crate's own `tests/` directory, which cargo builds
/// into no library and no program, what says how to build (`.cargo`, the Rust toolchain), and Lean's own sources (`stdlib`).
pub fn is_built_with(file: &str) -> bool {
    let within = |at: &&str| {
        let rest = file.strip_prefix(*at);
        rest.is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
    };
    if NOT_LINKED.iter().any(|at| within(&at)) {
        return false;
    }
    match file.split('/').collect::<Vec<_>>()[..] {
        ["crates" | "engines" | "ports", _, "tests", _, ..] => false,
        _ => BUILT_WITH.iter().any(|at| within(&at)),
    }
}

/// Where the files are that slean is built with, some that it isn't among them ([`is_built_with`]).
const BUILT_WITH: &[&str] = &[
    "crates",
    "engines",
    "ports",
    "Cargo.toml",
    "Cargo.lock",
    ".cargo",
    "rust-toolchain.toml",
    "stdlib",
];

/// [`source_key`] of a tree that has nothing but the files of `commit`.
pub fn source_key_of(root: &Path, commit: &str) -> Result<String, String> {
    let committed = listed(root, &["ls-tree", "-r", commit], &is_built_with)?;
    Ok(key_of(committed.join("\0").as_bytes()))
}

fn key_of(bytes: &[u8]) -> String {
    let h = slean_base::hash::fnv1a(slean_base::hash::FNV1A_OFFSET, bytes);
    format!("{h:016x}")
}

/// The files that git's `args` list, of those that `is_in` takes: each its path alone, or after what git says of it and a tab.
fn listed(root: &Path, args: &[&str], is_in: &dyn Fn(&str) -> bool) -> Result<Vec<String>, String> {
    let listed = git(root, &[args, &["-z", "--"], BUILT_WITH].concat())?;
    let listed = String::from_utf8_lossy(&listed);
    let path = |line: &str| is_in(line.split_once('\t').map_or(line, |(_, path)| path));
    let listed = listed.split('\0').filter(|line| path(line));
    Ok(listed.map(str::to_string).collect())
}

/// [`source_key`], of every crate but those at `left_out` (from the tree's root).
pub fn key_without(root: &Path, left_out: &[&str]) -> Result<String, String> {
    let is_in = |file: &str| {
        let left_out = left_out.iter().any(|at| Path::new(file).starts_with(at));
        is_built_with(file) && !left_out
    };
    let listed = |args: &[&str]| listed(root, args, &is_in);
    let committed = listed(&["ls-tree", "-r", "HEAD"])?;
    let mut bytes = committed.join("\0").into_bytes();
    let changed = listed(&["diff", "HEAD", "--name-only", "--no-renames"])?;
    if !changed.is_empty() {
        let mut diff = vec!["--literal-pathspecs", "diff", "HEAD", "--binary", "--"];
        diff.extend(changed.iter().map(String::as_str));
        bytes.extend(git(root, &diff)?);
    }
    for file in listed(&["ls-files", "--others", "--exclude-standard"])? {
        bytes.extend(file.as_bytes());
        // (another repository's directory is listed as one, and has none)
        bytes.extend(std::fs::read(root.join(&file)).unwrap_or_default());
    }
    Ok(key_of(&bytes))
}

/// Refuses a toolchain at `dir` whose build stamp is missing (its last `cargo xtask slean`
/// failed, or predates the stamp) or names other sources than `current` (spec 040 FR19).
pub fn check_build_stamp(dir: &Path, current: &str) -> Result<(), String> {
    let text = std::fs::read_to_string(dir.join(BUILD_STAMP)).map_err(|_| {
        format!(
            "{} has no build stamp ({BUILD_STAMP}): its last `cargo xtask slean` failed or predates the stamp; rebuild it",
            dir.display()
        )
    })?;
    let v: serde_json::Value = serde_json::from_str(&text).unwrap_or_default();
    if v["source"].as_str() != Some(current) {
        return Err(format!(
            "{} was built from other sources (commit {}, source key {}) than the tree's (source key {current}): run `cargo xtask slean`",
            dir.display(),
            v["commit"].as_str().unwrap_or("?"),
            v["source"].as_str().unwrap_or("?")
        ));
    }
    Ok(())
}

fn git(root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    if o.status.success() {
        Ok(o.stdout)
    } else {
        Err(format!(
            "git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BUILD_STAMP, built, need, of_the_tree, record, rests_on_leans, source_key, stock_toolchain,
    };
    use std::path::{Path, PathBuf};

    fn scratch(name: &str) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("slean-test-env-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// spec 006 FR19: a proof that ends in `sorry`, or rests on an axiom of its own, ties nothing to the code, whatever stands before it in the line.
    #[test]
    fn a_proof_with_an_axiom_of_its_own_is_none() {
        for (line, is_one) in [
            (
                "'P.a' depends on axioms: [propext, Classical.choice, Quot.sound]",
                true,
            ),
            ("'P.a' depends on axioms: [propext, Quot.sound]", true),
            ("'P.a' depends on axioms: [propext]", true),
            ("'P.a' does not depend on any axioms", true),
            ("'P.a' depends on axioms: [sorryAx]", false),
            (
                "'P.a' depends on axioms: [propext, sorryAx, Quot.sound]",
                false,
            ),
            (
                "'P.a' depends on axioms: [mine, propext, Classical.choice, Quot.sound]",
                false,
            ),
            (
                "'P.a' depends on axioms: [propext, Classical.choice, Quot.sound, Lean.ofReduceBool]",
                false,
            ),
            (
                "'P.a' depends on axioms: [propext, Classical.choice, Quot.soundness]",
                false,
            ),
            ("'P.a' depends on axioms: [propext", false),
        ] {
            assert_eq!(rests_on_leans(line), is_one, "{line}");
        }
    }

    /// spec 004 FR96: a proof's build stays, and never stands for another text of it: a theorem that isn't proved any more is told, one that didn't change is
    /// told again, and a module that went is gone.
    #[test]
    fn a_proof_that_changed_is_built_again() {
        let Some(lean) = need("stock Lean", stock_toolchain()) else {
            return;
        };
        let (from, dir) = (scratch("proof"), scratch("proof-built"));
        let write = |name: &str, text: &str| std::fs::write(from.join(name), text).unwrap();
        write(
            "lakefile.toml",
            "name = \"p\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\n",
        );
        write("P.lean", "import P.Q\nimport P.R\n#print axioms q\n");
        std::fs::create_dir(from.join("P")).unwrap();
        write(
            "P/Q.lean",
            "theorem q : 1 + 1 = 2 := rfl\n#print axioms q\n",
        );
        write("P/R.lean", "theorem r : True := trivial\n#print axioms r\n");
        // (sorted: Lake builds `P.Q` and `P.R` beside one another, so either may say its line first)
        let axioms = |said: &str| -> Vec<String> {
            let of = said.lines().filter(|l| l.contains("axioms"));
            let mut of: Vec<String> = of
                .map(|l| l.split_once(": '").unwrap().1.to_string())
                .collect();
            of.sort();
            of
        };
        let first = axioms(&built(&lean, &from, &dir).unwrap());
        assert_eq!(first.len(), 3, "{first:?}");
        assert!(
            first
                .iter()
                .all(|l| l.ends_with("' does not depend on any axioms")),
            "{first:?}"
        );
        assert_eq!(axioms(&built(&lean, &from, &dir).unwrap()), first);
        write(
            "P/Q.lean",
            "theorem q : 1 + 1 = 2 := sorry\n#print axioms q\n",
        );
        let sorry = axioms(&built(&lean, &from, &dir).unwrap());
        assert_eq!(
            sorry.iter().filter(|l| l.contains("sorryAx")).count(),
            2,
            "{sorry:?}"
        );
        std::fs::remove_file(from.join("P/R.lean")).unwrap();
        let e = built(&lean, &from, &dir).unwrap_err();
        assert!(e.contains("P.R"), "{e}");
        // (perf-db, Dec 29, 2026: a library that goes with its file, and an `import` of it left: what the build left is no answer)
        write("P/R.lean", "theorem r : True := trivial\n");
        write(
            "lakefile.toml",
            "name = \"p\"\ndefaultTargets = [\"P\", \"Q\"]\n[[lean_lib]]\nname = \"P\"\n[[lean_lib]]\nname = \"Q\"\n",
        );
        write("Q.lean", "theorem q2 : True := trivial\n");
        write(
            "P.lean",
            "import P.Q\nimport P.R\nimport Q\n#print axioms q\n",
        );
        assert_eq!(axioms(&built(&lean, &from, &dir).unwrap()).len(), 2);
        std::fs::remove_file(from.join("Q.lean")).unwrap();
        write(
            "lakefile.toml",
            "name = \"p\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\n",
        );
        let e = built(&lean, &from, &dir).unwrap_err();
        assert!(e.contains('Q'), "{e}");
        for d in [from, dir] {
            let _ = std::fs::remove_dir_all(d);
        }
    }

    /// spec 004 FR71: slean's toolchain is refused where stock Lean's is wanted, whatever its version says, and
    /// stock Lean's is not.
    #[test]
    fn slean_is_not_stock_lean() {
        let (Some(slean), Some(stock)) = (super::slean_toolchain(), super::stock_lean()) else {
            return;
        };
        let version = |dir: &Path| super::ask(dir, "--version").unwrap().1;
        assert_eq!(version(&slean), version(&stock));
        let refused = super::refuse_slean(&slean).unwrap_err();
        assert!(refused.contains("slean's"), "{refused}");
        super::refuse_slean(&stock).unwrap();
    }

    /// spec 004 FR71: another version of stock Lean, and slean whatever it says its version is, are no reference: a
    /// check given one says which is wanted, and compares nothing.
    #[cfg(unix)]
    #[test]
    fn what_is_not_stock_lean_is_refused() {
        let dir = scratch("stock").canonicalize().unwrap();
        // (a `lean` that answers `--version`, `--slean-version` and `--print-prefix` as said)
        let toolchain = |name: &str, version: &str, slean: &str, prefix: &str| {
            let bin = dir.join(name).join("bin");
            std::fs::create_dir_all(&bin).unwrap();
            let lean = format!(
                "#!/bin/sh\ncase $1 in --version) echo \"Lean ({version}, Release)\";; --print-prefix) echo {prefix};; *) {slean};; esac\n"
            );
            for program in ["lean", "lake"] {
                super::script(&bin.join(program), &lean);
            }
            bin.join("lake")
        };
        let wanted = super::LEAN_VERSION;
        let version = format!("version {wanted}, x, commit {}", super::GITHASH);
        let unknown = "echo 'Unknown command line option' >&2; exit 1";
        let own = |name: &str| dir.join(name).display().to_string();
        let refused = |lake: &Path| super::stock_program(lake).unwrap_err();
        let stock = toolchain("stock", &version, unknown, &own("stock"));
        assert_eq!(super::stock_program(&stock), Ok(stock.clone()));
        // through a link from elsewhere too
        std::os::unix::fs::symlink(&stock, dir.join("a-lake")).unwrap();
        assert_eq!(super::stock_program(&dir.join("a-lake")), Ok(stock));
        let another = version.replace(wanted, "4.1.0");
        let other = refused(&toolchain("other", &another, unknown, &own("other")));
        assert!(
            other.contains("4.1.0") && other.contains(&format!("{wanted}'s is wanted")),
            "{other}"
        );
        let changed = version.replace(super::GITHASH, "abc");
        let changed = refused(&toolchain("changed", &changed, unknown, &own("changed")));
        assert!(
            changed.contains("commit abc") && changed.contains("is wanted"),
            "{changed}"
        );
        let slean = refused(&toolchain(
            "slean",
            &version,
            "echo slean 1.0",
            &own("slean"),
        ));
        assert!(slean.contains("is slean's (slean 1.0)"), "{slean}");
        let crashes = refused(&toolchain(
            "crashes",
            &version,
            "kill -SEGV $$",
            &own("crashes"),
        ));
        assert!(
            crashes.contains("does not say, as stock Lean's does"),
            "{crashes}"
        );
        // (elan's, whose toolchain is another directory)
        let elans = refused(&toolchain("elan", &version, unknown, &own("stock")));
        assert!(
            elans.contains(&format!("is of the toolchain at {}", own("stock"))),
            "{elans}"
        );
        assert!(refused(&dir.join("none/bin/lake")).contains("none/bin/lake"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR71: a test that does not find what it needs fails, saying what and how to skip it;
    /// one that finds it goes on (positive control). (This binary's own runs never set
    /// `SLEAN_TESTS_MAY_SKIP`; CI's do, where the first half cannot run.)
    #[test]
    fn a_test_without_what_it_needs_fails() {
        assert_eq!(need("a thing", Ok::<_, String>(7)), Some(7));
        if std::env::var_os(super::MAY_SKIP).is_some() {
            return;
        }
        let failed =
            std::panic::catch_unwind(|| need("a thing", Err::<u32, _>("not there".into())));
        let said = failed.unwrap_err();
        let said = said.downcast_ref::<String>().unwrap();
        assert!(
            said.contains("needs a thing: not there") && said.contains("SLEAN_TESTS_MAY_SKIP=1"),
            "{said}"
        );
    }

    /// spec 004 FR71: skipped tests' lines add up in the file, whole, whichever thread writes.
    #[test]
    fn skipped_tests_are_listed_whole() {
        let dir = scratch("list");
        let file = dir.join("target/skipped-tests.txt");
        slean_base::sync::scope(|s| {
            for i in 0..16 {
                let file = &file;
                s.spawn(move || record(file, &format!("SKIPPED test_{i}: no x\n")).unwrap());
            }
        });
        let text = std::fs::read_to_string(&file).unwrap();
        let mut lines: Vec<&str> = text.lines().collect();
        lines.sort_unstable();
        lines.dedup();
        assert_eq!(lines.len(), 16, "{text}");
        assert!(
            lines
                .iter()
                .all(|l| l.starts_with("SKIPPED test_") && l.ends_with(": no x"))
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 004 FR71: a toolchain is the tree's when its stamp names the tree's sources, or when it
    /// comes from a clean release archive of the tree's commit; a stale one, one of another commit,
    /// one of an unclean archive and a tree edited since are refused.
    #[test]
    fn a_toolchain_of_other_sources_is_refused() {
        let dir = scratch("stamp");
        let git = |args: &[&str]| {
            let out = std::process::Command::new("git")
                .args(["-c", "user.name=t", "-c", "user.email=t@example.com"])
                .args(args)
                .current_dir(&dir)
                .output()
                .unwrap();
            assert!(out.status.success(), "git {args:?}");
            String::from_utf8(out.stdout).unwrap().trim().to_string()
        };
        git(&["init", "-q"]);
        std::fs::create_dir_all(dir.join("engines/a")).unwrap();
        std::fs::write(dir.join("engines/a/lib.rs"), "1").unwrap();
        for f in ["Cargo.toml", "Cargo.lock"] {
            std::fs::write(dir.join(f), "").unwrap();
        }
        git(&["add", "."]);
        git(&["commit", "-qm", "a"]);
        let head = git(&["rev-parse", "HEAD"]);
        let tc = dir.join("target/slean-toolchain");
        std::fs::create_dir_all(&tc).unwrap();
        let write = |name: &str, v: serde_json::Value| {
            std::fs::write(tc.join(name), v.to_string()).unwrap();
        };
        let check = |tc: &Path| of_the_tree(tc, &dir);
        assert!(check(&tc).unwrap_err().contains("no build stamp"));
        let stamp = |source: &str| write(BUILD_STAMP, serde_json::json!({ "source": source }));
        stamp(&source_key(&dir).unwrap());
        check(&tc).unwrap();
        stamp("another");
        assert!(check(&tc).unwrap_err().contains("other sources"));
        let release = |commit: &str, clean: bool| {
            write(
                "slean-release.json",
                serde_json::json!({ "commit": commit, "clean": clean }),
            );
        };
        release(&head, true);
        check(&tc).unwrap();
        release(&head, false);
        assert!(check(&tc).is_err());
        release("0123", true);
        assert!(check(&tc).is_err());
        release(&head, true);
        std::fs::write(dir.join("engines/a/lib.rs"), "2").unwrap();
        assert!(check(&tc).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }
    /// spec 004 FR86: a run of stock Lean's that died is made again, and told; one that dies each time is the answer.
    #[test]
    fn a_run_of_stock_leans_that_died_is_made_again() {
        let of = |ends: &[i32]| {
            let mut ends = ends.iter().copied();
            let ask = || ends.next().ok_or("asked once too often");
            super::again_after_a_crash(3, ask, |code| *code < 0)
        };
        assert_eq!(of(&[1, 0]), Ok((1, 0)));
        assert_eq!(of(&[-11, -11, 0]), Ok((0, 2)));
        assert_eq!(of(&[-11, -6, -11, 0]), Ok((-11, 3)));
        assert_eq!(of(&[-11]), Err("asked once too often"));
    }
}

#[cfg(all(test, unix))]
mod copy_tests {
    /// spec 031 FR126: a program that was just copied runs, though other threads start programs all the while.
    #[test]
    fn a_copied_program_runs_while_others_are_started() {
        use std::process::Command;
        use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
        let dir = std::env::temp_dir().join(format!("slean-copied-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let done = AtomicBool::new(false);
        let runs = |program: &std::path::Path| Command::new(program).status().is_ok();
        slean_base::sync::scope(|s| {
            for _ in 0..8 {
                s.spawn(|| {
                    while !done.load(Relaxed) {
                        assert!(runs(std::path::Path::new("true")));
                    }
                });
            }
            let of = ["/bin/true", "/usr/bin/true"].map(std::path::Path::new);
            let of = of.into_iter().find(|p| p.is_file()).unwrap();
            let failed = (0..200).filter(|n| {
                let copy = dir.join(n.to_string());
                super::copy_program(of, &copy).unwrap();
                !runs(&copy)
            });
            let failed = failed.count();
            done.store(true, Relaxed);
            assert_eq!(failed, 0);
        });
        let _ = std::fs::remove_dir_all(&dir);
    }
}
