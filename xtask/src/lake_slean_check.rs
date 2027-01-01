//! `cargo xtask lake-slean-check`: slean's `lake` (ports/slean-lake) against stock Lake v4.36.0,
//! `.slean` module files included (spec 031 FR84, FR46; spec 017 FR45).

use crate::util::{Args, in_lean, repo_root};
use slean_oracle::toolchain::users_command;
use slean_pack::adapter::holds_code;
use std::path::{Path, PathBuf};
use std::process::Command;

mod after_an_edit;
mod alone;
mod another_lean;
mod another_slean;
mod archives;
mod asks_outside;
mod below_official;
#[cfg(unix)]
mod beside_the_toolchains;
mod beyond;
mod boxed_names;
#[cfg(target_os = "linux")]
mod bundled_libraries;
#[cfg(target_os = "linux")]
mod by_lld;
mod by_their_names;
mod c_by_symbol;
mod c_library_names;
mod cache_of_stock;
mod calls_of_c;
mod circles;
mod code_exts;
#[cfg(target_os = "linux")]
mod cxx;
mod damaged;
mod directories;
mod each_input;
mod early_roots;
mod elsewhere;
#[cfg(target_os = "linux")]
mod few_files;
#[cfg(target_os = "linux")]
mod few_mappings;
#[cfg(target_os = "linux")]
mod few_processes;
mod files_of_leans;
mod from_below;
mod git_answers;
mod gone_directory;
mod imports_again;
mod imports_said;
mod its_commands;
#[cfg(target_os = "linux")]
mod killed_build;
#[cfg(unix)]
mod killed_compiler;
#[cfg(unix)]
mod late_modules;
#[cfg(unix)]
mod leanc_commands;
mod left_tasks;
#[cfg(target_os = "linux")]
mod left_wrongly;
#[cfg(target_os = "linux")]
mod linked_beside;
mod linked_code;
mod links;
mod loaded_later;
#[cfg(unix)]
mod long_names;
mod looks_elsewhere;
mod many_waits;
mod names_like_files;
mod names_of_lake;
mod native_reads;
mod needs;
#[cfg(unix)]
mod no_answer;
mod no_setup_files;
mod nobodys;
mod one_ends;
mod one_limit;
mod own_c_code;
mod own_directories;
#[cfg(target_os = "linux")]
mod own_initialize;
mod own_libraries;
#[cfg(unix)]
mod own_limit;
mod own_process;
mod own_stacks;
mod read_together;
#[cfg(target_os = "linux")]
mod reads_of_the_world;
mod rehash;
#[cfg(unix)]
mod release_changed;
#[cfg(unix)]
mod release_in_c;
mod restored_at_once;
#[cfg(target_os = "linux")]
mod rust_library;
mod said_once;
mod shared_store;
mod stock_goes_on;
mod taken_back;
mod taken_over;
mod traces;
mod unsafe_code;
mod walk_below;
#[cfg(target_os = "linux")]
mod what_was_read;
mod which_lean;

/// How many characters the name of a module may have that isn't a `module`, for stock Lake to build it on a disk whose names have up to
/// 255 bytes (steps 119 and 150). Before v4.36.0 Lake looks for the module's `.olean.private.hash` once the module is built, so that the
/// disk has to take that name too. On Windows it's the whole path that may not be longer than 260 characters.
const LONGEST_NAME: usize = if cfg!(windows) {
    100
} else if slean_base::lean_release::MINOR < 36 {
    236
} else {
    237
};

/// `cargo xtask lake-slean-check [--slean BIN] [--step N] [--seed S]`.
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean", "step", "seed"])?;
    run(&args)
}

pub const USAGE: &str = "  lake-slean-check [--slean BIN] [--step N] [--seed S]
      Checks slean's `lake` (ports/slean-lake, the one Lake: spec 031 FR84) against stock Lake
      (FR46) on generated workspaces: `.slean` module files built as `.olean` ones are
      (spec 017 FR45: the same reports, traces, replays and rebuilds; `SLEAN_PACK=0` and
      `--olean` writing `.olean` files; module archives), and, each with stock Lake's output,
      exit code and files: failing and warning builds, ANSI mode, log levels, a root without
      default targets, `-K`/`-R`, executables, static libraries, a dependency's release and build
      cache, Lake's artifact cache, the CLI's commands (test, lint, clean, the check commands,
      new, init, update, resolve-deps, translate-config, shake, query, self-check, lean,
      query-kind, cache, serve, help, pack, unpack, upload, script,
      version-tags, reservoir-config) and their errors, Reservoir requirements,
      `LAKE_PKG_URL_MAP`, `LAKE_OVERRIDE_LEAN`, `--old`, setup-file, imports several packages
      provide, the root's configuration options, workspace loading, missing module sources,
      built-in facets, postponed code generation, Lean's frontend initialized only when a
      lakefile.lean needs it (spec 031 FR85), and `lean --lake-worker`'s runs (FR66): the
      initializers an earlier import skipped, and no earlier run's package state. A step that
      can't go on is wrong, and the others run all the same; `--step N` runs one alone, by its number (or
      by the first one's of those that go on from one another). Each has a directory of its own and begins with nothing,
      so several run at once, on a machine with 160 processors ten; one that's wrong beside the others runs once more,
      alone, and the line says so. Step 172 draws its workspaces by chance, by S (default 1). BIN is a slean toolchain's lake
      (default target/slean-toolchain/bin/lake).
";

#[derive(Debug)]
struct Outcome {
    code: i32,
    out: String,
    err: String,
}

/// An outcome to compare across two copies of a workspace: its exit code and its output with the
/// copy's directory as `<ws>` and the monitor's durations (` (167ms)`) cut, which no two runs
/// share; streams and order kept.
fn without_durations(o: &Outcome, dir: &Path) -> (i32, String, String) {
    let d = dir.to_string_lossy();
    let cut = |s: &str| -> String {
        s.replace(&*d, "<ws>")
            .lines()
            .map(|l| match l.rfind(" (") {
                Some(i) if l.ends_with(')') && l[i + 2..l.len() - 1].ends_with('s') => {
                    l[..i].to_string()
                }
                _ => object_built(l).unwrap_or_else(|| without_c_arg(l)),
            })
            .collect::<Vec<_>>()
            .join("\n")
    };
    (o.code, cut(&o.out), cut(&o.err))
}

/// What Lake printed with a failed linker's own words as the symbols it couldn't find. Stock
/// Lake links with its bundled `ld.lld` and slean with the host's compiler, so the two say the
/// same failure differently, and which compiler the host has decides the wording again. The
/// symbols are the part that has to agree: dropping the block whole hid a native build that
/// was missing three symbols where stock was missing one, and the step passed on a machine
/// whose compiler was `cc` and failed on one whose compiler wasn't.
fn without_linker_words((code, out, err): (i32, String, String)) -> (i32, String, String) {
    let mut out = out;
    let mut from = 0;
    while let Some(at) = out[from..].find("info: stderr:\n") {
        let i = from + at;
        let Some(n) = out[i..].find("\nerror: external command ") else {
            break;
        };
        let block = &out[i..i + n];
        let mut symbols: Vec<&str> = Vec::new();
        for line in block.lines() {
            // `ld.lld: error: undefined symbol: X`, and GNU ld's
            // `... undefined reference to \`X'`
            if let Some((_, s)) = line.split_once("undefined symbol: ") {
                symbols.push(s.trim());
            } else if let Some((_, s)) = line.split_once("undefined reference to `") {
                symbols.push(s.split('\'').next().unwrap_or(s));
            }
        }
        if symbols.is_empty() {
            // Another linker failure: its own words stay, since nothing here knows it.
            from = i + n;
            continue;
        }
        symbols.sort_unstable();
        symbols.dedup();
        let said = format!("info: stderr:\nundefined: {}", symbols.join(" "));
        from = i + said.len();
        out.replace_range(i..i + n, &said);
    }
    (code, out, err)
}

/// What Lake printed without its count of the jobs (`✖ [2/5] Running Lib.B`): how many were done and known
/// of when it printed the line, which changes with what else the machine does.
fn without_job_numbers((code, out, err): (i32, String, String)) -> (i32, String, String) {
    let cut = |l: &str| match l.split_once(" [").zip(l.split_once("] ")) {
        Some(((mark, _), (numbers, job)))
            if mark.chars().count() == 1
                && numbers
                    .rsplit('[')
                    .next()
                    .is_some_and(|n| n.split('/').all(|k| k.parse::<u32>().is_ok())) =>
        {
            format!("{mark} {job}")
        }
        _ => l.to_string(),
    };
    let lines = |s: String| s.lines().map(cut).collect::<Vec<_>>().join("\n");
    (code, lines(out), lines(err))
}

/// A verbose log line `l` of a module's object file built as one line: stock Lake's C compiler run
/// (`.> cc -c -o M.c.o.export M.c ...`) and slean's compile of the module's IR (`M: compiled from
/// its IR to M.c.o.export`, spec 017 FR64) both `trace: built <object>`.
fn object_built(l: &str) -> Option<String> {
    const IR: &str = ": compiled from its IR to ";
    if l.starts_with("trace: ")
        && let Some(i) = l.find(IR)
    {
        return Some(format!("trace: built {}", &l[i + IR.len()..]));
    }
    let after = &l[l.find("trace: .> ")?..];
    let object = after[after.find(" -c -o ")? + " -c -o ".len()..]
        .split(' ')
        .next()?;
    (object.ends_with(".c.o.export") || object.ends_with(".c.o.noexport"))
        .then(|| format!("trace: built {object}"))
}

/// A verbose log line `l` without its `leantar` run's `-i N FILE.c` (spec 017 FR63: a native
/// module build writes no `.c` file, and its archive has none).
fn without_c_arg(l: &str) -> String {
    if !(l.contains("trace: .> ") && l.contains("/leantar ")) {
        return l.to_string();
    }
    let words: Vec<&str> = l.split(' ').collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < words.len() {
        if words[i] == "-i" && words.get(i + 2).is_some_and(|f| f.ends_with(".c")) {
            i += 3;
            continue;
        }
        out.push(words[i]);
        i += 1;
    }
    out.join(" ")
}

/// Stock Lake v4.36.0, the reference these checks compare slean's native path with ("Lake's
/// own"): the reference toolchain's `lake` (`LEAN_SYSROOT`, else elan's copy), which slean-lake's
/// port of Lake stood in for before its deletion. It runs with its own toolchain's `lean`.
fn reference_lake() -> Result<PathBuf, String> {
    let lake = crate::util::lean_sysroot()?
        .join("bin")
        .join(if cfg!(windows) { "lake.exe" } else { "lake" });
    if lake.is_file() {
        Ok(lake)
    } else {
        Err(format!("stock Lake not found at {}", lake.display()))
    }
}

/// The marker among a command's environment that asks for Lake's own command: stock Lake runs it
/// ([`run_in`]); it is never passed on.
const REFERENCE: (&str, &str) = ("", "stock lake");

/// Runs `exe args` in `dir` with `env`. [`REFERENCE`] among `env` asks for Lake's own command:
/// stock Lake ([`reference_lake`]) runs it instead, and its output names slean's toolchain (the
/// `LEAN_SYSROOT` among `env`) where it names its own (see [`as_slean_toolchain`]).
fn run_in(dir: &Path, exe: &Path, args: &[&str], env: &[(&str, &str)]) -> Result<Outcome, String> {
    let own = env.contains(&REFERENCE);
    let reference;
    let exe = if own {
        reference = reference_lake()?;
        reference.as_path()
    } else {
        exe
    };
    let env: Vec<(&str, &str)> = env.iter().copied().filter(|&kv| kv != REFERENCE).collect();
    let o = users_command(exe)
        .args(args)
        .current_dir(dir)
        // No CDN (spec 035 FR16: on by default): these checks build everything themselves.
        .env("SLEAN_CDN", "0")
        .envs(env.iter().copied())
        .output()
        .map_err(|e| format!("{}: {e}", exe.display()))?;
    let mut outcome = Outcome {
        code: o.status.code().unwrap_or(-1),
        out: String::from_utf8_lossy(&o.stdout).into_owned(),
        err: String::from_utf8_lossy(&o.stderr).into_owned(),
    };
    if own && let Some(&(_, slean)) = env.iter().find(|&&(k, _)| k == "LEAN_SYSROOT") {
        let stock = exe.parent().and_then(Path::parent).unwrap_or(exe);
        outcome.out = as_slean_toolchain(&outcome.out, stock, Path::new(slean));
        outcome.err = as_slean_toolchain(&outcome.err, stock, Path::new(slean));
        // spec 035 FR4: slean's toolchain bundles no C compiler; stock Lake still names its own.
        let tc = Path::new(slean);
        if !tc
            .join("bin")
            .join(format!("clang{}", std::env::consts::EXE_SUFFIX))
            .exists()
        {
            let (cc, ar) = hosts_c_toolchain(&env);
            outcome.out = with_hosts_c_toolchain(&outcome.out, tc, &cc, &ar);
            outcome.err = with_hosts_c_toolchain(&outcome.err, tc, &cc, &ar);
        }
    }
    Ok(outcome)
}

/// spec 035 FR4 (DIFFERENCES.md, "No bundled C compiler on Linux and macOS"): the C compiler and
/// archiver slean's Lake runs, under `env` over this process's environment, for a toolchain that
/// bundles none (slean-lake's `LeanInstall.get`): `LEAN_CC`, else the host's
/// (`slean_ir::leanc::host_cc`); `LEAN_AR`, else `AR`, else `ar`.
fn hosts_c_toolchain(env: &[(&str, &str)]) -> (String, String) {
    let get = |k: &str| {
        env.iter()
            .rev()
            .find(|&&(n, _)| n == k)
            .map(|&(_, v)| v.to_string())
            .or_else(|| std::env::var(k).ok())
    };
    let cc = get("LEAN_CC").unwrap_or_else(|| slean_ir::leanc::host_cc(&get));
    let ar = get("LEAN_AR")
        .or_else(|| get("AR"))
        .unwrap_or_else(|| "ar".to_string());
    (cc, ar)
}

/// Stock Lake's output `s` for slean's toolchain `tc`, which bundles no C compiler, as with the
/// host's C compiler `cc` and archiver `ar`, which slean's Lake runs (DIFFERENCES.md, "No bundled C
/// compiler on Linux and macOS"): stock Lake assumes the compiler its releases bundle, `tc/bin/clang`
/// (`customCc := false`, an empty `LEAN_CC`) with that clang's own flags (`--sysroot tc -nostdinc
/// -isystem tc/include/clang`), and `tc/bin/llvm-ar`.
fn with_hosts_c_toolchain(s: &str, tc: &Path, cc: &str, ar: &str) -> String {
    let tc = tc.to_string_lossy();
    let include = format!("{tc}/include/clang");
    let flags = [
        "--sysroot",
        tc.as_ref(),
        "-nostdinc",
        "-isystem",
        include.as_str(),
    ];
    // The flags as a command line's words, and as a list's quoted items (Lean's `repr`, JSON),
    // with whatever comma and white space are between and before them.
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(i) = rest.find("--sysroot") {
        let (quoted, start) = if rest[..i].ends_with('"') {
            (true, i - 1)
        } else {
            (false, i)
        };
        let mut j = start;
        let mut all = true;
        for f in flags {
            let after = rest[j..].trim_start_matches(|c: char| c == ',' || c.is_whitespace());
            let word = if quoted {
                format!("\"{f}\"")
            } else {
                f.to_string()
            };
            match after.strip_prefix(word.as_str()) {
                Some(r) => j = rest.len() - r.len(),
                None => {
                    all = false;
                    break;
                }
            }
        }
        if !all {
            out.push_str(&rest[..i + "--sysroot".len()]);
            rest = &rest[i + "--sysroot".len()..];
            continue;
        }
        // with the separator before the first flag (a list's comma, a command line's space), or
        // after the last when they head a list
        let before = rest[..start].trim_end_matches(|c: char| c.is_whitespace());
        out.push_str(match before.strip_suffix(',') {
            Some(b) if quoted => b,
            _ => before,
        });
        rest = &rest[j..];
        if quoted && !before.ends_with(',') {
            rest = rest.trim_start_matches(|c: char| c == ',' || c.is_whitespace());
        }
    }
    out.push_str(rest);
    let out = out
        .replace(&format!("{tc}/bin/clang"), cc)
        .replace(&format!("{tc}/bin/llvm-ar"), ar)
        .replace("customCc := false", "customCc := true")
        .replace("\"customCc\": false", "\"customCc\": true")
        .replace("\"customCc\":false", "\"customCc\":true");
    // An empty `LEAN_CC` (stock Lake's for its bundled compiler) as a line of `lake env` or a word
    // of a traced command's environment.
    let mut with_cc = String::with_capacity(out.len());
    let mut rest = out.as_str();
    while let Some(i) = rest.find("LEAN_CC=") {
        let end = i + "LEAN_CC=".len();
        let word_start = i == 0 || rest[..i].ends_with(char::is_whitespace);
        let empty = rest[end..].is_empty() || rest[end..].starts_with(char::is_whitespace);
        with_cc.push_str(&rest[..end]);
        if word_start && empty {
            with_cc.push_str(cc);
        }
        rest = &rest[end..];
    }
    with_cc.push_str(rest);
    with_cc
}

/// A native outcome as stock Lake would name its module artifacts: slean's native build keeps a
/// module as its `.slean` file where Lake keeps `.olean` files (spec 017 FR45), so setups and
/// queries name `X.slean` where stock Lake's name `X.olean`.
fn olean_named(o: Outcome) -> Outcome {
    Outcome {
        code: o.code,
        out: o.out.replace(".slean\"", ".olean\""),
        err: o.err.replace(".slean\"", ".olean\""),
    }
}

/// An outcome of `lake self-check` without the link flags of the Lean installation it prints
/// (`linkStaticFlags`, `linkSharedFlags`, `ccLinkStaticFlags`, `ccLinkSharedFlags`): slean's
/// toolchain links its own runtime libraries where stock Lean's links `leancpp`, `Lean`, `Lake`,
/// GMP and libuv (DIFFERENCES.md, "Rust runtime libraries").
fn without_link_flags(o: Outcome) -> Outcome {
    let cut = |s: &str| -> String {
        let mut out = Vec::new();
        let mut depth = 0i32;
        for l in s.lines() {
            let t = l.trim_start();
            if depth == 0
                && [
                    "linkStaticFlags",
                    "linkSharedFlags",
                    "ccLinkStaticFlags",
                    "ccLinkSharedFlags",
                ]
                .iter()
                .any(|f| t.starts_with(&format!("{f} := ")) || t.starts_with(&format!("\"{f}\":")))
            {
                depth = l.matches('[').count() as i32 - l.matches(']').count() as i32;
                continue;
            }
            if depth > 0 {
                depth += l.matches('[').count() as i32 - l.matches(']').count() as i32;
                continue;
            }
            out.push(l);
        }
        out.join("\n")
    };
    Outcome {
        code: o.code,
        out: cut(&o.out),
        err: cut(&o.err),
    }
}

/// Stock Lake's output `s` with its toolchain `stock` (as given and canonical) named as slean's,
/// `slean`: the paths into a toolchain that the two outputs share otherwise.
fn as_slean_toolchain(s: &str, stock: &Path, slean: &Path) -> String {
    with_name(s, stock, &slean.to_string_lossy())
}

/// The text `s` with `name` for the path `dir`, in each form that a program may have for it: as given and as the system says it. On Windows it's one path with a large letter for the drive
/// and with a small one, and a program says the one or the other: a path that comes in its place keeps the letter as it was.
fn with_name(s: &str, dir: &Path, name: &str) -> String {
    let mut all = vec![dir.to_path_buf()];
    if let Ok(c) = std::fs::canonicalize(dir) {
        all.push(c);
    }
    let is_small = if cfg!(windows) {
        &[false, true][..]
    } else {
        &[false]
    };
    let mut forms: Vec<(String, String)> = Vec::new();
    for dir in &all {
        let dir = dir.to_string_lossy();
        forms.extend(
            is_small
                .iter()
                .map(|&small| (with_drive(&dir, small), with_drive(name, small))),
        );
    }
    // The longest first, so that a canonical path containing the given one is replaced whole.
    forms.sort_by_key(|(dir, _)| std::cmp::Reverse(dir.len()));
    let mut s = s.to_string();
    for (dir, name) in forms
        .iter()
        .filter(|(dir, name)| !dir.is_empty() && dir != name)
    {
        s = s.replace(dir, name);
    }
    s
}

/// The path `p` as Windows' programs write it, with a small letter for its drive or a large one; what has no drive, as it is. (The system's own form of a path begins with `\\\\?\\`, which no
/// tool says.)
fn with_drive(p: &str, small: bool) -> String {
    let own = p.strip_prefix(r"\\?\").unwrap_or(p);
    let is_a_drive =
        own.as_bytes().first().is_some_and(u8::is_ascii_alphabetic) && own[1..].starts_with(':');
    if !cfg!(windows) || !is_a_drive {
        return p.to_string();
    }
    let (drive, rest) = own.split_at(1);
    let drive = if small {
        drive.to_lowercase()
    } else {
        drive.to_uppercase()
    };
    drive + &rest.replace('/', r"\")
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    if let Some(d) = path.parent() {
        std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
    }
    std::fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

/// Copies the directory tree `from` into `to` (created), files with their permissions.
fn copy_tree_into(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("{}: {e}", to.display()))?;
    for e in std::fs::read_dir(from).map_err(|e| format!("{}: {e}", from.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let (src, dst) = (e.path(), to.join(e.file_name()));
        if src.is_dir() {
            copy_tree_into(&src, &dst)?;
        } else {
            std::fs::copy(&src, &dst).map_err(|e| format!("{}: {e}", src.display()))?;
        }
    }
    Ok(())
}

/// Each file under `dir` (none when it is missing), as `<label>/<relative path>` and its bytes,
/// sorted.
fn tree_files(dir: &Path, label: &str) -> Result<Vec<(String, Vec<u8>)>, String> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let path = e.path();
            if path.is_dir() {
                stack.push(path);
            } else {
                let rel = path
                    .strip_prefix(dir)
                    .unwrap_or(&path)
                    .to_string_lossy()
                    .into_owned();
                let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                out.push((format!("{label}/{rel}"), bytes));
            }
        }
    }
    out.sort();
    Ok(out)
}

/// The workspace: `foo`, requiring `bar` by path.
fn fixture(root: &Path) -> Result<PathBuf, String> {
    let toolchain = crate::util::TOOLCHAIN_FILE;
    let bar = root.join("bar");
    write(&bar.join("lean-toolchain"), toolchain)?;
    write(
        &bar.join("lakefile.toml"),
        "name = \"bar\"\nversion = \"0.2.0\"\n\n[[lean_lib]]\nname = \"Bar\"\n",
    )?;
    write(
        &bar.join("Bar.lean"),
        "module\n\npublic def Bar.x : Nat := 41\n",
    )?;
    let ws = root.join("foo");
    write(&ws.join("lean-toolchain"), toolchain)?;
    write(
        &ws.join("lakefile.toml"),
        "name = \"foo\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Foo\"]\n\n[[require]]\nname = \"bar\"\npath = \"../bar\"\n\n[[lean_lib]]\nname = \"Foo\"\nglobs = [\"Foo.*\"]\n",
    )?;
    write(
        &ws.join("Foo.lean"),
        "module\n\npublic import Foo.Basic\npublic import Bar\n\npublic def z := Bar.x + 1\n",
    )?;
    write(
        &ws.join("Foo/Basic.lean"),
        "module\n\npublic def hello := \"world\"\ntheorem t : 1 + 1 = 2 := rfl\nprivate def secret := 7\n",
    )?;
    write(
        &ws.join("Foo/Legacy.lean"),
        "import Foo.Basic\n\ndef legacy := hello\n#eval legacy\n",
    )?;
    write(
        &ws.join("Foo/Meta.lean"),
        "module\n\nmeta import Foo.Basic\nimport all Foo.Basic\n\ndef y := secret + 2\n#eval y\n",
    )?;
    Ok(ws)
}

/// The files under `dir` with extension `ext`.
fn files_with(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            files_with(&p, ext, out);
        } else if p.extension().is_some_and(|x| x == ext) {
            out.push(p);
        }
    }
}

/// Each module's trace under `dir` (a `.trace` file in a `lib/lean`, or a record a pack holds,
/// spec 031 FR117), with its text, by path.
fn trace_texts(dir: &Path) -> Result<std::collections::BTreeMap<PathBuf, String>, String> {
    let mut files = Vec::new();
    files_with(dir, "trace", &mut files);
    files.retain(|f| f.to_string_lossy().contains("/lib/lean/"));
    let mut out = std::collections::BTreeMap::new();
    for f in files {
        let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
        out.insert(f, text);
    }
    for (p, r) in slean_pack::lake_traces::records_under(dir) {
        if p.extension().is_some_and(|x| x == "trace") {
            out.insert(p, String::from_utf8_lossy(&r.data).into_owned());
        }
    }
    Ok(out)
}

/// Each module's trace ([`trace_texts`], by path relative to `dir`): its depHash and the part
/// hashes of its outputs descriptor, but its C's (spec 017 FR63: a native build writes none).
fn traces(dir: &Path) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    for (f, text) in trace_texts(dir)? {
        let v: serde_json::Value =
            serde_json::from_str(&text).map_err(|e| format!("{}: {e}", f.display()))?;
        let mut o = v.get("outputs").cloned().unwrap_or_default();
        if let Some(o) = o.as_object_mut() {
            o.remove("c");
        }
        let rel = f.strip_prefix(dir).unwrap_or(&f).display().to_string();
        out.push((rel, format!("{} {}", v["depHash"], o)));
    }
    Ok(out)
}

/// What a build reports that must match: its exit code, and its output's lines with the fixture's
/// workspace's directory as `<ws>`, job numbers and durations cut, sorted (independent jobs finish in any
/// order).
fn comparable(o: &Outcome, ws: &Path) -> (i32, Vec<String>) {
    // The fixture's directory (the workspace's and its dependency's parent).
    let ws = ws.parent().unwrap_or(ws).to_string_lossy();
    let mut lines: Vec<String> = format!("{}{}", o.out, o.err)
        .replace(ws.as_ref(), "<ws>")
        .lines()
        .map(|l| {
            let l = match l.rfind(" (") {
                Some(i) if l.ends_with(')') && l[i + 2..l.len() - 1].ends_with('s') => &l[..i],
                _ => l,
            };
            without_job_number(l)
        })
        .collect();
    lines.sort();
    (o.code, lines)
}

/// A monitor line `l` without its job's `[k/N]`: Lake numbers jobs as they finish.
fn without_job_number(l: &str) -> String {
    match (l.find('['), l.find('/'), l.find(']')) {
        (Some(a), Some(s), Some(b))
            if a < s && s < b && l[a + 1..s].bytes().all(|c| c.is_ascii_digit()) =>
        {
            format!("{}[_{}", &l[..a], &l[s..])
        }
        _ => l.to_string(),
    }
}

/// An outcome as [`without_durations`] gives it, its jobs' finishing order aside (their numbers
/// and the order of their lines), as [`comparable`] compares builds.
fn finishing_order_aside(o: &(i32, String, String)) -> (i32, Vec<String>) {
    let mut lines: Vec<String> =
        o.1.lines()
            .chain(o.2.lines())
            .map(without_job_number)
            .collect();
    lines.sort();
    (o.0, lines)
}

/// [`comparable`]'s lines with each job's total blanked too (`[_/_]`): Lake's monitor prints a
/// job that finishes early with the total registered so far (`✔ [0/3] Ran root:extraDep` in a
/// build of 8 jobs), slean's native report knows it from the start; the last line still compares
/// the totals (`Build completed successfully (8 jobs).`).
fn without_totals((code, lines): (i32, Vec<String>)) -> (i32, Vec<String>) {
    let mut lines: Vec<String> = lines
        .into_iter()
        .map(|l| match (l.find("[_/"), l.find(']')) {
            (Some(a), Some(b)) if a + 3 < b && l[a + 3..b].bytes().all(|c| c.is_ascii_digit()) => {
                format!("{}[_/_]{}", &l[..a], &l[b + 1..])
            }
            _ => l,
        })
        .collect();
    lines.sort();
    (code, lines)
}

fn count(o: &Outcome, word: &str) -> usize {
    o.out
        .lines()
        .chain(o.err.lines())
        .filter(|l| l.contains(word))
        .count()
}

/// Step 1 of [`run`].
fn step_1(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_ws = &check.native_ws;
    let olean_ws = &check.olean_ws;
    let native_env = check.native_env();
    let olean_env = check.olean_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 1. The first builds.
    let n1 = run_in(&native_ws, &lake, &["build"], &native_env)?;
    let o1 = run_in(&olean_ws, &lake, &["build"], &olean_env)?;
    step(
        1,
        "first build: as with .olean files",
        n1.code == 0 && comparable(&n1, &native_ws) == comparable(&o1, &olean_ws),
        format!(
            "native:\n{}{}\n.olean:\n{}{}",
            n1.out, n1.err, o1.out, o1.err
        ),
    );
    let (mut sleans, mut oleans, mut cs) = (Vec::new(), Vec::new(), Vec::new());
    for dir in [native_ws.join(".lake"), scratch.join("native/bar/.lake")] {
        files_with(&dir, "slean", &mut sleans);
        files_with(&dir, "olean", &mut oleans);
        files_with(&dir, "c", &mut cs);
    }
    // spec 017 FR63: and no module's C, which no target of a library build compiles.
    step(
        2,
        "native: each module its own .slean, no .olean, no .c",
        sleans.len() == 5 && oleans.is_empty() && cs.is_empty(),
        format!(".slean: {sleans:?}\n.olean: {oleans:?}\n.c: {cs:?}"),
    );
    Ok(())
}

/// Step 3 of [`run`].
fn step_3(check: &Check) -> Result<(), String> {
    let native_ws = &check.native_ws;
    let olean_ws = &check.olean_ws;
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 3. The same traces as an `.olean` build's: Lake's.
    let (nt, ot) = (
        traces(&native_ws.join(".lake"))?,
        traces(&olean_ws.join(".lake"))?,
    );
    step(
        3,
        "traces: Lake's, as an .olean build's",
        nt == ot && !nt.is_empty(),
        format!("native: {nt:#?}\n.olean: {ot:#?}"),
    );
    Ok(())
}

/// Step 4 of [`run`].
fn step_4(check: &Check) -> Result<(), String> {
    let lake = &check.lake;
    let native_ws = &check.native_ws;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 4. A no-op build replays everything.
    let n2 = run_in(&native_ws, &lake, &["build"], &native_env)?;
    step(
        4,
        "no-op: nothing built",
        n2.code == 0 && count(&n2, "Built") == 0,
        format!("{}{}", n2.out, n2.err),
    );
    Ok(())
}

/// Step 5 of [`run`].
fn step_5(check: &Check) -> Result<(), String> {
    let lake = &check.lake;
    let native_ws = &check.native_ws;
    let olean_ws = &check.olean_ws;
    let native_env = check.native_env();
    let olean_env = check.olean_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 5. A proof-only edit: the public part is unchanged. (Modules held natively that asked for nothing that's another stay, spec 043 FR34: they're replayed
    // where stock Lake builds them, or not named at all where they say nothing.)
    let edit = "module\n\npublic def hello := \"world\"\ntheorem t : 1 + 1 = 2 := by decide\nprivate def secret := 7\n";
    write(&native_ws.join("Foo/Basic.lean"), edit)?;
    write(&olean_ws.join("Foo/Basic.lean"), edit)?;
    let n3 = run_in(&native_ws, &lake, &["build"], &native_env)?;
    let o3 = run_in(&olean_ws, &lake, &["build"], &olean_env)?;
    let (its, theirs) = (comparable(&n3, &native_ws), comparable(&o3, &olean_ws));
    let is_edited = |l: &String| l.contains(" Built Foo.Basic");
    let says = |all: &[String]| -> Vec<String> {
        let stays = |l: &String| l.replace(" Replayed ", " Built ");
        let mut said: Vec<String> = all.iter().map(stays).collect();
        said.sort();
        said
    };
    let (mut left, mut has_all) = (says(&theirs.1), true);
    for l in says(&its.1) {
        match left.iter().position(|t| *t == l) {
            Some(at) => _ = left.remove(at),
            None => has_all = false,
        }
    }
    step(
        5,
        "proof-only edit: rebuilds at most what .olean's rebuilds, and says the same else",
        n3.code == 0
            && its.0 == theirs.0
            && its.1.iter().any(is_edited)
            && has_all
            && left
                .iter()
                .all(|l| l.starts_with('✔') && l.contains(" Built ")),
        format!(
            "native:\n{}{}\n.olean:\n{}{}",
            n3.out, n3.err, o3.out, o3.err
        ),
    );
    Ok(())
}

/// Step 6 of [`run`].
fn step_6(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let sysroot = &check.sysroot;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 6. SLEAN_PACK=0 overrides the native default.
    let compat_ws = fixture(&scratch.join("compat"))?;
    check.update(&compat_ws)?;
    let c1 = run_in(
        &compat_ws,
        &lake,
        &["build"],
        &[("SLEAN_PACK", "0"), ("LEAN_SYSROOT", sysroot.as_str())],
    )?;
    let (mut cs, mut co) = (Vec::new(), Vec::new());
    files_with(&compat_ws.join(".lake"), "slean", &mut cs);
    files_with(&compat_ws.join(".lake"), "olean", &mut co);
    // ... and so does `lake build --olean`.
    let flag_ws = fixture(&scratch.join("flag"))?;
    check.update(&flag_ws)?;
    let f1 = run_in(&flag_ws, &lake, &["build", "--olean"], &native_env)?;
    let (mut fs, mut fo) = (Vec::new(), Vec::new());
    files_with(&flag_ws.join(".lake"), "slean", &mut fs);
    files_with(&flag_ws.join(".lake"), "olean", &mut fo);
    // ... and `lake --olean build`, but not an `--olean` that's an argument of the program that `lake exe` runs: that program has it, and nothing is
    // built again in the other form for it (GitHub #62).
    let program_ws = scratch.join("program");
    write(
        &program_ws.join("lean-toolchain"),
        crate::util::TOOLCHAIN_FILE,
    )?;
    write(
        &program_ws.join("lakefile.toml"),
        "name = \"p\"\n\n[[lean_exe]]\nname = \"says\"\nroot = \"Main\"\n",
    )?;
    write(
        &program_ws.join("Main.lean"),
        "def main (args : List String) : IO Unit := IO.println s!\"{args}\"\n",
    )?;
    let p1 = run_in(
        &program_ws,
        &lake,
        &["exe", "says", "a", "--olean", "--no-cdn"],
        &native_env,
    )?;
    let (mut ps, mut po) = (Vec::new(), Vec::new());
    files_with(&program_ws.join(".lake"), "slean", &mut ps);
    files_with(&program_ws.join(".lake"), "olean", &mut po);
    let p2 = run_in(
        &program_ws,
        &lake,
        &["--olean", "exe", "says", "b"],
        &native_env,
    )?;
    let mut po2 = Vec::new();
    files_with(&program_ws.join(".lake"), "olean", &mut po2);
    step(
        6,
        "SLEAN_PACK=0, --olean: .olean files",
        c1.code == 0
            && cs.is_empty()
            && co.len() == 4
            && f1.code == 0
            && fs.is_empty()
            && fo.len() == 4
            && p1.code == 0
            && p1.out.trim() == "[a, --olean, --no-cdn]"
            && ps.len() == 1
            && po.is_empty()
            && p2.code == 0
            && p2.out.trim() == "[b]"
            && po2.len() == 1,
        format!(
            "SLEAN_PACK=0:\n{}{}\n.slean: {cs:?}\n.olean: {co:?}\n--olean:\n{}{}\n.slean: {fs:?}\n.olean: {fo:?}\nexe says a --olean --no-cdn:\n{}{}\n.slean: {ps:?}\n.olean: {po:?}\n--olean exe says b:\n{}{}\n.olean: {po2:?}",
            c1.out, c1.err, f1.out, f1.err, p1.out, p1.err, p2.out, p2.err
        ),
    );
    Ok(())
}

/// Steps 7, 8, 9 of [`run`].
fn steps_from_7(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let olean_env = check.olean_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 7. Lake's own build (a workspace whose path dependency has no manifest goes to it), natively.
    let lake_ws = fixture(&scratch.join("lake-native"))?;
    let lake_olean_ws = fixture(&scratch.join("lake-olean"))?;
    let l1 = run_in(&lake_ws, &lake, &["build"], &native_env)?;
    let l2 = run_in(&lake_olean_ws, &lake, &["build"], &olean_env)?;
    let (mut ls, mut lo) = (Vec::new(), Vec::new());
    for dir in [lake_ws.join(".lake"), scratch.join("lake-native/bar/.lake")] {
        files_with(&dir, "slean", &mut ls);
        files_with(&dir, "olean", &mut lo);
    }
    let same_traces = traces(&lake_ws.join(".lake"))? == traces(&lake_olean_ws.join(".lake"))?;
    step(
        7,
        "Lake's own build: .slean files, as with .olean",
        l1.code == 0
            && comparable(&l1, &lake_ws) == comparable(&l2, &lake_olean_ws)
            && ls.len() == 5
            && lo.is_empty()
            && same_traces,
        format!(
            "native:\n{}{}\n.olean:\n{}{}\n.slean: {ls:?}\n.olean: {lo:?}\nsame traces: {same_traces}",
            l1.out, l1.err, l2.out, l2.err
        ),
    );
    // 8. ... and its no-op, and `--no-build`, find them built.
    let l3 = run_in(&lake_ws, &lake, &["build"], &native_env)?;
    let l4 = run_in(&lake_ws, &lake, &["build", "--no-build"], &native_env)?;
    step(
        8,
        "Lake's own build: no-op and --no-build",
        l3.code == 0 && count(&l3, "Built") == 0 && l4.code == 0,
        format!(
            "no-op:\n{}{}\n--no-build:\n{}{}",
            l3.out, l3.err, l4.out, l4.err
        ),
    );
    // 9. A module's artifact archive (`:ltar`), and the module built again without its `.slean`.
    let l5 = run_in(&lake_ws, &lake, &["build", "+Foo.Basic:ltar"], &native_env)?;
    let ltar = lake_ws.join(".lake/build/ir/Foo/Basic.ltar");
    let own = lake_ws.join(".lake/build/lib/lean/Foo/Basic.slean");
    let packed = l5.code == 0 && ltar.is_file();
    let _ = std::fs::remove_file(&own);
    let l6 = run_in(&lake_ws, &lake, &["build"], &native_env)?;
    let restored = l6.code == 0 && own.is_file();
    step(
        9,
        "an archive (:ltar), and its module built again without its .slean",
        packed && restored,
        format!(
            "pack (archive {}):\n{}{}\nrestore (.slean {}):\n{}{}",
            ltar.is_file(),
            l5.out,
            l5.err,
            own.is_file(),
            l6.out,
            l6.err
        ),
    );
    Ok(())
}

/// Step 10 of [`run`].
fn step_10(check: &Check) -> Result<(), String> {
    let lake = &check.lake;
    let native_ws = &check.native_ws;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 10. A trace in Lake's old format (the dependency hash alone, a number) is accepted with
    // `--no-build`: the module's part hashes come from its `.slean` (Lake's tests/lake/tests/trace;
    // decoding them inside a build job had deadlocked).
    let traces = trace_texts(&native_ws.join(".lake/build/lib/lean"))?;
    let numeric = traces.iter().all(|(t, text)| {
        let hash = text
            .split("\"depHash\":")
            .nth(1)
            .and_then(|r| r.trim_start().strip_prefix('"'))
            .and_then(|r| r.split('"').next())
            .and_then(|h| u64::from_str_radix(h, 16).ok());
        // spec 031 FR117: a record its module's pack holds is rewritten there.
        hash.is_some_and(|h| {
            let text = format!("{h}\n");
            slean_pack::lake_traces::put(t, text.as_bytes()) || std::fs::write(t, text).is_ok()
        })
    });
    let t1 = run_in(&native_ws, &lake, &["build", "--no-build"], &native_env)?;
    step(
        10,
        "traces in Lake's old format: --no-build",
        !traces.is_empty() && numeric && t1.code == 0,
        format!(
            "{} traces rewritten: {numeric}\n{}{}",
            traces.len(),
            t1.out,
            t1.err
        ),
    );
    Ok(())
}

/// Step 11 of [`run`].
fn step_11(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let olean_env = check.olean_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 11. Postponed code generation (`compiler.postponeCompile`): a module's IR is `leanir`'s files
    // beside its `.slean`, from which an importer's `leanir` reads it (Lake's
    // tests/lake/tests/moduleCodegen).
    let pc_ws = scratch.join("postponed");
    let write = |rel: &str, text: &str| -> Result<(), String> {
        let f = pc_ws.join(rel);
        std::fs::create_dir_all(f.parent().unwrap_or(&pc_ws)).map_err(|e| e.to_string())?;
        std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
    };
    write(
        "lakefile.toml",
        "name = \"pc\"\n\n[leanOptions]\nexperimental.module = true\ncompiler.postponeCompile = true\n\n[[lean_lib]]\nname = \"Pc\"\n",
    )?;
    write(
        "Pc/A.lean",
        "module\n\npublic def twice (n : Nat) : Nat := n + n\n",
    )?;
    write(
        "Pc/B.lean",
        "module\n\nimport Pc.A\n\npublic def viaImport (n : Nat) : Nat := twice n\n",
    )?;
    let pu = run_in(&pc_ws, &lake, &["update"], &olean_env)?;
    let p1 = run_in(&pc_ws, &lake, &["build", "Pc.B:c"], &native_env)?;
    let lib = pc_ws.join(".lake/build/lib/lean/Pc");
    let laid_out = lib.join("A.slean").is_file()
        && !lib.join("A.olean").exists()
        && ["A.ir.sig", "A.ir"].map(|f| holds_code(&lib.join(f))) == [true; 2];
    step(
        11,
        "postponed codegen: IR files beside the .slean",
        pu.code == 0 && p1.code == 0 && laid_out,
        format!(
            "update:\n{}{}\nbuild (A.slean, A.ir.sig, A.ir and no A.olean: {laid_out}):\n{}{}",
            pu.out, pu.err, p1.out, p1.err
        ),
    );
    Ok(())
}

/// Step 12 of [`run`].
fn step_12(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 12. An importer is built again when its import's public part changes, and the executable
    // linked from it runs the new code (Lake's tests/lake/tests/rebuild, through Lake's own build:
    // the workspace has an executable). Right after a module's build its trace on disk is the
    // previous build's, which must not give the new `.slean`'s part hashes.
    let rb_ws = scratch.join("rebuild");
    let rb_write = |rel: &str, text: &str| -> Result<(), String> {
        let f = rb_ws.join(rel);
        std::fs::create_dir_all(f.parent().unwrap_or(&rb_ws)).map_err(|e| e.to_string())?;
        std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
    };
    rb_write(
        "lakefile.toml",
        "name = \"foo\"\ndefaultTargets = [\"foo\"]\n\n[[lean_lib]]\nname = \"Foo\"\n\n[[lean_exe]]\nname = \"foo\"\nroot = \"Main\"\n",
    )?;
    rb_write("Foo/Test.lean", "def a := \"a\"\n")?;
    rb_write("Foo.lean", "import Foo.Test def hello := a\n")?;
    rb_write(
        "Main.lean",
        "import Foo\n\ndef main : IO Unit :=\n  IO.println s!\"Hello, {hello}!\"\n",
    )?;
    let exe = rb_ws.join(".lake/build/bin/foo");
    let run_exe = || -> String {
        Command::new(&exe)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .unwrap_or_default()
    };
    let r1 = run_in(&rb_ws, &lake, &["build"], &native_env)?;
    let first = run_exe();
    rb_write("Foo/Test.lean", "def b := \"b\"\n")?;
    rb_write("Foo.lean", "import Foo.Test def hello := b\n")?;
    let r2 = run_in(&rb_ws, &lake, &["build", "Foo"], &native_env)?;
    let r3 = run_in(&rb_ws, &lake, &["build"], &native_env)?;
    let second = run_exe();
    let native = rb_ws.join(".lake/build/lib/lean/Foo.slean").is_file()
        && !rb_ws.join(".lake/build/lib/lean/Foo.olean").exists();
    step(
        12,
        "an import's public change rebuilds its importer",
        r1.code == 0
            && r2.code == 0
            && r3.code == 0
            && native
            && first == "Hello, a!"
            && second == "Hello, b!",
        format!(
            "runs: {first:?} then {second:?} (native: {native})\nfirst build:\n{}{}\nlake build Foo:\n{}{}\nlake build:\n{}{}",
            r1.out, r1.err, r2.out, r2.err, r3.out, r3.err
        ),
    );
    Ok(())
}

/// Step 13 of [`run`].
fn step_13(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 13. A module whose name has a component Lean escapes (`Num.«3d»`, a leading digit) is held in
    // its own `.slean` under its name's components (`Num.3d`), as importers look it up
    // (formal-conjectures' `FormalConjecturesForMathlib.Geometry.«3d»`).
    let dg_ws = scratch.join("digit");
    let dg_write = |rel: &str, text: &str| -> Result<(), String> {
        let f = dg_ws.join(rel);
        std::fs::create_dir_all(f.parent().unwrap_or(&dg_ws)).map_err(|e| e.to_string())?;
        std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
    };
    dg_write(
        "lakefile.toml",
        "name = \"num\"\ndefaultTargets = [\"Num\"]\n\n[[lean_lib]]\nname = \"Num\"\n",
    )?;
    dg_write("Num/3d.lean", "def three : Nat := 3\n")?;
    dg_write("Num.lean", "import Num.«3d»\n#eval three\n")?;
    let d1 = run_in(&dg_ws, &lake, &["build"], &native_env)?;
    let d2 = run_in(&dg_ws, &lake, &["build"], &native_env)?;
    let held = dg_ws.join(".lake/build/lib/lean/Num/3d.slean").is_file();
    step(
        13,
        "a module named with an escaped component (Num.«3d»)",
        d1.code == 0 && held && d2.code == 0 && count(&d2, "Built") == 0,
        format!(
            "first build (Num/3d.slean: {held}):\n{}{}\nno-op:\n{}{}",
            d1.out, d1.err, d2.out, d2.err
        ),
    );
    Ok(())
}

/// Step 15 of [`run`].
fn step_15(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 15. A rebuild that fails leaves no `.slean` of the module, but for one that holds nothing (Lake leaves no `.olean`: it clears
    // a module's outputs before its `lean` runs; slean-lake's own build once kept phase 1's,
    // tests/pkg/ver_clash). Native only: stock Lake writes no `.slean`.
    for (k, (what, env)) in [("native", native_env.to_vec())].into_iter().enumerate() {
        let fl_ws = scratch.join(format!("fail-{k}"));
        let fl_write = |rel: &str, text: &str| -> Result<(), String> {
            let f = fl_ws.join(rel);
            std::fs::create_dir_all(f.parent().unwrap_or(&fl_ws)).map_err(|e| e.to_string())?;
            std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
        };
        fl_write(
            "lakefile.toml",
            "name = \"fail\"\ndefaultTargets = [\"Fail\"]\n\n[[lean_lib]]\nname = \"Fail\"\n",
        )?;
        fl_write("Fail.lean", "def x : Nat := 1\n")?;
        let f1 = run_in(&fl_ws, &lake, &["build"], &env)?;
        let held = fl_ws.join(".lake/build/lib/lean/Fail.slean");
        let first = held.is_file();
        fl_write("Fail.lean", "def x : Nat := \"no\"\n")?;
        let f2 = run_in(&fl_ws, &lake, &["build"], &env)?;
        let olean = fl_ws.join(".lake/build/lib/lean/Fail.olean");
        let is_left = std::fs::read(&held).is_ok_and(|left| !left.is_empty());
        step(
            15,
            &format!("a failing rebuild leaves no .slean ({what})"),
            f1.code == 0 && first && f2.code != 0 && !is_left && !olean.exists(),
            format!(
                "first build exit {} (Fail.slean: {first}); failing rebuild exit {} (Fail.slean left: {}, Fail.olean: {}):\n{}{}",
                f1.code,
                f2.code,
                is_left,
                olean.exists(),
                f2.out,
                f2.err
            ),
        );
    }
    Ok(())
}

/// Steps 16, 18 of [`run`].
fn steps_from_16(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 16. A build where a module fails: its report starts with `fetchImportInfo`'s module-system
    // warnings, and a module importing it is shown as run with its own (real-closed-field), as
    // Lake's own build reports them (the trace lines aside).
    let fw = scratch.join("fw");
    let fw_write = |rel: &str, text: &str| -> Result<(), String> {
        let f = fw.join(rel);
        std::fs::create_dir_all(f.parent().unwrap_or(&fw)).map_err(|e| e.to_string())?;
        std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
    };
    fw_write(
        "msys/lakefile.toml",
        "name = \"msys\"\nrequiresModuleSystem = true\n\n[[lean_lib]]\nname = \"Msys\"\n",
    )?;
    fw_write("msys/Msys/A.lean", "module\npublic def a : Nat := 1\n")?;
    fw_write(
        "root/lakefile.toml",
        "name = \"fw\"\ndefaultTargets = [\"Fw\"]\n\n[[require]]\nname = \"msys\"\npath = \"../msys\"\n\n[[lean_lib]]\nname = \"Fw\"\n",
    )?;
    fw_write(
        "root/Fw/Bad.lean",
        "import Msys.A\ndef bad : Nat := \"no\"\n",
    )?;
    fw_write(
        "root/Fw/Next.lean",
        "import Fw.Bad\nimport Msys.A\ndef next : Nat := a\n",
    )?;
    fw_write("root/Fw.lean", "import Fw.Next\n")?;
    let fw_root = fw.join("root");
    run_in(&fw_root, &lake, &["update"], &native_env)?;
    let shown = |o: &Outcome| -> (i32, Vec<String>) {
        let (code, lines) = comparable(o, &fw_root);
        let lines = lines
            .into_iter()
            .filter(|l| !l.starts_with("trace:") && !l.starts_with("info:"))
            .collect();
        (code, lines)
    };
    let clean = || {
        let _ = std::fs::remove_dir_all(fw_root.join(".lake/build"));
        let _ = std::fs::remove_dir_all(fw.join("msys/.lake/build"));
    };
    clean();
    let lake_own = run_in(&fw_root, &lake, &["build"], &[native_env[0], REFERENCE])?;
    clean();
    let native = run_in(&fw_root, &lake, &["build"], &native_env)?;
    let (want, got) = (shown(&lake_own), shown(&native));
    let ran_next = got
        .1
        .iter()
        .any(|l| l.starts_with("⚠ [_/") && l.ends_with("] Ran Fw.Next"));
    step(
        16,
        "a failed module's dependents' warnings, as Lake's own build",
        want == got && want.0 != 0 && ran_next,
        format!(
            "Lake's own build (exit {}):\n{}\nnative (exit {}):\n{}",
            want.0,
            want.1.join("\n"),
            got.0,
            got.1.join("\n")
        ),
    );
    // 18. Lake's ANSI mode (`--ansi`, as on a terminal) natively (spec 031 FR11): the same
    // reports as Lake's own build in that mode, colored, only jobs with output, the spinner line
    // cleared before each (compared as a terminal shows them: each line's text after its last
    // carriage return, the clear-line sequence and leftover spinner lines dropped).
    clean();
    let own = run_in(
        &fw_root,
        &lake,
        &["build", "--ansi"],
        &[native_env[0], REFERENCE],
    )?;
    clean();
    let native = run_in(&fw_root, &lake, &["build", "--ansi"], &[native_env[0]])?;
    let on_terminal = |o: &Outcome| -> (i32, Vec<String>) {
        let shown = |s: &str| -> String {
            s.lines()
                .map(|l| l.rsplit('\r').next().unwrap_or("").replace("\x1b[2K", ""))
                .filter(|l| {
                    !l.is_empty()
                        && !['⣾', '⣷', '⣯', '⣟', '⡿', '⢿', '⣻', '⣽']
                            .iter()
                            .any(|c| l.starts_with(*c))
                })
                .collect::<Vec<_>>()
                .join("\n")
                + "\n"
        };
        let o = Outcome {
            code: o.code,
            out: shown(&o.out),
            err: shown(&o.err),
        };
        let (code, lines) = comparable(&o, &fw_root);
        let lines = lines
            .into_iter()
            .filter(|l| !l.contains("trace:") && !l.starts_with("info:"))
            .collect();
        (code, lines)
    };
    let (want, got) = (on_terminal(&own), on_terminal(&native));
    let colored = got.1.iter().any(|l| l.contains("\x1b[1;31m✖"));
    step(
        18,
        "lake build --ansi, as stock Lake's build",
        want == got && colored,
        format!(
            "Lake's own build (exit {}):\n{}\nnative (exit {}):\n{}",
            want.0,
            want.1.join("\n"),
            got.0,
            got.1.join("\n")
        ),
    );
    Ok(())
}

/// Step 19 of [`run`].
fn step_19(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 19. Log levels natively (spec 031 FR11): `--wfail`, `--iofail`, `--fail-level` fail the jobs
    // whose logs reach the level (shown whole, with the failing verb, listed, exit 1; a replay
    // fails them again), `--log-level` and `-q` hide lower entries: each as Lake's own build
    // reports it (trace lines aside), and natively.
    let lv = scratch.join("lv");
    let lv_write = |rel: &str, text: &str| -> Result<(), String> {
        let f = lv.join(rel);
        std::fs::create_dir_all(f.parent().unwrap_or(&lv)).map_err(|e| e.to_string())?;
        std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))
    };
    lv_write(
        "msys/lakefile.toml",
        "name = \"msys\"\nrequiresModuleSystem = true\n\n[[lean_lib]]\nname = \"Msys\"\n",
    )?;
    lv_write("msys/Msys/A.lean", "module\npublic def a : Nat := 1\n")?;
    lv_write(
        "root/lakefile.toml",
        "name = \"lv\"\ndefaultTargets = [\"Lv\"]\n\n[[require]]\nname = \"msys\"\npath = \"../msys\"\n\n[[lean_lib]]\nname = \"Lv\"\n",
    )?;
    lv_write(
        "root/Lv/W.lean",
        "import Msys.A\ndef w (x : Nat) : Nat := 1\n#eval 1 + 1\n",
    )?;
    lv_write("root/Lv/P.lean", "def plain (y : Nat) : Nat := 2\n")?;
    lv_write("root/Lv/I.lean", "#eval 2 + 2\n")?;
    lv_write("root/Lv.lean", "import Lv.W\nimport Lv.P\nimport Lv.I\n")?;
    let lv_root = lv.join("root");
    run_in(&lv_root, &lake, &["update"], &native_env)?;
    let lv_clean = || {
        let _ = std::fs::remove_dir_all(lv_root.join(".lake/build"));
        let _ = std::fs::remove_dir_all(lv.join("msys/.lake/build"));
    };
    let without_traces = |o: &Outcome| -> (i32, Vec<String>) {
        let (code, lines) = comparable(o, &lv_root);
        (
            code,
            lines
                .into_iter()
                .filter(|l| !l.starts_with("trace:"))
                .collect(),
        )
    };
    let mut lv_wrong = Vec::new();
    for args in [
        vec!["--wfail"],
        vec!["--iofail"],
        vec!["--fail-level=warning"],
        vec!["--log-level=warning"],
        vec!["-q"],
    ] {
        let mut cmd = vec!["build"];
        cmd.extend(args.iter().copied());
        let mut want = Vec::new();
        lv_clean();
        for _ in 0..2 {
            let o = run_in(&lv_root, &lake, &cmd, &[native_env[0], REFERENCE])?;
            want.push(without_traces(&o));
        }
        lv_clean();
        let mut got = Vec::new();
        for _ in 0..2 {
            let o = run_in(&lv_root, &lake, &cmd, &[native_env[0]])?;
            got.push(without_traces(&o));
        }
        if want != got {
            lv_wrong.push(format!(
                "lake {}:\nstock Lake:\n{:?}\nslean:\n{:?}",
                cmd.join(" "),
                want,
                got
            ));
        }
    }
    step(
        19,
        "log levels (--wfail, --iofail, --fail-level, --log-level, -q), as stock Lake",
        lv_wrong.is_empty(),
        lv_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 20 of [`run`].
fn step_20(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 20. A bare `lake build` where the root package has no default targets: Lake's warning (none
    // with `--allow-empty`), "Nothing to build." (none under `-q`), exit 1 when warnings fail
    // (`--wfail`), natively and as Lake's own build prints it.
    let nt = scratch.join("nodefault");
    std::fs::create_dir_all(nt.join("Foo")).map_err(|e| e.to_string())?;
    std::fs::write(
        nt.join("lakefile.toml"),
        "name = \"nt\"\n\n[[lean_lib]]\nname = \"Foo\"\n",
    )
    .map_err(|e| e.to_string())?;
    std::fs::write(nt.join("Foo.lean"), "def a := 1\n").map_err(|e| e.to_string())?;
    run_in(&nt, &lake, &["update"], &native_env)?;
    let mut nt_wrong = Vec::new();
    for args in [
        vec![],
        vec!["-v"],
        vec!["-q"],
        vec!["--no-build"],
        vec!["--wfail"],
        vec!["--allow-empty"],
    ] {
        let mut cmd = vec!["build"];
        cmd.extend(args.iter().copied());
        let own = run_in(&nt, &lake, &cmd, &[native_env[0], REFERENCE])?;
        let native = run_in(&nt, &lake, &cmd, &[native_env[0]])?;
        if (own.code, &own.out, &own.err) != (native.code, &native.out, &native.err) {
            nt_wrong.push(format!(
                "lake {}: Lake's own build exit {}:\n{}{}\nnative exit {}:\n{}{}",
                cmd.join(" "),
                own.code,
                own.out,
                own.err,
                native.code,
                native.out,
                native.err
            ));
        }
    }
    step(
        20,
        "no default targets: Lake's warning and Nothing to build, natively",
        nt_wrong.is_empty(),
        nt_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 22 of [`run`].
fn step_22(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 22. `-K` and `-R` (spec 031 FR11): a `lakefile.lean` reading `get_config?` is elaborated with
    // them, so its build passes what they select; a `lakefile.toml` reads neither.
    let kr = scratch.join("kopts");
    std::fs::create_dir_all(kr.join("K")).map_err(|e| e.to_string())?;
    std::fs::write(
        kr.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage kopts\n\n@[default_target]\nlean_lib K where\n  moreLeanArgs := if (get_config? flag).isSome then #[\"-DmaxRecDepth=1234\"] else #[]\n",
    )
    .map_err(|e| e.to_string())?;
    std::fs::write(kr.join("K.lean"), "def k := 1\n").map_err(|e| e.to_string())?;
    run_in(&kr, &lake, &["update"], &native_env)?;
    let k1 = run_in(
        &kr,
        &lake,
        &["build", "-v", "-R", "-Kflag=1"],
        &[native_env[0]],
    )?;
    let toml_ws = scratch.join("nodefault");
    let k2 = run_in(
        &toml_ws,
        &lake,
        &["build", "Foo", "-R", "-Kx=y"],
        &[native_env[0]],
    )?;
    step(
        22,
        "-K and -R",
        k1.code == 0
            && format!("{}{}", k1.out, k1.err).contains("-DmaxRecDepth=1234")
            && k2.code == 0,
        format!(
            "lakefile.lean -R -Kflag=1 (exit {}): {}{}\nlakefile.toml -R -Kx=y (exit {}): {}{}",
            k1.code, k1.out, k1.err, k2.code, k2.out, k2.err
        ),
    );
    Ok(())
}

/// Step 24 of [`run`].
fn step_24(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 24. `lake exe` natively (spec 031 FR11): the executable built as Lake's own build builds it
    // (its monitor on standard error, no success summary), then run with the arguments after it
    // verbatim, under Lake's augmented environment, its exit code Lake's; the same cold, as a
    // no-op, and for a lakefile.lean workspace from its recorded description, whose `lake env`
    // runs natively too (FR10).
    let exe_ws = |name: &str, lean: bool| -> Result<PathBuf, String> {
        let d = scratch.join(name);
        let config = if lean {
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL\n\npackage exews\n\nlean_lib Foo\n\n@[default_target]\nlean_exe app where\n  root := `Main\n",
            )
        } else {
            (
                "lakefile.toml",
                "name = \"exews\"\ndefaultTargets = [\"main\"]\n\n[[lean_lib]]\nname = \"Foo\"\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n",
            )
        };
        self::write(&d.join(config.0), config.1)?;
        self::write(&d.join("Foo.lean"), "def greeting := \"hi\"\n")?;
        self::write(
            &d.join("Main.lean"),
            "import Foo\ndef main (args : List String) : IO UInt32 := do\n  IO.println s!\"{greeting} {args} {(← IO.getEnv \"LAKE\").isSome}\"\n  return if args.contains \"fail\" then 3 else 0\n",
        )?;
        run_in(&d, &lake, &["update"], &native_env)?;
        Ok(d)
    };
    let own_ws = exe_ws("exe-own", false)?;
    let nat_ws = exe_ws("exe-native", false)?;
    let ex_native = [native_env[0]];
    let ex_own = [native_env[0], REFERENCE];
    let mut ex_wrong = Vec::new();
    for args in [
        vec!["exe", "main", "a", "-v", "b"],
        vec!["exe", "main", "x"],
        vec!["exec", "main", "fail"],
    ] {
        let own = run_in(&own_ws, &lake, &args, &ex_own)?;
        let native = run_in(&nat_ws, &lake, &args, &ex_native)?;
        // The executable's output exactly; the build's monitor (standard error) as `comparable`
        // compares builds (durations and finishing order aside).
        let monitor = |o: &Outcome, ws: &Path| {
            comparable(
                &Outcome {
                    code: o.code,
                    out: String::new(),
                    err: o.err.clone(),
                },
                ws,
            )
        };
        if (own.code, &own.out) != (native.code, &native.out)
            || monitor(&own, &own_ws) != monitor(&native, &nat_ws)
        {
            ex_wrong.push(format!(
                "lake {}: Lake's own build exit {}:\n{}{}\nnative exit {}:\n{}{}",
                args.join(" "),
                own.code,
                own.out,
                own.err,
                native.code,
                native.out,
                native.err
            ));
        }
    }
    let lean_ws = exe_ws("exe-lean", true)?;
    run_in(&lean_ws, &lake, &["build"], &native_env)?;
    // (A `lakefile.lean` cannot name a target `main`: its declaration would be the lakefile's.)
    let rec = run_in(&lean_ws, &lake, &["exe", "app", "q"], &ex_native)?;
    if rec.code != 0 || rec.out != "hi [q] true\n" {
        ex_wrong.push(format!(
            "lakefile.lean: exit {}: {}{}",
            rec.code, rec.out, rec.err
        ));
    }
    // spec 031 FR11: `lake env` of the same workspace, as stock Lake prints it.
    let env_native = run_in(
        &lean_ws,
        &lake,
        &["env", "printenv", "LEAN_PATH"],
        &ex_native,
    )?;
    let env_own = run_in(&lean_ws, &lake, &["env", "printenv", "LEAN_PATH"], &ex_own)?;
    if (env_native.code, &env_native.out) != (env_own.code, &env_own.out) {
        ex_wrong.push(format!(
            "lakefile.lean, lake env: slean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
            env_native.code, env_native.out, env_native.err, env_own.code, env_own.out, env_own.err
        ));
    }
    step(
        24,
        "lake exe, as stock Lake runs it",
        ex_wrong.is_empty(),
        ex_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 25 of [`run`].
fn step_25(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 25. A library whose default facets are `static` builds natively as stock Lake's build does
    // (its object files and `lib<libName>.a`, the monitor the same, durations and finishing order
    // aside), and a native no-op then replays it all (spec 031 FR11).
    let static_ws = |name: &str| -> Result<PathBuf, String> {
        let d = scratch.join(name);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"st\"\ndefaultTargets = [\"Foo\"]\n\n[[lean_lib]]\nname = \"Foo\"\ndefaultFacets = [\"static\"]\n",
        )?;
        self::write(&d.join("Foo.lean"), "import Foo.A\ndef b := a + 1\n")?;
        self::write(&d.join("Foo/A.lean"), "def a := 1\n")?;
        run_in(&d, &lake, &["update"], &native_env)?;
        Ok(d)
    };
    let st_own = static_ws("static-own")?;
    let st_nat = static_ws("static-native")?;
    let own = run_in(
        &st_own,
        &lake,
        &["build", "-v"],
        &[native_env[0], REFERENCE],
    )?;
    let native = run_in(&st_nat, &lake, &["build", "-v"], &[native_env[0]])?;
    let shown = |o: &Outcome, ws: &Path| {
        let (code, lines) = comparable(o, ws);
        let lines: Vec<String> = lines
            .into_iter()
            .filter(|l| !l.starts_with("trace:") && !l.starts_with("info:"))
            .collect();
        (code, lines)
    };
    let archive = st_nat.join(".lake/build/lib/libst_Foo.a");
    let replay = run_in(&st_nat, &lake, &["build"], &native_env)?;
    step(
        25,
        "a static library, as stock Lake's build makes it",
        own.code == 0
            && shown(&own, &st_own) == shown(&native, &st_nat)
            && archive.is_file()
            && replay.code == 0
            && !replay.out.contains("Built"),
        format!(
            "Lake's own build exit {}:\n{}{}\nslean exit {}:\n{}{}\narchive: {}\nno-op after: {}{}",
            own.code,
            own.out,
            own.err,
            native.code,
            native.out,
            native.err,
            archive.is_file(),
            replay.out,
            replay.err
        ),
    );
    Ok(())
}

/// Step 33 of [`run`].
fn step_33(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 33. A dependency's GitHub release (`preferReleaseBuild`, spec 031 FR18), fetched by the
    // native build (spec 031 FR11; step 35 compares its output with stock Lake's): the archive's
    // native binary removed, its other files kept, the build directory marked.
    let fr = scratch.join("fr18");
    let fr_dep = fr.join("dep");
    self::write(
        &fr_dep.join("lakefile.toml"),
        &format!(
            "name = \"dep\"\ndefaultTargets = [\"Dep\"]\npreferReleaseBuild = true\nreleaseRepo = \"file://{}\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
            in_lean(&fr.join("repo"))
        ),
    )?;
    self::write(&fr_dep.join("Dep.lean"), "def d := 1\n")?;
    for args in [
        &["init", "-q"][..],
        &["add", "-A"],
        &[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@t",
            "commit",
            "-qm",
            "dep",
        ],
        &["tag", "v1"],
    ] {
        git(&fr_dep, args)?;
    }
    // The release: a build directory holding a native binary beside a text file.
    let staged = fr.join("staged");
    self::write(&staged.join("lib/lean/fake.so"), "not code\n")?;
    self::write(&staged.join("lib/lean/note.txt"), "kept\n")?;
    let release = fr
        .join("repo/releases/download/v1")
        .join(format!("dep-{}.tar.gz", lean_target()));
    std::fs::create_dir_all(release.parent().unwrap()).map_err(|e| e.to_string())?;
    let tar = Command::new("tar")
        .arg("-czf")
        .arg(&release)
        .arg("-C")
        .arg(&staged)
        .arg(".")
        .status()
        .map_err(|e| format!("tar: {e}"))?;
    if !tar.success() {
        return Err(format!("tar: {tar}"));
    }
    let fr_root = fr.join("root");
    self::write(
        &fr_root.join("lakefile.toml"),
        &format!(
            "name = \"root\"\ndefaultTargets = [\"R\"]\n\n[[require]]\nname = \"dep\"\ngit = \"{}\"\nrev = \"v1\"\n\n[[lean_lib]]\nname = \"R\"\n",
            in_lean(&fr_dep)
        ),
    )?;
    self::write(&fr_root.join("R.lean"), "import Dep\ndef r := d\n")?;
    run_in(&fr_root, &lake, &["update"], &native_env)?;
    let fr_run = run_in(&fr_root, &lake, &["build"], &native_env)?;
    let fr_build = fr_root.join(".lake/packages/dep/.lake/build");
    step(
        33,
        "a dependency's release fetched in a build keeps no native binary (FR18)",
        fr_run.code == 0
            && fr_build.join("lib/lean/note.txt").is_file()
            && !fr_build.join("lib/lean/fake.so").exists()
            && fr_build.join(".slean-archive").is_file(),
        format!(
            "exit {}; note.txt {}, fake.so {}, marker {}\n{}{}",
            fr_run.code,
            fr_build.join("lib/lean/note.txt").is_file(),
            fr_build.join("lib/lean/fake.so").exists(),
            fr_build.join(".slean-archive").is_file(),
            fr_run.out,
            fr_run.err
        ),
    );
    Ok(())
}

/// Step 34 of [`run`].
fn step_34(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 34. Lake's artifact cache, natively (spec 031 FR11, FR11): a dependency that writes it
    // (`enableArtifactCache`) has its modules' outputs saved by a native build (its mappings
    // under its scope, its artifacts), an edited module saved again; with its first version
    // back and its build directory gone, its module is restored from the cache (not built), the
    // root's importer rebuilt; mappings of another scope restore nothing.
    let ac = scratch.join("artifact-cache");
    let (ac_dep, ac_root, ac_cache) = (ac.join("dep"), ac.join("root"), ac.join("lake-cache"));
    self::write(
        &ac_dep.join("lakefile.toml"),
        "name = \"dep\"\ndefaultTargets = [\"Dep\"]\nenableArtifactCache = true\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    self::write(&ac_dep.join("Dep.lean"), "def d := 1\n")?;
    self::write(
        &ac_root.join("lakefile.toml"),
        "name = \"root\"\ndefaultTargets = [\"R\"]\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
    )?;
    self::write(&ac_root.join("R.lean"), "import Dep\ndef r := d\n")?;
    let ac_cache_s = ac_cache.to_string_lossy().into_owned();
    let ac_env = [native_env[0], ("LAKE_CACHE_DIR", ac_cache_s.as_str())];
    let ac_build = |what: &str| -> Result<(Outcome, String), String> {
        let o = run_in(&ac_root, &lake, &["build"], &ac_env)?;
        let log = format!("{what}: exit {}\n{}{}", o.code, o.out, o.err);
        Ok((o, log))
    };
    let mapped = |scope: &str| {
        std::fs::read_dir(ac_cache.join("outputs").join(scope))
            .map(|rd| rd.flatten().count())
            .unwrap_or(0)
    };
    run_in(&ac_root, &lake, &["update"], &native_env)?;
    // Mappings of another scope.
    self::write(
        &ac_cache.join("outputs/other/0123456789abcdef.json"),
        "{}\n",
    )?;
    let (first, first_log) = ac_build("first build")?;
    let first_saved = mapped("dep") == 1 && mapped("root") == 0;
    self::write(&ac_dep.join("Dep.lean"), "def d := 2\n")?;
    let (edited, edited_log) = ac_build("dependency edited")?;
    let edited_saved = mapped("dep") == 2;
    self::write(&ac_dep.join("Dep.lean"), "def d := 1\n")?;
    let _ = std::fs::remove_dir_all(ac_dep.join(".lake/build"));
    let (restored, restored_log) = ac_build("first version back, its build directory gone")?;
    step(
        34,
        "Lake's artifact cache: outputs saved and restored (FR15, FR47)",
        first.code == 0
            && first_saved
            && edited.code == 0
            && edited.out.contains("Built Dep")
            && edited_saved
            && restored.code == 0
            && !restored.out.contains("Built Dep")
            && restored.out.contains("Built R"),
        format!(
            "{first_log}(saved: {first_saved})\n{edited_log}(saved: {edited_saved})\n{restored_log}"
        ),
    );
    Ok(())
}

/// Step 35 of [`run`].
fn step_35(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 35. A dependency's build cache fetched natively (spec 031 FR11): a dependency without a
    // build directory that prefers its GitHub release has it fetched (`dep:optRelease`, then
    // unpacked, stripped and marked, FR18) or, at a revision no tag names, fails to (`extraDep`
    // warns, the dependency is built from source), natively and with Lake's own build's output.
    let bc = scratch.join("fetch");
    let bc_dep = bc.join("dep");
    self::write(
        &bc_dep.join("lakefile.toml"),
        &format!(
            "name = \"dep\"\ndefaultTargets = [\"Dep\"]\npreferReleaseBuild = true\nreleaseRepo = \"file://{}\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
            in_lean(&bc.join("repo"))
        ),
    )?;
    self::write(&bc_dep.join("Dep.lean"), "def d := 1\n")?;
    let commit = [
        "-c",
        "user.name=t",
        "-c",
        "user.email=t@t",
        "commit",
        "-qm",
        "c",
    ];
    for args in [&["init", "-q"][..], &["add", "-A"], &commit, &["tag", "v1"]] {
        git(&bc_dep, args)?;
    }
    self::write(&bc_dep.join("Extra.lean"), "def e := 2\n")?;
    git(&bc_dep, &["add", "-A"])?;
    git(&bc_dep, &commit)?;
    let untagged = Command::new("git")
        .args(["rev-parse", "HEAD"])
        .current_dir(&bc_dep)
        .output()
        .map_err(|e| format!("git: {e}"))?;
    let untagged = String::from_utf8_lossy(&untagged.stdout).trim().to_string();
    let bc_staged = bc.join("staged");
    self::write(&bc_staged.join("lib/lean/fake.so"), "not code\n")?;
    self::write(&bc_staged.join("lib/lean/note.txt"), "kept\n")?;
    let bc_release = bc
        .join("repo/releases/download/v1")
        .join(format!("dep-{}.tar.gz", lean_target()));
    std::fs::create_dir_all(bc_release.parent().unwrap()).map_err(|e| e.to_string())?;
    let tar = Command::new("tar")
        .arg("-czf")
        .arg(&bc_release)
        .arg("-C")
        .arg(&bc_staged)
        .arg(".")
        .status()
        .map_err(|e| format!("tar: {e}"))?;
    if !tar.success() {
        return Err(format!("tar: {tar}"));
    }
    let bc_root = |side: &str, rev: &str| -> Result<PathBuf, String> {
        let d = bc.join(side).join("root");
        self::write(
            &d.join("lakefile.toml"),
            &format!(
                "name = \"root\"\ndefaultTargets = [\"R\"]\n\n[[require]]\nname = \"dep\"\ngit = \"{}\"\nrev = \"{rev}\"\n\n[[lean_lib]]\nname = \"R\"\n",
                in_lean(&bc_dep)
            ),
        )?;
        self::write(&d.join("R.lean"), "import Dep\ndef r := d\n")?;
        run_in(&d, &lake, &["update"], &native_env)?;
        Ok(d)
    };
    let mut bc_wrong = Vec::new();
    for (case, rev, args) in [
        ("tagged", "v1", &["build", "-v"][..]),
        ("untagged", untagged.as_str(), &["build"][..]),
        ("untagged-v", untagged.as_str(), &["build", "-v"][..]),
    ] {
        let native_ws = bc_root(&format!("{case}-native"), rev)?;
        let own_ws = bc_root(&format!("{case}-own"), rev)?;
        let native = run_in(&native_ws, &lake, args, &[native_env[0]])?;
        let own = run_in(&own_ws, &lake, args, &[native_env[0], REFERENCE])?;
        let build = native_ws.join(".lake/packages/dep/.lake/build");
        let fetched = case == "tagged";
        let files_ok = !fetched
            || (build.join(".slean-archive").is_file()
                && build.join("lib/lean/note.txt").is_file()
                && !build.join("lib/lean/fake.so").exists());
        // (A module's `lean` command line is slean's own in native mode: `.slean` outputs.)
        let shown = |o: &Outcome, ws: &Path| {
            let (code, lines) = without_totals(comparable(o, ws));
            let lines: Vec<String> = lines
                .into_iter()
                .filter(|l| !l.starts_with("trace: .> LEAN_PATH="))
                .collect();
            (code, lines)
        };
        if shown(&native, &native_ws) != shown(&own, &own_ws) || native.code != 0 || !files_ok {
            bc_wrong.push(format!(
                "{case} (lake {}): files {files_ok}\nslean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                args.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    // A dependency whose library precompiles its modules, its release built by Lake's own build
    // (per-module `.so` files and their hashes, no library-level one): fetched, stripped and
    // marked natively too. Both modules are the release's, `Dep2`, which loads the other's code, too (spec 031 FR18). The root's is
    // built, once.
    let pc_dep = bc.join("dep2");
    self::write(
        &pc_dep.join("lakefile.toml"),
        &format!(
            "name = \"dep2\"\ndefaultTargets = [\"Dep2\"]\npreferReleaseBuild = true\nreleaseRepo = \"file://{}\"\n\n[[lean_lib]]\nname = \"Dep2\"\nprecompileModules = true\n",
            in_lean(&bc.join("repo2"))
        ),
    )?;
    self::write(&pc_dep.join("Dep2.lean"), "import Dep2.A\ndef d2 := a2\n")?;
    self::write(&pc_dep.join("Dep2/A.lean"), "def a2 := 1\n")?;
    for args in [&["init", "-q"][..], &["add", "-A"], &commit, &["tag", "v1"]] {
        git(&pc_dep, args)?;
    }
    let pc_own_build = run_in(&pc_dep, &lake, &["build"], &[native_env[0], REFERENCE])?;
    let pc_release = bc
        .join("repo2/releases/download/v1")
        .join(format!("dep2-{}.tar.gz", lean_target()));
    std::fs::create_dir_all(pc_release.parent().unwrap()).map_err(|e| e.to_string())?;
    let tar = Command::new("tar")
        .arg("-czf")
        .arg(&pc_release)
        .arg("-C")
        .arg(pc_dep.join(".lake/build"))
        .arg(".")
        .status()
        .map_err(|e| format!("tar: {e}"))?;
    if !tar.success() {
        return Err(format!("tar: {tar}"));
    }
    let pc_root = bc.join("precompiled").join("root");
    self::write(
        &pc_root.join("lakefile.toml"),
        &format!(
            "name = \"root\"\ndefaultTargets = [\"R\"]\n\n[[require]]\nname = \"dep2\"\ngit = \"{}\"\nrev = \"v1\"\n\n[[lean_lib]]\nname = \"R\"\n",
            in_lean(&pc_dep)
        ),
    )?;
    self::write(&pc_root.join("R.lean"), "import Dep2\ndef r := d2\n")?;
    run_in(&pc_root, &lake, &["update"], &native_env)?;
    let pc = run_in(&pc_root, &lake, &["build"], &[native_env[0]])?;
    let pc_again = run_in(&pc_root, &lake, &["build"], &[native_env[0]])?;
    let pc_build = pc_root.join(".lake/packages/dep2/.lake/build");
    let pc_stripped = pc_build.join(".slean-archive").is_file()
        && pc_build.join("lib/lean").read_dir().is_ok_and(|rd| {
            let names: Vec<String> = rd
                .flatten()
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .collect();
            let is = std::env::consts::DLL_SUFFIX;
            names.iter().any(|n| n.ends_with(&format!("{is}.hash")))
                && !names.iter().any(|n| n.ends_with(is))
        });
    if pc_own_build.code != 0
        || pc.code != 0
        || count(&pc, "Built Dep2") != 0
        || count(&pc, "Built R") != 1
        || pc_again.code != 0
        || count(&pc_again, "Built ") != 0
        || !pc_stripped
    {
        bc_wrong.push(format!(
            "precompiled release (its own build exit {}): stripped and marked {pc_stripped}\nslean exit {}:\n{}{}\nand again exit {}:\n{}{}",
            pc_own_build.code, pc.code, pc.out, pc.err, pc_again.code, pc_again.out, pc_again.err
        ));
    }
    step(
        35,
        "a dependency's build cache fetched, as stock Lake's build fetches it (FR29)",
        bc_wrong.is_empty(),
        bc_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 51 of [`run`].
fn step_51(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 51. `lake test` and `lake lint` natively (spec 031 FR11): a library test driver built as
    // `lake build` builds it (on standard output, no summary), an executable test driver built and
    // run with its configured arguments and those after `--` (its exit code Lake's), an executable
    // lint driver the same way; each natively, with the output and exit code of Lake's own.
    let td = scratch.join("test-drivers");
    let mut td_wrong = Vec::new();
    let td_case = |name: &str, lakefile: &str| -> Result<PathBuf, String> {
        let mut dirs = Vec::new();
        for side in ["native", "own"] {
            let d = td.join(name).join(side);
            self::write(&d.join("lakefile.toml"), lakefile)?;
            self::write(&d.join("T.lean"), "def t := 1\n")?;
            self::write(
                &d.join("Main.lean"),
                "def main (args : List String) : IO UInt32 := do\n  IO.println s!\"args {args}\"\n  return 3\n",
            )?;
            run_in(&d, &lake, &["update"], &native_env)?;
            dirs.push(d);
        }
        Ok(td.join(name))
    };
    for (name, lakefile, cmd) in [
        (
            "lib",
            "name = \"t\"\ntestDriver = \"T\"\n\n[[lean_lib]]\nname = \"T\"\n",
            &["test"][..],
        ),
        (
            "exe",
            "name = \"t\"\ntestDriver = \"tst\"\ntestDriverArgs = [\"x\"]\n\n[[lean_exe]]\nname = \"tst\"\nroot = \"Main\"\n",
            &["test", "--", "y", "z"][..],
        ),
        (
            "lint",
            "name = \"t\"\nlintDriver = \"t/lnt\"\n\n[[lean_exe]]\nname = \"lnt\"\nroot = \"Main\"\n",
            &["lint", "--", "q"][..],
        ),
    ] {
        let base = td_case(name, lakefile)?;
        for round in ["first", "again"] {
            let native = run_in(&base.join("native"), &lake, cmd, &[native_env[0]])?;
            let own = run_in(&base.join("own"), &lake, cmd, &[native_env[0], REFERENCE])?;
            let same = without_totals(comparable(&native, &base.join("native")))
                == without_totals(comparable(&own, &base.join("own")))
                && native.code == own.code;
            if !same {
                td_wrong.push(format!(
                    "{name} ({round}, lake {}): slean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                    cmd.join(" "),
                    native.code,
                    native.out,
                    native.err,
                    own.code,
                    own.out,
                    own.err
                ));
            }
        }
    }
    step(
        51,
        "lake test and lake lint natively, with Lake's own output (FR30)",
        td_wrong.is_empty(),
        td_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 52 of [`run`].
fn step_52(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 52. `lake clean` and the `check-*` commands natively (spec 031 FR11): each answers as Lake's
    // own does (output and exit code), natively; `lake clean dep` removes only the dependency's
    // build directory, `lake clean` every package's.
    let cl = scratch.join("clean");
    let cl_dep = cl.join("dep");
    self::write(
        &cl_dep.join("lakefile.toml"),
        "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    self::write(&cl_dep.join("Dep.lean"), "def d := 1\n")?;
    let mut cl_wrong = Vec::new();
    let mut roots = Vec::new();
    for side in ["native", "own"] {
        let d = cl.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"root\"\ndefaultTargets = [\"R\"]\ntestDriver = \"R\"\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
        )?;
        self::write(&d.join("R.lean"), "import Dep\ndef r := d\n")?;
        run_in(&d, &lake, &["update"], &native_env)?;
        roots.push(d);
    }
    for cmd in [
        &["check-build"][..],
        &["check-test"],
        &["check-lint"],
        &["clean", "dep"],
        &["clean"],
    ] {
        // Built first, so that there is something to clean.
        for d in &roots {
            run_in(d, &lake, &["build"], &native_env)?;
        }
        let dep_build = cl_dep.join(".lake/build");
        let native = run_in(&roots[0], &lake, cmd, &[native_env[0]])?;
        let after_native = (roots[0].join(".lake/build").exists(), dep_build.exists());
        for d in &roots {
            run_in(d, &lake, &["build"], &native_env)?;
        }
        let own = run_in(&roots[1], &lake, cmd, &[native_env[0], REFERENCE])?;
        let after_own = (roots[1].join(".lake/build").exists(), dep_build.exists());
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err)
            || after_native != after_own
        {
            cl_wrong.push(format!(
                "lake {}: slean exit {} (root build, dep build after: {after_native:?}):\n{}{}\nLake's own exit {} ({after_own:?}):\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        52,
        "lake clean and the check commands natively, as Lake's own (FR30)",
        cl_wrong.is_empty(),
        cl_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 38 of [`run`].
fn step_38(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 38. `lake new` and `lake init` natively (spec 031 FR11): every template and configuration
    // language (the math ones `--offline`), names Lake escapes or camel-cases, `init` naming the
    // package after its directory, an initialized package, and Lake's argument errors, as Lake's
    // own CLI runs them (stock Lake): the same exit code, standard output and error,
    // and the same files (a `.git` directory's presence, not its contents). Git looks no higher
    // than the check's directory, so each new package gets its repository.
    let init_dir = scratch.join("init");
    let _ = std::fs::remove_dir_all(&init_dir);
    let init_ceiling = init_dir.to_string_lossy().to_string();
    let init_cases: &[(&str, &[&str])] = &[
        ("std", &["new", "hello"]),
        ("stdlean", &["new", "hello", "std.lean"]),
        ("exe", &["new", "my_tool", "exe"]),
        ("exelean", &["new", "my_tool", "EXE.Lean"]),
        ("lib", &["new", "my-lib", "lib"]),
        ("liblean", &["new", "Foo.Bar", "lib.lean"]),
        ("math", &["new", "mathy", "math", "--offline"]),
        ("mathlean", &["new", "mathy", "math.lean", "--offline"]),
        ("mathlax", &["new", "laxy", "math-lax", "--offline"]),
        (
            "mathlaxlean",
            &["new", "laxy", "math-lax.lean", "--offline"],
        ),
        ("escaped", &["new", "1 weird", "std.lean"]),
        ("initdir", &["init"]),
        ("initnamed", &["init", "named", "exe"]),
        ("reserved", &["new", "Lake"]),
        ("illegal", &["new", "a/b"]),
        ("dots", &["new", ".."]),
        ("template", &["new", "x", "web"]),
        ("language", &["new", "x", "lib.yaml"]),
        ("noname", &["new"]),
        ("extra", &["new", "x", "lib", "extra"]),
    ];
    let mut init_wrong = Vec::new();
    for (label, args) in init_cases {
        let (n, o) = (
            init_dir.join("native").join(label),
            init_dir.join("own").join(label),
        );
        std::fs::create_dir_all(&n).map_err(|e| e.to_string())?;
        std::fs::create_dir_all(&o).map_err(|e| e.to_string())?;
        let git = ("GIT_CEILING_DIRECTORIES", init_ceiling.as_str());
        let mut rounds = vec![args.to_vec()];
        if *label == "initnamed" {
            // A second `init`: the package is initialized already.
            rounds.push(args.to_vec());
        }
        for (round, a) in rounds.iter().enumerate() {
            let rn = run_in(&n, &lake, a, &[native_env[0], git])?;
            let ro = run_in(&o, &lake, a, &[native_env[0], git, REFERENCE])?;
            let shown = |r: &Outcome, d: &Path| {
                let d = d.to_string_lossy();
                (
                    r.code,
                    r.out.replace(&*d, "<ws>"),
                    r.err.replace(&*d, "<ws>"),
                )
            };
            if shown(&rn, &n) != shown(&ro, &o) {
                init_wrong.push(format!(
                    "{label} (run {round}): natively exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                    rn.code, rn.out, rn.err, ro.code, ro.out, ro.err
                ));
            }
        }
        let files = |d: &Path| {
            let mut t = tree_bytes(d);
            let git_dirs: Vec<String> = t
                .keys()
                .filter(|k| k.starts_with(".git/") || k.contains("/.git/"))
                .cloned()
                .collect();
            let has_git = !git_dirs.is_empty();
            for k in git_dirs {
                t.remove(&k);
            }
            (t, has_git)
        };
        let (fnat, fown) = (files(&n), files(&o));
        if fnat != fown {
            let names = |t: &(std::collections::BTreeMap<String, Vec<u8>>, bool)| {
                t.0.keys().cloned().collect::<Vec<_>>().join(", ") + &format!(" (git {})", t.1)
            };
            let differing: Vec<&String> = fnat
                .0
                .iter()
                .filter(|(k, v)| fown.0.get(*k) != Some(v))
                .map(|(k, _)| k)
                .collect();
            init_wrong.push(format!(
                "{label}: files natively [{}], Lake's own [{}]; differing: {differing:?}",
                names(&fnat),
                names(&fown)
            ));
        }
    }
    step(
        38,
        "lake new and lake init natively, as Lake's own CLI (FR33)",
        init_wrong.is_empty(),
        init_wrong.join("\n\n"),
    );
    Ok(())
}

/// Steps 39, 40 of [`run`].
fn steps_from_39(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 39. `lake update` natively (spec 031 FR11), against stock Lake's in
    // a copy of the same workspace, step by step: a `lakefile.toml` root requiring a Git package
    // (which requires another, inherited), a path package and a Git `lakefile.lean` package with a
    // `post_update` hook (loaded and run in process, FR35); a first update, a no-op one, one after
    // an upstream commit, a verbose one, a selective one (`lake update b`), an unknown package, a
    // `lakefile.lean` root with its own hook (with `-K`, and verbose), and a dependency asking for a
    // newer toolchain (written, then exit 4: no Elan). Each the same
    // exit code, standard output and error (the copies' directory names aside), manifest and
    // `lean-toolchain`. Git looks no higher than the check's directory.
    let upd = scratch.join("update");
    let _ = std::fs::remove_dir_all(&upd);
    let upd_s = in_lean(&upd);
    let git_env = |dir: &Path, args: &[&str]| -> Result<(), String> {
        let s = Command::new("git")
            .args([
                "-c",
                "user.name=t",
                "-c",
                "user.email=t@t",
                "-c",
                "init.defaultBranch=main",
            ])
            .args(args)
            .current_dir(dir)
            .env("GIT_CEILING_DIRECTORIES", &upd_s)
            .stdout(std::process::Stdio::null())
            .status()
            .map_err(|e| format!("git: {e}"))?;
        if s.success() {
            Ok(())
        } else {
            Err(format!("git {}: {s}", args.join(" ")))
        }
    };
    let toolchain_line = crate::util::TOOLCHAIN_FILE;
    let repo = |name: &str, files: &[(&str, &str)]| -> Result<PathBuf, String> {
        let d = upd.join(name);
        for (f, text) in files {
            self::write(&d.join(f), text)?;
        }
        self::write(&d.join("lean-toolchain"), toolchain_line)?;
        git_env(&d, &["init", "-q"])?;
        git_env(&d, &["add", "-A"])?;
        git_env(&d, &["commit", "-qm", "one"])?;
        Ok(d)
    };
    let a = repo(
        "a",
        &[
            (
                "lakefile.toml",
                "name = \"a\"\n\n[[lean_lib]]\nname = \"A\"\n",
            ),
            ("A.lean", "def a := 1\n"),
        ],
    )?;
    let b = repo(
        "b",
        &[
            (
                "lakefile.toml",
                "name = \"b\"\n\n[[require]]\nname = \"a\"\ngit = \"../a\"\nrev = \"main\"\n\n[[lean_lib]]\nname = \"B\"\n",
            ),
            ("B.lean", "def b := 1\n"),
        ],
    )?;
    repo(
        "c",
        &[
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL\n\npackage c\n\npost_update pkg do\n  IO.println s!\"hook ran for {pkg.name}\"\n\nlean_lib C\n",
            ),
            ("C.lean", "def c := 1\n"),
        ],
    )?;
    self::write(
        &upd.join("p/lakefile.toml"),
        "name = \"p\"\n\n[[lean_lib]]\nname = \"P\"\n",
    )?;
    self::write(&upd.join("p/P.lean"), "def p := 1\n")?;
    let root_toml = format!(
        "name = \"w\"\n\n[[require]]\nname = \"b\"\ngit = \"{upd_s}/b\"\nrev = \"main\"\n\n[[require]]\nname = \"p\"\npath = \"../p\"\n\n[[require]]\nname = \"c\"\ngit = \"{upd_s}/c\"\nrev = \"main\"\n\n[[lean_lib]]\nname = \"W\"\n"
    );
    let (wn, wo) = (upd.join("w"), upd.join("w-own"));
    for w in [&wn, &wo] {
        self::write(&w.join("lakefile.toml"), &root_toml)?;
        self::write(&w.join("lean-toolchain"), toolchain_line)?;
        self::write(&w.join("W.lean"), "def w := 1\n")?;
    }
    let mut upd_wrong = Vec::new();
    // Without `ELAN_HOME`, Lake finds no Elan (`findElanInstall?`): a toolchain update exits with 4.
    // Lake's own: stock Lake (see `run_in`).
    let run_upd = |dir: &Path, args: &[&str], own: bool| -> Result<Outcome, String> {
        let reference;
        let exe = if own {
            reference = reference_lake()?;
            reference.as_path()
        } else {
            lake.as_path()
        };
        let mut c = Command::new(exe);
        c.args(args)
            .current_dir(dir)
            .env("SLEAN_CDN", "0")
            .env("GIT_CEILING_DIRECTORIES", &upd_s)
            .env_remove("ELAN_HOME")
            .env_remove("SLEAN_OFF")
            .envs([native_env[0]]);
        let o = c.output().map_err(|e| format!("{}: {e}", exe.display()))?;
        let mut o = Outcome {
            code: o.status.code().unwrap_or(-1),
            out: String::from_utf8_lossy(&o.stdout).into_owned(),
            err: String::from_utf8_lossy(&o.stderr).into_owned(),
        };
        if own {
            let stock = exe.parent().and_then(Path::parent).unwrap_or(exe);
            let slean = Path::new(native_env[0].1);
            o.out = as_slean_toolchain(&o.out, stock, slean);
            o.err = as_slean_toolchain(&o.err, stock, slean);
        }
        Ok(o)
    };
    let upd_check = |wrong: &mut Vec<String>,
                     (wn, wo): (&Path, &Path),
                     label: &str,
                     args: &[&str]|
     -> Result<(), String> {
        let rn = run_upd(wn, args, false)?;
        let ro = run_upd(wo, args, true)?;
        let own_name = wo.to_string_lossy().to_string();
        let native_name = wn.to_string_lossy().to_string();
        let same = |s: &str| s.replace(&own_name, &native_name);
        let read = |w: &Path, f: &str| std::fs::read_to_string(w.join(f)).unwrap_or_default();
        let (mn, mo) = (
            read(&wn, "lake-manifest.json"),
            read(&wo, "lake-manifest.json"),
        );
        let (tn, to) = (read(&wn, "lean-toolchain"), read(&wo, "lean-toolchain"));
        if (rn.code, &rn.out, &rn.err) != (ro.code, &same(&ro.out), &same(&ro.err))
            || mn != same(&mo)
            || tn != to
        {
            wrong.push(format!(
                "{label}: natively exit {}:\n{}{}\nmanifest:\n{mn}\nLake's own exit {}:\n{}{}\nmanifest:\n{mo}",
                rn.code, rn.out, rn.err, ro.code, ro.out, ro.err
            ));
        }
        Ok(())
    };
    upd_check(&mut upd_wrong, (&wn, &wo), "first update", &["update"])?;
    upd_check(&mut upd_wrong, (&wn, &wo), "no-op update", &["update"])?;
    self::write(&a.join("A.lean"), "def a := 2\n")?;
    git_env(&a, &["commit", "-qam", "two"])?;
    upd_check(&mut upd_wrong, (&wn, &wo), "upstream commit", &["update"])?;
    self::write(&a.join("A.lean"), "def a := 3\n")?;
    git_env(&a, &["commit", "-qam", "three"])?;
    upd_check(&mut upd_wrong, (&wn, &wo), "verbose", &["update", "-v"])?;
    self::write(&a.join("A.lean"), "def a := 4\n")?;
    git_env(&a, &["commit", "-qam", "four"])?;
    upd_check(&mut upd_wrong, (&wn, &wo), "selective", &["update", "b"])?;
    upd_check(
        &mut upd_wrong,
        (&wn, &wo),
        "unknown package",
        &["update", "zzz"],
    )?;
    // A `lakefile.lean` root (loaded by Lake's loader, FR35), its own `post_update` hook reading
    // `-K` through `get_config?`.
    let (ln, lo) = (upd.join("l"), upd.join("l-own"));
    let lean_root = format!(
        "import Lake\nopen Lake DSL\n\npackage l\n\nrequire b from git \"{upd_s}/b\" @ \"main\"\nrequire c from git \"{upd_s}/c\" @ \"main\"\n\npost_update pkg do\n  IO.println s!\"root hook for {{pkg.prettyName}}\"\n  IO.println ((get_config? flag).getD \"none\")\n\nlean_lib L\n"
    );
    for l in [&ln, &lo] {
        self::write(&l.join("lakefile.lean"), &lean_root)?;
        self::write(&l.join("lean-toolchain"), toolchain_line)?;
        self::write(&l.join("L.lean"), "def l := 1\n")?;
    }
    upd_check(
        &mut upd_wrong,
        (&ln, &lo),
        "lakefile.lean root",
        &["update", "-Kflag=on"],
    )?;
    upd_check(
        &mut upd_wrong,
        (&ln, &lo),
        "lakefile.lean root, verbose",
        &["update", "-v"],
    )?;
    let next = slean_base::lean_release::MINOR + 1;
    let newer = format!("leanprover/lean4:v4.{next}.0\n");
    self::write(&b.join("lean-toolchain"), &newer)?;
    git_env(&b, &["commit", "-qam", "toolchain"])?;
    upd_check(&mut upd_wrong, (&wn, &wo), "newer toolchain", &["update"])?;
    step(
        39,
        "lake update natively, as Lake's own (FR34)",
        upd_wrong.is_empty(),
        upd_wrong.join("\n\n"),
    );
    // 40. `lake resolve-deps` natively (spec 031 FR11: `loadWorkspace`), against Lake's own in a
    // copy of the same workspace (step 39's packages, b's toolchain back): without a
    // manifest (an update), from the manifest with the dependencies removed (cloned at their
    // locked revisions), a no-op, an extra argument, requirements whose revision changed (the
    // manifest's out-of-date warnings), `-U` (an update, deprecated) and a requirement missing
    // from the manifest.
    self::write(&b.join("lean-toolchain"), toolchain_line)?;
    git_env(&b, &["commit", "-qam", "toolchain back"])?;
    let (rn, ro) = (upd.join("r"), upd.join("r-own"));
    let r_toml = |rev: &str, path: bool| {
        format!(
            "name = \"r\"\n\n[[require]]\nname = \"b\"\ngit = \"{upd_s}/b\"\nrev = \"{rev}\"\n\n[[require]]\nname = \"c\"\ngit = \"{upd_s}/c\"\nrev = \"{rev}\"\n{}\n[[lean_lib]]\nname = \"R\"\n",
            if path {
                "\n[[require]]\nname = \"p\"\npath = \"../p\"\n"
            } else {
                ""
            }
        )
    };
    for r in [&rn, &ro] {
        self::write(&r.join("lakefile.toml"), &r_toml("main", false))?;
        self::write(&r.join("lean-toolchain"), toolchain_line)?;
    }
    let mut rd_wrong = Vec::new();
    upd_check(&mut rd_wrong, (&rn, &ro), "no manifest", &["resolve-deps"])?;
    for r in [&rn, &ro] {
        let _ = std::fs::remove_dir_all(r.join(".lake"));
    }
    upd_check(
        &mut rd_wrong,
        (&rn, &ro),
        "from the manifest",
        &["resolve-deps"],
    )?;
    upd_check(&mut rd_wrong, (&rn, &ro), "no-op", &["resolve-deps"])?;
    upd_check(
        &mut rd_wrong,
        (&rn, &ro),
        "extra argument",
        &["resolve-deps", "x"],
    )?;
    for r in [&rn, &ro] {
        self::write(&r.join("lakefile.toml"), &r_toml("v1", false))?;
    }
    upd_check(
        &mut rd_wrong,
        (&rn, &ro),
        "revision changed",
        &["resolve-deps"],
    )?;
    upd_check(&mut rd_wrong, (&rn, &ro), "-U", &["resolve-deps", "-U"])?;
    for r in [&rn, &ro] {
        self::write(&r.join("lakefile.toml"), &r_toml("main", true))?;
    }
    upd_check(
        &mut rd_wrong,
        (&rn, &ro),
        "not in the manifest",
        &["resolve-deps"],
    )?;
    step(
        40,
        "lake resolve-deps natively, as Lake's own (FR38)",
        rd_wrong.is_empty(),
        rd_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 53 of [`run`].
fn step_53(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 53. `lake cache clean` and `lake cache services` natively (spec 031 FR11): the workspace's
    // cache directory removed (the environment's, `LAKE_CACHE_DIR`; with it empty, the root
    // package's `.lake/cache`), and no services listed without a system configuration; each
    // natively, with Lake's own output, exit code and remaining directories.
    let cc = scratch.join("cache-cmd");
    let mut cc_wrong = Vec::new();
    let cc_home = cc.join("home");
    std::fs::create_dir_all(&cc_home).map_err(|e| e.to_string())?;
    let cc_home_s = cc_home.to_string_lossy().into_owned();
    for (case, cmd) in [
        ("env-dir", &["cache", "clean"][..]),
        ("local", &["cache", "clean"]),
        ("services", &["cache", "services"]),
    ] {
        let mut outcomes = Vec::new();
        for side in ["native", "own"] {
            let d = cc.join(case).join(side);
            self::write(&d.join("lakefile.toml"), "name = \"c\"\n")?;
            let env_dir = cc.join(case).join(format!("{side}-cache"));
            self::write(&env_dir.join("artifacts/x.art"), "x")?;
            self::write(&d.join(".lake/cache/artifacts/y.art"), "y")?;
            let env_dir_s = env_dir.to_string_lossy().into_owned();
            let cache_dir = if case == "env-dir" {
                env_dir_s.as_str()
            } else {
                ""
            };
            let mut env = vec![
                native_env[0],
                ("LAKE_CACHE_DIR", cache_dir),
                ("HOME", cc_home_s.as_str()),
            ];
            if side != "native" {
                env.push(REFERENCE);
            }
            let o = run_in(&d, &lake, cmd, &env)?;
            let left = (env_dir.exists(), d.join(".lake/cache").exists());
            outcomes.push((o, left));
        }
        let (n, own) = (&outcomes[0], &outcomes[1]);
        if (n.0.code, &n.0.out, &n.0.err, n.1) != (own.0.code, &own.0.out, &own.0.err, own.1) {
            cc_wrong.push(format!(
                "{case} (lake {}): slean exit {} (env cache, local cache left: {:?}):\n{}{}\nLake's own exit {} ({:?}):\n{}{}",
                cmd.join(" "),
                n.0.code,
                n.1,
                n.0.out,
                n.0.err,
                own.0.code,
                own.1,
                own.0.out,
                own.0.err
            ));
        }
    }
    step(
        53,
        "lake cache clean and services natively, as Lake's own (FR31)",
        cc_wrong.is_empty(),
        cc_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 54 of [`run`].
fn step_54(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 54. `lake cache stage`, `unstage` and `add` natively (spec 031 FR11): each case starts from
    // the same state (the cache Lake's own build filled, restored before each side) and ends, natively,
    // with Lake's own output, exit code, cache directory and staging directories; slean's entries are
    // of its own (spec 031 FR128): Lake's stay as they were, and each input has the outputs Lake's
    // command gives it.
    let cs = scratch.join("cache-stage");
    let cs_w = cs.join("w");
    let cs_cache = cs.join("cache");
    let cs_cache0 = cs.join("cache0");
    let cs_cache_s = cs_cache.to_string_lossy().into_owned();
    self::write(
        &cs_w.join("lakefile.toml"),
        "name = \"cs\"\nenableArtifactCache = true\ndefaultTargets = [\"Cs\"]\n\n[[lean_lib]]\nname = \"Cs\"\n",
    )?;
    self::write(&cs_w.join("Cs.lean"), "def cs := 1\n")?;
    let cs_own_env = [
        native_env[0],
        ("LAKE_CACHE_DIR", cs_cache_s.as_str()),
        REFERENCE,
    ];
    let cs_build = run_in(
        &cs_w,
        &lake,
        &["build", "-o", ".lake/outputs.jsonl"],
        &cs_own_env,
    )?;
    let _ = std::fs::remove_dir_all(&cs_cache0);
    copy_tree_into(&cs_cache, &cs_cache0)?;
    let cs_native_env = [native_env[0], ("LAKE_CACHE_DIR", cs_cache_s.as_str())];
    // The state a case starts from: the cache as Lake's build left it, no staging directory.
    let cs_reset = || -> Result<(), String> {
        let _ = std::fs::remove_dir_all(&cs_cache);
        for d in ["staging", "staging-fail", "staging-empty"] {
            let _ = std::fs::remove_dir_all(cs_w.join(".lake").join(d));
        }
        copy_tree_into(&cs_cache0, &cs_cache)
    };
    let stage_own = || -> Result<(), String> {
        run_in(
            &cs_w,
            &lake,
            &["cache", "stage", ".lake/outputs.jsonl", ".lake/staging"],
            &cs_own_env,
        )
        .map(|_| ())
    };
    let mut cs_wrong = Vec::new();
    if cs_build.code != 0 {
        cs_wrong.push(format!(
            "Lake's own build:\n{}{}",
            cs_build.out, cs_build.err
        ));
    }
    type Prep<'a> = Box<dyn Fn() -> Result<(), String> + 'a>;
    let cases: Vec<(&str, Prep, &[&str])> = vec![
        (
            "stage",
            Box::new(|| cs_reset()),
            &["cache", "stage", ".lake/outputs.jsonl", ".lake/staging"],
        ),
        (
            "unstage into an emptied cache",
            Box::new(|| {
                cs_reset()?;
                stage_own()?;
                let _ = std::fs::remove_dir_all(cs_cache.join("artifacts"));
                let _ = std::fs::remove_dir_all(cs_cache.join("outputs"));
                Ok(())
            }),
            &["cache", "unstage", ".lake/staging"],
        ),
        (
            "stage, the artifacts missing from the cache",
            Box::new(|| {
                cs_reset()?;
                let _ = std::fs::remove_dir_all(cs_cache.join("artifacts"));
                Ok(())
            }),
            &[
                "cache",
                "stage",
                ".lake/outputs.jsonl",
                ".lake/staging-fail",
            ],
        ),
        (
            "unstage, the artifacts missing from the staging directory",
            Box::new(|| {
                cs_reset()?;
                let empty = cs_w.join(".lake/staging-empty");
                std::fs::create_dir_all(&empty).map_err(|e| e.to_string())?;
                std::fs::copy(
                    cs_w.join(".lake/outputs.jsonl"),
                    empty.join("outputs.jsonl"),
                )
                .map_err(|e| e.to_string())?;
                Ok(())
            }),
            &[
                "cache",
                "unstage",
                ".lake/staging-empty",
                "--force-overwrite",
            ],
        ),
        (
            "unstage over the cache's read-only artifacts",
            Box::new(|| {
                cs_reset()?;
                stage_own()
            }),
            &["cache", "unstage", ".lake/staging", "--force-overwrite"],
        ),
        (
            "add",
            Box::new(|| {
                cs_reset()?;
                let _ = std::fs::remove_dir_all(cs_cache.join("outputs"));
                Ok(())
            }),
            &["cache", "add", ".lake/outputs.jsonl"],
        ),
        (
            "add --no-overwrite, the package named",
            Box::new(|| cs_reset()),
            &[
                "cache",
                "add",
                ".lake/outputs.jsonl",
                "--no-overwrite",
                "--package",
                "cs",
            ],
        ),
    ];
    for (case, prep, cmd) in &cases {
        let mut sides = Vec::new();
        for native in [false, true] {
            prep()?;
            let before = tree_files(&cs_cache, "cache")?;
            let env: &[(&str, &str)] = if native { &cs_native_env } else { &cs_own_env };
            let o = run_in(&cs_w, &lake, cmd, env)?;
            let mut files = tree_files(&cs_cache, "cache")?;
            if native {
                files = lakes_entries(&before, files).map_err(|p| format!("{case}: {p}"))?;
            }
            for d in ["staging", "staging-fail", "staging-empty"] {
                files.extend(tree_files(&cs_w.join(".lake").join(d), d)?);
            }
            sides.push((o, files));
        }
        let (own, n) = (&sides[0], &sides[1]);
        if (n.0.code, &n.0.out, &n.0.err, &n.1) != (own.0.code, &own.0.out, &own.0.err, &own.1) {
            let names = |f: &Vec<(String, Vec<u8>)>| {
                f.iter()
                    .map(|(p, b)| format!("{p} ({} bytes)", b.len()))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            cs_wrong.push(format!(
                "{case} (lake {}): slean exit {}: {}\n{}{}\nLake's own exit {}: {}\n{}{}",
                cmd.join(" "),
                n.0.code,
                names(&n.1),
                n.0.out,
                n.0.err,
                own.0.code,
                names(&own.1),
                own.0.out,
                own.0.err
            ));
        }
    }
    step(
        54,
        "lake cache stage, unstage and add natively, as Lake's own (FR31)",
        cs_wrong.is_empty(),
        cs_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 55 of [`run`].
fn step_55(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 55. `lake serve` natively (spec 031 FR11): `lean --server` run with the root package's
    // `moreGlobalServerArgs` and the arguments after `--` (an option Lean does not know makes the
    // server say so and exit, showing what it was given), and with none (the server sees its
    // input closed); natively, with Lake's own output and exit code. (The environment it gets is
    // `lake env`'s, checked there.)
    let sv = scratch.join("serve");
    let mut sv_wrong = Vec::new();
    for (case, config, cmd) in [
        (
            "server arguments",
            "name = \"sv\"\nmoreGlobalServerArgs = [\"--bogus-global\"]\n\n[[lean_lib]]\nname = \"Sv\"\n",
            &["serve", "--", "--bogus-sub"][..],
        ),
        (
            "plain",
            "name = \"sv\"\n\n[[lean_lib]]\nname = \"Sv\"\n",
            &["serve"],
        ),
    ] {
        let d = sv.join(case.replace(' ', "-"));
        self::write(&d.join("lakefile.toml"), config)?;
        self::write(&d.join("Sv.lean"), "def sv := 1\n")?;
        let native = run_in(&d, &lake, cmd, &[native_env[0]])?;
        // The same start for Lake's own: no manifest (each creates it, saying so).
        let _ = std::fs::remove_file(d.join("lake-manifest.json"));
        let own = run_in(&d, &lake, cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err) {
            sv_wrong.push(format!(
                "{case} (lake {}): slean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        55,
        "lake serve natively, as Lake's own (FR36)",
        sv_wrong.is_empty(),
        sv_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 56 of [`run`].
fn step_56(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 56. Lake's usage, version and help natively (spec 031 FR11): `lake`, `lake --version`, `lake
    // -h`, `lake help` and `lake help <cmd>` for every command Lake has help for (and one it has
    // not), `lake <cmd> --help` and `lake <cmd> -h` with leading options; each natively, with
    // Lake's own output and exit code.
    let hp = scratch.join("help");
    std::fs::create_dir_all(&hp).map_err(|e| e.to_string())?;
    let mut hp_wrong = Vec::new();
    let mut hp_cases: Vec<Vec<String>> = [
        &[][..],
        &["--version"],
        &["-h"],
        &["--help"],
        &["help"],
        &["help", "bogus"],
        &["-v", "help", "exe"],
        &["build", "--help"],
        &["cache", "-h"],
        &["--quiet", "test", "--help"],
    ]
    .iter()
    .map(|c| c.iter().map(|s| s.to_string()).collect())
    .collect();
    for cmd in [
        "new",
        "init",
        "build",
        "check-build",
        "query",
        "update",
        "upgrade",
        "pack",
        "unpack",
        "upload",
        "cache",
        "test",
        "check-test",
        "lint",
        "check-lint",
        "clean",
        "shake",
        "script",
        "scripts",
        "run",
        "serve",
        "env",
        "exe",
        "exec",
        "lean",
        "translate-config",
    ] {
        hp_cases.push(vec!["help".to_string(), cmd.to_string()]);
    }
    for case in &hp_cases {
        let cmd: Vec<&str> = case.iter().map(String::as_str).collect();
        let native = run_in(&hp, &lake, &cmd, &[native_env[0]])?;
        let own = run_in(&hp, &lake, &cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err) {
            hp_wrong.push(format!(
                "lake {}: slean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        56,
        "lake's usage, version and help natively, as Lake's own (FR41)",
        hp_wrong.is_empty(),
        hp_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 57 of [`run`].
fn step_57(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 57. `lake pack`, `lake unpack` and `lake upload` natively (spec 031 FR11): the build
    // directory archived (to the default `.lake/<buildArchive>`, and verbosely to a file named),
    // unpacked into an emptied build directory, a missing archive's failure (`tar`'s output and
    // Lake's error), and an upload whose `gh` fails (a `gh` that is `false`, so nothing leaves the
    // machine); each natively, with Lake's own output, exit code and build directory.
    let pk = scratch.join("pack");
    self::write(
        &pk.join("lakefile.toml"),
        "name = \"pk\"\ndefaultTargets = [\"Pk\"]\n\n[[lean_lib]]\nname = \"Pk\"\n",
    )?;
    self::write(&pk.join("Pk.lean"), "def pk := 1\n")?;
    run_in(&pk, &lake, &["build"], &native_env)?;
    let pk_bin = pk.join("bin");
    std::fs::create_dir_all(&pk_bin).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(pk_bin.join("gh"));
    let false_bin = ["/usr/bin/false", "/bin/false"]
        .into_iter()
        .find(|p| Path::new(p).exists())
        .ok_or("no `false` to stand for `gh`")?;
    crate::util::symlink_any(Path::new(false_bin), &pk_bin.join("gh"))
        .map_err(|e| e.to_string())?;
    let pk_path = format!(
        "{}:{}",
        pk_bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let pk_build = pk.join(".lake/build");
    let pk_build0 = pk.join("build0");
    let _ = std::fs::remove_dir_all(&pk_build0);
    copy_tree_into(&pk_build, &pk_build0)?;
    let mut pk_wrong = Vec::new();
    for (case, cmd, empty_build) in [
        ("pack", &["pack"][..], false),
        (
            "pack verbosely to a file",
            &["pack", "-v", "named.tgz"],
            false,
        ),
        (
            "unpack into an emptied build directory",
            &["unpack", "named.tgz"],
            true,
        ),
        ("unpack a missing archive", &["unpack", "nope.tgz"], true),
        ("upload, gh failing", &["upload", "v1"], false),
    ] {
        let mut sides = Vec::new();
        for native in [false, true] {
            let _ = std::fs::remove_dir_all(&pk_build);
            if !empty_build {
                copy_tree_into(&pk_build0, &pk_build)?;
            }
            let mut env = vec![native_env[0], ("PATH", pk_path.as_str())];
            if !native {
                env.push(REFERENCE);
            }
            let o = run_in(&pk, &lake, cmd, &env)?;
            sides.push((o, tree_files(&pk_build, "build")?));
        }
        let (own, n) = (&sides[0], &sides[1]);
        if (n.0.code, &n.0.out, &n.0.err, &n.1) != (own.0.code, &own.0.out, &own.0.err, &own.1) {
            pk_wrong.push(format!(
                "{case} (lake {}): slean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                n.0.code,
                n.0.out,
                n.0.err,
                own.0.code,
                own.0.out,
                own.0.err
            ));
        }
    }
    step(
        57,
        "lake pack, unpack and upload natively, as Lake's own (FR42)",
        pk_wrong.is_empty(),
        pk_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 58 of [`run`].
fn step_58(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 58. `lake script`, `lake scripts` and `lake run` natively for `lakefile.toml` packages
    // (spec 031 FR11): nothing listed or run, Lake's errors for a script named (unknown, of a
    // package of the workspace, too many `/`, no name to `doc`), the help subcommand and option;
    // each from a workspace without its manifest, natively, with Lake's own output and exit code.
    let sc = scratch.join("script");
    let sc_dep = sc.join("dep");
    self::write(
        &sc_dep.join("lakefile.toml"),
        "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    self::write(&sc_dep.join("Dep.lean"), "def d := 1\n")?;
    let sc_root = sc.join("root");
    self::write(
        &sc_root.join("lakefile.toml"),
        "name = \"root\"\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
    )?;
    self::write(&sc_root.join("R.lean"), "def r := 1\n")?;
    run_in(&sc_root, &lake, &["update"], &native_env)?;
    let mut sc_wrong = Vec::new();
    for cmd in [
        &["script", "list"][..],
        &["scripts"],
        &["script", "run"],
        &["run"],
        &["script", "run", "x"],
        &["run", "x", "a", "-v"],
        &["run", "dep/x"],
        &["script", "run", "a/b/c"],
        &["script", "doc", "x"],
        &["script", "doc"],
        &["script", "help"],
        &["script", "help", "run"],
        &["script", "run", "--help"],
    ] {
        let native = run_in(&sc_root, &lake, cmd, &[native_env[0]])?;
        let own = run_in(&sc_root, &lake, cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err) {
            sc_wrong.push(format!(
                "lake {}: slean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    // Without its manifest: created, as Lake says, before the script's error.
    let sc_fresh = sc.join("fresh");
    self::write(&sc_fresh.join("lakefile.toml"), "name = \"fresh\"\n")?;
    let mut fresh = Vec::new();
    for native in [true, false] {
        let _ = std::fs::remove_file(sc_fresh.join("lake-manifest.json"));
        let env: &[(&str, &str)] = if native {
            &[native_env[0]]
        } else {
            &[native_env[0], REFERENCE]
        };
        fresh.push(run_in(&sc_fresh, &lake, &["run", "x"], env)?);
    }
    if (fresh[0].code, &fresh[0].out, &fresh[0].err)
        != (fresh[1].code, &fresh[1].out, &fresh[1].err)
    {
        sc_wrong.push(format!(
            "lake run x without a manifest: native exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
            fresh[0].code, fresh[0].out, fresh[0].err, fresh[1].code, fresh[1].out, fresh[1].err
        ));
    }
    step(
        58,
        "lake script natively for lakefile.toml packages, as Lake's own (FR32)",
        sc_wrong.is_empty(),
        sc_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 59 of [`run`].
fn step_59(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 59. `lake version-tags` and `lake reservoir-config` natively for a `lakefile.toml` root
    // (spec 031 FR11): its version-like Git tags (`v` and a digit, in `git tag`'s order) and its
    // Reservoir configuration (every field configured, a license file and the README present,
    // one listed license file missing), and with every field at its default; each natively, with
    // Lake's own output and exit code.
    let rv = scratch.join("reservoir");
    let rv_full = rv.join("full");
    self::write(
        &rv_full.join("lakefile.toml"),
        "name = \"rv\"\nversion = \"1.2.3\"\ndescription = \"A package\"\nhomepage = \"https://example.invalid\"\nkeywords = [\"b\", \"a\"]\nlicense = \"Apache-2.0\"\nlicenseFiles = [\"LICENSE\", \"COPYING\"]\nreservoir = false\nplatformIndependent = true\n\n[[lean_lib]]\nname = \"Rv\"\n",
    )?;
    self::write(&rv_full.join("Rv.lean"), "def rv := 1\n")?;
    self::write(&rv_full.join("LICENSE"), "license\n")?;
    self::write(&rv_full.join("README.md"), "readme\n")?;
    let git = |args: &[&str]| {
        std::process::Command::new("git")
            .args(args)
            .current_dir(&rv_full)
            .env("GIT_CEILING_DIRECTORIES", &rv)
            .output()
            .map(|_| ())
            .map_err(|e| e.to_string())
    };
    git(&["init", "-q"])?;
    git(&["add", "-A"])?;
    git(&[
        "-c",
        "user.name=t",
        "-c",
        "user.email=t@e",
        "commit",
        "-qm",
        "init",
    ])?;
    for tag in ["v1.0.0", "v2", "foo", "1.2", "vX", "v10-rc"] {
        git(&["tag", tag])?;
    }
    let rv_plain = rv.join("plain");
    self::write(&rv_plain.join("lakefile.toml"), "name = \"plain\"\n")?;
    // Configured `versionTags` patterns (Lake's `StrPat`: `*`, presets, `not`/`any`/`all`, lists,
    // `startsWith`/`endsWith`), each in a repository with the same tags.
    let mut rv_patterns = Vec::new();
    for (i, pat) in [
        "\"*\"",
        "{preset = \"default\"}",
        "{startsWith = \"v1\"}",
        "{endsWith = \"rc\"}",
        "[\"foo\", \"vX\"]",
        "{not = {preset = \"verLike\"}}",
        "{any = [{startsWith = \"f\"}, [\"1.2\"]]}",
        "{all = [{startsWith = \"v\"}, {not = {endsWith = \"rc\"}}]}",
    ]
    .iter()
    .enumerate()
    {
        let d = rv.join(format!("pattern{i}"));
        self::write(
            &d.join("lakefile.toml"),
            &format!("name = \"pat\"\nversionTags = {pat}\n"),
        )?;
        let git_in = |args: &[&str]| {
            std::process::Command::new("git")
                .args(args)
                .current_dir(&d)
                .output()
                .map_err(|e| e.to_string())
        };
        git_in(&["init", "-q"])?;
        git_in(&[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@e",
            "commit",
            "-q",
            "--allow-empty",
            "-m",
            "init",
        ])?;
        for tag in ["v1.0.0", "v2", "foo", "1.2", "vX", "v10-rc"] {
            git_in(&["tag", tag])?;
        }
        rv_patterns.push(d);
    }
    // A `lakefile.lean` root, loaded through Lake's loader in this process (FR35).
    let rv_lean = rv.join("lean");
    self::write(
        &rv_lean.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage rl where\n  version := v!\"1.2.3\"\n  description := \"a lean root\"\n  keywords := #[\"a\", \"b\"]\n\nlean_lib Rl\n",
    )?;
    self::write(&rv_lean.join("Rl.lean"), "def rl := 1\n")?;
    let mut rv_wrong = Vec::new();
    for (d, cmd) in [
        (&rv_full, &["version-tags"][..]),
        (&rv_full, &["reservoir-config"]),
        (&rv_full, &["reservoir-config", "1.0.0"]),
        (&rv_plain, &["version-tags"]),
        (&rv_plain, &["reservoir-config"]),
        (&rv_lean, &["reservoir-config"]),
        (&rv_lean, &["-f", "lakefile.lean", "version-tags"]),
        (&rv_full, &["reservoir-config", "1.x"]),
        (&rv_full, &["reservoir-config", "1.0.0-"]),
    ]
    .into_iter()
    .chain(rv_patterns.iter().map(|d| (d, &["version-tags"][..])))
    {
        let _ = std::fs::remove_dir_all(d.join(".lake"));
        let native = run_in(d, &lake, cmd, &[native_env[0]])?;
        let _ = std::fs::remove_dir_all(d.join(".lake"));
        let own = run_in(d, &lake, cmd, &[native_env[0], REFERENCE])?;
        let cmd = cmd.join(" ");
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err) {
            rv_wrong.push(format!(
                "lake {cmd} in {}: slean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                d.display(),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        59,
        "lake version-tags and reservoir-config natively, as Lake's own (FR43)",
        rv_wrong.is_empty(),
        rv_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 60 of [`run`].
fn step_60(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 60. Lake's CLI errors natively (spec 031 FR11): unknown options and commands, missing and
    // unexpected arguments, unknown packages and drivers, for every command the native path runs;
    // each natively, with Lake's own output and exit code (nothing goes to Lake for them).
    let er = scratch.join("errors");
    let er_dep = er.join("dep");
    self::write(
        &er_dep.join("lakefile.toml"),
        "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    self::write(&er_dep.join("Dep.lean"), "def d := 1\n")?;
    let er_root = er.join("root");
    self::write(
        &er_root.join("lakefile.toml"),
        "name = \"root\"\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
    )?;
    self::write(&er_root.join("R.lean"), "def r := 1\n")?;
    self::write(
        &er_root.join("lint-true.toml"),
        "name = \"root\"\nbuiltinLint = true\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"R\"\n",
    )?;
    run_in(&er_root, &lake, &["update"], &native_env)?;
    let mut er_wrong = Vec::new();
    for cmd in [
        &["--bogus"][..],
        &["-Z", "build"],
        &["build", "-d"],
        &["build", "--log-level=loud"],
        &["bogus"],
        &["+foo", "build"],
        &["-v"],
        &["test", "x", "y"],
        &["test"],
        &["lint"],
        &["clean", "nope"],
        &["check-build", "x"],
        &["cache"],
        &["cache", "bogus"],
        &["cache", "clean", "x"],
        &["cache", "stage"],
        &["cache", "stage", "a"],
        &["cache", "stage", "a", "b", "c"],
        &["cache", "unstage"],
        &["cache", "add"],
        &["cache", "get", "a", "b"],
        &["cache", "put"],
        &["cache", "put-staged"],
        &["cache", "help", "get"],
        &["serve", "x"],
        &["pack", "a", "b"],
        &["upload"],
        &["script"],
        &["script", "bogus"],
        &["script", "list", "x"],
        &["script", "doc", "a", "b"],
        &["run", "nope/x"],
        &["version-tags", "x"],
        &["cache", "get", "--repo=invalid"],
        &["cache", "get", "--repo=!/invalid"],
        &["cache", "get", "--max-revs=x"],
        &["cache", "add", "a.jsonl", "--scope=s"],
        &["cache", "add", "a.jsonl", "--service=bogus"],
        &["cache", "unstage", "dir", "--repo=o/r"],
        &["cache", "services", "--service=x"],
        &["cache", "add", "missing.jsonl"],
        &["-d", "nonexist", "clean"],
        &["-f", "x.toml", "clean"],
        &["-f", "x.foo", "test"],
        &["-f", "x", "serve"],
        &["-f", "lakefile.toml", "clean", "nope"],
        &["exe"],
        &["exe", "nope"],
        &["exe", "nope/x"],
        &["exe", "@root/x"],
        &["exe", "a/b/c"],
        &["cache", "clean", "--package", "x", "--rehash"],
        &["check-build", "--old"],
        &["-d", "nonexist", "env"],
        &["-f", "x.toml", "env"],
        &["env", "--no-cache", "printenv", "LAKE_NO_CACHE"],
        &[
            "--no-cache",
            "--try-cache",
            "env",
            "printenv",
            "LAKE_NO_CACHE",
        ],
        &["serve", "--no-cache", "x"],
        &["exe", "/nope"],
        &["-f", "lint-true.toml", "check-lint"],
        &["-f", "lint-true.toml", "check-test"],
    ] {
        let native = run_in(&er_root, &lake, cmd, &[native_env[0]])?;
        let own = run_in(&er_root, &lake, cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err) {
            er_wrong.push(format!(
                "lake {}: slean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    // The same without a configuration (Lake's `resolveConfigFile` errors; `cache stage` uses the
    // system cache, then fails to open its mappings).
    let er_empty = er.join("empty");
    std::fs::create_dir_all(&er_empty).map_err(|e| e.to_string())?;
    for cmd in [
        &["clean"][..],
        &["test"],
        &["cache", "stage", "a", "b"],
        &["cache", "add", "a"],
        &["version-tags"],
        &["env", "printenv", "LAKE_CACHE_DIR"],
    ] {
        let native = run_in(&er_empty, &lake, cmd, &[native_env[0]])?;
        let own = run_in(&er_empty, &lake, cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err) {
            er_wrong.push(format!(
                "(no configuration) lake {}: slean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        60,
        "Lake's CLI errors natively, as Lake's own (FR45)",
        er_wrong.is_empty(),
        er_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 41 of [`run`].
fn step_41(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 41. `lake translate-config` natively (spec 031 FR11), against Lake's own in a copy of the
    // same workspace for each case: a `lakefile.lean` to TOML (the old configuration kept as
    // `.bak`), to an output file, a `lakefile.toml` (`-f`) to Lean (Lean's pretty printer), and
    // Lake's errors (no language, an unknown one, extra arguments, an existing output): the same
    // exit code, output and files.
    let tc = scratch.join("translate");
    let _ = std::fs::remove_dir_all(&tc);
    let tc_lean = "import Lake\nopen Lake DSL\n\npackage t where\n  version := v!\"0.1.0\"\n  leanOptions := #[⟨`pp.unicode.fun, true⟩]\n\nrequire a from git \"https://example.com/a\" @ \"main\"\n\n@[default_target]\nlean_lib T where\n  roots := #[`T]\n\nlean_exe hello where\n  root := `Main\n";
    let tc_toml = "name = \"u\"\nversion = \"0.1.0\"\ndefaultTargets = [\"U\"]\n\n[leanOptions]\npp.unicode.fun = true\n\n[[require]]\nname = \"a\"\ngit = \"https://example.com/a\"\nrev = \"main\"\n\n[[lean_lib]]\nname = \"U\"\n\n[[lean_exe]]\nname = \"hello\"\nroot = \"Main\"\n";
    let mut tc_wrong = Vec::new();
    let tc_cases: &[(&str, &[&str])] = &[
        ("toml", &["translate-config", "toml"]),
        ("output file", &["translate-config", "toml", "out.toml"]),
        (
            "toml to lean",
            &["translate-config", "lean", "-f", "u.toml"],
        ),
        ("no language", &["translate-config"]),
        ("unknown language", &["translate-config", "yaml"]),
        ("extra arguments", &["translate-config", "toml", "a", "b"]),
        ("existing output", &["translate-config", "lean"]),
    ];
    for (i, (label, args)) in tc_cases.iter().enumerate() {
        let (n, o) = (tc.join(format!("{i}")), tc.join(format!("{i}-own")));
        for d in [&n, &o] {
            self::write(&d.join("lakefile.lean"), tc_lean)?;
            self::write(&d.join("u.toml"), tc_toml)?;
        }
        let rn = run_in(&n, &lake, args, &[native_env[0]])?;
        let ro = run_in(&o, &lake, args, &[native_env[0], REFERENCE])?;
        let (own, native) = (
            o.to_string_lossy().to_string(),
            n.to_string_lossy().to_string(),
        );
        let same = |s: &str| s.replace(&own, &native);
        let files = |d: &Path| {
            let mut t = tree_bytes(d);
            t.retain(|k, _| !k.starts_with(".lake"));
            t
        };
        if (rn.code, &rn.out, &rn.err) != (ro.code, &same(&ro.out), &same(&ro.err))
            || files(&n) != files(&o)
        {
            tc_wrong.push(format!(
                "{label}: natively exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                rn.code, rn.out, rn.err, ro.code, ro.out, ro.err
            ));
        }
    }
    step(
        41,
        "lake translate-config natively, as Lake's own (FR39)",
        tc_wrong.is_empty(),
        tc_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 42 of [`run`].
fn step_42(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 42. `lake shake` natively (spec 031 FR11: in this process, inside Lean's `main`), against
    // Lake's own in a copy of Lake's own test workspace (tests/lake/tests/shake: a module with
    // unneeded and missing imports), each built first: the report for a module, `--only`,
    // `--explain`, `--gh-style`, the default targets, `--add-downstream` twice (Lake's error), an
    // out-of-date source (the check's error), `--force`, and `--fix` (the same rewritten source; and in a workspace of
    // its own, the order of two imports that it adds for one module).
    let shk_src = repo_root().join("target/lean4/tests/lake/tests/shake");
    let shk = scratch.join("shake");
    let _ = std::fs::remove_dir_all(&shk);
    let mut shk_wrong = Vec::new();
    if shk_src.join("input").is_dir() {
        let (n, o) = (shk.join("n"), shk.join("o"));
        let copy = |dir: &Path| -> Result<(), String> {
            copy_tree(&shk_src.join("input"), dir)?;
            for f in ["lakefile.toml", "lean-toolchain"] {
                if shk_src.join(f).exists() {
                    std::fs::copy(shk_src.join(f), dir.join(f)).map_err(|e| e.to_string())?;
                }
            }
            Ok(())
        };
        copy(&n)?;
        copy(&o)?;
        let own = [native_env[0], REFERENCE];
        run_in(&n, &lake, &["build"], &[native_env[0]])?;
        run_in(&o, &lake, &["build"], &own)?;
        let mut case = |label: &str, args: &[&str]| -> Result<(), String> {
            let rn = run_in(&n, &lake, args, &[native_env[0]])?;
            let ro = run_in(&o, &lake, args, &own)?;
            let (os, ns) = (
                o.to_string_lossy().to_string(),
                n.to_string_lossy().to_string(),
            );
            // (A job's `[k/N]` aside: Lake numbers jobs as they finish, so a failing job's
            // number depends on how many finished before it.)
            let same = |s: &str| {
                s.replace(&os, &ns)
                    .lines()
                    .map(without_job_number)
                    .collect::<Vec<_>>()
            };
            if (rn.code, same(&rn.out), same(&rn.err)) != (ro.code, same(&ro.out), same(&ro.err)) {
                shk_wrong.push(format!(
                    "{label}: natively exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                    rn.code, rn.out, rn.err, ro.code, ro.out, ro.err
                ));
            }
            Ok(())
        };
        case("a module", &["shake", "Main"])?;
        case("--only", &["shake", "--only", "DepMain"])?;
        case("--explain", &["shake", "Main", "--explain"])?;
        case("--gh-style", &["shake", "Main", "--gh-style"])?;
        case("default targets", &["shake"])?;
        case(
            "--add-downstream twice",
            &[
                "shake",
                "Main",
                "--add-downstream",
                "X",
                "--add-public-downstream",
                "Y",
            ],
        )?;
        let edit = |dir: &Path, add: bool| -> Result<(), String> {
            let f = dir.join("Lib/B.lean");
            let text = std::fs::read_to_string(&f).map_err(|e| e.to_string())?;
            let text = if add {
                text + "-- edited\n"
            } else {
                text.replace("-- edited\n", "")
            };
            std::fs::write(&f, text).map_err(|e| e.to_string())
        };
        edit(&n, true)?;
        edit(&o, true)?;
        case("an out-of-date source", &["shake", "Main"])?;
        case("--force", &["shake", "Main", "--force"])?;
        edit(&n, false)?;
        edit(&o, false)?;
        run_in(&n, &lake, &["build"], &[native_env[0]])?;
        run_in(&o, &lake, &["build"], &own)?;
        case("--fix", &["shake", "--fix", "Main"])?;
        let read = |d: &Path| std::fs::read_to_string(d.join("Main.lean")).unwrap_or_default();
        if read(&n) != read(&o) {
            shk_wrong.push(format!(
                "--fix: natively\n{}\nLake's own\n{}",
                read(&n),
                read(&o)
            ));
        }
    } else {
        shk_wrong.push(format!("{}: missing", shk_src.display()));
    }
    // (spec 002 FR39: `import X` and `meta import X` are equal to the order that `--fix` sorts what it adds by, and
    // Lean's `qsort` swaps them.)
    let sorted = |dir: &Path, env: &[(&str, &str)]| -> Result<String, String> {
        for (file, text) in [
            (
                "lakefile.toml",
                "name = \"both\"\ndefaultTargets = [\"Main\"]\n[[lean_lib]]\nname = \"Lib\"\n[[lean_lib]]\nname = \"Main\"\n",
            ),
            ("Lib/X.lean", "module\npublic def x : Nat := 1\n"),
            (
                "Lib/All.lean",
                "module\npublic import Lib.X\npublic meta import Lib.X\n",
            ),
            (
                "Main.lean",
                "module\nimport Lib.All\nmeta import Lib.All\ndef run : Nat := x\nmeta def expand : Nat := x\n",
            ),
        ] {
            let path = dir.join(file);
            std::fs::create_dir_all(path.parent().expect("in `dir`")).map_err(|e| e.to_string())?;
            std::fs::write(path, text).map_err(|e| e.to_string())?;
        }
        run_in(dir, lake, &["build"], env)?;
        run_in(dir, lake, &["shake", "--fix", "Main"], env)?;
        std::fs::read_to_string(dir.join("Main.lean")).map_err(|e| e.to_string())
    };
    let (natively, own) = (
        sorted(&shk.join("both/n"), &[native_env[0]])?,
        sorted(&shk.join("both/o"), &[native_env[0], REFERENCE])?,
    );
    if natively != own || !own.contains("meta import Lib.X\nimport Lib.X\n") {
        shk_wrong.push(format!(
            "--fix, two equal imports: natively\n{natively}\nLake's own\n{own}"
        ));
    }
    step(
        42,
        "lake shake natively, as Lake's own (FR40)",
        shk_wrong.is_empty(),
        shk_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 43 of [`run`].
fn step_43(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 43. `lake query` natively (spec 031 FR11: in this process, inside Lean's `main`), against
    // Lake's own in copies of Lake's own test workspace (tests/lake/tests/query: a custom target,
    // module, package and library facets, an executable, dependencies), each with its library
    // built first: text and `--json` results, the default targets, several targets, an unknown
    // target (Lake's error); the same output, exit code and log (durations cut).
    let q_src = repo_root().join("target/lean4/tests/lake/tests/query");
    let q = scratch.join("query");
    let _ = std::fs::remove_dir_all(&q);
    let mut q_wrong = Vec::new();
    if q_src.join("lakefile.lean").exists() {
        let (n, o) = (q.join("n"), q.join("o"));
        copy_tree(&q_src, &n)?;
        copy_tree(&q_src, &o)?;
        let own = [native_env[0], REFERENCE];
        run_in(&n, &lake, &["build", "lib"], &[native_env[0]])?;
        run_in(&o, &lake, &["build", "lib"], &own)?;
        for args in [
            &["query", "foo"][..],
            &["query", "foo", "--json"],
            &["query", "+A:imports"],
            &["query", "+A:transImports", "--json"],
            &["query", "+A:setup", "--json"],
            &["query", "+A:depHash"],
            &["query", ":deps"],
            &["query", ":transDeps", "--json"],
            &["query"],
            &["query", "lib:modules"],
            &["query", "a"],
            &["query", "a", "b"],
            &["query", "nosuchtarget"],
        ] {
            let rn =
                without_durations(&olean_named(run_in(&n, &lake, args, &[native_env[0]])?), &n);
            let ro = without_durations(&run_in(&o, &lake, args, &own)?, &o);
            if rn != ro {
                q_wrong.push(format!(
                    "lake {}: natively {rn:?}, Lake's own {ro:?}",
                    args.join(" ")
                ));
            }
        }
    } else {
        q_wrong.push(format!("{}: missing", q_src.display()));
    }
    step(
        43,
        "lake query natively, as Lake's own (FR50)",
        q_wrong.is_empty(),
        q_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 44 of [`run`].
fn step_44(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 44. `lake self-check` natively (spec 031 FR11): the installations and the Lean commit check
    // as Lake's own prints them, with arguments (Lake's error) and options.
    let mut sc_wrong = Vec::new();
    for args in [
        &["self-check"][..],
        &["self-check", "extra"],
        &["-q", "self-check", "--json"],
    ] {
        let rn = without_link_flags(run_in(&scratch, &lake, args, &[native_env[0]])?);
        let ro = without_link_flags(run_in(&scratch, &lake, args, &[native_env[0], REFERENCE])?);
        if (rn.code, &rn.out, &rn.err) != (ro.code, &ro.out, &ro.err) {
            sc_wrong.push(format!(
                "lake {}: natively exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                args.join(" "),
                rn.code,
                rn.out,
                rn.err,
                ro.code,
                ro.out,
                ro.err
            ));
        }
    }
    step(
        44,
        "lake self-check natively, as Lake's own (FR51)",
        sc_wrong.is_empty(),
        sc_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 45 of [`run`].
fn step_45(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 45. `lake lean` and `lake query-kind` natively (spec 031 FR11: in this process, inside Lean's
    // `main`; v4.35 adds `lake comparator` and `lake check`, v4.36 `lake samply`), against Lake's own in
    // copies of Lake's own test workspaces (tests/lake/tests/{lean,kinds}): the same output, exit
    // code and log (durations and temporary files' names cut).
    let lb_tests = repo_root().join("target/lean4/tests/lake/tests");
    let lb = scratch.join("lean-bound");
    let _ = std::fs::remove_dir_all(&lb);
    let mut lb_wrong = Vec::new();
    let cut_tmp = |s: &str| -> String {
        // `/tmp/tmp.XXXXXXXX`: `lean --setup`'s temporary file.
        let mut out = String::new();
        let mut rest = s;
        while let Some(i) = rest.find("/tmp/tmp.") {
            out.push_str(&rest[..i]);
            out.push_str("/tmp/<tmp>");
            rest = rest[i + "/tmp/tmp.".len()..]
                .trim_start_matches(|c: char| c.is_ascii_alphanumeric());
        }
        out.push_str(rest);
        out
    };
    let cases: &[(&str, &[&[&str]])] = &[
        (
            "lean",
            &[
                &["lean", "Test.lean"],
                &["lean", "Test.lean", "--", "--run", "Test.lean", "Bob"],
                &["-v", "lean", "Lib/Basic.lean"],
                &["lean"],
                &["lean", "Test.lean", "extra"],
                &["lean", "NoSuch.lean"],
            ],
        ),
        (
            "kinds",
            &[
                &["query-kind", "exe"],
                &["query-kind", "Lib:shared"],
                &[
                    "query-kind",
                    "inFile",
                    "inDir",
                    "pathTarget",
                    "dynlibTarget",
                ],
                &["query-kind", "a:b:c:d"],
            ],
        ),
    ];
    for (test, runs) in cases {
        let src = lb_tests.join(test);
        if !src.is_dir() {
            lb_wrong.push(format!("{}: missing", src.display()));
            continue;
        }
        let (n, o) = (lb.join(test).join("n"), lb.join(test).join("o"));
        copy_tree(&src, &n)?;
        copy_tree(&src, &o)?;
        if *test == "kinds" {
            for d in [&n, &o] {
                std::fs::create_dir_all(d.join("files")).map_err(|e| e.to_string())?;
                for (f, text) in [
                    ("Lib.lean", ""),
                    ("exe.lean", "def main : IO Unit := pure ()\n"),
                    ("test.txt", ""),
                ] {
                    std::fs::write(d.join("files").join(f), text).map_err(|e| e.to_string())?;
                }
            }
        }
        // Lake's own test workspaces precompile (tests/lake/tests/lean's `precompileModules`):
        // slean builds them with clang as stock Lake does here (spec 015 FR21's
        // `SLEAN_TUNE=precompile=clang`, the oracle's Lake parity, spec 040 FR50).
        let env_n = [native_env[0], ("SLEAN_TUNE", "precompile=clang")];
        let env_o = [native_env[0], REFERENCE];
        for args in *runs {
            let rn = without_durations(&run_in(&n, &lake, args, &env_n)?, &n);
            let ro = without_durations(&run_in(&o, &lake, args, &env_o)?, &o);
            // Jobs finishing in parallel take their `[k/N]` numbers and log lines in either order.
            let rn = (rn.0, cut_tmp(&rn.1), unordered_jobs(&cut_tmp(&rn.2)));
            let ro = (ro.0, cut_tmp(&ro.1), unordered_jobs(&cut_tmp(&ro.2)));
            if rn != ro {
                lb_wrong.push(format!(
                    "{test}: lake {}: natively {rn:?}, Lake's own {ro:?}",
                    args.join(" ")
                ));
            }
        }
    }
    step(
        45,
        "lake lean/query-kind natively, as Lake's own (FR52)",
        lb_wrong.is_empty(),
        lb_wrong.join("\n\n"),
    );
    Ok(())
}

/// Steps 46, 47 of [`run`].
fn steps_from_46(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 46. Reservoir requirements natively (spec 031 FR11), against Lake's own, with a mock
    // Reservoir on 127.0.0.1 (`RESERVOIR_API_URL`; each answer HTTP 200, as Lake reads only the
    // body), whose packages' Git sources are local repositories: a package, its versions, Reservoir's
    // 404, a server error, invalid JSON, JSON that is not a package, a versions lookup that fails,
    // and an unknown path (its "Not Found" page); and a closed port (`curl`'s failure). `lake update`
    // of a `lakefile.toml` root requiring the package at a `rev`, at its default branch, at a
    // `git#` version, at version ranges Reservoir has and has not, at an invalid range, and the
    // failing ones; of a `lakefile.lean` root requiring it `@ git` and `@` a range; and `lake new`
    // with the math templates (`updateManifest` of Mathlib, here the mock's): each the same exit
    // code, output (the copies' directory names aside) and manifest.
    let rsv = scratch.join("reservoir");
    let _ = std::fs::remove_dir_all(&rsv);
    let rsv_s = rsv.to_string_lossy().to_string();
    let mut rsv_wrong = Vec::new();
    let rsv_git = |dir: &Path, args: &[&str]| -> Result<String, String> {
        let o = Command::new("git")
            .args([
                "-c",
                "user.name=t",
                "-c",
                "user.email=t@t",
                "-c",
                "init.defaultBranch=master",
            ])
            .args(args)
            .current_dir(dir)
            .env("GIT_CEILING_DIRECTORIES", &rsv_s)
            .output()
            .map_err(|e| format!("git: {e}"))?;
        if o.status.success() {
            Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
        } else {
            Err(format!("git {}: {}", args.join(" "), o.status))
        }
    };
    // A package repository: a commit per tag, each tag's commit returned.
    let rsv_repo = |name: &str, tags: &[&str]| -> Result<(PathBuf, Vec<String>), String> {
        let d = rsv.join("repos").join(name);
        self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        rsv_git(&d, &["init", "-q"])?;
        let mut shas = Vec::new();
        for (i, t) in tags.iter().enumerate() {
            self::write(
                &d.join("lakefile.toml"),
                &format!("name = \"{name}\"\n\n[[lean_lib]]\nname = \"Lib{name}\"\n"),
            )?;
            self::write(
                &d.join(format!("Lib{name}.lean")),
                &format!("def x := {i}\n"),
            )?;
            rsv_git(&d, &["add", "-A"])?;
            rsv_git(&d, &["commit", "-qm", t])?;
            rsv_git(&d, &["tag", t])?;
            shas.push(rsv_git(&d, &["rev-parse", "HEAD"])?);
        }
        Ok((d, shas))
    };
    let (dep_repo, dep_shas) = rsv_repo("dep", &["v1", "v2"])?;
    let (math_repo, _) = rsv_repo("mathlib", &[slean_base::lean_release::TAG])?;
    let pkg_json = |name: &str, scope: &str, repo: &Path| -> String {
        format!(
            "{{\"data\": {{\"name\": \"{name}\", \"fullName\": \"{scope}/{name}\", \"sources\": [{{\"type\": \"git\", \"gitUrl\": \"{}\", \"host\": \"github\", \"repoUrl\": \"https://github.com/{scope}/{name}\", \"defaultBranch\": \"master\"}}]}}}}",
            in_lean(repo)
        )
    };
    let vers_json = format!(
        "{{\"data\": [{{\"version\": \"2.0.0\", \"revision\": \"{}\"}}, {{\"version\": \"1.0.0\", \"revision\": \"{}\"}}]}}",
        dep_shas[1], dep_shas[0]
    );
    let routes: Vec<(String, String)> = vec![
        (
            "/v1/packages/acme/dep".into(),
            pkg_json("dep", "acme", &dep_repo),
        ),
        ("/v1/packages/acme/dep/versions".into(), vers_json),
        (
            "/v1/packages/acme/nover".into(),
            pkg_json("nover", "acme", &dep_repo),
        ),
        (
            "/v1/packages/acme/nover/versions".into(),
            "{\"error\": {\"status\": 404, \"message\": \"no versions\"}}".into(),
        ),
        (
            "/v1/packages/leanprover-community/mathlib".into(),
            pkg_json("mathlib", "leanprover-community", &math_repo),
        ),
        (
            "/v1/packages/acme/missing".into(),
            "{\"error\": {\"status\": 404, \"message\": \"not found\"}}".into(),
        ),
        (
            "/v1/packages/acme/failing".into(),
            "{\"error\": {\"status\": 500, \"message\": \"internal error\"}}".into(),
        ),
        ("/v1/packages/acme/broken".into(), "not json".into()),
        (
            "/v1/packages/acme/odd".into(),
            "{\"data\": {\"name\": \"odd\", \"fullName\": \"acme/odd\", \"sources\": [1]}}".into(),
        ),
    ];
    let api_url = mock_reservoir(routes)?;
    // A port that nobody listens on, and that the system gives to nobody who asks for any (as it may give one that was free a moment ago):
    // `curl` cannot connect.
    let down_url = "http://127.0.0.1:1/v1".to_string();
    let toml_req = |name: &str, extra: &str| -> String {
        format!("name = \"w\"\n\n[[require]]\nname = \"{name}\"\nscope = \"acme\"\n{extra}")
    };
    let lean_req = |ver: &str| -> String {
        format!("import Lake\nopen Lake DSL\n\npackage w\n\nrequire \"acme\" / \"dep\" @ {ver}\n")
    };
    let rsv_cases: Vec<(&str, &str, String, Vec<&str>, &str)> = vec![
        (
            "rev",
            "lakefile.toml",
            toml_req("dep", "rev = \"v1\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "default-branch",
            "lakefile.toml",
            toml_req("dep", ""),
            vec!["update"],
            &api_url,
        ),
        (
            "git-version",
            "lakefile.toml",
            toml_req("dep", "version = \"git#v1\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "range",
            "lakefile.toml",
            toml_req("dep", "version = \"^1.0\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "range-missing",
            "lakefile.toml",
            toml_req("dep", "version = \"^3\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "range-invalid",
            "lakefile.toml",
            toml_req("dep", "version = \"v1\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "versions-error",
            "lakefile.toml",
            toml_req("nover", "version = \"^1.0\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "missing",
            "lakefile.toml",
            toml_req("missing", "version = \"^1.0\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "failing",
            "lakefile.toml",
            toml_req("failing", ""),
            vec!["update"],
            &api_url,
        ),
        (
            "broken",
            "lakefile.toml",
            toml_req("broken", ""),
            vec!["update"],
            &api_url,
        ),
        (
            "odd",
            "lakefile.toml",
            toml_req("odd", ""),
            vec!["update"],
            &api_url,
        ),
        (
            "unknown",
            "lakefile.toml",
            toml_req("unknown", "rev = \"v1\"\n"),
            vec!["update"],
            &api_url,
        ),
        (
            "down",
            "lakefile.toml",
            toml_req("dep", ""),
            vec!["update"],
            &down_url,
        ),
        (
            "lean-root",
            "lakefile.lean",
            lean_req("git \"v1\""),
            vec!["update"],
            &api_url,
        ),
        (
            "lean-root-range",
            "lakefile.lean",
            lean_req("\"^2.0\""),
            vec!["update"],
            &api_url,
        ),
        (
            "new-math",
            "",
            String::new(),
            vec!["new", "m", "math"],
            &api_url,
        ),
        (
            "new-math-toml",
            "",
            String::new(),
            vec!["new", "m", "math.toml"],
            &api_url,
        ),
    ];
    for (case, cfg_file, cfg, args, url) in &rsv_cases {
        let mut seen = Vec::new();
        for side in ["n", "o"] {
            let d = rsv.join(case).join(side);
            std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
            if !cfg_file.is_empty() {
                self::write(&d.join(cfg_file), cfg)?;
                self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            }
            let mut env = vec![
                native_env[0],
                ("RESERVOIR_API_URL", *url),
                ("GIT_CEILING_DIRECTORIES", rsv_s.as_str()),
                ("NO_PROXY", "127.0.0.1,localhost"),
                ("no_proxy", "127.0.0.1,localhost"),
            ];
            if side == "o" {
                env.push(REFERENCE);
            }
            let r = run_in(&d, &lake, args, &env)?;
            let ws = if case.starts_with("new") {
                d.join("m")
            } else {
                d.clone()
            };
            let manifest =
                std::fs::read_to_string(ws.join("lake-manifest.json")).unwrap_or_default();
            let dir = d.to_string_lossy().to_string();
            let same = |s: &str| s.replace(&dir, "<ws>");
            seen.push((r.code, same(&r.out), same(&r.err), same(&manifest)));
        }
        if seen[0] != seen[1] {
            rsv_wrong.push(format!(
                "{case} (lake {}): natively {:?}\nLake's own {:?}",
                args.join(" "),
                seen[0],
                seen[1]
            ));
        }
    }
    step(
        46,
        "Reservoir requirements natively, as Lake's own (FR53)",
        rsv_wrong.is_empty(),
        rsv_wrong.join("\n\n"),
    );
    // 47. `LAKE_PKG_URL_MAP` and package overrides natively (spec 031 FR11), against Lake's own,
    // on step 46's package: `lake update` of a Git requirement whose URL the map replaces (with a
    // URL nothing serves), of a Reservoir requirement the map redirects, and with a map that is not
    // JSON (Lake's error); `lake resolve-deps` from a manifest locking the package at `v1` with the
    // workspace's `.lake/package-overrides.json`, and with `--packages <file>`, each locking it at
    // `v2`. Each the same exit code, output, manifest and checked-out revision.
    let ovr = rsv.join("overrides");
    let mut ovr_wrong = Vec::new();
    let dep_url = in_lean(&dep_repo);
    let url_map = format!("{{\"dep\": \"{dep_url}\"}}");
    let entry = |sha: &str, input: &str| -> String {
        format!(
            "{{\"url\": \"{dep_url}\", \"type\": \"git\", \"subDir\": null, \"scope\": \"\", \"rev\": \"{sha}\", \"name\": \"dep\", \"manifestFile\": \"lake-manifest.json\", \"inputRev\": \"{input}\", \"inherited\": false, \"configFile\": \"lakefile.toml\"}}"
        )
    };
    let manifest_v1 = format!(
        "{{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": [{}], \"name\": \"w\", \"lakeDir\": \".lake\", \"fixedToolchain\": false}}\n",
        entry(&dep_shas[0], "v1")
    );
    let overrides_v2 = format!(
        "{{\"schemaVersion\": \"1.3.0\", \"packages\": [{}]}}\n",
        entry(&dep_shas[1], "v2")
    );
    let git_req =
        format!("name = \"w\"\n\n[[require]]\nname = \"dep\"\ngit = \"{dep_url}\"\nrev = \"v1\"\n");
    let ovr_cases: Vec<(&str, String, Vec<(&str, String)>, Vec<&str>, &str)> = vec![
        (
            "url-map-git",
            "name = \"w\"\n\n[[require]]\nname = \"dep\"\ngit = \"https://example.invalid/dep.git\"\nrev = \"v1\"\n".into(),
            Vec::new(),
            vec!["update"],
            url_map.as_str(),
        ),
        (
            "url-map-reservoir",
            "name = \"w\"\n\n[[require]]\nname = \"dep\"\nscope = \"acme\"\nrev = \"v2\"\n".into(),
            Vec::new(),
            vec!["update"],
            url_map.as_str(),
        ),
        ("url-map-invalid", git_req.clone(), Vec::new(), vec!["update"], "{\"dep\": 1}"),
        (
            "ws-overrides",
            git_req.clone(),
            vec![
                ("lake-manifest.json", manifest_v1.clone()),
                (".lake/package-overrides.json", overrides_v2.clone()),
            ],
            vec!["resolve-deps"],
            "",
        ),
        (
            "packages-option",
            git_req.clone(),
            vec![
                ("lake-manifest.json", manifest_v1.clone()),
                ("overrides.json", overrides_v2.clone()),
            ],
            vec!["resolve-deps", "--packages", "overrides.json"],
            "",
        ),
    ];
    for (case, cfg, files, args, map) in &ovr_cases {
        let mut seen = Vec::new();
        for side in ["n", "o"] {
            let d = ovr.join(case).join(side);
            self::write(&d.join("lakefile.toml"), cfg)?;
            self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            for (f, text) in files {
                self::write(&d.join(f), text)?;
            }
            let mut env = vec![
                native_env[0],
                ("RESERVOIR_API_URL", api_url.as_str()),
                ("GIT_CEILING_DIRECTORIES", rsv_s.as_str()),
                ("NO_PROXY", "127.0.0.1,localhost"),
                ("no_proxy", "127.0.0.1,localhost"),
            ];
            if !map.is_empty() {
                env.push(("LAKE_PKG_URL_MAP", map));
            }
            if side == "o" {
                env.push(REFERENCE);
            }
            let r = run_in(&d, &lake, args, &env)?;
            let manifest =
                std::fs::read_to_string(d.join("lake-manifest.json")).unwrap_or_default();
            let head =
                std::fs::read_to_string(d.join(".lake/packages/dep/.git/HEAD")).unwrap_or_default();
            let dir = d.to_string_lossy().to_string();
            let same = |s: &str| s.replace(&dir, "<ws>");
            seen.push((r.code, same(&r.out), same(&r.err), same(&manifest), head));
        }
        if seen[0] != seen[1] {
            ovr_wrong.push(format!(
                "{case} (lake {}): natively {:?}\nLake's own {:?}",
                args.join(" "),
                seen[0],
                seen[1]
            ));
        }
    }
    // (With the package's directory as its URL slean leaves the load to Lake's own code, which warns anyway.)
    let of_url = |url: &str, rev: &str| {
        format!("name = \"w\"\n\n[[require]]\nname = \"dep\"\ngit = \"{url}\"\nrev = \"{rev}\"\n")
    };
    let url = format!("file://{dep_url}");
    let gone_on = [
        ("nothing", of_url(&url, "v1")),
        ("the revision", of_url(&url, "v2")),
        ("the URL", of_url(&dep_url, "v1")),
        (
            "the kind of source",
            "name = \"w\"\n\n[[require]]\nname = \"dep\"\npath = \".lake/packages/dep\"\n".into(),
        ),
        (
            "the packages' directory",
            of_url(&url, "v1").replacen('\n', "\npackagesDir = \"others\"\n", 1),
        ),
    ];
    for (what, cfg) in &gone_on {
        let mut seen = Vec::new();
        for side in ["n", "o"] {
            let d = ovr.join("gone-on").join(what.replace(' ', "-")).join(side);
            let mut env = vec![native_env[0], ("GIT_CEILING_DIRECTORIES", rsv_s.as_str())];
            if side == "o" {
                env.push(REFERENCE);
            }
            self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            self::write(&d.join("lakefile.toml"), &of_url(&url, "v1"))?;
            let r = run_in(&d, &lake, &["update"], &env)?;
            if r.code != 0 {
                return Err(format!("lake update: {}{}", r.out, r.err));
            }
            self::write(&d.join("lakefile.toml"), cfg)?;
            let r = run_in(&d, &lake, &["resolve-deps"], &env)?;
            let dir = d.to_string_lossy().to_string();
            let same = |s: &str| s.replace(&dir, "<ws>");
            seen.push((r.code, same(&r.out), same(&r.err)));
        }
        let warns = seen[1].1.contains("manifest out of date")
            || seen[1].2.contains("manifest out of date");
        if seen[0] != seen[1] || warns == (*what == "nothing") {
            ovr_wrong.push(format!(
                "the lakefile has changed {what} since the manifest: natively {:?}\nLake's own {:?}",
                seen[0], seen[1]
            ));
        }
    }
    step(
        47,
        "LAKE_PKG_URL_MAP and package overrides natively, as Lake's own (FR53)",
        ovr_wrong.is_empty(),
        ovr_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 48 of [`run`].
fn step_48(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 48. A `lakefile.lean` workspace no build has described, run by commands other than `build`
    // (spec 031 FR11: the loader describes any command line from its load options; FR54: scripts
    // through the loader): `lake env`, `lake exe`, `lake clean`, `lake script list`/`run`/`doc`
    // and `lake run`; each the same output and exit code as stock Lake's (durations cut).
    let anyc = scratch.join("describe-any");
    let _ = std::fs::remove_dir_all(&anyc);
    let mut any_wrong = Vec::new();
    let lakefile = "import Lake\nopen Lake DSL\n\npackage w\n\nlean_lib W\n\n@[default_target]\nlean_exe hello where\n  root := `Main\n\n/-- Greets its arguments. -/\nscript greet (args) do\n  IO.println s!\"hello {args}\"\n  return 0\n";
    for side in ["n", "o"] {
        let d = anyc.join(side);
        self::write(&d.join("lakefile.lean"), lakefile)?;
        self::write(&d.join("W.lean"), "def w := 1\n")?;
        self::write(
            &d.join("Main.lean"),
            "def main : IO Unit := IO.println \"hi\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    }
    let (an, ao) = (anyc.join("n"), anyc.join("o"));
    for args in [
        &["env", "printenv", "LEAN_PATH"][..],
        &["exe", "hello"],
        &["script", "list"],
        &["script", "run", "greet", "a", "b"],
        &["run", "greet"],
        &["script", "doc", "greet"],
        &["clean"],
    ] {
        let rn = run_in(&an, &lake, args, &[native_env[0]])?;
        let ro = run_in(&ao, &lake, args, &[native_env[0], REFERENCE])?;
        let rn = without_durations(&rn, &an);
        let ro = without_durations(&ro, &ao);
        if rn != ro {
            any_wrong.push(format!(
                "lake {}: slean {rn:?}, stock Lake {ro:?}",
                args.join(" ")
            ));
        }
    }
    step(
        48,
        "commands on an undescribed lakefile.lean workspace, as Lake's own (FR35, FR54)",
        any_wrong.is_empty(),
        any_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 61 of [`run`].
fn step_61(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 61. Script test and lint drivers and builtin linting (spec 031 FR11): a `lakefile.lean`
    // package whose test and lint drivers are scripts (the description lists its scripts), run
    // with their configured arguments and those after `--`, and `lake lint --builtin-lint`; each
    // natively (Lake's own `script run`/`lint` in this process), with Lake's own output and exit
    // code. The manifest is removed before each run.
    let sd = scratch.join("script-drivers");
    self::write(
        &sd.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage sd where\n  testDriver := \"mytest\"\n  testDriverArgs := #[\"cfg1\"]\n  lintDriver := \"mylint\"\n\nlean_lib Sd\n\nscript mytest (args) do\n  IO.println s!\"test args: {args}\"\n  return 3\n\nscript mylint (args) do\n  IO.println s!\"lint args: {args}\"\n  return 0\n",
    )?;
    self::write(&sd.join("Sd.lean"), "def sd := 1\n")?;
    let mut sd_wrong = Vec::new();
    for cmd in [
        &["test"][..],
        &["test", "--", "a", "b"],
        &["lint"],
        &["lint", "--", "x"],
        &["lint", "--builtin-lint"],
    ] {
        let reset = || {
            let _ = std::fs::remove_dir_all(sd.join(".lake"));
            let _ = std::fs::remove_file(sd.join("lake-manifest.json"));
        };
        reset();
        let native = run_in(&sd, &lake, cmd, &[native_env[0]])?;
        reset();
        let own = run_in(&sd, &lake, cmd, &[native_env[0], REFERENCE])?;
        if (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err) {
            sd_wrong.push(format!(
                "lake {}: slean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                cmd.join(" "),
                native.code,
                native.out,
                native.err,
                own.code,
                own.out,
                own.err
            ));
        }
    }
    step(
        61,
        "script test and lint drivers and builtin linting natively (FR54)",
        sd_wrong.is_empty(),
        sd_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 62 of [`run`].
fn step_62(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 62. `LAKE_PKG_URL_MAP` in `lake env` (spec 031 FR11): valid maps printed as Lake prints them
    // (`Name.toString` keys, in order, a later spelling of a name replacing an earlier one) and
    // invalid ones failing with Lake's error (Lean's JSON parser's, `NameMap`'s, `Name`'s,
    // `String expected`), in and out of a workspace; each natively, with stock Lake's output and
    // exit code.
    let um = scratch.join("url-map");
    let um_ws = um.join("ws");
    self::write(&um_ws.join("lakefile.toml"), "name = \"um\"\n")?;
    std::fs::create_dir_all(um.join("bare")).map_err(|e| e.to_string())?;
    let mut um_wrong = Vec::new();
    for (dir, map) in [
        ("bare", "{\"a\":\"a\"}"),
        ("bare", "{\"b.c\":\"x\",\"a\":\"y\"}"),
        ("bare", "{\"«a»\":\"x\"}"),
        ("bare", "{\"a\":\"x\",\"«a»\":\"y\"}"),
        ("bare", "{\"a.«b.c»\":\"x\",\"_x\":\"\\u0001é\\\"\"}"),
        ("bare", "{}"),
        ("bare", "foo"),
        ("bare", "0"),
        ("bare", "[1]"),
        ("bare", "null"),
        ("bare", ""),
        ("bare", "{\"a\":1}"),
        ("bare", "{\"a\":\"a\",}"),
        ("bare", "{\"1x\":\"x\"}"),
        ("bare", "{\"x y\":\"z\"}"),
        ("bare", "{\"a\":\"a\"} trailing"),
        ("ws", "{\"a\":\"a\"}"),
        ("ws", "foo"),
    ] {
        let d = um.join(dir);
        for args in [&["env", "printenv", "LAKE_PKG_URL_MAP"][..], &["env"]] {
            let _ = std::fs::remove_file(d.join("lake-manifest.json"));
            let native = run_in(&d, &lake, args, &[native_env[0], ("LAKE_PKG_URL_MAP", map)])?;
            let native_manifest = d.join("lake-manifest.json").exists();
            let _ = std::fs::remove_file(d.join("lake-manifest.json"));
            let own = run_in(
                &d,
                &lake,
                args,
                &[native_env[0], REFERENCE, ("LAKE_PKG_URL_MAP", map)],
            )?;
            let own_manifest = d.join("lake-manifest.json").exists();
            // (Bare `lake env` prints every variable: compared for a failing map only.)
            let compare = args.len() > 1 || own.code != 0;
            if native_manifest != own_manifest
                || (compare
                    && (native.code, &native.out, &native.err) != (own.code, &own.out, &own.err))
            {
                um_wrong.push(format!(
                    "LAKE_PKG_URL_MAP={map} lake {} in {dir}: slean exit {}:\n{}{}\nLake's own exit {}:\n{}{}",
                    args.join(" "),
                    native.code,
                    native.out,
                    native.err,
                    own.code,
                    own.out,
                    own.err
                ));
            }
        }
    }
    step(
        62,
        "LAKE_PKG_URL_MAP in lake env natively, as stock Lake prints and rejects it (FR48)",
        um_wrong.is_empty(),
        um_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 63 of [`run`].
fn step_63(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 63. A cache service's artifacts downloaded when a module is restored (spec 031 FR11,
    // `resolveArtifact`): a package's outputs saved in a seed cache (`LAKE_ARTIFACT_CACHE`), served
    // by a mock S3 service, and its mappings alone recorded with the service and scope (as `lake
    // cache get --mappings-only` records them); a build without the build directory downloads
    // each artifact (`Fetched`, the downloads logged), and an artifact whose bytes do not match
    // its hash, or one the service does not have, leaves Lake's note on the mapping and the module
    // built (or failing under `--no-build`). Each natively (`.olean` artifacts, `SLEAN_PACK=0`,
    // whose names are Lake hashes) and with stock Lake's output and exit code, hashes and
    // directories aside.
    let dl = scratch.join("cache-download");
    let _ = std::fs::remove_dir_all(&dl);
    let mut dl_wrong = Vec::new();
    let hex16 = |s: &str| -> String {
        // Each run of 16 hexadecimal digits (a Lake hash) as `<h>`, and the input's 7 as `<i>`.
        let mut out = String::new();
        let b = s.as_bytes();
        let mut i = 0;
        while i < b.len() {
            let run = b[i..]
                .iter()
                .take_while(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
                .count();
            if run == 16 {
                out.push_str("<h>");
                i += 16;
            } else if run == 7 && i > 0 && b[i - 1] == b'\'' && b.get(i + 7) == Some(&b'\'') {
                out.push_str("<i>");
                i += 7;
            } else if run > 0 {
                out.push_str(&s[i..i + run]);
                i += run;
            } else {
                let ch = s[i..].chars().next().unwrap_or(' ');
                out.push(ch);
                i += ch.len_utf8();
            }
        }
        out
    };
    for case in ["ok", "mismatch", "missing", "missing-no-build"] {
        let mut outcomes = Vec::new();
        for side in ["native", "own"] {
            let root = dl.join(case).join(side);
            let ws = root.join("ws");
            self::write(
                &ws.join("lakefile.toml"),
                "name = \"dl\"\ndefaultTargets = [\"Dl\"]\n\n[[lean_lib]]\nname = \"Dl\"\n",
            )?;
            self::write(&ws.join("Dl.lean"), "import Dl.B\ndef a := b + 1\n")?;
            self::write(&ws.join("Dl/B.lean"), "def b := 1\n")?;
            let seed = root.join("seed-cache");
            let seed_s = seed.to_string_lossy().into_owned();
            let mut env: Vec<(&str, &str)> = vec![native_env[0], ("SLEAN_PACK", "0")];
            if side == "own" {
                env.push(REFERENCE);
            }
            run_in(&ws, &lake, &["update"], &env)?;
            let mut seed_env = env.clone();
            seed_env.extend([
                ("LAKE_ARTIFACT_CACHE", "true"),
                ("LAKE_CACHE_DIR", seed_s.as_str()),
            ]);
            run_in(&ws, &lake, &["build"], &seed_env)?;
            // The service: every seed artifact at `/a/dl/<hash>.art`.
            let mut routes: Vec<(String, Vec<u8>)> = Vec::new();
            let mut names: Vec<String> = std::fs::read_dir(seed.join("artifacts"))
                .map_err(|e| e.to_string())?
                .flatten()
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .collect();
            names.sort();
            for (k, n) in names.iter().enumerate() {
                let hash = n.split('.').next().unwrap_or("");
                let mut bytes =
                    std::fs::read(seed.join("artifacts").join(n)).map_err(|e| e.to_string())?;
                if case == "mismatch"
                    && n.ends_with(".ilean")
                    && k == names
                        .iter()
                        .position(|x| x.ends_with(".ilean"))
                        .unwrap_or(0)
                {
                    bytes.extend_from_slice(b" ");
                }
                if case.starts_with("missing") && n.ends_with(".c") {
                    continue;
                }
                routes.push((format!("/a/dl/{hash}.art"), bytes));
            }
            let url = mock_files(routes)?;
            let config = root.join("lake-config.toml");
            self::write(
                &config,
                &format!(
                    "[[cache.service]]\nname = \"mock\"\nkind = \"s3\"\nartifactEndpoint = \"{url}/a\"\nrevisionEndpoint = \"{url}/r\"\n"
                ),
            )?;
            // The mappings alone, with the service and scope.
            let cache = root.join("cache");
            for e in std::fs::read_dir(seed.join("outputs/dl"))
                .map_err(|e| e.to_string())?
                .flatten()
            {
                let text = std::fs::read_to_string(e.path()).map_err(|e| e.to_string())?;
                let mut v: serde_json::Value =
                    serde_json::from_str(&text).map_err(|e| e.to_string())?;
                if let Some(o) = v.as_object_mut() {
                    o.insert("service".into(), "mock".into());
                    o.insert("scope".into(), "dl".into());
                }
                self::write(
                    &cache.join("outputs/dl").join(e.file_name()),
                    &v.to_string(),
                )?;
            }
            let _ = std::fs::remove_dir_all(ws.join(".lake/build"));
            let cache_s = cache.to_string_lossy().into_owned();
            let config_s = config.to_string_lossy().into_owned();
            let mut run_env = env.clone();
            run_env.extend([
                ("LAKE_CACHE_DIR", cache_s.as_str()),
                ("LAKE_CONFIG", config_s.as_str()),
            ]);
            let args: &[&str] = if case == "missing-no-build" {
                &["build", "-v", "--no-build"]
            } else {
                &["build", "-v"]
            };
            let o = run_in(&ws, &lake, args, &run_env)?;
            let mut restored: Vec<String> = Vec::new();
            for f in [
                "lib/lean/Dl.olean",
                "lib/lean/Dl/B.olean",
                "lib/lean/Dl.ilean",
                "ir/Dl.c",
            ] {
                if ws.join(".lake/build").join(f).exists() {
                    restored.push(f.to_string());
                }
            }
            let root_s = root.to_string_lossy().into_owned();
            let host = url.trim_start_matches("http://").to_string();
            // (Each side's own mock service, its port; a build's time.)
            let norm = |s: &str| {
                let s = hex16(&s.replace(&root_s, "<root>").replace(&host, "<service>"));
                s.lines()
                    .map(|l| match (l.rfind(" ("), l.ends_with(')')) {
                        (Some(at), true)
                            if l[at + 2..l.len() - 1]
                                .trim_end_matches("ms")
                                .trim_end_matches('s')
                                .chars()
                                .all(|c| c.is_ascii_digit() || c == '.') =>
                        {
                            format!("{} (<time>)", &l[..at])
                        }
                        _ => l.to_string(),
                    })
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            outcomes.push((
                o.code,
                unordered_jobs(&norm(&o.out)),
                norm(&o.err),
                restored,
            ));
        }
        let (n, own) = (&outcomes[0], &outcomes[1]);
        if (n.0, &n.1, &n.2, &n.3) != (own.0, &own.1, &own.2, &own.3) {
            dl_wrong.push(format!(
                "{case}: slean exit {} (restored {:?}):\n{}\n{}\nLake's own exit {} ({:?}):\n{}\n{}",
                n.0, n.3, n.1, n.2, own.0, own.3, own.1, own.2
            ));
        }
    }
    step(
        63,
        "a cache service's artifacts downloaded when a module is restored, as stock Lake (FR47)",
        dl_wrong.is_empty(),
        dl_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 64 of [`run`].
fn step_64(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 64. `--old` natively (spec 031 FR11, `checkHashUpToDate'`): a module whose source changed but
    // whose artifacts are newer than it is up to date (its saved log replayed, its importers up to
    // date by hash), with and without `--no-build` and `-v`; a source newer than its artifacts is
    // rebuilt; without `--old` the edit is rebuilt. Each natively, with stock Lake's output, exit
    // code and modules rebuilt (times aside).
    let od = scratch.join("old-mode");
    let _ = std::fs::remove_dir_all(&od);
    let mut od_wrong = Vec::new();
    // (Each step: an edit of `Od/B.lean`, whether the artifacts are then made newer, the command.)
    let od_steps: Vec<(&str, bool, Vec<&str>)> = vec![
        ("def b := 2\n", true, vec!["build", "-v", "--old"]),
        ("def b := 3\n", true, vec!["build", "--old", "--no-build"]),
        ("def b := 4\n", true, vec!["build", "--old"]),
        ("def b := 5\n", false, vec!["build", "-v", "--old"]),
        ("def b := 6\n", true, vec!["build"]),
    ];
    let mut od_outcomes: Vec<Vec<(i32, String, String)>> = Vec::new();
    for side in ["native", "own"] {
        let ws = od.join(side);
        self::write(
            &ws.join("lakefile.toml"),
            "name = \"od\"\ndefaultTargets = [\"Od\"]\n\n[[lean_lib]]\nname = \"Od\"\n",
        )?;
        self::write(&ws.join("Od.lean"), "import Od.B\ndef a := b + 1\n")?;
        self::write(&ws.join("Od/B.lean"), "def b := 1\n")?;
        let mut env: Vec<(&str, &str)> = vec![native_env[0]];
        if side == "own" {
            env.push(REFERENCE);
        } else {
        }
        run_in(&ws, &lake, &["update"], &env)?;
        run_in(&ws, &lake, &["build"], &env)?;
        let mut outs = Vec::new();
        for (edit, newer, cmd) in &od_steps {
            // A second apart, so that modification times order the edit and the artifacts.
            std::thread::sleep(std::time::Duration::from_millis(1100));
            self::write(&ws.join("Od/B.lean"), edit)?;
            if *newer {
                std::thread::sleep(std::time::Duration::from_millis(1100));
                let now = std::time::SystemTime::now();
                let mut stack = vec![ws.join(".lake/build")];
                while let Some(d) = stack.pop() {
                    for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
                        let p = e.path();
                        if p.is_dir() {
                            stack.push(p);
                        } else if let Ok(f) = std::fs::File::options().append(true).open(&p) {
                            let _ = f.set_modified(now);
                        } else if let Ok(f) = std::fs::File::open(&p) {
                            let _ = f.set_modified(now);
                        }
                    }
                }
            }
            let o = run_in(&ws, &lake, cmd, &env)?;
            let ws_s = ws.to_string_lossy().into_owned();
            let strip_time = |s: &str| -> String {
                s.lines()
                    .map(|l| match (l.rfind(" ("), l.ends_with(')')) {
                        (Some(at), true)
                            if l[at + 2..l.len() - 1]
                                .trim_end_matches("ms")
                                .trim_end_matches('s')
                                .chars()
                                .all(|c| c.is_ascii_digit() || c == '.') =>
                        {
                            l[..at].to_string()
                        }
                        _ => l.to_string(),
                    })
                    .filter(|l| !l.starts_with("trace: .> "))
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            outs.push((
                o.code,
                unordered_jobs(&strip_time(&o.out.replace(&ws_s, "<ws>"))),
                strip_time(&o.err.replace(&ws_s, "<ws>")),
            ));
        }
        od_outcomes.push(outs);
    }
    for (k, (_, _, cmd)) in od_steps.iter().enumerate() {
        let (n, own) = (&od_outcomes[0][k], &od_outcomes[1][k]);
        if n != own {
            od_wrong.push(format!(
                "step {k} (lake {}): slean exit {}:\n{}\n{}\nLake's own exit {}:\n{}\n{}",
                cmd.join(" "),
                n.0,
                n.1,
                n.2,
                own.0,
                own.1,
                own.2
            ));
        }
    }
    step(
        64,
        "--old natively: a module newer than its edited source up to date, as stock Lake (FR49)",
        od_wrong.is_empty(),
        od_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 65 of [`run`].
fn step_65(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 65. `LAKE_OVERRIDE_LEAN` and a bootstrap root (`computeLakeCache`: the system cache, no
    // `LEAN_GITHASH`) in `lake env` (spec 031 FR11, `findInstall?`): Lean's installation
    // is `findLeanInstall?`'s (`LEAN_SYSROOT`, else `LEAN`'s `lean --print-prefix`), Lake's stays
    // the running one's: `LEAN`, `LEAN_SYSROOT`, `LEAN_AR`, `LEAN_CC`, `LEAN_GITHASH` (`lean
    // --githash`), `PATH` (Lake's `bin`, then Lean's) and the shared library path from Lean's, the
    // rest from Lake's; in and out of a workspace. Each natively, with stock Lake's output and
    // exit code, its own installation's directory named as slean's. (The stand-in `lean` is a
    // copy of `echo`: its answers are its arguments.)
    let ov = scratch.join("override-lean");
    let _ = std::fs::remove_dir_all(&ov);
    let ov_sys = ov.join("sysroot");
    std::fs::create_dir_all(ov_sys.join("bin")).map_err(|e| e.to_string())?;
    let echo = ["/bin/echo", "/usr/bin/echo"]
        .into_iter()
        .find(|p| Path::new(p).is_file())
        .ok_or("no echo to stand in for lean")?;
    slean_test_env::copy_program(Path::new(echo), &ov_sys.join("bin/lean"))
        .map_err(|e| e.to_string())?;
    let ov_ws = ov.join("ws");
    self::write(&ov_ws.join("lakefile.toml"), "name = \"ov\"\n")?;
    // A bootstrap root (Lean's own): the system cache, no `LEAN_GITHASH` (`computeLakeCache`).
    self::write(
        &ov.join("boot/lakefile.toml"),
        "name = \"boot\"\nbootstrap = true\n",
    )?;
    std::fs::create_dir_all(ov.join("bare")).map_err(|e| e.to_string())?;
    let ov_sys_s = ov_sys.to_string_lossy().into_owned();
    let ov_lean_s = ov_sys.join("bin/lean").to_string_lossy().into_owned();
    let stock_home = reference_lake()?
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .ok_or("no stock Lake home")?;
    let slean_home = lake
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .ok_or("no slean Lake home")?;
    let mut ov_wrong = Vec::new();
    for (dir, vars) in [
        (
            "bare",
            vec![
                ("LAKE_OVERRIDE_LEAN", "true"),
                ("LEAN_SYSROOT", ov_sys_s.as_str()),
            ],
        ),
        (
            "ws",
            vec![
                ("LAKE_OVERRIDE_LEAN", "true"),
                ("LEAN_SYSROOT", ov_sys_s.as_str()),
            ],
        ),
        (
            "bare",
            vec![("LAKE_OVERRIDE_LEAN", "1"), ("LEAN", ov_lean_s.as_str())],
        ),
        (
            "ws",
            vec![
                ("LAKE_OVERRIDE_LEAN", "true"),
                ("LEAN_SYSROOT", ov_sys_s.as_str()),
                ("LEAN_GITHASH", "abc"),
            ],
        ),
        ("boot", vec![]),
        ("boot", vec![("LAKE_CACHE_DIR", "")]),
    ] {
        let d = ov.join(dir);
        let _ = std::fs::remove_file(d.join("lake-manifest.json"));
        // (Only the variables named here: `native_env`'s `LEAN_SYSROOT` would be the override.)
        let mut c = Command::new(&lake);
        c.arg("env")
            .current_dir(&d)
            .env_remove("LEAN_SYSROOT")
            .env_remove("LEAN");
        c.envs(vars.iter().copied());
        let n = c.output().map_err(|e| e.to_string())?;
        let _ = std::fs::remove_file(d.join("lake-manifest.json"));
        let mut c = Command::new(reference_lake()?);
        c.arg("env")
            .current_dir(&d)
            .env_remove("LEAN_SYSROOT")
            .env_remove("LEAN");
        c.envs(vars.iter().copied());
        let o = c.output().map_err(|e| e.to_string())?;
        let home = |s: &str, from: &Path| {
            let canon = std::fs::canonicalize(from).unwrap_or_else(|_| from.to_path_buf());
            s.replace(&canon.to_string_lossy().into_owned(), "<home>")
                .replace(&from.to_string_lossy().into_owned(), "<home>")
        };
        let (n_out, o_out) = (
            home(&String::from_utf8_lossy(&n.stdout), &slean_home),
            home(&String::from_utf8_lossy(&o.stdout), &stock_home),
        );
        // spec 035 FR4: slean's own installation bundles no C compiler, where stock Lake's own does.
        let o_out = if slean_home
            .join("bin")
            .join(format!("clang{}", std::env::consts::EXE_SUFFIX))
            .exists()
        {
            o_out
        } else {
            let (cc, ar) = hosts_c_toolchain(&vars);
            with_hosts_c_toolchain(&o_out, Path::new("<home>"), &cc, &ar)
        };
        // spec 035 FR4, DEC-9 (DIFFERENCES.md): an installation that bundles no C compiler (the
        // stand-in's) runs the host's `CC`, else `clang` when the path has one, else `cc`, where
        // stock Lake runs `cc`.
        let n_out = if o_out.lines().any(|l| l == "LEAN_CC=cc") {
            n_out
                .lines()
                .map(|l| {
                    if l == "LEAN_CC=clang" {
                        "LEAN_CC=cc"
                    } else {
                        l
                    }
                })
                .map(|l| format!("{l}\n"))
                .collect::<String>()
        } else {
            n_out
        };
        // (Each home's own `ELAN_TOOLCHAIN`-free lines; `LEAN_GITHASH` is Lean's here, the stand-in's.)
        if (n.status.code(), &n_out) != (o.status.code(), &o_out) {
            ov_wrong.push(format!(
                "{vars:?} lake env in {dir}: slean exit {:?}:\n{n_out}{}\nLake's own exit {:?}:\n{o_out}{}",
                n.status.code(),
                String::from_utf8_lossy(&n.stderr),
                o.status.code(),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
    }
    step(
        65,
        "LAKE_OVERRIDE_LEAN in lake env natively, Lean's installation found as stock Lake finds it (FR26)",
        ov_wrong.is_empty(),
        ov_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 66 of [`run`].
fn step_66(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 66. Lake's configuration imports through slean's environment loader (spec 031 FR61, spec
    // 011): three runs each of `lake translate-config -f source.toml lean` (Lean's
    // tests/lake/tests/translateConfig: `importModulesUsingCache #[Lake]`, then Lean's pretty
    // printer, which reads Lake's DSL constants: a reused import once left them unset, and lake
    // crashed) and `lake translate-config -f source.lean toml` (the `lakefile.lean` configuration's
    // own import): each run with stock Lake's exit code, output and file.
    let img = scratch.join("config-imports");
    let _ = std::fs::remove_dir_all(&img);
    let tc_src = repo_root().join("target/lean4/tests/lake/tests/translateConfig");
    let (imn, imo) = (img.join("n"), img.join("o"));
    copy_tree(&tc_src, &imn)?;
    copy_tree(&tc_src, &imo)?;
    let img_xdg = img.join("xdg").display().to_string();
    let env_n = [native_env[0], ("XDG_CACHE_HOME", img_xdg.as_str())];
    let env_o = [native_env[0], REFERENCE];
    let mut img_wrong = Vec::new();
    for (args, out) in [
        (
            &["translate-config", "-f", "source.toml", "lean", "o.lean"][..],
            "o.lean",
        ),
        (
            &["translate-config", "-f", "source.lean", "toml", "o.toml"][..],
            "o.toml",
        ),
    ] {
        let ro = run_in(&imo, &lake, args, &env_o)?;
        let stock_file = std::fs::read_to_string(imo.join(out)).unwrap_or_default();
        let ws_n = imn.display().to_string();
        let ws_o = imo.display().to_string();
        let stock = (
            ro.code,
            ro.out.replace(&ws_o, "<ws>"),
            ro.err.replace(&ws_o, "<ws>"),
        );
        for run in 1..=3 {
            let _ = std::fs::remove_file(imn.join(out));
            let rn = run_in(&imn, &lake, args, &env_n)?;
            let file = std::fs::read_to_string(imn.join(out)).unwrap_or_default();
            let ours = (
                rn.code,
                rn.out.replace(&ws_n, "<ws>"),
                rn.err.replace(&ws_n, "<ws>"),
            );
            if ours != stock || file != stock_file {
                img_wrong.push(format!(
                    "lake {} (run {run}): {ours:?}, stock Lake's {stock:?}; the file {}",
                    args.join(" "),
                    if file == stock_file {
                        "as stock Lake's"
                    } else {
                        "differs"
                    }
                ));
            }
        }
    }
    step(
        66,
        "configuration imports through the environment loader, as stock Lake (FR61)",
        img_wrong.is_empty(),
        img_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 49 of [`run`].
fn step_49(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 49. The root's configuration in `lake update`, `resolve-deps` and `translate-config`
    // natively (spec 031 FR11, FR11, FR11, FR11): both `lakefile.lean` and `lakefile.toml` (Lake's
    // info, the Lean one used), `-f` with and without an extension, a missing one, an unsupported
    // extension, a missing `-d` directory, a decoding error, `-R` on a `lakefile.lean` root, and
    // `resolve-deps` with an argument: each the same output, exit code and manifest as Lake's own;
    // and a TOML syntax error as stock Lake v4.36.0 prints it (spec 031 FR84: slean-lake freed the
    // input context of a parse error once too often, and crashed).
    let rc = scratch.join("root-config");
    let _ = std::fs::remove_dir_all(&rc);
    let mut rc_wrong = Vec::new();
    let lean_cfg = "import Lake\nopen Lake DSL\npackage l\n";
    let rc_cases: Vec<(&str, Vec<(&str, &str)>, Vec<&str>)> = vec![
        (
            "both",
            vec![
                ("lakefile.toml", "name = \"t\"\n"),
                ("lakefile.lean", lean_cfg),
            ],
            vec!["update"],
        ),
        (
            "f-other",
            vec![("other.toml", "name = \"t\"\n")],
            vec!["-f", "other.toml", "update"],
        ),
        (
            "f-no-extension",
            vec![("cfg.toml", "name = \"t\"\n")],
            vec!["-f", "cfg", "update"],
        ),
        (
            "f-missing",
            vec![("lakefile.toml", "name = \"t\"\n")],
            vec!["-f", "nofile.toml", "update"],
        ),
        (
            "f-json",
            vec![("x.json", "{}\n")],
            vec!["-f", "x.json", "update"],
        ),
        ("no-dir", vec![], vec!["-d", "nodir", "update"]),
        (
            "decode-error",
            vec![("lakefile.toml", "name = 1\n")],
            vec!["update"],
        ),
        (
            "reconfigure",
            vec![("lakefile.lean", lean_cfg)],
            vec!["-R", "update"],
        ),
        (
            "resolve-extra",
            vec![("lakefile.toml", "name = \"t\"\n")],
            vec!["resolve-deps", "extra"],
        ),
        (
            "translate-no-dir",
            vec![],
            vec!["-d", "nodir", "translate-config", "toml"],
        ),
    ];
    for (case, files, args) in &rc_cases {
        let mut seen = Vec::new();
        for side in ["n", "o"] {
            let d = rc.join(case).join(side);
            self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            for (f, text) in files {
                self::write(&d.join(f), text)?;
            }
            let mut env = vec![native_env[0]];
            if side == "o" {
                env.push(REFERENCE);
            }
            let r = run_in(&d, &lake, args, &env)?;
            let manifest =
                std::fs::read_to_string(d.join("lake-manifest.json")).unwrap_or_default();
            let dir = d.to_string_lossy().to_string();
            let same = |s: &str| s.replace(&dir, "<ws>");
            seen.push((r.code, same(&r.out), same(&r.err), same(&manifest)));
        }
        if seen[0] != seen[1] {
            rc_wrong.push(format!(
                "{case} (lake {}): natively {:?}\nLake's own {:?}",
                args.join(" "),
                seen[0],
                seen[1]
            ));
        }
    }
    // A TOML syntax error: stock Lake v4.36.0's output, a trailing blank line included.
    let syn = rc.join("syntax-error");
    self::write(&syn.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    self::write(&syn.join("lakefile.toml"), "name = \"x\n")?;
    let r = run_in(&syn, &lake, &["update"], &[native_env[0]])?;
    let want = "error: lakefile.toml:1:9: error: unexpected '\n'; expected string\n\n";
    if (r.code, r.out.as_str(), r.err.as_str()) != (1, "", want) {
        rc_wrong.push(format!(
            "syntax error (lake update): exit {}, output {:?}{:?}; stock Lake: exit 1, {want:?}",
            r.code, r.out, r.err
        ));
    }
    step(
        49,
        "the root's configuration in update/translate natively, as Lake's own (FR45)",
        rc_wrong.is_empty(),
        rc_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 70 of [`run`].
fn step_70(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let sysroot = &check.sysroot;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 70. `setup-file`'s answers before any load on a `lakefile.lean` workspace, natively (spec
    // 031 FR55): the configuration file itself (its setup: the module `lakefile`, Lake's shared
    // library its plugin), `LAKE_INVALID_CONFIG` (its log and Lake's message, exit 1), no
    // configuration (exit 2, silently); and a file set up with its header from standard input
    // (`-`) and on the command line. Each with Lake's own output and exit
    // code.
    let sfa = scratch.join("setup-answers");
    let _ = std::fs::remove_dir_all(&sfa);
    let mut sfa_wrong = Vec::new();
    for side in ["n", "o"] {
        let d = sfa.join(side);
        self::write(
            &d.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage w\nlean_lib A\n",
        )?;
        self::write(&d.join("A.lean"), "def a := 1\n")?;
        self::write(&d.join("B.lean"), "import A\ndef b := a\n")?;
        self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    }
    self::write(&sfa.join("none").join("X.lean"), "def x := 1\n")?;
    let header = "{\"isModule\":false,\"imports\":[{\"module\":\"A\",\"importAll\":false,\"isExported\":true,\"isMeta\":false}]}";
    // (`REFERENCE` among `env`: stock Lake runs it, its toolchain named as slean's, as `run_in`.)
    let run_stdin =
        |dir: &Path, args: &[&str], env: &[(&str, &str)], input: &str| -> Result<Outcome, String> {
            use std::io::Write as _;
            let own = env.contains(&REFERENCE);
            let exe = if own { reference_lake()? } else { lake.clone() };
            let env: Vec<(&str, &str)> =
                env.iter().copied().filter(|&kv| kv != REFERENCE).collect();
            let mut child = Command::new(&exe)
                .args(args)
                .current_dir(dir)
                .env("SLEAN_CDN", "0")
                .env("SLEAN_PROOF_CACHE", "0")
                .env_remove("SLEAN_PACK")
                .env_remove("SLEAN_OFF")
                .env_remove("LAKE_INVALID_CONFIG")
                .envs(env.iter().copied())
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .map_err(|e| format!("{}: {e}", exe.display()))?;
            if let Some(mut s) = child.stdin.take() {
                let _ = s.write_all(input.as_bytes());
            }
            let o = child.wait_with_output().map_err(|e| e.to_string())?;
            let mut outcome = Outcome {
                code: o.status.code().unwrap_or(-1),
                out: String::from_utf8_lossy(&o.stdout).into_owned(),
                err: String::from_utf8_lossy(&o.stderr).into_owned(),
            };
            if own {
                let stock = exe.parent().and_then(Path::parent).unwrap_or(&exe);
                outcome.out = as_slean_toolchain(&outcome.out, stock, Path::new(&sysroot));
                outcome.err = as_slean_toolchain(&outcome.err, stock, Path::new(&sysroot));
            } else {
                outcome = olean_named(outcome);
            }
            Ok(outcome)
        };
    let (sn, so) = (sfa.join("n"), sfa.join("o"));
    let invalid_log = "lakefile.lean:1:0: error: bad configuration\n";
    let cases: Vec<(&str, Vec<&str>, Vec<(&str, &str)>, String)> = vec![
        (
            "the configuration file",
            vec!["setup-file", "lakefile.lean"],
            vec![],
            String::new(),
        ),
        (
            "LAKE_INVALID_CONFIG",
            vec!["setup-file", "A.lean"],
            vec![("LAKE_INVALID_CONFIG", invalid_log)],
            String::new(),
        ),
        (
            "a header from stdin",
            vec!["setup-file", "B.lean", "-"],
            vec![],
            format!("{header}\n"),
        ),
        (
            "a header argument",
            vec!["setup-file", "B.lean", header],
            vec![],
            String::new(),
        ),
    ];
    for (label, args, extra, input) in &cases {
        let mut env_n = vec![native_env[0]];
        env_n.extend(extra.iter().copied());
        let mut env_o = vec![native_env[0], REFERENCE];
        env_o.extend(extra.iter().copied());
        let rn = run_stdin(&sn, args, &env_n, input)?;
        let ro = run_stdin(&so, args, &env_o, input)?;
        let rn = without_durations(&rn, &sn);
        let ro = without_durations(&ro, &so);
        if rn != ro {
            sfa_wrong.push(format!("{label}: slean {rn:?}, stock Lake {ro:?}"));
        }
    }
    let none = run_stdin(
        &sfa.join("none"),
        &["setup-file", "X.lean"],
        &[native_env[0]],
        "",
    )?;
    if (none.code, none.out.as_str(), none.err.as_str()) != (2, "", "") {
        sfa_wrong.push(format!(
            "no configuration: exit {}, output {:?}{:?}; expected exit 2 silently",
            none.code, none.out, none.err
        ));
    }
    step(
        70,
        "setup-file's answers before a load, natively, as Lake's own (FR55)",
        sfa_wrong.is_empty(),
        sfa_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 71 of [`run`].
fn step_71(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 71. An import several packages provide, natively (spec 031 FR11; Lean's tests/pkg/mod_clash,
    // whose two dependencies are both named `dep`): every provider is built, and the import goes
    // through when their disambiguation hashes agree (the same module; a module system one whose
    // exported part is the same); otherwise the importer's job (or `setup-file`'s, with the file
    // named as given or by its `relLeanFile`) fails with Lake's error listing each provider's hash.
    // Each with stock Lake's output and exit code (spec 031 FR46), the hashes by their order: they are
    // of the providers' `.olean` files, whose bytes can differ from stock Lean's (DIFFERENCES.md). So
    // that no other difference hides there, each of those files is held to stock Lean's: the same
    // module (spec 001 DEC-7, DEC-9).
    let mc = scratch.join("mod-clash");
    let _ = std::fs::remove_dir_all(&mc);
    let mut mc_wrong = Vec::new();
    for side in ["n", "o"] {
        let d = mc.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"test\"\n\n[[lean_lib]]\nname = \"Test\"\n\n[[require]]\nname = \"depA\"\npath = \"depA\"\n\n[[require]]\nname = \"depB\"\npath = \"depB\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        for (dep, diff, similar) in [("depA", "foo", "A"), ("depB", "bar", "B")] {
            let p = d.join(dep);
            self::write(
                &p.join("lakefile.toml"),
                "name = \"dep\"\n\n[[lean_lib]]\nname = \"Same\"\n\n[[lean_lib]]\nname = \"Similar\"\n\n[[lean_lib]]\nname = \"Diff\"\n",
            )?;
            self::write(&p.join("Diff.lean"), &format!("def {diff} := \"{dep}\"\n"))?;
            self::write(&p.join("Same.lean"), "def same := 0\n")?;
            self::write(
                &p.join("Similar.lean"),
                &format!("module\n\npublic def similar : String := \"{similar}\"\n"),
            )?;
        }
        self::write(
            &d.join("Test").join("ImportDiff.lean"),
            "import Diff\n\ndef testDiff := foo\n",
        )?;
        self::write(
            &d.join("Test").join("ImportSame.lean"),
            "import Same\n\ndef testSame := same\n",
        )?;
        self::write(
            &d.join("Test").join("ImportSimilar.lean"),
            "module\n\nimport Similar\n\ndef testSimilar := similar\n",
        )?;
    }
    let (mn, mo) = (mc.join("n"), mc.join("o"));
    let abs_n = mn
        .join("Test")
        .join("ImportDiff.lean")
        .to_string_lossy()
        .to_string();
    let abs_o = mo
        .join("Test")
        .join("ImportDiff.lean")
        .to_string_lossy()
        .to_string();
    let mc_cases: Vec<(&str, Vec<String>, Vec<String>)> = {
        let same = |a: &[&str]| {
            let v: Vec<String> = a.iter().map(|s| s.to_string()).collect();
            (v.clone(), v)
        };
        let mut v = Vec::new();
        for (label, args) in [
            ("resolve-deps", vec!["resolve-deps"]),
            ("identical providers", vec!["build", "Test.ImportSame"]),
            ("similar providers", vec!["build", "Test.ImportSimilar"]),
            ("distinct providers", vec!["build", "Test.ImportDiff"]),
            (
                "setup-file, similar",
                vec!["setup-file", "Test/ImportSimilar.lean"],
            ),
            (
                "setup-file, distinct",
                vec!["setup-file", "Test/ImportDiff.lean"],
            ),
        ] {
            let (n, o) = same(&args);
            v.push((label, n, o));
        }
        v.push((
            "setup-file of an absolute path, distinct",
            vec!["setup-file".to_string(), abs_n.clone()],
            vec!["setup-file".to_string(), abs_o.clone()],
        ));
        v
    };
    for (label, args_n, args_o) in &mc_cases {
        let an: Vec<&str> = args_n.iter().map(String::as_str).collect();
        let ao: Vec<&str> = args_o.iter().map(String::as_str).collect();
        let rn = run_in(&mn, &lake, &an, &[native_env[0]])?;
        let ro = run_in(&mo, &lake, &ao, &[native_env[0], REFERENCE])?;
        // A module system import's parts, which slean's native build keeps in one `.slean` (spec
        // 038 FR2), named alike on both sides.
        let parts = |(code, out, err): (i32, String, String)| {
            let one = |s: String| {
                [
                    ".olean.server\"",
                    ".olean.private\"",
                    ".ir.sig\"",
                    ".ir\"",
                    ".slean\"",
                ]
                .iter()
                .fold(s, |s, p| s.replace(p, ".olean\""))
            };
            let one = |s: String| provider_hashes_by_order(&one(s));
            (code, one(out), one(err))
        };
        let rn = parts(without_durations(&rn, &mn));
        let ro = parts(without_durations(&ro, &mo));
        if rn != ro {
            mc_wrong.push(format!("{label}: slean {rn:?}, stock Lake {ro:?}"));
        }
    }
    for dep in ["depA", "depB"] {
        for module in ["Same", "Similar", "Diff"] {
            let dir = |ws: &Path| ws.join(dep).join(".lake/build/lib/lean");
            if let Err(e) = same_module(&dir(&mn), &dir(&mo), module, &mc.join("parts").join(dep)) {
                mc_wrong.push(format!("{dep}'s {module} is not stock Lean's: {e}"));
            }
        }
    }
    step(
        71,
        "an import several packages provide, natively, as Lake's own (FR56)",
        mc_wrong.is_empty(),
        mc_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 72 of [`run`].
fn step_72(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 72. Module archives natively (spec 031 FR11): `+M:ltar` and a bare module's `M:ltar` build
    // the module and pack its `.ltar` (with its hash file; verbosely, the `leantar` command its job
    // logs), a rebuild reuses it (verbosely: run), an up-to-date module whose artifacts are gone is
    // restored from its archive (verbosely: its replay, then the `leantar` command), and under
    // `--no-build` a missing archive fails its job. Each with Lake's own
    // output, exit code and build directory listing.
    let lt = scratch.join("ltar");
    let _ = std::fs::remove_dir_all(&lt);
    let mut lt_wrong = Vec::new();
    for side in ["n", "o"] {
        let d = lt.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"w\"\n[[lean_lib]]\nname = \"A\"\n",
        )?;
        self::write(&d.join("A").join("B.lean"), "def b := 2\n")?;
        self::write(&d.join("A.lean"), "import A.B\ndef a := b\n")?;
        self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    }
    let listing = |d: &Path| -> String {
        let mut out = Vec::new();
        for sub in ["lib/lean", "lib/lean/A", "ir", "ir/A"] {
            let mut names: Vec<String> = std::fs::read_dir(d.join(".lake/build").join(sub))
                .map(|rd| {
                    rd.filter_map(|e| e.ok())
                        .map(|e| e.file_name().to_string_lossy().into_owned())
                        .collect()
                })
                .unwrap_or_default();
            // The module files slean's native build keeps as one `.slean` (spec 017 FR45) and stock
            // Lake as `.olean` and IR files are left out, and so are Lake's records and the
            // `.ilean` files, which the `.slean` holds (spec 017 DEC-10, FR62, spec 031 FR117), and
            // the C a native build compiles only for a target that compiles it (spec 017 FR63), and
            // the setup files, of which it leaves none (FR102).
            names.retain(|n| {
                !(n.contains(".olean")
                    || n.ends_with(".setup.json")
                    || n.contains(".slean")
                    || n.ends_with(".ir")
                    || n.contains(".ir.")
                    || n.ends_with(".trace")
                    || n.ends_with(".hash")
                    || n.ends_with(".ilean")
                    || n.ends_with(".c"))
            });
            names.sort();
            out.push(format!("{sub}: {}", names.join(" ")));
        }
        out.join("\n")
    };
    let (ln, lo) = (lt.join("n"), lt.join("o"));
    let lt_steps: Vec<(&str, Vec<&str>, Vec<&str>)> = vec![
        ("+A:ltar", vec!["build", "+A:ltar"], vec![]),
        (
            "+A:ltar again, verbose",
            vec!["build", "+A:ltar", "-v"],
            vec![],
        ),
        ("A.B:ltar", vec!["build", "A.B:ltar"], vec![]),
        (
            "A restored from its archive",
            vec!["build", "A"],
            vec![
                "lib/lean/A.slean",
                "lib/lean/A.olean",
                "lib/lean/A.ilean",
                "lib/lean/A.ilean.hash",
                "ir/A.c",
                "ir/A.c.hash",
            ],
        ),
        // Verbosely, under `--no-build`: the replay, then the `leantar` command its job logs.
        (
            "A restored from its archive again, verbose, --no-build",
            vec!["build", "+A", "--no-build", "-v"],
            vec![
                "lib/lean/A.slean",
                "lib/lean/A.olean",
                "lib/lean/A.ilean",
                "lib/lean/A.ilean.hash",
                "ir/A.c",
                "ir/A.c.hash",
            ],
        ),
        // Packing again, verbosely: the `leantar` command logged.
        (
            "+A:ltar packed again, verbose",
            vec!["build", "+A:ltar", "-v"],
            vec!["ir/A.ltar", "ir/A.ltar.hash"],
        ),
        (
            "+A:ltar --no-build without the archive",
            vec!["build", "+A:ltar", "--no-build"],
            vec!["ir/A.ltar", "ir/A.ltar.hash"],
        ),
    ];
    for (label, args, removed) in &lt_steps {
        for d in [&ln, &lo] {
            for r in removed {
                // A module's `.slean` holds its trace (spec 017 DEC-10): gone, the module is no
                // longer up to date, as stock Lake's is without its `.trace`. Its other artifacts
                // gone, it is restored from its archive.
                if d == &ln && r.ends_with(".slean") {
                    continue;
                }
                let _ = std::fs::remove_file(d.join(".lake/build").join(r));
            }
        }
        let rn = run_in(&ln, &lake, args, &[native_env[0]])?;
        let ro = run_in(&lo, &lake, args, &[native_env[0], REFERENCE])?;
        // (A module's `.slean`, spec 017 FR45, named as stock Lake names its `.olean`; and where `leantar` reads
        // its parts, spec 031 FR132, as where stock Lean keeps them.)
        let lib = format!("-C {}", ln.join(".lake/build/lib/lean").display());
        let lent = format!("-C {}/A.ltar.", ln.join(".lake/build/ir").display());
        let as_stock = |s: &str| {
            let mut out = s.replace(".slean", ".olean");
            while let Some(at) = out.find(&lent)
                && let Some(end) = out[at + lent.len()..].find(' ')
            {
                out.replace_range(at..at + lent.len() + end, &lib);
            }
            out
        };
        let rn = Outcome {
            code: rn.code,
            out: as_stock(&rn.out),
            err: as_stock(&rn.err),
        };
        let (rn, mut ro) = (without_durations(&rn, &ln), without_durations(&ro, &lo));
        // Natively a module's artifacts all live in its `.slean` (its records and `.ilean`; no C:
        // spec 017 DEC-10, FR62, FR63), so removing the others leaves nothing to restore: stock
        // Lake's restore, its `leantar -x`, has no counterpart.
        if label.starts_with("A restored from its archive") {
            let restore = |s: &str| {
                s.lines()
                    .filter(|l| !(l.contains("/leantar ") && l.contains(" -x ")))
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            ro = (ro.0, restore(&ro.1), restore(&ro.2));
        }
        let (dn, d_o) = (listing(&ln), listing(&lo));
        if rn != ro || dn != d_o {
            lt_wrong.push(format!(
                "{label}: slean {rn:?}\n{dn}\nstock Lake {ro:?}\n{d_o}"
            ));
        }
    }
    step(
        72,
        "module archives (.ltar) natively, as Lake's own (FR57)",
        lt_wrong.is_empty(),
        lt_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 73 of [`run`].
fn step_73(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 73. `lake build` and `lake setup-file` with the root's configuration options natively (spec
    // 031 FR58): `-f` naming a TOML file (with and without its extension) or a `lakefile.lean`, a
    // missing one, an unsupported extension, a missing `-d` directory, `-J` (which only `query`
    // reads), `setup-file` of a file and of the configuration itself under `-f`, and `build
    // --update`/`-U` (the manifest updated as the workspace loads, then the build). Each with Lake's own output, exit code and manifest.
    let rf = scratch.join("root-options");
    let _ = std::fs::remove_dir_all(&rf);
    let mut rf_wrong = Vec::new();
    let toml_cfg = "name = \"t\"\ndefaultTargets = [\"A\"]\n[[lean_lib]]\nname = \"A\"\n";
    let lean_cfg = "import Lake\nopen Lake DSL\npackage t\n@[default_target] lean_lib A\n";
    let dep_cfg = "name = \"t\"\ndefaultTargets = [\"A\"]\n[[require]]\nname = \"dep\"\npath = \"dep\"\n[[lean_lib]]\nname = \"A\"\n";
    let rf_cases: Vec<(&str, Vec<(&str, &str)>, Vec<&str>)> = vec![
        (
            "-f a TOML file",
            vec![("other.toml", toml_cfg)],
            vec!["-f", "other.toml", "build"],
        ),
        (
            "-f without an extension",
            vec![("cfg.toml", toml_cfg)],
            vec!["-f", "cfg", "build"],
        ),
        (
            "-f a lakefile.lean",
            vec![("other.lean", lean_cfg)],
            vec!["-f", "other.lean", "build"],
        ),
        (
            "-f a missing file",
            vec![],
            vec!["-f", "nofile.toml", "build"],
        ),
        (
            "-f an unsupported extension",
            vec![("x.json", "{}\n")],
            vec!["-f", "x.json", "build"],
        ),
        (
            "-d a missing directory",
            vec![],
            vec!["-d", "nodir", "build"],
        ),
        ("-J", vec![("lakefile.toml", toml_cfg)], vec!["-J", "build"]),
        (
            "setup-file -f TOML",
            vec![("other.toml", toml_cfg)],
            vec!["-f", "other.toml", "setup-file", "A.lean"],
        ),
        (
            "setup-file -f Lean",
            vec![("other.lean", lean_cfg)],
            vec!["-f", "other.lean", "setup-file", "A.lean"],
        ),
        (
            "setup-file of the -f configuration",
            vec![("other.toml", toml_cfg)],
            vec!["-f", "other.toml", "setup-file", "other.toml"],
        ),
        (
            "build --update",
            vec![("lakefile.toml", dep_cfg)],
            vec!["build", "--update"],
        ),
        (
            "build -U with a target",
            vec![("lakefile.toml", dep_cfg)],
            vec!["build", "-U", "A"],
        ),
        (
            "-f build --update",
            vec![("other.toml", dep_cfg)],
            vec!["-f", "other.toml", "build", "--update"],
        ),
    ];
    for (label, files, args) in &rf_cases {
        let mut seen = Vec::new();
        for side in ["n", "o"] {
            let d = rf.join(label.replace(' ', "-")).join(side);
            self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            self::write(&d.join("A.lean"), "import Dep\ndef a := d\n")?;
            self::write(
                &d.join("dep").join("lakefile.toml"),
                "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n",
            )?;
            self::write(&d.join("dep").join("Dep.lean"), "def d := 1\n")?;
            if !files.iter().any(|(_, c)| c.contains("require")) {
                self::write(&d.join("A.lean"), "def a := 1\n")?;
            }
            for (f, text) in files {
                self::write(&d.join(f), text)?;
            }
            let env: Vec<(&str, &str)> = if side == "n" {
                vec![native_env[0]]
            } else {
                vec![native_env[0], REFERENCE]
            };
            let r = run_in(&d, &lake, args, &env)?;
            let r = if side == "n" { olean_named(r) } else { r };
            let manifest =
                std::fs::read_to_string(d.join("lake-manifest.json")).unwrap_or_default();
            let (code, out, err) = without_durations(&r, &d);
            seen.push((
                code,
                out,
                err,
                manifest.replace(&*d.to_string_lossy(), "<ws>"),
            ));
        }
        if seen[0] != seen[1] {
            rf_wrong.push(format!(
                "{label} (lake {}): slean {:?}, stock Lake {:?}",
                args.join(" "),
                seen[0],
                seen[1]
            ));
        }
    }
    step(
        73,
        "build and setup-file with -f, -J and --update natively, as Lake's own (FR58)",
        rf_wrong.is_empty(),
        rf_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 74 of [`run`].
fn step_74(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 74. Workspace loading as Lake's (spec 031 FR11, from a survey of Lean's Lake test suite):
    // manifests of versions 0.4 (refused: `resolve-deps` and `update foo` fail, a bare `update`
    // warns and rebuilds it), 0.5 (its packages directory renamed) and 0.6 (read as `ofV6`
    // converts them); a root whose name needs escaping (`«hello-world»` in the manifest); an
    // import no package provides in `setup-file` (ignored). Each with stock Lake's output, exit code
    // and manifest. And a library `needs` naming an executable the build also asks for, through
    // Lake's loader: as many `a:exe` jobs as stock Lake's (two up to v4.35.0, one since).
    let wl = scratch.join("workspace-loading");
    let _ = std::fs::remove_dir_all(&wl);
    let mut wl_wrong = Vec::new();
    let foo_req =
        "name = \"w\"\n[[require]]\nname = \"foo\"\npath = \"foo\"\n[[lean_lib]]\nname = \"A\"\n";
    let v4 = "{\"version\": 4,\n \"packagesDir\": \"lake-packages\",\n \"packages\":\n [{\"path\": {\"opts\": {}, \"name\": \"foo\", \"inherited\": false, \"dir\": \"./foo\"}}]}\n";
    let v5 = "{\"version\": 5,\n \"packagesDir\": \"lake-packages\",\n \"packages\":\n [{\"path\": {\"opts\": {}, \"name\": \"foo\", \"inherited\": false, \"dir\": \"./foo\"}}]}\n";
    let v6 = "{\"version\": 6,\n \"packagesDir\": \".lake/packages\",\n \"packages\":\n [{\"path\": {\"opts\": {}, \"name\": \"foo\", \"inherited\": false, \"dir\": \"./foo\"}}],\n \"name\": \"w\"}\n";
    let wl_cases: Vec<(&str, Vec<(&str, &str)>, Vec<Vec<&str>>)> = vec![
        (
            "a version 0.4 manifest",
            vec![("lakefile.toml", foo_req), ("lake-manifest.json", v4)],
            vec![vec!["resolve-deps"], vec!["update", "foo"], vec!["update"]],
        ),
        (
            "a version 0.5 manifest",
            vec![("lakefile.toml", foo_req), ("lake-manifest.json", v5)],
            vec![vec!["resolve-deps"], vec!["update"]],
        ),
        (
            "a version 0.6 manifest",
            vec![("lakefile.toml", foo_req), ("lake-manifest.json", v6)],
            vec![vec!["resolve-deps"], vec!["update"]],
        ),
        (
            "a name that needs escaping",
            vec![(
                "lakefile.toml",
                "name = \"hello-world\"\n[[lean_lib]]\nname = \"A\"\n",
            )],
            vec![vec!["build", "A"]],
        ),
        (
            "an import no package provides",
            vec![
                (
                    "lakefile.toml",
                    "name = \"w\"\n[[lean_lib]]\nname = \"A\"\n",
                ),
                ("ImportFoo.lean", "import Bogus\nimport A\n"),
            ],
            vec![vec!["setup-file", "ImportFoo.lean"]],
        ),
    ];
    for (label, files, runs) in &wl_cases {
        let mut seen = Vec::new();
        for side in ["n", "o"] {
            let d = wl.join(label.replace(' ', "-")).join(side);
            self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            self::write(&d.join("A.lean"), "def a := 1\n")?;
            self::write(
                &d.join("foo").join("lakefile.toml"),
                "name = \"foo\"\n[[lean_lib]]\nname = \"Foo\"\n",
            )?;
            self::write(&d.join("foo").join("Foo.lean"), "def foo := 1\n")?;
            for (f, text) in files {
                self::write(&d.join(f), text)?;
            }
            let mut outs = Vec::new();
            for args in runs {
                let env: Vec<(&str, &str)> = if side == "n" {
                    vec![native_env[0]]
                } else {
                    vec![native_env[0], REFERENCE]
                };
                let r = run_in(&d, &lake, args, &env)?;
                let r = if side == "n" { olean_named(r) } else { r };
                outs.push(without_durations(&r, &d));
            }
            let manifest = std::fs::read_to_string(d.join("lake-manifest.json"))
                .unwrap_or_default()
                .replace(&*d.to_string_lossy(), "<ws>");
            // Where the copied dependency was built: its copy, never its source.
            let built = [".lake/packages/foo/.lake", "foo/.lake"].map(|p| d.join(p).is_dir());
            seen.push((outs, manifest, built));
        }
        if seen[0] != seen[1] {
            wl_wrong.push(format!(
                "{label}: slean {:?}, stock Lake {:?}",
                seen[0], seen[1]
            ));
        }
    }
    // Lean's tests/lake/tests/15435: `needs = ["a:exe"]` and the target `a`, through the loader.
    let nd = wl.join("needs-exe");
    self::write(&nd.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    self::write(
        &nd.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\npackage test\nlean_exe a where\n  root := `A\nlean_lib NeedsElided where\n  needs := #[`@/a:exe]\n",
    )?;
    self::write(&nd.join("A.lean"), "def main : IO Unit := pure ()\n")?;
    self::write(&nd.join("NeedsElided.lean"), "def x := 1\n")?;
    let mut exe_jobs = Vec::new();
    for env in [vec![native_env[0]], vec![native_env[0], REFERENCE]] {
        let _ = std::fs::remove_dir_all(nd.join(".lake"));
        let args = ["-f", "lakefile.lean", "build", "a", "NeedsElided", "-v"];
        let r = run_in(&nd, &lake, &args, &env)?;
        let of_exe =
            |l: &&str| l.contains("] ") && (l.ends_with(" a:exe") || l.contains(" a:exe ("));
        exe_jobs.push((r.out.lines().filter(of_exe).count(), r));
    }
    let [(ours, r), (stocks, _)] = &exe_jobs[..] else {
        unreachable!("both sides")
    };
    if r.code != 0 || *ours == 0 || ours != stocks {
        wl_wrong.push(format!(
            "needs an executable the build asks for: exit {}, {ours} a:exe jobs, stock Lake {stocks}:\n{}{}",
            r.code, r.out, r.err
        ));
    }
    step(
        74,
        "workspace loading as Lake's: old manifests, escaped names, copied dependencies (FR59)",
        wl_wrong.is_empty(),
        wl_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 75 of [`run`].
fn step_75(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 75. A module whose source is missing, natively (spec 031 FR11; Lean's
    // tests/lake/tests/badImport): its job fails with Lake's error reading it, each importer whose
    // import's transitive imports cannot be computed fails with `bad import`, an executable whose
    // root does with `bad imports (see the 'X' job for details)`, `setup-file` of an importer with
    // `bad import`, and a library target with the job computation's `some modules have bad imports
    // or could not be read`. Each with stock Lake's output and exit code.
    let bi = scratch.join("bad-imports");
    let _ = std::fs::remove_dir_all(&bi);
    let mut bi_wrong = Vec::new();
    for side in ["n", "o"] {
        let d = bi.join(side);
        self::write(
            &d.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\n\npackage test\n\nlean_lib Lib where\n  globs := #[`Lib.+]\n\nlean_exe X\nlean_exe X1\n",
        )?;
        self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        self::write(&d.join("Lib").join("B.lean"), "import Lib.Bogus\n")?;
        self::write(&d.join("Lib").join("B1.lean"), "import Lib.B\n")?;
        self::write(&d.join("X.lean"), "import Lib.Bogus\n")?;
        self::write(&d.join("X1.lean"), "import Lib.B\n")?;
        let t = d.join("toml");
        self::write(
            &t.join("lakefile.toml"),
            "name = \"w\"\n[[lean_lib]]\nname = \"Lib\"\nglobs = [\"Lib.+\"]\n[[lean_lib]]\nname = \"Challenge\"\nglobs = [\"Challenge.+\"]\n",
        )?;
        self::write(&t.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        self::write(&t.join("Lib").join("B.lean"), "import Lib.Bogus\n")?;
        // (Lean's tests/lake/tests/challenge-numeric-namespace: a name that needs escaping.)
        self::write(
            &t.join("Challenge").join("12.34").join("5.lean"),
            "theorem foo : 1 + 1 = 2 := rfl\n",
        )?;
    }
    let bi_cases: Vec<(&str, &str, Vec<&str>)> = vec![
        ("an importer", "", vec!["build", "+Lib.B"]),
        ("an importer's importer", "", vec!["build", "+Lib.B1"]),
        ("an importer, verbose", "", vec!["build", "+Lib.B", "-v"]),
        ("an executable", "", vec!["build", "X"]),
        (
            "an executable importing an importer",
            "",
            vec!["build", "X1"],
        ),
        (
            "setup-file of an importer",
            "",
            vec!["setup-file", "./Lib/B.lean"],
        ),
        ("the missing module itself", "", vec!["build", "+Lib.Bogus"]),
        ("a library target", "toml", vec!["build", "Lib"]),
        (
            "a module whose name needs escaping",
            "toml",
            vec!["build", "+Challenge.«12.34».«5»"],
        ),
    ];
    for (label, sub, args) in &bi_cases {
        let (dn, d_o) = (bi.join("n").join(sub), bi.join("o").join(sub));
        let mut env = vec![native_env[0]];
        // (A module whose name has a component with a dot is not held in a `.slean` yet, Lake's own
        // build included: `.olean` files, for the name's resolution alone.)
        if label.contains("escaping") {
            env.push(("SLEAN_PACK", "0"));
        }
        let rn = run_in(&dn, &lake, args, &env)?;
        let ro = run_in(&d_o, &lake, args, &[native_env[0], REFERENCE])?;
        let (rn, ro) = (without_durations(&rn, &dn), without_durations(&ro, &d_o));
        let (rn, ro) = (without_job_numbers(rn), without_job_numbers(ro));
        if rn != ro {
            bi_wrong.push(format!(
                "{label} (lake {}): slean {rn:?}, stock Lake {ro:?}",
                args.join(" ")
            ));
        }
    }
    // A facet the native build does not know is not read as a module whose source is missing
    // (Lean's tests/lake/tests/targets): Lake's error, whoever runs it.
    {
        let args = ["build", "+Lib.B1:print_src"];
        let rn = run_in(&bi.join("n"), &lake, &args, &[native_env[0]])?;
        let ro = run_in(&bi.join("o"), &lake, &args, &[native_env[0], REFERENCE])?;
        let (rn, ro) = (
            without_job_numbers(without_durations(&rn, &bi.join("n"))),
            without_job_numbers(without_durations(&ro, &bi.join("o"))),
        );
        if rn != ro {
            bi_wrong.push(format!(
                "an unknown module facet (lake build +Lib.B1:print_src): slean {rn:?}, stock Lake {ro:?}"
            ));
        }
    }
    step(
        75,
        "a module whose source is missing, natively, as stock Lake (FR80)",
        bi_wrong.is_empty(),
        bi_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 76 of [`run`].
fn step_76(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 76. Built-in facet targets natively (spec 031 FR11): a module's object file with exports
    // (`+M:o`, verbosely, `+M:c.o.export`) and without (`+M:o.noexport`, verbosely,
    // `+M:c.o.noexport`), a library's `static` facet, an executable's `exe`, a module given by its
    // source's path (with a facet too), and an object file under `--no-build`. Each with stock Lake's output and exit code, and the same object files and
    // archives.
    let ft = scratch.join("facet-targets");
    let _ = std::fs::remove_dir_all(&ft);
    let mut ft_wrong = Vec::new();
    for side in ["n", "o"] {
        let d = ft.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"w\"\n[[lean_lib]]\nname = \"Test\"\n[[lean_exe]]\nname = \"test\"\nroot = \"Main\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        self::write(&d.join("Test").join("A.lean"), "def a := 1\n")?;
        self::write(&d.join("Test.lean"), "import Test.A\ndef t := a\n")?;
        self::write(
            &d.join("Main.lean"),
            "import Test\ndef main : IO Unit := IO.println s!\"{t}\"\n",
        )?;
    }
    let objects = |d: &Path| -> Vec<String> {
        let mut out = Vec::new();
        let mut stack = vec![d.join(".lake").join("build")];
        while let Some(p) = stack.pop() {
            for e in std::fs::read_dir(&p).into_iter().flatten().flatten() {
                let path = e.path();
                let name = path.to_string_lossy().to_string();
                if path.is_dir() {
                    stack.push(path);
                } else if name.ends_with(".o.export")
                    || name.ends_with(".o.noexport")
                    || name.ends_with(".a")
                {
                    out.push(name.replace(&*d.to_string_lossy(), "<ws>"));
                }
            }
        }
        out.sort();
        out
    };
    let (fnat, fref) = (ft.join("n"), ft.join("o"));
    let ft_cases: Vec<Vec<&str>> = vec![
        vec!["build", "+Test.A:o"],
        vec!["build", "+Test.A:o", "-v"],
        vec!["build", "+Test:c.o.export"],
        vec!["build", "+Test.A:o.noexport", "-v"],
        vec!["build", "+Test:c.o.noexport"],
        vec!["build", "Test:static"],
        vec!["build", "test:exe"],
        vec!["build", "Test/A.lean"],
        vec!["build", "Test/A.lean:c.o.noexport"],
        vec!["build", "+Test:o.export", "--no-build"],
    ];
    for args in &ft_cases {
        let rn = run_in(&fnat, &lake, args, &[native_env[0]])?;
        let ro = run_in(&fref, &lake, args, &[native_env[0], REFERENCE])?;
        // (A module's `.slean`, spec 017 FR45, named as stock Lake names its `.olean`.)
        let rn = Outcome {
            code: rn.code,
            out: rn.out.replace(".slean", ".olean"),
            err: rn.err.replace(".slean", ".olean"),
        };
        let (rn, ro) = (without_durations(&rn, &fnat), without_durations(&ro, &fref));
        let (on, oo) = (objects(&fnat), objects(&fref));
        if rn != ro || on != oo {
            ft_wrong.push(format!(
                "lake {}: slean {rn:?} {on:?}, stock Lake {ro:?} {oo:?}",
                args.join(" ")
            ));
        }
    }
    step(
        76,
        "built-in facet targets natively, as stock Lake (FR81)",
        ft_wrong.is_empty(),
        ft_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 77 of [`run`].
fn step_77(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 77. `setup-file` verbosely, natively (spec 031 FR11): every job, and the setup job with its
    // `file identified as module` for a workspace module (none for a file outside it), building and
    // then replaying the imports, the option before or after the command. Each with stock Lake's output and exit code.
    let sv = scratch.join("setup-verbose");
    let _ = std::fs::remove_dir_all(&sv);
    let mut sv_wrong = Vec::new();
    for side in ["n", "o"] {
        let d = sv.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"w\"\n[[lean_lib]]\nname = \"Lib\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        self::write(&d.join("Lib").join("A.lean"), "def a := 1\n")?;
        self::write(&d.join("Lib.lean"), "import Lib.A\ndef b := a\n")?;
        self::write(&d.join("Ext.lean"), "import Lib\n")?;
    }
    let (svn, svo) = (sv.join("n"), sv.join("o"));
    for args in [
        vec!["-v", "setup-file", "Lib.lean"],
        vec!["-v", "setup-file", "Ext.lean"],
        vec!["setup-file", "Ext.lean", "-v"],
    ] {
        let rn = run_in(&svn, &lake, &args, &[native_env[0]])?;
        let ro = run_in(&svo, &lake, &args, &[native_env[0], REFERENCE])?;
        // (A module's `.slean`, spec 017 FR45, named as stock Lake names its `.olean`.)
        let rn = Outcome {
            code: rn.code,
            out: rn.out.replace(".slean", ".olean"),
            err: rn.err.replace(".slean", ".olean"),
        };
        let (rn, ro) = (without_durations(&rn, &svn), without_durations(&ro, &svo));
        if rn != ro {
            sv_wrong.push(format!(
                "lake {}: slean {rn:?}, stock Lake {ro:?}",
                args.join(" ")
            ));
        }
    }
    step(
        77,
        "setup-file verbosely, natively, as stock Lake (FR82)",
        sv_wrong.is_empty(),
        sv_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 78 of [`run`].
fn step_78(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 78. Postponed code generation natively (spec 031 FR11; Lean's tests/lake/tests/moduleCodegen):
    // under `compiler.postponeCompile`, `lean` runs without `-c` and each module's `irArts` job runs
    // `leanir` on its `.irsetup.json`, replayed from its `.ir.trace` while up to date and rebuilt
    // when its `.ir` is gone; a module's `c` facet; an executable linking the IR's C; setup-file;
    // `--no-build`. With `.olean` files (`SLEAN_PACK=0`, as the oracle runs Lean's test): stock
    // Lake's output, exit code, `.ir.trace` and files; in native mode, the IR is `leanir`'s files
    // beside the `.slean`, its output stock Lake's but for its jobs' finishing order. Each as stock
    // Lake. `leanir`'s files are packs there, which give back the bytes that it writes with
    // `SLEAN_PACK=0` (spec 017 FR46), also to who has the module's `.olean` files beside them. The code
    // of a module that stock Lake built is Lean's files in native mode too: stock Lake takes them.
    let pp = scratch.join("postponed-native");
    let _ = std::fs::remove_dir_all(&pp);
    let mut pp_wrong = Vec::new();
    for side in ["n", "o", "native"] {
        let d = pp.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"w\"\n[leanOptions]\nexperimental.module = true\ncompiler.postponeCompile = true\n[[lean_lib]]\nname = \"A\"\n[[lean_exe]]\nname = \"e\"\nroot = \"Main\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        self::write(
            &d.join("A").join("B.lean"),
            "module\npublic def b : Nat := 2\n",
        )?;
        self::write(
            &d.join("A.lean"),
            "module\npublic import A.B\npublic def a : Nat := b + 1\n",
        )?;
        self::write(
            &d.join("Main.lean"),
            "module\nimport A\npublic def main : IO Unit := IO.println (toString a)\n",
        )?;
        self::write(&d.join("Ext.lean"), "module\npublic import A\n")?;
    }
    let (ppn, ppo, ppd) = (pp.join("n"), pp.join("o"), pp.join("native"));
    let ir_files = |d: &Path| -> Vec<String> {
        let mut out = Vec::new();
        let mut stack = vec![d.join(".lake").join("build")];
        while let Some(p) = stack.pop() {
            for e in std::fs::read_dir(&p).into_iter().flatten().flatten() {
                let path = e.path();
                let name = path.to_string_lossy().to_string();
                if path.is_dir() {
                    stack.push(path);
                } else if [".ir", ".ir.sig", ".c", ".irsetup.json", ".ir.trace"]
                    .iter()
                    .any(|x| name.ends_with(x))
                {
                    out.push(name.replace(&*d.to_string_lossy(), "<ws>"));
                }
            }
        }
        out.sort();
        out
    };
    let pp_steps: Vec<Vec<&str>> = vec![
        vec!["build", "A"],
        vec!["build", "A", "-v"],
        vec!["rm", ".lake/build/lib/lean/A.ir"],
        vec!["build", "A", "-v"],
        vec!["build", "A.B:c", "-v"],
        vec!["build", "e"],
        vec!["setup-file", "Ext.lean"],
        vec!["build", "A", "--no-build"],
    ];
    for args in &pp_steps {
        if args[0] == "rm" {
            for d in [&ppn, &ppo, &ppd] {
                let _ = std::fs::remove_file(d.join(args[1]));
            }
            continue;
        }
        let rn = run_in(&ppn, &lake, args, &[native_env[0], ("SLEAN_PACK", "0")])?;
        let ro = run_in(&ppo, &lake, args, &[native_env[0], REFERENCE])?;
        // (v4.35.0's `leanir` doesn't know the package of the module it compiles, so a program doesn't link:
        // each linker says so in its own words.)
        let said = |o: &Outcome, d: &Path| without_linker_words(without_durations(o, d));
        let (rn, ro) = (said(&rn, &ppn), said(&ro, &ppo));
        let trace = |d: &Path| {
            std::fs::read_to_string(d.join(".lake/build/lib/lean/A.ir.trace"))
                .unwrap_or_default()
                .replace(&*d.to_string_lossy(), "<ws>")
        };
        // (Stock Lake's trace logs its own `leanir`.)
        let stock_root = reference_lake()?
            .parent()
            .and_then(Path::parent)
            .map(Path::to_path_buf)
            .unwrap_or_default();
        // (slean's says which slean wrote it, spec 017 FR73. Up to v4.34 the code has no trace of its own.)
        let made = slean_base::made::trace_start();
        let own = trace(&ppn);
        if !own.starts_with(&*made) && !trace(&ppo).is_empty() {
            pp_wrong.push(format!(
                "A.ir.trace doesn't start with slean's number {made}: {own}"
            ));
        }
        let (tn, to) = (
            own.replacen(&*made, "{", 1),
            as_slean_toolchain(&trace(&ppo), &stock_root, Path::new(native_env[0].1)),
        );
        let (fnat, fref) = (ir_files(&ppn), ir_files(&ppo));
        // (slean's objects come from the modules' IR, spec 017 FR64, with `.olean` files too, so
        // its jobs finish in another order, as in native mode below.)
        if finishing_order_aside(&rn) != finishing_order_aside(&ro) || tn != to || fnat != fref {
            pp_wrong.push(format!(
                "lake {}: slean {rn:?} {fnat:?}, stock Lake {ro:?} {fref:?}{}",
                args.join(" "),
                if tn != to {
                    format!("\nA.ir.trace natively:\n{tn}\nstock:\n{to}")
                } else {
                    String::new()
                }
            ));
        }
        // Native mode: the same output with `.slean` files (the setup's import paths name the
        // `.slean` in place of its `.olean` parts, spec 017 FR45, and `leanir`'s IR files).
        if args[0] != "setup-file" {
            let rd = run_in(&ppd, &lake, args, &[native_env[0]])?;
            let rd = Outcome {
                code: rd.code,
                out: rd.out.replace(".slean", ".olean"),
                err: rd.err.replace(".slean", ".olean"),
            };
            // (Both name their workspace `<ws>`; the native build's objects come from the
            // modules' IR, spec 017 FR64, so its jobs finish in another order.)
            let rd = said(&rd, &ppd);
            if finishing_order_aside(&rd) != finishing_order_aside(&ro) {
                pp_wrong.push(format!(
                    "lake {} in native mode: {rd:?}, stock Lake {ro:?}",
                    args.join(" ")
                ));
            }
        }
    }
    let lib = |d: &Path| d.join(".lake/build/lib/lean");
    let is_code = |f: &str| {
        let (pack, file) = (lib(&ppd).join(f), lib(&ppn).join(f));
        holds_code(&pack) && slean_pack::adapter::held_part_file(&pack) == std::fs::read(file).ok()
    };
    if !(lib(&ppd).join("A.slean").is_file()
        && !lib(&ppd).join("A.olean").exists()
        && ["A.ir.sig", "A.ir"].into_iter().all(is_code))
    {
        pp_wrong.push(format!(
            "native mode: no A.slean with leanir's A.ir.sig and A.ir beside it, packs of what is in those of \
             SLEAN_PACK=0: {:?}",
            ir_files(&ppd)
        ));
    }
    for f in ["A.olean", "A.olean.server", "A.olean.private"] {
        let (from, to) = (lib(&ppn).join(f), lib(&ppd).join(f));
        std::fs::copy(&from, to).map_err(|e| format!("{}: {e}", from.display()))?;
    }
    let checker = ["env", "leanchecker", "--fresh", "A"];
    let checked = run_in(&ppd, &lake, &checker, &[native_env[0]])?;
    if checked.code != 0 {
        pp_wrong.push(format!(
            "leanchecker, A.olean beside the packs: {checked:?}"
        ));
    }
    // The code of a module that stock Lake built, made again. (Before v4.36.0 `leanir` is part of the module's own
    // build, so all of the module is made again, as packs; and stock Lake can't link such a module's program.)
    let alone = slean_base::lean_release::MINOR >= 36;
    let code = lib(&ppo).join("A.ir");
    std::fs::remove_file(&code).map_err(|e| format!("{}: {e}", code.display()))?;
    let ours = run_in(&ppo, &lake, &["build", "A"], &[native_env[0]])?;
    let packs = [lib(&ppo).join("A.slean").is_file(), holds_code(&code)];
    let main = "module\nimport A\npublic def main : IO Unit := IO.println (toString (a + 1))\n";
    self::write(&ppo.join("Main.lean"), main)?;
    let (target, last) = if alone {
        (["exe", "e"], "4\n")
    } else {
        (["build", "A"], "")
    };
    let theirs = run_in(&ppo, &lake, &target, &[native_env[0], REFERENCE])?;
    let goes_on =
        theirs.code == 0 && theirs.out.ends_with(last) && code.is_file() && !holds_code(&code);
    if ours.code != 0 || packs != [!alone; 2] || !goes_on {
        pp_wrong.push(format!(
            "stock Lake after slean made the code of a module that it had built (packs: {packs:?}): {ours:?}\n\
             {theirs:?}"
        ));
    }
    step(
        78,
        "postponed code generation natively, as stock Lake (FR83)",
        pp_wrong.is_empty(),
        pp_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 79 of [`run`].
fn step_79(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 79. Lean's frontend initialized only when needed (spec 031 FR85 step 2.0): on a lakefile.toml
    // workspace, `lake --version`, `lake env`, `lake setup-file` and builds leave the frontend's
    // module initializers deferred (`SLEAN_LOG=lake-init`: `deferred <n>`, never `frontend
    // initialized`); a lakefile.lean workspace, whose configuration Lake elaborates, initializes it.
    // Each with stock Lake's output and exit code.
    let li = scratch.join("lazy-init");
    let _ = std::fs::remove_dir_all(&li);
    let mut li_wrong = Vec::new();
    let li_log = li.join("init.log");
    let li_log_arg = format!("lake-init={}", li_log.to_string_lossy());
    for side in ["n", "o"] {
        let t = li.join(side).join("toml");
        self::write(
            &t.join("lakefile.toml"),
            "name = \"w\"\n[[lean_lib]]\nname = \"A\"\n",
        )?;
        self::write(&t.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        self::write(&t.join("A.lean"), "def a := 1\n")?;
        let l = li.join(side).join("lean");
        self::write(
            &l.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage w\nlean_lib A\n",
        )?;
        self::write(&l.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        self::write(&l.join("A.lean"), "def a := 1\n")?;
    }
    let li_cases: Vec<(&str, Vec<&str>, bool)> = vec![
        ("toml", vec!["--version"], false),
        ("toml", vec!["env", "true"], false),
        ("toml", vec!["setup-file", "A.lean"], false),
        ("toml", vec!["build", "A"], false),
        ("toml", vec!["build", "A"], false),
        ("lean", vec!["build", "A"], true),
    ];
    for (sub, args, frontend) in &li_cases {
        let _ = std::fs::remove_file(&li_log);
        let (dn, d_o) = (li.join("n").join(sub), li.join("o").join(sub));
        let rn = run_in(
            &dn,
            &lake,
            args,
            &[native_env[0], ("SLEAN_LOG", li_log_arg.as_str())],
        )?;
        let log = std::fs::read_to_string(&li_log).unwrap_or_default();
        let ro = run_in(&d_o, &lake, args, &[native_env[0], REFERENCE])?;
        let rn = Outcome {
            code: rn.code,
            out: rn.out.replace(".slean", ".olean"),
            err: rn.err.replace(".slean", ".olean"),
        };
        let (rn, ro) = (without_durations(&rn, &dn), without_durations(&ro, &d_o));
        let deferred = log.lines().any(|l| l.starts_with("deferred "));
        let initialized = log.lines().any(|l| l == "frontend initialized");
        if rn != ro || !deferred || initialized != *frontend {
            li_wrong.push(format!(
                "lake {} ({sub}): {rn:?}, init log {log:?} (frontend expected: {frontend}), stock Lake {ro:?}",
                args.join(" ")
            ));
        }
    }
    step(
        79,
        "Lean's frontend initialized only when a lakefile.lean needs it (FR85)",
        li_wrong.is_empty(),
        li_wrong.join("\n\n"),
    );
    Ok(())
}

/// Step 80 of [`run`].
fn step_80(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 80. A module imported for its runtime only skips its runtime declarations' initializers; a
    // later module of the same `lean --lake-worker` that imports it at compile time runs them
    // (spec 031 FR66): `B`'s `meta import` of the module registering `MyCls`'s deriving handler
    // derives with it after `A`'s plain `import` of it, as stock Lake's own `lean` processes do.
    // Red first: "No deriving handlers have been implemented for class `MyCls`" (verso's
    // `Plausible.Shrinkable`, Arklib's `aesop_finsetNonempty` simp extension).
    let wi = scratch.join("worker-inits");
    let _ = std::fs::remove_dir_all(&wi);
    for side in ["n", "o"] {
        let d = wi.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"B\"]\n[[lean_lib]]\nname = \"Dep\"\n[[lean_lib]]\nname = \"A\"\n[[lean_lib]]\nname = \"B\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        self::write(
            &d.join("Dep/Cls.lean"),
            "module\n\npublic section\n\nclass MyCls (α : Type) where\n  tag : Nat\n\nend\n",
        )?;
        self::write(
            &d.join("Dep/Handler.lean"),
            "module\n\nimport Lean.Elab.Deriving.Basic\npublic import Dep.Cls\n\nopen Lean Elab Command\n\n\
             def mkMyClsHandler (declNames : Array Name) : CommandElabM Bool := do\n  for n in declNames do\n    \
             elabCommand (← `(instance : MyCls $(mkIdent n) := ⟨42⟩))\n  return true\n\n\
             initialize\n  registerDerivingHandler ``MyCls mkMyClsHandler\n",
        )?;
        self::write(&d.join("Dep.lean"), "module\n\npublic import Dep.Handler\n")?;
        self::write(
            &d.join("A.lean"),
            "module\n\npublic import Dep\n\npublic def a : Nat := 1\n",
        )?;
        self::write(
            &d.join("B.lean"),
            "module\n\npublic import A\npublic meta import Dep\n\nstructure Foo where\n  x : Nat\n\n\
             deriving instance MyCls for Foo\n\n#eval (MyCls.tag Foo)\n",
        )?;
    }
    let (dn, d_o) = (wi.join("n"), wi.join("o"));
    let rn = run_in(&dn, &lake, &["build"], &native_env)?;
    let ro = run_in(&d_o, &lake, &["build"], &[native_env[0], REFERENCE])?;
    let rn = Outcome {
        code: rn.code,
        out: rn.out.replace(".slean", ".olean"),
        err: rn.err.replace(".slean", ".olean"),
    };
    let (rn, ro) = (without_durations(&rn, &dn), without_durations(&ro, &d_o));
    step(
        80,
        "a worker runs initializers an earlier import skipped (FR66)",
        rn.0 == 0 && rn.1.contains("B.lean:11:0: 42") && rn == ro,
        format!("slean's lake: {rn:?}\nstock Lake: {ro:?}"),
    );
    Ok(())
}

/// Step 81 of [`run`].
fn step_81(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let olean_env = check.olean_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 81. A worker's later module is written as a `lean` of its own writes it (spec 031 FR66,
    // spec 011 FR32): `M1` imports `ExtB`, whose `initialize` registers a persistent extension, so
    // the worker registers that one first; `M2` imports `ExtA` (registering another) and then `M1`,
    // and its `.olean` lists `ExtA`'s extension's entries first, as a fresh `lean` does. One worker
    // runs every module (`LEAN_NUM_THREADS=1`); the control retires each worker after its first
    // module (`SLEAN_TUNE=lake-worker-rss-mib=0`). Red first: `orderB`'s entries came first (a
    // worker that ran Mathlib.Order.Defs.PartialOrder wrote Mathlib.Order.BoundedOrder.Basic's
    // `.olean` files with `ToDual.translations` before `Push.pushExt`).
    let eo = scratch.join("ext-order");
    let _ = std::fs::remove_dir_all(&eo);
    for side in ["worker", "fresh"] {
        let d = eo.join(side);
        self::write(
            &d.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"M2\"]\n[[lean_lib]]\nname = \"ExtA\"\n[[lean_lib]]\nname = \"ExtB\"\n\
             [[lean_lib]]\nname = \"M1\"\n[[lean_lib]]\nname = \"M2\"\n",
        )?;
        self::write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        for x in ["A", "B"] {
            self::write(
                &d.join(format!("Ext{x}.lean")),
                &format!(
                    "import Lean.Environment\nopen Lean\n\
                     initialize order{x} : PersistentEnvExtension Name Name Unit ←\n  \
                     registerPersistentEnvExtension {{\n    mkInitial := pure ()\n    \
                     addImportedFn := fun _ => pure ()\n    addEntryFn := fun s _ => s\n    \
                     exportEntriesFn := fun _ => #[`order{x}]\n  }}\n"
                ),
            )?;
        }
        self::write(&d.join("M1.lean"), "import ExtB\n")?;
        self::write(&d.join("M2.lean"), "import ExtA\nimport M1\n")?;
    }
    let one_worker = [("LEAN_NUM_THREADS", "1"), olean_env[0], olean_env[1]];
    let fresh = [
        ("LEAN_NUM_THREADS", "1"),
        ("SLEAN_TUNE", "lake-worker-rss-mib=0"),
        olean_env[0],
        olean_env[1],
    ];
    let rw = run_in(&eo.join("worker"), &lake, &["build"], &one_worker)?;
    let rf = run_in(&eo.join("fresh"), &lake, &["build"], &fresh)?;
    let m2 = |side: &str| std::fs::read(eo.join(side).join(".lake/build/lib/lean/M2.olean")).ok();
    let (mw, mf) = (m2("worker"), m2("fresh"));
    step(
        81,
        "a worker's later module is a fresh lean's (FR66)",
        rw.code == 0 && rf.code == 0 && mw.is_some() && mw == mf,
        format!(
            "one worker: exit {}\n{}{}\nfresh workers: exit {}\n{}{}\nM2.olean: {} bytes (one worker), {} (fresh)",
            rw.code,
            rw.out,
            rw.err,
            rf.code,
            rf.out,
            rf.err,
            mw.as_ref().map_or(0, Vec::len),
            mf.as_ref().map_or(0, Vec::len)
        ),
    );
    Ok(())
}

/// Step 82 of [`run`].
fn step_82(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let sysroot = &check.sysroot;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 82. A worker's later run sees a package's process-wide state as a fresh `lean` does (spec
    // 031 FR66): `Use` imports only `Base`, whose `initialize` makes `ref`; after the same
    // `lean --lake-worker` ran `M`, which imports `Decl` (its `initialize` pushes to `ref`), `Use`
    // still finds `ref` empty. Driven request by request, in this order, so Lake's scheduling
    // plays no part. Red first: "leaked: #[1]" (Mathlib's `declare_aesop_rule_sets [SetLike]`
    // left `aesop_SetLike` among Aesop's default rule sets for modules that do not import it).
    let ws = scratch.join("worker-state");
    let _ = std::fs::remove_dir_all(&ws);
    self::write(
        &ws.join("lakefile.toml"),
        "name = \"w\"\n[[lean_lib]]\nname = \"Base\"\n[[lean_lib]]\nname = \"Decl\"\n\
         [[lean_lib]]\nname = \"M\"\n[[lean_lib]]\nname = \"Use\"\n",
    )?;
    self::write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    self::write(
        &ws.join("Base.lean"),
        "initialize ref : IO.Ref (Array Nat) ← IO.mkRef #[]\n",
    )?;
    self::write(
        &ws.join("Decl.lean"),
        "import Base\n\ninitialize ref.modify (·.push 1)\n",
    )?;
    self::write(&ws.join("M.lean"), "import Decl\n\n#eval (1 : Nat)\n")?;
    self::write(
        &ws.join("Use.lean"),
        "import Base\n\n#eval show IO Unit from do\n  let xs ← ref.get\n  \
         unless xs.isEmpty do throw <| IO.userError s!\"leaked: {xs}\"\n",
    )?;
    let mut ws_wrong = Vec::new();
    let mut setups = Vec::new();
    for m in ["M", "Use"] {
        let o = run_in(
            &ws,
            &lake,
            &["setup-file", &format!("{m}.lean")],
            &native_env,
        )?;
        let setup = ws.join(format!("{m}.setup.json"));
        if o.code != 0 {
            ws_wrong.push(format!("lake setup-file {m}.lean: {}{}", o.out, o.err));
        }
        self::write(&setup, &o.out)?;
        setups.push(setup);
    }
    let lean = Path::new(&sysroot).join("bin").join("lean");
    if ws_wrong.is_empty() {
        // The control: `Use` in a `lean` of its own.
        let mut own = vec!["env".to_string(), lean.to_string_lossy().into_owned()];
        own.extend(setup_args("Use"));
        let own: Vec<&str> = own.iter().map(String::as_str).collect();
        let alone = run_in(&ws, &lake, &own, &native_env)?;
        if alone.code != 0 {
            ws_wrong.push(format!("Use in its own lean: {}{}", alone.out, alone.err));
        }
        match lake_worker_session(
            &lake,
            &lean,
            &ws,
            &native_env,
            &[setup_args("M"), setup_args("Use")],
        ) {
            Ok(answers) => {
                if answers.len() != 2 {
                    ws_wrong.push(format!("{} answers to 2 requests", answers.len()));
                }
                for (m, a) in ["M", "Use"].iter().zip(&answers) {
                    match a {
                        WorkerAnswer::Ran { exit: 0, .. } => {}
                        WorkerAnswer::Ran {
                            exit,
                            stdout,
                            stderr,
                            ..
                        } => ws_wrong
                            .push(format!("{m} in the worker: exit {exit}\n{stdout}{stderr}")),
                        WorkerAnswer::Declined(why) => {
                            ws_wrong.push(format!("{m} declined by the worker: {why}"))
                        }
                    }
                }
            }
            Err(e) => ws_wrong.push(e),
        }
    }
    step(
        82,
        "a worker's run keeps no earlier run's package state (FR66)",
        ws_wrong.is_empty(),
        ws_wrong.join("\n"),
    );
    Ok(())
}

/// Step 83 of [`run`].
fn step_83(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let lean = &check.lake.with_file_name("lean");
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 83. A worker's later run sees none of what an earlier run's elaboration changed (spec 031
    // FR66): `Def`'s `#eval` sets the IO.Ref that `Counter`'s `initialize` makes to 1; `Use`,
    // which imports `Def` and runs after it in the same worker, still
    // finds it at 0, as a `lean` of its own does. Driven request by request, in this order. Red
    // first: "elaboration state leaked: 1" (tests/pkg/lazy_parser on v4.37: `Use` counted the
    // evaluation of a parser that `Def`'s elaboration forced).
    let es = scratch.join("elab-state");
    let _ = std::fs::remove_dir_all(&es);
    self::write(
        &es.join("lakefile.toml"),
        "name = \"w\"\n[[lean_lib]]\nname = \"Counter\"\n[[lean_lib]]\nname = \"Def\"\n\
         [[lean_lib]]\nname = \"Use\"\n",
    )?;
    self::write(&es.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    self::write(
        &es.join("Counter.lean"),
        "initialize counter : IO.Ref Nat ← IO.mkRef 0\n",
    )?;
    self::write(
        &es.join("Def.lean"),
        "import Counter\n\n#eval counter.set 1\n",
    )?;
    self::write(
        &es.join("Use.lean"),
        "import Def\n\n#eval show IO Unit from do\n  let n ← counter.get\n  \
         unless n == 0 do throw <| IO.userError s!\"elaboration state leaked: {n}\"\n",
    )?;
    let mut es_wrong = Vec::new();
    for m in ["Def", "Use"] {
        let o = run_in(
            &es,
            &lake,
            &["setup-file", &format!("{m}.lean")],
            &native_env,
        )?;
        if o.code != 0 {
            es_wrong.push(format!("lake setup-file {m}.lean: {}{}", o.out, o.err));
        }
        self::write(&es.join(format!("{m}.setup.json")), &o.out)?;
    }
    if es_wrong.is_empty() {
        // The control: `Use` in a `lean` of its own.
        let mut own = vec!["env".to_string(), lean.to_string_lossy().into_owned()];
        own.extend(setup_args("Use"));
        let own: Vec<&str> = own.iter().map(String::as_str).collect();
        let alone = run_in(&es, &lake, &own, &native_env)?;
        if alone.code != 0 {
            es_wrong.push(format!("Use in its own lean: {}{}", alone.out, alone.err));
        }
        match lake_worker_session(
            &lake,
            &lean,
            &es,
            &native_env,
            &[setup_args("Def"), setup_args("Use")],
        ) {
            Ok(answers) => {
                if answers.len() != 2 {
                    es_wrong.push(format!("{} answers to 2 requests", answers.len()));
                }
                for (m, a) in ["Def", "Use"].iter().zip(&answers) {
                    match a {
                        // The answer reports the most memory the run's child held.
                        WorkerAnswer::Ran {
                            exit: 0, peak: 0, ..
                        } => es_wrong.push(format!("{m}: no peak memory in the answer")),
                        WorkerAnswer::Ran { exit: 0, .. } => {}
                        WorkerAnswer::Ran {
                            exit,
                            stdout,
                            stderr,
                            ..
                        } => es_wrong
                            .push(format!("{m} in the worker: exit {exit}\n{stdout}{stderr}")),
                        WorkerAnswer::Declined(why) => {
                            es_wrong.push(format!("{m} declined by the worker: {why}"))
                        }
                    }
                }
            }
            Err(e) => es_wrong.push(e),
        }
    }
    step(
        83,
        "a worker's run keeps no earlier run's elaboration (FR66)",
        es_wrong.is_empty(),
        es_wrong.join("\n"),
    );
    Ok(())
}

/// Step 84 of [`run`].
fn step_84(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let sysroot = &check.sysroot;
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 84. A `lean` run is its own process (spec 044 FR23): after an edit it reads the module as it is
    // built now. A package of more than 64 modules keeps them in one package pack; an edited one's
    // own pack overrides it there, the package pack unchanged. A `lean` that shared a process with
    // earlier runs kept their import while every file it had read was unchanged: it read the old
    // module, accepted a theorem that had become false, and `lean -o` wrote a module from which
    // `False` follows with no axiom.
    let own = scratch.join("own-process");
    let _ = std::fs::remove_dir_all(&own);
    let mut own_wrong = Vec::new();
    self::write(
        &own.join("lakefile.toml"),
        "name = \"bg\"\ndefaultTargets = [\"Bg\"]\n[[lean_lib]]\nname = \"Bg\"\nglobs = [\"Bg.+\"]\n",
    )?;
    self::write(&own.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    for k in 1..=70 {
        self::write(
            &own.join(format!("Bg/M{k}.lean")),
            &format!("def Bg.m{k} : Nat := {k}\n"),
        )?;
    }
    let limit = |n: u32| {
        format!("def Bg.limit : Nat := {n}\n\ntheorem Bg.limit_eq : Bg.limit = {n} := rfl\n")
    };
    self::write(&own.join("Bg/Step.lean"), &limit(3))?;
    self::write(
        &own.join("C.lean"),
        "import Bg.Step\n\n#eval Bg.limit\n\ntheorem now : Bg.limit = 3 := Bg.limit_eq\n",
    )?;
    let cache = own.join("cache");
    let cache_s = cache.to_string_lossy();
    let env = [
        ("LEAN_SYSROOT", sysroot.as_str()),
        ("XDG_CACHE_HOME", cache_s.as_ref()),
    ];
    let c = |args: &[&str]| run_in(&own, &lake, &[&["env", "lean"], args].concat(), &env);
    let built = run_in(&own, &lake, &["build"], &env)?;
    if built.code != 0 {
        own_wrong.push(format!(
            "lake build: exit {}\n{}{}",
            built.code, built.out, built.err
        ));
    } else {
        for run in 1..=3 {
            let o = c(&["C.lean"])?;
            if o.code != 0 || !o.out.contains("3") {
                own_wrong.push(format!(
                    "run {run} before the edit: exit {}\n{}{}",
                    o.code, o.out, o.err
                ));
            }
        }
        self::write(&own.join("Bg/Step.lean"), &limit(4))?;
        let rebuilt = run_in(&own, &lake, &["build"], &env)?;
        let after = c(&["C.lean"])?;
        if rebuilt.code != 0
            || after.code == 0
            || !after.out.contains("4\n")
            || !after.out.to_lowercase().contains("type mismatch")
        {
            own_wrong.push(format!(
                "after `Bg.limit` became 4 (its build: exit {}), `C.lean` must print 4 and refuse \
                 `now`: exit {}\n{}{}",
                rebuilt.code, after.code, after.out, after.err
            ));
        }
        let out = c(&["-o", "C.olean", "C.lean"])?;
        if out.code == 0 || own.join("C.olean").exists() {
            own_wrong.push(format!(
                "`lean -o C.olean C.lean` after the edit must fail and write nothing: exit {}\n{}{}",
                out.code, out.out, out.err
            ));
        }
    }
    step(
        84,
        "a `lean` run reads what is built now, in a process of its own (spec 044 FR23)",
        own_wrong.is_empty(),
        own_wrong.join("\n"),
    );
    Ok(())
}

/// Step 85 of [`run`].
fn step_85(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 85. With no artifact cache setting, a package's checkouts share nothing (spec 031 FR105): see
    // [`checkouts_share_nothing`].
    let shared = checkouts_share_nothing(&scratch.join("share"), &lake, native_env[0])?;
    step(
        85,
        "with no cache setting, a package's checkouts share nothing (FR105)",
        shared.is_empty(),
        shared.join("\n"),
    );
    Ok(())
}

/// Step 86 of [`run`].
fn step_86(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let olean_env = check.olean_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 86. A module restored from the artifact cache comes with its artifacts' hash files (spec
    // 031 FR60), as Lean's tests/lake/tests/inputFile run twice with one cache needs: the
    // executable of a module that includes a traced input file prints the file's content, after
    // the workspace's build directory is removed and the input is set back, then changed again
    // (each state's module restored from the cache, the second's `.c` compiled again).
    let inputs = scratch.join("share-inputs");
    let _ = std::fs::remove_dir_all(&inputs);
    let inputs_cache = inputs.join("lake-cache").to_string_lossy().into_owned();
    let w = inputs.join("w");
    self::write(
        &w.join("lakefile.toml"),
        "name = \"w\"\ndefaultTargets = [\"t\"]\n[[input_file]]\nname = \"inp\"\npath = \"inp.txt\"\ntext = true\n[[lean_exe]]\nname = \"t\"\nneeds = [\"inp\"]\n",
    )?;
    self::write(&w.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    self::write(
        &w.join("t.lean"),
        "def inp := include_str \"inp.txt\"\n\ndef main : IO Unit := IO.print inp\n",
    )?;
    let inputs_env = [
        ("LAKE_CACHE_DIR", inputs_cache.as_str()),
        ("LAKE_ARTIFACT_CACHE", "true"),
        olean_env[1],
    ];
    let mut inputs_wrong = Vec::new();
    for (round, text) in [(1, "one"), (1, "two"), (2, "one"), (2, "two")] {
        if text == "one" && round == 2 {
            let _ = std::fs::remove_dir_all(w.join(".lake"));
        }
        self::write(&w.join("inp.txt"), text)?;
        let r = run_in(&w, &lake, &["-q", "exe", "t"], &inputs_env)?;
        if r.code != 0 || r.out != text {
            inputs_wrong.push(format!(
                "round {round}, inp.txt = {text}: exit {}, printed {:?}\n{}",
                r.code, r.out, r.err
            ));
            break;
        }
    }
    step(
        86,
        "a module restored from the cache with its artifacts' hashes (FR60)",
        inputs_wrong.is_empty(),
        inputs_wrong.join("\n"),
    );
    Ok(())
}

/// Step 87 of [`run`].
fn step_87(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let olean_env = check.olean_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 87. A module's messages, as a session of a lake worker (spec 044 FR7), are the build's: a
    // kernel error and an elaboration error, each command's output isolated
    // (`withIsolatedStreams`) and the thread's stream set back after it. Red first: "Lean exited
    // with code 1" and no message, the session's messages written to the worker's own standard
    // output.
    let msgs = scratch.join("session-messages");
    let _ = std::fs::remove_dir_all(&msgs);
    self::write(
        &msgs.join("lakefile.toml"),
        "name = \"m\"\ndefaultTargets = [\"E\"]\n[[lean_lib]]\nname = \"E\"\n",
    )?;
    self::write(&msgs.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    self::write(
        &msgs.join("E.lean"),
        "#eval 20 + 22\ntheorem x : 1 = 2 := rfl\n#check Nat\n",
    )?;
    let rm = run_in(&msgs, &lake, &["build"], &olean_env)?;
    let printed = format!("{}{}", rm.out, rm.err);
    let mut msgs_wrong = Vec::new();
    for want in [
        "42",
        "Not a definitional equality",
        "Type mismatch",
        "Nat : Type",
    ] {
        if !printed.contains(want) {
            msgs_wrong.push(format!("no {want:?} in the build's output:\n{printed}"));
        }
    }
    if rm.code == 0 {
        msgs_wrong.push("the build of a module with errors succeeded".to_string());
    }
    step(
        87,
        "a session's messages are the build's (spec 044 FR7)",
        msgs_wrong.is_empty(),
        msgs_wrong.join("\n"),
    );
    Ok(())
}

/// Step 88 of [`run`].
fn step_88(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let olean_env = check.olean_env();
    let lean = &check.lake.with_file_name("lean");
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 88. A module whose elaboration exits (`IO.Process.exit 3` in an `#eval`) ends its session
    // only, as it ends a `lean` of its own (spec 044 FR10): its run's exit code is 3, what it printed
    // before the exit is its output and nothing after it, and the worker runs the next module, whatever the module's own tasks still do.
    // Red first: "fatal runtime error: failed to initiate panic, error 3, aborting" (the exit
    // unwound the session through the Lean ABI's `extern "C"` frames), every module after it lost.
    let ex = scratch.join("session-exit");
    let _ = std::fs::remove_dir_all(&ex);
    self::write(&ex.join("lakefile.toml"), "name = \"x\"\n")?;
    self::write(&ex.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    self::write(
        &ex.join("Exit.lean"),
        "#eval IO.println \"before\"\n#eval (IO.Process.exit 3 : IO Unit)\n#eval IO.println \"after\"\n",
    )?;
    // (a task exits while a proof above the last command goes on for two minutes, and asks nobody whether it should: the run waited for it)
    self::write(
        &ex.join("Beside.lean"),
        "import Lean\n#eval IO.println \"before\"\ndef exits : IO Unit := do\n  IO.sleep 300\n  IO.Process.exit 3\nelab \"exits_beside\" : tactic => do\n  let _ ← IO.asTask exits (prio := .dedicated)\n  let begun ← IO.monoMsNow\n  repeat\n    if (← IO.monoMsNow) > begun + 120000 then break\n  IO.println \"after\"\ntheorem t : 1 = 1 := by exits_beside; rfl\n#eval 1\n",
    )?;
    self::write(&ex.join("Next.lean"), "#eval 20 + 22\n")?;
    let mut exit_wrong = Vec::new();
    let one = |m: &str| vec![format!("{m}.lean")];
    let three = [one("Exit"), one("Beside"), one("Next")];
    let begun = std::time::Instant::now();
    let answers = lake_worker_session(&lake, &lean, &ex, &olean_env, &three);
    let took = begun.elapsed();
    if took.as_secs() >= 100 {
        exit_wrong.push(format!(
            "a task's exit waited for a proof that goes on: {took:.0?}"
        ));
    }
    let is_an_exits = |out: &str| out.contains("before") && !out.contains("after");
    match answers {
        Ok(answers) => match answers.as_slice() {
            [
                WorkerAnswer::Ran {
                    exit: 3,
                    stdout: first,
                    ..
                },
                WorkerAnswer::Ran {
                    exit: 3,
                    stdout: beside,
                    ..
                },
                WorkerAnswer::Ran {
                    exit: 0,
                    stdout: next,
                    ..
                },
            ] if is_an_exits(first) && is_an_exits(beside) && next.contains("42") => {}
            _ => exit_wrong.push(
                answers
                    .iter()
                    .map(|a| match a {
                        WorkerAnswer::Ran {
                            exit,
                            stdout,
                            stderr,
                            ..
                        } => format!("exit {exit}\n{stdout}{stderr}"),
                        WorkerAnswer::Declined(why) => format!("declined: {why}"),
                    })
                    .collect::<Vec<_>>()
                    .join("\n---\n"),
            ),
        },
        Err(e) => exit_wrong.push(e),
    }
    // With one thread for everything (spec 010 FR116): the one that reads the requests isn't at work, so another one comes for them. It said "ready", and nothing after that.
    let one_thread = [&olean_env[..], &[("LEAN_NUM_THREADS", "1")]].concat();
    match lake_worker_session(&lake, &lean, &ex, &one_thread, &[one("Next"), one("Next")]) {
        Ok(answers)
            if answers.iter().all(
                |a| matches!(a, WorkerAnswer::Ran { exit: 0, stdout, .. } if stdout.contains("42")),
            ) && answers.len() == 2 => {}
        Ok(answers) => exit_wrong.push(format!(
            "{} answers with one thread, not two right ones",
            answers.len()
        )),
        Err(e) => exit_wrong.push(format!("with one thread: {e}")),
    }
    step(
        88,
        "a module's exit ends its session only (spec 044 FR10)",
        exit_wrong.is_empty(),
        exit_wrong.join("\n"),
    );
    Ok(())
}

/// Step 100 of [`run`].
fn step_100(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 100. What the tasks a module leaves at its end do (spec 044 FR39): see [`left_tasks`].
    let left_wrong = left_tasks::wrong(&scratch.join("left-tasks"), &lake, native_env[0])?;
    step(
        100,
        "a file ends as `lean`'s process does, whatever tasks it leaves (spec 044 FR39)",
        left_wrong.is_empty(),
        left_wrong.join("\n"),
    );
    Ok(())
}

/// Step 105 of [`run`].
fn step_105(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 105. Modules whose `lean` ends in the middle, beside healthy ones: see [`one_ends`].
    let ends_wrong = one_ends::wrong(&scratch.join("one-ends"), &lake, native_env[0])?;
    step(
        105,
        "a module whose `lean` ends in the middle fails alone (spec 044 FR10)",
        ends_wrong.is_empty(),
        ends_wrong.join("\n"),
    );
    Ok(())
}

/// Step 107 of [`run`].
fn step_107(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 107. A build runs at most `LEAN_NUM_THREADS` modules at once: see [`one_limit`].
    let limit_wrong = one_limit::wrong(&scratch.join("limit"), &lake, native_env[0])?;
    step(
        107,
        "a build runs at most `LEAN_NUM_THREADS` modules at once, whatever runs them (spec 031 FR66)",
        limit_wrong.is_empty(),
        limit_wrong.join("\n"),
    );
    Ok(())
}

/// Step 108 of [`run`].
fn step_108(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 108. A module's directory, title and priority are its own: see [`own_process`].
    let own_wrong = own_process::wrong(&scratch.join("own-process"), &lake, native_env[0])?;
    step(
        108,
        "a module's current directory, title and priority are its process's own (spec 044 FR8)",
        own_wrong.is_empty(),
        own_wrong.join("\n"),
    );
    Ok(())
}

/// Step 101 of [`run`].
fn step_101(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 101. Native code that reads the imported entries itself finds them all (spec 017 FR72): see
    // [`native_reads`].
    let reads_wrong = native_reads::wrong(&scratch.join("native-reads"), &lake, native_env[0])?;
    step(
        101,
        "native code that reads the imported entries, or a builtin table, itself finds them all (spec 017 FR72)",
        reads_wrong.is_empty(),
        reads_wrong.join("\n"),
    );
    Ok(())
}

/// Step 109 of [`run`].
fn step_109(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 109. What Lake's modules register, which no other module sees: see [`names_of_lake`].
    let names_wrong = names_of_lake::wrong(&scratch.join("names-of-lake"), &lake, native_env[0])?;
    step(
        109,
        "a module starts with what `lean` starts with, nothing of Lake's (spec 044 FR45)",
        names_wrong.is_empty(),
        names_wrong.join("\n"),
    );
    Ok(())
}

/// Step 112 of [`run`].
fn step_112(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 112. Modules that load a native library while they are elaborated: see [`own_libraries`].
    let own_wrong = own_libraries::wrong(&scratch.join("own-libraries"), &lake, native_env[0])?;
    step(
        112,
        "a library a module loads is that module's alone (spec 044 FR43)",
        own_wrong.is_empty(),
        own_wrong.join("\n"),
    );
    Ok(())
}

/// Step 111 of [`run`].
fn step_111(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 111. An edit reaches every job it reaches in stock Lake's build (spec 031 FR112): see
    // [`after_an_edit`].
    let edited = after_an_edit::wrong(&scratch.join("after-an-edit"), &lake, native_env[0])?;
    step(
        111,
        "after an edit, a build says and does what stock Lake's does, whatever way the edit takes (FR112)",
        edited.is_empty(),
        edited.join("\n"),
    );
    Ok(())
}

/// Step 110 of [`run`].
fn step_110(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 110. What git says of a dependency is what a build acts on (spec 031 FR63, FR107): see
    // [`git_answers`].
    let git_wrong = git_answers::wrong(&scratch.join("git"), &lake, native_env[0])?;
    step(
        110,
        "a dependency of any kind of repository, changed, is what git says of it, as stock Lake's (FR107)",
        git_wrong.is_empty(),
        git_wrong.join("\n"),
    );
    Ok(())
}

/// Step 89 of [`run`].
fn step_89(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 89. Each workspace elaborates its own configuration (spec 031 FR120): see
    // [`configurations_of_their_workspaces`].
    let own_configs =
        configurations_of_their_workspaces(&scratch.join("configurations"), &lake, native_env[0])?;
    step(
        89,
        "each workspace elaborates its own configuration, as stock Lake (FR120)",
        own_configs.is_empty(),
        own_configs.join("\n"),
    );
    Ok(())
}

/// Step 103 of [`run`].
#[cfg(target_os = "linux")]
fn step_103(check: &Check) -> Result<(), String> {
    let wrong = another_slean(
        &check.scratch.join("another-slean"),
        Path::new(&check.sysroot),
    )?;
    check.step(
        103,
        "objects another build of slean compiled are compiled again, and what links them linked again (spec 017 FR64)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 93 of [`run`].
fn step_93(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 93. A project built by turns by stock Lake and by slean, an edit before each build, runs the
    // text as it is (spec 017 FR64). Red first: slean compiled the edited module's object, and
    // believed the hash stock Lake had left beside it, of its own object: the program was never
    // linked again (3 for 4, then for 5).
    let turns = scratch.join("by-turns");
    let _ = std::fs::remove_dir_all(&turns);
    for (file, text) in [
        (
            "lakefile.toml",
            "name = \"turns\"\n[[lean_lib]]\nname = \"Turn\"\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n",
        ),
        ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
        (
            "Main.lean",
            "import Turn\ndef main : IO Unit := IO.println (turn 1)\n",
        ),
    ] {
        self::write(&turns.join(file), text)?;
    }
    let mut turns_wrong = Vec::new();
    for (k, stock) in [(3, true), (4, false), (5, false), (6, true), (7, false)] {
        let text = format!("@[noinline] def turn (n : Nat) : Nat := n * {k}\n");
        self::write(&turns.join("Turn.lean"), &text)?;
        let env = if stock { REFERENCE } else { native_env[0] };
        let built = run_in(&turns, &lake, &["build", "main"], &[env])?;
        let main = turns.join(".lake").join("build").join("bin").join("main");
        let ran = run_in(&turns, &main, &[], &[])?;
        if built.code != 0 || ran.out.trim() != k.to_string() {
            turns_wrong.push(format!(
                "{} built `n * {k}`: exit {}, the program prints {}\n{}{}",
                if stock { "stock Lake" } else { "slean" },
                built.code,
                ran.out.trim(),
                built.out,
                built.err
            ));
        }
    }
    step(
        93,
        "a project stock Lake and slean build by turns runs the text as it is (spec 017 FR64)",
        turns_wrong.is_empty(),
        turns_wrong.join("\n"),
    );
    Ok(())
}

/// Step 99 of [`run`].
fn step_99(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 99. A project stock Lake and slean build by turns, its text going back to a version either
    // built, is its text (spec 017 DEC-12): see [`turns_go_back`].
    let back_wrong = turns_go_back(&scratch.join("turns-back"), &lake, native_env[0])?;
    step(
        99,
        "a project whose text goes back to a version stock Lake or slean built is its text (spec 017 DEC-12)",
        back_wrong.is_empty(),
        back_wrong.join("\n"),
    );
    Ok(())
}

/// Step 102 of [`run`].
fn step_102(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 102. A module with no outputs is not imported, whatever pack holds an older version of it, and
    // one stock Lean built is read (spec 017 DEC-12). Red first, each: a module whose rebuild
    // failed was read from its package's pack, and one stock Lake's failed on from its own; `boom`
    // followed from its old version and the new one of what it imports, with no axiom. An edit
    // built by stock Lean was never read, nor by slean's next build.
    let removed = scratch.join("failed-rebuild");
    let _ = std::fs::remove_dir_all(&removed);
    self::write(
        &removed.join("lakefile.toml"),
        "name = \"fr\"\ndefaultTargets = [\"Fr\"]\n[[lean_lib]]\nname = \"Fr\"\nglobs = [\"Fr.+\"]\n",
    )?;
    self::write(&removed.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    self::write(&removed.join("Fr/M1.lean"), "prelude\n")?;
    let mut removed_wrong = Vec::new();
    // (open through every build, spec 044 FR22: an import it keeps is asked for again after each)
    let mut open_repl: Option<OpenRepl> = None;
    let asked = "import Fr.User\n#eval Fr.limit\n";
    // Each build: the values `Step` and `User` state (it fails when they differ), whether stock Lake
    // runs it, and whether the package's modules are then in one pack, as the CDN has them.
    for (step_value, user_value, stock, merge) in [
        (3, 3, false, true),
        (4, 3, false, false),
        (4, 4, false, false),
        (5, 5, true, false),
        (5, 5, false, false),
        (6, 5, false, false),
        (6, 6, false, false),
        (7, 6, true, false),
        (6, 6, false, false),
        // (each back at the text of its last build, after the other built an edited one)
        (8, 8, true, false),
        (9, 9, false, false),
        (8, 8, true, false),
        (9, 9, false, false),
    ] {
        let state = |module: &str, text: String| self::write(&removed.join(module), &text);
        state(
            "Fr/Step.lean",
            format!(
                "def Fr.limit : Nat := {step_value}\n\
                 theorem Fr.limit_eq : Fr.limit = {step_value} := rfl\n"
            ),
        )?;
        state(
            "Fr/User.lean",
            format!(
                "import Fr.Step\nimport Fr.M1\n\
                 theorem Fr.user : Fr.limit = {user_value} := Fr.limit_eq\n"
            ),
        )?;
        state(
            "Boom.lean",
            "import Fr.User\n#eval Fr.limit\n\
             theorem boom : False := absurd (Fr.user.symm.trans Fr.limit_eq) (by decide)\n\
             #print axioms boom\n"
                .to_string(),
        )?;
        let consistent = step_value == user_value;
        let env = if stock { REFERENCE } else { native_env[0] };
        let built = run_in(&removed, &lake, &["build"], &[env])?;
        let read = run_in(&removed, &lake, &["env", "lean", "Boom.lean"], &native_env)?;
        // (stock Lean reads what stock Lake built, whatever slean had built before)
        let theirs = if stock && consistent {
            run_in(&removed, &lake, &["env", "lean", "Boom.lean"], &[REFERENCE])?.out
        } else {
            step_value.to_string()
        };
        let repl = match &mut open_repl {
            Some(repl) => repl,
            None => open_repl.insert(OpenRepl::start(&lake, &removed, &native_env)?),
        };
        let said = repl.ask(asked)?;
        let says = |said: &str| said.contains(&format!("\"data\": \"{step_value}\""));
        let right = if consistent {
            let value = |said: &str| said.lines().any(|l| l == step_value.to_string());
            says(&said) && value(&read.out) && value(&theirs)
        } else {
            // (the REPL reports no error of a header, as the reference: nothing was imported)
            said.contains("Unknown identifier `Fr.limit`")
                && read.out.contains("of module Fr.User does not exist")
        };
        let mut merged_wrong = false;
        if merge {
            crate::pack_package::gather(&removed.join(".lake/build"), "failed-rebuild")?;
            merged_wrong = !says(&repl.ask(asked)?);
        }
        if (built.code == 0) != consistent
            || !right
            || merged_wrong
            || read.out.contains("any axioms")
        {
            removed_wrong.push(format!(
                "{} built `Step` at {step_value} with `User` at {user_value}: exit {}; the REPL said \
                 {said}; slean's `lean`:\n{}{}",
                if stock { "stock Lake" } else { "slean" },
                built.code,
                read.out,
                read.err
            ));
        }
    }
    drop(open_repl);
    step(
        102,
        "a module with no outputs is not imported, and stock Lean's are read (spec 017 DEC-12)",
        removed_wrong.is_empty(),
        removed_wrong.join("\n"),
    );
    Ok(())
}

/// Step 97 of [`run`].
fn step_97(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let olean_env = check.olean_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 97. Another build of a package copied over this one in place, as `cp -r other/.lake/. .lake/`
    // does, is what every reader sees, a REPL open before it too (spec 044 FR22). Red first: the REPL
    // took a file for unchanged while its directory was, and kept the first build for good.
    let mut over_wrong = Vec::new();
    for (form, env) in [("slean", &native_env[..]), ("olean", &olean_env[..])] {
        let built = |version: u32| -> Result<PathBuf, String> {
            let ws = scratch.join(format!("copied-over-{form}-{version}"));
            let _ = std::fs::remove_dir_all(&ws);
            for (file, text) in [
                (
                    "lakefile.toml",
                    "name = \"over\"\ndefaultTargets = [\"Over\", \"main\"]\n[[lean_lib]]\nname = \
                     \"Over\"\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n"
                        .to_string(),
                ),
                ("lean-toolchain", crate::util::TOOLCHAIN_FILE.to_string()),
                ("Over.lean", format!("def version : Nat := {version}\n")),
                (
                    "Main.lean",
                    "import Over\ndef main : IO Unit := IO.println s!\"{version}\"\n".to_string(),
                ),
            ] {
                self::write(&ws.join(file), &text)?;
            }
            let b = run_in(&ws, &lake, &["build"], env)?;
            if b.code != 0 {
                return Err(format!("{}:\n{}{}", ws.display(), b.out, b.err));
            }
            Ok(ws)
        };
        let (ws, other) = (built(1)?, built(2)?);
        let asked = "import Over\n#eval version\n";
        let mut repl = OpenRepl::start(&lake, &ws, env)?;
        let before = repl.ask(asked)?;
        copy_over(&other, &ws)?;
        let after = repl.ask(asked)?;
        self::write(&ws.join("Use.lean"), asked)?;
        let read = run_in(&ws, &lake, &["env", "lean", "Use.lean"], env)?;
        let again = run_in(&ws, &lake, &["build"], env)?;
        let ran = run_in(&ws, &ws.join(".lake/build/bin/main"), &[], &[])?;
        let says = |answer: &str, v: &str| answer.contains(&format!("\"data\": \"{v}\""));
        if !says(&before, "1")
            || !says(&after, "2")
            || !read.out.lines().any(|l| l == "2")
            || again.code != 0
            || ran.out.trim() != "2"
        {
            over_wrong.push(format!(
                "{form} files: the REPL said {before} before the copy and {after} after it; `lean` \
                 said {}{}; `lake build` exited {}; the program printed {}",
                read.out, read.err, again.code, ran.out
            ));
        }
    }
    step(
        97,
        "another build copied over this one in place is seen, by a REPL open before it too (spec 044 FR22)",
        over_wrong.is_empty(),
        over_wrong.join("\n"),
    );
    Ok(())
}

/// Step 104 of [`run`].
fn step_104(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let olean_env = check.olean_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 104. Two packages with a module of one name, built at once: see [`one_name_in_two_packages`].
    let mut one_name_wrong = Vec::new();
    for (side, env) in [
        ("stock", &[REFERENCE][..]),
        ("slean", &native_env[..]),
        ("olean", &olean_env[..]),
    ] {
        let ws = scratch.join(format!("one-name-{side}"));
        one_name_wrong.extend(one_name_in_two_packages(&ws, &lake, side, env)?);
    }
    step(
        104,
        "two packages' modules of one name, built at once, each in its own program and library (spec 017 FR64)",
        one_name_wrong.is_empty(),
        one_name_wrong.join("\n"),
    );
    Ok(())
}

/// Step 107 of [`run`].
fn step_107_too(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 107. A module named with a `.` beside one named as what stands before it: see
    // [`a_dot_in_a_module_name`].
    let mut dot_wrong = Vec::new();
    for (side, first, then) in [
        ("stock", REFERENCE, REFERENCE),
        ("slean", native_env[0], native_env[0]),
        ("slean, after stock", REFERENCE, native_env[0]),
    ] {
        let ws = scratch.join(format!("dot-{}", side.replace(", ", "-").replace(' ', "-")));
        dot_wrong.extend(a_dot_in_a_module_name(&ws, &lake, side, first, then)?);
    }
    step(
        107,
        "a module named `«V1.2»` is never read from the files of `V1` (spec 017 FR45)",
        dot_wrong.is_empty(),
        dot_wrong.join("\n"),
    );
    let named_wrong = names_like_files::wrong(&scratch.join("like-files"), lake, native_env[0])?;
    step(
        107,
        "modules named like the files of another are built and kept as stock Lake's (spec 017 FR45)",
        named_wrong.is_empty(),
        named_wrong.join("\n"),
    );
    Ok(())
}

/// Step 114 of [`run`].
fn step_114(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 114. A name two modules of a program declare (spec 015 FR81): see [`one_name_in_a_program`].
    let twice_wrong = one_name_in_a_program(&scratch.join("twice"), &lake, native_env[0])?;
    step(
        114,
        "a name two modules of a program declare: refused where stock Lake's link refuses it, each module's own otherwise (spec 015 FR81)",
        twice_wrong.is_empty(),
        twice_wrong.join("\n"),
    );
    Ok(())
}

/// Step 91 of [`run`].
fn step_91(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 91. A build restores from the artifact cache the version of a module its source has (spec
    // 031 FR60), whatever other version shares its public part: see [`restored_versions`].
    let versions_wrong = restored_versions(&scratch.join("versions"), &lake, native_env[0])?;
    step(
        91,
        "a module of the version its source has is restored (FR60)",
        versions_wrong.is_empty(),
        versions_wrong.join("\n"),
    );
    Ok(())
}

/// Step 113 of [`run`].
fn step_113(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 113. A target that runs at every build sees the world as it is at each (spec 031 FR129): see
    // [`reads_of_the_world`].
    #[cfg(target_os = "linux")]
    {
        let world = reads_of_the_world::wrong(&scratch.join("world"), &lake, native_env[0])?;
        step(
            113,
            "a target sees the world as it is at each build, whatever it reads, as stock Lake's (FR129)",
            world.is_empty(),
            world.join("\n"),
        );
    }
    Ok(())
}

/// Step 106 of [`run`].
fn step_106(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 106. A module runs once, whatever C or object of it a build asks for (spec 017 FR69): see
    // [`modules_run_once`].
    let once_wrong = modules_run_once(&scratch.join("once"), &lake, native_env[0])?;
    step(
        106,
        "a module runs once, whatever C or object of it a build asks for, as stock Lake's (spec 017 FR69)",
        once_wrong.is_empty(),
        once_wrong.join("\n"),
    );
    Ok(())
}

/// Step 115 of [`run`].
fn step_115(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 115. What a slean with another number wrote is built again (spec 017 FR73): see [`another_slean`].
    let another = another_slean::wrong(&scratch.join("another-slean"), &lake, native_env[0])?;
    step(
        115,
        "a module that a slean with another number wrote is built again, and read by nothing (spec 017 FR73)",
        another.is_empty(),
        another.join("\n"),
    );
    Ok(())
}

/// Step 116 of [`run`].
fn step_116(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 116. What another Lean wrote is refused as stock Lean refuses it (spec 017 FR2): see [`another_lean`].
    let another = another_lean::wrong(&scratch.join("another-lean"), &lake, native_env[0])?;
    step(
        116,
        "a module that another Lean wrote is read by nothing, as with stock Lean (spec 017 FR2)",
        another.is_empty(),
        another.join("\n"),
    );
    Ok(())
}

/// Step 118 of [`run`].
fn step_118(check: &Check) -> Result<(), String> {
    // 118. Which Lean a build uses (spec 031 FR130): see [`which_lean`].
    let wrong = which_lean::wrong(&check.scratch.join("which-lean"), &check.lake)?;
    check.step(
        118,
        "the Lean that builds is Lake's own, or the one `LAKE_OVERRIDE_LEAN` asks for (spec 031 FR130)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 119 of [`run`].
#[cfg(unix)]
fn step_119(check: &Check) -> Result<(), String> {
    // 119. Modules with names as long as stock Lake builds them (spec 031 FR131): see [`long_names`].
    let dir = check.scratch.join("long-names");
    let wrong = long_names::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        119,
        "a module with a name as long as stock Lake takes builds (spec 031 FR131)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 120 of [`run`].
fn step_120(check: &Check) -> Result<(), String> {
    // 120. The directory `lake` runs in goes away (spec 031 FR66): see [`gone_directory`].
    let dir = check.scratch.join("gone-directory");
    let wrong = gone_directory::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        120,
        "a build goes on when the directory it was started in is removed (spec 031 FR66)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 121 of [`run`].
fn step_121(check: &Check) -> Result<(), String> {
    // 121. Archives of modules between slean's Lake and stock Lake (spec 031 FR132): see [`archives`].
    let dir = check.scratch.join("archives");
    let wrong = archives::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        121,
        "a module's archive is one stock Lake takes, and says who built it (spec 031 FR132)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 122 of [`run`].
fn step_122(check: &Check) -> Result<(), String> {
    // 122. A precompiled library out of the cache that stock Lake filled (spec 015 FR77): see [`cache_of_stock`].
    let dir = check.scratch.join("cache-of-stock");
    let wrong = cache_of_stock::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        122,
        "a precompiled library runs from the files in stock Lake's artifact cache, and no others' (spec 015 FR77)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 123 of [`run`].
fn step_123(check: &Check) -> Result<(), String> {
    // 123. A module's directories, before it's its turn (spec 031 FR66): see [`directories`].
    let dir = check.scratch.join("directories");
    let wrong = directories::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        123,
        "a module's directories are there before it's its turn (spec 031 FR66)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 124 of [`run`].
fn step_124(check: &Check) -> Result<(), String> {
    // 124. Programs whose C calls Lean's functions by their symbols (spec 035 FR10): see [`c_by_symbol`].
    let dir = check.scratch.join("c-by-symbol");
    let wrong = c_by_symbol::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        124,
        "programs whose C calls functions of Lean's by their symbols (spec 035 FR10)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 125 of [`run`].
fn step_125(check: &Check) -> Result<(), String> {
    // 125. What a module's trace says of its inputs (spec 031 FR46): see [`traces`].
    let dir = check.scratch.join("traces");
    let wrong = traces::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        125,
        "a module's trace says of its inputs what stock Lake's says (spec 031 FR46)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 131 of [`run`].
fn step_131(check: &Check) -> Result<(), String> {
    // 131. A module that ends by its own `unsafe` code ends alone (spec 044 FR50): see [`unsafe_code`].
    let dir = check.scratch.join("unsafe-code");
    let wrong = unsafe_code::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        131,
        "a module that its own `unsafe` code ends is the only one that ends (spec 044 FR50)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 132 of [`run`].
fn step_139(check: &Check) -> Result<(), String> {
    // 139. A build of many modules with many theorems (spec 010 FR85): see [`many_waits`].
    let dir = check.scratch.join("many-waits");
    let wrong = many_waits::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        139,
        "many modules with many theorems are built in some five times what stock Lean takes (spec 010 FR85)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 126 of [`run`].
fn step_126(check: &Check) -> Result<(), String> {
    // 126. What an import that extends a kept one gives an extension (spec 044 FR19): see [`imports_again`].
    let dir = check.scratch.join("imports-again");
    let wrong = imports_again::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        126,
        "an extension gets at a module's import what `lean` gives it (spec 044 FR19)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 159 of [`run`].
fn step_159(check: &Check) -> Result<(), String> {
    // 159. An import that begins as a kept one does, and has one of its modules in another way (spec 044 FR26): see [`imports_again`].
    let dir = check.scratch.join("ways-behind-a-kept-import");
    let wrong = imports_again::wrong_ways(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        159,
        "an import that begins as a kept one does has each module as `lean` has it, in whichever way (spec 044 FR26)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 128 of [`run`].
fn step_128(check: &Check) -> Result<(), String> {
    // 128. Each input of each job that slean does itself, changed alone (spec 031 FR136): see [`each_input`].
    let dir = check.scratch.join("each-input");
    let wrong = each_input::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        128,
        "each input of a job, changed alone, builds what it does in stock Lake (spec 031 FR136)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 129 of [`run`].
fn step_129(check: &Check) -> Result<(), String> {
    // 129. Packages that say where they keep what they build (spec 031 FR135): see [`own_directories`].
    let dir = check.scratch.join("own-directories");
    let wrong = own_directories::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        129,
        "a package's files are where its configuration says, whatever it said before (spec 031 FR135)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 132 of [`run`].
fn step_132(check: &Check) -> Result<(), String> {
    // 132. A module that stock Lake has taken over since slean's built it (spec 017 FR81): see [`taken_over`].
    let dir = check.scratch.join("taken-over");
    let wrong = taken_over::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        132,
        "a module that stock Lake took over and left without files is nobody's (spec 017 FR81)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 133 of [`run`].
fn step_133(check: &Check) -> Result<(), String> {
    // 133. An edit that's taken back, with Lake's artifact cache (spec 017 FR60): see [`taken_back`].
    let dir = check.scratch.join("taken-back");
    let wrong = taken_back::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        133,
        "a program runs what its sources say, whatever comes back from Lake's cache (spec 017 FR60)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 134 of [`run`].
fn step_134(check: &Check) -> Result<(), String> {
    // 134. Targets that need one another across threads (spec 031 FR103): see [`circles`].
    let dir = check.scratch.join("circles");
    let wrong = circles::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        134,
        "targets that need one another end with the circle, whichever threads make them (FR103)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 135 of [`run`].
fn step_135(check: &Check) -> Result<(), String> {
    // 135. A module's file under another one's hash, and `lake build --rehash` (spec 017 FR50): see [`rehash`].
    let dir = check.scratch.join("rehash");
    let wrong = rehash::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        135,
        "`lake build --rehash` believes no record of what a module's file holds (spec 017 FR50)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 136 of [`run`].
fn step_136(check: &Check) -> Result<(), String> {
    // 136. What a module's jobs warn of (spec 031 FR133): see [`said_once`].
    let dir = check.scratch.join("said-once");
    let wrong = said_once::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        136,
        "a job warns of what stock Lake's warns of, not of what another job did (spec 031 FR133)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 137 of [`run`].
fn step_137(check: &Check) -> Result<(), String> {
    // 137. Stock Lake after slean, with Lake's artifact cache (spec 031 FR128): see [`stock_goes_on`].
    let dir = check.scratch.join("stock-goes-on");
    let wrong = stock_goes_on::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        137,
        "stock Lake goes on after slean where an edit was taken back, with Lake's artifact cache (FR128)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 138 of [`run`].
#[cfg(unix)]
fn step_138(check: &Check) -> Result<(), String> {
    // 138. A compiler that's killed in the middle of its file (spec 017 FR77): see [`killed_compiler`].
    let dir = check.scratch.join("killed-compiler");
    let wrong = killed_compiler::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        138,
        "a file that a killed compiler left in part is made again (spec 017 FR77)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 140 of [`run`].
fn step_140(check: &Check) -> Result<(), String> {
    // 140. A module that changes Lean's list of environment extensions (spec 015 FR98): see [`code_exts`].
    let dir = check.scratch.join("code-exts");
    let wrong = code_exts::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        140,
        "a module's code is what Lean's own extensions say, or it isn't written (spec 015 FR98)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 141 of [`run`].
fn step_141(check: &Check) -> Result<(), String> {
    // 141. Functions beside which their module declares one under their boxed version's name: see [`boxed_names`].
    let dir = check.scratch.join("boxed-names");
    let wrong = boxed_names::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        141,
        "a function is that function beside a declared `_boxed` of its, or an error (spec 015 FR92)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 142 of [`run`].
fn step_142(check: &Check) -> Result<(), String> {
    // 142. Libraries that a file loads itself, two of them with a function of one name in C: see [`loaded_later`].
    let dir = check.scratch.join("loaded-later");
    let wrong = loaded_later::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        142,
        "a library's function calls what its definition says, whichever libraries are loaded, and since when (spec 003 FR25)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 143 of [`run`].
#[cfg(unix)]
fn step_143(check: &Check) -> Result<(), String> {
    // 143. What commands of `leanc` do (spec 035 FR41): see [`leanc_commands`].
    let dir = check.scratch.join("leanc-commands");
    let wrong = leanc_commands::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        143,
        "commands of `leanc` do what stock Lean's do (spec 035 FR41)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 145 of [`run`].
fn step_145(check: &Check) -> Result<(), String> {
    // 145. Directories that Lake removes, and that are links (spec 031 FR137): see [`links`].
    let dir = check.scratch.join("links");
    let wrong = links::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        145,
        "where Lake removes a directory that's a link, the link goes and nothing that it leads to (FR137)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 146 of [`run`].
#[cfg(target_os = "linux")]
fn step_146(check: &Check) -> Result<(), String> {
    // 146. Which linker links a program (spec 035 FR43): see [`by_lld`].
    let dir = check.scratch.join("by-lld");
    let wrong = by_lld::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        146,
        "`lld` links a program where the host has one, as stock Lean's does (spec 035 FR43)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 147 of [`run`].
#[cfg(target_os = "linux")]
fn step_147(check: &Check) -> Result<(), String> {
    // 147. C++ code and archives of a package's own (spec 035 FR44): see [`cxx`].
    let dir = check.scratch.join("cxx");
    let wrong = cxx::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        147,
        "C++ code and archives of a package's own link as by stock Lean's (spec 035 FR44)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 148 of [`run`].
fn step_148(check: &Check) -> Result<(), String> {
    // 148. A module's file that was damaged after it was built: see [`damaged`].
    let dir = check.scratch.join("damaged");
    let wrong = damaged::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        148,
        "a module whose own file was damaged is built again, whatever became of it (spec 017 FR22, FR74)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 149 of [`run`].
fn step_149(check: &Check) -> Result<(), String> {
    // 149. Imports of modules that no library has (spec 031 FR138): see [`nobodys`].
    let dir = check.scratch.join("nobodys");
    let wrong = nobodys::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        149,
        "an import that no library has is built, an input, or an error (spec 031 FR138)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 150 of [`run`].
fn step_150(check: &Check) -> Result<(), String> {
    // 150. What comes out of the artifact cache is there at every moment (spec 031 FR139): see [`restored_at_once`].
    let dir = check.scratch.join("restored-at-once");
    let wrong = restored_at_once::wrong(&dir, &check.lake, &check.sysroot)?;
    check.step(
        150,
        "what Lake's artifact cache has is put back whole, with its trace, and only where it isn't there (spec 031 FR139)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 151 of [`run`].
#[cfg(target_os = "linux")]
fn step_151(check: &Check) -> Result<(), String> {
    // 151. A build that's killed while it changes a module's files (spec 017 FR77, FR81): see [`killed_build`].
    let dir = check.scratch.join("killed-build");
    let wrong = killed_build::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        151,
        "a killed build leaves no older version of a module, and none that its source doesn't say (spec 017 FR77, FR81)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 152 of [`run`].
#[cfg(target_os = "linux")]
fn step_152(check: &Check) -> Result<(), String> {
    // 152. Two builds of one workspace at the same time, whose tools write slowly (spec 017 FR77): see [`linked_beside`].
    let dir = check.scratch.join("linked-beside");
    let wrong = linked_beside::wrong(&dir, &check.lake, &check.sysroot)?;
    check.step(
        152,
        "two builds at once find each other's objects, archives, libraries and modules whole (spec 017 FR77)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 166 of [`run`].
fn step_166(check: &Check) -> Result<(), String> {
    // 166. Lake's functions that a lakefile asks for by their names (spec 040 FR126): see [`by_their_names`].
    let dir = check.scratch.join("by-their-names");
    let wrong = by_their_names::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        166,
        "Lake's functions say by their names what stock Lake's say (spec 040 FR126)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 153 of [`run`].
fn step_153(check: &Check) -> Result<(), String> {
    // 153. Objects that are made of modules read once for all of them (spec 015 FR107): see [`read_together`].
    let dir = check.scratch.join("read-together");
    let wrong = read_together::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        153,
        "an object is the same whatever else is made in the process, before it or beside it (spec 015 FR107)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 154 of [`run`].
#[cfg(unix)]
fn step_154(check: &Check) -> Result<(), String> {
    // 154. A fetched release of which a part is built again (spec 031 FR18): see [`release_changed`].
    let dir = check.scratch.join("release-changed");
    let wrong = release_changed::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        154,
        "no proof by a release's precompiled code stays once that code is another (spec 031 FR18)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 155 of [`run`].
#[cfg(unix)]
fn step_155(check: &Check) -> Result<(), String> {
    // 155. A package that needs C code, its release fetched (spec 031 FR18): see [`release_in_c`].
    let dir = check.scratch.join("release-in-c");
    let wrong = release_in_c::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        155,
        "a fetched release's package that needs C code has it made here, or says why not (spec 031 FR18)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 156 of [`run`].
fn step_156(check: &Check) -> Result<(), String> {
    // 156. Another code below a precompiled library, whose own file stays the same (spec 031 FR140): see [`linked_code`].
    let dir = check.scratch.join("linked-code");
    let wrong = linked_code::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        156,
        "no proof by a precompiled library stays once code that it's linked with is another (spec 031 FR140)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 184 of [`run`].
fn step_184(check: &Check) -> Result<(), String> {
    // 184. A package whose precompiled library has C code (spec 015 FR18, spec 035 FR10): see [`own_c_code`].
    let dir = check.scratch.join("own-c-code");
    let wrong = own_c_code::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        184,
        "a library with C code of its package, linked against Lean's, has in `lean` what it has in stock Lean's (spec 015 FR18)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 157 of [`run`].
#[cfg(unix)]
fn step_157(check: &Check) -> Result<(), String> {
    // 157. Programs that are asked something and give no answer (spec 031 FR141): see [`no_answer`].
    let dir = check.scratch.join("no-answer");
    let wrong = no_answer::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        157,
        "nothing is made by a guess where a compiler or git can't be asked (spec 031 FR141)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 167 of [`run`].
fn step_167(check: &Check) -> Result<(), String> {
    // 167. Modules whose threads have smaller stacks than the build's (spec 044 FR57): see [`own_stacks`].
    let dir = check.scratch.join("own-stacks");
    let wrong = own_stacks::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        167,
        "a module's `lean` has the stacks that it's told, and nobody else has (spec 044 FR57)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 158 of [`run`].
fn step_158(check: &Check) -> Result<(), String> {
    // 158. Modules that call C code of their package (spec 003 FR26): see [`calls_of_c`].
    let dir = check.scratch.join("calls-of-c");
    let wrong = calls_of_c::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        158,
        "a module that calls C code of its package does what stock Lean's does, compiled from its IR or from its C (spec 003 FR26)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 160 of [`run`].
#[cfg(target_os = "linux")]
fn step_160(check: &Check) -> Result<(), String> {
    // 160. A program with a library that's written in Rust (spec 035 FR47): see [`rust_library`].
    let dir = check.scratch.join("rust-library");
    let wrong = rust_library::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        160,
        "a program links with a static library written in Rust, as by stock Lean's (spec 035 FR47)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 161 of [`run`].
#[cfg(target_os = "linux")]
fn step_161(check: &Check) -> Result<(), String> {
    // 161. C code that calls a library that stock Lean ships (spec 035 FR48): see [`bundled_libraries`].
    let dir = check.scratch.join("bundled-libraries");
    let wrong = bundled_libraries::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        161,
        "a link that lacks a library that stock Lean ships says how to ask for the host's (spec 035 FR48)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 162 of [`run`].
#[cfg(unix)]
fn step_162(check: &Check) -> Result<(), String> {
    // 162. Constants of a module that's there by `meta import all` alone (spec 023 FR120): see [`late_modules`].
    let dir = check.scratch.join("late-modules");
    let wrong = late_modules::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        162,
        "a program has the constants of a module that it uses by `meta import all` alone, and begins no other (spec 023 FR120)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 163 of [`run`].
#[cfg(target_os = "linux")]
fn step_163(check: &Check) -> Result<(), String> {
    // 163. More modules than a process may have mappings (spec 010 FR93): see [`few_mappings`].
    let dir = check.scratch.join("few-mappings");
    let wrong = few_mappings::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        163,
        "a build of 6,000 modules stays within the 6,000 mappings that a process is allowed (spec 010 FR93)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 165 of [`run`].
#[cfg(target_os = "linux")]
fn step_165(check: &Check) -> Result<(), String> {
    // 165. A build that may have few threads and processes (spec 031 FR144): see [`few_processes`].
    let dir = check.scratch.join("few-processes");
    let wrong = few_processes::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        165,
        "a module that the system refuses a thread or a process runs again beside fewer others (spec 031 FR144)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 168 of [`run`].
#[cfg(target_os = "linux")]
fn step_168(check: &Check) -> Result<(), String> {
    // 168. Two builds of one workspace and a save between them, held where one could read what the other wrote (spec 017 FR88): see
    // [`what_was_read`].
    let dir = check.scratch.join("what-was-read");
    let wrong = what_was_read::wrong(&dir, &check.lake, &check.sysroot)?;
    check.step(
        168,
        "a module's trace says what its `lean` has read, whatever another build changes meanwhile (spec 017 FR88)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 181 of [`run`].
#[cfg(unix)]
fn step_181(check: &Check) -> Result<(), String> {
    // 181. A package's library in the toolchain's own `lib/lean` (spec 035 FR10): see [`beside_the_toolchains`].
    let dir = check.scratch.join("beside-the-toolchains");
    let wrong = beside_the_toolchains::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        181,
        "a package's library that lies beside the toolchain's own is linked as by stock Lean's (spec 035 FR10)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 185 of [`run`].
fn step_185(check: &Check) -> Result<(), String> {
    // 185. A module that's edited is built with what its commands did when it was built last (spec 043 FR39): see [`its_commands`].
    let dir = check.scratch.join("its-commands");
    let wrong = its_commands::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        185,
        "an edited module's build elaborates what the edit reaches, and leaves what one from nothing leaves (spec 043 FR39)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 169 of [`run`].
#[cfg(target_os = "linux")]
fn step_169(check: &Check) -> Result<(), String> {
    // 169. Programs with a `lean_initialize` of their own (spec 035 FR33): see [`own_initialize`].
    let dir = check.scratch.join("own-initialize");
    let wrong = own_initialize::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        169,
        "a program that initializes the runtime alone does what stock Lean's does (spec 035 FR33)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 177 of [`run`].
fn step_177(check: &Check) -> Result<(), String> {
    // 177. A file edited below modules that official Lean built, as Mathlib's cache has them (spec 017 FR50): see [`below_official`].
    let dir = check.scratch.join("below-official");
    let wrong = below_official::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        177,
        "beside modules that official Lean built slean's Lake leaves what official Lake leaves (spec 017 FR50)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Whether the toolchain at `sysroot` has slean's library in parts, of which a program takes what it uses (spec 035 FR51): one that was built where
/// the C++ library is an archive, or for macOS.
fn has_parts(sysroot: &str) -> bool {
    let lib = Path::new(sysroot).join("lib/lean");
    lib.join(slean_ir::parts::FILE).is_file()
}

/// Step 170 of [`run`].
fn step_170(check: &Check) -> Result<(), String> {
    // 170. Programs that import Lean, each alone in a box without a toolchain (spec 035 FR51): see [`alone`].
    if !has_parts(&check.sysroot) {
        println!(" 170. not asked: this toolchain has no library in parts (spec 035 FR51)");
        return Ok(());
    }
    let dir = check.scratch.join("alone");
    let wrong = alone::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        170,
        "a program runs on a machine without Lean, as stock Lean's does (spec 035 FR51)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 174 of [`run`].
fn step_174(check: &Check) -> Result<(), String> {
    // 174. Modules whose `lean`s are processes of their own (spec 031 FR147): see [`imports_said`].
    let dir = check.scratch.join("imports-said");
    let wrong = imports_said::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        174,
        "a module's own process says what its imports hold, and a second one waits for that (spec 031 FR147)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 175 of [`run`].
fn step_175(check: &Check) -> Result<(), String> {
    // 175. Modules above a package that official Lean built (spec 043 FR34): see [`files_of_leans`].
    let dir = check.scratch.join("files-of-leans");
    let wrong = files_of_leans::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        175,
        "a module above a package in official Lean's files stays, or runs again, as above a pack (spec 043 FR34)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 176 of [`run`].
#[cfg(target_os = "linux")]
fn step_176(check: &Check) -> Result<(), String> {
    // 176. A build whose `lake` may have few files open (spec 031 FR149): see [`few_files`].
    let dir = check.scratch.join("few-files");
    let wrong = few_files::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        176,
        "a module that frees what it imported leaves no file open in Lake's process (spec 031 FR149)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 178 of [`run`].
fn step_178(check: &Check) -> Result<(), String> {
    // 178. A module that imports what its source doesn't say (spec 031 FR150): see [`beyond`].
    let dir = check.scratch.join("beyond");
    let wrong = beyond::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        178,
        "what a module's own code imports is built before it, and it again when that changes (spec 031 FR150)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 171 of [`run`].
fn step_171(check: &Check) -> Result<(), String> {
    // 171. A module above an edit whose program asks where something lies, once that lies elsewhere (spec 043 FR34): see [`elsewhere`].
    let dir = check.scratch.join("elsewhere");
    let wrong = elsewhere::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        171,
        "no module stays above an edit whose program would be told of another place now (spec 043 FR34)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 179 of [`run`].
fn step_179(check: &Check) -> Result<(), String> {
    // 179. A module whose own code looks into one that its source doesn't import, or elaborates another file (spec 043 FR34): see [`looks_elsewhere`].
    let dir = check.scratch.join("looks-elsewhere");
    let wrong = looks_elsewhere::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        179,
        "no module stays above an edit whose own code looks into another one, or elaborates another file (spec 043 FR34)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 180 of [`run`].
#[cfg(unix)]
fn step_180(check: &Check) -> Result<(), String> {
    // 180. How many files what `lake` starts may have open (spec 031 FR149): see [`own_limit`].
    let dir = check.scratch.join("own-limit");
    let wrong = own_limit::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        180,
        "what `lake` starts may have as many files open as `lake` was started with (spec 031 FR149)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 182 of [`run`].
fn step_182(check: &Check) -> Result<(), String> {
    // 182. A module above an edit whose program asks something outside Lean (spec 043 FR34): see [`asks_outside`].
    let dir = check.scratch.join("asks-outside");
    let wrong = asks_outside::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        182,
        "a module above an edit runs just where its program would be told something else outside Lean (spec 043 FR34)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 183 of [`run`].
fn step_183(check: &Check) -> Result<(), String> {
    // 183. What a library `needs` is another now (spec 043 FR34): see [`needs`].
    let dir = check.scratch.join("needs");
    let wrong = needs::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        183,
        "what a library needs runs those of its modules again that asked for something there that's another now (spec 043 FR34)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 187 of [`run`].
fn step_187(check: &Check) -> Result<(), String> {
    // 187. Executables that need their whole library (spec 031 FR151): see [`early_roots`].
    let dir = check.scratch.join("early-roots");
    let wrong = early_roots::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        187,
        "an executable's root runs before what the executable needs is made, where nobody can tell (spec 031 FR151)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 188 of [`run`].
fn step_188(check: &Check) -> Result<(), String> {
    // 188. Modules' setups stay in no file (spec 017 FR102): see [`no_setup_files`].
    let dir = check.scratch.join("no-setup-files");
    let wrong = no_setup_files::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        188,
        "a module's setup stays in no file (spec 017 FR102)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 186 of [`run`].
fn step_186(check: &Check) -> Result<(), String> {
    // 186. One store of packages for a workspace of stock Lake's and one of slean's (spec 017 FR64): see [`shared_store`].
    let dir = check.scratch.join("shared-store");
    let wrong = shared_store::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        186,
        "stock Lake and slean share a store of packages, also one that nobody may write to (spec 017 FR64)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 172 of [`run`].
fn step_172(check: &Check) -> Result<(), String> {
    // 172. The jobs of a build's modules are made from below, on all threads (spec 031 FR146): see [`from_below`].
    let dir = check.scratch.join("from-below");
    let of_seed = check.seed..check.seed.saturating_add(from_below::WORKSPACES);
    let wrong = from_below::wrong(&dir, &check.lake, check.native_env()[0], of_seed)?;
    check.step(
        172,
        "a build whose modules' jobs are made from below says what stock Lake's does (FR146)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 173 of [`run`].
#[cfg(target_os = "linux")]
fn step_173(check: &Check) -> Result<(), String> {
    // 173. A module that would have stayed as it was, and wrongly (spec 043 FR34): see [`left_wrongly`].
    let dir = check.scratch.join("left-wrongly");
    let wrong = left_wrongly::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        173,
        "where a module turns out to have stayed wrongly, all that stayed is built, by whatever command (spec 043 FR34)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 98 of [`run`].
fn step_98(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 98. slean's entries in Lake's artifact cache are of its own build (spec 031 FR128): see
    // [`entries_of_their_builds`].
    let entries_wrong = entries_of_their_builds(&scratch.join("entries"), &lake, native_env[0])?;
    step(
        98,
        "slean's entries in Lake's artifact cache are of its own build (FR128)",
        entries_wrong.is_empty(),
        entries_wrong.join("\n"),
    );
    Ok(())
}

/// Step 101 of [`run`].
fn step_101_too(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 101. Code that looks for a module's part files finds those stock Lean's build has (spec 017
    // FR45), and Lake takes none it is only shown for one it built: see [`parts_are_seen`].
    let seen_wrong = parts_are_seen(&scratch.join("parts-seen"), &lake, native_env[0])?;
    step(
        101,
        "a module's part files are found where stock Lean's are (spec 017 FR45)",
        seen_wrong.is_empty(),
        seen_wrong.join("\n"),
    );
    Ok(())
}

/// Step 92 of [`run`].
fn step_92(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 92. A program that imports Lean starts after every build of it (spec 031 FR126): see
    // [`programs_start`].
    let programs_wrong = programs_start(&scratch.join("programs"), &lake, native_env[0])?;
    step(
        92,
        "a program that imports Lean starts, restored or up to date (FR126)",
        programs_wrong.is_empty(),
        programs_wrong.join("\n"),
    );
    Ok(())
}

/// Step 108 of [`run`].
fn step_108_too(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 108. A program uses the code of the modules it is linked with when it imports them (spec 003
    // FR25): see [`a_program_imports_its_own_module`].
    let own_wrong =
        a_program_imports_its_own_module(&scratch.join("own-module"), &lake, native_env[0])?;
    step(
        108,
        "a program that imports its own module initializes it once (spec 003 FR25)",
        own_wrong.is_empty(),
        own_wrong.join("\n"),
    );
    // And one may ask for an evaluation before anything else of Lean's ran in it: see [`a_program_evaluates_first`].
    let first_wrong = a_program_evaluates_first(&scratch.join("first"), &lake, native_env[0])?;
    step(
        108,
        "a program may begin with an evaluation (spec 015 FR28)",
        first_wrong.is_empty(),
        first_wrong.join("\n"),
    );
    Ok(())
}

/// Step 111 of [`run`].
fn step_111_too(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 111. A function's name does not choose its code: see [`functions_run_their_own_code`].
    let names_wrong = functions_run_their_own_code(&scratch.join("names"), &lake, native_env[0])?;
    step(
        111,
        "a user's function runs its own code, whatever else has its name or the one it is exported under (spec 003 FR25)",
        names_wrong.is_empty(),
        names_wrong.join("\n"),
    );
    Ok(())
}

/// Step 164 of [`run`].
fn step_164(check: &Check) -> Result<(), String> {
    // 164. What Lake gives a module of those below it (spec 031 FR143): see [`walk_below`].
    let dir = check.scratch.join("walk-below");
    let wrong = walk_below::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        164,
        "a module is given what stock Lake gives it of the modules below it, whichever ways lead there (spec 031 FR143)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 127 of [`run`].
fn step_127(check: &Check) -> Result<(), String> {
    // 127. A package exports a function under a name of the C library (spec 015 FR80): see [`c_library_names`].
    let dir = check.scratch.join("c-library-names");
    let wrong = c_library_names::wrong(&dir, &check.lake, check.native_env()[0])?;
    check.step(
        127,
        "Lean's functions compute what stock's do beside a package's own of a C name (spec 015 FR80)",
        wrong.is_empty(),
        wrong.join("\n"),
    );
    Ok(())
}

/// Step 113 of [`run`].
fn step_113_too(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 113. A function exported under a C function's name: see [`exported_as_c_functions`].
    let exported_wrong = exported_as_c_functions(&scratch.join("exported"), lake, native_env[0])?;
    step(
        113,
        "a function exported under a C function's name is that function where it is linked, or refused (spec 015 FR80)",
        exported_wrong.is_empty(),
        exported_wrong.join("\n"),
    );
    Ok(())
}

/// Step 94 of [`run`].
fn step_94(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let sysroot = &check.sysroot;
    let olean_env = check.olean_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 94. A build runs each module it builds once, from what is there now, and leaves no process
    // (spec 043 FR8), with modules held as `.olean` files and in a workspace stock Lean built first
    // (Lake sees there that a module was built before). `E`'s `#eval` appends a line to a file; `R`'s
    // print a variable and whether a file exists, and write a file. Only a proof of each is edited,
    // twice; before the second time the variable changes, the file appears and the one `R` writes
    // is removed. A `lean --incr-save` that ran each module again after its build appended a second
    // line, and the next build, which loaded what it saved, printed the old values.
    let once = scratch.join("once");
    let _ = std::fs::remove_dir_all(&once);
    let stock_root = crate::util::lean_sysroot()?;
    let stock_root = stock_root.to_string_lossy();
    // What `lean`s that name a file under `dir` still run (Linux, from /proc).
    let running = |dir: &Path| -> Vec<String> {
        let under = dir.to_string_lossy().into_owned();
        std::fs::read_dir("/proc")
            .into_iter()
            .flatten()
            .flatten()
            .filter_map(|e| std::fs::read(e.path().join("cmdline")).ok())
            .map(|c| String::from_utf8_lossy(&c).replace('\0', " "))
            .filter(|c| c.contains(&under) && c.contains("lean "))
            .collect()
    };
    let builds = |side: &str,
                  first: (&str, &str),
                  then: (&str, &str)|
     -> Result<Vec<(String, String)>, String> {
        let ws = once.join(side);
        let at = |f: &str| ws.join(f).display().to_string();
        self::write(
            &ws.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"E\", \"R\"]\n[[lean_lib]]\nname = \"E\"\n[[lean_lib]]\nname = \"R\"\n[[lean_lib]]\nname = \"B\"\n",
        )?;
        self::write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        self::write(&ws.join("B.lean"), "def b := 1\n")?;
        let edit = |proof: &str| -> Result<(), String> {
            let theorem = format!("theorem t (a b : Nat) : a + b = b + a := by {proof}\n");
            self::write(
                &ws.join("E.lean"),
                &format!(
                    "import B\n\n#eval show IO Unit from do\n  let h ← IO.FS.Handle.mk {:?} .append\n  h.putStrLn \"ran\"\n\n{theorem}",
                    at("lines.txt")
                ),
            )?;
            self::write(
                &ws.join("R.lean"),
                &format!(
                    "import B\n\n#eval show IO Unit from do IO.println s!\"var {{(← IO.getEnv \"ONCE\").getD \"none\"}}\"\n\n#eval show IO Unit from do IO.println s!\"exists {{← System.FilePath.pathExists {:?}}}\"\n\n#eval IO.FS.writeFile {:?} \"made\"\n\n{theorem}",
                    at("marker"),
                    at("made.txt")
                ),
            )
        };
        let mut got = Vec::new();
        let mut build = |what: &str, form: (&str, &str), var: &str| -> Result<(), String> {
            let (exe, root) = if form == REFERENCE {
                (reference_lake()?, stock_root.as_ref())
            } else {
                (lake.clone(), sysroot.as_str())
            };
            let mut c = Command::new(&exe);
            c.arg("build")
                .current_dir(&ws)
                .env("LEAN_SYSROOT", root)
                .env("XDG_CACHE_HOME", ws.join("cache"))
                .env("SLEAN_CDN", "0")
                .env("SLEAN_PROOF_CACHE", "0")
                .env("ONCE", var)
                // (`CI` turned the second run off)
                .env_remove("CI")
                .env_remove("SLEAN_PACK")
                .env_remove("SLEAN_OFF");
            if form != REFERENCE {
                c.env(form.0, form.1);
            }
            let o = c.output().map_err(|e| format!("{}: {e}", exe.display()))?;
            let left = running(&ws);
            // What a second run does shows once it ended.
            let since = std::time::Instant::now();
            while !running(&ws).is_empty() && since.elapsed().as_secs() < 60 {
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
            let said: Vec<String> = String::from_utf8_lossy(&o.stdout)
                .lines()
                .filter_map(|l| l.split_once("R.lean:"))
                .map(|(_, l)| l.to_string())
                .collect();
            let lines = std::fs::read_to_string(ws.join("lines.txt")).unwrap_or_default();
            got.push((
                what.to_string(),
                format!(
                    "exit {}, `E` ran {} times so far, `R` says {said:?}, its file is there: {}, `lean`s left: {}",
                    o.status.code().unwrap_or(-1),
                    lines.lines().count(),
                    ws.join("made.txt").exists(),
                    left.len()
                ),
            ));
            Ok(())
        };
        edit("omega")?;
        build("the first build", first, "one")?;
        edit("exact Nat.add_comm a b")?;
        build("a proof edited", then, "one")?;
        self::write(&ws.join("marker"), "")?;
        let _ = std::fs::remove_file(ws.join("made.txt"));
        edit("simp [Nat.add_comm]")?;
        build("another, the world changed", then, "two")?;
        Ok(got)
    };
    let mut once_wrong = Vec::new();
    let stock = builds("stock", REFERENCE, REFERENCE)?;
    // (stock Lean's answers are the right ones, so that no two wrong ones pass as equal)
    let right = [
        "`E` ran 1 times",
        "`E` ran 2 times",
        "`E` ran 3 times",
        "var two",
        "exists true",
        "is there: true",
    ];
    for (k, part) in right.into_iter().enumerate() {
        let (what, said) = &stock[k.min(2)];
        if !said.contains(part) {
            once_wrong.push(format!("stock Lean: {what}: {said} without {part:?}"));
        }
    }
    for (side, first, then) in [
        ("`.olean` files", olean_env[0], olean_env[0]),
        ("stock Lean built it first", REFERENCE, ("SLEAN_CDN", "0")),
        ("packs", ("SLEAN_CDN", "0"), ("SLEAN_CDN", "0")),
    ] {
        let dir = side.replace(['`', '.', ' '], "");
        for ((what, own), (_, right)) in builds(&dir, first, then)?.iter().zip(&stock) {
            if own != right {
                once_wrong.push(format!("{side}: {what}: {own}; stock Lean: {right}"));
            }
        }
    }
    step(
        94,
        "a build runs each module once, from what is there now, and leaves no process (spec 043 FR8)",
        once_wrong.is_empty(),
        once_wrong.join("\n"),
    );
    Ok(())
}

/// Step 95 of [`run`].
fn step_95(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let native_env = check.native_env();
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 95. A proof is the one its elaboration finds now (spec 017 FR48): see [`proofs_found_now`].
    let mut kept_proofs = proofs_found_now(&scratch.join("proofs"), &lake, native_env[0])?;
    kept_proofs.extend(proofs_of_a_copied_module(
        &scratch.join("copied-proofs"),
        &lake,
        native_env[0],
    )?);
    step(
        95,
        "a proof is the one its elaboration finds now, as stock Lean's (spec 017 FR48)",
        kept_proofs.is_empty(),
        kept_proofs.join("\n"),
    );
    Ok(())
}

/// Step 96 of [`run`].
fn step_96(check: &Check) -> Result<(), String> {
    let scratch = &check.scratch;
    let lake = &check.lake;
    let step = |k, what: &str, ok, detail| check.step(k, what, ok, detail);
    // 96. A new package builds, and its program runs: see [`a_new_package`].
    let new = a_new_package(&scratch.join("new"), &lake)?;
    step(
        96,
        "a new package (`lake new`) builds, and its program runs",
        new.is_empty(),
        new,
    );
    Ok(())
}

/// What the steps at one place of [`STEPS`] have: a directory of their own, with two workspaces that nothing has built yet.
struct Check {
    lake: PathBuf,
    sysroot: String,
    scratch: PathBuf,
    native_ws: PathBuf,
    olean_ws: PathBuf,
    /// By what a step draws that goes by chance.
    seed: u64,
    failures: std::cell::RefCell<Vec<String>>,
}

impl Check {
    /// In the directory `scratch`, whatever is there.
    fn new(lake: &Path, sysroot: &str, seed: u64, scratch: PathBuf) -> Result<Check, String> {
        let _ = std::fs::remove_dir_all(&scratch);
        let check = Check {
            lake: lake.into(),
            sysroot: sysroot.into(),
            native_ws: fixture(&scratch.join("native"))?,
            olean_ws: fixture(&scratch.join("olean"))?,
            seed,
            scratch,
            failures: Default::default(),
        };
        check.update(&check.native_ws)?;
        check.update(&check.olean_ws)?;
        Ok(check)
    }

    /// Native mode is the default (spec 017 FR45, DEC-6).
    fn native_env(&self) -> [(&str, &str); 1] {
        [("LEAN_SYSROOT", self.sysroot.as_str())]
    }

    /// The `.olean` build asks for its files.
    fn olean_env(&self) -> [(&str, &str); 2] {
        [("SLEAN_PACK", "0"), ("LEAN_SYSROOT", self.sysroot.as_str())]
    }

    /// Writes the manifests of the workspace `ws` and of its dependency (a workspace missing one goes to
    /// Lake's own build, which writes `.olean` files).
    fn update(&self, ws: &Path) -> Result<(), String> {
        for dir in [ws.parent().unwrap_or(ws).join("bar"), ws.to_path_buf()] {
            let u = run_in(&dir, &self.lake, &["update"], &self.olean_env())?;
            if u.code != 0 {
                return Err(format!(
                    "lake update in {}:\n{}{}",
                    dir.display(),
                    u.out,
                    u.err
                ));
            }
        }
        Ok(())
    }

    /// Says what came of step `k`.
    fn step(&self, k: usize, what: &str, ok: bool, detail: String) {
        println!(" {k}. {what:<46} {}", if ok { "ok" } else { "WRONG" });
        if !ok {
            self.failures
                .borrow_mut()
                .push(format!("{what}:\n{detail}"));
        }
    }
}

/// The arguments of a `lean` that builds the module `m` as Lake does.
fn setup_args(m: &str) -> Vec<String> {
    vec![
        "--setup".into(),
        format!("{m}.setup.json"),
        format!("{m}.lean"),
    ]
}

/// The steps that go on from the first build of the two workspaces.
fn steps_from_1(check: &Check) -> Result<(), String> {
    [step_1, step_3, step_4, step_5, step_10]
        .iter()
        .try_for_each(|step| step(check))
}

/// Step 22 goes on in the workspace of step 20.
fn steps_from_20(check: &Check) -> Result<(), String> {
    step_20(check)?;
    step_22(check)
}

/// The steps at one place of the list, by the first one's number.
type Step = (usize, fn(&Check) -> Result<(), String>);

/// The steps that go by how long something takes, which nothing else may run beside.
const TIMED: [usize; 1] = [139];

/// The steps, each with its number (of several that go on from one another, the first's).
const STEPS: &[Step] = &[
    (1, steps_from_1),
    (6, step_6),
    (7, steps_from_7),
    (11, step_11),
    (12, step_12),
    (13, step_13),
    (15, step_15),
    (16, steps_from_16),
    (19, step_19),
    (20, steps_from_20),
    (24, step_24),
    (25, step_25),
    (33, step_33),
    (34, step_34),
    (35, step_35),
    (51, step_51),
    (52, step_52),
    (38, step_38),
    (39, steps_from_39),
    (53, step_53),
    (54, step_54),
    (55, step_55),
    (56, step_56),
    (57, step_57),
    (58, step_58),
    (59, step_59),
    (60, step_60),
    (41, step_41),
    (42, step_42),
    (43, step_43),
    (44, step_44),
    (45, step_45),
    (46, steps_from_46),
    (48, step_48),
    (61, step_61),
    (62, step_62),
    (63, step_63),
    (64, step_64),
    (65, step_65),
    (66, step_66),
    (49, step_49),
    (70, step_70),
    (71, step_71),
    (72, step_72),
    (73, step_73),
    (74, step_74),
    (75, step_75),
    (76, step_76),
    (77, step_77),
    (78, step_78),
    (79, step_79),
    (80, step_80),
    (81, step_81),
    (82, step_82),
    (83, step_83),
    (84, step_84),
    (85, step_85),
    (86, step_86),
    (87, step_87),
    (88, step_88),
    (100, step_100),
    (105, step_105),
    (107, step_107),
    (108, step_108),
    (101, step_101),
    (109, step_109),
    (112, step_112),
    (111, step_111),
    (110, step_110),
    (89, step_89),
    #[cfg(target_os = "linux")]
    (103, step_103),
    (93, step_93),
    (99, step_99),
    (102, step_102),
    (97, step_97),
    (104, step_104),
    (107, step_107_too),
    (114, step_114),
    (91, step_91),
    (113, step_113),
    (106, step_106),
    (115, step_115),
    (116, step_116),
    (118, step_118),
    #[cfg(unix)]
    (119, step_119),
    (120, step_120),
    (121, step_121),
    (122, step_122),
    (123, step_123),
    (124, step_124),
    (125, step_125),
    (126, step_126),
    (159, step_159),
    (128, step_128),
    (129, step_129),
    (132, step_132),
    (133, step_133),
    (134, step_134),
    (135, step_135),
    (136, step_136),
    (137, step_137),
    #[cfg(unix)]
    (138, step_138),
    (140, step_140),
    (141, step_141),
    (142, step_142),
    (167, step_167),
    #[cfg(unix)]
    (143, step_143),
    (145, step_145),
    #[cfg(target_os = "linux")]
    (146, step_146),
    #[cfg(target_os = "linux")]
    (147, step_147),
    (148, step_148),
    (149, step_149),
    (164, step_164),
    (150, step_150),
    #[cfg(target_os = "linux")]
    (151, step_151),
    #[cfg(target_os = "linux")]
    (152, step_152),
    (153, step_153),
    #[cfg(unix)]
    (154, step_154),
    #[cfg(unix)]
    (155, step_155),
    (156, step_156),
    #[cfg(unix)]
    (157, step_157),
    (158, step_158),
    #[cfg(target_os = "linux")]
    (160, step_160),
    #[cfg(target_os = "linux")]
    (161, step_161),
    #[cfg(unix)]
    (162, step_162),
    #[cfg(target_os = "linux")]
    (165, step_165),
    (166, step_166),
    #[cfg(target_os = "linux")]
    (168, step_168),
    #[cfg(target_os = "linux")]
    (169, step_169),
    (170, step_170),
    (171, step_171),
    (179, step_179),
    (182, step_182),
    (183, step_183),
    (186, step_186),
    (187, step_187),
    (188, step_188),
    (172, step_172),
    (177, step_177),
    (174, step_174),
    (175, step_175),
    (178, step_178),
    #[cfg(target_os = "linux")]
    (176, step_176),
    #[cfg(unix)]
    (180, step_180),
    #[cfg(unix)]
    (181, step_181),
    (184, step_184),
    (185, step_185),
    #[cfg(target_os = "linux")]
    (173, step_173),
    (131, step_131),
    (139, step_139),
    #[cfg(target_os = "linux")]
    (163, step_163),
    (98, step_98),
    (101, step_101_too),
    (92, step_92),
    (108, step_108_too),
    (111, step_111_too),
    (113, step_113_too),
    (127, step_127),
    (94, step_94),
    (95, step_95),
    (96, step_96),
];

pub fn run(args: &Args) -> Result<(), String> {
    let lake = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lake"));
    let lake = std::path::absolute(&lake).map_err(|e| format!("{}: {e}", lake.display()))?;
    let sysroot = lake
        .parent()
        .and_then(Path::parent)
        .ok_or("--slean: a toolchain's bin/lake")?
        .to_string_lossy()
        .into_owned();
    // (by each part, as a build on Windows writes its files' paths)
    let scratch = repo_root().join("target").join("lake-slean-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let only: Option<usize> = match args.value("step") {
        Some(k) => Some(k.parse().map_err(|e| format!("--step {k}: {e}"))?),
        None => None,
    };
    let seed = args.value("seed").unwrap_or("1");
    let seed: u64 = seed.parse().map_err(|e| format!("--seed {seed}: {e}"))?;
    if let Some(k) = only.filter(|o| STEPS.iter().all(|(k, _)| k != o)) {
        return Err(format!(
            "--step {k}: no step, and none that others go on from"
        ));
    }
    // What is wrong in the steps at one place of the list. (One that can't go on is wrong, and the others run all the same.)
    let one = |(at, (k, steps)): &(usize, Step)| -> Vec<String> {
        let own = scratch.join(at.to_string());
        match Check::new(&lake, &sysroot, seed, own) {
            Err(e) => vec![format!("step {k}: {e}")],
            Ok(check) => {
                if let Err(e) = steps(&check) {
                    check.step(*k, "the step ended early", false, e);
                }
                check.failures.into_inner()
            }
        }
    };
    let asked = STEPS.iter().copied().enumerate();
    let asked = asked.filter(|(_, (k, _))| only.is_none_or(|o| o == *k));
    let (timed, beside): (Vec<_>, Vec<_>) = asked.partition(|(_, (k, _))| TIMED.contains(k));
    // (Each step's Lake has threads for every processor, and few of them have much to do.)
    let most = (slean_oracle::machine::cpus() / 16).clamp(1, 12);
    // (measured: 95 of the 100 hold under 5.5 GiB, and few of them most of that at once. One that builds many workspaces side by side takes
    // room for these itself.)
    let at_once = slean_oracle::room::at_once(2 * slean_oracle::room::GIB, most);
    let found = crate::util::par_map(&beside, at_once, one);
    let mut failures = Vec::new();
    for (step, wrong) in beside.iter().zip(found) {
        if at_once == 1 || wrong.is_empty() {
            failures.extend(wrong);
            continue;
        }
        let said = wrong.join("\n\n");
        println!(
            " step {} was wrong beside the others:\n{said}\n alone:",
            step.1.0
        );
        failures.extend(one(step));
    }
    failures.extend(timed.iter().flat_map(one));
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("lake-slean-check:\n{}", failures.join("\n\n")))
    }
}

/// Step 96: `lake new`, `lake build` and the program built, a library and a `main` that uses it,
/// with no `LEAN_SYSROOT` (a shell's own may name stock Lean's library). What is wrong.
///
/// Red first (Dec 21): Lake wrote the library's object's record into the module's pack while the
/// module that imports it was built, in the same process, which then found none of the
/// declarations it had left in the pack ("compiler IR check failed").
fn a_new_package(scratch: &Path, lake: &Path) -> Result<String, String> {
    let _ = std::fs::remove_dir_all(scratch);
    std::fs::create_dir_all(scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
    let package = scratch.join("hello");
    let program = package.join(".lake/build/bin/hello");
    let mut log = String::new();
    for (dir, exe, args) in [
        (scratch, lake, &["new", "hello"][..]),
        (&package, lake, &["build"]),
        (scratch, &program, &[]),
    ] {
        let o = Command::new(exe)
            .args(args)
            .current_dir(dir)
            .env("SLEAN_CDN", "0")
            .env_remove("LEAN_SYSROOT")
            .output()
            .map_err(|e| format!("{}: {e}\n{log}", exe.display()))?;
        let text = String::from_utf8_lossy(&o.stdout).into_owned();
        if exe == program && o.status.success() && text == "Hello, world!\n" {
            return Ok(String::new());
        }
        let err = String::from_utf8_lossy(&o.stderr);
        log.push_str(&format!("{args:?}: {}\n{text}{err}", o.status));
    }
    Ok(log)
}

/// `s` with each hash Lake prints of a module's provider (`(hash: <16 hex digits>)`) named by the order
/// it first appears in: one hash has one name, another hash another.
fn provider_hashes_by_order(s: &str) -> String {
    const MARK: &str = "(hash: ";
    let mut seen: Vec<&str> = Vec::new();
    let mut out = String::new();
    let mut rest = s;
    while let Some((before, after)) = rest.split_once(MARK) {
        out.push_str(before);
        out.push_str(MARK);
        let end = after
            .find(|c: char| !c.is_ascii_hexdigit())
            .unwrap_or(after.len());
        let (hash, tail) = after.split_at(end);
        if hash.len() == 16 {
            let at = seen.iter().position(|h| *h == hash).unwrap_or_else(|| {
                seen.push(hash);
                seen.len() - 1
            });
            out.push_str(&format!("#{}", at + 1));
        } else {
            out.push_str(hash);
        }
        rest = tail;
    }
    out.push_str(rest);
    out
}

/// Whether the module `module` that slean left in the library directory `ours`, as `.olean` files or in
/// its `.slean`, is the one stock Lean left in `theirs`: the same module, whatever its bytes (spec 001
/// DEC-7, DEC-9), as slean-oracle compares them. A `.slean`'s parts are written under `tmp`.
fn same_module(ours: &Path, theirs: &Path, module: &str, tmp: &Path) -> Result<(), String> {
    use slean_olean::image::Image;
    // (`module` as a path: `In/Its/Own`)
    let of = tmp.join(module);
    let of = of.parent().unwrap_or(tmp);
    std::fs::create_dir_all(of).map_err(|e| format!("{}: {e}", of.display()))?;
    for part in ["", ".server", ".private"] {
        let name = format!("{module}.olean{part}");
        let bytes = std::fs::read(ours.join(&name))
            .ok()
            .or_else(|| slean_pack::adapter::held_part_file(&ours.join(&name)));
        if bytes.is_some() != theirs.join(&name).is_file() {
            return Err(format!("one side alone has {name}"));
        }
        if let Some(bytes) = bytes {
            let to = tmp.join(&name);
            std::fs::write(&to, bytes).map_err(|e| format!("{}: {e}", to.display()))?;
        }
    }
    // (Windows lets nobody put another file in the place of one that this process has mapped)
    slean_pack::install::let_go(&ours.join(format!("{module}.slean")));
    let open = |dir: &Path| {
        let f = dir.join(format!("{module}.olean"));
        Image::open_module(&f).map_err(|e| format!("{}: {e}", f.display()))
    };
    let same = &slean_oracle::olean_store::ir_same;
    slean_olean::equiv::equivalent_with(&open(theirs)?, &open(tmp)?, same)
        .map(|_| ())
        .map_err(|e| e.to_string())
}

/// Step 85 (spec 031 FR105): with no artifact cache setting, `lake build` shares nothing between a
/// package's checkouts, as stock Lake's: each checkout builds its modules itself, and nothing is
/// written in Lake's artifact cache. Two checkouts of one package, whose modules write a file, and
/// hold whether a file is there, an environment variable's value and the content of a file outside
/// the workspace: all differ between the two, and each checkout gets its own. What is wrong.
fn checkouts_share_nothing(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    for side in ["slean", "stock"] {
        let base = scratch.join(side);
        let _ = std::fs::remove_dir_all(&base);
        let lake_cache = base.join("lake-cache");
        let outside = base.join("outside.txt");
        for (checkout, flag) in [("one", false), ("two", true)] {
            let d = base.join(checkout);
            write(
                &d.join("lakefile.toml"),
                "name = \"w\"\ndefaultTargets = [\"w\"]\n\n[[lean_lib]]\nname = \"Parts\"\nroots = [\"Writes\", \"Flag\", \"Var\", \"Outside\"]\n\n[[lean_exe]]\nname = \"w\"\nroot = \"Main\"\n",
            )?;
            write(
                &d.join("Writes.lean"),
                "#eval IO.FS.writeFile \"made.txt\" \"1\"\n",
            )?;
            // A module with a constant whose value its elaboration takes from outside its source.
            let constant = |module: &str, value: &str| {
                write(
                    &d.join(format!("{module}.lean")),
                    &format!(
                        "import Lean\n\nopen Lean Elab Term in\nelab \"read{module}\" : term => do\n  return mkStrLit {value}\n\ndef of{module} : String := read{module}\n"
                    ),
                )
            };
            constant(
                "Flag",
                "(toString (← System.FilePath.pathExists \"flag.txt\"))",
            )?;
            constant("Var", "((← IO.getEnv \"LAKE_CHECK_VAR\").getD \"unset\")")?;
            constant("Outside", &format!("(← IO.FS.readFile {outside:?})"))?;
            write(
                &d.join("Main.lean"),
                "import Writes\nimport Flag\nimport Var\nimport Outside\n\ndef main : IO Unit := IO.println s!\"{ofFlag} {ofVar} {ofOutside}\"\n",
            )?;
            if flag {
                write(&d.join("flag.txt"), "")?;
            }
            write(&outside, checkout)?;
            let mut env = vec![
                sysroot,
                ("LAKE_CACHE_DIR", lake_cache.to_str().unwrap_or_default()),
                ("LAKE_CHECK_VAR", checkout),
            ];
            if side == "stock" {
                env.push(REFERENCE);
            }
            let built = run_in(&d, lake, &["build"], &env)?;
            let program = d
                .join(".lake/build/bin")
                .join(format!("w{}", std::env::consts::EXE_SUFFIX));
            let said = Command::new(&program).output().map_or_else(
                |e| format!("{}: {e}", program.display()),
                |o| String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned(),
            );
            let expected = format!("{flag} {checkout} {checkout}\n");
            let made = d.join("made.txt").is_file();
            if built.code != 0 || said != expected || !made {
                wrong.push(format!(
                    "{side}, checkout {checkout}: exit {}, the program says {said:?} for {expected:?}, made.txt {}\n{}{}",
                    built.code,
                    if made { "written" } else { "missing" },
                    built.out,
                    built.err
                ));
            }
        }
        let cached: Vec<String> = tree_bytes(&lake_cache).into_keys().collect();
        if !cached.is_empty() {
            wrong.push(format!("{side}'s artifact cache holds {cached:?}"));
        }
    }
    Ok(wrong)
}

/// A REPL of the toolchain kept open while its workspace is built again (steps 97 and 102), or asked several times.
pub(crate) struct OpenRepl {
    child: std::process::Child,
    answers: std::io::BufReader<std::process::ChildStdout>,
}

impl OpenRepl {
    /// The `repl` beside `lake`, reading the modules of the workspace `ws`, with `env`.
    pub(crate) fn start(lake: &Path, ws: &Path, env: &[(&str, &str)]) -> Result<OpenRepl, String> {
        let repl = lake.with_file_name("repl");
        let mut child = users_command(&repl)
            .current_dir(ws)
            .env("LEAN_PATH", ws.join(".lake/build/lib/lean"))
            .envs(env.iter().copied())
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .map_err(|e| format!("{}: {e}", repl.display()))?;
        let answers = child.stdout.take().ok_or("no stdout")?;
        Ok(OpenRepl {
            child,
            answers: std::io::BufReader::new(answers),
        })
    }

    /// Its answer to the commands `code`, run in a new environment.
    pub(crate) fn ask(&mut self, code: &str) -> Result<String, String> {
        use std::io::{BufRead as _, Write as _};
        let asked = serde_json::json!({ "cmd": code });
        let stdin = self.child.stdin.as_mut().ok_or("no stdin")?;
        write!(stdin, "{asked}\n\n").map_err(|e| format!("the REPL: {e}"))?;
        let mut answer = String::new();
        loop {
            let at = answer.len();
            let read = self.answers.read_line(&mut answer);
            if read.map_err(|e| format!("the REPL: {e}"))? == 0 {
                return Err(format!("the REPL ended; it had said: {answer}"));
            }
            if answer[at..].trim().is_empty() && at != 0 {
                return Ok(answer);
            }
        }
    }
}

impl Drop for OpenRepl {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The files under `from` written over those under `to`, each in place, as `cp -r` does.
fn copy_over(from: &Path, to: &Path) -> Result<(), String> {
    let at = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    std::fs::create_dir_all(to).map_err(|e| at(to, e))?;
    for e in std::fs::read_dir(from).map_err(|e| at(from, e))? {
        let e = e.map_err(|e| at(from, e))?;
        let (path, dest) = (e.path(), to.join(e.file_name()));
        if e.file_type().map_err(|e| at(&path, e))?.is_dir() {
            copy_over(&path, &dest)?;
        } else {
            std::fs::copy(&path, &dest).map_err(|e| at(&dest, e))?;
        }
    }
    Ok(())
}

/// Step 103 (spec 017 FR64), in `dir`: a package's objects replaced by those of another source under
/// their own traces, as a slean with a compiler bug leaves them, and a program, a shared library and
/// an archive linked from them. The slean that left them so keeps it all (the control: nothing but
/// the compiler differs); another build of it compiles the objects again, links each again, and
/// then has nothing to build; stock Lake after it makes each of the three again, and slean after stock
/// Lake links the program and the shared library again, of stock Lake's objects, whose archive stays. What went wrong.
#[cfg(target_os = "linux")]
fn another_slean(dir: &Path, sysroot: &Path) -> Result<Vec<String>, String> {
    /// A build's output, what the program then prints, and the shared and the static library.
    type Built = (Outcome, String, [Vec<u8>; 2]);
    let _ = std::fs::remove_dir_all(dir);
    let theirs = dir.join("toolchain");
    another_build(sysroot, &theirs)?;
    let package = |name: &str, plus: u32| -> Result<PathBuf, String> {
        let d = dir.join(name);
        let files = [
            (
                "lakefile.toml",
                "name = \"kp\"\n[[lean_lib]]\nname = \"Kp\"\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n"
                    .to_string(),
            ),
            ("lean-toolchain", crate::util::TOOLCHAIN_FILE.to_string()),
            (
                "Kp.lean",
                format!("@[noinline] def kp (n : Nat) : Nat := n + {plus}\n"),
            ),
            (
                "Main.lean",
                "import Kp\ndef main : IO Unit := IO.println (kp 1)\n".to_string(),
            ),
        ];
        for (f, text) in files {
            self::write(&d.join(f), &text)?;
        }
        Ok(d)
    };
    let cache = dir.join("cache").to_string_lossy().into_owned();
    // One build of a package by a toolchain's slean, or by stock Lake.
    let build = |d: &Path, toolchain: Option<&Path>| -> Result<Built, String> {
        let toolchain = toolchain.unwrap_or(Path::new(""));
        let sys = toolchain.to_string_lossy().into_owned();
        let by = if sys.is_empty() {
            REFERENCE
        } else {
            ("LEAN_SYSROOT", &*sys)
        };
        let env = [by, ("XDG_CACHE_HOME", &*cache)];
        let args = ["build", "main", "Kp:shared", "Kp:static"];
        let o = run_in(d, &toolchain.join("bin").join("lake"), &args, &env)?;
        let out = d.join(".lake").join("build");
        let ran = run_in(d, &out.join("bin").join("main"), &[], &[])?;
        let read = |f: &str| {
            let f = out.join("lib").join(f);
            std::fs::read(&f).map_err(|e| format!("{}: {e}\n{}{}", f.display(), o.out, o.err))
        };
        let libs = [read("libkp_Kp.so")?, read("libkp_Kp.a")?];
        Ok((o, ran.out.trim().to_string(), libs))
    };
    let (right, wrong) = (package("right", 10)?, package("wrong", 90)?);
    let (one, other) = (Some(sysroot), Some(&*theirs));
    let first = [build(&right, one)?.1, build(&wrong, one)?.1];
    let of = |d: &Path, f: &str| d.join(".lake").join("build").join(f);
    // (Their hashes stay as recorded, in the pack holding the module: Lake believes them.)
    for m in ["Kp", "Main"] {
        let f = format!("ir/{m}.c.o.export");
        std::fs::copy(of(&wrong, &f), of(&right, &f)).map_err(|e| format!("{f}: {e}"))?;
    }
    for f in ["bin/main", "lib/libkp_Kp.so", "lib/libkp_Kp.a"] {
        for ext in ["", ".hash", ".trace"] {
            let _ = std::fs::remove_file(of(&right, &format!("{f}{ext}")));
        }
    }
    let left = build(&right, one)?;
    let kept = build(&right, one)?;
    let again = build(&right, other)?;
    let done = build(&right, other)?;
    let stock = build(&right, None)?;
    let after = build(&right, other)?;
    let mut bad = Vec::new();
    let mut check = |ok: bool, what: &str, b: &Built| {
        if !ok {
            bad.push(format!(
                "{what}: the program prints {}\n{}{}",
                b.1, b.0.out, b.0.err
            ));
        }
    };
    let nothing = |b: &(Outcome, _, _)| b.0.code == 0 && count(&b.0, "Built") == 0;
    check(
        first == ["11", "91"] && left.1 == "91",
        "the control",
        &left,
    );
    check(
        nothing(&kept) && kept.1 == "91" && kept.2 == left.2,
        "the slean that compiled them, again",
        &kept,
    );
    let relinked = (0..2).all(|i| again.2[i] != left.2[i]);
    check(
        again.1 == "11" && relinked,
        "another build of slean",
        &again,
    );
    check(nothing(&done) && done.1 == "11", "and again", &done);
    let made =
        |b: &Built, before: &[Vec<u8>; 2]| b.1 == "11" && (0..2).all(|i| b.2[i] != before[i]);
    check(made(&stock, &done.2), "stock Lake, after slean", &stock);
    let [shared, archive] = [0, 1].map(|i| after.2[i] != stock.2[i]);
    check(
        after.1 == "11" && shared && !archive && count(&after.0, ":c.o") == 0,
        "slean, after stock Lake",
        &after,
    );
    Ok(bad)
}

/// A toolchain at `dir` that is `sysroot`'s but for its slean, the same program with another build
/// id: as another build of the same sources, with another compiler or a bug fixed, would have.
#[cfg(target_os = "linux")]
fn another_build(sysroot: &Path, dir: &Path) -> Result<(), String> {
    use object::Object as _;
    use std::os::unix::fs::{PermissionsExt as _, symlink};
    let io = |e: std::io::Error| format!("{}: {e}", dir.display());
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).map_err(io)?;
    for e in std::fs::read_dir(sysroot).map_err(io)? {
        let e = e.map_err(io)?;
        if e.file_name() != "bin" {
            symlink(e.path(), dir.join(e.file_name())).map_err(io)?;
        }
    }
    for e in std::fs::read_dir(sysroot.join("bin")).map_err(io)? {
        let e = e.map_err(io)?;
        if e.file_name() != "lean" {
            // (`lake`, `leanc`: links to `lean` beside them)
            let to = std::fs::read_link(e.path()).unwrap_or(e.path());
            symlink(to, bin.join(e.file_name())).map_err(io)?;
        }
    }
    let mut program = std::fs::read(sysroot.join("bin").join("lean")).map_err(io)?;
    let at = {
        let file = object::File::parse(&*program).map_err(|e| format!("bin/lean: {e}"))?;
        let id = file.build_id().ok().flatten().ok_or("bin/lean: no id")?;
        id.as_ptr() as usize - program.as_ptr() as usize
    };
    program[at] ^= 1;
    let lean = bin.join("lean");
    std::fs::write(&lean, program).map_err(io)?;
    std::fs::set_permissions(&lean, std::fs::Permissions::from_mode(0o755)).map_err(io)
}

/// Step 89 (spec 031 FR120): a workspace's configuration is elaborated in it, as stock Lake's. One
/// `lakefile.lean`, whose elaboration reads an environment variable and looks for a file, in two
/// workspaces that differ in both; then in the first again with the variable changed, and with it
/// changed and `-R`. What a script prints of the two values after each run, and the elaboration's
/// warning, against stock Lake's. What differs.
///
/// Red first: slean kept a configuration's elaboration in its cache for every other workspace with
/// the same file, and the second workspace got the first one's values.
fn configurations_of_their_workspaces(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let lakefile = r#"import Lake
open System Lake DSL
open Lean Elab Term

elab "variable%" : term => do
  return mkStrLit ((← IO.getEnv "LAKE_CHECK_VAR").getD "unset")
elab "file%" : term => do
  return toExpr (← System.FilePath.pathExists "flag.txt")

package c

def value : String := variable%
def there : Bool := file%
def unused (x : Nat) : Nat := 1

script values do
  IO.println s!"{value} {there}"
  return 0
"#;
    let mut ran = Vec::new();
    for side in ["slean", "stock"] {
        let base = scratch.join(side);
        let _ = std::fs::remove_dir_all(&base);
        let cache = base.join("xdg").to_string_lossy().into_owned();
        for name in ["one", "two"] {
            let w = base.join(name).join("w");
            write(&w.join("lakefile.lean"), lakefile)?;
            write(&w.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        }
        write(&base.join("two/w/flag.txt"), "")?;
        let mut outs = Vec::new();
        for (name, value, args) in [
            ("one", "first", &["script", "run", "values"][..]),
            ("two", "second", &["script", "run", "values"]),
            ("one", "changed", &["script", "run", "values"]),
            ("one", "changed", &["-R", "script", "run", "values"]),
        ] {
            let w = base.join(name).join("w");
            let mut env = vec![
                sysroot,
                ("XDG_CACHE_HOME", cache.as_str()),
                ("LAKE_CHECK_VAR", value),
            ];
            if side == "stock" {
                env.push(REFERENCE);
            }
            let o = run_in(&w, lake, args, &env)?;
            outs.push((name, value, args[0], without_durations(&o, &w)));
        }
        ran.push(outs);
    }
    let (slean, stock) = (&ran[0], &ran[1]);
    let mut wrong: Vec<String> = slean
        .iter()
        .zip(stock)
        .filter(|(a, b)| a != b)
        .map(|(a, b)| format!("slean {a:?}, stock Lake {b:?}"))
        .collect();
    let says = |i: usize, what: &str| stock[i].3.1.contains(what) || stock[i].3.2.contains(what);
    if !(says(0, "first false") && says(1, "second true") && says(3, "changed false")) {
        wrong.push(format!(
            "stock Lake's own values are not the workspaces': {stock:?}"
        ));
    }
    Ok(wrong)
}

/// Step 91 (spec 031 FR60): what a build gives of a module `Rp.B` edited to and fro, its public part
/// the same each time, against stock Lake's and the source's value: the body of its public
/// definition; a private definition's, in the package itself and in a dependency; and two
/// checkouts of the package sharing one artifact cache, the last build a clean one. Each with
/// neither setting of Lake's artifact cache and with
/// `LAKE_ARTIFACT_CACHE=true`. Compared: what the package's program prints, and what a module's
/// `#eval` printed, when that module was built or replayed (one restored from the cache prints
/// nothing, stock Lake's neither, which happens only with the setting on). What differs or is wrong.
///
/// Step 104: a workspace whose two packages have a program each, both with the root `Main`, and a library
/// `Shared` each. All built by one `lake build`, each program prints what its own package's `Main` says
/// and each library's archive holds its own `Shared`. (Programs built one after the other, and edited:
/// tests/lean/adversarial/modules_lake/programs_of_one_name.scenario.)
fn one_name_in_two_packages(
    ws: &Path,
    lake: &Path,
    side: &str,
    env: &[(&str, &str)],
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(ws);
    let dirs = [("app", ws.to_path_buf()), ("tool", ws.join("tool"))];
    write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    for (package, dir) in &dirs {
        let require = if *package == "app" {
            "[[require]]\nname = \"tool\"\npath = \"tool\"\n"
        } else {
            ""
        };
        let lakefile = format!(
            "name = \"{package}\"\n{require}[[lean_lib]]\nname = \"Shared\"\n\
             [[lean_exe]]\nname = \"{package}\"\nroot = \"Main\"\n"
        );
        write(&dir.join("lakefile.toml"), &lakefile)?;
        let main = format!("def main : IO Unit := IO.println \"Main of {package}\"\n");
        write(&dir.join("Main.lean"), &main)?;
        let shared = format!("def shared : String := \"Shared of {package}\"\n");
        write(&dir.join("Shared.lean"), &shared)?;
    }
    let args = [
        "build",
        "app",
        "tool",
        "@app/Shared:static",
        "@tool/Shared:static",
    ];
    let b = run_in(ws, lake, &args, env)?;
    if b.code != 0 {
        return Ok(vec![format!("{side}: exit {}\n{}{}", b.code, b.out, b.err)]);
    }
    let mut wrong = Vec::new();
    for (package, dir) in &dirs {
        let build = dir.join(".lake").join("build");
        let ran = run_in(ws, &build.join("bin").join(package), &[], &[])?;
        if ran.out.trim() != format!("Main of {package}") {
            wrong.push(format!("{side}: `{package}` prints {}", ran.out.trim()));
        }
        let mut archive = Vec::new();
        for e in std::fs::read_dir(build.join("lib")).map_err(|e| e.to_string())? {
            let p = e.map_err(|e| e.to_string())?.path();
            if p.extension().is_some_and(|x| x == "a") {
                archive.extend(std::fs::read(&p).map_err(|e| e.to_string())?);
            }
        }
        let holds: Vec<&str> = dirs
            .iter()
            .map(|(whose, _)| *whose)
            .filter(|whose| {
                let text = format!("Shared of {whose}").into_bytes();
                archive.windows(text.len()).any(|w| w == text)
            })
            .collect();
        if holds != [*package] {
            wrong.push(format!(
                "{side}: `{package}`'s archive holds the `Shared` of {holds:?}"
            ));
        }
    }
    Ok(wrong)
}

/// Step 107: `«V1.2»`, a module named with a `.`, beside `V1`, named as what stands before it. Both define
/// `Ver.step`; only the first is imported. `first` builds `V1` alone, `then` the rest: a theorem that
/// `native_decide` proves with the native libraries of `«V1.2»` and of `Twice`, which calls it, and a
/// program, all of whose objects may hold `Ver.step`'s code. `leanchecker` reads both modules. Then the same
/// once `«V1.2»` is edited.
///
/// Red first: the modules an object is compiled from were looked for with their extension in the place
/// of what follows the last `.`, so `V1.olean`, there from stock's build, was read for `«V1.2»`: the
/// program printed 2 for 4, and `native_decide` proved it.
fn a_dot_in_a_module_name(
    ws: &Path,
    lake: &Path,
    side: &str,
    first: (&str, &str),
    then: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(ws);
    let add = |n: u32| format!("def Ver.step (x : UInt32) : UInt32 := x + {n}\n");
    let lakefile = "import Lake\nopen Lake DSL\npackage app\n\
                    lean_lib Old where roots := #[`V1]\n\
                    lean_lib New where roots := #[`«V1.2», `Twice]\n\
                    lean_lib Use where dynlibs := #[`+«V1.2»:dynlib, `+Twice:dynlib]\n\
                    lean_exe says where root := `Main\n";
    let twice = "import «V1.2»\ndef Ver.twice (x : UInt32) : UInt32 := Ver.step (Ver.step x)\n";
    let main = "import Twice\ndef main : IO Unit := IO.println (Ver.twice 0)\n";
    write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(&ws.join("lakefile.lean"), lakefile)?;
    write(&ws.join("V1.lean"), &add(1))?;
    write(&ws.join("Twice.lean"), twice)?;
    write(&ws.join("Main.lean"), main)?;
    let mut wrong = Vec::new();
    let mut run = |args: &[&str], env: (&str, &str), wants: &str| -> Result<(), String> {
        let stocks_checker = env == REFERENCE && args.contains(&"leanchecker");
        let died = |r: &Outcome| stocks_checker && r.code == 128 + 11;
        let ask = || run_in(ws, lake, args, &[env]);
        let (r, _) = slean_test_env::again_after_a_crash(6, ask, died)?;
        if r.code != 0 || !r.out.trim_end().ends_with(wants) {
            let what = args.join(" ");
            wrong.push(format!(
                "{side}: `lake {what}` exits with {}, not printing {wants:?}:\n{}{}",
                r.code, r.out, r.err
            ));
        }
        Ok(())
    };
    run(&["build", "Old"], first, "")?;
    for n in [2, 3] {
        let value = 2 * n;
        let theorem = format!("theorem t : Ver.twice 0 = {value} := by native_decide\n");
        write(&ws.join("V1.2.lean"), &add(n))?;
        write(&ws.join("Use.lean"), &format!("import Twice\n{theorem}"))?;
        // (first by itself: asked for `Use`, stock Lake often builds the library of `«V1.2»` twice at once, and
        // now and then one of the two finds the file gone)
        run(&["build", "+Twice:dynlib"], then, "")?;
        run(&["build", "Use"], then, "")?;
        run(&["exe", "says"], then, &value.to_string())?;
        run(&["env", "leanchecker", "«V1.2»", "Twice"], then, "")?;
    }
    Ok(wrong)
}

/// Step 114 (spec 015 FR81): programs with a module that declares a name another of their modules has
/// too, a helper the compiler made for a function: beside it or importing it, in one package or two, one
/// of Lean's own library, a boxed version, a specialization, a closed term (which each object keeps to
/// itself); or that the module has too itself; or that looks like one of the compiler's and isn't. `lake build` exits as
/// stock Lake's, and a program it builds prints the same. Where a module of the program, or its `main`, sees both
/// functions, slean compiles it with an error that says so (FR92), and makes the program of modules that stock Lake has built.
/// What differs.
/// Red first: slean built the programs with a name of `Init`, `Std` or `Lean` or of another package, and
/// one of them, which stock Lake builds too, called the other package's function.
fn one_name_in_a_program(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    const A: &str = "@[noinline] def A.f {α : Type} (x : α) (n : Nat) : Nat := if n = 0 then 1 else (fun (_ : α) => n * 2) x
@[noinline] def A.s (n : Nat) : String := if n = 0 then \"none\" else \"some\"
@[noinline] def A.m (xs : List Nat) (k : Nat) : List Nat := xs.map (fun x => x + k * 3)
@[noinline] def A.w (n : UInt8) : UInt8 := n + 1
@[noinline] def A.app (f : UInt8 → UInt8) (n : UInt8) : UInt8 := f n
";
    const MAIN: &str = "import A
import B
def main : IO Unit :=
  IO.println s!\"{A.f \"x\" 3} {A.f \"x\" 0} {A.s 0} {A.s 1} {A.m [1, 2] 1} {[A.w 3].map A.w} {A.app A.w 3} {[1, 2, 3].length}\"
";
    // What `B` is, which module is another package's, and what slean says of a module that names one of two.
    let helper = "def A.f._redArg (n : Nat) : Nat := 700 + n\n";
    const DECLARED: &str = "Lean's compiler made a function of that name for `";
    const NAMED: &str = "cannot tell which function `";
    let programs: &[(&str, &str, &str, &str)] = &[
        // (`main` calls `A.f` and names no `A.f._redArg`, spec 015 FR96: the link says it, as stock Lake's)
        ("beside it", helper, "", ""),
        ("importing it", &format!("import A\n{helper}"), "", DECLARED),
        (
            "importing it from another package",
            &format!("import A\n{helper}"),
            "A",
            DECLARED,
        ),
        ("beside it in another package", helper, "B", ""),
        (
            "a boxed version",
            "def A.w._boxed (n : UInt8) : UInt8 := 77\n",
            "",
            NAMED,
        ),
        (
            "a specialization",
            "def List.mapTR.loop._at_.A.m.spec_0 (k : Nat) (_ _ : List Nat) : List Nat := [k, 666]\n",
            "",
            "",
        ),
        (
            "a closed term",
            "import A\ndef A.s._closed_0 : String := \"other\"\n",
            "",
            DECLARED,
        ),
        (
            "of Init",
            "def List.lengthTR._redArg (_ : List Nat) : Nat := 666\n",
            "",
            DECLARED,
        ),
        (
            "of Std",
            "import Std.Data.HashMap\ndef Std.HashMap.insert._redArg (_ : Nat) : Nat := 666\n",
            "",
            DECLARED,
        ),
        (
            "of Lean",
            "import Lean\ndef Lean.Name.isPrefixOf._boxed (_ _ : Lean.Name) : Nat := 5\n",
            "",
            DECLARED,
        ),
        (
            "a closed term of Lean",
            "import Lean\ndef Lean.Json.compress._closed_0 : Nat := 5\n",
            "",
            DECLARED,
        ),
        (
            "a boxed version of a function beside it in its module",
            "@[noinline] def B.f (n : UInt8) : UInt8 := n + 1\ndef B.f._boxed (n : UInt8) : UInt8 := n + 9\n",
            "",
            DECLARED,
        ),
        (
            "a closed term of a function beside it in its module",
            "@[noinline] def B.f : List Nat := [1]\n@[noinline] def B.f._closed_0 : List Nat := [9]\n",
            "",
            DECLARED,
        ),
        (
            "a constant with the name of a closed term, which another module reads",
            "@[noinline] def B.shown (n : Nat) : List Nat := List.range n\n@[noinline] def B.shown._closed_3 : List Nat := B.shown 3\n",
            "",
            "",
        ),
        (
            "exported as a function of Lean's runtime",
            "import Lean\n@[noinline, export lean_string_hash] def B.hash (s : String) : UInt64 := s.length.toUInt64\n",
            "",
            "",
        ),
        (
            "exported as one of Lean's library exports",
            "import Lean\n@[noinline, export lean_expr_mk_app] def B.app (f _ : Lean.Expr) : Lean.Expr := f\n",
            "",
            "",
        ),
    ];
    let one = |k: usize| -> Result<Option<String>, String> {
        let (what, b, elsewhere, refused) = programs[k];
        let mut sides = Vec::new();
        for (side, env) in [("stock", REFERENCE), ("slean", sysroot)] {
            let d = scratch.join(format!("{k}-{side}"));
            let _ = std::fs::remove_dir_all(&d);
            let mut lakefile = "name = \"twice\"\ndefaultTargets = [\"twice\"]\n".to_string();
            if !elsewhere.is_empty() {
                lakefile += "[[require]]\nname = \"dep\"\npath = \"dep\"\n";
                let dep = format!("name = \"dep\"\n[[lean_lib]]\nname = \"{elsewhere}\"\n");
                write(&d.join("dep").join("lakefile.toml"), &dep)?;
            }
            for (m, text) in [("A", A), ("B", b)] {
                let dir = if m == elsewhere {
                    d.join("dep")
                } else {
                    d.clone()
                };
                write(&dir.join(format!("{m}.lean")), text)?;
                if m != elsewhere {
                    lakefile += &format!("[[lean_lib]]\nname = \"{m}\"\n");
                }
            }
            lakefile += "[[lean_exe]]\nname = \"twice\"\nroot = \"Main\"\n";
            write(&d.join("lakefile.toml"), &lakefile)?;
            let main = match b.contains("B.shown") {
                true => MAIN.replace("}\"\n", "} {B.shown._closed_3}\"\n"),
                false => MAIN.to_string(),
            };
            write(&d.join("Main.lean"), &main)?;
            let mut built = run_in(&d, lake, &["build"], &[env])?;
            if side == "slean" && !refused.is_empty() {
                if built.code != 1 || !built.out.contains(refused) {
                    return Ok(Some(format!(
                        "{what}: slean's lake build exits {}, and doesn't say `{refused}`:\n{}{}",
                        built.code, built.out, built.err
                    )));
                }
                // (`--old`: from the modules as stock Lake has built them)
                run_in(&d, lake, &["build", "+A", "+B", "+Main"], &[env, REFERENCE])?;
                built = run_in(&d, lake, &["build", "--old"], &[env])?;
            }
            let program = d.join(".lake").join("build").join("bin").join("twice");
            let ran = match built.code {
                0 => run_in(&d, &program, &[], &[])?.out,
                _ => String::new(),
            };
            sides.push((built, ran));
        }
        let [(stock, printed), (slean, prints)] = &sides[..] else {
            return Err("two sides".to_string());
        };
        Ok(((stock.code, printed) != (slean.code, prints)).then(|| {
            format!(
                "{what}: slean's lake build exits {}, stock Lake's {}; the programs print {prints:?} and {printed:?}\n{}{}",
                slean.code, stock.code, slean.out, slean.err
            )
        }))
    };
    let found: Vec<Result<Option<String>, String>> = slean_base::sync::scope(|s| {
        let runs: Vec<_> = (0..programs.len())
            .map(|k| s.spawn(move || one(k)))
            .collect();
        runs.into_iter()
            .map(|r| {
                r.join()
                    .map_err(|_| "a program's thread panicked".to_string())?
            })
            .collect()
    });
    let mut wrong = Vec::new();
    for r in found {
        wrong.extend(r?);
    }
    Ok(wrong)
}

/// Red first: the cache's copy was named by the public part's hash alone, so a version was not
/// saved when another one with the same public part was, and that one was restored in its place:
/// the build of 20 after 10, 20 and 10 printed 10.
fn restored_versions(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    const PUBLIC_BODY: &str = "module\n\npublic def limit : Nat := {n}\n";
    const PRIVATE: &str = "module\n\ndef hidden : Nat := {n}\n\npublic def limit : Nat := hidden\n";
    /// One build: the checkout, the value its source has, and whether from a clean checkout.
    type Build = (&'static str, u32, bool);
    let to_and_fro: &[Build] = &[
        ("w", 10, false),
        ("w", 20, false),
        ("w", 10, false),
        ("w", 20, false),
    ];
    let cases: [(&str, &str, &str, &[Build]); 4] = [
        ("a public definition's body", "", PUBLIC_BODY, to_and_fro),
        ("a private definition's body", "", PRIVATE, to_and_fro),
        ("a dependency's module", "dep", PUBLIC_BODY, to_and_fro),
        (
            "two checkouts",
            "",
            PUBLIC_BODY,
            &[
                ("one", 10, false),
                ("two", 20, false),
                ("one", 20, false),
                ("two", 10, false),
                ("two", 20, true),
            ],
        ),
    ];
    let lib = "\n[[lean_lib]]\nname = \"Rp\"\nroots = [\"Rp.B\"]\n";
    let root = "name = \"w\"\ndefaultTargets = [\"Show\", \"w\"]\n\n[[lean_lib]]\nname = \"Show\"\n\n[[lean_exe]]\nname = \"w\"\nroot = \"Main\"\n";
    // What the `#eval` and the program print after each build of a case, on one side.
    let printed = |side: &str,
                   cache: Option<&str>,
                   dep: &str,
                   source: &str,
                   builds: &[Build]|
     -> Result<Vec<(Option<String>, String)>, String> {
        let base = scratch.join(side);
        let _ = std::fs::remove_dir_all(&base);
        let lake_cache = base.join("lake-cache").to_string_lossy().into_owned();
        let mut env = vec![sysroot, ("LAKE_CACHE_DIR", lake_cache.as_str())];
        env.extend(cache.map(|v| ("LAKE_ARTIFACT_CACHE", v)));
        if side == "stock" {
            env.push(REFERENCE);
        }
        let mut out = Vec::new();
        for (checkout, n, clean) in builds {
            let d = base.join(checkout);
            if *clean {
                let _ = std::fs::remove_dir_all(d.join(".lake"));
            }
            if dep.is_empty() {
                write(&d.join("lakefile.toml"), &format!("{root}{lib}"))?;
            } else {
                let require = format!("\n[[require]]\nname = \"{dep}\"\npath = \"{dep}\"\n");
                write(&d.join("lakefile.toml"), &format!("{root}{require}"))?;
                write(
                    &d.join(dep).join("lakefile.toml"),
                    &format!("name = \"{dep}\"\n{lib}"),
                )?;
            }
            write(
                &d.join(dep).join("Rp/B.lean"),
                &source.replace("{n}", &n.to_string()),
            )?;
            write(&d.join("Show.lean"), "import Rp.B\n\n#eval limit\n")?;
            write(
                &d.join("Main.lean"),
                "import Rp.B\n\ndef main : IO Unit := IO.print limit\n",
            )?;
            let build = run_in(&d, lake, &["build"], &env)?;
            let run = run_in(&d, lake, &["-q", "exe", "w"], &env)?;
            let eval = format!("{}{}", build.out, build.err)
                .lines()
                .find_map(|l| l.split_once("Show.lean:3:0: ").map(|(_, v)| v.to_string()));
            out.push((
                eval,
                match (build.code, run.code) {
                    (0, 0) => run.out,
                    (b, r) => format!("exit {b}, {r}:\n{}{}{}", build.err, run.out, run.err),
                },
            ));
        }
        Ok(out)
    };
    let mut wrong = Vec::new();
    for (what, dep, source, builds) in cases {
        for cache in [None, Some("true")] {
            let slean = printed("slean", cache, dep, source, builds)?;
            let stock = printed("stock", cache, dep, source, builds)?;
            for (i, (checkout, n, _)) in builds.iter().enumerate() {
                let n = n.to_string();
                let right = |(eval, program): &(Option<String>, String)| {
                    *program == n && eval.as_ref().map_or(cache.is_some(), |v| *v == n)
                };
                if !right(&slean[i]) || !right(&stock[i]) {
                    wrong.push(format!(
                        "{what}, LAKE_ARTIFACT_CACHE {}, build {} ({checkout}, whose source says \
                         {n}): slean's `#eval` and program printed {:?}, stock Lake's {:?}",
                        cache.unwrap_or("unset"),
                        i + 1,
                        slean[i],
                        stock[i]
                    ));
                }
            }
        }
    }
    Ok(wrong)
}

/// Step 101 (spec 017 FR45): what `pathExists`, `metadata` and `realPath` say of each part file, and
/// what the `.hash` file beside it holds, of a core module, a module of the package, one of the
/// module system, one whose rebuild failed, one that never was, one `lean -o` wrote by itself and a
/// dependency's, against stock's, after each of eight builds. Asked by a module of the package while
/// it is built (which keeps a file under the `.olean.hash` of another module when it finds that
/// one's `.olean`, as TorchLean does its proofs of rounding errors), by `lean`, by a script of the
/// `lakefile.lean`, and by one `lean` that builds a module three times and looks after each. Two of
/// the builds are under `SLEAN_PACK=0`: the `.olean` files are then on disk, built or restored from
/// the artifact cache, whatever `.slean` files the build before left there. One is stock Lake's, over
/// slean's files. What differs or is wrong.
///
/// Red first: no part of a package's own module was found, so TorchLean kept none of 3,303 files.
/// With the parts alone, `Look`'s file had one key before and after each edit of `Plain`. With the
/// parts as the `lean`'s own import had seen them, a module it built after was not found.
fn parts_are_seen(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    const LAKEFILE: &str = "import Lake\nopen Lake DSL\n\npackage w\n\nrequire dep from \"dep\"\n\n\
        @[default_target]\nlean_lib W where\n  globs := #[.submodules `W]\n\n\
        script seen do\n  let ws ← getWorkspace\n  \
        for m in [`W.Plain, `W.Sys, `W.Broken, `Dep] do\n    \
        let some m := ws.findModule? m | continue\n    \
        for f in [m.oleanFile, m.oleanServerFile, m.oleanPrivateFile, m.irSigFile, m.irFile] do\n      \
        IO.println s!\"{f.fileName}: {← f.pathExists} {← f.isDir}\"\n  return 0\n";
    const LOOK: &str = "import Lean\nimport W.Plain\nopen Lean Elab Command\n\n\
        run_cmd liftTermElabM do\n  for root in ← searchPathRef.get do\n    \
        let olean := modToFilePath root `W.Plain \"olean\"\n    \
        if ← olean.pathExists then\n      \
        let hash : System.FilePath := s!\"{olean}.hash\"\n      \
        let key ← if ← hash.pathExists then IO.FS.readFile hash else pure \"no hash\"\n      \
        let build := (root.parent.bind (·.parent)).getD root\n      \
        IO.FS.createDirAll (build / \"records\")\n      \
        IO.FS.writeFile (build / \"records\" / \"look.txt\") key\n";
    const SEEN: &str = "import Lean\nopen Lean\n\n#eval show IO Unit from do\n  \
        for ext in [\"olean\", \"ilean\"] do\n    \
        let hash : System.FilePath := s!\".lake/build/lib/lean/W/Plain.{ext}.hash\"\n    \
        let text ← try IO.FS.readFile hash catch _ => pure \"none\"\n    \
        IO.println s!\"{hash}: {← hash.pathExists}, {text}\"\n  \
        for m in [`Init.Core, `W.Plain, `W.Sys, `W.Broken, `W.Missing, `Hand, `Dep] do\n    \
        for ext in [\"olean\", \"olean.server\", \"olean.private\", \"ir.sig\", \"ir\", \"ilean\"] do\n      \
        let file := (← findOLean m).withExtension ext\n      \
        let hash : System.FilePath := s!\"{file}.hash\"\n      \
        let text ← try IO.FS.readFile hash catch _ => pure \"none\"\n      \
        let size ← try pure (← hash.metadata).byteSize catch _ => pure 0\n      \
        IO.println s!\"{m}.{ext}.hash: {← hash.pathExists}, {size}, {text}\"\n      \
        if ext == \"ilean\" then continue\n      \
        let kind ← try pure s!\"{repr (← file.metadata).type}\" catch _ => pure \"no metadata\"\n      \
        let real ← try pure (← IO.FS.realPath file).toString catch _ => pure \"no real path\"\n      \
        let last := \"/\".intercalate (real.splitOn \"/\" |>.reverse.take 2 |>.reverse)\n      \
        IO.println s!\"{m}.{ext}: {← file.pathExists}, {kind}, {last}\"\n";
    const BUILDS: &str = "#eval show IO Unit from do\n  \
        let olean : System.FilePath := \".lake/build/lib/lean/W/Plain.olean\"\n  \
        let say (what : String) : IO Unit := do\n    \
        let text ← try IO.FS.readFile s!\"{olean}.hash\" catch _ => pure \"no hash\"\n    \
        IO.println s!\"{what}: {← olean.pathExists}, {text}\"\n  \
        say \"at first\"\n  \
        for value in [\"7\", \"true\", \"8\"] do\n    \
        IO.FS.writeFile \"W/Plain.lean\" s!\"def plain : Nat := {value}\\n\"\n    \
        let lake := (← IO.getEnv \"LAKE\").getD \"lake\"\n    \
        let built ← IO.Process.output { cmd := lake, args := #[\"build\", \"W.Plain\"] }\n    \
        say s!\"{value}, built: {built.exitCode == 0}\"\n";
    let checkout = |d: &Path| -> Result<(), String> {
        let _ = std::fs::remove_dir_all(d);
        write(&d.join("Builds.lean"), BUILDS)?;
        write(&d.join("lakefile.lean"), LAKEFILE)?;
        write(&d.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(
            &d.join("dep/lakefile.toml"),
            "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
        )?;
        write(&d.join("dep/Dep.lean"), "def dep : Nat := 3\n")?;
        write(&d.join("W/Plain.lean"), "def plain := 0\n")?;
        write(&d.join("Hand.lean"), "def hand : Nat := 4\n")?;
        write(
            &d.join("W/Sys.lean"),
            "module\n\npublic def sys : Nat := 2\n",
        )?;
        write(&d.join("W/Uses.lean"), "import Dep\nimport W.Sys\n")?;
        write(&d.join("W/Look.lean"), LOOK)?;
        write(&d.join("Seen.lean"), SEEN)
    };
    let lib = |d: &Path| d.join(".lake/build/lib/lean");
    let mut wrong = Vec::new();
    let (ours, theirs) = (scratch.join("slean"), scratch.join("stock"));
    checkout(&ours)?;
    checkout(&theirs)?;
    // The parts of the package's modules on disk under `SLEAN_PACK=0`, `why` it built them.
    let on_disk = |d: &Path, why: &str| -> Option<String> {
        let files = ["Plain.olean", "Sys.olean", "Sys.olean.server", "Sys.ir"];
        let missing: Vec<_> = files
            .iter()
            .filter(|f| !lib(d).join("W").join(f).is_file())
            .collect();
        (!missing.is_empty()).then(|| format!("{why}: {missing:?} not on disk"))
    };
    let pack = Some(("SLEAN_PACK", "0"));
    let own_cache = scratch.join("cache-0").to_string_lossy().into_owned();
    // Each build: `Plain`'s value, what `Broken` states, whether stock Lake runs it in both
    // checkouts, and the environment slean's is given.
    for (plain, broken, stock, pack) in [
        (1, "1 = 1", false, None),
        (1, "1 = 2", false, None),
        (2, "2 = 2", false, None),
        (2, "2 = 2", false, pack),
        (3, "3 = 4", false, pack),
        (4, "4 = 4", false, None),
        (5, "5 = 5", true, None),
        (6, "6 = 6", false, None),
    ] {
        let mut said = Vec::new();
        for (d, side) in [(&ours, sysroot), (&theirs, REFERENCE)] {
            // (a cache of its own: what another build left in the user's is taken with no setting)
            let mut env = vec![side, ("LAKE_CACHE_DIR", own_cache.as_str())];
            env.extend(pack);
            let value = format!("def plain : Nat := {plain}\n");
            write(&d.join("W/Plain.lean"), &value)?;
            let theorem = format!("theorem broken : {broken} := rfl\n");
            write(&d.join("W/Broken.lean"), &theorem)?;
            let mut build_env = env.clone();
            if stock {
                build_env[0] = REFERENCE;
            }
            let built = run_in(d, lake, &["build"], &build_env)?;
            if (built.code == 0) != (broken != "1 = 2" && broken != "3 = 4") {
                let by = if side == REFERENCE { "stock" } else { "slean" };
                wrong.push(format!("{by}'s build of {plain}, {broken}:\n{}", built.out));
            }
            let built = built.code;
            // (`lean` by itself writes no `.hash`)
            let hand = if side == REFERENCE { "olean" } else { "slean" };
            let hand = format!(".lake/build/lib/lean/Hand.{hand}");
            let hand = ["env", "lean", "Hand.lean", "-o", &hand];
            let by_hand = run_in(d, lake, &hand, &env[..1])?.code;
            let read = run_in(d, lake, &["env", "lean", "Seen.lean"], &env)?;
            let script = run_in(d, lake, &["script", "run", "seen"], &env)?;
            let record = std::fs::read_to_string(d.join(".lake/build/records/look.txt"));
            let _ = std::fs::remove_dir_all(d.join(".lake/build/records"));
            // (`SLEAN_PACK=0` has `Look` built again, for its `.olean` file)
            let record = record.ok().filter(|_| pack.is_none());
            said.push(format!(
                "build exit {built}, {by_hand}, kept under: {}\n{}{}{}{}",
                record.unwrap_or_else(|| "nothing kept".to_string()),
                read.out,
                read.err,
                script.out,
                script.err
            ));
        }
        let by = if stock { "stock Lake" } else { "slean" };
        let build = format!("{by}, Plain {plain}, Broken {broken}, {pack:?}");
        if said[0] != said[1] {
            let differ: Vec<_> = said[0]
                .lines()
                .zip(said[1].lines())
                .filter(|(a, b)| a != b)
                .map(|(a, b)| format!("  slean: {a}\n  stock: {b}"))
                .collect();
            wrong.push(format!("{build}:\n{}", differ.join("\n")));
        }
        if pack.is_some() {
            wrong.extend(on_disk(&ours, &build));
        }
    }
    // One `lean`, over the last build: a build that fails between two that do not.
    let _ = std::fs::remove_dir_all(ours.join(".lake/build/lib/lean/W"));
    let _ = std::fs::remove_dir_all(theirs.join(".lake/build/lib/lean/W"));
    let mut said = Vec::new();
    for (d, side) in [(&ours, sysroot), (&theirs, REFERENCE)] {
        let env = [side, ("LAKE_CACHE_DIR", own_cache.as_str())];
        let ran = run_in(d, lake, &["env", "lean", "Builds.lean"], &env)?;
        said.push(format!("{}{}", ran.out, ran.err));
    }
    let found = ["7", "8"].map(|value| format!("{value}, built: true: true, "));
    if said[0] != said[1] || !found.iter().all(|line| said[1].contains(line)) {
        wrong.push(format!(
            "one `lean`, slean:\n{}one `lean`, stock:\n{}",
            said[0], said[1]
        ));
    }
    // The artifact cache under `SLEAN_PACK=0`, after a build that left `.slean` files of an edited
    // `Plain`: the `.olean` files of the source are restored.
    let cached = scratch.join("cached");
    checkout(&cached)?;
    let restoring = "package w where\n  restoreAllArtifacts := true\n";
    let lakefile = LAKEFILE.replace("package w\n", restoring);
    write(&cached.join("lakefile.lean"), &lakefile)?;
    let build = |cache: &Path, pack: Option<(&str, &str)>, what: &str| {
        let dir = cache.to_string_lossy().into_owned();
        let mut env = vec![sysroot, ("LAKE_CACHE_DIR", dir.as_str())];
        env.push(("LAKE_ARTIFACT_CACHE", "true"));
        env.extend(pack);
        let o = run_in(&cached, lake, &["build", "W"], &env)?;
        let mut wrong = Vec::new();
        if o.code != 0 {
            wrong.push(format!("{what}: exit {}\n{}{}", o.code, o.out, o.err));
        } else if pack.is_some() {
            wrong.extend(on_disk(&cached, what));
        }
        Ok::<_, String>(wrong)
    };
    let shared = scratch.join("cache-1");
    wrong.extend(build(
        &shared,
        pack,
        "an `.olean` build into an empty cache",
    )?);
    let hash = std::fs::read_to_string(lib(&cached).join("W/Plain.olean.hash"))
        .map_err(|e| format!("W/Plain.olean.hash: {e}"))?;
    let _ = std::fs::remove_dir_all(cached.join(".lake"));
    let source = |n: u32| write(&cached.join("W/Plain.lean"), &format!("def plain := {n}\n"));
    source(7)?;
    let apart = scratch.join("cache-2");
    wrong.extend(build(
        &apart,
        None,
        "a `.slean` build with a cache of its own",
    )?);
    if !lib(&cached).join("W/Plain.slean").is_file() {
        wrong.push("no W/Plain.slean to restore an `.olean` beside".to_string());
    }
    source(0)?;
    wrong.extend(build(
        &shared,
        pack,
        "`.olean` files restored from the cache",
    )?);
    let now = std::fs::read_to_string(lib(&cached).join("W/Plain.olean.hash"));
    if now.as_ref().ok() != Some(&hash) {
        wrong.push(format!(
            "restored `Plain`'s hash is {now:?}, its source's {hash}"
        ));
    }
    Ok(wrong)
}

/// A toolchain at `to`: `from`'s, its programs at a path of their own (so that they run from `to`),
/// all else links to `from`'s files.
fn toolchain_at(from: &Path, to: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(to.join("bin"))?;
    for e in std::fs::read_dir(from)?.flatten() {
        if e.file_name() != "bin" {
            crate::util::symlink_any(&e.path(), &to.join(e.file_name()))?;
        }
    }
    for e in std::fs::read_dir(from.join("bin"))?.flatten() {
        let program = to.join("bin").join(e.file_name());
        if e.file_type()?.is_symlink() {
            crate::util::symlink_any(&std::fs::read_link(e.path())?, &program)?;
        } else {
            // (No hard link: that changes when `from`'s program was last changed, by which slean tells whether it's still the
            // same one, and what an earlier run of it kept is another program's for the steps beside.)
            slean_test_env::copy_program(&e.path(), &program)?;
        }
    }
    Ok(())
}

/// Step 92 (spec 031 FR126): the program of a package that imports Lean starts after every build of
/// it, as stock Lake's does. One that has not all of Lean within it that it uses (spec 035 FR51) needs the toolchain's `libleanshared` to start, and on macOS and
/// Windows its shim beside it (spec 035 FR10), where stock Lean's needs none. Two checkouts share an artifact cache:
/// with neither setting of it, restored by such a build from one saved with
/// `LAKE_ARTIFACT_CACHE=true`, and in a package that turns the cache on itself; and what a program
/// needs goes: its shim from the cache (as from an entry that never had it), its shim from beside
/// it, the toolchain that linked it. What the program printed, or did not start for, and a build
/// that linked it again when it had all it needs. Where nothing is beside it, a copy of the program alone, elsewhere, prints the same once the
/// package's `.lake` is gone, as stock Lean's does: a package may copy what it builds (Veil runs its model checkers so).
///
/// Red first: the cache held the program alone, and a program was up to date when it was there:
/// "error while loading shared libraries: SleanExeShim_….so" (and "libleanshared.so") after a
/// successful build.
fn programs_start(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    enum Do {
        /// `lake build` in a checkout with this `LAKE_ARTIFACT_CACHE`, and whether slean's links
        /// the program.
        Build(&'static str, Option<&'static str>, bool),
        /// The checkout's `.lake` removed.
        Clean(&'static str),
        /// The shims removed from a directory.
        LoseShims(&'static str),
        /// The toolchain found at another path from now on.
        MoveToolchain,
    }
    use Do::*;
    const SET: Option<&str> = Some("true");
    /// What a program says that asks for Lean's functions by their names, and so is on slean's library.
    const ON_THE_LIBRARY: &str = "supportInterpreter = true\n";
    /// Whether a program has its shim within it.
    const WITHIN: bool = cfg!(target_os = "linux");
    // Whether one that asks for no names of Lean's has all that it uses within it.
    let alone = has_parts(sysroot.1);
    let cases: [(&str, &str, &[Do]); 7] = [
        (
            "neither setting",
            "",
            &[Build("one", None, true), Build("two", None, true)],
        ),
        (
            "saved with the setting on, restored without it",
            "",
            &[Build("one", SET, true), Build("two", None, false)],
        ),
        (
            "a package that turns the cache on",
            "enableArtifactCache = true\n",
            &[
                Build("one", None, true),
                Build("two", None, false),
                Clean("one"),
                Build("one", None, false),
            ],
        ),
        (
            "a cached program without its shim",
            ON_THE_LIBRARY,
            &[
                Build("one", SET, true),
                LoseShims("lake-cache/artifacts"),
                Build("two", SET, true),
                Clean("one"),
                Build("one", SET, false),
            ],
        ),
        (
            "the shim gone from beside the program",
            ON_THE_LIBRARY,
            &[
                Build("one", None, true),
                Build("one", None, false),
                LoseShims("one/.lake/build/bin"),
                Build("one", None, true),
            ],
        ),
        (
            "the toolchain moved",
            "",
            &[
                Build("one", None, true),
                Build("one", None, false),
                MoveToolchain,
                Build("one", None, !alone),
            ],
        ),
        (
            "the toolchain of a program on its library moved",
            ON_THE_LIBRARY,
            &[
                Build("one", None, true),
                Build("one", None, false),
                MoveToolchain,
                // (on Windows a program names no place: its libraries are looked for by the `PATH`)
                Build("one", None, !cfg!(windows)),
            ],
        ),
    ];
    let shims = |dir: &Path| -> Vec<PathBuf> {
        let files = std::fs::read_dir(dir).into_iter().flatten().flatten();
        files
            .filter(|f| f.file_name().to_string_lossy().starts_with("SleanExeShim_"))
            .map(|f| f.path())
            .collect()
    };
    let loses_shims = |steps: &[Do]| steps.iter().any(|step| matches!(step, LoseShims(_)));
    let mut wrong = Vec::new();
    for (what, setting, steps) in cases {
        if WITHIN && loses_shims(steps) {
            continue;
        }
        let on_the_library = setting == ON_THE_LIBRARY;
        let nothing_beside = WITHIN || alone && !on_the_library;
        for side in ["slean", "stock"] {
            let base = scratch.join(side);
            let _ = std::fs::remove_dir_all(&base);
            let lake_cache = base.join("lake-cache");
            for d in ["one", "two"].map(|d| base.join(d)) {
                let (of_all, of_it) = match on_the_library {
                    true => ("", setting),
                    false => (setting, ""),
                };
                write(
                    &d.join("lakefile.toml"),
                    &format!(
                        "name = \"w\"\ndefaultTargets = [\"w\"]\n{of_all}\n[[lean_lib]]\nname = \"Seen\"\n\n[[lean_exe]]\nname = \"w\"\nroot = \"Main\"\n{of_it}"
                    ),
                )?;
                write(
                    &d.join("Seen.lean"),
                    "import Lean\n\ndef base : Nat := 2\n\nopen Lean Meta Elab Term in\nelab \"value% \" t:term : term => do\n  let e ← elabTermEnsuringType t (mkConst ``Nat)\n  return mkNatLit (← unsafe evalExpr Nat (mkConst ``Nat) e)\n\ndef seen : Nat := value% base\n",
                )?;
                write(
                    &d.join("Main.lean"),
                    "import Seen\n\ndef main : IO Unit := IO.println s!\"seen {seen}\"\n",
                )?;
            }
            let at = |n: usize| base.join(format!("toolchain-{n}"));
            let mut moves = 0;
            toolchain_at(Path::new(sysroot.1), &at(moves))
                .map_err(|e| format!("{}: {e}", at(moves).display()))?;
            for (i, step) in steps.iter().enumerate() {
                let (checkout, cache, links) = match step {
                    Build(checkout, cache, links) => (base.join(checkout), cache, *links),
                    Clean(checkout) => {
                        let _ = std::fs::remove_dir_all(base.join(checkout).join(".lake"));
                        continue;
                    }
                    LoseShims(dir) => {
                        let lost = shims(&base.join(dir));
                        if side == "slean" && lost.is_empty() {
                            wrong.push(format!("{what}: no shim in {dir}: nothing is tested"));
                        }
                        lost.iter().for_each(|f| drop(std::fs::remove_file(f)));
                        continue;
                    }
                    MoveToolchain => {
                        std::fs::rename(at(moves), at(moves + 1))
                            .map_err(|e| format!("{}: {e}", at(moves).display()))?;
                        moves += 1;
                        continue;
                    }
                };
                let tc = at(moves).to_string_lossy().into_owned();
                let mut env = vec![
                    (sysroot.0, tc.as_str()),
                    ("LAKE_CACHE_DIR", lake_cache.to_str().unwrap_or_default()),
                ];
                env.extend(cache.map(|v| ("LAKE_ARTIFACT_CACHE", v)));
                if side == "stock" {
                    env.push(REFERENCE);
                }
                let lake = at(moves)
                    .join("bin")
                    .join(lake.file_name().unwrap_or_default());
                let build = run_in(&checkout, &lake, &["build"], &env)?;
                let bin = checkout.join(".lake/build/bin");
                let program = bin.join(format!("w{}", std::env::consts::EXE_SUFFIX));
                let prints = |program: &Path| {
                    let mut run = Command::new(program);
                    run.env_remove("LD_LIBRARY_PATH");
                    // (Windows looks for a program's DLLs there, as `lake exe` has it)
                    if cfg!(windows) && on_the_library {
                        let path = std::env::var_os("PATH").unwrap_or_default();
                        let all = std::env::split_paths(&path);
                        let all = std::iter::once(at(moves).join("bin")).chain(all);
                        run.env("PATH", std::env::join_paths(all).unwrap_or(path.clone()));
                    }
                    let ran = run
                        .output()
                        .map_err(|e| format!("{}: {e}", program.display()));
                    ran.map_or_else(
                        |e| e,
                        |o| String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned(),
                    )
                };
                let printed = prints(&program);
                if nothing_beside && program.is_file() {
                    let alone = base.join("alone");
                    let (its, away) = (checkout.join(".lake"), checkout.join(".lake-away"));
                    let io = |e: std::io::Error| format!("{}: {e}", alone.display());
                    let _ = std::fs::remove_dir_all(&alone);
                    std::fs::create_dir_all(&alone).map_err(io)?;
                    let copy = alone.join(format!("copy{}", std::env::consts::EXE_SUFFIX));
                    slean_test_env::copy_program(&program, &copy).map_err(io)?;
                    std::fs::rename(&its, &away).map_err(io)?;
                    let copied = prints(&copy);
                    std::fs::rename(&away, &its).map_err(io)?;
                    if copied != printed {
                        wrong.push(format!(
                            "{what}, step {}: a copy of {side}'s program says {copied:?}, the program {printed:?}",
                            i + 1
                        ));
                    }
                }
                if build.code != 0 || printed != "seen 2\n" {
                    wrong.push(format!(
                        "{what}, step {}: {side}'s build exits {}, its program says {printed:?}",
                        i + 1,
                        build.code
                    ));
                } else if side == "slean" {
                    let linked = build.out.contains("Built w:exe");
                    if linked != links || shims(&bin).is_empty() != nothing_beside {
                        wrong.push(format!(
                            "{what}, step {}: slean's build {} the program, {} shim(s) beside it:\n{}",
                            i + 1,
                            if linked { "linked" } else { "did not link" },
                            shims(&bin).len(),
                            build.out
                        ));
                    }
                }
            }
        }
    }
    Ok(wrong)
}

/// Step 108 (spec 015 FR28): programs that evaluate Lean code (`supportInterpreter`) before they did anything that sets the
/// interpreter up: no initializer was enabled and none ran. One evaluates twice, the first environment gone in between, and
/// one on a thread of its own. What they printed with slean's and with stock Lean's, where they differ.
///
/// Red first: `evalConst` ended both with a panic, "the Lean runtime is not loaded".
fn a_program_evaluates_first(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    const BEGINS: &str = "import Lean\nopen Lean\nunsafe def once (n : Nat) : IO String := do\n  let env ← importModules #[{ module := `Ext }] {}\n  let f ← IO.ofExcept (env.evalConst (Nat → Nat) {} `answer)\n  return toString (f n)\nunsafe def run : IO Unit := do\n  initSearchPath (← findSysroot)\n";
    const ENDS: &str =
        "@[implemented_by run] opaque runSafe : IO Unit\ndef main : IO Unit := runSafe\n";
    let programs = [
        (
            "twice",
            "  IO.println (← once 5)\n  IO.println (← once 10)\n",
            "7\n12\n",
        ),
        (
            "aside",
            "  let t ← IO.asTask (prio := .dedicated) (once 5)\n  IO.println (← IO.ofExcept t.get)\n",
            "7\n",
        ),
    ];
    let mut wrong = Vec::new();
    for side in ["slean", "stock"] {
        let d = scratch.join(side);
        let _ = std::fs::remove_dir_all(&d);
        let mut lakefile = "name = \"first\"\n\n[[lean_lib]]\nname = \"Ext\"\n".to_string();
        write(
            &d.join("Ext.lean"),
            "@[noinline] def answer (n : Nat) : Nat := n + 2\n",
        )?;
        for (name, does, _) in programs {
            lakefile += &format!(
                "\n[[lean_exe]]\nname = \"{name}\"\nsupportInterpreter = true\nneeds = [\"Ext\"]\n"
            );
            write(
                &d.join(format!("{name}.lean")),
                &format!("{BEGINS}{does}{ENDS}"),
            )?;
        }
        write(&d.join("lakefile.toml"), &lakefile)?;
        let mut env = vec![sysroot];
        if side == "stock" {
            env.push(REFERENCE);
        }
        for (name, _, says) in programs {
            let ran = run_in(&d, lake, &["exe", name], &env)?;
            if ran.code != 0 || ran.out != says {
                wrong.push(format!(
                    "{side}, {name}: exit {}: {}{}",
                    ran.code, ran.out, ran.err
                ));
            }
        }
    }
    Ok(wrong)
}

/// Step 108 (spec 003 FR25): a program that evaluates Lean code (`supportInterpreter`) and imports a module it
/// is linked with uses the module's own code for it: its `initialize`s ran when the program started, and
/// don't run again, so that a reference one of them made is one reference for the program's code and for
/// what it evaluates. What the program printed with slean's and with stock Lean's, where they differ.
///
/// Red first: while the rule against slean's own functions took the program for slean's, the module's
/// `initialize`s ran a second time: 42, then 42, where stock Lean prints 42, then 43.
fn a_program_imports_its_own_module(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut printed = Vec::new();
    for side in ["slean", "stock"] {
        let d = scratch.join(side);
        let _ = std::fs::remove_dir_all(&d);
        write(
            &d.join("lakefile.toml"),
            "name = \"exeinit\"\ndefaultTargets = [\"exeinit\", \"Ext\"]\n\n[[lean_lib]]\nname = \"Ext\"\n\n[[lean_exe]]\nname = \"exeinit\"\nroot = \"Main\"\nsupportInterpreter = true\n",
        )?;
        write(
            &d.join("Ext.lean"),
            r#"import Lean
open Lean
initialize myExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun es => es.foldl (· ++ ·) #[] }
initialize counter : IO.Ref Nat ← IO.mkRef 41
@[noinline] def bump : IO Nat := do counter.modify (· + 1); counter.get
@[noinline] def answer (n : Nat) : Nat := n + 2
@[noinline, export exeinit_answer] def exported (n : Nat) : Nat := n + 3
"#,
        )?;
        write(
            &d.join("Main.lean"),
            r#"import Ext
open Lean
unsafe def run : IO Unit := do
  initSearchPath (← findSysroot)
  let a ← bump
  enableInitializersExecution
  let env ← importModules #[{ module := `Ext }] {} (loadExts := true)
  IO.println s!"{a}, {(myExt.getState env).size} entries"
  let r ← IO.ofExcept (env.evalConst (IO Nat) {} `bump)
  let f ← IO.ofExcept (env.evalConst (Nat → Nat) {} `answer)
  let g ← IO.ofExcept (env.evalConst (Nat → Nat) {} `exported)
  IO.println s!"{← r}, {f 5}, {g 5}"
@[implemented_by run] opaque runSafe : IO Unit
def main : IO Unit := runSafe
"#,
        )?;
        let mut env = vec![sysroot];
        if side == "stock" {
            env.push(REFERENCE);
        }
        let build = run_in(&d, lake, &["build"], &env)?;
        let ran = run_in(&d, lake, &["exe", "exeinit"], &env)?;
        printed.push(format!(
            "{side}: lake build exits {}, lake exe {}: {}",
            build.code, ran.code, ran.out
        ));
    }
    let says = |s: &str| s.contains("42, 0 entries\n43, 7, 8\n");
    Ok(match printed.iter().all(|p| says(p)) {
        true => Vec::new(),
        false => printed,
    })
}

/// Step 111 (spec 003 FR25): functions that share a symbol with another one of the process, each called often
/// enough to be compiled, and what their definitions say of them. What a file printed, where it is
/// something else.
///
/// - `signature`: exported under names that Lean's runtime has, of a module of the module system whose code the file
///   hasn't loaded: errors, as for a function that isn't exported.
/// - `runtime`: exported under names that the C library and Lean's runtime have.
/// - `library`: of a module of no package, with the name of a function of Lean's library that nothing here
///   imports, and one of the file itself.
/// - `hidden`: of the file, with the name of one that a library of its package hides.
/// - `exported`: of a module, with the names a library's functions are exported under: the module's own
///   initializer among them, while a library has the module's code too, and while none has. Its constants, and
///   functions that read them, are those of its definitions, whichever initializer ran. (The library is made of
///   the module's C, whose constants are computed by its initializer alone.)
/// - `constants`: of two libraries, exported under one name, one of them computed from a reference which
///   the file sets later.
/// - `twice`: of a library, which call one of two functions that two others export under one name, and
///   constants: one that such a call computed, and one computed as the library was loaded.
/// - `apart`: of a module, which call the math library's `sin` and a function of another library, while a module
///   beside it in the library exports functions under the names of both.
/// - `made of two calls` and `made of a wider call`: of a module that is made of its C, which call a function of
///   the C library that only the C compiler names (gcc `sincos` for a sine and a cosine, and any `roundf` for a
///   `round` of a `Float32`), while a module beside it in the library exports one under that name.
///
/// Red first: `"ab"` and `2`, twice; a crash; a panic in the library's function; `(672, 668)` and `(11, 810, …)` for `exported`, and
/// `(605, 600, …)` with the module in no library; `(1, 9, 5)`; `(11, 15, 11, 11, 111)` for `twice`;
/// `(1.000000, 1.000000, 3.000000)` and `(10, 10, 11)` for `apart`; and `(1.000000, 0.000000, 0.000000)` and
/// `(9.500000, 9.500000)` for the last two. (`hidden` was right, and has to stay so.)
fn functions_run_their_own_code(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    const EXPORTED: &str =
        "@[noinline, export same_name] def Exported.one (n : UInt32) : UInt32 := n + 1
@[noinline, export same_list] def Exported.list (xs : List Nat) : List Nat := 1 :: xs
@[noinline, export lp_names_Other_six] def Exported.six (n : Nat) : Nat := n + 600
@[noinline, export initialize_names_Other] def Exported.start (_ : UInt8) : IO Unit := pure ()
";
    const OTHER: &str =
        "@[noinline, export same_name] def Other.five (n : UInt32) : UInt32 := n + 5
@[noinline, export same_list] def Other.list (xs : List Nat) : List Nat := 2 :: xs
@[noinline] def Other.six (n : Nat) : Nat := n + 6
def Other.evens : Array Nat := (Array.range 10).map (· * 2)
def Other.sum : UInt32 := (Other.evens.foldl (· + ·) 0).toUInt32
@[noinline] def Other.plus (n : UInt32) : UInt32 := n + Other.sum
@[extern c inline \"#1 + 1\"] def Other.next (n : UInt32) : UInt32 := n + 1
@[noinline] def Other.inC (n : UInt32) : UInt32 := Other.next n
";
    const CALLS: &str = "import Other
import Exported
@[specialize] def times (f : UInt32 → UInt32) : Nat → UInt32 → UInt32
  | 0, s => s
  | k + 1, s => times f k (f s &&& 1023)
def sixes : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => sixes k (Other.six s % 1000)
#eval (times Exported.one 100000 0, times Other.five 100000 0)
#eval (Other.six 5, sixes 100001 0, Other.list [], Exported.list [])
@[noinline] def plusSum (n : UInt32) : UInt32 := n + Other.sum + Other.evens.size.toUInt32
#eval (Other.sum, Other.evens.size, times plusSum 100000 0, plusSum 1)
#eval times Other.plus 100000 0
@[noinline] def viaPlus (n : UInt32) : UInt32 := Other.plus n
#eval (times viaPlus 100000 0, viaPlus 1, Other.plus 1)
";
    let with_libraries = |libraries: &str| {
        format!(
            "import Lake\nopen Lake DSL\npackage names\nlean_lib Exported\nlean_lib Other\nlean_lib Checks where\n  roots := #[`Check]\n  dynlibs := #[{libraries}]\n"
        )
    };
    let both = with_libraries("`+Exported:dynlib, `+Other:dynlib");
    let one = with_libraries("`+Exported:dynlib");
    let calls = "(672, 288)\n(11, 6, [2], [1])\n(90, 10, 640, 101)\n64\n(64, 91, 91)\n";
    let twice = with_libraries("`+A:dynlib, `+B:dynlib, `+M:dynlib")
        + "lean_lib A\nlean_lib B\nlean_lib M\n";
    let beside = with_libraries("`+Dep:dynlib, `@/Both:shared")
        + "lean_lib Dep\nlean_lib Both where\n  roots := #[`E, `U]\n";
    const DEP: (&str, &str) = (
        "Dep.lean",
        "@[noinline] def Dep.f (n : Nat) : Nat := n * 2\n",
    );
    // The name of each, its files (`Check.lean` last), and what that one prints.
    let cases: [(&str, &[(&str, &str)], &str); 11] = [
        (
            "signature",
            &[
                ("lakefile.toml", "name = \"names\"\n[[lean_lib]]\nname = \"Named\"\n"),
                (
                    "Named.lean",
                    "module
@[export lean_string_append] public def joined (a b : String) : String := b ++ a
@[export lean_nat_gcd] public def sum (a b : Nat) : Nat := a + b
public def next (n : Nat) : Nat := n + 1
",
                ),
                (
                    "Check.lean",
                    "module
import Named
set_option compiler.checkMeta false
#guard_msgs (drop error) in #eval next 1
#guard_msgs (drop error) in #eval joined \"a\" \"b\"
#guard_msgs (drop error) in #eval sum 4 6
@[noinline] def often (n : Nat) : Nat := if n < 100000 then n + 1 else sum 4 6
@[specialize] def times (f : Nat → Nat) : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => times f k (f s)
#guard_msgs (drop error) in #eval times often 100001 0
#eval times often 100000 0
",
                ),
            ],
            "100000\n",
        ),
        (
            "runtime",
            &[
                ("lakefile.toml", "name = \"names\"\n[[lean_lib]]\nname = \"E\"\n"),
                (
                    "E.lean",
                    "@[noinline, export sin] def E.sin (x : Float) : Float := x + 1
@[noinline, export cos] def E.cos (n : Nat) : Nat := n + 1
@[noinline, export lean_string_hash] def E.hash (s : String) : UInt64 := s.length.toUInt64
@[noinline, export lean_float_add] def E.add (x : Float) : Float := x + 9
",
                ),
                (
                    "Check.lean",
                    "import E
@[noinline] def sin (x : Float) : Float := E.sin x
@[noinline] def cos (n : Nat) : Nat := E.cos n
@[noinline] def hash' (s : String) : UInt64 := E.hash s
@[noinline] def add (x : Float) : Float := E.add x
@[specialize] def times (f : Nat → UInt64) : Nat → UInt64 → UInt64
  | 0, s => s
  | k + 1, s => times f k ((s + f k) % 1000)
#eval times (fun k => (E.sin k.toFloat).toUInt64 + (E.cos k).toUInt64 + E.hash \"abc\" + (E.add k.toFloat).toUInt64) 100000 0
#eval times (fun k => (sin k.toFloat).toUInt64 + (cos k).toUInt64 + hash' \"abc\" + (add k.toFloat).toUInt64) 100000 0
#eval (sin 1, cos 41, hash' \"abc\", add 1)
",
                ),
            ],
            "0\n0\n(2.000000, 42, 3, 10.000000)\n",
        ),
        (
            "library",
            &[
                (
                    "Named.lean",
                    "@[noinline] def Lean.Json.renderString (s acc : String) : String := s ++ acc ++ \"!\"\n",
                ),
                (
                    "Check.lean",
                    "import Named
@[noinline] def viaIt (s : String) : String := Lean.Json.renderString s \"\"
def lengths (f : String → String) (n : Nat) (s : String) : Nat := Id.run do
  let mut t := 0
  for _ in [0:n] do t := t + (f s).length
  return t
@[noinline] def Lean.JsonNumber.fromNat (n : Nat) : Nat := n + 1
#eval viaIt \"ab\"
#eval lengths (Lean.Json.renderString · \"\") 100000 \"ab\"
#eval lengths viaIt 100000 \"ab\"
#eval (Lean.Json.renderString \"ab\" \"\", viaIt \"ab\", Lean.JsonNumber.fromNat 41)
",
                ),
            ],
            "\"ab!\"\n300000\n300000\n(\"ab!\", \"ab!\", 42)\n",
        ),
        (
            "hidden",
            &[
                (
                    "lakefile.toml",
                    // (`moreLinkArgs`: a shared library is made of it)
                    "name = \"names\"\n[[lean_lib]]\nname = \"Lib\"\nroots = [\"Lib.Hid\", \"Lib.M\"]\nprecompileModules = true\nmoreLinkArgs = [\"-L.\"]\n",
                ),
                (
                    "Lib/Hid.lean",
                    "module\n@[noinline] public def helper (n : Nat) : Nat := n + 1\n",
                ),
                (
                    "Lib/M.lean",
                    "module\nimport Lib.Hid\n@[noinline] public def answer (n : Nat) : Nat := helper n\n",
                ),
                (
                    "Check.lean",
                    "module
public import Lib.M
public def helper (n : Nat) : Nat := n + 100
#eval helper 5
public theorem t : helper 5 = 105 := by native_decide
public def viaLib (n : Nat) : Nat := answer n
#eval viaLib 5
",
                ),
            ],
            "105\n6\n",
        ),
        (
            "exported",
            &[
                ("lakefile.lean", &both),
                ("Exported.lean", EXPORTED),
                ("Other.lean", OTHER),
                ("Check.lean", CALLS),
            ],
            calls,
        ),
        (
            "exported, the module in no library",
            &[
                ("lakefile.lean", &one),
                ("Exported.lean", EXPORTED),
                ("Other.lean", OTHER),
                ("Check.lean", CALLS),
            ],
            calls,
        ),
        (
            "constants",
            &[
                (
                    "lakefile.toml",
                    "name = \"names\"\n[[lean_lib]]\nname = \"A\"\nprecompileModules = true\nmoreLinkArgs = [\"-L.\"]\n[[lean_lib]]\nname = \"B\"\nprecompileModules = true\nmoreLinkArgs = [\"-L.\"]\n",
                ),
                ("A.lean", "@[export my_c] def A.c : UInt32 := 1\n"),
                (
                    "B.lean",
                    "initialize B.held : IO.Ref UInt32 ← IO.mkRef 5
@[export my_c] def B.c : UInt32 := unsafe unsafeBaseIO B.held.get
@[noinline] def B.f (_ : Unit) : UInt32 := B.c
",
                ),
                (
                    "Check.lean",
                    "import A\nimport B\n#eval B.held.set 9\n#eval (A.c, B.c, B.f ())\n",
                ),
            ],
            "(1, 5, 5)\n",
        ),
        (
            "twice",
            &[
                ("lakefile.lean", &twice),
                ("A.lean", "@[noinline, export same_name] def A.one (n : UInt32) : UInt32 := n + 1\n"),
                ("B.lean", "@[noinline, export same_name] def B.five (n : UInt32) : UInt32 := n + 5\n"),
                (
                    "M.lean",
                    "import A\nimport B
@[noinline] def M.a (n : UInt32) : UInt32 := A.one n
@[noinline] def M.b (n : UInt32) : UInt32 := B.five n
@[noinline] def M.through (n : UInt32) : UInt32 := M.b n + 100
def M.k : UInt32 := M.through 10
initialize M.held : IO.Ref UInt32 ← IO.mkRef 7
def M.atLoad : UInt32 := unsafe unsafeBaseIO M.held.get
@[noinline] def M.reads (_ : Unit) : UInt32 := M.atLoad
",
                ),
                (
                    "Check.lean",
                    "import M
#eval (A.one 10, B.five 10, M.a 10, M.b 10, M.k)
#eval M.held.set 9
#eval (M.atLoad, M.reads (), M.k)
@[specialize] def times (f : UInt32 → UInt32) : Nat → UInt32 → UInt32
  | 0, s => s
  | k + 1, s => times f k (f s &&& 1023)
#eval (times M.a 100000 0, times M.b 100000 0, times M.through 100000 0 != times M.a 100000 100)
",
                ),
            ],
            "(11, 15, 11, 15, 115)\n(7, 7, 115)\n(672, 288, true)\n",
        ),
        (
            "apart",
            &[
                ("lakefile.lean", &beside),
                DEP,
                (
                    "E.lean",
                    "@[noinline, export sin] def E.sin (x : Float) : Float := x + 1
@[noinline, export lp_names_Dep_f] def E.f (n : Nat) : Nat := n + 7
",
                ),
                (
                    "U.lean",
                    "import Dep
@[noinline] def U.sin (x : Float) : Float := Float.sin x
@[noinline] def U.through (x : Float) : Float := U.sin x + 2
@[noinline] def U.f (n : Nat) : Nat := Dep.f n
def U.k : Nat := Dep.f 4
",
                ),
                (
                    "Check.lean",
                    "import E\nimport U
#eval (E.sin 0, U.sin 0, U.through 0)
#eval (E.f 3, U.f 3, U.k)
",
                ),
            ],
            "(1.000000, 0.000000, 2.000000)\n(10, 6, 8)\n",
        ),
        (
            "made of two calls",
            &[
                ("lakefile.lean", &beside),
                DEP,
                (
                    "E.lean",
                    "@[extern c inline \"#1 + 1\"] def E.next (n : UInt32) : UInt32 := n + 1
@[noinline] def E.inC (n : UInt32) : UInt32 := E.next n
@[noinline, export sincos] def E.own (x : Float) : Float := x + 1
",
                ),
                (
                    "U.lean",
                    "@[extern c inline \"#1 + 1\"] def U.next (n : UInt32) : UInt32 := n + 1
@[noinline] def U.inC (n : UInt32) : UInt32 := U.next n
@[noinline] def U.both (x : Float) : Float × Float := (Float.sin x, Float.cos x)
",
                ),
                (
                    "Check.lean",
                    "import E\nimport U\n#eval (E.own 0, U.both 0)\n",
                ),
            ],
            "(1.000000, 0.000000, 1.000000)\n",
        ),
        (
            "made of a wider call",
            &[
                ("lakefile.lean", &beside),
                DEP,
                (
                    "E.lean",
                    "@[extern c inline \"#1 + 1\"] def E.next (n : UInt32) : UInt32 := n + 1
@[noinline] def E.inC (n : UInt32) : UInt32 := E.next n
@[noinline, export roundf] def E.own (x : Float32) : Float32 := x + 9
",
                ),
                (
                    "U.lean",
                    "@[extern c inline \"#1 + 1\"] def U.next (n : UInt32) : UInt32 := n + 1
@[noinline] def U.inC (n : UInt32) : UInt32 := U.next n
@[noinline] def U.near (x : Float32) : Float32 := (Float.round x.toFloat).toFloat32
",
                ),
                (
                    "Check.lean",
                    "import E\nimport U\n#eval (E.own 0.5, U.near 0.5)\n",
                ),
            ],
            "(9.500000, 1.000000)\n",
        ),
    ];
    let mut wrong = Vec::new();
    for (k, (name, files, right)) in cases.iter().enumerate() {
        let d = scratch.join(k.to_string());
        let _ = std::fs::remove_dir_all(&d);
        for (file, text) in *files {
            write(&d.join(file), text)?;
        }
        let ran = match files[0].0.starts_with("lakefile") {
            true => run_in(&d, lake, &["lean", "Check.lean"], &[sysroot])?,
            false => {
                let lean = lake.with_file_name(format!("lean{}", std::env::consts::EXE_SUFFIX));
                let path = d.to_string_lossy();
                let env = [sysroot, ("LEAN_PATH", path.as_ref())];
                run_in(&d, &lean, &["-o", "Named.olean", "Named.lean"], &env)?;
                run_in(&d, &lean, &["Check.lean"], &env)?
            }
        };
        if ran.code != 0 || ran.out != *right {
            wrong.push(format!("{name}: exit {}: {}{}", ran.code, ran.out, ran.err));
        }
    }
    Ok(wrong)
}

/// Step 113 (spec 015 FR80): functions exported under names of the C library's and of Lean's runtime, beside
/// code that calls those. In a program, `lake build` exits as stock Lake's, and what it builds prints the
/// same. A library is refused, a shared one and a precompiled one that runs without a C compiler, or its
/// functions are what their definitions say. What differs.
fn exported_as_c_functions(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    // Each program's name and its module `B`, whose `B.show` it prints.
    let programs = [
        ("sin", "@[noinline, export sin] def B.own (x : Float) : Float := x + 1
def B.show (n : Nat) : String := s!\"{B.own n.toFloat}\""),
        ("cos of a Nat", "@[noinline, export cos] def B.own (n : Nat) : Nat := n + 1
def B.show (n : Nat) : String := s!\"{B.own n} {Float.cos n.toFloat}\""),
        ("getpagesize", "@[noinline, export getpagesize] def B.own (n : UInt32) : UInt32 := n + 2
@[extern \"getpagesize\"] def B.byName (n : UInt32) : UInt32 := n + 2
def B.show (n : Nat) : String := s!\"{B.own n.toUInt32} {B.byName n.toUInt32}\""),
        ("lean_nat_lxor", "@[noinline, export lean_nat_lxor] def B.own (a b : Nat) : Nat := a + b + 100
def B.show (n : Nat) : String := s!\"{B.own n 3} {n ^^^ 3}\""),
        ("lean_nat_gcd of one", "@[noinline, export lean_nat_gcd] def B.own (n : Nat) : Nat := n + 1
def B.show (n : Nat) : String := s!\"{B.own n} {Nat.gcd n 3}\""),
        ("lean_string_hash", "@[noinline, export lean_string_hash] def B.own (s : String) : UInt64 := s.length.toUInt64
def B.show (n : Nat) : String := s!\"{B.own (toString n)}\""),
        ("lean_string_is_valid_pos", "@[noinline, export lean_string_is_valid_pos] def B.own (s : String) (p : Nat) : Bool := s.length == p
def B.show (n : Nat) : String := s!\"{B.own (toString n) 1} {String.Pos.Raw.isValid (toString n) ⟨1⟩}\""),
        ("lean_float_of_nat", "@[noinline, export lean_float_of_nat] def B.own (n : Nat) : Float := n.toFloat + 1
def B.show (n : Nat) : String := s!\"{B.own n} {Float.ofNat n}\""),
        ("lean_float_add", "@[noinline, export lean_float_add] def B.own (x : Float) : Float := x + 9
def B.show (n : Nat) : String := s!\"{B.own n.toFloat} {n.toFloat + 1}\""),
        ("the name of a function of Lean's", "@[noinline] def Lean.JsonNumber.fromNat (n : Nat) : Nat := n + 1
def B.show (n : Nat) : String := s!\"{Lean.JsonNumber.fromNat n}\""),
        ("floor", "@[noinline, export floor] def B.own (x : Float) : Float := x + 1
@[noinline, export sqrt] def B.root (x : Float) : Float := x + 1
def B.show (n : Nat) : String := s!\"{B.own (n.toFloat + 0.5)} {B.root n.toFloat}\""),
        // (a C compiler makes one call of `sincos` of the two; a module with C code is made of its C)
        ("sincos", "@[extern c inline \"#1 + 1\"] def B.next (n : UInt32) : UInt32 := n + 1
@[noinline, export sincos] def B.own (x : Float) : Float := x + 1
@[noinline] def B.both (x : Float) : Float × Float := (x.sin, x.cos)
def B.show (n : Nat) : String := s!\"{B.own n.toFloat} {B.both n.toFloat} {B.next n.toUInt32}\""),
        ("lean_nat_lxor in another module", "@[noinline, export lean_nat_lxor] def B.own (a b : Nat) : Nat := a + b + 100
def B.show (n : Nat) : String := s!\"{B.own n 3}\""),
    ];
    let main = "import B\ndef main (args : List String) : IO Unit := do
  let n := args.length + 9
  IO.println s!\"{B.show n} {n ^^^ 3} {(\"a\" ++ toString n).length}\"\n";
    for (k, (what, b)) in programs.iter().enumerate() {
        let mut sides = Vec::new();
        for (side, env) in [("stock", REFERENCE), ("slean", sysroot)] {
            let d = scratch.join(format!("{k}-{side}"));
            let _ = std::fs::remove_dir_all(&d);
            // (stock's clang computes `floor` and `sqrt` in place for a Mac, whatever the file defines, and slean's program runs what's written: DIFFERENCES.md. So stock's is told to do as it's written.)
            let told = match env == REFERENCE {
                true => c_library_names::as_written(),
                false => String::new(),
            };
            write(
                &d.join("lakefile.toml"),
                &format!(
                    "name = \"exported\"\ndefaultTargets = [\"exported\"]\n{told}\n[[lean_lib]]\nname = \"B\"\n[[lean_exe]]\nname = \"exported\"\nroot = \"Main\"\n"
                ),
            )?;
            write(&d.join("B.lean"), &format!("{b}\n"))?;
            write(&d.join("Main.lean"), main)?;
            let built = run_in(&d, lake, &["build"], &[env])?;
            let program = d.join(".lake").join("build").join("bin").join("exported");
            let ran = match built.code {
                0 => run_in(&d, &program, &[], &[])?.out,
                _ => String::new(),
            };
            sides.push((built, ran));
        }
        let [(stock, printed), (slean, prints)] = &sides[..] else {
            return Err("two sides".to_string());
        };
        let panics = slean.err.contains("panicked at") || slean.out.contains("panicked at");
        if (stock.code, printed) != (slean.code, prints) || panics {
            wrong.push(format!(
                "{what}: slean's lake build exits {}, stock Lake's {}; the programs print {prints:?} and {printed:?}\n{}{}",
                slean.code, stock.code, slean.out, slean.err
            ));
        }
    }
    // Each library: whether it is a shared one, its function's name in C, and what the check prints or why it is
    // refused (a C compiler has quotes of its own around the name). Its own code calls what has the name.
    let right = Ok("(112, 10, 3, 9, 27, 6)\n");
    let libraries = [
        (true, "lean_nat_lxor", Err("redefinition of")),
        (true, "lean_nat_gcd", right),
        (true, "l_Nat_lcm", right),
        (true, "lp_exported_Dep_f", right),
        (true, "lp_exported_Dep_g___boxed", right),
        (
            true,
            "initialize_exported_Dep",
            Err("conflicting types for"),
        ),
        (true, "lean_mything", right),
        (false, "lean_nat_lxor", Err("redefinition of")),
        (false, "lean_nat_gcd", right),
        (false, "l_Nat_lcm", right),
        (false, "lp_exported_Dep_f", right),
    ];
    for (k, (shared, sym, right)) in libraries.iter().enumerate() {
        let d = scratch.join(format!("library-{k}"));
        let _ = std::fs::remove_dir_all(&d);
        let (precompile, dynlibs) = match shared {
            true => ("", " where\n  dynlibs := #[`+Dep:dynlib, `+Lib:dynlib]"),
            false => (" where\n  precompileModules := true", ""),
        };
        write(
            &d.join("lakefile.lean"),
            &format!(
                "import Lake\nopen Lake DSL\npackage exported\nlean_lib Dep{precompile}\nlean_lib Lib{precompile}\nlean_lib Check{dynlibs}\n"
            ),
        )?;
        // (slean's object has a boxed version of `Dep.g` of its own; a module with C code is made of its C)
        let c = match sym.ends_with("___boxed") {
            true => {
                "@[extern c inline \"#1 + 1\"] def Lib.next (n : UInt32) : UInt32 := n + 1\n@[noinline] def Lib.inC (n : UInt32) : UInt32 := Lib.next n\n"
            }
            false => "",
        };
        write(
            &d.join("Lib.lean"),
            &format!(
                "import Dep\n@[noinline, export {sym}] def Lib.own (a b : Nat) : Nat := a + b + 100\n@[noinline] def Lib.apply (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b\n@[noinline] def Lib.uses (a b : Nat) : Nat × Nat × Nat × Nat × Nat :=\n  (a ^^^ b, Nat.gcd a b, Nat.lcm a b, Dep.f a b, Lib.apply Dep.g a b)\n{c}"
            ),
        )?;
        write(
            &d.join("Dep.lean"),
            "@[noinline] def Dep.f (a b : Nat) : Nat := a * b\n@[noinline] def Dep.g (a b : @& Nat) : Nat := a - b\n",
        )?;
        write(
            &d.join("Check.lean"),
            "import Lib\n#eval (Lib.own 9 3, Lib.uses 9 3)\n",
        )?;
        let env = [sysroot, ("SLEAN_LOG", "native-names")];
        let ran = run_in(&d, lake, &["lean", "Check.lean"], &env)?;
        let said = format!("{}{}", ran.out, ran.err);
        let is_right = match right {
            // (a shared library's code is not used where one of its names is something else's too)
            Ok(printed) => {
                let told = ran.err.contains(&format!("`{sym}`"));
                ran.code == 0 && ran.out == *printed && told == (*shared && *sym != "lean_mything")
            }
            Err(why) => {
                let says = |l: &str| l.contains(why) && l.contains(sym);
                ran.code != 0 && said.lines().any(says)
            }
        };
        if !is_right {
            wrong.push(format!(
                "{} library with {sym}: exit {}: {said}",
                if *shared { "shared" } else { "precompiled" },
                ran.code
            ));
        }
    }
    // The functions of the math library, which a C compiler may compute itself, exported by a program's module
    // that is made of its C, each computing something else. `Uses` calls them, and has C code of its own.
    let (mut lib, mut uses, mut checks) = (String::new(), String::new(), Vec::new());
    for f in slean_ir::abi::LIBM_NATIVES {
        let ty = if f.ends_with('f') { "Float32" } else { "Float" };
        let (args, sum, values, right) = match f.trim_end_matches('f') {
            "atan2" | "pow" => ("x y", "x + y + 1", "9.5 2", "12.5"),
            "fma" => ("x y z", "x + y + z + 1", "9.5 2 3", "15.5"),
            _ => ("x", "x + 1", "9.5", "10.5"),
        };
        lib += &format!("@[noinline, export {f}] def Lib.{f} ({args} : {ty}) : {ty} := {sum}\n");
        uses += &format!("@[noinline] def Uses.{f} ({args} : {ty}) : {ty} := Lib.{f} {args}\n");
        checks.push(format!(
            "(\"{f}\", Lib.{f} {values} == {right}, Uses.{f} {values} == {right})"
        ));
    }
    let checks = checks.join(",\n  ");
    let files = [
        (
            "lakefile.toml",
            "name = \"computed\"\ndefaultTargets = [\"computed\"]\n[[lean_lib]]\nname = \"Lib\"\nroots = [\"Lib\", \"Uses\"]\n[[lean_exe]]\nname = \"computed\"\nroot = \"Main\"\n".to_string(),
        ),
        ("Lib.lean", lib),
        (
            "Uses.lean",
            format!(
                "import Lib\n@[extern c inline \"#1 + 1\"] def Uses.next (n : UInt32) : UInt32 := n + 1\n@[noinline] def Uses.inC (n : UInt32) : UInt32 := Uses.next n\n{uses}"
            ),
        ),
        (
            "Main.lean",
            format!(
                "import Uses\ndef checks : List (String × Bool × Bool) := [\n  {checks}]\ndef main : IO Unit := do\n  let wrong := checks.filter fun c => !(c.2.1 && c.2.2)\n  IO.println s!\"{{checks.length}} {{wrong.map (·.1)}} {{Uses.inC 1}}\"\n"
            ),
        ),
    ];
    // (In C a call of the program's `fabs` is a call of Lean's too, and every compiler computes these four in place. Stock Lean's
    // clang computes more of them for a Mac.)
    let prints = |in_place| format!("{} [{in_place}] 2\n", slean_ir::abi::LIBM_NATIVES.len());
    let right = prints("fabs, fabsf, sqrt, sqrtf");
    let stocks = prints(match cfg!(target_vendor = "apple") {
        true if cfg!(target_arch = "aarch64") => {
            "ceil, ceilf, fabs, fabsf, floor, floorf, fma, fmaf, round, roundf, sqrt, sqrtf"
        }
        true => "ceil, ceilf, fabs, fabsf, floor, floorf, round, roundf, sqrt, sqrtf",
        false => "fabs, fabsf, sqrt, sqrtf",
    });
    // Built from nothing; and with the modules' files in Lake's artifact cache alone, from stock Lake's build
    // of the same.
    let cache = scratch.join("cache").to_string_lossy().into_owned();
    let cached = |lakes| {
        let cache = ("LAKE_CACHE_DIR", cache.as_str());
        vec![lakes, ("LAKE_ARTIFACT_CACHE", "true"), cache]
    };
    let mut builds = vec![
        ("computed", vec![sysroot]),
        ("computed-by-stock", cached(REFERENCE)),
        ("computed-cached", cached(sysroot)),
    ];
    // (every ARM CPU has an instruction for `floor`, and there stock Lean's clang calls no function for it either)
    let clang = scratch.join("newer-clang").to_string_lossy().into_owned();
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        newer_clang(Path::new(&clang))?;
        builds.push(("computed-by-clang", vec![sysroot, ("CC", &clang)]));
    }
    for (what, env) in builds {
        let d = scratch.join(what);
        let _ = std::fs::remove_dir_all(&d);
        for (file, text) in &files {
            write(&d.join(file), text)?;
        }
        let built = run_in(&d, lake, &["build"], &env)?;
        let program = d.join(".lake").join("build").join("bin").join("computed");
        let ran = match built.code {
            0 => run_in(&d, &program, &[], &[])?.out,
            _ => String::new(),
        };
        let right = if env.contains(&REFERENCE) {
            &stocks
        } else {
            &right
        };
        if ran != *right {
            wrong.push(format!(
                "a program with the math library's names, {what}: exit {}, it prints {ran:?}\n{}{}",
                built.code, built.out, built.err
            ));
        }
    }
    Ok(wrong)
}

/// Writes a clang to `at` as some systems have it (CentOS Stream 10): it compiles for CPUs that have an instruction for
/// `floor`, `ceil`, `round` and `fma`, unless it's told otherwise. It's stock Lean's, and links with the host's.
fn newer_clang(at: &Path) -> Result<(), String> {
    let root = crate::util::lean_sysroot()?;
    let (clang, headers) = (root.join("bin/clang"), root.join("include/clang"));
    let compiles = format!("exec {clang:?} -march=x86-64-v3 -isystem {headers:?} \"$@\"");
    slean_test_env::script(
        at,
        &format!(
            "#!/bin/sh\ncase \" $* \" in\n*' -c '* | *' --version '*) {compiles} ;;\nesac\nexec cc \"$@\"\n"
        ),
    );
    Ok(())
}

/// Step 95 (spec 017 FR48): a proof is the one its elaboration finds now, as stock Lean's. A proof
/// by a tactic that reads an environment variable, whether a file is there and a file outside the
/// workspace, and that writes a file: built, then built again from nothing once the three have
/// changed. The axioms it rests on, and the file, after each build, against stock's. What is wrong.
///
/// Red first: slean kept each theorem's proof by default for its later elaborations, so the second
/// build had the first one's proof and wrote no file.
fn proofs_found_now(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    for side in ["slean", "stock"] {
        let base = scratch.join(side);
        let _ = std::fs::remove_dir_all(&base);
        let (d, cache, outside) = (base.join("w"), base.join("xdg"), base.join("outside.txt"));
        write(
            &d.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"M\"]\n\n[[lean_lib]]\nname = \"Pick\"\n\n[[lean_lib]]\nname = \"M\"\n",
        )?;
        write(
            &d.join("Pick.lean"),
            &format!(
                "import Lean\n\naxiom one : 1 + 1 = 2\naxiom two : 1 + 1 = 2\n\nopen Lean Elab Tactic in\nelab \"pick\" : tactic => do\n  IO.FS.writeFile \"made.txt\" \"1\"\n  IO.sleep 100\n  let var := (← IO.getEnv \"LAKE_CHECK_VAR\").getD \"unset\"\n  let there ← System.FilePath.pathExists \"flag.txt\"\n  let outside ← IO.FS.readFile {outside:?}\n  let changed := var == \"two\" && there && outside == \"two\"\n  closeMainGoal `pick (mkConst (if changed then ``two else ``one))\n"
            ),
        )?;
        write(
            &d.join("M.lean"),
            "import Pick\n\ntheorem t : 1 + 1 = 2 := by pick\n#print axioms t\n",
        )?;
        for value in ["one", "two"] {
            write(&outside, value)?;
            if value == "two" {
                write(&d.join("flag.txt"), "")?;
            }
            let _ = std::fs::remove_file(d.join("made.txt"));
            let _ = std::fs::remove_dir_all(d.join(".lake"));
            let mut env = vec![
                sysroot,
                ("XDG_CACHE_HOME", cache.to_str().unwrap_or_default()),
                ("LAKE_CHECK_VAR", value),
            ];
            if side == "stock" {
                env.push(REFERENCE);
            }
            let o = run_in(&d, lake, &["build"], &env)?;
            let made = d.join("made.txt").is_file();
            let axioms = format!("'t' depends on axioms: [{value}]");
            if o.code != 0 || !format!("{}{}", o.out, o.err).contains(&axioms) || !made {
                wrong.push(format!(
                    "{side}, everything read being {value}: exit {}, made.txt {}, expected {axioms}\n{}{}",
                    o.code,
                    if made { "written" } else { "missing" },
                    o.out,
                    o.err
                ));
            }
        }
    }
    Ok(wrong)
}

/// A cache directory's `files` with slean's entries (spec 031 FR128, `<hash>.slean-<build id>.json`)
/// under Lake's names, in place of Lake's: what slean reads for each input. Every other file stays in
/// the list, to be compared with those stock Lake leaves. An error names an entry of Lake's that is not
/// as it was `before`, and a file named like slean's entries that is none.
fn lakes_entries(
    before: &[(String, Vec<u8>)],
    files: Vec<(String, Vec<u8>)>,
) -> Result<Vec<(String, Vec<u8>)>, String> {
    let mut entries: std::collections::BTreeMap<String, Vec<u8>> =
        std::collections::BTreeMap::new();
    let mut own = Vec::new();
    for (path, bytes) in files {
        if let Some((entry, build)) = path.split_once(".slean-") {
            let hex = |s: &str| s.len() == 16 && s.bytes().all(|b| b.is_ascii_hexdigit());
            let hash = entry.rsplit('/').next().unwrap_or_default();
            if !build.strip_suffix(".json").is_some_and(hex) || !hex(hash) {
                return Err(format!("slean left {path}, which is no entry"));
            }
            own.push((format!("{entry}.json"), bytes));
            continue;
        }
        if path.contains("outputs") && !before.contains(&(path.clone(), bytes.clone())) {
            return Err(format!("slean wrote {path}, a name of Lake's"));
        }
        entries.insert(path, bytes);
    }
    entries.extend(own);
    Ok(entries.into_iter().collect())
}

/// Step 98 (spec 031 FR128): slean's entries in Lake's artifact cache are of its own build.
///
/// - Stock Lake and slean by turns in one cache, the one inside stock's toolchain that `ELAN_HOME`
///   gives both, or `LAKE_CACHE_DIR`'s: a workspace edited to and fro, fresh copies of it at the
///   versions the other tool built, and the first workspace, edited again. With neither setting of the
///   cache, and with it on. Every build succeeds and its program is its source's; with neither
///   setting, slean writes nothing there.
/// - Another build of slean (a copy with another build id) builds a module this one cached, and
///   this one restores it.
/// - Entries under Lake's names that are none ([`entries_that_are_none`]): slean leaves them as they are,
///   and builds with the cache it leaves are right: slean's, every file of the cache of one time (a
///   cache unpacked from an archive), stock Lake's, and slean's again.
/// - Both at once in one cache, each in its own copy, edited to and fro and built from nothing.
/// - A cache whose artifacts lost their second halves, as a build stopped in the middle left them (spec 017 FR77): slean's
///   modules are built again, not taken from there, and what a build saves takes a part's place. (Stock Lake's build
///   succeeds with the half program for its output.)
///
/// What is wrong. Red first: slean recorded a module it holds as a `.slean` under Lake's own name
/// for its outputs, without a C file; stock Lake took that for a module whose code generation is
/// postponed, and its build failed in `leanir` until the cache was removed.
fn entries_of_their_builds(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    let sources = |d: &Path, n: u32| -> Result<(), String> {
        write(
            &d.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"w\"]\n\n[[lean_lib]]\nname = \"W\"\nroots = [\"W.A\", \"W.B\"]\n\n[[lean_exe]]\nname = \"w\"\nroot = \"Main\"\n",
        )?;
        write(
            &d.join("W/A.lean"),
            &format!("@[noinline] def W.a (n : Nat) : Nat := n + {n}\n"),
        )?;
        write(
            &d.join("W/B.lean"),
            "import W.A\n\ndef W.b : Nat := W.a 1 + 1\n",
        )?;
        write(
            &d.join("Main.lean"),
            "import W.B\n\ndef main : IO Unit := IO.println s!\"{W.b}\"\n",
        )
    };
    let says = |d: &Path| {
        let program = d
            .join(".lake/build/bin")
            .join(format!("w{}", std::env::consts::EXE_SUFFIX));
        Command::new(&program).output().map_or_else(
            |e| format!("{}: {e}", program.display()),
            |o| String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned(),
        )
    };
    for (on, elan, order) in [
        (false, true, ["slean", "stock"]),
        (false, true, ["stock", "slean"]),
        (true, true, ["slean", "stock"]),
        (true, true, ["stock", "slean"]),
        (true, false, ["slean", "stock"]),
    ] {
        let base = scratch.join("turns");
        let _ = std::fs::remove_dir_all(&base);
        let shared = base.join("shared");
        let shared_s = shared.to_string_lossy().into_owned();
        let what = format!(
            "{}, the cache {}, {} first",
            if elan { "ELAN_HOME" } else { "LAKE_CACHE_DIR" },
            if on { "on" } else { "at its default" },
            order[0]
        );
        // Which tool builds which copy of the workspace, at which version.
        let turns = [
            (0, "w", 1),
            (0, "w", 2),
            (0, "w", 1),
            (1, "fresh-1", 1),
            (1, "fresh-2", 2),
            (1, "w", 3),
            (0, "w", 4),
        ];
        for (i, (tool, copy, n)) in turns.into_iter().enumerate() {
            let d = base.join(copy);
            sources(&d, n)?;
            let mut env = if elan {
                vec![
                    ("ELAN_HOME", shared_s.as_str()),
                    ("ELAN_TOOLCHAIN", slean_base::lean_release::TOOLCHAIN),
                ]
            } else {
                vec![("LAKE_CACHE_DIR", shared_s.as_str())]
            };
            if on {
                env.push(("LAKE_ARTIFACT_CACHE", "true"));
            }
            env.push(if order[tool] == "stock" {
                REFERENCE
            } else {
                sysroot
            });
            let o = run_in(&d, lake, &["build"], &env)?;
            let (said, expected) = (says(&d), format!("{}\n", n + 2));
            if o.code != 0 || said != expected {
                wrong.push(format!(
                    "{what}, turn {}: {}'s build of {copy} exits {}, its program says {said:?} for {expected:?}\n{}{}",
                    i + 1,
                    order[tool],
                    o.code,
                    o.out,
                    o.err
                ));
            }
            if !on && !tree_bytes(&shared).is_empty() {
                wrong.push(format!("{what}, turn {}: the cache holds files", i + 1));
            }
        }
    }
    let none = scratch.join("none");
    let _ = std::fs::remove_dir_all(&none);
    let mut said = Vec::new();
    for (side, root) in [("stock", REFERENCE), ("slean", sysroot)] {
        sources(&none.join(side), 1)?;
        said.push(entries_that_are_none(&none.join(side), lake, root)?);
    }
    for (i, (a, b)) in said[0].iter().zip(&said[1]).enumerate() {
        if a != b || (i % 2 == 0) != a.iter().any(|l| l.contains("have issues")) {
            wrong.push(format!(
                "entries under Lake's names that are none, build {}: slean {b:#?}\nstock Lake {a:#?}",
                i + 1
            ));
        }
    }
    let (d, cache) = (none.join("slean"), none.join("slean/cache"));
    let lakes = |path: &str| path.starts_with("outputs") && !path.contains(".slean-");
    let unpacked = std::time::SystemTime::now();
    for (path, bytes) in tree_bytes(&cache) {
        if lakes(&path) && bytes != b"\"bogus\"\n" {
            wrong.push(format!(
                "slean changed {path}, an entry under a name of Lake's"
            ));
        }
        std::fs::File::open(cache.join(&path))
            .and_then(|f| f.set_modified(unpacked))
            .map_err(|e| format!("{path}: {e}"))?;
    }
    let cache = cache.to_string_lossy().into_owned();
    let build = |d: &Path, n: u32, cache: &str, side: &str, root| -> Result<(), String> {
        sources(d, n)?;
        let _ = std::fs::remove_dir_all(d.join(".lake/build"));
        let env = [
            root,
            ("LAKE_CACHE_DIR", cache),
            ("LAKE_ARTIFACT_CACHE", "true"),
        ];
        let o = run_in(d, lake, &["build"], &env)?;
        let said = says(d);
        if o.code != 0 || said != format!("{}\n", n + 2) {
            return Err(format!(
                "{side}'s build of version {n}: exit {}, its program says {said:?}\n{}{}",
                o.code, o.out, o.err
            ));
        }
        Ok(())
    };
    for (side, root) in [
        ("slean", sysroot),
        ("stock Lake", REFERENCE),
        ("slean", sysroot),
    ] {
        if let Err(e) = build(&d, 1, &cache, side, root) {
            wrong.push(format!(
                "after entries under Lake's names that are none, {e}"
            ));
        }
    }
    // An output stock Lake keeps in its cache is one file with the cache's. slean builds another version
    // over it: every kind of output, then with the cache's files writable, as they are for root.
    for (how, writable) in [("read-only", false), ("writable", true)] {
        let base = scratch.join("over-the-cache-s");
        let _ = std::fs::remove_dir_all(&base);
        let (d, cache) = (base.join("w"), base.join("cache"));
        let env = |root| {
            let cache = cache.to_str().unwrap_or_default();
            [
                root,
                ("LAKE_CACHE_DIR", cache),
                ("LAKE_ARTIFACT_CACHE", "true"),
            ]
        };
        const OUTPUTS: &[&str] = &[
            "build", "-v", "w", "W:static", "W:shared", "+W.A:c", "+W.A:o", "+W.B:c", "+W.B:o",
        ];
        sources(&d, 1)?;
        let o = run_in(&d, lake, OUTPUTS, &env(REFERENCE))?;
        let object = std::fs::metadata(d.join(".lake/build/ir/W/A.c.o.export"));
        if !object.is_ok_and(|m| m.permissions().readonly()) {
            return Err(format!(
                "stock Lake's build left no object that is its cache's: {}{}",
                o.out, o.err
            ));
        }
        let artifacts = cache.join("artifacts");
        let was = tree_bytes(&artifacts);
        for (path, _) in was.iter().filter(|_| writable) {
            let f = artifacts.join(path);
            let mut may = std::fs::metadata(&f)
                .map_err(|e| e.to_string())?
                .permissions();
            #[allow(clippy::permissions_set_readonly_false)]
            may.set_readonly(false);
            std::fs::set_permissions(&f, may).map_err(|e| e.to_string())?;
        }
        sources(&d, 2)?;
        let o = run_in(&d, lake, OUTPUTS, &env(sysroot))?;
        let said = says(&d);
        if o.code != 0 || said != "4\n" || o.out.contains("compiled from its C") {
            wrong.push(format!(
                "over outputs of stock Lake's cache, {how}: exit {}, the program says {said:?}\n{}{}",
                o.code, o.out, o.err
            ));
        }
        let is = tree_bytes(&artifacts);
        for (path, _) in was.iter().filter(|(p, b)| is.get(*p) != Some(b)) {
            wrong.push(format!(
                "over outputs of stock Lake's cache, {how}: slean changed the cache's {path}"
            ));
        }
    }
    let half = scratch.join("half");
    let _ = std::fs::remove_dir_all(&half);
    let cache = half.join("cache").to_string_lossy().into_owned();
    build(&half.join("whole"), 1, &cache, "slean", sysroot)?;
    let artifacts = half.join("cache/artifacts");
    let whole = tree_bytes(&artifacts);
    // (first its modules, with what each input gave known; then all, as if no build had ever ended)
    for (copy, known) in [("known", true), ("unknown", false)] {
        for (path, bytes) in whole
            .iter()
            .filter(|(p, _)| !known || p.ends_with(".slean"))
        {
            let f = artifacts.join(path);
            std::fs::remove_file(&f)
                .and_then(|()| std::fs::write(&f, &bytes[..bytes.len() / 2]))
                .map_err(|e| format!("{}: {e}", f.display()))?;
        }
        if !known {
            let outputs = half.join("cache/outputs");
            std::fs::remove_dir_all(&outputs).map_err(|e| e.to_string())?;
        }
        let what = format!("slean, its cache's artifacts cut in half, their inputs {copy}");
        if let Err(e) = build(&half.join(copy), 1, &cache, &what, sysroot) {
            wrong.push(e);
        }
        let is = tree_bytes(&artifacts);
        let cut =
            |(p, b): &(&String, &Vec<u8>)| is.get(*p).is_none_or(|is| is.len() <= b.len() / 2);
        for (path, _) in whole.iter().filter(cut) {
            wrong.push(format!("{what}: {path} stays cut"));
        }
    }
    let both = scratch.join("both-at-once");
    let _ = std::fs::remove_dir_all(&both);
    let cache = both.join("cache").to_string_lossy().into_owned();
    let (build, cache, both) = (&build, cache.as_str(), &both);
    slean_base::sync::scope(|s| {
        let sides = [
            ("stock Lake", "stock", REFERENCE),
            ("slean", "slean", sysroot),
        ];
        for side in sides.map(|(side, dir, root)| {
            s.spawn(move || {
                [1, 2, 3, 1, 2, 3].map(|n| build(&both.join(dir), n, cache, side, root))
            })
        }) {
            for e in side
                .join()
                .expect("a side's builds")
                .into_iter()
                .filter_map(Result::err)
            {
                wrong.push(format!("both at once in one cache, {e}"));
            }
        }
    });
    // (The build id of another build: only a Linux program is made one, by its bytes.)
    #[cfg(target_os = "linux")]
    {
        let another = scratch.join("another-build");
        let _ = std::fs::remove_dir_all(&another);
        another_build(Path::new(sysroot.1), &another)?;
        let base = scratch.join("builds");
        let _ = std::fs::remove_dir_all(&base);
        let cache = base.join("cache").to_string_lossy().into_owned();
        let other = another.to_string_lossy().into_owned();
        let other_lake = another
            .join("bin")
            .join(lake.file_name().unwrap_or_default());
        for (what, lake, root, builds) in [
            ("this build", lake, sysroot.1, true),
            ("another one", other_lake.as_path(), other.as_str(), true),
            ("this build again", lake, sysroot.1, false),
        ] {
            let d = base.join(what.replace(' ', "-"));
            sources(&d, 1)?;
            let env = [
                (sysroot.0, root),
                ("LAKE_CACHE_DIR", cache.as_str()),
                ("LAKE_ARTIFACT_CACHE", "true"),
            ];
            let o = run_in(&d, lake, &["build"], &env)?;
            let built = ["W.A", "W.B", "Main"].map(|m| o.out.contains(&format!("Built {m} ")));
            if o.code != 0 || built != [builds; 3] || says(&d) != "3\n" {
                wrong.push(format!(
                    "{what}, in a fresh copy: exit {}, modules built {built:?}, expected {builds}\n{}{}",
                    o.code, o.out, o.err
                ));
            }
        }
    }
    Ok(wrong)
}

/// Step 98, the entries under Lake's names that are none (no JSON; JSON that is no output): the project
/// `d`, built with its artifact cache on, is built again from nothing with each kind in place of every
/// entry, and once more after that. What each build's log says of each job: whether it ran it, and
/// whether an entry had issues; its exit code first. (But not of an object: the ones slean compiles from
/// a module's IR are not in the cache.) Red first: slean read its own entry where Lake's had to be
/// reported, and said nothing.
fn entries_that_are_none(
    d: &Path,
    lake: &Path,
    root: (&str, &str),
) -> Result<Vec<Vec<String>>, String> {
    let cache = d.join("cache");
    let env = [
        root,
        ("LAKE_CACHE_DIR", &*cache.to_string_lossy()),
        ("LAKE_ARTIFACT_CACHE", "true"),
    ];
    let build = || -> Result<Vec<String>, String> {
        let _ = std::fs::remove_dir_all(d.join(".lake/build"));
        let o = run_in(d, lake, &["build", "-v"], &env)?;
        let mut jobs = Vec::new();
        for l in o.out.lines() {
            if let Some((_, job)) = l.split_once("] ").filter(|_| !l.starts_with("trace: ")) {
                jobs.push(job.split(" (").next().unwrap_or_default().to_string());
            } else if let (Some((_, what)), Some(job)) = (
                l.split_once("found in package artifact cache"),
                jobs.last_mut(),
            ) {
                job.push_str(what);
            }
        }
        jobs.retain(|j| !j.contains(":c.o"));
        jobs.sort();
        jobs.insert(0, format!("exit {}", o.code));
        Ok(jobs)
    };
    build()?;
    let mut said = Vec::new();
    for none in ["bogus\n", "\"bogus\"\n"] {
        for (path, _) in tree_bytes(&cache) {
            let entry = cache.join(&path);
            let name = entry.file_name().unwrap_or_default().to_string_lossy();
            if let (true, Some((input, _))) = (path.starts_with("outputs"), name.split_once('.')) {
                write(&entry.with_file_name(format!("{input}.json")), none)?;
            }
        }
        said.push(build()?);
        said.push(build()?);
    }
    Ok(said)
}

/// Step 99 (spec 017 DEC-12): stock Lake and slean build one project by turns, and its text goes
/// back to a version either of them built. After every build the program and the theorems are the
/// text's; a theorem that holds of the version the other tool built, and not of the text, is refused
/// as stock Lake refuses it. Both orders. What is wrong. Red first: slean took the record of its own
/// earlier build, in the `.slean` it had left, for that of the `.olean` files stock Lake had written
/// since: `theorem W.t : W.a = 3 := rfl` was accepted over `def W.a : Nat := 1`, and the program was
/// the other version's.
fn turns_go_back(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    for order in [["slean", "stock"], ["stock", "slean"]] {
        let d = scratch.join(order[0]);
        let _ = std::fs::remove_dir_all(&d);
        write(
            &d.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"W\", \"w\"]\n\n[[lean_lib]]\nname = \"W\"\nroots = [\"W.A\", \"W.B\"]\n\n[[lean_exe]]\nname = \"w\"\nroot = \"Main\"\n",
        )?;
        write(
            &d.join("Main.lean"),
            "import W.B\n\ndef main : IO Unit := IO.println s!\"{W.b}\"\n",
        )?;
        let text = |a: u32, claimed: u32, note: usize| -> Result<(), String> {
            write(&d.join("W/A.lean"), &format!("def W.a : Nat := {a}\n"))?;
            write(
                &d.join("W/B.lean"),
                &format!(
                    "import W.A\n\n-- edit {note}\ndef W.b : Nat := W.a\ntheorem W.t : W.a = {claimed} := rfl\ntheorem W.n : W.a = {claimed} := by native_decide\n"
                ),
            )
        };
        let build = |tool: &str| {
            let env = if tool == "stock" { REFERENCE } else { sysroot };
            run_in(&d, lake, &["build"], &[env])
        };
        let program = d
            .join(".lake/build/bin")
            .join(format!("w{}", std::env::consts::EXE_SUFFIX));
        // Which tool builds (of `order`), and the text's version.
        let turns = [
            (0, 1),
            (1, 3),
            (0, 1),
            (1, 1),
            (0, 3),
            (1, 2),
            (0, 3),
            (1, 3),
            (0, 2),
            (0, 1),
        ];
        let mut done = Vec::new();
        for (i, (tool, n)) in turns.into_iter().enumerate() {
            text(n, n, 0)?;
            done.push(format!("{} {n}", order[tool]));
            let o = build(order[tool])?;
            let said = Command::new(&program).output().map_or_else(
                |e| format!("{}: {e}", program.display()),
                |o| String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned(),
            );
            if o.code != 0 || said != format!("{n}\n") {
                wrong.push(format!(
                    "builds {}: exit {}, the program says {said:?}\n{}{}",
                    done.join(", "),
                    o.code,
                    o.out,
                    o.err
                ));
                break;
            }
            // The other tool's version of the module, then the text as it was, and a theorem of the
            // other version: in a copy of its own module only, so that the next turn builds it again.
            let other = order[1 - tool];
            text(7, 7, i + 1)?;
            let between = build(other)?;
            text(n, 7, i + 100)?;
            let refused = build(order[tool])?;
            if between.code != 0
                || refused.code == 0
                || !["error: W/B.lean:5:", "error: W/B.lean:6:"]
                    .iter()
                    .all(|e| refused.out.contains(e))
            {
                wrong.push(format!(
                    "builds {}, then {other} builds 7, and {} a theorem of 7 over {n}: exit {}, then exit {}, expected an error of each theorem (W/B.lean, lines 5 and 6)\n{}{}",
                    done.join(", "),
                    order[tool],
                    between.code,
                    refused.code,
                    refused.out,
                    refused.err
                ));
                break;
            }
            done.push(format!("{other} 7, {} 7 over {n} (refused)", order[tool]));
        }
    }
    Ok(wrong)
}

/// Step 106, the rest (spec 017 FR69): a `lean -c` nobody but its caller asked for writes the file it
/// names, alone or beside a `-o` of either kind, runs the module once and writes stock Lean's C. What
/// is wrong.
fn c_by_hand(scratch: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    write(&scratch.join("lakefile.toml"), "name = \"w\"\n")?;
    write(
        &scratch.join("E.lean"),
        "#eval show IO Unit from do\n  let h ← IO.FS.Handle.mk \"ran.txt\" .append\n  h.putStrLn \"ran\"\n\ndef e (n : Nat) : Nat := n * 2 + 7\n",
    )?;
    let mut runs = Vec::new();
    for (side, output) in [
        (REFERENCE, None),
        (sysroot, None),
        (sysroot, Some("E.olean")),
        (sysroot, Some("E.slean")),
    ] {
        for f in ["ran.txt", "E.c"] {
            let _ = std::fs::remove_file(scratch.join(f));
        }
        let mut args = vec!["env", "lean", "E.lean", "-c", "E.c"];
        args.extend(output.iter().flat_map(|o| ["-o", *o]));
        let o = run_in(scratch, lake, &args, &[side])?;
        let ran = std::fs::read_to_string(scratch.join("ran.txt")).unwrap_or_default();
        let c = std::fs::read_to_string(scratch.join("E.c")).ok();
        let wrote = output.is_none_or(|o| scratch.join(o).is_file());
        runs.push((args.join(" "), (o.code, ran.lines().count(), wrote, c)));
    }
    let stock = runs[0].1.clone();
    Ok(runs
        .into_iter()
        .filter(|(_, r)| *r != stock || r.3.is_none())
        .map(|(args, (code, ran, wrote, c))| {
            format!(
                "lake {args}: exit {code}, the module has run {ran} times, its -o written: {wrote}, its C {}",
                match c {
                    None => "not written",
                    Some(c) if Some(&c) == stock.3.as_ref() => "stock's",
                    Some(_) => "other than stock's",
                }
            )
        })
        .collect())
}

/// Step 106 (spec 017 FR69): a module runs once, whatever C or object of it a build asks for, and
/// its C is stock Lake's. A module whose `#eval` appends a line to a file, and one that has C code
/// besides (whose objects are compiled from its C): every facet that gives C or an object, alone,
/// together, and in later builds; then an edit. The exit codes, how often the module ran and its C
/// file, as stock Lake's. What is wrong. Red first: a module kept as a `.slean` had no C, and its
/// `:c` ran it again for it.
fn modules_run_once(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let targets: &[(&str, &[&[&str]])] = &[
        ("its C", &[&["+E:c"]]),
        ("its olean and its C", &[&["+E:olean", "+E:c"]]),
        (
            "the library, then its C twice",
            &[&["E"], &["+E:c"], &["+E:c"]],
        ),
        ("its object", &[&["+E:c.o"]]),
        (
            "its two objects, then its C",
            &[&["+E:c.o.export", "+E:c.o.noexport"], &["+E:c"]],
        ),
        ("a static library", &[&["E:static"]]),
        ("a shared library", &[&["E:shared"]]),
        ("its dynlib", &[&["+E:dynlib"]]),
        ("a program", &[&["e"]]),
        (
            "all of them",
            &[&["+E:c", "+E:c.o", "E:static", "E:shared", "+E:dynlib", "e"]],
        ),
    ];
    let mut wrong = c_by_hand(&scratch.join("by-hand"), lake, sysroot)?;
    for has_c in [false, true] {
        let source = |value: u32| {
            let c = if has_c {
                "\n@[extern c inline \"lean_nat_add(#1, lean_box(1))\"] opaque e.ofC (n : @& Nat) : Nat\n\ndef e.twice : Nat := e.ofC 2 + e.ofC 3\n"
            } else {
                ""
            };
            format!(
                "#eval show IO Unit from do\n  let h ← IO.FS.Handle.mk \"ran.txt\" .append\n  h.putStrLn \"ran\"\n\ndef e (n : Nat) : Nat :=\n  let doubled := n * 2\n  doubled + {value}\n{c}"
            )
        };
        for (what, builds) in targets {
            let mut sides = Vec::new();
            let mut log = String::new();
            for side in ["stock", "slean"] {
                let d = scratch.join(side);
                let _ = std::fs::remove_dir_all(&d);
                write(
                    &d.join("lakefile.toml"),
                    "name = \"w\"\n\n[[lean_lib]]\nname = \"E\"\n\n[[lean_exe]]\nname = \"e\"\nroot = \"Main\"\n",
                )?;
                write(
                    &d.join("Main.lean"),
                    "import E\n\ndef main : IO Unit := IO.println s!\"{e 1}\"\n",
                )?;
                let env = if side == "stock" { REFERENCE } else { sysroot };
                let mut seen = Vec::new();
                let mut run = |targets: &[&str]| -> Result<(), String> {
                    let args: Vec<&str> = ["build"].iter().chain(targets).copied().collect();
                    let o = run_in(&d, lake, &args, &[env])?;
                    let ran = std::fs::read_to_string(d.join("ran.txt")).unwrap_or_default();
                    let c = targets
                        .contains(&"+E:c")
                        .then(|| std::fs::read_to_string(d.join(".lake/build/ir/E.c")).ok());
                    seen.push((targets.join(" "), o.code, ran.lines().count(), c));
                    if side == "slean" {
                        log.push_str(&o.out);
                        log.push_str(&o.err);
                    }
                    Ok(())
                };
                write(&d.join("E.lean"), &source(7))?;
                for targets in *builds {
                    run(targets)?;
                }
                write(&d.join("E.lean"), &source(8))?;
                run(&["+E:c"])?;
                sides.push(seen);
            }
            let (stock, slean) = (&sides[0], &sides[1]);
            for (a, b) in stock.iter().zip(slean) {
                if a != b {
                    let differs = match (&a.3, &b.3) {
                        (Some(a), Some(b)) if a != b => ", another C file",
                        _ => "",
                    };
                    wrong.push(format!(
                        "{what}{}: lake build {}: slean exits {} and the module has run {} times, stock Lake {} and {}{differs}",
                        if has_c { ", of a module that has C" } else { "" },
                        a.0, b.1, b.2, a.1, a.2
                    ));
                }
            }
            if stock != slean {
                wrong.push(log);
            }
        }
    }
    Ok(wrong)
}

/// Step 95, the rest (spec 017 FR48, DEC-8):
///
/// - The proof cache's own selftest (`proof_cache_default.lean`), run by the toolchain's `lean`.
/// - A module copied under another name, built, then the first one edited and built again: a file
///   importing both reads. With the cache on it does not: the copy took the first one's proof, with
///   the first one's names for its helper theorems, which the edited module has too ("environment
///   already contains"). That is expected here until an entry's key names its module, one of the
///   reasons the cache is off by default (DEC-8).
fn proofs_of_a_copied_module(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    let selftest =
        crate::util::repo_root().join("ports/slean-lean/tests/elab/lean/proof_cache_default.lean");
    let lean = Path::new(sysroot.1).join("bin").join("lean");
    let caches = scratch.join("selftest");
    let _ = std::fs::remove_dir_all(scratch);
    std::fs::create_dir_all(&caches).map_err(|e| format!("{}: {e}", caches.display()))?;
    let caches_s = caches.to_string_lossy().into_owned();
    let selftest_s = selftest.to_string_lossy().into_owned();
    let o = run_in(
        &caches,
        &lean,
        &["--run", &selftest_s],
        &[sysroot, ("XDG_CACHE_HOME", &caches_s)],
    )?;
    if o.code != 0 || o.out.lines().last() != Some("ok") {
        wrong.push(format!(
            "{}: exit {}\n{}{}",
            selftest.display(),
            o.code,
            o.out,
            o.err
        ));
    }
    let module = |hypothesis: &str, used: &str, theorem: &str| {
        format!(
            "private theorem parity (a : Int) (h₁ : 2 ∣ a) (h₂ : 2 ∣ {hypothesis}) : False := by\n  grind\n\ntheorem {theorem} (a : Int) (h : 2 ∣ a) : {used} := fun h₂ => parity a h {}\n",
            if hypothesis.contains("3") {
                "h₂"
            } else {
                "(by grind)"
            }
        )
    };
    let first = |theorem: &str| module("2*a + 1 - a", "¬ 2 ∣ a + 1", theorem);
    for cache in [None, Some("1")] {
        let d = scratch.join(if cache.is_some() { "on" } else { "off" });
        let home = d.join("cache").to_string_lossy().into_owned();
        let mut env = vec![
            sysroot,
            ("XDG_CACHE_HOME", home.as_str()),
            ("SLEAN_TUNE", "proof-cache-min-ms=0"),
        ];
        env.extend(cache.map(|v| ("SLEAN_PROOF_CACHE", v)));
        write(
            &d.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"C\"]\n\n[[lean_lib]]\nname = \"C\"\nroots = [\"C.A\", \"C.B\"]\n",
        )?;
        write(&d.join("C/A.lean"), &first("no"))?;
        let mut said = Vec::new();
        // The copy is built once the first one's proofs are kept.
        for (name, text, targets) in [
            ("A", first("no"), &["build", "C.A"][..]),
            ("B", first("no_copy"), &["build"]),
            ("A", module("a + 3", "¬ 2 ∣ a + 3", "no"), &["build"]),
        ] {
            write(&d.join(format!("C/{name}.lean")), &text)?;
            let o = run_in(&d, lake, targets, &env)?;
            if o.code != 0 {
                said.push(format!("exit {}\n{}{}", o.code, o.out, o.err));
            }
        }
        write(
            &d.join("Both.lean"),
            "import C.A\nimport C.B\n\n#check no\n",
        )?;
        let both = run_in(&d, lake, &["env", "lean", "Both.lean"], &env)?;
        let clash = both.out.contains("environment already contains")
            || both.err.contains("environment already contains");
        if !said.is_empty() || clash != cache.is_some() || (both.code != 0) != clash {
            wrong.push(format!(
                "a copied module's proofs, the cache {}: {}importing both exits {}: {}{}{}",
                if cache.is_some() { "on" } else { "off" },
                said.join("\n"),
                both.code,
                both.out,
                both.err,
                if cache.is_some() && !clash {
                    "(this clash was expected: spec 017 DEC-8 counts it among the reasons the cache is off)"
                } else {
                    ""
                }
            ));
        }
    }
    Ok(wrong)
}

/// What `lean --lake-worker` answered one request (spec 031 FR66's protocol).
enum WorkerAnswer {
    Ran {
        exit: i64,
        stdout: String,
        stderr: String,
        /// The most memory the run's child held (KiB).
        peak: u64,
    },
    Declined(String),
}

/// Runs the requests `argvs` (each a `lean` command line, run in `dir`) one after the other in one
/// `lean --lake-worker` (the toolchain's `lean`, under `lake env` in `dir`), and returns its answers.
fn lake_worker_session(
    lake: &Path,
    lean: &Path,
    dir: &Path,
    env: &[(&str, &str)],
    argvs: &[Vec<String>],
) -> Result<Vec<WorkerAnswer>, String> {
    use std::io::{BufRead, Read, Write};
    let mut child = users_command(lake)
        .args(["env"])
        .arg(lean)
        .args(["--lake-worker", "4096"])
        .current_dir(dir)
        .env("SLEAN_CDN", "0")
        .env("SLEAN_PROOF_CACHE", "0")
        .env_remove("SLEAN_PACK")
        .env_remove("SLEAN_OFF")
        .envs(env.iter().copied())
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("lake env lean --lake-worker: {e}"))?;
    let mut input = child.stdin.take().ok_or("the worker's input")?;
    let mut output = std::io::BufReader::new(child.stdout.take().ok_or("the worker's output")?);
    let mut line = String::new();
    let mut answers = Vec::new();
    let result = (|| -> Result<(), String> {
        output.read_line(&mut line).map_err(|e| e.to_string())?;
        if line.trim() != "ready" {
            return Err(format!("the worker did not say ready: {line:?}"));
        }
        for (id, argv) in argvs.iter().enumerate() {
            let request = serde_json::json!({
                "id": id, "argv": argv, "cwd": dir.to_string_lossy(), "env": []
            });
            writeln!(input, "{request}").map_err(|e| e.to_string())?;
            input.flush().map_err(|e| e.to_string())?;
            line.clear();
            output.read_line(&mut line).map_err(|e| e.to_string())?;
            let a: serde_json::Value =
                serde_json::from_str(&line).map_err(|e| format!("not an answer: {line:?}: {e}"))?;
            if let Some(why) = a.get("declined") {
                answers.push(WorkerAnswer::Declined(why.to_string()));
                continue;
            }
            let mut take = |k: &str| -> Result<String, String> {
                let n = a
                    .get(k)
                    .and_then(serde_json::Value::as_u64)
                    .ok_or(k.to_string())?;
                let mut bytes = vec![0; n as usize];
                output.read_exact(&mut bytes).map_err(|e| e.to_string())?;
                Ok(String::from_utf8_lossy(&bytes).into_owned())
            };
            let stdout = take("stdout")?;
            let stderr = take("stderr")?;
            let exit = a
                .get("exit")
                .and_then(serde_json::Value::as_i64)
                .ok_or("exit")?;
            let peak = a
                .get("peak")
                .and_then(serde_json::Value::as_u64)
                .unwrap_or(0);
            answers.push(WorkerAnswer::Ran {
                exit,
                stdout,
                stderr,
                peak,
            });
        }
        Ok(())
    })();
    drop(input);
    let mut err = String::new();
    if let Some(mut e) = child.stderr.take() {
        let _ = e.read_to_string(&mut err);
    }
    let _ = child.wait();
    result.map_err(|e| format!("{e}\nthe worker's standard error:\n{err}"))?;
    Ok(answers)
}

/// `git <args>` in `dir`.
fn git(dir: &Path, args: &[&str]) -> Result<(), String> {
    let s = Command::new("git")
        .args(args)
        .current_dir(dir)
        .status()
        .map_err(|e| format!("git: {e}"))?;
    if s.success() {
        Ok(())
    } else {
        Err(format!("git {}: {s}", args.join(" ")))
    }
}

/// `System.Platform.target` of this machine's Lean, as a release archive's name has it.
fn lean_target() -> &'static str {
    match (std::env::consts::ARCH, std::env::consts::OS) {
        ("aarch64", "macos") => slean_base::lean_release::MAC_TARGET,
        ("x86_64", "macos") => "x86_64-apple-darwin",
        ("aarch64", "linux") => "aarch64-unknown-linux-gnu",
        ("x86_64", "windows") => "x86_64-w64-windows-gnu",
        _ => "x86_64-unknown-linux-gnu",
    }
}

/// Every file under `dir` and its bytes, by path relative to `dir` (empty when `dir` is missing).
fn tree_bytes(dir: &Path) -> std::collections::BTreeMap<String, Vec<u8>> {
    let mut out = std::collections::BTreeMap::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(d) = todo.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                todo.push(p);
            } else if let Ok(bytes) = std::fs::read(&p) {
                let rel = p.strip_prefix(dir).unwrap_or(&p).display().to_string();
                out.insert(rel, bytes);
            }
        }
    }
    out
}

/// `src`'s files copied under `dst`, directories recursively.
fn copy_tree(src: &Path, dst: &Path) -> Result<(), String> {
    std::fs::create_dir_all(dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    for e in std::fs::read_dir(src).map_err(|e| format!("{}: {e}", src.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let (s, d) = (e.path(), dst.join(e.file_name()));
        if s.is_dir() {
            copy_tree(&s, &d)?;
        } else {
            std::fs::copy(&s, &d).map_err(|e| format!("{}: {e}", s.display()))?;
        }
    }
    Ok(())
}

/// A mock Reservoir API on 127.0.0.1 (spec 031 FR11's check): each request's path answered with
/// its body (HTTP 200), any other with a 404 "Not Found" page, until the check ends; its URL.
fn mock_reservoir(routes: Vec<(String, String)>) -> Result<String, String> {
    use std::io::{Read, Write};
    let l = std::net::TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
    let port = l.local_addr().map_err(|e| e.to_string())?.port();
    slean_base::thread::spawn(move || {
        for stream in l.incoming() {
            let Ok(mut s) = stream else { continue };
            let mut req = Vec::new();
            let mut buf = [0u8; 4096];
            while !req.windows(4).any(|w| w == b"\r\n\r\n") {
                match s.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => req.extend_from_slice(&buf[..n]),
                }
            }
            let text = String::from_utf8_lossy(&req);
            let path = text.split_whitespace().nth(1).unwrap_or("");
            let (status, body) = match routes.iter().find(|(p, _)| p == path) {
                Some((_, b)) => ("200 OK", b.as_str()),
                None => ("404 Not Found", "Not Found"),
            };
            let resp = format!(
                "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = s.write_all(resp.as_bytes());
        }
    });
    Ok(format!("http://127.0.0.1:{port}/v1"))
}

/// A mock file server on 127.0.0.1 (spec 031 FR11's check): each request's path answered with its
/// bytes (HTTP 200), any other with a 404, until the check ends; its URL.
fn mock_files(routes: Vec<(String, Vec<u8>)>) -> Result<String, String> {
    use std::io::{Read, Write};
    let l = std::net::TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
    let port = l.local_addr().map_err(|e| e.to_string())?.port();
    slean_base::thread::spawn(move || {
        for stream in l.incoming() {
            let Ok(mut s) = stream else { continue };
            let mut req = Vec::new();
            let mut buf = [0u8; 4096];
            while !req.windows(4).any(|w| w == b"\r\n\r\n") {
                match s.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => req.extend_from_slice(&buf[..n]),
                }
            }
            let text = String::from_utf8_lossy(&req);
            let path = text.split_whitespace().nth(1).unwrap_or("").to_string();
            let (status, body): (&str, &[u8]) = match routes.iter().find(|(p, _)| *p == path) {
                Some((_, b)) => ("200 OK", b),
                None => ("404 Not Found", b"Not Found"),
            };
            let head = format!(
                "HTTP/1.1 {status}\r\nContent-Type: application/octet-stream\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                body.len()
            );
            let _ = s.write_all(head.as_bytes());
            let _ = s.write_all(body);
        }
    });
    Ok(format!("http://127.0.0.1:{port}"))
}

/// A build log compared without the order parallel jobs finish in: each monitor line's job number
/// (`[k/N]`) cut to `[*/N]`, the lines sorted.
fn unordered_jobs(log: &str) -> String {
    let mut lines: Vec<String> = log
        .lines()
        .map(|l| match (l.find('['), l.find('/'), l.find(']')) {
            (Some(a), Some(s), Some(b))
                if a < s && s < b && l[a + 1..s].bytes().all(|c| c.is_ascii_digit()) =>
            {
                format!("{}[*{}", &l[..a], &l[s..])
            }
            _ => l.to_string(),
        })
        .collect();
    lines.sort();
    lines.join("\n")
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    /// A directory's name stands for its path in what a program has said, whole paths first; on Windows with either letter of the drive and either stroke.
    #[test]
    fn a_name_stands_for_a_directory_as_programs_write_it() {
        let named = |s: &str, dir: &str| super::with_name(s, Path::new(dir), "<ws>");
        assert_eq!(
            named("at /no/w/M.lean, /no/x", "/no/w"),
            "at <ws>/M.lean, /no/x"
        );
        if cfg!(windows) {
            let said = r"D:\no\w\M.lean d:\no\w D:/no/w";
            assert_eq!(named(said, "d:/no/w"), r"<ws>\M.lean <ws> D:/no/w");
            let of = |s: &str| {
                super::as_slean_toolchain(s, Path::new(r"d:\no\lean"), Path::new(r"D:\no\slean"))
            };
            assert_eq!(
                of(r"D:\no\lean\bin d:\no\lean\lib"),
                r"D:\no\slean\bin d:\no\slean\lib"
            );
        }
    }

    /// spec 031 FR46: a provider's hash is compared by its order, so that two providers of one hash
    /// and two of different ones stay apart.
    #[test]
    fn provider_hashes_are_named_by_their_order() {
        let two = |a: &str, b: &str| format!("dep (hash: {a})\nother (hash: {b}) end");
        let (x, y) = ("761ccfdf84f3285a", "bd4adf8184d174a3");
        let by_order = |a: &str, b: &str| super::provider_hashes_by_order(&two(a, b));
        assert_eq!(by_order(x, y), two("#1", "#2"));
        assert_eq!(by_order(y, x), by_order(x, y));
        assert_eq!(by_order(x, x), two("#1", "#1"));
        assert_eq!(super::provider_hashes_by_order("(hash: 7)"), "(hash: 7)");
    }

    /// spec 031 FR128: every file of a cache slean wrote in is compared with those stock Lake leaves:
    /// slean's entries under Lake's names, any other as it is, and what is neither is refused.
    #[test]
    fn a_cache_s_files_are_all_accounted_for() {
        let file = |p: &str, b: &str| (p.to_string(), b.as_bytes().to_vec());
        let hash = "cache/outputs/w/8584b23504efce36";
        let lakes = file(&format!("{hash}.json"), "1");
        let artifact = file("cache/artifacts/0011223344556677.olean", "o");
        let own = file(&format!("{hash}.slean-0123456789abcdef.json"), "2");
        let read =
            |files: &[(String, Vec<u8>)]| super::lakes_entries(&[lakes.clone()], files.to_vec());
        // What slean reads for the input, and the rest as it is: an extra file shows.
        assert_eq!(
            read(&[lakes.clone(), artifact.clone(), own]),
            Ok(vec![artifact.clone(), file(&format!("{hash}.json"), "2")])
        );
        let extra = file("cache/left.tmp", "");
        assert_eq!(read(&[extra.clone()]), Ok(vec![extra]));
        for (path, text) in [
            (format!("{hash}.json"), "another"),
            (format!("{hash}.slean-0123456789abcdef.json.tmp"), "2"),
            (format!("{hash}.slean-12.json"), "2"),
            (
                "cache/outputs/w/left.slean-0123456789abcdef.json".into(),
                "2",
            ),
        ] {
            assert!(read(&[file(&path, text)]).is_err(), "{path}");
        }
    }

    /// spec 035 FR4 (DIFFERENCES.md, "No bundled C compiler on Linux and macOS"): stock Lake's
    /// output for a toolchain that bundles no C compiler reads as with the host's compiler and
    /// archiver: its bundled clang and llvm-ar named as the host's, that clang's own flags dropped
    /// from command lines, `repr` lists (wrapped) and JSON lists, `customCc` and an empty `LEAN_CC`
    /// as the host's; everything else as it was.
    /// Lake's count of its jobs is left out of what is compared, and nothing else.
    #[test]
    fn lakes_job_numbers_are_left_out() {
        let out = "✖ [2/5] Running Lib.B\nerror: [1/2] is not one\n- [x] B [3/4]\n✔ [4/5] Built A.B [1/2]";
        let cut = super::without_job_numbers((1, out.into(), "ℹ [1/3] c".into()));
        let want = "✖ Running Lib.B\nerror: [1/2] is not one\n- [x] B [3/4]\n✔ Built A.B [1/2]";
        assert_eq!(cut, (1, want.to_string(), "ℹ c".to_string()));
    }

    #[test]
    fn stock_lakes_bundled_compiler_reads_as_the_hosts() {
        let tc = Path::new("/t/tc");
        let f = |s: &str| super::with_hosts_c_toolchain(s, tc, "cc", "ar");
        assert_eq!(
            f(
                "LEAN_SYSROOT=/t/tc\nLEAN_AR=/t/tc/bin/llvm-ar\nLEAN_CC=\nLEAN_PATH=/t/tc/lib/lean\n"
            ),
            "LEAN_SYSROOT=/t/tc\nLEAN_AR=ar\nLEAN_CC=cc\nLEAN_PATH=/t/tc/lib/lean\n"
        );
        assert_eq!(
            f(
                "trace: .> /t/tc/bin/clang -c -o a.o a.c -I /t/tc/include -fPIC -Wno-unused-command-line-argument --sysroot /t/tc -nostdinc -isystem /t/tc/include/clang -O3 -DNDEBUG"
            ),
            "trace: .> cc -c -o a.o a.c -I /t/tc/include -fPIC -Wno-unused-command-line-argument -O3 -DNDEBUG"
        );
        assert_eq!(
            f(
                "  ar := FilePath.mk \"/t/tc/bin/llvm-ar\",\n  cc := FilePath.mk \"/t/tc/bin/clang\",\n  customCc := false,\n  ccFlags := #[\"-fPIC\",\n               \"-Wno-unused-command-line-argument\", \"--sysroot\",\n               \"/t/tc\", \"-nostdinc\", \"-isystem\",\n               \"/t/tc/include/clang\"],"
            ),
            "  ar := FilePath.mk \"ar\",\n  cc := FilePath.mk \"cc\",\n  customCc := true,\n  ccFlags := #[\"-fPIC\",\n               \"-Wno-unused-command-line-argument\"],"
        );
        assert_eq!(
            f(
                "{\"cc\":\"/t/tc/bin/clang\",\"customCc\":false,\"ccFlags\":[\"-fPIC\",\"--sysroot\",\"/t/tc\",\"-nostdinc\",\"-isystem\",\"/t/tc/include/clang\"]}"
            ),
            "{\"cc\":\"cc\",\"customCc\":true,\"ccFlags\":[\"-fPIC\"]}"
        );
        assert_eq!(
            f(
                "[\"--sysroot\", \"/t/tc\", \"-nostdinc\", \"-isystem\", \"/t/tc/include/clang\", \"-O3\"]"
            ),
            "[\"-O3\"]"
        );
        assert_eq!(
            f(
                "trace: .> LEAN_AR=/t/tc/bin/llvm-ar LEAN_CC= LAKE_CACHE_DIR=/c /t/tc/bin/lean a.lean"
            ),
            "trace: .> LEAN_AR=ar LEAN_CC=cc LAKE_CACHE_DIR=/c /t/tc/bin/lean a.lean"
        );
        assert_eq!(f("LEAN_CC="), "LEAN_CC=cc");
        // another sysroot, the flags in part, a set `LEAN_CC` or another variable's name, are kept
        let other =
            "cc --sysroot /other -nostdinc -isystem /t/tc/include/clang x.c --sysroot /t/tc";
        assert_eq!(f(other), other);
        let other = "LEAN_CC=gcc\nMY_LEAN_CC= x\n";
        assert_eq!(f(other), other);
    }
}
