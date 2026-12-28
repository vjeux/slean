//! `slean build`, `slean setup-file` and `slean serve`: slean's commands over its Lake (spec 031
//! FR84, DEC-1: slean-lake is the one Lake).

use slean_base::toolchain::Toolchain;
use std::path::{Path, PathBuf};

const USAGE: &str = "usage: slean build [<target>...] [options]

Builds Lake targets (libraries `Lib`, `pkg/Lib`, packages `@pkg`, modules `+Mod`) with slean's
`lake build`. Without targets, builds the root package's default targets.

options:
  -d, --dir <dir>   the workspace (default: the current directory)
  -j <n>            parallel jobs (default: the number of cores; `LEAN_NUM_THREADS`)
  -H, --rehash      rehash outputs instead of trusting `.hash` files
  --no-build        fail if anything is out of date
  -v, --verbose     Lake's verbose output
  -h, --help        this message";

/// How `lake` is given its workspace.
#[derive(Clone, Copy)]
enum Workspace {
    /// As its working directory: spec 031 FR106's plan cache serves `lake build` with target
    /// specs only (`-d` is an option), which `slean build` then is too.
    Cwd,
    /// As `-d dir`, the caller's own paths in `args` kept relative to its directory.
    Dir,
}

/// The command running `lake` (the toolchain's, slean-lake) for the workspace `dir` with `args`;
/// `jobs` caps its task pool (`LEAN_NUM_THREADS`).
fn lake_command(
    lake: &Path,
    dir: &Path,
    ws: Workspace,
    args: &[String],
    jobs: Option<usize>,
) -> std::process::Command {
    let mut cmd = std::process::Command::new(lake);
    match ws {
        Workspace::Cwd => cmd.current_dir(dir),
        Workspace::Dir => cmd.arg("-d").arg(dir),
    };
    cmd.args(args);
    if let Some(j) = jobs {
        cmd.env("LEAN_NUM_THREADS", j.to_string());
    }
    cmd
}

/// [`lake_command`] of the toolchain's `lake` run: its exit code.
fn run_lake(dir: &Path, ws: Workspace, args: &[String], jobs: Option<usize>) -> i32 {
    let lake = match Toolchain::loaded() {
        Ok(toolchain) => toolchain.program("lake"),
        Err(e) => return fail(&e),
    };
    let mut lakes = lake_command(&lake, dir, ws, args, jobs);
    match slean_base::thread::with_room(|| lakes.status()) {
        Ok(s) => slean_base::exit_code::of(&s),
        Err(e) => fail(&format!("{}: {e}", lake.display())),
    }
}

/// `slean build`: the targets built by slean's `lake build` (spec 031 FR84).
pub fn main(args: &[String]) -> i32 {
    let mut dir = PathBuf::from(".");
    let mut targets = Vec::new();
    let mut lake_args: Vec<String> = Vec::new();
    let mut jobs: Option<usize> = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return 0;
            }
            "-d" | "--dir" => match it.next() {
                Some(d) => dir = PathBuf::from(d),
                None => return usage_error("missing argument to --dir"),
            },
            "-j" => match it.next().and_then(|n| n.parse().ok()) {
                Some(n) => {
                    // (spec 010 FR58)
                    slean_base::concurrency::set_budget(n);
                    jobs = Some(n);
                }
                None => return usage_error("-j expects a number"),
            },
            "-H" | "--rehash" => lake_args.push("-H".into()),
            "--no-build" => lake_args.push("--no-build".into()),
            "-v" | "--verbose" => lake_args.push("-v".into()),
            s if s.starts_with('-') => return usage_error(&format!("unknown option '{s}'")),
            t => targets.push(t.to_string()),
        }
    }
    let mut build = vec!["build".to_string()];
    build.extend(lake_args);
    build.extend(targets);
    run_lake(&dir, Workspace::Cwd, &build, jobs)
}

fn usage_error(msg: &str) -> i32 {
    eprintln!("slean build: {msg}\n\n{USAGE}");
    2
}

fn fail(msg: &str) -> i32 {
    eprintln!("error: {msg}");
    1
}

/// `slean serve [--] [args]`: slean's `lake serve -- args` (spec 031 FR84), the Lean server in the
/// workspace's environment.
pub fn serve(args: &[String]) -> i32 {
    run_lake(Path::new("."), Workspace::Dir, &serve_args(args), None)
}

/// What `slean serve args` gives `lake`: all of them behind one `--`, which may be the first of them already. (Another
/// one is the server's, as behind `lake serve --`.)
fn serve_args(args: &[String]) -> Vec<String> {
    let given = match args {
        [first, rest @ ..] if first == "--" => rest,
        _ => args,
    };
    let mut lake = vec!["serve".to_string(), "--".to_string()];
    lake.extend(given.iter().cloned());
    lake
}

/// `slean setup-file <file> [-] [--no-build] [--no-cache]`: slean's `lake setup-file` (spec 031
/// FR84), the file's module setup on standard output; `-` reads its header from standard input.
pub fn setup_file(args: &[String]) -> i32 {
    let mut file = None;
    let mut header_from_stdin = false;
    let mut options: Vec<String> = Vec::new();
    for a in args {
        match a.as_str() {
            "-" => header_from_stdin = true,
            "--no-build" | "--no-cache" => options.push(a.clone()),
            f => file = Some(f.to_string()),
        }
    }
    let Some(file) = file else {
        eprintln!("usage: slean setup-file <file> [-] [--no-build] [--no-cache]");
        return 1;
    };
    let dir = PathBuf::from(".");
    let mut lake = vec!["setup-file".to_string()];
    lake.extend(options);
    lake.push(file);
    if header_from_stdin {
        let mut s = String::new();
        if let Err(e) = std::io::Read::read_to_string(&mut std::io::stdin(), &mut s) {
            return fail(&format!("reading the header from stdin: {e}"));
        }
        lake.push(s.trim().to_string());
    }
    run_lake(&dir, Workspace::Dir, &lake, None)
}

#[cfg(test)]
mod tests {
    use super::{Workspace, lake_command, serve_args};
    use std::path::Path;

    /// spec 031 FR84: `slean serve` hands the server's arguments on as `lake serve --` does, a later `--` among them.
    #[test]
    fn slean_serve_hands_every_argument_on() {
        let of = |line: &str| {
            let args: Vec<String> = line.split_whitespace().map(str::to_string).collect();
            serve_args(&args).join(" ")
        };
        assert_eq!(of(""), "serve --");
        assert_eq!(of("-Dx=y"), "serve -- -Dx=y");
        assert_eq!(of("-- -Dx=y"), "serve -- -Dx=y");
        assert_eq!(of("-- -Dx=y -- z --"), "serve -- -Dx=y -- z --");
    }

    /// spec 031 FR106: `slean build` runs `lake build` in the workspace's directory with its target
    /// specs only, the command line the plan cache serves (it declines any option, `-d` included);
    /// `slean setup-file` and `slean serve` keep `-d`, so that their file arguments stay relative to
    /// the caller's directory.
    #[test]
    fn slean_build_runs_a_lake_build_the_plan_cache_serves() {
        let args = ["build".to_string(), "Probe".to_string()];
        let build = lake_command(
            Path::new("lake"),
            Path::new("/w"),
            Workspace::Cwd,
            &args,
            None,
        );
        assert_eq!(build.get_current_dir(), Some(Path::new("/w")));
        assert_eq!(
            build.get_args().collect::<Vec<_>>(),
            ["build", "Probe"].map(std::ffi::OsStr::new)
        );
        let serve = lake_command(
            Path::new("lake"),
            Path::new("/w"),
            Workspace::Dir,
            &args,
            None,
        );
        assert_eq!(serve.get_current_dir(), None);
        assert_eq!(
            serve.get_args().collect::<Vec<_>>(),
            ["-d", "/w", "build", "Probe"].map(std::ffi::OsStr::new)
        );
    }
}
