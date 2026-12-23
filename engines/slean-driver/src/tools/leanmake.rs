//! `leanmake`, Lean's wrapper around `make` and its `lean.mk` (Lean's `src/bin/leanmake`, a shell
//! script, ported; spec 035 FR4): run in a directory with a `Makefile`, `make -I <bin>/../share/lean`,
//! so that the Makefile can `include lean.mk`; anywhere else `make -f <bin>/../share/lean/lean.mk`.
//! `<bin>` (the toolchain's `bin`) goes first on `PATH`, `$MAKE` (default `make`) is the make
//! program, and the arguments follow.

use std::ffi::OsString;
use std::path::{Path, PathBuf};

/// The command `leanmake` runs: its program, arguments and `PATH`.
#[derive(Debug, PartialEq)]
pub struct Plan {
    pub program: OsString,
    pub args: Vec<OsString>,
    pub path: OsString,
}

/// What `leanmake args` runs from the toolchain's `bin`, given whether the working directory has a
/// `Makefile`, `$MAKE` and `$PATH`.
pub fn plan(
    bin: &Path,
    has_makefile: bool,
    make: Option<OsString>,
    path: Option<OsString>,
    args: impl IntoIterator<Item = OsString>,
) -> Result<Plan, String> {
    let share = bin.join("..").join("share").join("lean");
    let mut argv: Vec<OsString> = if has_makefile {
        vec!["-I".into(), share.into_os_string()]
    } else {
        vec!["-f".into(), share.join("lean.mk").into_os_string()]
    };
    argv.extend(args);
    let dirs =
        std::iter::once(bin.to_path_buf()).chain(path.iter().flat_map(std::env::split_paths));
    let path = std::env::join_paths(dirs).map_err(|e| format!("leanmake: PATH: {e}"))?;
    Ok(Plan {
        program: make
            .filter(|m| !m.is_empty())
            .unwrap_or_else(|| "make".into()),
        args: argv,
        path,
    })
}

pub fn main() -> ! {
    let bin = std::env::current_exe()
        .ok()
        .and_then(|e| e.parent().map(Path::to_path_buf))
        .unwrap_or_else(|| PathBuf::from("."));
    let plan = match plan(
        &bin,
        Path::new("Makefile").is_file(),
        slean_base::env::MAKE.get(),
        slean_base::env::PATH.get(),
        std::env::args_os().skip(1),
    ) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    };
    let mut cmd = std::process::Command::new(&plan.program);
    cmd.args(&plan.args).env("PATH", &plan.path);
    run(cmd, &plan.program)
}

/// Runs `cmd` in place of this process, as the script's last command does.
#[cfg(unix)]
fn run(mut cmd: std::process::Command, program: &std::ffi::OsStr) -> ! {
    use std::os::unix::process::CommandExt;
    let e = cmd.exec();
    eprintln!("leanmake: {}: {e}", program.to_string_lossy());
    std::process::exit(127);
}

/// Runs `cmd` and exits with its status.
#[cfg(not(unix))]
fn run(mut cmd: std::process::Command, program: &std::ffi::OsStr) -> ! {
    match cmd.status() {
        Ok(s) => std::process::exit(s.code().unwrap_or(1)),
        Err(e) => {
            eprintln!("leanmake: {}: {e}", program.to_string_lossy());
            std::process::exit(127);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR4: `leanmake` runs `make` as Lean's script does: `-I` the toolchain's
    /// `share/lean` beside a `Makefile`, else `-f` its `lean.mk`, then the arguments, with the
    /// toolchain's `bin` first on `PATH` and `$MAKE` as the program when set.
    #[test]
    fn leanmake_runs_make_as_leans_script_does() {
        let bin = Path::new("/t/bin");
        let p = plan(
            bin,
            false,
            None,
            Some("/usr/bin".into()),
            ["PKG=Foo".into()],
        )
        .unwrap();
        assert_eq!(p.program, OsString::from("make"));
        assert_eq!(
            p.args,
            [
                OsString::from("-f"),
                Path::new("/t/bin/../share/lean/lean.mk").into(),
                OsString::from("PKG=Foo")
            ]
        );
        let dirs: Vec<PathBuf> = std::env::split_paths(&p.path).collect();
        assert_eq!(dirs, [PathBuf::from("/t/bin"), PathBuf::from("/usr/bin")]);
        let p = plan(bin, true, Some("gmake".into()), None, ["bin".into()]).unwrap();
        assert_eq!(p.program, OsString::from("gmake"));
        assert_eq!(
            p.args,
            [
                OsString::from("-I"),
                Path::new("/t/bin/../share/lean").into(),
                OsString::from("bin")
            ]
        );
        assert_eq!(
            plan(bin, true, Some("".into()), None, []).unwrap().program,
            OsString::from("make")
        );
    }
}
