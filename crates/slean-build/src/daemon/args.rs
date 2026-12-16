//! The `lean` command lines the resident daemon serves (spec 030 FR13): a check of one file with
//! options that only change elaboration and reporting. Everything else (writing `.olean`, `.ilean`
//! or C files, `--run`, `--stdin`, `--setup`, the incremental snapshot flags, limits that are
//! process globals, profiling, abbreviated or clustered options) runs cold, so the shell prints
//! its own messages for it.
//!
//! The options are read as Lean v4.36.0's shell reads them (`src/util/shell.cpp`, `getopt_long`
//! with argument permutation): an option may come before or after the file name, a required
//! argument is the rest of the word or the next word, `--` ends the options. The daemon replays
//! each option through the shell's own `lean_shell_options_process` (slean-meta-match's
//! `shell::process`), so it gets exactly the shell's `Options`.

/// One option as `getopt_long` hands it to the shell: its character and its argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShellOpt {
    pub opt: char,
    pub arg: Option<String>,
}

/// A command line the daemon serves.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CheckArgs {
    /// The options in command-line order.
    pub opts: Vec<ShellOpt>,
    /// The file, as given (relative to the client's working directory).
    pub file: String,
}

impl CheckArgs {
    /// What a file's snapshot depends on besides its text: every option but the reporting ones
    /// (`-J`, `-E`).
    pub fn options_key(&self) -> String {
        self.opts
            .iter()
            .filter(|o| !matches!(o.opt, 'J' | 'E'))
            .map(|o| format!("-{}{}\0", o.opt, o.arg.as_deref().unwrap_or("")))
            .collect()
    }
}

/// Long options the daemon serves: name, short character, whether it takes an argument.
const LONG: &[(&str, char, bool)] = &[
    ("json", 'J', false),
    ("quiet", 'q', false),
    ("error", 'E', true),
    ("root", 'R', true),
];

/// Short options the daemon serves (`g_opt_str`): character, whether it takes an argument.
const SHORT: &[(char, bool)] = &[('D', true), ('E', true), ('R', true), ('q', false)];

/// `-D` options that make the process write files or print totals accumulated over the process
/// (the profiler's cumulative times, `trace.profiler.output`), so they run cold.
fn cold_option(name: &str) -> bool {
    name == "profiler"
        || name.starts_with("profiler.")
        || name.starts_with("trace.profiler")
        // The snapshots the daemon keeps need the full command data (spec 030 FR16).
        || name == "internal.cmdlineSnapshots"
}

/// Reads `args` (the arguments after the program name) as the shell would, or says why the
/// daemon does not serve them.
pub fn parse(args: &[String]) -> Result<CheckArgs, String> {
    let mut opts = Vec::new();
    let mut files = Vec::new();
    let mut i = 0;
    let mut only_files = false;
    while i < args.len() {
        let a = &args[i];
        i += 1;
        if only_files || a == "-" || !a.starts_with('-') {
            files.push(a.clone());
            continue;
        }
        if a == "--" {
            only_files = true;
            continue;
        }
        if let Some(long) = a.strip_prefix("--") {
            let (name, inline) = match long.split_once('=') {
                Some((n, v)) => (n, Some(v.to_string())),
                None => (long, None),
            };
            let Some(&(_, opt, takes_arg)) = LONG.iter().find(|(n, _, _)| *n == name) else {
                return Err(format!("option --{name}"));
            };
            let arg = match (takes_arg, inline) {
                (false, None) => None,
                (false, Some(_)) => return Err(format!("argument to --{name}")),
                (true, Some(v)) => Some(v),
                (true, None) => match args.get(i) {
                    Some(v) => {
                        i += 1;
                        Some(v.clone())
                    }
                    None => return Err(format!("missing argument to --{name}")),
                },
            };
            opts.push(ShellOpt { opt, arg });
            continue;
        }
        let mut chars = a[1..].chars();
        let c = chars.next().expect("a word of at least two characters");
        let rest = chars.as_str();
        let Some(&(_, takes_arg)) = SHORT.iter().find(|(s, _)| *s == c) else {
            return Err(format!("option -{c}"));
        };
        let arg = if takes_arg {
            if !rest.is_empty() {
                Some(rest.to_string())
            } else {
                match args.get(i) {
                    Some(v) => {
                        i += 1;
                        Some(v.clone())
                    }
                    None => return Err(format!("missing argument to -{c}")),
                }
            }
        } else if rest.is_empty() {
            None
        } else {
            return Err(format!("clustered options -{}", &a[1..]));
        };
        opts.push(ShellOpt { opt: c, arg });
    }
    for o in &opts {
        if o.opt == 'D' {
            let arg = o.arg.as_deref().unwrap_or("");
            // The shell's own message for a malformed `-D` comes from a cold run.
            let Some((name, _)) = arg.split_once('=') else {
                return Err(format!("-D {arg}"));
            };
            if cold_option(name) {
                return Err(format!("-D {name}"));
            }
        }
    }
    match files.as_slice() {
        [f] if f != "-" => Ok(CheckArgs {
            opts,
            file: f.clone(),
        }),
        [_] => Err("input from stdin".into()),
        [] => Err("no input file".into()),
        _ => Err("more than one input file".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(args: &[&str]) -> Result<CheckArgs, String> {
        parse(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>())
    }

    fn opt(opt: char, arg: Option<&str>) -> ShellOpt {
        ShellOpt {
            opt,
            arg: arg.map(str::to_string),
        }
    }

    /// spec 030 FR13: the options a check takes, before and after the file, in either form.
    #[test]
    fn served_command_lines_read_as_the_shell_reads_them() {
        assert_eq!(
            p(&["Foo.lean"]),
            Ok(CheckArgs {
                opts: vec![],
                file: "Foo.lean".into()
            })
        );
        let a = p(&[
            "-Dpp.all=true",
            "Foo.lean",
            "-D",
            "maxHeartbeats=0",
            "--json",
            "--error=warning",
            "-E",
            "linter",
            "--root",
            "src",
            "-Rx",
            "-q",
        ])
        .unwrap();
        assert_eq!(a.file, "Foo.lean");
        assert_eq!(
            a.opts,
            vec![
                opt('D', Some("pp.all=true")),
                opt('D', Some("maxHeartbeats=0")),
                opt('J', None),
                opt('E', Some("warning")),
                opt('E', Some("linter")),
                opt('R', Some("src")),
                opt('R', Some("x")),
                opt('q', None),
            ]
        );
        // `--` ends the options: a file may start with `-`.
        assert_eq!(p(&["--", "-odd.lean"]).unwrap().file, "-odd.lean");
    }

    /// spec 030 FR13: everything else runs cold.
    #[test]
    fn other_command_lines_run_cold() {
        for args in [
            &["-o", "Foo.olean", "Foo.lean"][..],
            &["Foo.lean", "-i", "Foo.ilean"],
            &["-c", "Foo.c", "Foo.lean"],
            &["--run", "Foo.lean"],
            &["--stdin"],
            &["-"],
            &["--setup", "s.json", "Foo.lean"],
            &["--incr-save=x", "Foo.lean"],
            &["-j4", "Foo.lean"],
            &["-M", "100", "Foo.lean"],
            &["--profile", "Foo.lean"],
            &["-Dprofiler=true", "Foo.lean"],
            &["-Dtrace.profiler.output=p.json", "Foo.lean"],
            &["-Dinternal.cmdlineSnapshots=true", "Foo.lean"],
            &["-Dnoequals", "Foo.lean"],
            &["--js", "Foo.lean"],
            &["-qq", "Foo.lean"],
            &["--json=1", "Foo.lean"],
            &["A.lean", "B.lean"],
            &[],
            &["--version"],
            &["--server"],
            &["-D"],
        ] {
            assert!(p(args).is_err(), "{args:?} must run cold");
        }
    }
}
