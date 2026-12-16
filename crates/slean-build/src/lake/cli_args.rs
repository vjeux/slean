//! Lake's command line (`src/lake/Lake/CLI/Main.lean`, `Lake/Util/Cli.lean`) in Rust: the
//! option grammar and the dispatch, so that slean's `lake` can run a command natively when the
//! Rust path covers it and hand everything else to Lean's compiled Lake unchanged.

/// The options of `LakeOptions` that the native paths read; anything else makes the invocation
/// not native.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Options {
    pub root_dir: Option<String>,
    pub config_file: Option<String>,
    pub quiet: bool,
    pub verbose: bool,
    pub wants_help: bool,
    pub no_build: bool,
    pub rehash: bool,
    pub json: bool,
    /// `--ansi` (`Some(true)`), `--no-ansi` (`Some(false)`), else Lake's `AnsiMode.auto`.
    pub ansi: Option<bool>,
    /// spec 031 FR24: `failLv` (`--wfail` warning, `--iofail` info, `--fail-level`), as a log
    /// level's rank ([`level_rank`]); `None` for Lake's default, error.
    pub fail_level: Option<u8>,
    /// `outLv?` (`--log-level`), as a rank; `None` for the verbosity's (`Verbosity.minLogLv`).
    pub log_level: Option<u8>,
    /// `--allow-empty`: a bare `lake build` with no default targets builds nothing silently.
    pub allow_empty: bool,
    /// Options and their arguments the native paths do not handle (by their spelling).
    pub other: Vec<String>,
}

/// A parsed invocation: the command (if any), its remaining arguments, and the options.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Invocation {
    pub command: Option<String>,
    pub args: Vec<String>,
    pub opts: Options,
}

/// Why an invocation cannot be parsed natively: Lake's CLI error (`CliError.toString`), which the
/// native path reports as Lake does, or `None` for what only Lake handles.
#[derive(Debug, PartialEq, Eq)]
pub struct Unparsed(pub Option<String>);

impl Unparsed {
    fn cli(msg: String) -> Unparsed {
        Unparsed(Some(msg))
    }
}

/// What an option's argument is called in Lake's "missing … for …" error (`takeOptArg`).
fn opt_arg_name(opt: &str) -> &'static str {
    match opt {
        "-d"
        | "-f"
        | "-o"
        | "--dir"
        | "--file"
        | "--config"
        | "--from-export"
        | "--challenge-from-export"
        | "--solution-from-export" => "path",
        "-K" => "key-value pair",
        "--package" => "package name",
        "--service" => "service name",
        "--scope" => "cache scope",
        "--repo" => "GitHub repository",
        "--platform" => "cache platform",
        "--toolchain" => "cache toolchain",
        "--rev" => "Git revision",
        "--max-revs" => "number of revisions",
        "--log-level" | "--fail-level" => "log level",
        "--packages" => "package overrides file",
        "--linters" | "--lint-only" => "comma-separated linter spec",
        "--checks" => "comma-separated module names",
        "--only" => "minimize only this module",
        "--add-downstream" | "--add-public-downstream" => "module to add",
        _ => "argument",
    }
}

/// Whether a Lake option takes an argument (`takeOptArg`): its value follows it in
/// `Options::other`.
pub fn takes_arg(opt: &str) -> bool {
    opt.strip_prefix('-')
        .and_then(|s| s.chars().next())
        .is_some_and(|c| !opt.starts_with("--") && SHORT_WITH_ARG.contains(&c))
        || LONG_WITH_ARG.contains(&opt)
}

/// Whether Lake knows the option (`lakeShortOption`, `lakeLongOption`), spelled alone (`-q`,
/// `--json`).
pub fn known_option(opt: &str) -> bool {
    if opt.starts_with("--") {
        KNOWN_LONG.contains(&opt) || LONG_WITH_ARG.contains(&opt)
    } else {
        opt.len() == 2
            && opt.starts_with('-')
            && matches!(
                opt.as_bytes()[1],
                b'q' | b'v' | b'h' | b'H' | b'J' | b'd' | b'f' | b'o' | b'K' | b'R' | b'U'
            )
    }
}

/// The long options Lake knows (`lakeLongOption`); any other is Lake's "unknown long option".
const KNOWN_LONG: &[&str] = &[
    "--quiet",
    "--verbose",
    "--update",
    "--keep-toolchain",
    "--reconfigure",
    "--old",
    "--text",
    "--json",
    "--allow-empty",
    "--no-build",
    "--fail-fast",
    "--no-cache",
    "--try-cache",
    "--rehash",
    "--offline",
    "--wfail",
    "--iofail",
    "--no-overwrite",
    "--force-overwrite",
    "--force-download",
    "--download-arts",
    "--mappings-only",
    "--package",
    "--service",
    "--scope",
    "--repo",
    "--platform",
    "--toolchain",
    "--rev",
    "--max-revs",
    "--log-level",
    "--fail-level",
    "--ansi",
    "--no-ansi",
    "--packages",
    "--dir",
    "--file",
    "--help",
    "--builtin-lint",
    "--builtin-only",
    "--record-exceptions",
    "--code-quality",
    "--linters",
    "--lint-only",
    "--checks",
    "--raw",
    "--no-serve",
    "--force",
    "--keep-implied",
    "--keep-prefix",
    "--keep-public",
    "--add-public",
    "--gh-style",
    "--explain",
    "--trace",
    "--fix",
    "--only",
    "--add-downstream",
    "--add-public-downstream",
    "--config",
    "--from-export",
    "--challenge-from-export",
    "--solution-from-export",
    "--paranoid",
    "--inadvisably-no-sandbox",
];

/// The options that take an argument (`takeOptArg`), short and long.
pub const SHORT_WITH_ARG: &[char] = &['d', 'f', 'o', 'K'];
pub const LONG_WITH_ARG: &[&str] = &[
    "--dir",
    "--file",
    "--package",
    "--service",
    "--scope",
    "--repo",
    "--platform",
    "--toolchain",
    "--rev",
    "--max-revs",
    "--packages",
    "--linters",
    "--lint-only",
    "--checks",
    "--only",
    "--config",
    "--from-export",
    "--challenge-from-export",
    "--solution-from-export",
    "--add-downstream",
    "--add-public-downstream",
];

/// `LogLevel.ofString?` (case-insensitive: `trace`, `info` or `information`, `warning`, `error`)
/// as the level's rank: 0 to 3. `None` is Lake's "invalid log level" error, which Lake reports.
pub fn level_rank(s: &str) -> Option<u8> {
    match s.to_lowercase().as_str() {
        "trace" => Some(0),
        "info" | "information" => Some(1),
        "warning" => Some(2),
        "error" => Some(3),
        _ => None,
    }
}

/// Lake's test for an option: longer than one character and starting with `-` (`-` alone is an
/// argument).
fn is_option(arg: &str) -> bool {
    arg.chars().count() > 1 && arg.starts_with('-')
}

impl Invocation {
    /// `processLeadingOptions lakeOption`: options at the front of `args`, as Lake reads them
    /// (`-x`, `-x=arg`, `"-x arg"`, `-xyz` as several short options, `--long`, `--long=arg`,
    /// `"--long arg"`, `--` ending the options), empty arguments skipped.
    fn leading_options(&mut self, args: &mut Vec<String>) -> Result<(), Unparsed> {
        while let Some(arg) = args.first() {
            if arg.is_empty() {
                args.remove(0);
                continue;
            }
            if !is_option(arg) || self.option(args)? {
                return Ok(());
            }
        }
        Ok(())
    }

    /// `processLeadingOptions lakeOption` on the command's arguments: the options at their front
    /// (`lake script <cmd>` and `lake [script] run` read only those).
    pub fn process_leading_options(&mut self) -> Result<(), Unparsed> {
        let mut rest = std::mem::take(&mut self.args);
        let r = self.leading_options(&mut rest);
        self.args = rest;
        r
    }

    /// `processOptions lakeOption` (`collectArgs`), which most commands (`build`, `setup-file`,
    /// not `env` or `exe`) run on their arguments: every option among them, wherever it is, with
    /// empty arguments dropped; the rest stay the command's arguments, in order.
    pub fn process_options(&mut self) -> Result<(), Unparsed> {
        let mut rest = std::mem::take(&mut self.args);
        let mut positional = Vec::new();
        while let Some(arg) = rest.first() {
            if arg.is_empty() {
                rest.remove(0);
            } else if is_option(arg) {
                if self.option(&mut rest)? {
                    positional.append(&mut rest);
                }
            } else {
                positional.push(rest.remove(0));
            }
        }
        self.args = positional;
        Ok(())
    }

    /// Reads the option at the front of `args` and its argument; true when it was `--`, after
    /// which Lake reads no more options (the rest are `subArgs`).
    fn option(&mut self, args: &mut Vec<String>) -> Result<bool, Unparsed> {
        let arg = args.remove(0);
        if arg == "--" {
            self.opts.other.push(arg);
            return Ok(true);
        }
        if let Some(long) = arg.strip_prefix("--") {
            let (name, inline) = match long.split_once('=') {
                Some((n, v)) => (format!("--{n}"), Some(v.to_string())),
                None => match long.split_once(' ') {
                    Some((n, v)) => (format!("--{n}"), Some(v.to_string())),
                    None => (arg.clone(), None),
                },
            };
            if let Some(v) = inline {
                args.insert(0, v);
            }
            self.long(&name, args)?;
        } else {
            let chars: Vec<char> = arg.chars().collect();
            if chars.len() == 2 {
                self.short(chars[1], args)?;
            } else if chars[2] == '=' || chars[2] == ' ' {
                let v: String = chars[3..].iter().collect();
                let v = if chars[2] == ' ' {
                    v.trim_start().to_string()
                } else {
                    v
                };
                args.insert(0, v);
                self.short(chars[1], args)?;
            } else {
                // `-xarg` (`lakeOption`'s `longShort`: `shortOptionWithArg`): the rest is the next
                // argument, so `-Kkey=value` is `-K key=value` (and `-qv` is `-q` and an argument).
                let v: String = chars[2..].iter().collect();
                args.insert(0, v);
                self.short(chars[1], args)?;
            }
        }
        Ok(false)
    }

    /// `takeOptArg opt arg`: the option's argument, else Lake's "missing <arg> for <opt>".
    fn take_arg(args: &mut Vec<String>, opt: &str) -> Result<String, Unparsed> {
        if args.is_empty() {
            Err(Unparsed::cli(format!(
                "missing {} for {opt}",
                opt_arg_name(opt)
            )))
        } else {
            Ok(args.remove(0))
        }
    }

    fn short(&mut self, c: char, args: &mut Vec<String>) -> Result<(), Unparsed> {
        match c {
            // Lake's `verbosity`: the last of `-q` and `-v` wins.
            'q' => (self.opts.quiet, self.opts.verbose) = (true, false),
            'v' => (self.opts.quiet, self.opts.verbose) = (false, true),
            'h' => self.opts.wants_help = true,
            'H' => self.opts.rehash = true,
            'J' => self.opts.json = true,
            'd' => self.opts.root_dir = Some(Self::take_arg(args, "-d")?),
            'f' => self.opts.config_file = Some(Self::take_arg(args, "-f")?),
            'R' | 'U' => self.opts.other.push(format!("-{c}")),
            c if SHORT_WITH_ARG.contains(&c) => {
                let v = Self::take_arg(args, &format!("-{c}"))?;
                self.opts.other.push(format!("-{c}"));
                self.opts.other.push(v);
            }
            c => return Err(Unparsed::cli(format!("unknown short option '-{c}'"))),
        }
        Ok(())
    }

    fn long(&mut self, name: &str, args: &mut Vec<String>) -> Result<(), Unparsed> {
        match name {
            "--quiet" => (self.opts.quiet, self.opts.verbose) = (true, false),
            "--verbose" => (self.opts.quiet, self.opts.verbose) = (false, true),
            "--help" => self.opts.wants_help = true,
            "--no-build" => self.opts.no_build = true,
            "--rehash" => self.opts.rehash = true,
            "--json" => self.opts.json = true,
            "--text" => self.opts.json = false,
            "--ansi" => self.opts.ansi = Some(true),
            "--no-ansi" => self.opts.ansi = Some(false),
            "--allow-empty" => self.opts.allow_empty = true,
            "--wfail" => self.opts.fail_level = Some(2),
            "--iofail" => self.opts.fail_level = Some(1),
            "--fail-level" | "--log-level" => {
                // `takeOptArg'`: an argument `LogLevel.ofString?` does not read is Lake's
                // "invalid argument".
                let level = level_rank(&Self::take_arg(args, name)?).ok_or_else(|| {
                    Unparsed::cli(format!("invalid argument for {name}; expected log level"))
                })?;
                if name == "--fail-level" {
                    self.opts.fail_level = Some(level);
                } else {
                    self.opts.log_level = Some(level);
                }
            }
            "--dir" => self.opts.root_dir = Some(Self::take_arg(args, name)?),
            "--file" => self.opts.config_file = Some(Self::take_arg(args, name)?),
            n if LONG_WITH_ARG.contains(&n) => {
                let v = Self::take_arg(args, n)?;
                self.opts.other.push(n.to_string());
                self.opts.other.push(v);
            }
            n if KNOWN_LONG.contains(&n) => self.opts.other.push(n.to_string()),
            n => return Err(Unparsed::cli(format!("unknown long option '{n}'"))),
        }
        Ok(())
    }

    /// Parses `lake`'s arguments (without the program name) as `Lake.lake` does: leading options,
    /// the command, then leading options again, then the command's arguments.
    pub fn parse(args: &[String]) -> Result<Invocation, Unparsed> {
        let mut inv = Invocation::default();
        let mut rest: Vec<String> = args.to_vec();
        if rest.is_empty() || rest == ["--version"] {
            return Err(Unparsed(None));
        }
        inv.leading_options(&mut rest)?;
        if rest.is_empty() {
            return Ok(inv);
        }
        inv.command = Some(rest.remove(0));
        inv.leading_options(&mut rest)?;
        inv.args = rest;
        Ok(inv)
    }
}

/// The commands Lake knows (`lakeCli`), for telling a typo (Lake's own error) from a command.
pub const COMMANDS: &[&str] = &[
    "new",
    "init",
    "build",
    "check-build",
    "query",
    "query-kind",
    "update",
    "upgrade",
    "resolve-deps",
    "pack",
    "unpack",
    "upload",
    "cache",
    "setup-file",
    "test",
    "check-test",
    "lint",
    "check-lint",
    "clean",
    "shake",
    "comparator",
    "check",
    "script",
    "scripts",
    "run",
    "serve",
    "env",
    "exe",
    "exec",
    "samply",
    "lean",
    "translate-config",
    "reservoir-config",
    "version-tags",
    "self-check",
    "help",
];

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> Result<Invocation, Unparsed> {
        Invocation::parse(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>())
    }

    /// spec 031 FR9: options as Lake reads them, before and after the command.
    #[test]
    fn options_before_and_after_the_command() {
        let i = parse(&["-d", "dir", "build", "-v", "Foo", "Bar"]).unwrap();
        assert_eq!(i.command.as_deref(), Some("build"));
        assert_eq!(i.args, ["Foo", "Bar"]);
        assert_eq!(i.opts.root_dir.as_deref(), Some("dir"));
        assert!(i.opts.verbose);
        let i = parse(&["build", "--dir=x", "-f=lakefile.toml", "--no-build", "T"]).unwrap();
        assert_eq!(i.opts.root_dir.as_deref(), Some("x"));
        assert_eq!(i.opts.config_file.as_deref(), Some("lakefile.toml"));
        assert!(i.opts.no_build);
        assert_eq!(i.args, ["T"]);
        // Lake reads only leading options before running the command; most commands then read
        // every option among their arguments (`processOptions`), `env` and `exe` do not.
        let mut i = parse(&["build", "T", "-v", "", "U", "--no-build"]).unwrap();
        assert_eq!(i.args, ["T", "-v", "", "U", "--no-build"]);
        assert!(!i.opts.verbose);
        i.process_options().unwrap();
        assert_eq!(i.args, ["T", "U"]);
        assert!(i.opts.verbose && i.opts.no_build);
        let mut i = parse(&["setup-file", "F.lean", "-", "-q"]).unwrap();
        i.process_options().unwrap();
        assert_eq!(i.args, ["F.lean", "-"]);
        assert!(i.opts.quiet);
        let i = parse(&["", "build"]).unwrap();
        assert_eq!(i.command.as_deref(), Some("build"));
    }

    /// spec 031 FR4, FR45: the usage and version are not an invocation; unknown options, missing
    /// and invalid option arguments are Lake's CLI errors, with its messages.
    #[test]
    fn invocations_parse_as_lakes() {
        assert_eq!(parse(&[]), Err(Unparsed(None)));
        assert_eq!(parse(&["--version"]), Err(Unparsed(None)));
        // spec 031 FR45: Lake's CLI errors, as `CliError.toString` gives them.
        assert_eq!(
            parse(&["-Z"]),
            Err(Unparsed(Some("unknown short option '-Z'".into())))
        );
        assert_eq!(
            parse(&["build", "-d"]),
            Err(Unparsed(Some("missing path for -d".into())))
        );
        assert_eq!(
            parse(&["build", "--bogus"]),
            Err(Unparsed(Some("unknown long option '--bogus'".into())))
        );
        assert_eq!(
            parse(&["build", "--log-level=loud"]),
            Err(Unparsed(Some(
                "invalid argument for --log-level; expected log level".into()
            )))
        );
        let i = parse(&["build", "--log-level", "info"]).unwrap();
        assert_eq!(i.opts.log_level, Some(1));
        assert!(i.opts.other.is_empty());
    }

    /// spec 031 FR23: `--ansi` and `--no-ansi` force Lake's ANSI mode (else `AnsiMode.auto`).
    #[test]
    fn ansi_options_force_the_mode() {
        let mode = |args: &[&str]| {
            let mut i = parse(args).unwrap();
            i.process_options().unwrap();
            assert!(i.opts.other.is_empty(), "{:?}", i.opts.other);
            i.opts.ansi
        };
        assert_eq!(mode(&["build"]), None);
        assert_eq!(mode(&["build", "--ansi"]), Some(true));
        assert_eq!(mode(&["build", "--ansi", "--no-ansi"]), Some(false));
    }

    /// spec 031 FR24: `--wfail`, `--iofail` and `--fail-level` set the level that fails a job,
    /// `--log-level` the level shown; an unknown level is Lake's error to report.
    #[test]
    fn log_levels_parse_as_lakes() {
        let lv = |args: &[&str]| {
            let mut i = parse(args).unwrap();
            i.process_options().unwrap();
            assert!(i.opts.other.is_empty(), "{:?}", i.opts.other);
            (i.opts.fail_level, i.opts.log_level)
        };
        assert_eq!(lv(&["build"]), (None, None));
        assert_eq!(lv(&["build", "--wfail"]), (Some(2), None));
        assert_eq!(lv(&["build", "--iofail"]), (Some(1), None));
        assert_eq!(lv(&["build", "--fail-level=TRACE"]), (Some(0), None));
        assert_eq!(
            lv(&["build", "--log-level", "Information"]),
            (None, Some(1))
        );
        let bad = parse(&["build", "--fail-level=loud"]).and_then(|mut i| i.process_options());
        assert_eq!(
            bad,
            Err(Unparsed(Some(
                "invalid argument for --fail-level; expected log level".into()
            )))
        );
    }

    /// spec 031 FR1: `-xarg` is `-x arg`, as Lake's `shortOptionWithArg` reads it: `-Kkey=value`.
    #[test]
    fn short_options_take_the_rest_as_their_argument() {
        let mut i = parse(&["build", "-Kflag=1", "-R"]).unwrap();
        i.process_options().unwrap();
        assert_eq!(i.opts.other, ["-K", "flag=1", "-R"]);
        let mut j = parse(&["build", "-qv"]).unwrap();
        j.process_options().unwrap();
        assert!(j.opts.quiet);
        assert_eq!(j.args, ["v"]);
    }
}
