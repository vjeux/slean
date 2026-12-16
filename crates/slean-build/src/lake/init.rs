//! Port of Lake's `lake new` and `lake init` (`src/lake/Lake/CLI/Init.lean` and `Lake.CLI.Main`'s
//! `lake.new`/`lake.init` and their template specs; Copyright Microsoft Corporation, Apache 2.0,
//! authors Gabriel Ebner, Sebastian Ullrich, Mac Malone), natively in Rust (spec 031 FR33): the
//! same files, messages, streams and exit codes as Lake's.
//!
//! A math template pins Mathlib in the new package's manifest with Lake's `updateManifest` unless
//! `--offline`: the native `lake update` (FR34; spec 031 FR53: Mathlib's Reservoir requirement),
//! inside Lean's `main` for a `lakefile.lean`.

use super::cli_args::Invocation;
use super::config::legal_or_simple_name;
use super::hash::{Name, NamePart};
use super::native::Delegated;
use std::path::{Path, PathBuf};

/// `InitTemplate`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Template {
    Std,
    Exe,
    Lib,
    MathLax,
    Math,
}

/// `ConfigLang`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lang {
    Lean,
    Toml,
}

impl Template {
    /// `InitTemplate.ofString?`.
    fn of_string(s: &str) -> Option<Template> {
        match s {
            "std" => Some(Template::Std),
            "exe" => Some(Template::Exe),
            "lib" => Some(Template::Lib),
            "math-lax" => Some(Template::MathLax),
            "math" => Some(Template::Math),
            _ => None,
        }
    }

    fn is_math(self) -> bool {
        matches!(self, Template::MathLax | Template::Math)
    }
}

impl Lang {
    /// `ConfigLang.ofString?`.
    fn of_string(s: &str) -> Option<Lang> {
        match s {
            "lean" => Some(Lang::Lean),
            "toml" => Some(Lang::Toml),
            _ => None,
        }
    }

    /// `ConfigLang.fileExtension`.
    fn extension(self) -> &'static str {
        match self {
            Lang::Lean => "lean",
            Lang::Toml => "toml",
        }
    }
}

/// `parseTemplateLangSpec`: `template[.language]`, each part case-insensitive and defaulting to
/// `std` and `toml` when empty; three parts or more are both defaults (as Lake has it). `Err` is a
/// `CliError`'s message.
fn template_lang(spec: &str) -> Result<(Template, Lang), String> {
    let template = |s: &str| {
        if s.is_empty() {
            Ok(Template::Std)
        } else {
            Template::of_string(&s.to_ascii_lowercase())
                .ok_or_else(|| format!("unknown package template `{s}`"))
        }
    };
    let lang = |s: &str| {
        if s.is_empty() {
            Ok(Lang::Toml)
        } else {
            Lang::of_string(&s.to_ascii_lowercase())
                .ok_or_else(|| format!("unknown configuration language `{s}`"))
        }
    };
    let parts: Vec<&str> = spec.split('.').collect();
    match parts.as_slice() {
        [t, l] => Ok((template(t)?, lang(l)?)),
        [t] => Ok((template(t)?, Lang::Toml)),
        _ => Ok((Template::Std, Lang::Toml)),
    }
}

/// Lean's `String.quote` (`repr`): the string in double quotes with `Char.quoteCore`'s escapes.
fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            c if (c as u32) <= 31 || c == '\x7f' => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `escapeName!`: every component in `«»`.
fn escape_name(n: &Name) -> String {
    n.0.iter()
        .map(|p| match p {
            NamePart::Str(s) => format!("«{s}»"),
            NamePart::Num(k) => format!("«{k}»"),
        })
        .collect::<Vec<_>>()
        .join(".")
}

/// `Name.toString (escape := false)`.
fn name_plain(n: &Name) -> String {
    n.0.iter()
        .map(|p| match p {
            NamePart::Str(s) => s.clone(),
            NamePart::Num(k) => k.to_string(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

/// `dotlessName`: the unescaped name with its dots as dashes.
fn dotless_name(n: &Name) -> String {
    name_plain(n).replace('.', "-")
}

/// `String.capitalize`: the first character in upper case (`Char.toUpper`, ASCII only).
fn capitalize(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) => c.to_ascii_uppercase().to_string() + chars.as_str(),
        None => String::new(),
    }
}

/// `toUpperCamelCase`: each string component's `_`/`-` parts capitalized and joined.
fn upper_camel_case(n: &Name) -> Name {
    Name(
        n.0.iter()
            .map(|p| match p {
                NamePart::Str(s) => {
                    NamePart::Str(s.split(['_', '-']).map(capitalize).collect::<String>())
                }
                NamePart::Num(k) => NamePart::Num(*k),
            })
            .collect(),
    )
}

/// The release version (`StdVer.toString`) of a toolchain name that `ToolchainVer.ofString`
/// reads as a release: `v<version>` with no origin or Lean's own.
fn release_version(toolchain: &str) -> Option<String> {
    let (origin, tag) = match toolchain.find(':') {
        Some(i) => (&toolchain[..i], &toolchain[i + 1..]),
        None => ("", toolchain),
    };
    let ver = tag.strip_prefix('v')?;
    if !(origin.is_empty() || origin == "leanprover/lean4") {
        return None;
    }
    super::toml::decode::parse_std_ver(ver).ok()?;
    // `StdVer.toString`: the numerals as numbers (`_` separators dropped), then any suffix.
    let (core, suffix) = match ver.find('-') {
        Some(i) => (&ver[..i], &ver[i..]),
        None => (ver, ""),
    };
    let nums: Vec<String> = core
        .split('.')
        .map(|c| {
            let digits: String = c.chars().filter(|d| *d != '_').collect();
            digits
                .parse::<u128>()
                .map_or(digits.clone(), |n| n.to_string())
        })
        .collect();
    Some(format!("{}{suffix}", nums.join(".")))
}

/// `InitTemplate.configFileContents`.
fn config_file_contents(
    tmp: Template,
    lang: Lang,
    pkg_name: &Name,
    root: &Name,
    lean_ver: Option<&str>,
) -> String {
    let pkg = dotless_name(pkg_name);
    let math_rev = lean_ver.map_or_else(|| "master".to_string(), |v| format!("v{v}"));
    let (qpkg, qexe) = (quote(&pkg), quote(&pkg.to_ascii_lowercase()));
    let root_lean = escape_name(root);
    let root_str = root.to_string();
    let qroot = quote(&root_str);
    let qrev = quote(&math_rev);
    match (tmp, lang) {
        (Template::Std, Lang::Lean) => format!(
            "import Lake\nopen Lake DSL\n\npackage {qpkg} where\n  version := v!\"0.1.0\"\n\nlean_lib {root_lean} where\n  -- add library configuration options here\n\n@[default_target]\nlean_exe {qexe} where\n  root := `Main\n"
        ),
        (Template::Std, Lang::Toml) => format!(
            "name = {qpkg}\nversion = \"0.1.0\"\ndefaultTargets = [{qexe}]\n\n[[lean_lib]]\nname = {qroot}\n\n[[lean_exe]]\nname = {qexe}\nroot = \"Main\"\n"
        ),
        (Template::Lib, Lang::Lean) => format!(
            "import Lake\nopen Lake DSL\n\npackage {qpkg} where\n  version := v!\"0.1.0\"\n\n@[default_target]\nlean_lib {root_lean} where\n  -- add library configuration options here\n"
        ),
        (Template::Lib, Lang::Toml) => format!(
            "name = {qpkg}\nversion = \"0.1.0\"\ndefaultTargets = [{qroot}]\n\n[[lean_lib]]\nname = {qroot}\n"
        ),
        (Template::Exe, Lang::Lean) => format!(
            "import Lake\nopen Lake DSL\n\npackage {qpkg} where\n  version := v!\"0.1.0\"\n\n@[default_target]\nlean_exe {qexe} where\n  root := `Main\n"
        ),
        (Template::Exe, Lang::Toml) => format!(
            "name = {qpkg}\nversion = \"0.1.0\"\ndefaultTargets = [{qexe}]\n\n[[lean_exe]]\nname = {qexe}\nroot = \"Main\"\n"
        ),
        (Template::MathLax, Lang::Lean) => format!(
            "import Lake\nopen Lake DSL\n\npackage {qpkg} where\n  version := v!\"0.1.0\"\n  keywords := #[\"math\"]\n  leanOptions := #[\n    ⟨`pp.unicode.fun, true⟩ -- pretty-prints `fun a ↦ b`\n  ]\n\nrequire \"leanprover-community\" / \"mathlib\" @ git {qrev}\n\n@[default_target]\nlean_lib {root_lean} where\n  -- add any library configuration options here\n"
        ),
        (Template::MathLax, Lang::Toml) => format!(
            "name = {qpkg}\nversion = \"0.1.0\"\nkeywords = [\"math\"]\ndefaultTargets = [{qroot}]\n\n[leanOptions]\npp.unicode.fun = true # pretty-prints `fun a ↦ b`\n\n[[require]]\nname = \"mathlib\"\nscope = \"leanprover-community\"\nrev = {qrev}\n\n[[lean_lib]]\nname = {qroot}\n"
        ),
        (Template::Math, Lang::Lean) => format!(
            "import Lake\nopen Lake DSL\n\npackage {qpkg} where\n  version := v!\"0.1.0\"\n  keywords := #[\"math\"]\n  leanOptions := #[\n    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`\n    ⟨`relaxedAutoImplicit, false⟩,\n    ⟨`maxSynthPendingDepth, .ofNat 3⟩,\n    ⟨`weak.linter.mathlibStandardSet, true⟩,\n  ]\n\nrequire \"leanprover-community\" / \"mathlib\" @ git {qrev}\n\n@[default_target]\nlean_lib {root_lean} where\n  -- add any library configuration options here\n"
        ),
        (Template::Math, Lang::Toml) => format!(
            "name = {qpkg}\nversion = \"0.1.0\"\nkeywords = [\"math\"]\ndefaultTargets = [{qroot}]\n\n[leanOptions]\npp.unicode.fun = true # pretty-prints `fun a ↦ b`\nrelaxedAutoImplicit = false\nweak.linter.mathlibStandardSet = true\nmaxSynthPendingDepth = 3\n\n[[require]]\nname = \"mathlib\"\nscope = \"leanprover-community\"\nrev = {qrev}\n\n[[lean_lib]]\nname = {qroot}\n"
        ),
    }
}

const BASIC_FILE_CONTENTS: &str = "def hello := \"world\"\n";

const EXE_FILE_CONTENTS: &str = "def main : IO Unit :=\n  IO.println s!\"Hello, world!\"\n";

const LEAN_ACTION_WORKFLOW: &str = "name: Lean Action CI\n\non:\n  push:\n  pull_request:\n  workflow_dispatch:\n\njobs:\n  build:\n    runs-on: ubuntu-latest\n\n    steps:\n      - uses: actions/checkout@v7\n      - uses: leanprover/lean-action@v1\n";

const MATH_BUILD_ACTION_WORKFLOW: &str = "name: Lean Action CI\n\non:\n  push:\n  pull_request:\n  workflow_dispatch:\n\n# Sets permissions of the GITHUB_TOKEN to allow deployment to GitHub Pages\npermissions:\n  contents: read # Read access to repository contents\n  pages: write # Write access to GitHub Pages\n  id-token: write # Write access to ID tokens\n\njobs:\n  build:\n    runs-on: ubuntu-latest\n\n    steps:\n      - uses: actions/checkout@v7\n      - uses: leanprover/lean-action@v1\n      - uses: leanprover-community/docgen-action@v1\n";

const MATH_UPDATE_ACTION_WORKFLOW: &str = "name: Update Dependencies\n\non:\n  # schedule:             # Sets a schedule to trigger the workflow\n  #   - cron: \"0 8 * * *\" # Every day at 08:00 AM UTC (see https://docs.github.com/en/actions/writing-workflows/choosing-when-your-workflow-runs/events-that-trigger-workflows#schedule)\n  workflow_dispatch:    # Allows the workflow to be triggered manually via the GitHub interface\n\njobs:\n  check-for-updates: # Determines which updates to apply.\n    runs-on: ubuntu-latest\n    outputs:\n      is-update-available: ${{ steps.check-for-updates.outputs.is-update-available }}\n      new-tags: ${{ steps.check-for-updates.outputs.new-tags }}\n    steps:\n      - name: Run the action\n        id: check-for-updates\n        uses: leanprover-community/mathlib-update-action@v1\n        # START CONFIGURATION BLOCK 1\n        # END CONFIGURATION BLOCK 1\n  do-update: # Runs the upgrade, tests it, and makes a PR/issue/commit.\n    runs-on: ubuntu-latest\n    permissions:\n      contents: write      # Grants permission to push changes to the repository\n      issues: write        # Grants permission to create or update issues\n      pull-requests: write # Grants permission to create or update pull requests\n    needs: check-for-updates\n    if: ${{ needs.check-for-updates.outputs.is-update-available == 'true' }}\n    strategy: # Runs for each update discovered by the `check-for-updates` job.\n      max-parallel: 1 # Ensures that the PRs/issues are created in order.\n      matrix:\n        tag: ${{ fromJSON(needs.check-for-updates.outputs.new-tags) }}\n    steps:\n      - name: Run the action\n        id: update-the-repo\n        uses: leanprover-community/mathlib-update-action/do-update@v1\n        with:\n          tag: ${{ matrix.tag }}\n          # START CONFIGURATION BLOCK 2\n          on_update_succeeds: pr # Create a pull request if the update succeeds\n          on_update_fails: issue # Create an issue if the update fails\n          # END CONFIGURATION BLOCK 2\n";

const CREATE_RELEASE_ACTION_WORKFLOW: &str = "name: Create Release\n\non:\n  push:\n    branches:\n      - 'main'\n      - 'master'\n    paths:\n      - 'lean-toolchain'\n\njobs:\n  lean-release-tag:\n    name: Add Lean release tag\n    runs-on: ubuntu-latest\n    permissions:\n      contents: write\n    steps:\n    - name: lean-release-tag action\n      uses: leanprover-community/lean-release-tag@v1\n      with:\n        do-release: true\n        GITHUB_TOKEN: ${{ secrets.GITHUB_TOKEN }}\n";

fn readme_contents(pkg: &str, math: bool) -> String {
    if math {
        format!(
            "# {pkg}\n\n## GitHub configuration\n\nTo set up your new GitHub repository, follow these steps:\n\n* Under your repository name, click **Settings**.\n* In the **Actions** section of the sidebar, click \"General\".\n* Check the box **Allow GitHub Actions to create and approve pull requests**.\n* Click the **Pages** section of the settings sidebar.\n* In the **Source** dropdown menu, select \"GitHub Actions\".\n\nAfter following the steps above, you can remove this section from the README file.\n"
        )
    } else {
        format!("# {pkg}")
    }
}

/// Lake's `LoggerIO` on standard error at the command's out level (`-q`, `-v`, `--log-level`),
/// with ANSI colors per `--ansi`/`--no-ansi` or a terminal (`LogEntry.toString`).
pub(super) struct Logger {
    out_rank: u8,
    ansi: bool,
}

impl Logger {
    pub(super) fn new(inv: &Invocation) -> Logger {
        use std::io::IsTerminal;
        Logger {
            out_rank: inv.opts.log_level.unwrap_or(if inv.opts.verbose {
                0
            } else if inv.opts.quiet {
                2
            } else {
                1
            }),
            ansi: inv
                .opts
                .ansi
                .unwrap_or_else(|| std::io::stderr().is_terminal()),
        }
    }

    /// The out level's rank (0 trace to 3 error).
    pub(super) fn out_rank(&self) -> u8 {
        self.out_rank
    }

    /// Lake's `AnsiMode` for a loader that logs as this logger does: 1 (on) or 2 (off).
    pub(super) fn ansi_mode(&self) -> u8 {
        if self.ansi { 1 } else { 2 }
    }

    pub(super) fn log(&self, rank: u8, msg: &str) {
        if rank < self.out_rank {
            return;
        }
        let (level, color) = match rank {
            0 => ("trace", "34"),
            1 => ("info", "34"),
            2 => ("warning", "33"),
            _ => ("error", "31"),
        };
        if self.ansi {
            eprintln!("{} {msg}", super::ansi::chalk(color, &format!("{level}:")));
        } else {
            eprintln!("{level}: {msg}");
        }
    }

    fn verbose(&self, msg: &str) {
        self.log(0, msg)
    }

    fn warning(&self, msg: &str) {
        self.log(2, msg)
    }

    /// `error msg`: logged, then the command fails (exit 1).
    pub(super) fn error(&self, msg: &str) -> i32 {
        self.log(3, msg);
        1
    }
}

/// `lake new` (`new`) or `lake init`, natively: the exit code, or why it goes to Lake.
pub(super) fn run(inv: &mut Invocation, new: bool) -> Result<i32, Delegated> {
    inv.process_options()?;
    // `--offline`; Lake ignores every other option for `new` and `init`.
    let mut offline = false;
    let mut other = inv.opts.other.iter();
    while let Some(o) = other.next() {
        match o.as_str() {
            "--offline" => offline = true,
            o if super::cli_args::takes_arg(o) => {
                other.next();
            }
            _ => {}
        }
    }
    let log = Logger::new(inv);
    // As Lake processes `-U`: its deprecation.
    if inv.opts.other.iter().any(|o| o == "-U") {
        log.warning("the '-U' shorthand for '--update' is deprecated");
    }
    // The CLI's arguments: `takeArg "package name"` (`new`) or `takeArgD "."` (`init`), the
    // template spec, then nothing else (`noArgsRem`).
    let mut args = inv.args.clone().into_iter();
    let name = match (args.next(), new) {
        (Some(n), _) => n,
        (None, true) => return Ok(log.error("missing package name")),
        (None, false) => ".".to_string(),
    };
    let (tmp, lang) = match template_lang(&args.next().unwrap_or_default()) {
        Ok(tl) => tl,
        Err(e) => return Ok(log.error(&e)),
    };
    let rest: Vec<String> = args.collect();
    if !rest.is_empty() {
        return Ok(log.error(&format!("unexpected arguments: {}", rest.join(" "))));
    }
    // spec 031 FR53: a math template's update (`updateManifest`, the toolchain kept) runs natively,
    // inside Lean's `main` as the native `lake update` does (its dependencies' `lakefile.lean`s and
    // post-update hooks are run in process).
    if tmp.is_math() && !offline && super::offer::loader().is_none() {
        return Err(super::native::Delegated::in_lean());
    }
    let cwd = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    let name = if !new && name == "." {
        let path = match std::fs::canonicalize(&cwd) {
            Ok(p) => p,
            Err(e) => return Ok(log.error(&io_error(&e))),
        };
        match path.file_name() {
            Some(d) => d.to_string_lossy().into_owned(),
            None => {
                return Ok(log.error(&format!(
                    "illegal package name: could not derive one from '{}'",
                    path.display()
                )));
            }
        }
    } else {
        name
    };
    let name = name
        .trim_matches(|c: char| c.is_ascii_whitespace())
        .to_string();
    // `validatePkgName`.
    if name.is_empty() || name.chars().all(|c| c == '.') || name.contains(['/', '\\']) {
        return Ok(log.error(&format!("illegal package name '{name}'")));
    }
    if ["init", "lean", "lake", "main"].contains(&name.to_ascii_lowercase().as_str()) {
        return Ok(log.error("reserved package name"));
    }
    let pkg_name = legal_or_simple_name(&name);
    let dir = if new {
        join(&cwd, dotless_name(&pkg_name))
    } else {
        cwd
    };
    if let Err(e) = std::fs::create_dir_all(&dir) {
        return Ok(log.error(&io_error(&e)));
    }
    Ok(match init_pkg(&dir, &pkg_name, tmp, lang, &log) {
        Ok(()) if tmp.is_math() && !offline => update_new_package(inv, &dir, &log),
        Ok(()) => 0,
        Err(e) => log.error(&e),
    })
}

/// spec 031 FR53: `initPkg`'s last step for a math template (`updateManifest {lakeEnv, wsDir :=
/// dir, updateToolchain := false}`): the new package's dependencies resolved and its manifest
/// written by the native `lake update` (its post-update hooks run on the same command line),
/// logged as the `init` command's options say.
fn update_new_package(inv: &Invocation, dir: &Path, log: &Logger) -> i32 {
    let dir = dir.display().to_string();
    let mut up = inv.clone();
    up.command = Some("update".into());
    up.args.clear();
    up.opts.root_dir = Some(dir.clone());
    up.opts.config_file = None;
    up.opts.other = vec!["--keep-toolchain".into()];
    let args: Vec<String> = ["-d", dir.as_str(), "update", "--keep-toolchain"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    match super::update::run(&mut up, &args, false) {
        Ok(code) => code,
        Err(d) => log.error(&format!("could not update the new package: {}", d.why())),
    }
}

/// An IO error as Lake's `IO.Error.toString` shows it (best effort: the OS's message).
fn io_error(e: &std::io::Error) -> String {
    e.to_string()
}

/// `base / sub` as Lake's paths show it: under `.` (the default root directory), `sub` alone
/// (`hello/.github/…`, `.github/…` for `lake init`), as Lake prints them.
fn join(base: &Path, sub: impl AsRef<Path>) -> PathBuf {
    if base == Path::new(".") {
        sub.as_ref().to_path_buf()
    } else {
        base.join(sub)
    }
}

/// `GitRepo.quietInit` (`proc … (quiet := true)`): the command logged at trace level
/// (`mkCmdLog`), its output at trace level on success; on failure its output at info level and
/// Lake's error, which the caller turns into a warning.
fn git_init(dir: &Path, log: &Logger) -> bool {
    log.verbose(&format!("{}> git init -q", dir.display()));
    match std::process::Command::new("git")
        .args(["init", "-q"])
        .current_dir(dir)
        .output()
    {
        Ok(out) => {
            let rank = if out.status.success() { 0 } else { 1 };
            for (what, bytes) in [("stdout", &out.stdout), ("stderr", &out.stderr)] {
                let text = String::from_utf8_lossy(bytes);
                if !text.is_empty() {
                    log.log(
                        rank,
                        &format!(
                            "{what}:\n{}",
                            text.trim_matches(|c: char| c.is_ascii_whitespace())
                        ),
                    );
                }
            }
            if out.status.success() {
                true
            } else {
                log.log(
                    3,
                    &format!(
                        "external command 'git' exited with code {}",
                        out.status.code().unwrap_or(1)
                    ),
                );
                false
            }
        }
        Err(e) => {
            log.log(3, &format!("failed to execute 'git': {}", io_error(&e)));
            false
        }
    }
}

/// `initPkg`: the package's files in `dir`.
fn init_pkg(
    dir: &Path,
    name: &Name,
    tmp: Template,
    lang: Lang,
    log: &Logger,
) -> Result<(), String> {
    let io = |e: std::io::Error| io_error(&e);
    let config_file = join(dir, format!("lakefile.{}", lang.extension()));
    if config_file.exists() {
        return Err("package already initialized".into());
    }
    create_lean_action_workflow(dir, tmp, log).map_err(io)?;
    // The root: the name itself for an executable or when its module exists, else its upper camel
    // case, written as an example library unless that module exists.
    let mod_file = |n: &Name| join(dir, n.to_rel_path("lean"));
    let (root, root_file) = if tmp == Template::Exe || mod_file(name).exists() {
        (name.clone(), None)
    } else {
        let root = upper_camel_case(name);
        let file = mod_file(&root);
        if file.exists() {
            (root, None)
        } else {
            (root, Some(file))
        }
    };
    let toolchain =
        std::env::var("ELAN_TOOLCHAIN").unwrap_or_else(|_| super::native::lean_toolchain());
    let lean_ver = release_version(&toolchain);
    std::fs::write(
        &config_file,
        config_file_contents(tmp, lang, name, &root, lean_ver.as_deref()),
    )
    .map_err(io)?;
    if let Some(root_file) = root_file {
        let lib_dir = root_file.with_extension("");
        let basic = lib_dir.join("Basic.lean");
        if !basic.exists() {
            std::fs::create_dir_all(&lib_dir).map_err(io)?;
            std::fs::write(&basic, BASIC_FILE_CONTENTS).map_err(io)?;
        }
        let contents = if tmp == Template::Math {
            format!("import {root}.Basic\n")
        } else {
            format!(
                "-- This module serves as the root of the `{root}` library.\n-- Import modules here that should be built as part of the library.\nimport {root}.Basic\n"
            )
        };
        std::fs::write(&root_file, contents).map_err(io)?;
    }
    if matches!(tmp, Template::Std | Template::Exe) {
        let main = join(dir, "Main.lean");
        if !main.exists() {
            let contents = if tmp == Template::Exe {
                EXE_FILE_CONTENTS.to_string()
            } else {
                format!(
                    "import {root}\n\ndef main : IO Unit :=\n  IO.println s!\"Hello, {{hello}}!\"\n"
                )
            };
            std::fs::write(&main, contents).map_err(io)?;
        }
    }
    let readme = join(dir, "README.md");
    if !readme.exists() {
        std::fs::write(
            &readme,
            readme_contents(&dotless_name(name), tmp == Template::Math),
        )
        .map_err(io)?;
    }
    // A `.git` repository unless already inside one (Lake's upstream branch is `master`, git's
    // default, so no checkout follows the init).
    let inside = std::process::Command::new("git")
        .args(["rev-parse", "--is-inside-work-tree"])
        .current_dir(dir)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|s| s.success());
    if !inside && !git_init(dir, log) {
        log.warning("failed to initialize git repository");
    }
    {
        use std::io::Write;
        let mut f = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(join(dir, ".gitignore"))
            .map_err(io)?;
        f.write_all(b"/.lake\n").map_err(io)?;
    }
    let toolchain_file = join(dir, "lean-toolchain");
    if toolchain.is_empty() {
        if !slean_version::LEAN_GITHASH.is_empty() && !toolchain_file.exists() {
            log.warning(
                "could not create a `lean-toolchain` file for the new package; no known toolchain name for the current Elan/Lean/Lake",
            );
        }
    } else {
        std::fs::write(&toolchain_file, format!("{toolchain}\n")).map_err(io)?;
    }
    if tmp.is_math() && lean_ver.is_none() {
        log.warning(
            "creating a new math package with a non-release Lean toolchain; Mathlib may not work properly",
        );
    }
    Ok(())
}

/// `createLeanActionWorkflow`.
fn create_lean_action_workflow(dir: &Path, tmp: Template, log: &Logger) -> std::io::Result<()> {
    log.verbose("creating lean-action CI workflow");
    let workflow_dir = join(dir, ".github").join("workflows");
    std::fs::create_dir_all(&workflow_dir)?;
    let file = workflow_dir.join("lean_action_ci.yml");
    if file.exists() {
        log.verbose("lean-action CI workflow already exists");
        return Ok(());
    }
    let math = tmp == Template::Math;
    std::fs::write(
        &file,
        if math {
            MATH_BUILD_ACTION_WORKFLOW
        } else {
            LEAN_ACTION_WORKFLOW
        },
    )?;
    log.verbose(&format!(
        "created lean-action CI workflow at '{}'",
        file.display()
    ));
    if math {
        let file = workflow_dir.join("update.yml");
        if file.exists() {
            log.verbose("Mathlib update CI workflow already exists");
            return Ok(());
        }
        std::fs::write(&file, MATH_UPDATE_ACTION_WORKFLOW)?;
        log.verbose(&format!(
            "created Mathlib update CI workflow at '{}'",
            file.display()
        ));
        let file = workflow_dir.join("create-release.yml");
        if file.exists() {
            log.verbose("create-release CI workflow already exists");
            return Ok(());
        }
        std::fs::write(&file, CREATE_RELEASE_ACTION_WORKFLOW)?;
        log.verbose(&format!(
            "created create-release CI workflow at '{}'",
            file.display()
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR33: Lake's template specs: case-insensitive parts, empty ones defaulting to
    /// `std` and `toml`, three parts or more both defaults, unknown parts Lake's errors.
    #[test]
    fn template_specs_read_as_lake_reads_them() {
        assert_eq!(template_lang(""), Ok((Template::Std, Lang::Toml)));
        assert_eq!(template_lang("EXE.Lean"), Ok((Template::Exe, Lang::Lean)));
        assert_eq!(
            template_lang("math-lax"),
            Ok((Template::MathLax, Lang::Toml))
        );
        assert_eq!(template_lang(".lean"), Ok((Template::Std, Lang::Lean)));
        assert_eq!(template_lang("a.b.c"), Ok((Template::Std, Lang::Toml)));
        assert_eq!(
            template_lang("web"),
            Err("unknown package template `web`".to_string())
        );
        assert_eq!(
            template_lang("lib.yaml"),
            Err("unknown configuration language `yaml`".to_string())
        );
    }

    /// spec 031 FR33: names as Lake writes them into a template: `repr` strings, `«»`-escaped
    /// Lean roots, the dotless package name, the upper camel case root, the release version.
    #[test]
    fn template_names_as_lake_writes_them() {
        assert_eq!(quote("a\"b\\c\n\x01é"), "\"a\\\"b\\\\c\\n\\x01é\"");
        let n = legal_or_simple_name("hello.world");
        assert_eq!(dotless_name(&n), "hello-world");
        assert_eq!(escape_name(&n), "«hello».«world»");
        assert_eq!(
            upper_camel_case(&legal_or_simple_name("my_cool-pkg")).to_string(),
            "MyCoolPkg"
        );
        assert_eq!(
            release_version("leanprover/lean4:v4.36.0").as_deref(),
            Some("4.36.0")
        );
        assert_eq!(
            release_version("v4.36.0-rc1").as_deref(),
            Some("4.36.0-rc1")
        );
        assert_eq!(release_version("leanprover/lean4:nightly-2026-12-01"), None);
        assert_eq!(release_version("other/lean4:v4.36.0"), None);
        let toml = config_file_contents(
            Template::Lib,
            Lang::Toml,
            &n,
            &upper_camel_case(&n),
            Some("4.36.0"),
        );
        assert_eq!(
            toml,
            "name = \"hello-world\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Hello.World\"]\n\n[[lean_lib]]\nname = \"Hello.World\"\n"
        );
    }
}
