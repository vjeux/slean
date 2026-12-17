//! Port of Lake's `Lake.CLI.Init` (`src/lake/Lake/CLI/Init.lean`): the file templates of
//! `lake new` and `lake init`, the template names, and the configuration file for a template.
//! The package initialization (`initPkg`, `init`, `new`, oracle's port) is in `initialize` below
//! (it reads the constant files through their globals). Lake code is not under a heartbeat budget.
//!
//! `InitTemplate`: 0 `std`, 1 `exe`, 2 `lib`, 3 `mathLax`, 4 `math`; `ConfigLang`: 0 `lean`,
//! 1 `toml`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name, NameView};

/// `toString` of a name (`Name.toString`, escaping by default).
fn name_str(n: &Name, escape: bool) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), escape)
        .as_str()
        .to_string()
}

/// `repr` of a string (`String.quote`).
fn repr(s: &str) -> String {
    slean_init::core_data::init::data::repr::string_quote(LString::new(s))
        .as_str()
        .to_string()
}

fn lstr(s: String) -> LString {
    LString::new(&s)
}

/// `Lake.defaultExeRoot`: `` `Main ``.
#[lean_obj::lean_export("Lake.defaultExeRoot", module = "Lake.CLI.Init")]
pub fn default_exe_root() -> Name {
    use lean_types::init::prelude::NameApi;
    Name::str(Name::anonymous(), LString::new("Main"))
}

/// `Lake.gitignoreContents` (private): the Lake directory, ignored.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Init.0.Lake.gitignoreContents",
    module = "Lake.CLI.Init"
)]
pub fn gitignore_contents() -> LString {
    use lean_types::init::system::file_path::FilePathApi;
    let dir = crate::config::defaults::default_lake_dir();
    lstr(format!("/{}\n", dir.to_string().as_str()))
}

/// `Lake.basicFileContents` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Init.0.Lake.basicFileContents",
    module = "Lake.CLI.Init"
)]
pub fn basic_file_contents() -> LString {
    LString::new("def hello := \"world\"\n")
}

/// `Lake.mainFileName` (private): `<defaultExeRoot>.lean`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.mainFileName", module = "Lake.CLI.Init")]
pub fn main_file_name() -> lean_types::init::system::file_path::FilePath {
    use lean_types::init::system::file_path::{FilePath, FilePathApi};
    FilePath::mk(lstr(format!(
        "{}.lean",
        name_str(&default_exe_root(), true)
    )))
}

/// `Lake.exeFileContents` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Init.0.Lake.exeFileContents",
    module = "Lake.CLI.Init"
)]
pub fn exe_file_contents() -> LString {
    LString::new("def main : IO Unit :=\n  IO.println s!\"Hello, world!\"\n")
}

fn lib_root_file(lib_name: &str, lib_root: &str) -> String {
    format!(
        "-- This module serves as the root of the `{lib_name}` library.\n\
         -- Import modules here that should be built as part of the library.\n\
         import {lib_root}.Basic\n"
    )
}

/// `Lake.libRootFileContents libName libRoot`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.libRootFileContents", boxed)]
pub fn lib_root_file_contents(lib_name: &LString, lib_root: Name) -> LString {
    lstr(lib_root_file(lib_name.as_str(), &name_str(&lib_root, true)))
}

/// `Lake.mathLibRootFileContents libRoot`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.mathLibRootFileContents")]
pub fn math_lib_root_file_contents(lib_root: Name) -> LString {
    lstr(format!("import {}.Basic\n", name_str(&lib_root, true)))
}

/// `Lake.mainFileContents libRoot`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.mainFileContents")]
pub fn main_file_contents(lib_root: Name) -> LString {
    lstr(format!(
        "import {}\n\ndef main : IO Unit :=\n  IO.println s!\"Hello, {{hello}}!\"\n",
        name_str(&lib_root, true)
    ))
}

const LEAN_HEADER: &str = "import Lake\nopen Lake DSL\n\n";

fn lean_package(pkg: &str) -> String {
    format!(
        "{LEAN_HEADER}package {} where\n  version := v!\"0.1.0\"\n",
        repr(pkg)
    )
}

fn std_lean(pkg: &str, lib_root: &str, exe: &str) -> String {
    format!(
        "{}\nlean_lib {lib_root} where\n  -- add library configuration options here\n\n\
         @[default_target]\nlean_exe {} where\n  root := `Main\n",
        lean_package(pkg),
        repr(exe)
    )
}

fn std_toml(pkg: &str, lib_root: &str, exe: &str) -> String {
    let (pkg, lib_root, exe) = (repr(pkg), repr(lib_root), repr(exe));
    format!(
        "name = {pkg}\nversion = \"0.1.0\"\ndefaultTargets = [{exe}]\n\n\
         [[lean_lib]]\nname = {lib_root}\n\n[[lean_exe]]\nname = {exe}\nroot = \"Main\"\n"
    )
}

fn exe_lean(pkg: &str, exe: &str) -> String {
    format!(
        "{}\n@[default_target]\nlean_exe {} where\n  root := `Main\n",
        lean_package(pkg),
        repr(exe)
    )
}

fn exe_toml(pkg: &str, exe: &str) -> String {
    let (pkg, exe) = (repr(pkg), repr(exe));
    format!(
        "name = {pkg}\nversion = \"0.1.0\"\ndefaultTargets = [{exe}]\n\n\
         [[lean_exe]]\nname = {exe}\nroot = \"Main\"\n"
    )
}

fn lib_lean(pkg: &str, lib_root: &str) -> String {
    format!(
        "{}\n@[default_target]\nlean_lib {lib_root} where\n  -- add library configuration options here\n",
        lean_package(pkg)
    )
}

fn lib_toml(pkg: &str, lib_root: &str) -> String {
    let (pkg, lib_root) = (repr(pkg), repr(lib_root));
    format!(
        "name = {pkg}\nversion = \"0.1.0\"\ndefaultTargets = [{lib_root}]\n\n\
         [[lean_lib]]\nname = {lib_root}\n"
    )
}

fn math_lax_lean(pkg: &str, lib_root: &str, rev: &str) -> String {
    format!(
        "{}  keywords := #[\"math\"]\n  leanOptions := #[\n    \
         ⟨`pp.unicode.fun, true⟩ -- pretty-prints `fun a ↦ b`\n  ]\n\n\
         require \"leanprover-community\" / \"mathlib\" @ git {}\n\n\
         @[default_target]\nlean_lib {lib_root} where\n  -- add any library configuration options here\n",
        lean_package(pkg),
        repr(rev)
    )
}

fn math_lax_toml(pkg: &str, lib_root: &str, rev: &str) -> String {
    let (pkg, lib_root, rev) = (repr(pkg), repr(lib_root), repr(rev));
    format!(
        "name = {pkg}\nversion = \"0.1.0\"\nkeywords = [\"math\"]\ndefaultTargets = [{lib_root}]\n\n\
         [leanOptions]\npp.unicode.fun = true # pretty-prints `fun a ↦ b`\n\n\
         [[require]]\nname = \"mathlib\"\nscope = \"leanprover-community\"\nrev = {rev}\n\n\
         [[lean_lib]]\nname = {lib_root}\n"
    )
}

fn math_lean(pkg: &str, lib_root: &str, rev: &str) -> String {
    format!(
        "{}  keywords := #[\"math\"]\n  leanOptions := #[\n    \
         ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`\n    \
         ⟨`relaxedAutoImplicit, false⟩,\n    \
         ⟨`maxSynthPendingDepth, .ofNat 3⟩,\n    \
         ⟨`weak.linter.mathlibStandardSet, true⟩,\n  ]\n\n\
         require \"leanprover-community\" / \"mathlib\" @ git {}\n\n\
         @[default_target]\nlean_lib {lib_root} where\n  -- add any library configuration options here\n",
        lean_package(pkg),
        repr(rev)
    )
}

fn math_toml(pkg: &str, lib_root: &str, rev: &str) -> String {
    let (pkg, lib_root, rev) = (repr(pkg), repr(lib_root), repr(rev));
    format!(
        "name = {pkg}\nversion = \"0.1.0\"\nkeywords = [\"math\"]\ndefaultTargets = [{lib_root}]\n\n\
         [leanOptions]\npp.unicode.fun = true # pretty-prints `fun a ↦ b`\n\
         relaxedAutoImplicit = false\nweak.linter.mathlibStandardSet = true\n\
         maxSynthPendingDepth = 3\n\n\
         [[require]]\nname = \"mathlib\"\nscope = \"leanprover-community\"\nrev = {rev}\n\n\
         [[lean_lib]]\nname = {lib_root}\n"
    )
}

/// `Lake.stdLeanConfigFileContents pkgName libRoot exeName`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.stdLeanConfigFileContents", boxed)]
pub fn std_lean_config_file_contents(pkg: LString, lib_root: &LString, exe: LString) -> LString {
    lstr(std_lean(pkg.as_str(), lib_root.as_str(), exe.as_str()))
}

/// `Lake.stdTomlConfigFileContents pkgName libRoot exeName`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.stdTomlConfigFileContents")]
pub fn std_toml_config_file_contents(pkg: LString, lib_root: LString, exe: LString) -> LString {
    lstr(std_toml(pkg.as_str(), lib_root.as_str(), exe.as_str()))
}

/// `Lake.exeLeanConfigFileContents pkgName exeName`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.exeLeanConfigFileContents")]
pub fn exe_lean_config_file_contents(pkg: LString, exe: LString) -> LString {
    lstr(exe_lean(pkg.as_str(), exe.as_str()))
}

/// `Lake.exeTomlConfigFileContents pkgName exeName`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.exeTomlConfigFileContents")]
pub fn exe_toml_config_file_contents(pkg: LString, exe: LString) -> LString {
    lstr(exe_toml(pkg.as_str(), exe.as_str()))
}

/// `Lake.libLeanConfigFileContents pkgName libRoot`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.libLeanConfigFileContents", boxed)]
pub fn lib_lean_config_file_contents(pkg: LString, lib_root: &LString) -> LString {
    lstr(lib_lean(pkg.as_str(), lib_root.as_str()))
}

/// `Lake.libTomlConfigFileContents pkgName libRoot`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.libTomlConfigFileContents")]
pub fn lib_toml_config_file_contents(pkg: LString, lib_root: LString) -> LString {
    lstr(lib_toml(pkg.as_str(), lib_root.as_str()))
}

/// `Lake.mathLaxLeanConfigFileContents pkgName libRoot rev`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.mathLaxLeanConfigFileContents", boxed)]
pub fn math_lax_lean_config_file_contents(
    pkg: LString,
    lib_root: &LString,
    rev: LString,
) -> LString {
    lstr(math_lax_lean(pkg.as_str(), lib_root.as_str(), rev.as_str()))
}

/// `Lake.mathLaxTomlConfigFileContents pkgName libRoot rev`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.mathLaxTomlConfigFileContents")]
pub fn math_lax_toml_config_file_contents(
    pkg: LString,
    lib_root: LString,
    rev: LString,
) -> LString {
    lstr(math_lax_toml(pkg.as_str(), lib_root.as_str(), rev.as_str()))
}

/// `Lake.mathLeanConfigFileContents pkgName libRoot rev`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.mathLeanConfigFileContents", boxed)]
pub fn math_lean_config_file_contents(pkg: LString, lib_root: &LString, rev: LString) -> LString {
    lstr(math_lean(pkg.as_str(), lib_root.as_str(), rev.as_str()))
}

/// `Lake.mathTomlConfigFileContents pkgName libRoot rev`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.mathTomlConfigFileContents")]
pub fn math_toml_config_file_contents(pkg: LString, lib_root: LString, rev: LString) -> LString {
    lstr(math_toml(pkg.as_str(), lib_root.as_str(), rev.as_str()))
}

/// `Lake.readmeFileContents pkgName`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.readmeFileContents", boxed)]
pub fn readme_file_contents(pkg: &LString) -> LString {
    lstr(format!("# {}", pkg.as_str()))
}

/// `Lake.mathReadmeFileContents pkgName`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.mathReadmeFileContents", boxed)]
pub fn math_readme_file_contents(pkg: &LString) -> LString {
    lstr(format!(
        "# {}\n\n## GitHub configuration\n\n\
         To set up your new GitHub repository, follow these steps:\n\n\
         * Under your repository name, click **Settings**.\n\
         * In the **Actions** section of the sidebar, click \"General\".\n\
         * Check the box **Allow GitHub Actions to create and approve pull requests**.\n\
         * Click the **Pages** section of the settings sidebar.\n\
         * In the **Source** dropdown menu, select \"GitHub Actions\".\n\n\
         After following the steps above, you can remove this section from the README file.\n",
        pkg.as_str()
    ))
}

/// `Lake.leanActionWorkflowContents` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Init.0.Lake.leanActionWorkflowContents",
    module = "Lake.CLI.Init"
)]
pub fn lean_action_workflow_contents() -> LString {
    LString::new(
        "name: Lean Action CI

on:
  push:
  pull_request:
  workflow_dispatch:

jobs:
  build:
    runs-on: ubuntu-latest

    steps:
      - uses: actions/checkout@v7
      - uses: leanprover/lean-action@v1
",
    )
}

/// `Lake.mathBuildActionWorkflowContents` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Init.0.Lake.mathBuildActionWorkflowContents",
    module = "Lake.CLI.Init"
)]
pub fn math_build_action_workflow_contents() -> LString {
    LString::new(
        "name: Lean Action CI

on:
  push:
  pull_request:
  workflow_dispatch:

# Sets permissions of the GITHUB_TOKEN to allow deployment to GitHub Pages
permissions:
  contents: read # Read access to repository contents
  pages: write # Write access to GitHub Pages
  id-token: write # Write access to ID tokens

jobs:
  build:
    runs-on: ubuntu-latest

    steps:
      - uses: actions/checkout@v7
      - uses: leanprover/lean-action@v1
      - uses: leanprover-community/docgen-action@v1
",
    )
}

/// `Lake.mathUpdateActionWorkflowContents` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Init.0.Lake.mathUpdateActionWorkflowContents",
    module = "Lake.CLI.Init"
)]
pub fn math_update_action_workflow_contents() -> LString {
    LString::new("name: Update Dependencies

on:
  # schedule:             # Sets a schedule to trigger the workflow
  #   - cron: \"0 8 * * *\" # Every day at 08:00 AM UTC (see https://docs.github.com/en/actions/writing-workflows/choosing-when-your-workflow-runs/events-that-trigger-workflows#schedule)
  workflow_dispatch:    # Allows the workflow to be triggered manually via the GitHub interface

jobs:
  check-for-updates: # Determines which updates to apply.
    runs-on: ubuntu-latest
    outputs:
      is-update-available: ${{ steps.check-for-updates.outputs.is-update-available }}
      new-tags: ${{ steps.check-for-updates.outputs.new-tags }}
    steps:
      - name: Run the action
        id: check-for-updates
        uses: leanprover-community/mathlib-update-action@v1
        # START CONFIGURATION BLOCK 1
        # END CONFIGURATION BLOCK 1
  do-update: # Runs the upgrade, tests it, and makes a PR/issue/commit.
    runs-on: ubuntu-latest
    permissions:
      contents: write      # Grants permission to push changes to the repository
      issues: write        # Grants permission to create or update issues
      pull-requests: write # Grants permission to create or update pull requests
    needs: check-for-updates
    if: ${{ needs.check-for-updates.outputs.is-update-available == 'true' }}
    strategy: # Runs for each update discovered by the `check-for-updates` job.
      max-parallel: 1 # Ensures that the PRs/issues are created in order.
      matrix:
        tag: ${{ fromJSON(needs.check-for-updates.outputs.new-tags) }}
    steps:
      - name: Run the action
        id: update-the-repo
        uses: leanprover-community/mathlib-update-action/do-update@v1
        with:
          tag: ${{ matrix.tag }}
          # START CONFIGURATION BLOCK 2
          on_update_succeeds: pr # Create a pull request if the update succeeds
          on_update_fails: issue # Create an issue if the update fails
          # END CONFIGURATION BLOCK 2
")
}

/// `Lake.createReleaseActionWorkflowContents` (private).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Init.0.Lake.createReleaseActionWorkflowContents",
    module = "Lake.CLI.Init"
)]
pub fn create_release_action_workflow_contents() -> LString {
    LString::new(
        "name: Create Release

on:
  push:
    branches:
      - 'main'
      - 'master'
    paths:
      - 'lean-toolchain'

jobs:
  lean-release-tag:
    name: Add Lean release tag
    runs-on: ubuntu-latest
    permissions:
      contents: write
    steps:
    - name: lean-release-tag action
      uses: leanprover-community/lean-release-tag@v1
      with:
        do-release: true
        GITHUB_TOKEN: ${{ secrets.GITHUB_TOKEN }}
",
    )
}

/// `Lake.InitTemplate.ofString?`.
#[lean_obj::lean_export("Lake.InitTemplate.ofString?", boxed)]
pub fn init_template_of_string_q(s: &LString) -> LOption<Obj> {
    let t = match s.as_str() {
        "std" => 0,
        "exe" => 1,
        "lib" => 2,
        "math-lax" => 3,
        "math" => 4,
        _ => return LOption::none(),
    };
    LOption::some(Obj::boxed(t))
}

fn escape_ident(id: &str) -> String {
    format!("«{id}»")
}

/// `Lake.escapeIdent id`: the identifier between `«` and `»`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.escapeIdent", boxed)]
pub fn escape_ident_port(id: &LString) -> LString {
    lstr(escape_ident(id.as_str()))
}

/// `unreachable!` in `escapeName!` at `line`: Lean's panic message, then `""`.
fn unreachable_at(line: u32) -> String {
    let msg = format!(
        "PANIC at _private.Lake.CLI.Init.0.Lake.escapeName! Lake.CLI.Init:{line}:23: \
         unreachable code has been reached"
    );
    let r: LString = lean_types::externs::init::prelude::panic_core(
        &Inhabited::mk(LString::new("")),
        LString::new(&msg),
    );
    r.as_str().to_string()
}

fn escape_name(n: &Name) -> String {
    match n.view() {
        NameView::Anonymous => unreachable_at(350),
        NameView::Str { pre, str } => {
            if matches!(pre.view(), NameView::Anonymous) {
                escape_ident(str.as_str())
            } else {
                format!("{}.{}", escape_name(pre), escape_ident(str.as_str()))
            }
        }
        _ => unreachable_at(353),
    }
}

/// `Lake.escapeName!`: each component of a string name escaped, dot-separated.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.escapeName!", boxed)]
pub fn escape_name_port(n: &Name) -> LString {
    lstr(escape_name(n))
}

fn dotless(n: &Name) -> String {
    name_str(n, false).replace('.', "-")
}

/// `Lake.dotlessName name`: the unescaped name with `-` for its dots.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.dotlessName")]
pub fn dotless_name(n: Name) -> LString {
    lstr(dotless(&n))
}

/// `Lake.InitTemplate.configFileContents tmp lang pkgName root leanVer?`.
#[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.InitTemplate.configFileContents", boxed)]
pub fn config_file_contents(
    tmp: u8,
    lang: u8,
    pkg: Name,
    root: Name,
    ver: LOption<Obj>,
) -> LString {
    let (pkg, root) = (&pkg, &root);
    let pkg = dotless(pkg);
    let exe = pkg.to_ascii_lowercase();
    let rev = match ver.get() {
        Some(v) => format!(
            "v{}",
            crate::util::version::std_ver_to_string(v.clone()).as_str()
        ),
        None => "master".to_string(),
    };
    let toml = lang != 0;
    // `escapeName!` only on the branches that use it: it panics on a numeric name.
    let root = || {
        if toml {
            name_str(root, true)
        } else {
            escape_name(root)
        }
    };
    let s = match (tmp, toml) {
        (0, false) => std_lean(&pkg, &root(), &exe),
        (0, true) => std_toml(&pkg, &root(), &exe),
        (2, false) => lib_lean(&pkg, &root()),
        (2, true) => lib_toml(&pkg, &root()),
        (1, false) => exe_lean(&pkg, &exe),
        (1, true) => exe_toml(&pkg, &exe),
        (3, false) => math_lax_lean(&pkg, &root(), &rev),
        (3, true) => math_lax_toml(&pkg, &root(), &rev),
        (_, false) => math_lean(&pkg, &root(), &rev),
        (_, true) => math_toml(&pkg, &root(), &rev),
    };
    lstr(s)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn init_templates_print_as_lake_prints_them() {
        assert_eq!(escape_ident("Foo"), "«Foo»");
        assert!(lib_root_file("hello", "Hello").ends_with("import Hello.Basic\n"));
        assert_eq!(
            LEAN_HEADER.to_string() + "package x",
            "import Lake\nopen Lake DSL\n\npackage x"
        );
    }
}

// ----- Package initialization (`initPkg`, `init`, `new`; oracle's port)

mod initialize {
    use crate::load::resolve::{Logger, join_rel, path, path_str};
    use crate::util::elog::{Failed, Log};
    use lean_obj::{LArray, LString, Obj, Value};
    use lean_types::Option as LOption;
    use lean_types::containers::OptionApi;
    use lean_types::init::system::file_path::FilePath;
    use lean_types::init::system::io_error::Error as IoError;

    lean_obj::import! {
        /// `Lake.InitTemplate.configFileContents` (private)
        fn config_file_contents(tmp: u8, lang: u8, name: Obj, root: Obj, lean_ver: Obj) -> LString = "l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents";
        /// `Lake.mathLibRootFileContents` (private)
        fn math_lib_root_file_contents(root: Obj) -> LString = "l___private_Lake_CLI_Init_0__Lake_mathLibRootFileContents";
        /// `Lake.libRootFileContents` (private)
        fn lib_root_file_contents(name: &LString, root: Obj) -> LString = "l___private_Lake_CLI_Init_0__Lake_libRootFileContents";
        /// `Lake.mainFileContents` (private)
        fn main_file_contents(root: Obj) -> LString = "l___private_Lake_CLI_Init_0__Lake_mainFileContents";
        /// `Lake.readmeFileContents` (private)
        fn readme_file_contents(name: &LString) -> LString = "l___private_Lake_CLI_Init_0__Lake_readmeFileContents";
        /// `Lake.mathReadmeFileContents` (private)
        fn math_readme_file_contents(name: &LString) -> LString = "l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents";
        /// `Lake.dotlessName` (private)
        fn dotless_name(name: Obj) -> LString = "l___private_Lake_CLI_Init_0__Lake_dotlessName";
        /// `Lake.ConfigLang.fileExtension`
        fn file_extension(lang: u8) -> LString = "l_Lake_ConfigLang_fileExtension";
        /// `Lean.modToFilePath`
        fn mod_to_file_path(dir: &FilePath, name: Obj, ext: &LString) -> FilePath = "l_Lean_modToFilePath";
        /// `Lake.toUpperCamelCase`
        fn to_upper_camel_case(name: Obj) -> Obj = "l_Lake_toUpperCamelCase";
        /// `Lake.stringToLegalOrSimpleName`
        fn string_to_legal_or_simple_name(s: LString) -> Obj = "l_Lake_stringToLegalOrSimpleName";
        /// `Lake.ToolchainVer.ofString`
        fn toolchain_of_string(s: LString) -> Obj = "l_Lake_ToolchainVer_ofString";
        /// `Lake.GitRepo.insideWorkTree`
        fn inside_work_tree(repo: FilePath) -> u8 = "l_Lake_GitRepo_insideWorkTree";
        /// `Lake.GitRepo.quietInit` (LogIO)
        fn quiet_init(repo: FilePath, log: Obj) -> Obj = "l_Lake_GitRepo_quietInit";
        /// `Lake.updateManifest` (LoggerIO)
        fn update_manifest(cfg: Obj, to_update: Obj, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_updateManifest";
        /// `System.FilePath.pathExists`
        fn path_exists(p: &FilePath) -> u8 = "l_System_FilePath_pathExists";
        /// `System.FilePath.withExtension`
        fn with_extension(p: FilePath, ext: &LString) -> FilePath = "l_System_FilePath_withExtension";
        /// `IO.FS.createDirAll`
        fn create_dir_all(p: FilePath) -> Result<Obj, IoError> = "l_IO_FS_createDirAll";
        /// `Lean.Name.toString`
        fn name_to_string_sym(n: Obj, escape: u8) -> LString = "l_Lean_Name_toString";
        /// `Lake.DNameMap.empty` (an empty name set)
        fn empty_tree(e: Obj) -> Obj = "l_Lake_DNameMap_empty";
    }

    lean_obj::global! {
        pub static GITIGNORE_CONTENTS: LString = "l___private_Lake_CLI_Init_0__Lake_gitignoreContents";
        pub static OPTIONS_EMPTY: Obj = "l_Lean_Options_empty";
        pub static BASIC_FILE_CONTENTS: LString = "l___private_Lake_CLI_Init_0__Lake_basicFileContents";
        pub static MAIN_FILE_NAME: Obj = "l___private_Lake_CLI_Init_0__Lake_mainFileName";
        pub static EXE_FILE_CONTENTS: LString = "l___private_Lake_CLI_Init_0__Lake_exeFileContents";
        pub static LEAN_ACTION_WORKFLOW: LString = "l___private_Lake_CLI_Init_0__Lake_leanActionWorkflowContents";
        pub static MATH_BUILD_ACTION_WORKFLOW: LString = "l___private_Lake_CLI_Init_0__Lake_mathBuildActionWorkflowContents";
        pub static MATH_UPDATE_ACTION_WORKFLOW: LString = "l___private_Lake_CLI_Init_0__Lake_mathUpdateActionWorkflowContents";
        pub static CREATE_RELEASE_ACTION_WORKFLOW: LString = "l___private_Lake_CLI_Init_0__Lake_createReleaseActionWorkflowContents";
    }

    const EXE: u8 = 1;
    const MATH_LAX: u8 = 3;
    const MATH: u8 = 4;
    const STD: u8 = 0;
    /// `IO.FS.Mode.append`.
    const APPEND: u8 = 4;

    fn write_file(p: &str, s: &LString) -> Result<(), IoError> {
        slean_init::system::init::system::io::write_file(&path(p), s).map(|_| ())
    }

    fn exists(p: &str) -> bool {
        path_exists(&path(p)) != 0
    }

    /// `validatePkgName pkgName`, a `LogIO` step.
    fn validate_pkg_name(log: &mut Log, name: &str) -> Result<(), Failed> {
        if name.is_empty() || name.chars().all(|c| c == '.') || name.contains(['/', '\\']) {
            return Err(log.error(&format!("illegal package name '{name}'")));
        }
        // `String.toLower` lowercases ASCII letters only.
        if ["init", "lean", "lake", "main"].contains(&name.to_ascii_lowercase().as_str()) {
            return Err(log.error("reserved package name"));
        }
        Ok(())
    }

    /// `createLeanActionWorkflow dir tmp`, a `LogIO` step.
    fn create_lean_action_workflow(log: &mut Log, dir: &str, tmp: u8) -> Result<(), Failed> {
        use crate::util::elog::TRACE;
        log.push(TRACE, "creating lean-action CI workflow");
        let workflow_dir = join_rel(&join_rel(dir, ".github"), "workflows");
        log.io(create_dir_all(path(&workflow_dir)))?;
        let file = join_rel(&workflow_dir, "lean_action_ci.yml");
        if exists(&file) {
            log.push(TRACE, "lean-action CI workflow already exists");
            return Ok(());
        }
        let contents = if tmp == MATH {
            MATH_BUILD_ACTION_WORKFLOW.get()
        } else {
            LEAN_ACTION_WORKFLOW.get()
        };
        log.io(write_file(&file, contents))?;
        log.push(
            TRACE,
            &format!("created lean-action CI workflow at '{file}'"),
        );
        if tmp == MATH {
            for (name, contents, what) in [
                (
                    "update.yml",
                    MATH_UPDATE_ACTION_WORKFLOW.get(),
                    "Mathlib update",
                ),
                (
                    "create-release.yml",
                    CREATE_RELEASE_ACTION_WORKFLOW.get(),
                    "create-release",
                ),
            ] {
                let file = join_rel(&workflow_dir, name);
                if exists(&file) {
                    log.push(TRACE, &format!("{what} CI workflow already exists"));
                    return Ok(());
                }
                log.io(write_file(&file, contents))?;
                log.push(TRACE, &format!("created {what} CI workflow at '{file}'"));
            }
        }
        Ok(())
    }

    /// A `LogIO` step run in `LoggerIO` (its log replayed).
    fn log_step<T>(lg: &Logger, f: impl FnOnce(&mut Log) -> Result<T, Failed>) -> Result<T, ()> {
        let mut log = Log::of(LArray::<Obj>::new().into_obj());
        let r = f(&mut log);
        let res = log.finish(r.as_ref().map(|_| Obj::boxed(0)).map_err(|f| Failed(f.0)));
        lg.replay(res)?;
        r.map_err(|_| ())
    }

    /// `initPkg dir name tmp lang env offline`.
    fn init_pkg(
        lg: &Logger,
        dir: &str,
        name: Obj,
        tmp: u8,
        lang: u8,
        env: &Obj,
        offline: bool,
    ) -> Result<(), ()> {
        let config_file = join_rel(dir, &format!("lakefile.{}", file_extension(lang).as_str()));
        if exists(&config_file) {
            return lg.error("package already initialized");
        }
        log_step(lg, |log| create_lean_action_workflow(log, dir, tmp))?;
        // The root module: the package's name, else its upper camel case (unless either's file
        // already exists).
        let lean = LString::new("lean");
        let dir_p = path(dir);
        let (root, root_file) = {
            let root_file = mod_to_file_path(&dir_p, name.clone(), &lean);
            if tmp == EXE || path_exists(&root_file) != 0 {
                (name.clone(), None)
            } else {
                let root = to_upper_camel_case(name.clone());
                let root_file = mod_to_file_path(&dir_p, root.clone(), &lean);
                if path_exists(&root_file) != 0 {
                    (root, None)
                } else {
                    (root, Some(root_file))
                }
            }
        };
        let toolchain = LString::cast_ref(ctor(env).field(19)).clone();
        // `ToolchainVer.release ver` (its computed `toString` is the first field).
        let tv = toolchain_of_string(toolchain.clone());
        let lean_ver = match tv.ctor() {
            Some(c) if c.tag() == 0 => LOption::<Obj>::some(c.field(1).clone()).into_obj(),
            _ => LOption::<Obj>::none().into_obj(),
        };
        let contents =
            config_file_contents(tmp, lang, name.clone(), root.clone(), lean_ver.clone());
        lg.io(write_file(&config_file, &contents))?;
        if let Some(root_file) = root_file {
            let lib_dir = with_extension(root_file.clone(), &LString::new(""));
            let basic = join_rel(&path_str(lib_dir.as_obj()), "Basic.lean");
            if !exists(&basic) {
                lg.io(create_dir_all(lib_dir.clone()))?;
                lg.io(write_file(&basic, BASIC_FILE_CONTENTS.get()))?;
            }
            let root_contents = if tmp == MATH {
                math_lib_root_file_contents(root.clone())
            } else {
                let root_name = escaped_name_string(&root);
                lib_root_file_contents(&root_name, root.clone())
            };
            lg.io(write_file(&path_str(root_file.as_obj()), &root_contents))?;
        }
        if tmp == STD || tmp == EXE {
            let main_file = join_rel(dir, &path_str(MAIN_FILE_NAME.get()));
            if !exists(&main_file) {
                let c = if tmp == EXE {
                    EXE_FILE_CONTENTS.get().clone()
                } else {
                    main_file_contents(root.clone())
                };
                lg.io(write_file(&main_file, &c))?;
            }
        }
        let readme = join_rel(dir, "README.md");
        if !exists(&readme) {
            let dotless = dotless_name(name.clone());
            let c = if tmp == MATH {
                math_readme_file_contents(&dotless)
            } else {
                readme_file_contents(&dotless)
            };
            lg.io(write_file(&readme, &c))?;
        }
        // A Git repository unless already inside one (`upstreamBranch` is `master`, so no
        // branch checkout).
        if inside_work_tree(path(dir)) == 0 {
            let r = quiet_init(path(dir), LArray::<Obj>::new().into_obj());
            if lg.replay(r).is_err() {
                lg.warning("failed to initialize git repository");
            }
        }
        let h = lg.io(lean_types::externs::init::system::io::mk(
            &path(&join_rel(dir, ".gitignore")),
            APPEND,
        ))?;
        lg.io(lean_types::externs::init::system::io::put_str(
            &h,
            GITIGNORE_CONTENTS.get(),
        ))?;
        let toolchain_file = join_rel(dir, "lean-toolchain");
        if toolchain.as_str().is_empty() {
            let githash = LString::cast_ref(ctor(ctor(env).field(1)).field(1));
            if !githash.as_str().is_empty() && !exists(&toolchain_file) {
                lg.warning("could not create a `lean-toolchain` file for the new package; no known toolchain name for the current Elan/Lean/Lake");
            }
        } else {
            lg.io(write_file(
                &toolchain_file,
                &LString::new(&format!("{}\n", toolchain.as_str())),
            ))?;
        }
        if tmp == MATH_LAX || tmp == MATH {
            if LOption::<Obj>::cast_ref(&lean_ver).get().is_none() {
                lg.warning("creating a new math package with a non-release Lean toolchain; Mathlib may not work properly");
            }
            if !offline {
                let cfg = load_config(env.clone(), dir);
                lg.ret(update_manifest(cfg, empty_tree(Obj::boxed(0)), lg.0))?;
            }
        }
        Ok(())
    }

    /// `n.toString` (escaped).
    fn escaped_name_string(n: &Obj) -> LString {
        name_to_string_sym(n.clone(), 1)
    }

    fn ctor(o: &Obj) -> lean_obj::Ctor<'_> {
        o.ctor().expect("a constructor object")
    }

    /// `{ lakeEnv := env, wsDir := dir, updateToolchain := false }` (the `LoadConfig` defaults:
    /// `relPkgDir := "."`, `pkgDir := wsDir`, `configFile := pkgDir / "lakefile"`, …).
    fn load_config(env: Obj, dir: &str) -> Obj {
        let none = || LOption::<Obj>::none().into_obj();
        let fields = [
            env,
            none(),
            path(dir).into_obj(),
            lean_obj::Nat::from_u64(0).into_obj(),
            Obj::boxed(0),
            path(".").into_obj(),
            path(&join_rel(dir, ".")).into_obj(),
            path("lakefile").into_obj(),
            path(&join_rel(&join_rel(dir, "."), "lakefile")).into_obj(),
            none(),
            path("lake-manifest.json").into_obj(),
            LArray::<Obj>::new().into_obj(),
            empty_tree(Obj::boxed(0)),
            OPTIONS_EMPTY.get().clone(),
            LString::new("").into_obj(),
            LString::new("").into_obj(),
        ];
        Obj::new_ctor(0, fields, 3)
            .u8(0, 0)
            .u8(1, 0)
            .u8(2, 0)
            .finish()
    }

    /// `Lake.init name tmp lang env cwd offline`: a new package in `cwd` (named after it for
    /// `.`).
    /// `validatePkgName pkgName` (private), as an entry (`LogIO`).
    #[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.validatePkgName", world, boxed)]
    pub fn validate_pkg_name_port(name: LString, log: Obj) -> Obj {
        let mut log = Log::of(log);
        let r = validate_pkg_name(&mut log, name.as_str()).map(|()| Obj::boxed(0));
        log.finish(r)
    }

    /// `createLeanActionWorkflow dir tmp` (private), as an entry (`LogIO`).
    #[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.createLeanActionWorkflow", world, boxed)]
    pub fn create_lean_action_workflow_port(dir: FilePath, tmp: u8, log: Obj) -> Obj {
        let mut log = Log::of(log);
        let dir = path_str(dir.as_obj());
        let r = create_lean_action_workflow(&mut log, &dir, tmp).map(|()| Obj::boxed(0));
        log.finish(r)
    }

    /// `initPkg dir name tmp lang env offline` (private), as an entry (`LoggerIO`).
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lake.CLI.Init.0.Lake.initPkg", io, boxed, types(ret = "()"))]
    pub fn init_pkg_port(
        dir: FilePath,
        name: lean_types::init::prelude::Name,
        tmp: u8,
        lang: u8,
        env: Obj,
        offline: bool,
        logger: &Obj,
    ) -> Result<Obj, Obj> {
        let lg = Logger(logger);
        let dir = path_str(dir.as_obj());
        init_pkg(&lg, &dir, name.into_obj(), tmp, lang, &env, offline)
            .map(|()| Obj::boxed(0))
            .map_err(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export("Lake.init", io, boxed, types(ret = "()"))]
    pub fn init(
        name: LString,
        tmp: u8,
        lang: u8,
        env: Obj,
        cwd: FilePath,
        offline: bool,
        logger: &Obj,
    ) -> Result<Obj, Obj> {
        let lg = Logger(logger);
        let r = (|| -> Result<(), ()> {
            let name = if name.as_str() == "." {
                let p = lg.io(lean_types::externs::init::system::io::real_path(
                    cwd.clone(),
                ))?;
                match crate::config::module::file_name(&path_str(p.as_obj())) {
                    Some(d) => d.to_string(),
                    None => {
                        return lg.error(&format!(
                            "illegal package name: could not derive one from '{}'",
                            path_str(p.as_obj())
                        ));
                    }
                }
            } else {
                name.as_str().to_string()
            };
            let name = trim_ascii(&name);
            log_step(&lg, |log| validate_pkg_name(log, &name))?;
            lg.io(create_dir_all(cwd.clone()))?;
            let dir = path_str(cwd.as_obj());
            init_pkg(
                &lg,
                &dir,
                string_to_legal_or_simple_name(LString::new(&name)),
                tmp,
                lang,
                &env,
                offline,
            )
        })();
        r.map(|()| Obj::boxed(0)).map_err(|()| Obj::boxed(0))
    }

    /// `Lake.new name tmp lang env cwd offline`: a new package in `cwd/<name without dots>`.
    #[lean_obj::lean_export("Lake.new", io, boxed, types(ret = "()"))]
    pub fn new(
        name: LString,
        tmp: u8,
        lang: u8,
        env: Obj,
        cwd: FilePath,
        offline: bool,
        logger: &Obj,
    ) -> Result<Obj, Obj> {
        let lg = Logger(logger);
        let r = (|| -> Result<(), ()> {
            let name = trim_ascii(name.as_str());
            log_step(&lg, |log| validate_pkg_name(log, &name))?;
            let name = string_to_legal_or_simple_name(LString::new(&name));
            let dir_name = dotless_name(name.clone());
            let dir = join_rel(&path_str(cwd.as_obj()), dir_name.as_str());
            lg.io(create_dir_all(path(&dir)))?;
            init_pkg(&lg, &dir, name, tmp, lang, &env, offline)
        })();
        r.map(|()| Obj::boxed(0)).map_err(|()| Obj::boxed(0))
    }

    /// `String.trimAscii` (`Char.isWhitespace`: space, tab, CR, LF) off both ends.
    fn trim_ascii(s: &str) -> String {
        s.trim_matches([' ', '\t', '\r', '\n']).to_string()
    }
}

pub use initialize::{
    create_lean_action_workflow_port, init, init_pkg_port, new, validate_pkg_name_port,
};

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    /// `Lake.instInhabitedInitTemplate`
    #[lean_obj::lean_export("Lake.instInhabitedInitTemplate", module = "Lake.CLI.Init")]
    pub fn c_l_lake_instinhabitedinittemplate() -> u8 {
        0u8
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("WellFounded.opaqueFix₃._at_.String.Slice.contains._at_._private.Lake.CLI.Init.0.Lake.validatePkgName.spec_2.spec_2._redArg._closed_0._boxed_const_1", module = "Lake.CLI.Init")] pub c_l_wellfounded_opaquefix_u2083_at_00string_slice_contains_at_00_private_lake_cli_init_0_lake_validatepkgname_spec_2_spec_2_redarg_closed_0_boxed_const_1 "WellFounded.opaqueFix₃._at_.String.Slice.contains._at_._private.Lake.CLI.Init.0.Lake.validatePkgName.spec_2.spec_2._redArg._closed_0._boxed_const_1" = {
        let x_1 = 92u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("WellFounded.opaqueFix₃._at_.String.Slice.contains._at_._private.Lake.CLI.Init.0.Lake.validatePkgName.spec_2.spec_2._redArg._closed_1._boxed_const_1", module = "Lake.CLI.Init")] pub c_l_wellfounded_opaquefix_u2083_at_00string_slice_contains_at_00_private_lake_cli_init_0_lake_validatepkgname_spec_2_spec_2_redarg_closed_1_boxed_const_1 "WellFounded.opaqueFix₃._at_.String.Slice.contains._at_._private.Lake.CLI.Init.0.Lake.validatePkgName.spec_2.spec_2._redArg._closed_1._boxed_const_1" = {
        let x_1 = 47u32;
        boxed(x_1 as usize)
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "init/derived.rs"]
pub mod derived;
