//! Port of Lake's `Lake.CLI.Init` (`src/lake/Lake/CLI/Init.lean`): the file templates of
//! `lake new` and `lake init`, the template names, and the configuration file for a template.
//! The constant files (the `.gitignore`, the basic and main sources, the CI workflows) and the
//! package initialization itself (`initPkg`, `init`, `new`) are the original's. Lake code is not
//! under a heartbeat budget.
//!
//! `InitTemplate`: 0 `std`, 1 `exe`, 2 `lib`, 3 `mathLax`, 4 `math`; `ConfigLang`: 0 `lean`,
//! 1 `toml`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};
use lean_types::containers::{BoxedApi, OptionApi};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name, NameView};
use lean_types::{Boxed, Option as LOption};

/// `toString` of a name (`Name.toString`, escaping by default).
fn name_str(n: &Name, escape: bool) -> String {
    lean_calls::init::data::to_string::name::to_string(n.clone(), escape)
        .as_str()
        .to_string()
}

/// `repr` of a string (`String.quote`).
fn repr(s: &str) -> String {
    lean_calls::init::data::repr::string_quote(LString::new(s))
        .as_str()
        .to_string()
}

fn lstr(s: String) -> LString {
    LString::new(&s)
}

fn lib_root_file(lib_name: &str, lib_root: &str) -> String {
    format!(
        "-- This module serves as the root of the `{lib_name}` library.\n\
         -- Import modules here that should be built as part of the library.\n\
         import {lib_root}.Basic\n"
    )
}

/// `Lake.libRootFileContents libName libRoot`.
pub fn lib_root_file_contents(lib_name: &LString, lib_root: &Name) -> LString {
    lstr(lib_root_file(lib_name.as_str(), &name_str(lib_root, true)))
}

/// `Lake.mathLibRootFileContents libRoot`.
pub fn math_lib_root_file_contents(lib_root: &Name) -> LString {
    lstr(format!("import {}.Basic\n", name_str(lib_root, true)))
}

/// `Lake.mainFileContents libRoot`.
pub fn main_file_contents(lib_root: &Name) -> LString {
    lstr(format!(
        "import {}\n\ndef main : IO Unit :=\n  IO.println s!\"Hello, {{hello}}!\"\n",
        name_str(lib_root, true)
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
pub fn std_lean_config_file_contents(pkg: &LString, lib_root: &LString, exe: &LString) -> LString {
    lstr(std_lean(pkg.as_str(), lib_root.as_str(), exe.as_str()))
}

/// `Lake.stdTomlConfigFileContents pkgName libRoot exeName`.
pub fn std_toml_config_file_contents(pkg: &LString, lib_root: &LString, exe: &LString) -> LString {
    lstr(std_toml(pkg.as_str(), lib_root.as_str(), exe.as_str()))
}

/// `Lake.exeLeanConfigFileContents pkgName exeName`.
pub fn exe_lean_config_file_contents(pkg: &LString, exe: &LString) -> LString {
    lstr(exe_lean(pkg.as_str(), exe.as_str()))
}

/// `Lake.exeTomlConfigFileContents pkgName exeName`.
pub fn exe_toml_config_file_contents(pkg: &LString, exe: &LString) -> LString {
    lstr(exe_toml(pkg.as_str(), exe.as_str()))
}

/// `Lake.libLeanConfigFileContents pkgName libRoot`.
pub fn lib_lean_config_file_contents(pkg: &LString, lib_root: &LString) -> LString {
    lstr(lib_lean(pkg.as_str(), lib_root.as_str()))
}

/// `Lake.libTomlConfigFileContents pkgName libRoot`.
pub fn lib_toml_config_file_contents(pkg: &LString, lib_root: &LString) -> LString {
    lstr(lib_toml(pkg.as_str(), lib_root.as_str()))
}

/// `Lake.mathLaxLeanConfigFileContents pkgName libRoot rev`.
pub fn math_lax_lean_config_file_contents(
    pkg: &LString,
    lib_root: &LString,
    rev: &LString,
) -> LString {
    lstr(math_lax_lean(pkg.as_str(), lib_root.as_str(), rev.as_str()))
}

/// `Lake.mathLaxTomlConfigFileContents pkgName libRoot rev`.
pub fn math_lax_toml_config_file_contents(
    pkg: &LString,
    lib_root: &LString,
    rev: &LString,
) -> LString {
    lstr(math_lax_toml(pkg.as_str(), lib_root.as_str(), rev.as_str()))
}

/// `Lake.mathLeanConfigFileContents pkgName libRoot rev`.
pub fn math_lean_config_file_contents(pkg: &LString, lib_root: &LString, rev: &LString) -> LString {
    lstr(math_lean(pkg.as_str(), lib_root.as_str(), rev.as_str()))
}

/// `Lake.mathTomlConfigFileContents pkgName libRoot rev`.
pub fn math_toml_config_file_contents(pkg: &LString, lib_root: &LString, rev: &LString) -> LString {
    lstr(math_toml(pkg.as_str(), lib_root.as_str(), rev.as_str()))
}

/// `Lake.readmeFileContents pkgName`.
pub fn readme_file_contents(pkg: &LString) -> LString {
    lstr(format!("# {}", pkg.as_str()))
}

/// `Lake.mathReadmeFileContents pkgName`.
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

/// `Lake.InitTemplate.ofString?`.
pub fn init_template_of_string_q(s: &LString) -> LOption<Boxed<u8>> {
    let t = match s.as_str() {
        "std" => 0,
        "exe" => 1,
        "lib" => 2,
        "math-lax" => 3,
        "math" => 4,
        _ => return LOption::none(),
    };
    LOption::some(Boxed::new(t))
}

fn escape_ident(id: &str) -> String {
    format!("«{id}»")
}

/// `Lake.escapeIdent id`: the identifier between `«` and `»`.
pub fn escape_ident_port(id: &LString) -> LString {
    lstr(escape_ident(id.as_str()))
}

/// `unreachable!` in `escapeName!` at `line`: Lean's panic message, then `""`.
fn unreachable_at(line: u32) -> String {
    let msg = format!(
        "PANIC at _private.Lake.CLI.Init.0.Lake.escapeName! Lake.CLI.Init:{line}:23: \
         unreachable code has been reached"
    );
    let r: LString =
        lean_calls::init::prelude::panic_core(&Inhabited::mk(LString::new("")), LString::new(&msg));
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
pub fn escape_name_port(n: &Name) -> LString {
    lstr(escape_name(n))
}

fn dotless(n: &Name) -> String {
    name_str(n, false).replace('.', "-")
}

/// `Lake.dotlessName name`: the unescaped name with `-` for its dots.
pub fn dotless_name(n: &Name) -> LString {
    lstr(dotless(n))
}

/// `Lake.InitTemplate.configFileContents tmp lang pkgName root leanVer?`.
pub fn config_file_contents(
    tmp: u8,
    lang: u8,
    pkg: &Name,
    root: &Name,
    ver: &LOption<Obj>,
) -> LString {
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
