//! Step 109 (spec 044 FR45): a module built in Lake's process starts with what `lean` starts with, and
//! nothing that Lake's own modules registered: every table of Lean's (attributes, parsers,
//! elaborators, macros, options, extensions, linters, trace classes…) is written out by the module, name
//! by name, and compared with what `lean` alone writes. A package may take the names Lake's
//! attributes have, one that imports Lake gets them, once, its modules find what `lean` finds of Lake's
//! functions and constants, in Lake's process and beside Lake's own use of them, and one whose modules are
//! Lake's own runs theirs.

use slean_oracle::toolchain::users_command;
use std::path::Path;

const TABLES: &str = include_str!("../../../tests/session-tables/Tables.lean");

/// A workspace: its files, and the modules that need a `lean` of their own.
type Workspace = (
    &'static [(&'static str, &'static str)],
    &'static [&'static str],
);

/// A package that takes Lake's names, and imports Lake's modules.
const USERS: Workspace = (
    &[
        // (Lake's own session elaborates this one, with Lake's compiled code and what it has set)
        (
            "lakefile.lean",
            "import Lake\nopen Lake DSL\npackage n\n@[default_target] lean_lib N where globs := #[.submodules `N]\nlibrary_facet mine (_lib) : Nat := return .pure 1\n",
        ),
        (
            "N/Plain.lean",
            "@[script] def x := 1\n@[default_target] def y := 1\n",
        ),
        (
            "N/Declares.lean",
            "import Lean\nopen Lean\ninitialize targetAttr : TagAttribute ← registerTagAttribute `target \"mine\"\ninitialize scriptAttr : TagAttribute ← registerTagAttribute `script \"mine too\"\ninitialize packageAttr : TagAttribute ← registerTagAttribute `package \"and mine\"\ninitialize dirExt : EnvExtension Nat ← registerEnvExtension (pure 3)\nregister_option package.name : Nat := { defValue := 3 }\n",
        ),
        (
            "N/Uses.lean",
            "import N.Declares\n@[target] def a := 1\n@[script] def b := 1\n@[package] def c := 1\nopen Lean in\nrun_cmd logInfo m!\"{targetAttr.hasTag (← getEnv) ``a} {scriptAttr.hasTag (← getEnv) ``b} {scriptAttr.hasTag (← getEnv) ``a} {dirExt.getState (← getEnv)}\"\n",
        ),
        (
            "N/ImportsLake.lean",
            "import Lake\nopen Lake DSL\n@[default_target] def y := 1\n#check (Lake.scriptAttr : OrderedTagAttribute)\nopen Lean in\nrun_cmd logInfo m!\"{(← getBuiltinAttributeNames).length} {(← persistentEnvExtensionsRef.get).size}\"\n#eval (Lake.scriptAttr.attr.name)\n#eval Lake.Glob.one `A\npackage foo\n",
        ),
        // imports it through another module
        (
            "N/Through.lean",
            "import N.ImportsLakeToo\nopen Lean in\nrun_cmd logInfo m!\"{(← getBuiltinAttributeNames).length} {isAttribute (← getEnv) `script}\"\n#check __name__\n",
        ),
        ("N/ImportsLakeToo.lean", "import Lake.DSL\ndef fine := 1\n"),
        // one that initializes only constants
        (
            "N/Constants.lean",
            "import Lean.Elab.Command\nimport Lake.Util.Binder\nopen Lean Elab Command\nrun_cmd do\n  let b ← `(Lake.binder| (x y : Nat))\n  logInfo m!\"{b.raw.getKind}\"\n#eval (repr (default : Lake.BinderSyntaxView)).pretty.length\n",
        ),
        // one that initializes nothing
        (
            "N/Casing.lean",
            "import Lake.Util.Casing\n#eval Lake.toUpperCamelCaseString \"a_module\"\n",
        ),
        // those that every import of Mathlib has
        (
            "N/OfMathlib.lean",
            "import Lake.Config.Glob\nimport Lake.Util.Version\nimport Lake.Build.Trace\n#eval (Lake.StdVer.parse \"1.2.3-x\").toOption.map toString\n#eval (Lake.Glob.submodules `A).matches `A.B\n#eval (default : Lake.StdVer).toString\n#eval Lake.Hash.nil.hex\n#eval show IO _ from do return (← Lake.getFileMTime \"lakefile.lean\").sec > 0\n",
        ),
        // constants and functions of all of Lake
        (
            "N/Calls.lean",
            "import Lake\nopen Lake\n#eval (initFacetConfigs.toList.map (·.1)).toArray.size\n#eval (initFacetConfigs.toList.map (·.1)).take 4\n#eval platformTrace.hash.hex\n#eval versionString\n#eval uiVersionString\n#eval nameToSharedLib \"x\"\n#eval defaultLakeDir\n#eval show IO _ from do return (← computeTextFileHash \"lakefile.lean\").hex\n#eval (LogLevel.ofString? \"info\").isSome\n#eval (Glob.one `A).matches `A.B\n",
        ),
        // What an initializer of Lake's has set, `lean` has not: evaluating it ends the file. (Lake's own
        // session has the attribute, and the imports its `lakefile.lean` had.)
        (
            "N/Attribute.lean",
            "import Lake\nopen Lean\n#eval show CoreM Bool from return Lake.targetAttr.hasTag (← getEnv) `x\n",
        ),
        (
            "N/Imports.lean",
            "import Lake.Load.Lean.Elab\n#eval show IO Unit from do\n  let env ← Lake.importModulesUsingCache #[`Lake] {} 1024\n  IO.println s!\"{env.header.moduleNames.size}\"\n",
        ),
    ],
    &[],
);

/// Lean's own package, whose declarations have no package in their compiled names: a parser of
/// Lake's, changed. The module's is the one its commands use, not the one `lake` was compiled with.
const LEANS: Workspace = (
    &[
        (
            "lakefile.toml",
            "name = \"n\"\nbootstrap = true\ndefaultTargets = [\"Lake\"]\n\n[[lean_lib]]\nname = \"Lake\"\nroots = [\"Lake.DSL.Mine\"]\n",
        ),
        (
            "Lake/DSL/Mine.lean",
            "import Lean.Elab.Command\nopen Lean Elab Command\nnamespace Lake.DSL\nsyntax identOrStr := ident <|> num\nrun_cmd do\n  let x ← `(identOrStr| 12)\n  logInfo m!\"{x.raw.getKind}\"\nrun_cmd do\n  let x ← `(identOrStr| \"a\")\n  logInfo m!\"{x.raw.getKind}\"\n",
        ),
    ],
    &["Mine"],
);

/// Where a build in `dir` logs the modules it runs in a `lean` of their own.
fn log(dir: &Path) -> std::path::PathBuf {
    dir.join("own.log")
}

/// What a file ends with that evaluates what `lean` can't.
const ABORTS: &str = "'unreachable' code was reached";

/// What a build of `workspace` in `dir` says of each module, without its times and its order.
fn build(
    dir: &Path,
    workspace: &Workspace,
    lake: &Path,
    env: &[(&str, &str)],
) -> Result<Vec<String>, String> {
    for (name, text) in workspace.0 {
        super::write(&dir.join(name), text)?;
    }
    let out = users_command(lake)
        .arg("build")
        .current_dir(dir)
        .env("SLEAN_CDN", "0")
        .env("SLEAN_LOG", format!("own-process={}", log(dir).display()))
        .envs(env.iter().copied())
        .output()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    // (Lake prints a module's lines where it built the module, in any order)
    let mut lines: Vec<String> = text
        .lines()
        .filter(|l| {
            let said = [".lean:", "Lean exited with code", ABORTS];
            l.starts_with("  ") || said.iter().any(|s| l.contains(s))
        })
        .filter(|l| !l.starts_with("trace:"))
        // (what the C++ library says around it is each one's own)
        .map(|l| l.find(ABORTS).map_or(l, |i| &l[i..]).to_string())
        .collect();
    lines.sort_unstable();
    lines.push(format!("{:?}", out.status.code()));
    Ok(lines)
}

/// What differs in `workspace` from stock Lean's Lake, whose modules have a process each.
fn builds_wrong(
    scratch: &Path,
    workspace: &Workspace,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    let stock = super::reference_lake()?;
    let right = build(&scratch.join("stock"), workspace, &stock, &[])?;
    if right.len() < 2 {
        return Err(format!("stock Lean says nothing of {:?}", workspace.0));
    }
    for (name, threads) in [("slean", None), ("one-thread", Some("1"))] {
        let mut env = vec![sysroot];
        env.extend(threads.map(|n| ("LEAN_NUM_THREADS", n)));
        let dir = scratch.join(name);
        let own = build(&dir, workspace, lake, &env)?;
        let log = std::fs::read_to_string(log(&dir)).unwrap_or_default();
        let mut left: Vec<&str> = log
            .lines()
            .filter_map(|l| l.split_once(".lean: ")?.0.rsplit(['/', '\\']).next())
            .collect();
        left.sort_unstable();
        if left != workspace.1 {
            wrong.push(format!("{name}: in a `lean` of their own: {log}"));
        }
        for l in own.iter().filter(|l| !right.contains(l)) {
            wrong.push(format!("{name} only: {l}"));
        }
        for l in right.iter().filter(|l| !own.contains(l)) {
            wrong.push(format!("stock Lean only ({name}): {l}"));
        }
    }
    Ok(wrong)
}

/// The tables a module `T.lean` has under `lake build` that differ from those it has under `lean` alone,
/// in a workspace configured by `lakefile`.
fn tables_wrong(
    dir: &Path,
    lake: &Path,
    lakefile: (&str, &str),
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    super::write(&dir.join(lakefile.0), lakefile.1)?;
    super::write(&dir.join("T.lean"), TABLES)?;
    let run = |args: &[&str], to: &str| -> Result<Vec<String>, String> {
        let to = dir.join(to);
        let out = users_command(lake)
            .args(args)
            .current_dir(dir)
            .env("SLEAN_CDN", "0")
            .env("TABLES", &to)
            .envs([sysroot])
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        let all = String::from_utf8_lossy(&out.stdout).into_owned();
        let read =
            std::fs::read_to_string(&to).map_err(|e| format!("{}: {e}: {all}", to.display()))?;
        if !all.contains(" tables, 0 not read") {
            return Err(format!("not every table was read: {all}"));
        }
        // (where Lean finds modules, which an entry of its search path names)
        let kept = |l: &&str| !l.contains("searchPathRef") && !l.contains("oleanRootCacheRef");
        Ok(read.lines().filter(kept).map(str::to_string).collect())
    };
    let alone = run(&["env", "lean", "T.lean"], "alone")?;
    let built = run(&["build", "T"], "built")?;
    if alone.len() < 90 {
        return Err(format!("only {} tables", alone.len()));
    }
    let differ = alone.iter().zip(&built).filter(|(a, b)| a != b);
    let mut wrong: Vec<String> = differ
        .map(|(a, b)| {
            let name = b.split(':').next().unwrap_or_default();
            let more: Vec<&str> = b.split(", ").filter(|e| !a.contains(e)).take(8).collect();
            format!("{}: {name} has {more:?} under lake build", lakefile.0)
        })
        .collect();
    if alone.len() != built.len() {
        wrong.push(format!("{} and {} tables", alone.len(), built.len()));
    }
    Ok(wrong)
}

/// What differs from stock Lean's Lake, whose modules have a process each, and from `lean` alone.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    for lakefile in [
        (
            "lakefile.toml",
            "name = \"t\"\n\n[[lean_lib]]\nname = \"T\"\n",
        ),
        (
            "lakefile.lean",
            "import Lake\nopen Lake DSL\npackage t\nlean_lib T\n",
        ),
    ] {
        wrong.extend(tables_wrong(
            &scratch.join(lakefile.0),
            lake,
            lakefile,
            sysroot,
        )?);
    }
    for (name, workspace) in [("users", USERS), ("leans", LEANS)] {
        let dir = scratch.join(name);
        wrong.extend(builds_wrong(&dir, &workspace, lake, sysroot)?);
    }
    Ok(wrong)
}
