//! spec 010 FR67: the C library's math functions in what slean links. Lean declares the functions
//! of `Float` and `Float32` `@[extern]` to them (`cbrt`, `sinf`, ...), so their results are the C
//! library's. Rust's `compiler_builtins`, which every Rust link on Linux holds, defines some of the
//! same names, and its `cbrt` rounds differently: `Float32.cbrt` differed from Lean's on one input
//! in ten. So the toolchain's binary and library import the C library's, and its static runtime,
//! which programs link before the C library, defines none ([`problems`]).

use crate::platform::{is_elsewhere, made_for};
use object::read::{Object, ObjectSymbol};
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

/// The C library's functions of `double`s that Lean's `Float` calls or `compiler_builtins` defines;
/// each has a `float` one, its name with an `f` ([`is_c_math`]).
const FUNCTIONS: &[&str] = &[
    "acos", "acosh", "asin", "asinh", "atan", "atan2", "atanh", "cbrt", "ceil", "copysign", "cos",
    "cosh", "exp", "exp2", "fabs", "fdim", "floor", "fma", "fmax", "fmin", "fmod", "log", "log10",
    "log2", "pow", "rint", "round", "sin", "sinh", "sqrt", "tan", "tanh", "trunc",
];

/// The functions whose results differ between the C library and `compiler_builtins`, which slean's
/// binary and library call (`Float.cbrt`, `Float32.cbrt`): imported, they show that the C library's
/// functions came first in the link, whether or not the symbols of its own are stripped.
const WITNESSES: [&str; 2] = ["cbrt", "cbrtf"];

/// Whether `symbol` is one of the C library's math functions.
pub(crate) fn is_c_math(symbol: &str) -> bool {
    FUNCTIONS.contains(&symbol)
        || symbol
            .strip_suffix('f')
            .is_some_and(|s| FUNCTIONS.contains(&s))
}

/// The C math functions `f` defines, and those it imports. A Mach-O symbol's name starts with an
/// underscore C's has not. A Windows binary's are its import table's: the import library's stubs
/// have the functions' names, defined.
fn symbols<'a, R: object::ReadRef<'a>>(
    f: &object::File<'a, R>,
) -> Result<[BTreeSet<String>; 2], String> {
    let mut out = [BTreeSet::new(), BTreeSet::new()];
    if f.format() == object::BinaryFormat::Pe {
        for i in f.imports().map_err(|e| e.to_string())? {
            let i = i.map_err(|e| e.to_string())?;
            if let object::NameOrOrdinal::Name(n) = i.name()
                && let Ok(n) = std::str::from_utf8(n)
                && is_c_math(n)
            {
                out[1].insert(n.to_string());
            }
        }
        return Ok(out);
    }
    let apple = f.format() == object::BinaryFormat::MachO;
    for s in f.symbols().chain(f.dynamic_symbols()) {
        let Some(n) = s
            .name()
            .ok()
            .and_then(|n| if apple { n.strip_prefix('_') } else { Some(n) })
        else {
            continue;
        };
        if is_c_math(n) && (s.is_definition() || s.is_undefined()) {
            out[usize::from(s.is_undefined())].insert(n.to_string());
        }
    }
    Ok(out)
}

/// The members of the archive at `path` that define C math functions, with the functions.
fn members(path: &Path) -> Result<Vec<(String, BTreeSet<String>)>, String> {
    let err = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
    let data = std::fs::read(path).map_err(|e| err(&e))?;
    let archive = object::read::archive::ArchiveFile::parse(&data[..]).map_err(|e| err(&e))?;
    let mut out = Vec::new();
    for member in archive.members() {
        let member = member.map_err(|e| err(&e))?;
        // a member that is no object (Rust's metadata) defines nothing
        let Ok(f) = object::File::parse(member.data(&data[..]).map_err(|e| err(&e))?) else {
            continue;
        };
        let [defined, _] = symbols(&f).map_err(|e| err(&e))?;
        if !defined.is_empty() {
            out.push((String::from_utf8_lossy(member.name()).into_owned(), defined));
        }
    }
    Ok(out)
}

/// Takes the members that define C math functions out of the archive at `path`, with the archiver
/// `AR` names, else `ar`: `compiler_builtins` has one function a member, so that a program linked
/// with the archive gets its C library's. A member that defines another function too is refused.
pub fn drop_from_archive(path: &Path) -> Result<(), String> {
    let members = members(path)?;
    if members.is_empty() {
        return Ok(());
    }
    if let Some((name, functions)) = members.iter().find(|(_, f)| f.len() > 1) {
        return Err(format!(
            "{}: the member {name} defines {functions:?}, more than one function (spec 010 FR67)",
            path.display()
        ));
    }
    let ar = match is_elsewhere() {
        // (this machine's own reads no object of another processor's)
        true => "llvm-ar".into(),
        false => std::env::var("AR").unwrap_or_else(|_| "ar".into()),
    };
    let status = Command::new(&ar)
        .arg("d")
        .arg(path)
        .args(members.iter().map(|(name, _)| name))
        .status()
        .map_err(|e| format!("{ar}: {e}"))?;
    if !status.success() {
        return Err(format!("{ar} d {}: {status}", path.display()));
    }
    Ok(())
}

/// What is wrong with the math functions of the toolchain at `root`: its binary or its library
/// holds its own in place of the C library's, or its static runtime defines one.
pub fn problems(root: &Path) -> Result<Vec<String>, String> {
    let mut bad = Vec::new();
    for rel in [
        format!("bin/{}", made_for().program("lean")),
        if made_for().is_windows() {
            format!("bin/{}", crate::shared_lib::soname())
        } else {
            format!("lib/lean/{}", crate::shared_lib::soname())
        },
    ] {
        let path = root.join(&rel);
        if !path.is_file() {
            continue;
        }
        let file = std::fs::File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let cache = object::read::ReadCache::new(file);
        let f = object::File::parse(&cache).map_err(|e| format!("{}: {e}", path.display()))?;
        let [defined, imported] = symbols(&f).map_err(|e| format!("{}: {e}", path.display()))?;
        if !defined.is_empty() || !WITNESSES.iter().all(|w| imported.contains(*w)) {
            bad.push(format!(
                "{rel} has math functions of its own in place of the C library's ({}): was `-lm` \
                 not the first library of its link (engines/slean-cli/build.rs, spec 010 FR67)?",
                if defined.is_empty() {
                    "it does not import cbrt and cbrtf".to_string()
                } else {
                    defined.into_iter().collect::<Vec<_>>().join(", ")
                }
            ));
        }
    }
    let rel = format!("lib/lean/{}", crate::shared_lib::RT_STATIC);
    if root.join(&rel).is_file() {
        let defined: BTreeSet<String> = members(&root.join(&rel))?
            .into_iter()
            .flat_map(|(_, f)| f)
            .collect();
        if !defined.is_empty() {
            bad.push(format!(
                "{rel} defines C math functions ({}), which programs would call in place of the C \
                 library's (spec 010 FR67)",
                defined.into_iter().collect::<Vec<_>>().join(", ")
            ));
        }
    }
    Ok(bad)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR67: every C function Lean's `Float` and `Float32` declare (an `@[extern]` whose
    /// name is not one of `lean.h`'s) is one the checks look for.
    #[test]
    fn every_c_function_of_lean_s_floats_is_a_c_math_function() {
        let dir = crate::util::repo_root().join("stdlib/src/Init/Data/Float");
        let mut names = BTreeSet::new();
        for file in ["Float.lean", "Float32.lean"] {
            let text = std::fs::read_to_string(dir.join(file)).unwrap();
            for part in text.split("extern \"").skip(1) {
                let name = part.split('"').next().unwrap();
                if !name.starts_with("lean_") {
                    names.insert(name.to_string());
                }
            }
        }
        assert!(names.len() >= 50, "{names:?}");
        assert!(names.contains("cbrtf") && names.contains("pow"));
        for n in &names {
            assert!(is_c_math(n), "{n}");
        }
        assert!(!is_c_math("f") && !is_c_math("lean_float_add") && !is_c_math("cbrtff"));
    }

    /// spec 010 FR67: an archive loses the members that define C math functions and keeps the
    /// others; a member that would take another function with it is refused.
    #[cfg(target_os = "linux")]
    #[test]
    fn an_archive_loses_its_own_math_functions() {
        let dir = std::env::temp_dir().join(format!("slean-c-math-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let archive = |name: &str, sources: &[(&str, &str)]| {
            let lib = dir.join(name);
            let _ = std::fs::remove_file(&lib);
            for (member, text) in sources {
                let (c, o) = (dir.join("x.c"), dir.join(format!("{member}.o")));
                std::fs::write(&c, text).unwrap();
                let run = |cmd: &mut Command| assert!(cmd.status().unwrap().success());
                run(Command::new("cc")
                    .args(["-c", "-fno-builtin", "-o"])
                    .args([&o, &c]));
                run(Command::new("ar").arg("qc").args([&lib, &o]));
            }
            lib
        };
        let weak = "__attribute__((weak)) double cbrt(double x) { return x; }\n";
        let user = "double cbrt(double); double third(double x) { return cbrt(x); }\n";
        let lib = archive(
            "one.a",
            &[
                ("a_member_with_a_long_name_cbrt", weak),
                ("user", user),
                (
                    "floorf",
                    "__attribute__((weak)) float floorf(float x) { return x; }\n",
                ),
            ],
        );
        assert_eq!(members(&lib).unwrap().len(), 2);
        drop_from_archive(&lib).unwrap();
        assert!(members(&lib).unwrap().is_empty());
        let data = std::fs::read(&lib).unwrap();
        let left = object::read::archive::ArchiveFile::parse(&data[..]).unwrap();
        let names: Vec<_> = left
            .members()
            .map(|m| String::from_utf8_lossy(m.unwrap().name()).into_owned())
            .collect();
        assert_eq!(names, ["user.o"]);
        // nothing left to drop
        drop_from_archive(&lib).unwrap();
        let both = archive(
            "two.a",
            &[(
                "both",
                "double cbrt(double x) { return x; }\nfloat cbrtf(float x) { return x; }\n",
            )],
        );
        assert!(
            drop_from_archive(&both)
                .unwrap_err()
                .contains("more than one function")
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
