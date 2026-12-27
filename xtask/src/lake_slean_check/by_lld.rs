//! Step 146 (spec 035 FR43): programs that `lld` links, stock Lean's linker, where the host has one. Which of two archives' functions
//! of one name a program gets, and whether the linker finds a function in an archive that stands before the code that calls it, is
//! as in stock Lean then. Where the package names a linker, where `LEAN_CC` names the compiler, where the host's `lld` is an old
//! one, where the compiler's own linker is a script, and where `lld` refuses an option that this one takes, the compiler's own links
//! the program, as before. And whichever linked it, a program that imports Lean finds the library of its own toolchain, though
//! `LD_LIBRARY_PATH` names stock Lean's (spec 035 FR10); and a program that a lakefile links from only the modules whose code it runs
//! asks for no other (spec 015 FR103). A compiler that names no library that unwinds the stack links programs, too: the clang in
//! official Lean's releases, and the host's own without its libraries (spec 035 FR45). And a program whose macros alone need `Lean`
//! is linked without it, by either linker (spec 035 FR10).

use super::write;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Three archives in different orders: `helper` is in two of them, and the third one calls it.
const ORDERS: [&str; 3] = [
    "-lone -lasks -lthree",
    "-lasks -lthree -lone",
    "-lone -lthree -lasks",
];

const SOURCES: [(&str, &str); 4] = [
    ("one", "unsigned helper(void) { return 1; }\n"),
    ("three", "unsigned helper(void) { return 3; }\n"),
    (
        "asks",
        "unsigned helper(void);\nunsigned asks(void *unit) { return helper(); }\n",
    ),
    (
        "calls",
        "unsigned asks(void *unit);\nint main(void) { return asks(0); }\n",
    ),
];

/// The compiler `cc` in the ways that a host can have it: with stock Lean's own `lld`, with an old one, with that `lld` where its own
/// linker is a script, and without an unwinder among the libraries that it names itself; and stock Lean's clang, which names none (and
/// is told where its own headers are, as stock's `leanc` tells it).
struct Compilers {
    with_lld: PathBuf,
    with_an_old_one: PathBuf,
    with_a_script: PathBuf,
    without_an_unwinder: PathBuf,
    stocks: PathBuf,
}

impl Compilers {
    fn make(dir: &Path, stocks_bin: &Path) -> Result<Compilers, String> {
        use std::os::unix::fs::PermissionsExt as _;
        let script = |name: &str, text: &str| {
            let at = dir.join(name);
            write(&at, &format!("#!/bin/sh\n{text}\n"))?;
            let mode = std::fs::Permissions::from_mode(0o755);
            std::fs::set_permissions(&at, mode).map_err(|e| format!("{}: {e}", at.display()))?;
            Ok::<_, String>(at)
        };
        let finds = |bin: &str| format!("exec cc -B'{}' \"$@\"", dir.join(bin).display());
        script("scripts/ld", "exec ld \"$@\"")?;
        write(&dir.join("bin/a"), "")?;
        for bin in ["bin", "scripts"] {
            let at = dir.join(bin).join("ld.lld");
            crate::util::symlink_any(&stocks_bin.join("ld.lld"), &at)
                .map_err(|e| format!("{}: {e}", at.display()))?;
        }
        let old = "case \" $* \" in *' -Wl,--version '*) echo 'LLD 14.0.0 (compatible with GNU linkers)'; exit;; esac";
        Ok(Compilers {
            with_lld: script("cc-with-lld", &finds("bin"))?,
            with_an_old_one: script("cc-with-an-old-lld", &format!("{old}\n{}", finds("bin")))?,
            with_a_script: script("cc-with-a-script", &finds("scripts"))?,
            without_an_unwinder: script(
                "cc-without-an-unwinder",
                &format!("{} -nodefaultlibs -lc -lgcc", finds("bin")),
            )?,
            stocks: script(
                "stocks-clang",
                &format!(
                    "exec '{0}/clang' -isystem '{0}/../include/clang' \"$@\"",
                    stocks_bin.display()
                ),
            )?,
        })
    }
}

/// A package whose program says what `asks` does, linked with `args`; and the archives in its directory, with the object of a C
/// program that returns it.
fn package(d: &Path, args: &str) -> Result<(), String> {
    let args: Vec<String> = args.split(' ').map(|a| format!("\"{a}\"")).collect();
    let lakefile = format!(
        "name = \"p\"\n[[lean_exe]]\nname = \"p\"\nmoreLinkArgs = [\"-L.\", {}]\n",
        args.join(", ")
    );
    write(&d.join("lakefile.toml"), &lakefile)?;
    let main =
        "@[extern \"asks\"] opaque asks : Unit → UInt32\ndef main : IO UInt32 := return asks ()\n";
    write(&d.join("p.lean"), main)?;
    let run = |args: &[&str]| {
        let ran = Command::new(args[0])
            .args(&args[1..])
            .current_dir(d)
            .status();
        match ran.map_err(|e| format!("{args:?}: {e}"))? {
            ended if ended.success() => Ok(()),
            ended => Err(format!("{args:?}: {ended}")),
        }
    };
    for (name, text) in SOURCES {
        write(&d.join(format!("{name}.c")), text)?;
        run(&["cc", "-c", "-fPIC", &format!("{name}.c")])?;
        run(&["ar", "rcs", &format!("lib{name}.a"), &format!("{name}.o")])?;
    }
    Ok(())
}

/// A package whose lakefile links a program from two of its three modules: the third one has what the second one runs as it's
/// compiled, and only their initializers ask for its own.
const SOME_MODULES: [(&str, &str); 4] = [
    (
        "lakefile.lean",
        "import Lake\nopen Lake DSL System\npackage p\nlean_lib Other\nlean_lib Used\nlean_lib Main\n@[default_target]\n\
         target p pkg : FilePath := do\n  let mut objs : Array (Job FilePath) := #[]\n  for n in [`Main, `Used] do\n    \
         let some m ← findModule? n | error s!\"no module {n}\"\n    objs := objs.push (← m.o.fetch)\n  \
         buildLeanExe (pkg.buildDir / \"bin\" / \"p\") objs #[]\n",
    ),
    (
        "Other.lean",
        "module\npublic meta import Lean\npublic meta def Other.twice (n : Nat) : Nat := n * 2\nsyntax \"other \" num : term\n\
         macro_rules | `(other $n) => `($n + 1)\n",
    ),
    (
        "Used.lean",
        "module\npublic meta import Other\npublic def Used.f (n : Nat) : Nat := n + (other 1)\n",
    ),
    (
        "Main.lean",
        "module\nimport Used\npublic def main (a : List String) : IO UInt32 := return (Used.f a.length).toUInt32\n",
    ),
];

/// A function that every program with a part of Lean in it has a name for: within it, or asked of `libleanshared` (spec 035 FR10, FR51).
const LEANS: &str = "initialize_Lean";

/// A program whose macros need Lean, and nothing else of it does.
const OF_A_MACRO: &str = "module
meta import Lean
syntax \"seven\" : term
macro_rules | `(seven) => return Lean.Syntax.mkNumLit \"7\"
macro \"twice! \" n:term : term => `($n + $n)
public def main : IO UInt32 := return seven + twice! 4
";

/// One that calls a function of Lean's as well.
const OF_LEAN: &str = "module
meta import Lean
import Lean.Data.Json
macro \"twice! \" n:term : term => `($n + $n)
public def main : IO UInt32 := return (Lean.Json.mkObj [(\"a\", 1)]).compress.length.toUInt32 + twice! 4
";

/// What the program returns that `args` of `tool` link in `d`, both with `env`, and whether `lld` linked it; or that they fail, and
/// what they say.
fn links(
    tool: &Path,
    args: &[&str],
    d: &Path,
    env: &[(&str, &str)],
) -> Result<(String, bool), String> {
    let ran = Command::new(tool)
        .args(args)
        .current_dir(d)
        .env_remove("LEAN_CC")
        .env_remove("LEAN_SYSROOT")
        .envs(env.iter().copied())
        .output()
        .map_err(|e| format!("{}: {e}", tool.display()))?;
    if !ran.status.success() {
        let says = String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned();
        return Ok((format!("fails:\n{says}"), false));
    }
    let made = [".lake/build/bin/p", "p"].map(|p| d.join(p));
    let program = made.iter().find(|p| p.is_file());
    let program = program.ok_or_else(|| format!("no program in {}", d.display()))?;
    let err = |e: std::io::Error| format!("{}: {e}", program.display());
    let ran = Command::new(program).envs(env.iter().copied()).output();
    let ran = ran.map_err(err)?;
    let bytes = std::fs::read(program).map_err(err)?;
    let by_lld = (bytes.windows(12)).any(|w| w == b"Linker: LLD ");
    let says = String::from_utf8_lossy(&ran.stderr);
    Ok((format!("returns {:?}{says}", ran.status.code()), by_lld))
}

/// What's wrong with how `lake` and the `leanc` beside it link programs, beside stock Lean's.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stocks = super::reference_lake()?;
    let host = Compilers::make(scratch, stocks.parent().expect("a toolchain's `bin`"))?;
    let new = host.with_lld.to_string_lossy();
    let old = host.with_an_old_one.to_string_lossy();
    let script = host.with_a_script.to_string_lossy();
    let mut wrong = Vec::new();
    let mut asked = 0;
    let mut ask = |tool: &str, link: &str, compiler: &[(&str, &str)], by_lld: bool| {
        let (ours, stock) = (["ours", "stock"])
            .map(|of| scratch.join(format!("{asked}-{of}")))
            .into();
        asked += 1;
        let of_leanc: Vec<&str> = ["-o", "p", "calls.o", "-L."]
            .into_iter()
            .chain(link.split(' '))
            .collect();
        let args = match tool {
            "lake" => &["build", "p"][..],
            _ => &of_leanc,
        };
        let run = |lake: &Path, d: &Path, env: &[(&str, &str)]| {
            package(d, link)?;
            links(&lake.with_file_name(tool), args, d, env)
        };
        let (slean, was_lld) = run(lake, &ours, &[&[sysroot], compiler].concat())?;
        // (stock Lean's linker takes no option that only another one has)
        let should = match by_lld {
            true => run(&stocks, &stock, &[])?.0,
            false => "returns Some(1)".to_string(),
        };
        if slean != should || was_lld != by_lld {
            wrong.push(format!(
                "{tool}, `{link}`, by {compiler:?}: {slean}, linked by `lld`: {was_lld}\n  it should be: {should}, {by_lld}"
            ));
        }
        Ok::<_, String>(())
    };
    for tool in ["lake", "leanc"] {
        for order in ORDERS {
            ask(tool, order, &[("CC", &new)], true)?;
        }
        for (its_own, compiler) in [
            ("-lasks -lone -fuse-ld=bfd", &[("CC", &*new)][..]),
            ("-lasks -lone -Wl,--dynamic-list-data", &[("CC", &*new)]),
            ("-lasks -lone", &[("CC", &*old)]),
            ("-lasks -lone", &[("CC", &*script)]),
            // (the host's as well, but it's the user who says so)
            ("-lasks -lone", &[("CC", &*new), ("LEAN_CC", &*new)]),
        ] {
            ask(tool, its_own, compiler, false)?;
        }
        for compiler in [&host.without_an_unwinder, &host.stocks] {
            let compiler = compiler.to_string_lossy();
            ask(tool, "-lone -lthree -lasks", &[("CC", &*compiler)], true)?;
        }
    }
    for (compiler, by_lld) in [(&new, true), (&script, false)] {
        let some = |lake: &Path, whose: &str, env: &[(&str, &str)]| {
            let d = scratch.join(format!("some-{by_lld}-{whose}"));
            for (file, text) in SOME_MODULES {
                write(&d.join(file), text)?;
            }
            links(lake, &["build"], &d, env)
        };
        let (slean, was_lld) = some(lake, "ours", &[sysroot, ("CC", compiler)])?;
        let (should, _) = some(&stocks, "stock", &[])?;
        if slean != should || was_lld != by_lld {
            wrong.push(format!(
                "a program linked from some of its modules, by {compiler}: {slean}, linked by `lld`: {was_lld}\n  it should be: \
                 {should}, {by_lld}"
            ));
        }
    }
    // spec 035 FR10: programs with `meta import Lean`, of which one's macros alone need it, and another's own code does.
    for (compiler, name) in [(&new, "lld"), (&script, "its own linker")] {
        for (needs, main) in [(false, OF_A_MACRO), (true, OF_LEAN)] {
            let made = |lake: &Path, whose: &str, env: &[(&str, &str)]| {
                let d = scratch.join(format!("macro-{}-{needs}-{whose}", name.replace(' ', "-")));
                package(&d, "-lone")?;
                write(&d.join("p.lean"), main)?;
                let (says, _) = links(lake, &["build", "p"], &d, env)?;
                let program = std::fs::read(d.join(".lake/build/bin/p")).unwrap_or_default();
                let named = (program.windows(LEANS.len())).any(|w| w == LEANS.as_bytes());
                Ok::<_, String>((says, named))
            };
            let (says, named) = made(lake, "ours", &[sysroot, ("CC", compiler)])?;
            let (should, _) = made(&stocks, "stock", &[])?;
            if says != should || named != needs {
                wrong.push(format!(
                    "a program with `meta import Lean`, by {name}: {says}, with `{LEANS}` in it: {named}\n  it should be: {should}, {needs}"
                ));
            }
        }
    }
    let stocks_library = crate::util::lean_sysroot()?.join("lib/lean");
    for (compiler, by_lld) in [(&new, true), (&script, false)] {
        let d = scratch.join(format!("lean-{by_lld}"));
        package(&d, "-lone")?;
        // (`Array.mkEmpty` calls a function of the library's that stock Lean's lacks)
        let main = "import Lean\ndef main (a : List String) : IO UInt32 := do\n  \
                    return ((Array.mkEmpty (a.length + 1)).push 1).size.toUInt32\n";
        write(&d.join("p.lean"), main)?;
        let stocks = ("LD_LIBRARY_PATH", &*stocks_library.to_string_lossy());
        let env = [sysroot, ("CC", compiler), stocks];
        let (slean, was_lld) = links(lake, &["build", "p"], &d, &env)?;
        if slean != "returns Some(1)" || was_lld != by_lld {
            wrong.push(format!(
                "a program that imports Lean, by {compiler}, with {stocks:?}: {slean}, linked by `lld`: {was_lld}"
            ));
        }
    }
    Ok(wrong)
}
