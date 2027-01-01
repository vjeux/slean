//! Step 143 (spec 035 FR41): commands of `leanc`, and Lake's link of a program with C sources and response files, which do what
//! stock Lean's do: whether they end well, which files they leave, and what the program returns. slean's compiles a program's
//! sources before it links it, to see what the program needs. And programs without a `main` (FR46): what they print.

use super::write;
use std::collections::BTreeSet;
use std::path::Path;
use std::process::{Command, Stdio};

/// The C program that reads a constant of `Init`'s.
const READS: &str = "reads.c";

/// Whether stock Lean's `leanc` links with `-lm`, and compiles what includes `lean.h`. (On a Mac it does neither: of the system's libraries and headers it has few, and no
/// `stdint.h` among them.)
const HAS_THE_SYSTEMS: bool = !cfg!(target_vendor = "apple");

/// The commands, each in a directory of its own with the files of [`directory`].
const COMMANDS: &[&str] = &[
    // The program's name, and the sources': two of one name, in another language, one that isn't there or is wrong.
    "five.c -o p",
    "five.c",
    "five.c -o not/there/p",
    "one/x.c two/x.c -o p",
    "six.s -o p",
    "seven.S -o p",
    "-x c text -o p",
    "-x c text -x none calls.o -o p",
    "missing.c -o p",
    "wrong.c -o p",
    "wrong.c five.c -o p",
    // Its options.
    "-O0 -g five.c -o p",
    "-Iinclude includes.c -o p",
    "-DR=9 defined.c -o p",
    "-MMD -MF d five.c -o p",
    "-MMD five.c -o p",
    "--output p five.c",
    "--language=c text --output=p",
    "@args -o p",
    // The commands that link nothing.
    "--version",
    "-print-search-dirs",
    "-dumpmachine five.c -o p",
    "-v",
    "-c five.c -o five.o",
    "-c five.c one/x.c",
    "-S five.c -o five.s",
    "-E five.c -o five.i",
    "-M five.c -o d",
    "-fsyntax-only five.c -o p",
    "-shared -fPIC eleven.c -o l.so",
    // What it is linked with.
    "calls.o eleven.o -o p",
    "calls.c eleven.o -o p",
    "calls.o -Wl,eleven.o -o p",
    "calls.o -L. -leleven -o p",
    "calls.o -L. -l:eleven.o -o p",
    "calls.o script -o p",
    "calls.o -o p",
    "five.c -lm -o p",
    "five.c missing.o -o p",
    "-leanshared five.c -o p",
    // Without a `main`: the program is `leanexport` (spec 035 FR46).
    "eleven.c -o p",
    "eleven.o calls.o -o p",
    "-x c text -Dcalls -o p",
    "-shared eleven.o -o l.so",
    "-MMD -MF d -x c text -Dcalls -o p",
    // (a constant of `Init`'s that slean's library doesn't have, in a program that calls no `lean_initialize`: spec 035 FR10. On
    // macOS nobody computes it there: it isn't asked.)
    "-leanshared -lleanshared -Wl,-rpath,{lib} reads.c -o p",
    // (whose sources stay in the link's own command, with a language in force to its end)
    "-leanshared -lleanshared -Wl,-rpath,{lib} -MMD -MF d -x c reads.c -o p",
];

fn directory(d: &Path) -> Result<(), String> {
    let returns = |register: &str, n: u32| match cfg!(target_arch = "x86_64") {
        true => format!(" mov ${n}, %e{register}\n ret\n"),
        false => format!(" mov w0, #{n}\n ret\n"),
    };
    // (C's names have an underscore on a Mac)
    let main = match cfg!(target_vendor = "apple") {
        true => ".globl _main\n.p2align 2\n_main:\n",
        false => ".globl main\nmain:\n",
    };
    for (file, text) in [
        ("five.c", "int main(void) { return 5; }\n".to_string()),
        ("one/x.c", "int one(void) { return 1; }\n".into()),
        (
            "two/x.c",
            "int one(void);\nint main(void) { return one() + 1; }\n".into(),
        ),
        ("six.s", format!("{main}{}", returns("ax", 6))),
        (
            "seven.S",
            format!("#ifndef R\n{main}{}#endif\n", returns("ax", 7)),
        ),
        (
            "text",
            "int eleven(void) { return 8; }\n#ifndef calls\nint main(void) { return 8; }\n#endif\n"
                .into(),
        ),
        ("wrong.c", "int main(void) { return y; }\n".into()),
        (
            "includes.c",
            "#include \"ten.h\"\nint main(void) { return TEN; }\n".into(),
        ),
        ("include/ten.h", "#define TEN 10\n".into()),
        ("defined.c", "int main(void) { return R; }\n".into()),
        ("eleven.c", "int eleven(void) { return 11; }\n".into()),
        (
            "calls.c",
            "int eleven(void);\nint main(void) { return eleven(); }\n".into(),
        ),
        (
            READS,
            "#include <lean/lean.h>\nvoid lean_initialize_runtime_module(void);\nlean_object* initialize_Init(uint8_t);\n\
             extern lean_object* l_Lean_Grind_instCommRingUInt8;\nint main(void) {\n  lean_initialize_runtime_module();\n  \
             lean_dec(initialize_Init(1));\n  return l_Lean_Grind_instCommRingUInt8 ? 12 : 13;\n}\n"
                .into(),
        ),
        ("script", "INPUT(eleven.o)\n".into()),
        ("args", "\"five.c\" -O1\n".into()),
    ] {
        write(&d.join(file), &text)?;
    }
    for args in [
        &["cc", "-c", "-fPIC", "eleven.c", "calls.c"][..],
        &["ar", "rcs", "libeleven.a", "eleven.o"],
    ] {
        let made = Command::new(args[0])
            .args(&args[1..])
            .current_dir(d)
            .status()
            .map_err(|e| format!("{args:?}: {e}"))?;
        if !made.success() {
            return Err(format!("{args:?}: {made}"));
        }
    }
    Ok(())
}

fn files(d: &Path) -> Result<BTreeSet<String>, String> {
    let entries = std::fs::read_dir(d).map_err(|e| format!("{}: {e}", d.display()))?;
    let name = |e: std::fs::DirEntry| e.file_name().to_string_lossy().into_owned();
    Ok(entries.flatten().map(name).collect())
}

/// A package whose program is linked with C sources and the options of a response file. One of the sources includes `lean.h`, which each
/// of the two toolchains has in its own directory; what that one includes, stock Lean's compiler has only where it's told (`headers`).
fn package(d: &Path, headers: &Path) -> Result<(), String> {
    let headers = headers.display().to_string();
    let args = ["@flags", "-isystem", &headers, "eleven.c", "one.c"];
    let lakefile = format!(
        "name = \"p\"\ndefaultTargets = [\"p\"]\n[[lean_exe]]\nname = \"p\"\nmoreLinkArgs = {args:?}\n"
    );
    let main = "@[extern \"eleven\"] opaque eleven : Unit → UInt32\n@[extern \"one\"] opaque one : Unit → UInt32\n\
                def main : IO UInt32 := return eleven () + one ()\n";
    let (flags, one) = match HAS_THE_SYSTEMS {
        true => (
            "-lm -Wl,-rpath,/not/there\n",
            "#include <lean/lean.h>\nuint32_t one(lean_object *unit) { return lean_is_scalar(unit); }\n",
        ),
        false => (
            "-Wl,-rpath,/not/there\n",
            "unsigned one(void *unit) { return (unsigned long)unit & 1; }\n",
        ),
    };
    for (file, text) in [
        ("lakefile.toml", lakefile.as_str()),
        ("p.lean", main),
        ("flags", flags),
        ("eleven.c", "unsigned eleven(void *unit) { return 11; }\n"),
        ("one.c", one),
        (".lake/build/bin/kept", ""),
    ] {
        write(&d.join(file), text)?;
    }
    Ok(())
}

/// What a package's two programs whose root has no `main` print, one of which runs Lean code, and how they end: asked for a constant,
/// for a module that isn't there, and for nothing. And what the build says, for who reads a difference: it fails where the toolchain has no
/// `LeanExport`.
fn without_a_main(
    d: &Path,
    lake: &Path,
    sysroot: &[(&str, &str)],
) -> Result<(Vec<String>, String), String> {
    let programs = [
        ("n", "NoMain", ""),
        ("i", "Empty", "supportInterpreter = true\n"),
    ];
    let mut lakefile = String::from("name = \"w\"\ndefaultTargets = [\"n\", \"i\"]\n");
    for (name, root, more) in programs {
        lakefile += &format!("[[lean_exe]]\nname = \"{name}\"\nroot = \"{root}\"\n{more}");
    }
    let mains = "def Not.main : IO Unit := return\n";
    for (file, text) in [
        ("lakefile.toml", &*lakefile),
        ("NoMain.lean", mains),
        ("Empty.lean", ""),
    ] {
        write(&d.join(file), text)?;
    }
    // (`leanexport` asks the `lean` on the path where Lean's modules are)
    let bin = lake.parent().unwrap_or(lake).to_path_buf();
    let path = std::env::var_os("PATH").unwrap_or_default();
    let path = std::env::join_paths(std::iter::once(bin).chain(std::env::split_paths(&path)));
    let path = path.map_err(|e| e.to_string())?;
    let run = |program: &Path, args: &[&str]| {
        let mut command = Command::new(program);
        command.args(args).current_dir(d).env("PATH", &path);
        let ran = command.envs(sysroot.iter().copied()).output();
        ran.map_err(|e| format!("{}: {e}", program.display()))
    };
    let built = run(lake, &["build"])?;
    let mut does = vec![format!("{}", built.status)];
    let says = String::from_utf8_lossy(&[built.stdout, built.stderr].concat()).into_owned();
    if !built.status.success() {
        return Ok((does, says));
    }
    for (name, ..) in programs {
        let program = d.join(".lake/build/bin").join(name);
        for args in [&["Init.Prelude", "--", "Nat.add"][..], &["NotThere"], &[]] {
            let ran = run(&program, args)?;
            // (which directories have no module, each toolchain says of its own)
            let why = String::from_utf8_lossy(&ran.stderr)
                .lines()
                .next()
                .unwrap_or("")
                .to_string();
            let out = String::from_utf8_lossy(&ran.stdout).into_owned();
            does.push(format!("{name} {args:?}: {}: {why}\n{out}", ran.status));
        }
    }
    Ok((does, says))
}

/// What the command `args` of `tool` does in the directory `d`, which files it leaves in `at` there and what the program among
/// them returns; and what it says, for who reads a difference.
fn does(
    tool: &Path,
    sysroot: &[(&str, &str)],
    args: &str,
    d: &Path,
    at: &str,
) -> Result<(String, String), String> {
    let at = d.join(at);
    let before = files(&at)?;
    let ran = Command::new(tool)
        .args(args.split(' '))
        .current_dir(d)
        .stdin(Stdio::null())
        .env_remove("LEAN_CC")
        .env_remove("LEAN_SYSROOT")
        .envs(sysroot.iter().copied())
        .output()
        .map_err(|e| format!("{}: {e}", tool.display()))?;
    let mut made: Vec<String> = files(&at)?.difference(&before).cloned().collect();
    // (slean's own library beside a program that calls Lean's functions, on macOS, where no program has them within it: DIFFERENCES.md)
    made.retain(|file| !cfg!(target_os = "macos") || !file.starts_with("SleanExeShim_"));
    let program = ["p", "a.out"]
        .map(|p| at.join(p))
        .into_iter()
        .find(|p| p.is_file());
    let returns = program.map(|p| Command::new(&p).status().map(|s| s.code()));
    let ends = ran.status.success();
    Ok((
        format!("ends well: {ends}, makes {made:?}, which returns {returns:?}"),
        String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned(),
    ))
}

pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stocks = super::reference_lake()?;
    let reads = |c: &str| c.contains(READS) && !cfg!(target_os = "linux");
    let asked = |c: &&&str| !reads(c) && (HAS_THE_SYSTEMS || !c.contains("-lm"));
    let commands = COMMANDS.iter().filter(asked).map(|c| ("leanc", *c));
    let mut wrong = Vec::new();
    for (i, (tool, args)) in commands.chain([("lake", "build")]).enumerate() {
        let run = |lake: &Path, sysroot: &[(&str, &str)], whose: &str| {
            let d = scratch.join(format!("{i}-{whose}"));
            let toolchain = lake.parent().and_then(Path::parent).unwrap_or(lake);
            let at = match tool {
                "lake" => package(&d, &toolchain.join("include/clang")).map(|()| ".lake/build/bin"),
                _ => directory(&d).map(|()| ""),
            }?;
            let tool = lake.with_file_name(tool);
            let lib = toolchain.join("lib/lean").display().to_string();
            does(&tool, sysroot, &args.replace("{lib}", &lib), &d, at)
        };
        let (stock, _) = run(&stocks, &[], "stock")?;
        let (slean, says) = run(lake, &[sysroot], "slean")?;
        if slean != stock {
            wrong.push(format!(
                "{tool} {args}\n  {slean}\n  stock Lean: {stock}\n{says}"
            ));
        }
    }
    let (stock, _) = without_a_main(&scratch.join("no-main-stock"), &stocks, &[])?;
    let (slean, says) = without_a_main(&scratch.join("no-main-slean"), lake, &[sysroot])?;
    if slean != stock {
        wrong.push(format!(
            "programs without a `main`: {slean:#?}\n  stock Lean: {stock:#?}\n{says}"
        ));
    }
    Ok(wrong)
}
