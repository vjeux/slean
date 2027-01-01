//! Step 124 (spec 035 FR10): programs whose C calls a function of Lean's modules by its symbol, which stock Lean links
//! and runs, whether the program imports Lean or not; and programs with an archive whose unused member calls
//! one, which must stay self-contained unless every member is put in.

use super::write;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Functions of Lean's modules: a name for each, what C declares and what it calls. slean's `libleanshared` has the
/// first; the second is one that only Lean's compiler makes code for. The C of the last initializes Lean as the program or the library
/// is loaded, before `main`, and reads two constants that only Lean's compiler makes, there and later: one of `Init`'s, which is compiled
/// into slean's library (spec 035 FR50), and one of `Lean`'s, which the program's shim has.
const FUNCTIONS: [(&str, &str, &str); 3] = [
    (
        "has",
        "uint8_t l_Lean_Json_isNull(lean_object*);",
        "return l_Lean_Json_isNull(lean_box(0)) ? 7 : 8;",
    ),
    (
        "lacks",
        "lean_object* l_Lean_instOfNatLeanOptionValue(lean_object*);",
        "lean_object* v = l_Lean_instOfNatLeanOptionValue(lean_box(5));\n  uint32_t n = lean_unbox(lean_ctor_get(v, 0));\n  lean_dec(v);\n  return n;",
    ),
    (
        "loads",
        "void lean_initialize(void); void lean_initialize_runtime_module(void);\n\
         extern lean_object* l_Lean_Grind_instCommRingUInt8; extern lean_object* l_Lean_Core_instMonadLiftIOCoreM;\n\
         static uint32_t both(void) { return 10 * !!l_Lean_Grind_instCommRingUInt8 + !!l_Lean_Core_instMonadLiftIOCoreM; }\n\
         static uint32_t then;\n\
         __attribute__((constructor)) static void loaded(void) {\n  \
           lean_initialize_runtime_module();\n  lean_initialize();\n  then = both();\n}",
        "return 100 * then + both();",
    ),
];

/// What each program reads itself: an instance of `Init`'s that slean itself needs nothing of, a constant. (A program that imports nothing of
/// `Lean` never has all of it initialized. On Windows a shim is loaded with `Lean` where a library is linked against that, and on macOS with each program of these, so
/// what's read as such a one is loaded isn't asked there.)
const SUM: &str = "@[noinline] def rings (n : Nat) : List (Lean.Grind.CommRing UInt8) := if n = 5 then [] else [inferInstance]
@[noinline] def sum : List (Lean.Grind.CommRing UInt8) → UInt8\n  | r :: _ => r.toSemiring.toAdd.add 3 254\n  | [] => 0\n";

/// Where the C is: how it gets into a program. (The last is in a library that says nothing of who has what it calls, which only an ELF file may leave open: there the
/// linker gives it what the program has.)
const PLACES: &[(&str, &str)] = &[
    ("object", "moreLinkObjs := #[{f}.o]"),
    ("onlean", "moreLinkLibs := #[lib{f}onlean]"),
    #[cfg(target_os = "linux")]
    ("bare", "moreLinkLibs := #[lib{f}bare]"),
];

/// Those programs that call what slean has no native code for, and whose own link sees that: they have it within them, or where the toolchain has no parts, from slean's library.
const LACKING: [&str; 4] = [
    "object_lacks",
    "object_lacks_lean",
    "archive_whole",
    "archive_thin",
];

/// On macOS there's nothing to hold these two against: built by stock Lean they don't come to their answer there (Dec 31, 2026, a Mac with an ARM processor). So slean's have to say what the
/// C and [`SUM`] say, worked out by hand ([`BY_HAND`]). If stock Lean's do answer one day, the step says so.
const BY_HAND_ON_MACOS: [&str; 2] = ["onlean_lacks", "onlean_lacks_lean"];

/// What `lacks_answer` gives, the number that the C makes an option's value of, and [`SUM`]'s: (3 + 254) mod 256.
const BY_HAND: &str = "5 1";

/// The archive controls: programs that use one member of an archive whose other member calls a function that
/// slean's library lacks. The first two must have nothing of Lean's; the third puts every member in, and the fourth is thin.
const ARCHIVES: [&str; 4] = [
    "archive_named",
    "archive_lib",
    "archive_whole",
    "archive_thin",
];

/// The target of the object of `<f>.c`. (By the toolchain's own C compiler, which each system has. It hides what isn't exported by name, and `LEAN_EXPORT` does that where
/// `LEAN_EXPORTING` is defined alone.)
fn object(f: &str) -> String {
    format!(
        "\ntarget {f}.o pkg : FilePath := do\n  let src ← inputTextFile <| pkg.dir / \"{f}.c\"\n  buildLeanO (pkg.buildDir / \"{f}.o\") src #[] #[\"-fPIC\", \"-DLEAN_EXPORTING\"]\n"
    )
}

/// The package: a program for each function, place, and whether it imports Lean, named `<place>_<function>[_lean]`,
/// and [`ARCHIVES`].
fn package(ws: &Path) -> Result<Vec<String>, String> {
    let mut lakefile = String::from("import Lake\nopen System Lake DSL\npackage w\n");
    let mut programs = Vec::new();
    for (f, declaration, body) in FUNCTIONS {
        write(
            &ws.join(format!("{f}.c")),
            &format!(
                "#include <lean/lean.h>\n{declaration}\nLEAN_EXPORT uint32_t {f}_answer(lean_object* u) {{\n  {body}\n}}\n"
            ),
        )?;
        lakefile += &object(f);
        for (place, by, compiler) in [
            ("onlean", "buildLeanSharedLib", ""),
            ("bare", "buildSharedLib", " #[] #[] \"cc\" getLeanTrace"),
        ] {
            if PLACES.iter().any(|(its, _)| *its == place) {
                let name = format!("{f}{place}");
                lakefile += &format!(
                    "\ntarget lib{name} pkg : Dynlib := do\n  {by} \"{name}\" (pkg.sharedLibDir / nameToSharedLib \"{name}\") #[← {f}.o.fetch] #[]{compiler}\n"
                );
            }
        }
        let asked = |(place, _): &&(&str, &str)| {
            f != "loads" || cfg!(target_os = "linux") || cfg!(windows) && *place == "object"
        };
        for (place, gets) in PLACES.iter().filter(asked) {
            // (stock Lean 4.33.1 ends a program that initializes all of Lean twice)
            let imports = [("", ""), ("_lean", "import Lean\n")];
            let imports = imports.into_iter().take(if f == "loads" { 1 } else { 2 });
            for (suffix, import) in imports {
                let program = format!("{place}_{f}{suffix}");
                lakefile += &format!(
                    "\n@[default_target]\nlean_exe {program} where\n  root := `Root_{program}\n  {}\n",
                    gets.replace("{f}", f)
                );
                write(
                    &ws.join(format!("Root_{program}.lean")),
                    &format!(
                        "{import}@[extern \"{f}_answer\"] opaque answer : Unit → UInt32\n{SUM}def main (args : List String) : IO Unit := IO.println s!\"{program} {{answer ()}} {{sum (rings args.length)}}\"\n"
                    ),
                )?;
                programs.push(program);
            }
        }
    }
    write(
        &ws.join("control_used.c"),
        "#include <lean/lean.h>\nLEAN_EXPORT uint32_t control_answer(lean_object* u) { return 3; }\n",
    )?;
    write(
        &ws.join("control_unused.c"),
        "#include <lean/lean.h>\nlean_object* l_Lean_instOfNatLeanOptionValue(lean_object*);\nLEAN_EXPORT uint32_t control_unused(lean_object* u) {\n  lean_object* v = l_Lean_instOfNatLeanOptionValue(lean_box(5));\n  uint32_t n = lean_unbox(lean_ctor_get(v, 0));\n  lean_dec(v);\n  return n;\n}\n",
    )?;
    lakefile.extend(["control_used", "control_unused"].map(object));
    lakefile += "\ntarget libcontrol pkg : FilePath := do\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"control\" true) #[← control_used.o.fetch, ← control_unused.o.fetch]\n";
    lakefile += "\ntarget libthin pkg : FilePath := do\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"thin\" true) #[← lacks.o.fetch, ← control_unused.o.fetch] (thin := true)\n";
    let whole = if cfg!(target_vendor = "apple") {
        "moreLinkArgs := #[\"-Wl,-force_load,.lake/build/lib/libcontrol.a\"]"
    } else {
        "moreLinkArgs := #[\"-Wl,--whole-archive\", \".lake/build/lib/libcontrol.a\", \"-Wl,--no-whole-archive\"]"
    };
    for (program, gets) in [
        ("archive_named", "moreLinkObjs := #[libcontrol]"),
        (
            "archive_lib",
            "needs := #[libcontrol]\n  moreLinkArgs := #[\"-L.lake/build/lib\", \"-lcontrol\"]",
        ),
        ("archive_whole", whole),
        ("archive_thin", "moreLinkObjs := #[libthin]"),
    ] {
        let needs = if program == "archive_whole" {
            "needs := #[libcontrol]\n  "
        } else {
            ""
        };
        lakefile += &format!(
            "\n@[default_target]\nlean_exe {program} where\n  root := `Root_{program}\n  {needs}{gets}\n"
        );
        write(
            &ws.join(format!("Root_{program}.lean")),
            &format!(
                "@[extern \"{}\"] opaque answer : Unit → UInt32\ndef main : IO Unit := IO.println s!\"{program} {{answer ()}}\"\n",
                // The thin archive's used member is the one calling Lean's function.
                if program == "archive_thin" {
                    "lacks_answer"
                } else {
                    "control_answer"
                }
            ),
        )?;
        programs.push(program.to_string());
    }
    write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(&ws.join("lakefile.lean"), &lakefile)?;
    Ok(programs)
}

/// What every program has in its functions' names that has a part of slean's library within it (spec 035 FR51): the crate by which the
/// library's runtime runs the modules' initializers. The runtime by itself, which a program without Lean gets, doesn't have it. (Not the name of
/// a function: `--lto` can put any into its caller.)
const WITHIN: &str = "slean_leanobj";

/// What a program has of Lean's: the libraries of Lean's and slean's that it needs to start, and [`WITHIN`].
fn of_leans(program: &Path) -> Vec<String> {
    use object::Object as _;
    let Ok(data) = std::fs::read(program) else {
        return Vec::new();
    };
    let Ok(file) = object::File::parse(&*data) else {
        return Vec::new();
    };
    let libraries = file.import_libraries().into_iter().flatten();
    let named = libraries.filter_map(|l| l.ok()).map(|l| {
        let name = String::from_utf8_lossy(l.name()).into_owned();
        name.rsplit(['/', '\\']).next().unwrap_or(&name).to_string()
    });
    let within = (data.windows(WITHIN.len())).any(|w| w == WITHIN.as_bytes());
    let named = named.filter(|n| n.contains("leanshared") || n.starts_with("SleanExeShim"));
    named.chain(within.then(|| WITHIN.to_string())).collect()
}

/// What is wrong with the programs: how each one's build and run differ from stock Lean's, and whether the archive
/// controls have something of Lean's.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stock = super::reference_lake()?;
    let mut sides = Vec::new();
    for (side, lake, env) in [
        ("stock", stock.as_path(), &[] as &[(&str, &str)]),
        ("slean", lake, &[sysroot]),
    ] {
        let ws = scratch.join(side);
        let programs = package(&ws)?;
        let bin = lake.parent().unwrap_or(lake).to_path_buf();
        let and = |dirs: &[PathBuf], of: &str| {
            let there = std::env::var_os(of).unwrap_or_default();
            let all = dirs.iter().cloned().chain(std::env::split_paths(&there));
            std::env::join_paths(all).map_err(|e| format!("{of}: {e}"))
        };
        let said = |by: &mut Command| -> Result<String, String> {
            let o = by.current_dir(&ws).env("SLEAN_CDN", "0").output();
            let o = o.map_err(|e| format!("{by:?}: {e}"))?;
            let text = [o.stdout, o.stderr].map(|t| String::from_utf8_lossy(&t).into_owned());
            Ok(format!("{}\n{}", o.status, text.concat()))
        };
        // (stock Lean's flags ask the C compiler for the toolchain's linker)
        let path = and(std::slice::from_ref(&bin), "PATH")?;
        let run = |args: &[&str]| -> Result<String, String> {
            let mut by = Command::new(lake);
            by.args(args)
                .env("PATH", &path)
                .env_remove("LEAN_SYSROOT")
                .envs(env.iter().copied());
            said(&mut by)
        };
        // A program by itself, as its user starts it: `lake exe` names the toolchain to it (`LEAN_SYSROOT`), and here nobody does. The system's loader alone is told where the libraries are.
        let loads_by = match () {
            () if cfg!(windows) => "PATH",
            () if cfg!(target_vendor = "apple") => "DYLD_LIBRARY_PATH",
            () => "LD_LIBRARY_PATH",
        };
        let leans = match cfg!(windows) {
            true => bin.clone(),
            false => bin.join("../lib/lean"),
        };
        let its = and(&[ws.join(".lake/build/lib"), leans], loads_by)?;
        let alone = |exe: &Path| {
            let mut by = Command::new(exe);
            said(by.env(loads_by, &its).env_remove("LEAN_SYSROOT"))
        };
        let mut each = Vec::new();
        for p in &programs {
            let built = run(&["build", p])?;
            let linker = built.lines().filter(|l| l.contains("ld: "));
            let linker: Vec<String> = linker.map(str::to_string).collect();
            let ran = run(&["exe", p])?;
            let exe = ws
                .join(".lake/build/bin")
                .join(format!("{p}{}", std::env::consts::EXE_SUFFIX));
            // (a program that isn't there: why not is what its build said)
            let itself = alone(&exe).unwrap_or_else(|e| format!("{e}; its build: {built}"));
            let ran = format!("{ran}by itself: {itself}");
            each.push((p.clone(), linker, ran, of_leans(&exe)));
        }
        sides.push(each);
    }
    let [stock, slean] = &sides[..] else {
        unreachable!("two sides")
    };
    let is_by_hand =
        |p: &str| cfg!(target_vendor = "apple") && BY_HAND_ON_MACOS.iter().any(|its| *its == p);
    let answers = |p: &str, ran: &str| ran.matches(&format!("{p} ")).count() == 2;
    if stock
        .iter()
        .any(|(p, _, ran, _)| answers(p, ran) == is_by_hand(p))
    {
        return Err(format!("stock Lean: {stock:?}"));
    }
    let is_right = |p: &str, linker: &[String], ran: &str| {
        let want = format!("exit status: 0\n{p} {BY_HAND}\n");
        linker.is_empty() && ran.matches(&want).count() == 2
    };
    let mut wrong: Vec<String> = stock
        .iter()
        .zip(slean)
        .filter(|(a, b)| match is_by_hand(&a.0) {
            true => !is_right(&b.0, &b.1, &b.2),
            false => (a.0.clone(), &a.1, &a.2) != (b.0.clone(), &b.1, &b.2),
        })
        .map(|(a, b)| format!("{b:?}; stock Lean {a:?}"))
        .collect();
    for (side, each) in [("stock", stock), ("slean", slean)] {
        for (p, _, _, has) in each
            .iter()
            .filter(|(p, ..)| ARCHIVES[..2].contains(&p.as_str()))
        {
            if !has.is_empty() {
                wrong.push(format!(
                    "{p}, {side}: it has {has:?}, though nothing in it uses Lean"
                ));
            }
        }
    }
    for program in LACKING {
        let each = slean.iter().find(|(p, ..)| p == program);
        if each.is_none_or(|(_, _, _, has)| has.is_empty()) {
            wrong.push(format!(
                "{program}, slean: it calls what slean has no native code for, and doesn't have it: {each:?}"
            ));
        }
    }
    Ok(wrong)
}
