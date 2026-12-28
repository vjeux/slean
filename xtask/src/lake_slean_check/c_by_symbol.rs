//! Step 124 (spec 035 FR10): programs whose C calls a function of Lean's modules by its symbol, which stock Lean links
//! and runs, whether the program imports Lean or not; and programs with an archive whose unused member calls
//! one, which must stay self-contained unless every member is put in.

use super::write;
use std::path::Path;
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
/// `Lean` never has all of it initialized. On macOS and Windows a shim is loaded with `Lean`, so what a library reads as it's loaded isn't
/// asked there.)
const SUM: &str = "@[noinline] def rings (n : Nat) : List (Lean.Grind.CommRing UInt8) := if n = 5 then [] else [inferInstance]
@[noinline] def sum : List (Lean.Grind.CommRing UInt8) → UInt8\n  | r :: _ => r.toSemiring.toAdd.add 3 254\n  | [] => 0\n";

/// Where the C is: how it gets into a program.
const PLACES: [(&str, &str); 3] = [
    ("object", "moreLinkObjs := #[{f}.o]"),
    ("onlean", "moreLinkLibs := #[lib{f}onlean]"),
    ("bare", "moreLinkLibs := #[lib{f}bare]"),
];

/// The archive controls: programs that use one member of an archive whose other member calls a function that
/// slean's library lacks. The first two must have nothing of Lean's; the third puts every member in, and the fourth is thin.
const ARCHIVES: [&str; 4] = [
    "archive_named",
    "archive_lib",
    "archive_whole",
    "archive_thin",
];

/// The package: a program for each function, place, and whether it imports Lean, named `<place>_<function>[_lean]`,
/// and [`ARCHIVES`].
fn package(ws: &Path) -> Result<Vec<String>, String> {
    let mut lakefile = String::from("import Lake\nopen System Lake DSL\npackage w\n");
    let mut programs = Vec::new();
    let asked = |(f, _, _): &(&str, &str, &str)| cfg!(target_os = "linux") || *f != "loads";
    for (f, declaration, body) in FUNCTIONS.into_iter().filter(asked) {
        write(
            &ws.join(format!("{f}.c")),
            &format!(
                "#include <lean/lean.h>\n{declaration}\nLEAN_EXPORT uint32_t {f}_answer(lean_object* u) {{\n  {body}\n}}\n"
            ),
        )?;
        lakefile += &format!(
            "\ntarget {f}.o pkg : FilePath := do\n  let src ← inputTextFile <| pkg.dir / \"{f}.c\"\n  buildO (pkg.buildDir / \"{f}.o\") src #[\"-I\", (← getLeanIncludeDir).toString] #[\"-fPIC\"] \"cc\" getLeanTrace\n"
        );
        for (place, weak, flags) in [
            (
                "onlean",
                "#[\"-L\", (← getLeanLibDir).toString]",
                "(← getLeanLinkSharedFlags)",
            ),
            ("bare", "#[]", "#[]"),
        ] {
            let name = format!("{f}{place}");
            lakefile += &format!(
                "\ntarget lib{name} pkg : Dynlib := do\n  buildSharedLib \"{name}\" (pkg.sharedLibDir / nameToSharedLib \"{name}\") #[← {f}.o.fetch] #[] {weak} {flags} \"cc\" getLeanTrace\n"
            );
        }
        for (place, gets) in PLACES {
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
    for f in ["control_used", "control_unused"] {
        lakefile += &format!(
            "\ntarget {f}.o pkg : FilePath := do\n  let src ← inputTextFile <| pkg.dir / \"{f}.c\"\n  buildO (pkg.buildDir / \"{f}.o\") src #[\"-I\", (← getLeanIncludeDir).toString] #[\"-fPIC\"] \"cc\" getLeanTrace\n"
        );
    }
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
        // (stock Lean's flags ask the C compiler for the toolchain's linker)
        let mut path = lake.parent().unwrap_or(lake).as_os_str().to_owned();
        path.push(if cfg!(windows) { ";" } else { ":" });
        path.push(std::env::var_os("PATH").unwrap_or_default());
        let run = |args: &[&str]| -> Result<String, String> {
            let o = Command::new(lake)
                .args(args)
                .current_dir(&ws)
                .env("SLEAN_CDN", "0")
                .env("PATH", &path)
                .env_remove("LEAN_SYSROOT")
                .envs(env.iter().copied())
                .output()
                .map_err(|e| format!("{}: {e}", lake.display()))?;
            let text = [o.stdout, o.stderr].map(|t| String::from_utf8_lossy(&t).into_owned());
            Ok(format!("{}\n{}", o.status, text.concat()))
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
            each.push((p.clone(), linker, ran, of_leans(&exe)));
        }
        sides.push(each);
    }
    let [stock, slean] = &sides[..] else {
        unreachable!("two sides")
    };
    if stock
        .iter()
        .any(|(p, _, ran, _)| !ran.contains(&format!("{p} ")))
    {
        return Err(format!("stock Lean: {stock:?}"));
    }
    let mut wrong: Vec<String> = stock
        .iter()
        .zip(slean)
        .filter(|(a, b)| (a.0.clone(), &a.1, &a.2) != (b.0.clone(), &b.1, &b.2))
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
    for program in ["archive_whole", "archive_thin"] {
        let each = slean.iter().find(|(p, ..)| p == program);
        if each.is_some_and(|(_, _, _, has)| has.is_empty()) {
            wrong.push(format!(
                "{program}, slean: a member that calls Lean is in it, yet it has nothing of Lean's: {each:?}"
            ));
        }
    }
    Ok(wrong)
}
