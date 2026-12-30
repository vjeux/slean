//! Step 175 (spec 017 FR50): modules that slean's Lake builds, beside and below modules that official Lean built. Every trace names a module by the hashes of its official files, so
//! official Lake and slean's leave the same modules as they are.
//!
//! - A file edited below modules that official Lean built, as those of Mathlib's cache are ([`edits`]). Each edit is made in two copies of one workspace,
//!   and slean's Lake builds no module that official Lake leaves: a comment, or another proof, changes nothing for the modules above. With another definition it's all of them,
//!   and the last one says so. Then the same in what slean itself has made of it.
//!   (Dec 29: slean's traces named a module by a sum of its own for each file, which none of official Lean's names. With Mathlib from its cache a comment in
//!   `Mathlib/Order/Basic.lean` built each module above it again.)
//! - Modules that official Lean built come above a package that slean has built before ([`above`]), as when Mathlib comes to a project that had Batteries alone.
//! - Code in a `lakefile.lean` that asks for the hash of what a module is made of (`depHash`) gets stock Lake's ([`asked_for`]).
//! - A built project gets a script or a target, or somebody turns Lake's artifact cache on, or asks for the list of outputs or for that hash: nothing is out of date ([`later`]).
//!   (Dec 29: for an evening the official hashes were worked out only where somebody else than slean's Lake goes by them. A package that came to need them later had other names in the
//!   traces above from then on, so the editor said that a file's imports must be rebuilt, and modules above a package that official Lean had built were built again. md-block found it.)

use super::{REFERENCE, copy_tree_into, run_in, write};
use std::collections::BTreeSet;
use std::path::Path;

/// The modules, each imports the one before.
const MODULES: [&str; 4] = ["A", "B", "C", "D"];

/// What the first one says: its definition, its proof, and what stands behind both; and whether official Lake builds more than that one for it, of a file of the module
/// system and of one that isn't. (By `rfl` or `simp` alone a theorem is one that `dsimp` uses, which others see.)
const EDITS: [(u32, &str, &str, [bool; 2]); 5] = [
    (1, "by decide", "", [false, false]),
    (1, "by decide", "\n-- a comment\n", [false, false]),
    (1, "by exact .refl _", "\n-- a comment\n", [false, true]),
    (2, "by decide", "\n-- a comment\n", [true, true]),
    (2, "by decide", "", [false, false]),
];

/// How a file begins, and what stands before what others are to see of it: of one that's in the module system, and of one that isn't.
fn words(is_module: bool) -> [&'static str; 3] {
    match is_module {
        true => ["module\n", "public ", "@[expose] public "],
        false => ["", "", ""],
    }
}

fn sources(
    ws: &Path,
    is_module: bool,
    (x, proof, end, _): (u32, &str, &str, [bool; 2]),
) -> Result<(), String> {
    let [head, public, expose] = words(is_module);
    let toml = "name = \"w\"\ndefaultTargets = [\"W\"]\n\n[[lean_lib]]\nname = \"W\"\nglobs = [\"A\", \"B\", \"C\", \"D\"]\n";
    write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(&ws.join("lakefile.toml"), toml)?;
    let first = format!(
        "{head}{expose}def A.x : Nat := {x}\n{public}theorem A.is : A.x = {x} := {proof}\n{end}"
    );
    write(&ws.join("A.lean"), &first)?;
    for two in MODULES.windows(2) {
        let [below, name] = two else { continue };
        let text = format!(
            "{head}{public}import {below}\n{expose}def {name}.x : Nat := {below}.x\n#eval {name}.x\n"
        );
        write(&ws.join(format!("{name}.lean")), &text)?;
    }
    Ok(())
}

/// The modules that a build with the output `said` has made.
fn built(said: &str) -> BTreeSet<String> {
    let names = said
        .lines()
        .filter_map(|l| l.split_once("] Built "))
        .map(|(_, l)| l);
    names
        .filter_map(|l| Some(l.split(' ').next()?.to_string()))
        .collect()
}

/// What `lake build` in `ws` has made, and what it says; official Lake's, or slean's with the variable `who`. (None of them uses the artifact cache.)
fn build(ws: &Path, lake: &Path, who: (&str, &str)) -> Result<(BTreeSet<String>, String), String> {
    let o = run_in(
        ws,
        lake,
        &["build"],
        &[who, ("LAKE_ARTIFACT_CACHE", "false")],
    )?;
    let said = format!("{}{}", o.out, o.err);
    match o.code {
        0 => Ok((built(&said), said)),
        _ => Err(format!("{}: {said}", ws.display())),
    }
}

/// What is wrong.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    for (kind, is_module) in [("module", true), ("plain", false)] {
        let of = (kind, is_module);
        wrong.extend(edits(&scratch.join(kind), lake, sysroot, of)?);
        wrong.extend(above(&scratch.join(kind).join("above"), lake, sysroot, of)?);
    }
    wrong.extend(asked_for(&scratch.join("asked-for"), lake, sysroot)?);
    wrong.extend(later(&scratch.join("later"), lake, sysroot)?);
    Ok(wrong)
}

fn edits(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
    (kind, is_module): (&str, bool),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    let [stock, own] = ["stock", "slean"].map(|side| scratch.join(side).join("w"));
    let last = |ws: &Path| {
        run_in(ws, lake, &["env", "lean", "Says.lean"], &[sysroot])
            .map(|o| format!("{}{}", o.out, o.err))
    };
    sources(&stock, is_module, EDITS[0])?;
    build(&stock, lake, REFERENCE)?;
    copy_tree_into(&stock, &own)?;
    for (round, edit) in EDITS.iter().chain(&EDITS).enumerate() {
        for ws in [&stock, &own] {
            sources(ws, is_module, *edit)?;
            write(&ws.join("Says.lean"), "import D\n#eval D.x\n")?;
        }
        let (its, _) = build(&stock, lake, REFERENCE)?;
        let (ours, said) = build(&own, lake, sysroot)?;
        // (that the edits are what they're said to be: the first round begins with what's there)
        let more = its.len() > 1;
        if round > 0 && round < EDITS.len() && more != edit.3[usize::from(!is_module)] {
            return Err(format!(
                "{kind}, round {round}: official Lake builds {its:?}"
            ));
        }
        let says = last(&own)?;
        if !ours.is_subset(&its) || says.trim() != edit.0.to_string() {
            wrong.push(format!("{kind}, round {round}, {edit:?}: slean builds {ours:?}, official Lake {its:?}, and the last module says {says:?}\n{said}"));
        }
    }
    Ok(wrong)
}

/// A target, a script and a module's facet, each of the lakefile of a project, that ask for the hash of what a module of the package below it is made of, once that's built.
fn asked_for(scratch: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    const HEAD: &str = "import Lake\nopen Lake DSL\n\npackage w\nrequire p from \"../p\"\n\n@[default_target]\nlean_lib W\n\n";
    let mut wrong = Vec::new();
    for (what, code, args) in [
        (
            "a target",
            "target number : Hash := do\n  let some m ← findModule? `P | error \"no such module\"\n  m.depHash.fetch\n",
            &["query", "number"][..],
        ),
        (
            "a script",
            "script number do\n  let some m ← findModule? `P | return 1\n  IO.println s!\"{← runBuild m.depHash.fetch}\"\n  return 0\n",
            &["script", "run", "number"],
        ),
        (
            "a facet",
            "module_facet number m : Hash := m.depHash.fetch\n",
            &["query", "+P:number"],
        ),
    ] {
        let said = ["stock", "slean"].map(|side| -> Result<String, String> {
            let ws = scratch.join(what.replace(' ', "-")).join(side);
            for (file, text) in [
                ("p/lean-toolchain", crate::util::TOOLCHAIN_FILE),
                (
                    "p/lakefile.toml",
                    "name = \"p\"\ndefaultTargets = [\"P\"]\n\n[[lean_lib]]\nname = \"P\"\n",
                ),
                ("p/P/First.lean", "def P.x : Nat := 1\n"),
                ("p/P.lean", "import P.First\ndef P.y : Nat := P.x\n"),
                ("w/lean-toolchain", crate::util::TOOLCHAIN_FILE),
                ("w/lakefile.lean", &[HEAD, code].concat()),
                ("w/W.lean", "import P\n"),
            ] {
                write(&ws.join(file), text)?;
            }
            let who = if side == "stock" { REFERENCE } else { sysroot };
            build(&ws.join("w"), lake, who)?;
            let o = run_in(&ws.join("w"), lake, args, &[who])?;
            Ok(format!("{} (exit {})", o.out.trim(), o.code))
        });
        let [stock, slean] = said;
        let (stock, slean) = (stock?, slean?);
        // (that it is a hash)
        if !stock.starts_with(|c: char| c.is_ascii_hexdigit()) || !stock.ends_with("(exit 0)") {
            return Err(format!("{what}: stock Lake says {stock:?}"));
        }
        if slean != stock {
            wrong.push(format!("{what} of a lakefile's own asks what a module is made of: slean's Lake says {slean:?}, stock Lake {stock:?}"));
        }
    }
    Ok(wrong)
}

/// What comes to a project that's built, whose package slean built or official Lean: its name, what the lakefile has more then, and by which command it's built.
const LATER: [(&str, &str, &[&str]); 5] = [
    (
        "a script",
        "\nscript hello do\n  IO.println \"hello\"\n  return 0\n",
        &["build"],
    ),
    (
        "a target",
        "\ntarget hello : Unit := do\n  return .nil\n",
        &["build"],
    ),
    ("Lake's artifact cache", "", &["build"]),
    ("the list of outputs", "", &["build", "-o", "outputs.jsonl"]),
    (
        "the hash of what a module is made of",
        "",
        &["query", "+W.C:depHash"],
    ),
];

/// What becomes of a built project once one of [`LATER`] comes: by `--no-build`, for the editor as it opens a file, and by the next build. Slean's Lake is to say what official Lake says,
/// which has nothing to do.
fn later(scratch: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    for by in ["official Lean", "slean"] {
        let bases = ["official", "slean"].map(|side| {
            let (ws, who) = match side {
                "official" => (scratch.join(by).join("official"), REFERENCE),
                _ => (scratch.join(by).join("slean"), sysroot),
            };
            for (file, text) in [
                ("p/lean-toolchain", crate::util::TOOLCHAIN_FILE),
                ("p/lakefile.toml", "name = \"p\"\ndefaultTargets = [\"P\"]\n\n[[lean_lib]]\nname = \"P\"\n"),
                ("p/P/First.lean", "def P.x : Nat := 1\n"),
                ("p/P.lean", "import P.First\n"),
                ("w/lean-toolchain", crate::util::TOOLCHAIN_FILE),
                ("w/lakefile.lean", "import Lake\nopen Lake DSL\n\npackage w\nrequire p from \"../p\"\n\n@[default_target]\nlean_lib W\n"),
                ("w/W/A.lean", "import P\ndef W.x : Nat := P.x\n"),
                ("w/W/B.lean", "import W.A\ndef W.y : Nat := W.x + 1\n"),
                ("w/W/C.lean", "import W.B\ntheorem W.z : W.y = W.y := rfl\n"),
                ("w/W.lean", "import W.C\n"),
            ] {
                write(&ws.join(file), text)?;
            }
            if by == "official Lean" {
                build(&ws.join("p"), lake, REFERENCE)?;
            }
            build(&ws.join("w"), lake, who)?;
            Ok::<_, String>((ws, who))
        });
        for (n, (what, more, args)) in LATER.iter().enumerate() {
            let mut said = Vec::new();
            for base in &bases {
                let (base, who) = base.as_ref().map_err(String::clone)?;
                let dir = base.with_extension(n.to_string());
                copy_tree_into(base, &dir)?;
                let ws = dir.join("w");
                let lakefile = ws.join("lakefile.lean");
                let text = std::fs::read_to_string(&lakefile);
                let text = text.map_err(|e| format!("{}: {e}", lakefile.display()))?;
                write(&lakefile, &[&text, *more].concat())?;
                let cache = dir.join("cache").to_string_lossy().into_owned();
                let on = if *what == "Lake's artifact cache" {
                    "true"
                } else {
                    "false"
                };
                let env = [
                    *who,
                    ("LAKE_ARTIFACT_CACHE", on),
                    ("LAKE_CACHE_DIR", &cache),
                ];
                let editor = ["setup-file", "W/C.lean", "--no-build", "--no-cache"];
                let asked = run_in(&ws, lake, &[args, &["--no-build"][..]].concat(), &env)?;
                let opened = run_in(&ws, lake, &editor, &env)?;
                let made = run_in(&ws, lake, args, &env)?;
                let its = [&asked, &opened, &made].map(|o| o.code);
                let of = match args[0] {
                    "query" => made.out.trim().to_string(),
                    _ => format!("{:?}", built(&made.out)),
                };
                let log = [asked, opened, made].map(|o| o.out + &o.err).join("\n--\n");
                said.push((format!("exit {its:?} without building, in the editor and as it's built, and then {of}"), log));
            }
            let [(official, _), (slean, log)] = &said[..] else {
                continue;
            };
            if !official.starts_with("exit [0, 0, 0]") {
                return Err(format!(
                    "{what} comes to a built project: official Lake says {official}"
                ));
            }
            if slean != official {
                wrong.push(format!("{what} comes to a built project, whose package {by} built: slean's Lake says {slean}; official Lake: {official}\n{log}"));
            }
        }
    }
    Ok(wrong)
}

fn above(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
    (kind, is_module): (&str, bool),
) -> Result<Vec<String>, String> {
    let [head, public, expose] = words(is_module);
    let mut wrong = Vec::new();
    let [stock, own] = ["stock", "slean"].map(|side| scratch.join(side));
    let first = |end: &str| format!("{head}{expose}def P.x : Nat := 1\n{end}");
    for (file, text) in [
        ("p/lean-toolchain", crate::util::TOOLCHAIN_FILE.to_string()),
        ("p/lakefile.toml", "name = \"p\"\ndefaultTargets = [\"P\"]\n\n[[lean_lib]]\nname = \"P\"\n".into()),
        ("p/P/First.lean", first("")),
        ("p/P.lean", format!("{head}{public}import P.First\n{expose}def P.y : Nat := P.x\n")),
        ("w/lean-toolchain", crate::util::TOOLCHAIN_FILE.to_string()),
        (
            "w/lakefile.toml",
            "name = \"w\"\ndefaultTargets = [\"W\"]\n\n[[require]]\nname = \"p\"\npath = \"../p\"\n\n[[lean_lib]]\nname = \"W\"\n".into(),
        ),
        ("w/W/First.lean", format!("{head}{public}import P\n{expose}def W.x : Nat := P.y\n")),
        ("w/W.lean", format!("{head}{public}import W.First\n{expose}def W.y : Nat := W.x\n#eval W.y\n")),
    ] {
        write(&stock.join(file), &text)?;
    }
    copy_tree_into(&stock, &own)?;
    let [package, project] = ["p", "w"].map(|name| own.join(name));
    let o = run_in(
        &project,
        lake,
        &["build", "P"],
        &[sysroot, ("LAKE_ARTIFACT_CACHE", "false")],
    )?;
    let first_made = built(&o.out);
    if first_made.len() != 2 {
        return Err(format!(
            "{kind}, the package alone: slean builds {first_made:?}\n{}{}",
            o.out, o.err
        ));
    }
    build(&stock.join("w"), lake, REFERENCE)?;
    copy_tree_into(&stock.join("w"), &project)?;
    let of_first = "P.First".to_string();
    // (twice; and with an edit below)
    for (what, end, makes) in [
        ("official Lean's modules above it", "", None),
        ("the same again", "", None),
        (
            "a comment in the first module of the package",
            "-- a comment\n",
            Some(&of_first),
        ),
    ] {
        write(&package.join("P/First.lean"), &first(end))?;
        let (ours, said) = build(&project, lake, sysroot)?;
        if !ours.iter().eq(makes) {
            wrong.push(format!(
                "{kind}, {what}: slean builds {ours:?}, not {makes:?}\n{said}"
            ));
        }
    }
    let (its, said) = build(&project, lake, REFERENCE)?;
    // (official Lake has none of the package's files, and what it makes of them is what the traces above say)
    let package_s: BTreeSet<String> = ["P", "P.First"].map(str::to_string).into();
    if its != package_s {
        wrong.push(format!(
            "{kind}, official Lake after slean's builds {its:?}, not {package_s:?}\n{said}"
        ));
    }
    Ok(wrong)
}
