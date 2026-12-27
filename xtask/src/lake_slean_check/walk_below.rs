//! Step 164 (spec 031 FR143): what Lake gives a module's `lean` of the modules below it (its setup file). Which of them, and which of
//! their files, goes by every way that leads there: `import`, `public import`, `import all`, `meta import`, in the module system and
//! out of it. Workspaces drawn by chance, with a second package, each built by stock Lake as well: every module's setup file has to be
//! the same, byte for byte, and so what `lake setup-file` says of a file outside.
//!
//! And programs (FR138): three packages whose libraries and programs' roots share a few names. A program's root may have the name of a
//! module that a library of another package has. (Dec 26, 2026: slean took each module below a program for a root, and refused such a one.)

use super::{REFERENCE, run_in, write};
use slean_base::random::Random;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// How many modules a workspace has, and how many of them are the second package's.
const MODULES: usize = 48;
const OF_DEP: usize = 16;

/// The ways to import in the module system.
const WAYS: [&str; 5] = [
    "import",
    "public import",
    "import all",
    "meta import",
    "public meta import",
];

/// Whether a module is one of the module system.
struct Drawn {
    name: String,
    is_module: bool,
}

/// The header of a module that may import `there`: up to five of them, now and then one of them in two ways.
fn header(random: &mut Random, is_module: bool, there: &[Drawn]) -> String {
    let mut text = String::from(if is_module { "module\n\n" } else { "" });
    let mut imports: Vec<(&str, &str)> = Vec::new();
    for _ in 0..random.below(6) {
        // (the later ones have more below them)
        let from = if random.chance(2, 3) {
            there.len() * 2 / 3
        } else {
            0
        };
        if from == there.len() {
            break;
        }
        let m = &there[from + random.below(there.len() - from)];
        // (Lean refuses a module without `module` below one that has it)
        if is_module && !m.is_module {
            continue;
        }
        let ways = if is_module { &WAYS[..] } else { &WAYS[..1] };
        for _ in 0..if random.chance(1, 5) { 2 } else { 1 } {
            let import = (*random.pick(ways), m.name.as_str());
            if !imports.contains(&import) {
                imports.push(import);
            }
        }
    }
    for (way, name) in imports {
        text += &format!("{way} {name}\n");
    }
    text
}

/// The workspace of `seed` in `dir`.
fn draw(dir: &Path, seed: u64) -> Result<(), String> {
    let mut random = Random::new(seed);
    let lib = |name: &str, more: &str| {
        format!(
            "name = \"{name}\"\ndefaultTargets = [\"{name}\"]\n{more}\n[[lean_lib]]\nname = \"{name}\"\nglobs = [\"{name}.+\"]\n"
        )
    };
    let dep = dir.join("dep");
    write(&dir.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(&dep.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(&dep.join("lakefile.toml"), &lib("Dep", ""))?;
    let requires = "\n[[require]]\nname = \"Dep\"\npath = \"dep\"\n";
    write(&dir.join("lakefile.toml"), &lib("M", requires))?;
    let mut there: Vec<Drawn> = Vec::new();
    for i in 0..MODULES {
        let (lib, at) = match i < OF_DEP {
            true => ("Dep", &dep),
            false => ("M", &dir.to_path_buf()),
        };
        let is_module = random.chance(3, 4);
        let header = header(&mut random, is_module, &there);
        let public = if is_module { "public " } else { "" };
        let text = format!("{header}\n{public}def d{i} : Nat := {i}\n");
        let name = format!("{lib}.N{i}");
        write(&at.join(format!("{}.lean", name.replace('.', "/"))), &text)?;
        there.push(Drawn { name, is_module });
    }
    for (file, is_module) in [("Outside.lean", true), ("Plain.lean", false)] {
        let mut text = header(&mut random, is_module, &there);
        // (one that has something below it for certain)
        let last = there.iter().rev().find(|m| m.is_module || !is_module);
        text += &format!("import {}\n", last.expect("a module").name);
        write(&dir.join(file), &text)?;
    }
    Ok(())
}

/// The setup files below `dir`, by the module, with the workspace's directory cut.
fn setups(ws: &Path, lib: &Path) -> Result<BTreeMap<String, String>, String> {
    let of = lib.join(".lake/build/ir");
    let mut all = BTreeMap::new();
    let mut todo = vec![of.clone()];
    while let Some(dir) = todo.pop() {
        let entries = std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for file in entries.flatten().map(|e| e.path()) {
            let name = file.strip_prefix(&of).unwrap_or(&file);
            let name = name.to_string_lossy().into_owned();
            if file.is_dir() {
                todo.push(file);
            } else if let Some(module) = name.strip_suffix(".setup.json") {
                let text = std::fs::read_to_string(&file).map_err(|e| format!("{name}: {e}"))?;
                all.insert(
                    module.to_owned(),
                    text.replace(&*ws.to_string_lossy(), "<ws>"),
                );
            }
        }
    }
    Ok(all)
}

/// The packages of a workspace with programs, the first one the workspace's own, and the names that their modules share.
const PACKAGES: [&str; 3] = ["top", "one", "two"];
const SHARED: [&str; 3] = ["Main", "App", "In.Main"];

/// A module of a workspace with programs.
struct Of {
    package: usize,
    name: &'static str,
    /// A program's root, which nobody else imports here.
    is_root: bool,
    /// What it imports, and what's below that: the package and the name of each.
    below: BTreeSet<(usize, &'static str)>,
}

/// A workspace with programs in `dir`: some of the shared names are modules of one of the other packages' library each, and any package may have
/// a program with such a root, its own two of them. Each library has one module more, which imports some of the others. The programs'
/// names, and of each whether a module below it has its root's name.
fn draw_programs(dir: &Path, seed: u64) -> Result<Vec<(String, bool)>, String> {
    let mut random = Random::new(seed);
    // (Lake refuses a name that two libraries have)
    let of_library = SHARED.map(|n| (n, random.chance(3, 4).then(|| 1 + random.below(2))));
    let mut there: Vec<Of> = Vec::new();
    let mut programs = Vec::new();
    // (the workspace's own requires the others)
    for package in [1, 2, 0] {
        let (key, is_own) = (PACKAGES[package], package == 0);
        let at = if is_own {
            dir.to_path_buf()
        } else {
            dir.join(key)
        };
        let mut lakefile = format!("name = \"{key}\"\n");
        for other in PACKAGES[1..].iter().filter(|_| is_own) {
            lakefile += &format!("\n[[require]]\nname = \"{other}\"\npath = \"{other}\"\n");
        }
        let its = |(n, p): &(&'static str, Option<usize>)| (*p == Some(package)).then_some(*n);
        let mut modules: Vec<&'static str> = of_library.iter().filter_map(its).collect();
        modules.push(["L0", "L1", "L2"][package]);
        let mut roots = SHARED.to_vec();
        roots.retain(|n| !modules.contains(n));
        random.shuffle(&mut roots);
        roots.truncate(if is_own { 2 } else { random.below(2) });
        let quoted: Vec<String> = modules.iter().map(|n| format!("\"{n}\"")).collect();
        lakefile += &format!(
            "\n[[lean_lib]]\nname = \"Lib{package}\"\nroots = [{}]\n",
            quoted.join(", ")
        );
        let all = modules.iter().map(|n| (*n, false));
        for (name, is_root) in all.chain(roots.iter().map(|n| (*n, true))) {
            let can = |o: &&Of| !o.is_root && (is_own || o.package == package) && o.name != name;
            let imports: Vec<&Of> = there
                .iter()
                .filter(can)
                .filter(|_| random.chance(2, 3))
                .collect();
            let mut below = BTreeSet::new();
            for o in &imports {
                below.insert((o.package, o.name));
                below.extend(&o.below);
            }
            let mut text = String::new();
            for o in &imports {
                text += &format!("import {}\n", o.name);
            }
            let what = format!("{key}'s {name}, over {below:?}").replace('"', "");
            if is_root {
                let program = format!("p{}", programs.len());
                lakefile += &format!("\n[[lean_exe]]\nname = \"{program}\"\nroot = \"{name}\"\n");
                text += &format!("def main : IO Unit := IO.println \"{what}\"\n");
                programs.push((program, below.iter().any(|(_, n)| *n == name)));
            } else {
                let def = name.replace('.', "_");
                text += &format!("def of_{key}_{def} : String := \"{what}\"\n");
            }
            write(&at.join(format!("{}.lean", name.replace('.', "/"))), &text)?;
            there.push(Of {
                package,
                name,
                is_root,
                below,
            });
        }
        write(&at.join("lakefile.toml"), &lakefile)?;
        write(&at.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    }
    Ok(programs)
}

/// What is wrong in what `lake` makes of workspaces with programs: which of them it builds, and what these print.
fn wrong_programs(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    // How many were built, how many of these have a module below them with their root's name, and how many were refused.
    let mut ends = [0; 3];
    for seed in 0..8 {
        let said = |side: &str, env: (&str, &str)| -> Result<_, String> {
            let ws = scratch.join(format!("programs-{side}-{seed}"));
            let programs = draw_programs(&ws, seed)?;
            let run = |args: &[&str]| run_in(&ws, lake, args, &[env, sysroot]);
            run(&["update"])?;
            let mut all = Vec::new();
            for (program, _) in &programs {
                let o = run(&["exe", program])?;
                all.push((o.code == 0, if o.code == 0 { o.out } else { o.err }));
            }
            Ok((programs, all))
        };
        let (programs, stock) = said("stock", REFERENCE)?;
        let (_, slean) = said("slean", ("SLEAN_PACK", "0"))?;
        for ((program, is_there_twice), (a, b)) in programs.iter().zip(stock.iter().zip(&slean)) {
            ends[0] += usize::from(a.0);
            ends[1] += usize::from(a.0 && *is_there_twice);
            ends[2] += usize::from(!a.0);
            if a.0 != b.0 || a.0 && a.1 != b.1 {
                wrong.push(format!(
                    "programs, seed {seed}, {program}: stock Lake {a:?} for {b:?}"
                ));
            }
        }
    }
    if ends[0] < 10 || ends[1] < 4 {
        wrong.push(format!("too few programs were drawn: {ends:?}"));
    }
    Ok(wrong)
}

/// What is wrong in the setup files that `lake`, whose toolchain `sysroot` names, gives such modules, and in the programs that it builds.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = wrong_programs(scratch, lake, sysroot)?;
    // (how many entries of each kind there were: with one kind alone this would say little)
    let mut kinds: BTreeMap<usize, usize> = BTreeMap::new();
    for seed in 0..4 {
        let said = |side: &str, env: (&str, &str)| -> Result<_, String> {
            let ws = scratch.join(format!("{side}-{seed}"));
            draw(&ws, seed)?;
            let env = [env, sysroot];
            let run = |args: &[&str]| run_in(&ws, lake, args, &env);
            run(&["update"])?;
            let built = run(&["build", "M", "Dep"])?;
            if built.code != 0 {
                return Err(format!("{side} {seed}: {}{}", built.out, built.err));
            }
            let mut all = setups(&ws, &ws)?;
            all.extend(setups(&ws, &ws.join("dep"))?);
            for file in ["Outside.lean", "Plain.lean"] {
                let o = run(&["setup-file", file])?;
                let says = format!("{} {}", o.code, o.out);
                let says = says.replace(&*ws.to_string_lossy(), "<ws>");
                all.insert(file.to_owned(), says);
            }
            Ok(all)
        };
        let (stock, slean) = (
            said("stock", REFERENCE)?,
            said("slean", ("SLEAN_PACK", "0"))?,
        );
        if stock.len() != MODULES + 2 {
            return Err(format!(
                "{seed}: stock Lake wrote {} setup files",
                stock.len()
            ));
        }
        for (module, text) in &stock {
            for parts in 1..=3 {
                let last = ["olean\"]", "olean.server\"]", "olean.private\"]"][parts - 1];
                *kinds.entry(parts).or_default() += text.matches(last).count();
            }
            if slean.get(module) != Some(text) {
                let ours = slean.get(module).map_or("none", String::as_str);
                let at = text.lines().zip(ours.lines()).position(|(a, b)| a != b);
                let line = |t: &str| {
                    t.lines()
                        .nth(at.unwrap_or(0))
                        .unwrap_or_default()
                        .to_owned()
                };
                wrong.push(format!(
                    "seed {seed}, {module}: line {at:?}: stock Lake {} for {}",
                    line(text),
                    line(ours)
                ));
            }
        }
    }
    if kinds.len() < 3 || kinds.values().any(|n| *n < 20) {
        wrong.push(format!("too little was drawn: {kinds:?}"));
    }
    Ok(wrong)
}
