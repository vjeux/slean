//! Step 172 (spec 031 FR146): slean's Lake makes the jobs of a build's modules from below, on all threads, and Lake's walk goes on behind it. Nobody may see that. So workspaces drawn by
//! chance are built step by step by stock Lake as well: up to three libraries, one or two packages, some with a lakefile that's code; modules in the module system and out of it, that
//! fail, warn or say something, import what nobody builds, themselves, or one another in a circle; libraries that need a target first, which is slow, says something or fails, or
//! that need another library, or a target that writes a source of the workspace's; and a module by the name of a package's. After an edit, a source that went or a new one, other options for a package, or without any: `lake build` as it is, `-v`, `--no-build`,
//! `--rehash`, `--old`, of single modules, of a package, of a static library, and `lake clean`, on one thread and on many. Each time the exit code has to be the same, the jobs that are named, what each says, in its order, and how many there were.

use super::{Outcome, REFERENCE, run_in, write};
use slean_base::random::Random;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// How many workspaces a run draws.
pub(super) const WORKSPACES: u64 = 24;

/// The ways to import in the module system.
const WAYS: [&str; 5] = [
    "import",
    "public import",
    "import all",
    "meta import",
    "public meta import",
];

/// A module: its package's directory (none for the workspace's own), its name, and whether it's one of the module system.
struct Drawn {
    package: &'static str,
    name: String,
    is_module: bool,
}

impl Drawn {
    fn file(&self) -> String {
        let file = format!("{}.lean", self.name.replace('.', "/"));
        Path::new(self.package)
            .join(file)
            .to_string_lossy()
            .into_owned()
    }
}

struct Workspace {
    /// By their paths, as they are now.
    files: BTreeMap<String, String>,
    modules: Vec<Drawn>,
    /// The sources that were removed.
    gone: Vec<(String, String)>,
    faults: Faults,
    /// Whether its lakefile is code.
    is_code: bool,
}

/// What a workspace has that keeps it from being built: in one of three nothing, so that its builds go on to the end.
struct Faults(bool);

impl Faults {
    fn has(&self, random: &mut Random, one_in: u64) -> bool {
        // (drawn either way, so that a seed's workspaces are alike but for these)
        random.chance(1, one_in) && self.0
    }
}

const PACKAGES: [(&str, &str); 2] = [("dep", "Dep"), ("dep2", "Dep2")];
const LIBRARIES: [&str; 3] = ["M0", "M1", "M2"];

/// The workspace of `random`.
fn draw(random: &mut Random) -> Workspace {
    let faults = Faults(random.chance(2, 3));
    let packages = &PACKAGES[..if random.chance(1, 2) { 2 } else { 1 }];
    let libraries = &LIBRARIES[..1 + random.below(3usize)];
    let mut modules: Vec<Drawn> = Vec::new();
    let own = libraries.iter().map(|library| ("", *library));
    for (package, library) in packages.iter().copied().chain(own) {
        for i in 0..3 + random.below(12u32) {
            modules.push(Drawn {
                package,
                name: format!("{library}.N{i}"),
                is_module: random.chance(1, 2),
            });
        }
    }
    let is_code = random.chance(1, 2);
    let has_made = is_code && random.chance(1, 2);
    let mut files = BTreeMap::new();
    let toolchain = || crate::util::TOOLCHAIN_FILE.to_owned();
    for (at, m) in modules.iter().enumerate() {
        let mut text = source(random, &modules, at, &faults);
        if has_made && m.package.is_empty() && random.chance(1, 4) {
            let its = format!("import Made.N{}", random.below(MADE));
            text = imports_too(random, &text, &its);
        }
        files.insert(m.file(), text);
    }
    if has_made {
        files.extend(made(random));
    }
    for (package, library) in packages {
        let mut text = format!("name = \"{package}\"\n");
        if random.chance(1, 3) {
            text += "requiresModuleSystem = true\n";
        }
        if *package == "dep2" {
            text += "\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n";
        }
        text += &format!("\n[[lean_lib]]\nname = \"{library}\"\nglobs = [\"{library}.+\"]\n");
        files.insert(format!("{package}/lakefile.toml"), text);
        files.insert(format!("{package}/lean-toolchain"), toolchain());
    }
    files.insert("lean-toolchain".into(), toolchain());
    files.insert("src.txt".into(), "1\n".into());
    // (a module of the workspace's own by the name of a package's: that one is what the workspace's own modules import)
    let hides = random
        .chance(1, 5)
        .then(|| random.pick(&modules).name.clone());
    let hides = hides.filter(|name| name.starts_with("Dep."));
    if let Some(name) = &hides {
        let file = format!("{}.lean", name.replace('.', "/"));
        let text = "module\npublic def of_the_workspace : Nat := 0\n";
        files.insert(file, text.into());
    }
    let has_program = random.chance(2, 5);
    if has_program {
        let own: Vec<&Drawn> = modules.iter().filter(|m| m.package.is_empty()).collect();
        let main = format!(
            "import {}\ndef main : IO Unit := IO.println \"hi\"\n",
            random.pick(&own).name
        );
        files.insert("Main.lean".into(), main);
    }
    let (name, text) = match is_code {
        true => (
            "lakefile.lean",
            in_code(random, packages, libraries, has_program, &faults, has_made)
                + &hides.map_or(String::new(), |name| {
                    format!("\nlean_lib Hides where\n  roots := #[`{name}]\n")
                }),
        ),
        false => (
            "lakefile.toml",
            in_toml(random, packages, libraries, has_program)
                + &hides.map_or(String::new(), |name| {
                    format!("\n[[lean_lib]]\nname = \"Hides\"\nroots = [\"{name}\"]\n")
                }),
        ),
    };
    files.insert(name.into(), text);
    Workspace {
        files,
        modules,
        gone: Vec::new(),
        faults,
        is_code,
    }
}

/// How many modules the library `Made` has besides the one that a target writes.
const MADE: u32 = 5;

/// The library `Made`, one of whose sources, `Made.It`, a target writes that another library needs or loads, `Gen`: each module that imports the one imports the other before it, so Lake's walk
/// has waited for the target as it comes to the source. Neither is built by itself: then Lake reads its sources first.
fn made(random: &mut Random) -> Vec<(String, String)> {
    let mut files = vec![("Gen.lean".to_owned(), "module\n".to_owned())];
    if random.chance(1, 2) {
        files.push((
            "Made/It.lean".into(),
            "module\n#eval \"as it was\"\n".into(),
        ));
    }
    for i in 0..MADE {
        let mut text = String::from("module\n");
        let below = |random: &mut Random| match i > 0 && random.chance(1, 2) {
            true => format!("import Made.N{}\n", random.below(i)),
            false => String::new(),
        };
        text += &below(random);
        if random.chance(2, 3) {
            text += "import Gen\n";
            text += &below(random);
            text += "import Made.It\n";
        }
        files.push((format!("Made/N{i}.lean"), text));
    }
    files
}

/// The source `text` with the line `import`, somewhere among its imports.
fn imports_too(random: &mut Random, text: &str, import: &str) -> String {
    let mut lines: Vec<&str> = text.lines().collect();
    let first = usize::from(lines.first().is_some_and(|line| *line == "module"));
    let imports = lines.iter().filter(|line| line.contains("import "));
    let at = first + random.below(imports.count() + 1);
    lines.insert(at, import);
    lines.join("\n") + "\n"
}

/// The source of the module `at` of `modules`.
fn source(random: &mut Random, modules: &[Drawn], at: usize, faults: &Faults) -> String {
    let m = &modules[at];
    let may = |o: &&Drawn| {
        m.package.is_empty() || o.package == m.package || (m.package, o.package) == ("dep2", "dep")
    };
    let there: Vec<&Drawn> = modules[..at].iter().filter(may).collect();
    let mut imports: Vec<String> = Vec::new();
    for _ in 0..if there.is_empty() {
        0
    } else {
        random.below(5u32)
    } {
        let near = &there[there.len().saturating_sub(10)..];
        let these = if random.chance(7, 10) { near } else { &there };
        let its = *random.pick(these);
        // (Lean refuses a module without `module` below one that has it)
        if m.is_module && !its.is_module {
            continue;
        }
        let way = if m.is_module {
            *random.pick(&WAYS)
        } else {
            WAYS[0]
        };
        let import = format!("{way} {}", its.name);
        if !imports.contains(&import) {
            imports.push(import);
        }
    }
    if m.package.is_empty() && faults.has(random, 12) {
        let later = at + random.below(modules.len() - at);
        imports.push(match random.below(3u32) {
            0 => format!("import Nobody.Has{}", random.below(3u32)),
            1 => format!("import {}", m.name),
            // (one that comes later, and may lead back)
            _ => format!("import {}", modules[later].name),
        });
    }
    if random.chance(6, 100) {
        imports.push("import Lean".into());
    }
    let mut text = String::from(if m.is_module { "module\n" } else { "" });
    for import in imports {
        text += &(import + "\n");
    }
    let def = m.name.replace('.', "_");
    let public = if m.is_module { "public " } else { "" };
    text += &format!("{public}def d_{def} : Nat := {at}\n");
    match random.below(100u32) {
        0..8 => text += &format!("#eval 1 + {at}\n"),
        8..13 if faults.0 => text += "theorem bad : 1 = 2 := rfl\n",
        13..18 => text += &format!("theorem s_{def} : 1 = 2 := sorry\n"),
        _ => {}
    }
    text
}

/// A lakefile that's code: two targets, which its libraries may need first, now and then a facet of its own, and a program.
fn in_code(
    random: &mut Random,
    packages: &[(&str, &str)],
    libraries: &[&str],
    has_program: bool,
    faults: &Faults,
    has_made: bool,
) -> String {
    let mut text = String::from("import Lake\nopen Lake DSL System\n\npackage top\n");
    for (package, _) in packages {
        text += &format!("require {package} from \"{package}\"\n");
    }
    let ms = *random.pick(&[0, 50, 300]);
    let says = if faults.has(random, 3) {
        "error \"it fails\""
    } else {
        "return ()"
    };
    text += &format!(
        "\ntarget slow pkg : FilePath := do\n  let f := pkg.dir / \"made.txt\"\n  let src ← inputTextFile (pkg.dir / \"src.txt\")\n  \
         buildFileAfterDep f src fun s => do IO.sleep {ms}; IO.FS.writeFile f (← IO.FS.readFile s)\n\
         \ntarget says pkg : Unit := Job.async do\n  logInfo \"says it\"\n  {says}\n"
    );
    if has_made {
        // (what its modules load is asked for as Lake comes back from each, and nobody waits for its job: so that one writes before there's one)
        let needs = random.pick(&[
            "needs := #[writes]",
            "extraDepTargets := #[`writes]",
            "dynlibs := #[loads]",
        ]);
        text += &format!(
            "\ndef writesIt (dir : FilePath) : IO Unit := do\n  let n ← IO.FS.readFile (dir / \"src.txt\")\n  \
             IO.FS.writeFile (dir / \"Made\" / \"It.lean\") s!\"module\\n#eval {{n}}\"\n\
             \ntarget writes pkg : Unit := Job.async do\n  IO.sleep 100\n  writesIt pkg.dir\n\
             \ntarget loads pkg : Dynlib := do\n  writesIt pkg.dir\n  let (c, so) := (pkg.dir / \"none.c\", pkg.dir / \"libloads.so\")\n  \
             IO.FS.writeFile c \"\"\n  discard <| IO.Process.run {{cmd := \"cc\", args := #[\"-shared\", \"-o\", so.toString, c.toString]}}\n  \
             return Job.pure {{path := so, name := \"loads\"}}\n\
             \nlean_lib Gen where\n  {needs}\n\nlean_lib Made\n"
        );
    }
    for library in libraries {
        let needs = [
            "",
            "  needs := #[slow]\n",
            "  needs := #[says]\n",
            "  extraDepTargets := #[`slow, `says]\n",
            "  needs := #[M0]\n",
        ];
        // (the first one can't need itself)
        let needs = random.pick(&needs[..if *library == "M0" { 4 } else { 5 }]);
        text += &format!(
            "\n@[default_target]\nlean_lib {library} where\n  globs := #[.submodules `{library}]\n{needs}"
        );
    }
    if random.chance(2, 5) {
        text += "\nmodule_facet twice mod : Unit := do\n  let j ← mod.leanArts.fetch\n  j.mapM fun _ => do logInfo s!\"twice {mod.name}\"\n";
    }
    if has_program {
        text += "\n@[default_target]\nlean_exe prog where\n  root := `Main\n";
    }
    text
}

/// One that isn't: a library may need the first one, or be built for another facet.
fn in_toml(
    random: &mut Random,
    packages: &[(&str, &str)],
    libraries: &[&str],
    has_program: bool,
) -> String {
    let quoted: Vec<String> = libraries.iter().map(|l| format!("\"{l}\"")).collect();
    let mut text = format!("name = \"top\"\ndefaultTargets = [{}]\n", quoted.join(", "));
    for (package, _) in packages {
        text += &format!("\n[[require]]\nname = \"{package}\"\npath = \"{package}\"\n");
    }
    let need = random.chance(2, 5);
    for library in libraries {
        text += &format!("\n[[lean_lib]]\nname = \"{library}\"\nglobs = [\"{library}.+\"]\n");
        if need && *library != "M0" {
            text += "needs = [\"M0\"]\n";
        }
        if random.chance(1, 5) {
            let facet = random.pick(&["olean", "leanArts", "elabArts"]);
            text += &format!("defaultFacets = [\"{facet}\"]\n");
        }
    }
    if has_program {
        text += "\n[[lean_exe]]\nname = \"prog\"\nroot = \"Main\"\n";
    }
    text
}

/// What's done before the `k`th build: mostly a line more at the end of a source, or nothing. The file, with what it says from then on, if it's there.
fn edit(random: &mut Random, of: &mut Workspace, k: usize) -> Option<(String, Option<String>)> {
    let at = random.below(of.modules.len());
    let file = of.modules[at].file();
    match random.below(20u32) {
        0..12 if of.files.contains_key(&file) => {
            let public = if of.modules[at].is_module {
                "public "
            } else {
                ""
            };
            let line = match random.below(3u32) {
                0 => format!("theorem more{k} : {k} = {k} := rfl\n"),
                1 => format!("{public}def more{k} : Nat := {k}\n"),
                _ => format!("#eval {k}\n"),
            };
            of.files.entry(file.clone()).or_default().push_str(&line);
            Some((file.clone(), of.files.get(&file).cloned()))
        }
        // it goes, or one that went is there again
        12 | 13 if of.gone.is_empty() && of.faults.0 => {
            let text = of.files.remove(&file)?;
            of.gone.push((file.clone(), text));
            Some((file, None))
        }
        12..15 if !of.gone.is_empty() => {
            let (file, text) = of.gone.pop()?;
            of.files.insert(file.clone(), text.clone());
            Some((file, Some(text)))
        }
        // one that wasn't there
        15 => {
            let library = random.pick(&LIBRARIES[..1]);
            of.modules.push(Drawn {
                package: "",
                name: format!("{library}.New{k}"),
                is_module: random.chance(1, 2),
            });
            let at = of.modules.len() - 1;
            let text = source(random, &of.modules, at, &of.faults);
            let file = of.modules[at].file();
            of.files.insert(file.clone(), text.clone());
            Some((file, Some(text)))
        }
        16 | 18 | 19 if of.is_code => {
            let text = format!("{k}\n");
            Some(("src.txt".into(), Some(text)))
        }
        // a package's modules have other options from now on
        17 => {
            let file = "dep/lakefile.toml".to_owned();
            let text = of.files.get_mut(&file)?;
            let option = format!("leanOptions = {{ maxRecDepth = {} }}\n", 600 + k);
            let rest: Vec<&str> = (text.lines())
                .filter(|line| !line.starts_with("leanOptions"))
                .collect();
            *text = option + &rest.join("\n") + "\n";
            Some((file, Some(text.clone())))
        }
        _ => None,
    }
}

/// What's asked of Lake.
fn command(random: &mut Random, of: &Workspace) -> Vec<String> {
    let all: [&[&str]; 13] = [
        &["build"],
        &["build"],
        &["build"],
        &["clean"],
        &["clean", "dep"],
        &["build", "--no-build"],
        &["build", "-v"],
        &["build", "--rehash"],
        &["build", "--old"],
        &["build", "M0"],
        &["build", "@dep"],
        &["build", "M0:static"],
        &["build"],
    ];
    let at = random.below(all.len());
    let mut command: Vec<String> = all[at].iter().map(|a| a.to_string()).collect();
    if at + 1 == all.len() {
        let own: Vec<&Drawn> = (of.modules.iter())
            .filter(|m| m.package.is_empty())
            .collect();
        command.extend((0..2).map(|_| format!("+{}", random.pick(&own).name)));
    }
    command
}

/// Whether a build says something of a module's C object: slean's Lake names a package's otherwise than stock Lake does, and so counts others.
fn has_objects(o: &Outcome) -> bool {
    [&o.out, &o.err].iter().any(|text| text.contains(":c.o"))
}

/// What a build has said: its exit code, and each job with what it says, in its order; the jobs sorted, since they end as they come. The modules `stayed` where an edit below them changed
/// nothing that they had asked for: Lake would have built each of these (spec 043 FR34). `objects`: this one or the one that it's compared with says something of a module's C object,
/// and nothing of that is compared, nor how many jobs there were.
fn said(o: &Outcome, ws: &Path, stayed: &BTreeSet<String>, objects: bool) -> (i32, Vec<String>) {
    let text = super::with_name(&format!("{}{}", o.out, o.err), ws, "<ws>");
    let mut jobs: Vec<Vec<String>> = Vec::new();
    let mut is_left_out = false;
    for line in text.lines() {
        let line = match line.rfind(" (") {
            Some(at) if line.ends_with("s)") => &line[..at],
            _ => line,
        };
        // `✔ [12/34] Built M0.N1`: Lake counts jobs as they end
        let numbers = |rest: &str| {
            let (a, b) = rest.split_once('/')?;
            let is_number = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
            (is_number(a) && is_number(b)).then_some(())
        };
        let job = line.split_once(" [").and_then(|(mark, rest)| {
            let (count, job) = rest.split_once("] ")?;
            (mark.chars().count() == 1).then_some(())?;
            numbers(count)?;
            Some((mark, job))
        });
        let is_end = line.starts_with("Some required") || line.starts_with("Build completed");
        if let Some((mark, job)) = job {
            is_left_out = job.contains(":c.o");
            let module = job.strip_prefix("Built ").filter(|m| stayed.contains(*m));
            let job = module.map_or(job.to_owned(), |m| format!("Replayed {m}"));
            jobs.push(vec![format!("{mark} {job}")]);
        } else if is_end || jobs.is_empty() {
            is_left_out = false;
            jobs.push(vec![line.to_owned()]);
        } else if !line.starts_with("trace: .>")
            && !line.contains(": compiled from its IR to ")
            // (slean writes no C: a circle doesn't lead through that)
            && !(line.starts_with("  ") && line.ends_with(":c"))
            && let Some(job) = jobs.last_mut()
        {
            job.push(line.to_owned());
        }
        if is_left_out {
            jobs.pop();
            jobs.push(Vec::new());
        }
    }
    // (one that stayed and says nothing isn't told of, unless everything is)
    let is_silent = |job: &Vec<String>| {
        let replayed = |m: &str| stayed.contains(m);
        job.len() == 1 && job[0].strip_prefix("✔ Replayed ").is_some_and(replayed)
    };
    let mut all: Vec<String> = Vec::new();
    for mut job in jobs.into_iter().filter(|job| !job.is_empty()) {
        if is_silent(&job) {
            continue;
        }
        if job[0].starts_with("Some required") {
            job.retain(|line| !line.contains(":c.o"));
            job[1..].sort();
        }
        if objects && job[0].starts_with("Build completed") {
            job.truncate(1);
            job[0] = "Build completed".into();
        }
        all.push(job.join("\n    "));
    }
    all.sort();
    (o.code, all)
}

/// What slean's Lake noted of a build (`SLEAN_LOG`): the modules that stayed as they were, how many it made from below, and how many sources it read before it looked for a library's modules.
fn noted(log: &str) -> (BTreeSet<String>, usize, usize) {
    let stays = |line: &str| {
        // (Windows writes it with the other stroke)
        let file = line.strip_suffix(".slean: stays")?.replace('\\', "/");
        let (_, module) = file.split_once("/.lake/build/lib/lean/")?;
        Some(module.replace('/', "."))
    };
    let count = |of: &str| {
        let its = |line: &str| {
            let (count, rest) = line.split_once(' ')?;
            count.parse::<usize>().ok().filter(|_| rest.ends_with(of))
        };
        log.lines().filter_map(its).sum()
    };
    (
        log.lines().filter_map(stays).collect(),
        count(" left to Lake's walk"),
        count("sources read ahead"),
    )
}

/// How many modules were made from below, how many sources were read ahead, and how many of the workspaces' steps were built well.
#[derive(Default)]
struct Asked {
    ahead: usize,
    sources: usize,
    built: usize,
    failed: usize,
}

/// What's wrong in the workspace of `seed`.
fn one(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
    seed: u64,
) -> Result<(Vec<String>, Asked), String> {
    let mut random = Random::new(seed);
    let mut of = draw(&mut random);
    let sides = ["stock", "slean"].map(|side| scratch.join(format!("{seed}-{side}")).join("w"));
    for ws in &sides {
        for (name, text) in &of.files {
            write(&ws.join(name), text)?;
        }
    }
    // (one each, since the second has what every `lean` asks, too, and in wine two processes that append to one file write over each other)
    let logs = ["ahead", "asked"].map(|area| scratch.join(format!("{seed}.{area}")));
    let to = format!(
        "lake-ahead={},asked={}",
        logs[0].display(),
        logs[1].display()
    );
    let threads = (*random.pick(&[1, 8, 40])).to_string();
    // (every other time what stays is built all the same, as Lake does)
    let again = if seed.is_multiple_of(2) {
        "all-again"
    } else {
        "none-again"
    };
    let env = [
        sysroot,
        ("LAKE_NO_CACHE", "1"),
        ("LAKE_ARTIFACT_CACHE", "false"),
        ("LEAN_NUM_THREADS", &threads),
    ];
    let mut asked = Asked::default();
    let mut before = [0, 0];
    let mut wrong = Vec::new();
    for k in 0..6 {
        let edit = (k > 0).then(|| edit(&mut random, &mut of, k)).flatten();
        let command = match k {
            0 => vec!["build".to_owned()],
            _ => command(&mut random, &of),
        };
        let args: Vec<&str> = command.iter().map(String::as_str).collect();
        for ws in &sides {
            match &edit {
                Some((file, Some(text))) => write(&ws.join(file), text)?,
                Some((file, None)) => {
                    std::fs::remove_file(ws.join(file)).map_err(|e| format!("{file}: {e}"))?;
                }
                None => {}
            }
        }
        let stock = run_in(&sides[0], lake, &args, &[&env[..], &[REFERENCE]].concat())?;
        let own = [("SLEAN_LOG", to.as_str()), ("SLEAN_DEBUG", again)];
        let slean = run_in(&sides[1], lake, &args, &[&env[..], &own].concat())?;
        let mut text = String::new();
        for (log, before) in logs.iter().zip(&mut before) {
            let all = std::fs::read(log).unwrap_or_default();
            text += &String::from_utf8_lossy(&all[*before..]);
            *before = all.len();
        }
        let (stayed, ahead, sources) = noted(&text);
        asked.ahead += ahead;
        asked.sources += sources;
        let is_well = stock.code == 0;
        asked.built += usize::from(is_well);
        asked.failed += usize::from(!is_well);
        let objects = has_objects(&stock) || has_objects(&slean);
        let (stock, slean) = (
            said(&stock, &sides[0], &stayed, objects),
            said(&slean, &sides[1], &stayed, objects),
        );
        if stock != slean {
            let alone = |a: &(i32, Vec<String>), b: &(i32, Vec<String>)| {
                let its = a.1.iter().filter(|job| !b.1.contains(job));
                format!("{} {:#?}", a.0, its.collect::<Vec<_>>())
            };
            wrong.push(format!(
                "seed {seed}, step {k}, `lake {}` on {threads} threads after {}: stock Lake alone {}\nslean alone {}",
                args.join(" "),
                match &edit {
                    Some((file, Some(text))) => {
                        format!("{file} says {:?}", text.lines().last().unwrap_or_default())
                    }
                    Some((file, None)) => format!("{file} went"),
                    None => "nothing".to_owned(),
                },
                alone(&stock, &slean),
                alone(&slean, &stock)
            ));
            break;
        }
    }
    Ok((wrong, asked))
}

/// What is wrong in the workspaces of `seeds`, by `lake`, whose toolchain `sysroot` names.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
    seeds: std::ops::Range<u64>,
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let seeds: Vec<u64> = seeds.collect();
    let at_once = (slean_oracle::machine::cpus() / 16).clamp(1, 12);
    let of = |seed: &u64| one(scratch, lake, sysroot, *seed);
    let mut wrong = Vec::new();
    let mut all = Asked::default();
    for found in crate::util::par_map(&seeds, at_once, of) {
        let (its, asked) = found?;
        wrong.extend(its);
        all.ahead += asked.ahead;
        all.sources += asked.sources;
        all.built += asked.built;
        all.failed += asked.failed;
    }
    println!(
        "  {} workspaces: {} modules made from below, {} sources read ahead, {} builds right, {} not",
        seeds.len(),
        all.ahead,
        all.sources,
        all.built,
        all.failed
    );
    // (else this says little)
    let is_little = |of: usize| of < 20 * seeds.len();
    if is_little(all.ahead) || is_little(all.sources) || all.built == 0 || all.failed == 0 {
        wrong.push(format!(
            "too little was asked: {} modules made from below, {} sources read ahead, {} builds right, {} not",
            all.ahead, all.sources, all.built, all.failed
        ));
    }
    Ok(wrong)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR146: a seed makes the same workspace with the same edits, and what two builds say is compared job by job.
    #[test]
    fn what_a_build_says_is_compared_job_by_job() {
        let files = |seed| {
            let mut random = Random::new(seed);
            let mut of = draw(&mut random);
            for k in 1..40 {
                let _ = edit(&mut random, &mut of, k);
            }
            of.files
        };
        assert_eq!(files(7), files(7));
        assert_ne!(files(7), files(8));
        let ws = Path::new("/w");
        let says = |text: &str, stayed: &[&str]| {
            let o = Outcome {
                code: 0,
                out: text.into(),
                err: String::new(),
            };
            let stayed = stayed.iter().map(|m| m.to_string()).collect();
            said(&o, ws, &stayed, has_objects(&o))
        };
        let a = "✔ [1/3] Built A (12ms)\nℹ [2/3] Built B (1.2s)\ninfo: /w/B.lean:1:0: 1\ninfo: /w/B.lean:2:0: 2\nBuild completed successfully (3 jobs).\n";
        let b = "ℹ [1/3] Built B (3ms)\ninfo: /w/B.lean:1:0: 1\ninfo: /w/B.lean:2:0: 2\n✔ [2/3] Built A\nBuild completed successfully (3 jobs).\n";
        assert_eq!(says(a, &[]), says(b, &[]));
        // the order of a job's messages, whose they are, and how many jobs there were
        for (x, y) in [
            ("2:0: 2\n", "2:0: 3\n"),
            ("(3 jobs)", "(4 jobs)"),
            ("Built A", "Replayed A"),
        ] {
            assert_ne!(says(&a.replace(x, y), &[]), says(b, &[]), "{x} {y}");
        }
        let swapped = b.replace(
            "1:0: 1\ninfo: /w/B.lean:2:0: 2",
            "2:0: 2\ninfo: /w/B.lean:1:0: 1",
        );
        assert_ne!(says(&swapped, &[]), says(b, &[]));
        let log = "4 sources read ahead\n12 modules, 3 left to Lake's walk\n/w/.lake/build/lib/lean/M0/N1.slean: stays\n\
                   /w/.lake/build/lib/lean/M0/N2.slean: runs again: x\n5 modules, 0 left to Lake's walk\n2 sources read ahead\n\
                   D:\\w\\.lake\\build\\lib\\lean\\M1\\N3.slean: stays\n";
        let stayed = ["M0.N1", "M1.N3"].map(str::to_owned);
        assert_eq!(noted(log), (stayed.into(), 17, 6));
        // one that stayed: silent, or with what it had said
        let stays = "ℹ [1/3] Replayed B\ninfo: /w/B.lean:1:0: 1\ninfo: /w/B.lean:2:0: 2\nBuild completed successfully (3 jobs).\n";
        assert_eq!(says(stays, &["A", "B"]), says(a, &["A", "B"]));
        assert_ne!(says(stays, &["B"]), says(a, &["B"]));
    }
}
