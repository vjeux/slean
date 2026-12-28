//! `cargo xtask slean-format-check` (spec 017 FR44, FR46): the gated toolchain's `lean` writes a
//! module as one `.slean` file holding exactly what it writes as `.olean` files, `SLEAN_PACK=0`
//! keeps the `.olean` files, and `leanchecker` finds and replays a module held in its own `.slean`
//! or in a directory's package pack; `slean-kcheck --olean --pack` checks a self-contained package
//! pack and refuses one that is not (spec 017 FR55); a module is its own file's, whatever that says of itself, and
//! `leanchecker` refuses a file that says two things of its module (spec 017 FR74, spec 014 FR90).

use slean_base::name;
use slean_base::names::NameLit;
use slean_oracle::toolchain::users_command;
use slean_pack::cdn::install::PACK_FILE;
use slean_pack::install::CORE;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  slean-format-check [--lean PATH]
      spec 017 FR44: compiles a `module` file and a plain one with `lean -o M.olean` and with
      `lean -o M.slean`, and checks that each `.slean` (a module pack: spec 017 DEC-9) gives back
      the `.olean` files byte for byte, and that `SLEAN_PACK=0` writes `.olean`
      files for `-o M.slean`; spec 017 FR46: `leanchecker` replays each module from its own
      `.slean` alone; spec 015 FR52: an import loads each module's parts once for each `import`
      line, not for each way to it. PATH defaults to
      target/slean-toolchain/bin/lean.
";

/// What `lean -o` writes for a module, besides the `.ilean`.
const PARTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];

const SOURCES: [(&str, &str); 2] = [
    (
        "M",
        "module\n\n@[expose] public def answer : Nat := 42\n\npublic theorem answer_eq : answer = 42 := rfl\n\ndef helper (n : Nat) : Nat := n + answer\n\n#eval helper 1\n",
    ),
    (
        "P",
        "/-- Twice n. -/\ndef double (n : Nat) : Nat := 2 * n\n\ntheorem double_two : double 2 = 4 := rfl\n\ninstance : Inhabited Bool := ⟨true⟩\n\n/-- One big number twice. -/\ndef big : Nat := 36893488147419103232\n\ntheorem big_eq : big = 36893488147419103232 := rfl\n",
    ),
];

/// spec 017 FR55: a module that imports nothing (`prelude`), whose package pack is self-contained.
const PRELUDE_SOURCE: &str = "prelude\nuniverse u\ninductive E {α : Sort u} (a : α) : α → Prop where\n  | refl : E a a\ninductive N where\n  | z : N\n  | s : N → N\nnoncomputable def N.add (n m : N) : N := N.rec (motive := fun _ => N) n (fun _ ih => N.s ih) m\ntheorem N.add_z (n : N) : E (N.add n N.z) n := E.refl\ntheorem N.add_s (n m : N) : E (N.add n (N.s m)) (N.s (N.add n m)) := E.refl\n";

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut lean = crate::util::repo_root().join("target/slean-toolchain/bin/lean");
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lean" => lean = PathBuf::from(args.next().ok_or("--lean PATH")?),
            _ => return Err(format!("slean-format-check: unknown argument {a}\n{USAGE}")),
        }
    }
    if !lean.is_file() {
        return Err(format!(
            "{}: no lean: run `cargo xtask slean` first",
            lean.display()
        ));
    }
    let dir = std::env::temp_dir().join(format!("slean-format-check-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let result = check(&lean, &dir);
    let _ = std::fs::remove_dir_all(&dir);
    result
}

/// slean-kcheck built (`cargo build --release -p slean-kernel --bin slean-kcheck`, slean-kernel
/// alone) and its path.
fn slean_kcheck() -> Result<PathBuf, String> {
    let root = crate::util::repo_root();
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let st = Command::new(cargo)
        .current_dir(&root)
        .args([
            "build",
            "-q",
            "--release",
            "-p",
            "slean-kernel",
            "--bin",
            "slean-kcheck",
        ])
        .status()
        .map_err(|e| format!("cargo build -p slean-kernel --bin slean-kcheck: {e}"))?;
    if !st.success() {
        return Err(format!(
            "cargo build -p slean-kernel --bin slean-kcheck: {st}"
        ));
    }
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target"));
    Ok(target
        .join("release")
        .join(format!("slean-kcheck{}", std::env::consts::EXE_SUFFIX)))
}

/// Where the package `package` below `dir` has its modules.
fn library_of(dir: &Path, package: &str) -> PathBuf {
    dir.join(package).join(".lake/build/lib/lean")
}

/// spec 017 FR55: `slean-kcheck --olean --pack=PATH` (the cargo target: no toolchain ships it)
/// checks every declaration of a self-contained pack
/// with slean's kernel (here the package pack of one `prelude` module, which imports nothing), and
/// refuses a pack one of whose modules imports a module it does not hold, naming both
/// (`pkg/cdn.package.slean`, whose `M` and `P` import `Init`).
fn pack_kernel_check(lean: &Path, dir: &Path) -> Result<(), String> {
    std::fs::write(dir.join("K.lean"), PRELUDE_SOURCE).map_err(|e| e.to_string())?;
    compile(lean, dir, "K", "KN.slean", false)?;
    let file = dir.join("KN.slean");
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", file.display());
    let bytes = std::fs::read(&file).map_err(|e| at(&e))?;
    let module = slean_pack::raw::Pack::of_bytes(bytes).map_err(|e| at(&e))?;
    let pkg = slean_pack::merge::package(&[&module]).map_err(|e| format!("merge: {e}"))?;
    let own = dir.join("kpkg");
    std::fs::create_dir_all(&own).map_err(|e| e.to_string())?;
    let pack = own.join("K.slean");
    std::fs::write(&pack, pkg).map_err(|e| e.to_string())?;
    let kcheck = slean_kcheck()?;
    let run = |pack: &Path| -> Result<(bool, String), String> {
        let o = users_command(&kcheck)
            .arg("--olean")
            .arg(format!("--pack={}", pack.display()))
            .current_dir(dir)
            .output()
            .map_err(|e| format!("{}: {e}", kcheck.display()))?;
        Ok((
            o.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            ),
        ))
    };
    let (ok, out) = run(&pack)?;
    let accepted = out
        .lines()
        .find_map(|l| l.strip_prefix("accepted ")?.strip_suffix(" declarations"))
        .and_then(|n| n.parse::<usize>().ok());
    // the inductives E and N (each with its constructors and recursor), N.add, N.add_z and N.add_s
    // at least
    if !ok || accepted.is_none_or(|n| n < 5) {
        return Err(format!(
            "slean-kcheck --olean --pack={}:\n{out}",
            pack.display()
        ));
    }
    let foreign = library_of(dir, "pkg").join(PACK_FILE);
    let (ok, out) = run(&foreign)?;
    if ok || !out.contains("not self-contained") || !out.contains("imports Init") {
        return Err(format!(
            "slean-kcheck --olean --pack={} (its modules import Init, which it does not hold):\n{out}",
            foreign.display()
        ));
    }
    println!(
        "ok: slean-kcheck --olean --pack accepted the {} declarations of a self-contained package pack, refused pkg/cdn.package.slean ({})",
        accepted.unwrap_or(0),
        out.lines()
            .find(|l| l.contains("not self-contained"))
            .unwrap_or("")
            .trim()
    );
    Ok(())
}

/// What the import of `lean FILE` in `work` said of its walks (`SLEAN_LOG=env-loader`): how many there were, how many parts the first asked for and how
/// many modules it built, and how often packs with more than one part were gone through. The import is right, or says `error`.
struct Walked {
    walks: usize,
    loads: usize,
    built: usize,
    packs: usize,
}

fn walked(lean: &Path, work: &Path, file: &str, error: Option<&str>) -> Result<Walked, String> {
    let o = users_command(lean)
        .arg(file)
        .current_dir(work)
        .env("LEAN_PATH", work)
        .env("SLEAN_LOG", "env-loader")
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    let err = String::from_utf8_lossy(&o.stderr).into_owned();
    let out = String::from_utf8_lossy(&o.stdout).into_owned();
    if o.status.success() != error.is_none() || !out.contains(error.unwrap_or_default()) {
        return Err(format!("lean {file}: {}\n{out}{err}", o.status));
    }
    let before = |line: &str, what: &str| -> Option<usize> {
        let (said, _) = line.split_once(what)?;
        said.rsplit(' ').next()?.parse().ok()
    };
    let lines: Vec<&str> = err.lines().filter(|l| l.starts_with("walk: ")).collect();
    let of = |what: &str| lines.first().and_then(|l| before(l, what));
    let packs = err.lines().filter(|l| l.starts_with("pack: "));
    let packs = packs.filter(|l| before(l, " parts gone through").is_some_and(|n| n > 1));
    of(" loads")
        .zip(of(" built in "))
        .map(|(loads, built)| Walked {
            walks: lines.len(),
            loads,
            built,
            packs: packs.count(),
        })
        .ok_or_else(|| format!("lean {file}: no `walk:` line\n{err}"))
}

/// spec 017 FR58: an import builds the parts of its own closure only: a `prelude` file that
/// imports nothing builds no module (it built Init's, 668 modules, 0.9 s of CPU and 650 MB),
/// while a file importing Init builds Init's. And it goes through a pack's parts once, however many modules it has of it (once a module took
/// an empty file from 0.2 to 1 s, `import Lean` from 0.4 to 3.4: a build of Mathlib hid that, with one such import in 8,300). An import that ends with an
/// error goes through its modules once, too (twice, with each module built by itself, it took 0.8 s for 0.2, at each letter that's typed of a module's name).
fn an_import_builds_its_own_modules_from_one_look_at_a_pack(
    lean: &Path,
    dir: &Path,
) -> Result<(), String> {
    let work = dir.join("own-modules");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let of = |file: &str, text: &str, error: Option<&str>| -> Result<Walked, String> {
        std::fs::write(work.join(file), text).map_err(|e| e.to_string())?;
        walked(lean, &work, file, error)
    };
    let prelude = of("Prelude.lean", "prelude\n", None)?;
    let empty = of("Empty.lean", "", None)?;
    let of_lean = of("OfLean.lean", "import Lean\n", None)?;
    let missing = Some("unknown module prefix 'Nowhere'");
    let typed = of("Typed.lean", "import Lean\nimport Nowhere\n", missing)?;
    if prelude.built != 0 || empty.built == 0 || of_lean.built <= empty.built {
        return Err(format!(
            "modules built: {} for a `prelude` file (0 expected), {} for an empty one (Init's expected), {} for `import Lean`",
            prelude.built, empty.built, of_lean.built
        ));
    }
    let packs = [prelude.packs, empty.packs, of_lean.packs, typed.packs];
    if packs != [0, 1, 1, 1] {
        return Err(format!(
            "how often the library's pack was gone through for a `prelude` file, an empty one, `import Lean`, and that with a module that isn't there: {packs:?}, not 0, 1, 1 and 1"
        ));
    }
    let walks = [prelude.walks, empty.walks, of_lean.walks, typed.walks];
    if walks != [1; 4] || typed.built != of_lean.built {
        return Err(format!(
            "walks of the same four imports: {walks:?}, not one each; modules built for `import Lean`: {}, with a module that isn't there: {}",
            of_lean.built, typed.built
        ));
    }
    println!(
        "ok: a `prelude` file builds no module, an empty file {} (Init's), each from one look at the library's pack",
        empty.built
    );
    Ok(())
}

/// spec 015 FR52: an import goes through a module's imports once for each way it is imported, not
/// for each way it is reached. The last of 24 modules, each importing the two before it, reaches the
/// first in 46,368 ways: its import loads as many parts as there are `import` lines, whatever its
/// files (counted, not timed: a slow machine passes, and a walk for each way fails in a second).
fn an_import_walks_each_import_once(lean: &Path, dir: &Path) -> Result<(), String> {
    const MODULES: usize = 24;
    // (its data's and its code's, for each of a module's two `import` lines)
    const MOST: usize = 4 * MODULES;
    for (header, import, olean) in [
        ("", "import", false),
        ("", "import", true),
        ("module\n", "public import", false),
    ] {
        let work = dir.join(format!("many-ways-{}-{olean}", header.len()));
        std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
        std::fs::write(work.join("Empty.lean"), header).map_err(|e| e.to_string())?;
        for i in 0..MODULES {
            let imports: String = (i.saturating_sub(2)..i)
                .map(|j| format!("{import} M{j}\n"))
                .collect();
            let stem = format!("M{i}");
            std::fs::write(
                work.join(format!("{stem}.lean")),
                format!("{header}{imports}def v{i} : Nat := {i}\n"),
            )
            .map_err(|e| e.to_string())?;
            let out = format!("{stem}.{}", if olean { "olean" } else { "slean" });
            compile(lean, &work, &stem, &out, olean)?;
        }
        let last = format!("M{}.lean", MODULES - 1);
        let empty = walked(lean, &work, "Empty.lean", None)?.loads;
        let full = walked(lean, &work, &last, None)?.loads;
        if full > empty + MOST {
            return Err(format!(
                "{last}'s import of {MODULES} modules ({header:?}) loaded {full} parts, an empty file's {empty}: more than {MOST} besides"
            ));
        }
    }
    println!(
        "ok: importing {MODULES} modules, each importing the two before it, loads a part an import line"
    );
    Ok(())
}

fn compile(lean: &Path, dir: &Path, src: &str, out: &str, olean: bool) -> Result<(), String> {
    let mut cmd = users_command(lean);
    cmd.arg(format!("{src}.lean"))
        .arg("-o")
        .arg(out)
        .current_dir(dir)
        .env("LEAN_PATH", dir);
    if olean {
        cmd.env("SLEAN_PACK", "0");
    }
    let o = cmd
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    if !o.status.success() {
        return Err(format!(
            "lean {src}.lean -o {out}: {}\n{}",
            o.status,
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok(())
}

/// `lean FILE` in `dir`, which is on its search path: its standard output.
fn run_lean(lean: &Path, dir: &Path, file: &str) -> Result<String, String> {
    let mut cmd = users_command(lean);
    cmd.arg(file).current_dir(dir).env("LEAN_PATH", dir);
    let o = cmd
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    let out = String::from_utf8_lossy(&o.stdout).into_owned();
    if !o.status.success() {
        return Err(format!(
            "lean {file}: {}\n{out}{}",
            o.status,
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok(out)
}

/// The files present among `stem`'s parts in `dir`, with their bytes.
fn parts_of(dir: &Path, stem: &str) -> Vec<(String, Vec<u8>)> {
    PARTS
        .iter()
        .filter_map(|ext| {
            std::fs::read(dir.join(format!("{stem}.{ext}")))
                .ok()
                .map(|b| (ext.to_string(), b))
        })
        .collect()
}

fn check(lean: &Path, dir: &Path) -> Result<(), String> {
    for (stem, text) in SOURCES {
        std::fs::write(dir.join(format!("{stem}.lean")), text).map_err(|e| e.to_string())?;
        compile(lean, dir, stem, &format!("{stem}.olean"), false)?;
        let oleans = parts_of(dir, stem);
        if oleans.is_empty() {
            return Err(format!("lean -o {stem}.olean wrote nothing"));
        }
        let native = format!("{stem}N");
        compile(lean, dir, stem, &format!("{native}.slean"), false)?;
        if !parts_of(dir, &native).is_empty() {
            return Err(format!(
                "lean -o {native}.slean left .olean files beside it"
            ));
        }
        let file = dir.join(format!("{native}.slean"));
        let at = |e: &dyn std::fmt::Display| format!("{}: {e}", file.display());
        let bytes = std::fs::read(&file).map_err(|e| at(&e))?;
        // spec 017 DEC-9: a module pack, its files written back as Lean writes them.
        if !slean_pack::raw::is_pack(&bytes) {
            return Err(at(&"not a module pack"));
        }
        let pack = slean_pack::raw::Pack::of_bytes(bytes).map_err(|e| at(&e))?;
        let mut got: Vec<(String, Vec<u8>)> = slean_pack::adapter::module_files(&pack)
            .map_err(|e| at(&e))?
            .into_iter()
            .filter_map(|(info, b)| {
                let part = slean_base::part::Part::of_level(info.level)?;
                Some((part.ext().to_owned(), b))
            })
            .collect();
        got.sort();
        let mut want = oleans.clone();
        want.sort();
        if got != want {
            let names = |v: &[(String, Vec<u8>)]| {
                v.iter()
                    .map(|(e, b)| format!("{e} ({} B)", b.len()))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            return Err(format!(
                "{}: rebuilt {}, `lean -o {stem}.olean` wrote {}",
                file.display(),
                names(&got),
                names(&want)
            ));
        }
        // spec 017 FR75: these are the files whose hashes the pack records.
        let recorded = slean_pack::adapter::part_hashes(&pack).unwrap_or_default();
        let hash = |(e, b): &(String, Vec<u8>)| (e.clone(), slean_pack::records::lake_hash(b));
        let mut hashes: Vec<(String, u64)> = got.iter().map(hash).collect();
        for (part, h) in recorded {
            hashes.retain(|x| *x != (part.ext().to_owned(), h));
        }
        if !hashes.is_empty() {
            return Err(at(&format!("recorded with other hashes: {hashes:?}")));
        }
        let size = std::fs::metadata(&file).map(|m| m.len()).unwrap_or(0);
        println!(
            "ok: {stem}.lean: {native}.slean ({size} B) rebuilds its {} .olean files byte for byte",
            want.len()
        );
        // spec 017 FR44, FR54: another file imports the module from its `.slean` alone (a module
        // pack's objects built from its rows).
        let (decl, eval) = if stem == "M" {
            ("answer", "answer + 1")
        } else {
            ("double", "double 2")
        };
        std::fs::write(
            dir.join(format!("Use{native}.lean")),
            format!("import {native}\n#check {decl}\n#eval {eval}\n"),
        )
        .map_err(|e| e.to_string())?;
        let out = run_lean(lean, dir, &format!("Use{native}.lean"))?;
        if !out.contains(&format!("{decl} ")) {
            return Err(format!("import {native}: `#check {decl}` printed {out:?}"));
        }
        println!("ok: {stem}.lean: a file importing {native} reads it from {native}.slean");
        // `SLEAN_PACK=0` keeps the `.olean` files, for stock Lean.
        let forced = format!("{stem}F");
        compile(lean, dir, stem, &format!("{forced}.slean"), true)?;
        let mut kept = parts_of(dir, &forced);
        kept.sort();
        if kept != want || dir.join(format!("{forced}.slean")).exists() {
            return Err(format!(
                "SLEAN_PACK=0 lean -o {forced}.slean: not the .olean files"
            ));
        }
        println!("ok: {stem}.lean: SLEAN_PACK=0 writes the .olean files");
        // spec 017 FR46: `leanchecker` finds and replays the module from its own `.slean`, with no
        // `.olean` beside it.
        let own = dir.join(format!("{stem}-own"));
        std::fs::create_dir_all(&own).map_err(|e| e.to_string())?;
        std::fs::copy(&file, own.join(format!("{stem}.slean"))).map_err(|e| e.to_string())?;
        leanchecker(lean, dir, &own, stem)?;
        println!("ok: {stem}.lean: leanchecker {stem} replays it from {stem}.slean alone");
    }
    // spec 017 FR54: the modules' packs merged into one package pack, the only file of a
    // search-path directory: a file importing a module reads it from there.
    package_import(lean, dir)?;
    pack_kernel_check(lean, dir)?;
    an_import_builds_its_own_modules_from_one_look_at_a_pack(lean, dir)?;
    an_import_walks_each_import_once(lean, dir)?;
    compiled_read(lean, dir)?;
    a_module_is_its_own_file_s(lean, dir)?;
    a_pack_of_two_modules_is_none_s_own(lean, dir)?;
    a_package_in_two_directories(lean, dir)?;
    a_file_that_says_two_things_is_refused(lean, dir)?;
    constants_the_kernel_did_not_make_are_refused(lean, dir)?;
    Ok(())
}

/// spec 017 FR74: two modules' packs, one of which says that it has the other's contents (its content id): `lean` and
/// `leanchecker` refuse that one, whichever of the two is imported or checked first, and read the other one from its own
/// file. The same in package packs, where nothing is read from the directory that has such a one: whatever isn't found
/// there (`Init` here) may be in it.
fn a_module_is_its_own_file_s(lean: &Path, dir: &Path) -> Result<(), String> {
    let own = dir.join("one-id");
    let _ = std::fs::remove_dir_all(&own);
    std::fs::create_dir_all(&own).map_err(|e| e.to_string())?;
    let put = |file: &str, b: &[u8]| {
        let path = own.join(file);
        if let Some(d) = path.parent() {
            std::fs::create_dir_all(d).map_err(|e| e.to_string())?;
        }
        std::fs::write(&path, b).map_err(|e| format!("{}: {e}", path.display()))
    };
    let mut packs = Vec::new();
    for (m, n) in [("One", 1), ("Two", 2)] {
        put(
            &format!("{m}.lean"),
            format!("def {m}.n : Nat := {n}\n").as_bytes(),
        )?;
        compile(lean, &own, m, &format!("{m}.slean"), false)?;
        packs.push(std::fs::read(own.join(format!("{m}.slean"))).map_err(|e| e.to_string())?);
        let pack = slean_pack::raw::Pack::of_bytes(packs[packs.len() - 1].clone());
        let pack = pack.map_err(|e| format!("{m}.slean: {e}"))?;
        // (One in Lean's library, Two in what an install left)
        let package = match m {
            "One" => slean_pack::merge::package(&[&pack]),
            _ => slean_pack::merge::packages_of([("packages", &pack)]),
        };
        packs.push(package.map_err(|e| format!("merge: {e}"))?);
    }
    let [one, one_s, two, two_s] = &mut packs[..] else {
        return Err("two modules' packs, and a package pack of each".into());
    };
    two[48..80].copy_from_slice(&one[48..80]);
    two_s[48..80].copy_from_slice(&one_s[48..80]);
    put("modules/One.slean", one)?;
    put("modules/Two.slean", two)?;
    put(&format!("packages/.lake/build/lib/lean/{CORE}"), one_s)?;
    put(&format!("packages/.lake/build/lib/lean/{PACK_FILE}"), two_s)?;
    let said = |dir: &Path, tool: &str, args: &[&str]| ran(lean, &own, dir, tool, args);
    let altered = "its contents are not those that its content id names";
    for d in [own.join("modules"), library_of(&own, "packages")] {
        for (a, b) in [("One", "Two"), ("Two", "One")] {
            let user = format!("import {a}\nimport {b}\n#eval (One.n, Two.n)\n");
            put("User.lean", user.as_bytes())?;
            // (twice: what is found right is recorded)
            for _ in 0..2 {
                let (code, out) = said(&d, "lean", &["User.lean"])?;
                // (a package's pack: which one, and what gets it again)
                let named = match out.contains(PACK_FILE) {
                    true => out.contains(": `lake clean ") && out.contains("`, then `lake build`"),
                    false => out.contains("Two"),
                };
                if code == 0 || !out.contains(altered) || !named {
                    return Err(format!("import {a}, {b} ({}): {code}\n{out}", d.display()));
                }
            }
            let (code, out) = said(&d, "leanchecker", &[a, b])?;
            if code == 0 || !out.contains(altered) {
                return Err(format!(
                    "leanchecker {a} {b} ({}): {code}\n{out}",
                    d.display()
                ));
            }
        }
        put("User.lean", b"import One\n#eval One.n\n")?;
        for (tool, file, answer) in [("lean", "User.lean", "1"), ("leanchecker", "One", "")] {
            let (code, out) = said(&d, tool, &[file])?;
            let right = match d.ends_with("modules") {
                true => code == 0 && out.trim() == answer,
                false => code != 0 && out.contains(altered) && out.contains(PACK_FILE),
            };
            if !right {
                return Err(format!("{tool} {file} ({}): {code}\n{out}", d.display()));
            }
        }
    }
    println!(
        "ok: two modules' packs of one content id: lean and leanchecker refuse the one that isn't what it says"
    );
    Ok(())
}

/// spec 017 FR74: a package's pack is no module's own file, whatever its name: `core` is no module, for stock Lean
/// neither; nor is `Two` in a pack `Two.slean` of `One` and `Two`, and with the same pack where an install puts it each
/// name is its module's, for `lean` and `leanchecker` alike. One that says it is a module's own, of two modules or with its
/// module's parts out of order, is refused by both.
fn a_pack_of_two_modules_is_none_s_own(lean: &Path, dir: &Path) -> Result<(), String> {
    let own = dir.join("two-in-one");
    let lib = library_of(&own, "both");
    let _ = std::fs::remove_dir_all(&own);
    std::fs::create_dir_all(&lib).map_err(|e| e.to_string())?;
    let write = |path: &Path, b: &[u8]| {
        std::fs::write(path, b).map_err(|e| format!("{}: {e}", path.display()))
    };
    let mut packs = Vec::new();
    for (m, n) in [("One", 1), ("Two", 2)] {
        let text = format!(
            "module\npublic def {m}.n : Nat := {n}\npublic theorem {m}.t : {n} = {n} := rfl\n"
        );
        write(&own.join(format!("{m}.lean")), text.as_bytes())?;
        compile(lean, &own, m, &format!("{m}.slean"), false)?;
        packs.push(std::fs::read(own.join(format!("{m}.slean"))).map_err(|e| e.to_string())?);
    }
    let open = |b: &[u8]| slean_pack::raw::Pack::of_bytes(b.to_vec()).map_err(|e| e.to_string());
    let modules = [("both", open(&packs[0])?), ("both", open(&packs[1])?)];
    let both = slean_pack::merge::packages_of(modules).map_err(|e| format!("merge: {e}"))?;
    let said = |tool: &str, args: &[&str]| ran(lean, &own, &lib, tool, args);
    write(&own.join("User.lean"), b"import Two\n#eval Two.n\n")?;
    write(&own.join("Core.lean"), b"import core\n")?;
    write(&lib.join("Two.slean"), &both)?;
    let (code, out) = said("lean", &["User.lean"])?;
    if code == 0 || !out.contains("unknown module prefix 'Two'") {
        return Err(format!("a package pack as Two.slean: {code}\n{out}"));
    }
    write(&lib.join(PACK_FILE), &both)?;
    let (code, out) = said("lean", &["User.lean"])?;
    if code != 0 || out.trim() != "2" {
        return Err(format!(
            "a package pack named after a module: {code}\n{out}"
        ));
    }
    let (code, out) = said("leanchecker", &["One", "Two"])?;
    if code != 0 {
        return Err(format!(
            "leanchecker One Two, of a package pack: {code}\n{out}"
        ));
    }
    let (code, out) = said("lean", &["Core.lean"])?;
    if code == 0 || !out.contains("unknown module prefix 'core'") {
        return Err(format!("import core: {code}\n{out}"));
    }
    // The profile (byte 12) of a module's own pack; and in a module's own, the levels of its first and its last
    // data part exchanged (the first byte of each part's row).
    let mut of_two = both.clone();
    of_two[12] = slean_pack::format::Profile::Module as u8;
    let mut order = packs[1].clone();
    let pack = open(&order)?;
    let parts = pack
        .sections
        .iter()
        .find(|s| s.kind == slean_pack::format::SectionKind::Parts);
    let start = parts.ok_or("Two.slean: no parts")?.range.start;
    let of: Vec<usize> = slean_pack::adapter::part_infos(&pack)
        .map_err(|e| e.to_string())?
        .iter()
        .scan(start, |at, p| {
            let row = *at;
            *at += slean_pack::raw::PART_HEAD_LEN + 8 + p.lean_version.len() + p.githash.len();
            Some(row)
        })
        .collect();
    order.swap(of[0], of[2]);
    for (what, b, says) in [
        ("two modules", of_two, "a module's own pack, of 2 modules"),
        ("parts out of order", order, "out of place"),
    ] {
        write(&lib.join("Two.slean"), &b)?;
        for (tool, arg) in [("lean", "User.lean"), ("leanchecker", "Two")] {
            let (code, out) = said(tool, &[arg])?;
            if code == 0 || !out.contains(says) {
                return Err(format!(
                    "a module's own pack, {what}: {tool}: {code}\n{out}"
                ));
            }
        }
    }
    println!(
        "ok: a package's pack is no module's own, and a module's own holds one, its parts in order"
    );
    Ok(())
}

/// spec 017 FR79: a package that two directories of the search path have, one its root module `Solo` and the other
/// `Solo.More` and another `Solo`: which of them `lean`, a program that `lean` runs and `leanchecker` take, and what they say of
/// a module that isn't there, is what stock Lean's say of the same modules in `.olean` files, in either order and however slean
/// has them.
fn a_package_in_two_directories(lean: &Path, dir: &Path) -> Result<(), String> {
    let own = dir.join("two-directories");
    let _ = std::fs::remove_dir_all(&own);
    let write = |path: &str, text: &str| -> Result<(), String> {
        let path = own.join(path);
        let parent = path.parent().ok_or("a directory")?;
        std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))
    };
    write("First/Solo.lean", "def solo := \"the first\"\n")?;
    write("Second/Solo.lean", "def solo := \"the second\"\n")?;
    write("Second/Solo/More.lean", "def more := \"below it\"\n")?;
    write("UseRoot.lean", "import Solo\n#eval solo\n")?;
    write("UseMore.lean", "import Solo.More\n#eval more\n")?;
    write(
        "Run.lean",
        "import Solo\ndef main : IO Unit := IO.println solo\n",
    )?;
    let stock = slean_test_env::stock_lean()
        .ok_or("stock Lean: set LEAN_SYSROOT")?
        .join("bin/lean");
    // Each directory's modules, as `form` has them, in `<form>/First` and `<form>/Second`; in an install's pack where Lake
    // has those of a package `First` and a package `Second`.
    let library = |form: &str, d: &str| match form {
        "package" => library_of(&own.join(form), d),
        _ => own.join(form).join(d),
    };
    let build = |form: &str, with: &Path, end: &str| -> Result<(), String> {
        for d in ["First", "Second"] {
            let to = library(form, d);
            std::fs::create_dir_all(to.join("Solo")).map_err(|e| e.to_string())?;
            let from = own.join(d);
            let there = |m: &&str| from.join(format!("{m}.lean")).is_file();
            for m in ["Solo", "Solo/More"].into_iter().filter(there) {
                let out = to.join(format!("{m}{end}"));
                compile(with, &from, m, &out.to_string_lossy(), end == ".olean")?;
            }
            // (the directory `Solo` is there with a module in it)
            let _ = std::fs::remove_dir(to.join("Solo"));
        }
        Ok(())
    };
    build("stock", &stock, ".olean")?;
    build("olean", lean, ".olean")?;
    build("slean", lean, ".slean")?;
    for d in ["First", "Second"] {
        let packs = ["Solo", "Solo/More"].map(|m| own.join(format!("slean/{d}/{m}.slean")));
        let packs = packs.iter().filter(|p| p.is_file());
        let packs: Result<Vec<_>, _> = packs.map(|p| slean_pack::install::open(p)).collect();
        let packs = packs.map_err(|e| e.to_string())?;
        let packs: Vec<_> = packs.iter().map(|p| &**p).collect();
        let pack = slean_pack::merge::packages_of(packs.into_iter().map(|p| (d, p)));
        let pack = pack.map_err(|e| e.to_string())?;
        let to = library("package", d);
        std::fs::create_dir_all(&to).map_err(|e| e.to_string())?;
        std::fs::write(to.join(PACK_FILE), pack).map_err(|e| e.to_string())?;
    }
    let mut asked = 0;
    let mut differ = Vec::new();
    let mut crashed = Vec::new();
    for (first, second) in [("First", "Second"), ("Second", "First")] {
        // what the first form's tool says, with its directories named the same
        let said = |with: &Path, forms: [&str; 2], tool: &str, args: &[&str]| {
            let dirs = [library(forms[0], first), library(forms[1], second)];
            let path = std::env::join_paths(&dirs).map_err(|e| e.to_string())?;
            let (code, mut out) = ran(with, &own, Path::new(&path), tool, args)?;
            for (d, name) in dirs.iter().zip([first, second]) {
                out = out.replace(&*d.to_string_lossy(), name);
            }
            Ok::<_, String>((code, out))
        };
        for (tool, args) in [
            ("lean", &["UseRoot.lean"][..]),
            ("lean", &["UseMore.lean"]),
            ("lean", &["--run", "Run.lean"]),
            ("leanchecker", &["Solo"]),
            ("leanchecker", &["Solo.More"]),
        ] {
            let what = format!("{tool} {args:?}, {first} before {second}");
            let ask = || said(&stock, ["stock", "stock"], tool, args);
            let stock_s = stock_says(&what, &mut crashed, ask)?;
            for a in ["olean", "slean", "package"] {
                for b in ["olean", "slean", "package"] {
                    let ours = said(lean, [a, b], tool, args)?;
                    asked += 1;
                    if ours != stock_s {
                        differ.push(format!(
                            "{tool} {args:?}, {first} in {a}, {second} in {b}:\n  stock: {stock_s:?}\n  slean: {ours:?}"
                        ));
                    }
                }
            }
        }
    }
    if !differ.is_empty() {
        return Err(format!(
            "a package in two directories: {} of {asked} answers differ:\n{}",
            differ.len(),
            differ.join("\n")
        ));
    }
    println!(
        "ok: a package in two directories of the search path: {asked} answers, each stock Lean's{}",
        asked_again(&crashed)
    );
    Ok(())
}

/// spec 014 FR93: `leanchecker` refuses a module holding a constant the kernel did not make
/// as the module states it. The test writes each module itself, by changing one constant of a
/// module slean compiled or adding one to it; the unchanged module passes both ways. What stock Lean's
/// `leanchecker` refuses, slean's refuses in the same words (a panic's of Lean's own among them, where a block
/// names a definition); what only slean's refuses, it names, and doesn't panic.
fn constants_the_kernel_did_not_make_are_refused(lean: &Path, dir: &Path) -> Result<(), String> {
    let stock = slean_test_env::stock_lean()
        .ok_or("stock Lean: set LEAN_SYSROOT")?
        .join("bin/lean");
    let own = dir.join("not-as-made");
    let _ = std::fs::remove_dir_all(&own);
    std::fs::create_dir_all(&own).map_err(|e| e.to_string())?;
    std::fs::write(
        own.join("G.lean"),
        "mutual\n\
         inductive PA : Type\n  | mk : PA\n\
         inductive PB : Bool → Type\n  | mk : (b : Bool) → (h : b = false) → PB true\n\
         end\n\
         inductive Z : Prop\n\
         def d : Nat := 0\n",
    )
    .map_err(|e| e.to_string())?;
    compile(lean, &own, "G", "G.olean", true)?;
    std::fs::write(
        own.join("Make.lean"),
        r##"import Lean
open Lean

def nat : Expr := mkConst ``Nat

def changed (d : ModuleData) (n : Name) (f : ConstantInfo → ConstantInfo) : ModuleData :=
  { d with constants := d.constants.map fun c => if c.name == n then f c else c }

def added (d : ModuleData) (c : ConstantInfo) : ModuleData :=
  { d with constNames := d.constNames.push c.name, constants := d.constants.push c }

def mapInductive (f : InductiveVal → InductiveVal) : ConstantInfo → ConstantInfo
  | .inductInfo v => .inductInfo (f v)
  | c => c

def extraInductive (names : List Name) (ty : Expr := nat) : ConstantInfo :=
  .inductInfo { name := `bad, levelParams := [], type := ty, numParams := 0, numIndices := 0, all := names, ctors := [], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }

def extraCtor (ty : Expr) (unsafeFlag : Bool := false) : ConstantInfo :=
  .ctorInfo { name := `bad, levelParams := [], type := ty, induct := `Z, cidx := 0, numParams := 0, numFields := 0, isUnsafe := unsafeFlag }

def main : IO Unit := do
  let (d, _) ← readModuleData "G.olean"
  let save (dir : String) (d : ModuleData) : IO Unit := do
    IO.FS.createDirAll dir
    -- the tree that Lean finds constants by, of the same constants
    let d := { d with constTrie? := some (.ofArrays d.constNames d.constants) }
    saveModuleData (dir ++ "/G.olean") `G d
  save "good" d
  save "stray-inductive" (added d (extraInductive [`Z]))
  save "empty-inductive" (added d (extraInductive []))
  save "definition-in-all" (added d (extraInductive [`bad, `d] (mkSort 1)))
  save "counts" (changed d `PB (mapInductive fun v =>
    { v with numParams := 1, numIndices := 0 }))
  save "extra-constructor" (added d (extraCtor nat))
  save "unsafe-constructor" (added
    (changed d `Z (mapInductive fun v => { v with ctors := [`bad] }))
    (extraCtor (mkConst `Z) true))
  save "definition-as-constructor"
    (changed d `Z (mapInductive fun v => { v with ctors := [`d] }))
  save "quotient" (added d (.quotInfo
    { name := `bad, levelParams := [], type := nat, kind := .type }))
  save "altered-quotient" (added d (.quotInfo
    { name := ``Quot, levelParams := [], type := nat, kind := .type }))
"##,
    )
    .map_err(|e| e.to_string())?;
    let o = users_command(lean)
        .args(["--run", "Make.lean"])
        .current_dir(&own)
        .env("LEAN_PATH", &own)
        .env("XDG_CACHE_HOME", own.join("cache-home"))
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    if !o.status.success() {
        return Err(format!(
            "lean --run Make.lean: {}\n{}{}",
            o.status,
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    for args in [&["G"][..], &["--fresh", "G"]] {
        let (code, out) = ran(lean, &own, &own.join("good"), "leanchecker", args)?;
        if code != 0 {
            return Err(format!("unchanged: leanchecker {args:?}: {code}\n{out}"));
        }
    }
    let mut crashed = Vec::new();
    for (case, names) in [
        ("stray-inductive", "bad"),
        ("empty-inductive", "bad"),
        ("definition-in-all", "d"),
        ("counts", "PB"),
        ("extra-constructor", "bad"),
        ("unsafe-constructor", "bad"),
        ("definition-as-constructor", "d"),
        ("quotient", "bad"),
        ("altered-quotient", "Quot"),
    ] {
        let of = |lean: &Path, args: &[&str]| ran(lean, &own, &own.join(case), "leanchecker", args);
        let (code, out) = of(lean, &["G"])?;
        let (fresh, fresh_out) = of(lean, &["--fresh", "G"])?;
        for (code, out) in [(code, &out), (fresh, &fresh_out)] {
            if code == 0 || !out.contains(names) {
                return Err(format!(
                    "{case}: leanchecker G, or --fresh G: {code}\n{out}"
                ));
            }
        }
        let ask = || of(&stock, &["G"]);
        let (stock_code, stock_out) =
            stock_says(&format!("leanchecker G, {case}"), &mut crashed, ask)?;
        let as_stock = (code, &out) == (stock_code, &stock_out);
        // (stock's `--fresh` takes a minute, and isn't asked)
        let panics = |out: &str| out.contains("PANIC");
        if !(as_stock || stock_code == 0 && !panics(&out)) || panics(&fresh_out) != panics(&out) {
            return Err(format!(
                "{case}: leanchecker G: {code}\n{out}\n--fresh G: {fresh}\n{fresh_out}\nstock Lean's: {stock_code}\n{stock_out}"
            ));
        }
    }
    std::fs::write(own.join("User.lean"), "import G\n#check @Quot\n").map_err(|e| e.to_string())?;
    let altered = own.join("altered-quotient");
    // (stock Lean v4.37.0 takes the two for compared when G was compiled, and finds its import's: spec 017 FR20)
    let (code, out) = ran(lean, &own, &altered, "lean", &["User.lean"])?;
    if code == 0 || !out.contains("import G failed, environment already contains 'Quot' from Init")
    {
        return Err(format!("import G with a `Quot` of its own: {code}\n{out}"));
    }
    println!(
        "ok: leanchecker refuses constants the kernel did not make as stated, and accepts the module unchanged{}",
        asked_again(&crashed)
    );
    Ok(())
}

/// spec 014 FR90: `leanchecker` refuses a module whose files hold two different things of it (here each changed in
/// one place, in `.olean` files and in a pack), and `lean` one whose names or code do. The same files unchanged both
/// accept.
fn a_file_that_says_two_things_is_refused(lean: &Path, dir: &Path) -> Result<(), String> {
    use slean_olean::{Image, ModuleData, Ptr};
    let own = dir.join("two-sayings");
    let _ = std::fs::remove_dir_all(&own);
    std::fs::create_dir_all(own.join("lib")).map_err(|e| e.to_string())?;
    let text = "module\npublic theorem t : 1 + 1 = 2 := rfl\npublic def n : Nat := 2\n";
    std::fs::write(own.join("S.lean"), text).map_err(|e| e.to_string())?;
    compile(lean, &own, "S", "S.olean", true)?;
    let parts = [
        "S.olean",
        "S.olean.server",
        "S.olean.private",
        "S.ir.sig",
        "S.ir",
    ];
    let read = |f: &str| std::fs::read(own.join(f)).map_err(|e| format!("{f}: {e}"));
    let good: Vec<Vec<u8>> = parts.iter().map(|f| read(f)).collect::<Result<_, _>>()?;
    let bad = |e: slean_olean::Error| format!("S.olean: {e}");
    let img = Image::open_module(&own.join("S.olean")).map_err(bad)?;
    let shown = ModuleData::read(&img, img.parts()[0].root()).map_err(bad)?;
    let whole = ModuleData::read(&img, img.root()).map_err(bad)?;
    // (which file holds the object at `p`, and where)
    let at = |p: Ptr| -> Result<(usize, usize), String> {
        let i = img.part_of(p.0).ok_or("a pointer into no part")?;
        Ok((i, (p.0 - img.parts()[i].base()) as usize))
    };
    let list = |data: &ModuleData, i| img.ctor(data.ptr, "a module").and_then(|o| o.field(i));
    // The axiom that stands for `t` in the exported part, and `t`'s name.
    let axiom = shown
        .constants
        .iter()
        .zip(&shown.const_names)
        .find(|(_, n)| img.name_is(**n, name!("t")).unwrap_or(false))
        .ok_or("S.olean: no t")?;
    let value = img
        .ctor(*axiom.0, "t")
        .and_then(|o| o.field(0))
        .map_err(bad)?;
    // The root of the module's code, and where in it the names of what the code declares are.
    let code = [own.join(parts[3]), own.join(parts[4])];
    let code = Image::open_chain(&code).map_err(bad)?;
    let root = (code.root().0 - code.parts()[1].base()) as usize;
    let (names, n) = (at(list(&whole, 1).map_err(bad)?)?, whole.const_names.len());
    let constants = at(list(&whole, 2).map_err(bad)?)?;
    let place = |name: NameLit| {
        let is = |p: &Ptr| img.name_is(*p, name).unwrap_or(false);
        whole
            .const_names
            .iter()
            .position(is)
            .ok_or(format!("S.olean: no {}", name.text()))
    };
    let (t_at, n_at) = (place(name!("t"))?, place(name!("n"))?);
    // Each change: the file, where in it, what `leanchecker` then says, and `lean` (which compares the names, and looks
    // for constants in the code).
    type Change = Box<dyn Fn(&mut [u8])>;
    let changes: [(&str, (usize, usize), Change, &str, Option<&str>); 5] = [
        (
            "one constant listed twice",
            (names.0, 0),
            Box::new(move |b| {
                // (`n`'s name and `n` in the places of `t`'s: elements of the two arrays)
                for list in [names.1, constants.1] {
                    b.copy_within(
                        list + 24 + 8 * n_at..list + 32 + 8 * n_at,
                        list + 24 + 8 * t_at,
                    );
                }
            }),
            "the constant n is listed twice",
            // (stock Lean's import of v4.37.0 finds the constants by the tree beside the lists, and takes it)
            Some("t is another in the tree of the module's names"),
        ),
        (
            "two names changed places in the list",
            names,
            Box::new(move |b| {
                // (an array's elements begin at its 24th byte)
                for i in 0..8 {
                    b.swap(24 + i, 24 + 8 * (n - 1) + i);
                }
            }),
            "is listed as",
            Some("is listed as"),
        ),
        (
            "the exported part's theorem is unsafe",
            at(value)?,
            Box::new(|b| b[16] = 1),
            "t is another constant in the module's last part",
            None,
        ),
        (
            "a name's hash changed",
            at(*axiom.1)?,
            Box::new(|b| b[24] ^= 1),
            "the name at",
            None,
        ),
        (
            "the names that the code declares, listed as constants",
            (4, root),
            Box::new(|b| {
                // (`ModuleData`'s fields 1 and 2, the constants' names and the constants, as 3)
                b.copy_within(32..40, 16);
                b.copy_within(32..40, 24);
            }),
            "the module's code holds",
            Some("the module's code holds"),
        ),
    ];
    let lib = own.join("lib");
    let put = |files: &[Vec<u8>]| -> Result<(), String> {
        for (f, b) in parts.iter().zip(files) {
            std::fs::write(lib.join(f), b).map_err(|e| format!("{f}: {e}"))?;
        }
        Ok(())
    };
    let checked = |args: &[&str]| ran(lean, &own, &lib, "leanchecker", args);
    let refused = |what: &str, says: &str| -> Result<(), String> {
        for args in [&["S"][..], &["--fresh", "S"]] {
            let (code, out) = checked(args)?;
            if code == 0 || !out.contains(says) {
                return Err(format!("{what}: leanchecker {args:?}: {code}\n{out}"));
            }
        }
        Ok(())
    };
    put(&good)?;
    std::fs::write(own.join("User.lean"), "import S\n#eval n\n").map_err(|e| e.to_string())?;
    let imported = || ran(lean, &own, &lib, "lean", &["User.lean"]);
    for (tool, (code, out)) in [
        ("leanchecker S", checked(&["S"])?),
        ("import S", imported()?),
    ] {
        if code != 0 {
            return Err(format!("{tool}: {code}\n{out}"));
        }
    }
    for (what, (file, offset), change, says, import_says) in &changes {
        let mut files = good.clone();
        change(&mut files[*file][*offset..]);
        put(&files)?;
        refused(what, says)?;
        // (twice: what an import finds right it records)
        for (code, out) in [imported()?, imported()?] {
            let refused_too = code != 0 && import_says.is_some_and(|says| out.contains(says));
            if !refused_too && (code != 0 || import_says.is_some()) {
                return Err(format!("{what}: lean: {code}\n{out}"));
            }
        }
        // The same parts in a pack, which keeps no list of names and no hash.
        if says.contains("part") {
            let img = Image::open_module(&lib.join("S.olean")).map_err(bad)?;
            let pack = slean_pack::adapter::module_pack(&name!("S").into(), &img, None, Vec::new());
            let pack = pack.map_err(|e| format!("S.slean: {e}"))?;
            for f in parts {
                std::fs::remove_file(lib.join(f)).map_err(|e| e.to_string())?;
            }
            std::fs::write(lib.join("S.slean"), pack).map_err(|e| e.to_string())?;
            refused(&format!("{what}, in a pack"), says)?;
            std::fs::remove_file(lib.join("S.slean")).map_err(|e| e.to_string())?;
        }
    }
    // What is no `module`, with the server's part of one beside it.
    std::fs::write(own.join("S.lean"), "def n : Nat := 2\n").map_err(|e| e.to_string())?;
    compile(lean, &own, "S", "S.olean", true)?;
    for f in &parts[2..] {
        std::fs::remove_file(lib.join(f)).map_err(|e| e.to_string())?;
    }
    std::fs::write(lib.join(parts[0]), read(parts[0])?).map_err(|e| e.to_string())?;
    std::fs::write(lib.join(parts[1]), &good[1]).map_err(|e| e.to_string())?;
    let (code, out) = checked(&["S"])?;
    if code == 0 || !out.contains("is a part of no module") {
        return Err(format!(
            "a server's part beside no module's file: leanchecker S: {code}\n{out}"
        ));
    }
    std::fs::remove_file(lib.join(parts[1])).map_err(|e| e.to_string())?;
    let (code, out) = checked(&["S"])?;
    if code != 0 {
        return Err(format!("leanchecker S, no module: {code}\n{out}"));
    }
    println!(
        "ok: leanchecker refuses a module whose files say two things of it, and accepts it as it was written"
    );
    Ok(())
}

/// What stock Lean says to `ask`, `what` in words, again after a crash, which `crashed` notes ([`slean_test_env::again_after_a_crash`]):
/// a code below 0 is a signal ([`ran`]).
fn stock_says(
    what: &str,
    crashed: &mut Vec<String>,
    ask: impl Fn() -> Result<(i32, String), String>,
) -> Result<(i32, String), String> {
    let died = |said: &(i32, String)| said.0 < 0;
    let (said, times) = slean_test_env::again_after_a_crash(8, ask, died)?;
    if died(&said) {
        return Err(format!(
            "{what}: stock Lean itself dies of signal {} each time",
            -said.0
        ));
    }
    if times > 0 {
        crashed.push(format!("{what}, {times}"));
    }
    Ok(said)
}

/// What a check says at its end of the runs of stock Lean's that `crashed` notes.
fn asked_again(crashed: &[String]) -> String {
    match crashed {
        [] => String::new(),
        _ => format!(
            " (stock Lean crashed, and was asked again: {})",
            crashed.join("; ")
        ),
    }
}

/// The toolchain's `tool` with `args`, run in `dir` with `lib` on its search path: its exit code, or the signal that ended it as a
/// negative number, and what it says.
fn ran(
    lean: &Path,
    dir: &Path,
    lib: &Path,
    tool: &str,
    args: &[&str],
) -> Result<(i32, String), String> {
    let bin = lean.parent().unwrap_or(Path::new("."));
    let o = users_command(bin.join(tool))
        .args(args)
        .current_dir(dir)
        // (`leanchecker` asks the first `lean` there for its toolchain)
        .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
        .env("LEAN_PATH", lib)
        .env("XDG_CACHE_HOME", dir.join("cache-home"))
        // (a panic says where it was, which is another place in each program)
        .env("LEAN_BACKTRACE", "0")
        .output()
        .map_err(|e| format!("{tool}: {e}"))?;
    let (out, err) = (
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr),
    );
    #[cfg(unix)]
    let signal = std::os::unix::process::ExitStatusExt::signal(&o.status);
    #[cfg(not(unix))]
    let signal = None;
    let ended = signal.map_or(-1, |s: i32| -s);
    Ok((o.status.code().unwrap_or(ended), format!("{out}{err}")))
}

/// spec 017 FR57: a program compiled against slean's runtime (`lean -c`, then `leanc`; it imports
/// Lean, as a program reading module data does) reads module data with `CompactedRegion.read`, as
/// Lean's `readModuleDataParts` does: `M.olean`, which no file holds but `M.slean`, its module pack,
/// does; `M.slean` itself, as Lake's setup files name it; and `P.olean` of a directory whose package
/// pack holds `P`. Each read answers.
fn compiled_read(lean: &Path, dir: &Path) -> Result<(), String> {
    let own = dir.join("compiled-read");
    std::fs::create_dir_all(&own).map_err(|e| e.to_string())?;
    std::fs::copy(dir.join("MN.slean"), own.join("M.slean")).map_err(|e| e.to_string())?;
    std::fs::write(
        own.join("Main.lean"),
        "import Lean\n\
         @[extern \"lean_compacted_region_read\"]\n\
         opaque regionRead (fname : @& System.FilePath) (deps : @& Array USize) : IO (NonScalar × USize)\n\
         def main (args : List String) : IO Unit := do\n  \
           for a in args do\n    \
             let _ ← regionRead a #[]\n    \
             IO.println s!\"read {(System.FilePath.mk a).fileName.getD a}\"\n",
    )
    .map_err(|e| e.to_string())?;
    // The toolchain's own runtime library, for the program that it links.
    let sysroot = lean
        .parent()
        .and_then(Path::parent)
        .ok_or("the toolchain of lean")?
        .to_path_buf();
    let run = |program: &Path, args: &[&Path]| -> Result<String, String> {
        let o = users_command(program)
            .args(args)
            .current_dir(&own)
            .env("LEAN_SYSROOT", &sysroot)
            .output()
            .map_err(|e| format!("{}: {e}", program.display()))?;
        // Nothing on standard error either: a package pack where a module is held is no store
        // (spec 035 FR22).
        if !o.status.success() || !o.stderr.is_empty() {
            return Err(format!(
                "{}: {}\n{}{}",
                program.display(),
                o.status,
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        Ok(String::from_utf8_lossy(&o.stdout).into_owned())
    };
    run(
        lean,
        &[Path::new("-c"), Path::new("Main.c"), Path::new("Main.lean")],
    )?;
    run(
        &lean.with_file_name("leanc"),
        &[Path::new("-o"), Path::new("main"), Path::new("Main.c")],
    )?;
    let reads = [
        own.join("M.olean"),
        own.join("M.slean"),
        library_of(dir, "pkg").join("P.olean"),
    ];
    let reads: Vec<&Path> = reads.iter().map(|p| p.as_path()).collect();
    // A failed read is run again with the held parts' log (`SLEAN_LOG=held-parts`), which says
    // which pack gave each file or why none did.
    let logged = |e: String| -> String {
        let log = own.join("held-parts.log");
        let _ = users_command(own.join("main"))
            .args(&reads)
            .current_dir(&own)
            .env("LEAN_SYSROOT", &sysroot)
            .env("SLEAN_LOG", format!("held-parts={}", log.display()))
            .output();
        format!(
            "{e}\nheld parts:\n{}",
            std::fs::read_to_string(&log).unwrap_or_default()
        )
    };
    let out = run(&own.join("main"), &reads).map_err(logged)?;
    if out != "read M.olean\nread M.slean\nread P.olean\n" {
        return Err(logged(format!("a compiled program's reads: {out:?}")));
    }
    println!(
        "ok: a compiled program reads M.olean and M.slean from M's module pack, P.olean from a package pack"
    );
    Ok(())
}

/// spec 017 FR54: the module packs `MN.slean` and `PN.slean` (modules `M` and `P`, the files
/// they were compiled from) merged into a package pack `pkg/cdn.package.slean`, imported from it alone.
fn package_import(lean: &Path, dir: &Path) -> Result<(), String> {
    let read = |n: &str| -> Result<slean_pack::raw::Pack, String> {
        let p = dir.join(format!("{n}.slean"));
        let b = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        slean_pack::raw::Pack::of_bytes(b).map_err(|e| format!("{}: {e}", p.display()))
    };
    let (m, p) = (read("MN")?, read("PN")?);
    let pkg = slean_pack::merge::packages_of([("pkg", &m), ("pkg", &p)]);
    let pkg = pkg.map_err(|e| format!("merge: {e}"))?;
    let lib = library_of(dir, "pkg");
    std::fs::create_dir_all(&lib).map_err(|e| e.to_string())?;
    std::fs::write(lib.join(PACK_FILE), pkg).map_err(|e| e.to_string())?;
    let user = dir.join("pkg-user");
    std::fs::create_dir_all(&user).map_err(|e| e.to_string())?;
    // spec 017 FR59: P's docstring and declaration ranges, entries the package pack's import
    // defers, read when asked for, and a definition compiled against P's and Lean's: each lookup of
    // one name builds its entry alone, no module's entries whole (the compiler built every
    // declaration of `Init.Prelude` to compile a file's first `def`).
    let log = user.join("deferred-entries.log");
    let _ = std::fs::remove_file(&log);
    std::fs::write(
        user.join("Use.lean"),
        "import Lean\nimport M\nimport P\n#check answer\ndef two (n : Nat) : Nat := double n + 0\n#eval answer + two 2\nopen Lean in\n#eval show MetaM Unit from do\n  IO.println s!\"doc: {(← findDocString? (← getEnv) ``double)}\"\n  IO.println s!\"range: {(← findDeclarationRanges? ``double).isSome}\"\n",
    )
    .map_err(|e| e.to_string())?;
    let o = users_command(lean)
        .arg("Use.lean")
        .current_dir(&user)
        .env("LEAN_PATH", &lib)
        .env("SLEAN_LOG", format!("deferred-entries={}", log.display()))
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    let out = String::from_utf8_lossy(&o.stdout);
    let whole = std::fs::read_to_string(&log).unwrap_or_default();
    if !whole.is_empty() {
        return Err(format!(
            "a lookup of one name built a module's entries whole:\n{whole}"
        ));
    }
    // spec 035 FR22: a package pack where a module is held is read by the pack readers alone (a
    // store reader opening it printed "corrupt database" on every such import).
    if !o.status.success()
        || !out.contains("answer ")
        || !out.contains("46")
        || !out.contains("doc: (some (Twice n.")
        || !out.contains("range: true")
        || !o.stderr.is_empty()
    {
        return Err(format!(
            "import from a package pack: {}\n{out}{}",
            o.status,
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    println!(
        "ok: a file importing M and P reads them from the package pack pkg/cdn.package.slean alone, P's docstring and ranges when asked for"
    );
    // spec 017 FR59: an `--incr-save` snapshot of a file importing P holds P's deferred entries
    // (its compiler declarations), which `--incr-load` then compiles a changed command with.
    let incr = |src: &str, flag: &str| -> Result<String, String> {
        std::fs::write(user.join("Incr.lean"), src).map_err(|e| e.to_string())?;
        let o = users_command(lean)
            .args([
                "-Dlinter.all=false",
                "-DElab.inServer=true",
                "-DstderrAsMessages=false",
                flag,
                "Incr.lean",
            ])
            .current_dir(&user)
            .env("LEAN_PATH", &lib)
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        let err = String::from_utf8_lossy(&o.stderr).into_owned();
        if !o.status.success() {
            return Err(format!(
                "lean {flag} Incr.lean: {}\n{}{err}",
                o.status,
                String::from_utf8_lossy(&o.stdout)
            ));
        }
        Ok(err)
    };
    let saved = incr(
        "import P\n#eval IO.eprintln s!\"first {double 1}\"\n#eval IO.eprintln s!\"second {double 2}\"\n",
        "--incr-save=incr.snap",
    )?;
    let loaded = incr(
        "import P\n#eval IO.eprintln s!\"first {double 1}\"\n#eval IO.eprintln s!\"changed {double 3}\"\n",
        "--incr-load=incr.snap",
    )?;
    if !saved.contains("second 4") || !loaded.contains("changed 6") || loaded.contains("first 2") {
        return Err(format!(
            "--incr-save then --incr-load over a package pack:\nsaved:\n{saved}\nloaded:\n{loaded}"
        ));
    }
    println!(
        "ok: an --incr-save snapshot over the package pack holds its deferred entries: --incr-load compiles a changed command"
    );
    // spec 017 FR56: the interpreter environment of P (and of the core it imports, from the
    // toolchain's files) reads P's IR and attributes from the package pack's rows.
    let core = lean
        .parent()
        .and_then(|b| b.parent())
        .map(|t| t.join("lib/lean"))
        .ok_or("the toolchain's lib/lean")?;
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &[slean_ir::name::Name::from_dotted("P")],
        &[lib.clone(), core],
    )
    .map_err(|e| format!("FileEnv over the package pack: {e}"))?;
    let decl = env
        .decl(&slean_ir::name::Name::from_dotted("double"))
        .ok_or("FileEnv over the package pack: no IR for `double`")?
        .map_err(|e| format!("FileEnv over the package pack: {e}"))?;
    let infos = env.module_infos()?;
    if !infos
        .iter()
        .any(|m| m.name.to_string() == "P" && !m.is_module)
    {
        return Err("FileEnv over the package pack: no module P".into());
    }
    println!(
        "ok: P's IR read from the package pack's rows ({} declarations, `double` decoded: {} parameter)",
        env.num_decls(),
        decl.params().len()
    );
    Ok(())
}

/// `leanchecker module` with `lib` on `LEAN_PATH` and a cache home under `dir`.
fn leanchecker(lean: &Path, dir: &Path, lib: &Path, module: &str) -> Result<(), String> {
    let checker = lean.with_file_name("leanchecker");
    // leanchecker runs `lean` itself: the toolchain's, first on PATH.
    let bin = lean.parent().unwrap_or(Path::new("."));
    let o = users_command(&checker)
        .arg(module)
        .current_dir(dir)
        .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
        .env("LEAN_PATH", lib)
        .env("XDG_CACHE_HOME", dir.join("cache-home"))
        .output()
        .map_err(|e| format!("{}: {e}", checker.display()))?;
    if !o.status.success() {
        return Err(format!(
            "leanchecker {module} (LEAN_PATH={}): {}\n{}{}",
            lib.display(),
            o.status,
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR86: stock Lean's own crash is no answer to compare with: the check tells it, or is an error if it comes each time.
    #[test]
    fn a_crash_of_stock_leans_is_told() {
        let mut crashed = Vec::new();
        let mut after = |died: usize, code: i32| {
            let asked = std::cell::Cell::new(0);
            let ask = || {
                asked.set(asked.get() + 1);
                Ok((if asked.get() > died { code } else { -11 }, "said".into()))
            };
            let said = stock_says("leanchecker Solo", &mut crashed, ask);
            (said.map(|(code, _)| code), asked_again(&crashed))
        };
        assert_eq!(after(0, 1), (Ok(1), String::new()));
        let told = " (stock Lean crashed, and was asked again: leanchecker Solo, 2)";
        assert_eq!(after(2, 0), (Ok(0), told.into()));
        assert!(after(99, 0).0.unwrap_err().contains("signal 11"));
    }

    /// spec 004 FR86: a signal is told from an exit code.
    #[cfg(unix)]
    #[test]
    fn a_signal_is_no_exit_code() {
        use std::os::unix::fs::PermissionsExt as _;
        let dir = std::env::temp_dir().join(format!("slean-format-signal-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for (name, text, code) in [
            ("dies", "kill -SEGV $$", -11),
            ("ends", "echo out; exit 3", 3),
        ] {
            let tool = dir.join(name);
            slean_test_env::script(&tool, &format!("#!/bin/sh\n{text}\n"));
            std::fs::set_permissions(&tool, std::fs::Permissions::from_mode(0o755)).unwrap();
            assert_eq!(
                ran(&dir.join("lean"), &dir, &dir, name, &[]).unwrap().0,
                code
            );
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
