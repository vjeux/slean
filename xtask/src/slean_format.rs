//! `cargo xtask slean-format-check` (spec 017 FR44, FR46): the gated toolchain's `lean` writes a
//! module as one `.slean` file holding exactly what it writes as `.olean` files, `SLEAN_PACK=0`
//! keeps the `.olean` files, and `leanchecker` finds and replays a module held in its own `.slean`
//! or in a directory's package pack; `slean-kcheck --olean --pack` checks a self-contained package
//! pack and refuses one that is not (spec 017 FR55).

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
        "/-- Twice n. -/\ndef double (n : Nat) : Nat := 2 * n\n\ntheorem double_two : double 2 = 4 := rfl\n\ninstance : Inhabited Bool := ⟨true⟩\n",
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

/// spec 017 FR55: `slean-kcheck --olean --pack=PATH` (the cargo target: no toolchain ships it)
/// checks every declaration of a self-contained pack
/// with slean's kernel (here the package pack of one `prelude` module, which imports nothing), and
/// refuses a pack one of whose modules imports a module it does not hold, naming both
/// (`pkg/Pkg.slean`, whose `M` and `P` import `Init`).
fn pack_kernel_check(lean: &Path, dir: &Path) -> Result<(), String> {
    std::fs::write(dir.join("K.lean"), PRELUDE_SOURCE).map_err(|e| e.to_string())?;
    compile(lean, dir, "K", "KN.slean", false)?;
    let file = dir.join("KN.slean");
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", file.display());
    let bytes = std::fs::read(&file).map_err(|e| at(&e))?;
    let module = slean_pack::raw::Pack::open(std::sync::Arc::new(bytes)).map_err(|e| at(&e))?;
    let pkg = slean_pack::merge::package(&[&module]).map_err(|e| format!("merge: {e}"))?;
    let own = dir.join("kpkg");
    std::fs::create_dir_all(&own).map_err(|e| e.to_string())?;
    let pack = own.join("K.slean");
    std::fs::write(&pack, pkg).map_err(|e| e.to_string())?;
    let kcheck = slean_kcheck()?;
    let run = |pack: &Path| -> Result<(bool, String), String> {
        let o = Command::new(&kcheck)
            .arg("--olean")
            .arg(format!("--pack={}", pack.display()))
            .current_dir(dir)
            .env_remove("SLEAN_TUNE")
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
    let foreign = dir.join("pkg/Pkg.slean");
    let (ok, out) = run(&foreign)?;
    if ok || !out.contains("not self-contained") || !out.contains("imports Init") {
        return Err(format!(
            "slean-kcheck --olean --pack={} (its modules import Init, which it does not hold):\n{out}",
            foreign.display()
        ));
    }
    println!(
        "ok: slean-kcheck --olean --pack accepted the {} declarations of a self-contained package pack, refused pkg/Pkg.slean ({})",
        accepted.unwrap_or(0),
        out.lines()
            .find(|l| l.contains("not self-contained"))
            .unwrap_or("")
            .trim()
    );
    Ok(())
}

/// spec 017 FR58: an import builds ahead the parts of its own closure only: a `prelude` file that
/// imports nothing builds no module ahead (it built Init's, 668 modules, 0.9 s of CPU and 650 MB),
/// while a file importing Init builds Init's.
fn a_prelude_file_builds_no_module_ahead(lean: &Path, dir: &Path) -> Result<(), String> {
    let work = dir.join("prelude-preload");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    std::fs::write(
        work.join("Prelude.lean"),
        "prelude
",
    )
    .map_err(|e| e.to_string())?;
    std::fs::write(work.join("Empty.lean"), "").map_err(|e| e.to_string())?;
    let preloaded = |file: &str| -> Result<String, String> {
        let o = Command::new(lean)
            .arg(file)
            .current_dir(&work)
            .env("SLEAN_LOG", "env-loader")
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        let err = String::from_utf8_lossy(&o.stderr).into_owned();
        if !o.status.success() {
            return Err(format!("lean {file}: {}\n{err}", o.status));
        }
        err.lines()
            .find_map(|l| l.strip_prefix("read: preload "))
            .and_then(|l| l.split(" modules").next())
            .map(str::to_string)
            .ok_or_else(|| format!("lean {file}: no `read: preload` line\n{err}"))
    };
    let (prelude, empty) = (preloaded("Prelude.lean")?, preloaded("Empty.lean")?);
    if prelude != "0" || empty == "0" {
        return Err(format!(
            "modules built ahead: {prelude} for a `prelude` file (0 expected), {empty} for an empty one (Init's expected)"
        ));
    }
    println!("ok: a `prelude` file builds no module ahead, an empty file {empty} (Init's)");
    Ok(())
}

/// spec 015 FR52: an import goes through a module's imports once for each way it is imported, not
/// for each way it is reached. The last of 24 modules, each importing the two before it, reaches the
/// first in 46,368 ways: its import loads as many parts as there are `import` lines, whatever its
/// files, and with a module in the middle precompiled, whose code reaches those below it once more,
/// no more than twice that (counted, not timed: a slow machine passes, and a walk for each way fails
/// in a second).
fn an_import_walks_each_import_once(lean: &Path, dir: &Path) -> Result<(), String> {
    const MODULES: usize = 24;
    let loads = |work: &Path, file: &str, native: &[&str]| -> Result<(usize, usize), String> {
        // (as Lake writes it: spec 015 FR21)
        let setup = work.join("setup.json");
        let text = serde_json::json!({
            "name": file.trim_end_matches(".lean"),
            "isModule": false,
            "importArts": {},
            "dynlibs": [],
            "plugins": [],
            "options": {},
            "sleanNativeImports": native,
        });
        std::fs::write(&setup, text.to_string()).map_err(|e| e.to_string())?;
        let o = Command::new(lean)
            .arg(file)
            .arg("--setup")
            .arg(&setup)
            .current_dir(work)
            .env("LEAN_PATH", work)
            .env_remove("SLEAN_PACK")
            .env("SLEAN_LOG", "env-loader")
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        let err = String::from_utf8_lossy(&o.stderr).into_owned();
        if !o.status.success() {
            return Err(format!("lean {file}: {}\n{err}", o.status));
        }
        let line = err
            .lines()
            .find(|l| l.starts_with("read: preload "))
            .ok_or_else(|| format!("lean {file}: no `read: preload` line\n{err}"))?;
        let before = |what: &str| -> Option<usize> {
            line.split(what)
                .next()?
                .rsplit(|c: char| !c.is_ascii_digit())
                .find(|n| !n.is_empty())?
                .parse()
                .ok()
        };
        before(" data loads")
            .zip(before(" IR loads"))
            .ok_or_else(|| format!("lean {file}: {line}"))
    };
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
        let empty = loads(&work, "Empty.lean", &[])?;
        let precompiled: [(&[&str], usize); 2] = [(&[], 2 * MODULES), (&["M12"], 4 * MODULES)];
        for (native, most) in precompiled {
            let full = loads(&work, &last, native)?;
            if full.0 > empty.0 + most || full.1 > empty.1 + most {
                return Err(format!(
                    "{last}'s import of {MODULES} modules ({header:?}, precompiled: {native:?}) loaded {} data and {} IR parts, an empty file's {} and {}: more than {most} besides",
                    full.0, full.1, empty.0, empty.1
                ));
            }
        }
    }
    println!(
        "ok: importing {MODULES} modules, each importing the two before it, loads a part an import line"
    );
    Ok(())
}

fn compile(lean: &Path, dir: &Path, src: &str, out: &str, olean: bool) -> Result<(), String> {
    let mut cmd = Command::new(lean);
    cmd.arg(format!("{src}.lean"))
        .arg("-o")
        .arg(out)
        .current_dir(dir)
        .env("LEAN_PATH", dir)
        .env_remove("SLEAN_PACK")
        .env_remove("SLEAN_TUNE");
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
    let mut cmd = Command::new(lean);
    cmd.arg(file)
        .current_dir(dir)
        .env("LEAN_PATH", dir)
        .env_remove("SLEAN_PACK")
        .env_remove("SLEAN_TUNE");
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
        let pack = slean_pack::raw::Pack::open(std::sync::Arc::new(bytes)).map_err(|e| at(&e))?;
        let mut got: Vec<(String, Vec<u8>)> = slean_pack::adapter::module_files(&pack)
            .map_err(|e| at(&e))?
            .into_iter()
            .filter_map(|(info, b)| {
                let s = slean_pack::adapter::part_suffix(info.level)?;
                Some((s.trim_start_matches('.').to_owned(), b))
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
    a_prelude_file_builds_no_module_ahead(lean, dir)?;
    an_import_walks_each_import_once(lean, dir)?;
    compiled_read(lean, dir)?;
    Ok(())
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
    // The toolchain's own runtime library: `leanc` links against `LEAN_SYSROOT`'s when it is set
    // (a shell that built with the stock toolchain's left the program on stock Lean's runtime,
    // which reads no pack: the check failed in such shells only).
    let sysroot = lean
        .parent()
        .and_then(Path::parent)
        .ok_or("the toolchain of lean")?
        .to_path_buf();
    let run = |program: &Path, args: &[&Path]| -> Result<String, String> {
        let o = Command::new(program)
            .args(args)
            .current_dir(&own)
            .env("LEAN_SYSROOT", &sysroot)
            .env_remove("SLEAN_PACK")
            .env_remove("SLEAN_TUNE")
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
        dir.join("pkg").join("P.olean"),
    ];
    let reads: Vec<&Path> = reads.iter().map(|p| p.as_path()).collect();
    // A failed read is run again with the held parts' log (`SLEAN_LOG=held-parts`), which says
    // which pack gave each file or why none did.
    let logged = |e: String| -> String {
        let log = own.join("held-parts.log");
        let _ = Command::new(own.join("main"))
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
/// they were compiled from) merged into a package pack `pkg/Pkg.slean`, imported from it alone.
fn package_import(lean: &Path, dir: &Path) -> Result<(), String> {
    let read = |n: &str| -> Result<slean_pack::raw::Pack, String> {
        let p = dir.join(format!("{n}.slean"));
        let b = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        slean_pack::raw::Pack::open(std::sync::Arc::new(b))
            .map_err(|e| format!("{}: {e}", p.display()))
    };
    let (m, p) = (read("MN")?, read("PN")?);
    let pkg = slean_pack::merge::package(&[&m, &p]).map_err(|e| format!("merge: {e}"))?;
    let lib = dir.join("pkg");
    std::fs::create_dir_all(&lib).map_err(|e| e.to_string())?;
    std::fs::write(lib.join("Pkg.slean"), pkg).map_err(|e| e.to_string())?;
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
    let o = Command::new(lean)
        .arg("Use.lean")
        .current_dir(&user)
        .env("LEAN_PATH", &lib)
        .env("SLEAN_LOG", format!("deferred-entries={}", log.display()))
        .env_remove("SLEAN_PACK")
        .env_remove("SLEAN_TUNE")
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
        "ok: a file importing M and P reads them from the package pack pkg/Pkg.slean alone, P's docstring and ranges when asked for"
    );
    // spec 017 FR59: an `--incr-save` snapshot of a file importing P holds P's deferred entries
    // (its compiler declarations), which `--incr-load` then compiles a changed command with.
    let incr = |src: &str, flag: &str| -> Result<String, String> {
        std::fs::write(user.join("Incr.lean"), src).map_err(|e| e.to_string())?;
        let o = Command::new(lean)
            .args([
                "-Dlinter.all=false",
                "-DElab.inServer=true",
                "-DstderrAsMessages=false",
                flag,
                "Incr.lean",
            ])
            .current_dir(&user)
            .env("LEAN_PATH", &lib)
            .env_remove("SLEAN_PACK")
            .env_remove("SLEAN_TUNE")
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
    let o = Command::new(&checker)
        .arg(module)
        .current_dir(dir)
        .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
        .env("LEAN_PATH", lib)
        .env("XDG_CACHE_HOME", dir.join("cache-home"))
        .env_remove("SLEAN_PACK")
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
