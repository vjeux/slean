//! `cargo xtask oracle library` (spec 040 FR97): what slean's own core library holds, compared with
//! the one stock Lean of the same release ships.
//!
//! `data/library.lean` runs with each side's `lean` on that side's library and writes a line for
//! every constant of `Init`, `Std`, `Lean` and `Lake`: its module, a hash of its statement and one
//! of its definition, binder names and metadata included. It also writes each module's imports, and
//! how many entries each extension stores there, and every compiled function's parameters (by name,
//! with their types and borrow marks) and result. The constants, imports and entries are compared a
//! second time as a file that starts with `module` sees them: a constant only slean makes public, or
//! whose body only slean exposes, would let a file build on slean and fail on stock Lean. A name only
//! one side has, or another line for the
//! same name, fails the run, unless `data/library-differences.txt` lists the name with a reason; so
//! does a listed name that no longer differs.
//!
//! A compiled function that other modules' compiled code can call must be stock Lean's: Mathlib's
//! downloaded build calls slean's core by its symbols, in stock Lean's order and with its ownership.
//! One that no other module can call is counted, and does not fail: the order of a lifted function's
//! parameters can follow generated names.
//!
//! The library must be the one the slean under test built, which `cargo xtask oracle library` sees to.
//!
//! Not compared: theorems' proofs, and what an extension's entries say (`oracle lean-modules`
//! compiles the core modules again and compares their files byte for byte, entries included).

use crate::hash::KeyBuilder;
use crate::process::{self, Spec};
use crate::slean::Slean;
use crate::toolchain::{self, Reference};
use std::collections::BTreeMap;
use std::path::Path;
use std::time::Duration;

const PROGRAM: &str = include_str!("../data/library.lean");

/// The names that may differ, each with its reason.
const LIST: &str = include_str!("../data/library-differences.txt");

/// The extensions whose entries slean reads from a module only once something asks for them (spec 017
/// FR59): a library's module data shows them on stock Lean's side alone.
const READ_ON_DEMAND: &[&str] = &[
    "Lean.Compiler.LCNF.baseExt",
    "Lean.Compiler.LCNF.impureSigExt",
    "Lean.Compiler.LCNF.monoExt",
    "Lean.IR.declMapExt",
    "Lean.declRangeExt",
    "Lean.docStringExt",
];

/// The names of the compiled functions that no other module's compiled code can call.
const INTERNAL: &str = "internal function ";

/// How many differences a failure lists.
const SHOWN: usize = 40;

/// A side's library: what it says of each name (`constant <name>`, `imports <module>`,
/// `entries <module> <extension>`), and of each it shows a file that starts with `module`
/// (`public constant <name>`, ...).
type Library = BTreeMap<String, String>;

/// The program's output: a name, a tab and what the library says of it, a line each.
fn parse(text: &str) -> Result<Library, String> {
    let mut out = Library::new();
    for l in text.lines() {
        let (name, says) = l
            .split_once('\t')
            .ok_or_else(|| format!("library.lean printed a line without a tab: {l:?}"))?;
        let on_demand = name
            .strip_prefix("public ")
            .unwrap_or(name)
            .strip_prefix("entries ")
            .and_then(|n| n.rsplit_once(' '))
            .is_some_and(|(_, ext)| READ_ON_DEMAND.contains(&ext));
        if on_demand {
            continue;
        }
        if out.insert(name.to_string(), says.to_string()).is_some() {
            return Err(format!("library.lean printed {name:?} twice"));
        }
    }
    Ok(out)
}

/// The list's names and reasons: `<name>  # <reason>` a line.
fn parse_list(text: &str) -> Result<BTreeMap<String, String>, String> {
    let mut out = BTreeMap::new();
    for l in text.lines().map(str::trim) {
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        match l.split_once("  # ") {
            Some((name, why)) if !why.trim().is_empty() => {
                out.insert(name.trim().to_string(), why.trim().to_string());
            }
            _ => return Err(format!("data/library-differences.txt: no reason: {l:?}")),
        }
    }
    Ok(out)
}

/// How the two libraries differ.
#[derive(Default)]
struct Differences {
    /// What fails the run, a text each.
    wrong: Vec<String>,
    /// The internal compiled functions that differ, which does not.
    internal: Vec<String>,
}

/// How the two libraries differ, given the names that may.
fn differences(
    stock: &Library,
    slean: &Library,
    allowed: &BTreeMap<String, String>,
) -> Differences {
    let mut out = Differences::default();
    let mut differs = |name: &str, text: String| {
        if let Some(n) = name.strip_prefix(INTERNAL) {
            out.internal.push(n.to_string());
        } else if !allowed.contains_key(name) {
            out.wrong.push(text);
        }
    };
    for (name, says) in stock {
        match slean.get(name) {
            None => differs(name, format!("{name}: only stock Lean's library has it")),
            Some(s) if s != says => {
                differs(name, format!("{name}:\n    stock: {says}\n    slean: {s}"))
            }
            Some(_) => {}
        }
    }
    for name in slean.keys().filter(|n| !stock.contains_key(*n)) {
        differs(name, format!("{name}: only slean's library has it"));
    }
    out.wrong.extend(
        allowed
            .keys()
            .filter(|n| stock.get(*n) == slean.get(*n))
            .map(|n| {
                format!("{n}: listed in data/library-differences.txt, but it does not differ")
            }),
    );
    out
}

/// Runs the program with one side's `lean`; what it wrote to `out`.
fn dump(spec: Spec, program: &Path, out: &Path, side: &str) -> Result<Library, String> {
    let spec = spec
        .arg("--run")
        .arg(program)
        .arg(out)
        .timeout(Duration::from_secs(1800));
    process::run_checked(
        &spec,
        &out.with_extension("log"),
        &format!("{side}'s library"),
    )?;
    parse(&std::fs::read_to_string(out).map_err(|e| format!("{}: {e}", out.display()))?)
}

/// Compares `slean`'s library with `reference`'s: a summary, or the differences. Stock Lean's side
/// is kept under `work` for the next run (`rerun`: made again).
pub fn check(
    reference: &Reference,
    slean: &Slean,
    work: &Path,
    rerun: bool,
) -> Result<String, String> {
    let allowed = parse_list(LIST)?;
    let dir = work.join("library");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let program = dir.join("library.lean");
    std::fs::write(&program, PROGRAM).map_err(|e| format!("{}: {e}", program.display()))?;
    let key = KeyBuilder::new("library")
        .str(PROGRAM)
        .str(&reference.githash)
        .finish()
        .hex();
    let kept = dir.join(format!("stock-{}.txt", &key[..16]));
    let stock = if kept.is_file() && !rerun {
        parse(&std::fs::read_to_string(&kept).map_err(|e| format!("{}: {e}", kept.display()))?)?
    } else {
        let part = dir.join("stock.txt");
        let l = dump(reference.spec("lean", &dir), &program, &part, "stock Lean")?;
        std::fs::rename(&part, &kept).map_err(|e| format!("{}: {e}", kept.display()))?;
        l
    };
    let spec = slean.apply(toolchain::clean_env(Spec::new(&slean.bin, &dir)));
    let ours = dump(spec, &program, &dir.join("slean.txt"), "slean")?;
    let count = |kind: &str| stock.keys().filter(|n| n.starts_with(kind)).count();
    let d = differences(&stock, &ours, &allowed);
    let compared = format!(
        "library: {} constants ({} public to a `module` file), {} modules' imports, {} counts of an extension's entries, {} compiled functions other modules can call ({} of the {} internal ones differ)",
        count("constant "),
        count("public constant "),
        count("imports "),
        count("entries "),
        count("function "),
        d.internal.len(),
        count(INTERNAL),
    );
    if count("constant ") < 100_000
        || count("public constant ") < 100_000
        || count("function ") < 50_000
    {
        return Err(format!(
            "{compared}: too few for {}'s library",
            reference.name()
        ));
    }
    if d.wrong.is_empty() {
        return Ok(format!(
            "{compared}: all as in {} ({} listed differences)",
            reference.name(),
            allowed.len()
        ));
    }
    let more = d.wrong.len().saturating_sub(SHOWN);
    Err(format!(
        "{compared}: {} differ from {}:\n{}{}",
        d.wrong.len(),
        reference.name(),
        d.wrong[..d.wrong.len().min(SHOWN)].join("\n"),
        if more > 0 {
            format!("\n… and {more} more")
        } else {
            String::new()
        }
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    const STOCK: &str = "constant A.f\tA [] 1 def 2\nconstant A.t\tA [u] 3 theorem\nimports A\t#[Init]\nentries A Lean.simpExtension\t4\nentries A Lean.docStringExt\t9\nfunction A.f\tA (x : obj, @& y : obj) : obj\ninternal function A.f._lam_0\tA (a : obj, b : obj) : obj\npublic constant A.f\tA [] 1 axiom\npublic entries A Lean.docStringExt\t7\n";

    fn found(slean: &str, list: &str) -> Vec<String> {
        differences(
            &parse(STOCK).unwrap(),
            &parse(slean).unwrap(),
            &parse_list(list).unwrap(),
        )
        .wrong
    }

    /// spec 040 FR97: the same library passes; an extension slean reads on demand may be left out.
    #[test]
    fn the_same_library_has_no_difference() {
        assert_eq!(found(STOCK, ""), Vec::<String>::new());
        for on_demand in [
            "entries A Lean.docStringExt\t9\n",
            "public entries A Lean.docStringExt\t7\n",
        ] {
            assert_eq!(
                found(&STOCK.replace(on_demand, ""), ""),
                Vec::<String>::new()
            );
        }
    }

    /// spec 040 FR97 (positive controls): one wrong name, statement, definition, import list or number
    /// of entries fails, and names what differs.
    #[test]
    fn one_wrong_entry_of_any_kind_is_a_difference() {
        let renamed = found(&STOCK.replace("constant A.t", "constant A.z"), "");
        assert_eq!(renamed.len(), 2, "{renamed:?}");
        assert!(renamed[0].starts_with("constant A.t: only stock"));
        assert!(renamed[1].starts_with("constant A.z: only slean"));
        for (from, to) in [
            ("[] 1 def 2", "[] 8 def 2"),
            ("[] 1 def 2", "[] 1 def 8"),
            ("[u] 3", "[v] 3"),
            ("#[Init]", "#[]"),
            // A body only slean exposes to a `module` file.
            ("[] 1 axiom", "[] 1 def 2"),
            ("simpExtension\t4", "simpExtension\t5"),
            // A compiled function's borrow mark, and two parameters of one type swapped.
            ("@& y", "y"),
            ("x : obj, @& y : obj", "@& y : obj, x : obj"),
        ] {
            let d = found(&STOCK.replace(from, to), "");
            assert_eq!(d.len(), 1, "{from}: {d:?}");
            assert!(d[0].contains("stock: ") && d[0].contains("slean: "));
        }
    }

    /// spec 040 FR97: a compiled function no other module can call is counted, not failed.
    #[test]
    fn an_internal_function_that_differs_is_counted() {
        let swapped = STOCK.replace("a : obj, b : obj", "b : obj, a : obj");
        let d = differences(
            &parse(STOCK).unwrap(),
            &parse(&swapped).unwrap(),
            &BTreeMap::new(),
        );
        assert_eq!(d.wrong, Vec::<String>::new());
        assert_eq!(d.internal, ["A.f._lam_0"]);
    }

    /// spec 040 FR97: a listed difference passes, a listed name that does not differ fails, and so does
    /// one without a reason.
    #[test]
    fn a_listed_difference_passes_until_it_is_gone() {
        let wrong = STOCK.replace("[] 1 def 2", "[] 1 def 8");
        let list = "# names\nconstant A.f  # its value is kept shared\n";
        assert_eq!(found(&wrong, list), Vec::<String>::new());
        let stale = found(STOCK, list);
        assert_eq!(stale.len(), 1);
        assert!(stale[0].contains("does not differ"), "{stale:?}");
        assert!(parse_list("constant A.f\n").is_err());
        assert!(parse_list("constant A.f  # \n").is_err());
    }

    /// spec 040 FR97: the tracked list parses.
    #[test]
    fn the_tracked_list_parses() {
        parse_list(LIST).unwrap();
    }
}
