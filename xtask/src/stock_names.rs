//! `cargo xtask stock-names [--check] [--stock DIR]`: writes engines/slean-ir/data/stock_names.txt, the names
//! that stock Lean's `lean` and its libraries define, from the stock toolchain's files (spec 003 FR25).
//!
//! The interpreter and the native backends run a definition of slean's own program for a user's function
//! only where stock Lean's process has one of the same name (`slean_ir::abi::lookup_declared`). The
//! compiled library's functions and initializers (`l_…`, `initialize_…`) are left out of the file:
//! there are 250,000, and slean's are among them, which [`own_names`] checks of a built toolchain.

use object::{Object, ObjectSymbol};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  stock-names [--check] [--stock DIR]
      Writes engines/slean-ir/data/stock_names.txt: the names stock Lean's `lean` and its libraries
      define (spec 003 FR25). --check: fails when the file is not that of the stock toolchain.
";

const FILE: &str = "engines/slean-ir/data/stock_names.txt";

/// The names of compiled Lean functions and module initializers.
const LIBRARY: [&str; 5] = [
    "l_",
    "initialize_",
    "runtime_initialize_",
    "meta_initialize_",
    "_init_",
];

/// The names the dynamic symbol table of the object `file` defines, or the table of exports of a DLL.
fn defined(file: &Path) -> Result<BTreeSet<String>, String> {
    if file.extension().is_some_and(|e| e == "dll") {
        return Ok(crate::shared_lib::all_exported(file)?.into_iter().collect());
    }
    let err = |e: &dyn std::fmt::Display| format!("{}: {e}", file.display());
    let data = std::fs::read(file).map_err(|e| err(&e))?;
    let object = object::File::parse(&*data).map_err(|e| err(&e))?;
    let names = object.dynamic_symbols().filter(|s| s.is_definition());
    Ok(names
        .filter_map(|s| s.name().ok())
        .map(|n| crate::symbols::c_name(&object, n).to_string())
        .filter(|n| !n.is_empty())
        .collect())
}

/// What the toolchain at `root` defines in the process of its `lean`: the program's names and its libraries'. (On Windows these are beside the programs, and slean's own have
/// the names of all that its program has: `crate::win_dll`.)
fn of_toolchain(root: &Path) -> Result<BTreeSet<String>, String> {
    let bin = root.join("bin");
    let doors = crate::win_dll::DOORS.map(|dll| bin.join(dll));
    if doors[0].is_file() {
        let each = doors.iter().map(|dll| defined(dll));
        let each: Vec<_> = each.collect::<Result<_, _>>()?;
        return Ok(each.into_iter().flatten().collect());
    }
    let lib = root.join("lib").join("lean");
    let entries = std::fs::read_dir(&lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    let shared = |p: &PathBuf| p.extension().is_some_and(|e| e == "so" || e == "dylib");
    let mut files: Vec<PathBuf> = entries
        .filter_map(|e| Some(e.ok()?.path()))
        .filter(shared)
        // (the placeholders beside slean's one library are no objects)
        .filter(|p| p.metadata().is_ok_and(|m| m.len() > 1024))
        .collect();
    files.push(bin.join("lean"));
    let mut all = BTreeSet::new();
    for f in &files {
        all.extend(defined(f)?);
    }
    Ok(all)
}

/// The file's text for the stock toolchain at `stock`.
fn text(stock: &Path) -> Result<String, String> {
    let names = of_toolchain(stock)?;
    if !names.contains("lean_nat_gcd") {
        return Err(format!("{}: no runtime of Lean's", stock.display()));
    }
    let mut out = format!(
        "# What stock Lean {}'s lean and its libraries define (their dynamic symbols), but for l_…, initialize_…,\n# runtime_initialize_…, meta_initialize_… and _init_…: written by `cargo xtask stock-names` (spec 003 FR25).\n",
        slean_base::lean_release::ANSWERS_AS
    );
    for n in names {
        if !LIBRARY.iter().any(|p| n.starts_with(p)) {
            out.push_str(&n);
            out.push('\n');
        }
    }
    Ok(out)
}

/// spec 003 FR25: every `l_…` and `initialize_…` name the toolchain `slean` defines that
/// `slean_ir::abi::lookup_declared` would run for a user's function is one the toolchain `stock` defines. And spec 015 FR18: it has the
/// initializers of all of Lake's modules that `stock` has, also of those that only import others: nothing else would run these's.
pub(crate) fn own_names(slean: &Path, stock: &Path) -> Result<usize, String> {
    let theirs = of_toolchain(stock)?;
    let ours = of_toolchain(slean)?;
    let (exact, prefixes) = slean_ir::abi::package_symbols("Lake");
    let is_lakes =
        |n: &&String| n.contains("initialize_") && slean_ir::abi::hidden_by(&exact, &prefixes, n);
    let lacked: Vec<&String> = theirs
        .iter()
        .filter(is_lakes)
        .filter(|n| !ours.contains(*n))
        .collect();
    if !lacked.is_empty() {
        return Err(format!(
            "{} initializers of Lake's modules that slean's program lacks (a `module \"…\"` line in ports/slean-lake/src/lib.rs, then \
             `cargo xtask abi-gen --module-init --crate slean-lake`): {lacked:?}",
            lacked.len()
        ));
    }
    let library: Vec<&String> = ours
        .iter()
        .filter(|n| LIBRARY.iter().any(|p| n.starts_with(p)) && slean_ir::abi::stock_defines(n))
        .collect();
    let only: Vec<&&String> = library.iter().filter(|n| !theirs.contains(**n)).collect();
    if only.is_empty() {
        return Ok(library.len());
    }
    Err(format!(
        "{} names of slean's own program that stock Lean's process lacks would run for a user's declaration of that name (name them `l_Slean…` or `l_slean_…`, spec 003 FR25): {}",
        only.len(),
        only.iter()
            .take(20)
            .map(|n| n.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    ))
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let (mut check, mut stock) = (false, None);
    let mut args = args;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--check" => check = true,
            "--stock" => stock = args.next(),
            _ => return Err(format!("stock-names: unknown argument {a}\n{USAGE}")),
        }
    }
    let stock = crate::util::stock_dir(stock.as_deref())?;
    let file = crate::util::repo_root().join(FILE);
    let new = text(&stock)?;
    if check {
        let old = std::fs::read_to_string(&file).map_err(|e| format!("{FILE}: {e}"))?;
        return match old == new {
            true => Ok(()),
            false => Err(format!(
                "{FILE} is not the stock toolchain's: `cargo xtask stock-names`"
            )),
        };
    }
    std::fs::write(&file, new).map_err(|e| format!("{FILE}: {e}"))
}

#[cfg(test)]
mod tests {
    /// spec 003 FR25: the names slean goes by are the stock toolchain's.
    #[test]
    #[cfg(target_os = "linux")]
    fn the_stock_names_are_the_stock_toolchains() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let args = ["--check", "--stock", &stock.display().to_string()].map(String::from);
        super::run(args.into_iter()).unwrap();
    }
}
