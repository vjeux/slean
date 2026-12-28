//! spec 035 FR10: slean's libleanshared stands in for stock Lean's, so a program compiled against it
//! must get from it what stock's gives: every C entry point (`lean_*`, which lean.h's inline functions
//! and the emitted C call), and every constant (an `l_*` data symbol: a closed term that compiled code
//! reads as a global). A constant slean's library lacks comes from the shim linked into the program, which has
//! its value from the IR the toolchain has of it (slean-ir's `jit::shim`): one that has to be computed as its
//! module is initialized can't come from there, since nothing initializes a shim. The release gate checks an
//! archive's library against stock Lean's (spec 035 FR34); `cargo xtask stock-exports` checks two libraries.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

pub const USAGE: &str = "  stock-exports <stock libleanshared> <slean libleanshared>
      spec 035 FR10: the C entry points (`lean_*`) and constants (`l_*` data symbols) that the stock
      library exports, slean's does not, and no `.ir` file beside the stock library declares, from which
      a program's shim would have their values; and of those that one declares, any that stock Lean's library
      computes as it's initialized, which no shim can. Fails on any. The release gate runs it on the archive
      (spec 035 FR34).";

/// What an exported definition is.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Function,
    /// A constant whose value is in the file.
    Data,
    /// One that the library computes as it's initialized: the file has only the room for it.
    Computed,
}

/// A library's exported definitions by name.
fn exports(path: &Path) -> Result<BTreeMap<String, Kind>, String> {
    use object::{Object as _, ObjectSection as _, ObjectSymbol as _};
    let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file = object::File::parse(&*data).map_err(|e| format!("{}: {e}", path.display()))?;
    let macho = matches!(file.format(), object::BinaryFormat::MachO);
    // An ELF library exports its dynamic symbols; a Mach-O one its global definitions.
    let symbols: Vec<object::Symbol> = if matches!(file.format(), object::BinaryFormat::Elf) {
        file.dynamic_symbols().collect()
    } else {
        file.symbols().filter(|s| s.is_global()).collect()
    };
    let mut out = BTreeMap::new();
    for s in symbols {
        if !s.is_definition() {
            continue;
        }
        let Ok(name) = s.name() else {
            continue;
        };
        let name = match name.strip_prefix('_') {
            Some(rest) if macho => rest,
            _ => name,
        };
        let section = s
            .section_index()
            .and_then(|i| file.section_by_index(i).ok());
        let is_room = |s: object::Section| s.kind() == object::SectionKind::UninitializedData;
        let kind = match s.kind() {
            object::SymbolKind::Data if section.is_some_and(is_room) => Kind::Computed,
            object::SymbolKind::Data => Kind::Data,
            _ => Kind::Function,
        };
        out.insert(name.to_string(), kind);
    }
    Ok(out)
}

/// The `lean_*` entry points and `l_*` constants that `stock` has and `slean` lacks: those a compiled
/// program can reach. (A boxed scalar constant, `f._boxed_const_N`, is made by ExplicitBoxing for the
/// module's own `_boxed` code after every inlining pass, and read by its module only.)
fn gaps<'a>(
    stock: &'a BTreeMap<String, Kind>,
    slean: &BTreeMap<String, Kind>,
) -> BTreeSet<&'a str> {
    stock
        .iter()
        .filter(|(n, kind)| {
            n.starts_with("lean_")
                || (n.starts_with("l_")
                    && **kind != Kind::Function
                    && !n.contains("___boxed__const__"))
        })
        .filter(|(n, _)| !slean.contains_key(*n))
        .map(|(n, _)| n.as_str())
        .collect()
}

/// The [`gaps`] in two: those that a program's shim has, constants with a value in `stock` that an `.ir` file declares
/// (`declared`, by their symbols), and those that nobody has.
fn in_shims_and_missing<'a, T>(
    stock: &'a BTreeMap<String, Kind>,
    slean: &BTreeMap<String, Kind>,
    declared: &HashMap<String, T>,
) -> (Vec<&'a str>, Vec<&'a str>) {
    let in_shims = |s: &&str| declared.contains_key(*s) && stock[*s] == Kind::Data;
    gaps(stock, slean).into_iter().partition(in_shims)
}

/// spec 035 FR10: fails on what `stock` gives a compiled program and neither `slean` nor the program's
/// own shim can.
pub fn check(stock: &Path, slean: &Path) -> Result<(), String> {
    let (stock_x, slean_x) = (exports(stock)?, exports(slean)?);
    // The constants the stock library's modules declare (its `.ir` files beside it).
    let (_, declared) = crate::const_check::ir_index(stock.parent().unwrap_or(Path::new(".")));
    let (in_shims, missing) = in_shims_and_missing(&stock_x, &slean_x, &declared);
    if !missing.is_empty() {
        return Err(format!(
            "spec 035 FR10: {} symbol(s) of {} that compiled programs reach are not in {}, and no program's shim can have them: no `.ir` file declares them, or they have to be computed:\n  {}",
            missing.len(),
            stock.display(),
            slean.display(),
            missing.join("\n  ")
        ));
    }
    println!(
        "stock-exports: slean's library has every `lean_*` export of stock's; {} of its `l_*` constants, all data, are in the shim of the program that uses them",
        in_shims.len()
    );
    Ok(())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let [stock, slean] = args.as_slice() else {
        return Err(format!("usage:\n{USAGE}"));
    };
    check(Path::new(stock), Path::new(slean))
}

#[cfg(test)]
mod tests {
    use super::{Kind, gaps, in_shims_and_missing};
    use std::collections::{BTreeMap, HashMap};

    /// spec 035 FR10: a gap is a `lean_*` export, or an `l_*` constant, of the stock library that
    /// slean's lacks, also one that's computed; slean's functions and other libraries' symbols are none.
    #[test]
    fn gaps_are_entry_points_and_constants() {
        let library = |symbols: &[(&str, Kind)]| -> BTreeMap<String, Kind> {
            symbols.iter().map(|(n, k)| (n.to_string(), *k)).collect()
        };
        let stock = library(&[
            ("lean_nat_gcd", Kind::Function),
            ("lean_extra", Kind::Function),
            ("l_Std_TreeMap___auto__1", Kind::Data),
            ("l_Std_TreeMap_insert", Kind::Function),
            ("__gmp_errno", Kind::Data),
            ("l_Lean_versionString", Kind::Data),
            ("l_f___boxed__const__1", Kind::Data),
            ("l_a_map", Kind::Computed),
        ]);
        let slean = library(&[
            ("lean_nat_gcd", Kind::Function),
            ("l_Lean_versionString", Kind::Data),
        ]);
        let found: Vec<&str> = gaps(&stock, &slean).into_iter().collect();
        assert_eq!(found, ["l_Std_TreeMap___auto__1", "l_a_map", "lean_extra"]);
        // A shim has the one whose value is there, though an `.ir` file declares both constants.
        let ir = |names: &[&str]| -> HashMap<String, ()> {
            names.iter().map(|n| (n.to_string(), ())).collect()
        };
        let both = ir(&["l_Std_TreeMap___auto__1", "l_a_map"]);
        assert_eq!(
            in_shims_and_missing(&stock, &slean, &both),
            (
                vec!["l_Std_TreeMap___auto__1"],
                vec!["l_a_map", "lean_extra"]
            )
        );
        let (in_shims, _) = in_shims_and_missing(&stock, &slean, &ir(&[]));
        assert!(in_shims.is_empty(), "{in_shims:?}");
    }

    /// spec 035 FR10: stock Lean's library itself says which of its constants it computes as it's initialized: there's only room for them.
    #[test]
    fn a_library_says_which_constants_it_computes() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let library = stock.join("lib/lean").join(crate::shared_lib::soname());
        let of_stock = super::exports(&library).unwrap();
        let kinds = ["l_Lean_origin", "l_Lean_githash", "lean_nat_gcd"].map(|n| of_stock[n]);
        assert_eq!(kinds, [Kind::Data, Kind::Computed, Kind::Function]);
    }
}
