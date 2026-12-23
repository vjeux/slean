//! spec 035 FR10: slean's libleanshared stands in for stock Lean's, so a program compiled against it
//! must get from it what stock's gives: every C entry point (`lean_*`, which lean.h's inline functions
//! and the emitted C call), and every constant (an `l_*` data symbol: a closed term that compiled code
//! reads as a global). A constant slean's library lacks comes from the library linked beside the program,
//! which computes it from the IR the toolchain has of it (slean-ir's `jit::shim`). The release gate checks an
//! archive's library against stock Lean's (spec 035 FR34); `cargo xtask stock-exports` checks two libraries.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const USAGE: &str = "  stock-exports <stock libleanshared> <slean libleanshared>
      spec 035 FR10: the C entry points (`lean_*`) and constants (`l_*` data symbols) that the stock
      library exports, slean's does not, and no `.ir` file beside the stock library declares, from which
      a program's own library would compute them. Fails on any. The release gate runs it on the archive
      (spec 035 FR34).";

/// A library's exported definitions by name: whether each is data (an object, not a function).
fn exports(path: &Path) -> Result<BTreeMap<String, bool>, String> {
    use object::{Object as _, ObjectSymbol as _};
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
        out.insert(
            name.to_string(),
            matches!(s.kind(), object::SymbolKind::Data),
        );
    }
    Ok(out)
}

/// The `lean_*` entry points and `l_*` constants that `stock` has and `slean` lacks: those a compiled
/// program can reach. (A boxed scalar constant, `f._boxed_const_N`, is made by ExplicitBoxing for the
/// module's own `_boxed` code after every inlining pass, and read by its module only.)
fn gaps<'a>(
    stock: &'a BTreeMap<String, bool>,
    slean: &BTreeMap<String, bool>,
) -> BTreeSet<&'a str> {
    stock
        .iter()
        .filter(|(n, data)| {
            n.starts_with("lean_")
                || (n.starts_with("l_") && **data && !n.contains("___boxed__const__"))
        })
        .filter(|(n, _)| !slean.contains_key(*n))
        .map(|(n, _)| n.as_str())
        .collect()
}

/// spec 035 FR10: fails on what `stock` gives a compiled program and neither `slean` nor the program's
/// own library can.
pub fn check(stock: &Path, slean: &Path) -> Result<(), String> {
    let (stock_x, slean_x) = (exports(stock)?, exports(slean)?);
    let lacked = gaps(&stock_x, &slean_x);
    // The constants the stock library's modules declare (its `.ir` files beside it).
    let (_, declared) = crate::const_check::ir_index(stock.parent().unwrap_or(Path::new(".")));
    let (computed, missing): (Vec<&str>, Vec<&str>) =
        lacked.into_iter().partition(|s| declared.contains_key(*s));
    if !missing.is_empty() {
        return Err(format!(
            "spec 035 FR10: {} symbol(s) of {} that compiled programs reach are not in {}, and no `.ir` file declares them:\n  {}",
            missing.len(),
            stock.display(),
            slean.display(),
            missing.join("\n  ")
        ));
    }
    println!(
        "stock-exports: slean's library has every `lean_*` export of stock's; {} of its `l_*` constants are computed beside the program that uses them",
        computed.len()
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
    use super::gaps;
    use std::collections::BTreeMap;

    /// spec 035 FR10: a gap is a `lean_*` export, or an `l_*` data export, of the stock library that
    /// slean's lacks; slean's functions and other libraries' symbols are none.
    #[test]
    fn gaps_are_entry_points_and_constants() {
        let library = |symbols: &[(&str, bool)]| -> BTreeMap<String, bool> {
            symbols.iter().map(|(n, d)| (n.to_string(), *d)).collect()
        };
        let stock = library(&[
            ("lean_nat_gcd", false),
            ("lean_extra", false),
            ("l_Std_TreeMap___auto__1", true),
            ("l_Std_TreeMap_insert", false),
            ("__gmp_errno", true),
            ("l_Lean_versionString", true),
            ("l_f___boxed__const__1", true),
        ]);
        let slean = library(&[("lean_nat_gcd", false), ("l_Lean_versionString", true)]);
        let found: Vec<&str> = gaps(&stock, &slean).into_iter().collect();
        assert_eq!(found, ["l_Std_TreeMap___auto__1", "lean_extra"]);
    }
}
