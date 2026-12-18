//! spec 035 FR10: slean's libleanshared stands in for stock Lean's, so a program compiled against
//! it must find there what stock's gives it: every C entry point (`lean_*`, which lean.h's inline
//! functions and the emitted C call) and every constant (an `l_*` data symbol: a closed term
//! compiled code reads as a global, NULL when no module initializer stores it). `cargo xtask
//! slean` checks a toolchain linked over a stock one after the link; `cargo xtask stock-exports`
//! checks two libraries.

use std::collections::BTreeMap;
use std::path::Path;

pub const USAGE: &str = "  stock-exports <stock libleanshared> <slean libleanshared>
      spec 035 FR10: the C entry points (`lean_*`) and constants (`l_*` data symbols) the stock
      library exports and slean's does not, less xtask/src/stock_exports_allow.txt (each with its
      reason). Fails on any of them, and on an allowed symbol that is no longer a gap. `cargo
      xtask slean --toolchain-base` runs it after linking.";

/// The allowed gaps, `<symbol>  # <reason>` (`#` lines and blank lines aside).
const ALLOW: &str = include_str!("stock_exports_allow.txt");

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

/// What a compiled program reaches in `stock` that `slean` lacks: `lean_*` entry points and `l_*`
/// constants. A boxed scalar constant (`f._boxed_const_N`, made by ExplicitBoxing for the module's
/// own `_boxed` code after every inlining pass) is read by its module only.
fn gaps(stock: &BTreeMap<String, bool>, slean: &BTreeMap<String, bool>) -> Vec<String> {
    stock
        .iter()
        .filter(|(n, data)| {
            n.starts_with("lean_")
                || (n.starts_with("l_") && **data && !n.contains("___boxed__const__"))
        })
        .filter(|(n, _)| !slean.contains_key(*n))
        .map(|(n, _)| n.clone())
        .collect()
}

/// The allowed gaps by symbol, with their reasons.
fn allowed(text: &str) -> BTreeMap<&str, &str> {
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| match l.split_once('#') {
            Some((s, why)) => (s.trim(), why.trim()),
            None => (l, ""),
        })
        .collect()
}

/// spec 035 FR10: fails on a gap `ALLOW` does not list with a reason, and on a listed symbol that
/// is no longer a gap (slean exports it, or stock no longer does).
pub fn check(stock: &Path, slean: &Path) -> Result<(), String> {
    let (stock_x, slean_x) = (exports(stock)?, exports(slean)?);
    let allow = allowed(ALLOW);
    let found = gaps(&stock_x, &slean_x);
    let missing: Vec<&str> = found
        .iter()
        .map(String::as_str)
        .filter(|g| allow.get(g).is_none_or(|why| why.is_empty()))
        .collect();
    let stale: Vec<&str> = allow
        .keys()
        .copied()
        .filter(|a| !found.iter().any(|g| g == a))
        .collect();
    let mut err = String::new();
    if !missing.is_empty() {
        // By module (the stock library's `.ir` files beside it), for routing.
        let lib = stock.parent().unwrap_or(Path::new("."));
        let (_, constants) = crate::const_check::ir_index(lib);
        let mut by_module: BTreeMap<String, Vec<&str>> = BTreeMap::new();
        for g in &missing {
            let module = constants
                .get(*g)
                .and_then(|(f, _)| f.strip_prefix(lib).ok())
                .map(|p| {
                    p.with_extension("")
                        .components()
                        .map(|c| c.as_os_str().to_string_lossy().into_owned())
                        .collect::<Vec<_>>()
                        .join(".")
                })
                .unwrap_or_else(|| "(no IR declaration: a C entry point)".into());
            by_module.entry(module).or_default().push(g);
        }
        err.push_str(&format!(
            "spec 035 FR10: {} symbol(s) {} exports that compiled programs reach and {} does not, in {} module(s) (port them, or list each with its reason in xtask/src/stock_exports_allow.txt):\n",
            missing.len(),
            stock.display(),
            slean.display(),
            by_module.len()
        ));
        for (m, syms) in &by_module {
            err.push_str(&format!("  {m} ({}): {}\n", syms.len(), syms.join(" ")));
        }
    }
    if !stale.is_empty() {
        err.push_str(&format!(
            "spec 035 FR10: {} symbol(s) of xtask/src/stock_exports_allow.txt are no longer gaps (delete their lines):\n  {}\n",
            stale.len(),
            stale.join("\n  ")
        ));
    }
    if err.is_empty() {
        println!(
            "stock-exports: {} lean_* and l_* data exports of stock's library, {} allowed gaps",
            stock_x
                .iter()
                .filter(|(n, d)| n.starts_with("lean_") || (n.starts_with("l_") && **d))
                .count(),
            found.len()
        );
        Ok(())
    } else {
        Err(err)
    }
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
    use super::{allowed, gaps};
    use std::collections::BTreeMap;

    /// spec 035 FR10: a gap is a `lean_*` export, or an `l_*` data export, of the stock library
    /// that slean's lacks; slean's functions and other libraries' symbols are none; an allowed gap
    /// needs its reason.
    #[test]
    fn gaps_are_entry_points_and_constants() {
        let stock: BTreeMap<String, bool> = [
            ("lean_nat_gcd", false),
            ("lean_extra", false),
            ("l_Std_TreeMap___auto__1", true),
            ("l_Std_TreeMap_insert", false),
            ("__gmp_errno", true),
            ("l_Lean_versionString", true),
            ("l_f___boxed__const__1", true),
        ]
        .map(|(n, d)| (n.to_string(), d))
        .into();
        let slean: BTreeMap<String, bool> =
            [("lean_nat_gcd", false), ("l_Lean_versionString", true)]
                .map(|(n, d)| (n.to_string(), d))
                .into();
        assert_eq!(
            gaps(&stock, &slean),
            ["l_Std_TreeMap___auto__1", "lean_extra"]
        );
        let allow = allowed("# a comment\n\nlean_extra  # GMP only\nl_x\n");
        assert_eq!(allow.get("lean_extra"), Some(&"GMP only"));
        assert_eq!(allow.get("l_x"), Some(&""));
    }
}
