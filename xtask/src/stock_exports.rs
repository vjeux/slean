//! spec 035 FR10: slean's libleanshared stands in for stock Lean's, so a program compiled against
//! it must find there what stock's gives it: every C entry point (`lean_*`, which lean.h's inline
//! functions and the emitted C call) and every constant (an `l_*` data symbol: a closed term
//! compiled code reads as a global, NULL when no module initializer stores it). The release gate
//! checks an archive's library against stock Lean's (spec 035 FR34); `cargo xtask stock-exports`
//! checks two libraries.

use slean_ir::types::Decl;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::Path;

pub const USAGE: &str = "  stock-exports <stock libleanshared> <slean libleanshared>
      spec 035 FR10: the C entry points (`lean_*`) and constants (`l_*` data symbols) the stock
      library exports and slean's does not, less xtask/src/stock_exports_allow.txt (each with its
      reason). Fails on any of them, and on an allowed symbol that is no longer a gap. The release
      gate runs it on the archive (spec 035 FR34).";

/// The allowed gaps, `<symbol>  # <reason>` (`#` lines and blank lines aside).
const ALLOW: &str = include_str!("stock_exports_allow.txt");

/// The reason of a gap a no-op module's constant leaves: the executable's or plugin's shim
/// computes it when the module's initializer runs (d10c747bb). The check holds it to modules
/// gen/noop-initializers.txt lists.
const SHIM: &str = "computed by the executable's or plugin's shim";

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
/// own `_boxed` code after every inlining pass) is read by its module only, and so is each private
/// constant in `own` (see [`unreachable_privates`]).
fn gaps(
    stock: &BTreeMap<String, bool>,
    slean: &BTreeMap<String, bool>,
    own: &HashSet<String>,
) -> Vec<String> {
    stock
        .iter()
        .filter(|(n, data)| {
            n.starts_with("lean_")
                || (n.starts_with("l_") && **data && !n.contains("___boxed__const__"))
        })
        .filter(|(n, _)| !slean.contains_key(*n) && !own.contains(*n))
        .map(|(n, _)| n.clone())
        .collect()
}

/// The module a private name belongs to: `_private.Lean.Meta.Foo.0.x` → `Lean.Meta.Foo`.
fn private_owner(n: &slean_ir::name::Name) -> Option<String> {
    use slean_ir::name::Comp;
    let comps = n.comps();
    if !matches!(comps.first(), Some(Comp::Str(s)) if s.as_ref() == "_private") {
        return None;
    }
    let mut parts = Vec::new();
    for c in &comps[1..] {
        match c {
            Comp::Str(s) => parts.push(s.to_string()),
            Comp::Num(_) => return Some(parts.join(".")),
        }
    }
    None
}

/// The private constants (C symbols) of the modules `ported` that compiled code cannot reach:
/// v4.37's module system lets no other module's code name a private declaration (no public
/// `@[inline]` or `@[specialize]` body exposes one), and slean's Rust replaces the module's own
/// code. Checked rather than assumed: one that another module's IR in `lib` refers to stays.
fn unreachable_privates(lib: &Path, ported: &BTreeSet<String>) -> HashSet<String> {
    use rayon::prelude::*;
    let mut files = Vec::new();
    let mut stack = vec![lib.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "ir") {
                files.push(p);
            }
        }
    }
    // (symbol, owner) of each private constant, and the privates other modules refer to.
    let (privates, foreign): (Vec<_>, Vec<_>) = files
        .par_iter()
        .filter_map(|f| {
            let ir = slean_ir::load::read_ir_file(f).ok()?;
            let module = f
                .strip_prefix(lib)
                .ok()?
                .with_extension("")
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join(".");
            let prefix = slean_ir::name::package_symbol_prefix(ir.package.as_deref());
            let mut privates = Vec::new();
            let mut foreign = Vec::new();
            for d in &ir.decls {
                if let Decl::Fdecl {
                    name, params, body, ..
                } = d
                {
                    if params.is_empty()
                        && let Some(owner) = private_owner(name)
                    {
                        privates.push((name.mangle(&prefix), owner));
                    }
                    let mut callees = Vec::new();
                    body.callees(&mut callees);
                    for c in callees {
                        if private_owner(&c).is_some_and(|o| o != module) {
                            foreign.push(c.mangle(&prefix));
                        }
                    }
                }
            }
            Some((privates, foreign))
        })
        .unzip();
    let foreign: HashSet<String> = foreign.into_iter().flatten().collect();
    privates
        .into_iter()
        .flatten()
        .filter(|(sym, owner)| ported.contains(owner) && !foreign.contains(sym))
        .map(|(sym, _)| sym)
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
    let lib = stock.parent().unwrap_or(Path::new("."));
    let own = unreachable_privates(lib, &crate::abi_gen::swapped_modules());
    let found = gaps(&stock_x, &slean_x, &own);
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
    // The modules of the stock library's constants (its `.ir` files beside it).
    let (_, constants) = crate::const_check::ir_index(lib);
    let module_of = |sym: &str| -> Option<String> {
        constants
            .get(sym)
            .and_then(|(f, _)| f.strip_prefix(lib).ok())
            .map(|p| {
                p.with_extension("")
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect::<Vec<_>>()
                    .join(".")
            })
    };
    // A gap left to the shim must be a no-op module's: one gen/noop-initializers.txt lists.
    let noop =
        std::fs::read_to_string(crate::util::repo_root().join(crate::abi_gen::NOOP_INITIALIZERS))
            .unwrap_or_default();
    let noop: HashSet<&str> = noop.lines().collect();
    let not_noop: Vec<String> = allow
        .iter()
        .filter(|(_, why)| why.contains(SHIM))
        .filter_map(|(sym, _)| {
            let m = module_of(sym)?;
            let init = slean_ir::name::module_init_fn_name(
                &slean_ir::name::Name::from_dotted(&m),
                None,
                slean_ir::name::IrPhases::All,
            );
            (!noop.contains(init.as_str())).then(|| format!("{sym} ({m})"))
        })
        .collect();
    let mut err = String::new();
    if !not_noop.is_empty() {
        err.push_str(&format!(
            "spec 035 FR10: {} symbol(s) of xtask/src/stock_exports_allow.txt are left to the shim, but their modules have a slean initializer (port them):\n  {}\n",
            not_noop.len(),
            not_noop.join("\n  ")
        ));
    }
    if !missing.is_empty() {
        let mut by_module: BTreeMap<String, Vec<&str>> = BTreeMap::new();
        for g in &missing {
            let module =
                module_of(g).unwrap_or_else(|| "(no IR declaration: a C entry point)".into());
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
    use super::{allowed, gaps, private_owner};
    use std::collections::{BTreeMap, HashSet};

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
            gaps(&stock, &slean, &HashSet::new()),
            ["l_Std_TreeMap___auto__1", "lean_extra"]
        );
        let own: HashSet<String> = ["l_Std_TreeMap___auto__1".to_string()].into();
        assert_eq!(gaps(&stock, &slean, &own), ["lean_extra"]);
        assert_eq!(
            private_owner(&slean_ir::name::Name::parse_escaped(
                "_private.Lean.Meta.Foo.0.Lean.x"
            ))
            .as_deref(),
            Some("Lean.Meta.Foo")
        );
        assert_eq!(
            private_owner(&slean_ir::name::Name::from_dotted("Lean.x")),
            None
        );
        let allow = allowed("# a comment\n\nlean_extra  # GMP only\nl_x\n");
        assert_eq!(allow.get("lean_extra"), Some(&"GMP only"));
        assert_eq!(allow.get("l_x"), Some(&""));
    }
}
