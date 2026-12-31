//! spec 035 FR10: the names that official Lean's shared libraries have of its modules, each in the library that has it there.
//!
//! On Windows and on macOS a library says of each name that it takes from another one which library that is. One that a user's C code is in was
//! linked against Lean's five, so slean has to have every name in the same one. Nothing here is a list of them. Which modules are in which
//! library follows from what they import, by the rule in Lean's own makefile (`src/stdlib.make.in`); and which names a module has follows from
//! its declarations: each function has one, and each constant that isn't a closed term.

use super::aot::size_of;
use super::plugin;
use super::shim::LEANS_LIBRARIES;
use crate::code::{FxMap, FxSet};
use crate::fileenv::FileEnv;
use crate::interp::Env as _;
use crate::jit::JitEnv as _;
use crate::name::{IrPhases, Name, module_init_fn_name};
use crate::types::Callable as _;
use slean_base::name;
use slean_base::names::NameLit;
use std::path::PathBuf;

/// One of [`LEANS_LIBRARIES`], by its place there.
pub type Library = usize;

const LEANSHARED: Library = 0;
const LEANSHARED_1: Library = 1;
const LEANSHARED_2: Library = 2;
const INIT: Library = 3;
const LAKE: Library = 4;

/// What stands at a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Is {
    /// A function: one of the module's, or its initializer.
    Function,
    /// A constant's variable, of so many bytes.
    Constant(usize),
}

/// A name in C that official Lean's libraries have.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exported {
    pub symbol: String,
    pub library: Library,
    pub is: Is,
}

/// The modules that the C++ part of Lean calls functions of. It's in `libleanshared_1`, and the linker takes into that what it calls, with all that these
/// import: their initializers call the others'.
const OF_THE_C_PART: [NameLit; 7] = [
    name!("Lean.Compiler.IR.EmitLLVM"),
    name!("Lean.Compiler.IR.Meta"),
    name!("Lean.Elab.Idbg"),
    name!("Lean.Elab.PreDefinition.Structural.Eqns"),
    name!("Lean.Meta.ExprDefEq"),
    name!("Lean.Meta.LevelDefEq"),
    name!("Lean.Meta.Match.MatchEqs"),
];

/// Those that the makefile names for `libleanshared_2`, which gets them with all that they import and the first one hasn't. These themselves are in
/// `libleanshared` as well.
const OF_META: [NameLit; 2] = [name!("Lean.Meta"), name!("Lean.Elab.Tactic.Conv")];

/// The library that each of `mods` is in, modules of Lean's own library, all of them, each with what it imports.
pub fn libraries(mods: &[(Name, Vec<Name>)]) -> FxMap<Name, Vec<Library>> {
    let imports: FxMap<&Name, &Vec<Name>> = mods.iter().map(|(m, all)| (m, all)).collect();
    let with_imports = |roots: &[NameLit], but: &FxSet<Name>| {
        let mut all: FxSet<Name> = FxSet::default();
        let mut todo: Vec<Name> = roots.iter().map(|m| Name::from(*m)).collect();
        while let Some(m) = todo.pop() {
            let its = imports.get(&m).filter(|_| !but.contains(&m));
            if let Some(its) = its.filter(|_| all.insert(m.clone())) {
                todo.extend(its.iter().cloned());
            }
        }
        all
    };
    let named = OF_META.map(Name::from);
    let first = with_imports(&OF_THE_C_PART, &FxSet::default());
    let second = with_imports(&OF_META, &first);
    let of = |m: &Name| match m.parts().next().and_then(|p| p.as_str()) {
        Some("Init" | "Std") => vec![INIT],
        Some("Lake" | "LeanExport") => vec![LAKE],
        _ if first.contains(m) => vec![LEANSHARED_1],
        _ if named.contains(m) => vec![LEANSHARED_2, LEANSHARED],
        _ if second.contains(m) => vec![LEANSHARED_2],
        _ => vec![LEANSHARED],
    };
    mods.iter().map(|(m, _)| (m.clone(), of(m))).collect()
}

/// All that official Lean's libraries have of the modules on `search_path`, sorted by library and name.
pub fn exported(search_path: &[PathBuf]) -> Result<Vec<Exported>, String> {
    // (`Lake` alone doesn't import Lake's command line, which the library has. Of `LeanExport` it has what Lake imports.)
    let roots = ["Init", "Std", "Lean", "Lake", "Lake.All"].map(Name::from_dotted);
    let env = FileEnv::open_modules(&roots, search_path)?;
    let mods = env.module_infos()?;
    let imports = |m: &crate::fileenv::ModuleInfo| {
        let its = m.imports.iter().map(|(name, ..)| name.clone());
        (m.name.clone(), its.collect())
    };
    let all: Vec<(Name, Vec<Name>)> = mods.iter().map(imports).collect();
    let libraries = libraries(&all);
    let mut out = Vec::new();
    for m in &mods {
        let mut has = |symbol: String, is: Is| {
            let its = |&library: &Library| Exported {
                symbol: symbol.clone(),
                library,
                is,
            };
            out.extend(libraries[&m.name].iter().map(its));
        };
        for phases in [IrPhases::All, IrPhases::Runtime, IrPhases::Comptime] {
            has(module_init_fn_name(&m.name, None, phases), Is::Function);
        }
        for f in &m.decls {
            let d = env.signature(f);
            let d = d.ok_or_else(|| format!("{}: no code of `{f}`", m.name))?;
            let is_constant = d.params().is_empty();
            // (a C function that a declaration names is the runtime's; and a closed term is its module's own)
            if d.ext().is_some() || is_constant && env.is_closed_term(f) {
                continue;
            }
            let symbol = env.export_name(f).unwrap_or_else(|| f.mangle("l_"));
            has(
                symbol,
                match is_constant {
                    true => Is::Constant(size_of(d.result_type())),
                    false => Is::Function,
                },
            );
        }
    }
    out.sort_unstable_by(|a, b| (a.library, &a.symbol).cmp(&(b.library, &b.symbol)));
    out.dedup();
    Ok(out)
}

/// [`exported`], a line each: the library, `f` or the constant's bytes, and the name.
pub fn listed(search_path: &[PathBuf]) -> Result<String, String> {
    let line = |e: Exported| {
        let is = match e.is {
            Is::Function => "f".to_string(),
            Is::Constant(bytes) => bytes.to_string(),
        };
        format!("{} {is} {}\n", LEANS_LIBRARIES[e.library], e.symbol)
    };
    Ok(exported(search_path)?.into_iter().map(line).collect())
}

/// spec 035 FR10: asks for each of [`exported`]'s names as a user's library does ([`plugin::function`], [`plugin::constant`]). Says how many there are of each kind, which slean
/// has itself and what took how long; an error where one has no answer.
pub fn asked(search_path: &[PathBuf]) -> Result<String, String> {
    let all = exported(search_path)?;
    let mut said = String::new();
    let mut none: Vec<String> = Vec::new();
    for (what, is_function) in [("functions", true), ("constants", false)] {
        let names = || {
            all.iter()
                .filter(|e| (e.is == Is::Function) == is_function)
                .map(|e| e.symbol.as_str())
        };
        let sleans = names().filter(|s| plugin::sleans_own(s).is_some()).count();
        let start = std::time::Instant::now();
        let mut unset = 0;
        for symbol in names() {
            let answer = match is_function {
                true => plugin::function(symbol).map(|_| ()),
                false => {
                    plugin::constant(symbol).map(|value| unset += usize::from(value.is_none()))
                }
            };
            none.extend(answer.err().map(|why| format!("{symbol}: {why}")));
        }
        let took = start.elapsed().as_secs_f64();
        let count = names().count();
        said += &format!(
            "{count} {what}, {sleans} of them slean's own, {unset} not set yet: {took:.2} s\n"
        );
    }
    match none.first() {
        None => Ok(said),
        Some(_) => Err(format!(
            "{said}{} without an answer:\n{}",
            none.len(),
            none.join("\n")
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR10: which library a module is in follows from the imports: `Init` and `Std` in one, Lake in another, and Lean's in three, by what the C++
    /// part needs, then by what `Lean.Meta` imports beside that. (Official Lean 4.36.0's for Windows have each of the 2,583 modules where this says.)
    #[test]
    fn a_module_is_in_the_library_that_its_importers_need_it_in() {
        let mods = [
            ("Init.Prelude", &[][..]),
            ("Std.Data", &["Init.Prelude"]),
            ("Lean.Expr", &["Std.Data"]),
            ("Lean.Meta.ExprDefEq", &["Lean.Expr"]),
            ("Lean.Meta.Tactic", &["Lean.Meta.ExprDefEq", "Lean.Widget"]),
            ("Lean.Widget", &["Lean.Expr"]),
            ("Lean.Meta", &["Lean.Meta.Tactic"]),
            ("Lean.Elab", &["Lean.Meta"]),
            ("Lean", &["Lean.Elab"]),
            ("Lake", &["Lean"]),
            ("LeanExport.Basic", &["Lean"]),
        ];
        let name = |m: &str| Name::from_dotted(m);
        let mods = mods.map(|(m, all)| (name(m), all.iter().map(|m| name(m)).collect()));
        let of = libraries(&mods);
        let of = |m: &str| of[&name(m)].clone();
        for (m, library) in [
            ("Init.Prelude", INIT),
            ("Std.Data", INIT),
            ("Lean.Expr", LEANSHARED_1),
            ("Lean.Meta.ExprDefEq", LEANSHARED_1),
            ("Lean.Meta.Tactic", LEANSHARED_2),
            ("Lean.Widget", LEANSHARED_2),
            ("Lean.Elab", LEANSHARED),
            ("Lean", LEANSHARED),
            ("Lake", LAKE),
            ("LeanExport.Basic", LAKE),
        ] {
            assert_eq!(of(m), [library], "{m}");
        }
        assert_eq!(of("Lean.Meta"), [LEANSHARED_2, LEANSHARED]);
        let named = [LEANSHARED, LEANSHARED_1, LEANSHARED_2, INIT, LAKE];
        assert_eq!(
            named.map(|l| LEANS_LIBRARIES[l]),
            [
                "libleanshared",
                "libleanshared_1",
                "libleanshared_2",
                "libInit_shared",
                "libLake_shared"
            ]
        );
    }
}
