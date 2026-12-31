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
pub(super) const INIT: Library = 3;
const LAKE: Library = 4;

/// What stands at a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Is {
    /// A function.
    Function,
    /// A module's initializer.
    Initializer,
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

/// The modules with constants that `lean` has no need of, and that none of Lake's imports before v4.35: a library that has a use for one imports its module, whose initializer it runs.
const OF_NO_TOOL: [NameLit; 2] = [
    name!("Std.Internal.UV.System"),
    name!("Std.Tactic.BVDecide.LRAT.Internal.Assignment"),
];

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
    // (of `LeanExport` Lake's library has what Lake imports)
    let roots: Vec<Name> = crate::name::all_of_leans().collect();
    let env = FileEnv::open_modules(&roots, search_path)?;
    let mods = env.module_infos()?;
    let imports = |m: &crate::fileenv::ModuleInfo| {
        let its = m.imports.iter().map(|(name, ..)| name.clone());
        (m.name.clone(), its.collect())
    };
    let all: Vec<(Name, Vec<Name>)> = mods.iter().map(imports).collect();
    let libraries = libraries(&all);
    // (240,000 signatures are read: by each thread that has nothing to do)
    let of = |i: usize| {
        let m = &mods[i];
        let mut out = Vec::new();
        let mut has = |symbol: String, is: Is| {
            let its = |&library: &Library| Exported {
                symbol: symbol.clone(),
                library,
                is,
            };
            out.extend(libraries[&m.name].iter().map(its));
        };
        for phases in [IrPhases::All, IrPhases::Runtime, IrPhases::Comptime] {
            has(module_init_fn_name(&m.name, None, phases), Is::Initializer);
        }
        for f in &m.decls {
            let d = env.without_body(f);
            let d = d.ok_or_else(|| format!("{}: no code of `{f}`", m.name))??;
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
        Ok::<_, String>(out)
    };
    let each = slean_base::desks::each(mods.len(), of).into_iter();
    let mut out: Vec<Exported> = each.collect::<Result<Vec<_>, _>>()?.concat();
    out.sort_unstable_by(|a, b| (a.library, &a.symbol).cmp(&(b.library, &b.symbol)));
    out.dedup();
    Ok(out)
}

/// [`exported`], a line each: the library, `f`, `i` for an initializer or the constant's bytes, and the name.
pub fn listed(search_path: &[PathBuf]) -> Result<String, String> {
    let line = |e: Exported| {
        let is = match e.is {
            Is::Function => "f".to_string(),
            Is::Initializer => "i".to_string(),
            Is::Constant(bytes) => bytes.to_string(),
        };
        format!("{} {is} {}\n", LEANS_LIBRARIES[e.library], e.symbol)
    };
    Ok(exported(search_path)?.into_iter().map(line).collect())
}

/// spec 035 FR10: asks for each `nth` one of [`exported`]'s names as a user's library does ([`plugin::function`], [`plugin::constant`]), and for the constants once more after it has initialized
/// all of Lake, as one does that was linked with it. Says how many there are of each kind, which slean has itself, how many of the constants nobody had set, and what took how long;
/// an error where a name has no answer.
pub fn asked(search_path: &[PathBuf], nth: usize) -> Result<String, String> {
    let all = exported(search_path)?;
    let every_nth = all.iter().enumerate().filter(|(i, _)| i % nth.max(1) == 0);
    let is_constant = |e: &Exported| matches!(e.is, Is::Constant(_));
    // (those that an initializer sets are few, and all asked for)
    let (constants, functions): (Vec<&Exported>, Vec<&Exported>) =
        all.iter().partition(|e| is_constant(e));
    let functions: Vec<&Exported> = {
        let chosen: FxSet<&str> = every_nth.map(|(_, e)| &*e.symbol).collect();
        let is_chosen = |e: &&Exported| chosen.contains(&*e.symbol);
        functions.into_iter().filter(is_chosen).collect()
    };
    let mut said = String::new();
    let mut none: Vec<String> = Vec::new();
    let mut ask = |what: &str, names: &[&Exported]| {
        let sleans = |e: &&&Exported| plugin::sleans_own(&e.symbol).is_some();
        let sleans = names.iter().filter(sleans).count();
        let start = std::time::Instant::now();
        let mut unset = 0;
        for e in names {
            let answer = match is_constant(e) {
                false => plugin::function(&e.symbol).map(|_| ()),
                true => {
                    let value = plugin::constant(&e.symbol);
                    value.map(|value| unset += usize::from(value.is_none()))
                }
            };
            none.extend(answer.err().map(|why| format!("{}: {why}", e.symbol)));
        }
        let took = start.elapsed().as_secs_f64();
        let count = names.len();
        said += &format!(
            "{count} {what}, {sleans} of them slean's own, {unset} not set yet: {took:.2} s\n"
        );
    };
    ask("functions", &functions);
    ask("constants", &constants);
    // (`Lake` alone doesn't import all of its modules)
    let of_lake = [name!("Lake")].into_iter().chain(crate::name::REST_OF_LAKE);
    for m in of_lake.chain(OF_NO_TOOL) {
        let its = module_init_fn_name(&Name::from(m), None, IrPhases::All);
        let of = plugin::function(&its)?;
        // SAFETY: the initializer of a module.
        let ran = unsafe { crate::abi::initialize(std::ptr::with_exposed_provenance_mut(of)) };
        if ran.is_err() {
            return Err(format!("{said}{its}: an error"));
        }
    }
    ask("constants once Lake is initialized", &constants);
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

    /// spec 035 FR10: the names are those that official Lean's own shared libraries have, each of them and no other, but for the C++ part's. (On Linux what's in four on Windows is in
    /// one, and Lake's in another.)
    #[cfg(target_os = "linux")]
    #[test]
    fn the_names_are_those_of_official_leans_libraries() {
        use std::collections::BTreeSet;
        // (the C++ part declares it itself, as one that nobody else sees; on Windows everybody does)
        const HIDDEN: &str = "lean_demangle_bt_line_cstr";
        let stock = slean_test_env::stock_toolchain().expect("official Lean's toolchain");
        let lib = stock.join("lib/lean");
        // (on as little stack as a thread that somebody else began may have: the bodies aren't read, of which the deepest take more than that)
        let small = slean_base::thread::Builder::new().stack_size(256 << 10);
        let search = [lib.clone()];
        let all = small.spawn(move || exported(&search)).unwrap();
        let all = all.join().unwrap().unwrap();
        let four = [LEANSHARED, LEANSHARED_1, LEANSHARED_2, INIT];
        for (file, of) in [
            ("libleanshared.so", &four[..]),
            ("libLake_shared.so", &[LAKE]),
        ] {
            let ours = all.iter().filter(|e| of.contains(&e.library));
            let ours: BTreeSet<&str> = ours.map(|e| &*e.symbol).filter(|s| *s != HIDDEN).collect();
            // (the functions of the C++ part are called `lean_…`, as some are that Lean's modules export)
            let is_a_modules = |s: &str| {
                let begins = [
                    "l_",
                    "lake_",
                    "initialize_",
                    "runtime_initialize_",
                    "meta_initialize_",
                ];
                begins.iter().any(|b| s.starts_with(b)) || ours.contains(s)
            };
            let has = crate::jit::shim::defined_symbols(&lib.join(file), is_a_modules).unwrap();
            let has: BTreeSet<&str> = has.iter().map(String::as_str).collect();
            let lacks: Vec<_> = has.difference(&ours).take(5).collect();
            let more: Vec<_> = ours.difference(&has).take(5).collect();
            assert!(
                lacks.is_empty() && more.is_empty(),
                "{file}: not {lacks:?}, but {more:?}"
            );
        }
    }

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
