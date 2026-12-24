//! spec 015 FR18: what a shared library gets that calls functions of Lean's own library, as one with C code does, or a
//! plugin. It was linked against Lean's binary, which has them all as native code. Slean's program has those that
//! slean's ports are, and of the others their IR: specializations that Lean's modules made and other code uses again,
//! boxed versions, small generic functions.
//!
//! Before such a library is loaded, each of them that it calls gets an address in this process, and so does each function
//! whose name one of its own has: the dynamic linker takes the first of a name, and in stock Lean's process that's Lean's,
//! whatever calls it. A function's is that of a few instructions that call it in the environment of Lean's own library
//! ([`Library::leans`]): there it's interpreted, and compiled just in time once it's hot, as everything is that slean has
//! no native code for. A constant's is that of a variable that holds its value. [`names`] tells the dynamic linker.
//!
//! Nothing of this is in a file, no C compiler is asked, and nothing is kept: the next process makes its own.

mod names;

use std::path::Path;

use super::shim::{defined_symbols, undefined_symbols};
use super::{Jit, JitEnv as _};
use crate::abi::{self, Obj};
use crate::interp::{self, Env as _};
use crate::library::Library;
use crate::name::{Name, initialized_by};
use crate::types::Callable as _;

/// Whether a library gets anything on this system. (On Windows it names the DLL that it has each function from, and isn't
/// linked without. On macOS too it names the library for most of them, so an empty one by that name won't do: nothing is
/// given there yet.)
const GIVES: bool = cfg!(target_os = "linux");

/// Loads the library `file` with `open`, which says why where it can't. Before, the library gets what it names of Lean's
/// own library and this process lacks, and so does each other library that it brings along. Any other symbol stays missing,
/// as it does for Lean. Of Lean's own shared libraries, which it needs by name, none enters the process: that would be a
/// second Lean.
pub fn load<T>(file: &Path, open: impl Fn() -> Result<T, String>) -> Result<T, String> {
    // (the functions of the runtime that slean-ir calls: this may run before anything else of slean-ir)
    abi::load_process()?;
    if !GIVES {
        return open();
    }
    let of = |e: String| format!("{}: {e}", file.display());
    names::load_leans().map_err(of)?;
    give(Named::of(file)).map_err(of)?;
    loop {
        let why = match open() {
            Ok(loaded) => return Ok(loaded),
            Err(why) => why,
        };
        // (a library that comes along, which only the loader finds, lacks something: it says the first)
        let lacked = Named {
            called: missing(&why).into_iter().collect(),
            own: Vec::new(),
        };
        if !give(lacked).map_err(of)? {
            return Err(why);
        }
    }
}

/// The process has the libraries `new` since the one of `file` was loaded: that one, and what came along with it. Gives them what they
/// call of Lean's own library, which the loader looks up at the first call. (Where one that came along has a function of the
/// name of one of Lean's, its own came first: who means Lean's by that name doesn't call it, spec 003 FR25.)
pub fn came_along(file: &Path, new: &[abi::Object]) -> Result<(), String> {
    abi::Object::opened(file, new);
    for library in new.iter().filter(|_| GIVES) {
        let gets = library.gets(may_be_leans).unwrap_or_default();
        // (and what it may get, for all that is known, of nobody)
        let lacks = |got: abi::Got| got.is_none_or(|got| got.is_null());
        let missing = gets.into_iter().filter(|(_, got)| lacks(*got));
        let named = Named {
            called: missing.map(|(symbol, _)| symbol).collect(),
            own: Vec::new(),
        };
        give(named).map_err(|e| format!("{}: {e}", library.file().display()))?;
    }
    Ok(())
}

/// Whether `symbol` may be one of Lean's own library.
fn may_be_leans(symbol: &str) -> bool {
    symbol.starts_with("l_") || symbol.contains("initialize_")
}

/// What a library names in C that may be of Lean's own library.
struct Named {
    /// What its code calls and it doesn't have itself.
    called: Vec<String>,
    /// Its own functions and constants. (Not its modules' initializers: what one initializes is that library's.)
    own: Vec<String>,
}

impl Named {
    /// (Of what is no library nothing: its load refuses it in its own words.)
    fn of(file: &Path) -> Named {
        let mut called = undefined_symbols(file).unwrap_or_default();
        called.retain(|s| may_be_leans(s));
        let own = defined_symbols(file, |s| s.starts_with("l_")).unwrap_or_default();
        Named { called, own }
    }
}

/// The symbol that the system's loader found nowhere, if it says so in `why`.
fn missing(why: &str) -> Option<String> {
    let (_, symbol) = why.split_once("undefined symbol: ")?;
    // (`, version …` can follow)
    let symbol = symbol.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
    symbol.map(str::to_string).next()
}

/// Gives an address, for every library that's loaded, to what a library calls of Lean's own library and the dynamic linker
/// finds nowhere, and to each function of Lean's whose name one of its own has: in stock Lean's process that's the first of the
/// name, and what others call. (Not to a constant: the library's initializer would set that variable, as it sets Lean's
/// there.) Says whether there were any.
fn give(names: Named) -> Result<bool, String> {
    let is_nowhere = |s: &String| !abi::bindable(s);
    let mut lacked: Vec<String> = names.called.into_iter().filter(is_nowhere).collect();
    let own: Vec<String> = names.own.into_iter().filter(is_nowhere).collect();
    if lacked.is_empty() && own.is_empty() {
        return Ok(false);
    }
    let leans = Library::leans()?;
    let is_function = |s: &String| matches!(declared(&leans, s), Some((_, false)));
    lacked.extend(own.into_iter().filter(is_function));
    let given = addresses(&leans, &lacked)?;
    if given.is_empty() {
        return Ok(false);
    }
    names::load("", &given)?;
    GIVEN
        .write()
        .unwrap()
        .extend(given.iter().map(|(_, at)| *at));
    let names: Vec<&str> = given.iter().map(|(symbol, _)| symbol.as_str()).collect();
    crate::probe::line(&format!("given\t{}", names.join(" ")));
    Ok(true)
}

/// The addresses that this process has given to names of Lean's own library ([`give`]).
static GIVEN: slean_base::sync::RwLock<std::collections::BTreeSet<usize>> =
    slean_base::sync::RwLock::new(std::collections::BTreeSet::new());

/// Whether `at` is what a name of Lean's own library has been given here.
pub(crate) fn has_given(at: usize) -> bool {
    GIVEN.read().unwrap().contains(&at)
}

/// The function or constant of Lean's own library that has the name `name` in C: its symbol, or one that it's exported under.
pub fn leans(name: &str) -> Result<Option<Name>, String> {
    let leans = Library::leans()?;
    if name.starts_with("l_") {
        return Ok(declared(&leans, name).map(|(f, _)| f));
    }
    leans.env.exported_as(name)
}

/// The function or constant of Lean's own library, `leans`, that has the symbol `symbol`, and whether it's a constant.
fn declared(leans: &Library, symbol: &str) -> Option<(Name, bool)> {
    let f = symbol.strip_prefix("l_").and_then(Name::demangle)?;
    let d = leans.env.signature(&f)?;
    // (one that's exported has another symbol)
    let is_its = leans.env.export_name(&f).is_none();
    is_its.then(|| (f, d.params().is_empty()))
}

/// Those of `symbols` that are of Lean's own library, `leans`, each with the address that it has from now on.
fn addresses(leans: &Library, symbols: &[String]) -> Result<Vec<(String, usize)>, String> {
    let env = &leans.env;
    let (mut given, mut functions) = (Vec::new(), Vec::new());
    for symbol in symbols {
        if let Some(m) = initialized_by(symbol) {
            // (all of Lean's library was initialized as this process began, and its program has the initializer of each module
            // that has something to initialize)
            match env.core_initializes(&m)? {
                Some(true) => {
                    return Err(format!(
                        "the module `{m}` of Lean's library isn't initialized"
                    ));
                }
                Some(false) => {
                    given.push((symbol.clone(), nothing_to_initialize as *const () as usize))
                }
                None => {}
            }
        } else if let Some((f, is_constant)) = declared(leans, symbol) {
            match is_constant {
                true => given.push((symbol.clone(), variable(leans, &f)?)),
                false => functions.push((symbol.clone(), f)),
            }
        }
    }
    if !functions.is_empty() {
        let (symbols, functions): (Vec<String>, Vec<Name>) = functions.into_iter().unzip();
        given.extend(symbols.into_iter().zip(entries(leans, &functions)?));
    }
    Ok(given)
}

/// The initializer in C of a module that initializes nothing but what it imports.
extern "C" fn nothing_to_initialize(_builtin: u8) -> Obj {
    // SAFETY: a new result, of `()`.
    unsafe { abi::lean_io_result_mk_ok(abi::lean_box(0)) }
}

/// For each of `functions`, which are of Lean's own library, the address of a function with its C signature that calls it.
fn entries(leans: &Library, functions: &[Name]) -> Result<Vec<usize>, String> {
    let env = &leans.env;
    let made = slean_base::panic::catching(|| {
        let mut jit = Jit::new(env.clone(), env.clone())?;
        let made = jit.compile_entries(functions)?;
        for (f, at) in functions.iter().zip(&made) {
            // spec 015 FR86: what a closure over it is one over
            if let Some(code) = env.code(env.id(f)) {
                super::note_compiled(&jit, &code, *at);
            }
        }
        super::keep(jit);
        Ok(made)
    });
    made.unwrap_or_else(|_| Err("the compiler panicked".into()))
}

/// The address of a variable that holds the value of `c`, a constant of Lean's own library, as native code reads it: an
/// object, or as many bytes as its type has.
fn variable(leans: &Library, c: &Name) -> Result<usize, String> {
    if leans.env.has_init_attr(c) {
        return Err(format!("`{c}` of Lean's library isn't initialized"));
    }
    let id = leans.env.id(c);
    let value = interp::with_library(leans.number, |i| {
        let value = i.catch(|| i.try_load_const(id))?;
        if i.returns_obj(id) && !abi::lean_is_scalar(value as Obj) {
            // SAFETY: a live object of the interpreter's. The variable has a reference of its own, for as long as the process
            // lives, and any thread may read it.
            unsafe {
                abi::lean_inc(value as Obj);
                abi::lean_mark_mt(value as Obj);
            }
        }
        Ok::<u64, String>(value)
    });
    let value = value.map_err(|e| format!("computing `{c}` of Lean's library: {e}"))?;
    Ok(std::ptr::from_ref::<u64>(Box::leak(Box::new(value))).expose_provenance())
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use slean_base::toolchain::Toolchain;
    use std::collections::HashMap;

    /// Functions of each kind that a library may call: with numbers and objects, lent and given; one that gives back
    /// functions; one with more parameters than a closure passes one by one; and constants. (None needs an `@[extern]`,
    /// which only slean's program has.)
    const MODULE: &str = "\
@[noinline] def Lake.pick (b : Bool) (x y : Nat) : Nat := if b then x else y
@[noinline] def Lake.code (x : UInt32) (o : Option Nat) : UInt32 := match o with | none => x | some _ => 7
@[noinline] def Lake.real (b : Bool) (x y : Float) : Float := if b then x else y
@[noinline] def Lake.turn : List Nat → List Nat → List Nat | [], a => a | x :: xs, a => Lake.turn xs (x :: a)
@[noinline] def Lake.pairs (n : Nat) : List (Nat → List Nat) := [fun m => [n, m], fun m => Lake.turn [n, m] [n]]
@[noinline] def Lake.many (a b c d e f g h i j k l m n o p q : Nat) : List Nat := [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]
def Lake.list : List Nat := [0, 7, 14, 21, 28]
def Lake.word : UInt32 := 0xdeadbeef
@[export lake_named_in_c] def Lake.named (n : Nat) : Nat := Lake.pick true n n
";

    /// Lean's own library, but that its `Lake` is [`MODULE`], in the directory `dir`.
    fn library(dir: &Path) -> Option<std::sync::Arc<Library>> {
        let stock = slean_test_env::stock_lean()?;
        let lib = stock.join("lib/lean");
        let _ = std::fs::remove_dir_all(dir);
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("Lake.lean"), MODULE).unwrap();
        let mut lean = std::process::Command::new(stock.join("bin/lean"));
        let made = lean
            .args(["-o", "Lake.olean", "Lake.lean"])
            .current_dir(dir)
            .output();
        let made = made.unwrap();
        assert!(
            made.status.success(),
            "{}",
            String::from_utf8_lossy(&made.stdout)
        );
        for file in std::fs::read_dir(&lib).unwrap().flatten() {
            let name = file.file_name().into_string().unwrap();
            if name == "Init" || name.starts_with("Init.") {
                std::os::unix::fs::symlink(file.path(), dir.join(name)).unwrap();
            }
        }
        abi::load_toolchain(&Toolchain::at(&stock)).unwrap();
        Some(Library::of(Vec::new(), &[dir.to_path_buf()]).unwrap())
    }

    fn numbers(mut list: Obj) -> Vec<usize> {
        let mut all = Vec::new();
        // SAFETY: a list of small numbers, which each cell holds.
        unsafe {
            while !abi::lean_is_scalar(list) {
                all.push(abi::lean_unbox(abi::lean_ctor_get(list, 0)));
                list = abi::lean_ctor_get(list, 1);
            }
        }
        all
    }

    /// spec 015 FR18: what's at the address of a function's or a constant's symbol is what C code means by it: with the
    /// types that the function has in C, whether it's called once or so often that it's compiled just in time; also
    /// where a closure is made of it. What isn't of Lean's library has none.
    #[test]
    fn a_symbol_is_what_it_is_in_c() {
        let dir = std::env::temp_dir().join(format!("slean-plugin-{}", std::process::id()));
        let Some(leans) = library(&dir) else { return };
        let of_leans = [
            "initialize_Lake",
            "l_Lake_code",
            "l_Lake_list",
            "l_Lake_many",
            "l_Lake_many___boxed",
            "l_Lake_pairs",
            "l_Lake_pick",
            "l_Lake_pick___boxed",
            "l_Lake_real",
            "l_Lake_turn",
            "l_Lake_word",
        ];
        // (of nobody, of a user's module and package, and of a function that has another name in C)
        let of_others = [
            "l_Lake_none",
            "l_",
            "l_A_f",
            "lp_a_A_f",
            "initialize_A",
            "initialize_",
            "l_Lake_named",
        ];
        let lacked = of_leans.iter().chain(&of_others).map(|s| s.to_string());
        let given = addresses(&leans, &lacked.collect::<Vec<_>>()).unwrap();
        let at: HashMap<String, usize> = given.into_iter().collect();
        let mut has: Vec<&str> = at.keys().map(String::as_str).collect();
        has.sort();
        assert_eq!(has, of_leans);
        // SAFETY: each at its type in C, as `lean -c` writes it, with objects that are given and got back as it says.
        unsafe {
            use std::mem::transmute as at_type;
            let nat = abi::lean_box;
            let cons = |x: Obj, rest: Obj| {
                let cell = abi::lean_alloc_ctor(1, 2, 0);
                abi::lean_ctor_set(cell, 0, x);
                abi::lean_ctor_set(cell, 1, rest);
                cell
            };
            let some = |x: Obj| {
                let some = abi::lean_alloc_ctor(1, 1, 0);
                abi::lean_ctor_set(some, 0, x);
                some
            };
            let pick: extern "C" fn(u8, Obj, Obj) -> Obj = at_type(at["l_Lake_pick"]);
            let code: extern "C" fn(u32, Obj) -> u32 = at_type(at["l_Lake_code"]);
            let real: extern "C" fn(u8, f64, f64) -> f64 = at_type(at["l_Lake_real"]);
            let turn: extern "C" fn(Obj, Obj) -> Obj = at_type(at["l_Lake_turn"]);
            for i in 0..5000usize {
                let odd = i % 2 == 1;
                assert_eq!(
                    pick(odd.into(), nat(i), nat(0)),
                    nat(if odd { i } else { 0 })
                );
                assert_eq!(code(u32::MAX - i as u32, nat(0)), u32::MAX - i as u32);
                let some = some(nat(i));
                assert_eq!(code(1, some), 7);
                assert_eq!(
                    real(odd.into(), 0.5, i as f64),
                    if odd { 0.5 } else { i as f64 }
                );
                let turned = turn(cons(nat(i), cons(nat(1), nat(0))), nat(0));
                assert_eq!(numbers(turned), [1, i]);
            }
            for f in ["Lake.pick", "Lake.code", "Lake.real", "Lake.turn"] {
                let id = leans.env.id(&Name::from_dotted(f));
                assert!(leans.env.code(id).unwrap().jit_code().is_some(), "{f}");
            }
            // functions that one gives back, called when it's done
            let pairs: extern "C" fn(Obj) -> Obj = at_type(at["l_Lake_pairs"]);
            let apply = |f: Obj, x: Obj| abi::lean_apply_n(f, 1, [x].as_mut_ptr());
            let list = pairs(nat(40));
            let (first, rest) = (abi::lean_ctor_get(list, 0), abi::lean_ctor_get(list, 1));
            let second = abi::lean_ctor_get(rest, 0);
            for (f, is) in [(first, &[40, 2][..]), (second, &[2, 40, 40])] {
                abi::lean_inc(f);
                assert_eq!(numbers(apply(f, nat(2))), is);
            }
            // closures that C makes of one, also of one with so many parameters that they come in an array
            let of = |symbol: &str, arity| {
                abi::lean_alloc_closure(at[symbol] as *mut std::ffi::c_void, arity, 0)
            };
            let f = apply(apply(of("l_Lake_pick___boxed", 3), nat(0)), nat(1));
            assert_eq!(apply(f, nat(2)), nat(2));
            let f = (0..17).fold(of("l_Lake_many___boxed", 17), |f, i| apply(f, nat(i)));
            assert_eq!(numbers(f), (0..17).collect::<Vec<_>>());
            // constants, which C reads as variables
            assert_eq!(
                numbers(*(at["l_Lake_list"] as *const Obj)),
                [0, 7, 14, 21, 28]
            );
            assert_eq!(*(at["l_Lake_word"] as *const u32), 0xdead_beef);
            let initialize: extern "C" fn(u8) -> Obj = at_type(at["initialize_Lake"]);
            assert!(abi::lean_io_result_is_ok(initialize(1)));
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
