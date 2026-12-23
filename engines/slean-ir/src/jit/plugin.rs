//! spec 015 FR18: what a shared library gets that calls functions of Lean's own library, as one with C code does, or a
//! plugin. It was linked against Lean's binary, which has them all as native code. Slean's program has those that
//! slean's ports are, and of the others their IR: specializations that Lean's modules made and other code uses again,
//! boxed versions, small generic functions.
//!
//! Before such a library is loaded, each of them that it calls gets an address in this process. A function's is that of
//! a few instructions that call it in the environment of Lean's own library ([`Library::leans`]): there it's
//! interpreted, and compiled just in time once it's hot, as everything is that slean has no native code for. A constant's
//! is that of a variable that holds its value. [`names`] tells the dynamic linker.
//!
//! Nothing of this is in a file, no C compiler is asked, and nothing is kept: the next process makes its own.

mod names;

use std::path::{Path, PathBuf};

use super::shim::undefined_symbols;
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

/// Loads the library `file` with `open`, which says why where it can't. Before, the library gets what it calls of Lean's
/// own library and this process lacks, and so does each other library that it brings along. Any other symbol stays missing,
/// as it does for Lean. Of Lean's own shared libraries, which it needs by name, none enters the process: that would be a
/// second Lean.
pub fn load<T>(file: &Path, open: impl Fn() -> Result<T, String>) -> Result<T, String> {
    // spec 003 FR14: the user named this library, so its functions may implement declarations.
    abi::allow_native_object(file);
    // (the functions of the runtime that slean-ir calls: this may run before anything else of slean-ir)
    abi::load_process()?;
    if !GIVES {
        return open();
    }
    let of = |e: String| format!("{}: {e}", file.display());
    names::load_leans().map_err(of)?;
    give(called_by(file)).map_err(of)?;
    loop {
        let why = match open() {
            Ok(loaded) => return Ok(loaded),
            Err(why) => why,
        };
        // (a library that comes along, which only the loader finds, lacks something: it says the first)
        let lacked = missing(&why).into_iter().collect();
        if !give(lacked).map_err(of)? {
            return Err(why);
        }
    }
}

/// The libraries `files` came along with one that was loaded: gives them what they call of Lean's own library, which the
/// loader looks up at the first call.
pub fn came_along(files: &[PathBuf]) -> Result<(), String> {
    for file in files.iter().filter(|_| GIVES) {
        give(called_by(file)).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    Ok(())
}

/// The symbols that the library `file` calls and doesn't have itself. (None of what is no library, which its load refuses in
/// its own words.)
fn called_by(file: &Path) -> Vec<String> {
    undefined_symbols(file).unwrap_or_default()
}

/// The symbol that the system's loader found nowhere, if it says so in `why`.
fn missing(why: &str) -> Option<String> {
    let (_, symbol) = why.split_once("undefined symbol: ")?;
    // (`, version …` can follow)
    let symbol = symbol.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
    symbol.map(str::to_string).next()
}

/// Gives those of the symbols `needs` that are of Lean's own library and that the dynamic linker finds nowhere an address
/// for every library that's loaded, and says whether there were any.
fn give(needs: Vec<String>) -> Result<bool, String> {
    let of_leans = |s: &String| s.starts_with("l_") || s.contains("initialize_");
    let lacks = |s: &String| of_leans(s) && !abi::bindable(s);
    let lacked: Vec<String> = needs.into_iter().filter(lacks).collect();
    if lacked.is_empty() {
        return Ok(false);
    }
    let given = addresses(&*Library::leans()?, &lacked)?;
    if given.is_empty() {
        return Ok(false);
    }
    names::load("", &given)?;
    let names: Vec<&str> = given.iter().map(|(symbol, _)| symbol.as_str()).collect();
    crate::probe::line(&format!("given\t{}", names.join(" ")));
    Ok(true)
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
        } else if let Some(f) = symbol.strip_prefix("l_").and_then(Name::demangle)
            && let Some(d) = env.signature(&f)
            && env.export_name(&f).is_none()
        {
            match d.params().is_empty() {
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
