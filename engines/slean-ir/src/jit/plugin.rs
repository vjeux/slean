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
//!
//! On macOS and Windows a library says of each name which library that's from, and no second one of a name comes into a process. So the toolchain has some that have all names, and lead
//! each to this process's: one of our own making for macOS ([`doors`]), five by the names of official Lean's for Windows ([`dlls`]).

mod constants;
#[cfg(windows)]
#[path = "plugin/dlls.rs"]
mod doors;
#[cfg(not(windows))]
mod doors;
mod names;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::shim::{defined_symbols, undefined_symbols};
use super::{Jit, JitEnv as _};
use crate::abi::{self, Obj};
use crate::interp::{self, Env as _};
use crate::library::Library;
use crate::name::{Name, initialized_by};
use crate::types::Callable as _;

/// Whether a library gets what it lacks from one that's made in memory. (On macOS and Windows it says which library each name is from.)
const GIVES: bool = cfg!(target_os = "linux");

/// Where the libraries by Lean's names are in a toolchain that slean's own program loads for a user's, and that have nothing but the names.
const DOORS: &str = "lib/lean/doors";

/// Whether `object` is one of these: nobody's native code is in there. (On Windows the five by the names of official Lean's are with the programs.)
pub(crate) fn is_a_door(object: &slean_os::objects::Object) -> bool {
    #[cfg(windows)]
    return object.is_a_door();
    #[cfg(not(windows))]
    object
        .path()
        .parent()
        .is_some_and(|dir| dir.ends_with(DOORS))
}

/// Whether `p` is in one that has all names: whoever looks for native code by a name finds the way back to himself there. (On Linux nobody loads one.)
pub(crate) fn is_in_a_door(p: usize) -> bool {
    doors::has(p)
}

/// Loads the library `file` with `open`, which says why where it can't. Before, the library gets what it names of Lean's
/// own library and this process lacks, and so does each other library that it brings along. Any other symbol stays missing,
/// as it does for Lean. Of Lean's own shared libraries, which it needs by name, none enters the process: that would be a
/// second Lean.
pub fn load<T>(file: &Path, open: impl Fn() -> Result<T, String>) -> Result<T, String> {
    // (the functions of the runtime that slean-ir calls: this may run before anything else of slean-ir)
    abi::load_process()?;
    let of = |e: String| format!("{}: {e}", file.display());
    if !GIVES {
        doors::binds(file).map_err(of)?;
        return open();
    }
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
    for library in new {
        let gets = library.gets(may_be_leans).unwrap_or_default();
        // spec 035 FR10: one that initializes a module of a package that this tool hides was linked with that, and brings it along
        let is_sleans = |got: *mut std::ffi::c_void| abi::is_own(got) || is_in_a_door(got.addr());
        let is_a_tools = |(symbol, got): &&(String, abi::Got)| {
            abi::is_a_tools(symbol) && got.is_none_or(is_sleans)
        };
        for (symbol, _) in gets.iter().filter(is_a_tools) {
            if let Some(m) = initialized_by(symbol) {
                abi::reveal_package_of(&m);
            }
        }
        let of = |e: String| format!("{}: {e}", library.file().display());
        if !GIVES {
            // (its own was bound before it was loaded)
            if !library.is_of(file) {
                doors::binds(&library.file()).map_err(of)?;
            }
            continue;
        }
        // (and what it may get, for all that is known, of nobody)
        let lacks = |got: abi::Got| got.is_none_or(|got| got.is_null());
        let missing = gets.into_iter().filter(|(_, got)| lacks(*got));
        let named = Named {
            called: missing.map(|(symbol, _)| symbol).collect(),
            own: Vec::new(),
        };
        give(named).map_err(of)?;
        lead_to_definitions(library, Library::leans).map_err(of)?;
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
    let at = given.iter().map(|(_, at)| *at);
    GIVEN.write().unwrap().at.extend(at);
    let names: Vec<&str> = given.iter().map(|(symbol, _)| symbol.as_str()).collect();
    crate::probe::line(&format!("given\t{}", names.join(" ")));
    Ok(true)
}

/// spec 002 FR36: makes `library`'s code run a function of a package that this tool hides, Lake's in `lean`, as its definition says, and
/// read a constant of it with that value, wherever it got slean's own. What an initializer sets, an `[init]` constant, stays the variable
/// that slean's own code of the package has. (`leans`: Lean's own library, which has that package.)
fn lead_to_definitions(
    library: &abi::Object,
    leans: impl FnOnce() -> Result<std::sync::Arc<Library>, String>,
) -> Result<(), String> {
    let is_a_tools = |symbol: &str| symbol.starts_with("l_") && abi::is_a_tools(symbol);
    let gets = library.gets(is_a_tools);
    let gets = gets.ok_or("nothing says what it calls")?.into_iter();
    // (nobody says what a function leads to at its first call, in a library that C code has opened by itself: here too)
    let gets_sleans = gets.filter(|(_, got)| got.is_none_or(|got| abi::is_own(got)));
    let mut symbols: Vec<String> = gets_sleans.map(|(symbol, _)| symbol).collect();
    symbols.dedup();
    if symbols.is_empty() {
        return Ok(());
    }
    let leans = leans()?;
    symbols.retain(|s| !declared(&leans, s).is_some_and(|(f, _)| leans.env.has_init_attr(&f)));
    let led = definitions(&leans, &symbols)?;
    let to = |name: &std::ffi::CStr| led.get(name.to_str().ok()?).copied();
    // SAFETY: each address is that of a function with the C signature of the one that has the name, or of a variable of the constant's type.
    // (Nobody here has called the library yet. Its C code may have run as it was loaded, and got the other one.)
    match unsafe { library.lead(&to) } {
        true => Ok(()),
        false => Err(format!(
            "what it calls of `{}` can't be led to its definition",
            symbols[0]
        )),
    }
}

/// Where code is led to by each of `symbols`, those of functions and constants of a package that this tool hides: to what runs as the
/// definition in Lean's own library says, `leans`, or to a variable that holds its value.
fn definitions(leans: &Library, symbols: &[String]) -> Result<BTreeMap<String, usize>, String> {
    let is_new = |s: &&String| !GIVEN.read().unwrap().led.contains_key(*s);
    let new: Vec<String> = symbols.iter().filter(is_new).cloned().collect();
    // (compiled outside the lock: the compiler asks for functions' code, too)
    let made = addresses(leans, &new)?;
    let mut given = GIVEN.write().unwrap();
    for (symbol, at) in made {
        given.at.insert(at);
        given.led.entry(symbol).or_insert(at);
    }
    let of = |s: &String| match (given.led.get(s), slean_base::toolchain::Toolchain::loaded()) {
        (Some(at), _) => Ok((s.clone(), *at)),
        (None, Ok(_)) => Err(format!(
            "it calls `{s}`, which Lean's library has no definition of"
        )),
        // (nobody could read what Lean's library has)
        (None, Err(why)) => Err(format!("it calls `{s}`: {why}")),
    };
    symbols.iter().map(of).collect()
}

/// spec 002 FR36: where a call by the name `symbol` in C leads that isn't in a library's native code (an `@[extern]` in one that's in
/// memory), if that's slean's own function of a package that this tool hides: as [`lead_to_definitions`].
pub(crate) fn definition(symbol: &str) -> Result<usize, String> {
    let led = definitions(&*Library::leans()?, &[symbol.to_string()])?;
    Ok(led[symbol])
}

/// spec 035 FR10: where code is led to by `symbol`, the name in C of a function of Lean's own library, or of an initializer: to slean's own function of
/// that name, unless it's one of a package that this tool hides, and else to what runs as its definition says. For the libraries by Lean's names
/// that a user's libraries are linked with on Windows and on macOS ([`super::leans`]): each name is asked once, and any thread may ask.
pub fn function(symbol: &str) -> Result<usize, String> {
    // (one that initializes a module of such a package was linked with that, and brings it along: [`came_along`])
    if let Some(m) = initialized_by(symbol).filter(|_| abi::is_a_tools(symbol)) {
        abi::reveal_package_of(&m);
    }
    match sleans_own(symbol) {
        Some(at) => Ok(at),
        None => definition(symbol),
    }
}

/// Where slean's own program, or its library, has `symbol`; `None` too of a function or a constant of a package that this tool hides.
pub(super) fn sleans_own(symbol: &str) -> Option<usize> {
    if abi::is_a_tools(symbol) && initialized_by(symbol).is_none() {
        return None;
    }
    let p = slean_os::objects::symbol_of_own(&std::ffi::CString::new(symbol).ok()?);
    (!p.is_null()).then(|| p.expose_provenance())
}

/// spec 035 FR10: the value of `symbol`, a constant of Lean's own library, as native code reads its variable: its address, and how many bytes it
/// has there. It's slean's own variable, unless the constant is of a package that this tool hides and has a definition. `None` of an object that nobody has set by now: its module
/// isn't initialized (one that `lean` itself has no need of), or it's `[init]` in a module of such a package. A number may be 0 until then: whoever keeps it reads it again
/// behind an initializer.
pub fn constant(symbol: &str) -> Result<Option<(usize, usize)>, String> {
    let leans = Library::leans()?;
    let (c, _) = declared(&leans, symbol)
        .or_else(|| Some((leans.env.exported_as(symbol).ok()??, true)))
        .ok_or_else(|| format!("Lean's library has no constant `{symbol}`"))?;
    let d = leans.env.signature(&c);
    let d = d.ok_or_else(|| format!("Lean's library has no `{c}`"))?;
    let bytes = super::aot::size_of(d.result_type());
    let own = match sleans_own(symbol) {
        Some(own) => own,
        None if !leans.env.has_init_attr(&c) => {
            return Ok(Some((variable(&leans, &c)?, bytes)));
        }
        // (what an initializer sets is in the variable that slean's own code of the package has: [`lead_to_definitions`])
        None => {
            let name = std::ffi::CString::new(symbol).unwrap_or_default();
            slean_os::objects::symbol_of_own(&name).expose_provenance()
        }
    };
    if own == 0 {
        return Err(format!("slean has no variable of `{symbol}`"));
    }
    // SAFETY: a variable of so many bytes, which stays.
    let is_unset = d.result_type().is_obj() && unsafe { value_at(own, bytes) } == 0;
    Ok((!is_unset).then_some((own, bytes)))
}

/// What the constant's variable at `at` has, of 1, 2, 4 or 8 bytes: another thread may set it at this moment, whose initializer runs, and then all that the value leads to is
/// there for whoever reads it here.
///
/// # Safety
/// There's such a variable, on a multiple of its size, and it stays.
unsafe fn value_at(at: usize, bytes: usize) -> u64 {
    use std::sync::atomic::{AtomicU8, AtomicU16, AtomicU32, AtomicU64, Ordering::Acquire};
    // SAFETY: the caller's.
    unsafe {
        let there = std::ptr::with_exposed_provenance_mut::<u8>(at);
        match bytes {
            1 => AtomicU8::from_ptr(there).load(Acquire).into(),
            2 => AtomicU16::from_ptr(there.cast()).load(Acquire).into(),
            4 => AtomicU32::from_ptr(there.cast()).load(Acquire).into(),
            _ => AtomicU64::from_ptr(there.cast()).load(Acquire),
        }
    }
}

/// What this process has given to names of Lean's own library, for all that it loads.
struct Given {
    /// Every address ([`give`], [`definitions`]).
    at: BTreeSet<usize>,
    /// What a library's code runs or reads by the symbol of a function or a constant of a package that this tool hides
    /// ([`definitions`]).
    led: BTreeMap<String, usize>,
}

static GIVEN: slean_base::sync::RwLock<Given> = slean_base::sync::RwLock::new(Given {
    at: BTreeSet::new(),
    led: BTreeMap::new(),
});

/// Whether `at` is what a name of Lean's own library has been given here.
pub(crate) fn has_given(at: usize) -> bool {
    GIVEN.read().unwrap().at.contains(&at)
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
            // (`Init`, `Std` and `Lean` were initialized as this process began, and its program has the initializer of each module
            // that has something to initialize. A package that this tool hides was not: what one of its modules imports isn't, either.)
            match env.core_initializes(&m)? {
                Some(initializes) if initializes || abi::is_a_tools(symbol) => {
                    return Err(format!(
                        "the module `{m}` of Lean's library isn't initialized"
                    ));
                }
                Some(_) => {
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
