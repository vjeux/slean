//! spec 015 FR18, spec 035 FR10 on Windows: what lies beneath the libraries by Lean's names, from which a user's library has Lean's functions and constants.
//!
//! There an import says which DLL has it. So a toolchain has DLLs by the five names of official Lean's ([`super::super::leans`]), all of which lead on to one beneath them
//! (`xtask`'s `win_dll` makes them), and that asks here ([`ask`], [`initialize`]). In a user's own program it's slean's whole library. In `lean.exe` it's a small
//! one by the same name, which [`ready`] loads first: with it there, Windows takes no other DLL by that name for the five. It has the constants' variables, which get
//! their values here ([`Small`]), and calls what [`Answers`] says.
//!
//! What a library names that slean loads is bound before anybody calls it ([`binds`]): so what can't be had is said there. A function that nobody has asked for by then is
//! looked for when it's called first: slean never sees a library that C code opens by itself.

use super::constants::Constants;
use super::{constant, function};
use crate::abi::{self, Obj};
use crate::jit::shim::imported;
use slean_base::sync::OnceLock;
use slean_base::toolchain::Toolchain;
use slean_os::objects::{self, DOORS};
use std::ffi::{CString, c_char, c_void};
use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicU64;

/// Where the function is that the door at `door` has under the name of the number `number` in its table of exports.
///
/// # Safety
/// `door` is one of the libraries by Lean's names, loaded for good, and has so many names.
#[unsafe(export_name = "slean_ask")]
pub unsafe extern "C-unwind" fn ask(door: *const c_void, number: usize) -> *const c_void {
    // SAFETY: the caller's.
    let name = unsafe { objects::exported_name(door, number) };
    let name = name.to_str().unwrap_or_default();
    match function(name) {
        Ok(at) => std::ptr::with_exposed_provenance(at),
        // (Who calls knows of no error, as with a name that Windows' loader finds nowhere.)
        Err(why) => slean_base::panic::abort_with(&format!("slean: `{name}`: {why}")),
    }
}

/// Runs the module's initializer of that name, as [`ask`] finds it, and gives the constants their values that are set by then.
///
/// # Safety
/// As [`ask`]'s.
#[unsafe(export_name = "slean_initialize")]
pub unsafe extern "C-unwind" fn initialize(builtin: u8, door: *const c_void, number: usize) -> Obj {
    // SAFETY: the caller's. What's at the address is a module's initializer, by its name.
    let result = unsafe {
        let it = ask(door, number);
        let it: unsafe extern "C-unwind" fn(u8) -> Obj = std::mem::transmute(it);
        it(builtin)
    };
    if let Some(Ok(small)) = DOOR.get() {
        small.waiting.sets_those_that_wait(&constant);
    }
    result
}

/// What the small DLL calls: [`ask`] and [`initialize`] (`xtask`'s `win_dll::small_asm`).
#[repr(C)]
struct Answers {
    ask: unsafe extern "C-unwind" fn(*const c_void, usize) -> *const c_void,
    initialize: unsafe extern "C-unwind" fn(u8, *const c_void, usize) -> Obj,
}

/// A constant's variable in the small DLL (as above), of 8 bytes. None has no name.
#[repr(C)]
struct Variable {
    name: *const c_char,
    at: *const AtomicU64,
}

/// The small DLL, once `lean.exe` has loaded it, or why it couldn't.
static DOOR: OnceLock<Result<Small, String>> = OnceLock::new();

struct Small {
    /// Its table of variables, by their names.
    variables: Vec<(&'static str, &'static AtomicU64)>,
    /// Those of them that wait for their values.
    waiting: Constants,
}

impl Small {
    /// The DLL `file`, loaded for good, and told whom to ask.
    fn load(file: &Path) -> Result<Small, String> {
        let of = |why: String| format!("{}: {why}", file.display());
        let path = CString::new(file.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
        let held = objects::load_held(&path).map_err(of)?;
        let [answers, table] =
            [c"slean_doors_answers", c"slean_doors_variables"].map(|name| held.symbol(name));
        if answers.is_null() || table.is_null() {
            return Err(of("it doesn't say what it has".into()));
        }
        let mut variables = Vec::new();
        // SAFETY: the toolchain's own DLL, which `win_dll` has laid out so: room for two addresses, which it calls only for the doors that are loaded after it; and a table of
        // variables up to one without a name, whose names end with a NUL. It stays, as nobody lets it go.
        unsafe {
            answers.cast::<Answers>().write(Answers { ask, initialize });
            let mut one = table.cast::<Variable>();
            while !(*one).name.is_null() {
                let name = std::ffi::CStr::from_ptr((*one).name).to_str();
                variables.push((name.map_err(|e| of(e.to_string()))?, &*(*one).at));
                one = one.add(1);
            }
        }
        held.for_good();
        variables.sort_unstable_by_key(|(name, _)| *name);
        Ok(Small {
            variables,
            waiting: Constants::default(),
        })
    }

    /// Gives the variable of the constant `name`, if it's one, the value that it has in this process, once there is one: whether it's one.
    fn sets(&self, name: &str) -> Result<bool, String> {
        let at = self
            .variables
            .binary_search_by_key(&name, |(name, _)| *name);
        let Ok(at) = at else { return Ok(false) };
        self.waiting.sets(name, self.variables[at].1, &constant)?;
        Ok(true)
    }
}

/// Whether `p` is in one of the libraries by Lean's names, or in the small one beneath them.
pub(super) fn has(p: usize) -> bool {
    // (nobody has most names that are looked for, and all modules are gone through for an address)
    let of_another = p != 0 && !abi::is_own(std::ptr::without_provenance(p));
    of_another && objects::of(p).is_some_and(|object| object.is_a_door())
}

/// Where this program's own directory of the libraries is, if it's slean's `lean`: a user's program has slean's whole library beneath them, which has all that these need.
fn directory() -> Option<PathBuf> {
    let own = objects::own()?;
    let is_program = objects::objects().first() == Some(&own);
    let own = Toolchain::own().filter(|_| is_program)?;
    Some(own.root().to_path_buf()).filter(|root| root.join(super::DOORS).is_dir())
}

/// Makes the process have the libraries by Lean's names, if it's slean's `lean`: first the small one beneath them, then the five.
fn ready() -> Result<Option<&'static Small>, String> {
    let Some(root) = directory() else {
        return Ok(None);
    };
    let load = || {
        let (five, beneath) = DOORS.split_at(5);
        let small = Small::load(&root.join(super::DOORS).join(beneath[0]))?;
        for door in five {
            abi::load_names(&root.join("bin").join(door))
                .map_err(|why| format!("{door}: {why}"))?;
        }
        Ok(small)
    };
    match DOOR.get_or_init(load) {
        Ok(small) => Ok(Some(small)),
        Err(why) => Err(why.clone()),
    }
}

/// Before the library `file` is loaded: the process has the libraries by Lean's names, and what `file` has from them is there.
pub(super) fn binds(file: &Path) -> Result<(), String> {
    let Some(small) = ready()? else { return Ok(()) };
    // (of what is no library nothing: its load refuses it in its own words)
    let names = imported(file, |dll| {
        DOORS.iter().any(|door| door.eq_ignore_ascii_case(dll))
    });
    for name in names.unwrap_or_default() {
        // (a constant, a module's initializer, or a function)
        if !small.sets(&name)? && crate::name::initialized_by(&name).is_none() {
            function(&name)?;
        }
    }
    Ok(())
}
