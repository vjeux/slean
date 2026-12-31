//! spec 015 FR18, spec 035 FR10 on Windows: what lies beneath the libraries by Lean's names, from which a user's library has Lean's functions and constants.
//!
//! There an import says which DLL has it. So a toolchain has DLLs by the five names of official Lean's ([`super::super::leans`]), all of which lead on to one beneath them
//! (`xtask`'s `win_dll` makes them), and that asks here ([`ask`], [`initialize`]). In a user's own program it's slean's whole library. In `lean.exe` it's a small
//! one by the same name, which [`ready`] loads first: with it there, Windows takes no other DLL by that name for the five. It has the constants' variables, which get
//! their values here ([`Small`]), and calls what [`Answers`] says.
//!
//! What a library names that slean loads is bound before anybody calls it ([`binds`]): so what can't be had is said there. A function that nobody has asked for by then is
//! looked for when it's called first: slean never sees a library that C code opens by itself.

use super::{constant, function};
use crate::abi::{self, Obj};
use crate::jit::shim::imported;
use slean_base::sync::{Mutex, OnceLock};
use slean_base::toolchain::Toolchain;
use slean_os::objects::{self, DOORS};
use std::collections::BTreeSet;
use std::ffi::{CString, c_char, c_void};
use std::path::{Path, PathBuf};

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
        small.sets_those_that_waited();
    }
    result
}

/// What the small DLL calls: [`ask`] and [`initialize`] (`xtask`'s `win_dll::small_asm`).
#[repr(C)]
struct Answers {
    ask: unsafe extern "C-unwind" fn(*const c_void, usize) -> *const c_void,
    initialize: unsafe extern "C-unwind" fn(u8, *const c_void, usize) -> Obj,
}

/// A constant's variable in the small DLL (as above). None has no name.
#[derive(Clone, Copy)]
#[repr(C)]
struct Variable {
    name: *const c_char,
    at: *mut u8,
    bytes: usize,
}

// SAFETY: the DLL's own table, which nobody writes to, and the address of a variable, which [`Small::sets`] alone writes to.
unsafe impl Send for Variable {}
// SAFETY: as above.
unsafe impl Sync for Variable {}

/// The small DLL, once `lean.exe` has loaded it, or why it couldn't.
static DOOR: OnceLock<Result<Small, String>> = OnceLock::new();

struct Small {
    /// Its table of variables, by their names.
    variables: Vec<(&'static str, Variable)>,
    /// Those that a library reads, and that nobody has set yet, as far as their value says: constants of a module that nobody has initialized. (A number that's 0 is asked
    /// for again behind each initializer.)
    waiting: Mutex<BTreeSet<&'static str>>,
}

impl Small {
    /// The DLL `file`, loaded for good, and told whom to ask.
    fn load(file: &Path) -> Result<Small, String> {
        let of = |why: String| format!("{}: {why}", file.display());
        let path = CString::new(file.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
        objects::load(&path, true).map_err(of)?;
        let held = objects::held(&path).ok_or_else(|| of("it's not there".into()))?;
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
                variables.push((name.map_err(|e| of(e.to_string()))?, *one));
                one = one.add(1);
            }
        }
        held.for_good();
        variables.sort_unstable_by_key(|(name, _)| *name);
        Ok(Small {
            variables,
            waiting: Mutex::new(BTreeSet::new()),
        })
    }

    /// Gives the variable of the constant `name`, if it's one, the value that it has in this process, once there is one.
    fn sets(&self, name: &str) -> Result<(), String> {
        let at = self
            .variables
            .binary_search_by_key(&name, |(name, _)| *name);
        let Ok(at) = at else { return Ok(()) };
        let (name, variable) = self.variables[at];
        let Some((from, bytes)) = constant(name)? else {
            self.waiting.lock().unwrap().insert(name);
            return Ok(());
        };
        if bytes != variable.bytes {
            return Err(format!(
                "`{name}` has {bytes} bytes, and {} in the toolchain's library",
                variable.bytes
            ));
        }
        // SAFETY: a variable of so many bytes here and there, each on a multiple of these. The one from which it's read is slean's own or was made for this. Others may read either
        // meanwhile, and get what was there or this.
        let is_set = unsafe {
            let from = std::ptr::with_exposed_provenance_mut::<u8>(from);
            copies(from, variable.at, bytes)
        };
        if !is_set {
            self.waiting.lock().unwrap().insert(name);
        }
        Ok(())
    }

    /// Gives those their values that a library reads and that somebody has set since.
    fn sets_those_that_waited(&self) {
        let waited = std::mem::take(&mut *self.waiting.lock().unwrap());
        for name in waited {
            // (it was asked for before, and had an answer)
            let _ = self.sets(name);
        }
    }
}

/// Whether `p` is in one of the libraries by Lean's names, or in the small one beneath them.
pub(super) fn has(p: usize) -> bool {
    let of_another = !abi::is_own(std::ptr::without_provenance(p));
    of_another && objects::of(p).is_some_and(|object| object.is_a_door())
}

/// Copies a variable of `bytes` bytes as one. Whether it has another value than 0.
///
/// # Safety
/// It's 1, 2, 4 or 8, and `from` and `to` are such variables, on multiples of it.
unsafe fn copies(from: *mut u8, to: *mut u8, bytes: usize) -> bool {
    use std::sync::atomic::{AtomicU8, AtomicU16, AtomicU32, AtomicU64, Ordering::*};
    macro_rules! copy {
        ($of:ty) => {
            // SAFETY: the caller's.
            unsafe {
                let value = <$of>::from_ptr(from.cast()).load(Acquire);
                <$of>::from_ptr(to.cast()).store(value, Release);
                value != 0
            }
        };
    }
    match bytes {
        1 => copy!(AtomicU8),
        2 => copy!(AtomicU16),
        4 => copy!(AtomicU32),
        _ => copy!(AtomicU64),
    }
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
        let is_constant = small
            .variables
            .binary_search_by_key(&&*name, |(name, _)| *name);
        match is_constant {
            Ok(_) => small.sets(&name)?,
            Err(_) if crate::name::initialized_by(&name).is_some() => {}
            Err(_) => drop(function(&name)?),
        }
    }
    Ok(())
}
