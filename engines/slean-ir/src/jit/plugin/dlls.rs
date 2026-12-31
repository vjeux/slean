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
        small.sets_those_that_wait(&constant);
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
    /// Those that a library reads, and whose variables nobody has given a value yet, as far as that says it: constants of a module that nobody has initialized. (A number that's 0 is
    /// asked for again behind each initializer.) One is here before anybody looks for its value, and until it has it.
    waiting: Mutex<BTreeSet<&'static str>>,
}

/// [`constant`], or what a test says in its place.
type Constants<'a> = &'a dyn Fn(&str) -> Result<Option<(usize, usize)>, String>;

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
    fn sets(&self, name: &str, constant: Constants<'_>) -> Result<(), String> {
        let at = self
            .variables
            .binary_search_by_key(&name, |(name, _)| *name);
        let Ok(at) = at else { return Ok(()) };
        let (name, variable) = self.variables[at];
        // (before it's looked for: who sets it after that finds it here behind its initializer)
        self.waiting.lock().unwrap().insert(name);
        let is_set = self.is_set(name, variable, constant);
        // (one that can't be had isn't waited for: the library that names it is refused)
        if !matches!(is_set, Ok(false)) {
            self.waiting.lock().unwrap().remove(name);
        }
        is_set.map(drop)
    }

    /// Whether `variable` has the value of the constant `name` now, as far as that says it.
    fn is_set(
        &self,
        name: &str,
        variable: Variable,
        constant: Constants<'_>,
    ) -> Result<bool, String> {
        let Some((from, bytes)) = constant(name)? else {
            return Ok(false);
        };
        if bytes != variable.bytes {
            return Err(format!(
                "`{name}` has {bytes} bytes, and {} in the toolchain's library",
                variable.bytes
            ));
        }
        // SAFETY: a variable of so many bytes here and there, each on a multiple of these. The one from which it's read is slean's own or was made for this. Others may read either
        // meanwhile, and get what was there or this.
        Ok(unsafe {
            let from = std::ptr::with_exposed_provenance_mut::<u8>(from);
            copies(from, variable.at, bytes)
        })
    }

    /// Gives those their values that a library reads and that somebody has set since. Each thread does it for all of them, behind its own initializer: whoever left some to another one
    /// that's at it would go on before they have their values.
    fn sets_those_that_wait(&self, constant: Constants<'_>) {
        let waiting = self.waiting.lock().unwrap().clone();
        for name in waiting {
            // (what can't be had is said to whoever has asked for it by a library's names, and keeps none of the others from its value)
            let _ = self.sets(name, constant);
        }
    }
}

/// Whether `p` is in one of the libraries by Lean's names, or in the small one beneath them.
pub(super) fn has(p: usize) -> bool {
    // (nobody has most names that are looked for, and all modules are gone through for an address)
    let of_another = p != 0 && !abi::is_own(std::ptr::without_provenance(p));
    of_another && objects::of(p).is_some_and(|object| object.is_a_door())
}

/// Copies a variable of `bytes` bytes as one, if it has another value than 0: whether it has. (0 is what `to` has from the beginning. Written once more it could come after the value that another
/// thread has read since and written there.)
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
                if value != 0 {
                    <$of>::from_ptr(to.cast()).store(value, Release);
                }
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
            Ok(_) => small.sets(&name, &constant)?,
            Err(_) if crate::name::initialized_by(&name).is_some() => {}
            Err(_) => drop(function(&name)?),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Barrier;
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::*};

    /// A small one with a variable of 8 bytes for each of the `names`, which are sorted.
    fn small(names: &[&'static str]) -> (Small, &'static [AtomicU64]) {
        let all: Vec<_> = names.iter().map(|_| AtomicU64::new(0)).collect();
        let all: &'static [AtomicU64] = all.leak();
        let of = |(name, at): (&&'static str, &'static AtomicU64)| {
            let variable = Variable {
                name: std::ptr::null(),
                at: at.as_ptr().cast(),
                bytes: 8,
            };
            (*name, variable)
        };
        let small = Small {
            variables: names.iter().zip(all).map(of).collect(),
            waiting: Mutex::new(BTreeSet::new()),
        };
        (small, all)
    }

    /// spec 015 FR18: a constant that's set by one thread's initializer has its value in the DLL when that returns, though another thread, whose initializer returned before, is still at
    /// it. (That one had taken all that waited, and the second one went on with a null pointer: runtime, Dec 31, 2026.)
    #[test]
    fn each_thread_finds_what_its_initializer_has_set() {
        let (small, there) = small(&["a", "b"]);
        let own: &'static [AtomicU64] = vec![AtomicU64::new(0), AtomicU64::new(0)].leak();
        let place = |name: &str| {
            (
                own[usize::from(name == "b")].as_ptr().expose_provenance(),
                8,
            )
        };
        let is_set = |name: &str| own[usize::from(name == "b")].load(Acquire) != 0;
        let now = |name: &str| Ok(is_set(name).then(|| place(name)));
        for name in ["a", "b"] {
            small.sets(name, &now).unwrap();
        }
        assert_eq!(small.waiting.lock().unwrap().len(), 2);
        own[0].store(7, Release);
        // The first thread stands still where it looks for `a`, until the second one is through with what its own initializer has set.
        let (stands, goes_on) = (Barrier::new(2), Barrier::new(2));
        slean_base::sync::scope(|threads| {
            threads.spawn(|| {
                let first = AtomicUsize::new(0);
                let slowly = |name: &str| {
                    if first.fetch_add(1, Relaxed) == 0 {
                        stands.wait();
                        goes_on.wait();
                    }
                    now(name)
                };
                small.sets_those_that_wait(&slowly);
            });
            stands.wait();
            own[1].store(9, Release);
            small.sets_those_that_wait(&now);
            let got = [&there[0], &there[1]].map(|at| at.load(Acquire));
            goes_on.wait();
            assert_eq!(got, [7, 9]);
        });
        assert!(small.waiting.lock().unwrap().is_empty());
        assert_eq!([&there[0], &there[1]].map(|at| at.load(Acquire)), [7, 9]);
    }

    /// spec 015 FR18: one that's set after it was looked for, and before anybody has it for one that waits, has its value behind that initializer all the same.
    #[test]
    fn a_constant_waits_before_anybody_looks_for_it() {
        let (small, there) = small(&["a"]);
        let own: &'static AtomicU64 = Box::leak(Box::new(AtomicU64::new(0)));
        let there_or_not = |is: bool| Ok(is.then(|| (own.as_ptr().expose_provenance(), 8)));
        let now = |_: &str| there_or_not(own.load(Acquire) != 0);
        let and_then_it_is_set = |_: &str| {
            let answer = there_or_not(false);
            own.store(5, Release);
            small.sets_those_that_wait(&now);
            answer
        };
        small.sets("a", &and_then_it_is_set).unwrap();
        assert_eq!(there[0].load(Acquire), 5);
        assert!(small.waiting.lock().unwrap().is_empty());
        // (a number that's 0 may be one that nobody has set yet)
        own.store(0, Release);
        small.sets("a", &|_| there_or_not(true)).unwrap();
        assert_eq!(small.waiting.lock().unwrap().len(), 1);
        // (and what's read as 0 isn't written: another thread may have written the value by then)
        assert_eq!(there[0].load(Acquire), 5);
        assert!(small.sets("no constant", &now).is_ok());
    }

    /// spec 015 FR18: a constant that can't be had is an error for the library that names it, and nobody waits for it; it keeps no other one from its value.
    #[test]
    fn what_cannot_be_had_stops_no_other() {
        let (small, there) = small(&["a", "b", "c"]);
        let own: &'static AtomicU64 = Box::leak(Box::new(AtomicU64::new(0)));
        let at = own.as_ptr().expose_provenance();
        let refuses = std::sync::atomic::AtomicBool::new(false);
        let has = |name: &str| match name {
            "b" if refuses.load(Acquire) => Err("no such constant".to_string()),
            _ => Ok((own.load(Acquire) != 0).then_some((at, 8))),
        };
        for name in ["a", "b", "c"] {
            small.sets(name, &has).unwrap();
        }
        refuses.store(true, Release);
        own.store(3, Release);
        small.sets_those_that_wait(&has);
        assert_eq!([0, 1, 2].map(|i| there[i].load(Acquire)), [3, 0, 3]);
        assert!(small.waiting.lock().unwrap().is_empty());
        assert!(small.sets("b", &has).is_err());
        assert!(small.sets("c", &|_| Ok(Some((at, 4)))).is_err());
        assert!(small.waiting.lock().unwrap().is_empty());
    }
}
