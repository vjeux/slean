//! spec 015 FR18 on macOS: the libraries by Lean's names that come with the toolchain and have nothing but the names (xtask's `mac_doors.rs` writes them,
//! and says what's in them). `lean` loads them before a user's library that was linked against Lean's, and what that one calls of Lean's
//! leads to what this process has of it.
//!
//! What a library that slean loads names is bound before anybody calls it ([`Door::gives`]): so what can't be had is said there. A function
//! that nobody has asked for by then is looked for when it's called first ([`asks`]): slean never sees a library that C code opens by itself.

use crate::name::initialized_by;
use slean_base::sync::{Mutex, OnceLock};
use std::collections::BTreeMap;
use std::ops::Range;
use std::sync::atomic::{AtomicU8, AtomicU16, AtomicU32, AtomicU64, AtomicUsize, Ordering::*};

/// How many bytes the jump of a function has.
const JUMP: usize = 16;
/// How many bytes a function's place has, and a constant.
const PLACE: usize = 8;
/// The name of what the library says of itself: six numbers.
const HEAD: &str = "slean_door";

/// Whom a door asks.
trait Knows: Send + Sync {
    /// Where the library has `name`, a name in C; 0 where it has none.
    fn at(&self, name: &str) -> usize;
    /// The name of what's `at` bytes behind the library's beginning.
    fn name(&self, at: usize) -> Result<String, String>;
    /// [`super::function`].
    fn function(&self, name: &str) -> Result<usize, String>;
    /// [`super::constant`].
    fn constant(&self, name: &str) -> Result<Option<(usize, usize)>, String>;
    /// The library's file, and those of the others by Lean's names.
    #[cfg(target_vendor = "apple")]
    fn files(&self) -> &[std::path::PathBuf];
}

/// The library that has all names, where it lies in this process.
struct Door {
    knows: Box<dyn Knows>,
    /// Where all of it is.
    all: Range<usize>,
    /// Where the functions' jumps are, one behind the other.
    code: Range<usize>,
    /// Where each of them goes, in the same order.
    places: &'static [AtomicUsize],
    /// The constants.
    constants: &'static [AtomicU64],
    asked_for: Mutex<AskedFor>,
}

/// What somebody has asked for of a library that isn't a function's address alone, by its number there.
#[derive(Default)]
struct AskedFor {
    /// Where each constant's value is, and how many bytes it has.
    constants: BTreeMap<usize, (usize, usize)>,
    /// The names of those constants that nobody has set yet.
    unset: BTreeMap<usize, String>,
    /// Where each module's initializer is.
    initializers: BTreeMap<usize, usize>,
}

/// The door of this process, once somebody needs one: none where the toolchain has none, or why it can't be had.
static DOOR: OnceLock<Result<Option<Door>, String>> = OnceLock::new();

fn door() -> Option<&'static Door> {
    DOOR.get()?.as_ref().ok()?.as_ref()
}

/// Whether `p` is in there.
pub(super) fn has(p: usize) -> bool {
    door().is_some_and(|door| door.all.contains(&p))
}

impl Door {
    /// The library that `knows` tells of. Nobody has called it yet.
    ///
    /// # Safety
    /// It's one that `mac_doors.rs` has written, or is laid out like one, and stays as long as the process.
    unsafe fn of(knows: Box<dyn Knows>) -> Result<Door, String> {
        let head = knows.at(HEAD);
        if head == 0 {
            return Err(format!("it doesn't say what it has (`{HEAD}`)"));
        }
        // SAFETY: the caller's: there are the numbers, the first four of them places in the library's file: their own, the first jump's, the first place's and the
        // first constant's. Then how many functions there are, and how many constants.
        unsafe {
            let its: [usize; 6] = *std::ptr::with_exposed_provenance(head);
            let base = head - its[0];
            let [code, places, constants] = [its[1], its[2], its[3]].map(|at| base + at);
            let (functions, others) = (its[4], its[5]);
            let there = std::ptr::with_exposed_provenance::<u64>;
            let door = Door {
                knows,
                all: base..constants + PLACE * others,
                code: code..code + JUMP * functions,
                places: std::slice::from_raw_parts(there(places).cast(), functions),
                constants: std::slice::from_raw_parts(there(constants).cast(), others),
                asked_for: Mutex::new(AskedFor::default()),
            };
            for place in door.places {
                place.store(asks as *const () as usize, Relaxed);
            }
            Ok(door)
        }
    }

    /// Binds those of `names` that the library has.
    fn gives(&self, names: &[String]) -> Result<(), String> {
        let constants = self.constants.as_ptr().addr();
        let constants = constants..constants + PLACE * self.constants.len();
        for name in names {
            let at = self.knows.at(name);
            if constants.contains(&at) {
                let number = (at - constants.start) / PLACE;
                let mut asked_for = self.asked_for.lock().unwrap();
                if !asked_for.constants.contains_key(&number) {
                    asked_for.unset.insert(number, name.clone());
                }
            } else if self.code.contains(&at) {
                let number = (at - self.code.start) / JUMP;
                let is_bound = self.places[number].load(Relaxed) != asks as *const () as usize;
                if is_bound || self.initializer(number).is_some() {
                    continue;
                }
                let to = self.knows.function(name)?;
                match initialized_by(name) {
                    None => self.places[number].store(to, Release),
                    Some(_) => {
                        let mut asked_for = self.asked_for.lock().unwrap();
                        asked_for.initializers.insert(number, to);
                    }
                }
            }
        }
        self.fills()
    }

    /// Where the module's initializer is whose number this is, if somebody has asked for it.
    fn initializer(&self, number: usize) -> Option<usize> {
        let asked_for = self.asked_for.lock().unwrap();
        asked_for.initializers.get(&number).copied()
    }

    /// Gives each constant that somebody has asked for the value that it has by now.
    fn fills(&self) -> Result<(), String> {
        let unset = self.asked_for.lock().unwrap().unset.clone();
        for (number, name) in unset {
            if let Some(value) = self.knows.constant(&name)? {
                let mut asked_for = self.asked_for.lock().unwrap();
                asked_for.unset.remove(&number);
                asked_for.constants.insert(number, value);
            }
        }
        for (number, (at, bytes)) in &self.asked_for.lock().unwrap().constants {
            // SAFETY: a variable of as many bytes, which stays as long as the process, and has a value or gets it at this moment.
            let value = unsafe {
                let there = std::ptr::with_exposed_provenance_mut::<u8>(*at);
                match bytes {
                    1 => AtomicU8::from_ptr(there).load(Acquire).into(),
                    2 => AtomicU16::from_ptr(there.cast()).load(Acquire).into(),
                    4 => AtomicU32::from_ptr(there.cast()).load(Acquire).into(),
                    _ => AtomicU64::from_ptr(there.cast()).load(Acquire),
                }
            };
            self.constants[*number].store(value, Release);
        }
        Ok(())
    }

    /// Where the function goes whose place is at `place`, that somebody calls for the first time, or that initializes a module; `first` is its
    /// first argument, for whoever it goes to.
    fn answers(&self, place: usize, first: &mut usize) -> Result<usize, String> {
        let number = (place - self.places.as_ptr().addr()) / PLACE;
        let mut it = self.initializer(number);
        if it.is_none() {
            let jump = self.code.start + JUMP * number;
            self.gives(&[self.knows.name(jump - self.all.start)?])?;
            it = self.initializer(number);
        }
        let Some(it) = it else {
            return Ok(self.places[number].load(Acquire));
        };
        // (It sets constants, which code that calls it may read here from then on. So it's called from here each time, and what it says is given on.)
        // SAFETY: the C signature of each one, `lean_object* initialize_M(uint8_t builtin)`.
        *first = unsafe {
            let it: extern "C-unwind" fn(u8) -> usize = std::mem::transmute(it);
            it(*first as u8)
        };
        self.fills()?;
        Ok(itself as *const () as usize)
    }
}

/// `it`.
extern "C" fn itself(it: usize) -> usize {
    it
}

/// What each function's jump leads to until somebody has said where it goes: finds that out, and goes there with all that the function was called with. The jump
/// leaves its place's address in `x16`, or in `r11`.
#[unsafe(naked)]
unsafe extern "C" fn asks() {
    // (what may have arguments, by either processor's C ABI, is put aside meanwhile)
    #[cfg(target_arch = "aarch64")]
    core::arch::naked_asm!(
        "stp x29, x30, [sp, #-224]!",
        "mov x29, sp",
        "stp x0, x1, [sp, #16]",
        "stp x2, x3, [sp, #32]",
        "stp x4, x5, [sp, #48]",
        "stp x6, x7, [sp, #64]",
        "str x8, [sp, #80]",
        "stp q0, q1, [sp, #96]",
        "stp q2, q3, [sp, #128]",
        "stp q4, q5, [sp, #160]",
        "stp q6, q7, [sp, #192]",
        "mov x0, x16",
        "add x1, sp, #16",
        "bl {asked}",
        "mov x16, x0",
        "ldp q6, q7, [sp, #192]",
        "ldp q4, q5, [sp, #160]",
        "ldp q2, q3, [sp, #128]",
        "ldp q0, q1, [sp, #96]",
        "ldr x8, [sp, #80]",
        "ldp x6, x7, [sp, #64]",
        "ldp x4, x5, [sp, #48]",
        "ldp x2, x3, [sp, #32]",
        "ldp x0, x1, [sp, #16]",
        "ldp x29, x30, [sp], #224",
        "br x16",
        asked = sym asked,
    );
    #[cfg(target_arch = "x86_64")]
    core::arch::naked_asm!(
        "push rbp",
        "mov rbp, rsp",
        "sub rsp, 192",
        "mov [rsp], rdi",
        "mov [rsp + 8], rsi",
        "mov [rsp + 16], rdx",
        "mov [rsp + 24], rcx",
        "mov [rsp + 32], r8",
        "mov [rsp + 40], r9",
        // (how many of those below a function with any number of arguments has)
        "mov [rsp + 48], rax",
        "movups [rsp + 64], xmm0",
        "movups [rsp + 80], xmm1",
        "movups [rsp + 96], xmm2",
        "movups [rsp + 112], xmm3",
        "movups [rsp + 128], xmm4",
        "movups [rsp + 144], xmm5",
        "movups [rsp + 160], xmm6",
        "movups [rsp + 176], xmm7",
        "mov rdi, r11",
        "mov rsi, rsp",
        "call {asked}",
        "mov r11, rax",
        "movups xmm7, [rsp + 176]",
        "movups xmm6, [rsp + 160]",
        "movups xmm5, [rsp + 144]",
        "movups xmm4, [rsp + 128]",
        "movups xmm3, [rsp + 112]",
        "movups xmm2, [rsp + 96]",
        "movups xmm1, [rsp + 80]",
        "movups xmm0, [rsp + 64]",
        "mov rax, [rsp + 48]",
        "mov r9, [rsp + 40]",
        "mov r8, [rsp + 32]",
        "mov rcx, [rsp + 24]",
        "mov rdx, [rsp + 16]",
        "mov rsi, [rsp + 8]",
        "mov rdi, [rsp]",
        "leave",
        "jmp r11",
        asked = sym asked,
    );
}

/// [`Door::answers`] of this process's.
extern "C" fn asked(place: usize, first: &mut usize) -> usize {
    let door = door().expect("nobody calls it before");
    // (Who calls knows of no error, as with a name that the system's loader finds nowhere at a first call.)
    let to = door.answers(place, first);
    to.unwrap_or_else(|why| panic!("{why}"))
}

/// Before the library `file` is loaded: the process has the libraries by Lean's names, and what `file` calls by them leads to what it has.
#[cfg(target_vendor = "apple")]
pub(super) fn binds(file: &std::path::Path) -> Result<(), String> {
    let Some(door) = DOOR.get_or_init(load).as_ref().map_err(Clone::clone)? else {
        return Ok(());
    };
    // Whoever looks for a name everywhere finds it there now: a library that official Lean has linked says of most names not whose they are. (Before, `DOOR` says what it is; and
    // to load one that's loaded takes the loader a look.)
    for file in door.knows.files() {
        crate::abi::load_names(file)?;
    }
    let names = crate::jit::shim::undefined_symbols(file);
    // (of what is no library nothing: its load refuses it in its own words)
    door.gives(&names.unwrap_or_default())
}

/// Loads the toolchain's, for this alone. (A program of a user's has none: its library of Lean's has all that's in this process of it.)
#[cfg(target_vendor = "apple")]
fn load() -> Result<Option<Door>, String> {
    use crate::jit::shim::LEANS_LIBRARIES;
    let own = slean_base::toolchain::Toolchain::own();
    let dir = own.map(|own| own.root().join(super::DOORS));
    let Some(dir) = dir.filter(|dir| dir.is_dir()) else {
        return Ok(None);
    };
    // (called otherwise than the libraries that they are: whoever has `DYLD_LIBRARY_PATH` set would be given others)
    let of = |n: &str| {
        dir.join(format!("to_{n}"))
            .with_extension(std::env::consts::DLL_EXTENSION)
    };
    let files = LEANS_LIBRARIES.map(of);
    let held = slean_os::objects::load_unseen(&files[0])?;
    let file = files[0].display().to_string();
    // SAFETY: the toolchain's own, held for good.
    let door = unsafe { Door::of(Box::new(All { held, files })) };
    door.map(Some).map_err(|e| format!("{file}: {e}"))
}

/// The toolchain's libraries by Lean's names; the first of them has all names.
#[cfg(target_vendor = "apple")]
struct All {
    held: slean_os::objects::Held,
    files: [std::path::PathBuf; 5],
}

#[cfg(target_vendor = "apple")]
impl Knows for All {
    fn at(&self, name: &str) -> usize {
        let name = std::ffi::CString::new(name).unwrap_or_default();
        self.held.symbol(&name).expose_provenance()
    }

    fn name(&self, at: usize) -> Result<String, String> {
        crate::jit::shim::name_at(&self.files[0], at)
    }

    fn function(&self, name: &str) -> Result<usize, String> {
        super::function(name)
    }

    fn constant(&self, name: &str) -> Result<Option<(usize, usize)>, String> {
        super::constant(name)
    }

    fn files(&self) -> &[std::path::PathBuf] {
        &self.files
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A library as `mac_doors.rs` lays one out, but that nobody runs the code in it: its functions, its constants, and how far behind its beginning
    /// each part is.
    const FUNCTIONS: [&str; 4] = ["initialize_M", "l_M_late", "l_M_many", "l_M_none"];
    const CONSTANTS: [&str; 3] = ["l_M_big", "l_M_byte", "l_M_set"];
    const HEAD_AT: usize = 0x40;
    const CODE_AT: usize = 0x100;
    const PLACES_AT: usize = CODE_AT + JUMP * FUNCTIONS.len();
    const CONSTANTS_AT: usize = PLACES_AT + PLACE * FUNCTIONS.len();
    /// How many bytes it has.
    const LEN: usize = CONSTANTS_AT + PLACE * CONSTANTS.len();

    /// What the constants are in the process, a big one and one of a byte, with something else behind it; and one that `initialize_M` sets.
    static BIG: AtomicU64 = AtomicU64::new(0x1234_5678_9abc_def0);
    static BYTE: [AtomicU8; 2] = [AtomicU8::new(0xab), AtomicU8::new(0xff)];
    static SET: AtomicU64 = AtomicU64::new(0);
    /// What the process was asked for.
    static ASKED: Mutex<Vec<String>> = Mutex::new(Vec::new());

    fn asked_for() -> String {
        std::mem::take(&mut *ASKED.lock().unwrap()).join(" ")
    }

    extern "C" fn initialize(builtin: u8) -> usize {
        SET.fetch_add(42, Relaxed);
        usize::from(builtin) + 7
    }

    /// What it was called with, in order: more of either kind than there are registers for.
    #[rustfmt::skip]
    #[allow(clippy::too_many_arguments, reason = "those that lie on the stack, too")]
    extern "C" fn many(
        a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: u64, j: u64,
        k: f64, l: f64, m: f64, n: f64, o: f64, p: f64, q: f64, r: f64, s: f64, t: f64,
    ) -> u64 {
        let others = [k, l, m, n, o, p, q, r, s, t].map(|n| n as u64);
        let all = [a, b, c, d, e, f, g, h, i, j].into_iter().chain(others);
        all.fold(0, |all, n| all * 7 + n)
    }

    /// Where the library lies.
    struct Known(usize);

    impl Knows for Known {
        fn at(&self, name: &str) -> usize {
            let of = |names: &[&str]| names.iter().position(|n| *n == name);
            match (of(&FUNCTIONS), of(&CONSTANTS)) {
                (Some(i), _) => self.0 + CODE_AT + JUMP * i,
                (_, Some(i)) => self.0 + CONSTANTS_AT + PLACE * i,
                _ if name == HEAD => self.0 + HEAD_AT,
                _ => 0,
            }
        }

        fn name(&self, at: usize) -> Result<String, String> {
            Ok(FUNCTIONS[(at - CODE_AT) / JUMP].into())
        }

        fn function(&self, name: &str) -> Result<usize, String> {
            ASKED.lock().unwrap().push(name.into());
            match name {
                "initialize_M" => Ok(initialize as *const () as usize),
                "l_M_none" => Err("nobody has it".into()),
                _ => Ok(many as *const () as usize),
            }
        }

        fn constant(&self, name: &str) -> Result<Option<(usize, usize)>, String> {
            ASKED.lock().unwrap().push(name.into());
            let (at, bytes): (*const (), _) = match name {
                "l_M_big" => ((&raw const BIG).cast(), 8),
                "l_M_byte" => ((&raw const BYTE).cast(), 1),
                _ if SET.load(Relaxed) == 0 => return Ok(None),
                _ => ((&raw const SET).cast(), 8),
            };
            Ok(Some((at.expose_provenance(), bytes)))
        }

        #[cfg(target_vendor = "apple")]
        fn files(&self) -> &[std::path::PathBuf] {
            &[]
        }
    }

    /// The place that [`jumps`] goes by.
    static GOES_BY: AtomicUsize = AtomicUsize::new(0);

    /// What a function's jump does.
    #[unsafe(naked)]
    unsafe extern "C" fn jumps() {
        #[cfg(all(target_arch = "aarch64", target_vendor = "apple"))]
        core::arch::naked_asm!(
            "adrp x16, {by}@PAGE",
            "ldr x16, [x16, {by}@PAGEOFF]",
            "ldr x17, [x16]",
            "br x17",
            by = sym GOES_BY,
        );
        #[cfg(all(target_arch = "aarch64", not(target_vendor = "apple")))]
        core::arch::naked_asm!(
            "adrp x16, {by}",
            "ldr x16, [x16, :lo12:{by}]",
            "ldr x17, [x16]",
            "br x17",
            by = sym GOES_BY,
        );
        #[cfg(target_arch = "x86_64")]
        core::arch::naked_asm!("mov r11, [rip + {by}]", "jmp [r11]", by = sym GOES_BY);
    }

    /// Calls the function `name` as a library does, with the numbers from 1 to 20.
    fn calls(door: &Door, name: &str) -> u64 {
        let number = FUNCTIONS.iter().position(|n| *n == name).unwrap();
        GOES_BY.store(
            (&raw const door.places[number]).expose_provenance(),
            Relaxed,
        );
        // SAFETY: it goes to `many`.
        #[rustfmt::skip]
        let it: extern "C" fn(
            u64, u64, u64, u64, u64, u64, u64, u64, u64, u64,
            f64, f64, f64, f64, f64, f64, f64, f64, f64, f64,
        ) -> u64 = unsafe { std::mem::transmute(jumps as *const ()) };
        it(
            1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11., 12., 13., 14., 15., 16., 17., 18., 19., 20.,
        )
    }

    /// spec 015 FR18: what a library names is bound before anybody calls it, and what can't be had is an error then; a constant has the value that it has in the
    /// process, also one that's set later by a module's initializer. A function that nobody asked for is found when it's called first, and gets
    /// each argument that it was called with.
    #[test]
    fn a_door_leads_to_what_the_process_has() {
        let memory: &mut [u128] = Box::leak(vec![0; LEN.div_ceil(16)].into());
        let base = memory.as_mut_ptr().expose_provenance();
        let head = [
            HEAD_AT,
            CODE_AT,
            PLACES_AT,
            CONSTANTS_AT,
            FUNCTIONS.len(),
            CONSTANTS.len(),
        ];
        // SAFETY: within the memory, which nobody else has.
        unsafe { std::ptr::with_exposed_provenance_mut::<[usize; 6]>(base + HEAD_AT).write(head) };
        // SAFETY: laid out so.
        let it = DOOR.get_or_init(|| unsafe { Door::of(Box::new(Known(base))) }.map(Some));
        let door = it.as_ref().unwrap().as_ref().unwrap();
        assert!(has(base) && has(base + LEN - 1) && !has(base - 1) && !has(base + LEN));
        // (what a library gets there by a name of Lean's is Lean's)
        let is_leans = |at: usize| crate::abi::is_leans(std::ptr::with_exposed_provenance(at));
        assert!(is_leans(base + CODE_AT) && !is_leans(base - 1));
        let gives =
            |names: &[&str]| door.gives(&names.iter().map(ToString::to_string).collect::<Vec<_>>());
        let constants = || [0, 1, 2].map(|i| door.constants[i].load(Relaxed));

        // (`malloc` isn't Lean's: whoever has it has it)
        gives(&["l_M_many", "l_M_byte", "malloc", "l_M_big"]).unwrap();
        assert_eq!(asked_for(), "l_M_many l_M_big l_M_byte");
        assert_eq!(constants(), [0x1234_5678_9abc_def0, 0xab, 0]);
        // (another library: what's bound isn't asked for again)
        gives(&["l_M_many", "l_M_big", "initialize_M", "l_M_set"]).unwrap();
        assert_eq!(asked_for(), "initialize_M l_M_set");
        assert_eq!(gives(&["l_M_none"]).unwrap_err(), "nobody has it");
        assert_eq!(asked_for(), "l_M_none");

        #[rustfmt::skip]
        let all = many(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11., 12., 13., 14., 15., 16., 17., 18., 19., 20.);
        assert_eq!(calls(door, "l_M_many"), all);
        assert_eq!(asked_for(), "");
        assert_eq!(calls(door, "l_M_late"), all);
        assert_eq!(asked_for(), "l_M_late l_M_set");
        assert_eq!(calls(door, "l_M_late"), all);
        assert_eq!(asked_for(), "");

        GOES_BY.store((&raw const door.places[0]).expose_provenance(), Relaxed);
        // SAFETY: it goes to `initialize`.
        let initializes: extern "C" fn(u8) -> usize =
            unsafe { std::mem::transmute(jumps as *const ()) };
        assert_eq!((initializes(1), constants()[2]), (8, 42));
        assert_eq!((initializes(0), constants()[2]), (7, 84));
        assert_eq!(asked_for(), "l_M_set");
    }
}
