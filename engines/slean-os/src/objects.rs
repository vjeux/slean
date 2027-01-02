//! The objects that the loader has in this process: its program, the libraries that one is linked with, and what was
//! loaded since. What each is, where it lies and what it defines is asked of the loader and read where it is loaded,
//! never of the file it came from: that may be renamed, replaced or gone, and its path can hold any byte.

#[cfg(not(target_vendor = "apple"))]
use core::ffi::c_char;
#[cfg(target_os = "linux")]
use core::ffi::c_int;
use core::ffi::{CStr, c_void};
use core::ops::Range;
#[cfg(not(target_os = "linux"))]
use core::sync::atomic::{AtomicBool, AtomicU64};
use core::sync::atomic::{
    AtomicPtr,
    Ordering::{AcqRel, Acquire},
};
use std::ffi::CString;
use std::path::PathBuf;

#[cfg(any(target_vendor = "apple", test))]
mod trie;

/// An object that the loader has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Object {
    /// Where it is loaded.
    pub base: usize,
    /// The loader's name for it: the path it was loaded from, as that was given. Empty for the program on Linux.
    pub name: CString,
    /// Where each of its parts lies.
    pub parts: Vec<Range<usize>>,
    /// Those of them that hold code.
    pub code: Vec<Range<usize>>,
}

impl Object {
    /// Whether the address `p` is one of the object's.
    pub fn has(&self, p: usize) -> bool {
        self.parts.iter().any(|part| part.contains(&p))
    }

    /// The path it was loaded from, as that was given.
    pub fn path(&self) -> PathBuf {
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt as _;
            std::ffi::OsStr::from_bytes(self.name.to_bytes()).into()
        }
        #[cfg(windows)]
        PathBuf::from(&*self.name.to_string_lossy())
    }

    /// The object, held: it stays loaded until this is dropped. `None` when it is not loaded any more.
    pub fn hold(&self) -> Option<Held> {
        open_again(self)
    }

    /// The names of what its code has from others, one after the other, each ended by a NUL, as the C compiler writes them. `None` where it isn't loaded any more, or doesn't say that.
    pub(crate) fn asks_for(&self) -> Option<Vec<u8>> {
        let _held = self.hold()?;
        // SAFETY: the object is held.
        #[cfg(target_os = "linux")]
        return unsafe { elf::dynamic_of(self.base)?.asks_for() };
        // SAFETY: as above.
        #[cfg(target_vendor = "apple")]
        return unsafe { macho::asks_for(self.base) };
        // SAFETY: as above.
        #[cfg(windows)]
        return unsafe { pe::asks_for(self.base) };
    }

    /// Whether it came with the system, by where its file is, or would be (on macOS most of these have none). On Linux nobody can tell such a library from another one: no.
    pub(crate) fn came_with_the_system(&self) -> bool {
        #[cfg(target_os = "linux")]
        return false;
        #[cfg(target_vendor = "apple")]
        return [&b"/usr/lib/"[..], b"/System/"]
            .iter()
            .any(|dir| self.name.to_bytes().starts_with(dir));
        #[cfg(windows)]
        return is_the_system_s(self.base);
    }

    /// Whether it's one of slean's own libraries for Windows that have none of its code, but lead to it ([`DOORS`]). No name is looked for in these.
    #[cfg(windows)]
    pub fn is_a_door(&self) -> bool {
        let path = self.path();
        path.file_name()
            .is_some_and(|name| pe::is_a_door(name, self.base as *mut c_void))
    }
}

/// spec 035 FR10: what slean's own libraries for Windows are called that have none of its code, but lead to it: the six by the names of official Lean's, and what's beneath them in
/// `lean.exe`. (`xtask`'s `win_dll` makes them. In a user's program slean's own code has the name of the last.)
pub const DOORS: [&str; 7] = [
    "libleanshared.dll",
    "libleanshared_1.dll",
    "libleanshared_2.dll",
    "libleanshared_3.dll",
    "libInit_shared.dll",
    "libLake_shared.dll",
    "libslean_shared.dll",
];

/// The name of the number `number` in the table of exports of the DLL at `base`, which has them sorted.
///
/// # Safety
/// A DLL is loaded there, for good, and has so many names.
#[cfg(windows)]
pub unsafe fn exported_name(base: *const c_void, number: usize) -> &'static CStr {
    // SAFETY: the caller's.
    unsafe { pe::exported_name(base, number) }
}

/// An object that is not unloaded meanwhile.
pub struct Held(*mut c_void);

// SAFETY: a handle of the loader's, which any thread may use and close.
unsafe impl Send for Held {}
// SAFETY: as `Send`'s: what's asked by it, any number of threads may ask at once.
unsafe impl Sync for Held {}

/// Where a name leads that an object's code uses ([`Held::bound`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Leads {
    /// Here: the loader has written it.
    To(usize),
    /// To what the loader finds when the function is called first.
    AtFirstCall,
    /// Nothing says it.
    Unsaid,
}

impl Held {
    /// Where the object, or one that it needs, defines `name`. Null when none does.
    pub fn symbol(&self, name: &CStr) -> *mut c_void {
        // SAFETY: a handle that is still open, and a NUL-terminated name.
        unsafe { find_in(self.0, name) }
    }
}

impl Held {
    /// The object stays as long as the process.
    pub fn for_good(self) {
        core::mem::forget(self);
    }
}

impl Drop for Held {
    fn drop(&mut self) {
        // SAFETY: the handle that `hold` opened, closed once.
        unsafe { close(self.0) }
    }
}

/// How often the loader has loaded something and unloaded something, in this process. Who asks for this first, and for the [`objects`] then, has none that's gone and lacks none
/// that's there for as long as this is the same.
pub fn changes() -> (u64, u64) {
    changes_so_far()
}

/// What [`Object::asks_for`] says of the library in the file `path` once it's loaded, which it isn't for this. `None` where the file can't be read, or says nothing of that.
pub(crate) fn names_in(path: &std::path::Path) -> Option<Vec<u8>> {
    #[cfg(target_os = "linux")]
    use elf as its;
    #[cfg(target_vendor = "apple")]
    use macho as its;
    #[cfg(windows)]
    use pe as its;
    its::names_in(path)
}

/// Where each of them is.
pub(crate) fn bases() -> std::collections::HashSet<usize> {
    #[cfg(target_os = "linux")]
    {
        let mut out = std::collections::HashSet::new();
        elf::each::<()>(|info| {
            out.insert(info.dlpi_addr as usize);
            None
        });
        out
    }
    #[cfg(not(target_os = "linux"))]
    all().iter().map(|o| o.base).collect()
}

/// What's in the process besides slean's own, the one with this code, what that needs, and what the system has in each. In a program that a user has compiled, which has slean's library as one of its own, that's the
/// program and what it's linked with besides; and in any what somebody has put into it as it was started, `LD_PRELOAD`'s and `DYLD_INSERT_LIBRARIES`', and what these need. (None of the latter on Windows: whatever is
/// put into a process there has asked for exceptions before slean does, and slean is asked before those who were there.)
pub(crate) fn beside_sleans() -> Vec<Object> {
    let here = beside_sleans as *const () as usize;
    let all = all();
    #[cfg(target_os = "linux")]
    let belongs = came_with_this(&all);
    #[cfg(target_vendor = "apple")]
    let belongs: Vec<bool> = all.iter().map(Object::came_with_the_system).collect();
    #[cfg(windows)]
    let belongs: Vec<bool> = {
        let says: Vec<Says> = all.iter().map(pe::says).collect();
        let [the_program_s, sleans] =
            [Some(0), all.iter().position(|o| o.has(here))].map(|of| needed_by(of, &says));
        let is_others = |(i, o): (usize, &Object)| {
            (i == 0 || the_program_s[i])
                && !(sleans[i] || o.came_with_the_system() || o.is_a_door())
        };
        all.iter().enumerate().map(|o| !is_others(o)).collect()
    };
    let others = all.into_iter().zip(belongs);
    let others = others.filter(|(o, belongs)| !belongs && !o.has(here));
    others.map(|(o, _)| o).collect()
}

/// All of them, in the loader's order: the program first.
pub fn objects() -> Vec<Object> {
    all()
}

/// Where the object that the loader has of the file `path` is loaded: of that name, or the same file under another. `None` when
/// it has none.
pub fn loaded_from(path: &CStr) -> Option<usize> {
    base_of(&open_named(path)?)
}

/// Whether the function at `p` is code of the object that this code is in: not a user's library's, the system's, or what
/// was compiled at run time.
#[inline]
pub fn is_own_code(p: usize) -> bool {
    static CODE: Kept<Vec<Range<usize>>> = Kept::new();
    let read = || own().map(|o| o.code).unwrap_or_default();
    CODE.get(read).iter().any(|part| part.contains(&p))
}

/// Whether the code at `p` is a library's that came with Windows, whenever it was loaded. For an exception's handler: it takes no memory.
#[cfg(windows)]
pub fn is_the_system_s(p: usize) -> bool {
    pe::is_the_system_s(p)
}

/// What is found out once and stays. Nobody waits for anybody: of two that ask at once both find it out, and one answer is kept.
pub(crate) struct Kept<T>(AtomicPtr<T>);

impl<T: Send + Sync> Kept<T> {
    pub(crate) const fn new() -> Kept<T> {
        Kept(AtomicPtr::new(core::ptr::null_mut()))
    }

    /// What was found, if somebody has.
    pub(crate) fn there(&'static self) -> Option<&'static T> {
        // SAFETY: a box's, given away below and never freed.
        unsafe { self.0.load(Acquire).as_ref() }
    }

    pub(crate) fn get(&'static self, find: impl FnOnce() -> T) -> &'static T {
        if let Some(kept) = self.there() {
            return kept;
        }
        let mine = Box::into_raw(Box::new(find()));
        let nothing = core::ptr::null_mut();
        let first = match self.0.compare_exchange(nothing, mine, AcqRel, Acquire) {
            Ok(_) => mine,
            Err(first) => {
                // SAFETY: the box made above, which nobody else has.
                drop(unsafe { Box::from_raw(mine) });
                first
            }
        };
        // SAFETY: as above.
        unsafe { &*first }
    }
}

/// The object that this code is in.
pub fn own() -> Option<Object> {
    of(own as *const () as usize)
}

/// The one that has the address `p`. Its file knows that as `p - base`: what `addr2line -e FILE` takes, and what the file's own table of symbols says.
/// (`base` is 0 for a program that lies where its file says, as those of slean's releases do, spec 004 FR22.)
pub fn of(p: usize) -> Option<Object> {
    objects().into_iter().find(|o| o.has(p))
}

/// Where the process has `name`, looked for as the loader does: in the program, in what that is linked with, and in what
/// was loaded for everybody since, the first one's. Null when there is none.
pub fn symbol(name: &CStr) -> *mut c_void {
    // SAFETY: a NUL-terminated name.
    unsafe { first(name) }
}

/// Where the object that this code is in defines `name` itself, whatever others have by it. Null where it doesn't.
pub fn symbol_of_own(name: &CStr) -> *mut c_void {
    let none = core::ptr::null_mut();
    #[cfg(windows)]
    return pe::of_own(name).unwrap_or(none);
    #[cfg(unix)]
    {
        static OWN: Kept<Option<Object>> = Kept::new();
        let Some(own) = OWN.get(own) else { return none };
        if let Some(table) = Table::own() {
            let at = table.find(name.to_bytes());
            return at.map_or(none, core::ptr::with_exposed_provenance_mut);
        }
        // (it's never unloaded; and the look-up goes on in what it's linked with)
        let p = own.hold().map_or(none, |held| held.symbol(name));
        if own.has(p.addr()) { p } else { none }
    }
}

#[cfg(unix)]
unsafe fn find_in(handle: *mut c_void, name: &CStr) -> *mut c_void {
    // SAFETY: an open handle (the caller's) and a NUL-terminated name.
    unsafe { libc::dlsym(handle, name.as_ptr()) }
}

#[cfg(unix)]
unsafe fn close(handle: *mut c_void) {
    // SAFETY: a handle of the caller's, which gives it up.
    unsafe { libc::dlclose(handle) };
}

#[cfg(unix)]
unsafe fn first(name: &CStr) -> *mut c_void {
    // SAFETY: the loader's own handle and a NUL-terminated name.
    unsafe { libc::dlsym(libc::RTLD_DEFAULT, name.as_ptr()) }
}

/// The object, held, if it is loaded: the loader knows it by the name it has given it, whatever is there by now.
#[cfg(unix)]
fn open_again(object: &Object) -> Option<Held> {
    let held = open_named(&object.name)?;
    is_at(&held, object).then_some(held)
}

/// Whether `held`, which was opened by the name of `object`, is that one: another one may have the name by now.
#[cfg(target_os = "linux")]
fn is_at(held: &Held, object: &Object) -> bool {
    base_of(held) == Some(object.base)
}

/// (dyld has one image of a name. So it's that one if what's at its place now has this name. To ask what a handle is of takes a look at all of them: [`base_of`].)
#[cfg(target_vendor = "apple")]
fn is_at(_: &Held, object: &Object) -> bool {
    // SAFETY: a question about an address, and a plain C struct that it fills in: where the image of that address begins, and its name, which ends with a NUL.
    unsafe {
        let mut info: libc::Dl_info = core::mem::zeroed();
        let at = core::ptr::with_exposed_provenance(object.base);
        let is_there = libc::dladdr(at, &mut info) != 0 && info.dli_fbase.addr() == object.base;
        is_there && !info.dli_fname.is_null() && *CStr::from_ptr(info.dli_fname) == *object.name
    }
}

/// The loaded object that the loader knows by the name `name`, or that is of that file; the program for the empty one.
#[cfg(unix)]
fn open_named(name: &CStr) -> Option<Held> {
    let name = match name.is_empty() {
        true => core::ptr::null(),
        false => name.as_ptr(),
    };
    // SAFETY: a NUL-terminated name; nothing is loaded.
    let handle = unsafe { libc::dlopen(name, libc::RTLD_LAZY | libc::RTLD_NOLOAD) };
    if handle.is_null() {
        // (or the next one to ask would be told of this failure)
        last_error();
        return None;
    }
    Some(Held(handle))
}

/// Where the object of an open handle is loaded.
#[cfg(target_os = "linux")]
fn base_of(held: &Held) -> Option<usize> {
    #[repr(C)]
    struct LinkMap {
        addr: usize,
        name: *const c_char,
        dynamic: *const c_void,
        next: *const c_void,
        previous: *const c_void,
    }
    let mut map: *const LinkMap = core::ptr::null();
    // SAFETY: an open handle; the loader writes the address of its own description, which lives as long.
    unsafe {
        let got = libc::dlinfo(held.0, libc::RTLD_DI_LINKMAP, (&raw mut map).cast());
        (got == 0 && !map.is_null()).then(|| (*map).addr)
    }
}

#[cfg(target_vendor = "apple")]
fn base_of(held: &Held) -> Option<usize> {
    // (dyld has one handle for an image, however often it's opened. Most often it's one of those that were loaded last: a user's library)
    let same = |o: &Object| open_named(&o.name).is_some_and(|other| other.0 == held.0);
    all().into_iter().rev().find(same).map(|o| o.base)
}

#[cfg(target_os = "linux")]
mod elf {
    //! What an ELF object says of itself, where it is loaded.

    use super::*;

    /// `f` of each object that the loader has, until one gives something.
    pub(super) fn each<T>(mut f: impl FnMut(&libc::dl_phdr_info) -> Option<T>) -> Option<T> {
        type Call<'a, T> = (
            &'a mut dyn FnMut(&libc::dl_phdr_info) -> Option<T>,
            Option<T>,
        );
        unsafe extern "C" fn call<T>(
            info: *mut libc::dl_phdr_info,
            _: usize,
            data: *mut c_void,
        ) -> c_int {
            // SAFETY: the loader's description of an object, valid during the call, and the `Call` below.
            unsafe {
                let (f, out) = &mut *(data as *mut Call<'_, T>);
                *out = f(&*info);
                c_int::from(out.is_some())
            }
        }
        let mut data: Call<'_, T> = (&mut f, None);
        // SAFETY: `call` has the callback's signature, and `data` outlives the call.
        unsafe { libc::dl_iterate_phdr(Some(call::<T>), (&raw mut data).cast()) };
        data.1
    }

    pub(super) fn headers(info: &libc::dl_phdr_info) -> &[libc::Elf64_Phdr] {
        // SAFETY: the loader's own table of the object's program headers.
        unsafe { core::slice::from_raw_parts(info.dlpi_phdr, info.dlpi_phnum.into()) }
    }

    /// The parts of the object that hold notes.
    pub(super) fn notes(info: &libc::dl_phdr_info) -> Vec<&[u8]> {
        let is = |p: &&libc::Elf64_Phdr| p.p_type == libc::PT_NOTE;
        let part = |p: &libc::Elf64_Phdr| {
            let at = info.dlpi_addr as usize + p.p_vaddr as usize;
            // SAFETY: a part of the loaded object, which its program headers name.
            unsafe { core::slice::from_raw_parts(at as *const u8, p.p_memsz as usize) }
        };
        headers(info).iter().filter(is).map(part).collect()
    }

    /// A note of whoever `name` says, of the kind `kind`.
    pub(super) struct Note<'a> {
        pub name: &'a [u8],
        pub kind: u32,
        pub text: &'a [u8],
    }

    /// The notes in these bytes, up to the first that isn't whole.
    pub(super) struct Notes<'a>(pub &'a [u8]);

    impl<'a> Iterator for Notes<'a> {
        type Item = Note<'a>;

        fn next(&mut self) -> Option<Note<'a>> {
            let word = |i: usize| {
                let bytes = self.0.get(4 * i..4 * i + 4)?;
                Some(u32::from_ne_bytes(bytes.try_into().ok()?))
            };
            let (name, text, kind) = (word(0)? as usize, word(1)? as usize, word(2)?);
            let (from, to) = (12, 12 + name.next_multiple_of(4));
            let note = Note {
                name: self.0.get(from..from + name)?,
                kind,
                text: self.0.get(to..to + text)?,
            };
            let end = to + text.next_multiple_of(4);
            self.0 = self.0.get(end..).unwrap_or_default();
            Some(note)
        }
    }

    /// The object's dynamic section and what it says, as addresses in the process.
    #[derive(Clone, Copy)]
    pub(super) struct Dynamic {
        base: usize,
        entries: *const [u64; 2],
        strings: *const c_char,
        symbols: *const libc::Elf64_Sym,
        gnu_hash: *const u32,
        /// Its two tables of what the loader writes into it: where each is, and its size in bytes.
        relocations: [(*const libc::Elf64_Rela, usize); 2],
        /// What the loader has made read-only once it had written there: whole pages.
        read_only: (usize, usize),
    }

    /// A place of an object's into which the loader writes what a symbol leads to.
    struct Reference {
        symbol: u32,
        kind: u32,
        place: usize,
        addend: usize,
    }

    const NEEDED: u64 = 1;
    const PLTRELSZ: u64 = 2;
    const STRTAB: u64 = 5;
    const STRSZ: u64 = 10;
    const SYMTAB: u64 = 6;
    const RELA: u64 = 7;
    const RELASZ: u64 = 8;
    const SONAME: u64 = 14;
    const JMPREL: u64 = 23;
    const GNU_HASH: u64 = 0x6fff_fef5;

    impl Dynamic {
        pub(super) fn of(info: &libc::dl_phdr_info) -> Option<Dynamic> {
            let base = info.dlpi_addr as usize;
            let part = headers(info)
                .iter()
                .find(|p| p.p_type == libc::PT_DYNAMIC)?;
            let whole = |at: usize| at & !(crate::page_size() - 1);
            let mut headers = headers(info).iter();
            let read_only = headers.find(|p| p.p_type == libc::PT_GNU_RELRO);
            let read_only = read_only.map_or((0, 0), |p| {
                let at = base + p.p_vaddr as usize;
                (whole(at), whole(at + p.p_memsz as usize))
            });
            // SAFETY: the dynamic section of a loaded object, which ends with a pair of tag 0.
            let dynamic =
                unsafe { Dynamic::at(base, (base + part.p_vaddr as usize) as *const [u64; 2]) };
            dynamic.map(|d| Dynamic { read_only, ..d })
        }

        /// # Safety
        /// `entries` is the dynamic section of the object loaded at `base`.
        unsafe fn at(base: usize, entries: *const [u64; 2]) -> Option<Dynamic> {
            let value = |tag| {
                // SAFETY: as below.
                let mut entries = unsafe { Dynamic::entries_at(entries) };
                entries.find(|e| e[0] == tag).map(|e| e[1] as usize)
            };
            // (glibc has put addresses there; another loader leaves them as the file has them)
            let at = |tag| value(tag).map(|v| if v < base { v + base } else { v });
            let table = |at: Option<usize>, size| {
                let table = at.zip(value(size));
                table.map_or((core::ptr::null(), 0), |(at, size)| (at as *const _, size))
            };
            Some(Dynamic {
                base,
                entries,
                strings: at(STRTAB)? as *const c_char,
                symbols: at(SYMTAB)? as *const libc::Elf64_Sym,
                gnu_hash: at(GNU_HASH).unwrap_or(0) as *const u32,
                relocations: [table(at(RELA), RELASZ), table(at(JMPREL), PLTRELSZ)],
                read_only: (0, 0),
            })
        }

        /// As [`names_in`] says it of a file.
        ///
        /// # Safety
        /// The object is held.
        pub(super) unsafe fn asks_for(&self) -> Option<Vec<u8>> {
            // SAFETY: the object is held.
            let says = |tag| unsafe { Dynamic::entries_at(self.entries) }.find(|e| e[0] == tag);
            let has = |at: u64, long: u64| {
                let at = at as usize;
                // (as in `at`)
                let at = if at < self.base { at + self.base } else { at };
                // SAFETY: one of the object's own tables, as long as it says.
                Some(unsafe { core::slice::from_raw_parts(at as *const u8, long as usize) })
            };
            asked(|tag| Some(says(tag)?[1]), has)
        }

        /// # Safety
        /// `entries` is the dynamic section of a loaded object.
        unsafe fn entries_at(entries: *const [u64; 2]) -> impl Iterator<Item = [u64; 2]> {
            // SAFETY: up to the pair of tag 0 that ends it.
            (0..)
                .map(move |i| unsafe { *entries.add(i) })
                .take_while(|e| e[0] != 0)
        }

        /// # Safety
        /// The object is still loaded.
        unsafe fn string<'a>(self, at: usize) -> &'a CStr {
            // SAFETY: a place in the object's string table.
            unsafe { CStr::from_ptr(self.strings.add(at)) }
        }

        /// The names of the libraries that it needs, and its own.
        ///
        /// # Safety
        /// The object is still loaded.
        pub(super) unsafe fn needs_and_name(self) -> (Vec<CString>, Option<CString>) {
            let of = |tag| {
                // SAFETY: the object is loaded (the caller's contract).
                unsafe { Dynamic::entries_at(self.entries) }
                    .filter(move |e| e[0] == tag)
                    .map(|e| unsafe { self.string(e[1] as usize) }.to_owned())
            };
            (of(NEEDED).collect(), of(SONAME).next())
        }

        /// The head of the GNU hash table: how many buckets there are, the first symbol in them, and how many words
        /// the filter has and the second shift; then the filter, the buckets and the chains.
        ///
        /// # Safety
        /// The object is still loaded.
        unsafe fn gnu(self) -> Option<Gnu> {
            // SAFETY: the table's four numbers, and where each part of it follows the one before.
            unsafe {
                let h = (!self.gnu_hash.is_null()).then_some(self.gnu_hash)?;
                let (buckets, first, words, shift) = (*h, *h.add(1), *h.add(2), *h.add(3));
                let filter = h.add(4).cast::<u64>();
                let table = filter.add(words as usize).cast::<u32>();
                (buckets != 0 && words != 0).then(|| Gnu {
                    buckets,
                    first,
                    words,
                    shift,
                    filter,
                    table,
                    chains: table.add(buckets as usize),
                })
            }
        }

        /// Where it defines `name`; the outer `None` when it has no GNU hash table to ask.
        ///
        /// # Safety
        /// The object is still loaded.
        pub(super) unsafe fn find(self, name: &[u8]) -> Option<Option<usize>> {
            let hash = gnu_hash(BEGINS, name);
            // SAFETY: the table's parts by the numbers in its head, and the symbols that its chains stand for.
            unsafe {
                let t = self.gnu()?;
                let word = t
                    .filter
                    .add(word_of(hash, t.words as usize))
                    .read_unaligned();
                if !passes(word, hash, t.shift) {
                    return Some(None);
                }
                let mut i = *t.table.add((hash % t.buckets) as usize);
                if i < t.first {
                    return Some(None);
                }
                loop {
                    let h = *t.chains.add((i - t.first) as usize);
                    if h | 1 == hash | 1 {
                        let s = &*self.symbols.add(i as usize);
                        if s.st_shndx != 0 && self.string(s.st_name as usize).to_bytes() == name {
                            return Some(Some(self.base + s.st_value as usize));
                        }
                    }
                    if h & 1 != 0 {
                        return Some(None);
                    }
                    i += 1;
                }
            }
        }

        /// A copy of the filter before its table.
        ///
        /// # Safety
        /// The object is still loaded.
        pub(super) unsafe fn filter(self) -> Option<Filter> {
            // SAFETY: as many words as the table's head says.
            unsafe {
                let t = self.gnu()?;
                let word = |i| t.filter.add(i).read_unaligned();
                Some(Filter {
                    words: (0..t.words as usize).map(word).collect(),
                    shift: t.shift,
                    begins: BEGINS,
                })
            }
        }

        /// Every place of the object's into which the loader writes what a symbol leads to.
        ///
        /// # Safety
        /// The object is still loaded.
        unsafe fn references(self) -> Vec<Reference> {
            let mut all = Vec::new();
            for (table, size) in self.relocations {
                for i in 0..size / size_of::<libc::Elf64_Rela>() {
                    // SAFETY: an entry of the table.
                    let entry = unsafe { table.add(i).read_unaligned() };
                    // fits: the halves of 64 bits
                    let (symbol, kind) = ((entry.r_info >> 32) as u32, entry.r_info as u32);
                    // (0 is no symbol: a place that only moves with the object)
                    if symbol != 0 {
                        all.push(Reference {
                            symbol,
                            kind,
                            place: self.base + entry.r_offset as usize,
                            addend: entry.r_addend as usize,
                        });
                    }
                }
            }
            all
        }

        /// Each name that the loader looks up for the object, `object`, for what its code calls and reads by a name, with where that
        /// leads ([`Held::bound`]).
        ///
        /// # Safety
        /// The object is still loaded.
        pub(super) unsafe fn bound(self, object: &Object) -> Vec<(CString, Leads)> {
            // SAFETY: the object is loaded (the caller's contract).
            let references = unsafe { self.references() }.into_iter();
            let leads = |r: Reference| {
                if !AN_ADDRESS_OF.contains(&r.kind) {
                    return (r.symbol, Leads::Unsaid);
                }
                // SAFETY: a word of the object's own, which the entry names.
                let there = unsafe { (r.place as *const usize).read_unaligned() };
                let at = there.wrapping_sub(r.addend);
                // (a function that hasn't been called yet leads into the object's own code that asks the loader)
                let own = || {
                    // SAFETY: the object is loaded (the caller's contract).
                    unsafe { self.find(self.name(r.symbol).to_bytes()) }.flatten()
                };
                let waits = r.kind == A_FUNCTIONS_ENTRY && object.has(at) && own() != Some(at);
                match waits {
                    true => (r.symbol, Leads::AtFirstCall),
                    false => (r.symbol, Leads::To(at)),
                }
            };
            let mut all: Vec<_> = references.map(leads).collect();
            all.sort_unstable();
            all.dedup();
            all.into_iter()
                .map(|(symbol, leads)| {
                    // SAFETY: a symbol of the object's table, and its name in the string table.
                    (unsafe { self.name(symbol) }.to_owned(), leads)
                })
                .filter(|(name, _)| !name.is_empty())
                .collect()
        }

        /// Makes each name that `to` gives an address lead there, from every place of the object's ([`Held::lead`]).
        ///
        /// # Safety
        /// As [`Held::lead`]'s.
        pub(super) unsafe fn lead(self, to: &dyn Fn(&CStr) -> Option<usize>) -> bool {
            // SAFETY: the object is loaded (the caller's contract).
            let references = unsafe { self.references() };
            let mut words = Vec::new();
            for r in references {
                // SAFETY: a symbol of the object's table, and its name in the string table.
                let Some(at) = to(unsafe { self.name(r.symbol) }) else {
                    continue;
                };
                if !AN_ADDRESS_OF.contains(&r.kind) {
                    return false;
                }
                words.push((r.place, at.wrapping_add(r.addend)));
            }
            // (where the loader has written into a part that isn't, it had made that writable for a while)
            let parts = writable_parts(self.base);
            let is_datas = |at: usize| {
                parts
                    .iter()
                    .any(|p| p.start <= at && at + size_of::<usize>() <= p.end)
            };
            if !words.iter().all(|(place, _)| is_datas(*place)) {
                return false;
            }
            let (from, end) = self.read_only;
            let is_read_only = |place: usize| place < end && from < place + size_of::<usize>();
            let opens = words.iter().any(|(place, _)| is_read_only(*place));
            // SAFETY: whole pages of the object's data, which the loader made read-only once it had written there.
            if opens && !unsafe { crate::writable(from as *mut u8, end - from) } {
                return false;
            }
            for (place, word) in words {
                // SAFETY: a word of the object's own, which the entry names. Its code reads it at once, and either is right (the caller's
                // contract).
                unsafe { (place as *mut usize).write_unaligned(word) };
            }
            // SAFETY: as above.
            !opens || unsafe { crate::read_only(from as *mut u8, end - from) }
        }

        /// Each name under which others find something in the object, with where that is.
        ///
        /// # Safety
        /// The object is still loaded.
        pub(super) unsafe fn defines(self) -> Option<Vec<(CString, usize)>> {
            // SAFETY: the table's parts by the numbers in its head, and the symbols that its chains stand for: all from the first
            // to the end of the chain that begins last.
            unsafe {
                let t = self.gnu()?;
                let begins = (0..t.buckets).map(|b| *t.table.add(b as usize)).max()?;
                if begins < t.first {
                    return Some(Vec::new());
                }
                let goes_on = |i: &u32| *t.chains.add((i - t.first) as usize) & 1 == 0;
                let last = begins + (begins..).take_while(goes_on).count() as u32;
                let defined = |i: u32| {
                    let s = &*self.symbols.add(i as usize);
                    let base = match s.st_shndx {
                        0 => return None,
                        AN_ADDRESS => 0,
                        _ => self.base,
                    };
                    Some((self.name(i).to_owned(), base + s.st_value as usize))
                };
                Some((t.first..=last).filter_map(defined).collect())
            }
        }

        /// The name of the object's symbol `i`.
        ///
        /// # Safety
        /// The object is still loaded and has the symbol.
        unsafe fn name<'a>(self, i: u32) -> &'a CStr {
            // SAFETY: a symbol of the object's table, and its name in the string table.
            unsafe { self.string((*self.symbols.add(i as usize)).st_name as usize) }
        }
    }

    /// The section of a symbol that is an address by itself, wherever its object is (`SHN_ABS`).
    const AN_ADDRESS: u16 = 0xfff1;

    /// Where the loader writes a symbol's address: a word of the object's data, for whoever reads that (`ABS64`); an entry of the
    /// table of addresses that its code goes by (`GLOB_DAT`); one that may wait for the first call of a function (`JUMP_SLOT`). The
    /// other kinds say no address: a thread's own data, a copy, a distance.
    #[cfg(target_arch = "x86_64")]
    const A_POINTER: u32 = 1;
    #[cfg(target_arch = "x86_64")]
    const AN_ENTRY: u32 = 6;
    #[cfg(target_arch = "x86_64")]
    const A_FUNCTIONS_ENTRY: u32 = 7;
    #[cfg(target_arch = "aarch64")]
    const A_POINTER: u32 = 257;
    #[cfg(target_arch = "aarch64")]
    const AN_ENTRY: u32 = 1025;
    #[cfg(target_arch = "aarch64")]
    const A_FUNCTIONS_ENTRY: u32 = 1026;

    /// The kinds that write a symbol's address.
    const AN_ADDRESS_OF: [u32; 3] = [A_POINTER, AN_ENTRY, A_FUNCTIONS_ENTRY];

    struct Gnu {
        buckets: u32,
        first: u32,
        words: u32,
        shift: u32,
        filter: *const u64,
        table: *const u32,
        chains: *const u32,
    }

    /// The parts of the object at `base` into which its own code may write, but for what the loader closes once it has written there.
    fn writable_parts(base: usize) -> Vec<Range<usize>> {
        let part = |p: &libc::Elf64_Phdr| {
            let at = base + p.p_vaddr as usize;
            at..at + p.p_memsz as usize
        };
        let is = |p: &&libc::Elf64_Phdr| p.p_type == libc::PT_LOAD && p.p_flags & libc::PF_W != 0;
        let of = |info: &libc::dl_phdr_info| headers(info).iter().filter(is).map(part).collect();
        each(|info| (info.dlpi_addr as usize == base).then(|| of(info))).unwrap_or_default()
    }

    /// The name of each symbol that the loader looks up for an object, by what the object's dynamic section `says` of a tag and what the object `has` at an address, so many bytes: each ended by a NUL. (A table of
    /// names has those as well that only others ask for, and a name that is the end of another one only there.) `None` where its tables don't say it.
    fn asked<B: AsRef<[u8]>>(
        says: impl Fn(u64) -> Option<u64>,
        has: impl Fn(u64, u64) -> Option<B>,
    ) -> Option<Vec<u8>> {
        let number = |b: &[u8]| u32::from_le_bytes(b.try_into().expect("four bytes"));
        let mut symbols = Vec::new();
        for (table, size) in [(RELA, RELASZ), (JMPREL, PLTRELSZ)] {
            // (an object may have only one of them, or none)
            if let Some(at) = says(table) {
                let its = has(at, says(size)?)?;
                let each = its.as_ref().chunks_exact(size_of::<libc::Elf64_Rela>());
                symbols.extend(each.map(|entry| number(&entry[12..16])));
            }
        }
        symbols.sort_unstable();
        symbols.dedup();
        // (0 is no symbol: a place that only moves with the object)
        let Some(last) = symbols.last().filter(|last| **last != 0) else {
            return Some(Vec::new());
        };
        const SYMBOL: usize = size_of::<libc::Elf64_Sym>();
        let table = has(says(SYMTAB)?, (u64::from(*last) + 1) * SYMBOL as u64)?;
        let names = has(says(STRTAB)?, says(STRSZ)?)?;
        let mut all = Vec::new();
        for symbol in symbols.iter().filter(|symbol| **symbol != 0) {
            let begins = number(&table.as_ref()[*symbol as usize * SYMBOL..][..4]);
            let name = names.as_ref().get(begins as usize..)?;
            all.extend(CStr::from_bytes_until_nul(name).ok()?.to_bytes_with_nul());
        }
        Some(all)
    }

    /// What the library in the file `path` asks others for once it's loaded ([`asked`]). `None` where the file can't be read, or doesn't say it.
    pub(crate) fn names_in(path: &std::path::Path) -> Option<Vec<u8>> {
        use std::os::unix::fs::FileExt as _;
        // How long a program header is, and where its parts are: its type, and in the file and in memory where it begins; its size.
        const HEADER: usize = size_of::<libc::Elf64_Phdr>();
        let file = std::fs::File::open(path).ok()?;
        let size = file.metadata().ok()?.len();
        let read = |at: u64, len: u64| {
            let mut bytes = vec![0; usize::try_from(len).ok().filter(|_| len <= size)?];
            file.read_exact_at(&mut bytes, at).ok()?;
            Some(bytes)
        };
        let number =
            |b: &[u8], at: usize| Some(u64::from_le_bytes(b.get(at..at + 8)?.try_into().ok()?));
        let head = read(0, size_of::<libc::Elf64_Ehdr>() as u64)?;
        if !head.starts_with(b"\x7fELF\x02\x01") {
            return None;
        }
        let n = u16::from_le_bytes([head[56], head[57]]);
        let headers = read(number(&head, 32)?, u64::from(n) * HEADER as u64)?;
        let of = |kind: u32| {
            let headers = headers
                .chunks_exact(HEADER)
                .filter(move |h| h[..4] == kind.to_le_bytes());
            headers.filter_map(|h| Some([number(h, 8)?, number(h, 16)?, number(h, 32)?]))
        };
        let [at, _, len] = of(libc::PT_DYNAMIC).next()?;
        let dynamic = read(at, len)?;
        let says = |tag| {
            let mut entries = dynamic.chunks_exact(16);
            entries
                .find(|e| number(e, 0) == Some(tag))
                .and_then(|e| number(e, 8))
        };
        asked(says, |address, long| {
            let mut parts = of(libc::PT_LOAD).filter_map(|[at, begins, has]| {
                let inside = address.checked_sub(begins).filter(|inside| *inside < has)?;
                at.checked_add(inside)
            });
            read(parts.next()?, long)
        })
    }

    /// What the object at `base` says of itself, if it is there.
    pub(super) fn dynamic_of(base: usize) -> Option<Dynamic> {
        each(|info| (info.dlpi_addr as usize == base).then(|| Dynamic::of(info))).flatten()
    }
}

/// What the linker has written into the process's program to tell that build of it from any other, if it has: its GNU build id, its
/// `LC_UUID` on macOS, and on Windows the number by which a debugger knows the file that goes with it.
#[cfg(target_os = "linux")]
pub fn build_id() -> Option<Vec<u8>> {
    const GNU_BUILD_ID: u32 = 3;
    // (the first object is the program)
    elf::each(|info| {
        let is_it = |note: &elf::Note<'_>| note.kind == GNU_BUILD_ID && note.name == b"GNU\0";
        let of = |notes| elf::Notes(notes).find(is_it).map(|note| note.text.to_vec());
        Some(elf::notes(info).into_iter().find_map(of))
    })
    .flatten()
}

#[cfg(target_vendor = "apple")]
#[allow(
    deprecated,
    reason = "libc's own bindings, which name another crate for more of them"
)]
pub fn build_id() -> Option<Vec<u8>> {
    const LC_UUID: u32 = 0x1b;
    // SAFETY: the program is an image that's never unloaded; `LC_UUID`'s command has 16 bytes behind its two words.
    unsafe {
        let all = (0..libc::_dyld_image_count()).map(|i| libc::_dyld_get_image_header(i).addr());
        let base = all.into_iter().find(|&base| macho::is_the_program(base))?;
        let mut commands = macho::commands(base);
        let uuid = commands.find(|(command, _)| *command == LC_UUID)?.1;
        Some(uuid.get(8..24)?.to_vec())
    }
}

#[cfg(target_vendor = "apple")]
#[allow(
    deprecated,
    reason = "libc's own bindings, which name another crate for more of them"
)]
mod macho {
    //! What an image says of itself, where it is loaded or in its file.

    use super::*;

    /// How long an image's header is, and what of it is asked for: by which number of 4 bytes, each.
    const HEADER: usize = size_of::<libc::mach_header_64>();
    const PROCESSOR: usize = 1;
    const COMMANDS: usize = 4;
    const COMMANDS_LENGTH: usize = 5;
    /// The commands that say where dyld finds what it binds and what others find in the image, before there were others for that.
    const LC_DYLD_INFO: u32 = 0x22;
    const LC_DYLD_INFO_ONLY: u32 = 0x8000_0022;

    /// Whether the image at `base` is the process's program: what it says of itself. (It isn't always dyld's first: libraries that `DYLD_INSERT_LIBRARIES` names are in front of it.)
    ///
    /// # Safety
    /// As [`commands`]', or `base` is 0.
    pub(super) unsafe fn is_the_program(base: usize) -> bool {
        const MH_EXECUTE: u32 = 2;
        let header = core::ptr::with_exposed_provenance::<libc::mach_header_64>(base);
        // SAFETY: an image begins with its header.
        unsafe { header.as_ref() }.is_some_and(|header| header.filetype == MH_EXECUTE)
    }

    /// The load commands of the image at `base`: each with its number and its bytes.
    ///
    /// # Safety
    /// An image is loaded there, and stays for as long as these are used.
    pub(super) unsafe fn commands<'a>(base: usize) -> impl Iterator<Item = (u32, &'a [u8])> {
        // SAFETY: an image begins with its header, and its commands are behind it, all together as long as that says.
        let image = unsafe {
            let header = core::ptr::with_exposed_provenance::<libc::mach_header_64>(base);
            let long = HEADER + (*header).sizeofcmds as usize;
            core::slice::from_raw_parts(header.cast::<u8>(), long)
        };
        commands_in(image)
    }

    /// Those in `image`, which begins with an image's header and ends with its commands. (Up to the first that would end behind that, in a file that somebody has damaged.)
    fn commands_in(image: &[u8]) -> impl Iterator<Item = (u32, &[u8])> {
        let mut rest = image.get(HEADER..).unwrap_or_default();
        (0..number(image, COMMANDS).unwrap_or(0)).map_while(move |_| {
            let (command, long) = (number(rest, 0)?, number(rest, 1)?);
            // (its number and its length are two of its words)
            let long = usize::try_from(long).ok().filter(|long| *long >= 8)?;
            let (its, behind) = rest.split_at_checked(long)?;
            rest = behind;
            // fits: it's of 4 bytes
            Some((command as u32, its))
        })
    }

    /// The segment that a command says with these bytes.
    pub(super) fn segment(bytes: &[u8]) -> &libc::segment_command_64 {
        // SAFETY: a plain C struct, which `LC_SEGMENT_64` is as long as at the least, at a multiple of 8 as the image has it.
        unsafe { &*bytes.as_ptr().cast() }
    }

    /// The names that others find in the image at `base`. `None` where it doesn't say them in a tree, as all do that macOS' linkers have made since 10.6.
    ///
    /// # Safety
    /// As [`commands`]'.
    pub(super) unsafe fn names<'a>(base: usize) -> Option<trie::Trie<'a>> {
        const LC_DYLD_EXPORTS_TRIE: u32 = 0x8000_0033;
        // (where it is in the file, and how long: the last two numbers of the one command, the only two of the other)
        // SAFETY: the caller's.
        let (from, long) =
            unsafe { commands(base) }.find_map(|(command, bytes)| match command {
                LC_DYLD_EXPORTS_TRIE => Some((number(bytes, 2)?, number(bytes, 3)?)),
                LC_DYLD_INFO | LC_DYLD_INFO_ONLY => Some((number(bytes, 10)?, number(bytes, 11)?)),
                _ => None,
            })?;
        // SAFETY: the caller's.
        unsafe { part(base, from, long) }.map(trie::Trie)
    }

    /// The `i`-th number of 4 bytes in `bytes`.
    fn number(bytes: &[u8], i: usize) -> Option<u64> {
        let its = bytes.get(4 * i..4 * i + 4)?;
        Some(u32::from_ne_bytes(its.try_into().expect("four")).into())
    }

    /// What the image at `base` has of its file from `from` on, `long` bytes. `None` where that isn't loaded.
    ///
    /// # Safety
    /// As [`commands`]'.
    unsafe fn part<'a>(base: usize, from: u64, long: u64) -> Option<&'a [u8]> {
        // (By their names, as dyld has them. The system's own images lie in several files that hold many of them, each with offsets of its own: so a place in a file says nothing of which segment has it.)
        let segment_called = |name: &[u8]| {
            let is = |(command, _): &(u32, _)| *command == libc::LC_SEGMENT_64;
            // SAFETY: the caller's.
            let all = unsafe { commands(base) };
            let mut segments = all.filter(is).map(|(_, bytes)| segment(bytes));
            segments.find(|s| {
                let its = s.segname.iter().map(|letter| *letter as u8);
                its.take_while(|letter| *letter != 0)
                    .eq(name.iter().copied())
            })
        };
        // (the image begins with the one, and its names are in the other)
        let (text, has) = (segment_called(b"__TEXT")?, segment_called(b"__LINKEDIT")?);
        let is_there =
            has.fileoff <= from && from + long <= has.fileoff + has.filesize.min(has.vmsize);
        if !is_there {
            return None;
        }
        let at = (has.vmaddr + (from - has.fileoff)).wrapping_sub(text.vmaddr) as usize;
        let at = base.wrapping_add(at);
        // SAFETY: a part of the image that the loader has mapped, as the segment says, and that nobody writes to.
        Some(unsafe {
            core::slice::from_raw_parts(core::ptr::with_exposed_provenance(at), long as usize)
        })
    }

    /// As [`Object::asks_for`], of the image at `base`.
    ///
    /// # Safety
    /// As [`commands`]'.
    pub(super) unsafe fn asks_for(base: usize) -> Option<Vec<u8>> {
        // SAFETY: the caller's.
        unsafe { undefined(commands(base), |from, long| part(base, from, long)) }
    }

    /// What an image with these commands has in its table of symbols that's defined elsewhere: each name as the C compiler writes it, and a NUL behind it. `read` gives what its file has from some place on, so many
    /// bytes. `None` where dyld binds something that this table doesn't name: somebody has taken it out.
    fn undefined<'a, B: AsRef<[u8]>>(
        commands: impl Iterator<Item = (u32, &'a [u8])>,
        read: impl Fn(u64, u64) -> Option<B>,
    ) -> Option<Vec<u8>> {
        const LC_SYMTAB: u32 = 0x2;
        const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;
        /// How long a symbol's entry is: where its name begins, what it is, and three more things.
        const SYMBOL: usize = 16;
        /// Of what it is: one of a debugger's; where it's defined, which is nowhere here; and that others can see it.
        const STAB: u8 = 0xe0;
        const TYPE: u8 = 0x0e;
        const EXTERN: u8 = 0x01;
        let (mut table, mut binds) = (None, false);
        for (command, its) in commands {
            match command {
                LC_SYMTAB => table = Some(its),
                // (how long what says each binding is: at once, a weak one, at its first call)
                LC_DYLD_INFO | LC_DYLD_INFO_ONLY => {
                    binds |= [5, 7, 9].iter().any(|i| number(its, *i) != Some(0));
                }
                LC_DYLD_CHAINED_FIXUPS => binds = true,
                _ => {}
            }
        }
        let its = table?;
        let [symbols, n, names, long] = [2, 3, 4, 5].map(|i| number(its, i));
        let (symbols, names) = (read(symbols?, n? * SYMBOL as u64)?, read(names?, long?)?);
        let mut all = Vec::new();
        for symbol in symbols.as_ref().chunks_exact(SYMBOL) {
            let is = symbol[4];
            if is & STAB == 0 && is & TYPE == 0 && is & EXTERN != 0 {
                let name = names.as_ref().get(number(symbol, 0)? as usize..)?;
                all.extend(CStr::from_bytes_until_nul(name).ok()?.to_bytes_with_nul());
            }
        }
        (!all.is_empty() || !binds).then_some(all)
    }

    /// See [`super::names_in`].
    pub(super) fn names_in(path: &std::path::Path) -> Option<Vec<u8>> {
        use std::os::unix::fs::FileExt as _;
        const HERE: u64 = match cfg!(target_arch = "aarch64") {
            true => 0x0100_000c,
            false => 0x0100_0007,
        };
        /// A file for several processors has a list of its parts first. What it begins with, how long an entry is, and how long the number in that which says where the part begins.
        const SEVERAL: [(u64, u64, usize); 2] = [(0xcafe_babe, 20, 4), (0xcafe_babf, 32, 8)];
        let file = std::fs::File::open(path).ok()?;
        let size = file.metadata().ok()?.len();
        let read = |at: u64, long: u64| {
            let is_there = at.checked_add(long).is_some_and(|end| end <= size);
            let mut bytes = vec![0; usize::try_from(long).ok().filter(|_| is_there)?];
            file.read_exact_at(&mut bytes, at).ok()?;
            Some(bytes)
        };
        // (the list's numbers have their highest byte first)
        let of = |bytes: &[u8]| bytes.iter().fold(0, |n, b| n << 8 | u64::from(*b));
        let first = read(0, 8)?;
        let several = SEVERAL.iter().find(|(it, ..)| of(&first[..4]) == *it);
        let begins = match several {
            None => 0,
            Some(&(_, entry, place)) => {
                let all = read(8, of(&first[4..]) * entry)?;
                let mut parts = all.chunks_exact(entry as usize);
                // (the processor, its kind, and where the part is)
                of(&parts.find(|part| of(&part[..4]) == HERE)?[8..8 + place])
            }
        };
        let header = read(begins, HEADER as u64)?;
        if [number(&header, 0)?, number(&header, PROCESSOR)?] != [libc::MH_MAGIC_64.into(), HERE] {
            return None;
        }
        let image = read(begins, HEADER as u64 + number(&header, COMMANDS_LENGTH)?)?;
        undefined(commands_in(&image), |from, long| {
            read(begins.checked_add(from)?, long)
        })
    }
}

#[cfg(windows)]
pub fn build_id() -> Option<Vec<u8>> {
    pe::build_id()
}

#[cfg(target_os = "linux")]
fn changes_so_far() -> (u64, u64) {
    let counts = elf::each(|info| Some((info.dlpi_adds, info.dlpi_subs)));
    counts.expect("the program is loaded")
}

#[cfg(target_os = "linux")]
fn all() -> Vec<Object> {
    let mut out = Vec::new();
    elf::each::<()>(|info| {
        let base = info.dlpi_addr as usize;
        let part = |p: &libc::Elf64_Phdr| {
            let at = base + p.p_vaddr as usize;
            at..at + p.p_memsz as usize
        };
        let loaded = || {
            elf::headers(info)
                .iter()
                .filter(|p| p.p_type == libc::PT_LOAD && p.p_memsz > 0)
        };
        let name = match info.dlpi_name.is_null() {
            true => CString::default(),
            // SAFETY: the loader's name for the object, NUL-terminated.
            false => unsafe { CStr::from_ptr(info.dlpi_name) }.to_owned(),
        };
        out.push(Object {
            base,
            name,
            parts: loaded().map(part).collect(),
            code: loaded()
                .filter(|p| p.p_flags & libc::PF_X != 0)
                .map(part)
                .collect(),
        });
        None
    });
    out
}

impl Held {
    /// What says of most names that `object`, which this holds, has none of that name: on Linux the one by which the loader passes over it. `None` where the
    /// object doesn't say which names it has.
    pub fn filter(&self, object: &Object) -> Option<Filter> {
        #[cfg(target_os = "linux")]
        // SAFETY: the object is held.
        return unsafe { elf::dynamic_of(object.base)?.filter() };
        #[cfg(target_vendor = "apple")]
        // SAFETY: as above.
        return Filter::of_an_image(unsafe { macho::names(object.base) }?);
        #[cfg(windows)]
        // SAFETY: as above.
        return Some(unsafe { pe::filter(object.base) });
    }

    /// Each name that `object`, which this holds, refers to by its name, to call it or to read it, with where that leads; a name whose
    /// places lead to different ones stands there for each. (What the object's own linker has bound in it has no name any more, and
    /// isn't here.) `None` where the object's image doesn't tell it.
    pub fn bound(&self, object: &Object) -> Option<Vec<(CString, Leads)>> {
        #[cfg(target_os = "linux")]
        // SAFETY: the object is held.
        return Some(unsafe { elf::dynamic_of(object.base)?.bound(object) });
        #[cfg(windows)]
        // SAFETY: the object is held.
        return Some(unsafe { pe::bound(object.base) });
        #[cfg(target_vendor = "apple")]
        {
            let _ = object;
            None
        }
    }

    /// Makes each name that `to` gives an address lead there, from every place in `object`, which this holds, where the loader has
    /// written what the name leads to, or would at a function's first call ([`Held::bound`]). Says whether that's done, else nothing is:
    /// where a place holds something else of the name than its address, or isn't in a part that may be written, and on a system where
    /// the object's image doesn't tell the places.
    ///
    /// # Safety
    /// What is at each address is what the object's code takes the name for, as what the name leads to so far is: code of it that runs
    /// meanwhile gets the one or the other.
    pub unsafe fn lead(&self, object: &Object, to: &dyn Fn(&CStr) -> Option<usize>) -> bool {
        #[cfg(target_os = "linux")]
        // SAFETY: the object is held; the rest is the caller's contract.
        return elf::dynamic_of(object.base).is_some_and(|d| unsafe { d.lead(to) });
        #[cfg(windows)]
        // SAFETY: as above.
        return unsafe { pe::lead(object.base, to) };
        #[cfg(target_vendor = "apple")]
        {
            let _ = (object, to);
            false
        }
    }

    /// Each name under which others find something in `object`, which this holds, with where that is; `None` where its image
    /// doesn't tell it.
    pub fn defines(&self, object: &Object) -> Option<Vec<(CString, usize)>> {
        #[cfg(target_os = "linux")]
        // SAFETY: the object is held.
        return unsafe { elf::dynamic_of(object.base)?.defines() };
        #[cfg(windows)]
        // SAFETY: the object is held.
        return Some(unsafe { pe::defines(object.base) });
        #[cfg(target_vendor = "apple")]
        {
            let _ = object;
            None
        }
    }
}

/// What says of most names that an object has none of that name. On Linux it's a copy of the one before the object's table, by which the loader passes over the object;
/// other systems' objects have none, and it's made of their names as an ELF object's linker makes that.
#[derive(Clone, Debug)]
pub struct Filter {
    words: Vec<u64>,
    shift: u32,
    /// What a name's hash begins with: [`BEGINS`], or what the linker has before each name made of that.
    begins: u32,
}

impl Filter {
    /// One that lets each name pass that has one of these hashes, and few others. (`proofs/SurelyNoSuchName.lean`: each.)
    #[cfg(any(not(target_os = "linux"), test))]
    fn of(hashes: &[u32], begins: u32) -> Filter {
        // (16 bits for each of them at the least, of which it sets two; the second one by what neither the word nor the first goes by)
        let mut words = vec![0; (hashes.len() / 4 + 1).next_power_of_two()];
        let shift = 6 + words.len().trailing_zeros();
        for &hash in hashes {
            let which = word_of(hash, words.len());
            words[which] |= both(hash, shift);
        }
        Filter {
            words,
            shift,
            begins,
        }
    }

    /// That of an image of macOS', which has `names`. `None` where these aren't whole.
    #[cfg(any(target_vendor = "apple", test))]
    fn of_an_image(names: trie::Trie<'_>) -> Option<Filter> {
        let hashes = names.each(BEGINS, |&hash, letters| gnu_hash(hash, letters))?;
        Some(Filter::of(&hashes, gnu_hash(BEGINS, b"_")))
    }

    /// Whether the object may define `name`: where this says no, it does not.
    pub fn lets(&self, name: &[u8]) -> bool {
        let hash = gnu_hash(self.begins, name);
        passes(
            self.words[word_of(hash, self.words.len())],
            hash,
            self.shift,
        )
    }
}

/// Which of a filter's `words` says something of a name with this hash.
fn word_of(hash: u32, words: usize) -> usize {
    hash as usize / 64 % words
}

/// The two bits that a name with this hash has in its word.
fn both(hash: u32, shift: u32) -> u64 {
    let bit = |h: u32| 1u64 << (h % 64);
    bit(hash) | bit(hash.checked_shr(shift).unwrap_or(0))
}

/// Whether the filter's word `word` lets a name with this hash pass.
fn passes(word: u64, hash: u32, shift: u32) -> bool {
    let both = both(hash, shift);
    word & both == both
}

/// What a name's hash begins with.
const BEGINS: u32 = 5381;

/// The hash by which an ELF object's table has a name, if it begins with [`BEGINS`]. (With that of what stands before these letters, it's that of both together.)
fn gnu_hash(begins: u32, letters: &[u8]) -> u32 {
    let next = |h: u32, &c: &u8| h.wrapping_mul(33).wrapping_add(c.into());
    letters.iter().fold(begins, next)
}

/// The names that the object with this code defines, by its own table, read in place: it is never unloaded. (On Windows that's the one that slean's own image has beyond
/// what a DLL can export, and its exports.)
pub struct Table {
    #[cfg(target_os = "linux")]
    dynamic: elf::Dynamic,
    #[cfg(target_vendor = "apple")]
    names: trie::Trie<'static>,
    #[cfg(target_vendor = "apple")]
    base: usize,
}

// SAFETY: addresses in an object that is never unloaded, and only read.
unsafe impl Send for Table {}
// SAFETY: as above.
unsafe impl Sync for Table {}

/// What every program of slean's has by a name that others find. (On Windows that's only Lean's own names.)
const IN_EACH_PROGRAM: &CStr = if cfg!(windows) {
    c"lean_mk_string"
} else {
    c"main"
};

impl Table {
    /// It, where the object has such a table and it finds [`IN_EACH_PROGRAM`] where the loader does.
    pub fn own() -> Option<&'static Table> {
        static OWN: Kept<Option<Table>> = Kept::new();
        let read = || {
            #[cfg(target_os = "linux")]
            let table = Table {
                dynamic: elf::dynamic_of(own()?.base)?,
            };
            #[cfg(target_vendor = "apple")]
            let table = {
                let base = own()?.base;
                // SAFETY: the object with this code is never unloaded.
                let names = unsafe { macho::names(base) }?;
                Table { names, base }
            };
            #[cfg(windows)]
            let table = Table {};
            let there = symbol(IN_EACH_PROGRAM).addr();
            (there != 0 && table.find(IN_EACH_PROGRAM.to_bytes()) == Some(there)).then_some(table)
        };
        OWN.get(read).as_ref()
    }

    /// Where the object defines `name`, if it does. (Of a function that picks its code as the program starts, an `IFUNC`, that's where
    /// it picks: slean's own has none.)
    pub fn find(&self, name: &[u8]) -> Option<usize> {
        #[cfg(target_os = "linux")]
        // SAFETY: an object that is never unloaded.
        return unsafe { self.dynamic.find(name) }.flatten();
        #[cfg(target_vendor = "apple")]
        return match self.names.find(name)? {
            trie::Export::At(far) => Some(self.base + far as usize),
            trie::Export::OnlyTheLoaderKnows => Some(symbol(&CString::new(name).ok()?).addr()),
        };
        #[cfg(windows)]
        pe::of_own(&CString::new(name).ok()?).map(|p| p.addr())
    }
}

/// The name by which others need an object, and what it needs.
#[cfg(not(target_vendor = "apple"))]
struct Says {
    name: Vec<u8>,
    needs: Vec<Vec<u8>>,
}

/// Which objects the one at `from` needs, by itself and through others.
#[cfg(not(target_vendor = "apple"))]
fn needed_by(from: Option<usize>, all: &[Says]) -> Vec<bool> {
    let mut needed = vec![false; all.len()];
    let mut todo: Vec<usize> = from.into_iter().collect();
    while let Some(i) = todo.pop() {
        for need in &all[i].needs {
            // (the first of that name: the loader takes no second one)
            let of = all.iter().position(|other| other.name == *need);
            if let Some(j) = of.filter(|&j| !needed[j]) {
                needed[j] = true;
                todo.push(j);
            }
        }
    }
    needed
}

/// Which of `objects`, all that the loader has, came with slean's own, the one with this code: what that is linked with, and
/// what those are, and what the kernel puts into every process. What a user's program is linked with besides, or
/// `LD_PRELOAD` has added, did not. (macOS and Windows: all that were there before the first library was loaded, [`load`].)
pub fn came_with_this(objects: &[Object]) -> Vec<bool> {
    #[cfg(target_os = "linux")]
    {
        let here = came_with_this as *const () as usize;
        // SAFETY: no precondition.
        let kernels = unsafe { libc::getauxval(libc::AT_SYSINFO_EHDR) } as usize;
        let own = objects.iter().position(|o| o.has(here));
        let mut came = came_with(objects, own);
        for (came, o) in came.iter_mut().zip(objects) {
            // (by what it has, not by its base: that one is 0 in an emulator that has given its parts their addresses itself)
            *came |= o.has(kernels);
        }
        came
    }
    #[cfg(not(target_os = "linux"))]
    {
        let first = at_first();
        objects.iter().map(|o| first.contains(&o.base)).collect()
    }
}

/// Which of `objects`, all that the loader has, the one at `of` is linked with, by itself and through others: what the loader
/// brings along when it loads that one. (macOS and Windows: none.)
pub fn came_with(objects: &[Object], of: Option<usize>) -> Vec<bool> {
    #[cfg(target_os = "linux")]
    {
        let says = |o: &Object| {
            let file = || {
                let name = o.name.to_bytes();
                name.rsplit(|&b| b == b'/').next().unwrap_or(name).to_vec()
            };
            let said = || {
                let _held = o.hold()?;
                let dynamic = elf::dynamic_of(o.base)?;
                // SAFETY: the object is held.
                Some(unsafe { dynamic.needs_and_name() })
            };
            let (needs, name) = said().unwrap_or_default();
            Says {
                name: name.map_or_else(file, CString::into_bytes),
                needs: needs.into_iter().map(CString::into_bytes).collect(),
            }
        };
        let says: Vec<Says> = objects.iter().map(says).collect();
        needed_by(of, &says)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = of;
        vec![false; objects.len()]
    }
}

/// Where each object is that the process had when the first library was loaded, or this was first asked.
#[cfg(not(target_os = "linux"))]
fn at_first() -> &'static [usize] {
    static FIRST: Kept<Vec<usize>> = Kept::new();
    FIRST.get(|| all().iter().map(|o| o.base).collect())
}

/// Loads the library `path`, whose names everybody finds then. `now`: with all that it calls bound at once, else each at its
/// first call. The handle keeps it loaded.
pub fn load(path: &CStr, now: bool) -> Result<*mut c_void, String> {
    #[cfg(not(target_os = "linux"))]
    at_first();
    let watch = crate::late::loading(path);
    // SAFETY: a NUL-terminated path. The library's own initializers run, as whoever names one to Lean wants.
    let handle = unsafe { open(path, now) };
    crate::late::loaded(watch);
    match handle.is_null() {
        true => Err(last_error().unwrap_or_default()),
        false => Ok(handle),
    }
}

/// Loads the library `path`, whose names nobody finds by [`symbol`] until [`load`] has loaded it, too.
#[cfg(unix)]
pub fn load_unseen(path: &std::path::Path) -> Result<Held, String> {
    #[cfg(not(target_os = "linux"))]
    at_first();
    let path = CString::new(path.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
    // SAFETY: a NUL-terminated path. The library's own initializers run, as whoever names one wants.
    let handle = unsafe { libc::dlopen(path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
    match handle.is_null() {
        true => Err(last_error().unwrap_or_default()),
        false => Ok(Held(handle)),
    }
}

/// [`load`] with all that it calls bound at once: held, until that is let go.
pub fn load_held(path: &CStr) -> Result<Held, String> {
    load(path, true).map(Held)
}

/// Lets a library go that [`load`] has loaded.
///
/// # Safety
/// `handle` is what that gave, and nobody uses it or anything of the library's any more.
pub unsafe fn unload(handle: *mut c_void) {
    // SAFETY: the caller's.
    unsafe { close(handle) };
}

/// The handle of the process: what [`symbol`] finds is what a lookup with it does. [`load`]'s other half for slean's own
/// library, which is in the process already.
pub fn process() -> Result<*mut c_void, String> {
    // SAFETY: no library is named, so none is loaded.
    let handle = unsafe { own_handle() };
    match handle.is_null() {
        true => Err(last_error().unwrap_or_default()),
        false => Ok(handle),
    }
}

#[cfg(unix)]
unsafe fn own_handle() -> *mut c_void {
    // SAFETY: a null name is the process.
    unsafe { libc::dlopen(core::ptr::null(), libc::RTLD_LAZY | libc::RTLD_GLOBAL) }
}

/// Why the last call of this thread to the loader failed, if one did, asked once. (Windows: the number of the thread's last
/// error, which is all that Lean's runtime says of it there.)
pub fn last_error() -> Option<String> {
    #[cfg(unix)]
    // SAFETY: null, or a NUL-terminated message that is there until the thread's next call to the loader.
    unsafe {
        let why = libc::dlerror();
        (!why.is_null()).then(|| CStr::from_ptr(why).to_string_lossy().into_owned())
    }
    #[cfg(windows)]
    {
        // SAFETY: no precondition.
        let number = unsafe { windows_sys::Win32::Foundation::GetLastError() };
        Some(number.to_string())
    }
}

#[cfg(unix)]
unsafe fn open(path: &CStr, now: bool) -> *mut c_void {
    let bound = if now { libc::RTLD_NOW } else { libc::RTLD_LAZY };
    // SAFETY: a NUL-terminated path.
    unsafe { libc::dlopen(path.as_ptr(), bound | libc::RTLD_GLOBAL) }
}

/// How often something was loaded and unloaded, by what the loader has told of.
#[cfg(not(target_os = "linux"))]
static TOLD: [AtomicU64; 2] = [const { AtomicU64::new(0) }; 2];

/// (Linux' loader counts itself. The others tell of each object that they load or unload, from the first time on that somebody asks.)
#[cfg(not(target_os = "linux"))]
fn changes_so_far() -> (u64, u64) {
    static ASKED: AtomicBool = AtomicBool::new(false);
    // (who asks meanwhile gets a number that is too low, and another one the next time)
    if !ASKED.swap(true, AcqRel) {
        be_told();
    }
    let [loaded, unloaded] = TOLD.each_ref().map(|n| n.load(Acquire));
    (loaded, unloaded)
}

/// (dyld tells at once of the images that are there already)
#[cfg(target_vendor = "apple")]
fn be_told() {
    type Tells = extern "C" fn(*const c_void, isize);
    unsafe extern "C" {
        fn _dyld_register_func_for_add_image(tells: Tells);
        fn _dyld_register_func_for_remove_image(tells: Tells);
    }
    extern "C" fn loaded(_: *const c_void, _: isize) {
        TOLD[0].fetch_add(1, AcqRel);
    }
    extern "C" fn unloaded(_: *const c_void, _: isize) {
        TOLD[1].fetch_add(1, AcqRel);
    }
    // SAFETY: two functions of this one's, which stay as long as the process.
    unsafe {
        _dyld_register_func_for_add_image(loaded);
        _dyld_register_func_for_remove_image(unloaded);
    }
}

#[cfg(target_vendor = "apple")]
#[allow(
    deprecated,
    reason = "libc's own bindings, which name another crate for more of them"
)]
fn all() -> Vec<Object> {
    let mut out = Vec::new();
    // SAFETY: dyld's list of images: an index below their number names a loaded one (null when it has gone meanwhile), whose
    // header, load commands and name are its own.
    unsafe {
        for i in 0..libc::_dyld_image_count() {
            let header = libc::_dyld_get_image_header(i);
            let name = libc::_dyld_get_image_name(i);
            if header.is_null() || name.is_null() {
                continue;
            }
            let slide = libc::_dyld_get_image_vmaddr_slide(i) as usize;
            let (mut parts, mut code) = (Vec::new(), Vec::new());
            for (command, bytes) in macho::commands(header.expose_provenance()) {
                if command != libc::LC_SEGMENT_64 {
                    continue;
                }
                let s = macho::segment(bytes);
                // (`__PAGEZERO` maps nothing and may not be used)
                if s.vmsize > 0 && s.initprot != 0 {
                    let start = (s.vmaddr as usize).wrapping_add(slide);
                    let part = start..start + s.vmsize as usize;
                    if s.initprot & libc::VM_PROT_EXECUTE != 0 {
                        code.push(part.clone());
                    }
                    parts.push(part);
                }
            }
            out.push(Object {
                base: header.addr(),
                name: CStr::from_ptr(name).to_owned(),
                parts,
                code,
            });
        }
        // (the others as dyld has them)
        if let Some(i) = out.iter().position(|o| macho::is_the_program(o.base)) {
            out[..=i].rotate_right(1);
        }
    }
    out
}

#[cfg(windows)]
mod pe {
    use super::*;
    use windows_sys::Win32::Foundation::{FreeLibrary, HMODULE};
    use windows_sys::Win32::System::Diagnostics::Debug::{
        IMAGE_DEBUG_DIRECTORY, IMAGE_DEBUG_TYPE_CODEVIEW, IMAGE_DIRECTORY_ENTRY_DEBUG,
        IMAGE_DIRECTORY_ENTRY_EXPORT, IMAGE_DIRECTORY_ENTRY_IMPORT, IMAGE_NT_HEADERS64,
    };
    use windows_sys::Win32::System::LibraryLoader::{
        GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS, GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
        GetModuleHandleExW, GetModuleHandleW, GetProcAddress, LoadLibraryW,
    };
    use windows_sys::Win32::System::Memory::{PAGE_READWRITE, VirtualProtect};
    use windows_sys::Win32::System::SystemServices::{
        IMAGE_DOS_HEADER, IMAGE_EXPORT_DIRECTORY, IMAGE_IMPORT_DESCRIPTOR,
    };
    use windows_sys::Win32::System::WindowsProgramming::LDR_DATA_TABLE_ENTRY;

    // (the loader's own, which windows-sys hasn't)
    #[link(name = "ntdll", kind = "raw-dylib")]
    unsafe extern "system" {
        /// Calls `one` with each module, in the order in which they were loaded, and holds the loader's lock meanwhile.
        fn LdrEnumerateLoadedModules(zero: u32, one: One, to: *mut c_void) -> i32;
        /// Has `tells` called with 1 for each module that's loaded from now on, and with 2 for each that's unloaded.
        fn LdrRegisterDllNotification(
            zero: u32,
            tells: Tells,
            to: *mut c_void,
            cookie: *mut *mut c_void,
        ) -> i32;
    }
    type One = unsafe extern "system" fn(*const LDR_DATA_TABLE_ENTRY, *mut c_void, *mut u8);
    type Tells = unsafe extern "system" fn(u32, *const c_void, *mut c_void);

    /// What `of` makes of each module, the program first, while none is loaded or unloaded. (`EnumProcessModules` walks through the loader's list while others change it.)
    fn each<T>(of: fn(&LDR_DATA_TABLE_ENTRY) -> T) -> Vec<T> {
        type To<T> = (fn(&LDR_DATA_TABLE_ENTRY) -> T, Vec<T>);
        unsafe extern "system" fn one<T>(
            module: *const LDR_DATA_TABLE_ENTRY,
            to: *mut c_void,
            _: *mut u8,
        ) {
            // SAFETY: the loader's entry, and what `each` has given, which nobody else uses meanwhile.
            let (module, (of, all)) = unsafe { (&*module, &mut *to.cast::<To<T>>()) };
            all.push(of(module));
        }
        let mut to: To<T> = (of, Vec::new());
        // SAFETY: a function that takes what it's given.
        unsafe { LdrEnumerateLoadedModules(0, one::<T>, (&raw mut to).cast()) };
        to.1
    }

    pub(super) fn all() -> Vec<Object> {
        each(|module| {
            let (base, name) = (module.DllBase.addr(), &module.FullDllName);
            // SAFETY: the loader has mapped the module, which begins with its headers, and has a name for it.
            let (size, name) = unsafe {
                let dos: *const IMAGE_DOS_HEADER = module.DllBase.cast();
                let headers = module.DllBase.byte_offset((*dos).e_lfanew as isize);
                let headers: *const IMAGE_NT_HEADERS64 = headers.cast();
                let letters = core::slice::from_raw_parts(name.Buffer, name.Length as usize / 2);
                let size = (*headers).OptionalHeader.SizeOfImage as usize;
                (size, String::from_utf16_lossy(letters))
            };
            Object {
                base,
                name: CString::new(name).unwrap_or_default(),
                parts: vec![base..base + size],
                code: vec![base..base + size],
            }
        })
    }

    pub(super) fn be_told() {
        unsafe extern "system" fn tells(why: u32, _: *const c_void, _: *mut c_void) {
            TOLD[usize::from(why != 1)].fetch_add(1, AcqRel);
        }
        let mut cookie = core::ptr::null_mut();
        // SAFETY: a function of this one's, which stays as long as the process.
        unsafe { LdrRegisterDllNotification(0, tells, core::ptr::null_mut(), &mut cookie) };
        // (it tells of none that came before this: whoever has asked meanwhile asks again)
        TOLD[0].fetch_add(1, AcqRel);
    }

    pub(super) unsafe fn find_in(handle: *mut c_void, name: &CStr) -> *mut c_void {
        // SAFETY: a module held by the caller and a NUL-terminated name.
        let p = unsafe { GetProcAddress(handle, name.as_ptr().cast()) };
        p.map_or(core::ptr::null_mut(), |p| p as *mut c_void)
    }

    pub(super) unsafe fn close(handle: *mut c_void) {
        // SAFETY: the caller's reference to the module, given up.
        unsafe { FreeLibrary(handle) };
    }

    pub(super) fn open_again(object: &Object) -> Option<Held> {
        // (another one may have that address by now: it's let go again)
        let held = Held(module_with(object.base, true)?);
        (held.0.addr() == object.base).then_some(held)
    }

    pub(super) fn open_named(name: &CStr) -> Option<Held> {
        let (name, mut module) = (wide(name), core::ptr::null_mut());
        // SAFETY: a NUL-terminated path; one more reference to the module is counted.
        let got = unsafe { GetModuleHandleExW(0, name.as_ptr(), &mut module) };
        (got != 0 && !module.is_null()).then_some(Held(module))
    }

    /// (Windows binds all at once)
    pub(super) unsafe fn open(path: &CStr, _now: bool) -> *mut c_void {
        // SAFETY: a NUL-terminated path.
        unsafe { LoadLibraryW(wide(path).as_ptr()) }
    }

    pub(super) unsafe fn own_handle() -> *mut c_void {
        // SAFETY: a null name is the program.
        unsafe { GetModuleHandleW(core::ptr::null()) }
    }

    fn wide(path: &CStr) -> Vec<u16> {
        use std::os::windows::ffi::OsStrExt as _;
        let path = path.to_string_lossy();
        std::ffi::OsStr::new(&*path)
            .encode_wide()
            .chain([0])
            .collect()
    }

    /// (a module's handle is where it is loaded)
    pub(super) fn base_of(held: &Held) -> Option<usize> {
        Some(held.0.addr())
    }

    pub(super) fn is_the_system_s(p: usize) -> bool {
        use windows_sys::Win32::Globalization::{CSTR_EQUAL, CompareStringOrdinal};
        use windows_sys::Win32::System::LibraryLoader::GetModuleFileNameW;
        use windows_sys::Win32::System::SystemInformation::GetSystemWindowsDirectoryW;
        const LONG: u32 = 1 << 10;
        let (mut its, mut dir) = ([0u16; LONG as usize], [0u16; LONG as usize]);
        // SAFETY: room for as many letters as are said, and texts with their lengths, of which there are as many at the least.
        unsafe {
            let Some(module) = module_with(p, false) else {
                return false;
            };
            let its_len = GetModuleFileNameW(module, its.as_mut_ptr(), LONG);
            let len = GetSystemWindowsDirectoryW(dir.as_mut_ptr(), LONG).min(LONG);
            // fits: 1,024 at the most
            let n = len as i32;
            len != 0
                && its_len > len
                && its[len as usize] == u16::from(b'\\')
                && CompareStringOrdinal(its.as_ptr(), n, dir.as_ptr(), n, 1) == CSTR_EQUAL
        }
    }

    /// The module that has the address `p`, with one more reference to it if it is to be held.
    fn module_with(p: usize, hold: bool) -> Option<HMODULE> {
        let count = if hold {
            0
        } else {
            GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT
        };
        let flags = GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS | count;
        let mut module = core::ptr::null_mut();
        // SAFETY: an address, which is only looked for among the modules'.
        let got = unsafe { GetModuleHandleExW(flags, p as *const u16, &mut module) };
        (got != 0 && !module.is_null()).then_some(module)
    }

    /// slean's own table of the names that its image has beyond what a DLL can export (spec 035 FR11).
    fn own_table(own: Option<HMODULE>, name: &CStr) -> *mut c_void {
        type Lookup = unsafe extern "C" fn(*const c_char) -> *mut c_void;
        static TABLE: Kept<Option<Lookup>> = Kept::new();
        let find = TABLE.get(|| {
            // SAFETY: the function of that name in slean's own image, which is never unloaded.
            unsafe {
                GetProcAddress(own?, c"slean_win_symtab_lookup".as_ptr().cast())
                    .map(|p| core::mem::transmute::<_, Lookup>(p))
            }
        });
        // SAFETY: the table's own function and a NUL-terminated name.
        find.map_or(core::ptr::null_mut(), |find| unsafe { find(name.as_ptr()) })
    }

    /// What slean's own image has by `name`.
    pub(super) fn of_own(name: &CStr) -> Option<*mut c_void> {
        let own = module_with(of_own as *const () as usize, false);
        let p = own_table(own, name);
        // SAFETY: a module of this process, which is never unloaded, and a NUL-terminated name.
        let exported = || Some(unsafe { find_in(own?, name) });
        let p = if p.is_null() { exported()? } else { p };
        (!p.is_null()).then_some(p)
    }

    /// Whether the module of the file name `name` is one of [`DOORS`], and slean's.
    pub(super) fn is_a_door(name: &std::ffi::OsStr, module: HMODULE) -> bool {
        // (each has one of these names, and no other library has either)
        let is_sleans = || {
            let marks = [c"slean_lib_main", c"slean_ask"];
            // SAFETY: a module of this process and a NUL-terminated name.
            marks
                .iter()
                .any(|name| unsafe { !find_in(module, name).is_null() })
        };
        let is = |door: &&str| name.eq_ignore_ascii_case(door);
        DOORS.iter().any(|door| is(&door)) && is_sleans()
    }

    /// The table `which` of the module at `base` (`IMAGE_DIRECTORY_ENTRY_…`), and how long it is. `None` where it has none.
    ///
    /// # Safety
    /// A module is loaded there.
    unsafe fn directory(base: usize, which: u16) -> Option<(usize, usize)> {
        // SAFETY: a module begins with its headers.
        let headers: &IMAGE_NT_HEADERS64 = unsafe {
            let dos = core::ptr::with_exposed_provenance::<IMAGE_DOS_HEADER>(base);
            &*core::ptr::with_exposed_provenance(base + (*dos).e_lfanew as usize)
        };
        let table = headers.OptionalHeader.DataDirectory[usize::from(which)];
        (table.VirtualAddress != 0)
            .then(|| (base + table.VirtualAddress as usize, table.Size as usize))
    }

    /// As [`super::build_id`]. (`ld.lld --build-id` makes it of the file's bytes.)
    pub(super) fn build_id() -> Option<Vec<u8>> {
        // SAFETY: the program is a module that stays; what it has for debuggers lies where its headers say, and is as long as they say.
        unsafe {
            let base = GetModuleHandleW(core::ptr::null()).addr();
            let (at, size) = directory(base, IMAGE_DIRECTORY_ENTRY_DEBUG)?;
            let all: &[IMAGE_DEBUG_DIRECTORY] = core::slice::from_raw_parts(
                core::ptr::with_exposed_provenance(at),
                size / size_of::<IMAGE_DEBUG_DIRECTORY>(),
            );
            let is = |its: &&IMAGE_DEBUG_DIRECTORY| its.Type == IMAGE_DEBUG_TYPE_CODEVIEW;
            let its = all.iter().find(is)?;
            let at = base + its.AddressOfRawData as usize;
            let its: &[u8] = core::slice::from_raw_parts(
                core::ptr::with_exposed_provenance(at),
                its.SizeOfData as usize,
            );
            // (the number is behind the word for its kind)
            Some(its.strip_prefix(b"RSDS")?.get(..16)?.to_vec())
        }
    }

    /// The text at `at`.
    ///
    /// # Safety
    /// One is there, which ends with a NUL, and stays.
    unsafe fn text<'a>(at: usize) -> &'a CStr {
        // SAFETY: the caller's.
        unsafe { CStr::from_ptr(core::ptr::with_exposed_provenance(at)) }
    }

    /// The table of exports of the module at `base`: its names, each by how far it is from there, and for each its place in the table of addresses; and that one.
    ///
    /// # Safety
    /// As [`directory`]'s; it stays.
    unsafe fn exports<'a>(base: usize) -> Option<(&'a [u32], &'a [u16], &'a [u32])> {
        // SAFETY: the module's own tables, as long as it says.
        unsafe {
            let (at, _) = directory(base, IMAGE_DIRECTORY_ENTRY_EXPORT)?;
            let table: &IMAGE_EXPORT_DIRECTORY = &*core::ptr::with_exposed_provenance(at);
            let named = table.NumberOfNames as usize;
            if named == 0 {
                return None;
            }
            /// A table of the module's.
            ///
            /// # Safety
            /// `n` of them lie at `at`, and stay.
            unsafe fn of<'a, T>(at: usize, n: usize) -> &'a [T] {
                // SAFETY: the caller's.
                unsafe { core::slice::from_raw_parts(core::ptr::with_exposed_provenance(at), n) }
            }
            Some((
                of(base + table.AddressOfNames as usize, named),
                of(base + table.AddressOfNameOrdinals as usize, named),
                of(
                    base + table.AddressOfFunctions as usize,
                    table.NumberOfFunctions as usize,
                ),
            ))
        }
    }

    /// As [`super::exported_name`].
    ///
    /// # Safety
    /// As that one's.
    pub(super) unsafe fn exported_name(base: *const c_void, number: usize) -> &'static CStr {
        let base = base.expose_provenance();
        // SAFETY: the caller's.
        unsafe {
            let (names, ..) = exports(base).expect("a library with names");
            text(base + names[number] as usize)
        }
    }

    /// What says of most names that the module at `base` has none of that name.
    ///
    /// # Safety
    /// As [`directory`]'s.
    pub(super) unsafe fn filter(base: usize) -> Filter {
        // SAFETY: the caller's; each name is one of the module's own table.
        let hashes: Vec<u32> = unsafe {
            let names = exports(base).map_or(&[][..], |(names, ..)| names).iter();
            names
                .map(|name| gnu_hash(BEGINS, text(base + *name as usize).to_bytes()))
                .collect()
        };
        Filter::of(&hashes, BEGINS)
    }

    /// What others find in the module at `base`: each name with its address.
    ///
    /// # Safety
    /// As [`directory`]'s.
    pub(super) unsafe fn defines(base: usize) -> Vec<(CString, usize)> {
        // SAFETY: the caller's; each name is one of the module's own table.
        unsafe {
            let Some((names, places, addresses)) = exports(base) else {
                return Vec::new();
            };
            let (table, length) = directory(base, IMAGE_DIRECTORY_ENTRY_EXPORT).unwrap_or_default();
            let each = names.iter().zip(places).filter_map(|(name, place)| {
                let name = text(base + *name as usize);
                let at = base + *addresses.get(usize::from(*place))? as usize;
                // (in the table itself it's no address but the name of one in another module, which the loader follows)
                let at = match (table..table + length).contains(&at) {
                    true => find_in(core::ptr::with_exposed_provenance_mut(base), name).addr(),
                    false => at,
                };
                Some((name.to_owned(), at))
            });
            each.collect()
        }
    }

    /// (what a module has from another one without a name has this bit, and a number)
    const BY_NUMBER: u64 = 1 << 63;

    /// What the module at `base` has from others.
    struct Imports<'a> {
        /// Each place where the loader has written the address of something that has a name there, with the name.
        places: Vec<(&'a CStr, *mut usize)>,
        /// Whether these are all. (Else it has something by its number, or doesn't say any more what it has from one of the others.)
        all: bool,
        /// Whom it has them from: each by its file's name.
        of: Vec<&'a CStr>,
    }

    /// # Safety
    /// As [`directory`]'s; it stays.
    unsafe fn imports<'a>(base: usize) -> Imports<'a> {
        let mut its = Imports {
            places: Vec::new(),
            all: true,
            of: Vec::new(),
        };
        // SAFETY: the module's own tables: one entry for each module that it has something from, up to an empty one; and in each two more, up to a zero: what it's called,
        // behind a number of 2 bytes, and where it is.
        unsafe {
            let Some((at, _)) = directory(base, IMAGE_DIRECTORY_ENTRY_IMPORT) else {
                return its;
            };
            let mut of: *const IMAGE_IMPORT_DESCRIPTOR = core::ptr::with_exposed_provenance(at);
            while (*of).Name != 0 {
                its.of.push(text(base + (*of).Name as usize));
                let names = (*of).Anonymous.OriginalFirstThunk as usize;
                let mut name = core::ptr::with_exposed_provenance::<u64>(base + names);
                let first = base + (*of).FirstThunk as usize;
                let mut place = core::ptr::with_exposed_provenance_mut::<usize>(first);
                its.all &= names != 0;
                while names != 0 && *name != 0 {
                    match *name & BY_NUMBER == 0 {
                        true => its.places.push((text(base + *name as usize + 2), place)),
                        false => its.all = false,
                    }
                    (name, place) = (name.add(1), place.add(1));
                }
                of = of.add(1);
            }
        }
        its
    }

    /// What the module `o` is called, and what it's linked with. (A name that the system has for several files of its own, `api-ms-win-…`, is no module's. Windows takes names in letters of either case for one.)
    pub(super) fn says(o: &Object) -> Says {
        let _held = o.hold();
        let name = |name: &[u8]| name.to_ascii_lowercase();
        let file = o.name.to_bytes().rsplit(|b| *b == b'\\').next();
        // SAFETY: a module that's held, or that was there as the process began and stays.
        let of = unsafe { imports(o.base) }.of;
        Says {
            name: file.map(name).unwrap_or_default(),
            needs: of.iter().map(|of| name(of.to_bytes())).collect(),
        }
    }

    /// As [`Object::asks_for`], of the module at `base`. (One that has another one loaded at its first call asks the loader for that by itself.)
    ///
    /// # Safety
    /// As [`directory`]'s.
    pub(super) unsafe fn asks_for(base: usize) -> Option<Vec<u8>> {
        // SAFETY: the caller's.
        let its = unsafe { imports(base) };
        let names = its.places.iter().map(|(name, _)| name.to_bytes_with_nul());
        its.all.then(|| names.flatten().copied().collect())
    }

    /// See [`super::names_in`]: [`imports`], of a file.
    pub(super) fn names_in(path: &std::path::Path) -> Option<Vec<u8>> {
        use core::mem::offset_of;
        use windows_sys::Win32::System::Diagnostics::Debug::{
            IMAGE_NT_OPTIONAL_HDR64_MAGIC, IMAGE_SECTION_HEADER,
        };
        use windows_sys::Win32::System::SystemInformation::IMAGE_FILE_MACHINE_AMD64;
        use windows_sys::Win32::System::SystemServices::{IMAGE_DOS_SIGNATURE, IMAGE_NT_SIGNATURE};
        /// What's at `at` in `file`.
        ///
        /// # Safety
        /// Any bytes are a `T`.
        unsafe fn read<T>(file: &[u8], at: usize) -> Option<T> {
            let its = file.get(at..)?.get(..size_of::<T>())?;
            // SAFETY: as many bytes as it has, and the caller's.
            Some(unsafe { its.as_ptr().cast::<T>().read_unaligned() })
        }
        let file = std::fs::read(path).ok()?;
        // SAFETY: plain C structs of numbers, and a number.
        unsafe {
            let dos: IMAGE_DOS_HEADER = read(&file, 0)?;
            let head = usize::try_from(dos.e_lfanew).ok()?;
            let its: IMAGE_NT_HEADERS64 = read(&file, head)?;
            if dos.e_magic != IMAGE_DOS_SIGNATURE
                || its.Signature != IMAGE_NT_SIGNATURE
                || its.FileHeader.Machine != IMAGE_FILE_MACHINE_AMD64
                || its.OptionalHeader.Magic != IMAGE_NT_OPTIONAL_HDR64_MAGIC
            {
                return None;
            }
            let sections = head
                + offset_of!(IMAGE_NT_HEADERS64, OptionalHeader)
                + usize::from(its.FileHeader.SizeOfOptionalHeader);
            let section = |i: u16| {
                let at = sections + usize::from(i) * size_of::<IMAGE_SECTION_HEADER>();
                read::<IMAGE_SECTION_HEADER>(&file, at)
            };
            let sections = (0..its.FileHeader.NumberOfSections).map(section);
            let sections: Vec<IMAGE_SECTION_HEADER> = sections.collect::<Option<_>>()?;
            // (what's `at` bytes behind the module's beginning once it's loaded: where it is in the file)
            let place = |at: u32| {
                let behind = |s: &IMAGE_SECTION_HEADER| at.checked_sub(s.VirtualAddress);
                let has =
                    |s: &&IMAGE_SECTION_HEADER| behind(s).is_some_and(|n| n < s.SizeOfRawData);
                let its = sections.iter().find(has)?;
                Some(its.PointerToRawData as usize + behind(its)? as usize)
            };
            let table = its.OptionalHeader.DataDirectory[usize::from(IMAGE_DIRECTORY_ENTRY_IMPORT)];
            let mut all = Vec::new();
            if table.VirtualAddress == 0 {
                return Some(all);
            }
            let mut of = place(table.VirtualAddress)?;
            loop {
                let its: IMAGE_IMPORT_DESCRIPTOR = read(&file, of)?;
                if its.Name == 0 {
                    return Some(all);
                }
                let names = its.Anonymous.OriginalFirstThunk;
                let mut at = place(Some(names).filter(|names| *names != 0)?)?;
                loop {
                    let name: u64 = read(&file, at)?;
                    if name == 0 {
                        break;
                    }
                    // (by its number: that's none of 32 bits)
                    let name = place(u32::try_from(name).ok()?.checked_add(2)?)?;
                    let name = CStr::from_bytes_until_nul(file.get(name..)?).ok()?;
                    all.extend(name.to_bytes_with_nul());
                    at += size_of::<u64>();
                }
                of += size_of::<IMAGE_IMPORT_DESCRIPTOR>();
            }
        }
    }

    /// As [`Held::bound`], of the module at `base`. (What it's linked with to be loaded when it's first called isn't here.)
    ///
    /// # Safety
    /// As [`directory`]'s.
    pub(super) unsafe fn bound(base: usize) -> Vec<(CString, Leads)> {
        // SAFETY: the caller's; the loader has written each.
        let all = unsafe { imports(base) }.places;
        let mut all: Vec<_> = (all.into_iter())
            // SAFETY: as above.
            .map(|(name, place)| (name.to_owned(), Leads::To(unsafe { place.read_volatile() })))
            .collect();
        all.sort_unstable();
        all.dedup();
        all
    }

    /// As [`Held::lead`], of the module at `base`.
    ///
    /// # Safety
    /// As that one's, and [`directory`]'s.
    pub(super) unsafe fn lead(base: usize, to: &dyn Fn(&CStr) -> Option<usize>) -> bool {
        use core::sync::atomic::AtomicUsize;
        // SAFETY: the caller's.
        let all = unsafe { imports(base) }.places;
        let led = all
            .into_iter()
            .filter_map(|(name, place)| Some((place, to(name)?)));
        for (place, at) in led.collect::<Vec<_>>() {
            let (bytes, mut before) = (size_of::<usize>(), 0);
            // SAFETY: the place's own page, which the loader has written to, may be written to for as long as this takes, and what's there is what the caller says.
            unsafe {
                if VirtualProtect(place.cast(), bytes, PAGE_READWRITE, &mut before) == 0 {
                    return false;
                }
                AtomicUsize::from_ptr(place).store(at, core::sync::atomic::Ordering::Release);
                VirtualProtect(place.cast(), bytes, before, &mut before);
            }
        }
        true
    }

    /// All modules in the order in which a name is looked for: as they were loaded, but for two that Windows' own programs have for a C library, at
    /// the end. (`ntdll` is always the second one, and its `sin`, `pow` and `log` say something else in the last bit than those that a program is
    /// linked with, which are `ucrtbase`'s.) None of [`DOORS`].
    fn as_looked_for() -> Vec<HMODULE> {
        let windows_own = [c"ntdll.dll", c"msvcrt.dll"].map(|name| {
            // SAFETY: a NUL-terminated name; the module isn't held.
            unsafe { GetModuleHandleW(wide(name).as_ptr()) }
        });
        /// (its name, if it can be one of those)
        fn of(module: &LDR_DATA_TABLE_ENTRY) -> (HMODULE, Option<std::ffi::OsString>) {
            use std::os::windows::ffi::OsStringExt as _;
            // SAFETY: the loader's own name for the module.
            let name = unsafe {
                let name = &module.FullDllName;
                core::slice::from_raw_parts(name.Buffer, name.Length as usize / 2)
            };
            let begin = name.iter().rposition(|c| *c == u16::from(b'\\'));
            let name = &name[begin.map_or(0, |at| at + 1)..];
            let is_long_enough = DOORS.iter().any(|door| door.len() == name.len());
            let name = is_long_enough.then(|| std::ffi::OsString::from_wide(name));
            (module.DllBase, name)
        }
        let is_a_door = |(module, name): &(HMODULE, Option<std::ffi::OsString>)| {
            name.as_ref().is_some_and(|name| is_a_door(name, *module))
        };
        let all = each(of).into_iter().filter(|module| !is_a_door(module));
        let mut all: Vec<HMODULE> = all.map(|(module, _)| module).collect();
        all.sort_by_key(|module| windows_own.contains(module));
        all
    }

    pub(super) unsafe fn first(name: &CStr) -> *mut c_void {
        let p = own_table(module_with(first as *const () as usize, false), name);
        if !p.is_null() {
            return p;
        }
        let of = |module: HMODULE| {
            // SAFETY: a module of this process and a NUL-terminated name.
            let p = unsafe { find_in(module, name) };
            (!p.is_null()).then_some(p)
        };
        let found = as_looked_for().into_iter().find_map(of);
        found.unwrap_or(core::ptr::null_mut())
    }
}

#[cfg(windows)]
use pe::{all, base_of, be_told, close, find_in, first, open, open_again, open_named, own_handle};

#[cfg(all(test, windows))]
mod windows_tests {
    use super::*;

    /// spec 015 FR14: a function of the C library's is the one that the program is linked with, whatever Windows' own modules have under its name; and
    /// what they alone have is found, too.
    #[test]
    fn a_c_function_is_the_c_library_s() {
        for (name, file) in [
            (c"sin", "ucrtbase.dll"),
            (c"pow", "ucrtbase.dll"),
            (c"exp2", "ucrtbase.dll"),
            (c"memcpy", "ucrtbase.dll"),
            (c"NtClose", "ntdll.dll"),
        ] {
            let at = of(symbol(name) as usize).expect("in some module").path();
            let at = at.to_string_lossy().to_lowercase();
            assert!(at.ends_with(file), "{name:?} is in {at}");
        }
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    fn named(all: &[Object], name: &str) -> usize {
        let is = |o: &Object| o.name.to_string_lossy().contains(name);
        all.iter().position(is).expect("a library of that name")
    }

    /// spec 003 FR25, spec 015 FR65: an object's own table says what the loader finds in it, and its filter lets every name of
    /// those pass and few others; what a program takes from others is told by its image.
    #[test]
    fn an_object_s_own_table_says_what_the_loader_does() {
        let all = objects();
        assert!(all[0].has(an_object_s_own_table_says_what_the_loader_does as *const () as usize));
        assert_eq!(all[0].name.to_bytes(), b"");
        let c = &all[named(&all, "libc.so")];
        let held = c.hold().expect("the C library is loaded");
        let filter = held.filter(c).expect("its table");
        let dynamic = elf::dynamic_of(c.base).unwrap();
        let names = [
            c"malloc",
            c"puts",
            c"strlen",
            c"environ",
            c"no_such_name",
            c"",
        ];
        for name in names {
            let there = held.symbol(name);
            // SAFETY: the C library is never unloaded.
            let found = unsafe { dynamic.find(name.to_bytes()) }.expect("its table");
            assert_eq!(found.is_some(), c.has(there as usize), "{name:?}");
            assert!(found.is_none() || filter.lets(name.to_bytes()), "{name:?}");
        }
        // (it lets a few pass that aren't there)
        let let_through = |i: &u32| filter.lets(format!("no_such_name_{i}").as_bytes());
        assert!((0..1000).filter(let_through).count() < 200);
        assert_eq!(gnu_hash(BEGINS, b"printf"), 0x156b_2bb8);
        // (what the loader's slow question says, which goes through the whole table of an object's symbols)
        for name in [
            c"malloc",
            c"environ",
            c"dl_iterate_phdr",
            c"_Unwind_Backtrace",
        ] {
            let p = symbol(name);
            // SAFETY: a question about an address, and a plain C struct that it fills in.
            let base = unsafe {
                let mut info: libc::Dl_info = core::mem::zeroed();
                assert_ne!(libc::dladdr(p, &mut info), 0, "{name:?}");
                info.dli_fbase as usize
            };
            let of = all.iter().find(|o| o.has(p as usize)).expect("an object's");
            assert_eq!(of.base, base, "{name:?}");
        }
        assert_eq!(symbol(c"malloc"), held.symbol(c"malloc"));
        assert!(c.has(symbol(c"malloc") as usize) && !all[0].has(symbol(c"malloc") as usize));
        assert_eq!(loaded_from(&c.name), Some(c.base));
        assert_eq!(loaded_from(c""), Some(all[0].base));
        // (no library at all: the loader has a word to say about it, which nobody asked for)
        for path in [c"/no/such/library.so", c"/proc/self/maps"] {
            assert_eq!((loaded_from(path), last_error()), (None, None), "{path:?}");
        }
        let elsewhere = Object {
            base: c.base + 4096,
            ..c.clone()
        };
        assert!(elsewhere.hold().is_none(), "another one of that name");
        assert!(
            is_own_code(named as *const () as usize) && !is_own_code(symbol(c"malloc") as usize)
        );
        // (its own `malloc` and what the program's loader gives it; no name twice for one thing, and each one is somewhere, but for
        // a few that need not be)
        let taken = held.bound(c).expect("what it was bound by");
        let its = [Leads::To(symbol(c"malloc") as usize), Leads::AtFirstCall];
        let malloc =
            |(n, leads): &(CString, Leads)| n.to_bytes() == b"malloc" && its.contains(leads);
        assert!(taken.iter().any(malloc), "{taken:?}");
        let missing = taken.iter().filter(|(n, _)| symbol(n).is_null()).count();
        assert!(missing * 2 < taken.len(), "{taken:?}");
        let mut once = taken.clone();
        once.dedup();
        assert_eq!(once.len(), taken.len());
    }

    /// spec 003 FR25: an object needs what those need that it needs, each by its own name, however they go in a circle.
    #[test]
    fn what_an_object_needs_is_followed_through_the_others() {
        let says = |name: &str, needs: &[&str]| Says {
            name: name.into(),
            needs: needs.iter().map(|&need| need.into()).collect(),
        };
        let all = [
            says("", &["a", "gone"]),
            says("preloaded", &["c"]),
            says("a", &["b"]),
            says("b", &["a", "c"]),
            says("c", &[]),
            says("c", &["preloaded"]),
        ];
        assert_eq!(
            needed_by(Some(0), &all),
            [false, false, true, true, true, false]
        );
        assert_eq!(needed_by(Some(4), &all), [false; 6]);
        assert_eq!(needed_by(None, &all), [false; 6]);
    }

    /// spec 003 FR25: what the program needs came with it, and what that needs, and the kernel's own; one that is loaded later
    /// didn't, and is gone from the list once it's closed, but not while it's held.
    #[test]
    fn what_is_loaded_later_did_not_come_with_the_program() {
        let before = objects();
        assert_eq!(
            came_with_this(&before),
            (0..before.len()).map(|i| i != 0).collect::<Vec<_>>(),
            "{before:?}"
        );
        // (one that no program here is linked with)
        let name = c"libz.so.1";
        let handle = load(name, true).expect("this test needs zlib's library");
        let was = changes();
        let with = objects();
        let z = named(&with, "libz.so");
        assert!(!came_with_this(&with)[z]);
        let held = with[z].hold().expect("it is loaded");
        // SAFETY: the handle that was opened.
        unsafe { libc::dlclose(handle) };
        assert!(objects().contains(&with[z]), "held");
        assert!(!held.symbol(c"inflate").is_null());
        drop(held);
        assert!(!objects().contains(&with[z]));
        assert_ne!(changes(), was);
        assert!(with[z].hold().is_none());
        assert_eq!(
            last_error(),
            None,
            "nobody is told of a failure that isn't theirs"
        );
        assert!(load(c"/no/such/library.so", true).is_err_and(|why| why.contains("no/such")));
    }
}

#[cfg(all(test, target_vendor = "apple"))]
mod tests {
    use super::*;

    /// spec 031 FR128, spec 043 FR10: the program is the first one, and known by its own build, also where a library was put into the process, which dyld has in front of it.
    #[test]
    #[allow(deprecated, reason = "as above")]
    fn the_program_is_the_first_whatever_was_put_in_front() {
        const PUT_IN: &str = "DYLD_INSERT_LIBRARIES";
        let here = the_program_is_the_first_whatever_was_put_in_front as *const () as usize;
        let hex = |id: Vec<u8>| id.iter().map(|b| format!("{b:02x}")).collect::<String>();
        let id = hex(build_id().expect("the linker has written it"));
        assert!(objects()[0].has(here), "{:?}", objects()[0]);
        if std::env::var_os(PUT_IN).is_some() {
            // (that it's so: or nothing is asked)
            // SAFETY: a question; the first one is there as long as the process.
            let first = unsafe { libc::_dyld_get_image_header(0).addr() };
            println!(
                "dyld's first is the program: {}",
                first == objects()[0].base
            );
            println!("the build is {id}.");
            return;
        }
        let dir = std::env::temp_dir().join(format!("slean-put-in-front-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let library = dir.join("it.dylib");
        std::fs::write(
            dir.join("it.c"),
            "int nobody_asks_for_it(void) { return 7; }",
        )
        .unwrap();
        let cc = std::process::Command::new("cc")
            .args(["-dynamiclib", "-o"])
            .args([&library, &dir.join("it.c")])
            .status();
        assert!(cc.unwrap().success());
        let test = "objects::tests::the_program_is_the_first_whatever_was_put_in_front";
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env(PUT_IN, &library)
            .output()
            .unwrap();
        std::fs::remove_dir_all(dir).unwrap();
        let said = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{out:?}");
        assert!(
            said.contains(&format!("the build is {id}.")),
            "{id}: {said}"
        );
        // (a program for Intel that was made for macOS before 12 is dyld's first all the same)
        let is_intel = cfg!(target_arch = "x86_64");
        assert!(
            is_intel || said.contains("dyld's first is the program: false"),
            "{said}"
        );
    }

    /// spec 015 FR65: what an image says of its own names is what the loader finds by them, in the system's own images, which lie in one file that has them all, and in
    /// one of a file of its own; and the filter that's made of them lets each of them pass and few others.
    #[test]
    fn an_image_s_own_names_say_what_the_loader_does() {
        // (one that no program here is linked with)
        let handle = load(c"/usr/lib/libz.1.dylib", true).expect("macOS has it");
        let (mut images, mut names, mut asked) = (0, 0, 0);
        for object in objects() {
            let held = object.hold().expect("it is loaded");
            // SAFETY: held.
            let Some(tree) = (unsafe { macho::names(object.base) }) else {
                continue;
            };
            let filter = held.filter(&object).expect("a whole tree");
            let all = trie::tests::names(tree).expect("a whole tree");
            images += 1;
            for name in &all {
                // (the linker's line before each that C can say)
                let Some(name) = name.strip_prefix(b"_") else {
                    continue;
                };
                assert!(filter.lets(name), "{object:?}: {name:?}");
                match tree.find(name) {
                    Some(trie::Export::At(far)) => {
                        let (its, at) = (CString::new(name).unwrap(), object.base + far as usize);
                        // (one that may be in several images is the first one's for the loader)
                        let found = held.symbol(&its).addr();
                        assert!(found == at || !object.has(found), "{its:?} of {object:?}");
                        names += usize::from(found == at);
                    }
                    Some(trie::Export::OnlyTheLoaderKnows) => asked += 1,
                    None => panic!("{name:?} of {object:?}"),
                }
            }
            let nobody_s = |i: &u32| format!("no_such_name_{i}");
            let lets = (0..1000).filter(|i| filter.lets(nobody_s(i).as_bytes()));
            assert!(lets.count() < 100, "{object:?}");
            assert_eq!(tree.find(nobody_s(&1).as_bytes()), None);
        }
        let all = objects();
        let z = all.iter().find(|o| o.path().ends_with("libz.1.dylib"));
        let held = z.unwrap().hold().unwrap();
        assert!(held.filter(z.unwrap()).unwrap().lets(b"inflate"));
        println!("{images} images, {names} names, {asked} that only the loader knows");
        assert!(
            images > 20 && names > 5000,
            "{images} images, {names} names"
        );
        // SAFETY: the handle that was opened.
        unsafe { libc::dlclose(handle) };
    }
}

#[cfg(all(test, windows))]
mod tests {
    use super::*;

    /// spec 044 FR40: code that came with Windows is known as that, whenever its library was loaded: what it does wrong it may take itself. The program's own isn't, nor what's in no library, nor a library from elsewhere.
    #[test]
    fn what_came_with_windows_is_known() {
        let handle = load(c"avrt.dll", true).expect("Windows has it");
        // SAFETY: a library that's loaded.
        let its = unsafe { find_in(handle, c"AvSetMmThreadCharacteristicsW") };
        assert!(is_the_system_s(its.addr()));
        assert!(!is_the_system_s(
            what_came_with_windows_is_known as *const () as usize
        ));
        let made = Box::new(0u8);
        assert!(!is_the_system_s((&raw const *made).addr()));
        // SAFETY: the handle that was opened.
        unsafe { close(handle) };
    }

    /// spec 015 FR18: a module's own tables say what others find in it, what the loader has led each name to that it has from another one, and where that's written, so that it
    /// can be led elsewhere.
    #[test]
    fn a_module_s_own_tables_say_what_the_loader_does() {
        // (one that no other test loads, and that has some of its names from other modules)
        let handle = load(c"mpr.dll", true).expect("Windows has it");
        let all = objects();
        let named = |name: &str| {
            let is =
                |o: &&Object| (o.path().file_name()).is_some_and(|f| f.eq_ignore_ascii_case(name));
            all.iter().find(is).expect("it's loaded")
        };
        for name in ["mpr.dll", "ucrtbase.dll", "kernel32.dll"] {
            let object = named(name);
            let held = object.hold().unwrap();
            let defines = held.defines(object).unwrap();
            assert!(defines.len() > 5, "{name}");
            let filter = held.filter(object).unwrap();
            for (of, at) in &defines {
                assert_eq!(*at, held.symbol(of).addr(), "{of:?} in {name}");
                assert!(filter.lets(of.to_bytes()), "{of:?} in {name}");
            }
            let nobody_s = |i: &u32| filter.lets(format!("no_such_name_{i}").as_bytes());
            assert!((0..1000).filter(nobody_s).count() < 100, "{name}");
            let its = held.symbol(&defines[1].0);
            // SAFETY: a module's base, and a number that one of its names has.
            let second =
                unsafe { exported_name(core::ptr::with_exposed_provenance(object.base), 1) };
            assert_eq!(held.symbol(second), its, "{name}");
        }
        let mpr = named("mpr.dll");
        let held = mpr.hold().unwrap();
        let bound = held.bound(mpr).unwrap();
        assert!(!bound.is_empty());
        let mut once = bound.clone();
        once.dedup_by(|(a, _), (b, _)| a == b);
        assert_eq!(once.len(), bound.len(), "each name leads to one place");
        for (name, leads) in &bound {
            let Leads::To(at) = *leads else {
                panic!("{name:?}: {leads:?}");
            };
            let there = of(at).unwrap_or_else(|| panic!("{name:?} leads nowhere"));
            assert_ne!(there.base, mpr.base, "{name:?}");
        }
        // (nobody calls anything of it here)
        let (name, before) = &bound[bound.len() / 2];
        let to = a_module_s_own_tables_say_what_the_loader_does as *const () as usize;
        // SAFETY: held; and led back before anybody calls it.
        let lead = |at: usize| unsafe { held.lead(mpr, &|n| (n == &**name).then_some(at)) };
        assert!(lead(to));
        let now = held.bound(mpr).unwrap();
        for ((n, is), (_, was)) in now.iter().zip(&bound) {
            let leads = if n == name { Leads::To(to) } else { *was };
            assert_eq!(*is, leads, "{n:?}");
        }
        let Leads::To(was) = *before else {
            unreachable!()
        };
        assert!(lead(was));
        assert_eq!(held.bound(mpr).unwrap(), bound);
        assert!(!all.iter().any(Object::is_a_door));
        drop(held);
        // SAFETY: the handle that was opened.
        unsafe { close(handle) };
    }

    /// spec 015 FR65: Windows' loader tells of each module that comes or goes, and what it has is there for all who ask, whatever others load meanwhile.
    #[test]
    fn the_loader_tells_of_what_comes_and_goes() {
        // (other tests load libraries and let them go)
        let test = "objects::tests::the_loader_tells_of_what_comes_and_goes";
        if !crate::tests::goes_on_alone(test) {
            return;
        }
        let here = the_loader_tells_of_what_comes_and_goes as *const () as usize;
        let (was, before) = (changes(), objects());
        // (0 is what one gets who asks before the loader has been asked to tell)
        assert_ne!(was, (0, 0));
        let program = std::env::current_exe().unwrap();
        assert!(before[0].has(here) && before[0].path().file_name() == program.file_name());
        // (other tests load some beside this one)
        let again = objects();
        assert!(changes() != was || again == before, "{again:?}\n{before:?}");
        let is_there = |all: &[Object], name: &str| {
            let is = |o: &Object| {
                o.path()
                    .file_name()
                    .is_some_and(|f| f.eq_ignore_ascii_case(name))
            };
            all.iter().any(is)
        };
        assert!(!is_there(&before, "version.dll"));
        for _ in 0..3 {
            let handle = load(c"version.dll", true).expect("Windows has it");
            let (now, with) = (changes(), objects());
            assert!(now != was && is_there(&with, "version.dll"));
            // SAFETY: the handle that was opened.
            unsafe { close(handle) };
            assert!(changes() != now && !is_there(&objects(), "version.dll"));
        }
        // and while others load and unload
        let before = std::sync::Arc::new(before);
        let threads = [(); 8].map(|()| {
            let before = before.clone();
            std::thread::spawn(move || {
                for _ in 0..200 {
                    let all = objects();
                    assert!(before.iter().all(|o| all.contains(o)), "{all:?}");
                    assert!(!symbol(c"malloc").is_null());
                }
            })
        });
        while threads.iter().any(|t| !t.is_finished()) {
            for name in [c"version.dll", c"winmm.dll", c"dnsapi.dll"] {
                let handle = load(name, true).expect("Windows has it");
                // SAFETY: as above.
                unsafe { close(handle) };
            }
        }
        threads.into_iter().for_each(|t| t.join().unwrap());
    }
}
