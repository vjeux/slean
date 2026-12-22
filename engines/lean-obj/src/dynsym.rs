//! The dynamic symbols of slean's own object (the executable, or the shared library it runs
//! from), looked up through that object's GNU hash table (spec 002 FR22): what
//! `dlsym(RTLD_DEFAULT, name)` does for a symbol the object defines, without the
//! error handling scaffold `dlsym` sets up around each lookup (`_dlerror_run`,
//! `_dl_catch_exception`). The ports' initializers resolve their init functions by name
//! (`port::resolve`), the image loader its slots and closures' functions, and the interpreter the
//! symbols it binds; with `dlsym` the start-up's lookups were about 1.6% of a no-image
//! `import Lean`'s instructions (Dec 11, when each start-up also looked up ~17,000 compiled
//! originals, since deleted).
//!
//! The table is found once, from the `PT_DYNAMIC` segment of the object this code is in: the
//! executable, or the shared library slean runs from when another program links it (reverse FFI,
//! spec 035 FR10), whose ports are its own and not the executable's. It is used only where
//! it finds what `dlsym` finds for a symbol every slean binary exports. A name the table lacks,
//! or an object without a GNU hash table, is the caller's to look up with `dlsym`
//! ([`dlsym_addr`]). On macOS (Mach-O: no GNU hash table, no `dl_iterate_phdr`) [`lookup`] finds
//! nothing and every lookup is `dlsym`'s.

#[cfg(any(target_os = "linux", windows))]
use slean_base::sync::OnceLock;
#[cfg(target_os = "linux")]
use std::ffi::c_char;
#[cfg(target_os = "linux")]
use std::ffi::c_int;
use std::ffi::{CStr, c_void};

/// `RTLD_DEFAULT`, the handle `dlsym` searches the process's global symbols with: null with
/// glibc, `(void *)-2` on macOS.
#[cfg(not(target_os = "macos"))]
pub const RTLD_DEFAULT: *mut c_void = std::ptr::null_mut();
/// `RTLD_DEFAULT`, the handle `dlsym` searches the process's global symbols with: null with
/// glibc, `(void *)-2` on macOS.
#[cfg(target_os = "macos")]
pub const RTLD_DEFAULT: *mut c_void = std::ptr::without_provenance_mut(usize::MAX - 1);

#[cfg(target_os = "linux")]
const PT_LOAD: u32 = 1;
#[cfg(target_os = "linux")]
const PT_DYNAMIC: u32 = 2;
#[cfg(target_os = "linux")]
const PF_X: u32 = 1;
#[cfg(target_os = "linux")]
const DT_NULL: i64 = 0;
#[cfg(target_os = "linux")]
const DT_STRTAB: i64 = 5;
#[cfg(target_os = "linux")]
const DT_SYMTAB: i64 = 6;
#[cfg(target_os = "linux")]
const DT_GNU_HASH: i64 = 0x6fff_fef5;
#[cfg(target_os = "linux")]
const SHN_UNDEF: u16 = 0;

#[cfg(target_os = "linux")]
#[repr(C)]
struct DlPhdrInfo {
    dlpi_addr: usize,
    dlpi_name: *const c_char,
    dlpi_phdr: *const Elf64Phdr,
    dlpi_phnum: u16,
}

#[cfg(target_os = "linux")]
#[repr(C)]
struct Elf64Phdr {
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_paddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
}

#[cfg(target_os = "linux")]
#[repr(C)]
struct Elf64Dyn {
    d_tag: i64,
    d_val: u64,
}

#[cfg(target_os = "linux")]
#[repr(C)]
struct Elf64Sym {
    st_name: u32,
    st_info: u8,
    st_other: u8,
    st_shndx: u16,
    st_value: u64,
    st_size: u64,
}

#[cfg(unix)]
unsafe extern "C" {
    #[cfg(target_os = "linux")]
    fn dl_iterate_phdr(
        callback: unsafe extern "C" fn(*mut DlPhdrInfo, usize, *mut c_void) -> c_int,
        data: *mut c_void,
    ) -> c_int;
    fn dlsym(handle: *mut c_void, symbol: *const std::ffi::c_char) -> *mut c_void;
}

/// Slean's own object's GNU hash table, symbol table and string table (addresses in the
/// process).
#[cfg(target_os = "linux")]
struct Table {
    bias: usize,
    symtab: *const Elf64Sym,
    strtab: *const u8,
    nbuckets: u32,
    symoffset: u32,
    bloom_size: u32,
    bloom_shift: u32,
    bloom: *const u64,
    buckets: *const u32,
    chain: *const u32,
}

// SAFETY: the tables are the object's read-only mapped data, valid for the whole process (slean
// is never unloaded).
#[cfg(target_os = "linux")]
unsafe impl Send for Table {}
// SAFETY: as above; they are only read.
#[cfg(target_os = "linux")]
unsafe impl Sync for Table {}

/// What [`own_object`] looks for: the object whose loaded segments hold `addr` (an address of this
/// code), and the tables it found there.
#[cfg(target_os = "linux")]
struct Search {
    addr: usize,
    /// The object's code: from its first executable segment's start to its last one's end.
    code: std::ops::Range<usize>,
    out: Option<Table>,
}

/// `dl_iterate_phdr`'s callback: skips each object until the one holding this code (the
/// executable, or the shared library slean runs from inside another program: reverse FFI, spec 035
/// FR10), whose tables it writes to `data` (a [`Search`]), from its dynamic section; that object
/// stops the iteration.
#[cfg(target_os = "linux")]
unsafe extern "C" fn own_object(info: *mut DlPhdrInfo, _size: usize, data: *mut c_void) -> c_int {
    // SAFETY: `data` is the `Search` `table` passes and `info` the reported object, which is
    // loaded: its program headers, dynamic section (ending with `DT_NULL`) and hash table are
    // mapped.
    unsafe {
        let info = &*info;
        let search = &mut *(data as *mut Search);
        let bias = info.dlpi_addr;
        let phdrs = std::slice::from_raw_parts(info.dlpi_phdr, info.dlpi_phnum as usize);
        let holds = phdrs.iter().any(|p| {
            let start = bias.wrapping_add(p.p_vaddr as usize);
            p.p_type == PT_LOAD
                && (start..start.wrapping_add(p.p_memsz as usize)).contains(&search.addr)
        });
        if !holds {
            return 0;
        }
        for p in phdrs {
            if p.p_type == PT_LOAD && p.p_flags & PF_X != 0 {
                let start = bias.wrapping_add(p.p_vaddr as usize);
                let end = start.wrapping_add(p.p_memsz as usize);
                search.code = if search.code.is_empty() {
                    start..end
                } else {
                    search.code.start.min(start)..search.code.end.max(end)
                };
            }
        }
        search.out = table_of(info);
    }
    1
}

/// The tables of the loaded object `info` reports, from its dynamic section: `None` when it has no
/// GNU hash table.
///
/// # Safety
/// `info` is an object `dl_iterate_phdr` reports, which is loaded: its program headers, dynamic
/// section (ending with `DT_NULL`) and hash table are mapped.
#[cfg(target_os = "linux")]
unsafe fn table_of(info: &DlPhdrInfo) -> Option<Table> {
    // SAFETY: as the caller promises.
    unsafe {
        let bias = info.dlpi_addr;
        let phdrs = std::slice::from_raw_parts(info.dlpi_phdr, info.dlpi_phnum as usize);
        let dynamic = phdrs.iter().find(|p| p.p_type == PT_DYNAMIC)?;
        let mut d = (bias + dynamic.p_vaddr as usize) as *const Elf64Dyn;
        let (mut gnu_hash, mut symtab, mut strtab) = (0u64, 0u64, 0u64);
        loop {
            match (*d).d_tag {
                DT_NULL => break,
                DT_GNU_HASH => gnu_hash = (*d).d_val,
                DT_SYMTAB => symtab = (*d).d_val,
                DT_STRTAB => strtab = (*d).d_val,
                _ => {}
            }
            d = d.add(1);
        }
        if gnu_hash == 0 || symtab == 0 || strtab == 0 {
            return None;
        }
        // The dynamic linker relocates these entries for a position-independent executable; a
        // value below the load address is still the link-time address.
        let at = |a: u64| {
            let a = a as usize;
            if a < bias { a + bias } else { a }
        };
        let h = at(gnu_hash) as *const u32;
        let (nbuckets, symoffset, bloom_size, bloom_shift) = (*h, *h.add(1), *h.add(2), *h.add(3));
        if nbuckets == 0 || bloom_size == 0 {
            return None;
        }
        let bloom = h.add(4) as *const u64;
        let buckets = bloom.add(bloom_size as usize) as *const u32;
        let chain = buckets.add(nbuckets as usize);
        Some(Table {
            bias,
            symtab: at(symtab) as *const Elf64Sym,
            strtab: at(strtab) as *const u8,
            nbuckets,
            symoffset,
            bloom_size,
            bloom_shift,
            bloom,
            buckets,
            chain,
        })
    }
}

/// Process-wide symbol lookup (`dlsym(RTLD_DEFAULT, name)` on Unix; `GetProcAddress` across the
/// current executable and loaded modules on Windows). Returns 0 when the process has no such symbol.
pub fn dlsym_addr(name: &CStr) -> usize {
    #[cfg(unix)]
    // SAFETY: an RTLD_DEFAULT lookup of a NUL-terminated name; resolving only.
    unsafe {
        dlsym(RTLD_DEFAULT, name.as_ptr()) as usize
    }
    #[cfg(windows)]
    // SAFETY: queries the current executable and loaded modules with a NUL-terminated name.
    unsafe {
        slean_rt::lookup_process_symbol(name) as usize
    }
}

/// macOS and Windows have no ELF GNU hash table: every lookup uses [`dlsym_addr`].
#[cfg(not(target_os = "linux"))]
pub fn lookup(_name: &[u8]) -> Option<usize> {
    None
}

/// Whether [`lookup`] has the GNU hash table of slean's own object (Linux ELF only).
#[cfg(not(target_os = "linux"))]
pub fn has_table() -> bool {
    false
}

/// Whether [`lookup`] has the GNU hash table of slean's own object.
#[cfg(target_os = "linux")]
pub fn has_table() -> bool {
    table().is_some()
}

/// The object that holds this code.
#[cfg(target_os = "linux")]
fn search_own() -> Search {
    let mut search = Search {
        addr: own_object as *const () as usize,
        code: 0..0,
        out: None,
    };
    // SAFETY: `own_object` only writes the `Search` it is given.
    unsafe { dl_iterate_phdr(own_object, &mut search as *mut Search as *mut c_void) };
    search
}

/// Whether the function at `fun` is in the object that holds slean's own code (its executable, or the
/// library slean runs from): code slean's compiler made at run time, a user's library's and the
/// system's are elsewhere. An address of the object need not be slean's own work: the interpreter's
/// stubs run a user's declarations. Where the object isn't found (macOS, Windows), nothing is.
#[inline]
pub fn is_own_code(fun: usize) -> bool {
    static CODE: OnceLock<std::ops::Range<usize>> = OnceLock::new();
    CODE.get_or_init(own_code).contains(&fun)
}

#[cfg(target_os = "linux")]
fn own_code() -> std::ops::Range<usize> {
    search_own().code
}

#[cfg(not(target_os = "linux"))]
fn own_code() -> std::ops::Range<usize> {
    0..0
}

#[cfg(target_os = "linux")]
fn table() -> Option<&'static Table> {
    static T: OnceLock<Option<Table>> = OnceLock::new();
    T.get_or_init(|| {
        let t = search_own().out;
        // The table is used only where it finds what `dlsym` finds for a symbol every slean
        // binary exports, its `main` (a positive control on the load address and the table's
        // layout).
        let probe = c"main";
        let expected = dlsym_addr(probe);
        match &t {
            Some(table) if expected != 0 && find(table, probe.to_bytes()) == Some(expected) => t,
            _ => None,
        }
    })
    .as_ref()
}

/// The GNU hash of a symbol name (`dl_new_hash`).
#[cfg(target_os = "linux")]
fn gnu_hash(name: &[u8]) -> u32 {
    name.iter()
        .fold(5381u32, |h, &c| h.wrapping_mul(33).wrapping_add(c as u32))
}

/// The address of the symbol `name` slean's own object defines, through its GNU hash table: `None`
/// when the table says it has none (or there is no table).
#[cfg(target_os = "linux")]
pub fn lookup(name: &[u8]) -> Option<usize> {
    find(table()?, name)
}

/// `name`'s address in table `t`.
#[cfg(target_os = "linux")]
fn find(t: &Table, name: &[u8]) -> Option<usize> {
    let h = gnu_hash(name);
    // SAFETY: indices stay within the hash table's bloom words, buckets and chain (sized by its
    // header), and within the symbol table the chain indexes; names are NUL-terminated.
    unsafe {
        let word = *t.bloom.add(((h / 64) % t.bloom_size) as usize);
        let mask = (1u64 << (h % 64)) | (1u64 << ((h >> t.bloom_shift) % 64));
        if word & mask != mask {
            return None;
        }
        let mut i = *t.buckets.add((h % t.nbuckets) as usize);
        if i < t.symoffset {
            return None;
        }
        // A chain ends with an odd hash; one that runs on this long is malformed: `None`, so the
        // caller asks `dlsym` instead of trusting it.
        for _ in 0..MAX_CHAIN {
            let h2 = *t.chain.add((i - t.symoffset) as usize);
            if (h | 1) == (h2 | 1) {
                let sym = &*t.symtab.add(i as usize);
                let s = t.strtab.add(sym.st_name as usize);
                if sym.st_shndx != SHN_UNDEF
                    && std::slice::from_raw_parts(s, name.len()) == name
                    && *s.add(name.len()) == 0
                {
                    return Some(t.bias + sym.st_value as usize);
                }
            }
            if h2 & 1 != 0 {
                return None;
            }
            i += 1;
        }
        None
    }
}

/// spec 015 FR65: whether the loaded shared object whose file is `path` (canonical) surely lacks
/// the dynamic symbol `name`, through its own GNU hash table, as [`lookup`] answers for slean's
/// object: `None` when no loaded object has that file, it has no table, or its table did not
/// find one of its own symbols where `dlsym(RTLD_DEFAULT, …)` finds it (a positive control on the
/// table and on the object's symbols being the process's); the caller then asks `dlsym`.
#[cfg(target_os = "linux")]
pub fn object_lacks(path: &std::path::Path, name: &[u8]) -> Option<bool> {
    type Tables = slean_base::sync::RwLock<
        std::collections::HashMap<std::path::PathBuf, Option<&'static Table>>,
    >;
    static TABLES: OnceLock<Tables> = OnceLock::new();
    let tables = TABLES.get_or_init(Default::default);
    let known = tables
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .get(path)
        .copied();
    let table = match known {
        Some(t) => t,
        None => {
            let t = object_table(path).map(|t| &*Box::leak(Box::new(t)));
            tables
                .write()
                .unwrap_or_else(|e| e.into_inner())
                .insert(path.to_path_buf(), t);
            t
        }
    };
    Some(find(table?, name).is_none())
}

/// macOS and Windows have no ELF GNU hash table: nothing is known of an object's symbols.
#[cfg(not(target_os = "linux"))]
pub fn object_lacks(_path: &std::path::Path, _name: &[u8]) -> Option<bool> {
    None
}

/// What [`object_at`] looks for: the loaded object whose file is `path`, and its tables.
#[cfg(target_os = "linux")]
struct PathSearch<'a> {
    path: &'a std::path::Path,
    out: Option<Table>,
}

/// `dl_iterate_phdr`'s callback: skips each object until the one whose file is the [`PathSearch`]'s
/// (its name as loaded, made canonical), whose tables it writes there; that object stops the
/// iteration.
#[cfg(target_os = "linux")]
unsafe extern "C" fn object_at(info: *mut DlPhdrInfo, _size: usize, data: *mut c_void) -> c_int {
    // SAFETY: `data` is the `PathSearch` `object_table` passes and `info` a loaded object, whose
    // name is a NUL-terminated string (empty for the executable).
    unsafe {
        let info = &*info;
        let search = &mut *(data as *mut PathSearch<'_>);
        if info.dlpi_name.is_null() {
            return 0;
        }
        let Ok(name) = CStr::from_ptr(info.dlpi_name).to_str() else {
            return 0;
        };
        if name.is_empty() || std::fs::canonicalize(name).ok().as_deref() != Some(search.path) {
            return 0;
        }
        search.out = table_of(info);
    }
    1
}

/// The tables of the loaded object whose file is `path`, when one of its own symbols is where
/// `dlsym` finds it (see [`object_lacks`]).
#[cfg(target_os = "linux")]
fn object_table(path: &std::path::Path) -> Option<Table> {
    let mut search = PathSearch { path, out: None };
    // SAFETY: `object_at` only writes the `PathSearch` it is given.
    unsafe { dl_iterate_phdr(object_at, &mut search as *mut PathSearch<'_> as *mut c_void) };
    let t = search.out?;
    // A few of its hashed symbols (each bucket's first): one found where `dlsym` finds it shows the
    // table read right and the object's symbols the process's (an object opened `RTLD_LOCAL` has
    // none `dlsym` finds; another object's definition of the same name comes first).
    let control = (0..t.nbuckets.min(64)).any(|b| {
        // SAFETY: a bucket of the table, and a symbol the chain indexes (see `find`).
        unsafe {
            let i = *t.buckets.add(b as usize);
            if i < t.symoffset {
                return false;
            }
            let sym = &*t.symtab.add(i as usize);
            let name = CStr::from_ptr(t.strtab.add(sym.st_name as usize).cast());
            sym.st_shndx != SHN_UNDEF
                && find(&t, name.to_bytes()) == Some(t.bias + sym.st_value as usize)
                && dlsym_addr(name) == t.bias + sym.st_value as usize
        }
    });
    control.then_some(t)
}

/// The longest hash chain a well-formed table has (its symbols spread over its buckets).
#[cfg(target_os = "linux")]
const MAX_CHAIN: usize = 1 << 16;

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    /// spec 002 FR22: `dl_new_hash` (tests/dynsym.rs compares the lookup with `dlsym`).
    #[test]
    fn gnu_hash_is_dl_new_hash() {
        assert_eq!(gnu_hash(b""), 5381);
        assert_eq!(gnu_hash(b"printf"), 0x156b_2bb8);
        assert_eq!(lookup(b"slean_dynsym_no_such_symbol_anywhere"), None);
    }
}
