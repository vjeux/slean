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

#[cfg(target_os = "linux")]
use std::ffi::c_char;
#[cfg(target_os = "linux")]
use std::ffi::c_int;
use std::ffi::{CStr, c_void};
#[cfg(any(target_os = "linux", windows))]
use std::sync::OnceLock;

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
        let out = &mut search.out;
        let Some(dynamic) = phdrs.iter().find(|p| p.p_type == PT_DYNAMIC) else {
            return 1;
        };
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
            return 1;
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
            return 1;
        }
        let bloom = h.add(4) as *const u64;
        let buckets = bloom.add(bloom_size as usize) as *const u32;
        let chain = buckets.add(nbuckets as usize);
        *out = Some(Table {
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
        });
    }
    1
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

/// spec 011 FR33 (Windows): the Lean-ABI symbols of slean's own image (the executable, or
/// libleanshared.dll), each by run-time address and name, and whether it lies in a writable data
/// section (an object global's slot, FR34): slean-rt-core's in-process table (`slean_win_syms`,
/// spec 035 FR11), which [`dlsym_addr`] searches by name, read once.
#[cfg(windows)]
pub fn own_symbols() -> &'static [(usize, String, bool)] {
    static T: OnceLock<Vec<(usize, String, bool)>> = OnceLock::new();
    T.get_or_init(slean_rt::process_symbol_table)
}

/// spec 011 FR34: the word the 8-byte slot at `addr` holds now (an object global's, or a scalar
/// one's), read atomically (a concurrent store to the global is no data race).
///
/// # Safety
/// `addr` is 8-aligned in a data section of an image the process keeps loaded (the page holding it
/// is mapped and readable, and an aligned word never crosses a page).
pub unsafe fn slot_word(addr: usize) -> usize {
    // SAFETY: the caller's contract: `addr` is an aligned word of a mapped, readable data page.
    unsafe {
        (*(addr as *const core::sync::atomic::AtomicUsize))
            .load(std::sync::atomic::Ordering::Acquire)
    }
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

#[cfg(target_os = "linux")]
fn table() -> Option<&'static Table> {
    static T: OnceLock<Option<Table>> = OnceLock::new();
    T.get_or_init(|| {
        let mut search = Search {
            addr: own_object as *const () as usize,
            out: None,
        };
        // SAFETY: `own_object` only writes the `Search` it is given.
        unsafe { dl_iterate_phdr(own_object, &mut search as *mut Search as *mut c_void) };
        let t = search.out;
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

/// spec 011 FR19: the 8-byte data objects slean's own object exports (the slots of its object
/// globals, `l_*`, and of its 64-bit scalar ones): each name, address and the word it holds now.
/// Empty without the GNU hash table (macOS, Windows).
#[cfg(target_os = "linux")]
pub fn object_slots() -> Vec<(&'static [u8], usize, usize)> {
    const STT_OBJECT: u8 = 1;
    let Some(t) = table() else {
        return Vec::new();
    };
    let mut out = Vec::new();
    // SAFETY: every symbol the hash table covers is visited through its buckets and chains, within
    // the bounds its header sizes (a chain ends with an odd hash); names are NUL-terminated strings
    // of the mapped string table, which lives as long as the process; a defined 8-byte data object
    // is mapped and aligned for the process, and read atomically (a concurrent store to the global
    // is no data race).
    unsafe {
        for b in 0..t.nbuckets as usize {
            let mut i = *t.buckets.add(b);
            if i < t.symoffset {
                continue;
            }
            for _ in 0..MAX_CHAIN {
                let sym = &*t.symtab.add(i as usize);
                if sym.st_shndx != SHN_UNDEF && sym.st_info & 0xf == STT_OBJECT && sym.st_size == 8
                {
                    let name = CStr::from_ptr(t.strtab.add(sym.st_name as usize) as *const c_char);
                    let addr = t.bias + sym.st_value as usize;
                    let word = (*(addr as *const core::sync::atomic::AtomicUsize))
                        .load(std::sync::atomic::Ordering::Acquire);
                    out.push((name.to_bytes(), addr, word));
                }
                if *t.chain.add((i - t.symoffset) as usize) & 1 == 1 {
                    break;
                }
                i += 1;
            }
        }
    }
    out
}

/// spec 011 FR19: no exported slots without the GNU hash table.
#[cfg(not(target_os = "linux"))]
pub fn object_slots() -> Vec<(&'static [u8], usize, usize)> {
    Vec::new()
}

/// spec 011 FR19: the object the object global at `addr` holds, with a new reference (`None`
/// when its slot holds null).
///
/// # Safety
/// `addr` is the slot of an object global (`lean_object *`, initialized), not of a scalar one.
pub unsafe fn slot_obj(addr: usize) -> Option<crate::Obj> {
    // SAFETY: the caller's contract: `addr` is an initialized object global's slot (mapped and
    // aligned, read atomically), holding a live object or a scalar, which globals keep alive for the
    // process; the new reference is the returned `Obj`'s.
    unsafe {
        let w = (*(addr as *const core::sync::atomic::AtomicUsize))
            .load(std::sync::atomic::Ordering::Acquire);
        (w != 0).then(|| {
            let o = w as *mut slean_rt::lean::lean_object;
            slean_rt::lean::lean_inc(o);
            crate::Obj::from_raw(o)
        })
    }
}
