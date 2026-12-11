//! The running executable's dynamic symbols, looked up through its own GNU hash table: what
//! `dlsym(RTLD_DEFAULT, name)` does for a symbol the executable defines, without the error
//! handling scaffold `dlsym` sets up around each lookup (`_dlerror_run`, `_dl_catch_exception`).
//! The ports' initializers resolve the compiled originals (`slean_lean_<symbol>`) by name, about
//! 17,000 of them per process (`import Lean`, Dec 11: 12,615 `original_global`, 4,206
//! `set_original_global`, 460 `original_addr` calls), which `dlsym` made about 1.6% of a
//! no-image `import Lean`'s instructions.
//!
//! The table is found once, from the executable's `PT_DYNAMIC` segment (`dl_iterate_phdr`
//! reports the executable first). A name the table lacks, or an executable without a GNU hash
//! table, falls back to `dlsym`.

use std::ffi::{c_char, c_int, c_void};
use std::sync::OnceLock;

const PT_DYNAMIC: u32 = 2;
const DT_NULL: i64 = 0;
const DT_STRTAB: i64 = 5;
const DT_SYMTAB: i64 = 6;
const DT_GNU_HASH: i64 = 0x6fff_fef5;
const SHN_UNDEF: u16 = 0;

#[repr(C)]
struct DlPhdrInfo {
    dlpi_addr: usize,
    dlpi_name: *const c_char,
    dlpi_phdr: *const Elf64Phdr,
    dlpi_phnum: u16,
}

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

#[repr(C)]
struct Elf64Dyn {
    d_tag: i64,
    d_val: u64,
}

#[repr(C)]
struct Elf64Sym {
    st_name: u32,
    st_info: u8,
    st_other: u8,
    st_shndx: u16,
    st_value: u64,
    st_size: u64,
}

unsafe extern "C" {
    fn dl_iterate_phdr(
        callback: unsafe extern "C" fn(*mut DlPhdrInfo, usize, *mut c_void) -> c_int,
        data: *mut c_void,
    ) -> c_int;
}

/// The executable's GNU hash table, symbol table and string table (addresses in the process).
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

// SAFETY: the tables are the executable's read-only mapped data, valid for the whole process.
unsafe impl Send for Table {}
// SAFETY: as above; they are only read.
unsafe impl Sync for Table {}

/// `dl_iterate_phdr`'s callback: the first object it reports is the executable.
unsafe extern "C" fn executable(info: *mut DlPhdrInfo, _size: usize, data: *mut c_void) -> c_int {
    // SAFETY: `data` is the `Option<Table>` `table` passes; `info` is the reported object.
    unsafe {
        *(data as *mut Option<Table>) = table_of(&*info);
    }
    1
}

/// The tables of the object `info` describes, from its dynamic section.
///
/// # Safety
/// `info` is a `dl_iterate_phdr` report of a loaded object.
unsafe fn table_of(info: &DlPhdrInfo) -> Option<Table> {
    // SAFETY: the object's program headers, dynamic section and hash table are mapped (it is
    // loaded); the dynamic section ends with `DT_NULL`.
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

fn table() -> Option<&'static Table> {
    static T: OnceLock<Option<Table>> = OnceLock::new();
    T.get_or_init(|| {
        let mut t: Option<Table> = None;
        // SAFETY: `executable` writes the `Option<Table>` it is given.
        unsafe { dl_iterate_phdr(executable, &mut t as *mut Option<Table> as *mut c_void) };
        // The table is used only where it finds what `dlsym` finds for a symbol every slean
        // binary exports (a positive control on the load address and the table's layout).
        let probe = c"lean_initialize_runtime_module";
        // SAFETY: RTLD_DEFAULT lookup of a NUL-terminated name.
        let expected = unsafe { dlsym(std::ptr::null_mut(), probe.as_ptr()) } as usize;
        match &t {
            Some(table) if expected != 0 && find(table, probe.to_bytes()) == Some(expected) => t,
            _ => None,
        }
    })
    .as_ref()
}

unsafe extern "C" {
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
}

/// The GNU hash of a symbol name (`dl_new_hash`).
fn gnu_hash(name: &[u8]) -> u32 {
    name.iter()
        .fold(5381u32, |h, &c| h.wrapping_mul(33).wrapping_add(c as u32))
}

/// The address of the symbol `name` the executable defines, through its GNU hash table: `None`
/// when the table says it has none (or there is no table).
pub fn lookup(name: &[u8]) -> Option<usize> {
    find(table()?, name)
}

/// `name`'s address in table `t`.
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
        loop {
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
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[unsafe(no_mangle)]
    #[used]
    pub static slean_dynsym_test_probe: u64 = 0x5eed;

    /// spec 002 FR22: the GNU hash lookup finds what `dlsym` finds (a symbol of the test binary,
    /// when it exports one), and nothing for a name the executable lacks.
    #[test]
    fn lookup_agrees_with_dlsym() {
        let name = c"slean_dynsym_test_probe";
        // SAFETY: RTLD_DEFAULT lookup of a NUL-terminated name.
        let p = unsafe { dlsym(std::ptr::null_mut(), name.as_ptr()) } as usize;
        if p != 0 {
            assert_eq!(lookup(name.to_bytes()), Some(p));
        }
        assert_eq!(lookup(b"slean_dynsym_no_such_symbol_anywhere"), None);
        assert_eq!(gnu_hash(b""), 5381);
        assert_eq!(gnu_hash(b"printf"), 0x156b_2bb8);
    }
}
