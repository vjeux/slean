//! spec 002 FR22: `lean_obj::dynsym::lookup`, the executable's GNU hash table, finds what
//! `dlsym(RTLD_DEFAULT, …)` finds for symbols the executable defines, and nothing for a name it
//! lacks. The test binary exports `main` and the probes below dynamically (build.rs), as the slean
//! binaries (`-rdynamic`) export their symbols. ELF only: on macOS every lookup is `dlsym`'s.
#![cfg(not(target_os = "macos"))]

#[unsafe(no_mangle)]
#[used]
pub static slean_dynsym_probe_a: u64 = 0x5eed;
#[unsafe(no_mangle)]
#[used]
pub static slean_dynsym_probe_b: [u8; 3] = *b"abc";

/// A defined function of the test binary.
#[unsafe(no_mangle)]
pub extern "C" fn slean_dynsym_probe_fn() -> u32 {
    7
}

/// spec 002 FR22: the lookup agrees with `dlsym` on the executable's own symbols (its `main`,
/// two statics and a function), and has nothing for a missing name.
#[test]
fn lookup_agrees_with_dlsym() {
    use lean_obj::dynsym::{dlsym_addr, lookup};
    assert_eq!(slean_dynsym_probe_fn(), 7);
    for name in [
        c"main",
        c"slean_dynsym_probe_a",
        c"slean_dynsym_probe_b",
        c"slean_dynsym_probe_fn",
    ] {
        let p = dlsym_addr(name);
        assert_ne!(p, 0, "dlsym finds {name:?} in the test binary");
        assert_eq!(lookup(name.to_bytes()), Some(p), "{name:?}");
    }
    assert_eq!(lookup(b"slean_dynsym_no_such_symbol_anywhere"), None);
}

/// spec 002 FR22: with the executable's table there (`has_table`, its `main` found where `dlsym`
/// finds it), a name the table lacks is one `dlsym` lacks too, which is what lets a lookup of
/// the executable's own symbols stop at the table's miss (slean-ir's `set_own_symbols_lack`, which
/// slean-ir-capi installs).
#[test]
fn a_table_miss_is_a_dlsym_miss() {
    use lean_obj::dynsym::{dlsym_addr, has_table, lookup};
    assert!(has_table(), "the test binary exports main (build.rs)");
    for name in [
        c"l_Lean_slean_dynsym_no_such_port",
        c"slean_dynsym_no_such_symbol_anywhere",
    ] {
        assert_eq!(lookup(name.to_bytes()), None, "{name:?}");
        assert_eq!(dlsym_addr(name), 0, "{name:?}");
    }
}

/// spec 015 FR65: a shared object the process opened (libm, by its file) is looked up through its
/// own GNU hash table: a symbol it defines is there, a name it lacks is one `dlsym` lacks, and a
/// file no loaded object has gives nothing (the caller asks `dlsym`).
#[cfg(target_os = "linux")]
#[test]
fn an_opened_object_s_table_agrees_with_dlsym() {
    use lean_obj::dynsym::{dlsym_addr, object_lacks};
    unsafe extern "C" {
        fn dlopen(file: *const std::ffi::c_char, mode: std::ffi::c_int) -> *mut std::ffi::c_void;
    }
    let libm = "/lib64/libm.so.6";
    let found = std::fs::canonicalize(libm).map_err(|e| format!("{libm}: {e}"));
    let Some(libm) = slean_test_env::need("glibc's libm", found) else {
        return;
    };
    // RTLD_NOW | RTLD_GLOBAL: its symbols are the process's, as an ahead-of-time library's are
    // SAFETY: a NUL-terminated path; the library stays loaded.
    let h = unsafe { dlopen(c"/lib64/libm.so.6".as_ptr(), 0x2 | 0x100) };
    assert!(!h.is_null());
    assert_eq!(object_lacks(&libm, b"cos"), Some(false));
    assert_ne!(dlsym_addr(c"cos"), 0);
    let missing = c"slean_dynsym_no_such_symbol_anywhere";
    assert_eq!(object_lacks(&libm, missing.to_bytes()), Some(true));
    assert_eq!(dlsym_addr(missing), 0);
    let nowhere = std::path::Path::new("/nonexistent/libnothing.so");
    assert_eq!(object_lacks(nowhere, b"cos"), None);
}
