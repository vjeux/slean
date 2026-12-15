//! spec 013 FR6: slean-kernel-lean's `PrimeRehashPolicy` against libstdc++'s own
//! `_Prime_rehash_policy` (from `libstdc++.so.6`, when the machine has it), called through its
//! mangled symbols: an integration test, so the library itself holds no `unsafe` (spec 003
//! DEC-4).

use slean_kernel_lean::cpp_map::PrimeRehashPolicy;

/// Defined by Lean's `Init`, which tests do not link; the runtime's references to it are never
/// reached here.
#[unsafe(no_mangle)]
extern "C-unwind" fn lean_io_eprintln(
    _: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    panic!("lean_io_eprintln is defined by Lean's Init, not linked into tests")
}

#[test]
fn matches_libstdcxx() {
    #[repr(C)]
    struct Policy {
        max_load_factor: f32,
        next_resize: usize,
    }
    #[repr(C)]
    struct Pair {
        first: bool,
        second: usize,
    }
    type NextBkt = unsafe extern "C" fn(*const Policy, usize) -> usize;
    type NeedRehash = unsafe extern "C" fn(*const Policy, usize, usize, usize) -> Pair;
    // SAFETY: loading a system library by name.
    let h = unsafe { libc::dlopen(c"libstdc++.so.6".as_ptr(), libc::RTLD_NOW) };
    if h.is_null() {
        eprintln!("note: no libstdc++.so.6 on this machine; the comparison did not run");
        return;
    }
    let sym = |name: &std::ffi::CStr| {
        // SAFETY: a lookup in the handle `dlopen` returned.
        let p = unsafe { libc::dlsym(h, name.as_ptr()) };
        assert!(!p.is_null(), "{name:?}");
        p
    };
    // SAFETY: the symbols are these member functions (`this` first), with these signatures.
    let next_bkt: NextBkt = unsafe {
        std::mem::transmute(sym(c"_ZNKSt8__detail20_Prime_rehash_policy11_M_next_bktEm"))
    };
    // SAFETY: as above.
    let need_rehash: NeedRehash = unsafe {
        std::mem::transmute(sym(
            c"_ZNKSt8__detail20_Prime_rehash_policy14_M_need_rehashEmmm",
        ))
    };
    for n in (0..5000u64).chain([1 << 20, 1 << 33, u64::MAX / 4]) {
        let mut theirs = Policy {
            max_load_factor: 1.0,
            next_resize: 0,
        };
        // SAFETY: a valid policy object for the call.
        let b = unsafe { next_bkt(std::ptr::addr_of_mut!(theirs), n as usize) } as u64;
        let mut ours = PrimeRehashPolicy::default();
        assert_eq!(ours.next_bkt(n), b, "next_bkt({n})");
        assert_eq!(
            ours.next_resize(),
            theirs.next_resize as u64,
            "next_bkt({n}) resize"
        );
    }
    // A table growing one element at a time, from each starting state.
    for start in [0u64, 13, 29] {
        let mut theirs = Policy {
            max_load_factor: 1.0,
            next_resize: start as usize,
        };
        let mut ours = PrimeRehashPolicy::with_next_resize(start);
        let mut bkt = if start == 0 { 1 } else { start };
        for n in 0..3000u64 {
            // SAFETY: a valid policy object for the call.
            let r =
                unsafe { need_rehash(std::ptr::addr_of_mut!(theirs), bkt as usize, n as usize, 1) };
            let o = ours.need_rehash(bkt, n, 1);
            assert_eq!(
                o,
                r.first.then_some(r.second as u64),
                "need_rehash({bkt}, {n}, 1)"
            );
            assert_eq!(
                ours.next_resize(),
                theirs.next_resize as u64,
                "need_rehash({bkt}, {n}, 1) resize"
            );
            if let Some(b) = o {
                bkt = b;
            }
        }
    }
}
