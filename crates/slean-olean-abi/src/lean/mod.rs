//! Ports of Lean v4.36.0's compiled Lean modules owned by the olean/db track (PORTING.md):
//! each defines the module's required C symbols on Lean's objects. A port starts as a
//! forwarding skeleton (`cargo xtask port-stubs`) and replaces forwarders with Rust entry point
//! by entry point, each cross-checked against the original under `SLEAN_RUST_CHECK`.

#[macro_use]
mod macros;
pub(crate) mod data;
pub mod environment;

/// Per ported module: (module, real Rust entry points, required entry points).
pub fn port_status() -> Vec<(&'static str, usize, usize)> {
    vec![environment::status()]
}

/// Every entry point of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = environment::entry_points();
    // slean-core's test entry points (crates/slean-core/tests/lean).
    v.extend(slean_core::selftest::entry_points());
    v.shrink_to_fit();
    v
}

/// Debugging: entry points whose Lean name contains one of `SLEAN_ENV_FORWARD`'s comma-separated
/// substrings run the original.
pub(crate) fn dbg_forward(decl: &str) -> bool {
    static PATS: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();
    PATS.get_or_init(|| {
        std::env::var("SLEAN_ENV_FORWARD")
            .map(|s| {
                s.split(',')
                    .filter(|p| !p.is_empty())
                    .map(String::from)
                    .collect()
            })
            .unwrap_or_default()
    })
    .iter()
    .any(|p| decl.contains(p.as_str()))
}

/// The check serialization of an environment write's result: the cells the write allocated
/// (reference count 1, so referenced only from the result) structurally, and everything else,
/// which the written environment shares (count ≥ 2, persistent 0, or multi-threaded < 0), by
/// address. Memory stays proportional to the write, where a diff against the input environment
/// serialized whole lists and maps a write had moved.
pub(crate) fn write_delta(
    r: *mut slean_rt::lean::lean_object,
    out: &mut Vec<u64>,
    ids: &mut slean_leanobj::fx::FxHashMap<usize, u64>,
) {
    use slean_rt::lean::*;
    // Shared cells (count ≥ 2) are serialized too, once each (later visits by first-visit index),
    // while `budget` lasts: a cell the write allocated and refers to twice then compares equal
    // across runs; the environment's old cells beyond the budget go by address.
    let mut budget: usize = 1 << 10;
    unsafe fn go(
        o: *mut lean_object,
        out: &mut Vec<u64>,
        depth: u32,
        ids: &mut slean_leanobj::fx::FxHashMap<usize, u64>,
        budget: &mut usize,
    ) {
        unsafe {
            if lean_is_scalar(o) {
                out.push(o as u64);
                return;
            }
            if let Some(&i) = ids.get(&(o as usize)) {
                out.push(0xBAC0_0000_0000 | i);
                return;
            }
            let rc = (*o).m_rc;
            if rc != 1 && (rc <= 0 || *budget == 0) || depth > 10_000 {
                out.push(1 << 63 | o as u64);
                return;
            }
            if rc != 1 {
                *budget -= 1;
                let i = ids.len() as u64;
                ids.insert(o as usize, i);
            }
            let tag = lean_ptr_tag(o) as u32;
            out.push(0xC0DE_0000 | tag as u64);
            if tag <= LeanMaxCtorTag as u32 {
                let n = lean_ctor_num_objs(o) as u32;
                out.push(n as u64);
                for i in 0..n {
                    go(lean_ctor_get(o, i), out, depth + 1, ids, budget);
                }
                // Scalar fields, whole words (the trailing padding is zero).
                let words = ((*o).m_cs_sz as usize).saturating_sub(8 + 8 * n as usize) / 8;
                let p = lean_ctor_scalar_cptr(o) as *const u64;
                for i in 0..words {
                    out.push(std::ptr::read_unaligned(p.add(i)));
                }
            } else if tag == LeanArray as u32 {
                let n = lean_array_size(o);
                out.push(n as u64);
                for i in 0..n {
                    go(lean_array_get_core(o, i), out, depth + 1, ids, budget);
                }
            } else if tag == LeanString as u32 {
                let s = std::slice::from_raw_parts(
                    lean_string_cstr(o) as *const u8,
                    lean_string_size(o),
                );
                out.push(s.len() as u64);
                out.extend(s.chunks(8).map(|c| {
                    let mut w = [0u8; 8];
                    w[..c.len()].copy_from_slice(c);
                    u64::from_le_bytes(w)
                }));
            } else if tag == LeanClosure as u32 {
                // A port's lambdas are its own functions: arity and fixed arguments only.
                out.push(lean_closure_arity(o) as u64);
                let n = lean_closure_num_fixed(o);
                out.push(n as u64);
                for i in 0..n {
                    go(lean_closure_get(o, i), out, depth + 1, ids, budget);
                }
            } else if tag == LeanScalarArray as u32 {
                let n = lean_sarray_size(o) * lean_sarray_elem_size(o) as usize;
                out.push(lean_sarray_elem_size(o) as u64);
                out.push(n as u64);
                let s = std::slice::from_raw_parts(lean_sarray_cptr(o), n);
                out.extend(s.chunks(8).map(|c| {
                    let mut w = [0u8; 8];
                    w[..c.len()].copy_from_slice(c);
                    u64::from_le_bytes(w)
                }));
            } else if tag == LeanTask as u32 {
                // Each run makes its own pending tasks.
                out.push(0x7A5C);
            } else {
                out.push(1 << 63 | o as u64);
            }
        }
    }
    unsafe { go(r, out, 0, ids, &mut budget) }
}
