//! Check-mode serializations shared by ports (PORTING.md "Checking").

/// The check serialization of an environment write's result: the cells the write allocated
/// (reference count 1, so referenced only from the result) structurally, and everything else,
/// which the written environment shares (count ≥ 2, persistent 0, or multi-threaded < 0), by
/// address. Memory stays proportional to the write, where a diff against the input environment
/// serialized whole lists and maps a write had moved.
pub fn write_delta(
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
            if lean_ptr_tag(o) as u32 == LeanTask as u32 {
                // Each run makes its own tasks (multi-threaded cells, so never counted 1).
                out.push(0xC0DE_0000 | LeanTask as u64);
                out.push(0x7A5C);
                return;
            }
            let rc = (*o).m_rc;
            if rc != 1 && (rc <= 0 || *budget == 0) || depth > 10_000 {
                // A small cell goes by value whatever its count: a closed term (`#[]`, a literal,
                // `PersistentArray.empty`) in one run is a fresh cell in the other.
                let mark = out.len();
                let mut limit = 64usize;
                if depth <= 10_000 && small(o, out, &mut limit) {
                    return;
                }
                out.truncate(mark);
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

/// The check serialization of a result that is an existing object (a getter's): its address.
pub fn by_address(
    r: *mut slean_rt::lean::lean_object,
    out: &mut Vec<u64>,
    _ids: &mut slean_leanobj::fx::FxHashMap<usize, u64>,
) {
    out.push(r as u64);
}

/// `o` serialized as `write_delta` serializes a cell it owns, if that takes at most `limit` words
/// and involves no closures or tasks.
unsafe fn small(
    o: *mut slean_rt::lean::lean_object,
    out: &mut Vec<u64>,
    limit: &mut usize,
) -> bool {
    use slean_rt::lean::*;
    unsafe fn push(out: &mut Vec<u64>, limit: &mut usize, w: u64) -> bool {
        if *limit == 0 {
            return false;
        }
        *limit -= 1;
        out.push(w);
        true
    }
    unsafe {
        if lean_is_scalar(o) {
            return push(out, limit, o as u64);
        }
        let tag = lean_ptr_tag(o) as u32;
        if !push(out, limit, 0xC0DE_0000 | tag as u64) {
            return false;
        }
        if tag <= LeanMaxCtorTag as u32 {
            let n = lean_ctor_num_objs(o) as u32;
            if !push(out, limit, n as u64) {
                return false;
            }
            for i in 0..n {
                if !small(lean_ctor_get(o, i), out, limit) {
                    return false;
                }
            }
            let words = ((*o).m_cs_sz as usize).saturating_sub(8 + 8 * n as usize) / 8;
            let p = lean_ctor_scalar_cptr(o) as *const u64;
            (0..words).all(|i| push(out, limit, std::ptr::read_unaligned(p.add(i))))
        } else if tag == LeanArray as u32 {
            let n = lean_array_size(o);
            push(out, limit, n as u64)
                && (0..n).all(|i| small(lean_array_get_core(o, i), out, limit))
        } else if tag == LeanString as u32 {
            let s =
                std::slice::from_raw_parts(lean_string_cstr(o) as *const u8, lean_string_size(o));
            push(out, limit, s.len() as u64)
                && s.chunks(8).all(|c| {
                    let mut w = [0u8; 8];
                    w[..c.len()].copy_from_slice(c);
                    push(out, limit, u64::from_le_bytes(w))
                })
        } else if tag == LeanScalarArray as u32 {
            let n = lean_sarray_size(o) * lean_sarray_elem_size(o) as usize;
            let s = std::slice::from_raw_parts(lean_sarray_cptr(o), n);
            push(out, limit, lean_sarray_elem_size(o) as u64)
                && push(out, limit, n as u64)
                && s.chunks(8).all(|c| {
                    let mut w = [0u8; 8];
                    w[..c.len()].copy_from_slice(c);
                    push(out, limit, u64::from_le_bytes(w))
                })
        } else {
            false
        }
    }
}
