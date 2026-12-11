//! Content fingerprints of Lean objects as slean-db's database computes them (DATABASE.md,
//! "Serialization, version 1": the first 16 bytes of BLAKE3, little-endian, over a domain tag,
//! a kind byte and the fields), so that the read keys the ports record (INCREMENTAL.md 11) are
//! the database's keys with no translation.

use slean_rt::lean::*;

/// A serialization in progress (slean-db's `fp::Buf`, for the kinds the ports need).
struct Buf(Vec<u8>);

impl Buf {
    fn new(tag: &[u8], kind: u8) -> Buf {
        let mut v = tag.to_vec();
        v.push(kind);
        Buf(v)
    }
    fn u64(mut self, v: u64) -> Self {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }
    fn fp(mut self, v: u128) -> Self {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }
    fn bytes(self, b: &[u8]) -> Self {
        let mut s = self.u64(b.len() as u64);
        s.0.extend_from_slice(b);
        s
    }
    fn finish(self) -> u128 {
        slean_record::fp_bytes(&self.0)
    }
}

/// The fingerprint of `Name.anonymous` (tag `N`, kind 0).
pub fn name_anonymous_fp() -> u128 {
    Buf::new(b"N", 0).finish()
}

/// The fingerprint of a `Name` object (tag `N`: 0 anonymous; 1 `str`: prefix, string; 2 `num`:
/// prefix, number as a `u64`), borrowed.
///
/// # Safety
/// `n` must be a valid `Lean.Name`.
pub unsafe fn name_fp(n: *mut lean_object) -> u128 {
    // The components from the root down, then folded from `anonymous`.
    let mut parts = Vec::new();
    let mut cur = n;
    unsafe {
        while !lean_is_scalar(cur) {
            parts.push(cur);
            cur = lean_ctor_get(cur, 0);
        }
        let mut fp = name_anonymous_fp();
        let hints = slean_record::hints_enabled();
        let mut text = String::new();
        for &p in parts.iter().rev() {
            let field = lean_ctor_get(p, 1);
            if hints && !text.is_empty() {
                text.push('.');
            }
            fp = if lean_obj_tag(p) == 1 {
                let s = std::slice::from_raw_parts(
                    lean_string_cstr(field),
                    lean_string_size(field) - 1,
                );
                if hints {
                    text.push_str(&String::from_utf8_lossy(s));
                }
                Buf::new(b"N", 1).fp(fp).bytes(s).finish()
            } else {
                let v = if lean_is_scalar(field) {
                    lean_unbox(field) as u64
                } else {
                    lean_uint64_of_nat(field)
                };
                if hints {
                    text.push_str(&v.to_string());
                }
                Buf::new(b"N", 2).fp(fp).u64(v).finish()
            };
        }
        if hints {
            slean_record::hint(fp, text);
        }
        fp
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Name.str p c` / `Name.num p v` (the cached hash is not read).
    unsafe fn s(p: *mut lean_object, c: &str) -> *mut lean_object {
        unsafe {
            let n = lean_alloc_ctor(1, 2, 8);
            lean_ctor_set(n, 0, p);
            lean_ctor_set(n, 1, lean_mk_string_from_bytes(c.as_ptr().cast(), c.len()));
            n
        }
    }
    unsafe fn num(p: *mut lean_object, v: usize) -> *mut lean_object {
        unsafe {
            let n = lean_alloc_ctor(2, 2, 8);
            lean_ctor_set(n, 0, p);
            lean_ctor_set(n, 1, lean_box(v));
            n
        }
    }

    #[test]
    fn name_fps_match_the_database() {
        use slean_db::fp;
        unsafe {
            assert_eq!(name_fp(lean_box(0)), fp::name_anonymous());
            let n = s(s(lean_box(0), "Lean"), "Environment");
            assert_eq!(name_fp(n), fp::name_dotted("Lean.Environment"));
            let u = s(s(lean_box(0), "Mathlib"), "αβ.γ");
            assert_eq!(
                name_fp(u),
                fp::name_str(fp::name_str(fp::name_anonymous(), "Mathlib"), "αβ.γ")
            );
            let k = num(s(lean_box(0), "_private"), 7);
            assert_eq!(
                name_fp(k),
                fp::name_num(fp::name_str(fp::name_anonymous(), "_private"), 7)
            );
        }
    }
}
