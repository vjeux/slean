//! spec 017 FR22 (DEC-2): a region's bytes are validated before anything dereferences them, on
//! every path (the region mapped at its base address included).
//!
//! A region file (`.olean`, its `.server`/`.private` parts, `.ir`, a REPL pickle, an exact-index
//! cache) is a sequence of persistent Lean objects, children before parents (lean4
//! `src/runtime/compact.cpp`, `object_compactor`), its first word the root. Each object is
//! checked in turn: its header (reference count 0, a known tag, a size inside the region), its
//! own invariants (an array's size within its capacity, a string's UTF-8, terminator and length,
//! a bignum's digits right after it), and every pointer it holds: a scalar, or the start of an
//! earlier object of the region, or of an object of a dependency region (an earlier part). A
//! closure, thunk, task, reference or promise holds code or mutable state: it is refused unless
//! the caller allows code (only slean-image's own authenticated heap images do).
//!
//! The walk records where objects start ([`Starts`]), which later regions read with this one as
//! a dependency check their pointers against.

/// Lean's object tags (`lean.h`).
const MAX_CTOR_TAG: u8 = 243;
const PROMISE: u8 = 244;
const CLOSURE: u8 = 245;
const ARRAY: u8 = 246;
const SCALAR_ARRAY: u8 = 248;
const STRING: u8 = 249;
const MPZ: u8 = 250;
const THUNK: u8 = 251;
const TASK: u8 = 252;
const REF: u8 = 253;

/// What a region may hold besides data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Policy {
    /// Closures, thunks, tasks, references and promises (code pointers, mutable state): only in
    /// slean-image's own heap images, which it authenticates before reading.
    pub allow_code: bool,
}

impl Policy {
    /// Data only: every `.olean`, `.ir`, REPL pickle and exact-index region.
    pub const DATA: Policy = Policy { allow_code: false };
    /// Heap images (slean-image), authenticated by their reader.
    pub const IMAGE: Policy = Policy { allow_code: true };
}

/// Where a region's objects start: one bit per 8-byte word of its data section.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Starts {
    words: Vec<u64>,
}

impl Starts {
    fn with_len(bytes: usize) -> Starts {
        Starts {
            words: vec![0; bytes.div_ceil(8).div_ceil(64)],
        }
    }
    fn set(&mut self, off: usize) {
        let w = off / 8;
        self.words[w / 64] |= 1 << (w % 64);
    }
    /// Whether an object starts `off` bytes into the data section.
    pub fn get(&self, off: usize) -> bool {
        let w = off / 8;
        off % 8 == 0
            && self
                .words
                .get(w / 64)
                .is_some_and(|x| x & (1 << (w % 64)) != 0)
    }
    /// The bytes this record takes.
    pub fn heap_bytes(&self) -> usize {
        self.words.len() * 8
    }
}

/// A dependency region a validated region may point into: its data section was written at
/// `base`, `size` bytes long.
#[derive(Clone, Debug)]
pub struct Dep {
    pub base: u64,
    pub size: u64,
    /// Its object starts; `None` for a region whose reader vouches for it without a walk (a heap
    /// image's): a pointer into it is only checked to be aligned and inside it.
    pub starts: Option<std::sync::Arc<Starts>>,
}

/// Why a region was refused: the offset into its data section of the object at fault.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refused {
    pub offset: usize,
    pub reason: String,
}

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} (at offset {:#x})", self.reason, self.offset)
    }
}

fn u16_at(b: &[u8], o: usize) -> Option<u16> {
    b.get(o..o + 2)
        .map(|s| u16::from_le_bytes(s.try_into().unwrap()))
}
fn i32_at(b: &[u8], o: usize) -> Option<i32> {
    b.get(o..o + 4)
        .map(|s| i32::from_le_bytes(s.try_into().unwrap()))
}
fn u64_at(b: &[u8], o: usize) -> Option<u64> {
    b.get(o..o + 8)
        .map(|s| u64::from_le_bytes(s.try_into().unwrap()))
}

/// Validates the data section `data` of a region written at address `base` (its first word the
/// root), whose pointers may also refer to `deps`. Returns where its objects start.
pub fn validate(data: &[u8], base: u64, deps: &[Dep], policy: Policy) -> Result<Starts, Refused> {
    walk(data, base, deps, policy, true)
}

/// Where the objects of a region validated before (by file identity, [`crate::valid_cache`])
/// start, for a region read later with it as a dependency: its headers and sizes checked, its
/// pointers not.
pub fn object_starts(data: &[u8], base: u64, policy: Policy) -> Result<Starts, Refused> {
    walk(data, base, &[], policy, false)
}

fn walk(
    data: &[u8],
    base: u64,
    deps: &[Dep],
    policy: Policy,
    check: bool,
) -> Result<Starts, Refused> {
    let refuse = |offset: usize, reason: String| Err(Refused { offset, reason });
    if data.is_empty() {
        return Ok(Starts::default());
    }
    if data.len() < 8 {
        return refuse(0, "a truncated root".into());
    }
    let len = data.len();
    // Sorted by base, for the dependency holding a pointer (copied only when they are not).
    let sorted: Vec<Dep>;
    let deps = if deps.is_sorted_by_key(|d| d.base) {
        deps
    } else {
        sorted = {
            let mut v = deps.to_vec();
            v.sort_by_key(|d| d.base);
            v
        };
        &sorted[..]
    };
    let mut starts = Starts::with_len(len);
    // A pointer word held by the object at `at`, which starts `at` bytes in: a scalar, or the
    // start of an earlier object, or of a dependency's.
    let pointer = |starts: &Starts, at: usize, v: u64, null_ok: bool| -> Result<(), String> {
        if v & 1 == 1 {
            return Ok(());
        }
        if v == 0 {
            return if null_ok {
                Ok(())
            } else {
                Err("a null pointer".into())
            };
        }
        if let Some(off) = v.checked_sub(base).filter(|o| *o < len as u64) {
            let off = off as usize;
            return if off < at && starts.get(off) {
                Ok(())
            } else {
                Err(format!(
                    "a pointer to {v:#x}, not an earlier object of the region"
                ))
            };
        }
        // The dependency whose range holds `v` (sorted by base, disjoint).
        let i = deps.partition_point(|d| d.base <= v);
        if let Some(d) = i.checked_sub(1).map(|i| &deps[i])
            && let Some(off) = v.checked_sub(d.base).filter(|o| *o < d.size)
        {
            let ok = match d.starts.as_deref() {
                Some(s) => s.get(off as usize),
                None => off % 8 == 0,
            };
            return if ok {
                Ok(())
            } else {
                Err(format!(
                    "a pointer to {v:#x}, not an object of a dependency region"
                ))
            };
        }
        Err(format!(
            "a pointer to {v:#x}, outside the region and its dependencies"
        ))
    };
    let mut off = 8usize;
    while off < len {
        let Some(h) = data.get(off..off + 8) else {
            return refuse(off, "a truncated object header".into());
        };
        let rc = i32::from_le_bytes(h[0..4].try_into().unwrap());
        let cs_sz = u16::from_le_bytes(h[4..6].try_into().unwrap()) as usize;
        let other = h[6];
        let tag = h[7];
        // Persistent objects only: a counted one would be freed into the region.
        if rc != 0 {
            return refuse(off, format!("an object with reference count {rc}"));
        }
        let field = |i: usize| u64_at(data, off + i);
        // The object's pointer words: `count` of them from byte `first` on, null allowed or not.
        let (mut first, mut count, mut null_ok) = (0usize, 0usize, false);
        let sz: usize = match tag {
            0..=MAX_CTOR_TAG => {
                let n = other as usize;
                if cs_sz < 8 + 8 * n {
                    return refuse(
                        off,
                        format!("a constructor of size {cs_sz} with {n} fields"),
                    );
                }
                (first, count) = (8, n);
                cs_sz
            }
            ARRAY => {
                let (Some(n), Some(cap)) = (field(8), field(16)) else {
                    return refuse(off, "a truncated array".into());
                };
                if n > cap {
                    return refuse(off, format!("an array of size {n} over its capacity {cap}"));
                }
                let Some(sz) = cap.checked_mul(8).and_then(|b| b.checked_add(24)) else {
                    return refuse(off, "an array too large".into());
                };
                (first, count) = (24, n as usize);
                sz as usize
            }
            SCALAR_ARRAY => {
                let (Some(n), Some(cap)) = (field(8), field(16)) else {
                    return refuse(off, "a truncated scalar array".into());
                };
                let esz = other as u64;
                if !matches!(esz, 1 | 2 | 4 | 8) || n > cap {
                    return refuse(
                        off,
                        format!("a scalar array of size {n}, capacity {cap}, element size {esz}"),
                    );
                }
                let Some(sz) = cap.checked_mul(esz).and_then(|b| b.checked_add(24)) else {
                    return refuse(off, "a scalar array too large".into());
                };
                sz as usize
            }
            STRING => {
                let (Some(n), Some(cap), Some(chars)) = (field(8), field(16), field(24)) else {
                    return refuse(off, "a truncated string".into());
                };
                if n == 0 || n > cap {
                    return refuse(off, format!("a string of size {n}, capacity {cap}"));
                }
                let Some(sz) = cap.checked_add(32) else {
                    return refuse(off, "a string too large".into());
                };
                let Some(bytes) = data.get(off + 32..).and_then(|b| b.get(..n as usize)) else {
                    return refuse(off, "a string past the end of the region".into());
                };
                let (text, nul) = bytes.split_at(bytes.len() - 1);
                if nul != [0] {
                    return refuse(off, "a string without its terminator".into());
                }
                let Ok(text) = std::str::from_utf8(text) else {
                    return refuse(off, "a string that is not UTF-8".into());
                };
                // `m_length` counts characters: every byte that does not continue one.
                let count = text.bytes().filter(|b| b & 0xC0 != 0x80).count() as u64;
                if count != chars {
                    return refuse(
                        off,
                        format!("a string of {count} characters claiming {chars}"),
                    );
                }
                sz as usize
            }
            MPZ => {
                let (Some(size), Some(digits)) = (i32_at(data, off + 12), field(16)) else {
                    return refuse(off, "a truncated bignum".into());
                };
                let n = size.unsigned_abs() as usize;
                // The digits follow the object (its compacted layout).
                if check && digits != base + off as u64 + 24 {
                    return refuse(off, format!("a bignum whose digits are at {digits:#x}"));
                }
                24 + 8 * n
            }
            CLOSURE | THUNK | TASK | REF | PROMISE if !policy.allow_code => {
                return refuse(
                    off,
                    format!("an object with tag {tag} (code or mutable state) in a data region"),
                );
            }
            CLOSURE => {
                let Some(fixed) = u16_at(data, off + 18) else {
                    return refuse(off, "a truncated closure".into());
                };
                (first, count) = (24, fixed as usize);
                24 + 8 * fixed as usize
            }
            THUNK => {
                (first, count, null_ok) = (8, 2, true);
                24
            }
            TASK => {
                (first, count, null_ok) = (8, 1, true);
                24
            }
            REF | PROMISE => {
                (first, count, null_ok) = (8, 1, true);
                16
            }
            t => return refuse(off, format!("an object with tag {t} in a compacted region")),
        };
        if sz < 8 || off.checked_add(sz).is_none_or(|e| e > len) {
            return refuse(
                off,
                format!("an object of {sz} bytes past the end of the region"),
            );
        }
        if check {
            for i in 0..count {
                let at = off + first + 8 * i;
                let v = u64::from_le_bytes(data[at..at + 8].try_into().unwrap());
                if let Err(reason) = pointer(&starts, off, v, null_ok) {
                    return refuse(off, reason);
                }
            }
        }
        starts.set(off);
        off += sz.next_multiple_of(8);
    }
    // The root, written last: any object of the region or of a dependency.
    let root = u64_at(data, 0).expect("checked above");
    if check && let Err(reason) = pointer(&starts, len, root, false) {
        return refuse(0, format!("the root: {reason}"));
    }
    Ok(starts)
}

#[cfg(test)]
mod tests {
    use super::*;

    const BASE: u64 = 0x1_0000_0000;

    /// A region's data section built object by object: the root word first.
    struct Region {
        bytes: Vec<u8>,
    }

    impl Region {
        fn new() -> Region {
            Region { bytes: vec![0; 8] }
        }
        fn addr(&self) -> u64 {
            BASE + self.bytes.len() as u64
        }
        fn header(&mut self, cs_sz: u16, other: u8, tag: u8) {
            self.bytes.extend_from_slice(&0i32.to_le_bytes());
            self.bytes.extend_from_slice(&cs_sz.to_le_bytes());
            self.bytes.push(other);
            self.bytes.push(tag);
        }
        fn word(&mut self, w: u64) {
            self.bytes.extend_from_slice(&w.to_le_bytes());
        }
        fn pad(&mut self) {
            while self.bytes.len() % 8 != 0 {
                self.bytes.push(0);
            }
        }
        /// A constructor with object fields `fields`.
        fn ctor(&mut self, tag: u8, fields: &[u64]) -> u64 {
            let a = self.addr();
            self.header(8 + 8 * fields.len() as u16, fields.len() as u8, tag);
            for f in fields {
                self.word(*f);
            }
            a
        }
        fn string(&mut self, s: &str) -> u64 {
            let a = self.addr();
            let n = s.len() as u64 + 1;
            self.header(0, 0, STRING);
            self.word(n);
            self.word(n);
            self.word(s.chars().count() as u64);
            self.bytes.extend_from_slice(s.as_bytes());
            self.bytes.push(0);
            self.pad();
            a
        }
        fn mpz(&mut self, digits: &[u64]) -> u64 {
            let a = self.addr();
            self.header(0, 0, MPZ);
            self.bytes
                .extend_from_slice(&(digits.len() as i32).to_le_bytes());
            self.bytes
                .extend_from_slice(&(digits.len() as i32).to_le_bytes());
            self.word(a + 24);
            for d in digits {
                self.word(*d);
            }
            a
        }
        fn root(mut self, r: u64) -> Vec<u8> {
            self.bytes[..8].copy_from_slice(&r.to_le_bytes());
            self.bytes
        }
    }

    fn check(data: &[u8]) -> Result<Starts, Refused> {
        validate(data, BASE, &[], Policy::DATA)
    }

    /// spec 017 FR22: a region of constructors, a string, an array and a bignum, pointing back at
    /// earlier objects, validates, and its object starts are recorded.
    #[test]
    fn a_well_formed_region_validates() {
        let mut r = Region::new();
        let s = r.string("héllo");
        let n = r.mpz(&[1, 2]);
        let c = r.ctor(1, &[s, 0x3, n]);
        let a = r.addr();
        r.header(0, 0, ARRAY);
        r.word(2);
        r.word(2);
        r.word(c);
        r.word(s);
        let data = r.root(a);
        let starts = check(&data).expect("valid");
        assert!(starts.get((s - BASE) as usize) && starts.get((a - BASE) as usize));
        assert!(!starts.get((s - BASE) as usize + 8));
    }

    /// spec 017 FR22: a pointer outside the region and its dependencies, into the middle of an
    /// object, or forward to a later one is refused.
    #[test]
    fn a_pointer_out_of_bounds_or_into_an_object_is_refused() {
        let mut r = Region::new();
        let s = r.string("abc");
        let c = r.ctor(0, &[BASE + 0x10_0000]);
        assert!(check(&r.root(c)).unwrap_err().reason.contains("outside"));
        let mut r = Region::new();
        let s2 = r.string("abc");
        let c = r.ctor(0, &[s2 + 8]);
        assert!(
            check(&r.root(c))
                .unwrap_err()
                .reason
                .contains("not an earlier object")
        );
        let mut r = Region::new();
        let c = r.ctor(0, &[BASE + 8 + 16]);
        let _later = r.ctor(0, &[]);
        assert!(check(&r.root(c)).is_err());
        let _ = s;
    }

    /// spec 017 FR22: an unknown tag, a counted object and a closure are refused in a data region;
    /// the closure is allowed under the image policy.
    #[test]
    fn invalid_tags_counts_and_closures_are_refused() {
        let mut r = Region::new();
        let a = r.addr();
        r.header(8, 0, 255);
        assert!(check(&r.root(a)).unwrap_err().reason.contains("tag 255"));
        let mut r = Region::new();
        let a = r.ctor(0, &[]);
        let mut data = r.root(a);
        data[8..12].copy_from_slice(&1i32.to_le_bytes());
        assert!(check(&data).unwrap_err().reason.contains("reference count"));
        let mut r = Region::new();
        let a = r.addr();
        r.header(0, 0, CLOSURE);
        r.word(0xdead_beef);
        r.bytes.extend_from_slice(&1u16.to_le_bytes());
        r.bytes.extend_from_slice(&0u16.to_le_bytes());
        r.bytes.extend_from_slice(&[0; 4]);
        let data = r.root(a);
        assert!(
            check(&data)
                .unwrap_err()
                .reason
                .contains("code or mutable state")
        );
        assert!(validate(&data, BASE, &[], Policy::IMAGE).is_ok());
    }

    /// spec 017 FR22: a bignum whose digits pointer leaves the object, a string without its
    /// terminator or with a wrong character count, and an array over its capacity are refused.
    #[test]
    fn bad_bignums_strings_and_arrays_are_refused() {
        let mut r = Region::new();
        let n = r.mpz(&[7]);
        let mut data = r.root(n);
        let at = (n - BASE) as usize + 16;
        data[at..at + 8].copy_from_slice(&0x4141_4141u64.to_le_bytes());
        assert!(check(&data).unwrap_err().reason.contains("bignum"));
        let mut r = Region::new();
        let s = r.string("ab");
        let mut data = r.root(s);
        let at = (s - BASE) as usize + 32 + 2;
        data[at] = b'!';
        assert!(check(&data).unwrap_err().reason.contains("terminator"));
        let mut r = Region::new();
        let s = r.string("ab");
        let mut data = r.root(s);
        let at = (s - BASE) as usize + 24;
        data[at..at + 8].copy_from_slice(&5u64.to_le_bytes());
        assert!(check(&data).unwrap_err().reason.contains("characters"));
        let mut r = Region::new();
        let a = r.addr();
        r.header(0, 0, ARRAY);
        r.word(3);
        r.word(1);
        r.word(1);
        assert!(check(&r.root(a)).unwrap_err().reason.contains("capacity"));
    }

    /// spec 017 FR22: a pointer into a dependency region must reach one of its object starts; an
    /// object larger than the region is refused.
    #[test]
    fn pointers_into_dependencies_reach_their_objects() {
        let mut dep = Region::new();
        let ds = dep.string("dep");
        let dep_data = dep.root(ds);
        let dep_starts = check(&dep_data).unwrap();
        let other = BASE + 0x100_0000;
        let deps = [Dep {
            base: BASE,
            size: dep_data.len() as u64,
            starts: Some(std::sync::Arc::new(dep_starts.clone())),
        }];
        let mk = |target: u64| {
            let mut bytes = vec![0u8; 8];
            bytes.extend_from_slice(&0i32.to_le_bytes());
            bytes.extend_from_slice(&16u16.to_le_bytes());
            bytes.push(1);
            bytes.push(0);
            bytes.extend_from_slice(&target.to_le_bytes());
            bytes[..8].copy_from_slice(&(other + 8).to_le_bytes());
            bytes
        };
        assert!(validate(&mk(ds), other, &deps, Policy::DATA).is_ok());
        assert!(validate(&mk(ds + 8), other, &deps, Policy::DATA).is_err());
        let mut r = Region::new();
        let a = r.addr();
        r.header(0, 0, ARRAY);
        r.word(0);
        r.word(1 << 40);
        assert!(
            check(&r.root(a))
                .unwrap_err()
                .reason
                .contains("past the end")
        );
    }
}
