//! spec 017 FR22 (DEC-2): a region's bytes are validated before anything dereferences them, on
//! every path (the region mapped at its base address included).
//!
//! A region file (`.olean`, its `.server`/`.private` parts, `.ir`, a REPL
//! pickle) is a sequence of persistent Lean objects, children before parents (lean4
//! `src/runtime/compact.cpp`, `object_compactor`), its first word the root. Each object is
//! checked in turn: its header (reference count 0, a known tag, a size inside the region), its
//! own invariants (an array's size within its capacity, a string's UTF-8, terminator and length,
//! a bignum's digits right after it), and every pointer it holds: a scalar, or the start of an
//! earlier object of the region, or of an object of a dependency region (an earlier part). A
//! closure, thunk, task, reference or promise holds code or mutable state: it is refused unless
//! the caller allows code (only a snapshot this user's slean sealed, spec 017 FR22).
//!
//! The walk records where objects start ([`Starts`]), which later regions read with this one as
//! a dependency check their pointers against. It goes from front to back and looks at nothing twice, so a file's
//! region needs no place in memory for it ([`validate_file`]).

use slean_olean::file::read_whole_at;
/// Lean's object tags and layouts (`lean.h`): slean-olean's.
use slean_olean::image::{
    TAG_CLOSURE as CLOSURE, TAG_MAX_CTOR as MAX_CTOR, TAG_MPZ as MPZ, TAG_PROMISE as PROMISE,
    TAG_REF as REF, TAG_STRING as STRING, TAG_TASK as TASK, TAG_THUNK as THUNK,
};
use slean_olean::layout::{Layout, layout};
use std::ops::Range;

/// What a region may hold besides data (slean-olean's, with the record of validated regions).
pub use slean_olean::valid_cache::Policy;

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
    /// Its object starts; `None` for a region whose reader vouches for it without a walk (a sealed
    /// snapshot): a pointer into it is only checked to be aligned and inside it.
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

fn u64_at(b: &[u8], o: usize) -> Option<u64> {
    b.get(o..o + 8)
        .map(|s| u64::from_le_bytes(s.try_into().unwrap()))
}

/// Validates the data section `data` of a region written at address `base` (its first word the
/// root), whose pointers may also refer to `deps`. Returns where its objects start.
pub fn validate(data: &[u8], base: u64, deps: &[Dep], policy: Policy) -> Result<Starts, Refused> {
    walk(&mut InMemory(data), base, deps, policy, true)
}

/// Where the objects of a region validated before (by file identity, [`crate::valid_cache`])
/// start, for a region read later with it as a dependency: its headers and sizes checked, its
/// pointers not.
pub fn object_starts(data: &[u8], base: u64, policy: Policy) -> Result<Starts, Refused> {
    walk(&mut InMemory(data), base, &[], policy, false)
}

/// [`validate`] of the section `data` of the open file `file`, read a stretch at a time: walked where it's mapped, each of
/// its pages would come into this process, for a look at it. An error of `file`'s, or one that ends too early: it's being
/// changed.
pub fn validate_file(
    file: &std::fs::File,
    data: Range<usize>,
    base: u64,
    deps: &[Dep],
    policy: Policy,
) -> std::io::Result<Result<Starts, Refused>> {
    let mut stretch = LAST.take();
    stretch.resize(STRETCH, 0);
    let walked = by_stretches(file, data, base, deps, policy, &mut stretch);
    // (one that a long object made longer goes)
    if stretch.len() == STRETCH {
        LAST.set(stretch);
    }
    walked
}

/// [`validate_file`], with `stretch` to read into.
fn by_stretches(
    file: &std::fs::File,
    data: Range<usize>,
    base: u64,
    deps: &[Dep],
    policy: Policy,
    stretch: &mut Vec<u8>,
) -> std::io::Result<Result<Starts, Refused>> {
    let mut data = InFile {
        file,
        data,
        stretch,
        failed: None,
    };
    let walked = walk(&mut data, base, deps, policy, true);
    match data.failed {
        Some(e) => Err(e),
        None => Ok(walked),
    }
}

/// A data section that is walked: `len` bytes, of which the walk gets a stretch at a time.
trait Data {
    fn len(&self) -> usize;
    /// The bytes from `from` on, at least `needs` of them (which the section has).
    fn stretch(&mut self, from: usize, needs: usize) -> &[u8];
}

struct InMemory<'a>(&'a [u8]);

impl Data for InMemory<'_> {
    fn len(&self) -> usize {
        self.0.len()
    }
    fn stretch(&mut self, from: usize, _needs: usize) -> &[u8] {
        &self.0[from..]
    }
}

/// How much of a file the walk has in memory at a time, but for an object that's longer: what a processor has by itself.
const STRETCH: usize = 256 * 1024;

thread_local! {
    /// What this thread's last walk of a file had its stretches in, for the next.
    static LAST: std::cell::Cell<Vec<u8>> = const { std::cell::Cell::new(Vec::new()) };
}

/// The section `data` of `file`.
struct InFile<'a> {
    file: &'a std::fs::File,
    data: Range<usize>,
    stretch: &'a mut Vec<u8>,
    /// Why nothing more could be read: the walk ends then.
    failed: Option<std::io::Error>,
}

impl Data for InFile<'_> {
    fn len(&self) -> usize {
        self.data.len()
    }
    fn stretch(&mut self, from: usize, needs: usize) -> &[u8] {
        if needs > self.stretch.len() {
            self.stretch.resize(needs, 0);
        }
        let n = self.stretch.len().min(self.data.len() - from);
        let to = &mut self.stretch[..n];
        // fits: a file's length
        match read_whole_at(self.file, to, (self.data.start + from) as u64) {
            Ok(()) => to,
            Err(e) => {
                self.failed = Some(e);
                &[]
            }
        }
    }
}

fn walk(
    data: &mut impl Data,
    base: u64,
    deps: &[Dep],
    policy: Policy,
    check: bool,
) -> Result<Starts, Refused> {
    let refuse = |offset: usize, reason: String| Err(Refused { offset, reason });
    let len = data.len();
    if len == 0 {
        return Ok(Starts::default());
    }
    if len < 8 {
        return refuse(0, "a truncated root".into());
    }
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
    // The dependencies' ranges and object starts, for the check of a pointer into one (most of a
    // `.olean.server` or `.olean.private` part's names and types are its `.olean`'s).
    let views: Vec<(u64, u64, Option<&[u64]>)> = deps
        .iter()
        .map(|d| (d.base, d.size, d.starts.as_deref().map(|s| &s.words[..])))
        .collect();
    // The root, written last: any object of the region or of a dependency.
    let mut root = 0;
    let mut came = Came::To { from: 0, needs: 8 };
    while let Came::To { from, needs } = came {
        let bytes = data.stretch(from, needs);
        let s = Stretch { bytes, from, len };
        if bytes.len() < needs {
            return refuse(from, "a file cut short".into());
        }
        let mut next = from;
        if from == 0 {
            root = u64_at(bytes, 0).expect("as many as it needs");
            next = 8;
        }
        came = if check {
            objects::<true>(&s, next, base, deps, &views, policy, &mut starts)?
        } else {
            objects::<false>(&s, next, base, deps, &views, policy, &mut starts)?
        };
    }
    if check && let Err(reason) = pointer(&starts, deps, base, len, len, root, false) {
        return refuse(0, format!("the root: {reason}"));
    }
    Ok(starts)
}

/// Why the object at `offset` was refused (out of the walk's loop: it ends the walk).
#[cold]
#[inline(never)]
fn refused(offset: usize, reason: String) -> Refused {
    Refused { offset, reason }
}

/// What the walk has of a data section of `len` bytes: `bytes`, from `from` on.
struct Stretch<'a> {
    bytes: &'a [u8],
    from: usize,
    len: usize,
}

/// How far a walk came: to the section's end, or to the object at `from`, of which it needs at least so many bytes.
enum Came {
    ToTheEnd,
    To { from: usize, needs: usize },
}

/// What says how long an object is lies in so many bytes of it.
const HEAD: usize = 32;

/// The walk over the objects from `off` on of the region that `data` is a stretch of (`CHECK`: their pointers checked too,
/// against the region's earlier objects and its dependencies `deps`, whose ranges and object
/// starts are `views`), recording where each starts in `starts`: as far as the stretch has them whole.
fn objects<const CHECK: bool>(
    data: &Stretch<'_>,
    mut off: usize,
    base: u64,
    deps: &[Dep],
    views: &[(u64, u64, Option<&[u64]>)],
    policy: Policy,
    starts: &mut Starts,
) -> Result<Came, Refused> {
    let (len, from, data) = (data.len, data.from, data.bytes);
    // (where the section goes on after the stretch, what lies past this may not be in it)
    let more = from + data.len() < len;
    while off < len {
        let at = off - from;
        if more && at + HEAD > data.len() {
            let needs = HEAD.min(len - off);
            return Ok(Came::To { from: off, needs });
        }
        let Some(h) = data.get(at..at + 8) else {
            return Err(refused(off, "a truncated object header".into()));
        };
        let h = u64::from_le_bytes(h.try_into().unwrap());
        // Persistent objects only: a counted one would be freed into the region.
        if h as u32 != 0 {
            let rc = h as u32 as i32;
            return Err(refused(off, format!("an object with reference count {rc}")));
        }
        let tag = (h >> 56) as u8;
        // Its size and pointer words. A constructor's, most of a region's objects, are its header's
        // (as slean-olean's `layout` reads them); the others' are Lean's layouts, slean-olean's
        // (regions hold GMP bignums), with their own invariants.
        let (sz, first, count, null_ok) = if tag <= MAX_CTOR {
            let cs_sz = (h >> 32) as u16 as usize;
            let n = (h >> 48) as u8 as usize;
            if cs_sz < 8 + 8 * n {
                return Err(refused(
                    off,
                    format!("a constructor of size {cs_sz} with {n} fields"),
                ));
            }
            (cs_sz, 8, n, false)
        } else {
            match other(&data[at..], tag, policy) {
                Ok(l) => (l.size, l.first, l.count, l.null_ok),
                Err(reason) => return Err(refused(off, reason)),
            }
        };
        if sz < 8 || off.checked_add(sz).is_none_or(|e| e > len) {
            return Err(refused(
                off,
                format!("an object of {sz} bytes past the end of the region"),
            ));
        }
        if more && at + sz > data.len() {
            return Ok(Came::To {
                from: off,
                needs: sz,
            });
        }
        if tag > MAX_CTOR
            && let Err(reason) = invariants(&data[at..], tag, base + off as u64, CHECK)
        {
            return Err(refused(off, reason));
        }
        if CHECK && count > 0 {
            // Inside the object: a layout's pointer words end by its size.
            let Some(fields) = data.get(at + first..at + first + 8 * count) else {
                return Err(refused(
                    off,
                    "pointer words past the end of the object".into(),
                ));
            };
            // An earlier object's word index is below this one's.
            let before = (off >> 3) as u64;
            for w in fields.as_chunks::<8>().0 {
                let v = u64::from_le_bytes(*w);
                // A scalar, or the start of an earlier object of the region, or (outside the
                // region) of a dependency's object: checked here, the others (null, or refused)
                // by `pointer`, which says why.
                let rel = v.wrapping_sub(base);
                if v & 1 == 1
                    || starts_at(&starts.words, rel, before)
                    || (rel >= len as u64 && in_dependency(views, v))
                {
                    continue;
                }
                if let Err(reason) = pointer(starts, deps, base, len, off, v, null_ok) {
                    return Err(refused(off, reason));
                }
            }
        }
        starts.set(off);
        off += sz.next_multiple_of(8);
    }
    Ok(Came::ToTheEnd)
}

/// The layout of the object with tag `tag` (not a constructor) that `data` begins with: code and mutable state only where
/// `policy` allows code.
#[inline(never)]
fn other(data: &[u8], tag: u8, policy: Policy) -> Result<Layout, String> {
    if matches!(tag, CLOSURE | THUNK | TASK | REF | PROMISE) && !policy.allow_code {
        return Err(format!(
            "an object with tag {tag} (code or mutable state) in a data region"
        ));
    }
    layout(data)
}

/// Whether an object starts `rel` bytes into a region whose object starts are `words`, among its
/// first `words_below` words: `rel` rotated right by 3 bits is the word index when `rel` is a
/// multiple of 8 and is past every index when it is not, so that one comparison checks both.
#[inline(always)]
fn starts_at(words: &[u64], rel: u64, words_below: u64) -> bool {
    let w = rel.rotate_right(3);
    w < words_below
        && words
            .get((w >> 6) as usize)
            .is_some_and(|x| x >> (w & 63) & 1 != 0)
}

/// Whether `v` is the start of an object of the dependency among `views` (base, size, object
/// starts; none for a region vouched for without a walk, whose aligned addresses all count; sorted
/// by base) whose range would hold it: the last one starting at or before it, as [`pointer`]
/// picks it.
#[inline(always)]
fn in_dependency(views: &[(u64, u64, Option<&[u64]>)], v: u64) -> bool {
    let Some(&(b, size, starts)) = views.iter().rev().find(|d| d.0 <= v) else {
        return false;
    };
    let rel = v - b;
    match starts {
        Some(words) => starts_at(words, rel, size.div_ceil(8)),
        None => rel < size && rel % 8 == 0,
    }
}

/// A pointer word `v` held by the object at `at` (`at` bytes into the region's data section of
/// `len` bytes written at `base`; `len` for the root): a scalar, or (`null_ok`) null, or the start
/// of an earlier object of the region, or of an object of a dependency in `deps` (sorted by base).
fn pointer(
    starts: &Starts,
    deps: &[Dep],
    base: u64,
    len: usize,
    at: usize,
    v: u64,
    null_ok: bool,
) -> Result<(), String> {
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
}

/// The invariants of the object with tag `tag` that `data` begins with, written at `addr`, beyond its layout: a string's
/// terminator, UTF-8, character count and no marks; a bignum's digits right after it (`check`: the region at its base).
fn invariants(data: &[u8], tag: u8, addr: u64, check: bool) -> Result<(), String> {
    let field = |i: usize| u64_at(data, i);
    match tag {
        STRING => {
            let (Some(n), Some(chars)) = (field(8), field(24)) else {
                return Err("a truncated string".into());
            };
            let Some(bytes) = data.get(32..).and_then(|b| b.get(..n as usize)) else {
                return Err("a string past the end of the region".into());
            };
            let (text, nul) = bytes.split_at(bytes.len() - 1);
            if nul != [0] {
                return Err("a string without its terminator".into());
            }
            let Ok(text) = std::str::from_utf8(text) else {
                return Err("a string that is not UTF-8".into());
            };
            // `m_length` counts characters: every byte that does not continue one.
            let count = text.bytes().filter(|b| b & 0xC0 != 0x80).count() as u64;
            if count != chars {
                return Err(format!("a string of {count} characters claiming {chars}"));
            }
            // (Lean writes none. One of the runtime's says that nobody has looked yet whether this is a text, and whoever does takes it away: in memory that can't be written.)
            if data[6] != 0 {
                return Err(format!("a string with the marks {:#x}", data[6]));
            }
        }
        MPZ => {
            let Some(digits) = field(16) else {
                return Err("a truncated bignum".into());
            };
            // The digits follow the object (its compacted layout).
            if check && digits != addr + 24 {
                return Err(format!("a bignum whose digits are at {digits:#x}"));
            }
        }
        _ => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_olean::image::TAG_ARRAY as ARRAY;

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

    /// spec 017 FR22: a file is walked a stretch at a time as it's walked in memory, wherever a stretch ends: in a header, in
    /// an object, behind one of 41 bytes whose end isn't the next one's beginning; valid, with any byte of it another, and cut
    /// short. (A stretch that ended there had every module with such an object refused, one of ProofWidgets' among them.)
    #[test]
    fn a_file_is_walked_alike_wherever_its_stretches_end() {
        let mut r = Region::new();
        let s = r.string("héllo");
        let long = r.string(&"x".repeat(150));
        let odd = r.addr();
        r.header(41, 1, 3);
        r.word(s);
        r.bytes.extend_from_slice(&[7; 25]);
        r.pad();
        let n = r.mpz(&[1, 2, 3, 4, 5, 6]);
        let a = r.addr();
        r.header(0, 0, ARRAY);
        r.word(3);
        r.word(3);
        for field in [odd, long, n] {
            r.word(field);
        }
        let last = r.ctor(1, &[a, 0x3, s]);
        let whole = r.root(last);
        assert!(check(&whole).is_ok());

        let path = std::env::temp_dir().join(format!("slean-stretches-{}", std::process::id()));
        let alike = |data: &[u8], stretches: &mut dyn Iterator<Item = usize>| {
            let head = b"what comes before it";
            std::fs::write(&path, [head, data].concat()).unwrap();
            let file = std::fs::File::open(&path).unwrap();
            let section = head.len()..head.len() + data.len();
            let there = check(data).map(|s| s.words);
            for n in stretches {
                let mut stretch = vec![0; n];
                let section = section.clone();
                let walked = by_stretches(&file, section, BASE, &[], Policy::DATA, &mut stretch);
                assert_eq!(walked.unwrap().map(|s| s.words), there, "stretches of {n}");
            }
        };
        alike(&whole, &mut (1..whole.len() + 10));
        for at in 0..whole.len() {
            for flip in [1, 0x80, 0xff] {
                let mut data = whole.clone();
                data[at] ^= flip;
                alike(&data, &mut [1, 48, 96].into_iter());
            }
            alike(&whole[..at], &mut [1, 48, 96].into_iter());
        }
        // A file that ends before its section does is one that somebody changes.
        let file = std::fs::File::open(&path).unwrap();
        let past = 0..file.metadata().unwrap().len() as usize + 1;
        assert!(validate_file(&file, past, BASE, &[], Policy::DATA).is_err());
        std::fs::remove_file(&path).unwrap();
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
    /// the closure is allowed under the sealed policy.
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
        assert!(validate(&data, BASE, &[], Policy::SEALED).is_ok());
    }

    /// spec 017 FR22: a bignum whose digits pointer leaves the object, a string without its
    /// terminator, with a wrong character count or with a mark of the runtime's, and an array over its capacity are refused.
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
        for mark in [1, 0x40, 0x80, 0xff] {
            let mut r = Region::new();
            let s = r.string("ab");
            let mut data = r.root(s);
            data[(s - BASE) as usize + 6] = mark;
            assert!(check(&data).unwrap_err().reason.contains("marks"));
        }
        let mut r = Region::new();
        let a = r.addr();
        r.header(0, 0, ARRAY);
        r.word(3);
        r.word(1);
        r.word(1);
        assert!(check(&r.root(a)).unwrap_err().reason.contains("capacity"));
    }

    /// spec 017 FR22: a pointer must be a multiple of 8 bytes from its region's base: one 4 bytes
    /// into an earlier object (whose 8-byte word starts an object), into a dependency's object or
    /// into a dependency taken without its object starts is refused, as is an object pointing at
    /// itself; the same pointers aligned are taken.
    #[test]
    fn misaligned_and_self_pointers_are_refused() {
        let mut r = Region::new();
        let s = r.string("abc");
        let c = r.ctor(0, &[s + 4]);
        assert!(check(&r.root(c)).is_err());
        let mut r = Region::new();
        let s = r.string("abc");
        let c = r.ctor(0, &[s]);
        assert!(check(&r.root(c)).is_ok());
        let mut r = Region::new();
        let c = r.addr();
        r.header(8, 1, 0);
        r.word(c);
        assert!(check(&r.root(c)).is_err());
        let mut dep = Region::new();
        let ds = dep.string("dep");
        let dep_data = dep.root(ds);
        let dep_starts = check(&dep_data).unwrap();
        let other = BASE + 0x100_0000;
        let mk = |target: u64| {
            let mut r = Region::new();
            let _ = r.ctor(0, &[]);
            let c = r.ctor(0, &[target]);
            let mut data = r.root(c);
            // The region at `other`: rebase its own pointers (only the root is one).
            data[..8].copy_from_slice(&(c - BASE + other).to_le_bytes());
            data
        };
        for starts in [Some(std::sync::Arc::new(dep_starts)), None] {
            let deps = [Dep {
                base: BASE,
                size: dep_data.len() as u64,
                starts,
            }];
            assert!(validate(&mk(ds), other, &deps, Policy::DATA).is_ok());
            assert!(validate(&mk(ds + 4), other, &deps, Policy::DATA).is_err());
            assert!(validate(&mk(ds + 2), other, &deps, Policy::DATA).is_err());
        }
    }

    /// spec 017 FR22: a pointer into the region's own range must reach one of its earlier objects,
    /// even where a dependency's range overlaps it and has an object there (a relocated region
    /// moves every pointer into its range).
    #[test]
    fn a_pointer_into_the_region_is_checked_against_the_region_alone() {
        let mut dep = Region::new();
        let _ = dep.ctor(0, &[]);
        let ds = dep.string("dep");
        let dep_data = dep.root(ds);
        let dep_starts = check(&dep_data).unwrap();
        assert_eq!(ds, BASE + 16);
        let deps = [Dep {
            base: BASE,
            size: dep_data.len() as u64,
            starts: Some(std::sync::Arc::new(dep_starts)),
        }];
        // The region at the same base: an object over 8..24, then one pointing at 16.
        let mut r = Region::new();
        let a = r.addr();
        r.header(16, 0, 0);
        r.word(0);
        let c = r.ctor(0, &[ds]);
        let data = r.root(c);
        let err = validate(&data, BASE, &deps, Policy::DATA).unwrap_err();
        assert!(err.reason.contains("not an earlier object"), "{err:?}");
        let _ = a;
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
