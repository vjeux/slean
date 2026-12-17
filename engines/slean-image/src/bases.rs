//! spec 011 FR29: subset-base images.
//!
//! Each image a save writes records its import's module set in `bases/<key>.base` beside it. The
//! set is what the image depends on besides its modules (the trust level, flags and options of the
//! import, the binary and its libraries: [`ModuleSet::env`]), its module count, and its elements: a
//! 64-bit hash of each module name, and of each region's identity (its bytes as the import key names
//! them, its size and its base address), sorted. An image `B` can serve an import `M` as its base
//! when `B`'s elements are all `M`'s ([`ModuleSet::is_subset_of`]): every module of `B` is imported
//! by `M`, from the same bytes mapped at the same addresses, which the image's references into its
//! dependency regions need; the import then applies only the delta `M \ B` (FR31).
//! [`find_best_subset_base`] finds the largest such base among the directory's images: it reads the
//! records' headers first and then whole records largest first, until one is a subset.
//!
//! A miss finds its base (logged as `base <key> <pid> <base key> <delta>`, spec 007 FR4), which
//! the import extends with its other modules when no save follows the miss (spec 011 FR31).
//!
//! A record is not authenticated: it chooses which image an import tries as its base, and a base is
//! loaded only through the image's own authentication and the record of the files its key covers
//! (`key_files::check`), which a module set's elements were taken from.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};

/// spec 011 FR29: an import's module set (see the module documentation).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModuleSet {
    /// The digest (32 hex digits) of what the import's images depend on besides the modules: the
    /// trust level, flags, options, the binary and its libraries.
    pub env: String,
    /// The number of modules the import's closure holds.
    pub modules: u32,
    /// The elements, sorted and without duplicates ([`ModuleSet::new`]).
    pub elems: Vec<u64>,
}

/// spec 011 FR29: the base an import found: the image's key and its module count.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseMatch {
    pub key: String,
    pub modules: u32,
}

impl ModuleSet {
    /// A module set of `elems` in any order (sorted and deduplicated here).
    pub fn new(env: String, modules: u32, mut elems: Vec<u64>) -> ModuleSet {
        elems.sort_unstable();
        elems.dedup();
        ModuleSet {
            env,
            modules,
            elems,
        }
    }

    /// Whether every element of `self` is one of `m`'s, for the same environment and no more
    /// modules: `self`'s image can serve `m`'s import as its base. A merge of the two sorted element
    /// lists, galloping through `m`'s when `self`'s is much shorter, which stops at the first element
    /// `m` lacks.
    pub fn is_subset_of(&self, m: &ModuleSet) -> bool {
        if self.env != m.env || self.modules > m.modules || self.elems.len() > m.elems.len() {
            return false;
        }
        let mut j = 0;
        self.elems.iter().all(|&x| {
            j = seek(&m.elems, j, x);
            let found = m.elems.get(j) == Some(&x);
            j += 1;
            found
        })
    }

    /// The record's bytes ([`MAGIC`], the environment digest, the module and element counts, then
    /// each element), little-endian.
    fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(HEADER + 8 * self.elems.len());
        out.extend_from_slice(MAGIC);
        // the digest's 32 hex digits (`Digest::finish`): a record of any other length would never
        // match an import, without saying why
        debug_assert_eq!(self.env.len(), 32, "{}", self.env);
        let mut env = [b'0'; 32];
        let e = self.env.as_bytes();
        env[..e.len().min(32)].copy_from_slice(&e[..e.len().min(32)]);
        out.extend_from_slice(&env);
        out.extend_from_slice(&self.modules.to_le_bytes());
        out.extend_from_slice(&(self.elems.len() as u32).to_le_bytes());
        for x in &self.elems {
            out.extend_from_slice(&x.to_le_bytes());
        }
        out
    }
}

/// The first index of `b[j..]` (sorted) holding an element `>= x`: doubling steps from `j`, then a
/// binary search within the last one, so that a merge of a short list into a long one costs a
/// logarithm per element and of two lists of a size a step or two.
fn seek(b: &[u64], mut j: usize, x: u64) -> usize {
    let mut step = 1;
    let mut hi = j;
    while hi < b.len() && b[hi] < x {
        j = hi + 1;
        hi = j + step;
        step *= 2;
    }
    let hi = hi.min(b.len());
    j + b[j..hi].partition_point(|&y| y < x)
}

/// [`ModuleSet::is_subset_of`] for the base record `path`, read as it is merged (64 KiB at a time):
/// a record with an element the import lacks is rejected at that element, without the rest read (an
/// `import Mathlib` record is 0.5 MB). False when the file is not a whole record.
fn record_is_subset(path: &Path, m: &ModuleSet) -> bool {
    use std::io::Read as _;
    const CHUNK: usize = 8192;
    let Ok(mut f) = std::fs::File::open(path) else {
        return false;
    };
    let mut head = [0u8; HEADER];
    if f.read_exact(&mut head).is_err() {
        return false;
    }
    let Some((env, modules, n)) = header(&head) else {
        return false;
    };
    if env != m.env.as_bytes() || modules > m.modules || n as usize > m.elems.len() {
        return false;
    }
    let mut buf = vec![0u8; 8 * CHUNK];
    let (mut left, mut j, mut prev) = (n as usize, 0, None);
    while left > 0 {
        let k = left.min(CHUNK);
        if f.read_exact(&mut buf[..8 * k]).is_err() {
            return false;
        }
        for c in buf[..8 * k].chunks_exact(8) {
            let x = u64::from_le_bytes(c.try_into().unwrap());
            // a record is written sorted: anything else is not one
            if prev.is_some_and(|p| p >= x) {
                return false;
            }
            prev = Some(x);
            j = seek(&m.elems, j, x);
            if m.elems.get(j) != Some(&x) {
                return false;
            }
            j += 1;
        }
        left -= k;
    }
    // nothing after the elements
    matches!(f.read(&mut [0u8; 1]), Ok(0))
}

/// The first bytes of a base record.
const MAGIC: &[u8; 16] = b"slean base v1\n\0\0";

/// The size of a record's header: [`MAGIC`], the environment digest, the module and element counts.
const HEADER: usize = 16 + 32 + 4 + 4;

/// A record's header: its environment digest, module count and element count; `None` when the bytes
/// are not one.
fn header(b: &[u8]) -> Option<(&[u8], u32, u32)> {
    if b.len() < HEADER || &b[..16] != MAGIC {
        return None;
    }
    let env = &b[16..48];
    let modules = u32::from_le_bytes(b[48..52].try_into().ok()?);
    let n = u32::from_le_bytes(b[52..56].try_into().ok()?);
    Some((env, modules, n))
}

/// A record's module set; `None` when the bytes are not a whole record.
fn decode(b: &[u8]) -> Option<ModuleSet> {
    let (env, modules, n) = header(b)?;
    let body = &b[HEADER..];
    if body.len() != 8 * n as usize {
        return None;
    }
    let elems: Vec<u64> = body
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect();
    // a record is written sorted: anything else is not one
    if elems.windows(2).any(|w| w[0] >= w[1]) {
        return None;
    }
    Some(ModuleSet {
        env: String::from_utf8(env.to_vec()).ok()?,
        modules,
        elems,
    })
}

/// The directory of the base records of the image directory `dir`.
pub fn dir_of(dir: &Path) -> PathBuf {
    dir.join("bases")
}

/// The base record of the image `key` of the image directory `dir`.
pub fn path(dir: &Path, key: &str) -> PathBuf {
    dir_of(dir).join(format!("{key}.base"))
}

/// Writes the base record of the image `key` (through a temporary name), best effort: an image
/// without one is still hit by its own key, and only serves no other import as a base.
pub fn write(dir: &Path, key: &str, set: &ModuleSet) {
    use std::io::Write as _;
    let to = path(dir, key);
    if std::fs::create_dir_all(dir_of(dir)).is_err() {
        return;
    }
    let tmp = to.with_extension(format!("base.{}", std::process::id()));
    let written = std::fs::File::create(&tmp).and_then(|mut f| f.write_all(&set.encode()));
    if written.is_err() || std::fs::rename(&tmp, &to).is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
}

/// The module set the base record `path` holds; `None` when there is none or it is not a whole one.
pub fn read(path: &Path) -> Option<ModuleSet> {
    decode(&std::fs::read(path).ok()?)
}

/// The header of the base record `path` (its environment digest, module and element counts), read
/// alone.
fn read_header(path: &Path) -> Option<(String, u32, u32)> {
    use std::io::Read as _;
    let mut b = [0u8; HEADER];
    std::fs::File::open(path).ok()?.read_exact(&mut b).ok()?;
    let (env, modules, n) = header(&b)?;
    Some((String::from_utf8(env.to_vec()).ok()?, modules, n))
}

/// Removes the base record of the image `key` (evicted, or found stale).
pub fn remove(dir: &Path, key: &str) {
    let _ = std::fs::remove_file(path(dir, key));
}

/// spec 011 FR29: the image of `dir` whose import is the largest subset of the import `m` (the most
/// modules, [`ModuleSet::is_subset_of`]), among the images still there; `None` when there is none.
pub fn find_best_subset_base(dir: &Path, m: &ModuleSet) -> Option<BaseMatch> {
    let entries = std::fs::read_dir(dir_of(dir)).ok()?;
    // the candidates by their headers alone: the same environment, no more modules or elements
    let mut cands: Vec<(u32, String, PathBuf)> = entries
        .flatten()
        .filter_map(|e| {
            let p = e.path();
            if p.extension()? != "base" {
                return None;
            }
            let key = p.file_stem()?.to_str()?.to_owned();
            let (env, modules, n) = read_header(&p)?;
            (env == m.env && modules <= m.modules && n as usize <= m.elems.len())
                .then_some((modules, key, p))
        })
        .collect();
    // the largest first; the first subset wins
    cands.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    cands.into_iter().find_map(|(modules, key, p)| {
        (dir.join(format!("{key}.img")).exists() && record_is_subset(&p, m))
            .then_some(BaseMatch { key, modules })
    })
}

/// spec 011 FR29: the delta of the import `m` over its base `base` (all of its modules without one).
pub fn delta(m: &ModuleSet, base: Option<&BaseMatch>) -> u32 {
    m.modules.saturating_sub(base.map_or(0, |b| b.modules))
}

/// spec 011 FR29: an element of a module set: `tag` and each of `parts` (each preceded by its
/// length) folded eight bytes at a time (`FxHash`'s step: an `import Mathlib` key has 55,625
/// regions), then splitmix64's finalizer, so that elements spread over the whole `u64` range.
pub fn elem(tag: u8, parts: &[&[u8]]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut eat = |w: u64| {
        h = (h.rotate_left(5) ^ w).wrapping_mul(0x517c_c1b7_2722_0a95);
    };
    eat(tag as u64);
    for p in parts {
        eat(p.len() as u64);
        let mut words = p.chunks_exact(8);
        for w in &mut words {
            eat(u64::from_le_bytes(w.try_into().unwrap()));
        }
        let rest = words.remainder();
        if !rest.is_empty() {
            let mut w = [0u8; 8];
            w[..rest.len()].copy_from_slice(rest);
            eat(u64::from_le_bytes(w));
        }
    }
    let mut z = h;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// The element tag of a module name.
pub const NAME: u8 = b'N';

/// The element tag of a region.
pub const REGION: u8 = b'R';

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_dir(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!(
            "slean-image-bases-{tag}-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// A module set of `modules` modules whose elements are `elems` (any order).
    fn set(env: &str, modules: u32, elems: impl IntoIterator<Item = u64>) -> ModuleSet {
        ModuleSet::new(format!("{env:0>32}"), modules, elems.into_iter().collect())
    }

    /// An image of `dir` with the base record of `s` (the image file's bytes do not matter here).
    fn image(dir: &Path, key: &str, s: &ModuleSet) {
        std::fs::write(dir.join(format!("{key}.img")), b"").unwrap();
        write(dir, key, s);
    }

    /// spec 011 FR29: an import's base is the cached image whose module set is the largest subset of
    /// its own, for the same environment; an image with a module the import lacks, or a module's
    /// other bytes, is none, and neither is one whose image is gone.
    #[test]
    fn the_base_is_the_largest_cached_subset() {
        let dir = temp_dir("subset");
        let m = set("e", 300, 0..1000u64);
        assert_eq!(find_best_subset_base(&dir, &m), None, "no image yet");
        image(&dir, "small", &set("e", 100, 0..300u64));
        image(&dir, "large", &set("e", 250, 0..800u64));
        // an element the import lacks (a module it does not import, or another file's bytes)
        image(&dir, "other", &set("e", 290, (0..900u64).chain([5000])));
        // another environment (options, flags, binary)
        image(&dir, "env", &set("f", 299, 0..999u64));
        // more modules than the import
        image(&dir, "more", &set("e", 301, 0..1000u64));
        let best = find_best_subset_base(&dir, &m).unwrap();
        assert_eq!(
            best,
            BaseMatch {
                key: "large".into(),
                modules: 250
            }
        );
        assert_eq!(delta(&m, Some(&best)), 50);
        assert_eq!(delta(&m, None), 300);
        // the largest image gone (evicted): the next largest
        std::fs::remove_file(dir.join("large.img")).unwrap();
        assert_eq!(find_best_subset_base(&dir, &m).unwrap().key, "small");
        // the same module set is its own base (no delta)
        image(&dir, "same", &m);
        let same = find_best_subset_base(&dir, &m).unwrap();
        assert_eq!((same.key.as_str(), delta(&m, Some(&same))), ("same", 0));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR29: the subset test is exact on sorted elements, long or short, wherever the
    /// missing element falls.
    #[test]
    fn subsets_are_exact() {
        let m = set("e", 10, (0..20_000u64).map(|i| i * 3));
        assert!(set("e", 1, [0]).is_subset_of(&m));
        assert!(set("e", 1, [59_997]).is_subset_of(&m));
        assert!(set("e", 5, (0..20_000u64).step_by(997).map(|i| i * 3)).is_subset_of(&m));
        assert!(m.is_subset_of(&m));
        for missing in [1u64, 30_001, 59_998, 1 << 40] {
            let b = set("e", 5, (0..100u64).map(|i| i * 3).chain([missing]));
            assert!(!b.is_subset_of(&m), "{missing}");
        }
        assert!(set("e", 0, []).is_subset_of(&m));
        assert!(!set("e", 11, [0]).is_subset_of(&m), "more modules");
        assert!(!set("x", 1, [0]).is_subset_of(&m), "another environment");
    }

    /// spec 011 FR29: a base record reads back as written; a truncated, unsorted or foreign file is
    /// none, and one with a bad header is no candidate.
    #[test]
    fn base_records_round_trip_and_bad_ones_are_none() {
        let dir = temp_dir("records");
        let s = set("abc", 3, [9, 1, 5, 5]);
        write(&dir, "k", &s);
        assert_eq!(read(&path(&dir, "k")), Some(s.clone()));
        assert_eq!(s.elems, [1, 5, 9]);
        let mut bytes = std::fs::read(path(&dir, "k")).unwrap();
        bytes.pop();
        std::fs::write(path(&dir, "t"), &bytes).unwrap();
        assert_eq!(read(&path(&dir, "t")), None, "truncated");
        let mut unsorted = s.encode();
        let n = unsorted.len();
        unsorted[n - 8..].copy_from_slice(&0u64.to_le_bytes());
        std::fs::write(path(&dir, "u"), &unsorted).unwrap();
        assert_eq!(read(&path(&dir, "u")), None, "unsorted");
        std::fs::write(path(&dir, "f"), b"not a base record at all, really").unwrap();
        assert_eq!(read(&path(&dir, "f")), None, "foreign");
        for k in ["t", "u", "f"] {
            std::fs::write(dir.join(format!("{k}.img")), b"").unwrap();
        }
        let m = set("abc", 3, [1, 5, 9]);
        assert_eq!(find_best_subset_base(&dir, &m), None, "k has no image");
        std::fs::write(dir.join("k.img"), b"").unwrap();
        assert_eq!(find_best_subset_base(&dir, &m).unwrap().key, "k");
        remove(&dir, "k");
        assert_eq!(find_best_subset_base(&dir, &m), None);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR29: elements tell names from regions and parts apart, and spread over the range.
    #[test]
    fn elements_are_distinct_and_spread() {
        assert_ne!(elem(NAME, &[b"Init"]), elem(REGION, &[b"Init"]));
        assert_ne!(elem(NAME, &[b"ab", b"c"]), elem(NAME, &[b"a", b"bc"]));
        assert_ne!(elem(NAME, &[b"a"]), elem(NAME, &[b"a\0"]));
        assert_ne!(elem(NAME, &[b"abcdefgh"]), elem(NAME, &[b"abcdefgh", b""]));
        assert_eq!(elem(NAME, &[b"x"]), elem(NAME, &[b"x"]));
        let top: std::collections::HashSet<u64> = (0..1000u64)
            .map(|i| elem(REGION, &[&i.to_le_bytes()]) >> 60)
            .collect();
        assert_eq!(top.len(), 16, "the top bits take every value");
    }

    /// spec 011 FR29: finding the base among `import Mathlib`-sized records (55,625 regions and 10,000
    /// modules each, eight of them, the seven larger ones another project's) takes about a millisecond;
    /// printed, not asserted (a loaded box).
    #[test]
    fn finding_a_base_among_mathlib_sized_records() {
        let dir = temp_dir("speed");
        let n = 65_000u64;
        let mix = |i: u64| elem(REGION, &[&i.to_le_bytes()]);
        let m = set("e", 10_050, (0..n + 300).map(mix));
        for k in 0..7u64 {
            // larger, so tried first: another project's 10 modules (100 elements) the import lacks
            image(
                &dir,
                &format!("other{k}"),
                &set(
                    "e",
                    10_010,
                    (0..n - 100)
                        .map(mix)
                        .chain((0..100).map(|j| mix(1 << 40 | k << 20 | j))),
                ),
            );
        }
        image(&dir, "base", &set("e", 10_000, (0..n).map(mix)));
        let t = std::time::Instant::now();
        let runs = 20;
        for _ in 0..runs {
            assert_eq!(find_best_subset_base(&dir, &m).unwrap().key, "base");
        }
        eprintln!(
            "find_best_subset_base over 8 records of {n} elements: {:?} per lookup",
            t.elapsed() / runs
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
