//! Compacted object regions: Lean's object graphs as laid out in .olean files.
//!
//! A module's files form a *chain* that shares one address space: `X.olean`, `X.olean.server`
//! and `X.olean.private` (or `X.ir.sig` and `X.ir`) are written by one compactor, each part
//! starting at the next 64 KiB boundary, and later parts point into earlier ones. Pointers are
//! absolute addresses in that layout (`header.base_addr` + file offset), so this module never
//! relocates anything: it translates addresses to file offsets on access.
//!
//! Object layouts are Lean's (`src/include/lean/lean.h`, `src/runtime/compact.cpp`,
//! `src/runtime/object.h` of lean4 v4.37.0). Every object starts with an 8-byte header
//! `{ m_rc: i32 (0 in a region), m_cs_sz: u16, m_other: u8, m_tag: u8 }`.

use crate::error::{Error, Result, corrupt};
use crate::header::{HEADER_SIZE, Header};
use memmap2::Mmap;
use std::fmt;
use std::path::{Path, PathBuf};

pub const TAG_MAX_CTOR: u8 = 243;
pub const TAG_PROMISE: u8 = 244;
pub const TAG_CLOSURE: u8 = 245;
pub const TAG_ARRAY: u8 = 246;
pub const TAG_STRUCT_ARRAY: u8 = 247;
pub const TAG_SCALAR_ARRAY: u8 = 248;
pub const TAG_STRING: u8 = 249;
pub const TAG_MPZ: u8 = 250;
pub const TAG_THUNK: u8 = 251;
pub const TAG_TASK: u8 = 252;
pub const TAG_REF: u8 = 253;
pub const TAG_EXTERNAL: u8 = 254;
pub const TAG_RESERVED: u8 = 255;

/// A Lean object pointer as stored in a region: either a boxed scalar (odd: `n << 1 | 1`) or
/// the absolute address of an object.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Ptr(pub u64);

impl Ptr {
    #[inline]
    pub fn is_scalar(self) -> bool {
        self.0 & 1 == 1
    }

    /// The value of a boxed scalar (`lean_unbox`).
    #[inline]
    pub fn unbox(self) -> Option<u64> {
        self.is_scalar().then_some(self.0 >> 1)
    }

    /// `lean_box(n)`.
    #[inline]
    pub fn boxed(n: u64) -> Ptr {
        Ptr(n << 1 | 1)
    }
}

impl fmt::Debug for Ptr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.unbox() {
            Some(n) => write!(f, "box({n})"),
            None => write!(f, "{:#x}", self.0),
        }
    }
}

enum Bytes {
    Mapped(Mmap),
    Owned(Vec<u8>),
}

impl std::ops::Deref for Bytes {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match self {
            Bytes::Mapped(m) => m,
            Bytes::Owned(v) => v,
        }
    }
}

/// One file of a chain.
pub struct Part {
    path: PathBuf,
    bytes: Bytes,
    header: Header,
    /// File offset of the compacted data: the root slot, then the objects.
    data_start: usize,
    /// File offset one past the compacted data.
    data_end: usize,
    root: Ptr,
    /// v3 only: data-relative offsets of closures' function pointers.
    closure_offsets: Vec<u64>,
}

impl Part {
    pub fn open(path: &Path) -> Result<Part> {
        let file = match std::fs::File::open(path) {
            Ok(f) => f,
            // spec 017 DEC-7: a region cache entry's parts live in its content-addressed archive.
            Err(e) => {
                return match crate::archive::read_content_addressed(path) {
                    Some(bytes) => Part::from_vec(path.to_path_buf(), bytes),
                    None => Err(Error::Io(path.to_path_buf(), e)),
                };
            }
        };
        // SAFETY: the map is read-only. Modifying an .olean while it is mapped is undefined
        // behavior, the same assumption Lean makes when it maps them.
        #[allow(unsafe_code)]
        let map = unsafe { Mmap::map(&file) }.map_err(|e| Error::Io(path.to_path_buf(), e))?;
        Part::new(path.to_path_buf(), Bytes::Mapped(map))
    }

    pub fn from_vec(path: PathBuf, bytes: Vec<u8>) -> Result<Part> {
        Part::new(path, Bytes::Owned(bytes))
    }

    fn new(path: PathBuf, bytes: Bytes) -> Result<Part> {
        let header = Header::parse(&bytes, &path)?;
        let bad = |msg: &str| Error::In(path.clone(), Box::new(corrupt(msg)));
        let (data_start, data_end, closure_offsets) = if header.version == 2 {
            (HEADER_SIZE, bytes.len(), Vec::new())
        } else {
            let size = read_u64(&bytes, HEADER_SIZE).ok_or_else(|| bad("missing data size"))?;
            let start = HEADER_SIZE + 8;
            let end = usize::try_from(size)
                .ok()
                .and_then(|s| start.checked_add(s))
                .filter(|&e| e <= bytes.len())
                .ok_or_else(|| bad("data size exceeds the file"))?;
            let n = read_u32(&bytes, end).ok_or_else(|| bad("missing closure table"))?;
            // As many entries as the file holds at most, before any room is made for them
            // (perf-sat's fuzzing: up to 34 GB asked for).
            if n as usize > (bytes.len() - end - 4) / 8 {
                return Err(bad("a closure table longer than its file"));
            }
            let mut offs = Vec::with_capacity(n as usize);
            for i in 0..n as usize {
                offs.push(
                    read_u64(&bytes, end + 4 + 8 * i)
                        .ok_or_else(|| bad("truncated closure table"))?,
                );
            }
            (start, end, offs)
        };
        if data_end < data_start + 8 || data_end % 8 != 0 {
            return Err(bad("data section is not a whole number of words"));
        }
        let root =
            Ptr(read_u64(&bytes, data_start).ok_or_else(|| bad("data section past the file"))?);
        Ok(Part {
            path,
            bytes,
            header,
            data_start,
            data_end,
            root,
            closure_offsets,
        })
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn header(&self) -> &Header {
        &self.header
    }

    /// The root object of this part (for module files, a `ModuleData`).
    pub fn root(&self) -> Ptr {
        self.root
    }

    pub fn base(&self) -> u64 {
        self.header.base_addr
    }

    /// File size in bytes.
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// The whole file.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The compacted data section (root slot first).
    pub fn data(&self) -> &[u8] {
        &self.bytes[self.data_start..self.data_end]
    }

    pub fn closure_offsets(&self) -> &[u64] {
        &self.closure_offsets
    }

    /// Address range of the objects in this part.
    pub fn object_range(&self) -> std::ops::Range<u64> {
        let b = self.base();
        b + self.data_start as u64 + 8..b + self.data_end as u64
    }

    #[inline]
    fn contains(&self, addr: u64) -> Option<usize> {
        let off = addr.wrapping_sub(self.header.base_addr);
        (off >= self.data_start as u64 + 8 && off < self.data_end as u64).then_some(off as usize)
    }
}

/// The parts of one chain, mapped as one address space.
pub struct Image {
    parts: Vec<Part>,
}

impl Image {
    /// Open a chain of parts written by one `saveModuleDataParts` call, in order (e.g.
    /// `[X.olean, X.olean.server, X.olean.private]` or `[X.ir.sig, X.ir]`). A prefix of a
    /// chain is also a valid chain.
    pub fn open_chain<P: AsRef<Path>>(paths: &[P]) -> Result<Image> {
        let parts = paths
            .iter()
            .map(|p| Part::open(p.as_ref()))
            .collect::<Result<Vec<_>>>()?;
        Image::from_parts(parts)
    }

    /// Open a module's `.olean`, plus its `.olean.server` and `.olean.private` parts when the
    /// module participates in the module system (`ModuleData.isModule`).
    pub fn open_module(olean: &Path) -> Result<Image> {
        let main = Part::open(olean)?;
        let mut img = Image::from_parts(vec![main])?;
        let is_module = img
            .module_is_module(img.root())
            .map_err(|e| e.in_file(olean))?;
        if is_module {
            img.push(Part::open(&add_extension(olean, "server"))?)?;
            img.push(Part::open(&add_extension(olean, "private"))?)?;
        }
        Ok(img)
    }

    pub fn from_parts(parts: Vec<Part>) -> Result<Image> {
        let mut img = Image {
            parts: Vec::with_capacity(parts.len()),
        };
        for p in parts {
            img.push(p)?;
        }
        Ok(img)
    }

    fn push(&mut self, part: Part) -> Result<()> {
        if let Some(prev) = self.parts.last() {
            if part.header.githash != prev.header.githash {
                return Err(Error::In(
                    part.path.clone(),
                    Box::new(corrupt(format!(
                        "built by Lean {}, but {} by {}",
                        part.header.githash,
                        prev.path.display(),
                        prev.header.githash
                    ))),
                ));
            }
            if part.base() < prev.base() + prev.len() as u64 {
                return Err(Error::In(
                    part.path.clone(),
                    Box::new(corrupt("overlaps the previous part of its chain")),
                ));
            }
        }
        self.parts.push(part);
        Ok(())
    }

    pub fn parts(&self) -> &[Part] {
        &self.parts
    }

    /// The root of the last part: for a module chain, the most complete `ModuleData`.
    pub fn root(&self) -> Ptr {
        self.parts.last().map_or(Ptr::boxed(0), |p| p.root)
    }

    /// Total size of the files.
    pub fn byte_len(&self) -> usize {
        self.parts.iter().map(|p| p.len()).sum()
    }

    /// Index of the part holding `addr`, if any.
    #[inline]
    pub fn part_of(&self, addr: u64) -> Option<usize> {
        self.parts.iter().rposition(|p| p.contains(addr).is_some())
    }

    #[inline]
    fn locate(&self, addr: u64) -> Option<(&Part, usize)> {
        for p in self.parts.iter().rev() {
            if let Some(off) = p.contains(addr) {
                return Some((p, off));
            }
        }
        None
    }

    /// The object at `p`.
    pub fn obj(&self, p: Ptr) -> Result<Obj<'_>> {
        if p.is_scalar() {
            return Err(corrupt(format!("expected an object, found {p:?}")));
        }
        if !p.0.is_multiple_of(8) {
            return Err(corrupt(format!("misaligned object pointer {p:?}")));
        }
        let (part, off) = self
            .locate(p.0)
            .ok_or_else(|| corrupt(format!("pointer {p:?} is outside its chain")))?;
        let end = part.data_end;
        let b = &part.bytes[off..end];
        let size = crate::layout::layout(b, part.header.gmp())
            .map_err(|e| corrupt(format!("malformed object at {p:?}: {e}")))?
            .size;
        if size > b.len() {
            return Err(corrupt(format!(
                "object at {p:?} ({size} bytes) runs past the end of its part"
            )));
        }
        Ok(Obj {
            ptr: p,
            b: &b[..size],
            gmp: part.header.gmp(),
        })
    }

    /// The object at `p`, which must have tag `tag`.
    pub fn obj_tagged(&self, p: Ptr, tag: u8, what: &str) -> Result<Obj<'_>> {
        let o = self
            .obj(p)
            .map_err(|e| corrupt(format!("expected {what}: {e}")))?;
        if o.tag() != tag {
            return Err(corrupt(format!(
                "expected {what} at {p:?}, found an object with tag {}",
                o.tag()
            )));
        }
        Ok(o)
    }

    /// A constructor object of `Ctor` tag `tag` with exactly `num_objs` object fields, or a
    /// boxed scalar when `num_objs == 0`... callers check scalars themselves.
    pub fn ctor(&self, p: Ptr, what: &str) -> Result<Obj<'_>> {
        let o = self
            .obj(p)
            .map_err(|e| corrupt(format!("expected {what}: {e}")))?;
        if !o.is_ctor() {
            return Err(corrupt(format!(
                "expected {what} at {p:?}, found an object with tag {}",
                o.tag()
            )));
        }
        Ok(o)
    }

    pub fn str(&self, p: Ptr) -> Result<&str> {
        self.obj_tagged(p, TAG_STRING, "a String")?.str()
    }

    /// A `ByteArray` (`LeanScalarArray` of 1-byte elements).
    pub fn byte_array(&self, p: Ptr) -> Result<&[u8]> {
        let (elem, bytes) = self
            .obj_tagged(p, TAG_SCALAR_ARRAY, "a ByteArray")?
            .sarray()?;
        if elem != 1 {
            return Err(corrupt(format!(
                "expected a ByteArray at {p:?}, found scalar array with elem_size {elem}"
            )));
        }
        Ok(bytes)
    }

    /// A `Nat`: a boxed scalar or a bignum (v5 scalar array of little-endian 64-bit limbs, or
    /// v2–v4 `TAG_MPZ`).
    pub fn nat(&self, p: Ptr) -> Result<Nat> {
        if let Some(n) = p.unbox() {
            return Ok(Nat::Small(n));
        }
        let o = self.obj(p)?;
        if o.tag() == TAG_SCALAR_ARRAY {
            let (elem, bytes) = o.sarray()?;
            if elem != 1 || bytes.len() % 8 != 0 {
                return Err(corrupt(format!(
                    "expected a big Nat at {p:?}, found scalar array (elem={elem}, len={})",
                    bytes.len()
                )));
            }
            let limbs: Vec<u64> = bytes
                .chunks_exact(8)
                .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
                .collect();
            return Ok(Nat::from_limbs(&limbs));
        }
        let o = self.obj_tagged(p, TAG_MPZ, "a Nat")?;
        let (neg, limbs) = o.mpz_limbs()?;
        if neg {
            return Err(corrupt(format!("negative Nat at {p:?}")));
        }
        Ok(Nat::from_limbs(&limbs))
    }

    /// A `Nat` that must fit in a `u64`.
    pub fn small_nat(&self, p: Ptr) -> Result<u64> {
        match self.nat(p)? {
            Nat::Small(n) => Ok(n),
            Nat::Big(_) => Err(corrupt(format!("Nat at {p:?} does not fit in 64 bits"))),
        }
    }

    /// An `Int`: a boxed 32-bit scalar or a bignum (v5 scalar array: little-endian 64-bit
    /// magnitude limbs, plus one trailing `1` byte if negative; or v2–v4 `TAG_MPZ`).
    pub fn int(&self, p: Ptr) -> Result<Int> {
        if p.is_scalar() {
            return Ok(Int::Small(((p.0 >> 1) as u32) as i32 as i64));
        }
        let o = self.obj(p)?;
        if o.tag() == TAG_SCALAR_ARRAY {
            let (elem, bytes) = o.sarray()?;
            if elem != 1 || bytes.len() % 8 > 1 {
                return Err(corrupt(format!(
                    "expected a big Int at {p:?}, found scalar array (elem={elem}, len={})",
                    bytes.len()
                )));
            }
            let neg = bytes.len() % 8 == 1;
            if neg && bytes[bytes.len() - 1] != 1 {
                return Err(corrupt(format!(
                    "expected sign byte 1 in big Int at {p:?}, found {}",
                    bytes[bytes.len() - 1]
                )));
            }
            let digit_bytes = &bytes[..bytes.len() & !7];
            let limbs: Vec<u64> = digit_bytes
                .chunks_exact(8)
                .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
                .collect();
            return Ok(Int::from_sign_limbs(neg, &limbs));
        }
        let o = self.obj_tagged(p, TAG_MPZ, "an Int")?;
        let (neg, limbs) = o.mpz_limbs()?;
        Ok(Int::from_sign_limbs(neg, &limbs))
    }

    /// The elements of an `Array`.
    pub fn array(&self, p: Ptr) -> Result<ArrayIter<'_>> {
        let o = self.obj_tagged(p, TAG_ARRAY, "an Array")?;
        Ok(ArrayIter { obj: o, i: 0 })
    }

    /// The elements of a `List` (`nil` = box(0), `cons` = tag 1 with head and tail).
    pub fn list(&self, mut p: Ptr) -> Result<Vec<Ptr>> {
        let mut out = Vec::new();
        loop {
            if let Some(n) = p.unbox() {
                if n != 0 {
                    return Err(corrupt(format!("expected a List, found box({n})")));
                }
                return Ok(out);
            }
            let o = self.ctor(p, "a List")?;
            if o.tag() != 1 || o.num_objs() != 2 {
                return Err(corrupt(format!("expected List.cons at {p:?}")));
            }
            out.push(o.field(0)?);
            let next = o.field(1)?;
            check_child(p, next)?;
            p = next;
        }
    }

    /// The components of a `Name`, outermost (root) first.
    pub fn name_components(&self, mut p: Ptr) -> Result<Vec<NameComponent<'_>>> {
        let mut out = Vec::new();
        loop {
            if let Some(n) = p.unbox() {
                if n != 0 {
                    return Err(corrupt(format!("expected a Name, found box({n})")));
                }
                out.reverse();
                return Ok(out);
            }
            let o = self.ctor(p, "a Name")?;
            if o.num_objs() != 2 {
                return Err(corrupt(format!("expected a Name at {p:?}")));
            }
            match o.tag() {
                1 => out.push(NameComponent::Str(self.str(o.field(1)?)?)),
                2 => out.push(NameComponent::Num(self.small_nat(o.field(1)?)?)),
                t => return Err(corrupt(format!("expected a Name at {p:?}, found tag {t}"))),
            }
            let next = o.field(0)?;
            check_child(p, next)?;
            p = next;
        }
    }

    /// A `Name` in dotted form, without Lean's `«»` escaping (for display and lookups).
    pub fn name_string(&self, p: Ptr) -> Result<String> {
        let comps = self.name_components(p)?;
        if comps.is_empty() {
            return Ok("[anonymous]".into());
        }
        let mut s = String::new();
        for (i, c) in comps.iter().enumerate() {
            if i > 0 {
                s.push('.');
            }
            match c {
                NameComponent::Str(x) => s.push_str(x),
                NameComponent::Num(n) => s.push_str(&n.to_string()),
            }
        }
        Ok(s)
    }

    /// Whether the `Name` at `p` is the dotted name `dotted` (components without dots).
    pub fn name_is(&self, p: Ptr, dotted: &str) -> Result<bool> {
        let comps = self.name_components(p)?;
        let mut want = dotted.split('.');
        for c in &comps {
            let Some(w) = want.next() else {
                return Ok(false);
            };
            let ok = match c {
                NameComponent::Str(x) => *x == w,
                NameComponent::Num(n) => w.parse::<u64>() == Ok(*n),
            };
            if !ok {
                return Ok(false);
            }
        }
        Ok(want.next().is_none() && !comps.is_empty())
    }

    /// `ModuleData.isModule` of the module data at `p`.
    fn module_is_module(&self, p: Ptr) -> Result<bool> {
        let o = self.ctor(p, "ModuleData")?;
        Ok(o.scalar_u8(0)? != 0)
    }
}

/// The compactor writes every object after the objects it points to (children first, and a
/// deduplicated or earlier-part child is older still), so in a well-formed chain every pointer
/// goes to a strictly lower address. Checking it on every step makes any traversal terminate,
/// even on corrupt input.
#[inline]
pub fn check_child(parent: Ptr, child: Ptr) -> Result<()> {
    if !child.is_scalar() && child.0 >= parent.0 {
        return Err(corrupt(format!(
            "object at {parent:?} points forward to {child:?}"
        )));
    }
    Ok(())
}

/// `path` with `.ext` appended (`X.olean` → `X.olean.server`).
pub fn add_extension(path: &Path, ext: &str) -> PathBuf {
    let mut s = path.as_os_str().to_owned();
    s.push(".");
    s.push(ext);
    PathBuf::from(s)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameComponent<'a> {
    Str(&'a str),
    Num(u64),
}

#[inline]
fn read_u64(b: &[u8], off: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(off..off + 8)?.try_into().ok()?))
}

#[inline]
fn read_u32(b: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes(b.get(off..off + 4)?.try_into().ok()?))
}

/// A view of one object in an [`Image`]. Its bytes are exactly the object's.
#[derive(Clone, Copy)]
pub struct Obj<'a> {
    pub ptr: Ptr,
    b: &'a [u8],
    gmp: bool,
}

impl<'a> Obj<'a> {
    #[inline]
    pub fn tag(&self) -> u8 {
        self.b[7]
    }

    #[inline]
    pub fn other(&self) -> u8 {
        self.b[6]
    }

    #[inline]
    pub fn cs_sz(&self) -> u16 {
        u16::from_le_bytes([self.b[4], self.b[5]])
    }

    /// The object's bytes (header included).
    pub fn bytes(&self) -> &'a [u8] {
        self.b
    }

    /// Size in bytes, rounded up to the 8-byte alignment of the next object.
    pub fn aligned_size(&self) -> usize {
        self.b.len().next_multiple_of(8)
    }

    #[inline]
    pub fn is_ctor(&self) -> bool {
        self.tag() <= TAG_MAX_CTOR
    }

    /// Number of object fields of a constructor (`lean_ctor_num_objs`).
    #[inline]
    pub fn num_objs(&self) -> usize {
        if self.is_ctor() {
            self.other() as usize
        } else {
            0
        }
    }

    /// Object field `i` of a constructor.
    #[inline]
    pub fn field(&self, i: usize) -> Result<Ptr> {
        if !self.is_ctor() || i >= self.other() as usize {
            return Err(corrupt(format!(
                "field {i} of the object at {:?} (tag {}, {} fields)",
                self.ptr,
                self.tag(),
                self.num_objs()
            )));
        }
        Ok(Ptr(self.word(8 + 8 * i)))
    }

    /// All object fields of a constructor.
    pub fn fields(&self) -> impl Iterator<Item = Ptr> + 'a {
        let n = self.num_objs();
        let b = self.b;
        (0..n).map(move |i| {
            Ptr(u64::from_le_bytes(
                b[8 + 8 * i..16 + 8 * i].try_into().unwrap(),
            ))
        })
    }

    /// The scalar area of a constructor: the bytes after its object fields (including any
    /// padding up to the object's size).
    pub fn scalars(&self) -> &'a [u8] {
        &self.b[8 + 8 * self.num_objs()..]
    }

    fn scalar_bytes(&self, off: usize, n: usize) -> Result<&'a [u8]> {
        let s = self.scalars();
        s.get(off..off + n).ok_or_else(|| {
            corrupt(format!(
                "scalar bytes {off}..{} of the object at {:?} (scalar area {} bytes)",
                off + n,
                self.ptr,
                s.len()
            ))
        })
    }

    /// `lean_ctor_get_uint8(o, num_objs * 8 + off)`.
    pub fn scalar_u8(&self, off: usize) -> Result<u8> {
        Ok(self.scalar_bytes(off, 1)?[0])
    }

    pub fn scalar_u16(&self, off: usize) -> Result<u16> {
        Ok(u16::from_le_bytes(
            self.scalar_bytes(off, 2)?.try_into().unwrap(),
        ))
    }

    pub fn scalar_u32(&self, off: usize) -> Result<u32> {
        Ok(u32::from_le_bytes(
            self.scalar_bytes(off, 4)?.try_into().unwrap(),
        ))
    }

    pub fn scalar_u64(&self, off: usize) -> Result<u64> {
        Ok(u64::from_le_bytes(
            self.scalar_bytes(off, 8)?.try_into().unwrap(),
        ))
    }

    /// A `Bool` scalar field.
    pub fn scalar_bool(&self, off: usize) -> Result<bool> {
        match self.scalar_u8(off)? {
            0 => Ok(false),
            1 => Ok(true),
            v => Err(corrupt(format!(
                "Bool scalar {v} in the object at {:?}",
                self.ptr
            ))),
        }
    }

    #[inline]
    fn word(&self, off: usize) -> u64 {
        u64::from_le_bytes(self.b[off..off + 8].try_into().unwrap())
    }

    /// `m_size` of an array, scalar array or string.
    pub fn size_field(&self) -> u64 {
        self.word(8)
    }

    pub fn array_len(&self) -> Result<usize> {
        self.expect(TAG_ARRAY, "an Array")?;
        let n = self.word(8);
        let cap = self.word(16);
        if n > cap {
            return Err(corrupt(format!(
                "Array at {:?} has size > capacity",
                self.ptr
            )));
        }
        Ok(n as usize)
    }

    pub fn array_get(&self, i: usize) -> Result<Ptr> {
        if i >= self.array_len()? {
            return Err(corrupt(format!("Array index {i} at {:?}", self.ptr)));
        }
        Ok(Ptr(self.word(24 + 8 * i)))
    }

    /// Element size and data of a scalar array (`ByteArray`, `FloatArray`, ...).
    pub fn sarray(&self) -> Result<(usize, &'a [u8])> {
        self.expect(TAG_SCALAR_ARRAY, "a scalar array")?;
        let elem = self.other() as usize;
        let n = usize::try_from(self.word(8)).map_err(|_| corrupt("scalar array size"))?;
        let len = n
            .checked_mul(elem)
            .filter(|&l| l.checked_add(24).is_some_and(|e| e <= self.b.len()))
            .ok_or_else(|| corrupt(format!("scalar array at {:?} overflows", self.ptr)))?;
        Ok((elem, &self.b[24..24 + len]))
    }

    pub fn str(&self) -> Result<&'a str> {
        self.expect(TAG_STRING, "a String")?;
        let size = usize::try_from(self.word(8)).map_err(|_| corrupt("string size"))?;
        if size == 0
            || size.checked_add(32).is_none_or(|e| e > self.b.len())
            || self.b[32 + size - 1] != 0
        {
            return Err(corrupt(format!("malformed String at {:?}", self.ptr)));
        }
        std::str::from_utf8(&self.b[32..32 + size - 1])
            .map_err(|_| corrupt(format!("String at {:?} is not UTF-8", self.ptr)))
    }

    /// `m_length` of a string: its number of Unicode scalar values.
    pub fn str_char_len(&self) -> Result<u64> {
        self.expect(TAG_STRING, "a String")?;
        Ok(self.word(24))
    }

    /// The value of a thunk, task or ref, or the result of a promise.
    pub fn value(&self) -> Result<Ptr> {
        match self.tag() {
            TAG_THUNK | TAG_TASK | TAG_REF | TAG_PROMISE => Ok(Ptr(self.word(8))),
            t => Err(corrupt(format!(
                "expected a thunk/task/ref/promise at {:?}, found tag {t}",
                self.ptr
            ))),
        }
    }

    /// The closure of an unevaluated thunk (`m_value` null, as only heap images write), or
    /// `None` for an evaluated one.
    pub fn thunk_closure(&self) -> Result<Option<Ptr>> {
        self.expect(TAG_THUNK, "a thunk")?;
        Ok((self.word(8) == 0).then(|| Ptr(self.word(16))))
    }

    /// Sign and little-endian 64-bit limbs of a bignum.
    pub fn mpz_limbs(&self) -> Result<(bool, Vec<u64>)> {
        self.expect(TAG_MPZ, "a bignum")?;
        if !self.gmp {
            // Lean's own mpz: { bool m_sign; size_t m_size; mpn_digit (u32) * m_digits } in
            // 24 bytes after the header, digits following the object.
            let neg = self.b[8] != 0;
            let n = usize::try_from(self.word(16)).map_err(|_| corrupt("mpz size"))?;
            let bytes = self
                .b
                .get(32..32 + 4 * n)
                .ok_or_else(|| corrupt(format!("bignum at {:?} overflows", self.ptr)))?;
            let mut limbs = vec![0u64; n.div_ceil(2)];
            for (i, d) in bytes.as_chunks::<4>().0.iter().enumerate() {
                let d = u32::from_le_bytes(*d) as u64;
                limbs[i / 2] |= d << (32 * (i % 2));
            }
            return Ok((neg, limbs));
        }
        // GMP: __mpz_struct { int _mp_alloc; int _mp_size; mp_limb_t * _mp_d } after the
        // header; the compactor puts the limbs right after the object and points _mp_d there.
        let size = i32::from_le_bytes(self.b[12..16].try_into().unwrap());
        let n = size.unsigned_abs() as usize;
        let d = self.word(16);
        if d != self.ptr.0 + 24 {
            return Err(corrupt(format!(
                "bignum at {:?} does not hold its own limbs",
                self.ptr
            )));
        }
        let bytes = self
            .b
            .get(24..24 + 8 * n)
            .ok_or_else(|| corrupt(format!("bignum at {:?} overflows", self.ptr)))?;
        let limbs = bytes
            .as_chunks::<8>()
            .0
            .iter()
            .map(|c| u64::from_le_bytes(*c))
            .collect();
        Ok((size < 0, limbs))
    }

    /// Closure fields: function pointer, arity and captured arguments.
    pub fn closure(&self) -> Result<(u64, u16, Vec<Ptr>)> {
        self.expect(TAG_CLOSURE, "a closure")?;
        let fun = self.word(8);
        let arity = u16::from_le_bytes([self.b[16], self.b[17]]);
        let n = u16::from_le_bytes([self.b[18], self.b[19]]) as usize;
        let args = (0..n).map(|i| Ptr(self.word(24 + 8 * i))).collect();
        Ok((fun, arity, args))
    }

    /// Every pointer this object holds (fields, elements, values).
    pub fn children(&self) -> Vec<Ptr> {
        match self.tag() {
            0..=TAG_MAX_CTOR => self.fields().collect(),
            TAG_ARRAY => {
                let n = (self.word(8) as usize).min((self.b.len() - 24) / 8);
                (0..n).map(|i| Ptr(self.word(24 + 8 * i))).collect()
            }
            TAG_THUNK if self.word(8) == 0 => vec![Ptr(self.word(16))],
            TAG_THUNK | TAG_TASK | TAG_REF | TAG_PROMISE => vec![Ptr(self.word(8))],
            TAG_CLOSURE => self.closure().map(|c| c.2).unwrap_or_default(),
            _ => Vec::new(),
        }
    }

    fn expect(&self, tag: u8, what: &str) -> Result<()> {
        if self.tag() != tag {
            return Err(corrupt(format!(
                "expected {what} at {:?}, found tag {}",
                self.ptr,
                self.tag()
            )));
        }
        Ok(())
    }
}

impl fmt::Debug for Obj<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Obj({:?}, tag {}, other {}, {} bytes)",
            self.ptr,
            self.tag(),
            self.other(),
            self.b.len()
        )
    }
}

pub struct ArrayIter<'a> {
    obj: Obj<'a>,
    i: usize,
}

impl ArrayIter<'_> {
    pub fn len(&self) -> usize {
        self.obj.array_len().unwrap_or(0)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl Iterator for ArrayIter<'_> {
    type Item = Ptr;
    fn next(&mut self) -> Option<Ptr> {
        let p = self.obj.array_get(self.i).ok()?;
        self.i += 1;
        Some(p)
    }
}

/// A natural number: `Small` when it fits in 64 bits, else little-endian limbs without
/// trailing zeros.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Nat {
    Small(u64),
    Big(Box<[u64]>),
}

impl Nat {
    pub fn from_limbs(limbs: &[u64]) -> Nat {
        let n = limbs.iter().rposition(|&l| l != 0).map_or(0, |i| i + 1);
        match n {
            0 => Nat::Small(0),
            1 => Nat::Small(limbs[0]),
            _ => Nat::Big(limbs[..n].into()),
        }
    }

    pub fn limbs(&self) -> Vec<u64> {
        match self {
            Nat::Small(0) => Vec::new(),
            Nat::Small(n) => vec![*n],
            Nat::Big(l) => l.to_vec(),
        }
    }

    /// Decimal digits (divide and conquer would be faster for huge numbers; these are rare).
    pub fn to_decimal(&self) -> String {
        match self {
            Nat::Small(n) => n.to_string(),
            Nat::Big(l) => limbs_to_decimal(l),
        }
    }
}

impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_decimal())
    }
}

fn limbs_to_decimal(limbs: &[u64]) -> String {
    const CHUNK: u128 = 10_000_000_000_000_000_000; // 10^19
    let mut l = limbs.to_vec();
    let mut parts = Vec::new();
    while l.iter().any(|&x| x != 0) {
        let mut rem = 0u128;
        for x in l.iter_mut().rev() {
            let cur = (rem << 64) | *x as u128;
            *x = (cur / CHUNK) as u64;
            rem = cur % CHUNK;
        }
        parts.push(rem as u64);
        while l.last() == Some(&0) {
            l.pop();
        }
    }
    let mut s = parts.pop().unwrap_or(0).to_string();
    for p in parts.iter().rev() {
        s.push_str(&format!("{p:019}"));
    }
    s
}

/// An integer: `Small` when it fits in an `i64`, else sign and magnitude limbs.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Int {
    Small(i64),
    Big { neg: bool, limbs: Box<[u64]> },
}

impl Int {
    pub fn from_sign_limbs(neg: bool, limbs: &[u64]) -> Int {
        match Nat::from_limbs(limbs) {
            Nat::Small(m) if !neg && m <= i64::MAX as u64 => Int::Small(m as i64),
            Nat::Small(m) if neg && m <= 1 << 63 => Int::Small((m as i64).wrapping_neg()),
            Nat::Small(0) => Int::Small(0),
            n => Int::Big {
                neg,
                limbs: n.limbs().into(),
            },
        }
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Int::Small(n) => write!(f, "{n}"),
            Int::Big { neg, limbs } => {
                write!(
                    f,
                    "{}{}",
                    if *neg { "-" } else { "" },
                    limbs_to_decimal(limbs)
                )
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decimal() {
        assert_eq!(Nat::from_limbs(&[]).to_decimal(), "0");
        assert_eq!(Nat::from_limbs(&[5, 0]).to_decimal(), "5");
        assert_eq!(
            Nat::from_limbs(&[0, 1]).to_decimal(),
            "18446744073709551616"
        );
        assert_eq!(
            Nat::from_limbs(&[u64::MAX, u64::MAX]).to_decimal(),
            "340282366920938463463374607431768211455"
        );
    }

    #[test]
    fn ints() {
        assert_eq!(Int::from_sign_limbs(true, &[5]), Int::Small(-5));
        assert_eq!(Int::from_sign_limbs(true, &[1 << 63]), Int::Small(i64::MIN));
        assert_eq!(
            Int::from_sign_limbs(false, &[1 << 63]),
            Int::Big {
                neg: false,
                limbs: vec![1 << 63].into()
            }
        );
    }
}
