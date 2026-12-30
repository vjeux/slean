//! Reading a pack: [`Pack::open`] checks the header and the directory (nothing else is read),
//! and every table view checks each row index, reference and range where it is read
//! (spec 017 DEC-9's three rules): an index at or past its table's length, a reference within a
//! table to a row that is not earlier, or a range past its section is an [`Error`], never a
//! read out of bounds.

use crate::format::*;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_olean::file::Opened;
use slean_olean::image::{TAG_TASK, TAG_THUNK};
use std::fmt;
use std::ops::Range;
use std::sync::Arc;

/// The bytes of a pack: a mapped file, a `Vec<u8>`, ...
pub type Backing = Arc<dyn AsRef<[u8]> + Send + Sync>;

/// Why a pack, or a row of it, cannot be read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The file is shorter than its header, directory or a section says.
    Truncated(&'static str),
    /// Not a pack, or a revision this reader does not know.
    Header(String),
    /// spec 017 FR73: a pack a slean with another number made.
    Made,
    /// spec 017 FR74: a pack whose contents are others than its content id names.
    Altered,
    /// spec 014 FR90: what the file says by names isn't what its tables say.
    TwoThings(&'static str),
    /// spec 035 FR22: the pack of an install that doesn't say of each of its modules which package it's of.
    NoPackage,
    /// A directory entry out of place (overlapping, misaligned, unknown codec).
    Directory(String),
    /// A table this read needs is missing.
    Missing(SectionKind),
    /// A row index at or past its table's length.
    Row {
        table: SectionKind,
        id: u64,
        len: u64,
    },
    /// A reference that breaks a rule: within a table to a row that is not earlier, or an
    /// unknown space.
    Ref {
        table: SectionKind,
        id: u64,
        word: u64,
    },
    /// A row's ranges run past their section or backwards.
    Range { table: SectionKind, id: u64 },
    /// A row that is no object Lean can hold: a constructor of a tag past Lean's last, of 256
    /// fields or more, or of a scalar area of 4096 bytes or more; or a cell or a promise, which is
    /// no data, or a thunk or a task without its value.
    Shape { table: SectionKind, id: u64 },
    /// spec 017 FR71: a table to be written needs a number the pack's own cannot hold (they stay
    /// below `most`).
    Full { table: SectionKind, most: u32 },
    /// spec 017 FR71: a table larger than its numbers can say, or whose last offset is not its
    /// data's end: one written before FR71 with its numbers cut to 32 bits, or a damaged one.
    Cut { table: SectionKind },
}

impl Error {
    /// Of a file that doesn't begin as a pack ([`is_pack`]).
    pub(crate) fn no_pack() -> Error {
        Error::Header("not a slean pack".into())
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Truncated(what) => write!(f, "pack truncated: {what}"),
            Error::Header(m) => write!(f, "pack header: {m}"),
            // (stock Lean's words for an `.olean` another version wrote)
            Error::Made => write!(f, "incompatible header"),
            Error::Altered => {
                write!(f, "its contents are not those that its content id names")
            }
            Error::TwoThings(what) => write!(f, "the file says two things: {what}"),
            Error::NoPackage => write!(f, "pack doesn't say which package its modules are of"),
            Error::Directory(m) => write!(f, "pack directory: {m}"),
            Error::Missing(k) => write!(f, "pack has no {k:?} section"),
            Error::Row { table, id, len } => {
                write!(f, "pack {table:?} row {id} is past the table's {len} rows")
            }
            Error::Ref { table, id, word } => {
                write!(
                    f,
                    "pack {table:?} row {id} holds an invalid reference {word:#x}"
                )
            }
            Error::Range { table, id } => {
                write!(f, "pack {table:?} row {id} runs past its section")
            }
            Error::Shape { table, id } => {
                write!(f, "pack {table:?} row {id} is no object Lean can hold")
            }
            Error::Full { table, most } => {
                write!(
                    f,
                    "too big for a pack: the numbers of its {table:?} table stay below {most}"
                )
            }
            Error::Cut { table } => {
                write!(
                    f,
                    "pack {table:?} table: its sizes are not its data's (past 32 bits, or damaged)"
                )
            }
        }
    }
}

impl std::error::Error for Error {}

fn u16_at(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}
fn u32_at(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes(b[o..o + 4].try_into().expect("4 bytes"))
}
fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().expect("8 bytes"))
}

/// spec 017 FR71: the size `n` of `table`, which its rows' 32-bit numbers can say, or the table is
/// refused: a writer that cut them gave rows that read as others.
fn in_32_bits(table: SectionKind, n: u64) -> Result<u32, Error> {
    u32::try_from(n).map_err(|_| Error::Cut { table })
}

/// One directory entry, checked.
#[derive(Clone, Debug)]
pub struct SectionEntry {
    pub kind: SectionKind,
    pub level: u8,
    pub codec: Codec,
    pub rows: u64,
    /// The raw section's length (its stored length but in a compact pack).
    pub logical: u64,
    pub range: Range<usize>,
    pub id: [u8; 16],
}

fn section_kind(k: u16) -> Option<SectionKind> {
    use SectionKind::*;
    Some(match k {
        1 => Name,
        2 => Value,
        3 => ValueRefs,
        4 => ValueScalars,
        5 => List,
        6 => Const,
        7 => Module,
        8 => Index,
        9 => IrIndex,
        12 => Level,
        13 => Expr,
        14 => Str,
        15 => Levels,
        16 => Nat,
        17 => MData,
        18 => Syntax,
        19 => Parts,
        20 => ProofCache,
        21 => PartHashes,
        22 => LakeTraces,
        23 => Ilean,
        24 => CText,
        _ => return None,
    })
}

/// Whether `b` starts as a pack does (its magic).
pub fn is_pack(b: &[u8]) -> bool {
    b.len() >= 8 && b[..8] == MAGIC
}

/// spec 017 FR73: whether the pack that begins with `head` is one this slean reads: a slean with its number
/// made it.
pub fn is_ours(head: &[u8]) -> bool {
    head.get(MADE_AT..MADE_AT + 16) == Some(&slean_base::made::number()[..])
}

/// Whether the pack that begins with `head` is a package's, by its profile.
pub fn is_package(head: &[u8]) -> bool {
    is_pack(head) && head.get(PROFILE_AT) == Some(&(Profile::Package as u8))
}

/// Whether the pack that begins with `head` holds a module's code alone, by its profile ([`Profile::Code`]).
pub fn is_code(head: &[u8]) -> bool {
    is_pack(head) && head.get(PROFILE_AT) == Some(&(Profile::Code as u8))
}

/// The fixed part of a row of the `PARTS` section, before its two strings: its first byte the part's level, its
/// fourth whether it is in the module system, its last four the module's row.
pub const PART_HEAD_LEN: usize = 36;

/// Which pack one is, in what a process keeps of packs (spec 017 FR74): the file it was read from, or the
/// bytes in memory. Two files are two packs, whatever they say of themselves: a content id is a number in
/// the header, which opening a pack doesn't compare with the contents. (It is part of the key too, for a file
/// written over in place.) Links to one file are one pack, and a pack that Lake writes its records into stays the
/// one it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    id: [u8; 32],
    of: Of,
}

/// See [`Key`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Of {
    File(slean_base::file::Place),
    Memory(u64),
}

impl Key {
    /// The pack of content id `id` in the file `file`.
    pub fn of_file(id: [u8; 32], file: slean_base::file::Place) -> Key {
        let of = Of::File(file);
        Key { id, of }
    }

    /// The content id it says it has.
    pub fn content_id(&self) -> [u8; 32] {
        self.id
    }
}

/// An open pack: its header and directory, checked.
#[derive(Clone)]
pub struct Pack {
    bytes: Backing,
    of: Of,
    pub profile: u8,
    pub content_id: [u8; 32],
    pub toolchain: [u8; 32],
    pub sections: Vec<SectionEntry>,
    below: slean_base::sync::OnceLock<Result<Arc<Below>, Error>>,
    /// [`Pack::file`].
    file: Option<Arc<Opened>>,
    /// [`Pack::is_read`].
    is_read: bool,
    /// [`Pack::is_still_at`].
    known: Option<slean_olean::file::Known>,
}

/// See [`Pack::below`], by the package.
type Below = FxHashMap<String, FxHashSet<String>>;

impl Pack {
    /// The package that the module `row` is of, by Lake's name of it; the empty one where the pack doesn't say. (The pack of
    /// an install holds the modules of several packages, and lies in the directory of each: spec 035 FR22.)
    pub fn package_of(&self, row: u32) -> Result<&str, Error> {
        use slean_term::NameView;
        let table = SectionKind::Module;
        let tt = crate::terms::TermTables::of(self)?;
        let word = self.modules()?.get(row)?.package;
        match tt.name(word)?.view() {
            NameView::Anonymous => Ok(""),
            NameView::Str(p, s) if p == slean_term::NameId::ANONYMOUS => tt.str(s.0),
            _ => Err(Error::Ref {
                table,
                id: row.into(),
                word: word.into(),
            }),
        }
    }

    /// The names that modules of the package `package` ([`Pack::package_of`]) are below: `Init` of `Init.Data.List`, and
    /// nothing of `Init` itself. As files, these would be the directories. `None` when it has no module of that package.
    pub fn below(&self, package: &str) -> Result<Option<&FxHashSet<String>>, Error> {
        let below = self.below.get_or_init(|| self.each_below().map(Arc::new));
        let below = below.as_ref().map_err(Error::clone)?;
        Ok(below.get(package))
    }

    fn each_below(&self) -> Result<Below, Error> {
        use slean_term::NameView;
        let (tt, modules) = (crate::terms::TermTables::of(self)?, self.modules()?);
        let mut all = Below::default();
        for row in 0..modules.len() {
            let package = self.package_of(row)?;
            if !all.contains_key(package) {
                all.insert(package.to_owned(), FxHashSet::default());
            }
            let below = all.get_mut(package).expect("it's there");
            let mut name = modules.get(row)?.name;
            let mut parts = 0;
            // (by the string's row, made a string once for each package)
            let root = loop {
                match tt.name(name)?.view() {
                    NameView::Str(p, s) if matches!(tt.name(p.0)?.view(), NameView::Anonymous) => {
                        break Some(s.0);
                    }
                    NameView::Str(p, _) | NameView::Num(p, _) => name = p.0,
                    NameView::Anonymous => break None,
                }
                parts += 1;
            };
            if let Some(root) = root.filter(|_| parts > 0) {
                let root = tt.str(root)?;
                if !below.contains(root) {
                    below.insert(root.to_owned());
                }
            }
        }
        Ok(all)
    }

    /// The pack's shared backing bytes (`Arc<dyn AsRef<[u8]> + Send + Sync>`).
    #[inline]
    pub fn backing(&self) -> Backing {
        self.bytes.clone()
    }

    /// Checks the header and the directory: the magic, the revision, the number of the slean that made
    /// it, every section inside the file, aligned, raw, and in increasing order without overlap; and that it
    /// holds one thing for each module ([`Pack::modules_are_one_each`]). Reads nothing else.
    ///
    /// A pack that is in a file is opened by [`crate::install::open`] alone, which knows it again.
    pub(crate) fn open(bytes: Backing) -> Result<Pack, Error> {
        let pack = Pack::open_unfinished(bytes)?;
        pack.modules_are_one_each()?;
        Ok(pack)
    }

    /// [`Pack::open`] of a pack that was just made, and is in no file yet.
    pub fn of_bytes(bytes: Vec<u8>) -> Result<Pack, Error> {
        Pack::open(Arc::new(bytes))
    }

    /// [`Pack::open`] of a pack that is being decoded, some of its tables not there yet.
    pub(crate) fn open_unfinished(bytes: Backing) -> Result<Pack, Error> {
        Pack::open_with(bytes, Codec::Raw)
    }

    /// [`Pack::open`] of `map`, which is the file `file` mapped, or the raw copy of the compact pack there
    /// ([`crate::install::Raw`]).
    pub(crate) fn of_file(
        map: Arc<slean_olean::archive::ReadOnlyMap>,
        file: slean_base::file::Place,
    ) -> Result<Pack, Error> {
        let (of, is_read) = (Of::File(file), !map.is_mapped());
        let pack = Pack::open(map)?;
        Ok(Pack {
            of,
            is_read,
            ..pack
        })
    }

    /// Whether its file isn't mapped but was read into memory, which it takes for as long as somebody has the pack.
    pub fn is_read(&self) -> bool {
        self.is_read
    }

    /// Whether it was opened as the file `file`, itself or as a compact pack.
    pub(crate) fn is_at(&self, file: slean_base::file::Place) -> bool {
        self.of == Of::File(file)
    }

    /// Which pack this is, for what a process keeps of it.
    pub fn key(&self) -> Key {
        Key {
            id: self.content_id,
            of: self.of,
        }
    }

    /// Whether the pack's contents are those that its content id names: every section that the id covers
    /// is read (on several threads).
    pub fn is_what_it_says(&self) -> bool {
        let b = self.bytes();
        let hashes =
            crate::write::section_hashes(self.sections.iter().map(|s| &b[s.range.clone()]));
        let sections = self.sections.iter().zip(&hashes);
        let id = crate::write::content_id_of(
            self.profile,
            &self.toolchain,
            sections.map(|(s, h)| (s.kind, s.level, s.rows, s.logical, *h)),
        );
        id == self.content_id
    }

    /// [`Pack::is_what_it_says`], asked by a signal handler: on the calling thread alone, with nothing from the heap.
    pub fn is_still_what_it_says(&self) -> bool {
        let b = self.bytes();
        let sections = self.sections.iter().map(|s| {
            let hash = match s.kind.in_content_id() {
                true => slean_base::hash::digest_alone(&b[s.range.clone()]),
                false => [0; 32],
            };
            (s.kind, s.level, s.rows, s.logical, hash)
        });
        let id = crate::write::content_id_of(self.profile, &self.toolchain, sections);
        id == self.content_id
    }

    /// The file that the pack was read from, open, if it's a package's and was read from one ([`crate::install::open`]).
    pub fn file(&self) -> Option<&Arc<Opened>> {
        self.file.as_ref()
    }

    /// Whether the file at `path` is the one that this pack was read from, the same version, by one look at it. A no says nothing:
    /// [`crate::install::open`] has to be asked. (Of a compact pack it isn't known: what's read of one is its raw copy, another file.)
    pub fn is_still_at(&self, path: &std::path::Path) -> bool {
        self.known.as_ref().is_some_and(|known| known.is_at(path))
    }

    /// The pack, which lies raw in the file `file` at its path.
    pub(crate) fn in_itself(mut self, file: &Opened) -> Pack {
        self.known = Some(file.known());
        self
    }

    /// The pack, read from the file `file`.
    pub(crate) fn from_file(mut self, file: &Arc<Opened>) -> Pack {
        self.file = (self.profile == Profile::Package as u8).then(|| file.clone());
        self
    }

    /// [`Pack::open`] for a pack in the compact encoding ([`crate::compact`]): its sections are
    /// compact (their stored bytes are streams, `logical` their raw length). No table view reads
    /// such a pack; [`crate::compact::decode`] gives back its raw bytes.
    pub(crate) fn open_compact(bytes: Backing) -> Result<Pack, Error> {
        Pack::open_with(bytes, Codec::Compact)
    }

    fn open_with(bytes: Backing, encoding: Codec) -> Result<Pack, Error> {
        let b: &[u8] = (*bytes).as_ref();
        if b.len() < HEADER_LEN {
            return Err(Error::Truncated("header"));
        }
        if b[..8] != MAGIC {
            return Err(Error::no_pack());
        }
        let rev = u32_at(b, 8);
        if rev != REVISION {
            return Err(Error::Header(format!(
                "revision {rev}, this reader reads {REVISION}"
            )));
        }
        if !is_ours(b) {
            return Err(Error::Made);
        }
        if b[13] != encoding as u8 {
            return Err(Error::Header(format!(
                "encoding {}, this reader reads {encoding:?}",
                b[13]
            )));
        }
        let profile = b[12];
        let mut toolchain = [0u8; 32];
        toolchain.copy_from_slice(&b[16..48]);
        let mut content_id = [0u8; 32];
        content_id.copy_from_slice(&b[48..80]);
        if u32_at(b, 80) != 0 {
            return Err(Error::Header(
                "a pack over others, which nothing makes".into(),
            ));
        }
        let n = u32_at(b, 84) as usize;
        let dir_end = n
            .checked_mul(DIR_ENTRY_LEN)
            .and_then(|d| d.checked_add(HEADER_LEN))
            .filter(|&e| e <= b.len())
            .ok_or(Error::Truncated("directory"))?;
        // (spec 011 FR33: where nobody tells of a file's changes, a version of it is known by that much, with a hash of each section)
        let start = slean_olean::file::START;
        if dir_end > start {
            return Err(Error::Directory(format!(
                "{n} sections: it ends past the first {start} bytes"
            )));
        }
        let mut sections = Vec::with_capacity(n);
        let mut prev_end = dir_end;
        for i in 0..n {
            let e = HEADER_LEN + i * DIR_ENTRY_LEN;
            let kind = section_kind(u16_at(b, e))
                .ok_or_else(|| Error::Directory(format!("entry {i}: unknown kind")))?;
            let level = b[e + 2];
            let codec = match b[e + 3] {
                c if c == encoding as u8 => encoding,
                c => {
                    return Err(Error::Directory(format!(
                        "entry {i}: codec {c} in a {encoding:?} pack"
                    )));
                }
            };
            let rows = u64_at(b, e + 8);
            let logical = u64_at(b, e + 16);
            let off = u64_at(b, e + 24);
            let stored = u64_at(b, e + 32);
            let mut id = [0u8; 16];
            id.copy_from_slice(&b[e + 40..e + 56]);
            if encoding == Codec::Raw && logical != stored {
                return Err(Error::Directory(format!("entry {i}: raw sizes differ")));
            }
            let start = usize::try_from(off).map_err(|_| Error::Truncated("section"))?;
            let end = usize::try_from(stored)
                .ok()
                .and_then(|s| start.checked_add(s))
                .filter(|&e| e <= b.len())
                .ok_or(Error::Truncated("section"))?;
            if start % SECTION_ALIGN != 0 || start < prev_end {
                return Err(Error::Directory(format!(
                    "entry {i}: section at {start} is misaligned or overlaps"
                )));
            }
            prev_end = end;
            sections.push(SectionEntry {
                kind,
                level,
                codec,
                rows,
                logical,
                range: start..end,
                id,
            });
        }
        static MADE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let of = Of::Memory(MADE.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
        Ok(Pack {
            below: Default::default(),
            file: None,
            is_read: false,
            known: None,
            bytes,
            of,
            profile,
            content_id,
            toolchain,
            sections,
        })
    }

    /// spec 017 FR74: refuses a pack that holds two things for one module: a module's own pack of another number of
    /// modules than one, a package's in which two modules have one name, a module whose parts are not those that a
    /// module has, in their order. One of a module's code ([`Profile::Code`]) holds the `.ir.sig` part, or both IR parts, and no
    /// constant.
    fn modules_are_one_each(&self) -> Result<(), Error> {
        let bad = |m: String| Err(Error::Header(m));
        if self.profile == Profile::Code as u8 {
            let (first, last) = (Level::Ir as u8, Level::Ir as u8 + 1);
            let heads = self
                .part_heads()?
                .map(|part| part.map(|(module, level, _)| (module, level)));
            let code = match &heads.collect::<Result<Vec<_>, _>>()?[..] {
                [(0, sig)] => *sig == first,
                [(0, sig), (0, ir)] => (*sig, *ir) == (first, last),
                _ => false,
            };
            if !code || self.modules()?.len() != 1 || !self.consts()?.is_empty() {
                return bad("a pack of a module's code, of something else".into());
            }
            return Ok(());
        }
        let modules = match self.modules() {
            Err(Error::Missing(_)) => return Ok(()),
            m => m?.len(),
        };
        let own = self.profile == Profile::Module as u8;
        if own && modules != 1 {
            return bad(format!("a module's own pack, of {modules} modules"));
        }
        if !own && let Some(row) = crate::index::of_one_name(self)? {
            return bad(format!("module row {row}: another module has its name"));
        }
        // (the module, level and module system of the part before)
        let mut before: Option<(u32, u8, bool)> = None;
        let whole =
            |(_, level, in_system): (u32, u8, bool)| level != 1 && (level != 0 || !in_system);
        for part in self.part_heads()? {
            let part = part?;
            let (module, level, in_system) = part;
            let next = match before {
                Some((m, l, s)) if m == module => match (l, level) {
                    (0, 1) | (1, 2) => s && in_system,
                    (0, 3) => !s,
                    (2, 3) | (3, 4) => true,
                    _ => false,
                },
                // (the first part of a module, the one before it whole)
                _ => level == 0 && before.is_none_or(|b| b.0 < module && whole(b)),
            };
            if !next || module >= modules {
                return bad(format!(
                    "module row {module}: a part of level {level} out of place"
                ));
            }
            before = Some(part);
        }
        match before.filter(|&b| !whole(b)) {
            Some((m, ..)) => bad(format!("module row {m}: a part is missing")),
            None => Ok(()),
        }
    }

    /// Of each part (`crate::adapter`'s `PARTS` rows), its module, its level and whether it is in the module
    /// system.
    fn part_heads(&self) -> Result<impl Iterator<Item = Result<(u32, u8, bool), Error>>, Error> {
        let (mut b, n) = match self.section(SectionKind::Parts) {
            Err(Error::Missing(_)) => (&[][..], 0),
            s => s?,
        };
        let head = move || {
            let cut = Error::Truncated("parts");
            let take = |b: &mut &[u8], n: usize| {
                let (head, rest) = b.split_at_checked(n)?;
                *b = rest;
                Some(u32_at(head, n - 4))
            };
            let row = b.get(..PART_HEAD_LEN).ok_or(cut.clone())?;
            let part = (u32_at(row, PART_HEAD_LEN - 4), row[0], row[3] != 0);
            take(&mut b, PART_HEAD_LEN).ok_or(cut.clone())?;
            for _ in 0..2 {
                let len = take(&mut b, 4).ok_or(cut.clone())? as usize;
                b = b.get(len..).ok_or(cut.clone())?;
            }
            Ok(part)
        };
        Ok(std::iter::repeat_with(head).take(n as usize))
    }

    /// The pack's bytes.
    pub fn bytes(&self) -> &[u8] {
        (*self.bytes).as_ref()
    }

    fn entry(&self, kind: SectionKind) -> Result<&SectionEntry, Error> {
        self.sections
            .iter()
            .find(|s| s.kind == kind)
            .ok_or(Error::Missing(kind))
    }

    /// The bytes and row count of the first section of `kind`.
    pub fn section(&self, kind: SectionKind) -> Result<(&[u8], u64), Error> {
        let e = self.entry(kind)?;
        Ok((&self.bytes()[e.range.clone()], e.rows))
    }

    /// The value table.
    pub fn values(&self) -> Result<Values<'_>, Error> {
        let (rows, n) = self.section(SectionKind::Value)?;
        let (refs, nrefs) = self.section(SectionKind::ValueRefs)?;
        let (scalars, nscalars) = self.section(SectionKind::ValueScalars)?;
        // (a row says where its references and scalars start in 32 bits: spec 017 FR71)
        let n32 = in_32_bits(SectionKind::Value, n)?;
        let refs_len = in_32_bits(SectionKind::ValueRefs, nrefs)? as usize;
        in_32_bits(SectionKind::ValueScalars, nscalars)?;
        if (n as usize).checked_mul(VALUE_ROW_LEN) != Some(rows.len())
            || refs_len.checked_mul(4).is_none_or(|l| l > refs.len())
            || nscalars as usize != scalars.len()
        {
            return Err(Error::Truncated("value table"));
        }
        Ok(Values {
            rows,
            refs: &refs[..refs_len * 4],
            wide: &refs[refs_len * 4..],
            scalars,
            len: n32,
        })
    }

    /// The constant table.
    pub fn consts(&self) -> Result<Consts<'_>, Error> {
        let (rows, n) = self.section(SectionKind::Const)?;
        if (n as usize).checked_mul(CONST_ROW_LEN) != Some(rows.len()) {
            return Err(Error::Truncated("constant table"));
        }
        Ok(Consts {
            rows,
            len: in_32_bits(SectionKind::Const, n)?,
        })
    }

    /// The module table.
    pub fn modules(&self) -> Result<Modules<'_>, Error> {
        let (rows, n) = self.section(SectionKind::Module)?;
        if (n as usize).checked_mul(MODULE_ROW_LEN) != Some(rows.len()) {
            return Err(Error::Truncated("module table"));
        }
        Ok(Modules {
            rows,
            len: in_32_bits(SectionKind::Module, n)?,
        })
    }

    /// The id list table.
    pub fn lists(&self) -> Result<Lists<'_>, Error> {
        let table = SectionKind::List;
        let (b, n) = self.section(table)?;
        let len = in_32_bits(table, n)?;
        let off_len = (len as usize + 1) * 4;
        if off_len > b.len() {
            return Err(Error::Truncated("list offsets"));
        }
        let (offsets, ids) = b.split_at(off_len);
        // spec 017 FR71: the last list's end is the ids' (in 4-byte ids).
        if u32_at(offsets, off_len - 4) as usize * 4 != ids.len() {
            return Err(Error::Cut { table });
        }
        Ok(Lists { offsets, ids, len })
    }
}

/// The value table: rows, references (with their wide scalars) and scalar bytes.
#[derive(Clone, Copy)]
pub struct Values<'a> {
    rows: &'a [u8],
    refs: &'a [u8],
    wide: &'a [u8],
    scalars: &'a [u8],
    len: u32,
}

/// One value row, its ranges checked.
#[derive(Clone, Copy)]
pub struct ValueView<'a> {
    pub id: u32,
    pub kind: u8,
    pub tag: u8,
    refs: &'a [u8],
    wide: &'a [u8],
    pub scalars: &'a [u8],
}

impl<'a> Values<'a> {
    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Row `id`.
    pub fn get(&self, id: u32) -> Result<ValueView<'a>, Error> {
        let table = SectionKind::Value;
        if id >= self.len {
            return Err(Error::Row {
                table,
                id: id as u64,
                len: self.len as u64,
            });
        }
        let o = id as usize * VALUE_ROW_LEN;
        let r = &self.rows[o..o + VALUE_ROW_LEN];
        let (refs_at, scalars_at) = (u32_at(r, 4) as usize, u32_at(r, 8) as usize);
        let (refs_end, scalars_end) = if id + 1 < self.len {
            let n = &self.rows[o + VALUE_ROW_LEN..o + 2 * VALUE_ROW_LEN];
            (u32_at(n, 4) as usize, u32_at(n, 8) as usize)
        } else {
            (self.refs.len() / 4, self.scalars.len())
        };
        let bad = || Error::Range {
            table,
            id: id as u64,
        };
        let refs = self
            .refs
            .get(refs_at.checked_mul(4).ok_or_else(bad)?..refs_end.checked_mul(4).ok_or_else(bad)?)
            .ok_or_else(bad)?;
        let scalars = self.scalars.get(scalars_at..scalars_end).ok_or_else(bad)?;
        // A constructor is built as it is (`lean_alloc_ctor`'s bounds: a tag up to
        // `LeanMaxCtorTag`, fewer than 256 fields, a scalar area under 4096 bytes).
        if r[0] == crate::format::value_kind::CTOR
            && (r[1] > crate::format::value_kind::MAX_CTOR_TAG
                || refs.len() / 4 >= 256
                || scalars.len() >= 4096)
        {
            return Err(Error::Shape {
                table,
                id: id as u64,
            });
        }
        // A thunk or a finished task is built as one that has its value.
        if r[0] == crate::format::value_kind::THUNK
            && !(matches!(r[1], TAG_THUNK | TAG_TASK) && refs.len() == 4)
        {
            return Err(Error::Shape {
                table,
                id: id as u64,
            });
        }
        Ok(ValueView {
            id,
            kind: r[0],
            tag: r[1],
            refs,
            wide: self.wide,
            scalars,
        })
    }
}

impl<'a> ValueView<'a> {
    /// The number of references.
    pub fn len(&self) -> usize {
        self.refs.len() / 4
    }

    pub fn is_empty(&self) -> bool {
        self.refs.is_empty()
    }

    /// Reference `i`, checked: a value reference is to an earlier row, a wide scalar is in its
    /// section. Indices into other tables are checked by the table that reads them.
    pub fn field(&self, i: usize) -> Result<Ref, Error> {
        let table = SectionKind::Value;
        let w = self
            .refs
            .get(i * 4..i * 4 + 4)
            .map(|b| u32::from_le_bytes(b.try_into().expect("4 bytes")))
            .ok_or_else(|| Error::Range {
                table,
                id: self.id as u64,
            })?;
        let invalid = || Error::Ref {
            table,
            id: self.id as u64,
            word: w as u64,
        };
        let r = if w >> ref32::PAYLOAD_BITS == ref32::WIDE {
            let k = (w & ref32::MAX_INDEX) as usize;
            let b = self.wide.get(k * 8..k * 8 + 8).ok_or_else(invalid)?;
            let v = u64::from_le_bytes(b.try_into().expect("8 bytes"));
            // (a boxed scalar has 63 bits: spec 017 FR71)
            Ref::scalar(v).ok_or_else(invalid)?
        } else {
            ref32::decode(w, &[]).ok_or_else(invalid)?
        };
        if let Ref::Value(c) | Ref::Nat(c) = r
            && c >= self.id
        {
            return Err(invalid());
        }
        Ok(r)
    }

    /// Every reference, checked.
    pub fn fields(&self) -> impl Iterator<Item = Result<Ref, Error>> + '_ {
        (0..self.len()).map(|i| self.field(i))
    }
}

/// The constant table.
#[derive(Clone, Copy)]
pub struct Consts<'a> {
    rows: &'a [u8],
    len: u32,
}

impl Consts<'_> {
    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Row `id`. Its indices into other tables are checked by the tables that read them.
    pub fn get(&self, id: u32) -> Result<ConstRow, Error> {
        if id >= self.len {
            return Err(Error::Row {
                table: SectionKind::Const,
                id: id as u64,
                len: self.len as u64,
            });
        }
        let r = &self.rows[id as usize * CONST_ROW_LEN..(id as usize + 1) * CONST_ROW_LEN];
        Ok(ConstRow {
            name: u32_at(r, 0),
            kind: r[4],
            flags: r[5],
            level: r[6],
            level_params: u32_at(r, 8),
            ty: u32_at(r, 12),
            value: u32_at(r, 16),
            extra: u32_at(r, 20),
            module: u32_at(r, 24),
        })
    }
}

/// The module table.
#[derive(Clone, Copy)]
pub struct Modules<'a> {
    rows: &'a [u8],
    len: u32,
}

impl Modules<'_> {
    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Row `id`.
    pub fn get(&self, id: u32) -> Result<ModuleRow, Error> {
        if id >= self.len {
            return Err(Error::Row {
                table: SectionKind::Module,
                id: id as u64,
                len: self.len as u64,
            });
        }
        let r = &self.rows[id as usize * MODULE_ROW_LEN..(id as usize + 1) * MODULE_ROW_LEN];
        let mut consts = [(0, 0); 3];
        for (i, c) in consts.iter_mut().enumerate() {
            *c = (u32_at(r, 12 + 8 * i), u32_at(r, 16 + 8 * i));
        }
        Ok(ModuleRow {
            name: u32_at(r, 0),
            is_module: u32_at(r, 4) != 0,
            imports: u32_at(r, 8),
            consts,
            extra_const_names: u32_at(r, 36),
            entries: [u32_at(r, 40), u32_at(r, 44), u32_at(r, 48)],
            ir: [u32_at(r, 52), u32_at(r, 56)],
            package: u32_at(r, 60),
        })
    }
}

/// The id list table.
#[derive(Clone, Copy)]
pub struct Lists<'a> {
    offsets: &'a [u8],
    ids: &'a [u8],
    len: u32,
}

impl<'a> Lists<'a> {
    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// List `id`'s ids.
    pub fn get(&self, id: u32) -> Result<impl Iterator<Item = u32> + 'a, Error> {
        let table = SectionKind::List;
        if id >= self.len {
            return Err(Error::Row {
                table,
                id: id as u64,
                len: self.len as u64,
            });
        }
        let (s, e) = (
            u32_at(self.offsets, id as usize * 4) as usize,
            u32_at(self.offsets, id as usize * 4 + 4) as usize,
        );
        let b = self
            .ids
            .get(s.checked_mul(4).unwrap_or(usize::MAX)..e.checked_mul(4).unwrap_or(usize::MAX))
            .ok_or_else(|| Error::Range {
                table,
                id: id as u64,
            })?;
        Ok(b.chunks_exact(4)
            .map(|c| u32::from_le_bytes(c.try_into().expect("4 bytes"))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tables::{DeclTables, ListTable, ValueTable};
    use crate::write;

    /// A small pack: three value rows (a pair of scalars, an array of it twice, a string-free
    /// constructor over both), one id list, one constant.
    fn small() -> Vec<u8> {
        let mut v = ValueTable::default();
        let a = v
            .intern(value_kind::CTOR, 0, &[Ref::Scalar(1), Ref::Scalar(2)], &[])
            .unwrap();
        let b = v
            .intern(value_kind::ARRAY, 0, &[Ref::Value(a), Ref::Value(a)], &[])
            .unwrap();
        let _ = v
            .intern(
                value_kind::CTOR,
                3,
                &[Ref::Value(a), Ref::Value(b)],
                &[7, 0, 0, 0, 0, 0, 0, 0],
            )
            .unwrap();
        let mut l = ListTable::new();
        l.intern(&[4, 5]).unwrap();
        let mut d = DeclTables::default();
        d.consts.push(ConstRow {
            name: 1,
            kind: const_kind::AXIOM,
            flags: 0,
            level: 0,
            level_params: 0,
            ty: 0,
            value: NONE,
            extra: NONE,
            module: 0,
        });
        d.modules.push(ModuleRow::default());
        let mut sections: Vec<write::Section> =
            write::value_sections(&v).unwrap().into_iter().collect();
        sections.push(write::list_section(&l));
        sections.extend(write::decl_sections(&d));
        write::to_bytes(Profile::Module, "test", &sections).0
    }

    fn open(b: Vec<u8>) -> Result<Pack, Error> {
        Pack::of_bytes(b)
    }

    /// spec 017 FR74: a pack is the file it was read from, whatever paths lead to it and whatever Lake writes into
    /// it since; another file is another pack, though it says it has the same contents, or has them. In memory,
    /// each pack opened is one.
    #[test]
    fn a_pack_is_known_by_its_file() {
        let dir = std::env::temp_dir().join(format!("slean-pack-key-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let (a, link, copy) = (dir.join("a"), dir.join("link"), dir.join("copy"));
        std::fs::write(&a, small()).unwrap();
        std::fs::write(&copy, small()).unwrap();
        std::fs::hard_link(&a, &link).unwrap();
        let key = |path: &std::path::Path| crate::install::open(path).unwrap().key();
        let was = key(&a);
        assert_eq!(was, key(&link));
        assert_ne!(was, key(&copy));
        assert_eq!(was.content_id(), key(&copy).content_id());
        let mut more = std::fs::OpenOptions::new().append(true).open(&a).unwrap();
        std::io::Write::write_all(&mut more, b"records").unwrap();
        assert_eq!(was, key(&a), "written into");
        std::fs::rename(&copy, &a).unwrap();
        assert_ne!(was, key(&a), "replaced");
        let (one, other) = (open(small()).unwrap(), open(small()).unwrap());
        assert_ne!(one.key(), other.key());
        assert_eq!(one.key(), one.clone().key());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 017 FR74: a package's pack with two modules of one name doesn't open, whether one row has the name
    /// or two; nor a module's own with two modules, or none.
    #[test]
    fn a_pack_with_two_answers_for_a_module_is_refused() {
        let of = |profile: Profile, names: &[&str]| {
            let store = slean_term::Store::new();
            let mut b = store.builder();
            let rows: Vec<u32> = names
                .iter()
                .map(|n| slean_term::TermsMut::mk_name_from_dotted(&mut b, n).0)
                .collect();
            b.give_back();
            let f = store.freeze();
            let mut sections =
                crate::terms::sections(&f, f.counts(), &crate::tables::Most::PACK).unwrap();
            let mut d = DeclTables::default();
            d.modules.extend(rows.into_iter().map(|name| ModuleRow {
                name,
                ..Default::default()
            }));
            sections.extend(write::decl_sections(&d));
            let of = |k: SectionKind| &sections.iter().find(|s| s.kind == k).unwrap().bytes[..];
            let (names, modules) = (of(SectionKind::Name), of(SectionKind::Module));
            let index = crate::index::index_section(names, modules, &[]).unwrap();
            sections.push(index);
            open(write::to_bytes(profile, "test", &sections).0).map(|_| ())
        };
        assert_eq!(of(Profile::Package, &["A.B", "B", "A"]), Ok(()));
        let two = of(Profile::Package, &["A.B", "B", "A.B"]).unwrap_err();
        assert!(
            two.to_string().contains("another module has its name"),
            "{two}"
        );
        assert_eq!(of(Profile::Module, &["A"]), Ok(()));
        for names in [&["A", "B"][..], &[]] {
            let e = of(Profile::Module, names).unwrap_err().to_string();
            assert!(e.contains("a module's own pack, of"), "{e}");
        }
    }

    /// spec 017 FR74: a pack is what its content id says when every section the id covers is; Lake's records are
    /// none of them.
    #[test]
    fn a_pack_whose_contents_are_others_says_so() {
        let records = |bytes: &[u8]| {
            let v = ValueTable::default();
            let mut sections: Vec<write::Section> =
                write::value_sections(&v).unwrap().into_iter().collect();
            sections.push(write::list_section(&ListTable::new()));
            sections.push(write::Section {
                kind: SectionKind::LakeTraces,
                level: 0,
                rows: 1,
                bytes: bytes.to_vec(),
            });
            write::to_bytes(Profile::Module, "test", &sections)
        };
        let good = small();
        assert!(open(good.clone()).unwrap().is_what_it_says());
        let other = records(b"records").1;
        let mut b = good.clone();
        b[48..80].copy_from_slice(&other);
        assert!(!open(b).unwrap().is_what_it_says(), "another's id");
        let p = open(good.clone()).unwrap();
        for s in p.sections.iter().filter(|s| !s.range.is_empty()) {
            let mut b = good.clone();
            b[s.range.start] ^= 1;
            assert!(!open(b).unwrap().is_what_it_says(), "{:?}", s.kind);
        }
        let (mut b, _) = records(b"records");
        let at = open(b.clone())
            .unwrap()
            .sections
            .last()
            .unwrap()
            .range
            .start;
        b[at] ^= 1;
        assert!(open(b).unwrap().is_what_it_says(), "Lake's records");
    }

    /// spec 003 FR18: a constructor row no Lean object is (a tag past `LeanMaxCtorTag`, 256
    /// fields, a scalar area of 4096 bytes) is refused: its reader builds the row as it is.
    #[test]
    fn a_constructor_lean_cannot_hold_is_refused() {
        let mut v = ValueTable::default();
        let fits = v
            .intern(value_kind::CTOR, value_kind::MAX_CTOR_TAG, &[], &[1])
            .unwrap();
        let tag = v
            .intern(value_kind::CTOR, value_kind::MAX_CTOR_TAG + 1, &[], &[])
            .unwrap();
        let fields = v
            .intern(value_kind::CTOR, 0, &[Ref::Scalar(1); 256], &[])
            .unwrap();
        let scalars = v.intern(value_kind::CTOR, 0, &[], &[0; 4096]).unwrap();
        let sections: Vec<write::Section> =
            write::value_sections(&v).unwrap().into_iter().collect();
        let p = open(write::to_bytes(Profile::Module, "test", &sections).0).unwrap();
        let vs = p.values().unwrap();
        assert!(vs.get(fits).is_ok());
        for id in [tag, fields, scalars] {
            assert!(matches!(vs.get(id), Err(Error::Shape { .. })), "row {id}");
        }
    }

    /// spec 017 FR51: a value row is a thunk or a finished task that has its value, or it's refused: one of a cell, a promise, a closure or an
    /// external object, and one without its value.
    #[test]
    fn a_row_of_what_is_no_data_is_refused() {
        use slean_olean::image::{TAG_CLOSURE, TAG_EXTERNAL, TAG_PROMISE, TAG_REF};
        let mut v = ValueTable::default();
        let mut row = |tag, refs: &[Ref]| v.intern(value_kind::THUNK, tag, refs, &[]).unwrap();
        let one = [Ref::Scalar(1)];
        let good = [TAG_THUNK, TAG_TASK].map(|tag| row(tag, &one));
        let mut bad: Vec<u32> = [TAG_REF, TAG_PROMISE, TAG_CLOSURE, TAG_EXTERNAL, 0]
            .map(|tag| row(tag, &one))
            .into();
        bad.extend([row(TAG_THUNK, &[]), row(TAG_TASK, &[one[0], one[0]])]);
        let sections: Vec<write::Section> =
            write::value_sections(&v).unwrap().into_iter().collect();
        let p = open(write::to_bytes(Profile::Module, "test", &sections).0).unwrap();
        let vs = p.values().unwrap();
        assert!(good.iter().all(|&id| vs.get(id).is_ok()));
        for id in bad {
            assert!(matches!(vs.get(id), Err(Error::Shape { .. })), "row {id}");
        }
    }

    /// spec 017 FR51: a well-formed pack reads back as written, every reference checked.
    #[test]
    fn a_small_pack_reads_back() {
        let p = open(small()).unwrap();
        let v = p.values().unwrap();
        assert_eq!(v.len(), 3);
        let top = v.get(2).unwrap();
        assert_eq!(
            (top.kind, top.tag, top.scalars),
            (value_kind::CTOR, 3, &[7, 0, 0, 0, 0, 0, 0, 0][..])
        );
        assert_eq!(
            top.fields().collect::<Result<Vec<_>, _>>().unwrap(),
            vec![Ref::Value(0), Ref::Value(1)]
        );
        assert_eq!(v.get(0).unwrap().field(1).unwrap(), Ref::Scalar(2));
        assert_eq!(
            p.lists().unwrap().get(0).unwrap().collect::<Vec<_>>(),
            vec![4, 5]
        );
        assert_eq!(p.consts().unwrap().get(0).unwrap().name, 1);
    }

    /// spec 017 FR51: a corrupt or crafted pack is refused with an error, never read out of
    /// bounds: a cut file, another magic or revision, a section past the end or overlapping, a
    /// row or a reference past its table, a reference to a row that is not earlier.
    #[test]
    fn malformed_packs_are_refused() {
        let good = small();
        // Cut anywhere: an error at open or at the first table read, never a panic.
        for cut in [
            0,
            7,
            HEADER_LEN - 1,
            HEADER_LEN + 3,
            good.len() / 2,
            good.len() - 1,
        ] {
            let r = open(good[..cut].to_vec()).and_then(|p| {
                p.values()?;
                p.lists()?;
                p.consts()?;
                Ok(())
            });
            assert!(r.is_err(), "a pack cut at {cut} was read");
        }
        let mut b = good.clone();
        b[0] = b'X';
        assert!(matches!(open(b), Err(Error::Header(_))));
        let mut b = good.clone();
        b[8] = 9;
        assert!(matches!(open(b), Err(Error::Header(_))));
        // The first section's offset past the file, then onto the directory.
        let off = HEADER_LEN + 24;
        let mut b = good.clone();
        b[off..off + 8].copy_from_slice(&(good.len() as u64 * 2).to_le_bytes());
        assert!(open(b).is_err());
        let mut b = good.clone();
        b[off..off + 8].copy_from_slice(&0u64.to_le_bytes());
        assert!(matches!(open(b), Err(Error::Directory(_))));
        // Two sections more in the directory than fit into the part of the file that's compared.
        let mut b = good.clone();
        b.resize(1 << 16, 0);
        let most = (slean_olean::file::START - HEADER_LEN) / DIR_ENTRY_LEN;
        for (n, fits) in [(most as u32, true), (most as u32 + 1, false)] {
            b[84..88].copy_from_slice(&n.to_le_bytes());
            let too_long = |e: &Error| e.to_string().contains("past the first");
            assert_eq!(open(b.clone()).is_err_and(|e| too_long(&e)), !fits, "{n}");
        }
        // Rows past their tables.
        let p = open(good.clone()).unwrap();
        assert!(matches!(p.values().unwrap().get(3), Err(Error::Row { .. })));
        assert!(matches!(p.consts().unwrap().get(1), Err(Error::Row { .. })));
        assert!(matches!(p.lists().unwrap().get(1), Err(Error::Row { .. })));
        // A reference to a later row: row 0's first field made `Value(2)`.
        let (refs_start, values_rows) = {
            let p = open(good.clone()).unwrap();
            let e = p
                .sections
                .iter()
                .find(|s| s.kind == SectionKind::ValueRefs)
                .unwrap()
                .range
                .start;
            (e, p.values().unwrap().len())
        };
        assert_eq!(values_rows, 3);
        let mut b = good.clone();
        let w = ref32::encode(Ref::Value(2), &mut Vec::new(), u32::MAX).unwrap();
        b[refs_start..refs_start + 4].copy_from_slice(&w.to_le_bytes());
        let p = open(b).unwrap();
        assert!(matches!(
            p.values().unwrap().get(0).unwrap().field(0),
            Err(Error::Ref { .. })
        ));
        // A wide scalar past its section.
        let mut b = good.clone();
        let w = (ref32::WIDE << ref32::PAYLOAD_BITS) | 5;
        b[refs_start..refs_start + 4].copy_from_slice(&w.to_le_bytes());
        let p = open(b).unwrap();
        assert!(matches!(
            p.values().unwrap().get(0).unwrap().field(0),
            Err(Error::Ref { .. })
        ));
        // A row's references running past their section: row 2's `refs_at` made huge.
        let rows_start = {
            let p = open(good.clone()).unwrap();
            p.sections
                .iter()
                .find(|s| s.kind == SectionKind::Value)
                .unwrap()
                .range
                .start
        };
        let mut b = good.clone();
        let at = rows_start + 2 * VALUE_ROW_LEN + 4;
        b[at..at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        let p = open(b).unwrap();
        assert!(matches!(
            p.values().unwrap().get(1),
            Err(Error::Range { .. })
        ));
    }

    /// spec 017 FR71: a scalar of more than the 63 bits a boxed one has is refused: an object made
    /// of it would hold another number.
    #[test]
    fn a_scalar_past_63_bits_is_refused() {
        let top = (1 << 63) - 1;
        let mut v = ValueTable::default();
        v.intern(value_kind::CTOR, 0, &[Ref::Scalar(top)], &[])
            .unwrap();
        let mut sections = write::value_sections(&v).unwrap();
        for (word, want) in [(top, Some(Ref::Scalar(top))), (1 << 63, None)] {
            let refs = &mut sections[1].bytes;
            let at = refs.len() - 8;
            refs[at..].copy_from_slice(&u64::to_le_bytes(word));
            let p = open(write::to_bytes(Profile::Module, "test", &sections).0).unwrap();
            assert_eq!(p.values().unwrap().get(0).unwrap().field(0).ok(), want);
            assert_eq!(Ref::scalar(word), want);
        }
    }

    /// spec 017 FR71: a reference to a row past the 29 bits it has is an error naming the row's
    /// table, never a reference to another row.
    #[test]
    fn a_reference_past_its_bits_is_an_error() {
        use SectionKind::*;
        let most = crate::tables::Most {
            refs: 5,
            ..crate::tables::Most::PACK
        };
        for (r, table) in [
            (Ref::Name as fn(u32) -> Ref, Name),
            (Ref::Level, Level),
            (Ref::Expr, Expr),
            (Ref::Str, Str),
            (Ref::Value, Value),
            (Ref::Nat, Value),
        ] {
            for i in [4, 5] {
                let mut v = ValueTable::below(most);
                v.intern(value_kind::CTOR, 0, &[r(i)], &[]).unwrap();
                let got = write::value_sections(&v).err();
                assert_eq!(got, (i == 5).then_some(Error::Full { table, most: 5 }));
            }
            let past = r(ref32::MAX_INDEX + 1);
            let most = ref32::MAX_INDEX + 1;
            let got = ref32::encode(past, &mut Vec::new(), u32::MAX);
            assert_eq!(got, Err(Error::Full { table, most }));
        }
    }
}
