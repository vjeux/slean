//! The core image (spec 017 FR73): every object the rows of a package pack stand for, laid out once in one
//! file, which every process maps at the same address where it built them on its own heap.
//!
//! The file is a compacted region as an `.olean` is (slean-olean's header, a word for the root, then the
//! objects, each after those it refers to). Its root is the array of the `ModuleData`s of the pack's
//! parts, in the order of its part rows. The objects are those of [`crate::adapter::module_files`]: each
//! table's rows in their order, a row's own beside each other, so that where an object lies depends on
//! the pack alone, and the file's bytes are the same whoever writes them, on however many threads.

use crate::adapter::{PartInfo, const_info, part_infos};
use crate::format::{NONE, Ref, value_kind};
use crate::raw::{Consts, Lists, Pack, Values};
use crate::terms::TermTables;
use slean_base::concurrency::{par_map, par_map_init_with_mem};
use slean_olean::encode::{LevelsData, Objects};
use slean_olean::error::{Error, Result};
use slean_olean::header::{FLAG_GMP, HEADER_SIZE, Header};
use slean_olean::image::{Image, Ptr, TAG_REF, TAG_TASK};
use slean_olean::objects::Object;
use slean_olean::writer::{Child, Compactor, ImageGraph};
use slean_term::{ExprId, LevelId, LevelsId, MDataId, NameId, NatId, StrId, SyntaxId};
use std::ops::Range;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// The address of the file's first byte in every process that maps it.
pub const BASE: u64 = 0x40_0000_0000;

/// Where the objects start: after the header and the root's word.
const FIRST: u64 = HEADER_SIZE as u64 + 8;

/// The rows whose objects one thread lays out, or writes, at a time.
const CHUNK: u32 = 1 << 13;

/// The word of the boxed 0: the anonymous name, level zero, an empty list, a missing syntax.
const BOXED_0: u64 = 1;

/// The bytes a thread holds as it writes its chunk: few chunks have more.
const CHUNK_BYTES: u64 = 4 << 20;

/// `Expr.data` of an expression whose own is not computed yet: a loose bound variable and a free one, at
/// depth 0, which no expression has (a bound variable has no flags, any other leaf no loose range).
const NO_DATA: u64 = 1 << 44 | 1 << 40;

/// The bytes whose digest one thread takes at a time ([`digest`]).
const BLOCK: usize = 1 << 20;

/// What has a row of objects, each after those its objects refer to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Str,
    Nat,
    Name,
    Level,
    Levels,
    Syntax,
    MData,
    Expr,
    Value,
    Const,
    Part,
    /// One row: the array of the parts.
    Root,
}

const KINDS: [Kind; 12] = [
    Kind::Str,
    Kind::Nat,
    Kind::Name,
    Kind::Level,
    Kind::Levels,
    Kind::Syntax,
    Kind::MData,
    Kind::Expr,
    Kind::Value,
    Kind::Const,
    Kind::Part,
    Kind::Root,
];

/// Where a table's rows have their objects.
#[derive(Default)]
struct Places {
    /// Each chunk's offset in the file, and the last one's end.
    chunks: Vec<u64>,
    /// Each row's object, in words from its chunk's start; [`Places::NO_OBJECT`] for a row whose word is
    /// [`BOXED_0`].
    rows: Vec<u32>,
}

impl Places {
    const NO_OBJECT: u32 = u32::MAX;

    /// The word that stands for row `row`.
    #[inline]
    fn word(&self, kind: Kind, row: u32) -> Result<u64> {
        let place = self.rows.get(row as usize);
        let chunk = self.chunks.get((row / CHUNK) as usize);
        match (place, chunk) {
            (Some(&Places::NO_OBJECT), _) => Ok(BOXED_0),
            (Some(&place), Some(chunk)) => Ok(BASE + chunk + 8 * u64::from(place)),
            _ => Err(corrupt(format!("{kind:?} row {row} is not laid out"))),
        }
    }
}

/// The objects of a pack, each at its place.
pub struct CoreImage<'a> {
    tt: TermTables<'a>,
    values: Values<'a>,
    consts: Consts<'a>,
    lists: Lists<'a>,
    parts: Vec<PartInfo>,
    /// By [`Kind`].
    places: [Places; KINDS.len()],
    /// `Level.data` of each level, what each list of levels gives a constant's, `Expr.data` of each
    /// expression.
    level_data: Vec<u64>,
    levels_data: Vec<LevelsData>,
    expr_data: Vec<AtomicU64>,
}

impl<'a> CoreImage<'a> {
    /// The objects of `pack` laid out.
    pub fn of(pack: &'a Pack) -> Result<CoreImage<'a>> {
        let mut image = CoreImage {
            tt: TermTables::of(pack).map_err(pack_error)?,
            values: pack.values().map_err(pack_error)?,
            consts: pack.consts().map_err(pack_error)?,
            lists: pack.lists().map_err(pack_error)?,
            parts: part_infos(pack).map_err(|e| corrupt(e.to_string()))?,
            places: Default::default(),
            level_data: Vec::new(),
            levels_data: Vec::new(),
            expr_data: Vec::new(),
        };
        let mut end = FIRST;
        for kind in KINDS {
            end = image.lay_out(kind, end)?;
        }
        Ok(image)
    }

    /// The file's length.
    pub fn len(&self) -> u64 {
        let root = &self.places[Kind::Root as usize];
        root.chunks.last().copied().unwrap_or(FIRST)
    }

    pub fn is_empty(&self) -> bool {
        self.parts.is_empty()
    }

    fn rows(&self, kind: Kind) -> u32 {
        let [strs, lists, nats, mdatas, syntaxes] = self.tt.side_counts();
        match kind {
            Kind::Str => strs,
            Kind::Nat => nats,
            Kind::Name => self.tt.n_names,
            Kind::Level => self.tt.n_levels,
            Kind::Levels => lists,
            Kind::Syntax => syntaxes,
            Kind::MData => mdatas,
            Kind::Expr => self.tt.n_exprs,
            Kind::Value => self.values.len(),
            Kind::Const => self.consts.len(),
            Kind::Part => self.parts.len() as u32,
            Kind::Root => 1,
        }
    }

    /// Gives the rows of `kind` their places from the offset `start` on, those of the kinds before it laid
    /// out: where they end.
    fn lay_out(&mut self, kind: Kind, start: u64) -> Result<u64> {
        let rows = self.rows(kind);
        let chunks = rows.div_ceil(CHUNK);
        let of_chunk = |c: u32| c * CHUNK..rows.min((c + 1) * CHUNK);
        let mut places = Places {
            chunks: Vec::with_capacity(chunks as usize + 1),
            rows: Vec::with_capacity(rows as usize),
        };
        let mut at = start;
        let mut add = |places: &mut Places, (more, size): (Vec<u32>, u64)| {
            places.chunks.push(at);
            places.rows.extend(more);
            at += size;
        };
        match kind {
            // (few, and a row needs what the ones before it give)
            Kind::Level | Kind::Levels => {
                for c in 0..chunks {
                    let mut count = Sink::counting();
                    let mut chunk = Vec::with_capacity(CHUNK as usize);
                    for row in of_chunk(c) {
                        let (word, data) = count.row(self, kind, row)?;
                        chunk.push(place(word)?);
                        match data {
                            Data::Level(d) => self.level_data.push(d),
                            Data::Levels(d) => self.levels_data.push(d),
                            Data::Expr(_) | Data::None => {}
                        }
                    }
                    add(&mut places, (chunk, count.at));
                }
            }
            _ => {
                if kind == Kind::Expr {
                    let none = (0..rows).map(|_| AtomicU64::new(NO_DATA));
                    self.expr_data = none.collect();
                }
                let this = &*self;
                let counted = par_map(chunks as usize, |c| this.count(kind, of_chunk(c as u32)));
                let mut later = Vec::new();
                for chunk in counted {
                    let (chunk, size, left) = chunk?;
                    add(&mut places, (chunk, size));
                    later.push(left);
                }
                this.data_of_the_rest(later)?;
            }
        }
        places.chunks.push(at);
        self.places[kind as usize] = places;
        Ok(at)
    }

    /// The places of the chunk `rows` of `kind`, its size, and those of its expressions whose data others
    /// wait for: they refer to one whose data another thread has not computed yet.
    fn count(&self, kind: Kind, rows: Range<u32>) -> Result<(Vec<u32>, u64, Vec<u32>)> {
        let mut count = Sink::counting();
        let mut places = Vec::with_capacity(rows.len());
        let mut later = Vec::new();
        for row in rows {
            let (word, data) = count.row(self, kind, row)?;
            places.push(place(word)?);
            if let Data::Expr(data) = data
                && !self.keep_data(row, data, &mut count)?
            {
                later.push(row);
            }
        }
        Ok((places, count.at, later))
    }

    /// `data` of the expression `row` for those that refer to it, if it could be computed.
    fn keep_data(&self, row: u32, data: u64, count: &mut Sink<'_>) -> Result<bool> {
        if std::mem::take(&mut count.waits) {
            return Ok(false);
        }
        if data == NO_DATA {
            return Err(corrupt(format!(
                "expression {row}: a leaf with the data of none"
            )));
        }
        self.expr_data[row as usize].store(data, Relaxed);
        Ok(true)
    }

    /// Computes the data of the expressions `later`, by chunk, that [`CoreImage::count`] left. Every one of
    /// them refers to rows before it only, so each time the first at least has all it needs.
    fn data_of_the_rest(&self, mut later: Vec<Vec<u32>>) -> Result<()> {
        loop {
            later.retain(|rows| !rows.is_empty());
            let left: usize = later.iter().map(Vec::len).sum();
            if left == 0 {
                return Ok(());
            }
            let again = par_map(later.len(), |c| -> Result<Vec<u32>> {
                let (mut count, mut rest) = (Sink::counting(), Vec::new());
                for &row in &later[c] {
                    let (_, data) = count.row(self, Kind::Expr, row)?;
                    if let Data::Expr(data) = data
                        && !self.keep_data(row, data, &mut count)?
                    {
                        rest.push(row);
                    }
                }
                Ok(rest)
            });
            later = again.into_iter().collect::<Result<_>>()?;
            if later.iter().map(Vec::len).sum::<usize>() == left {
                return Err(corrupt("expressions that refer to each other"));
            }
        }
    }

    /// Writes the file, on many threads: `put` writes bytes at an offset of it, each once.
    pub fn write(&self, put: impl Fn(u64, &[u8]) -> std::io::Result<()> + Sync) -> Result<()> {
        let put = |at, bytes: &[u8]| {
            put(at, bytes).map_err(|e| Error::Io(Path::new("the core image").to_path_buf(), e))
        };
        let first = self.parts.first();
        let first = first.ok_or_else(|| corrupt("a pack without modules"))?;
        let header = Header {
            version: first.version,
            flags: FLAG_GMP,
            lean_version: first.lean_version.clone(),
            githash: first.githash.clone(),
            base_addr: BASE,
        };
        let root = self.places[Kind::Root as usize].word(Kind::Root, 0)?;
        put(0, &[&header.to_bytes()[..], &root.to_le_bytes()].concat())?;
        let mut jobs = Vec::new();
        for kind in KINDS {
            let places = &self.places[kind as usize];
            jobs.extend((0..places.chunks.len() - 1).map(|c| (kind, c)));
        }
        let written = par_map_init_with_mem(jobs.len(), CHUNK_BYTES, Vec::new, |bytes, j| {
            let (kind, c) = jobs[j];
            let chunks = &self.places[kind as usize].chunks;
            let (start, end) = (chunks[c], chunks[c + 1]);
            bytes.clear();
            bytes.resize((end - start) as usize, 0);
            let mut sink = Sink {
                start,
                out: Some(bytes),
                ..Sink::counting()
            };
            let first = c as u32 * CHUNK;
            for row in first..self.rows(kind).min(first + CHUNK) {
                sink.row(self, kind, row)?;
            }
            if sink.waits {
                return Err(corrupt("an expression without its data"));
            }
            put(start, bytes)
        });
        written.into_iter().collect()
    }
}

/// What [`Places::rows`] says of a row whose word is `word` as its chunk is counted.
fn place(word: u64) -> Result<u32> {
    if word == BOXED_0 {
        return Ok(Places::NO_OBJECT);
    }
    let place = u32::try_from((word - BASE) / 8).ok();
    let place = place.filter(|&p| word % 8 == 0 && p != Places::NO_OBJECT);
    place.ok_or_else(|| corrupt(format!("an object at {word:#x} of its chunk")))
}

/// What a row gives the objects that refer to it, besides its own.
enum Data {
    None,
    Level(u64),
    Levels(LevelsData),
    Expr(u64),
}

/// The objects of a chunk's rows, one after the other: counted, or written.
struct Sink<'b> {
    /// The chunk's offset in the file (0 while it is counted: not known yet).
    start: u64,
    /// Where its next object goes, from its start.
    at: u64,
    /// Its bytes; none while it is counted.
    out: Option<&'b mut [u8]>,
    /// What a value row refers to.
    words: Vec<u64>,
    /// Whether an expression was asked for whose data is not computed yet.
    waits: bool,
}

impl Sink<'_> {
    fn counting() -> Sink<'static> {
        Sink {
            start: 0,
            at: 0,
            out: None,
            words: Vec::new(),
            waits: false,
        }
    }

    /// Row `row` of `kind`: its word, and what else others need of it.
    fn row(&mut self, image: &CoreImage<'_>, kind: Kind, row: u32) -> Result<(u64, Data)> {
        let mut w = Writer { image, sink: self };
        let tt = &image.tt;
        let word = match kind {
            Kind::Str => {
                let s = tt.str(row).map_err(pack_error)?;
                w.put(Object::String(s.as_bytes(), s.chars().count() as u64))?
            }
            Kind::Nat => {
                let digits = w.digits(NatId(row))?;
                w.mpz(false, &digits)?
            }
            Kind::Name => {
                let n = tt.name(row).map_err(pack_error)?;
                w.name_object(n.view(), n.hash())?
            }
            Kind::Level => {
                let (word, data) = w.level_object(tt.level(row).map_err(pack_error)?)?;
                return Ok((word, Data::Level(data)));
            }
            Kind::Levels => {
                let (word, data) = w.levels_object(&tt.levels(row).map_err(pack_error)?)?;
                return Ok((word, Data::Levels(data)));
            }
            Kind::Syntax => w.syntax_object(&tt.syntax(row).map_err(pack_error)?)?,
            Kind::MData => w.mdata_object(&tt.mdata(row).map_err(pack_error)?)?,
            Kind::Expr => {
                let (word, data) = w.expr_object(tt.expr(row).map_err(pack_error)?)?;
                return Ok((word, Data::Expr(data)));
            }
            Kind::Value => w.value(row)?,
            Kind::Const => {
                let row = image.consts.get(row).map_err(pack_error)?;
                let info = const_info(&row, &image.lists, &image.values);
                w.constant(&info.map_err(|e| corrupt(e.to_string()))?)?
            }
            Kind::Part => w.part(row)?,
            Kind::Root => {
                let parts = (0..image.parts.len() as u32).map(|p| w.word(Kind::Part, p));
                let parts = parts.collect::<Result<Vec<_>>>()?;
                w.array(&parts)?
            }
        };
        Ok((word, Data::None))
    }
}

fn corrupt(why: impl Into<String>) -> Error {
    Error::Corrupt(why.into())
}

fn pack_error(e: crate::raw::Error) -> Error {
    corrupt(e.to_string())
}

/// A chunk's objects and the places of all others.
struct Writer<'i, 'a, 'b, 's> {
    image: &'i CoreImage<'a>,
    sink: &'s mut Sink<'b>,
}

impl Writer<'_, '_, '_, '_> {
    /// `object` at the next place: its address.
    #[inline]
    fn put(&mut self, object: Object<'_>) -> Result<u64> {
        let (size, at) = (object.size()?, self.sink.at as usize);
        self.sink.at += size.next_multiple_of(8) as u64;
        let address = BASE + self.sink.start + at as u64;
        if let Some(out) = &mut self.sink.out {
            let room = out.get_mut(at..self.sink.at as usize);
            let room = room.ok_or_else(|| corrupt("an object past its chunk"))?;
            object.write(size, address, room);
        }
        Ok(address)
    }

    /// The word of row `row` of `kind`; any while a chunk is counted, when it need not have one yet.
    #[inline]
    fn word(&self, kind: Kind, row: u32) -> Result<u64> {
        match self.sink.out {
            Some(_) => self.image.places[kind as usize].word(kind, row),
            None => Ok(BOXED_0),
        }
    }

    fn value_row(&self, r: Ref) -> Result<u64> {
        match r {
            Ref::Scalar(v) => Ok(v << 1 | 1),
            Ref::Value(v) | Ref::Nat(v) => self.word(Kind::Value, v),
            Ref::Name(n) => self.word(Kind::Name, n),
            Ref::Level(l) => self.word(Kind::Level, l),
            Ref::Expr(e) => self.word(Kind::Expr, e),
            Ref::Str(s) => self.word(Kind::Str, s),
        }
    }

    /// Value row `row`, as [`crate::adapter::module_files`] reads it.
    fn value(&mut self, row: u32) -> Result<u64> {
        let v = self.image.values.get(row).map_err(pack_error)?;
        let mut words = std::mem::take(&mut self.sink.words);
        words.clear();
        for r in v.fields() {
            words.push(self.value_row(r.map_err(pack_error)?)?);
        }
        let held = || {
            let held = words.first().copied();
            held.ok_or_else(|| corrupt(format!("value row {row} holds nothing")))
        };
        let word = match v.kind {
            value_kind::CTOR => self.ctor(v.tag, &words, v.scalars),
            value_kind::ARRAY => self.array(&words),
            value_kind::SARRAY => self.put(Object::ScalarArray(v.tag, v.scalars)),
            value_kind::NAT => {
                let digits = v.scalars.chunks(8).map(|c| {
                    let mut w = [0u8; 8];
                    w[..c.len()].copy_from_slice(c);
                    u64::from_le_bytes(w)
                });
                self.mpz(v.tag != 0, &digits.collect::<Vec<_>>())
            }
            value_kind::THUNK => self.put(match v.tag {
                TAG_TASK => Object::Task(held()?),
                TAG_REF => Object::Ref(held()?),
                _ => Object::Thunk(held()?),
            }),
            k => Err(corrupt(format!("value row {row} of kind {k}"))),
        };
        self.sink.words = words;
        word
    }

    /// Part `row`'s `ModuleData`.
    fn part(&mut self, row: u32) -> Result<u64> {
        let p = &self.image.parts[row as usize];
        let consts = p.consts.0..p.consts.1;
        let (mut names, mut infos) = (Vec::new(), Vec::new());
        for c in consts {
            let name = self.image.consts.get(c).map_err(pack_error)?.name;
            names.push(self.word(Kind::Name, name)?);
            infos.push(self.word(Kind::Const, c)?);
        }
        let extra = self.image.lists.get(p.extra).map_err(pack_error)?;
        let extra = extra.map(|n| self.word(Kind::Name, n));
        let extra = extra.collect::<Result<Vec<_>>>()?;
        let row_or_empty = |w: &mut Self, v: u32| match v {
            NONE => w.array(&[]),
            v => w.word(Kind::Value, v),
        };
        let imports = row_or_empty(self, p.imports)?;
        let names = self.array(&names)?;
        let infos = self.array(&infos)?;
        let extra = self.array(&extra)?;
        let entries = row_or_empty(self, p.entries)?;
        let fields = [imports, names, infos, extra, entries];
        self.ctor(0, &fields, &[p.is_module as u8])
    }
}

/// The objects of a row refer to others by their places, those of rows before it.
impl Objects for Writer<'_, '_, '_, '_> {
    type Obj = u64;

    fn boxed(&self, w: u64) -> u64 {
        w
    }

    #[inline]
    fn ctor(&mut self, tag: u8, fields: &[u64], scalars: &[u8]) -> Result<u64> {
        self.put(Object::Ctor {
            tag,
            fields,
            scalars,
        })
    }

    fn array(&mut self, items: &[u64]) -> Result<u64> {
        self.put(Object::Array(items))
    }

    fn mpz(&mut self, neg: bool, limbs: &[u64]) -> Result<u64> {
        self.put(Object::Mpz(neg, limbs))
    }

    fn str_id(&mut self, s: StrId) -> Result<u64> {
        self.word(Kind::Str, s.0)
    }

    fn name(&mut self, n: NameId) -> Result<u64> {
        self.word(Kind::Name, n.0)
    }

    fn name_hash(&self, n: NameId) -> Result<u64> {
        Ok(self.image.tt.name(n.0).map_err(pack_error)?.hash())
    }

    fn level(&mut self, l: LevelId) -> Result<(u64, u64)> {
        let data = self.image.level_data.get(l.0 as usize);
        let data = data.ok_or_else(|| corrupt(format!("level {} is not laid out", l.0)))?;
        Ok((self.word(Kind::Level, l.0)?, *data))
    }

    fn levels(&mut self, ls: LevelsId) -> Result<(u64, LevelsData)> {
        let data = self.image.levels_data.get(ls.0 as usize);
        let data = data.ok_or_else(|| corrupt(format!("levels {} are not laid out", ls.0)))?;
        Ok((self.word(Kind::Levels, ls.0)?, *data))
    }

    #[inline]
    fn expr(&mut self, e: ExprId) -> Result<(u64, u64)> {
        let data = self.image.expr_data.get(e.0 as usize);
        let data = data.ok_or_else(|| corrupt(format!("no expression {}", e.0)))?;
        let data = data.load(Relaxed);
        self.sink.waits |= data == NO_DATA;
        Ok((self.word(Kind::Expr, e.0)?, data))
    }

    fn mdata(&mut self, m: MDataId) -> Result<u64> {
        self.word(Kind::MData, m.0)
    }

    fn syntax(&mut self, s: SyntaxId) -> Result<u64> {
        self.word(Kind::Syntax, s.0)
    }

    fn nat_big(&mut self, n: NatId) -> Result<u64> {
        self.word(Kind::Nat, n.0)
    }

    fn digits(&self, n: NatId) -> Result<Vec<u64>> {
        Ok(self.image.tt.nat(n.0).map_err(pack_error)?.to_u64_digits())
    }

    fn str_hash(&self, s: StrId) -> Result<u64> {
        let s = self.image.tt.str(s.0).map_err(pack_error)?;
        Ok(slean_term::hash::lean_string_hash(s))
    }
}

/// The files of a module's data parts, or of its IR parts, made from an image as Lean writes them: those of
/// the part rows `chain` ([`part_infos`]'s `infos`).
pub fn chain_files(img: &Image, infos: &[PartInfo], chain: Range<usize>) -> Result<Vec<Vec<u8>>> {
    let roots: Vec<Ptr> = img.array(img.root())?.collect();
    let infos = infos.get(chain.clone()).filter(|c| !c.is_empty());
    let (Some(infos), Some(roots)) = (infos, roots.get(chain)) else {
        return Err(corrupt("an image without the parts asked for"));
    };
    let mut c = Compactor::new(infos[0].base_addr);
    // (as [`crate::adapter::module_files`]: equal bignums are one)
    c.share_mpz = true;
    let graph = ImageGraph { img };
    let file = |(p, root): (&PartInfo, &Ptr)| {
        let root = Child::Obj(*root);
        c.write_part(
            &graph,
            root,
            &p.lean_version,
            &p.githash,
            p.flags,
            p.version,
        )
    };
    infos.iter().zip(roots).map(file).collect()
}

/// What tells an image's file from any other: the BLAKE3 digest of its [`BLOCK`]s' digests, one after the
/// other, each taken on whichever thread has it.
pub fn digest(file: &[u8]) -> [u8; 32] {
    let blocks: Vec<&[u8]> = file.chunks(BLOCK).collect();
    let digests = par_map(blocks.len(), |b| *blake3::hash(blocks[b]).as_bytes());
    *blake3::hash(digests.as_flattened()).as_bytes()
}
