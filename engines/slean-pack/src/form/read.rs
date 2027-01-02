//! Reading slean's file ([`layout`]): its front once, when it's opened, and a piece when somebody asks for a row of it.
//!
//! **A piece** is read with one call (`pread`), unpacked where it lies, and compared with its checksum before anybody sees it. It stays until the file is
//! closed. Nobody waits for anybody: two threads that want one piece may both unpack it, and the first one's is everybody's ([`Room`]). Nothing here asks the
//! heap for memory once the file is open, so that a signal's handler can ask for a row, too (spec 017 FR83).
//!
//! **A row** is decoded where it lies in the piece ([`super::rows`]). What's needed for that (the far numbers, and where every so many rows begin) is worked
//! out once for each piece, and stays beside it. Whatever a file says is checked where it's read: a number past its table's end, a part of a row that isn't
//! before it, a piece that ends too soon are errors.
//!
//! **A module's own file** is read at once for an import, and isn't open from then on ([`Own`]).

use super::layout::{
    self, ALL_TABLES, Array, HEAD, PieceRow, RunRow, TABLES, Table, constant, level, module, part,
    value::ShapeRow,
};
use super::lz4;
pub(crate) use super::rows::References;
use super::rows::{
    Exprs, SPARE, Values, columns, index, lists, names as name_rows, texts, u32_at, u64_at,
};
use crate::adapter::PartInfo;
use crate::format::{ConstRow, ModuleRow, NONE, SectionKind};
use crate::raw::Error;
use slean_base::hash::string_hash;
use slean_base::names;
use slean_base::sync::{Arc, Mutex, OnceLock};
use slean_olean::file::Opened;
use slean_os::files::Prepared;
use slean_os::room::{Not, Room};
use slean_term::{ExprView, LevelId, LevelView, NameId, NameNumber, NameView, RowCheck};
use std::path::{Path, PathBuf};
use std::sync::atomic::{
    AtomicU32,
    Ordering::{Acquire, Relaxed, Release},
};

/// Where a file's bytes are: on the disk, or in memory, where it was just made.
pub(crate) enum Bytes {
    /// And its path.
    File(Arc<Opened>, Prepared),
    Memory(crate::raw::Backing),
    Own(Own),
}

/// A module's own file. A process may have thousands of them, so an import reads what it and the terms need at once ([`Own::hold`]), and the file is closed with that.
/// What lies behind it is read of the file that's at the path when somebody asks: whether that's still this one, each piece's checksum says.
pub(crate) struct Own {
    path: PathBuf,
    size: u64,
    /// Until it's held.
    file: Mutex<Option<Arc<Opened>>>,
    /// Where what's held begins, and that.
    held: OnceLock<(u64, Box<[u8]>)>,
}

impl Own {
    pub(crate) fn new(path: &Path, file: Arc<Opened>) -> Own {
        Own {
            path: whole(path),
            size: file.id().size(),
            file: Mutex::new(Some(file)),
            held: OnceLock::new(),
        }
    }

    /// Reads `length` bytes from `from` on and closes the file, unless that's done.
    fn hold(&self, from: u64, length: usize) -> std::io::Result<()> {
        let mut file = self.file.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(open) = &*file {
            // (By way of memory that was written before. Where the system has to find the pages while it copies the file, the threads of a process hold each other up: 9,117 files of Mathlib's took one
            // thread 250 ms, eight of them 140, and 176 of them 320; so it's 270, 50 and 60. Btrfs, Dec 30, 2026. It's in the process's own memory, since the import that comes to a file first isn't
            // the last.)
            let mut bytes = slean_base::mem::for_the_process(|| Vec::with_capacity(length));
            let mut some = [0; 1 << 14];
            while bytes.len() < length {
                let some = &mut some[..(length - bytes.len()).min(1 << 14)];
                open.read_whole_at(some, from + bytes.len() as u64)?;
                bytes.extend_from_slice(some);
            }
            let _ = self.held.set((from, bytes.into()));
            *file = None;
        }
        Ok(())
    }

    /// Whether what's held has all that `to` has room for from `at` on: then it's there.
    fn has(&self, to: &mut [u8], at: u64) -> bool {
        let held = self.held.get().and_then(|(from, bytes)| {
            let at = usize::try_from(at.checked_sub(*from)?).ok()?;
            bytes.get(at..)?.get(..to.len())
        });
        held.map(|held| to.copy_from_slice(held)).is_some()
    }

    fn read_whole_at(&self, to: &mut [u8], at: u64) -> std::io::Result<()> {
        if self.has(to, at) {
            return Ok(());
        }
        // (a signal's handler may wait for nobody, nor open a file: whoever has it read a term holds the file)
        if slean_os::late::answers() {
            return Err(std::io::ErrorKind::WouldBlock.into());
        }
        self.read_of_the_file(to, at)
    }

    /// What wasn't held a moment ago. Somebody can have held it since, and a build have put another file at the path: then it's what's held.
    fn read_of_the_file(&self, to: &mut [u8], at: u64) -> std::io::Result<()> {
        let open = self.file.lock().unwrap_or_else(|e| e.into_inner()).clone();
        match open {
            Some(open) => open.read_whole_at(to, at),
            None if self.has(to, at) => Ok(()),
            None => slean_olean::file::open(&self.path)?.read_whole_at(to, at),
        }
    }
}

/// `path` from the root on: the process can go to another directory.
fn whole(path: &Path) -> PathBuf {
    std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf())
}

impl Bytes {
    /// Those of the open `file`, which has the path `path`.
    pub(crate) fn of_file(path: &Path, file: Arc<Opened>) -> Bytes {
        let path = Prepared::new(&whole(path));
        Bytes::File(file, path.expect("a path that a file has"))
    }

    fn size(&self) -> u64 {
        match self {
            Bytes::File(file, _) => file.id().size(),
            Bytes::Memory(b) => (**b).as_ref().len() as u64,
            Bytes::Own(own) => own.size,
        }
    }

    /// Fills `to` with what's there from `at` on.
    fn read_whole_at(&self, to: &mut [u8], at: u64) -> std::io::Result<()> {
        match self {
            Bytes::File(file, _) => file.read_whole_at(to, at),
            Bytes::Own(own) => own.read_whole_at(to, at),
            Bytes::Memory(b) => {
                let from = usize::try_from(at)
                    .ok()
                    .and_then(|at| (**b).as_ref().get(at..)?.get(..to.len()));
                to.copy_from_slice(from.ok_or(std::io::ErrorKind::UnexpectedEof)?);
                Ok(())
            }
        }
    }

    /// The same of the file that has the path now, for one that stays open: C code can close each descriptor of the process by its number, and another file may have this one's since.
    fn read_by_its_path(&self, to: &mut [u8], at: u64) -> std::io::Result<()> {
        match self {
            Bytes::File(_, path) => slean_olean::file::read_whole_of(path, to, at),
            Bytes::Memory(_) | Bytes::Own(_) => Err(std::io::ErrorKind::NotFound.into()),
        }
    }
}

/// A file, its front checked, and the pieces of it that somebody has read.
pub(crate) struct Form {
    of: Arc<File>,
    /// Two places for each piece: what it says, and what was worked out of that. Behind these, one for each piece of texts, if a hash of a long one was asked for: the hashes of all of them; and
    /// one for each piece of names: their hashes.
    room: Room,
    /// Of each piece of names how many hashes somebody has asked for while there are none.
    asked: Box<[AtomicU32]>,
    /// How many parts of names with more than [`MANY`] somebody has gone through for a hash.
    long: AtomicU32,
    /// So many of the names' pieces, the first ones, have the hashes of all their names ([`Form::hash_of_long`]).
    hashed: AtomicU32,
    /// Of each module the value that is the array of its functions, and one more: 0 while nobody has looked for it.
    functions: Box<[AtomicU32]>,
}

impl std::ops::Deref for Form {
    type Target = File;
    fn deref(&self) -> &File {
        &self.of
    }
}

/// What never changes of a [`Form`].
pub(crate) struct File {
    file: Bytes,
    /// The hash of what the head says, and of the front.
    identity: [u8; 32],
    profile: u8,
    flags: u8,
    front: Front,
    tables: [Rows; TABLES],
    /// Where every [`STEP`]th piece begins in the file.
    begins: Box<[u64]>,
    shapes: Box<[ShapeRow]>,
}

/// A row of an index.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Found {
    /// The upper half of its name's hash.
    pub hash: u32,
    /// A constant's row, or a function's number ([`Form::function`]).
    pub row: u32,
    /// A function's name's row; 0 for a constant, whose row says it.
    pub name: u32,
}

/// So many of a piece's names have their hash worked out alone, from all their parts. With the next one all have, each from its prefix's: that takes as long as some
/// two hundred alone.
const ALONE: u32 = 200;

/// Whoever goes through so many of a name's parts counts them ([`Form::long`]). (Nearly all of Lean's own names have ten and less; the longest has 172, and Mathlib's 275.)
const MANY: usize = 64;

/// The hash of a text with more bytes than that is kept ([`Form::text_hash`]). (The longest part of a name in Lean's library has 164 bytes, and in Mathlib 218.)
const LONG: usize = 256;

/// How many pieces' lengths are added up to find where one begins.
const STEP: usize = 64;

/// The front, and where its arrays lie in it.
struct Front {
    bytes: Box<[u8]>,
    /// By kind and table: where it begins, and how many entries it has.
    arrays: [[(usize, usize); TABLES]; ARRAYS],
}

/// How many kinds of arrays there are.
const ARRAYS: usize = 11;

const CUT: Error = Error::Truncated("front");

/// How long an entry of each kind of array is. (The makers are texts: they're looked at where somebody wants them. The kind 8 is none.)
const ENTRIES: [usize; ARRAYS] = [
    layout::RUN_ROW,
    layout::PIECE_ROW,
    4,
    module::ROW,
    8,
    4,
    layout::value::SHAPE_ROW,
    4,
    0,
    0,
    layout::PART_SUM_ROW,
];

/// Where a table's rows are.
#[derive(Default)]
struct Rows {
    /// How many there are.
    n: u32,
    /// Its runs, and one more where the last one ends.
    runs: Box<[Run]>,
    /// Of every 2^`by`th row which run it's in.
    near: Box<[u32]>,
    by: u32,
}

/// A table has so many marks at most, as a power of two ([`Rows::near`]). One with few runs has two to four for each: a process may have thousands of small files. (Until Dec 29, 2026 each had up
/// to 4,096 of them, one for each row where it has fewer: 228 MB for Mathlib's 9,119 modules, and a seventh of the time that an import went from one to the next.)
const MARKED: u32 = 12;

#[derive(Clone, Copy)]
struct Run {
    row: u32,
    piece: u32,
    shift: u8,
    /// How many pieces the table has before it.
    before: u32,
}

/// Where a row is: the piece, which one of its table's that is, the piece's first row and how many it has, and the row's place among them.
#[derive(Clone, Copy)]
struct At {
    piece: usize,
    ordinal: usize,
    first: u32,
    rows: usize,
    place: usize,
}

/// The table `t` as an error names it.
pub(super) fn kind(t: Table) -> SectionKind {
    match t {
        Table::Name => SectionKind::Name,
        Table::Str => SectionKind::Str,
        Table::Level => SectionKind::Level,
        Table::Levels => SectionKind::Levels,
        Table::Expr => SectionKind::Expr,
        Table::Nat => SectionKind::Nat,
        Table::MData => SectionKind::MData,
        Table::Syntax => SectionKind::Syntax,
        Table::Value => SectionKind::Value,
        Table::List => SectionKind::List,
        Table::Const => SectionKind::Const,
        Table::Part => SectionKind::Parts,
        Table::ConstIndex => SectionKind::Index,
        Table::CodeIndex => SectionKind::IrIndex,
        Table::Ilean | Table::IleanStr => SectionKind::Ilean,
        Table::C => SectionKind::CText,
        Table::Proof => SectionKind::ProofCache,
    }
}

fn table(kind: SectionKind) -> Option<Table> {
    Some(match kind {
        SectionKind::Name => Table::Name,
        SectionKind::Str => Table::Str,
        SectionKind::Level => Table::Level,
        SectionKind::Levels => Table::Levels,
        SectionKind::Expr => Table::Expr,
        SectionKind::Nat => Table::Nat,
        SectionKind::MData => Table::MData,
        SectionKind::Syntax => Table::Syntax,
        SectionKind::Value => Table::Value,
        SectionKind::List => Table::List,
        SectionKind::Const => Table::Const,
        SectionKind::Parts => Table::Part,
        SectionKind::Index => Table::ConstIndex,
        SectionKind::IrIndex => Table::CodeIndex,
        SectionKind::Ilean => Table::Ilean,
        SectionKind::CText => Table::C,
        SectionKind::ProofCache => Table::Proof,
        _ => return None,
    })
}

impl Front {
    /// The front `bytes`, its arrays where they may be: in order, each at a multiple of 4 and within it.
    fn new(bytes: Box<[u8]>) -> Result<Front, Error> {
        let mut arrays = [[(0, 0); TABLES]; ARRAYS];
        let word = |at: usize| bytes.get(at..at + 4).map(|b| u32_at(b, 0));
        let n = word(0).ok_or(CUT)? as usize;
        let mut last = None;
        for i in 0..n {
            let row = 4 + i * layout::ARRAY_ROW;
            let of = bytes.get(row..row + layout::ARRAY_ROW).ok_or(CUT)?;
            let (what, table) = (usize::from(of[0]), usize::from(of[1]));
            let (count, at) = (u32_at(of, 1) as usize, u32_at(of, 2) as usize);
            let bad = || Error::Directory(format!("array {i} of the front"));
            let slot = arrays.get_mut(what).and_then(|of| of.get_mut(table));
            let end = ENTRIES.get(what).and_then(|each| each.checked_mul(count));
            let end = end.and_then(|len| at.checked_add(len));
            if at % 4 != 0 || end.is_none_or(|end| end > bytes.len()) || last >= Some((what, table))
            {
                return Err(bad());
            }
            *slot.ok_or_else(bad)? = (at, count);
            last = Some((what, table));
        }
        Ok(Front { bytes, arrays })
    }

    /// The entries of the array `what` of `table`: none where it has none.
    fn array(&self, what: Array, table: Table) -> &[u8] {
        let (at, count) = self.arrays[what as usize][table as usize];
        &self.bytes[at..at + ENTRIES[what as usize] * count]
    }

    /// Those of an array that's no table's.
    fn alone(&self, what: Array) -> &[u8] {
        self.array(what, Table::Name)
    }
}

fn run(b: &[u8]) -> RunRow {
    RunRow {
        row: u32_at(b, 0),
        piece: u32_at(b, 1),
        shift: b[8],
        group: b[9],
    }
}

fn piece(b: &[u8]) -> PieceRow {
    PieceRow {
        length: u32_at(b, 0),
        unpacked: u32_at(b, 1),
        sum: b[8..24].try_into().expect("16 bytes"),
    }
}

/// The error of a place that has no bytes, where they're `damaged` if they can't be made.
fn because(not: Not, damaged: Error) -> Error {
    match not {
        Not::Made => damaged,
        Not::Memory => Error::Truncated("no memory for its pieces"),
    }
}

/// The room that a piece is read into: where its bytes in the file go, and how much there is in all. One that's packed is unpacked in it, so it lies far enough
/// behind; the zeros that are hashed with it are written behind it; and there's something behind what's unpacked.
fn room_for(p: PieceRow) -> (usize, usize) {
    let (length, unpacked) = (p.length as usize, p.unpacked as usize);
    let at = match length < unpacked {
        true => unpacked + lz4::margin(length) - length,
        false => 0,
    };
    (at, (at + layout::padded(length)).max(unpacked + SPARE))
}

impl Rows {
    /// The runs of `table`, one behind the other, and behind them where its rows end: how many pieces each has isn't more than the file has.
    fn runs(front: &Front, table: Table) -> Result<Vec<Run>, Error> {
        let runs = front.array(Array::Runs, table);
        let runs: Vec<RunRow> = runs.chunks_exact(layout::RUN_ROW).map(run).collect();
        let bad = || Error::Directory(format!("runs of the table {:?}", kind(table)));
        let pieces = (front.alone(Array::Pieces).len() / layout::PIECE_ROW) as u64;
        let mut all = Vec::with_capacity(runs.len());
        let mut before = 0;
        for (i, run) in runs.iter().enumerate() {
            all.push(Run {
                row: run.row,
                piece: run.piece,
                shift: run.shift,
                before,
            });
            let Some(next) = runs.get(i + 1) else { break };
            let rows = next.row.checked_sub(run.row).filter(|&n| n > 0);
            let rows = rows.filter(|_| run.shift < 32 && (i > 0 || run.row == 0));
            let its = u64::from(rows.ok_or_else(bad)?).div_ceil(1 << run.shift);
            // (behind the last one's no other table's need be)
            let end = u64::from(run.piece) + its;
            if end > pieces || (i + 2 == runs.len() && end != u64::from(next.piece)) {
                return Err(bad());
            }
            // (a table has no more pieces than the file, or some are there twice)
            before = u32::try_from(u64::from(before) + its)
                .ok()
                .filter(|&n| u64::from(n) <= pieces)
                .ok_or_else(bad)?;
        }
        Ok(all)
    }

    /// The rows of `table`, whose runs these are, each piece of which has as many bytes as it may.
    fn new(front: &Front, table: Table, runs: Vec<Run>) -> Result<Rows, Error> {
        let bad = || Error::Directory(format!("runs of the table {:?}", kind(table)));
        let Some(end) = runs.last() else {
            return Ok(Rows::default());
        };
        let pieces = front.alone(Array::Pieces);
        for its in runs.windows(2) {
            let (run, next) = (&its[0], &its[1]);
            // (a row has a byte at least: so nobody makes room for more of them than there are)
            let (from, n) = (run.piece as usize, (next.before - run.before) as usize);
            let of = &pieces[from * layout::PIECE_ROW..(from + n) * layout::PIECE_ROW];
            for (k, b) in of.chunks_exact(layout::PIECE_ROW).enumerate() {
                let rows = (next.row - run.row - ((k as u32) << run.shift)).min(1 << run.shift);
                let unpacked = piece(b).unpacked;
                if unpacked < rows || (run.shift > 0 && unpacked as usize > layout::MOST_UNPACKED) {
                    return Err(bad());
                }
            }
        }
        let n = if runs.len() == 1 { 0 } else { end.row };
        let marked = MARKED.min(usize::BITS - runs.len().leading_zeros() + 1);
        let by = (u32::BITS - n.leading_zeros()).saturating_sub(marked);
        let (mut near, mut at) = (Vec::new(), 0);
        for row in (0..n).step_by(1 << by) {
            while runs[at + 1].row <= row {
                at += 1;
            }
            near.push(at as u32);
        }
        Ok(Rows {
            n,
            runs: runs.into(),
            near: near.into(),
            by,
        })
    }

    /// How many pieces the table has.
    fn pieces(&self) -> usize {
        self.runs.last().map_or(0, |run| run.before as usize)
    }

    /// Where row `row` is, which the table has.
    #[inline(always)]
    fn at(&self, row: u32) -> At {
        let mark = (row >> self.by) as usize;
        let mut i = self.near[mark] as usize;
        // (nearly always it's that one or the next. Where many short ones lie side by side they're cut in halves)
        for _ in 0..4 {
            if self.runs[i + 1].row > row {
                break;
            }
            i += 1;
        }
        if self.runs[i + 1].row <= row {
            let end = self
                .near
                .get(mark + 1)
                .map_or(self.runs.len(), |next| *next as usize + 1);
            i += self.runs[i..end].partition_point(|run| run.row <= row) - 1;
        }
        let (run, next) = (self.runs[i], self.runs[i + 1]);
        let k = (row - run.row) >> run.shift;
        let first = run.row + (k << run.shift);
        At {
            piece: (run.piece + k) as usize,
            ordinal: (run.before + k) as usize,
            first,
            rows: ((next.row - first) as usize).min(1 << run.shift),
            place: (row - first) as usize,
        }
    }

    /// Where the first row is of the table's `ordinal`-th piece.
    fn first_of(&self, ordinal: usize) -> Option<At> {
        let i = self
            .runs
            .partition_point(|run| run.before as usize <= ordinal)
            .checked_sub(1)?;
        let (run, _) = (self.runs[i], self.runs.get(i + 1)?);
        let row = u64::from(run.row) + (((ordinal - run.before as usize) as u64) << run.shift);
        let row = u32::try_from(row).ok().filter(|&row| row < self.n)?;
        Some(self.at(row))
    }
}

impl Form {
    /// The file `file`: its front is read, and that it's the one that the head names.
    pub(crate) fn open(file: Bytes) -> Result<Form, Error> {
        let size = file.size();
        let mut head = [0; HEAD];
        let mut first = [0; 8];
        if file.read_whole_at(&mut head, 0).is_err() {
            let begins = file.read_whole_at(&mut first, 0).is_ok() && first == layout::MAGIC;
            return Err(if begins {
                Error::Truncated("header")
            } else {
                Error::no_pack()
            });
        }
        if head[..8] != layout::MAGIC {
            // (one from before there was one form is another slean's)
            return Err(if crate::raw::is_pack(&head) {
                Error::Made
            } else {
                Error::no_pack()
            });
        }
        if head[layout::WRITER_AT..][..16] != slean_base::made::number()[..] {
            return Err(Error::Made);
        }
        let length = u32_at(&head, layout::FRONT_LENGTH_AT / 4) as usize;
        if (HEAD + length) as u64 > size {
            return Err(CUT);
        }
        let mut bytes = vec![0; length].into_boxed_slice();
        file.read_whole_at(&mut bytes, HEAD as u64)
            .map_err(|_| CUT)?;
        let said = &head[..layout::IDENTITY_AT];
        if slean_base::hash::digest_parts(&[said, &bytes])[..] != head[layout::IDENTITY_AT..] {
            return Err(Error::Altered);
        }
        let front = Front::new(bytes)?;
        let pieces = front.alone(Array::Pieces);
        let (mut begins, mut at) = (Vec::new(), (HEAD + length) as u64);
        for (i, b) in pieces.chunks_exact(layout::PIECE_ROW).enumerate() {
            let p = piece(b);
            if i % STEP == 0 {
                begins.push(at);
            }
            if p.unpacked < p.length
                || p.unpacked as usize / layout::MOST_FROM_ONE > p.length as usize
            {
                return Err(Error::Directory(format!("piece {i}")));
            }
            at += u64::from(p.length);
        }
        if at > size {
            return Err(Error::Truncated("pieces"));
        }
        // A piece is of one run: what's worked out of it is that table's.
        let of = |table: &Table| Rows::runs(&front, *table);
        let runs = ALL_TABLES.iter().map(of).collect::<Result<Vec<_>, _>>()?;
        let mut its: Vec<_> = runs.iter().flat_map(|runs| runs.windows(2)).collect();
        // order: the pieces' own
        its.sort_unstable_by_key(|run| run[0].piece);
        let mut behind = 0;
        for run in its {
            if run[0].piece != behind {
                return Err(Error::Directory("each piece is of one table".into()));
            }
            behind += run[1].before - run[0].before;
        }
        if behind as usize != pieces.len() / layout::PIECE_ROW {
            return Err(Error::Directory("each piece is of one table".into()));
        }
        let mut tables: [Rows; TABLES] = Default::default();
        for ((rows, runs), table) in tables.iter_mut().zip(runs).zip(ALL_TABLES) {
            *rows = Rows::new(&front, table, runs)?;
        }
        let shapes = front
            .array(Array::Shapes, Table::Value)
            .chunks_exact(layout::value::SHAPE_ROW);
        let shapes = shapes.map(|b| ShapeRow {
            kind: b[0],
            tag: b[1],
            refs: u16::from_le_bytes([b[2], b[3]]),
            scalars: u16::from_le_bytes([b[4], b[5]]),
            how: b[6],
            kinds: b[8..24].try_into().expect("16 bytes"),
        });
        let form = Form::of(Arc::new(File {
            file,
            identity: head[layout::IDENTITY_AT..].try_into().expect("32 bytes"),
            profile: head[layout::KIND_AT],
            flags: head[layout::FLAGS_AT],
            shapes: shapes.collect(),
            tables,
            begins: begins.into(),
            front,
        }));
        form.has_its_arrays()?;
        Ok(form)
    }

    /// `of`, no piece of it read yet.
    fn of(of: Arc<File>) -> Form {
        let pieces = of.front.alone(Array::Pieces).len() / layout::PIECE_ROW;
        let [names, texts] =
            [Table::Name, Table::Str].map(|table| of.tables[table as usize].pieces());
        let modules = of.front.arrays[Array::Modules as usize][0].1;
        let none = |n: usize| (0..n).map(|_| AtomicU32::new(0)).collect();
        Form {
            of,
            room: Room::new(2 * pieces + texts + names),
            asked: none(names),
            long: AtomicU32::new(0),
            hashed: AtomicU32::new(0),
            functions: none(modules),
        }
    }

    /// The same file, with room of its own for the pieces that somebody reads of this one: for whoever keeps a file longer than those who have read much of it.
    pub(crate) fn again(&self) -> Form {
        Form::of(self.of.clone())
    }

    /// Of a module's own file, which is closed with that: reads all that an import and the terms need.
    pub(crate) fn hold(&self) -> std::io::Result<()> {
        let Bytes::Own(own) = &self.file else {
            return Ok(());
        };
        let behind = [Table::Ilean, Table::IleanStr, Table::C, Table::Proof];
        let first = |t: &Table| {
            self.tables[*t as usize]
                .runs
                .first()
                .map(|run| run.piece as usize)
        };
        let pieces = self
            .front
            .alone(Array::Pieces)
            .chunks_exact(layout::PIECE_ROW);
        let n = behind
            .iter()
            .filter_map(first)
            .min()
            .unwrap_or(pieces.len());
        let lengths = pieces.take(n).map(|b| piece(b).length as usize);
        own.hold((HEAD + self.front.bytes.len()) as u64, lengths.sum())
    }

    /// The arrays of a table have an entry for each of its pieces, and the modules' constants follow each other.
    fn has_its_arrays(&self) -> Result<(), Error> {
        let bad = |what: &str| Err(Error::Directory(what.to_string()));
        let pieces = |t: Table| self.tables[t as usize].pieces();
        for t in [Table::Str, Table::Levels, Table::Value] {
            let begins = self.front.array(Array::Begins, t);
            let n = pieces(t);
            if begins.len() != if n == 0 { 0 } else { 4 * (n + 1) } {
                return bad("where its texts, its lists of levels and its values begin");
            }
            if (0..n).any(|i| u32_at(begins, i) > u32_at(begins, i + 1)) {
                return bad("where its texts, its lists of levels and its values begin");
            }
        }
        for t in [Table::ConstIndex, Table::CodeIndex] {
            if self.front.array(Array::Firsts, t).len() != 4 * pieces(t) {
                return bad("its indexes' first hashes");
            }
        }
        let mut last = 0;
        for id in 0..self.modules() {
            let word = |i| self.module_word(id, i);
            let counts = (0..3).try_fold(word(module::CONSTS), |at, i| {
                at.checked_add(word(module::COUNTS + i))
            });
            let end = counts.filter(|&end| end <= self.rows(SectionKind::Const));
            if word(module::CONSTS) != last || end.is_none() {
                return bad("its modules' constants");
            }
            last = end.unwrap_or(0);
        }
        if last != self.rows(SectionKind::Const) {
            return bad("its modules' constants");
        }
        Ok(())
    }

    pub(crate) fn identity(&self) -> [u8; 32] {
        self.identity
    }

    pub(crate) fn profile(&self) -> u8 {
        self.profile
    }

    pub(crate) fn rows(&self, of: SectionKind) -> u32 {
        match of {
            SectionKind::Module => self.modules(),
            _ => table(of).map_or(0, |t| self.tables[t as usize].n),
        }
    }

    /// How many rows of `of`, its first ones, are in the file's first group. Of a module's own file that's what everybody sees who imports it, without theorems' proofs
    /// ([`layout::Group`]).
    pub(crate) fn rows_of_the_first_group(&self, of: SectionKind) -> u32 {
        let Some(table) = table(of) else { return 0 };
        let runs = self
            .front
            .array(Array::Runs, table)
            .chunks_exact(layout::RUN_ROW)
            .map(run);
        // (behind the last run it says where the table ends)
        let other = runs
            .take(self.tables[table as usize].runs.len().saturating_sub(1))
            .find(|run| run.group != 0);
        other.map_or(self.rows(of), |run| run.row)
    }

    pub(crate) fn modules(&self) -> u32 {
        // fits: `ArrayRow::count`
        self.front.arrays[Array::Modules as usize][0].1 as u32
    }

    /// Where row `id` of `table` is.
    #[inline(always)]
    fn at(&self, table: Table, id: u32) -> Result<At, Error> {
        let rows = &self.tables[table as usize];
        if id >= rows.n {
            return Err(Error::Row {
                table: kind(table),
                id: id.into(),
                len: rows.n.into(),
            });
        }
        Ok(rows.at(id))
    }

    /// What the piece of `at` says, of `table`.
    #[inline(always)]
    fn piece(&self, table: Table, at: At) -> Result<&[u8], Error> {
        match self.room.get(2 * at.piece) {
            Some(there) => Ok(there),
            None => self.unpack(table, at),
        }
    }

    #[cold]
    fn unpack(&self, table: Table, at: At) -> Result<&[u8], Error> {
        let damaged = || Error::Piece {
            table: kind(table),
            id: at.first.into(),
        };
        let rows = self.front.alone(Array::Pieces);
        let row = |i: usize| piece(&rows[i * layout::PIECE_ROW..(i + 1) * layout::PIECE_ROW]);
        let known = at.piece / STEP;
        let before = (known * STEP..at.piece).map(|i| u64::from(row(i).length));
        let from = self.begins[known] + before.sum::<u64>();
        let p = row(at.piece);
        let made = self.make(2 * at.piece, room_for(p).1, |to| {
            self.read_piece(p, from, to)
                .then_some(p.unpacked as usize + SPARE)
        });
        made.map_err(|not| because(not, damaged()))
    }

    /// Whether every piece is what the front says of it: all are read, and none is kept.
    pub(crate) fn is_whole(&self) -> bool {
        let pieces = self.front.alone(Array::Pieces);
        let n = pieces.len() / layout::PIECE_ROW;
        let fine = slean_base::desks::each(n.div_ceil(STEP), |known| {
            let (mut from, mut room) = (self.begins[known], Vec::new());
            (known * STEP..n.min((known + 1) * STEP)).all(|i| {
                let p = piece(&pieces[i * layout::PIECE_ROW..(i + 1) * layout::PIECE_ROW]);
                room.resize(room_for(p).1, 0);
                let whole = self.read_piece(p, from, &mut room);
                from += u64::from(p.length);
                whole
            })
        });
        fine.into_iter().all(|fine| fine)
    }

    /// Reads the piece `p`, which begins at `from` in the file, into `to`, which is [`room_for`] it: whether its first bytes are now what `p` says.
    fn read_piece(&self, p: PieceRow, from: u64, to: &mut [u8]) -> bool {
        let (length, unpacked) = (p.length as usize, p.unpacked as usize);
        let (at, end) = (room_for(p).0, layout::padded(length));
        let its = &mut to[at..at + end];
        its[length..].fill(0);
        let mut is_it = |read: fn(&Bytes, &mut [u8], u64) -> std::io::Result<()>| {
            read(&self.file, &mut its[..length], from).is_ok()
                && slean_base::hash::digest_alone(its)[..16] == p.sum
        };
        (is_it(Bytes::read_whole_at) || is_it(Bytes::read_by_its_path))
            && (length == unpacked || lz4::unpack(&mut to[..at + length], length, unpacked))
    }

    /// Row `id` of `table`: where it is, its piece, and what's worked out of that.
    #[inline(always)]
    fn row(&self, table: Table, id: u32) -> Result<(At, &[u8], &[u8]), Error> {
        let at = self.at(table, id)?;
        let b = self.piece(table, at)?;
        let worked = match self.room.get(2 * at.piece + 1) {
            Some(there) => there,
            None => self.work(table, at, b)?,
        };
        Ok((at, b, worked))
    }

    /// Row `id` of `table`, which is worked out as a whole: where it is, and what's worked out of its piece.
    #[inline(always)]
    fn whole(&self, table: Table, id: u32) -> Result<(At, &[u8]), Error> {
        let at = self.at(table, id)?;
        match self.room.get(2 * at.piece + 1) {
            Some(there) => Ok((at, there)),
            None => self.row(table, id).map(|(at, _, worked)| (at, worked)),
        }
    }

    #[cold]
    fn work<'a>(&'a self, table: Table, at: At, b: &[u8]) -> Result<&'a [u8], Error> {
        let damaged = || Error::Piece {
            table: kind(table),
            id: at.first.into(),
        };
        let rows = at.rows;
        let size = match table {
            Table::Name => name_rows::size(b, rows),
            Table::Expr => Exprs::size(b, rows),
            Table::Value => Values::size(b, rows),
            Table::Str
            | Table::Nat
            | Table::MData
            | Table::Syntax
            | Table::Ilean
            | Table::IleanStr
            | Table::C
            | Table::Proof => Some(texts::size(rows)),
            Table::Level => Some(columns::size::<4>(rows, LEVEL_COLUMNS)),
            Table::Const => Some(columns::size::<4>(rows, constant::COLUMNS)),
            Table::Part => Some(columns::size::<8>(rows, part::COLUMNS)),
            Table::Levels | Table::List => Some(lists::size(b, rows)),
            Table::ConstIndex | Table::CodeIndex => {
                Some(index::size(rows, table == Table::CodeIndex))
            }
        };
        // (how much of all its rows' the front says that this piece has: where an object lies goes by that)
        let begins = self.front.array(Array::Begins, table);
        let its = matches!(table, Table::Str | Table::Levels | Table::Value);
        let its = its.then(|| u32_at(begins, at.ordinal + 1) - u32_at(begins, at.ordinal));
        let its = its.map(|n| n as usize);
        let place = 2 * at.piece + 1;
        let made = self.make(place, size.ok_or_else(damaged)?, |to| match table {
            Table::Name => name_rows::work(b, at.first, rows, to),
            Table::Expr => Exprs::work(b, rows, to),
            Table::Value => Values::work(b, rows, &self.shapes, its?, to),
            Table::Str
            | Table::Nat
            | Table::MData
            | Table::Syntax
            | Table::Ilean
            | Table::IleanStr
            | Table::C
            | Table::Proof => texts::work(b, rows, its, to),
            Table::Level => columns::work::<4>(b, rows, LEVEL_COLUMNS, to),
            Table::Const => columns::work::<4>(b, rows, constant::COLUMNS, to),
            Table::Part => columns::work::<8>(b, rows, part::COLUMNS, to),
            Table::Levels | Table::List => lists::work(b, rows, its, to),
            Table::ConstIndex | Table::CodeIndex => {
                let first = u32_at(self.front.array(Array::Firsts, table), at.ordinal);
                index::work(b, first, rows, table == Table::CodeIndex, to)
            }
        });
        made.map_err(|not| because(not, damaged()))
    }

    /// [`Room::make`] at the place `place`. Who waits for another thread's says so, as in any other wait.
    fn make(
        &self,
        place: usize,
        len: usize,
        make: impl FnOnce(&mut [u8]) -> Option<usize>,
    ) -> Result<&[u8], Not> {
        let mut waits = slean_base::sync::Spinning::new();
        self.room.make(place, len, || waits.pause(), make)
    }

    // ----- Rows -----

    #[inline]
    pub(crate) fn name(&self, id: u32) -> Result<NameView, Error> {
        let (at, worked) = self.whole(Table::Name, id)?;
        let name = name_rows::row(worked, at.rows, at.place);
        let is_right = match name {
            NameView::Anonymous => id == NameId::ANONYMOUS.0,
            NameView::Str(p, _) | NameView::Num(p, _) => p.0 < id,
        };
        is_right.then_some(name).ok_or(Error::Ref {
            table: SectionKind::Name,
            id: id.into(),
            word: 0,
        })
    }

    /// Lean's `Name.hash` of name `id`, worked out from its parts: that of the prefix, then of what's behind it.
    pub(crate) fn name_hash(&self, id: u32) -> Result<u64, Error> {
        let at = self.at(Table::Name, id)?;
        if let Some(hash) = self.known_hash(at) {
            return Ok(hash);
        }
        // (one makes them all; who comes meanwhile works his own out, which takes less than to wait for that)
        if self.asked[at.ordinal].fetch_add(1, Relaxed) == ALONE
            && let Some(all) = self.make_hashes(at)
        {
            return Ok(u64_at(all, at.place));
        }
        // (that says which piece is damaged)
        self.hash_alone(id)
    }

    /// The hash of the name at `at`, if its piece has its hashes.
    #[inline]
    fn known_hash(&self, at: At) -> Option<u64> {
        let all = self.room.get(self.room_of_hashes(at))?;
        Some(u64_at(all, at.place))
    }

    /// The hashes of all names in the piece of `at`.
    fn make_hashes(&self, at: At) -> Option<&[u8]> {
        let made = self.make(self.room_of_hashes(at), 8 * at.rows, |to| {
            // (names that follow each other often have one prefix)
            let mut last = (NameId::ANONYMOUS.0, names::ANONYMOUS_HASH);
            for i in 0..at.rows {
                let name = self.name(at.first + i as u32).ok()?;
                if let NameView::Str(p, _) | NameView::Num(p, _) = name
                    && p.0 != last.0
                {
                    // (it's before this one: `Form::name`)
                    last = (
                        p.0,
                        match p.0.checked_sub(at.first) {
                            Some(before) => u64_at(to, before as usize),
                            None => self.hash_alone(p.0).ok()?,
                        },
                    );
                }
                let hash = self.hash_after(last.1, name).ok()?;
                to[8 * i..8 * i + 8].copy_from_slice(&hash.to_le_bytes());
            }
            Some(to.len())
        });
        made.ok()
    }

    /// The place of the hashes of the texts in the piece of `at`. (Before those of the names, which ask for them.)
    fn room_of_text_hashes(&self, at: At) -> usize {
        2 * (self.front.alone(Array::Pieces).len() / layout::PIECE_ROW) + at.ordinal
    }

    /// The place of the hashes of the names in the piece of `at`.
    fn room_of_hashes(&self, at: At) -> usize {
        self.room_of_text_hashes(at) + self.tables[Table::Str as usize].pieces()
    }

    /// Lean's `String.hash` of the text `id`. That of a long one is worked out once, with those of the others in its piece: all names of a file may end in one text, and each would go through it
    /// again.
    pub(crate) fn text_hash(&self, id: u32) -> Result<u64, Error> {
        let (at, b, worked) = self.row(Table::Str, id)?;
        let text = texts::row(b, worked, at.place);
        if text.len() <= LONG {
            return Ok(string_hash(text));
        }
        let made = self.make(self.room_of_text_hashes(at), 8 * at.rows, |to| {
            for (i, hash) in to.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                *hash = string_hash(texts::row(b, worked, i)).to_le_bytes();
            }
            Some(8 * at.rows)
        });
        // (where there's no room for them each goes through it)
        Ok(made.map_or_else(|_| string_hash(text), |all| u64_at(all, at.place)))
    }

    /// The hash of name `id`: from the last one of its prefixes that has one. Where that's more than [`MANY`] parts away they're counted. Once that's as many as the file has names,
    /// all pieces up to the name's get their hashes, the first one first: each then has those that it needs, and nobody goes through all these parts again. So a file costs some times as
    /// much as it has names, however many parts these have; and one long name no more than its own.
    fn hash_alone(&self, id: u32) -> Result<u64, Error> {
        let its = self.at(Table::Name, id)?;
        let (mut parts, mut at) = (Vec::new(), its);
        let mut hash = loop {
            if let Some(hash) = self.known_hash(at) {
                break hash;
            }
            let name = self.name(at.first + at.place as u32)?;
            let (NameView::Str(p, _) | NameView::Num(p, _)) = name else {
                break names::ANONYMOUS_HASH;
            };
            // fits: 64
            if parts.len() % MANY == MANY - 1
                && self.long.fetch_add(MANY as u32, Relaxed) >= self.rows(SectionKind::Name)
            {
                return self.hash_of_long(its);
            }
            parts.push(name);
            at = self.at(Table::Name, p.0)?;
        };
        for name in parts.into_iter().rev() {
            hash = self.hash_after(hash, name)?;
        }
        Ok(hash)
    }

    /// The hash of the name at `its`, with those of all names before it.
    #[cold]
    fn hash_of_long(&self, its: At) -> Result<u64, Error> {
        let rows = &self.tables[Table::Name as usize];
        // (those before `hashed` have theirs: so nobody goes through the pieces again for each name)
        for ordinal in self.hashed.load(Acquire) as usize..=its.ordinal {
            let at = rows.first_of(ordinal).ok_or(CUT)?;
            self.make_hashes(at).ok_or(Error::Piece {
                table: SectionKind::Name,
                id: at.first.into(),
            })?;
        }
        // fits: `ArrayRow::count`
        self.hashed.fetch_max(its.ordinal as u32 + 1, Release);
        self.known_hash(its).ok_or(CUT)
    }

    /// The hash of `name`, whose prefix has the hash `prefix`.
    fn hash_after(&self, prefix: u64, name: NameView) -> Result<u64, Error> {
        Ok(match name {
            NameView::Anonymous => names::ANONYMOUS_HASH,
            NameView::Str(_, s) => names::hash(prefix, names::Part::Num(self.text_hash(s.0)?)),
            NameView::Num(_, NameNumber::Small(n)) => names::hash(prefix, names::Part::Num(n)),
            NameView::Num(_, NameNumber::Big(_)) => {
                names::hash(prefix, names::Part::Num(names::BIG_NUMBER_HASH))
            }
        })
    }

    #[inline]
    pub(crate) fn expr<C: RowCheck<Error = Error>>(
        &self,
        id: u32,
        checks: &C,
    ) -> Result<ExprView, Error> {
        let (at, b, worked) = self.row(Table::Expr, id)?;
        Exprs { b, worked }.row(id, at.place, checks)
    }

    #[inline]
    #[allow(clippy::type_complexity)]
    pub(crate) fn value(&self, id: u32) -> Result<([u8; 2], References<'_>, &[u8]), Error> {
        let (at, b, worked) = self.row(Table::Value, id)?;
        let values = Values {
            b,
            worked,
            shapes: &self.shapes,
        };
        values.row(id, at.place).ok_or(Error::Shape {
            table: SectionKind::Value,
            id: id.into(),
        })
    }

    /// How many words of 8 bytes the objects of the values before value `id` have, which may be the one after the last.
    #[inline]
    pub(crate) fn value_begins(&self, id: u32) -> Result<usize, Error> {
        self.begins(Table::Value, id)
    }

    /// The value whose object has word `word` of those of all values, one behind the other, and how many words those before it have; `None` behind the last one.
    pub(crate) fn value_at(&self, word: usize) -> Result<Option<(u32, usize)>, Error> {
        let begins = self.front.array(Array::Begins, Table::Value);
        let begins = |i: usize| u32_at(begins, i) as usize;
        let table = &self.tables[Table::Value as usize];
        let pieces = table.pieces();
        if pieces == 0 || word >= begins(pieces) {
            return Ok(None);
        }
        let bad = |id: u32| Error::Shape {
            table: SectionKind::Value,
            id: id.into(),
        };
        // (a made-up file can say that some lie before the first one)
        let ordinal = partition(pieces, |i| begins(i) <= word).checked_sub(1);
        let ordinal = ordinal.ok_or_else(|| bad(0))?;
        let first = table.first_of(ordinal).ok_or_else(|| bad(0))?.first;
        let (at, b, worked) = self.row(Table::Value, first)?;
        let values = Values {
            b,
            worked,
            shapes: &self.shapes,
        };
        let from = begins(ordinal);
        let its = values.holding(word - from, at.rows);
        let (k, its) = its.ok_or_else(|| bad(first))?;
        // fits: a row of the piece
        Ok(Some((first + k as u32, from + its)))
    }

    /// The kinds of the values that the file has.
    pub(crate) fn value_kinds(&self) -> impl Iterator<Item = u8> {
        self.shapes.iter().map(|shape| shape.kind)
    }

    pub(crate) fn level(&self, id: u32) -> Result<LevelView, Error> {
        let (at, worked) = self.whole(Table::Level, id)?;
        let word = |column| u32_at(worked, at.place * LEVEL_COLUMNS + column);
        let bad = |word: u32| Error::Ref {
            table: SectionKind::Level,
            id: id.into(),
            word: word.into(),
        };
        let part = |v: u32| {
            id.checked_sub(v)
                .and_then(|x| x.checked_sub(1))
                .map(LevelId)
        };
        let part = |v: u32| part(v).ok_or_else(|| bad(v));
        Ok(
            match (
                u8::try_from(word(0)).map_err(|_| bad(word(0)))?,
                word(1),
                word(2),
            ) {
                (level::ZERO, 0, 0) => LevelView::Zero,
                (level::SUCC, l, 0) => LevelView::Succ(part(l)?),
                (level::MAX, a, b) => LevelView::Max(part(a)?, part(b)?),
                (level::IMAX, a, b) => LevelView::IMax(part(a)?, part(b)?),
                (level::PARAM, n, 0) => LevelView::Param(NameId(n)),
                (level::MVAR, n, 0) => LevelView::MVar(NameId(n)),
                _ => return Err(bad(word(0))),
            },
        )
    }

    /// The bytes of row `id` of a table of texts, or the numbers of list `id`, words of 4 bytes.
    #[inline]
    pub(crate) fn bytes_of(&self, of: SectionKind, id: u32) -> Result<&[u8], Error> {
        let table = table(of).ok_or(Error::Missing(of))?;
        let (at, b, worked) = self.row(table, id)?;
        Ok(match table {
            Table::Levels | Table::List => lists::numbers(worked, at.rows, at.place, at.place + 1),
            _ => texts::row(b, worked, at.place),
        })
    }

    pub(crate) fn list(&self, id: u32) -> Result<&[u8], Error> {
        self.bytes_of(SectionKind::List, id)
    }

    pub(crate) fn constant(&self, id: u32) -> Result<ConstRow, Error> {
        let (at, worked) = self.whole(Table::Const, id)?;
        let word = |column| u32_at(worked, at.place * constant::COLUMNS + column);
        let or_none = |v: u32| v.checked_sub(1).unwrap_or(NONE);
        let what = word(1);
        let (module, level) = self.module_of(id);
        Ok(ConstRow {
            name: word(0),
            kind: what as u8 & 7,
            flags: u8::try_from(what >> 3).map_err(|_| Error::Shape {
                table: SectionKind::Const,
                id: id.into(),
            })?,
            level,
            level_params: word(2),
            ty: word(3),
            value: or_none(word(4)),
            extra: or_none(word(5)),
            module,
        })
    }

    /// The name of the constant `id`.
    #[inline]
    pub(crate) fn name_of_constant(&self, id: u32) -> Result<u32, Error> {
        let (at, worked) = self.whole(Table::Const, id)?;
        Ok(u32_at(worked, at.place * constant::COLUMNS))
    }

    /// Which module has the constant `id`, and on which level.
    pub(crate) fn module_of(&self, id: u32) -> (u32, u8) {
        // (the last one whose constants begin no later: they follow each other)
        let begins = |i: usize| self.module_word(i as u32, module::CONSTS) <= id;
        let from = partition(self.modules() as usize, begins) as u32 - 1;
        let count = |level: usize| self.module_word(from, module::COUNTS + level);
        let of = id - self.module_word(from, module::CONSTS);
        let level = u8::from(of >= count(0)) + u8::from(of >= count(0) + count(1));
        (from, level)
    }

    /// The `i`-th number of the module `id`, which there is.
    fn module_word(&self, id: u32, i: usize) -> u32 {
        u32_at(
            self.front.alone(Array::Modules),
            id as usize * (module::ROW / 4) + i,
        )
    }

    pub(crate) fn module(&self, id: u32) -> Result<ModuleRow, Error> {
        if id >= self.modules() {
            return Err(Error::Row {
                table: SectionKind::Module,
                id: id.into(),
                len: self.modules().into(),
            });
        }
        let word = |i| self.module_word(id, i);
        let mut from = word(module::CONSTS);
        let consts = [0, 1, 2].map(|level| {
            let its = (from, from + word(module::COUNTS + level));
            from = its.1;
            its
        });
        Ok(ModuleRow {
            name: word(module::NAME),
            is_module: word(module::FLAGS) & module::IS_MODULE != 0,
            imports: word(module::IMPORTS),
            consts,
            extra_const_names: word(module::EXTRA),
            entries: [0, 1, 2].map(|level| word(module::ENTRIES + level)),
            ir: [0, 1].map(|level| word(module::CODE + level)),
            package: word(module::PACKAGE),
        })
    }

    /// Whether the row of the module `id`, which there is, says nothing where nobody says anything ([`module::NOTHING`]).
    pub(crate) fn says_no_more(&self, id: u32) -> bool {
        self.module_word(id, module::NOTHING) == 0
    }

    /// How many constants the module `id`, which there is, has on each of its three levels.
    pub(crate) fn counts(&self, id: u32) -> [u32; 3] {
        [0, 1, 2].map(|level| self.module_word(id, module::COUNTS + level))
    }

    /// The module that the function `n` is of ([`module::FUNCTIONS`]).
    pub(crate) fn module_of_function(&self, n: u32) -> Result<u32, Error> {
        let begins = |i: usize| self.module_word(i as u32, module::FUNCTIONS) <= n;
        let of = partition(self.modules() as usize, begins).checked_sub(1);
        let of = of
            .filter(|_| n < self.rows(SectionKind::IrIndex))
            .ok_or(Error::Row {
                table: SectionKind::IrIndex,
                id: n.into(),
                len: self.rows(SectionKind::IrIndex).into(),
            })?;
        Ok(of as u32)
    }

    /// Where the function `n` is: its module, and its place among that one's functions.
    pub(crate) fn function(&self, n: u32) -> Result<(u32, usize), Error> {
        let of = self.module_of_function(n)?;
        let place = n - self.module_word(of, module::FUNCTIONS);
        Ok((of, place as usize))
    }

    /// The value that is the array of the functions of the module `id`: what `find` says, given the entries of the module's code, asked for once.
    pub(crate) fn functions_of(
        &self,
        id: u32,
        find: impl FnOnce(u32) -> Result<u32, Error>,
    ) -> Result<u32, Error> {
        let known = &self.functions[id as usize];
        match known.load(Relaxed) {
            0 => {
                let code = match self.module_word(id, module::FLAGS) & module::IS_MODULE != 0 {
                    true => module::CODE + 1,
                    false => module::ENTRIES,
                };
                let its = find(self.module_word(id, code))?;
                known.store(its.wrapping_add(1), Relaxed);
                Ok(its)
            }
            known => Ok(known - 1),
        }
    }

    /// The names that two modules of the file have each a constant or a function of, in order.
    pub(crate) fn names_of_two(&self) -> impl Iterator<Item = u32> + '_ {
        let all = self.front.alone(Array::OfTwo);
        (0..all.len() / 4).map(|i| u32_at(all, i))
    }

    /// The numbers of the functions of the module `id`, which there is.
    pub(crate) fn numbers_of_functions(&self, id: u32) -> std::ops::Range<u32> {
        let from = |id: u32| match id < self.modules() {
            true => self.module_word(id, module::FUNCTIONS),
            false => self.rows(SectionKind::IrIndex),
        };
        from(id)..from(id + 1)
    }

    /// Whether the functions of the module `id` are what its `extraConstNames` name ([`module::OTHER_NAMES`]).
    pub(crate) fn goes_by_functions(&self, id: u32) -> bool {
        self.module_word(id, module::FLAGS) & module::OTHER_NAMES == 0
    }

    /// Whether the module `id` has functions that Lean's search by halves may not find ([`module::OUT_OF_ORDER`]).
    pub(crate) fn is_out_of_order(&self, id: u32) -> bool {
        self.module_word(id, module::FLAGS) & module::OUT_OF_ORDER != 0
    }

    /// Whether the file has the module `id`, and its `.ilean`.
    pub(crate) fn has_ilean(&self, id: u32) -> bool {
        id < self.modules() && self.module_word(id, module::FLAGS) & module::HAS_ILEAN != 0
    }

    /// The `.ilean` of the module `id`, as [`crate::ilean`] has it: its form, and its bytes.
    pub(crate) fn ilean(&self, id: u32) -> Option<(u8, &[u8])> {
        let (form, its) = self.text(Table::Ilean, id).ok()?.split_first()?;
        Some((*form, its))
    }

    /// The string `i` of the `.ilean`s' trees.
    pub(crate) fn ilean_string(&self, i: usize) -> Option<&str> {
        let b = self.text(Table::IleanStr, u32::try_from(i).ok()?).ok()?;
        std::str::from_utf8(b).ok()
    }

    /// Row `id` of `table`, one of rows of bytes.
    fn text(&self, table: Table, id: u32) -> Result<&[u8], Error> {
        let (at, b, worked) = self.row(table, id)?;
        Ok(texts::row(b, worked, at.place))
    }

    /// What stands for each of a module's official files, which is a file of its own ([`Array::PartSums`]): its level, and the first 8 bytes of that.
    pub(crate) fn part_sums(&self) -> Vec<(u32, u64)> {
        let rows = self
            .front
            .alone(Array::PartSums)
            .chunks_exact(layout::PART_SUM_ROW);
        rows.map(|b| (u32_at(b, 0), u64_at(&b[8..], 0))).collect()
    }

    /// Whether what it says there is what comes of the pieces, and each of these is what the front says.
    pub(crate) fn part_sums_are_right(&self) -> bool {
        let mut rows = self
            .front
            .alone(Array::PartSums)
            .chunks_exact(layout::PART_SUM_ROW);
        let array = |what: Array, table: Table| self.front.array(what, table);
        let Ok(parts) = self.parts() else {
            return false;
        };
        let is_right = |b: &[u8]| {
            let place = module::SHOWN
                .iter()
                .position(|level| u32::from(*level) == u32_at(b, 0));
            let place = place.map(|place| (place, u32_at(b, 1)));
            place.is_some_and(|place| super::sums::sum(array, &parts, place) == b[8..24])
        };
        rows.all(is_right) && self.is_whole()
    }

    /// The checksum of the piece that has row `id` of `of`.
    pub(crate) fn sum_of(&self, of: SectionKind, id: u32) -> Result<[u8; 16], Error> {
        let table = table(of).ok_or(Error::Missing(of))?;
        let at = self.at(table, id)?;
        let rows = self.front.alone(Array::Pieces);
        Ok(piece(&rows[at.piece * layout::PIECE_ROW..(at.piece + 1) * layout::PIECE_ROW]).sum)
    }

    /// Of each of the modules' official files its module, its level, and whether it's of the module system.
    pub(crate) fn part_heads(&self) -> impl Iterator<Item = Result<(u32, u8, bool), Error>> + '_ {
        (0..self.rows(SectionKind::Parts)).map(|id| {
            let (at, worked) = self.whole(Table::Part, id)?;
            let wide = |column| u64_at(worked, at.place * part::COLUMNS + column);
            let (module, level) = (u32::try_from(wide(0)).ok(), u8::try_from(wide(1)).ok());
            let head = module
                .zip(level)
                .map(|(module, level)| (module, level, wide(2) >> 16 & 1 != 0));
            head.ok_or(Error::Shape {
                table: SectionKind::Parts,
                id: id.into(),
            })
        })
    }

    /// The heads of the modules' official files, which say what the modules' rows do ([`part`]).
    pub(crate) fn parts(&self) -> Result<Vec<PartInfo>, Error> {
        let makers = self.makers()?;
        let part = |id: u32| {
            let (at, worked) = self.whole(Table::Part, id)?;
            let bad = || Error::Shape {
                table: SectionKind::Parts,
                id: id.into(),
            };
            let wide = |column| u64_at(worked, at.place * part::COLUMNS + column);
            let word = |column| u32::try_from(wide(column)).map_err(|_| bad());
            let (how, maker) = (word(2)?, makers.get(word(3)? as usize).ok_or_else(bad)?);
            let (module, level) = (word(0)?, word(1)?);
            let row = self.module(module)?;
            let end = row.consts[2].1;
            let (consts, entries) = match level {
                0..=2 => (row.consts[level as usize], row.entries[level as usize]),
                3 | 4 => ((end, end), row.ir[level as usize - 3]),
                _ => return Err(bad()),
            };
            let base_addr = wide(4);
            if !part::is_an_address(base_addr) {
                return Err(bad());
            }
            Ok(PartInfo {
                level: level as u8,
                version: how as u8,
                flags: (how >> 8) as u8,
                base_addr,
                lean_version: maker.0.clone(),
                githash: maker.1.clone(),
                is_module: how >> 16 & 1 != 0,
                imports: word(5)?,
                entries,
                extra: word(6)?,
                consts,
                module,
            })
        };
        let parts = (0..self.rows(SectionKind::Parts)).map(part);
        let parts: Vec<PartInfo> = parts.collect::<Result<_, _>>()?;
        self.is_said_once(&parts)?;
        Ok(parts)
    }

    /// An error unless the modules' rows say what their official files `parts` do: an import goes by the rows alone, and who checks a module by these.
    fn is_said_once(&self, parts: &[PartInfo]) -> Result<(), Error> {
        let bad = |m: u32, why| Err(Error::Header(format!("module row {m}: {why}")));
        // Of each module its first official file's place among `parts`, and which ones it has.
        let mut its = vec![(None, [false; 5]); self.modules() as usize];
        for (i, p) in parts.iter().enumerate() {
            let (first, has) = &mut its[p.module as usize];
            first.get_or_insert(i);
            has[usize::from(p.level)] = true;
        }
        for (m, (first, has)) in (0..).zip(its) {
            let row = self.module(m)?;
            let Some(first) = first.map(|i: usize| &parts[i]) else {
                return bad(m, "it has no official file");
            };
            let says = (row.imports, row.extra_const_names, row.is_module);
            if says != (first.imports, first.extra, first.is_module) {
                return bad(m, "its first official file says otherwise");
            }
            let data = (0..3).map(|l| row.consts[l].0 < row.consts[l].1 || row.entries[l] != NONE);
            let code = row.ir.map(|entries| entries != NONE);
            if data.chain(code).zip(has).any(|(says, has)| says && !has) {
                return bad(m, "it says what no official file of it does");
            }
        }
        Ok(())
    }

    /// What made the modules: of each its version of Lean and that one's commit. An official file has room for 32 and for 40 bytes of these.
    fn makers(&self) -> Result<Vec<(String, String)>, Error> {
        let (at, n) = self.front.arrays[Array::Makers as usize][0];
        let mut b = self.front.bytes.get(at..).ok_or(CUT)?;
        let mut text = |most: usize| {
            let (n, rest) = b.split_at_checked(4)?;
            let n = Some(u32_at(n, 0) as usize).filter(|&n| n <= most)?;
            let (text, rest) = rest.split_at_checked(n)?;
            b = rest;
            String::from_utf8(text.to_vec()).ok()
        };
        let mut pair = || text(32).zip(text(40));
        (0..n).map(|_| pair().ok_or(CUT)).collect()
    }

    // ----- Whole tables -----

    pub(crate) fn may_have_big_numbers(&self) -> bool {
        self.flags & layout::HAS_BIG_NUMBERS != 0
    }

    /// How many bytes the strings before string `id` have, which may be the one after the last.
    pub(crate) fn text_begins(&self, id: u32) -> Result<usize, Error> {
        self.begins(Table::Str, id)
    }

    /// How many levels the lists before list `id` have, which may be the one after the last.
    pub(crate) fn level_list_begins(&self, id: u32) -> Result<usize, Error> {
        self.begins(Table::Levels, id)
    }

    fn begins(&self, table: Table, id: u32) -> Result<usize, Error> {
        let begins = self.front.array(Array::Begins, table);
        if id == self.tables[table as usize].n {
            let all = begins.chunks_exact(4).last();
            return Ok(all.map_or(0, |b| u32_at(b, 0) as usize));
        }
        let at = self.at(table, id)?;
        let before = u32_at(begins, at.ordinal) as usize;
        if at.place == 0 {
            return Ok(before);
        }
        let (_, b, worked) = self.row(table, id)?;
        Ok(before
            + match table {
                Table::Levels => lists::begins(worked, at.place),
                Table::Value => {
                    let values = Values {
                        b,
                        worked,
                        shapes: &self.shapes,
                    };
                    values.begins(at.place).ok_or(Error::Shape {
                        table: SectionKind::Value,
                        id: id.into(),
                    })?
                }
                _ => texts::begins(worked, at.place),
            })
    }

    /// The `k`-th level of all lists, which there is.
    pub(crate) fn listed_level(&self, k: usize) -> Result<u32, Error> {
        let table = Table::Levels;
        let begins = self.front.array(Array::Begins, table);
        let from = partition(begins.len() / 4, |i| u32_at(begins, i) as usize <= k);
        let from = from.checked_sub(1).ok_or(Error::Truncated("level lists"))?;
        let at = self.tables[table as usize].first_of(from);
        let at = at.ok_or(Error::Truncated("level lists"))?;
        let (at, worked) = self.whole(table, at.first)?;
        let numbers = lists::numbers(worked, at.rows, 0, at.rows);
        let word = numbers.get(4 * (k - u32_at(begins, from) as usize)..);
        word.filter(|b| b.len() >= 4)
            .map(|b| u32_at(b, 0))
            .ok_or(Error::Truncated("level lists"))
    }

    // ----- By name -----

    /// The modules whose name has the hash `hash`, or one with the same upper half.
    pub(crate) fn modules_of(&self, hash: u64) -> impl Iterator<Item = u32> + '_ {
        with(self.front.alone(Array::ModulesByName), hash)
    }

    /// The modules whose names' hashes have an upper half that another's has, by these.
    pub(crate) fn alike(&self) -> impl Iterator<Item = u32> + '_ {
        let all = self.front.alone(Array::ModulesByName);
        let hash = |i: usize| (i < all.len() / 8).then(|| u32_at(all, 2 * i));
        let is_alike = move |i: &usize| {
            i.checked_sub(1).is_some_and(|k| hash(k) == hash(*i)) || hash(i + 1) == hash(*i)
        };
        (0..all.len() / 8)
            .filter(is_alike)
            .map(|i| u32_at(all, 2 * i + 1))
    }

    /// The rows of an index whose hashes' upper halves are among `hashes`, in their order.
    pub(crate) fn hashed(
        &self,
        of: SectionKind,
        hashes: std::ops::RangeInclusive<u32>,
    ) -> impl Iterator<Item = Result<Found, Error>> + '_ {
        let table = table(of).expect("an index");
        let firsts = self.front.array(Array::Firsts, table);
        let (from, to) = (*hashes.start(), *hashes.end());
        let n = firsts.len() / 4;
        let begins = partition(n, |i| u32_at(firsts, i) < from).saturating_sub(1);
        let ends = partition(n, |i| u32_at(firsts, i) <= to);
        (begins..ends).flat_map(move |ordinal| {
            let (rows, damaged) = match self.index_rows(table, ordinal) {
                Ok(rows) => (rows, None),
                Err(e) => (index::Rows::default(), Some(Err(e))),
            };
            let its = (rows.first(from)..rows.len()).map(move |i| rows.get(i));
            its.take_while(move |its| its.hash <= to)
                .map(Ok)
                .chain(damaged)
        })
    }

    /// The upper halves of the hashes of all names that have a constant or a function here, in order, each once.
    pub(crate) fn halves(&self) -> Result<Vec<u32>, Error> {
        let of = |kind| self.hashed(kind, 0..=u32::MAX).map(|its| Ok(its?.hash));
        let all = of(SectionKind::Index).chain(of(SectionKind::IrIndex));
        let mut all = all.collect::<Result<Vec<u32>, Error>>()?;
        all.sort_unstable();
        all.dedup();
        Ok(all)
    }

    /// The rows of an index whose hash is `hash`, or one with the same upper half: constants, or functions ([`Form::function`]).
    #[inline]
    pub(crate) fn found(
        &self,
        of: SectionKind,
        hash: u64,
    ) -> Result<impl Iterator<Item = Found> + '_, Error> {
        let table = table(of).ok_or(Error::Missing(of))?;
        let half = (hash >> 32) as u32;
        let firsts = self.front.array(Array::Firsts, table);
        let n = firsts.len() / 4;
        // (one that begins with it may have more of it at its predecessor's end)
        let near = index::near(half, 0, 1 << 32, n);
        let to = partition_near(n, near, |i| u32_at(firsts, i) <= half);
        let from = partition_near(n, to, |i| u32_at(firsts, i) < half).saturating_sub(1);
        let mut all = [index::Rows::default(); 2];
        let mut more = Vec::new();
        for (k, ordinal) in (from..to).enumerate() {
            let rows = self.index_rows(table, ordinal)?;
            match all.get_mut(k) {
                Some(slot) => *slot = rows,
                None => more.push(rows),
            }
        }
        Ok(all
            .into_iter()
            .chain(more)
            .flat_map(move |rows| rows.with(half)))
    }

    /// How many pieces `table` has.
    pub(super) fn pieces_of(&self, table: Table) -> usize {
        self.tables[table as usize].pieces()
    }

    /// The rows of the `ordinal`-th piece of an index.
    #[inline]
    pub(super) fn index_rows(
        &self,
        table: Table,
        ordinal: usize,
    ) -> Result<index::Rows<'_>, Error> {
        let first = self.tables[table as usize].first_of(ordinal).ok_or(CUT)?;
        let (at, worked) = self.whole(table, first.first)?;
        Ok(index::Rows::of(worked, at.rows))
    }
}

/// How many levels' columns there are.
const LEVEL_COLUMNS: usize = 3;

/// The first of `n` for which `is` doesn't hold: it holds for all before that one.
pub(super) fn partition(n: usize, is: impl Fn(usize) -> bool) -> usize {
    let (mut from, mut to) = (0, n);
    while from < to {
        let mid = from + (to - from) / 2;
        match is(mid) {
            true => from = mid + 1,
            false => to = mid,
        }
    }
    from
}

/// [`partition`], where that's likely near `near`: looked for from there on in steps that double.
#[inline]
pub(super) fn partition_near(n: usize, near: usize, is: impl Fn(usize) -> bool) -> usize {
    let (mut from, mut to) = (0, n);
    let mut step = 1;
    let mut at = near.min(n);
    if at < n && is(at) {
        from = at + 1;
        while from < n {
            at = (from - 1 + step).min(n - 1);
            if !is(at) {
                to = at;
                break;
            }
            from = at + 1;
            step *= 2;
        }
    } else {
        to = at;
        while to > 0 {
            at = to.saturating_sub(step);
            if is(at) {
                from = at + 1;
                break;
            }
            to = at;
            step *= 2;
        }
    }
    from + partition(to - from, |i| is(from + i))
}

/// The numbers of those of `rows`, pairs of a hash's upper half and a number, that have the hash `hash`.
fn with(rows: &[u8], hash: u64) -> impl Iterator<Item = u32> + '_ {
    let half = (hash >> 32) as u32;
    let n = rows.len() / 8;
    let first = partition(n, |i| u32_at(rows, 2 * i) < half);
    let its = (first..n).take_while(move |&i| u32_at(rows, 2 * i) == half);
    its.map(move |i| u32_at(rows, 2 * i + 1))
}

#[cfg(test)]
mod own {
    use super::*;

    /// spec 017 FR51: a name with many parts costs whoever asks for its hash no more than these parts: no other name's hash is made for it. But where they're gone through as often as the
    /// file has names, all get theirs, and nobody goes through them again. (Dec 29, 2026: the first name with more than 64 parts made the hashes of all of Lean's library, 130 ms, while all
    /// others waited; the longest one there has 172.)
    #[test]
    fn a_long_name_makes_no_other_s_hashes() {
        use crate::merge::tests::{VALUES, module};
        use names::Part;
        const DEEP: usize = 172;
        let pack = module(&["a"; DEEP]);
        let form = pack.form();
        let of: Vec<u32> = (0..VALUES)
            .map(|c| form.constant(c).unwrap().name)
            .collect();
        assert_eq!(form.rows(SectionKind::Name) as usize, 1 + DEEP + of.len());
        let above = (0..DEEP).fold(names::ANONYMOUS_HASH, |above, _| {
            names::hash(above, Part::Str("a"))
        });
        let hash = |c: usize| Ok(names::hash(above, Part::Str(&format!("c{c}"))));
        let are_made = || {
            form.known_hash(form.at(Table::Name, of[0]).unwrap())
                .is_some()
        };
        // (of the 173 parts of each twice 64 are counted, and there are 473 names: the fifth finds 512 there)
        let mut first = 0;
        while !are_made() {
            assert_eq!(form.name_hash(of[first]), hash(first), "{first}");
            first += 1;
        }
        assert_eq!(first, 5);
        for (c, name) in of.iter().enumerate() {
            assert_eq!(form.name_hash(*name), hash(c), "{c}");
        }
    }

    /// spec 017 FR83, DEC-15: a thread that looks at a module's own file before another one holds it, and reads just after, when a build has put another file at the path, gets what was
    /// held. (Else a piece's checksum is another one, and the piece is damaged for everybody from then on.)
    #[test]
    fn what_is_held_meanwhile_is_read_of_there() {
        let d = std::env::temp_dir().join(format!("slean-own-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let path = d.join("M.slean");
        std::fs::write(&path, b"head, the first file").unwrap();
        let own = Own::new(&path, Arc::new(slean_olean::file::open(&path).unwrap()));
        let read = |from: u64, len: usize| {
            let mut to = vec![0; len];
            own.read_of_the_file(&mut to, from).map(|()| to).ok()
        };
        assert_eq!(read(6, 3).as_deref(), Some(&b"the"[..]));
        own.hold(6, 14).unwrap();
        std::fs::write(d.join("new"), b"head, another file!!").unwrap();
        std::fs::rename(d.join("new"), &path).unwrap();
        assert_eq!(read(6, 9).as_deref(), Some(&b"the first"[..]));
        // (what isn't held is read of what's there)
        assert_eq!(read(0, 9).as_deref(), Some(&b"head, ano"[..]));
        std::fs::remove_dir_all(d).unwrap();
    }
}
