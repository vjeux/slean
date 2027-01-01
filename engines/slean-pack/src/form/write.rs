//! slean's file, written (spec 017 DEC-15): rows ([`super::source`]) cut into pieces, each packed by itself, and the front that says where they are.
//! [`super::layout`] says what each byte means.

use super::layout::*;
use super::lz4_pack;
use super::order;
use super::source::{Renumbered, Rows};
use crate::adapter::PartInfo;
use crate::format::{NONE, Profile, Ref, SectionKind, value_kind};
use crate::raw::Error;
use crate::tables::number;
use crate::terms::{encode_mdata, encode_syntax};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_term::{ExprView, LevelView, NameNumber, NameView, NatValue};

/// How many rows a piece has, as a power of two: fewer where rows are asked for here and there, more where they're read from end to end.
fn shift(table: Table, from_end_to_end: bool) -> u8 {
    match table {
        Table::Expr | Table::Value => 11 + 2 * u8::from(from_end_to_end),
        Table::Name => 11,
        Table::Const | Table::ConstIndex | Table::CodeIndex => 10,
        Table::Str | Table::Nat | Table::MData | Table::Syntax => 10,
        Table::Level | Table::Levels | Table::List | Table::Part => 10,
        Table::Ilean => 2,
        Table::IleanStr | Table::C | Table::Proof => 10,
    }
}

/// The far numbers of a piece as they're gathered.
#[derive(Default)]
struct Far(Vec<u64>);

impl Far {
    fn done(&mut self) {
        self.0.sort_unstable();
        self.0.dedup();
    }
    fn put(&self, b: &mut Vec<u8>, lengths: [u8; 4]) {
        put_number(b, self.0.len() as u64);
        self.put_all(b, lengths);
    }
    fn put_all(&self, b: &mut Vec<u8>, lengths: [u8; 4]) {
        let at = b.len();
        b.resize(at + self.0.len().div_ceil(4), 0);
        let mut last = None;
        for (i, v) in self.0.iter().enumerate() {
            let more = last.map_or(*v, |last| v - last - 1);
            last = Some(*v);
            let fits = |n: &u8| *n == 8 || more >> (8 * n) == 0;
            let how = lengths
                .iter()
                .position(fits)
                .expect("a number of 32 bits, or a list with longer ones");
            b[at + i / 4] |= (how as u8) << (2 * (i % 4));
            b.extend_from_slice(&more.to_le_bytes()[..usize::from(lengths[how])]);
        }
    }
    fn place(&self, v: u64) -> usize {
        self.0
            .binary_search(&v)
            .expect("a number that was gathered")
    }
    fn put_place(&self, b: &mut Vec<u8>, v: u64) {
        let place = self.place(v).to_le_bytes();
        b.extend_from_slice(&place[..far::width(self.0.len())]);
    }
}

/// A number of a row: as it's said in the row, or a far one.
#[derive(Clone, Copy)]
enum Said {
    Here(u16),
    Far(u64),
}

impl Said {
    /// `v` itself, where it fits.
    fn plain(v: u64) -> Said {
        u16::try_from(v).map_or(Said::Far(v), Said::Here)
    }
    /// How many rows `part` is before `row`, less one, where that fits.
    fn before(row: u32, part: u32) -> Said {
        u16::try_from(row - part - 1).map_or(Said::Far(part.into()), Said::Here)
    }
    fn class(self) -> u8 {
        match self {
            Said::Here(0) => class::ZERO,
            Said::Here(..=0xFF) => class::ONE,
            Said::Here(_) => class::TWO,
            Said::Far(_) => class::FAR,
        }
    }
    fn put(self, far: &Far, b: &mut Vec<u8>) {
        match self {
            Said::Here(0) => {}
            Said::Here(v @ ..=0xFF) => b.push(v as u8),
            Said::Here(v) => b.extend_from_slice(&v.to_le_bytes()),
            Said::Far(v) => far.put_place(b, v),
        }
    }
    fn gather(self, far: &mut Far) {
        if let Said::Far(v) = self {
            far.0.push(v);
        }
    }
}

/// What a file has beside its rows: of each module its `.ilean` ([`Table::Ilean`]), and the strings of all of these; of a module's own its C, and the proofs that
/// its run keeps.
#[derive(Default)]
pub(crate) struct Beside {
    pub ileans: Vec<Vec<u8>>,
    pub ilean_strings: Vec<Vec<u8>>,
    pub c: Vec<Vec<u8>>,
    pub proofs: Vec<Vec<u8>>,
}

impl Beside {
    /// What a module's own file has beside its official files: `extra`.
    pub fn of(extra: &[crate::write::Section]) -> Beside {
        use crate::write::Section;
        let mut beside = Beside::default();
        for section in extra {
            match section {
                Section::Ilean(json) => {
                    let mut its = crate::ilean::Gathered::default();
                    its.add(json);
                    (beside.ileans, beside.ilean_strings) = its.finished();
                }
                Section::CText(c) => beside.c.push(c.clone()),
                Section::Proofs(proofs) => {
                    let proofs = proofs.iter().map(|(key, blob)| [&key[..], blob].concat());
                    beside.proofs = proofs.collect();
                }
            }
        }
        beside
    }
}

/// What a file is made from.
struct Source<'a, R> {
    rows: &'a R,
    /// The values' shapes, by what they are.
    shapes: FxHashMap<value::ShapeRow, u32>,
    /// The slean and the Lean that made the parts.
    makers: Vec<(String, String)>,
    /// The rows of the indexes: a hash, and the row.
    consts: Vec<(u32, u32)>,
    codes: Vec<(u32, u32)>,
    /// Each module's first function's number.
    functions: Vec<u32>,
    /// Each function's name's number.
    names_of_functions: Vec<u32>,
    /// The names that two modules have.
    of_two: Vec<u32>,
    /// The modules whose `extraConstNames` don't name their functions ([`module::OTHER_NAMES`]).
    with_other_names: FxHashSet<u32>,
    beside: Beside,
    /// How many words of 8 bytes the objects of the values before each one have, and those of all.
    objects: Vec<u32>,
}

impl<R: Rows> Source<'_, R> {
    /// How many rows `table` has in the file: no more than 32 bits say, which [`of_rows`] sees to.
    fn count(&self, table: Table) -> u32 {
        self.length(table) as u32
    }

    fn length(&self, table: Table) -> usize {
        match table {
            Table::ConstIndex => self.consts.len(),
            Table::CodeIndex => self.codes.len(),
            Table::Ilean => self.beside.ileans.len(),
            Table::IleanStr => self.beside.ilean_strings.len(),
            Table::C => self.beside.c.len(),
            Table::Proof => self.beside.proofs.len(),
            _ => self.rows.count(table) as usize,
        }
    }

    /// The bytes of the rows from `from` to `to` of `table`.
    fn piece(&self, table: Table, from: u32, to: u32) -> Result<Vec<u8>, Error> {
        let (rows, beside) = (self.rows, &self.beside);
        let of = |all: &[Vec<u8>]| bytes_rows(from, to, |r| Ok(all[r as usize].clone()));
        match table {
            Table::Name => self.names(from, to),
            Table::Expr => self.exprs(from, to),
            Table::Value => self.values(from, to),
            Table::Str => bytes_rows(from, to, |r| Ok(rows.str(r)?.as_bytes().to_vec())),
            Table::Nat => bytes_rows(from, to, |r| rows.nat(r)),
            Table::MData => bytes_rows(from, to, |r| Ok(encode_mdata(&rows.mdata(r)?))),
            Table::Syntax => bytes_rows(from, to, |r| Ok(encode_syntax(&rows.syntax(r)?))),
            Table::Ilean => of(&beside.ileans),
            Table::IleanStr => of(&beside.ilean_strings),
            Table::C => of(&beside.c),
            Table::Proof => of(&beside.proofs),
            Table::Level => columns(from, to, |r| self.level(r)),
            Table::Levels => lists_rows(from, to, |r| rows.levels(r)),
            Table::List => lists_rows(from, to, |r| rows.list(r)),
            Table::Const => columns(from, to, |r| self.constant(r)),
            Table::Part => columns(from, to, |r| self.part(r)),
            Table::ConstIndex => Ok(index_rows(&self.consts, from, to)),
            Table::CodeIndex => {
                let mut b = index_rows(&self.codes, from, to);
                for (_, n) in &self.codes[from as usize..to as usize] {
                    put_number(&mut b, self.names_of_functions[*n as usize].into());
                }
                Ok(b)
            }
        }
    }

    fn names(&self, from: u32, to: u32) -> Result<Vec<u8>, Error> {
        let mut far = Far::default();
        let mut said = Vec::with_capacity((to - from) as usize);
        let (mut prefix_before, mut next_string) = (0, 0);
        for r in from..to {
            let (what, prefix, string, number) = match self.rows.name(r)? {
                NameView::Anonymous => {
                    said.push((name::ANONYMOUS, Said::Here(0), Said::Here(0)));
                    continue;
                }
                NameView::Str(p, s) => (name::STR, p, Some(s), 0),
                NameView::Num(p, NameNumber::Small(n)) => (name::NUM, p, None, n),
                NameView::Num(p, NameNumber::Big(s)) => (name::BIG_NUM, p, Some(s), 0),
            };
            // (0 says something else in both: string 0 is a far number)
            let prefix = prefix.0;
            let first = match r - prefix {
                _ if prefix == prefix_before => Said::Here(0),
                back @ 1..=0xFFFF => Said::Here(back as u16),
                _ => Said::Far(prefix.into()),
            };
            prefix_before = prefix;
            let second = match string.map(|s| s.0) {
                None => Said::plain(number),
                Some(s) => match (std::mem::replace(&mut next_string, s + 1), s) {
                    (next, s) if next == s => Said::Here(0),
                    (_, 1..=0xFFFF) => Said::Here(s as u16),
                    _ => Said::Far(s.into()),
                },
            };
            first.gather(&mut far);
            second.gather(&mut far);
            said.push((what, first, second));
        }
        far.done();
        let mut b = Vec::with_capacity(4 * said.len());
        far.put(&mut b, far::LONG);
        b.extend(
            said.iter()
                .map(|(what, first, second)| what | first.class() << 2 | second.class() << 4),
        );
        for (_, first, second) in &said {
            first.put(&far, &mut b);
            second.put(&far, &mut b);
        }
        Ok(b)
    }

    fn exprs(&self, from: u32, to: u32) -> Result<Vec<u8>, Error> {
        struct Row {
            what: u8,
            which: u8,
            first: Said,
            second: Said,
            more: [Option<u64>; 2],
        }
        let mut far = Far::default();
        let mut said = Vec::with_capacity((to - from) as usize);
        let named = |n: slean_term::NameId| u64::from(n.0 | expr::NAME);
        for r in from..to {
            let term = |x: slean_term::ExprId| Said::before(r, x.0);
            let none = Said::Here(0);
            let other = |which, v: u64| Row {
                what: expr::OTHER,
                which,
                first: Said::plain(v),
                second: none,
                more: [None; 2],
            };
            let row = |what, first, second, more| Row {
                what,
                which: 0,
                first,
                second,
                more,
            };
            let row = match self.rows.expr(r)? {
                ExprView::App(f, a) => row(expr::APP, term(f), term(a), [None; 2]),
                ExprView::Lam(x, t, b, bi) => row(
                    expr::LAM + bi as u8,
                    term(t),
                    term(b),
                    [Some(named(x)), None],
                ),
                ExprView::Pi(x, t, b, bi) => row(
                    expr::PI + bi as u8,
                    term(t),
                    term(b),
                    [Some(named(x)), None],
                ),
                ExprView::Let(x, t, v, b, have) => {
                    let what = if have { expr::HAVE } else { expr::LET };
                    row(what, term(t), term(v), [Some(named(x)), Some(b.0.into())])
                }
                ExprView::Const(c, ls) => row(
                    expr::CONST,
                    Said::Far(named(c)),
                    Said::plain(ls.0.into()),
                    [None; 2],
                ),
                ExprView::Proj(st, k, x) => row(
                    expr::PROJ,
                    Said::plain(k.into()),
                    term(x),
                    [Some(named(st)), None],
                ),
                ExprView::MData(d, x) => {
                    row(expr::MDATA, Said::plain(d.0.into()), term(x), [None; 2])
                }
                ExprView::BVar(k) => other(expr::BVAR, k.into()),
                ExprView::Sort(l) => other(expr::SORT, l.0.into()),
                ExprView::Nat(NatValue::Small(n)) => Row {
                    first: Said::plain(n & 0xFFFF_FFFF),
                    second: Said::plain(n >> 32),
                    ..other(expr::NAT, 0)
                },
                ExprView::Nat(NatValue::Big(n)) => other(expr::BIG_NAT, n.0.into()),
                ExprView::Str(s) => other(expr::STR, s.0.into()),
                ExprView::FVar(f) => other(expr::FVAR, f.0.into()),
                ExprView::MVar(x) => other(expr::MVAR, x.0.into()),
            };
            row.first.gather(&mut far);
            row.second.gather(&mut far);
            far.0.extend(row.more.into_iter().flatten());
            said.push(row);
        }
        far.done();
        let mut b = Vec::with_capacity(6 * said.len());
        far.put(&mut b, far::SHORT);
        b.extend(
            said.iter()
                .map(|r| r.what << 4 | r.first.class() << 2 | r.second.class()),
        );
        for r in &said {
            if r.what == expr::OTHER {
                b.push(r.which);
            }
            r.first.put(&far, &mut b);
            r.second.put(&far, &mut b);
            for v in r.more.into_iter().flatten() {
                far.put_place(&mut b, v);
            }
        }
        Ok(b)
    }

    fn values(&self, from: u32, to: u32) -> Result<Vec<u8>, Error> {
        let mut far: [Far; 8] = std::array::from_fn(|_| Far::default());
        let (mut shapes, mut counts) = (Vec::new(), Vec::new());
        let (mut kinds, mut scalars) = (Vec::new(), Vec::new());
        // (a reference's kind, its number, and whether it's a far one)
        let mut refs: Vec<(u8, u64, bool)> = Vec::new();
        let mut its = Vec::new();
        for r in from..to {
            its.clear();
            let (kind, tag, own) = self.rows.value(r, &mut its)?;
            let shape = shape(r, kind, tag, &its, own)?;
            let number = self.shapes[&shape];
            shapes.push(number.min(value::RARE.into()) as u8);
            if number >= value::RARE.into() {
                put_number(&mut counts, number.into());
            }
            if shape.refs == value::GIVEN {
                put_number(&mut counts, its.len() as u64);
            }
            if shape.scalars == value::GIVEN {
                put_number(&mut counts, own.len() as u64);
            }
            scalars.extend_from_slice(own);
            for f in &its {
                let f = *f;
                let kind = kind_of(f);
                if shape.how == value::MIXED {
                    kinds.push(kind);
                }
                let n = match f {
                    Ref::Scalar(v) => v,
                    Ref::Value(v) | Ref::Nat(v) => v.into(),
                    Ref::Name(n) => n.into(),
                    Ref::Level(l) => l.into(),
                    Ref::Expr(e) => e.into(),
                    Ref::Str(s) => s.into(),
                };
                let here = match f {
                    Ref::Value(_) | Ref::Nat(_) => Some(u64::from(r) - n - 1),
                    Ref::Scalar(_) | Ref::Level(_) => Some(n),
                    _ => None,
                };
                match here.filter(|n| *n <= value::most(2)) {
                    Some(here) => refs.push((kind, here, false)),
                    None => {
                        far[kind as usize].0.push(n);
                        refs.push((kind, n, true));
                    }
                }
            }
        }
        far.iter_mut().for_each(Far::done);
        let most = far.iter().map(|f| f.0.len()).max().unwrap_or(0);
        if most > value::MOST_FAR {
            return Err(full(Table::Value, value::MOST_FAR as u32));
        }
        let mut b = Vec::with_capacity(shapes.len() + 3 * refs.len() + scalars.len() + 64);
        for f in &far {
            put_number(&mut b, f.0.len() as u64);
        }
        for (kind, f) in (0u8..).zip(&far) {
            f.put_all(&mut b, far::of_kind(kind));
        }
        b.extend_from_slice(&shapes);
        b.extend_from_slice(&counts);
        b.extend_from_slice(&kinds);
        let mut numbers = Vec::with_capacity(2 * refs.len());
        let width = value::width(most);
        for (kind, v, is_far) in refs {
            let (class, v, more) = match is_far {
                true => (class::FAR, far[kind as usize].place(v) as u64, width),
                false => {
                    let more = (0..2).find(|more| v <= value::most(*more)).unwrap_or(2);
                    (more as u8, v, more)
                }
            };
            b.push(class << 4 | (v >> (8 * more)) as u8);
            numbers.extend_from_slice(&v.to_le_bytes()[..more]);
        }
        b.extend_from_slice(&numbers);
        b.extend_from_slice(&scalars);
        Ok(b)
    }

    fn level(&self, r: u32) -> Result<[u64; 3], Error> {
        let before = |l: slean_term::LevelId| u64::from(r - l.0 - 1);
        let name = |n: slean_term::NameId| u64::from(n.0);
        let (what, a, b) = match self.rows.level(r)? {
            LevelView::Zero => (level::ZERO, 0, 0),
            LevelView::Succ(a) => (level::SUCC, before(a), 0),
            LevelView::Max(a, b) => (level::MAX, before(a), before(b)),
            LevelView::IMax(a, b) => (level::IMAX, before(a), before(b)),
            LevelView::Param(n) => (level::PARAM, name(n), 0),
            LevelView::MVar(n) => (level::MVAR, name(n), 0),
        };
        Ok([what.into(), a, b])
    }

    fn constant(&self, r: u32) -> Result<[u64; constant::COLUMNS], Error> {
        let c = self.rows.constant(r)?;
        let or_none = |row: u32| match row {
            NONE => 0,
            row => u64::from(row) + 1,
        };
        Ok([
            c.name.into(),
            u64::from(c.kind) | u64::from(c.flags) << 3,
            c.level_params.into(),
            c.ty.into(),
            or_none(c.value),
            or_none(c.extra),
        ])
    }

    fn part(&self, r: u32) -> Result<[u64; part::COLUMNS], Error> {
        let p = self.rows.part(r)?;
        if !part::is_an_address(p.base_addr) {
            return Err(Error::Shape {
                table: SectionKind::Parts,
                id: r.into(),
            });
        }
        let maker = |(lean, hash): &(String, String)| *lean == p.lean_version && *hash == p.githash;
        let maker = self.makers.iter().position(maker).expect("one of them");
        let says = u64::from(p.version) | u64::from(p.flags) << 8 | u64::from(p.is_module) << 16;
        Ok([
            p.module.into(),
            p.level.into(),
            says,
            maker as u64,
            p.base_addr,
            p.imports.into(),
            p.extra.into(),
        ])
    }
}

/// The shape of the value `r`, which has these references and scalars. An error where a value of its kind has none of the one or the other: a piece with it would be damaged, and with
/// it the rows of all others there. (A file that somebody has changed can have one, as it can have a kind that there isn't.)
fn shape(
    r: u32,
    kind: u8,
    tag: u8,
    refs: &[Ref],
    scalars: &[u8],
) -> Result<value::ShapeRow, Error> {
    let mut shape = value::ShapeRow {
        kind,
        tag,
        refs: value::GIVEN,
        scalars: value::GIVEN,
        how: value::MIXED,
        kinds: [0; 16],
    };
    let small = |n: usize| u16::try_from(n).ok().filter(|n| *n != value::GIVEN);
    match kind {
        value_kind::CTOR | value_kind::THUNK => {
            shape.scalars = small(scalars.len()).unwrap_or(value::GIVEN);
            if refs.len() <= value::KINDS {
                (shape.refs, shape.how) = (refs.len() as u16, value::EACH);
                for (i, r) in refs.iter().enumerate() {
                    shape.kinds[i / 2] |= kind_of(*r) << (4 * (i % 2));
                }
            }
        }
        value_kind::ARRAY if scalars.is_empty() => {
            shape.scalars = 0;
            let first = refs.first().map_or(value::VALUE, |r| kind_of(*r));
            if refs.iter().all(|r| kind_of(*r) == first) {
                (shape.how, shape.kinds[0]) = (value::ALL, first);
            }
        }
        _ if refs.is_empty() => (shape.refs, shape.how) = (0, value::EACH),
        _ => {
            return Err(Error::Shape {
                table: SectionKind::Value,
                id: r.into(),
            });
        }
    }
    Ok(shape)
}

/// Which kind of reference `r` is ([`value`]).
fn kind_of(r: Ref) -> u8 {
    match r {
        Ref::Scalar(_) => value::SCALAR,
        Ref::Value(_) => value::VALUE,
        Ref::Name(_) => value::NAME,
        Ref::Level(_) => value::LEVEL,
        Ref::Expr(_) => value::EXPR,
        Ref::Str(_) => value::STR,
        Ref::Nat(_) => value::NAT,
    }
}

fn bytes_rows(
    from: u32,
    to: u32,
    row: impl Fn(u32) -> Result<Vec<u8>, Error>,
) -> Result<Vec<u8>, Error> {
    let (mut b, mut all) = (Vec::new(), Vec::new());
    for r in from..to {
        let row = row(r)?;
        put_number(&mut b, row.len() as u64);
        all.extend_from_slice(&row);
    }
    b.extend_from_slice(&all);
    Ok(b)
}

fn lists_rows(
    from: u32,
    to: u32,
    row: impl Fn(u32) -> Result<Vec<u32>, Error>,
) -> Result<Vec<u8>, Error> {
    let (mut b, mut all, mut last) = (Vec::new(), Vec::new(), 0);
    for r in from..to {
        let row = row(r)?;
        put_number(&mut b, row.len() as u64);
        for v in row {
            put_number(&mut all, folded(i64::from(v) - last));
            last = v.into();
        }
    }
    b.extend_from_slice(&all);
    Ok(b)
}

fn columns<const N: usize>(
    from: u32,
    to: u32,
    row: impl Fn(u32) -> Result<[u64; N], Error>,
) -> Result<Vec<u8>, Error> {
    let rows = (from..to).map(row).collect::<Result<Vec<_>, _>>()?;
    let mut b = Vec::new();
    for k in 0..N {
        let mut last = 0u64;
        for row in &rows {
            put_number(&mut b, folded(row[k].wrapping_sub(last) as i64));
            last = row[k];
        }
    }
    Ok(b)
}

fn index_rows(rows: &[(u32, u32)], from: u32, to: u32) -> Vec<u8> {
    let rows = &rows[from as usize..to as usize];
    let mut b = Vec::new();
    let mut last = rows.first().map_or(0, |r| r.0);
    for (hash, _) in rows {
        put_number(&mut b, u64::from(hash - last));
        last = *hash;
    }
    let mut before: Option<(u32, u32)> = None;
    for (hash, row) in rows {
        let base = before.filter(|b| b.0 == *hash).map_or(0, |b| b.1);
        put_number(&mut b, u64::from(row - base));
        before = Some((*hash, *row));
    }
    b
}

/// A piece that was made: its first row, how many rows it has at most (as a power of two), its bytes, packed and how many they were.
struct Piece {
    row: u32,
    shift: u8,
    length: usize,
    sum: [u8; 16],
    packed: Vec<u8>,
}

/// The rows from `from` to `to` of `table`, in as few pieces as [`MOST_UNPACKED`] lets it be, halved where one would be longer.
fn pieces<R: Rows>(
    source: &Source<'_, R>,
    table: Table,
    from: u32,
    to: u32,
    shift: u8,
    is_library: bool,
    all: &mut Vec<Piece>,
) -> Result<(), Error> {
    let bytes = source.piece(table, from, to)?;
    if bytes.len() > MOST_UNPACKED && shift > 0 {
        let half = 1 << (shift - 1);
        pieces(
            source,
            table,
            from,
            to.min(from + half),
            shift - 1,
            is_library,
            all,
        )?;
        if from + half < to {
            pieces(source, table, from + half, to, shift - 1, is_library, all)?;
        }
        return Ok(());
    }
    let mut packed = match is_library {
        true => lz4_pack::best(&bytes),
        false => lz4_pack::quick(&bytes),
    };
    if packed.len() >= bytes.len() {
        packed = bytes.clone();
    }
    let length = packed.len();
    if u32::try_from(bytes.len().max(length)).is_err() {
        return Err(full(table, u32::MAX));
    }
    packed.resize(padded(length), 0);
    let sum = slean_base::hash::digest(&packed);
    packed.truncate(length);
    // (a library's are kept until all are made, and there's room for more than it takes)
    packed.shrink_to_fit();
    all.push(Piece {
        row: from,
        shift,
        length: bytes.len(),
        sum: sum[..16].try_into().expect("16 bytes"),
        packed,
    });
    Ok(())
}

/// Something in the rows of `table` is too large for the format, whose numbers for that stay below `most`.
fn full(table: Table, most: u32) -> Error {
    let table = super::read::kind(table);
    Error::Full { table, most }
}

/// The tables in the order in which their pieces lie in a group.
const IN_A_GROUP: [Table; TABLES] = [
    Table::ConstIndex,
    Table::Const,
    Table::Name,
    Table::Str,
    Table::Level,
    Table::Levels,
    Table::Expr,
    Table::Value,
    Table::List,
    Table::Nat,
    Table::MData,
    Table::Syntax,
    Table::CodeIndex,
    Table::Part,
    Table::Ilean,
    Table::IleanStr,
    Table::C,
    Table::Proof,
];

/// The identity of the file with this head, as far as [`IDENTITY_AT`], and this front.
fn identity(head: &[u8], front: &[u8]) -> [u8; 32] {
    let mut identity = blake3::Hasher::new();
    *identity.update(head).update(front).finalize().as_bytes()
}

/// Gives the file `bytes` its identity again, whose head or front was changed; none where that's no file.
pub(crate) fn identify(bytes: &mut [u8]) -> Option<()> {
    let length = bytes.get(FRONT_LENGTH_AT..FRONT_LENGTH_AT + 4)?;
    let length = u32::from_le_bytes(length.try_into().ok()?) as usize;
    let (head, rest) = bytes.split_at_mut_checked(HEAD)?;
    let new = identity(&head[..IDENTITY_AT], rest.get(..length)?);
    head[IDENTITY_AT..].copy_from_slice(&new);
    Some(())
}

/// What a file is of, and who wrote it.
pub(crate) struct Kind {
    pub profile: Profile,
    pub writer: [u8; 16],
}

/// A library's file: of its rows `rows`, and what's beside them. (A module's own is made in [`super::own`].)
pub(crate) fn library(rows: impl Rows, beside: Beside, writer: [u8; 16]) -> Result<Vec<u8>, Error> {
    let order = order::of_library(&rows)?;
    let its = Renumbered {
        rows: &rows,
        order: &order,
    };
    let made = of_rows(&its, &order.ends, beside, Profile::Package)?;
    // (all of Mathlib has 3 GB of rows)
    drop((rows, order));
    Ok(made.file(writer))
}

/// A file whose pieces and front are made: nothing of its rows is needed any more.
pub(super) struct Made {
    profile: Profile,
    flags: u8,
    front: Vec<u8>,
    front_length: u32,
    pieces: Vec<Vec<Piece>>,
}

impl Made {
    /// The file, as the slean with the number `writer` writes it.
    pub fn file(self, writer: [u8; 16]) -> Vec<u8> {
        let of_pieces: usize = self.pieces.iter().flatten().map(|p| p.packed.len()).sum();
        let mut bytes = Vec::with_capacity(HEAD + self.front.len() + of_pieces);
        bytes.extend_from_slice(&MAGIC);
        bytes.extend_from_slice(&[self.profile as u8, self.flags, 0, 0]);
        bytes.extend_from_slice(&self.front_length.to_le_bytes());
        bytes.extend_from_slice(&writer);
        bytes.extend_from_slice(&identity(&bytes, &self.front));
        bytes.extend_from_slice(&self.front);
        // (each goes once it's there)
        self.pieces
            .into_iter()
            .flatten()
            .for_each(|p| bytes.extend_from_slice(&p.packed));
        bytes
    }
}

/// How long a front is, as the head says it. One that's longer than that can be isn't written: where its arrays begin couldn't be said either, nor how many
/// pieces there are.
fn length_of_front(length: usize) -> Result<u32, Error> {
    let too_long = |_| Error::Directory(format!("a front of {length} bytes"));
    u32::try_from(length).map_err(too_long)
}

/// The file with the rows `rows`, whose groups end at `ends` ([`Order::ends`]), and what's beside them. A library's is made once and read by many: each piece is
/// packed as short as it goes; a module's own is written in each build.
pub(super) fn of_rows<R: Rows>(
    rows: &R,
    ends: &[(u8, [u32; TABLES])],
    beside: Beside,
    profile: Profile,
) -> Result<Made, Error> {
    let is_library = profile == Profile::Package;
    // (an expression says a name's number with the highest bit set)
    if rows.count(Table::Name) > expr::NAME {
        return Err(full(Table::Name, expr::NAME));
    }
    let mut shapes: FxHashMap<value::ShapeRow, u32> = FxHashMap::default();
    // The shapes in the order in which the values come to them, and how many have come before each; and how many words the objects have of the values before each.
    let (mut shape_rows, mut before) = (Vec::new(), Vec::new());
    let mut objects = vec![0];
    let mut words = 0;
    let mut refs = Vec::new();
    for v in 0..rows.count(Table::Value) {
        refs.clear();
        let (kind, tag, scalars) = rows.value(v, &mut refs)?;
        let shape = shape(v, kind, tag, &refs, scalars)?;
        words += value::object_words(kind, refs.len(), scalars.len());
        objects.push(u32::try_from(words).map_err(|_| full(Table::Value, u32::MAX))?);
        before.push(shape_rows.len() as u32);
        let uses = shapes.entry(shape).or_insert_with(|| {
            shape_rows.push(shape);
            0
        });
        *uses += 1;
    }
    before.push(shape_rows.len() as u32);
    if is_library {
        // order: the most used first, and no two are the same
        shape_rows.sort_by_key(|shape| (std::cmp::Reverse(shapes[shape]), *shape));
    }
    let hash_of = |n: u32| -> Result<u32, Error> { Ok((rows.name_hash(n)? >> 32) as u32) };
    let (mut consts, mut codes, mut functions) = (Vec::new(), Vec::new(), Vec::new());
    let mut names_of_functions = Vec::new();
    // Which module has which name.
    let mut has = Vec::new();
    for m in 0..rows.modules() {
        let module = rows.module(m)?;
        functions.push(codes.len() as u32);
        for (from, to) in module.consts {
            for c in from..to {
                let name = rows.constant(c)?.name;
                consts.push((hash_of(name)?, c));
                has.push((name, m));
            }
        }
        for name in rows.functions(&module)? {
            codes.push((hash_of(name)?, codes.len() as u32));
            names_of_functions.push(name);
            has.push((name, m));
        }
    }
    consts.sort_unstable();
    codes.sort_unstable();
    has.sort_unstable();
    has.dedup();
    let of_two = has.windows(2).filter(|two| two[0].0 == two[1].0);
    let mut of_two: Vec<u32> = of_two.map(|two| two[0].0).collect();
    of_two.dedup();
    drop(has);
    let mut makers: Vec<(String, String)> = Vec::new();
    let mut heads = Vec::new();
    for p in 0..rows.count(Table::Part) {
        let p = rows.part(p)?;
        let its = (p.lean_version.clone(), p.githash.clone());
        if !makers.contains(&its) {
            makers.push(its);
        }
        heads.push(p);
    }
    // (a module's official files follow each other)
    let parts: Vec<&[PartInfo]> = heads.chunk_by(|a, b| a.module == b.module).collect();
    let has_others = |i: usize| -> Result<Option<u32>, Error> {
        let m = parts[i][0].module;
        let module = rows.module(m)?;
        let functions = rows.functions(&module)?;
        for p in parts[i] {
            let consts = (p.consts.0..p.consts.1).map(|c| Ok(rows.constant(c)?.name));
            let consts = consts.collect::<Result<Vec<_>, Error>>()?;
            let of = (p.level, module.is_module);
            if !super::agree::go_by_functions(of, &rows.list(p.extra)?, &functions, &consts) {
                return Ok(Some(m));
            }
        }
        Ok(None)
    };
    let with_other_names = slean_base::desks::each(parts.len(), has_others).into_iter();
    let with_other_names = with_other_names
        .filter_map(Result::transpose)
        .collect::<Result<_, _>>()?;
    let source = Source {
        shapes: shape_rows.iter().copied().zip(0..).collect(),
        rows,
        makers,
        consts,
        codes,
        functions,
        names_of_functions,
        of_two,
        with_other_names,
        beside,
        objects,
    };
    for table in IN_A_GROUP {
        number(super::read::kind(table), source.length(table), u32::MAX)?;
    }
    // What to make: of each table the rows of each group, in blocks of as many rows as a piece has.
    let mut runs: Vec<(Table, u8, u32, u32, u8)> = Vec::new();
    let mut last = [0; TABLES];
    for (group, ends) in ends {
        let last = std::mem::replace(&mut last, *ends);
        let is = |of: Group| *group == of as u8;
        for table in IN_A_GROUP {
            let all = (0, source.count(table));
            let (from, to) = match (table, is_library) {
                (Table::Const, false) => {
                    let level = module::SHOWN.get(usize::from(*group / 2));
                    let consts = rows.module(0)?.consts;
                    let its = level.and_then(|level| consts.get(usize::from(*level)));
                    *its.filter(|_| group % 2 == 0).unwrap_or(&(0, 0))
                }
                (Table::Const | Table::ConstIndex, true) if is(Group::Statement) => all,
                (Table::CodeIndex, true) if is(Group::Code) => all,
                (Table::ConstIndex | Table::CodeIndex, false) if *group == REST => all,
                (Table::Part | Table::Ilean | Table::IleanStr | Table::C | Table::Proof, _)
                    if is(Group::Rest) && is_library || *group == REST =>
                {
                    all
                }
                (table, _) => (last[table as usize], ends[table as usize]),
            };
            if from < to {
                let read_here_and_there = [
                    Group::Statement,
                    Group::Definition,
                    Group::ByName,
                    Group::Code,
                ];
                let from_end_to_end = !is_library || !read_here_and_there.into_iter().any(is);
                runs.push((table, *group, from, to, shift(table, from_end_to_end)));
            }
        }
    }
    let blocks: Vec<(usize, u32, u32)> = (0..)
        .zip(&runs)
        .flat_map(|(run, (_, _, from, to, shift))| {
            let to = *to;
            (*from..to)
                .step_by(1 << shift)
                .map(move |at| (run, at, to.min(at + (1 << shift))))
        })
        .collect();
    let made = slean_base::desks::each(blocks.len(), |i| {
        let (run, from, to) = blocks[i];
        let (table, _, _, _, shift) = runs[run];
        let mut all = Vec::new();
        pieces(&source, table, from, to, shift, is_library, &mut all)?;
        Ok(all)
    });
    let pieces: Vec<Vec<Piece>> = made.into_iter().collect::<Result<_, Error>>()?;
    let mut front = Front::default();
    for ((run, ..), made) in blocks.iter().zip(&pieces) {
        let (table, group, ..) = runs[*run];
        made.iter().for_each(|p| front.piece(table, group, p));
    }
    // How many shapes the rows of each official file and those before it use.
    let parts = (0..).zip(module::SHOWN);
    let parts = parts.filter(|(_, level)| !is_library && heads.iter().any(|p| p.level == *level));
    let of_part = |place: usize| {
        let (_, ends) = &ends[2 * place + 1];
        before[ends[Table::Value as usize] as usize]
    };
    let parts = parts.map(|(place, level)| (place, level, of_part(place)));
    let front = front.bytes(&source, &shape_rows, (&heads, &parts.collect::<Vec<_>>()))?;
    let front_length = length_of_front(front.len())?;
    let mut names = (0..rows.count(Table::Name)).map(|n| rows.name(n));
    let has_big = names.any(|n| matches!(n, Ok(NameView::Num(_, NameNumber::Big(_)))));
    let flags = if has_big { HAS_BIG_NUMBERS } else { 0 };
    Ok(Made {
        profile,
        flags,
        front,
        front_length,
        pieces,
    })
}

/// The front as it's gathered.
#[derive(Default)]
struct Front {
    pieces: Vec<u8>,
    count: u32,
    runs: [Vec<RunRow>; TABLES],
}

impl Front {
    fn piece(&mut self, table: Table, group: u8, p: &Piece) {
        let its = &mut self.runs[table as usize];
        // (within a run each piece begins where the one before it, a full one, ends)
        let goes_on = its.last().is_some_and(|run| {
            let nth = self.count - run.piece;
            run.shift == p.shift
                && run.group == group
                && u64::from(run.row) + (u64::from(nth) << p.shift) == u64::from(p.row)
        });
        if !goes_on {
            its.push(RunRow {
                row: p.row,
                piece: self.count,
                shift: p.shift,
                group,
            });
        }
        self.pieces
            .extend_from_slice(&(p.packed.len() as u32).to_le_bytes());
        self.pieces
            .extend_from_slice(&(p.length as u32).to_le_bytes());
        self.pieces.extend_from_slice(&p.sum);
        self.count += 1;
    }

    fn bytes<R: Rows>(
        self,
        source: &Source<'_, R>,
        shapes: &[value::ShapeRow],
        (heads, parts): (&[PartInfo], &[(usize, u8, u32)]),
    ) -> Result<Vec<u8>, Error> {
        let mut arrays: Vec<(Array, u8, u32, Vec<u8>)> = Vec::new();
        for (t, runs) in self.runs.iter().enumerate() {
            let Some(last) = runs.last() else { continue };
            let table = ALL_TABLES[t];
            let rows = source.count(table);
            let end = RunRow {
                row: rows,
                piece: last.piece + (rows - last.row).div_ceil(1 << last.shift),
                shift: 0,
                group: 0,
            };
            let mut b = Vec::new();
            for r in runs.iter().chain([&end]) {
                b.extend_from_slice(&r.row.to_le_bytes());
                b.extend_from_slice(&r.piece.to_le_bytes());
                b.extend_from_slice(&[r.shift, r.group, 0, 0]);
            }
            arrays.push((Array::Runs, t as u8, runs.len() as u32 + 1, b));
            // How much the pieces before each one have, and the indexes' first hashes.
            let mut before = 0u32;
            let and = |before: u32, more: usize| {
                let more = u32::try_from(more).ok();
                let all = more.and_then(|more| before.checked_add(more));
                all.ok_or(full(table, u32::MAX))
            };
            let mut begins = Vec::new();
            let mut firsts = Vec::new();
            for (i, r) in runs.iter().enumerate() {
                let to = runs.get(i + 1).map_or(rows, |r| r.row);
                for from in (r.row..to).step_by(1 << r.shift) {
                    let to = to.min(from + (1 << r.shift));
                    match table {
                        Table::Str => {
                            begins.extend_from_slice(&before.to_le_bytes());
                            for s in from..to {
                                before = and(before, source.rows.str(s)?.len())?;
                            }
                        }
                        Table::Levels => {
                            begins.extend_from_slice(&before.to_le_bytes());
                            for l in from..to {
                                before = and(before, source.rows.levels(l)?.len())?;
                            }
                        }
                        Table::Value => {
                            begins.extend_from_slice(&source.objects[from as usize].to_le_bytes());
                            before = source.objects[to as usize];
                        }
                        Table::ConstIndex => {
                            firsts.extend_from_slice(&source.consts[from as usize].0.to_le_bytes());
                        }
                        Table::CodeIndex => {
                            firsts.extend_from_slice(&source.codes[from as usize].0.to_le_bytes());
                        }
                        _ => {}
                    }
                }
            }
            if !begins.is_empty() {
                begins.extend_from_slice(&before.to_le_bytes());
                arrays.push((Array::Begins, t as u8, begins.len() as u32 / 4, begins));
            }
            if !firsts.is_empty() {
                arrays.push((Array::Firsts, t as u8, firsts.len() as u32 / 4, firsts));
            }
        }
        arrays.push((Array::Pieces, 0, self.count, self.pieces));
        let rows = source.rows;
        let mut modules = Vec::new();
        let mut by_name = Vec::new();
        for m in 0..rows.modules() {
            let r = rows.module(m)?;
            let ilean = source.beside.ileans.get(m as usize);
            let has_ilean = ilean.is_some_and(|its| !its.is_empty());
            let count = |l: usize| r.consts[l].1 - r.consts[l].0;
            let numbers = [
                r.name,
                u32::from(r.is_module) * module::IS_MODULE
                    | u32::from(has_ilean) * module::HAS_ILEAN
                    | u32::from(rows.is_out_of_order(&r)?) * module::OUT_OF_ORDER
                    | u32::from(source.with_other_names.contains(&m)) * module::OTHER_NAMES,
                r.imports,
                r.consts[0].0,
                count(0),
                count(1),
                count(2),
                r.extra_const_names,
                r.entries[0],
                r.entries[1],
                r.entries[2],
                r.ir[0],
                r.ir[1],
                r.package,
                source.functions[m as usize],
                0,
            ];
            numbers
                .iter()
                .for_each(|n| modules.extend_from_slice(&n.to_le_bytes()));
            modules.extend_from_slice(&[0; 32]);
            by_name.push(((rows.name_hash(r.name)? >> 32) as u32, m));
        }
        by_name.sort_unstable();
        arrays.push((Array::Modules, 0, rows.modules(), modules));
        let pairs = by_name
            .iter()
            .flat_map(|(h, m)| [h.to_le_bytes(), m.to_le_bytes()]);
        arrays.push((
            Array::ModulesByName,
            0,
            by_name.len() as u32,
            pairs.flatten().collect(),
        ));
        let mut b = Vec::new();
        for s in shapes {
            b.extend_from_slice(&[s.kind, s.tag]);
            b.extend_from_slice(&s.refs.to_le_bytes());
            b.extend_from_slice(&s.scalars.to_le_bytes());
            b.extend_from_slice(&[s.how, 0]);
            b.extend_from_slice(&s.kinds);
        }
        arrays.push((Array::Shapes, Table::Value as u8, shapes.len() as u32, b));
        let mut b = Vec::new();
        for (lean, hash) in &source.makers {
            for s in [lean, hash] {
                b.extend_from_slice(&(s.len() as u32).to_le_bytes());
                b.extend_from_slice(s.as_bytes());
            }
        }
        b.resize(b.len().next_multiple_of(4), 0);
        arrays.push((Array::Makers, 0, source.makers.len() as u32, b));
        if !source.of_two.is_empty() {
            let b = source.of_two.iter().flat_map(|n| n.to_le_bytes());
            let count = source.of_two.len() as u32;
            arrays.push((Array::OfTwo, 0, count, b.collect()));
        }
        if !parts.is_empty() {
            let array = |what: Array, table: Table| {
                let its = arrays.iter().find(|a| (a.0, a.1) == (what, table as u8));
                its.map_or(&[][..], |a| &a.3)
            };
            let sum = |p: &(usize, u8, u32)| super::sums::sum(array, heads, (p.0, p.2));
            let sums: Vec<_> = parts.iter().map(|p| (p.1, p.2, sum(p))).collect();
            // (what stands for all that everybody sees is of the last file that everybody sees, and what stands for all, of the last one)
            let everybody_s = parts.iter().rposition(|p| p.0 < module::SHOWN_TO_ALL);
            let seen = [everybody_s.unwrap_or(0), sums.len() - 1].map(|i| sums[i].2);
            let mut b = Vec::new();
            for (level, shapes, sum) in &sums {
                b.extend_from_slice(&u32::from(*level).to_le_bytes());
                b.extend_from_slice(&shapes.to_le_bytes());
                b.extend_from_slice(sum);
            }
            let modules = arrays.iter_mut().find(|a| a.0 == Array::Modules);
            let row = &mut modules.expect("the modules").3;
            row[module::SUMS_AT..module::ROW].copy_from_slice(&seen.concat());
            arrays.push((Array::PartSums, 0, sums.len() as u32, b));
        }
        arrays.sort_by_key(|a| (a.0, a.1));
        let mut at = 4 + ARRAY_ROW * arrays.len();
        let mut front = (arrays.len() as u32).to_le_bytes().to_vec();
        for (what, table, count, b) in &arrays {
            front.extend_from_slice(&[*what as u8, *table, 0, 0]);
            front.extend_from_slice(&count.to_le_bytes());
            front.extend_from_slice(&(at as u32).to_le_bytes());
            at += b.len();
        }
        arrays.iter().for_each(|a| front.extend_from_slice(&a.3));
        Ok(front)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR71: how long a file's front is isn't cut to 32 bits: a file with a longer one isn't written.
    #[test]
    fn a_front_that_is_too_long_is_an_error() {
        assert_eq!(length_of_front(u32::MAX as usize), Ok(u32::MAX));
        let too_long = Error::Directory("a front of 4294967296 bytes".into());
        assert_eq!(length_of_front(1 << 32), Err(too_long));
    }
}
