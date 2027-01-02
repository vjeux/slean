//! Files of the one form read as `layout.rs` describes it, piece by piece and each to its end: the reader that ships has nothing to do with this one, but for
//! metadata, syntax and `.ilean`s, whose rows are bytes of their own form. What a library's file says of its modules is held beside what their own files say.

use slean_pack::form::layout::*;
use slean_pack::form::layout::{expr, level, name, number, value};
use slean_pack::format::{NONE, Ref};
use slean_pack::raw::Pack;
use slean_pack::terms::TermTables;
use slean_term::*;
use std::collections::{BTreeMap, BTreeSet, HashSet};

fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().unwrap())
}

/// What the LZ4 block `b` says.
fn unpacked(b: &[u8], length: usize) -> Vec<u8> {
    let (mut out, mut at) = (Vec::with_capacity(length), 0);
    let read = |at: &mut usize, mut n: usize| {
        while n >= 15 {
            let more = b[*at];
            *at += 1;
            n += usize::from(more);
            if more < 255 {
                break;
            }
        }
        n
    };
    loop {
        let token = usize::from(b[at]);
        at += 1;
        let plain = read(&mut at, token >> 4);
        out.extend_from_slice(&b[at..at + plain]);
        at += plain;
        if at == b.len() {
            return out;
        }
        let back = usize::from(u16::from_le_bytes([b[at], b[at + 1]]));
        at += 2;
        let n = read(&mut at, token & 15) + 4;
        for _ in 0..n {
            out.push(out[out.len() - back]);
        }
    }
}

/// The front's arrays, and where the pieces begin.
pub struct File<'a> {
    bytes: &'a [u8],
    front: &'a [u8],
    starts: Vec<usize>,
}

impl<'a> File<'a> {
    pub fn of(bytes: &'a [u8]) -> File<'a> {
        assert_eq!(bytes[..8], MAGIC);
        let length = u32_at(bytes, FRONT_LENGTH_AT) as usize;
        let front = &bytes[HEAD..HEAD + length];
        let said = [&bytes[..IDENTITY_AT], front].concat();
        assert_eq!(blake3::hash(&said).as_bytes(), &bytes[IDENTITY_AT..HEAD]);
        let mut file = File {
            bytes,
            front,
            starts: Vec::new(),
        };
        let mut at = HEAD + length;
        for p in file.array(Array::Pieces, 0).chunks_exact(PIECE_ROW) {
            file.starts.push(at);
            at += u32_at(p, 0) as usize;
        }
        assert_eq!(
            at,
            bytes.len(),
            "the pieces are all that's behind the front"
        );
        file
    }

    pub fn array(&self, what: Array, table: u8) -> &'a [u8] {
        let n = u32_at(self.front, 0) as usize;
        let rows: Vec<&[u8]> = self.front[4..].chunks_exact(ARRAY_ROW).take(n).collect();
        assert!(
            rows.windows(2).all(|w| w[0][..2] < w[1][..2]),
            "each once, in order"
        );
        let Some(i) = rows.iter().position(|r| r[..2] == [what as u8, table]) else {
            return &[];
        };
        let from = u32_at(rows[i], 8) as usize;
        let to = rows
            .get(i + 1)
            .map_or(self.front.len(), |r| u32_at(r, 8) as usize);
        &self.front[from..to]
    }

    /// The pieces of `table`: each one's first row, how many rows it has, its number.
    fn pieces(&self, table: Table) -> Vec<(u32, u32, usize)> {
        let runs = self.array(Array::Runs, table as u8);
        let mut all = Vec::new();
        for w in runs.chunks_exact(RUN_ROW).collect::<Vec<_>>().windows(2) {
            let (from, to, shift) = (u32_at(w[0], 0), u32_at(w[1], 0), w[0][8]);
            for (i, row) in (from..to).step_by(1 << shift).enumerate() {
                all.push((
                    row,
                    (to - row).min(1 << shift),
                    u32_at(w[0], 4) as usize + i,
                ));
            }
        }
        all
    }

    fn piece(&self, number: usize) -> Vec<u8> {
        let row = &self.array(Array::Pieces, 0)[PIECE_ROW * number..][..PIECE_ROW];
        let (length, long) = (u32_at(row, 0) as usize, u32_at(row, 4) as usize);
        let b = &self.bytes[self.starts[number]..][..length];
        let mut said = b.to_vec();
        said.resize(padded(length), 0);
        assert_eq!(blake3::hash(&said).as_bytes()[..16], row[8..24]);
        let b = if length == long {
            b.to_vec()
        } else {
            unpacked(b, long)
        };
        assert_eq!(b.len(), long);
        b
    }
}

/// The far numbers at `at`.
fn far_numbers(b: &[u8], at: &mut usize, count: usize, lengths: [u8; 4]) -> Vec<u64> {
    let says = &b[*at..*at + count.div_ceil(4)];
    *at += says.len();
    let mut last = None;
    (0..count)
        .map(|i| {
            let long = usize::from(lengths[usize::from(says[i / 4] >> (2 * (i % 4)) & 3)]);
            let n = (0..long).fold(0, |n, k| n | u64::from(b[*at + k]) << (8 * k));
            *at += long;
            let v = last.map_or(n, |last: u64| last + 1 + n);
            last = Some(v);
            v
        })
        .collect()
}

/// One number of a row: its class, and what's said.
enum Said {
    Zero,
    Here(u32),
    Far(u64),
}

struct Numbers<'a> {
    b: &'a [u8],
    at: usize,
    far: &'a [u64],
}

impl Numbers<'_> {
    fn bytes(&mut self, n: usize) -> u64 {
        let v = (0..n).fold(0, |v, i| v | u64::from(self.b[self.at + i]) << (8 * i));
        self.at += n;
        v
    }
    fn far(&mut self) -> u64 {
        let place = self.bytes(far::width(self.far.len()));
        self.far[place as usize]
    }
    fn said(&mut self, class: u8) -> Said {
        match class {
            class::ZERO => Said::Zero,
            class::FAR => Said::Far(self.far()),
            more => Said::Here(self.bytes(more.into()) as u32),
        }
    }
    fn plain(&mut self, class: u8) -> u64 {
        match self.said(class) {
            Said::Zero => 0,
            Said::Here(v) => v.into(),
            Said::Far(v) => v,
        }
    }
    fn before(&mut self, row: u32, class: u8) -> u32 {
        match self.said(class) {
            Said::Zero => row - 1,
            Said::Here(v) => row - 1 - v,
            Said::Far(v) => v as u32,
        }
    }
}

fn names(b: &[u8], from: u32, rows: u32) -> Vec<NameView> {
    let mut at = 0;
    let count = number(b, &mut at).unwrap() as usize;
    let far = far_numbers(b, &mut at, count, far::LONG);
    let controls = &b[at..at + rows as usize];
    let mut n = Numbers {
        b,
        at: at + rows as usize,
        far: &far,
    };
    let (mut prefix, mut next) = (0, 0);
    let mut out = Vec::new();
    for (row, c) in (from..).zip(controls) {
        assert_eq!(c >> 6, 0);
        if c & 3 == name::ANONYMOUS {
            assert_eq!((*c, row), (0, 0));
            out.push(NameView::Anonymous);
            continue;
        }
        prefix = match n.said(c >> 2 & 3) {
            Said::Zero => prefix,
            Said::Here(back) => row - back,
            Said::Far(p) => p as u32,
        };
        let p = NameId(prefix);
        let second = n.said(c >> 4 & 3);
        out.push(if c & 3 == name::NUM {
            let v = match second {
                Said::Zero => 0,
                Said::Here(v) => v.into(),
                Said::Far(v) => v,
            };
            NameView::Num(p, NameNumber::Small(v))
        } else {
            let s = match second {
                Said::Zero => next,
                Said::Here(s) => s,
                Said::Far(s) => s as u32,
            };
            next = s + 1;
            match c & 3 {
                name::STR => NameView::Str(p, StrId(s)),
                _ => NameView::Num(p, NameNumber::Big(StrId(s))),
            }
        });
    }
    assert_eq!(n.at, b.len());
    out
}

fn exprs(b: &[u8], from: u32, rows: u32) -> Vec<ExprView> {
    let mut at = 0;
    let count = number(b, &mut at).unwrap() as usize;
    let far = far_numbers(b, &mut at, count, far::SHORT);
    let controls = &b[at..at + rows as usize];
    let mut n = Numbers {
        b,
        at: at + rows as usize,
        far: &far,
    };
    let info = |k: u8| {
        [
            BinderInfo::Default,
            BinderInfo::Implicit,
            BinderInfo::StrictImplicit,
            BinderInfo::InstImplicit,
        ][k as usize]
    };
    let named = |v: u64| {
        assert!(v as u32 & expr::NAME != 0);
        NameId(v as u32 & !expr::NAME)
    };
    let mut out = Vec::new();
    for (row, c) in (from..).zip(controls) {
        let (what, a, b) = (c >> 4, c >> 2 & 3, c & 3);
        out.push(match what {
            expr::APP => {
                let f = ExprId(n.before(row, a));
                ExprView::App(f, ExprId(n.before(row, b)))
            }
            expr::LAM..expr::LET => {
                let (t, body) = (ExprId(n.before(row, a)), ExprId(n.before(row, b)));
                let x = named(n.far());
                match what {
                    ..expr::PI => ExprView::Lam(x, t, body, info(what - expr::LAM)),
                    _ => ExprView::Pi(x, t, body, info(what - expr::PI)),
                }
            }
            expr::LET | expr::HAVE => {
                let (t, v) = (ExprId(n.before(row, a)), ExprId(n.before(row, b)));
                let x = named(n.far());
                let body = ExprId(n.far() as u32);
                ExprView::Let(x, t, v, body, what == expr::HAVE)
            }
            expr::CONST => {
                assert_eq!(a, class::FAR);
                let c = named(n.far());
                ExprView::Const(c, LevelsId(n.plain(b) as u32))
            }
            expr::PROJ => {
                let k = n.plain(a) as u32;
                let x = ExprId(n.before(row, b));
                ExprView::Proj(named(n.far()), k, x)
            }
            expr::MDATA => {
                let d = MDataId(n.plain(a) as u32);
                ExprView::MData(d, ExprId(n.before(row, b)))
            }
            expr::OTHER => {
                let which = n.bytes(1) as u8;
                let (v, w) = (n.plain(a), n.plain(b));
                assert!(w == 0 || which == expr::NAT);
                match which {
                    expr::BVAR => ExprView::BVar(v as u32),
                    expr::SORT => ExprView::Sort(LevelId(v as u32)),
                    expr::NAT => ExprView::Nat(NatValue::Small(w << 32 | v)),
                    expr::BIG_NAT => ExprView::Nat(NatValue::Big(NatId(v as u32))),
                    expr::STR => ExprView::Str(StrId(v as u32)),
                    expr::FVAR => ExprView::FVar(FVarId(v as u32)),
                    expr::MVAR => ExprView::MVar(NameId(v as u32)),
                    _ => panic!("expression {row}"),
                }
            }
            _ => panic!("expression {row}"),
        });
    }
    assert_eq!(n.at, b.len());
    out
}

type OneValue = (u8, u8, Vec<Ref>, Vec<u8>);

fn values(b: &[u8], from: u32, rows: u32, shapes: &[u8]) -> Vec<OneValue> {
    let mut at = 0;
    let counts: Vec<usize> = (0..8)
        .map(|_| number(b, &mut at).unwrap() as usize)
        .collect();
    let far: Vec<Vec<u64>> = (0u8..)
        .zip(&counts)
        .map(|(kind, n)| far_numbers(b, &mut at, *n, far::of_kind(kind)))
        .collect();
    let its = &b[at..at + rows as usize];
    at += rows as usize;
    let u16_at = |b: &[u8], at: usize| u16::from_le_bytes([b[at], b[at + 1]]);
    // (shape, references, scalars)
    let mut said = Vec::new();
    for s in its {
        let s = match *s {
            value::RARE => number(b, &mut at).unwrap() as usize,
            s => s.into(),
        };
        let s = &shapes[value::SHAPE_ROW * s..][..value::SHAPE_ROW];
        let mut count = |n: u16| match n {
            value::GIVEN => number(b, &mut at).unwrap() as usize,
            n => n.into(),
        };
        let refs = count(u16_at(s, 2));
        said.push((s, refs, count(u16_at(s, 4))));
    }
    let mut kinds = Vec::new();
    for (s, refs, _) in &said {
        match s[6] {
            value::EACH => kinds.extend((0..*refs).map(|i| s[8 + i / 2] >> (4 * (i % 2)) & 15)),
            value::ALL => kinds.extend(std::iter::repeat_n(s[8], *refs)),
            value::MIXED => {
                kinds.extend_from_slice(&b[at..at + refs]);
                at += refs;
            }
            _ => panic!("a shape"),
        }
    }
    let controls = &b[at..at + kinds.len()];
    at += kinds.len();
    let mut ref_at = 0;
    let width = value::width(far.iter().map(Vec::len).max().unwrap());
    let mut out = Vec::new();
    for (row, (s, refs, _)) in (from..).zip(&said) {
        let mut its = Vec::new();
        for i in ref_at..ref_at + refs {
            let (kind, c) = (kinds[i], controls[i]);
            let list = &far[kind as usize];
            let class = c >> 4;
            let more = match class {
                class::FAR => width,
                class => class.into(),
            };
            let mut v = u64::from(c & 15) << (8 * more);
            for k in 0..more {
                v |= u64::from(b[at + k]) << (8 * k);
            }
            at += more;
            let v = match class {
                class::FAR => list[v as usize],
                _ if kind == value::VALUE || kind == value::NAT => u64::from(row) - 1 - v,
                _ => v,
            };
            its.push(match kind {
                value::SCALAR => Ref::Scalar(v),
                value::VALUE => Ref::Value(v as u32),
                value::NAME => Ref::Name(v as u32),
                value::LEVEL => Ref::Level(v as u32),
                value::EXPR => Ref::Expr(v as u32),
                value::STR => Ref::Str(v as u32),
                value::NAT => Ref::Nat(v as u32),
                _ => panic!("a reference of value {row}"),
            });
        }
        ref_at += refs;
        out.push((s[0], s[1], its, Vec::new()));
    }
    for (one, (_, _, scalars)) in out.iter_mut().zip(&said) {
        one.3 = b[at..at + scalars].to_vec();
        at += scalars;
    }
    assert_eq!(at, b.len());
    out
}

fn bytes_rows(b: &[u8], rows: u32) -> Vec<Vec<u8>> {
    let mut at = 0;
    let lengths: Vec<usize> = (0..rows)
        .map(|_| number(b, &mut at).unwrap() as usize)
        .collect();
    let mut out = Vec::new();
    for n in lengths {
        out.push(b[at..at + n].to_vec());
        at += n;
    }
    assert_eq!(at, b.len());
    out
}

fn lists(b: &[u8], rows: u32) -> Vec<Vec<u32>> {
    let mut at = 0;
    let counts: Vec<usize> = (0..rows)
        .map(|_| number(b, &mut at).unwrap() as usize)
        .collect();
    let mut last = 0i64;
    let mut out = Vec::new();
    for n in counts {
        out.push(
            (0..n)
                .map(|_| {
                    last += unfolded(number(b, &mut at).unwrap());
                    last as u32
                })
                .collect(),
        );
    }
    assert_eq!(at, b.len());
    out
}

fn columns(b: &[u8], rows: u32, columns: usize) -> Vec<Vec<u64>> {
    let mut at = 0;
    let mut out = vec![Vec::new(); rows as usize];
    for _ in 0..columns {
        let mut last = 0u64;
        for row in &mut out {
            last = last.wrapping_add(unfolded(number(b, &mut at).unwrap()) as u64);
            row.push(last);
        }
    }
    assert_eq!(at, b.len());
    out
}

fn index(b: &[u8], rows: u32, first: u32, names: Option<&mut Vec<u32>>) -> Vec<(u32, u32)> {
    let mut at = 0;
    let mut hash = u64::from(first);
    let hashes: Vec<u32> = (0..rows)
        .map(|_| {
            hash += number(b, &mut at).unwrap();
            hash as u32
        })
        .collect();
    let mut out: Vec<(u32, u32)> = Vec::new();
    for h in hashes {
        let base = out.last().filter(|b| b.0 == h).map_or(0, |b| b.1);
        out.push((h, base + number(b, &mut at).unwrap() as u32));
    }
    if let Some(names) = names {
        names.extend((0..rows).map(|_| number(b, &mut at).unwrap() as u32));
    }
    assert_eq!(at, b.len());
    out
}

/// A row that says a number for none.
fn or_none(v: u32) -> Option<u32> {
    (v != NONE).then_some(v)
}

/// All that a file says, each table's rows by their numbers.
pub struct Rows {
    pack: std::sync::Arc<Pack>,
    names: Vec<NameView>,
    /// Each name's `Name.hash`, worked out of these.
    hashes: Vec<u64>,
    strs: Vec<Vec<u8>>,
    levels: Vec<LevelView>,
    level_lists: Vec<Vec<u32>>,
    exprs: Vec<ExprView>,
    nats: Vec<Vec<u8>>,
    /// (and how many of metadata and of syntax)
    of_bytes: [u32; 2],
    values: Vec<OneValue>,
    lists: Vec<Vec<u32>>,
    consts: Vec<Vec<u64>>,
    parts: Vec<Vec<u64>>,
    makers: Vec<[String; 2]>,
    /// The functions' names, in the order of their numbers.
    functions: Vec<u32>,
    modules: Vec<Vec<u32>>,
}

impl Rows {
    /// The file `bytes`, and each thing right that it says of itself a second time.
    pub fn of(bytes: &[u8]) -> Rows {
        let file = File::of(bytes);
        let of = |table| file.pieces(table).into_iter().map(|(.., piece)| piece);
        let mut pieces: Vec<usize> = ALL_TABLES.into_iter().flat_map(of).collect();
        pieces.sort_unstable();
        let many = file.starts.len();
        assert!(pieces.into_iter().eq(0..many), "each piece is of one table");
        let shapes = file.array(Array::Shapes, Table::Value as u8);
        // (each table's pieces on all threads: a library has many)
        fn all<T: Send>(
            file: &File<'_>,
            table: Table,
            f: impl Fn(&[u8], u32, u32) -> Vec<T> + Sync,
        ) -> Vec<T> {
            let pieces = file.pieces(table);
            let one = |i: usize| {
                let (from, n, piece) = pieces[i];
                let its = f(&file.piece(piece), from, n);
                assert_eq!(its.len(), n as usize, "piece {piece} of {table:?}");
                its
            };
            slean_base::desks::each(pieces.len(), one)
                .into_iter()
                .flatten()
                .collect()
        }
        let of_bytes = |table| all(&file, table, |b, _, n| bytes_rows(b, n));
        let of_lists = |table| all(&file, table, |b, _, n| lists(b, n));
        let of_columns = |table, many| all(&file, table, |b, _, n| columns(b, n, many));
        let level = |v: Vec<u64>, row: u32| {
            let before = |d: u64| LevelId(row - 1 - d as u32);
            match v[0] as u8 {
                level::ZERO => LevelView::Zero,
                level::SUCC => LevelView::Succ(before(v[1])),
                level::MAX => LevelView::Max(before(v[1]), before(v[2])),
                level::IMAX => LevelView::IMax(before(v[1]), before(v[2])),
                level::PARAM => LevelView::Param(NameId(v[1] as u32)),
                level::MVAR => LevelView::MVar(NameId(v[1] as u32)),
                _ => panic!("level {row}"),
            }
        };
        let words = |b: &[u8]| {
            b.chunks_exact(4)
                .map(|w| u32_at(w, 0))
                .collect::<Vec<u32>>()
        };
        let mut makers = file.array(Array::Makers, 0);
        let mut text = || {
            let n = u32_at(makers, 0) as usize;
            let s = std::str::from_utf8(&makers[4..4 + n]).unwrap().to_string();
            makers = &makers[4 + n..];
            s
        };
        let its = file.array(Array::Makers, 0);
        let mut said = Vec::new();
        let mut left = its.len();
        while left > 3 {
            let two = [text(), text()];
            left -= 8 + two[0].len() + two[1].len();
            said.push(two);
        }
        let names = all(&file, Table::Name, names);
        let strs = of_bytes(Table::Str);
        let mut hashes: Vec<u64> = Vec::with_capacity(names.len());
        for name in &names {
            use slean_base::names::{ANONYMOUS_HASH, Part, hash};
            let str = |s: &StrId| std::str::from_utf8(&strs[s.0 as usize]).unwrap();
            hashes.push(match name {
                NameView::Anonymous => ANONYMOUS_HASH,
                NameView::Str(p, s) => hash(hashes[p.0 as usize], Part::Str(str(s))),
                NameView::Num(p, NameNumber::Small(n)) => hash(hashes[p.0 as usize], Part::Num(*n)),
                NameView::Num(p, NameNumber::Big(s)) => {
                    hash(hashes[p.0 as usize], Part::Big(str(s)))
                }
            });
        }
        let level_lists = of_lists(Table::Levels);
        // How much the pieces before each one have.
        let begins = |table: Table, length: &dyn Fn(usize) -> usize| {
            let says = words(file.array(Array::Begins, table as u8));
            let mut at = 0;
            let pieces = file.pieces(table);
            for ((from, n, _), says) in pieces.iter().zip(&says) {
                assert_eq!(at, *says, "{table:?} from {from} on");
                at += (*from..from + n)
                    .map(|r| length(r as usize) as u32)
                    .sum::<u32>();
            }
            assert_eq!(
                (says.len(), says.last().copied()),
                (
                    pieces.len() + usize::from(!pieces.is_empty()),
                    (!pieces.is_empty()).then_some(at)
                )
            );
        };
        begins(Table::Str, &|r| strs[r].len());
        begins(Table::Levels, &|r| level_lists[r].len());
        let modules = file.array(Array::Modules, 0).chunks_exact(module::ROW);
        // (the two checksums behind the numbers have a test of their own)
        let modules: Vec<Vec<u32>> = modules.map(|row| words(&row[..module::SUMS_AT])).collect();
        let mut rows = Rows {
            pack: Pack::of_bytes(bytes.to_vec()).unwrap().into(),
            names,
            hashes,
            strs,
            levels: Vec::new(),
            level_lists,
            exprs: all(&file, Table::Expr, exprs),
            nats: of_bytes(Table::Nat),
            of_bytes: [Table::MData, Table::Syntax].map(|t| of_bytes(t).len() as u32),
            values: all(&file, Table::Value, |b, from, n| values(b, from, n, shapes)),
            lists: of_lists(Table::List),
            consts: of_columns(Table::Const, constant::COLUMNS),
            parts: of_columns(Table::Part, part::COLUMNS),
            makers: said,
            functions: Vec::new(),
            modules,
        };
        rows.levels = of_columns(Table::Level, 3)
            .into_iter()
            .zip(0..)
            .map(|(v, row)| level(v, row))
            .collect();
        rows.says_twice(&file);
        rows.has_each_once();
        rows
    }

    fn name(&self, n: u32) -> String {
        TermTables::of(&self.pack)
            .unwrap()
            .kept_name(n)
            .unwrap()
            .to_string()
    }

    /// The pairs of the entries `entries`: an extension's name, and the array of its entries.
    fn entries(&self, entries: u32) -> Vec<(u32, u32)> {
        let pair = |r: &Ref| {
            let Ref::Value(pair) = r else { panic!("{r:?}") };
            let [Ref::Name(ext), Ref::Value(of)] = self.values[*pair as usize].2[..] else {
                panic!("a pair")
            };
            (ext, of)
        };
        self.values[entries as usize].2.iter().map(pair).collect()
    }

    /// The names of the functions that the entries `code` have, in their order.
    fn functions_of(&self, code: Option<u32>) -> Vec<u32> {
        let entries = code.map_or_else(Vec::new, |code| self.entries(code));
        let its = entries
            .into_iter()
            .find(|(ext, _)| self.name(*ext) == "Lean.IR.declMapExt");
        let functions = its.map_or(&[][..], |(_, of)| &self.values[of as usize].2);
        let name = |f: &Ref| {
            let Ref::Value(f) = f else { panic!("{f:?}") };
            match self.values[*f as usize].2[0] {
                Ref::Name(name) => name,
                Ref::Scalar(0) => 0,
                r => panic!("{r:?}"),
            }
        };
        functions.iter().map(name).collect()
    }

    /// The constants of the module `m`, level by level.
    fn consts_of(&self, m: usize) -> [std::ops::Range<usize>; 3] {
        let row = &self.modules[m];
        let mut from = row[module::CONSTS] as usize;
        [0, 1, 2].map(|level| {
            let its = from..from + row[module::COUNTS + level] as usize;
            from = its.end;
            its
        })
    }

    /// What the front and the indexes say of the rows once more.
    fn says_twice(&mut self, file: &File<'_>) {
        // The modules' functions, in the order of their code, and which names each module has a constant or a function of.
        let mut functions = Vec::new();
        let mut has: Vec<BTreeSet<u32>> = Vec::new();
        for m in 0..self.modules.len() {
            let row = &self.modules[m];
            assert_eq!(
                row[module::FUNCTIONS] as usize,
                functions.len(),
                "module {m}"
            );
            let is_module = row[module::FLAGS] & module::IS_MODULE != 0;
            let code = if is_module {
                row[module::CODE + 1]
            } else {
                row[module::ENTRIES]
            };
            let its = self.functions_of(or_none(code));
            let consts = self.consts_of(m).into_iter().flatten();
            has.push(
                consts
                    .map(|c| self.consts[c][0] as u32)
                    .chain(its.iter().copied())
                    .collect(),
            );
            functions.extend(its);
        }
        let mut of_two = BTreeMap::<u32, u32>::new();
        has.iter()
            .flatten()
            .for_each(|name| *of_two.entry(*name).or_default() += 1);
        let of_two = of_two
            .into_iter()
            .filter(|(_, n)| *n > 1)
            .flat_map(|(name, _)| name.to_le_bytes());
        assert_eq!(file.array(Array::OfTwo, 0), of_two.collect::<Vec<u8>>());
        // Each constant once and each function once, by their names' hashes.
        let index_of = |table: Table, name_of: &dyn Fn(u32) -> u32, many: usize| {
            let firsts = file.array(Array::Firsts, table as u8);
            let mut all = Vec::new();
            for (i, (_, n, piece)) in file.pieces(table).into_iter().enumerate() {
                let mut names = Vec::new();
                let has_names = table == Table::CodeIndex;
                let its = index(
                    &file.piece(piece),
                    n,
                    u32_at(firsts, 4 * i),
                    has_names.then_some(&mut names),
                );
                assert_eq!(its[0].0, u32_at(firsts, 4 * i));
                if has_names {
                    assert!(its.iter().map(|(_, row)| name_of(*row)).eq(names));
                }
                all.extend(its);
            }
            assert!(
                all.windows(2).all(|two| two[0] < two[1]),
                "{table:?} in order"
            );
            for (hash, row) in &all {
                assert_eq!(
                    u64::from(*hash),
                    self.hashes[name_of(*row) as usize] >> 32,
                    "{table:?} {row}"
                );
            }
            let rows: BTreeSet<u32> = all.iter().map(|(_, row)| *row).collect();
            assert!(
                all.len() == many && rows.into_iter().eq(0..many as u32),
                "{table:?}: each once"
            );
        };
        index_of(
            Table::ConstIndex,
            &|c| self.consts[c as usize][0] as u32,
            self.consts.len(),
        );
        index_of(
            Table::CodeIndex,
            &|f| functions[f as usize],
            functions.len(),
        );
        let by_name = file.array(Array::ModulesByName, 0).chunks_exact(8);
        let by_name: Vec<(u32, u32)> = by_name
            .map(|two| (u32_at(two, 0), u32_at(two, 4)))
            .collect();
        let of = |m: usize| {
            (
                (self.hashes[self.modules[m][module::NAME] as usize] >> 32) as u32,
                m as u32,
            )
        };
        let mut want: Vec<(u32, u32)> = (0..self.modules.len()).map(of).collect();
        want.sort_unstable();
        assert_eq!(by_name, want);
        for m in 0..self.modules.len() {
            self.has_its_flags(m, !file.pieces(Table::Ilean).is_empty());
        }
        self.functions = functions;
    }

    /// The flags of the module `m`, by its official files themselves.
    fn has_its_flags(&self, m: usize, has_ileans: bool) {
        let row = &self.modules[m];
        let is_module = row[module::FLAGS] & module::IS_MODULE != 0;
        let has_ilean = has_ileans && slean_pack::ilean::of_row(&self.pack, m as u32).is_some();
        // (functions in another order than that of their names' hashes)
        let entries = [&row[module::ENTRIES..][..3], &row[module::CODE..][..2]].concat();
        let is_out_of_order = entries.into_iter().any(|code| {
            let its = self.functions_of(or_none(code));
            let hashes: Vec<u64> = its.into_iter().map(|n| self.hashes[n as usize]).collect();
            hashes.windows(2).any(|two| two[0] >= two[1])
        });
        // (its extra names: functions of it, and outside the module system all of those that aren't constants there; and none of its constants has another's name)
        let code = if is_module {
            row[module::CODE + 1]
        } else {
            row[module::ENTRIES]
        };
        let functions: HashSet<u32> = self.functions_of(or_none(code)).into_iter().collect();
        let mut is_first = true;
        let has_others = self.parts.iter().filter(|p| p[0] == m as u64).any(|p| {
            let level = p[1] as usize;
            // (the first one says it; a module's code has another head)
            assert!(
                !is_first || (p[2] >> 16 != 0) == is_module,
                "module {m}, level {level}"
            );
            is_first = false;
            let consts = if level < 3 {
                self.consts_of(m)[level].clone()
            } else {
                0..0
            };
            let n = consts.len();
            let its: HashSet<u32> = consts.map(|c| self.consts[c][0] as u32).collect();
            let extra: HashSet<u32> = self.lists[p[6] as usize].iter().copied().collect();
            let is = match (level, is_module) {
                (3, _) | (4, false) => return false,
                (4, true) => extra == functions,
                (_, true) => extra
                    .iter()
                    .all(|n| functions.contains(n) || its.contains(n)),
                (_, false) => {
                    let all: HashSet<u32> = extra.union(&its).copied().collect();
                    extra.is_subset(&functions) && functions.is_subset(&all)
                }
            };
            !is || its.len() != n
        });
        let flags = [is_module, has_ilean, is_out_of_order, has_others];
        let flags = flags
            .into_iter()
            .zip(0..)
            .map(|(is, bit)| u32::from(is) << bit)
            .sum::<u32>();
        assert_eq!(row[module::FLAGS], flags, "module {m}");
    }

    /// No table has two rows that say the same.
    fn has_each_once(&self) {
        fn once<T: std::fmt::Debug>(what: &str, rows: &[T]) {
            let all: HashSet<String> = rows.iter().map(|row| format!("{row:?}")).collect();
            assert_eq!(all.len(), rows.len(), "{what}");
        }
        once("names", &self.names);
        once("strings", &self.strs);
        once("levels", &self.levels);
        once("lists of levels", &self.level_lists);
        once("expressions", &self.exprs);
        once("numbers", &self.nats);
        once("values", &self.values);
        once("lists", &self.lists);
        assert!(
            self.nats
                .iter()
                .all(|n| n.last() != Some(&0) && n.len() > 8),
            "from 2^64 on"
        );
        let tables = TermTables::of(&self.pack).unwrap();
        once(
            "metadata",
            &(0..self.of_bytes[0])
                .map(|r| tables.mdata(r).unwrap())
                .collect::<Vec<_>>(),
        );
        once(
            "syntax",
            &(0..self.of_bytes[1])
                .map(|r| tables.syntax(r).unwrap())
                .collect::<Vec<_>>(),
        );
    }

    fn count(&self, table: Table) -> usize {
        match table {
            Table::Name => self.names.len(),
            Table::Str => self.strs.len(),
            Table::Level => self.levels.len(),
            Table::Levels => self.level_lists.len(),
            Table::Expr => self.exprs.len(),
            Table::Nat => self.nats.len(),
            Table::MData => self.of_bytes[0] as usize,
            Table::Syntax => self.of_bytes[1] as usize,
            Table::Value => self.values.len(),
            Table::List => self.lists.len(),
            _ => 0,
        }
    }
}

/// A module's own file, gone through beside the library's: which row of that each of its rows is.
struct Beside<'a> {
    own: &'a Rows,
    all: &'a Rows,
    is: [Vec<u32>; 10],
    todo: Vec<(Table, u32, u32)>,
}

impl Beside<'_> {
    /// The row `own` of the module's file has to be the row `all` of the library's, and what hangs from it.
    fn row(&mut self, table: Table, own: u32, all: u32) {
        let is = &mut self.is[table as usize][own as usize];
        if *is == NONE {
            *is = all;
            self.todo.push((table, own, all));
        }
        assert_eq!(*is, all, "{table:?} {own}");
    }

    fn none_or(&mut self, table: Table, own: u32, all: u32) {
        assert_eq!(own == NONE, all == NONE);
        if own != NONE {
            self.row(table, own, all);
        }
    }

    fn done(&mut self) {
        while let Some((table, own, all)) = self.todo.pop() {
            self.compare(table, own, all);
        }
    }

    fn compare(&mut self, table: Table, own: u32, all: u32) {
        let (a, z) = (self.own, self.all);
        let (i, j) = (own as usize, all as usize);
        let differ = || -> ! { panic!("{table:?} {own} is another one than {all}") };
        match table {
            Table::Name => match (a.names[i], z.names[j]) {
                (NameView::Anonymous, NameView::Anonymous) => {}
                (NameView::Str(p, s), NameView::Str(q, t)) => {
                    self.row(Table::Name, p.0, q.0);
                    self.row(Table::Str, s.0, t.0);
                }
                (NameView::Num(p, NameNumber::Big(s)), NameView::Num(q, NameNumber::Big(t))) => {
                    self.row(Table::Name, p.0, q.0);
                    self.row(Table::Str, s.0, t.0);
                }
                (
                    NameView::Num(p, NameNumber::Small(m)),
                    NameView::Num(q, NameNumber::Small(n)),
                ) if m == n => {
                    self.row(Table::Name, p.0, q.0);
                }
                _ => differ(),
            },
            Table::Str => assert_eq!(a.strs[i], z.strs[j]),
            Table::Nat => assert_eq!(a.nats[i], z.nats[j]),
            Table::Level => match (a.levels[i], z.levels[j]) {
                (LevelView::Zero, LevelView::Zero) => {}
                (LevelView::Succ(x), LevelView::Succ(y)) => self.row(Table::Level, x.0, y.0),
                (LevelView::Max(x, v), LevelView::Max(y, w))
                | (LevelView::IMax(x, v), LevelView::IMax(y, w)) => {
                    self.row(Table::Level, x.0, y.0);
                    self.row(Table::Level, v.0, w.0);
                }
                (LevelView::Param(m), LevelView::Param(n))
                | (LevelView::MVar(m), LevelView::MVar(n)) => {
                    self.row(Table::Name, m.0, n.0);
                }
                _ => differ(),
            },
            Table::Levels | Table::List => {
                let (its, of) = match table {
                    Table::Levels => ((&a.level_lists[i], &z.level_lists[j]), Table::Level),
                    _ => ((&a.lists[i], &z.lists[j]), Table::Name),
                };
                assert_eq!(its.0.len(), its.1.len());
                its.0
                    .iter()
                    .zip(its.1)
                    .for_each(|(x, y)| self.row(of, *x, *y));
            }
            Table::Expr => self.expr(a.exprs[i], z.exprs[j]),
            Table::MData | Table::Syntax => {
                let read = |of: &Rows, row: u32| {
                    let tables = TermTables::of(&of.pack).unwrap();
                    let mut its = Vec::new();
                    let text = match table {
                        Table::MData => format!("{:?}", tables.mdata(row).unwrap()),
                        _ => format!("{:?}", tables.syntax(row).unwrap()),
                    };
                    // (what it refers to: `NameId(7)` and the others, in their order)
                    let mut says = String::new();
                    let mut rest = &text[..];
                    while let Some(at) = rest.find("Id(") {
                        let kind = rest[..at]
                            .rsplit(|c: char| !c.is_alphabetic())
                            .next()
                            .unwrap();
                        let (n, more) = rest[at + 3..].split_once(')').unwrap();
                        let of = match kind {
                            "Name" => Table::Name,
                            "Str" => Table::Str,
                            "Nat" => Table::Nat,
                            "Syntax" => Table::Syntax,
                            _ => panic!("{kind}"),
                        };
                        its.push((of, n.parse::<u32>().unwrap()));
                        says += &rest[..at + 3];
                        rest = more;
                    }
                    (says + rest, its)
                };
                let ((said, its), (says, those)) = (read(a, own), read(z, all));
                assert_eq!(said, says);
                for ((t, x), (_, y)) in its.into_iter().zip(those) {
                    self.row(t, x, y);
                }
            }
            Table::Value => {
                let ((kind, tag, refs, scalars), (k, t, others, s)) = (&a.values[i], &z.values[j]);
                assert_eq!(
                    (kind, tag, refs.len(), scalars),
                    (k, t, others.len(), s),
                    "value {own}"
                );
                for (x, y) in refs.iter().zip(others) {
                    match (*x, *y) {
                        (Ref::Scalar(x), Ref::Scalar(y)) => assert_eq!(x, y),
                        (Ref::Value(x), Ref::Value(y)) | (Ref::Nat(x), Ref::Nat(y)) => {
                            self.row(Table::Value, x, y)
                        }
                        (Ref::Name(x), Ref::Name(y)) => self.row(Table::Name, x, y),
                        (Ref::Level(x), Ref::Level(y)) => self.row(Table::Level, x, y),
                        (Ref::Expr(x), Ref::Expr(y)) => self.row(Table::Expr, x, y),
                        (Ref::Str(x), Ref::Str(y)) => self.row(Table::Str, x, y),
                        _ => differ(),
                    }
                }
            }
            _ => unreachable!("nobody refers to a row of it"),
        }
    }

    fn expr(&mut self, own: ExprView, all: ExprView) {
        // Its kind and its plain numbers, and what it refers to.
        fn says(v: ExprView) -> (String, Vec<(Table, u32)>) {
            let (e, n) = (
                |x: ExprId| (Table::Expr, x.0),
                |x: NameId| (Table::Name, x.0),
            );
            match v {
                ExprView::BVar(k) => (format!("bvar {k}"), vec![]),
                ExprView::FVar(f) => ("fvar".into(), vec![(Table::Name, f.0)]),
                ExprView::MVar(x) => ("mvar".into(), vec![n(x)]),
                ExprView::Sort(l) => ("sort".into(), vec![(Table::Level, l.0)]),
                ExprView::Const(c, ls) => ("const".into(), vec![n(c), (Table::Levels, ls.0)]),
                ExprView::App(f, a) => ("app".into(), vec![e(f), e(a)]),
                ExprView::Lam(x, t, b, i) => (format!("lam {i:?}"), vec![n(x), e(t), e(b)]),
                ExprView::Pi(x, t, b, i) => (format!("pi {i:?}"), vec![n(x), e(t), e(b)]),
                ExprView::Let(x, t, v, b, h) => (format!("let {h}"), vec![n(x), e(t), e(v), e(b)]),
                ExprView::Nat(NatValue::Small(k)) => (format!("nat {k}"), vec![]),
                ExprView::Nat(NatValue::Big(k)) => ("nat".into(), vec![(Table::Nat, k.0)]),
                ExprView::Str(s) => ("str".into(), vec![(Table::Str, s.0)]),
                ExprView::MData(d, x) => ("mdata".into(), vec![(Table::MData, d.0), e(x)]),
                ExprView::Proj(s, k, x) => (format!("proj {k}"), vec![n(s), e(x)]),
            }
        }
        let ((said, its), (says, those)) = (says(own), says(all));
        assert_eq!(said, says);
        for ((table, x), (_, y)) in its.into_iter().zip(those) {
            self.row(table, x, y);
        }
    }
}

/// Holds the library's file `library` beside its modules' own files `own`, each with the package that it's to be of: what hangs from each module's constants, its
/// official files and its row there is what hangs from it here, in the same order, and the library has no row that no module has. How many rows it has.
pub fn same(library: &[u8], own: &[(&str, &[u8])]) -> u64 {
    let all = Rows::of(library);
    assert_eq!(all.modules.len(), own.len());
    // Which of its rows some module has. (Row 0 of these four is there in every file: the anonymous name, the empty string, the level 0, the empty list.)
    let mut has = TEN.map(|t| vec![false; all.count(t)]);
    for t in [Table::Name, Table::Str, Table::Level, Table::Levels] {
        has[t as usize][0] = true;
    }
    let (mut consts, mut parts) = (0, 0);
    for (m, (package, bytes)) in own.iter().enumerate() {
        let own = Rows::of(bytes);
        assert_eq!(own.modules.len(), 1);
        let is = TEN.map(|t| vec![NONE; own.count(t)]);
        let todo = Vec::new();
        let mut both = Beside {
            own: &own,
            all: &all,
            is,
            todo,
        };
        let (a, z) = (&own.modules[0], &all.modules[m]);
        both.row(Table::Name, a[module::NAME], z[module::NAME]);
        assert_eq!(a[module::FLAGS], z[module::FLAGS], "module {m}");
        both.none_or(Table::Value, a[module::IMPORTS], z[module::IMPORTS]);
        assert_eq!(z[module::CONSTS] as usize, consts);
        assert_eq!(a[module::COUNTS..][..3], z[module::COUNTS..][..3]);
        both.row(Table::List, a[module::EXTRA], z[module::EXTRA]);
        for i in (module::ENTRIES..module::ENTRIES + 3).chain(module::CODE..module::CODE + 2) {
            both.none_or(Table::Value, a[i], z[i]);
        }
        // (its own file doesn't say of which package it is)
        assert_eq!(a[module::PACKAGE], 0);
        let of = z[module::PACKAGE] as usize;
        let NameView::Str(NameId::ANONYMOUS, s) = all.names[of] else {
            panic!("a package's name is one part")
        };
        assert_eq!(all.strs[s.0 as usize], package.as_bytes());
        has[Table::Name as usize][of] = true;
        has[Table::Str as usize][s.0 as usize] = true;
        let its = &all.functions[z[module::FUNCTIONS] as usize..][..own.functions.len()];
        own.functions
            .iter()
            .zip(its)
            .for_each(|(x, y)| both.row(Table::Name, *x, *y));
        for (c, d) in own.consts.iter().zip(&all.consts[consts..]) {
            both.row(Table::Name, c[0] as u32, d[0] as u32);
            assert_eq!(c[1], d[1], "its kind and its flags");
            both.row(Table::List, c[2] as u32, d[2] as u32);
            both.row(Table::Expr, c[3] as u32, d[3] as u32);
            for (table, i) in [(Table::Expr, 4), (Table::Value, 5)] {
                // (one more than the row, and 0 for none)
                assert_eq!(c[i] == 0, d[i] == 0);
                if c[i] != 0 {
                    both.row(table, c[i] as u32 - 1, d[i] as u32 - 1);
                }
            }
        }
        consts += own.consts.len();
        for (p, q) in own.parts.iter().zip(&all.parts[parts..]) {
            assert_eq!((q[0], p[0]), (m as u64, 0));
            assert_eq!(
                (p[1], p[2], p[4]),
                (q[1], q[2], q[4]),
                "a level, its flags, its address"
            );
            assert_eq!(own.makers[p[3] as usize], all.makers[q[3] as usize]);
            both.row(Table::Value, p[5] as u32, q[5] as u32);
            both.row(Table::List, p[6] as u32, q[6] as u32);
        }
        parts += own.parts.len();
        both.done();
        let ilean = |of: &Rows, m| slean_pack::ilean::of_row(&of.pack, m);
        assert!(
            ilean(&own, 0) == ilean(&all, m as u32),
            "module {m}'s .ilean"
        );
        for (t, is) in TEN.into_iter().zip(both.is) {
            is.into_iter()
                .filter_map(or_none)
                .for_each(|row| has[t as usize][row as usize] = true);
        }
    }
    assert_eq!((consts, parts), (all.consts.len(), all.parts.len()));
    for t in TEN {
        assert_eq!(
            has[t as usize].iter().position(|has| !has),
            None,
            "a row of {t:?} that no module has"
        );
    }
    TEN.iter().map(|t| all.count(*t) as u64).sum::<u64>() + (consts + parts) as u64
}

/// The tables whose rows others refer to.
const TEN: [Table; 10] = [
    Table::Name,
    Table::Str,
    Table::Level,
    Table::Levels,
    Table::Expr,
    Table::Nat,
    Table::MData,
    Table::Syntax,
    Table::Value,
    Table::List,
];
