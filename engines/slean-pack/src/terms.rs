//! A pack's term tables (spec 017 DEC-9): names, levels and expressions as slean-term's 24-byte
//! node rows, strings, level lists, big naturals, metadata maps and syntax trees, written from a
//! slean-term store whose ids are children first, read back with every index checked where it is
//! followed, and thawed into a slean-term store with the same ids.
//!
//! Sections (row counts in the directory):
//! - `NAME`, `LEVEL`, `EXPR`: 24-byte rows ([`slean_term::NameNode::to_le_bytes`], ...).
//! - `STR`, `LEVELS`, `NAT`: `len + 1` u32 offsets, then the bytes (UTF-8, u32 level ids,
//!   little-endian magnitudes).
//! - `MDATA`, `SYNTAX`: offsets, then one record per metadata map or syntax node (varints: see
//!   [`encode_mdata`], [`encode_syntax`]).

use crate::format::SectionKind;
use crate::raw::{Error, Pack};
use crate::tables::{Most, number};
use crate::write::Section;
use slean_term::{
    BigUint, DataValue, ExprId, ExprView, KVMap, LevelId, LevelNode, LevelView, LevelsId, MDataId,
    NameId, NameNode, NameView, NatId, NatValue, Preresolved, SourceInfo, StrId, Substring,
    SyntaxId, SyntaxNode, Terms, TermsMut,
};

fn put_u32(b: &mut Vec<u8>, v: u32) {
    b.extend_from_slice(&v.to_le_bytes());
}

fn put_var(b: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        b.push((v as u8) | 0x80);
        v >>= 7;
    }
    b.push(v as u8);
}

/// The table `kind` of `items`, each item's end below `most.places` (spec 017 FR71).
fn offsets_section(
    kind: SectionKind,
    most: &Most,
    items: impl Iterator<Item = Vec<u8>>,
) -> Result<Section, Error> {
    let mut offs = vec![0u32];
    let mut data = Vec::new();
    for it in items {
        data.extend_from_slice(&it);
        offs.push(number(kind, data.len(), most.places)?);
    }
    let rows = (offs.len() - 1) as u64;
    let mut b = Vec::with_capacity(offs.len() * 4 + data.len());
    for o in offs {
        put_u32(&mut b, o);
    }
    b.extend_from_slice(&data);
    Ok(Section {
        kind,
        level: 0,
        rows,
        bytes: b,
    })
}

/// The ids in use of a kind: slean-term reserves ids by chunk, the unused tail is holes.
fn live(n: u32, is_hole: impl Fn(u32) -> bool) -> u32 {
    let mut n = n;
    while n > 0 && is_hole(n - 1) {
        n -= 1;
    }
    n
}

fn nat_value(b: &mut Vec<u8>, v: NatValue) {
    match v {
        NatValue::Small(x) => {
            b.push(0);
            put_var(b, x);
        }
        NatValue::Big(n) => {
            b.push(1);
            put_var(b, n.0 as u64);
        }
    }
}

/// A metadata map's record: its entries' count, then each entry's name id, a tag and the value.
pub fn encode_mdata(m: &KVMap) -> Vec<u8> {
    let mut b = Vec::new();
    put_var(&mut b, m.0.len() as u64);
    for (k, v) in &m.0 {
        put_var(&mut b, k.0 as u64);
        match v {
            DataValue::String(s) => {
                b.push(0);
                put_var(&mut b, s.0 as u64);
            }
            DataValue::Bool(x) => {
                b.push(1);
                b.push(*x as u8);
            }
            DataValue::Name(n) => {
                b.push(2);
                put_var(&mut b, n.0 as u64);
            }
            DataValue::Nat(n) => {
                b.push(3);
                nat_value(&mut b, *n);
            }
            DataValue::Int { neg, mag } => {
                b.push(4);
                b.push(*neg as u8);
                nat_value(&mut b, *mag);
            }
            DataValue::Syntax(s) => {
                b.push(5);
                put_var(&mut b, s.0 as u64);
            }
            // A pack's terms are read from files, which have none.
            DataValue::Kept(..) => unreachable!("metadata that only its reader has"),
        }
    }
    b
}

fn substring(b: &mut Vec<u8>, s: &Substring) {
    put_var(b, s.str.0 as u64);
    put_var(b, s.start);
    put_var(b, s.stop);
}

fn source_info(b: &mut Vec<u8>, i: &SourceInfo) {
    match i {
        SourceInfo::Original {
            leading,
            pos,
            trailing,
            end_pos,
        } => {
            b.push(0);
            substring(b, leading);
            put_var(b, *pos);
            substring(b, trailing);
            put_var(b, *end_pos);
        }
        SourceInfo::Synthetic {
            pos,
            end_pos,
            canonical,
        } => {
            b.push(1);
            put_var(b, *pos);
            put_var(b, *end_pos);
            b.push(*canonical as u8);
        }
        SourceInfo::None => b.push(2),
    }
}

/// A syntax node's record: a tag, then its fields (children by id).
pub fn encode_syntax(s: &SyntaxNode) -> Vec<u8> {
    let mut b = Vec::new();
    match s {
        SyntaxNode::Missing => b.push(0),
        SyntaxNode::Node { info, kind, args } => {
            b.push(1);
            source_info(&mut b, info);
            put_var(&mut b, kind.0 as u64);
            put_var(&mut b, args.len() as u64);
            for a in args {
                put_var(&mut b, a.0 as u64);
            }
        }
        SyntaxNode::Atom { info, val } => {
            b.push(2);
            source_info(&mut b, info);
            put_var(&mut b, val.0 as u64);
        }
        SyntaxNode::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => {
            b.push(3);
            source_info(&mut b, info);
            substring(&mut b, raw_val);
            put_var(&mut b, val.0 as u64);
            put_var(&mut b, preresolved.len() as u64);
            for p in preresolved {
                match p {
                    Preresolved::Namespace(n) => {
                        b.push(0);
                        put_var(&mut b, n.0 as u64);
                    }
                    Preresolved::Decl(n, fields) => {
                        b.push(1);
                        put_var(&mut b, n.0 as u64);
                        put_var(&mut b, fields.len() as u64);
                        for f in fields {
                            put_var(&mut b, f.0 as u64);
                        }
                    }
                }
            }
        }
    }
    b
}

/// The term sections of `t`: one builder's store, so its ids are children first; an error for a
/// table whose offsets would not stay below `most` (spec 017 FR71).
pub fn sections<T: Terms>(
    t: &T,
    counts: slean_term::TermCounts,
    most: &Most,
) -> Result<Vec<Section>, Error> {
    let names = live(counts.names, |i| t.name(NameId(i)).to_le_bytes()[0] == 0);
    let levels = live(counts.levels, |i| {
        t.level(LevelId(i)).kind() == slean_term::LevelKind::Hole
    });
    let exprs = live(counts.exprs, |i| t.expr(ExprId(i)).is_hole());
    let rows = |n: u32, f: &dyn Fn(u32) -> [u8; 24]| {
        let mut b = Vec::with_capacity(n as usize * 24);
        for i in 0..n {
            b.extend_from_slice(&f(i));
        }
        b
    };
    Ok(vec![
        Section {
            kind: SectionKind::Name,
            level: 0,
            rows: names as u64,
            bytes: rows(names, &|i| t.name(NameId(i)).to_le_bytes()),
        },
        Section {
            kind: SectionKind::Level,
            level: 0,
            rows: levels as u64,
            bytes: rows(levels, &|i| t.level(LevelId(i)).to_le_bytes()),
        },
        Section {
            kind: SectionKind::Expr,
            level: 0,
            rows: exprs as u64,
            bytes: slean_term::rows::expr_section(t, exprs),
        },
        offsets_section(
            SectionKind::Str,
            most,
            (0..counts.strs).map(|i| t.str(StrId(i)).as_bytes().to_vec()),
        )?,
        offsets_section(
            SectionKind::Levels,
            most,
            (0..counts.level_lists).map(|i| {
                t.levels(LevelsId(i))
                    .iter()
                    .flat_map(|l| l.0.to_le_bytes())
                    .collect()
            }),
        )?,
        offsets_section(
            SectionKind::Nat,
            most,
            (0..counts.nats).map(|i| t.nat(NatId(i)).to_bytes_le()),
        )?,
        offsets_section(
            SectionKind::MData,
            most,
            (0..counts.mdatas).map(|i| encode_mdata(t.mdata(MDataId(i)))),
        )?,
        offsets_section(
            SectionKind::Syntax,
            most,
            (0..counts.syntaxes).map(|i| encode_syntax(t.syntax(SyntaxId(i)))),
        )?,
    ])
}

/// The order a store's rows are written in, by kind: `store[k]` the store's id of each row written
/// (new id → store id), `new[k]` the new id of each of the store's rows (`u32::MAX` for a row
/// written nowhere: an unused slot).
pub struct RowOrder {
    pub store: [Vec<u32>; ORDER_KINDS],
    pub new: [Vec<u32>; ORDER_KINDS],
}

/// [`RowOrder`]'s kinds, in [`TermMap`]'s order.
pub const ORDER_KINDS: usize = 8;
pub const O_STR: usize = 0;
pub const O_NAME: usize = 1;
pub const O_LEVEL: usize = 2;
pub const O_LIST: usize = 3;
pub const O_NAT: usize = 4;
pub const O_SYNTAX: usize = 5;
pub const O_MDATA: usize = 6;
pub const O_EXPR: usize = 7;

impl RowOrder {
    /// The new ids of the store's rows ([`slean_term::Renumber`]).
    pub fn renumbering(&self) -> slean_term::Renumbering<'_> {
        slean_term::Renumbering {
            strs: &self.new[O_STR],
            names: &self.new[O_NAME],
            levels: &self.new[O_LEVEL],
            lists: &self.new[O_LIST],
            nats: &self.new[O_NAT],
            mdatas: &self.new[O_MDATA],
            exprs: &self.new[O_EXPR],
        }
    }

    /// The new id of the store's row `x` of kind `k`.
    fn of(&self, k: usize, x: u32) -> u32 {
        self.new[k][x as usize]
    }
}

/// spec 017 DEC-13: [`sections`] of the store `t` with its rows in the order `o` (each written
/// under its new id, the ids it holds renumbered): the sections of the store that holds the same
/// rows under the new ids.
pub fn sections_renumbered<T: Terms + Sync>(
    t: &T,
    o: &RowOrder,
    most: &Most,
) -> Result<Vec<Section>, Error> {
    use slean_base::concurrency::par_map;
    use slean_base::sync::Mutex;
    use slean_term::{Cold, ExprKind};
    use std::convert::Infallible as Never;
    const CHUNK: usize = 1 << 16;
    let r = o.renumbering();
    // `f` of each row of `order`, in chunks on threads, joined in order.
    fn chunked<R: Send>(order: &[u32], f: impl Fn(&[u32]) -> R + Sync) -> Vec<R> {
        par_map(order.len().div_ceil(CHUNK), |c| {
            f(&order[c * CHUNK..((c + 1) * CHUNK).min(order.len())])
        })
    }
    // `f` writing the rows of each chunk of `order` (`len` bytes each) in place in one buffer
    // (with room for `extra` bytes more), on threads; what each chunk's `f` gives.
    fn fill<R: Send>(
        order: &[u32],
        len: usize,
        extra: usize,
        f: impl Fn(&[u32], &mut [u8]) -> R + Sync,
    ) -> (Vec<u8>, Vec<R>) {
        let mut b = Vec::with_capacity(order.len() * len + extra);
        b.resize(order.len() * len, 0);
        let slots: Vec<_> = b
            .chunks_mut(CHUNK * len)
            .map(|c| Mutex::new(Some(c)))
            .collect();
        let got = par_map(slots.len(), |c| {
            let out = slots[c].lock().unwrap_or_else(|e| e.into_inner()).take();
            f(
                &order[c * CHUNK..((c + 1) * CHUNK).min(order.len())],
                out.expect("a chunk"),
            )
        });
        drop(slots);
        (b, got)
    }
    let rows = |order: &[u32], f: &(dyn Fn(u32) -> [u8; 24] + Sync)| {
        let fill_rows = |xs: &[u32], out: &mut [u8]| {
            for (&x, row) in xs.iter().zip(out.chunks_exact_mut(24)) {
                row.copy_from_slice(&f(x));
            }
        };
        fill(order, 24, 0, fill_rows).0
    };
    let items = |order: &[u32], f: &(dyn Fn(u32) -> Vec<u8> + Sync)| {
        let parts = chunked(order, |xs| xs.iter().map(|&x| f(x)).collect::<Vec<_>>());
        parts.into_iter().flatten()
    };
    let ids = IdMaps::<Never> {
        str: &|x| Ok(StrId(o.of(O_STR, x.0))),
        name: &|x| Ok(NameId(o.of(O_NAME, x.0))),
        nat: &|x| Ok(NatId(o.of(O_NAT, x.0))),
        syntax: &|x| Ok(SyntaxId(o.of(O_SYNTAX, x.0))),
    };
    fn never<T>(e: std::convert::Infallible) -> T {
        match e {}
    }
    let [strs, names, levels, lists, nats, syntaxes, mdatas, exprs] = &o.store;
    // spec 017 DEC-11: the expression rows, then the cold table of those that have cold fields
    // (room for every row to have them).
    let n = exprs.len() as u32;
    let room = slean_term::rows::section_len(n, n) - exprs.len() * slean_term::rows::ROW;
    let (mut expr_bytes, colds) = fill(exprs, slean_term::rows::ROW, room, |xs, out| {
        let mut cold = Vec::new();
        let rows = out.chunks_exact_mut(slean_term::rows::ROW);
        for (i, (&x, row)) in xs.iter().zip(rows).enumerate() {
            let node = t.expr(ExprId(x));
            row.copy_from_slice(&node.renumbered(&r).to_le_bytes());
            if matches!(
                node.kind(),
                ExprKind::Lam | ExprKind::Pi | ExprKind::Let | ExprKind::Proj
            ) {
                cold.push((i as u32, t.cold(ExprId(x)).renumbered(node.kind(), &r)));
            }
        }
        cold
    });
    let mut cold: Vec<(u32, Cold)> = Vec::new();
    for (c, cs) in colds.into_iter().enumerate() {
        let start = (c * CHUNK) as u32;
        cold.extend(cs.into_iter().map(|(i, k)| (start + i, k)));
    }
    slean_term::rows::push_cold_table(&mut expr_bytes, n, &cold);
    Ok(vec![
        Section {
            kind: SectionKind::Name,
            level: 0,
            rows: names.len() as u64,
            bytes: rows(names, &|x| t.name(NameId(x)).renumbered(&r).to_le_bytes()),
        },
        Section {
            kind: SectionKind::Level,
            level: 0,
            rows: levels.len() as u64,
            bytes: rows(levels, &|x| {
                t.level(LevelId(x)).renumbered(&r).to_le_bytes()
            }),
        },
        Section {
            kind: SectionKind::Expr,
            level: 0,
            rows: exprs.len() as u64,
            bytes: expr_bytes,
        },
        offsets_section(
            SectionKind::Str,
            most,
            items(strs, &|x| t.str(StrId(x)).as_bytes().to_vec()),
        )?,
        offsets_section(
            SectionKind::Levels,
            most,
            items(lists, &|x| {
                t.levels(LevelsId(x))
                    .iter()
                    .flat_map(|l| o.of(O_LEVEL, l.0).to_le_bytes())
                    .collect()
            }),
        )?,
        offsets_section(
            SectionKind::Nat,
            most,
            items(nats, &|x| t.nat(NatId(x)).to_bytes_le()),
        )?,
        offsets_section(
            SectionKind::MData,
            most,
            items(mdatas, &|x| {
                encode_mdata(&ids.kvmap(t.mdata(MDataId(x)).clone()).unwrap_or_else(never))
            }),
        )?,
        offsets_section(
            SectionKind::Syntax,
            most,
            items(syntaxes, &|x| {
                encode_syntax(
                    &ids.syntax(t.syntax(SyntaxId(x)).clone())
                        .unwrap_or_else(never),
                )
            }),
        )?,
    ])
}

/// The ids a metadata map or a syntax tree holds, mapped by kind: a pack's own ids to a store's
/// ([`TermTables::thaw_into`]), or a store's to the order its pack writes them
/// ([`sections_renumbered`]).
struct IdMaps<'a, E> {
    str: &'a (dyn Fn(StrId) -> Result<StrId, E> + Sync),
    name: &'a (dyn Fn(NameId) -> Result<NameId, E> + Sync),
    nat: &'a (dyn Fn(NatId) -> Result<NatId, E> + Sync),
    syntax: &'a (dyn Fn(SyntaxId) -> Result<SyntaxId, E> + Sync),
}

impl<E> IdMaps<'_, E> {
    fn nat_value(&self, v: NatValue) -> Result<NatValue, E> {
        Ok(match v {
            NatValue::Small(k) => NatValue::Small(k),
            NatValue::Big(x) => NatValue::Big((self.nat)(x)?),
        })
    }

    fn substring(&self, x: Substring) -> Result<Substring, E> {
        Ok(Substring {
            str: (self.str)(x.str)?,
            ..x
        })
    }

    fn info(&self, x: SourceInfo) -> Result<SourceInfo, E> {
        Ok(match x {
            SourceInfo::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => SourceInfo::Original {
                leading: self.substring(leading)?,
                pos,
                trailing: self.substring(trailing)?,
                end_pos,
            },
            other => other,
        })
    }

    fn syntax(&self, v: SyntaxNode) -> Result<SyntaxNode, E> {
        Ok(match v {
            SyntaxNode::Missing => SyntaxNode::Missing,
            SyntaxNode::Node { info, kind, args } => SyntaxNode::Node {
                info: self.info(info)?,
                kind: (self.name)(kind)?,
                args: args
                    .into_iter()
                    .map(|a| (self.syntax)(a))
                    .collect::<Result<_, _>>()?,
            },
            SyntaxNode::Atom { info, val } => SyntaxNode::Atom {
                info: self.info(info)?,
                val: (self.str)(val)?,
            },
            SyntaxNode::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => SyntaxNode::Ident {
                info: self.info(info)?,
                raw_val: self.substring(raw_val)?,
                val: (self.name)(val)?,
                preresolved: preresolved
                    .into_iter()
                    .map(|p| {
                        Ok(match p {
                            Preresolved::Namespace(x) => Preresolved::Namespace((self.name)(x)?),
                            Preresolved::Decl(x, fields) => Preresolved::Decl(
                                (self.name)(x)?,
                                fields
                                    .into_iter()
                                    .map(|f| (self.str)(f))
                                    .collect::<Result<_, _>>()?,
                            ),
                        })
                    })
                    .collect::<Result<_, E>>()?,
            },
        })
    }

    fn kvmap(&self, KVMap(kvs): KVMap) -> Result<KVMap, E> {
        Ok(KVMap(
            kvs.into_iter()
                .map(|(k, v)| {
                    Ok((
                        (self.name)(k)?,
                        match v {
                            DataValue::String(x) => DataValue::String((self.str)(x)?),
                            DataValue::Bool(x) => DataValue::Bool(x),
                            DataValue::Name(x) => DataValue::Name((self.name)(x)?),
                            DataValue::Nat(x) => DataValue::Nat(self.nat_value(x)?),
                            DataValue::Int { neg, mag } => DataValue::Int {
                                neg,
                                mag: self.nat_value(mag)?,
                            },
                            DataValue::Syntax(x) => DataValue::Syntax((self.syntax)(x)?),
                            DataValue::Kept(by, n) => DataValue::Kept(by, n),
                        },
                    ))
                })
                .collect::<Result<_, E>>()?,
        ))
    }
}

/// A table of `len + 1` u32 offsets followed by its data.
#[derive(Clone, Copy)]
struct Offsets<'a> {
    offsets: &'a [u8],
    data: &'a [u8],
    len: u32,
    kind: SectionKind,
}

impl<'a> Offsets<'a> {
    fn of(pack: &'a Pack, kind: SectionKind) -> Result<Offsets<'a>, Error> {
        let (b, n) = pack.section(kind)?;
        let n = u32::try_from(n).map_err(|_| Error::Cut { table: kind })?;
        let off_len = (n as usize + 1) * 4;
        if off_len > b.len() {
            return Err(Error::Truncated("offsets"));
        }
        let (offsets, data) = b.split_at(off_len);
        // spec 017 FR71: the last row's end is the data's: offsets cut to 32 bits, those of a
        // table past 4 GiB, are of other bytes and look like any others.
        let end = u32::from_le_bytes(offsets[off_len - 4..].try_into().expect("4 bytes"));
        if end as usize != data.len() {
            return Err(Error::Cut { table: kind });
        }
        Ok(Offsets {
            offsets,
            data,
            len: n,
            kind,
        })
    }

    fn get(&self, id: u32) -> Result<&'a [u8], Error> {
        if id >= self.len {
            return Err(Error::Row {
                table: self.kind,
                id: id as u64,
                len: self.len as u64,
            });
        }
        let at = |i: usize| {
            u32::from_le_bytes(self.offsets[i * 4..i * 4 + 4].try_into().expect("4 bytes")) as usize
        };
        let (s, e) = (at(id as usize), at(id as usize + 1));
        self.data.get(s..e).ok_or_else(|| Error::Range {
            table: self.kind,
            id: id as u64,
        })
    }
}

/// A record being decoded: varints and bytes, every read checked.
struct Rec<'a> {
    b: &'a [u8],
    at: usize,
    table: SectionKind,
    id: u32,
}

impl Rec<'_> {
    fn err(&self) -> Error {
        Error::Range {
            table: self.table,
            id: self.id as u64,
        }
    }

    fn byte(&mut self) -> Result<u8, Error> {
        let v = *self.b.get(self.at).ok_or_else(|| self.err())?;
        self.at += 1;
        Ok(v)
    }

    fn var(&mut self) -> Result<u64, Error> {
        let mut v = 0u64;
        for shift in (0..64).step_by(7) {
            let c = self.byte()?;
            // (the tenth byte holds the 64th bit alone)
            if shift == 63 && c > 1 {
                break;
            }
            v |= ((c & 0x7f) as u64) << shift;
            if c & 0x80 == 0 {
                return Ok(v);
            }
        }
        Err(self.err())
    }

    fn id(&mut self, len: u32) -> Result<u32, Error> {
        let v = self.var()?;
        if v >= len as u64 {
            return Err(Error::Ref {
                table: self.table,
                id: self.id as u64,
                word: v,
            });
        }
        Ok(v as u32)
    }

    fn done(&self) -> Result<(), Error> {
        if self.at == self.b.len() {
            Ok(())
        } else {
            Err(self.err())
        }
    }
}

/// A pack's expression rows (spec 017 DEC-11): the 16-byte rows and their cold table, or the
/// 24-byte rows of packs written before them, told apart by their length.
#[derive(Clone, Copy)]
enum ExprRows<'a> {
    Split(slean_term::rows::ExprSection<'a>),
    V2(&'a [u8]),
}

impl<'a> ExprRows<'a> {
    fn of(pack: &'a Pack) -> Result<(ExprRows<'a>, u32), Error> {
        let (b, n) = pack.section(SectionKind::Expr)?;
        let n32 = u32::try_from(n).map_err(|_| Error::Truncated("expression rows"))?;
        let rows = if (n as usize).checked_mul(24) == Some(b.len()) {
            ExprRows::V2(b)
        } else {
            ExprRows::Split(
                slean_term::rows::ExprSection::parse(b, n32)
                    .map_err(|_| Error::Truncated("expression rows"))?,
            )
        };
        Ok((rows, n32))
    }

    /// Expression `i`'s view as its row says, each id it holds checked by `c` as it is decoded
    /// (a row of the old layout decoded, then its view's split row: [`slean_term::rows::split_view`]).
    #[inline]
    fn view_checked<C: slean_term::RowCheck>(&self, i: u32, c: &C) -> Result<ExprView, C::Error> {
        match self {
            ExprRows::Split(s) => s.view_checked(i, c),
            ExprRows::V2(b) => {
                let v = slean_term::rows_v2::row_view(row(b, i)).ok_or_else(|| c.malformed())?;
                let (r, cold) = slean_term::rows::split_view(&v);
                slean_term::ExprNode::view_row_checked(&r, cold, c)
            }
        }
    }
}

/// A pack's term tables, read with every index checked.
#[derive(Clone, Copy)]
pub struct TermTables<'a> {
    names: &'a [u8],
    levels: &'a [u8],
    exprs: ExprRows<'a>,
    strs: Offsets<'a>,
    lists: Offsets<'a>,
    nats: Offsets<'a>,
    mdatas: Offsets<'a>,
    syntaxes: Offsets<'a>,
    pub n_names: u32,
    pub n_levels: u32,
    pub n_exprs: u32,
}

fn rows_of(pack: &Pack, kind: SectionKind) -> Result<(&[u8], u32), Error> {
    let (b, n) = pack.section(kind)?;
    let n32 = u32::try_from(n).map_err(|_| Error::Truncated("term rows"))?;
    if (n as usize).checked_mul(24) != Some(b.len()) {
        return Err(Error::Truncated("term rows"));
    }
    Ok((b, n32))
}

fn row(b: &[u8], i: u32) -> &[u8; 24] {
    b[i as usize * 24..i as usize * 24 + 24]
        .try_into()
        .expect("24 bytes")
}

impl<'a> TermTables<'a> {
    pub fn of(pack: &'a Pack) -> Result<TermTables<'a>, Error> {
        let (names, n_names) = rows_of(pack, SectionKind::Name)?;
        let (levels, n_levels) = rows_of(pack, SectionKind::Level)?;
        let (exprs, n_exprs) = ExprRows::of(pack)?;
        Ok(TermTables {
            names,
            levels,
            exprs,
            strs: Offsets::of(pack, SectionKind::Str)?,
            lists: Offsets::of(pack, SectionKind::Levels)?,
            nats: Offsets::of(pack, SectionKind::Nat)?,
            mdatas: Offsets::of(pack, SectionKind::MData)?,
            syntaxes: Offsets::of(pack, SectionKind::Syntax)?,
            n_names,
            n_levels,
            n_exprs,
        })
    }

    /// The number of strings, level lists, big naturals, metadata maps and syntax nodes.
    pub fn side_counts(&self) -> [u32; 5] {
        [
            self.strs.len,
            self.lists.len,
            self.nats.len,
            self.mdatas.len,
            self.syntaxes.len,
        ]
    }

    fn bad(table: SectionKind, id: u32, word: u64) -> Error {
        Error::Ref {
            table,
            id: id as u64,
            word,
        }
    }

    fn check_row(table: SectionKind, id: u32, len: u32) -> Result<(), Error> {
        if id >= len {
            return Err(Error::Row {
                table,
                id: id as u64,
                len: len as u64,
            });
        }
        Ok(())
    }

    /// Checks that `id` is a valid row of the `Name` table.
    pub fn check_name(&self, id: u32) -> Result<(), Error> {
        Self::check_row(SectionKind::Name, id, self.n_names)
    }

    /// Checks that `id` is a valid row of the `Level` table.
    pub fn check_level(&self, id: u32) -> Result<(), Error> {
        Self::check_row(SectionKind::Level, id, self.n_levels)
    }

    /// Checks that `id` is a valid row of the `Expr` table.
    pub fn check_expr(&self, id: u32) -> Result<(), Error> {
        Self::check_row(SectionKind::Expr, id, self.n_exprs)
    }

    /// Checks that `id` is a valid row of the `Str` table.
    pub fn check_str(&self, id: u32) -> Result<(), Error> {
        Self::check_row(SectionKind::Str, id, self.strs.len)
    }

    /// Checks that any term-table index carried by `r` lies within its table.
    pub fn check_ref(&self, r: crate::format::Ref) -> Result<(), Error> {
        match r {
            crate::format::Ref::Name(n) => self.check_name(n),
            crate::format::Ref::Level(l) => self.check_level(l),
            crate::format::Ref::Expr(e) => self.check_expr(e),
            crate::format::Ref::Str(s) => self.check_str(s),
            _ => Ok(()),
        }
    }

    /// Name `id`'s node: its prefix an earlier name, its string a string of the table.
    pub fn name(&self, id: u32) -> Result<NameNode, Error> {
        let t = SectionKind::Name;
        Self::check_row(t, id, self.n_names)?;
        let n = NameNode::from_le_bytes(row(self.names, id)).ok_or_else(|| Self::bad(t, id, 0))?;
        match n.view() {
            NameView::Anonymous => {}
            NameView::Str(p, s) => {
                if p.0 >= id {
                    return Err(Self::bad(t, id, p.0 as u64));
                }
                Self::check_row(SectionKind::Str, s.0, self.strs.len)?;
            }
            NameView::Num(p, _) => {
                if p.0 >= id {
                    return Err(Self::bad(t, id, p.0 as u64));
                }
            }
        }
        Ok(n)
    }

    /// Level `id`: its sublevels earlier levels, its names names of the table.
    pub fn level(&self, id: u32) -> Result<LevelView, Error> {
        let t = SectionKind::Level;
        Self::check_row(t, id, self.n_levels)?;
        let n =
            LevelNode::from_le_bytes(row(self.levels, id)).ok_or_else(|| Self::bad(t, id, 0))?;
        let v = n.view();
        let earlier = |l: LevelId| {
            if l.0 >= id {
                Err(Self::bad(t, id, l.0 as u64))
            } else {
                Ok(())
            }
        };
        match v {
            LevelView::Zero => {}
            LevelView::Succ(a) => earlier(a)?,
            LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                earlier(a)?;
                earlier(b)?;
            }
            LevelView::Param(n) | LevelView::MVar(n) => {
                Self::check_row(SectionKind::Name, n.0, self.n_names)?
            }
        }
        Ok(v)
    }

    /// Expression `id`: its subexpressions earlier expressions, its other indices in their
    /// tables' ranges.
    pub fn expr(&self, id: u32) -> Result<ExprView, Error> {
        Self::check_row(SectionKind::Expr, id, self.n_exprs)?;
        self.exprs.view_checked(id, &ExprChecks { id, t: self })
    }

    /// How many names, strings and expressions the pack holds.
    pub fn rows(&self) -> (u32, u32, u32) {
        (self.n_names, self.strs.len, self.n_exprs)
    }

    /// String `id`, UTF-8 checked.
    pub fn str(&self, id: u32) -> Result<&'a str, Error> {
        let b = self.strs.get(id)?;
        std::str::from_utf8(b).map_err(|_| Self::bad(SectionKind::Str, id, 0))
    }

    /// Level list `id`: each a level of the table.
    pub fn levels(&self, id: u32) -> Result<Vec<LevelId>, Error> {
        let b = self.lists.get(id)?;
        if b.len() % 4 != 0 {
            return Err(Error::Range {
                table: SectionKind::Levels,
                id: id as u64,
            });
        }
        b.chunks_exact(4)
            .map(|c| {
                let l = u32::from_le_bytes(c.try_into().expect("4 bytes"));
                Self::check_row(SectionKind::Level, l, self.n_levels).map(|_| LevelId(l))
            })
            .collect()
    }

    /// Big natural `id`.
    pub fn nat(&self, id: u32) -> Result<BigUint, Error> {
        Ok(BigUint::from_bytes_le(self.nats.get(id)?))
    }

    fn rec(&self, o: &Offsets<'a>, id: u32) -> Result<Rec<'a>, Error> {
        Ok(Rec {
            b: o.get(id)?,
            at: 0,
            table: o.kind,
            id,
        })
    }

    fn nat_value(&self, r: &mut Rec<'_>) -> Result<NatValue, Error> {
        Ok(match r.byte()? {
            0 => NatValue::Small(r.var()?),
            1 => NatValue::Big(NatId(r.id(self.nats.len)?)),
            _ => return Err(r.err()),
        })
    }

    /// Metadata map `id`, every id in it checked.
    pub fn mdata(&self, id: u32) -> Result<KVMap, Error> {
        let mut r = self.rec(&self.mdatas, id)?;
        let n = r.var()?;
        let mut out = Vec::new();
        for _ in 0..n {
            let k = NameId(r.id(self.n_names)?);
            let v = match r.byte()? {
                0 => DataValue::String(StrId(r.id(self.strs.len)?)),
                1 => DataValue::Bool(r.byte()? != 0),
                2 => DataValue::Name(NameId(r.id(self.n_names)?)),
                3 => DataValue::Nat(self.nat_value(&mut r)?),
                4 => {
                    let neg = r.byte()? != 0;
                    DataValue::Int {
                        neg,
                        mag: self.nat_value(&mut r)?,
                    }
                }
                5 => DataValue::Syntax(SyntaxId(r.id(self.syntaxes.len)?)),
                _ => return Err(r.err()),
            };
            out.push((k, v));
        }
        r.done()?;
        Ok(KVMap(out))
    }

    fn substring(&self, r: &mut Rec<'_>) -> Result<Substring, Error> {
        Ok(Substring {
            str: StrId(r.id(self.strs.len)?),
            start: r.var()?,
            stop: r.var()?,
        })
    }

    fn source_info(&self, r: &mut Rec<'_>) -> Result<SourceInfo, Error> {
        Ok(match r.byte()? {
            0 => {
                let leading = self.substring(r)?;
                let pos = r.var()?;
                let trailing = self.substring(r)?;
                SourceInfo::Original {
                    leading,
                    pos,
                    trailing,
                    end_pos: r.var()?,
                }
            }
            1 => SourceInfo::Synthetic {
                pos: r.var()?,
                end_pos: r.var()?,
                canonical: r.byte()? != 0,
            },
            2 => SourceInfo::None,
            _ => return Err(r.err()),
        })
    }

    /// Syntax node `id`: its children earlier nodes, every other id checked.
    pub fn syntax(&self, id: u32) -> Result<SyntaxNode, Error> {
        let mut r = self.rec(&self.syntaxes, id)?;
        let node = match r.byte()? {
            0 => SyntaxNode::Missing,
            1 => {
                let info = self.source_info(&mut r)?;
                let kind = NameId(r.id(self.n_names)?);
                let n = r.var()?;
                let mut args = Vec::new();
                for _ in 0..n {
                    args.push(SyntaxId(r.id(id)?));
                }
                SyntaxNode::Node { info, kind, args }
            }
            2 => {
                let info = self.source_info(&mut r)?;
                SyntaxNode::Atom {
                    info,
                    val: StrId(r.id(self.strs.len)?),
                }
            }
            3 => {
                let info = self.source_info(&mut r)?;
                let raw_val = self.substring(&mut r)?;
                let val = NameId(r.id(self.n_names)?);
                let n = r.var()?;
                let mut preresolved = Vec::new();
                for _ in 0..n {
                    preresolved.push(match r.byte()? {
                        0 => Preresolved::Namespace(NameId(r.id(self.n_names)?)),
                        1 => {
                            let ns = NameId(r.id(self.n_names)?);
                            let k = r.var()?;
                            let mut fields = Vec::new();
                            for _ in 0..k {
                                fields.push(StrId(r.id(self.strs.len)?));
                            }
                            Preresolved::Decl(ns, fields)
                        }
                        _ => return Err(r.err()),
                    });
                }
                SyntaxNode::Ident {
                    info,
                    raw_val,
                    val,
                    preresolved,
                }
            }
            _ => return Err(r.err()),
        };
        r.done()?;
        Ok(node)
    }

    /// Interns every table into `b`, a store that holds only what a fresh store holds, kind by
    /// kind in id order; every row must get its own id back (a pack's tables are one store's,
    /// deduplicated and children first), else the pack is refused.
    pub fn thaw(&self, b: &mut impl TermsMut) -> Result<(), Error> {
        let m = self.thaw_into(b)?;
        let same = |table: SectionKind, ids: &mut dyn Iterator<Item = u32>| {
            for (want, got) in ids.enumerate() {
                if want as u32 != got {
                    return Err(Error::Ref {
                        table,
                        id: want as u64,
                        word: got as u64,
                    });
                }
            }
            Ok(())
        };
        same(SectionKind::Str, &mut m.strs.iter().map(|x| x.0))?;
        same(SectionKind::Name, &mut m.names.iter().map(|x| x.0))?;
        same(SectionKind::Level, &mut m.levels.iter().map(|x| x.0))?;
        same(SectionKind::Levels, &mut m.lists.iter().map(|x| x.0))?;
        same(SectionKind::Nat, &mut m.nats.iter().map(|x| x.0))?;
        same(SectionKind::Syntax, &mut m.syntaxes.iter().map(|x| x.0))?;
        same(SectionKind::MData, &mut m.mdatas.iter().map(|x| x.0))?;
        same(SectionKind::Expr, &mut m.exprs.iter().map(|x| x.0))
    }

    /// Interns every table into `b` (any store: a package pack's merge interns one module
    /// pack after another), kind by kind in id order, each row's references through the ids its
    /// children got: the ids every row got, by table.
    pub fn thaw_into(&self, b: &mut impl TermsMut) -> Result<TermMap, Error> {
        self.thaw_kinds(b, true)
    }

    /// spec 017 DEC-9: every table but the expressions interned into `b` (an empty store), kind
    /// by kind in id order, each getting its own id back: the store a frozen store over the
    /// pack's expression rows completes (slean-term's `Store::freeze_over_expr_rows`).
    pub fn thaw_side(&self, b: &mut impl TermsMut) -> Result<(), Error> {
        let m = self.thaw_kinds(b, false)?;
        let same = |table: SectionKind, ids: &mut dyn Iterator<Item = u32>| {
            for (want, got) in ids.enumerate() {
                if want as u32 != got {
                    return Err(Error::Ref {
                        table,
                        id: want as u64,
                        word: got as u64,
                    });
                }
            }
            Ok(())
        };
        same(SectionKind::Str, &mut m.strs.iter().map(|x| x.0))?;
        same(SectionKind::Name, &mut m.names.iter().map(|x| x.0))?;
        same(SectionKind::Level, &mut m.levels.iter().map(|x| x.0))?;
        same(SectionKind::Levels, &mut m.lists.iter().map(|x| x.0))?;
        same(SectionKind::Nat, &mut m.nats.iter().map(|x| x.0))?;
        same(SectionKind::Syntax, &mut m.syntaxes.iter().map(|x| x.0))?;
        same(SectionKind::MData, &mut m.mdatas.iter().map(|x| x.0))
    }

    /// [`TermTables::thaw_into`] of every table but the expressions (any store: a closure that
    /// leanchecker reads from several packs decodes the first with its own ids, [`Self::thaw_side`],
    /// and the others through the ids their rows got here): the ids every row got, by table.
    pub fn thaw_side_into(&self, b: &mut impl TermsMut) -> Result<TermMap, Error> {
        self.thaw_kinds(b, false)
    }

    /// [`TermTables::thaw_into`], the expressions too when `exprs`.
    fn thaw_kinds(&self, b: &mut impl TermsMut, exprs: bool) -> Result<TermMap, Error> {
        fn at<T: Copy>(v: &[T], table: SectionKind, id: u32) -> Result<T, Error> {
            v.get(id as usize).copied().ok_or_else(|| Error::Row {
                table,
                id: id as u64,
                len: v.len() as u64,
            })
        }
        let mut m = TermMap {
            strs: Vec::with_capacity(self.strs.len as usize),
            names: Vec::with_capacity(self.n_names as usize),
            levels: Vec::with_capacity(self.n_levels as usize),
            lists: Vec::with_capacity(self.lists.len as usize),
            nats: Vec::with_capacity(self.nats.len as usize),
            syntaxes: Vec::with_capacity(self.syntaxes.len as usize),
            mdatas: Vec::with_capacity(self.mdatas.len as usize),
            exprs: if exprs {
                Vec::with_capacity(self.n_exprs as usize)
            } else {
                Vec::new()
            },
        };
        for i in 0..self.strs.len {
            m.strs.push(b.intern_str(self.str(i)?));
        }
        let s = |m: &TermMap, x: StrId| at(&m.strs, SectionKind::Str, x.0).map(Some);
        for i in 0..self.n_names {
            let v = match self.name(i)?.view() {
                NameView::Anonymous => NameView::Anonymous,
                NameView::Str(p, x) => NameView::Str(
                    at(&m.names, SectionKind::Name, p.0)?,
                    at(&m.strs, SectionKind::Str, x.0)?,
                ),
                NameView::Num(p, k) => NameView::Num(at(&m.names, SectionKind::Name, p.0)?, k),
            };
            let n = b.intern_name(v);
            m.names.push(n);
        }
        let n = |m: &TermMap, x: NameId| at(&m.names, SectionKind::Name, x.0);
        for i in 0..self.n_levels {
            let l = |m: &TermMap, x: LevelId| at(&m.levels, SectionKind::Level, x.0);
            let v = match self.level(i)? {
                LevelView::Zero => LevelView::Zero,
                LevelView::Succ(x) => LevelView::Succ(l(&m, x)?),
                LevelView::Max(x, y) => LevelView::Max(l(&m, x)?, l(&m, y)?),
                LevelView::IMax(x, y) => LevelView::IMax(l(&m, x)?, l(&m, y)?),
                LevelView::Param(x) => LevelView::Param(n(&m, x)?),
                LevelView::MVar(x) => LevelView::MVar(n(&m, x)?),
            };
            let id = b.intern_level(v);
            m.levels.push(id);
        }
        let mut lvl_buf = Vec::new();
        for i in 0..self.lists.len {
            lvl_buf.clear();
            for x in self.levels(i)? {
                lvl_buf.push(at(&m.levels, SectionKind::Level, x.0)?);
            }
            m.lists.push(b.intern_levels(&lvl_buf));
        }
        for i in 0..self.nats.len {
            m.nats.push(b.intern_big_nat(self.nat(i)?));
        }
        // The ids a syntax tree or a metadata map holds, mapped through `m` (made for each row:
        // the maps grow as rows are interned).
        macro_rules! ids {
            () => {
                IdMaps {
                    str: &|x| at(&m.strs, SectionKind::Str, x.0),
                    name: &|x| n(&m, x),
                    nat: &|x| at(&m.nats, SectionKind::Nat, x.0),
                    syntax: &|x| at(&m.syntaxes, SectionKind::Syntax, x.0),
                }
            };
        }
        for i in 0..self.syntaxes.len {
            let v = ids!().syntax(self.syntax(i)?)?;
            let id = b.intern_syntax(v);
            m.syntaxes.push(id);
        }
        for i in 0..self.mdatas.len {
            let kv = ids!().kvmap(self.mdata(i)?)?;
            let id = b.intern_mdata(kv);
            m.mdatas.push(id);
        }
        for i in 0..if exprs { self.n_exprs } else { 0 } {
            let e = |m: &TermMap, x: ExprId| at(&m.exprs, SectionKind::Expr, x.0);
            let v = match self.expr(i)? {
                ExprView::BVar(k) => ExprView::BVar(k),
                // A pack's free variables are their `FVarId` names (slean-term's reader convention).
                ExprView::FVar(f) => ExprView::FVar(slean_term::FVarId(n(&m, NameId(f.0))?.0)),
                ExprView::MVar(x) => ExprView::MVar(n(&m, x)?),
                ExprView::Sort(l) => ExprView::Sort(at(&m.levels, SectionKind::Level, l.0)?),
                ExprView::Const(c, ls) => {
                    ExprView::Const(n(&m, c)?, at(&m.lists, SectionKind::Levels, ls.0)?)
                }
                ExprView::App(f, a) => ExprView::App(e(&m, f)?, e(&m, a)?),
                ExprView::Lam(x, t, body, bi) => {
                    ExprView::Lam(n(&m, x)?, e(&m, t)?, e(&m, body)?, bi)
                }
                ExprView::Pi(x, t, body, bi) => {
                    ExprView::Pi(n(&m, x)?, e(&m, t)?, e(&m, body)?, bi)
                }
                ExprView::Let(x, t, v, body, nd) => {
                    ExprView::Let(n(&m, x)?, e(&m, t)?, e(&m, v)?, e(&m, body)?, nd)
                }
                ExprView::NatSmall(k) => ExprView::NatSmall(k),
                ExprView::NatBig(x) => ExprView::NatBig(at(&m.nats, SectionKind::Nat, x.0)?),
                ExprView::Str(x) => ExprView::Str(s(&m, x)?.expect("a string")),
                ExprView::MData(d, x) => {
                    ExprView::MData(at(&m.mdatas, SectionKind::MData, d.0)?, e(&m, x)?)
                }
                ExprView::Proj(st, k, x) => ExprView::Proj(n(&m, st)?, k, e(&m, x)?),
            };
            let id = b.intern_expr(v);
            m.exprs.push(id);
        }
        Ok(m)
    }
}

/// The checks of expression `id`'s row ([`TermTables::expr`]): its subterms earlier expressions,
/// its other ids in their tables' ranges.
struct ExprChecks<'t, 'a> {
    id: u32,
    t: &'t TermTables<'a>,
}

impl slean_term::RowCheck for ExprChecks<'_, '_> {
    type Error = Error;
    fn malformed(&self) -> Error {
        TermTables::bad(SectionKind::Expr, self.id, 0)
    }
    #[inline(always)]
    fn expr(&self, x: u32) -> Result<(), Error> {
        if x >= self.id {
            return Err(TermTables::bad(SectionKind::Expr, self.id, x as u64));
        }
        Ok(())
    }
    #[inline(always)]
    fn name(&self, x: u32) -> Result<(), Error> {
        TermTables::check_row(SectionKind::Name, x, self.t.n_names)
    }
    #[inline(always)]
    fn level(&self, x: u32) -> Result<(), Error> {
        TermTables::check_row(SectionKind::Level, x, self.t.n_levels)
    }
    #[inline(always)]
    fn levels(&self, x: u32) -> Result<(), Error> {
        TermTables::check_row(SectionKind::Levels, x, self.t.lists.len)
    }
    #[inline(always)]
    fn nat(&self, x: u32) -> Result<(), Error> {
        TermTables::check_row(SectionKind::Nat, x, self.t.nats.len)
    }
    #[inline(always)]
    fn str(&self, x: u32) -> Result<(), Error> {
        TermTables::check_row(SectionKind::Str, x, self.t.strs.len)
    }
    #[inline(always)]
    fn mdata(&self, x: u32) -> Result<(), Error> {
        TermTables::check_row(SectionKind::MData, x, self.t.mdatas.len)
    }
}

/// The ids a pack's term tables got in the store [`TermTables::thaw_into`] interned them into,
/// by table and in this pack's id order.
#[derive(Default)]
pub struct TermMap {
    pub strs: Vec<StrId>,
    pub names: Vec<NameId>,
    pub levels: Vec<LevelId>,
    pub lists: Vec<LevelsId>,
    pub nats: Vec<NatId>,
    pub syntaxes: Vec<SyntaxId>,
    pub mdatas: Vec<MDataId>,
    pub exprs: Vec<ExprId>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::{Frozen, Store};

    /// The tables whose rows are bytes behind offsets.
    const TABLES: [SectionKind; 5] = [
        SectionKind::Str,
        SectionKind::Levels,
        SectionKind::Nat,
        SectionKind::MData,
        SectionKind::Syntax,
    ];

    /// A store in which `kind`'s is the longest of [`TABLES`].
    fn longest(kind: SectionKind) -> Frozen {
        let store = Store::new();
        let mut b = store.builder();
        let n = b.mk_name_from_dotted("n");
        match kind {
            SectionKind::Str => {
                b.intern_str(&"s".repeat(400));
            }
            SectionKind::Levels => {
                b.intern_levels(&[LevelId::ZERO; 100]);
            }
            SectionKind::Nat => {
                b.intern_big_nat(BigUint::from_bytes_le(&[1; 400]));
            }
            SectionKind::MData => {
                b.intern_mdata(KVMap(vec![(n, DataValue::Bool(true)); 200]));
            }
            _ => {
                let missing = b.intern_syntax(SyntaxNode::Missing);
                b.intern_syntax(SyntaxNode::Node {
                    info: SourceInfo::None,
                    kind: n,
                    args: vec![missing; 400],
                });
            }
        }
        b.give_back();
        drop(b);
        store.freeze()
    }

    /// spec 017 FR71: a table of strings, level lists, big naturals, metadata or syntax that ends
    /// past the largest offset is an error naming it, for a module's pack and for a package's;
    /// with one byte more it is written as ever.
    #[test]
    fn a_term_table_out_of_offsets_is_an_error() {
        for kind in TABLES {
            let f = longest(kind);
            let c = f.counts();
            // The rows in the store's own order.
            let ids = [
                c.strs,
                c.names,
                c.levels,
                c.level_lists,
                c.nats,
                c.syntaxes,
                c.mdatas,
                c.exprs,
            ]
            .map(|n| (0..n).collect::<Vec<u32>>());
            let order = RowOrder {
                store: ids.clone(),
                new: ids,
            };
            let all = sections(&f, c, &Most::PACK).unwrap();
            let len = |k| {
                let s = all.iter().find(|s| s.kind == k).unwrap();
                (s.bytes.len() - 4 * (s.rows as usize + 1)) as u32
            };
            let end = len(kind);
            assert!(TABLES.iter().all(|&k| k == kind || len(k) < end));
            for places in [end + 1, end] {
                let most = Most {
                    places,
                    ..Most::PACK
                };
                for got in [
                    sections(&f, c, &most),
                    sections_renumbered(&f, &order, &most),
                ] {
                    if places == end {
                        let full = Error::Full {
                            table: kind,
                            most: end,
                        };
                        assert_eq!(got.err(), Some(full));
                        continue;
                    }
                    let got = got.unwrap();
                    assert_eq!(got.len(), all.len());
                    for (a, b) in got.iter().zip(&all) {
                        assert!(a.kind == b.kind && a.bytes == b.bytes, "{:?}", a.kind);
                    }
                }
            }
        }
    }

    /// spec 017 FR71: a varint of more than 64 bits is an error: its value would lose the bits
    /// past them.
    #[test]
    fn a_varint_past_64_bits_is_an_error() {
        let read = |last: u8| {
            let mut b = vec![0xff; 9];
            b.push(last);
            let mut r = Rec {
                b: &b,
                at: 0,
                table: SectionKind::MData,
                id: 0,
            };
            r.var()
        };
        assert_eq!(read(1), Ok(u64::MAX));
        assert!(read(2).is_err() && read(0x81).is_err());
    }
}
