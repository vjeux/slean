//! A pack's term tables (spec 017 DEC-9): names, levels and expressions as slean-term's node rows,
//! strings, level lists, big naturals, metadata maps and syntax trees, written from a
//! slean-term store whose ids are children first, read back with every index checked where it is
//! followed, and thawed into a slean-term store with the same ids.
//!
//! Sections (row counts in the directory):
//! - `NAME`, `LEVEL`: 24-byte rows ([`slean_term::NameNode::to_le_bytes`], ...); `EXPR`:
//!   [`slean_term::rows`].
//! - `STR`, `LEVELS`, `NAT`: `len + 1` u32 offsets, then the bytes (UTF-8, u32 level ids,
//!   little-endian magnitudes).
//! - `MDATA`, `SYNTAX`: offsets, then one record per metadata map or syntax node (varints: see
//!   [`encode_mdata`], [`encode_syntax`]).

use crate::format::SectionKind;
use crate::raw::{Error, Pack};
use crate::tables::{Most, number};
use crate::write::Section;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::{self, Name};
use slean_term::{
    DataValue, ExprId, ExprView, KVMap, LevelId, LevelNode, LevelView, LevelsId, MDataId, NameId,
    NameNode, NameNumber, NameView, NatId, NatValue, Natural, Preresolved, SourceInfo, StrId,
    Substring, SyntaxId, SyntaxNode, Terms, TermsMut, is_big_name_number,
};
use std::borrow::Cow;
use std::collections::BTreeSet;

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
            (0..counts.nats).map(|i| t.nat(NatId(i)).to_le_bytes()),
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

/// Which ids a store gave to a pack's rows: what a row refers to is looked up there.
pub(crate) trait Known {
    /// The store's id of row `row` of `table`.
    fn at(&self, table: SectionKind, row: u32) -> Result<u32, Error>;
    #[inline(always)]
    fn str(&self, x: StrId) -> Result<StrId, Error> {
        self.at(SectionKind::Str, x.0).map(StrId)
    }
    #[inline(always)]
    fn name(&self, x: NameId) -> Result<NameId, Error> {
        self.at(SectionKind::Name, x.0).map(NameId)
    }
    #[inline(always)]
    fn level(&self, x: LevelId) -> Result<LevelId, Error> {
        self.at(SectionKind::Level, x.0).map(LevelId)
    }
    #[inline(always)]
    fn levels(&self, x: LevelsId) -> Result<LevelsId, Error> {
        self.at(SectionKind::Levels, x.0).map(LevelsId)
    }
    #[inline(always)]
    fn nat(&self, x: NatId) -> Result<NatId, Error> {
        self.at(SectionKind::Nat, x.0).map(NatId)
    }
    #[inline(always)]
    fn syntax(&self, x: SyntaxId) -> Result<SyntaxId, Error> {
        self.at(SectionKind::Syntax, x.0).map(SyntaxId)
    }
    #[inline(always)]
    fn mdata(&self, x: MDataId) -> Result<MDataId, Error> {
        self.at(SectionKind::MData, x.0).map(MDataId)
    }
    #[inline(always)]
    fn expr(&self, x: ExprId) -> Result<ExprId, Error> {
        self.at(SectionKind::Expr, x.0).map(ExprId)
    }
}

/// What a metadata map or a syntax tree refers to, by the ids that a store gave it.
struct IdMaps<'k, K>(&'k K);

impl<K: Known> IdMaps<'_, K> {
    fn nat_value(&self, v: NatValue) -> Result<NatValue, Error> {
        Ok(match v {
            NatValue::Small(k) => NatValue::Small(k),
            NatValue::Big(x) => NatValue::Big(self.0.nat(x)?),
        })
    }

    fn substring(&self, x: Substring) -> Result<Substring, Error> {
        Ok(Substring {
            str: self.0.str(x.str)?,
            ..x
        })
    }

    fn info(&self, x: SourceInfo) -> Result<SourceInfo, Error> {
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

    fn syntax(&self, v: SyntaxNode) -> Result<SyntaxNode, Error> {
        Ok(match v {
            SyntaxNode::Missing => SyntaxNode::Missing,
            SyntaxNode::Node { info, kind, args } => SyntaxNode::Node {
                info: self.info(info)?,
                kind: self.0.name(kind)?,
                args: args
                    .into_iter()
                    .map(|a| self.0.syntax(a))
                    .collect::<Result<_, _>>()?,
            },
            SyntaxNode::Atom { info, val } => SyntaxNode::Atom {
                info: self.info(info)?,
                val: self.0.str(val)?,
            },
            SyntaxNode::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => SyntaxNode::Ident {
                info: self.info(info)?,
                raw_val: self.substring(raw_val)?,
                val: self.0.name(val)?,
                preresolved: preresolved
                    .into_iter()
                    .map(|p| {
                        Ok(match p {
                            Preresolved::Namespace(x) => Preresolved::Namespace(self.0.name(x)?),
                            Preresolved::Decl(x, fields) => Preresolved::Decl(
                                self.0.name(x)?,
                                fields
                                    .into_iter()
                                    .map(|f| self.0.str(f))
                                    .collect::<Result<_, _>>()?,
                            ),
                        })
                    })
                    .collect::<Result<_, Error>>()?,
            },
        })
    }

    fn kvmap(&self, KVMap(kvs): KVMap) -> Result<KVMap, Error> {
        Ok(KVMap(
            kvs.into_iter()
                .map(|(k, v)| {
                    Ok((
                        self.0.name(k)?,
                        match v {
                            DataValue::String(x) => DataValue::String(self.0.str(x)?),
                            DataValue::Bool(x) => DataValue::Bool(x),
                            DataValue::Name(x) => DataValue::Name(self.0.name(x)?),
                            DataValue::Nat(x) => DataValue::Nat(self.nat_value(x)?),
                            DataValue::Int { neg, mag } => DataValue::Int {
                                neg,
                                mag: self.nat_value(mag)?,
                            },
                            DataValue::Syntax(x) => DataValue::Syntax(self.0.syntax(x)?),
                            DataValue::Kept(k) => DataValue::Kept(k),
                        },
                    ))
                })
                .collect::<Result<_, Error>>()?,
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

    /// Where row `id` begins, as the table says it; of the one after the last, where that ends.
    fn begins(&self, id: u32) -> usize {
        let at = id as usize * 4;
        u32::from_le_bytes(self.offsets[at..at + 4].try_into().expect("4 bytes")) as usize
    }

    fn get(&self, id: u32) -> Result<&'a [u8], Error> {
        if id >= self.len {
            return Err(Error::Row {
                table: self.kind,
                id: id as u64,
                len: self.len as u64,
            });
        }
        let (s, e) = (self.begins(id), self.begins(id + 1));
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

/// A pack's expression rows (spec 017 DEC-11), and how many they are.
fn exprs_of(pack: &Pack) -> Result<(slean_term::rows::ExprSection<'_>, u32), Error> {
    let short = || Error::Truncated("expression rows");
    let (b, n) = pack.section(SectionKind::Expr)?;
    let n = u32::try_from(n).map_err(|_| short())?;
    let rows = slean_term::rows::ExprSection::parse(b, n).map_err(|_| short())?;
    Ok((rows, n))
}

/// The big natural of these bytes, little-endian: `None` for one below `2^64`, which a pack holds where it
/// is used, and for one with a zero byte on top.
fn big_natural(bytes: &[u8]) -> Option<Natural> {
    Natural::from_le_bytes(bytes).filter(|n| n.to_u64().is_none())
}

/// A pack's term tables, read with every index checked.
#[derive(Clone, Copy)]
pub struct TermTables<'a> {
    names: &'a [u8],
    levels: &'a [u8],
    exprs: slean_term::rows::ExprSection<'a>,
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

/// How many rows of a table one thread looks at in one go. (A package's pack has millions.)
const SOME: usize = 1 << 14;

/// Whether `is` is so of each of a table's `n` rows, asked on several threads.
pub(crate) fn all_rows(
    n: usize,
    is: impl Fn(usize) -> Result<bool, Error> + Sync,
) -> Result<bool, Error> {
    all(n.div_ceil(SOME), |k| {
        let from = k * SOME;
        (from..n.min(from + SOME)).try_fold(true, |all, i| Ok(all && is(i)?))
    })
}

/// Whether `is` is so of each number below `n`, asked on several threads.
pub(crate) fn all(
    n: usize,
    is: impl Fn(usize) -> Result<bool, Error> + Sync,
) -> Result<bool, Error> {
    let all = slean_base::desks::each(n, is);
    all.into_iter().try_fold(true, |all, its| Ok(all && its?))
}

impl<'a> TermTables<'a> {
    pub fn of(pack: &'a Pack) -> Result<TermTables<'a>, Error> {
        let (names, n_names) = rows_of(pack, SectionKind::Name)?;
        let (levels, n_levels) = rows_of(pack, SectionKind::Level)?;
        let (exprs, n_exprs) = exprs_of(pack)?;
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

    /// Name `id`'s node: its prefix an earlier name, its string a string of the table. The anonymous name is the first one alone:
    /// whoever refers to a name goes by its number (spec 017 FR83).
    pub fn name(&self, id: u32) -> Result<NameNode, Error> {
        let t = SectionKind::Name;
        Self::check_row(t, id, self.n_names)?;
        let n = NameNode::from_le_bytes(row(self.names, id)).ok_or_else(|| Self::bad(t, id, 0))?;
        match n.view() {
            NameView::Anonymous if id == NameId::ANONYMOUS.0 => {}
            NameView::Anonymous => return Err(Self::bad(t, id, 0)),
            NameView::Str(p, s) => {
                if p.0 >= id {
                    return Err(Self::bad(t, id, p.0 as u64));
                }
                Self::check_row(SectionKind::Str, s.0, self.strs.len)?;
            }
            NameView::Num(p, k) => {
                if p.0 >= id {
                    return Err(Self::bad(t, id, p.0 as u64));
                }
                if let NameNumber::Big(digits) = k
                    && !is_big_name_number(self.str(digits.0)?)
                {
                    return Err(Self::bad(t, id, u64::from(digits.0)));
                }
            }
        }
        Ok(n)
    }

    /// Whether each name has its own hash (`Name.hash`) beside it, by which it's looked for.
    pub(crate) fn have_their_hashes(&self) -> Result<bool, Error> {
        let has = |id: u32| {
            let its = self.name(id)?;
            let hash = match its.view() {
                NameView::Anonymous => names::ANONYMOUS_HASH,
                NameView::Str(p, s) => {
                    names::hash(self.name(p.0)?.hash(), names::Part::Str(self.str(s.0)?))
                }
                NameView::Num(p, n) => {
                    let part = match n {
                        NameNumber::Small(n) => names::Part::Num(n),
                        NameNumber::Big(digits) => names::Part::Big(self.str(digits.0)?),
                    };
                    names::hash(self.name(p.0)?.hash(), part)
                }
            };
            Ok(its.hash() == hash)
        };
        all_rows(self.n_names as usize, |id| has(id as u32))
    }

    /// The rows of the names whose hashes are among `hashes`, each with that.
    pub fn rows_of_names(&self, hashes: &BTreeSet<u64>) -> Result<FxHashMap<u32, u64>, Error> {
        // (a package's pack has millions of rows)
        let starts: Vec<u32> = (0..self.n_names).step_by(SOME).collect();
        let found = slean_base::desks::each(starts.len(), |i| {
            let end = starts.get(i + 1).copied().unwrap_or(self.n_names);
            let mut found = Vec::new();
            for id in starts[i]..end {
                let hash = self.name(id)?.hash();
                if hashes.contains(&hash) {
                    found.push((id, hash));
                }
            }
            Ok(found)
        });
        let found: Vec<Vec<(u32, u64)>> = found.into_iter().collect::<Result<_, Error>>()?;
        Ok(found.into_iter().flatten().collect())
    }

    /// What `f` makes of the parts of name `id`, the first one first.
    pub fn name_parts<R>(
        &self,
        mut id: u32,
        f: impl FnOnce(&[names::Part<'_>]) -> R,
    ) -> Result<R, Error> {
        let mut parts = Vec::new();
        // (a name's prefix is an earlier row: this ends)
        while let Some((prefix, part)) = self.last_part(id)? {
            parts.push(part);
            id = prefix;
        }
        parts.reverse();
        Ok(f(&parts))
    }

    /// The prefix of name `id`, and its last part. The anonymous name has none.
    pub fn last_part(&self, id: u32) -> Result<Option<(u32, names::Part<'a>)>, Error> {
        Ok(match self.name(id)?.view() {
            NameView::Anonymous => None,
            NameView::Str(p, s) => Some((p.0, names::Part::Str(self.str(s.0)?))),
            NameView::Num(p, NameNumber::Small(n)) => Some((p.0, names::Part::Num(n))),
            NameView::Num(p, NameNumber::Big(digits)) => {
                Some((p.0, names::Part::Big(self.str(digits.0)?)))
            }
        })
    }

    /// Name `id`, kept.
    pub fn kept_name(&self, id: u32) -> Result<Name, Error> {
        self.name_parts(id, |parts| parts.iter().copied().collect())
    }

    /// An error if two of these rows are one name: a pack has a name once, and whoever goes by rows goes by that.
    pub fn are_apart(&self, rows: impl Iterator<Item = u32>) -> Result<(), Error> {
        let mut names = FxHashSet::default();
        for row in rows {
            let name = self.kept_name(row)?;
            if !names.insert(name.clone()) {
                return Err(Error::Directory(format!("two rows for the name {name}")));
            }
        }
        Ok(())
    }

    /// Whether name `id` is `name`: by the hash that the pack has beside it, which tells nearly all others apart, then by their
    /// parts from the last one on.
    pub fn is_name(&self, mut id: u32, name: &Name) -> Result<bool, Error> {
        if self.name(id)?.hash() != name.lean_hash() {
            return Ok(false);
        }
        for want in name.parts().rev() {
            match self.last_part(id)? {
                Some((prefix, part)) if part == want => id = prefix,
                _ => return Ok(false),
            }
        }
        Ok(self.last_part(id)?.is_none())
    }

    /// The number `n` of a name's component, in decimal.
    pub fn name_number_digits(&self, n: NameNumber) -> Result<Cow<'a, str>, Error> {
        Ok(match n {
            NameNumber::Small(n) => Cow::Owned(n.to_string()),
            NameNumber::Big(digits) => Cow::Borrowed(self.str(digits.0)?),
        })
    }

    /// The number `n` of a component of a name that [`TermTables::name`] gave, in 64-bit limbs, the lowest first,
    /// the last one not zero.
    pub fn name_number_limbs(&self, n: NameNumber) -> Result<Vec<u64>, Error> {
        let digits = match n {
            NameNumber::Small(_) => "",
            NameNumber::Big(digits) => self.str(digits.0)?,
        };
        Ok(n.limbs(|_| digits))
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

    /// Checks that `id` is a row of the expressions.
    pub fn check_expr(&self, id: u32) -> Result<(), Error> {
        Self::check_row(SectionKind::Expr, id, self.n_exprs)
    }

    /// Whether a string is the digits of a number from 2^64 on. Only then may a name have such a number ([`NameNumber::Big`]).
    pub fn may_have_big_numbers(&self) -> bool {
        let digits = |id: u32| {
            let (from, to) = (self.strs.begins(id), self.strs.begins(id + 1));
            // (2^64 has 20; most strings begin with something else)
            to.saturating_sub(from) >= 20
                && self.strs.data.get(from).is_some_and(u8::is_ascii_digit)
                && self.str(id).is_ok_and(is_big_name_number)
        };
        (0..self.strs.len).any(digits)
    }

    /// How many strings there are, and how many bytes they have.
    pub fn strings(&self) -> (u32, usize) {
        (self.strs.len, self.strs.data.len())
    }

    /// Where string `id` begins among all strings' bytes, as the table says it; of the one after the last, where that ends.
    /// Nothing says yet that each begins after the one before.
    pub fn string_begins(&self, id: u32) -> usize {
        self.strs.begins(id)
    }

    /// How many level lists there are, and how many levels they have.
    pub fn level_lists(&self) -> (u32, usize) {
        (self.lists.len, self.lists.data.len() / 4)
    }

    /// Where level list `id` begins among the levels of all, as the table says it; of the one after the last, where that
    /// ends. Nothing says yet that each begins after the one before.
    pub fn level_list_begins(&self, id: u32) -> usize {
        self.lists.begins(id) / 4
    }

    /// The `k`-th level of all level lists: a level of the table.
    pub fn listed_level(&self, k: usize) -> Result<LevelId, Error> {
        let l = self.lists.data.get(4 * k..4 * k + 4);
        let l = l.ok_or(Error::Truncated("level lists"))?;
        let l = u32::from_le_bytes(l.try_into().expect("4 bytes"));
        Self::check_row(SectionKind::Level, l, self.n_levels).map(|_| LevelId(l))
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

    /// Big natural `id` ([`big_natural`]).
    pub fn nat(&self, id: u32) -> Result<Natural, Error> {
        big_natural(self.nats.get(id)?).ok_or(Error::Range {
            table: SectionKind::Nat,
            id: id.into(),
        })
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

    /// What name `id` is in a store that has what it refers to by the ids that `known` says. So too the ones below, of the other tables.
    #[inline]
    pub(crate) fn name_in(&self, id: u32, known: &impl Known) -> Result<NameView, Error> {
        Ok(match self.name(id)?.view() {
            NameView::Anonymous => NameView::Anonymous,
            NameView::Str(p, x) => NameView::Str(known.name(p)?, known.str(x)?),
            NameView::Num(p, k) => {
                let k = match k {
                    NameNumber::Small(_) => k,
                    NameNumber::Big(digits) => NameNumber::Big(known.str(digits)?),
                };
                NameView::Num(known.name(p)?, k)
            }
        })
    }

    #[inline]
    pub(crate) fn level_in(&self, id: u32, known: &impl Known) -> Result<LevelView, Error> {
        Ok(match self.level(id)? {
            LevelView::Zero => LevelView::Zero,
            LevelView::Succ(x) => LevelView::Succ(known.level(x)?),
            LevelView::Max(x, y) => LevelView::Max(known.level(x)?, known.level(y)?),
            LevelView::IMax(x, y) => LevelView::IMax(known.level(x)?, known.level(y)?),
            LevelView::Param(x) => LevelView::Param(known.name(x)?),
            LevelView::MVar(x) => LevelView::MVar(known.name(x)?),
        })
    }

    pub(crate) fn levels_in(&self, id: u32, known: &impl Known) -> Result<Vec<LevelId>, Error> {
        let levels = self.levels(id)?;
        levels.into_iter().map(|l| known.level(l)).collect()
    }

    pub(crate) fn syntax_in(&self, id: u32, known: &impl Known) -> Result<SyntaxNode, Error> {
        IdMaps(known).syntax(self.syntax(id)?)
    }

    pub(crate) fn mdata_in(&self, id: u32, known: &impl Known) -> Result<KVMap, Error> {
        IdMaps(known).kvmap(self.mdata(id)?)
    }

    #[inline]
    pub(crate) fn expr_in(&self, id: u32, known: &impl Known) -> Result<ExprView, Error> {
        Ok(match self.expr(id)? {
            ExprView::BVar(k) => ExprView::BVar(k),
            // A pack's free variables are their `FVarId` names (slean-term's reader convention).
            ExprView::FVar(f) => ExprView::FVar(slean_term::FVarId(known.name(NameId(f.0))?.0)),
            ExprView::MVar(x) => ExprView::MVar(known.name(x)?),
            ExprView::Sort(l) => ExprView::Sort(known.level(l)?),
            ExprView::Const(c, ls) => ExprView::Const(known.name(c)?, known.levels(ls)?),
            ExprView::App(f, a) => ExprView::App(known.expr(f)?, known.expr(a)?),
            ExprView::Lam(x, t, body, bi) => {
                ExprView::Lam(known.name(x)?, known.expr(t)?, known.expr(body)?, bi)
            }
            ExprView::Pi(x, t, body, bi) => {
                ExprView::Pi(known.name(x)?, known.expr(t)?, known.expr(body)?, bi)
            }
            ExprView::Let(x, t, v, body, nd) => {
                let (x, t, v) = (known.name(x)?, known.expr(t)?, known.expr(v)?);
                ExprView::Let(x, t, v, known.expr(body)?, nd)
            }
            ExprView::Nat(NatValue::Small(k)) => ExprView::Nat(NatValue::Small(k)),
            ExprView::Nat(NatValue::Big(x)) => ExprView::Nat(NatValue::Big(known.nat(x)?)),
            ExprView::Str(x) => ExprView::Str(known.str(x)?),
            ExprView::MData(d, x) => ExprView::MData(known.mdata(d)?, known.expr(x)?),
            ExprView::Proj(st, k, x) => ExprView::Proj(known.name(st)?, k, known.expr(x)?),
        })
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

    /// [`TermTables::thaw_into`], the expressions too when `exprs`.
    fn thaw_kinds(&self, b: &mut impl TermsMut, exprs: bool) -> Result<TermMap, Error> {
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
        for i in 0..self.n_names {
            let v = self.name_in(i, &m)?;
            m.names.push(b.intern_name(v));
        }
        for i in 0..self.n_levels {
            let v = self.level_in(i, &m)?;
            m.levels.push(b.intern_level(v));
        }
        for i in 0..self.lists.len {
            let v = self.levels_in(i, &m)?;
            m.lists.push(b.intern_levels(&v));
        }
        for i in 0..self.nats.len {
            m.nats.push(b.intern_big_nat(self.nat(i)?));
        }
        for i in 0..self.syntaxes.len {
            let v = self.syntax_in(i, &m)?;
            m.syntaxes.push(b.intern_syntax(v));
        }
        for i in 0..self.mdatas.len {
            let v = self.mdata_in(i, &m)?;
            m.mdatas.push(b.intern_mdata(v));
        }
        for i in 0..if exprs { self.n_exprs } else { 0 } {
            let v = self.expr_in(i, &m)?;
            m.exprs.push(b.intern_expr(v));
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

impl Known for TermMap {
    #[inline(always)]
    fn at(&self, table: SectionKind, row: u32) -> Result<u32, Error> {
        let i = row as usize;
        let (id, len) = match table {
            SectionKind::Str => (self.strs.get(i).map(|x| x.0), self.strs.len()),
            SectionKind::Name => (self.names.get(i).map(|x| x.0), self.names.len()),
            SectionKind::Level => (self.levels.get(i).map(|x| x.0), self.levels.len()),
            SectionKind::Levels => (self.lists.get(i).map(|x| x.0), self.lists.len()),
            SectionKind::Nat => (self.nats.get(i).map(|x| x.0), self.nats.len()),
            SectionKind::Syntax => (self.syntaxes.get(i).map(|x| x.0), self.syntaxes.len()),
            SectionKind::MData => (self.mdatas.get(i).map(|x| x.0), self.mdatas.len()),
            SectionKind::Expr => (self.exprs.get(i).map(|x| x.0), self.exprs.len()),
            _ => (None, 0),
        };
        id.ok_or(Error::Row {
            table,
            id: row.into(),
            len: len as u64,
        })
    }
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
                b.mk_nat_lit(&Natural::from_limbs(vec![1; 50]));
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
        store.freeze()
    }

    /// spec 014 FR92: a number has one form in a pack, so that equal literals are one term: below 2^64 it
    /// stands where it is used, and its row in the table of big ones is refused, as is one with a zero
    /// byte on top.
    #[test]
    fn a_big_number_has_one_row() {
        let two_64 = [&[0; 8][..], &[1]].concat();
        let n = Natural::from_limbs(vec![0, 1]);
        assert_eq!(big_natural(&two_64), Some(n.clone()));
        assert_eq!(n.to_le_bytes(), two_64);
        for bytes in [
            &[][..],
            &[5],
            &[255; 8],
            &[0; 9],
            &[&two_64[..], &[0]].concat(),
        ] {
            assert_eq!(big_natural(bytes), None, "{bytes:?}");
        }
    }

    /// spec 017 FR71: a table of strings, level lists, big naturals, metadata or syntax that ends
    /// past the largest offset is an error naming it, for a module's pack and for a package's;
    /// with one byte more it is written as ever.
    #[test]
    fn a_term_table_out_of_offsets_is_an_error() {
        for kind in TABLES {
            let f = longest(kind);
            let c = f.counts();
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
                let got = sections(&f, c, &most);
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
