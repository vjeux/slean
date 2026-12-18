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
use crate::write::Section;
use slean_term::{
    BigUint, DataValue, ExprId, ExprNode, ExprView, KVMap, LevelId, LevelNode, LevelView, LevelsId,
    MDataId, NameId, NameNode, NameView, NatId, NatValue, Preresolved, SourceInfo, StrId,
    Substring, SyntaxId, SyntaxNode, Terms, TermsMut,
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

fn offsets_section(kind: SectionKind, items: impl Iterator<Item = Vec<u8>>) -> Section {
    let mut offs = vec![0u32];
    let mut data = Vec::new();
    for it in items {
        data.extend_from_slice(&it);
        offs.push(data.len() as u32);
    }
    let rows = (offs.len() - 1) as u64;
    let mut b = Vec::with_capacity(offs.len() * 4 + data.len());
    for o in offs {
        put_u32(&mut b, o);
    }
    b.extend_from_slice(&data);
    Section {
        kind,
        level: 0,
        rows,
        bytes: b,
    }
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

/// The term sections of `t`: one builder's store, so its ids are children first.
pub fn sections<T: Terms>(t: &T, counts: slean_term::TermCounts) -> Vec<Section> {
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
    vec![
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
            bytes: rows(exprs, &|i| t.expr(ExprId(i)).to_le_bytes()),
        },
        offsets_section(
            SectionKind::Str,
            (0..counts.strs).map(|i| t.str(StrId(i)).as_bytes().to_vec()),
        ),
        offsets_section(
            SectionKind::Levels,
            (0..counts.level_lists).map(|i| {
                t.levels(LevelsId(i))
                    .iter()
                    .flat_map(|l| l.0.to_le_bytes())
                    .collect()
            }),
        ),
        offsets_section(
            SectionKind::Nat,
            (0..counts.nats).map(|i| t.nat(NatId(i)).to_bytes_le()),
        ),
        offsets_section(
            SectionKind::MData,
            (0..counts.mdatas).map(|i| encode_mdata(t.mdata(MDataId(i)))),
        ),
        offsets_section(
            SectionKind::Syntax,
            (0..counts.syntaxes).map(|i| encode_syntax(t.syntax(SyntaxId(i)))),
        ),
    ]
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
        let n = u32::try_from(n).map_err(|_| Error::Truncated("offsets"))?;
        let off_len = (n as usize + 1) * 4;
        if off_len > b.len() {
            return Err(Error::Truncated("offsets"));
        }
        Ok(Offsets {
            offsets: &b[..off_len],
            data: &b[off_len..],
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
        self.data.get(s..e).ok_or(Error::Range {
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

/// A pack's term tables, read with every index checked.
#[derive(Clone, Copy)]
pub struct TermTables<'a> {
    names: &'a [u8],
    levels: &'a [u8],
    exprs: &'a [u8],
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
        let (exprs, n_exprs) = rows_of(pack, SectionKind::Expr)?;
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

    /// Name `id`'s node: its prefix an earlier name, its string a string of the table.
    pub fn name(&self, id: u32) -> Result<NameNode, Error> {
        let t = SectionKind::Name;
        Self::check_row(t, id, self.n_names)?;
        let n = NameNode::from_le_bytes(row(self.names, id)).ok_or(Self::bad(t, id, 0))?;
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
        let n = LevelNode::from_le_bytes(row(self.levels, id)).ok_or(Self::bad(t, id, 0))?;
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
        let t = SectionKind::Expr;
        Self::check_row(t, id, self.n_exprs)?;
        let n = ExprNode::from_le_bytes(row(self.exprs, id)).ok_or(Self::bad(t, id, 0))?;
        let v = n.view();
        let earlier = |e: ExprId| {
            if e.0 >= id {
                Err(Self::bad(t, id, e.0 as u64))
            } else {
                Ok(())
            }
        };
        let name = |n: NameId| Self::check_row(SectionKind::Name, n.0, self.n_names);
        match v {
            ExprView::BVar(_) | ExprView::NatSmall(_) => {}
            ExprView::FVar(f) => name(NameId(f.0))?,
            ExprView::MVar(n) => name(n)?,
            ExprView::Sort(l) => Self::check_row(SectionKind::Level, l.0, self.n_levels)?,
            ExprView::Const(n, ls) => {
                name(n)?;
                Self::check_row(SectionKind::Levels, ls.0, self.lists.len)?;
            }
            ExprView::App(f, a) => {
                earlier(f)?;
                earlier(a)?;
            }
            ExprView::Lam(n, ty, b, _) | ExprView::Pi(n, ty, b, _) => {
                name(n)?;
                earlier(ty)?;
                earlier(b)?;
            }
            ExprView::Let(n, ty, val, b, _) => {
                name(n)?;
                earlier(ty)?;
                earlier(val)?;
                earlier(b)?;
            }
            ExprView::NatBig(k) => Self::check_row(SectionKind::Nat, k.0, self.nats.len)?,
            ExprView::Str(s) => Self::check_row(SectionKind::Str, s.0, self.strs.len)?,
            ExprView::MData(m, b) => {
                Self::check_row(SectionKind::MData, m.0, self.mdatas.len)?;
                earlier(b)?;
            }
            ExprView::Proj(s, _, b) => {
                name(s)?;
                earlier(b)?;
            }
        }
        Ok(v)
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
        let same = |table: SectionKind, want: u32, got: u32| {
            if want == got {
                Ok(())
            } else {
                Err(Error::Ref {
                    table,
                    id: want as u64,
                    word: got as u64,
                })
            }
        };
        for i in 0..self.strs.len {
            let s = b.intern_str(self.str(i)?);
            same(SectionKind::Str, i, s.0)?;
        }
        for i in 0..self.n_names {
            let n = b.intern_name(self.name(i)?.view());
            same(SectionKind::Name, i, n.0)?;
        }
        for i in 0..self.n_levels {
            let l = b.intern_level(self.level(i)?);
            same(SectionKind::Level, i, l.0)?;
        }
        for i in 0..self.lists.len {
            let l = b.intern_levels(&self.levels(i)?);
            same(SectionKind::Levels, i, l.0)?;
        }
        for i in 0..self.nats.len {
            let n = b.intern_big_nat(self.nat(i)?);
            same(SectionKind::Nat, i, n.0)?;
        }
        for i in 0..self.syntaxes.len {
            let s = b.intern_syntax(self.syntax(i)?);
            same(SectionKind::Syntax, i, s.0)?;
        }
        for i in 0..self.mdatas.len {
            let m = b.intern_mdata(self.mdata(i)?);
            same(SectionKind::MData, i, m.0)?;
        }
        for i in 0..self.n_exprs {
            let e = b.intern_expr(self.expr(i)?);
            same(SectionKind::Expr, i, e.0)?;
        }
        Ok(())
    }
}
