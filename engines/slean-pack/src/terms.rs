//! A pack's terms (spec 017 DEC-9): names, levels and expressions, strings, lists of levels, big naturals, metadata and syntax trees, read with every number
//! checked where it's followed, and put into a slean-term store under the same numbers. The rows of metadata and syntax are records of their own here (varints:
//! [`encode_mdata`], [`encode_syntax`]).

use crate::form::read::Form;
use crate::format::SectionKind;
use crate::raw::{Error, Pack};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::{self, Name};
use slean_term::{
    DataValue, ExprId, ExprView, KVMap, LevelId, LevelView, LevelsId, MDataId, NameId, NameNumber,
    NameView, NatId, NatValue, Natural, Preresolved, SourceInfo, StrId, Substring, SyntaxId,
    SyntaxNode, TermsMut, is_big_name_number,
};
use std::borrow::Cow;
use std::collections::BTreeSet;

fn put_var(b: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        b.push((v as u8) | 0x80);
        v >>= 7;
    }
    b.push(v as u8);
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

/// The big natural of these bytes, little-endian: `None` for one below `2^64`, which a pack holds where it
/// is used, and for one with a zero byte on top.
fn big_natural(bytes: &[u8]) -> Option<Natural> {
    Natural::from_le_bytes(bytes).filter(|n| n.to_u64().is_none())
}

/// The 64-bit digits of a big natural number's row, the lowest one first. (The last one may have fewer bytes: a row has no zeros at its end.)
fn digits(bytes: &[u8]) -> impl ExactSizeIterator<Item = u64> + DoubleEndedIterator + Clone + '_ {
    bytes.chunks(8).map(|its| {
        let mut digit = [0; 8];
        digit[..its.len()].copy_from_slice(its);
        u64::from_le_bytes(digit)
    })
}

/// A pack's term tables, read with every index checked.
#[derive(Clone, Copy)]
pub struct TermTables<'a> {
    form: &'a Form,
    pub n_names: u32,
    pub n_levels: u32,
    pub n_exprs: u32,
    /// How many strings, level lists, big naturals, metadata maps and syntax nodes there are.
    side: [u32; 5],
}

impl<'a> TermTables<'a> {
    pub fn of(pack: &'a Pack) -> Result<TermTables<'a>, Error> {
        use SectionKind as K;
        let side = [K::Str, K::Levels, K::Nat, K::MData, K::Syntax];
        let form = pack.form();
        Ok(TermTables {
            form,
            n_names: form.rows(K::Name),
            n_levels: form.rows(K::Level),
            n_exprs: form.rows(K::Expr),
            side: side.map(|k| form.rows(k)),
        })
    }

    /// How many expressions, the first ones, are in the file's first group: of a module's own file what everybody sees who imports it, without theorems' proofs.
    pub fn exprs_of_the_first_group(&self) -> u32 {
        self.form.rows_of_the_first_group(SectionKind::Expr)
    }

    /// The number of strings, level lists, big naturals, metadata maps and syntax nodes.
    pub fn side_counts(&self) -> [u32; 5] {
        self.side
    }

    fn n_strs(&self) -> u32 {
        self.side[0]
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

    /// Name `id`: its prefix an earlier name, its string a string of the table. The anonymous name is the first one alone:
    /// whoever refers to a name goes by its number (spec 017 FR83).
    pub fn name(&self, id: u32) -> Result<NameView, Error> {
        let name = self.name_as_said(id)?;
        if let NameView::Num(_, NameNumber::Big(digits)) = name
            && !is_big_name_number(self.str(digits.0)?)
        {
            return Err(Self::bad(SectionKind::Name, id, u64::from(digits.0)));
        }
        Ok(name)
    }

    /// [`TermTables::name`], but nobody has looked whether the digits of a large number are some.
    pub(crate) fn name_as_said(&self, id: u32) -> Result<NameView, Error> {
        let t = SectionKind::Name;
        Self::check_row(t, id, self.n_names)?;
        let name = self.form.name(id)?;
        match name {
            NameView::Anonymous if id == NameId::ANONYMOUS.0 => {}
            NameView::Anonymous => return Err(Self::bad(t, id, 0)),
            NameView::Str(p, s) => {
                if p.0 >= id {
                    return Err(Self::bad(t, id, p.0 as u64));
                }
                Self::check_row(SectionKind::Str, s.0, self.n_strs())?;
            }
            NameView::Num(p, k) => {
                if p.0 >= id {
                    return Err(Self::bad(t, id, p.0 as u64));
                }
                if let NameNumber::Big(digits) = k {
                    Self::check_row(SectionKind::Str, digits.0, self.n_strs())?;
                }
            }
        }
        Ok(name)
    }

    /// Lean's `Name.hash` of name `id`, worked out from its parts.
    pub fn name_hash(&self, id: u32) -> Result<u64, Error> {
        Self::check_row(SectionKind::Name, id, self.n_names)?;
        self.form.name_hash(id)
    }

    /// Lean's `String.hash` of string `id`: a long one is gone through once, whoever asks.
    pub fn str_hash(&self, id: u32) -> Result<u64, Error> {
        self.form.text_hash(id)
    }

    /// The rows of the names whose hashes are among `hashes`, each with that.
    pub fn rows_of_names(&self, hashes: &BTreeSet<u64>) -> Result<FxHashMap<u32, u64>, Error> {
        // (a package's pack has millions of rows)
        let starts: Vec<u32> = (0..self.n_names).step_by(1 << 14).collect();
        let found = slean_base::desks::each(starts.len(), |i| {
            let end = starts.get(i + 1).copied().unwrap_or(self.n_names);
            let mut found = Vec::new();
            for id in starts[i]..end {
                let hash = self.name_hash(id)?;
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
        Ok(match self.name(id)? {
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

    /// The row of the name of the constant that the expression `id` is; none where it's another one.
    pub fn constant(&self, id: u32) -> Result<Option<u32>, Error> {
        Ok(match self.expr(id)? {
            ExprView::Const(name, _) => Some(name.0),
            _ => None,
        })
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

    /// Whether name `id` is `name`: by their parts from the last one on, which tells nearly all others apart. (A row's hash is the one that its parts make: no row is a name that holds another one,
    /// [`Name::holding`].)
    pub fn is_name(&self, mut id: u32, name: &Name) -> Result<bool, Error> {
        let row = id;
        for want in name.parts().rev() {
            match self.last_part(id)? {
                Some((prefix, part)) if part == want => id = prefix,
                _ => return Ok(false),
            }
        }
        let has_its_parts = self.last_part(id)?.is_none();
        Ok(has_its_parts && self.name_hash(row)? == name.lean_hash())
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
        let v = self.form.level(id)?;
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
        self.form.expr(id, &ExprChecks { id, t: self })
    }

    /// How many names, strings and expressions the pack holds.
    pub fn rows(&self) -> (u32, u32, u32) {
        (self.n_names, self.n_strs(), self.n_exprs)
    }

    /// Checks that `id` is a row of the expressions.
    pub fn check_expr(&self, id: u32) -> Result<(), Error> {
        Self::check_row(SectionKind::Expr, id, self.n_exprs)
    }

    /// Whether a string is the digits of a number from 2^64 on. Only then may a name have such a number ([`NameNumber::Big`]).
    pub fn may_have_big_numbers(&self) -> bool {
        self.form.may_have_big_numbers()
    }

    /// How many strings there are, and how many bytes they have.
    pub fn strings(&self) -> Result<(u32, usize), Error> {
        let n = self.n_strs();
        Ok((n, self.string_begins(n)?))
    }

    /// Where string `id` begins among all strings' bytes, which is where the one before it ends; of the one after the last, how many there are.
    pub fn string_begins(&self, id: u32) -> Result<usize, Error> {
        self.form.text_begins(id)
    }

    /// How many level lists there are, and how many levels they have.
    pub fn level_lists(&self) -> Result<(u32, usize), Error> {
        let n = self.side[1];
        Ok((n, self.level_list_begins(n)?))
    }

    /// Where level list `id` begins among the levels of all, which is where the one before it ends; of the one after the last, how many there are.
    pub fn level_list_begins(&self, id: u32) -> Result<usize, Error> {
        self.form.level_list_begins(id)
    }

    /// The `k`-th level of all level lists: a level of the table.
    pub fn listed_level(&self, k: usize) -> Result<LevelId, Error> {
        let l = self.form.listed_level(k)?;
        Self::check_row(SectionKind::Level, l, self.n_levels).map(|_| LevelId(l))
    }

    /// The bytes of row `id` of the table `kind`, one of those whose rows are bytes.
    fn bytes_of(&self, kind: SectionKind, id: u32) -> Result<&'a [u8], Error> {
        self.form.bytes_of(kind, id)
    }

    /// String `id`, UTF-8 checked.
    pub fn str(&self, id: u32) -> Result<&'a str, Error> {
        let b = self.bytes_of(SectionKind::Str, id)?;
        std::str::from_utf8(b).map_err(|_| Self::bad(SectionKind::Str, id, 0))
    }

    /// Level list `id`: each a level of the table.
    pub fn levels(&self, id: u32) -> Result<Vec<LevelId>, Error> {
        self.level_list(id)?.collect()
    }

    /// The levels of list `id`, one after the other.
    pub fn level_list(
        &self,
        id: u32,
    ) -> Result<impl Iterator<Item = Result<LevelId, Error>> + use<'a>, Error> {
        let b = self.bytes_of(SectionKind::Levels, id)?;
        if b.len() % 4 != 0 {
            return Err(Error::Range {
                table: SectionKind::Levels,
                id: id as u64,
            });
        }
        let n_levels = self.n_levels;
        Ok(b.chunks_exact(4).map(move |c| {
            let l = u32::from_le_bytes(c.try_into().expect("4 bytes"));
            Self::check_row(SectionKind::Level, l, n_levels).map(|_| LevelId(l))
        }))
    }

    /// Big natural `id` ([`big_natural`]).
    pub fn nat(&self, id: u32) -> Result<Natural, Error> {
        big_natural(self.bytes_of(SectionKind::Nat, id)?).ok_or(Error::Range {
            table: SectionKind::Nat,
            id: id.into(),
        })
    }

    /// The hash of big natural `id` as a literal ([`slean_base::term_data::nat_literal`]). (It asks nobody for memory: a signal's handler may want it, spec 017 FR83.)
    pub fn literal_hash(&self, id: u32) -> Result<u64, Error> {
        let bytes = self.bytes_of(SectionKind::Nat, id)?;
        Ok(slean_base::term_data::literal_of(digits(bytes)))
    }

    fn rec(&self, table: SectionKind, id: u32) -> Result<Rec<'a>, Error> {
        Ok(Rec {
            b: self.bytes_of(table, id)?,
            at: 0,
            table,
            id,
        })
    }

    fn nat_value(&self, r: &mut Rec<'_>) -> Result<NatValue, Error> {
        Ok(match r.byte()? {
            0 => NatValue::Small(r.var()?),
            1 => NatValue::Big(NatId(r.id(self.side[2])?)),
            _ => return Err(r.err()),
        })
    }

    /// Metadata map `id`, every id in it checked.
    pub fn mdata(&self, id: u32) -> Result<KVMap, Error> {
        let mut r = self.rec(SectionKind::MData, id)?;
        let n = r.var()?;
        let mut out = Vec::new();
        for _ in 0..n {
            let k = NameId(r.id(self.n_names)?);
            let v = match r.byte()? {
                0 => DataValue::String(StrId(r.id(self.n_strs())?)),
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
                5 => DataValue::Syntax(SyntaxId(r.id(self.side[4])?)),
                _ => return Err(r.err()),
            };
            out.push((k, v));
        }
        r.done()?;
        Ok(KVMap(out))
    }

    fn substring(&self, r: &mut Rec<'_>) -> Result<Substring, Error> {
        Ok(Substring {
            str: StrId(r.id(self.n_strs())?),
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
        let mut r = self.rec(SectionKind::Syntax, id)?;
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
                    val: StrId(r.id(self.n_strs())?),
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
                                fields.push(StrId(r.id(self.n_strs())?));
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
        Ok(match self.name(id)? {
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

    /// Every table interned into `b` (an empty store), kind by kind in id order, each row getting its own id back.
    pub fn thaw_all(&self, b: &mut impl TermsMut) -> Result<(), Error> {
        let mut m = self.thaw_but_exprs(b)?;
        for i in 0..self.n_exprs {
            let v = self.expr_in(i, &m)?;
            m.exprs.push(b.intern_expr(v));
        }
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
        same(SectionKind::Expr, &mut m.exprs.iter().map(|x| x.0))?;
        same(SectionKind::MData, &mut m.mdatas.iter().map(|x| x.0))
    }

    /// Every table but the expressions interned into `b` (any store: a library's file is made of one module after the other), kind by kind in id order, each row's
    /// references through the ids that its children got: the ids that every row got, by table.
    pub(crate) fn thaw_but_exprs(&self, b: &mut impl TermsMut) -> Result<TermMap, Error> {
        let mut m = TermMap {
            strs: Vec::with_capacity(self.side[0] as usize),
            names: Vec::with_capacity(self.n_names as usize),
            levels: Vec::with_capacity(self.n_levels as usize),
            lists: Vec::with_capacity(self.side[1] as usize),
            nats: Vec::with_capacity(self.side[2] as usize),
            syntaxes: Vec::with_capacity(self.side[4] as usize),
            mdatas: Vec::with_capacity(self.side[3] as usize),
            exprs: Vec::new(),
        };
        for i in 0..self.side[0] {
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
        for i in 0..self.side[1] {
            let v = self.levels_in(i, &m)?;
            m.lists.push(b.intern_levels(&v));
        }
        for i in 0..self.side[2] {
            m.nats.push(b.intern_big_nat(self.nat(i)?));
        }
        for i in 0..self.side[4] {
            let v = self.syntax_in(i, &m)?;
            m.syntaxes.push(b.intern_syntax(v));
        }
        for i in 0..self.side[3] {
            let v = self.mdata_in(i, &m)?;
            m.mdatas.push(b.intern_mdata(v));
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
        TermTables::check_row(SectionKind::Levels, x, self.t.side[1])
    }
    #[inline(always)]
    fn nat(&self, x: u32) -> Result<(), Error> {
        TermTables::check_row(SectionKind::Nat, x, self.t.side[2])
    }
    #[inline(always)]
    fn str(&self, x: u32) -> Result<(), Error> {
        TermTables::check_row(SectionKind::Str, x, self.t.side[0])
    }
    #[inline(always)]
    fn mdata(&self, x: u32) -> Result<(), Error> {
        TermTables::check_row(SectionKind::MData, x, self.t.side[3])
    }
}

/// The ids a pack's term tables got in the store [`TermTables::thaw_but_exprs`] interned them into,
/// by table and in this pack's id order.
#[derive(Default)]
pub(crate) struct TermMap {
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

    /// spec 001 FR3: a big number's row gives the hash that the number has as a literal, though its last digit has fewer than eight bytes there.
    #[test]
    fn a_row_gives_its_number_s_hash() {
        for limbs in [
            vec![0, 1],
            vec![3, 5, 4],
            vec![7, u64::MAX],
            vec![1, 0, 1 << 56],
        ] {
            let n = Natural::from_limbs(limbs);
            let of_row = slean_base::term_data::literal_of(digits(&n.to_le_bytes()));
            let of_number = slean_base::term_data::nat_literal(n.limbs());
            assert_eq!(of_row, of_number, "{n}");
        }
    }

    /// spec 014 FR78: a file holds a name with a number from 2^64 on by the number's digits, and gives it back. Digits that say such a number in another way, or none, are
    /// refused where the name is read: a second row of a name would be a second name.
    #[test]
    fn a_name_with_a_long_number_is_held_by_its_digits() {
        use crate::form::changed::{Apart, ByHand};
        use crate::form::layout::Table;
        use slean_term::TermsMut as _;
        const LONG: &str = "18446744073709551616";
        // The numbers in the names of a file, in decimal and in limbs.
        type Numbers = Vec<(String, Vec<u64>)>;
        let read = |file: Vec<u8>| -> Result<Numbers, Error> {
            let pack = Pack::of_bytes(file).unwrap();
            let t = TermTables::of(&pack)?;
            let mut out = Vec::new();
            for i in 0..t.n_names {
                if let NameView::Num(_, n) = t.name(i)? {
                    out.push((
                        t.name_number_digits(n)?.into_owned(),
                        t.name_number_limbs(n)?,
                    ));
                }
            }
            Ok(out)
        };
        let (file, long) = ByHand::default()
            .file(|b| {
                let x = b.mk_name_num(NameId::ANONYMOUS, 7);
                b.mk_name_num_of_digits(x, LONG)
            })
            .unwrap();
        assert_eq!(
            read(file.clone()).unwrap(),
            [("7".into(), vec![7]), (LONG.into(), vec![0, 1])]
        );
        let pack = Pack::of_bytes(file.clone()).unwrap();
        let t = TermTables::of(&pack).unwrap();
        let NameView::Num(_, NameNumber::Big(digits)) = t.name(long.0).unwrap() else {
            panic!("a number of 65 bits that has no digits")
        };
        let apart = Apart::of(&file).unwrap();
        let (piece, _) = apart.place(Table::Str, digits.0).unwrap();
        let at = apart.pieces[piece]
            .windows(LONG.len())
            .position(|w| w == LONG.as_bytes())
            .unwrap();
        let with = |digits: &str| {
            let mut other = apart.clone();
            other.pieces[piece][at..at + LONG.len()].copy_from_slice(digits.as_bytes());
            read(other.file())
        };
        let next = "18446744073709551617";
        assert_eq!(with(next).unwrap()[1], (next.into(), vec![1, 1]));
        for other in [
            "08446744073709551616",
            "1844674407370955161x",
            "00000000000000000007",
        ] {
            assert!(with(other).is_err(), "{other}");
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
