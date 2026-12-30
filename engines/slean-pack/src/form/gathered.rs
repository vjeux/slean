//! A file's rows while it's made: a module's as its objects are gone through ([`super::own`]), a library's as its modules' own files are read ([`crate::merge`]).
//!
//! Each row is there once, and what a row refers to is there before it: whoever puts one in has its parts' numbers from here. So in each table a row's parts have
//! smaller numbers than the row, and every number that a row has is one of its table's.

use super::exprs::Exprs;
use super::layout::{TABLES, Table};
use super::source::{Rows, nat_bytes};
use crate::adapter::PartInfo;
use crate::format::{ConstRow, ModuleRow, Ref, SectionKind};
use crate::raw::{Error, Pack};
use crate::tables::{ListTable, Most, ValueTable, number};
use crate::terms::{Known, TermMap, TermTables};
use slean_term::{
    Builder, ExprId, ExprView, KVMap, LevelId, LevelView, LevelsId, MDataId, NameId, NameView,
    NatId, StrId, SyntaxId, SyntaxNode, Terms,
};

pub(crate) struct Gathered<'s> {
    /// All terms but the expressions: the only builder of a store that had nothing in it.
    pub terms: Builder<'s>,
    pub exprs: Exprs,
    pub values: ValueTable,
    pub lists: ListTable,
    pub consts: Vec<ConstRow>,
    pub parts: Vec<PartInfo>,
    pub modules: Vec<ModuleRow>,
    /// What the numbers of its rows stay below.
    most: u32,
}

/// Which row of a [`Gathered`] each row of a file became that was added to it.
pub(crate) struct Map {
    terms: TermMap,
    values: Vec<u32>,
    lists: Vec<u32>,
}

impl Map {
    pub fn name(&self, r: u32) -> Result<u32, Error> {
        Ok(self.terms.name(NameId(r))?.0)
    }

    pub fn expr(&self, r: u32) -> Result<u32, Error> {
        Ok(self.terms.expr(ExprId(r))?.0)
    }

    pub fn value(&self, r: u32) -> Result<u32, Error> {
        at(&self.values, SectionKind::Value, r).copied()
    }

    pub fn list(&self, r: u32) -> Result<u32, Error> {
        at(&self.lists, SectionKind::List, r).copied()
    }

    /// What a value of the file refers to.
    pub fn reference(&self, r: Ref) -> Result<Ref, Error> {
        Ok(match r {
            Ref::Scalar(x) => Ref::Scalar(x),
            Ref::Value(x) => Ref::Value(self.value(x)?),
            Ref::Nat(x) => Ref::Nat(self.value(x)?),
            Ref::Name(x) => Ref::Name(self.name(x)?),
            Ref::Level(x) => Ref::Level(self.terms.level(LevelId(x))?.0),
            Ref::Expr(x) => Ref::Expr(self.expr(x)?),
            Ref::Str(x) => Ref::Str(self.terms.str(StrId(x))?.0),
        })
    }
}

impl<'s> Gathered<'s> {
    pub fn new(terms: Builder<'s>) -> Self {
        Gathered::below(terms, Most::PACK)
    }

    /// Nothing yet, and its numbers stay below `most`.
    pub fn below(terms: Builder<'s>, most: Most) -> Self {
        Gathered {
            terms,
            exprs: Exprs::below(most.rows),
            values: ValueTable::below(most),
            lists: ListTable::below(most),
            consts: Vec::new(),
            parts: Vec::new(),
            modules: Vec::new(),
            most: most.rows,
        }
    }

    /// Adds all rows of the file `pack` that a row can refer to.
    pub fn add(&mut self, pack: &Pack) -> Result<Map, Error> {
        let (its, values, lists) = (TermTables::of(pack)?, pack.values()?, pack.lists()?);
        let mut terms = its.thaw_but_exprs(&mut self.terms)?;
        terms.exprs.reserve_exact(its.n_exprs as usize);
        for e in 0..its.n_exprs {
            // (what a row refers to has a number once it's been here: so one that says a row behind it is an error)
            let e = its.expr_in(e, &terms)?;
            terms.exprs.push(self.expr(&e)?);
        }
        let mut map = Map {
            terms,
            values: Vec::with_capacity(values.len() as usize),
            lists: Vec::with_capacity(lists.len() as usize),
        };
        let mut refs = Vec::new();
        for v in 0..values.len() {
            let v = values.get(v)?;
            refs.clear();
            for r in v.fields() {
                refs.push(map.reference(r?)?);
            }
            map.values
                .push(self.values.intern(v.kind, v.tag, &refs, v.scalars)?);
        }
        let mut names = Vec::new();
        for l in 0..lists.len() {
            names.clear();
            for n in lists.get(l)? {
                names.push(map.name(n)?);
            }
            map.lists.push(self.lists.intern(&names)?);
        }
        Ok(map)
    }

    pub fn expr(&mut self, v: &ExprView) -> Result<ExprId, Error> {
        self.exprs.intern(v)
    }

    /// The row that `c` is of now.
    pub fn next_const(&self) -> Result<u32, Error> {
        number(SectionKind::Const, self.consts.len(), self.most)
    }

    /// The same of the next module.
    pub fn next_module(&self) -> Result<u32, Error> {
        number(SectionKind::Module, self.modules.len(), self.most)
    }

    /// How many rows each table has by now that a row can refer to. (The others lie where the writer puts them: they're in no group's end.)
    pub fn counts(&self) -> [u32; TABLES] {
        let c = self.terms.used();
        let mut all = [0; TABLES];
        for (table, n) in [
            (Table::Name, c.names),
            (Table::Str, c.strs),
            (Table::Level, c.levels),
            (Table::Levels, c.level_lists),
            (Table::Expr, self.exprs.len() as u32),
            (Table::Nat, c.nats),
            (Table::MData, c.mdatas),
            (Table::Syntax, c.syntaxes),
            (Table::Value, self.values.len() as u32),
            (Table::List, self.lists.len() as u32),
        ] {
            all[table as usize] = n;
        }
        all
    }

    /// The same, all there: what finds a row by its contents goes.
    pub fn finished(mut self) -> Finished<'s> {
        let mut count = self.counts();
        count[Table::Const as usize] = self.consts.len() as u32;
        count[Table::Part as usize] = self.parts.len() as u32;
        self.exprs.is_whole();
        self.values.is_whole();
        self.lists.is_whole();
        Finished { count, all: self }
    }
}

/// A file's rows, all there.
pub(crate) struct Finished<'s> {
    count: [u32; TABLES],
    all: Gathered<'s>,
}

/// The row `r` of `all`; an error where there's none.
fn at<T>(all: &[T], table: SectionKind, r: u32) -> Result<&T, Error> {
    let none = || Error::Row {
        table,
        id: r.into(),
        len: all.len() as u64,
    };
    all.get(r as usize).ok_or_else(none)
}

impl Finished<'_> {
    /// `r`, one of `table`'s; an error where it isn't. (The store ends the process for one that it hasn't.)
    fn one(&self, table: Table, r: u32) -> Result<u32, Error> {
        let len = self.count[table as usize];
        let none = || Error::Row {
            table: super::read::kind(table),
            id: r.into(),
            len: len.into(),
        };
        (r < len).then_some(r).ok_or_else(none)
    }
}

impl Rows for Finished<'_> {
    fn count(&self, table: Table) -> u32 {
        self.count[table as usize]
    }
    fn str(&self, r: u32) -> Result<&str, Error> {
        Ok(self.all.terms.str(StrId(self.one(Table::Str, r)?)))
    }
    fn name(&self, r: u32) -> Result<NameView, Error> {
        Ok(self.all.terms.name_view(NameId(self.one(Table::Name, r)?)))
    }
    fn name_hash(&self, r: u32) -> Result<u64, Error> {
        Ok(self.all.terms.name_hash(NameId(self.one(Table::Name, r)?)))
    }
    fn level(&self, r: u32) -> Result<LevelView, Error> {
        Ok(self
            .all
            .terms
            .level_view(LevelId(self.one(Table::Level, r)?)))
    }
    fn levels(&self, r: u32) -> Result<Vec<u32>, Error> {
        let its = self.all.terms.levels(LevelsId(self.one(Table::Levels, r)?));
        Ok(its.iter().map(|l| l.0).collect())
    }
    fn expr(&self, r: u32) -> Result<ExprView, Error> {
        let none = || Error::Row {
            table: SectionKind::Expr,
            id: r.into(),
            len: self.all.exprs.len() as u64,
        };
        self.all.exprs.view(r).ok_or_else(none)
    }
    fn nat(&self, r: u32) -> Result<Vec<u8>, Error> {
        Ok(nat_bytes(
            self.all.terms.nat(NatId(self.one(Table::Nat, r)?)).limbs(),
        ))
    }
    fn mdata(&self, r: u32) -> Result<KVMap, Error> {
        Ok(self
            .all
            .terms
            .mdata(MDataId(self.one(Table::MData, r)?))
            .clone())
    }
    fn syntax(&self, r: u32) -> Result<SyntaxNode, Error> {
        Ok(self
            .all
            .terms
            .syntax(SyntaxId(self.one(Table::Syntax, r)?))
            .clone())
    }
    fn value(&self, r: u32, refs: &mut Vec<Ref>) -> Result<(u8, u8, &[u8]), Error> {
        let (kind, tag, its, scalars) = self.all.values.row(self.one(Table::Value, r)?);
        refs.extend(its);
        Ok((kind, tag, scalars))
    }
    fn list(&self, r: u32) -> Result<Vec<u32>, Error> {
        Ok(self.all.lists.row(self.one(Table::List, r)?).to_vec())
    }
    fn constant(&self, r: u32) -> Result<ConstRow, Error> {
        at(&self.all.consts, SectionKind::Const, r).copied()
    }
    fn part(&self, r: u32) -> Result<PartInfo, Error> {
        at(&self.all.parts, SectionKind::Parts, r).cloned()
    }
    fn modules(&self) -> u32 {
        self.all.modules.len() as u32
    }
    fn module(&self, m: u32) -> Result<ModuleRow, Error> {
        at(&self.all.modules, SectionKind::Module, m).copied()
    }
}
