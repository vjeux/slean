//! A region's terms by the rows that their objects are made of, for whoever carries one into a store (spec 014 FR95). The kernel reads a constant's type and its
//! value once: by the objects, the pages that these lie on would be made for that alone, each at a signal and with all else that lies there.

#![forbid(unsafe_code)]

use crate::Region;
use lean_obj::Obj;
use slean_base::term_data;
use slean_pack::format::SectionKind;
use slean_pack::raw::Error;
use slean_pack::terms::TermTables;
use slean_term::form::{LevelView, NameView as Parts, NodeOf, Nodes, View};
use slean_term::{
    ExprId, FVarId, LevelId, LevelsId, MDataId, NameId, NameNumber, NameView, NatValue, StrId,
};

/// The terms of a file that has a region. A row is checked as it's read; one of which no object of Lean's can be made is an error, too.
#[derive(Clone, Copy)]
pub struct ByRow(&'static Region);

/// A row of a file, and where its object is, or will be once somebody reads there.
#[derive(Clone, Copy, Debug)]
pub struct Place<T> {
    row: T,
    at: usize,
}

impl<T> Place<T> {
    /// (No other object is ever there.)
    #[inline(always)]
    pub fn at(&self) -> usize {
        self.at
    }
}

impl ByRow {
    /// The expression whose object is at `addr`, or will be: the terms of its file, and which one it is there. `None` where that's no region's.
    pub fn of(addr: usize) -> Option<(ByRow, Place<ExprId>)> {
        if !slean_os::late::is_late(addr) {
            return None;
        }
        let (region, row) = Region::expr_at_address(addr)?;
        let row = ExprId(row);
        Some((ByRow(region), Place { row, at: addr }))
    }

    /// The file's tables.
    #[inline(always)]
    pub fn tables(&self) -> &'static TermTables<'static> {
        self.0.tables()
    }

    /// The name `n`: what's before its last part, and that. (No name with a number past 64 bits has an object in a region.)
    #[inline]
    pub fn name(&self, n: Place<NameId>) -> Result<Parts<Place<NameId>, StrId, u64>, Error> {
        Ok(match self.tables().name(n.row.0)? {
            NameView::Anonymous => Parts::Anonymous,
            NameView::Str(p, s) => Parts::Str(self.name_at(p), s),
            NameView::Num(p, NameNumber::Small(k)) => Parts::Num(self.name_at(p), k),
            NameView::Num(_, NameNumber::Big(_)) => {
                return Err(too_big(SectionKind::Name, n.row.0));
            }
        })
    }

    /// The name that the free variable `x` is: a file has no other number for one.
    pub fn fvar_name(&self, x: FVarId) -> Place<NameId> {
        self.name_at(NameId(x.0))
    }

    /// The object of the name `n`. It isn't read for that.
    pub fn name_object(&self, n: Place<NameId>) -> Obj {
        self.0.name_object(n.row.0)
    }

    /// The object of the metadata `m`, which isn't made late.
    pub fn mdata(&self, m: MDataId) -> Result<Obj, Error> {
        self.0.mdata(m.0).ok_or(Error::Range {
            table: SectionKind::MData,
            id: m.0.into(),
        })
    }

    #[inline(always)]
    fn expr_at(&self, row: ExprId) -> Place<ExprId> {
        let at = self.0.address_of_expr(row.0);
        Place { row, at }
    }

    #[inline(always)]
    fn level_at(&self, row: LevelId) -> Place<LevelId> {
        let at = self.0.address_of_level(row.0);
        Place { row, at }
    }

    #[inline(always)]
    fn name_at(&self, row: NameId) -> Place<NameId> {
        let at = self.0.address_of_name(row.0);
        Place { row, at }
    }
}

/// The hashes of expressions and names that lie in files' regions, worked out of their rows: no page is made for that. (For whoever goes through many of them: the room for what waits
/// meanwhile is there once.)
#[derive(Default)]
pub struct Hashes(Vec<u32>);

impl Hashes {
    /// `Expr.hash` of `e`. `None`: it's no region's, or no object can be made of it, and whoever reads it is told so.
    pub fn expr(&mut self, e: &Obj) -> Option<u32> {
        slean_os::late::is_late(e.addr()).then(|| Region::expr_hash(e.addr(), &mut self.0))?
    }

    /// `Name.hash` of the name `n`. `None` as [`Hashes::expr`] says it.
    pub fn name(&mut self, n: &Obj) -> Option<u64> {
        self.name_at(n.addr())
    }

    /// The same of the name whose object is at `addr`, or will be ([`Place::at`]).
    pub fn name_at(&mut self, addr: usize) -> Option<u64> {
        slean_os::late::is_late(addr).then(|| Region::name_hash(addr, &mut self.0))?
    }
}

/// No object can be made of the row `id`.
#[cold]
fn too_big(table: SectionKind, id: u32) -> Error {
    Error::Shape {
        table,
        id: id.into(),
    }
}

impl Nodes for ByRow {
    type Expr = Place<ExprId>;
    type Level = Place<LevelId>;
    type Levels = LevelsId;
    type Name = Place<NameId>;
    type FVar = FVarId;
    type Index = u32;
    type Nat = NatValue;
    type Str = StrId;
    type MData = MDataId;
    type Unread = Error;

    #[inline(always)]
    fn node(&self, e: Place<ExprId>) -> Result<NodeOf<Self>, Error> {
        let (expr, name) = (|e| self.expr_at(e), |n| self.name_at(n));
        Ok(match self.tables().expr(e.row.0)? {
            View::App(f, a) => View::App(expr(f), expr(a)),
            View::Lam(n, t, b, info) => View::Lam(name(n), expr(t), expr(b), info),
            View::Pi(n, t, b, info) => View::Pi(name(n), expr(t), expr(b), info),
            View::Let(n, t, v, b, nondep) => View::Let(name(n), expr(t), expr(v), expr(b), nondep),
            View::Const(n, ls) => View::Const(name(n), ls),
            View::Sort(l) => View::Sort(self.level_at(l)),
            // (how far a term's variables reach goes by these)
            View::BVar(i) => match term_data::expr_bvar(i.into()) {
                Ok(_) => View::BVar(i),
                Err(_) => return Err(too_big(SectionKind::Expr, e.row.0)),
            },
            View::FVar(x) => View::FVar(x),
            View::MVar(n) => View::MVar(name(n)),
            View::Nat(n) => View::Nat(n),
            View::Str(s) => View::Str(s),
            View::MData(m, e) => View::MData(m, expr(e)),
            View::Proj(n, i, e) => View::Proj(name(n), i, expr(e)),
        })
    }

    fn level_node(
        &self,
        l: Place<LevelId>,
    ) -> Result<LevelView<Place<LevelId>, Place<NameId>>, Error> {
        // (a level's parts are earlier rows: so it's no deeper than its number)
        if u64::from(l.row.0) >= term_data::LEVEL_MAX_DEPTH {
            return Err(too_big(SectionKind::Level, l.row.0));
        }
        let level = |l| self.level_at(l);
        Ok(match self.tables().level(l.row.0)? {
            LevelView::Zero => LevelView::Zero,
            LevelView::Succ(a) => LevelView::Succ(level(a)),
            LevelView::Max(a, b) => LevelView::Max(level(a), level(b)),
            LevelView::IMax(a, b) => LevelView::IMax(level(a), level(b)),
            LevelView::Param(n) => LevelView::Param(self.name_at(n)),
            LevelView::MVar(n) => LevelView::MVar(self.name_at(n)),
        })
    }

    fn levels_of(&self, ls: LevelsId) -> impl Iterator<Item = Result<Place<LevelId>, Error>> {
        let (its, damaged) = match self.tables().level_list(ls.0) {
            Ok(its) => (Some(its), None),
            Err(e) => (None, Some(Err(e))),
        };
        let its = its.into_iter().flatten().map(|l| Ok(self.level_at(l?)));
        its.chain(damaged)
    }
}
