//! Where the writer has a file's rows from ([`Rows`]), by their numbers in the file: tables that were made in the file's own order ([`super::own`]), or rows that
//! get other numbers ([`Renumbered`]), a library's.

use super::layout::Table;
use super::order::{Order, UNASKED};
use crate::adapter::PartInfo;
use crate::format::{ConstRow, ModuleRow, NONE, Ref, SectionKind};
use crate::raw::Error;
use slean_base::code_exts::CodeExt;
use slean_term::{
    DataValue, ExprId, ExprView, FVarId, KVMap, LevelId, LevelView, LevelsId, MDataId, NameId,
    NameNumber, NameView, NatId, NatValue, Preresolved, SourceInfo, StrId, SyntaxId, SyntaxNode,
};

/// A file's rows, and what they refer to, by their numbers in the file.
pub(crate) trait Rows: Sync {
    /// How many rows of `table` the file has. (None of those that the writer makes itself: the indexes, the `.ilean`s, C, proofs.)
    fn count(&self, table: Table) -> u32;
    fn str(&self, r: u32) -> Result<&str, Error>;
    fn name(&self, r: u32) -> Result<NameView, Error>;
    /// Its `Name.hash`.
    fn name_hash(&self, r: u32) -> Result<u64, Error>;
    fn level(&self, r: u32) -> Result<LevelView, Error>;
    fn levels(&self, r: u32) -> Result<Vec<u32>, Error>;
    fn expr(&self, r: u32) -> Result<ExprView, Error>;
    /// A natural from 2^64 on, its lowest byte first, the last one not 0.
    fn nat(&self, r: u32) -> Result<Vec<u8>, Error>;
    fn mdata(&self, r: u32) -> Result<KVMap, Error>;
    fn syntax(&self, r: u32) -> Result<SyntaxNode, Error>;
    /// A value's kind, its tag and its scalars; its references go behind `refs`.
    fn value(&self, r: u32, refs: &mut Vec<Ref>) -> Result<(u8, u8, &[u8]), Error>;
    fn list(&self, r: u32) -> Result<Vec<u32>, Error>;
    fn constant(&self, r: u32) -> Result<ConstRow, Error>;
    fn part(&self, r: u32) -> Result<PartInfo, Error>;
    fn modules(&self) -> u32;
    fn module(&self, m: u32) -> Result<ModuleRow, Error>;

    /// What `f` makes of the parts of the name `r`, the first one first.
    fn name_parts<R>(
        &self,
        mut r: u32,
        f: impl FnOnce(&[slean_base::names::Part<'_>]) -> R,
    ) -> Result<R, Error>
    where
        Self: Sized,
    {
        use slean_base::names::Part;
        let mut parts = Vec::new();
        loop {
            let (prefix, part) = match self.name(r)? {
                NameView::Anonymous => break,
                NameView::Str(p, s) => (p, Part::Str(self.str(s.0)?)),
                NameView::Num(p, NameNumber::Small(k)) => (p, Part::Num(k)),
                NameView::Num(p, NameNumber::Big(digits)) => (p, Part::Big(self.str(digits.0)?)),
            };
            parts.push(part);
            r = prefix.0;
        }
        parts.reverse();
        Ok(f(&parts))
    }

    /// The array of the functions among the entries `code` of an official file, if it has any.
    fn array_of_functions(&self, code: u32) -> Result<Option<u32>, Error>
    where
        Self: Sized,
    {
        if code == NONE {
            return Ok(None);
        }
        let (mut pairs, mut its) = (Vec::new(), Vec::new());
        self.value(code, &mut pairs)?;
        for pair in pairs {
            let Ref::Value(pair) = pair else { continue };
            its.clear();
            self.value(pair, &mut its)?;
            let [Ref::Name(ext), Ref::Value(functions)] = its[..] else {
                continue;
            };
            let is_functions = |parts: &[slean_base::names::Part<'_>]| {
                CodeExt::Functions.name().is(parts.iter().copied())
            };
            if self.name_parts(ext, is_functions)? {
                return Ok(Some(functions));
            }
        }
        Ok(None)
    }

    /// Each of these functions' name, in their order. (One without a name has the anonymous one.)
    fn functions_in(&self, code: u32) -> Result<Vec<u32>, Error>
    where
        Self: Sized,
    {
        let Some(functions) = self.array_of_functions(code)? else {
            return Ok(Vec::new());
        };
        let (mut rows, mut its) = (Vec::new(), Vec::new());
        self.value(functions, &mut rows)?;
        let bad = || Error::Shape {
            table: SectionKind::IrIndex,
            id: functions.into(),
        };
        let mut all = Vec::with_capacity(rows.len());
        for function in rows {
            let Ref::Value(function) = function else {
                return Err(bad());
            };
            its.clear();
            self.value(function, &mut its)?;
            let name = its.first().and_then(|name| name.name());
            all.push(name.ok_or_else(bad)?);
        }
        Ok(all)
    }

    /// The functions of `of` in their order, each one's name ([`super::layout::module::FUNCTIONS`]).
    fn functions(&self, of: &ModuleRow) -> Result<Vec<u32>, Error>
    where
        Self: Sized,
    {
        self.functions_in(match of.is_module {
            true => of.ir[1],
            false => of.entries[0],
        })
    }

    /// Whether some official file of `of` has functions that aren't in the order of their names' hashes, each above the one before ([`super::layout::module::OUT_OF_ORDER`]).
    fn is_out_of_order(&self, of: &ModuleRow) -> Result<bool, Error>
    where
        Self: Sized,
    {
        for code in of.entries.into_iter().chain(of.ir) {
            let names = self.functions_in(code)?.into_iter();
            let hashes = names.map(|name| self.name_hash(name));
            if !hashes
                .collect::<Result<Vec<_>, _>>()?
                .is_sorted_by(|a, b| a < b)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// The rows `rows`, in the order `order`. (A row that this one has no number for isn't there.)
pub(super) struct Renumbered<'a, R> {
    pub rows: &'a R,
    pub order: &'a Order,
}

impl<R: Rows> Renumbered<'_, R> {
    fn new(&self, table: Table, row: u32) -> u32 {
        let new = self.order.new[table as usize][row as usize];
        // (a mistake of the walk's, and none of the pack's: a file with this number in it would say something else, "none" in some places)
        assert_ne!(new, UNASKED, "{table:?} row {row} has no number");
        new
    }
    fn old(&self, table: Table, row: u32) -> u32 {
        self.order.old[table as usize][row as usize]
    }
    fn new_name(&self, n: NameId) -> NameId {
        NameId(self.new(Table::Name, n.0))
    }
    fn new_str(&self, s: StrId) -> StrId {
        StrId(self.new(Table::Str, s.0))
    }
    fn new_level(&self, l: LevelId) -> LevelId {
        LevelId(self.new(Table::Level, l.0))
    }
    fn new_expr(&self, e: ExprId) -> ExprId {
        ExprId(self.new(Table::Expr, e.0))
    }
    fn new_nat(&self, n: NatValue) -> NatValue {
        match n {
            NatValue::Big(n) => NatValue::Big(NatId(self.new(Table::Nat, n.0))),
            n => n,
        }
    }
    fn value_or_none(&self, v: u32) -> u32 {
        match v {
            NONE => NONE,
            v => self.new(Table::Value, v),
        }
    }
}

impl<R: Rows> Rows for Renumbered<'_, R> {
    fn count(&self, table: Table) -> u32 {
        match table {
            // (these stay as they are)
            Table::Const | Table::Part => self.rows.count(table),
            table => self.order.old[table as usize].len() as u32,
        }
    }

    fn str(&self, r: u32) -> Result<&str, Error> {
        self.rows.str(self.old(Table::Str, r))
    }

    fn name(&self, r: u32) -> Result<NameView, Error> {
        Ok(match self.rows.name(self.old(Table::Name, r))? {
            NameView::Anonymous => NameView::Anonymous,
            NameView::Str(p, s) => NameView::Str(self.new_name(p), self.new_str(s)),
            NameView::Num(p, k) => {
                let k = match k {
                    NameNumber::Big(digits) => NameNumber::Big(self.new_str(digits)),
                    k => k,
                };
                NameView::Num(self.new_name(p), k)
            }
        })
    }

    fn name_hash(&self, r: u32) -> Result<u64, Error> {
        self.rows.name_hash(self.old(Table::Name, r))
    }

    fn level(&self, r: u32) -> Result<LevelView, Error> {
        let l = |l| self.new_level(l);
        Ok(match self.rows.level(self.old(Table::Level, r))? {
            LevelView::Zero => LevelView::Zero,
            LevelView::Succ(a) => LevelView::Succ(l(a)),
            LevelView::Max(a, b) => LevelView::Max(l(a), l(b)),
            LevelView::IMax(a, b) => LevelView::IMax(l(a), l(b)),
            LevelView::Param(n) => LevelView::Param(self.new_name(n)),
            LevelView::MVar(n) => LevelView::MVar(self.new_name(n)),
        })
    }

    fn levels(&self, r: u32) -> Result<Vec<u32>, Error> {
        let its = self.rows.levels(self.old(Table::Levels, r))?;
        Ok(its.into_iter().map(|l| self.new(Table::Level, l)).collect())
    }

    fn expr(&self, r: u32) -> Result<ExprView, Error> {
        let (e, n) = (|e| self.new_expr(e), |n| self.new_name(n));
        Ok(match self.rows.expr(self.old(Table::Expr, r))? {
            ExprView::BVar(k) => ExprView::BVar(k),
            ExprView::FVar(f) => ExprView::FVar(FVarId(self.new(Table::Name, f.0))),
            ExprView::MVar(x) => ExprView::MVar(n(x)),
            ExprView::Sort(l) => ExprView::Sort(self.new_level(l)),
            ExprView::Const(c, ls) => {
                ExprView::Const(n(c), LevelsId(self.new(Table::Levels, ls.0)))
            }
            ExprView::App(f, a) => ExprView::App(e(f), e(a)),
            ExprView::Lam(x, t, b, i) => ExprView::Lam(n(x), e(t), e(b), i),
            ExprView::Pi(x, t, b, i) => ExprView::Pi(n(x), e(t), e(b), i),
            ExprView::Let(x, t, v, b, i) => ExprView::Let(n(x), e(t), e(v), e(b), i),
            ExprView::Nat(k) => ExprView::Nat(self.new_nat(k)),
            ExprView::Str(s) => ExprView::Str(self.new_str(s)),
            ExprView::MData(d, x) => ExprView::MData(MDataId(self.new(Table::MData, d.0)), e(x)),
            ExprView::Proj(s, k, x) => ExprView::Proj(n(s), k, e(x)),
        })
    }

    fn nat(&self, r: u32) -> Result<Vec<u8>, Error> {
        self.rows.nat(self.old(Table::Nat, r))
    }

    fn mdata(&self, r: u32) -> Result<KVMap, Error> {
        let mut map = self.rows.mdata(self.old(Table::MData, r))?;
        for (k, v) in &mut map.0 {
            *k = self.new_name(*k);
            match v {
                DataValue::String(s) => *s = self.new_str(*s),
                DataValue::Name(n) => *n = self.new_name(*n),
                DataValue::Nat(n) => *n = self.new_nat(*n),
                DataValue::Int { mag, .. } => *mag = self.new_nat(*mag),
                DataValue::Syntax(s) => *s = SyntaxId(self.new(Table::Syntax, s.0)),
                _ => {}
            }
        }
        Ok(map)
    }

    fn syntax(&self, r: u32) -> Result<SyntaxNode, Error> {
        let mut s = self.rows.syntax(self.old(Table::Syntax, r))?;
        let info = |i: &mut SourceInfo| {
            if let SourceInfo::Original {
                leading, trailing, ..
            } = i
            {
                leading.str = self.new_str(leading.str);
                trailing.str = self.new_str(trailing.str);
            }
        };
        match &mut s {
            SyntaxNode::Missing => {}
            SyntaxNode::Node {
                info: i,
                kind,
                args,
            } => {
                info(i);
                *kind = self.new_name(*kind);
                let new = |a: &mut SyntaxId| *a = SyntaxId(self.new(Table::Syntax, a.0));
                args.iter_mut().for_each(new);
            }
            SyntaxNode::Atom { info: i, val } => {
                info(i);
                *val = self.new_str(*val);
            }
            SyntaxNode::Ident {
                info: i,
                raw_val,
                val,
                preresolved,
            } => {
                info(i);
                raw_val.str = self.new_str(raw_val.str);
                *val = self.new_name(*val);
                for p in preresolved.iter_mut() {
                    match p {
                        Preresolved::Namespace(n) => *n = self.new_name(*n),
                        Preresolved::Decl(n, fields) => {
                            *n = self.new_name(*n);
                            fields.iter_mut().for_each(|f| *f = self.new_str(*f));
                        }
                    }
                }
            }
        }
        Ok(s)
    }

    fn value(&self, r: u32, refs: &mut Vec<Ref>) -> Result<(u8, u8, &[u8]), Error> {
        let from = refs.len();
        let its = self.rows.value(self.old(Table::Value, r), refs)?;
        for f in &mut refs[from..] {
            *f = match *f {
                Ref::Scalar(v) => Ref::Scalar(v),
                Ref::Value(v) => Ref::Value(self.new(Table::Value, v)),
                Ref::Nat(v) => Ref::Nat(self.new(Table::Value, v)),
                Ref::Name(n) => Ref::Name(self.new(Table::Name, n)),
                Ref::Level(l) => Ref::Level(self.new(Table::Level, l)),
                Ref::Expr(e) => Ref::Expr(self.new(Table::Expr, e)),
                Ref::Str(s) => Ref::Str(self.new(Table::Str, s)),
            };
        }
        Ok(its)
    }

    fn list(&self, r: u32) -> Result<Vec<u32>, Error> {
        let its = self.rows.list(self.old(Table::List, r))?;
        Ok(its.into_iter().map(|n| self.new(Table::Name, n)).collect())
    }

    fn constant(&self, r: u32) -> Result<ConstRow, Error> {
        let c = self.rows.constant(r)?;
        Ok(ConstRow {
            name: self.new(Table::Name, c.name),
            level_params: self.new(Table::List, c.level_params),
            ty: self.new(Table::Expr, c.ty),
            value: match c.value {
                NONE => NONE,
                value => self.new(Table::Expr, value),
            },
            extra: self.value_or_none(c.extra),
            ..c
        })
    }

    fn part(&self, r: u32) -> Result<PartInfo, Error> {
        let p = self.rows.part(r)?;
        Ok(PartInfo {
            imports: self.new(Table::Value, p.imports),
            entries: self.new(Table::Value, p.entries),
            extra: self.new(Table::List, p.extra),
            ..p
        })
    }

    fn modules(&self) -> u32 {
        self.rows.modules()
    }

    fn module(&self, m: u32) -> Result<ModuleRow, Error> {
        let row = self.rows.module(m)?;
        Ok(ModuleRow {
            name: self.new(Table::Name, row.name),
            imports: self.value_or_none(row.imports),
            extra_const_names: self.new(Table::List, row.extra_const_names),
            entries: row.entries.map(|v| self.value_or_none(v)),
            ir: row.ir.map(|v| self.value_or_none(v)),
            package: self.new(Table::Name, row.package),
            ..row
        })
    }
}

/// The bytes of the number with these limbs, the lowest one first, without zeros at the end.
pub(super) fn nat_bytes(limbs: &[u64]) -> Vec<u8> {
    let mut b: Vec<u8> = limbs.iter().flat_map(|l| l.to_le_bytes()).collect();
    while b.last() == Some(&0) {
        b.pop();
    }
    b
}
