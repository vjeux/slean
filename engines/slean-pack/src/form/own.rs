//! A module's own file, made straight of its objects: Lean's in memory, or those of its official files. No official file is made on the way, and no table twice:
//! the rows get the file's own numbers as [`super::walk`] comes to them, one official file's after the other's ([`module::SHOWN`]).

use super::layout::{REST, TABLES, module};
use super::walk::{Walk, flag};
use super::write::{Beside, Kind, of_rows};
use crate::adapter::{Counted, Error, PartInfo, const_row};
use crate::format::{Level, ModuleRow, NONE, Ref, const_kind};
use slean_base::names::{Name, Part};
use slean_olean::decode::constant_in;
use slean_olean::writer::{Child, Node, ObjGraph};
use slean_term::decl::{Parts, Valued};
use slean_term::{Builder, ExprId, NameId, Terms, TermsMut};

type Result<T> = std::result::Result<T, Error>;

/// One of a module's official files: what its head says, and the object that's all it has, a `ModuleData`.
pub struct Official<Id> {
    pub level: u8,
    pub version: u8,
    pub flags: u8,
    /// The address that the first file of its chain is for; 0 for the others, which follow from that.
    pub base_addr: u64,
    pub lean_version: String,
    pub githash: String,
    pub root: Child<Id>,
}

/// A module's rows as they're gathered.
pub struct Own<'g, 's, G: ObjGraph> {
    walk: Walk<'g, 's, G>,
    row: ModuleRow,
    /// Of each group how many rows of each table are there at its end ([`super::order::Order::ends`]).
    ends: Vec<(u8, [u32; TABLES])>,
}

/// Which objects of a graph are names, as a module's own file takes them ([`super::walk`]).
pub(crate) struct Names<'g, 's, G: ObjGraph>(Walk<'g, 's, G>);

impl<'g, 's, G: ObjGraph> Names<'g, 's, G> {
    /// `terms` is the only builder of a store with nothing in it.
    pub fn of(g: &'g G, terms: Builder<'s>) -> Self {
        Names(Walk::new(g, terms))
    }

    /// The hash of the name that the object `id` is, if it's one.
    pub fn hash(&mut self, id: G::Id) -> Result<Option<u64>> {
        let name = self.0.name(Child::Obj(id))?;
        Ok(name.map(|name| self.0.rows.terms.name_hash(name)))
    }
}

/// An error about something that isn't what Lean makes there.
fn wrong(what: impl Into<String>) -> Error {
    Error::Olean(slean_olean::Error::Corrupt(what.into()))
}

impl<'g, 's, G: ObjGraph> Own<'g, 's, G> {
    /// Nothing yet of the module `name`, whose objects `g` has; `terms` is the only builder of a store with nothing in it.
    pub fn new(g: &'g G, name: &Name, terms: Builder<'s>) -> Self {
        let mut walk = Walk::new(g, terms);
        // (each part of its name a string, as a file's path has it: spec 017 FR45)
        let string = |n, part: Part<'_>| walk.rows.terms.mk_name_str(n, &part.to_string());
        let name = name.parts().fold(NameId::ANONYMOUS, string).0;
        let row = ModuleRow {
            name,
            imports: NONE,
            entries: [NONE; 3],
            ir: [NONE; 2],
            ..Default::default()
        };
        Own {
            walk,
            row,
            ends: Vec::new(),
        }
    }

    fn name(&mut self, n: Child<G::Id>) -> Result<NameId> {
        let why = "a name whose hash isn't that of its parts, or with a number below 0";
        self.walk
            .name(n)?
            .ok_or_else(|| Error::Unstorable(why.into()))
    }

    fn expr(&mut self, e: Child<G::Id>) -> Result<ExprId> {
        let why = "a term whose data isn't that of its parts, or with an index from 2^32 on or a number below 0";
        self.walk
            .expr(e)?
            .ok_or_else(|| Error::Unstorable(why.into()))
    }

    fn array(&self, a: Child<G::Id>, what: &str) -> Result<Vec<Child<G::Id>>> {
        match a {
            Child::Obj(id) => match self.walk.g.node(id)? {
                Node::Array(all) => Ok(all),
                _ => Err(wrong(format!("expected {what}, an array"))),
            },
            Child::Scalar(_) => Err(wrong(format!("expected {what}, found a number"))),
        }
    }

    /// The row of the array `a`.
    fn array_row(&mut self, a: Child<G::Id>) -> Result<u32> {
        match self.walk.value(a)? {
            Ref::Value(row) => Ok(row),
            _ => Err(wrong("a module's array that is none")),
        }
    }

    /// Adds all of the module's official files, each once, as `of` gives the one of a level: first what everybody sees.
    pub fn add_all(
        &mut self,
        mut of: impl FnMut(u8) -> Option<Official<G::Id>>,
    ) -> std::result::Result<(), (u8, Error)> {
        for (place, level) in (0u8..).zip(module::SHOWN) {
            let mut proofs = Vec::new();
            if let Some(file) = of(level) {
                proofs = self.add(&file).map_err(|e| (level, e))?;
            }
            self.ends.push((2 * place, self.walk.rows.counts()));
            for (c, proof) in proofs {
                self.walk.rows.consts[c].value = self.expr(proof).map_err(|e| (level, e))?.0;
            }
            self.ends.push((2 * place + 1, self.walk.rows.counts()));
        }
        self.ends.push((REST, self.walk.rows.counts()));
        Ok(())
    }

    /// Adds `file`, all but its theorems' proofs: these, each with the place of its constant.
    fn add(&mut self, file: &Official<G::Id>) -> Result<Vec<(usize, Child<G::Id>)>> {
        let Child::Obj(root) = file.root else {
            return Err(wrong("expected a ModuleData"));
        };
        // (v4.37 has two trees of its names besides, which are made anew where somebody asks for them)
        let (fields, scalars) = match self.walk.g.node(root)? {
            Node::Ctor {
                tag: 0,
                fields,
                scalars,
            } if matches!(fields.len(), 5 | 7) => (fields, scalars),
            _ => return Err(wrong("expected a ModuleData")),
        };
        let is_module = flag(scalars)
            .ok_or_else(|| wrong("a ModuleData that doesn't say whether it's a module"))?;
        let imports = self.array_row(fields[0])?;
        let extra = self.array(fields[3], "extraConstNames")?.into_iter();
        let extra = extra
            .map(|n| Ok(self.name(n)?.0))
            .collect::<Result<Vec<u32>>>()?;
        let extra = self.walk.rows.lists.intern(&extra)?;
        let (names, constants) = (
            self.array(fields[1], "constNames")?,
            self.array(fields[2], "constants")?,
        );
        if names.len() != constants.len() {
            return Err(wrong(format!(
                "{} constNames and {} constants",
                names.len(),
                constants.len()
            )));
        }
        let is_code = file.level >= Level::Ir as u8;
        if is_code && let Some(n) = names.first() {
            let n = self.name(*n)?;
            let n = self.walk.rows.terms.name_to_string(n);
            return Err(wrong(format!("the module's code holds the constant {n}")));
        }
        let from = self.walk.rows.next_const()?;
        let mut proofs = Vec::new();
        for (name, c) in names.into_iter().zip(constants) {
            let (at, value) = (self.walk.rows.consts.len(), self.constant(c, file.level)?);
            // (the file keeps no list of names: spec 014 FR90)
            let (own, listed) = (NameId(self.walk.rows.consts[at].name), self.name(name)?);
            if own != listed {
                let [own, listed] = [own, listed].map(|n| self.walk.rows.terms.name_to_string(n));
                return Err(wrong(format!("the constant {own} is listed as {listed}")));
            }
            match value {
                Some(proof) if self.walk.rows.consts[at].kind == const_kind::THM => {
                    proofs.push((at, proof))
                }
                Some(value) => self.walk.rows.consts[at].value = self.expr(value)?.0,
                None => {}
            }
        }
        let consts = (from, self.walk.rows.next_const()?);
        let entries = self.array_row(fields[4])?;
        if self.walk.rows.parts.is_empty() {
            (
                self.row.is_module,
                self.row.imports,
                self.row.extra_const_names,
            ) = (is_module, imports, extra);
        }
        match is_code {
            true => self.row.ir[usize::from(file.level) - 3] = entries,
            false => {
                let l = usize::from(file.level);
                (self.row.consts[l], self.row.entries[l]) = (consts, entries);
            }
        }
        self.walk.rows.parts.push(PartInfo {
            level: file.level,
            version: file.version,
            flags: file.flags,
            base_addr: file.base_addr,
            lean_version: file.lean_version.clone(),
            githash: file.githash.clone(),
            is_module,
            imports,
            entries,
            extra,
            consts,
            module: 0,
        });
        Ok(proofs)
    }

    /// Adds the constant `c`, all but its value: that.
    fn constant(&mut self, c: Child<G::Id>, level: u8) -> Result<Option<Child<G::Id>>> {
        /// The parts of a constant as rows, in the order in which the file has them: its value comes after all else.
        struct Rows<'o, 'g, 's, G: ObjGraph> {
            own: &'o mut Own<'g, 's, G>,
            value: Option<Child<G::Id>>,
        }
        impl<G: ObjGraph> Parts<Child<G::Id>, Child<G::Id>, Child<G::Id>> for Rows<'_, '_, '_, G> {
            type Name = NameId;
            type Expr = ExprId;
            type Count = u64;
            type Error = Error;
            fn name(&mut self, n: Child<G::Id>) -> Result<NameId> {
                self.own.name(n)
            }
            fn expr(&mut self, e: Child<G::Id>) -> Result<ExprId> {
                self.own.expr(e)
            }
            fn value(&mut self, e: Child<G::Id>, _: Valued) -> Result<ExprId> {
                self.value = Some(e);
                Ok(ExprId(NONE))
            }
            fn count(&mut self, c: Child<G::Id>, what: &'static str) -> Result<u64> {
                let n = self.own.walk.small(c)?;
                n.ok_or_else(|| wrong(format!("a constant's {what} that's no number of 64 bits")))
            }
        }
        let c = constant_in(self.walk.g, c)?;
        let mut rows = Rows {
            own: self,
            value: None,
        };
        let c = c.map(&mut rows)?;
        let value = rows.value;
        let mut into = Counted {
            values: &mut self.walk.rows.values,
            lists: &mut self.walk.rows.lists,
        };
        let row = const_row(&mut into, &c, level, 0)?;
        self.walk.rows.consts.push(row);
        Ok(value)
    }

    /// The file.
    pub(crate) fn file(self, beside: Beside, kind: Kind) -> Result<Vec<u8>> {
        // (the constants' ranges of the levels that it lacks are empty, and behind those that it has)
        let mut own = self;
        let mut last = 0;
        for its in &mut own.row.consts {
            match its.0 == its.1 && its.1 == 0 {
                true => *its = (last, last),
                false => last = its.1,
            }
        }
        let mut rows = own.walk.rows;
        // order: their heads by level, each of which is there once
        rows.parts.sort_unstable_by_key(|p| p.level);
        rows.modules.push(own.row);
        let rows = rows.finished();
        Ok(of_rows(&rows, &own.ends, beside, kind.profile)?.file(kind.writer))
    }
}
