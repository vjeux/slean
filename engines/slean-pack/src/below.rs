//! What lies below rows of a pack: all that they refer to, and what that refers to, by the rows alone. For whoever asks something of the objects that would be made of them, and needs none of these.

use crate::format::{Ref, SectionKind};
use crate::raw::{Error, Key, Pack};
use crate::terms::{Known, TermTables};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::Name;
use slean_term::{NameNumber, NameView};
use std::cell::RefCell;
use std::collections::BTreeSet;

/// The rows of each pack that were gone through, each once: those of its values and of all that these refer to.
#[derive(Default)]
pub struct Below(FxHashMap<Key, FxHashSet<(SectionKind, u32)>>);

/// The rows that are still to be gone through. What a row refers to is noted here as it's read ([`Known`]); texts and large numbers refer to nothing.
struct ToDo(RefCell<Vec<(SectionKind, u32)>>);

impl Known for ToDo {
    fn at(&self, table: SectionKind, row: u32) -> Result<u32, Error> {
        if !matches!(table, SectionKind::Str | SectionKind::Nat) {
            self.0.borrow_mut().push((table, row));
        }
        Ok(row)
    }
}

impl Below {
    /// spec 027 FR75: adds to `to` the number `n` of each name `prefix.n` in the value `row` of `pack` and below it, but for the names that are only in rows that were gone through before. A number past a
    /// word isn't added. No more rows than `left` are looked at, which is less by those that were: `false` where there are more.
    pub fn numbers(
        &mut self,
        pack: &Pack,
        row: u32,
        prefix: &Name,
        left: &mut usize,
        to: &mut BTreeSet<u64>,
    ) -> Result<bool, Error> {
        let (terms, values) = (TermTables::of(pack)?, pack.values()?);
        let seen = self.0.entry(pack.key()).or_default();
        let hash = prefix.lean_hash().to_le_bytes();
        let todo = ToDo(RefCell::new(vec![(SectionKind::Value, row)]));
        loop {
            let Some((table, row)) = todo.0.borrow_mut().pop() else {
                return Ok(true);
            };
            if !seen.insert((table, row)) {
                continue;
            }
            let Some(less) = left.checked_sub(1) else {
                return Ok(false);
            };
            *left = less;
            match table {
                SectionKind::Name => match terms.name(row)? {
                    // (what's before it is `prefix`, and has no such name in it)
                    NameView::Num(p, NameNumber::Small(n)) if terms.is_name(p.0, prefix)? => {
                        to.insert(n);
                    }
                    _ => drop(terms.name_in(row, &todo)?),
                },
                SectionKind::Level => drop(terms.level_in(row, &todo)?),
                SectionKind::Levels => drop(terms.levels_in(row, &todo)?),
                SectionKind::Syntax => drop(terms.syntax_in(row, &todo)?),
                SectionKind::MData => drop(terms.mdata_in(row, &todo)?),
                SectionKind::Expr => drop(terms.expr_in(row, &todo)?),
                SectionKind::Value => {
                    let its = values.get(row)?;
                    // (what's made like a name and has another hash is no name's row. Who looks at objects finds a number in it.)
                    if its.tag == 2 && its.len() == 2 && its.scalars.len() == 8 {
                        let is_prefix = match its.field(0)? {
                            Ref::Name(n) => terms.is_name(n, prefix)?,
                            Ref::Scalar(0) => prefix.is_anonymous(),
                            // (two names are the same only where their hashes are)
                            Ref::Value(v) => values.get(v)?.scalars == hash,
                            _ => false,
                        };
                        if let (true, Ref::Scalar(n)) = (is_prefix, its.field(1)?) {
                            to.insert(n);
                            continue;
                        }
                    }
                    for part in its.fields() {
                        let (table, row) = match part? {
                            Ref::Scalar(_) | Ref::Str(_) | Ref::Nat(_) => continue,
                            Ref::Value(v) => (SectionKind::Value, v),
                            Ref::Name(n) => (SectionKind::Name, n),
                            Ref::Level(l) => (SectionKind::Level, l),
                            Ref::Expr(e) => (SectionKind::Expr, e),
                        };
                        todo.at(table, row)?;
                    }
                }
                _ => unreachable!("no row refers to one of that table"),
            }
        }
    }
}
