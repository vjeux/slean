//! The entries of a module's tables by the names that they go by, as its file has them: nothing is made to look at one (spec 017 FR59).

use crate::format::Ref;
use crate::raw::{Error, Pack, ValueView, Values};
use crate::terms::TermTables;
use slean_base::names::ANONYMOUS_HASH;

/// The entries of a table that go by names. An entry is one itself (a tag's), or its first field is one (an IR declaration's, a signature's, a pair's), or the first field of
/// the structure that its first field is: an LCNF `Decl` extends its `Signature`, which holds the name.
pub struct Named<'a> {
    pub names: TermTables<'a>,
    values: Values<'a>,
    entries: ValueView<'a>,
}

fn bad(what: &str) -> Error {
    Error::Directory(what.into())
}

impl<'a> Named<'a> {
    /// Those of the table that the value row `table` of `pack` is.
    pub fn of(pack: &'a Pack, table: u32) -> Result<Self, Error> {
        let (names, values) = (TermTables::of(pack)?, pack.values()?);
        let entries = values.get(table)?;
        Ok(Named {
            names,
            values,
            entries,
        })
    }

    /// The entry at place `at`.
    pub fn entry(&self, at: usize) -> Result<Ref, Error> {
        self.entries.field(at)
    }

    /// Its value row.
    pub fn row(&self, at: usize) -> Result<u32, Error> {
        match self.entry(at)? {
            Ref::Value(d) => Ok(d),
            _ => Err(bad("a named entry that is not a value")),
        }
    }

    /// The expression and the name that the entry at place `at` is made of, where each is a structure of these two.
    pub fn expr_and_name(&self, at: usize) -> Result<(u32, Ref), Error> {
        let its = self.values.get(self.row(at)?)?;
        match (its.field(0)?, its.field(1)?) {
            (Ref::Expr(e), n @ (Ref::Name(_) | Ref::Scalar(0))) => Ok((e, n)),
            _ => Err(bad("an entry that isn't an expression and a name")),
        }
    }

    /// The row of the name that the entry at place `at` goes by, or none for the anonymous one.
    pub fn name(&self, at: usize) -> Result<Option<u32>, Error> {
        let mut its = self.entry(at)?;
        for _ in 0..2 {
            if let Ref::Value(row) = its {
                its = self.values.get(row)?.field(0)?;
            }
        }
        match its {
            Ref::Name(id) => Ok(Some(id)),
            Ref::Scalar(0) => Ok(None),
            _ => Err(bad("an entry without a name")),
        }
    }

    /// The hash of that name.
    pub fn hash(&self, at: usize) -> Result<u64, Error> {
        match self.name(at)? {
            Some(id) => self.names.name_hash(id),
            None => Ok(ANONYMOUS_HASH),
        }
    }
}
