//! What a file says by names (spec 017 FR53, DEC-9): its modules, its constants and its functions by half of their `Name.hash`, sorted, so that a reader finds one
//! with a binary search, and compares the names of those that it finds ([`crate::form::layout::index`]). The indexes are derived from the tables; whoever checks a
//! file holds them beside these ([`crate::form::agree`]).

use crate::form::read::Form;
use crate::format::*;
use crate::raw::{Error, Pack};
use crate::terms::TermTables;
use slean_base::code_exts::CodeExt;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_term::{NameNumber, NameView, StrId};
use std::collections::BTreeMap;

/// spec 017 FR74: a module of the package pack `pack` that has another's name, by its row: two that one name
/// finds ([`Index::modules`]).
pub fn of_one_name(pack: &Pack) -> Result<Option<u32>, Error> {
    let mut alike = pack.form().alike().peekable();
    if alike.peek().is_none() {
        return Ok(None);
    }
    let (names, modules) = (TermTables::of(pack)?, pack.modules()?);
    let (mut same, mut seen) = (Same::default(), FxHashSet::default());
    for row in alike {
        if !seen.insert(same.number((0, &names), modules.get(row)?.name)?) {
            return Ok(Some(row));
        }
    }
    Ok(None)
}

/// Which rows of some packs' names are one name: they have one number here. Each row that somebody asks for, or that such a one begins with, is looked at once, and so is each
/// text: whatever a file says, that takes no longer than all of it is long. (By trees: who made a file can have picked texts that would have one place in a hash table.)
#[derive(Default)]
pub(crate) struct Same<'a> {
    /// The numbers of the rows that were looked at, by which pack they're of and which row it is.
    of_row: FxHashMap<(u32, u32), u32>,
    /// The number of a name by that of what it begins with, and by its last part: which kind it is, and its own number, or that of its text. The anonymous one has 0.
    of_name: BTreeMap<(u32, u8, u64), u32>,
    /// The numbers of the texts, by their rows and by themselves.
    of_str: FxHashMap<(u32, u32), u64>,
    of_text: BTreeMap<&'a str, u64>,
}

impl<'a> Same<'a> {
    /// The number of the name `id` of the pack `pack`, whose tables these are.
    pub(crate) fn number(
        &mut self,
        (pack, tt): (u32, &TermTables<'a>),
        id: u32,
    ) -> Result<u32, Error> {
        let (mut above, mut at) = (Vec::new(), id);
        // (a name's prefix is an earlier row: this ends)
        let mut number = loop {
            if let Some(known) = self.of_row.get(&(pack, at)) {
                break *known;
            }
            // (the digits of a large number aren't looked at: these would be gone through for each name that has them)
            let (prefix, kind, part) = match tt.name_as_said(at)? {
                NameView::Anonymous => break 0,
                NameView::Str(p, s) => (p, 0, self.text((pack, tt), s)?),
                NameView::Num(p, NameNumber::Small(n)) => (p, 1, n),
                NameView::Num(p, NameNumber::Big(digits)) => (p, 2, self.text((pack, tt), digits)?),
            };
            above.push((at, kind, part));
            at = prefix.0;
        };
        for (row, kind, part) in above.into_iter().rev() {
            let next = self.of_name.len() as u32 + 1;
            number = *self.of_name.entry((number, kind, part)).or_insert(next);
            self.of_row.insert((pack, row), number);
        }
        Ok(number)
    }

    /// The number of the string `s`: that of its text.
    fn text(&mut self, (pack, tt): (u32, &TermTables<'a>), s: StrId) -> Result<u64, Error> {
        if let Some(known) = self.of_str.get(&(pack, s.0)) {
            return Ok(*known);
        }
        let next = self.of_text.len() as u64;
        let number = *self.of_text.entry(tt.str(s.0)?).or_insert(next);
        self.of_str.insert((pack, s.0), number);
        Ok(number)
    }
}

/// A file's modules and constants by their names.
pub struct Index<'a> {
    pack: &'a Pack,
    form: &'a Form,
}

/// Those of `rows`, which a file's index has found by half of the hash `hash`, whose name has all of it.
fn with_all_of(
    hash: u64,
    rows: impl Iterator<Item = u32>,
    its: impl Fn(u32) -> Result<u64, Error>,
) -> Result<std::vec::IntoIter<u32>, Error> {
    let mut found = Vec::new();
    for row in rows {
        if its(row)? == hash {
            found.push(row);
        }
    }
    Ok(found.into_iter())
}

impl<'a> Index<'a> {
    /// The index of `pack`; an error where it has none of its constants.
    pub fn of(pack: &'a Pack) -> Result<Index<'a>, Error> {
        let form = pack.form();
        match form.rows(SectionKind::Index) == form.rows(SectionKind::Const) {
            true => Ok(Index { pack, form }),
            false => Err(Error::Missing(SectionKind::Index)),
        }
    }

    /// The module rows whose name has this `Name.hash`, in row order; some of another name, too.
    pub fn modules(&self, hash: u64) -> impl Iterator<Item = u32> + 'a {
        self.form.modules_of(hash)
    }

    /// The rows of all constants whose name has the hash `hash`, and of some with another one that begins alike: for who compares the names.
    pub fn consts_like(&self, hash: u64) -> Result<impl Iterator<Item = u32> + 'a, Error> {
        Ok(self
            .form
            .found(SectionKind::Index, hash)?
            .map(|its| its.row))
    }

    /// The constant rows whose name has this `Name.hash`, in row order.
    pub fn consts(&self, hash: u64) -> Result<impl Iterator<Item = u32> + 'a, Error> {
        let (names, consts) = (TermTables::of(self.pack)?, self.pack.consts()?);
        with_all_of(hash, self.consts_like(hash)?, |row| {
            names.name_hash(consts.get(row)?.name)
        })
    }
}

impl Index<'_> {
    /// Whether there's a constant whose name has this `Name.hash`.
    pub fn has(&self, hash: u64) -> Result<bool, Error> {
        for its in self.form.found(SectionKind::Index, hash)? {
            if self.form.name_hash(self.form.name_of_constant(its.row)?)? == hash {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// A file's functions by their names.
pub struct IrIndex<'a> {
    pack: &'a Pack,
}

impl<'a> IrIndex<'a> {
    pub fn of(pack: &'a Pack) -> Result<IrIndex<'a>, Error> {
        Ok(IrIndex { pack })
    }

    /// Whether there's a function whose name has this `Name.hash`.
    pub fn has(&self, hash: u64) -> Result<bool, Error> {
        let form = self.pack.form();
        for its in form.found(SectionKind::IrIndex, hash)? {
            if form.name_hash(its.name)? == hash {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The value rows of the IR declarations whose name has this `Name.hash`, in row order.
    pub fn decls(&self, hash: u64) -> Result<impl Iterator<Item = u32> + 'a, Error> {
        let (form, names) = (self.pack.form(), TermTables::of(self.pack)?);
        let mut rows = Vec::new();
        for its in form.found(SectionKind::IrIndex, hash)? {
            if names.name_hash(its.name)? == hash {
                rows.push(code_of_function(self.pack, form, its.row)?);
            }
        }
        rows.sort_unstable();
        rows.dedup();
        Ok(rows.into_iter())
    }
}

/// The error of the function `n`, which isn't where the front says.
fn no_function(n: u32) -> Error {
    Error::Shape {
        table: SectionKind::IrIndex,
        id: n.into(),
    }
}

/// The value that is the array of the functions of the module `module` of a file with an index; [`NONE`] where it has none.
fn functions_of(pack: &Pack, form: &Form, module: u32) -> Result<u32, Error> {
    form.functions_of(module, |entries| {
        let its = match entries {
            NONE => None,
            entries => functions_in(&TermTables::of(pack)?, &pack.values()?, entries)?,
        };
        Ok(its.unwrap_or(NONE))
    })
}

/// The value that is the code of the function `n` of a file with an index.
fn code_of_function(pack: &Pack, form: &Form, n: u32) -> Result<u32, Error> {
    let (module, place) = form.function(n)?;
    match pack
        .values()?
        .get(functions_of(pack, form, module)?)?
        .field(place)?
    {
        Ref::Value(row) => Ok(row),
        _ => Err(no_function(n)),
    }
}

/// The function that `is` says of the array `functions` of the module `module`, found by the hash `hash` of its name: the value that is its code. `None` where nobody
/// can say it so: the array isn't that of the functions which the index has.
pub fn function_among(
    pack: &Pack,
    (module, functions): (u32, u32),
    hash: u64,
    is: impl Fn(u32) -> Result<bool, Error>,
) -> Result<Option<Option<u32>>, Error> {
    let form = pack.form();
    if module >= form.modules() || functions_of(pack, form, module)? != functions {
        return Ok(None);
    }
    for its in form.found(SectionKind::IrIndex, hash)? {
        if form.module_of_function(its.row)? == module && is(its.name)? {
            return code_of_function(pack, form, its.row).map(|row| Some(Some(row)));
        }
    }
    Ok(Some(None))
}

/// Whether in each of its official files the functions of the module `module` of `pack` are in the order of their names' hashes, each above the one before: then no two have one name, and Lean's
/// search by halves finds each of them, as whoever asks the index does. `None` where the pack has no such module.
pub fn is_in_order(pack: &Pack, module: u32) -> Option<bool> {
    let form = pack.form();
    (module < form.modules()).then(|| !form.is_out_of_order(module))
}

/// The array of the functions among the entries `entries` of a module's code (`declMapExt`'s), if it has any.
pub(crate) fn functions_in(
    names: &TermTables<'_>,
    values: &crate::raw::Values<'_>,
    entries: u32,
) -> Result<Option<u32>, Error> {
    let functions = CodeExt::Functions.name().into();
    for pair in values.get(entries)?.fields() {
        let Ref::Value(pair) = pair? else { continue };
        let pair = values.get(pair)?;
        if pair.len() == 2
            && let (Ref::Name(ext), Ref::Value(its)) = (pair.field(0)?, pair.field(1)?)
            && names.is_name(ext, &functions)?
        {
            return Ok(Some(its));
        }
    }
    Ok(None)
}
