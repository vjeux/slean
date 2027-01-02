//! What a file says once more, so that something is found by its name, held against its tables (spec 014 FR90, spec 017 DEC-15): the indexes of its constants and of its
//! functions, its modules by their names, the names that two of its modules have, and what a module's flags say of its functions' names. An import goes by these, and who
//! checks a file goes by its tables: without this it would call a module right in which an import finds something else.

use super::layout::Table;
use super::read::Form;
use crate::adapter::PartInfo;
use crate::format::{ModuleRow, NONE, Ref, SectionKind};
use crate::index::{Same, functions_in};
use crate::raw::{Error, Pack};
use crate::terms::TermTables;
use slean_base::desks;
use slean_base::hash::table::FxHashSet;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

fn two_things(what: String) -> Error {
    Error::TwoThings(what)
}

/// An error unless the index of the functions of `pack` has each of them once. (An import believes it which name a function has. So a module whose functions are found by
/// their names has no others there.)
pub fn has_each_function_once(pack: &Pack) -> Result<(), Error> {
    let (form, table) = (pack.form(), Table::CodeIndex);
    // (it has as many rows as there are functions)
    let n = form.rows(SectionKind::IrIndex);
    let seen: Vec<AtomicU64> = (0..n.div_ceil(64)).map(|_| AtomicU64::new(0)).collect();
    let piece = |ordinal: usize| {
        let rows = form.index_rows(table, ordinal)?;
        for i in 0..rows.len() {
            let n = rows.get(i).row;
            let is_new =
                |seen: &AtomicU64| seen.fetch_or(1 << (n % 64), Relaxed) >> (n % 64) & 1 == 0;
            if !seen.get(n as usize / 64).is_some_and(is_new) {
                return Err(two_things(format!(
                    "function {n} is there twice by its name, or not at all"
                )));
            }
        }
        Ok(())
    };
    desks::each(form.pieces_of(table), piece)
        .into_iter()
        .collect()
}

/// An error unless an import that asks `pack` for the module `m`, and for what that has, by their names finds what the module's official files `parts` have. (Of the functions
/// if the index has each once: [`has_each_function_once`].)
pub fn agrees(pack: &Pack, m: u32, parts: &[&PartInfo]) -> Result<(), Error> {
    let form = pack.form();
    let names = TermTables::of(pack)?;
    let bad = |what: &str| two_things(format!("module row {m}: {what}"));
    let row = form.module(m)?;
    if !form
        .modules_of(names.name_hash(row.name)?)
        .any(|its| its == m)
    {
        return Err(bad("another one by its name"));
    }
    // (nobody reads it: a file that says something there isn't one of ours)
    if !form.says_no_more(m) {
        return Err(bad("something that no slean says"));
    }
    let functions = functions_of(pack, form, m, parts)?;
    // What it has: each one's name, whether it's a function, and its row.
    let numbers = form
        .numbers_of_functions(m)
        .zip(&functions)
        .map(|(n, name)| (*name, true, n));
    let mut mine: Vec<(u32, bool, u32)> = numbers.collect();
    for c in row.consts.into_iter().flat_map(|(from, to)| from..to) {
        mine.push((form.name_of_constant(c)?, false, c));
    }
    // (a file without an index of its constants says that nobody can ask it for one)
    let is_indexed = form.rows(SectionKind::Index) != 0;
    mine.retain(|(_, is_function, _)| *is_function || is_indexed);
    mine.sort_unstable();
    let mine: Vec<&[(u32, bool, u32)]> = mine.chunk_by(|a, b| a.0 == b.0).collect();
    // Some names at a time: those that another module has, too, and pairs of names that have one hash.
    const SOME: usize = 256;
    let some = |i: usize| -> Result<_, Error> {
        let (mut two, mut alike) = (Vec::new(), Vec::new());
        for mine in mine.chunks(SOME).nth(i).into_iter().flatten() {
            let name = mine[0].0;
            let hash = names.name_hash(name)?;
            let mut found = Vec::new();
            for (is_function, index) in [(false, SectionKind::Index), (true, SectionKind::IrIndex)]
            {
                for its in form.found(index, hash)? {
                    let (of, module) = match is_function {
                        true => (its.name, form.module_of_function(its.row)?),
                        false => (form.name_of_constant(its.row)?, form.module_of(its.row).0),
                    };
                    if module == m {
                        found.push((of, is_function, its.row));
                    } else if of == name {
                        two.push(name);
                    } else if names.name_hash(of)? == hash {
                        alike.push((name, of));
                    }
                }
            }
            if let Some((_, is_function, row)) = mine.iter().find(|its| !found.contains(its)) {
                let what = if *is_function { "function" } else { "constant" };
                let name = names.kept_name(name)?;
                return Err(bad(&format!(
                    "the {what} {name}, row {row}, isn't there by its name"
                )));
            }
        }
        Ok((two, alike))
    };
    let parts = desks::each(mine.len().div_ceil(SOME), some);
    let (mut two, mut same) = (Vec::new(), Same::default());
    for its in parts {
        let (its, alike) = its?;
        two.extend(its);
        for (one, other) in alike {
            if same.number((0, &names), one)? == same.number((0, &names), other)? {
                return Err(bad("one of its names is there twice"));
            }
        }
    }
    if !two.is_empty() {
        let said: FxHashSet<u32> = form.names_of_two().collect();
        // order: whether all are
        if two.iter().any(|name| !said.contains(name)) {
            return Err(bad("another module has a name of its, too"));
        }
    }
    Ok(())
}

/// The names of the functions of the module `m`, whose official files `parts` are, in their order. An error where its row says something else of them.
fn functions_of(pack: &Pack, form: &Form, m: u32, parts: &[&PartInfo]) -> Result<Vec<u32>, Error> {
    let (names, values) = (TermTables::of(pack)?, pack.values()?);
    let bad = |what: &str| Err(two_things(format!("module row {m}: {what}")));
    let named = |entries: u32| -> Result<Vec<u32>, Error> {
        let its = match entries {
            NONE => None,
            entries => functions_in(&names, &values, entries)?,
        };
        let Some(its) = its else {
            return Ok(Vec::new());
        };
        let name = |function: Result<Ref, Error>| {
            let bad = || Error::Shape {
                table: SectionKind::IrIndex,
                id: its.into(),
            };
            match function? {
                Ref::Value(f) => values.get(f)?.field(0)?.name().ok_or_else(bad),
                _ => Err(bad()),
            }
        };
        values.get(its)?.fields().map(name).collect()
    };
    let row = form.module(m)?;
    let functions = named(code_of(&row))?;
    if functions.len() != form.numbers_of_functions(m).len() {
        return bad("how many functions it has");
    }
    // (by the hashes, as who asks for the flag wants to know)
    let mut is_out_of_order = false;
    for entries in row.entries.into_iter().chain(row.ir) {
        let its = named(entries)?
            .into_iter()
            .map(|name| names.name_hash(name));
        is_out_of_order |= !its
            .collect::<Result<Vec<_>, _>>()?
            .is_sorted_by(|a, b| a < b);
    }
    if is_out_of_order != form.is_out_of_order(m) {
        return bad("whether its functions are in the order of their names' hashes");
    }
    let lists = pack.lists()?;
    let mut goes_by = true;
    for p in parts {
        let of = |c: u32| form.name_of_constant(c);
        let consts = (p.consts.0..p.consts.1)
            .map(of)
            .collect::<Result<Vec<_>, _>>()?;
        let extra: Vec<u32> = lists.get(p.extra)?.collect();
        goes_by &= go_by_functions((p.level, row.is_module), &extra, &functions, &consts);
    }
    if goes_by != form.goes_by_functions(m) {
        return bad("whether its extra names are its functions'");
    }
    Ok(functions)
}

/// The value whose functions a module's are ([`super::layout::module::FUNCTIONS`]): its `.ir`'s, or its `.olean`'s outside of the module system.
pub(super) fn code_of(row: &ModuleRow) -> u32 {
    match row.is_module {
        true => row.ir[1],
        false => row.entries[0],
    }
}

/// Whether an import that goes by a module's functions finds the module under the same names as Lean does, which goes by the `extraConstNames` `extra` of its official file
/// of this level: with the names of the constants there, these have to be its functions' ([`crate::together::Functions`]). `functions` and the others are names' rows.
/// And none of its constants has the name of another one there: the import would have the first one that it finds, and Lean has it refused, or the one that says more.
pub(super) fn go_by_functions(
    (level, is_module): (u8, bool),
    extra: &[u32],
    functions: &[u32],
    consts: &[u32],
) -> bool {
    let set = |its: &[u32]| its.iter().copied().collect::<FxHashSet<u32>>();
    let (functions, listed) = (set(functions), set(extra));
    // (two constants of one name have to go together, which an import finds out in Lean's own way)
    let has_two = set(consts).len() != consts.len();
    let consts = set(consts);
    if has_two {
        return false;
    }
    // order: whether it holds of each
    match (level, is_module) {
        // (which no import that goes by names has: `leanir`'s `.ir.sig`, and the code of a module outside of the module system)
        (3, _) | (4, false) => true,
        (4, true) => listed == functions,
        // (without its code: those that are listed)
        (_, true) => listed
            .iter()
            .all(|n| functions.contains(n) || consts.contains(n)),
        // (all but some that are constants: [`crate::together::Functions::Others`])
        // order: whether it holds of each
        (_, false) => {
            listed.is_subset(&functions)
                && functions
                    .iter()
                    .all(|n| listed.contains(n) || consts.contains(n))
        }
    }
}
