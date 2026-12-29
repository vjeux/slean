//! spec 043 FR34: which functions of a module name which others in their code.
//!
//! A run that's given the code of a function runs whatever that comes to, and nobody asks then: code that's compiled just in time is all runs' of a
//! process. So its record says which functions it was given, and whether one of them comes to a function whose code changed is asked here, once
//! somebody edits that one (`proofs/ChangedNames.lean`: `Comes`).

use crate::adapter::{Error, PartInfo, part_infos, try_name};
use crate::changes::{As, BY_NAME, images_of};
use crate::format::Ref;
use crate::raw::{Error as PackError, Pack, Values};
use crate::terms::TermTables;
use slean_base::compilers_names;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::{self, Name, Part};
use slean_base::part::Part as FilePart;
use slean_olean::ModuleData;
use slean_olean::image::{TAG_ARRAY, TAG_TASK, TAG_THUNK};
use slean_term::{Store, Terms as _};
use std::collections::BTreeSet;
use std::path::Path;

type Result<T> = std::result::Result<T, Error>;

/// Each name that the code of a function of `pack` has, with that function, both by their hashes: the functions that it calls or closes over, and
/// whatever else it names. A function comes to its boxed version, too, whether there's one or not: a closure over it runs that. And one that has the
/// name of what Lean's compiler makes comes to the function that it's made for: the interpreter asks whether that's there, too. So what a function
/// comes to at once goes by its own name and code alone, and is the same in any two versions of the module that have the same of it.
pub fn calls_in(pack: &Pack) -> Result<Vec<(u64, u64)>> {
    let (terms, values) = (TermTables::of(pack)?, pack.values()?);
    let mut all = Vec::new();
    let mut seen = FxHashSet::default();
    for part in part_infos(pack)? {
        each_function(&part, &terms, &values, |name, function| {
            let its = terms.kept_name(name)?;
            let caller = its.lean_hash();
            all.push((names::hash(caller, Part::Str("_boxed")), caller));
            let parts: Vec<Part<'_>> = its.parts().collect();
            if let Some(of) = compilers_names::made_for(&parts) {
                let of: Name = of.into_iter().map(|i| parts[i]).collect();
                all.push((of.lean_hash(), caller));
            }
            seen.clear();
            each_name(&values, function, &mut seen, |name| {
                all.push((terms.name(name)?.hash(), caller));
                Ok(())
            })
        })?;
    }
    all.sort_unstable();
    all.dedup();
    all.retain(|(named, by)| named != by);
    Ok(all)
}

/// Those of `functions`, by their hashes, that the code of any function of `pack` names, a package's: what [`calls_in`] would find of them.
pub fn named_in(pack: &Pack, functions: &BTreeSet<u64>) -> Result<BTreeSet<u64>> {
    let terms = TermTables::of(pack)?;
    // (it has millions of names, and hardly ever one of these at all)
    let rows = terms.rows_of_names(functions)?;
    if rows.is_empty() {
        return Ok(BTreeSet::new());
    }
    let (values, parts) = (pack.values()?, part_infos(pack)?);
    let in_part = |seen: &mut FxHashSet<u32>, i: usize| -> Result<Vec<u64>> {
        let mut found = Vec::new();
        each_function(&parts[i], &terms, &values, |_, function| {
            each_name(&values, function, seen, |name| {
                found.extend(rows.get(&name));
                Ok(())
            })
        })?;
        Ok(found)
    };
    let found = slean_base::desks::each_with(parts.len(), FxHashSet::default, in_part);
    let found: Vec<Vec<u64>> = found.into_iter().collect::<Result<_>>()?;
    Ok(found.into_iter().flatten().collect())
}

/// Whatever names the code of a module has that's in no pack but in `files`, Lean's own, by their hashes, in order: of any functions [`named_in`] finds those among these
/// in a pack made of the files. (What a name is, among objects that don't say their type, is told as for such a pack.)
pub fn names_in_code_of(files: &[(FilePart, &Path)]) -> Result<Vec<u64>> {
    let mut all = Vec::new();
    for img in images_of(files)? {
        let store = Store::new();
        let mut b = store.builder();
        let (mut names, mut seen) = (FxHashMap::default(), FxHashSet::default());
        for part in img.parts() {
            let m = ModuleData::read(&img, part.root())?;
            let mut left = Vec::new();
            for (table, ..) in BY_NAME.iter().filter(|(_, _, kind)| *kind == As::Code) {
                left.extend(m.entries_of(&img, *table)?);
            }
            while let Some(at) = left.pop() {
                if at.is_scalar() || !seen.insert(at.0) {
                    continue;
                }
                if let Some(name) = try_name(&img, &mut b, &mut names, at) {
                    all.push(b.name_hash(name));
                    continue;
                }
                let o = img.obj(at)?;
                match o.tag() {
                    TAG_ARRAY => left.extend(img.array(at)?),
                    TAG_THUNK | TAG_TASK => left.push(o.value()?),
                    _ => left.extend(o.fields()),
                }
            }
        }
    }
    all.sort_unstable();
    all.dedup();
    Ok(all)
}

/// `f` with the name of each function of `part` that has code, and with the value that says it: its body, or what C function it is ([`As::Code`]).
fn each_function(
    part: &PartInfo,
    terms: &TermTables<'_>,
    values: &Values<'_>,
    mut f: impl FnMut(u32, u32) -> Result<()>,
) -> Result<()> {
    let bad = || Error::Pack(PackError::Truncated("a function's code"));
    let of_code = BY_NAME.iter().filter(|(_, _, kind)| *kind == As::Code);
    let of_code: Vec<Name> = of_code.map(|(table, ..)| (*table).into()).collect();
    for table in values.get(part.entries)?.fields() {
        let Ref::Value(table) = table? else {
            return Err(bad());
        };
        let table = values.get(table)?;
        let (Ref::Name(name), Ref::Value(entries)) = (table.field(0)?, table.field(1)?) else {
            return Err(bad());
        };
        let mut has_code = false;
        for table in &of_code {
            has_code |= terms.is_name(name, table)?;
        }
        if !has_code {
            continue;
        }
        for function in values.get(entries)?.fields() {
            let Ref::Value(function) = function? else {
                return Err(bad());
            };
            let Ref::Name(name) = values.get(function)?.field(0)? else {
                return Err(bad());
            };
            f(name, function)?;
        }
    }
    Ok(())
}

/// `f` with each name in the value `row`, but for those that are only in parts of it that are `seen`.
fn each_name(
    values: &Values<'_>,
    row: u32,
    seen: &mut FxHashSet<u32>,
    mut f: impl FnMut(u32) -> Result<()>,
) -> Result<()> {
    let mut left = vec![row];
    while let Some(row) = left.pop() {
        for part in values.get(row)?.fields() {
            match part? {
                Ref::Value(row) => {
                    if seen.insert(row) {
                        left.push(row);
                    }
                }
                Ref::Name(name) => f(name)?,
                _ => {}
            }
        }
    }
    Ok(())
}

/// Who names a function, in the packs that were added.
#[derive(Default)]
pub struct Callers(FxHashMap<u64, Vec<u64>>);

impl Callers {
    /// Adds what [`calls_in`] says of a pack.
    pub fn add(&mut self, calls: &[(u64, u64)]) {
        for &(named, by) in calls {
            self.0.entry(named).or_default().push(by);
        }
    }

    /// The functions that come to one of `changed` by the code of the packs that were added, and those themselves. An error where one of them is one that
    /// `is_it` says yes of: that one.
    ///
    /// Whoever was given a function that comes to one of `changed` was given one of these, or comes to one of them through the code of a pack that wasn't
    /// added: then that code names one of these itself.
    pub fn back_from(
        &self,
        changed: &BTreeSet<u64>,
        is_it: impl Fn(u64) -> bool,
    ) -> std::result::Result<BTreeSet<u64>, u64> {
        let mut left: Vec<u64> = changed.iter().copied().collect();
        let mut seen = changed.clone();
        // (each that comes to one of them, and all that come to that one: until there are no more)
        while let Some(function) = left.pop() {
            if is_it(function) {
                return Err(function);
            }
            for by in self.0.get(&function).into_iter().flatten() {
                if seen.insert(*by) {
                    left.push(*by);
                }
            }
        }
        Ok(seen)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::random::Random;
    use slean_base::record::Id;

    /// spec 043 FR34 (proofs/ChangedNames.lean: `back_right`): beside a table of who comes to whom, worked out for each pair, in random graphs of
    /// functions, some of which aren't added: a package's, whose code names others of these, or any one.
    #[test]
    fn whoever_comes_to_a_changed_function_is_found() {
        const N: usize = 8;
        let mut random = Random::new(11);
        let (mut found, mut none, mut by_a_package) = (0, 0, 0);
        for _ in 0..4_000 {
            let mut calls: Vec<(u64, u64)> = (0..random.below(12))
                .map(|_| (random.below(N) as u64, random.below(N) as u64))
                .collect();
            // (a package's functions, whose names the project's can have too)
            let package = random.below(1 << N) as u64 & random.below(1 << N) as u64;
            let elsewhere = |f: u64| package >> f & 1 == 1;
            let its: Vec<u64> = (0..N as u64).filter(|f| elsewhere(*f)).collect();
            let all: Vec<u64> = (0..N as u64).collect();
            let its_calls: Vec<(u64, u64)> = (0..random.below(6))
                .filter(|_| !its.is_empty())
                .map(|_| {
                    let named = if random.chance(1, 8) { &all } else { &its };
                    (*random.pick(named), *random.pick(&its))
                })
                .collect();
            let named = |f: u64| its_calls.iter().any(|(named, _)| *named == f);
            let mut callers = Callers::default();
            let mut comes = [[false; N]; N];
            (0..N).for_each(|i| comes[i][i] = true);
            // (what stands for a function in a record is its number here)
            let hash = |f: &u64| f << 32 | (f * 7 + 1);
            let hashed: Vec<_> = calls.iter().map(|(a, b)| (hash(a), hash(b))).collect();
            callers.add(&hashed);
            calls.extend(&its_calls);
            for (named, by) in &calls {
                comes[*by as usize][*named as usize] = true;
            }
            for k in 0..N {
                for i in 0..N {
                    for j in 0..N {
                        comes[i][j] |= comes[i][k] && comes[k][j];
                    }
                }
            }
            let mut some = || -> BTreeSet<u64> {
                (0..random.below(3))
                    .map(|_| random.below(N) as u64)
                    .collect()
            };
            let (given, changed) = (some(), some());
            let comes = |f: &u64| changed.iter().any(|c| comes[*f as usize][*c as usize]);
            let ids: BTreeSet<Id> = given.iter().map(|f| Id::of(hash(f))).collect();
            let hashes = changed.iter().map(hash).collect();
            match callers.back_from(&hashes, |f| ids.contains(&Id::of(f)) || elsewhere(f >> 32)) {
                Err(f) => {
                    let f = f >> 32;
                    assert!(given.contains(&f) || elsewhere(f), "{calls:?} {given:?}");
                    assert!(comes(&f), "{calls:?} {given:?} {changed:?}");
                    found += 1;
                }
                // (only a package's code can come to one still, and that names one of them)
                Ok(back) if back.iter().any(|f| named(f >> 32)) => {
                    assert!(its.iter().any(comes), "{calls:?} {given:?} {changed:?}");
                    by_a_package += usize::from(given.iter().any(comes));
                }
                Ok(back) => {
                    assert!(back.iter().all(|f| comes(&(f >> 32))));
                    assert!(!given.iter().any(comes), "{calls:?} {given:?} {changed:?}");
                    none += 1;
                }
            }
        }
        assert!(
            found > 200 && none > 200 && by_a_package > 10,
            "{found} {none} {by_a_package}"
        );
    }
}
