//! spec 035 FR51: what a C++ file does before `main`, and which programs have it.
//!
//! A linker takes a file out of an archive for a name that somebody asks for and nobody has so far, and what that file does first is done then. A program has parts of files here. So what a file
//! does first is there where such a name was asked for: it comes with each reference for whose sake a linker would take the file ([`First::comes`]).
//!
//! Who has asked for what, each file says itself. C++ writes an inline function into every file that uses it, and here the first one's stands for all of them. But a file that has it, too, hasn't
//! asked for it, and what its own copy asks for by name, the file has asked for, whatever the first one's does. (Programs with Lean's code had CaDiCaL's own tester within them, and made its data as
//! they began, for a constant of one byte that many files have and that happened to be this one's.)

use super::make::{Object, Place};
use crate::code::{FxMap, FxSet};

/// What each file of a library does first: the parts that say it, by the file's number.
pub(super) struct First {
    of: Vec<Vec<u32>>,
    /// Whether none does anything.
    is_nothing: bool,
    /// What every program does, whatever it has: what a file of Rust's does.
    pub always: Vec<u32>,
}

/// One file of it.
#[derive(Clone, Copy)]
pub(super) struct One<'a, 'b> {
    pub number: u32,
    pub object: &'a Object<'a>,
    /// The part of each of its sections; none where another file's stands for it.
    pub parts: &'b [Option<u32>],
}

/// The symbols that are referred to by what a section has beside it, by the section's number: a function's records for the unwinder, and their tables.
pub(super) type Besides = FxMap<usize, Vec<usize>>;

impl First {
    pub fn of<'a, 'b>(files: impl Iterator<Item = One<'a, 'b>>) -> First {
        let mut first = First {
            of: Vec::new(),
            is_nothing: true,
            always: Vec::new(),
        };
        for file in files {
            let mut its = Vec::new();
            for (section, part) in file.object.sections.iter().zip(file.parts) {
                if let (Some(section), Some(part)) = (section, part)
                    && section.kind.runs_first()
                {
                    match section.stays {
                        true => first.always.push(*part),
                        false => its.push(*part),
                    }
                }
            }
            first.is_nothing &= its.is_empty();
            first.of.push(its);
        }
        first
    }

    /// What the file does first that has `place`.
    pub fn with(&self, place: &Place) -> &[u32] {
        &self.of[place.of as usize]
    }

    /// (Only where it's asked: for a file that has what others may have as well.)
    pub fn besides(&self, object: &Object<'_>) -> Result<Besides, String> {
        let mut all = Besides::default();
        if self.is_nothing || !object.symbols.iter().any(|symbol| symbol.shared) {
            return Ok(all);
        }
        for (of, it) in &object.beside {
            let its = object.sections.get(*it).and_then(Option::as_ref);
            let its = its.iter().flat_map(|section| &section.refs);
            (all.entry(*of).or_default()).extend(its.map(|raw| raw.symbol));
        }
        for section in &object.unwinding {
            let records = section.records()?;
            let commons = records.iter().filter(|r| r.goes_by.is_none());
            let commons: FxMap<usize, _> = commons.map(|r| (r.at, r.refs)).collect();
            for record in &records {
                let common = record.goes_by.and_then(|at| commons.get(&at));
                let (Some(common), Some((function, others))) = (common, record.refs.split_first())
                else {
                    continue;
                };
                let function = object.symbols.get(function.symbol);
                if let Some(of) = function.and_then(|function| function.section) {
                    let others = others.iter().chain(*common);
                    (all.entry(of).or_default()).extend(others.map(|raw| raw.symbol));
                }
            }
        }
        Ok(all)
    }

    /// What comes along with a reference of `file`'s to its symbol `symbol`. `defined`: what has a name.
    pub fn comes(
        &self,
        file: One<'_, '_>,
        besides: &Besides,
        symbol: usize,
        defined: &dyn Fn(&[u8]) -> Option<Place>,
    ) -> Vec<u32> {
        let mut all = Vec::new();
        if self.is_nothing {
            return all;
        }
        // (the symbols that it's asked of, each with whether a copy refers to it for which another file's stands; and the sections that were gone through)
        let (mut next, mut seen) = (vec![(symbol, false)], FxSet::default());
        while let Some((symbol, of_a_copy)) = next.pop() {
            let Some(symbol) = file.object.symbols.get(symbol) else {
                continue;
            };
            let place = (!symbol.local).then(|| defined(&symbol.name)).flatten();
            let Some(of) = symbol.section else {
                // It asks for the name.
                all.extend(place.iter().flat_map(|place| self.with(place)));
                continue;
            };
            let Some(section) = file.object.sections.get(of).and_then(Option::as_ref) else {
                continue;
            };
            let anothers = place.filter(|place| place.of != file.number);
            // (One is a copy of the other where both say that whoever has the name has the same. An inline function gives way to one that isn't as well, and isn't a copy of that.)
            let is_another = |place: &Place| !(symbol.shared && place.shared);
            if let Some(place) = anothers.filter(is_another) {
                // Another file's goes before its own, and is another thing.
                all.extend(self.with(&place));
                continue;
            }
            // Another file's stands for its own: what its own asks for, and what this one has in the file, which that other one may have within it.
            let is_a_copy = anothers.is_some() || file.parts[of].is_none();
            if (is_a_copy || of_a_copy && (symbol.local || symbol.shared)) && seen.insert(of) {
                let its = section.refs.iter().map(|raw| &raw.symbol);
                let its = its.chain(besides.get(&of).into_iter().flatten());
                next.extend(its.map(|symbol| (*symbol, true)));
            }
            // It's this file's alone. Where a function that stands for others' refers to it, these have asked for it by its name; or each of them has one of its own, as a variable of a
            // header's, and then it has to be made here, too. What's never written is the same, whatever was done first.
            if !is_a_copy && !symbol.shared && !(symbol.local && section.kind.is_fixed()) {
                all.extend(&self.of[file.number as usize]);
            }
        }
        all
    }
}
