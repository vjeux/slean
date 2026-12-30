//! spec 043 FR34: the record of a module's run: what it asked its imports.
//!
//! An edit of a module below changes nothing for one whose record has none of the names that it changes
//! (`proofs/ChangedNames.lean`: `noted`, `kept`). The elaborator writes it (slean-rt's `asked`), and `lake build` reads
//! it.
#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

/// What a run asked its imports. `N` is what stands for a name, a word, a table or a module: its hash, as the run writes it down, or what a module's pack
/// keeps of that ([`Id`]). Two that share one make a module run that needn't.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Record<N: Ord = u64> {
    /// The names that it asked for, but those of `codes`.
    pub names: BTreeSet<N>,
    /// The functions that it was given by their names, to run them: what their code names isn't among `names`.
    pub codes: BTreeSet<N>,
    /// The theorems into whose proofs it looked. (Who uses one asks for its name, and is told its statement.)
    pub proofs: BTreeSet<N>,
    /// The namespaces that it asked for.
    pub spaces: BTreeSet<N>,
    /// The declarations whose place was asked for.
    pub places: BTreeSet<N>,
    /// What the names end in that were all asked for, by `String.hash`.
    pub ends: BTreeSet<N>,
    /// The tables that were given as one module has them, each with that module's name, or [`EACH_MODULE`].
    pub tables: BTreeSet<(N, N)>,
    /// The files that a program looked at, by their paths as it gave them and whether it followed a link there: what
    /// each was, by its identity's numbers ([`FileId::words`](crate::file::FileId::words)), or that there was none.
    pub files: BTreeMap<(Vec<u8>, bool), Option<[u64; 8]>>,
    /// The environment variables that a program read, with their values.
    pub env: BTreeMap<Vec<u8>, Option<Vec<u8>>>,
    /// What went through everything, or did what no name answers for: why nothing can be said of this run.
    pub whole: BTreeSet<Cow<'static, str>>,
    /// Whether a program made a task, or asked if one had ended: what comes of that can go by which thread is first, so another run on the same imports may come out
    /// otherwise. That's no question. But nobody can tell by such a run whether it was right to leave the module as it was.
    pub races: bool,
}

/// In place of a module: each that has the table.
pub const EACH_MODULE: u64 = u64::MAX;

/// The upper half of a hash. A module's pack keeps no more of what the module asked for (proofs/ChangedNames.lean: `fewer`): a module of Mathlib asks for
/// 4,000 names, and one in a million shares this with another one. What's compared with it is known by whole hashes, so that only the module that has it
/// runs for nothing then.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Id(u32);

impl Id {
    pub fn of(hash: u64) -> Id {
        Id((hash >> 32) as u32)
    }
}

impl std::fmt::Display for Id {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:08x}", self.0)
    }
}

/// What can stand for a name in a [`Record`], and how the record's file has it.
pub trait Stands: Copy + Ord {
    /// How the file of a record of these begins.
    const HEAD: [u8; 8];
    fn write(self, out: &mut Vec<u8>);
    /// The one that `bytes` begin with, and what's behind it.
    fn read(bytes: &[u8]) -> Option<(Self, &[u8])>;
}

impl Stands for u64 {
    const HEAD: [u8; 8] = *b"slean-a6";
    fn write(self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_le_bytes());
    }
    fn read(bytes: &[u8]) -> Option<(u64, &[u8])> {
        let (its, rest) = bytes.split_first_chunk()?;
        Some((u64::from_le_bytes(*its), rest))
    }
}

impl Stands for Id {
    const HEAD: [u8; 8] = *b"slean-i3";
    fn write(self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0.to_le_bytes());
    }
    fn read(bytes: &[u8]) -> Option<(Id, &[u8])> {
        let (its, rest) = bytes.split_first_chunk()?;
        Some((Id(u32::from_le_bytes(*its)), rest))
    }
}

/// How many of each it has, and what it says instead of any.
impl<N: Ord> std::fmt::Display for Record<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let [names, codes, proofs, spaces] =
            [&self.names, &self.codes, &self.proofs, &self.spaces].map(BTreeSet::len);
        let [places, ends] = [&self.places, &self.ends].map(BTreeSet::len);
        let (tables, files, env) = (self.tables.len(), self.files.len(), self.env.len());
        write!(
            f,
            "{names} names, {codes} functions, {proofs} proofs, {spaces} namespaces, {places} places, {ends} ends, {tables} tables, {files} files, {env} variables, {:?}",
            self.whole
        )?;
        match self.races {
            true => f.write_str(", tasks of a program's"),
            false => Ok(()),
        }
    }
}

impl Record {
    /// As a module's pack keeps it.
    pub fn in_short(&self) -> Record<Id> {
        let short = |hashes: &BTreeSet<u64>| hashes.iter().map(|hash| Id::of(*hash)).collect();
        let tables = self.tables.iter();
        Record {
            names: short(&self.names),
            codes: short(&self.codes),
            proofs: short(&self.proofs),
            spaces: short(&self.spaces),
            places: short(&self.places),
            ends: short(&self.ends),
            tables: tables.map(|(t, m)| (Id::of(*t), Id::of(*m))).collect(),
            files: self.files.clone(),
            env: self.env.clone(),
            whole: self.whole.clone(),
            races: self.races,
        }
    }

    /// Adds what another run asked, for a thing that this one is given ready-made.
    pub fn add(&mut self, of: &Record) {
        let sets = [
            (&mut self.names, &of.names),
            (&mut self.codes, &of.codes),
            (&mut self.proofs, &of.proofs),
            (&mut self.spaces, &of.spaces),
            (&mut self.places, &of.places),
            (&mut self.ends, &of.ends),
        ];
        // (both in order, and an import asks thousands)
        sets.into_iter()
            .for_each(|(all, of)| all.append(&mut of.clone()));
        self.tables.extend(&of.tables);
        self.files.extend(of.files.clone());
        self.env.extend(of.env.clone());
        self.whole.extend(of.whole.iter().cloned());
        self.races |= of.races;
    }
}

impl Record<Id> {
    /// Something that `of` asked and this one didn't: of a file and a variable, whether, not what each was. (Where this
    /// one says that each module was asked for a table, each was.)
    pub fn lacks(&self, of: &Record<Id>) -> Option<String> {
        let has_name = |name: &Id| self.names.contains(name) || self.codes.contains(name);
        let name = (of.names.iter().chain(&of.codes)).find(|name| !has_name(name));
        let sets = [
            ("a function", &self.codes, &of.codes),
            ("a proof", &self.proofs, &of.proofs),
            ("a namespace", &self.spaces, &of.spaces),
            ("a place", &self.places, &of.places),
            ("an end", &self.ends, &of.ends),
        ];
        let lacking = |(what, its, others): (&str, &BTreeSet<Id>, &BTreeSet<Id>)| {
            let id = others.difference(its).next();
            id.map(|id| format!("{what}, {id}"))
        };
        let each = Id::of(EACH_MODULE);
        let has = |t: &(Id, Id)| self.tables.contains(t) || self.tables.contains(&(t.0, each));
        let table = || of.tables.iter().find(|t| !has(t));
        let file = || of.files.keys().find(|f| !self.files.contains_key(*f));
        let var = || of.env.keys().find(|v| !self.env.contains_key(*v));
        let whole = || of.whole.difference(&self.whole).next();
        let races = || (of.races && !self.races).then(|| "a program's task".to_string());
        let shown = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
        (name.map(|id| format!("a name, {id}")))
            .or_else(|| sets.into_iter().find_map(lacking))
            .or_else(|| table().map(|(t, m)| format!("the table {t} of {m}")))
            .or_else(|| file().map(|(f, _)| format!("the file {}", shown(f))))
            .or_else(|| var().map(|v| format!("the variable {}", shown(v))))
            .or_else(|| whole().map(|w| w.to_string()))
            .or_else(races)
    }

    /// What a program of the run read and would find otherwise now, in the directory `dir` where the run was: a file,
    /// or a variable of the environment, which `var` tells as the next run would be given it. (A program's names are
    /// Lean's strings. One that isn't text counts as found otherwise: nobody would look for the same here.)
    pub fn moved(
        &self,
        dir: &std::path::Path,
        var: &dyn Fn(&std::ffi::OsStr) -> Option<std::ffi::OsString>,
    ) -> Option<String> {
        let shown = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
        let file = self.files.iter().find(|((path, follow), was)| {
            let is = |path| crate::file::FileId::at(&dir.join(path), *follow).map(|f| f.words());
            std::str::from_utf8(path).map_or(true, |path| is(path) != **was)
        });
        let other = self.env.iter().find(|(name, was)| {
            let is = |name: &str| var(name.as_ref()).map(|v| v.into_encoded_bytes());
            std::str::from_utf8(name).map_or(true, |name| is(name) != **was)
        });
        let file = file.map(|((path, _), _)| format!("the file {}", shown(path)));
        file.or_else(|| other.map(|(name, _)| format!("the variable {}", shown(name))))
    }
}

impl<N: Stands> Record<N> {
    /// A record's file: what it is, how many of each there are, each in order, and the digest of all that, for a file
    /// that was cut short.
    pub fn to_bytes(&self) -> Vec<u8> {
        let sets = [
            &self.names,
            &self.codes,
            &self.proofs,
            &self.spaces,
            &self.places,
            &self.ends,
        ];
        let ids = self.names.len() + self.codes.len() + self.spaces.len();
        let mut out = Vec::with_capacity(256 + size_of::<N>() * ids);
        out.extend_from_slice(&N::HEAD);
        let sizes = sets.iter().map(|s| s.len());
        let more = [
            self.tables.len(),
            self.files.len(),
            self.env.len(),
            self.whole.len(),
            usize::from(self.races),
        ];
        sizes.chain(more).for_each(|n| (n as u64).write(&mut out));
        let tables = self.tables.iter().flat_map(|(t, m)| [t, m]);
        (sets.into_iter().flatten().chain(tables)).for_each(|n| n.write(&mut out));
        let text = |out: &mut Vec<u8>, t: &[u8]| {
            out.extend_from_slice(&(t.len() as u64).to_le_bytes());
            out.extend_from_slice(t);
        };
        for ((path, follow), is) in &self.files {
            text(&mut out, path);
            out.extend([u8::from(*follow), u8::from(is.is_some())]);
            let words = is.iter().flatten();
            out.extend(words.flat_map(|w| w.to_le_bytes()));
        }
        for (name, value) in &self.env {
            text(&mut out, name);
            out.push(u8::from(value.is_some()));
            text(&mut out, value.as_deref().unwrap_or_default());
        }
        for why in &self.whole {
            text(&mut out, why.as_bytes());
        }
        let sum = crate::hash::digest(&out);
        out.extend_from_slice(&sum[..8]);
        out
    }

    /// The record that [`Record::to_bytes`] gave; `None` for anything else.
    pub fn from_bytes(b: &[u8]) -> Option<Record<N>> {
        let (b, sum) = b.split_last_chunk::<8>()?;
        if crate::hash::digest(b)[..8] != *sum {
            return None;
        }
        let mut r = Reader(b.strip_prefix(&N::HEAD)?);
        let mut sizes = [0u64; 11];
        for n in &mut sizes {
            *n = r.one()?;
        }
        let [
            names,
            codes,
            proofs,
            spaces,
            places,
            ends,
            tables,
            files,
            env,
            whole,
            races,
        ] = sizes;
        let mut set = |n| (0..n).map(|_| r.one()).collect::<Option<BTreeSet<N>>>();
        let mut out = Record {
            names: set(names)?,
            codes: set(codes)?,
            proofs: set(proofs)?,
            spaces: set(spaces)?,
            places: set(places)?,
            ends: set(ends)?,
            tables: BTreeSet::new(),
            files: BTreeMap::new(),
            env: BTreeMap::new(),
            whole: BTreeSet::new(),
            races: (races < 2).then_some(races == 1)?,
        };
        for _ in 0..tables {
            out.tables.insert((r.one()?, r.one()?));
        }
        for _ in 0..files {
            let path = r.text()?;
            let (follow, is) = (r.bit()?, r.bit()?);
            let mut words = [0; 8];
            for w in words.iter_mut().filter(|_| is) {
                *w = r.one()?;
            }
            out.files.insert((path, follow), is.then_some(words));
        }
        for _ in 0..env {
            let name = r.text()?;
            let is = r.bit()?;
            let value = r.text()?;
            out.env.insert(name, is.then_some(value));
        }
        for _ in 0..whole {
            let why = String::from_utf8(r.text()?).ok()?;
            out.whole.insert(why.into());
        }
        r.0.is_empty().then_some(out)
    }
}

/// What's left of a record's bytes.
struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn one<N: Stands>(&mut self) -> Option<N> {
        let (its, rest) = N::read(self.0)?;
        self.0 = rest;
        Some(its)
    }

    fn bit(&mut self) -> Option<bool> {
        let (b, rest) = self.0.split_first()?;
        self.0 = rest;
        (*b < 2).then_some(*b == 1)
    }

    fn text(&mut self) -> Option<Vec<u8>> {
        let n = usize::try_from(self.one::<u64>()?).ok()?;
        let (t, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(t.to_vec())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR34: a record is read as it was written, whole and in short, and one that was cut short, or that has a byte otherwise,
    /// isn't, nor is one for the other.
    #[test]
    fn a_record_is_read_as_it_was_written() {
        let r = Record {
            names: [3, 1, u64::MAX].into(),
            codes: [4, 5].into(),
            proofs: [6, 8, 9].into(),
            spaces: [2].into(),
            places: [0, 9].into(),
            ends: [7].into(),
            tables: [(1, 2), (1, EACH_MODULE)].into(),
            files: [
                ((b"a\xff".to_vec(), true), Some([1, 2, 3, 4, 5, 6, 7, 8])),
                ((b"a\xff".to_vec(), false), None),
            ]
            .into(),
            env: [
                (b"HOME".to_vec(), Some(b"/".to_vec())),
                (b"X".to_vec(), None),
            ]
            .into(),
            whole: ["all of it".into()].into(),
            races: true,
        };
        fn is_read<N: Stands + std::fmt::Debug>(r: &Record<N>) {
            let bytes = r.to_bytes();
            assert_eq!(Record::from_bytes(&bytes).as_ref(), Some(r));
            for i in 0..bytes.len() {
                assert_eq!(Record::<N>::from_bytes(&bytes[..i]), None, "{i} bytes");
                let mut other = bytes.clone();
                other[i] ^= 1;
                assert_eq!(Record::<N>::from_bytes(&other), None, "byte {i}");
            }
        }
        for r in [Record::default(), r] {
            is_read(&r);
            is_read(&r.in_short());
            assert_eq!(Record::<Id>::from_bytes(&r.to_bytes()), None);
            assert_eq!(Record::<u64>::from_bytes(&r.in_short().to_bytes()), None);
        }
    }

    /// spec 043 FR34 (proofs/ChangedNames.lean: `Stored`): what a pack keeps of a record has something for each hash in it, and lacks nothing of that.
    #[test]
    fn a_record_in_short_has_all_that_was_asked() {
        let mut random = crate::random::Random::new(3);
        let mut some = |n: usize| -> BTreeSet<u64> { (0..n).map(|_| random.bits()).collect() };
        let [names, codes, proofs, spaces, places, ends] = [50, 40, 20, 9, 8, 7].map(&mut some);
        let modules = some(3).into_iter().chain([EACH_MODULE]);
        let r = Record {
            tables: some(4).into_iter().zip(modules).collect(),
            names,
            codes,
            proofs,
            spaces,
            places,
            ends,
            ..Record::default()
        };
        let short = r.in_short();
        let sets = [
            (&r.names, &short.names),
            (&r.codes, &short.codes),
            (&r.proofs, &short.proofs),
            (&r.spaces, &short.spaces),
            (&r.places, &short.places),
            (&r.ends, &short.ends),
        ];
        for (all, its) in sets {
            assert!(!all.is_empty() && all.iter().all(|hash| its.contains(&Id::of(*hash))));
        }
        let has = |(t, m): &(u64, u64)| short.tables.contains(&(Id::of(*t), Id::of(*m)));
        assert!(r.tables.len() == 4 && r.tables.iter().all(has));
        assert_eq!(short.lacks(&short), None);
        let mut other = r.clone();
        other.places.insert(!r.places.first().unwrap());
        assert!(
            short
                .lacks(&other.in_short())
                .unwrap()
                .starts_with("a place, ")
        );
    }

    /// spec 043 FR34: a file that was there, or wasn't, is asked for again under its own name, and so is a variable. One
    /// whose name is no text counts as found otherwise, also where a file has the name that it would be shown by.
    #[test]
    fn what_a_program_looked_at_is_looked_at_again() {
        let dir = std::env::temp_dir().join(format!("slean-record-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let shown = String::from_utf8_lossy(b"a\xff").into_owned();
        for file in ["there", &shown] {
            std::fs::write(dir.join(file), "x").unwrap();
        }
        let id = |file: &str| {
            let id = crate::file::FileId::at(&dir.join(file), true).expect("it's there");
            Some(id.words())
        };
        let var = |name: &std::ffi::OsStr| (name == "HOME").then(|| "/".into());
        let of_file = |path: &[u8], is| Record::<Id> {
            files: [((path.to_vec(), true), is)].into(),
            ..Record::default()
        };
        let of_var = |name: &[u8], is: Option<&[u8]>| Record::<Id> {
            env: [(name.to_vec(), is.map(<[u8]>::to_vec))].into(),
            ..Record::default()
        };
        for (r, moved) in [
            (of_file(b"there", id("there")), false),
            (of_file(b"there", None), true),
            (of_file(b"not there", None), false),
            (of_file(b"not there", id("there")), true),
            (of_file(b"a\xff", id(&shown)), true),
            (of_file(b"a\xff", None), true),
            (of_var(b"HOME", Some(b"/")), false),
            (of_var(b"HOME", Some(b"/other")), true),
            (of_var(b"HOME", None), true),
            (of_var(b"NONE", None), false),
            (of_var(b"H\xff", None), true),
        ] {
            assert_eq!(r.moved(&dir, &var).is_some(), moved, "{r:?}");
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
