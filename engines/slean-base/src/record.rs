//! spec 043 FR34: the record of a module's run: what it asked its imports.
//!
//! An edit of a module below changes nothing for one whose record has none of the names that it changes
//! (`proofs/ChangedNames.lean`: `noted`, `kept`). The elaborator writes it (slean-rt's `asked`), and `lake build` reads
//! it.
//!
//! Of what a program asked outside Lean it has the questions, each with what stands for the answer ([`Record::outside`]). What a file held is there by its digest, and when it was written nowhere: a checkout of
//! the same sources, or a target that writes the same file again, is another answer to none but who asked for that.
#![forbid(unsafe_code)]

use crate::file::{Kind, Seen};
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::collections::btree_map::{BTreeMap, Entry};
use std::path::Path;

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
    /// What a program asked outside Lean: the question, by its kind and by the path or the name as the program gave it, and what stands for the answer ([`answer`]).
    pub outside: BTreeMap<(Asks, Vec<u8>), Answer>,
    /// What went through everything, or did what no name answers for: why nothing can be said of this run.
    pub whole: BTreeSet<Cow<'static, str>>,
    /// Whether a program made a task, or asked if one had ended: what comes of that can go by which thread is first, so another run on the same imports may come out
    /// otherwise. That's no question. But nobody can tell by such a run whether it was right to leave the module as it was.
    pub races: bool,
}

/// What a program can ask outside Lean of a file or a directory by its path, of a variable by its name, or of the run.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Asks {
    /// What the file holds.
    Holds,
    /// Whether there's something, a link followed, and of which kind; or that the system refuses to say it, whatever for. (Who isn't told that runs once more than he has to where it begins or ends.)
    Is,
    /// All that the system says of it but when it was last read: its times, its size, which file it is.
    Stat,
    /// The same of a link itself.
    StatOfLink,
    /// When it was last read.
    LastRead,
    /// The same of a link itself.
    LastReadOfLink,
    /// The entries' names, in the directory's own order.
    Entries,
    /// Its real path.
    Real,
    /// The variable's value.
    Variable,
    /// In which directory the run is. (By no name.)
    Directory,
}

impl Asks {
    /// Each at its number.
    const ALL: [Asks; 10] = {
        use Asks::*;
        [
            Holds,
            Is,
            Stat,
            StatOfLink,
            LastRead,
            LastReadOfLink,
            Entries,
            Real,
            Variable,
            Directory,
        ]
    };
}

/// Why nothing can be said of a run while which somebody has changed what it asked for.
pub const CHANGED: &str = "something outside Lean that changed meanwhile";

/// What stands for an answer: the digest of all that the program was told. (Never that itself: whoever has a module's file would read what a variable said.)
pub type Answer = crate::hash::Digest;

/// What stands for `told`, or for that there was nothing.
pub fn answer(told: Option<&[u8]>) -> Answer {
    crate::hash::digest_parts(&[&[u8::from(told.is_some())], told.unwrap_or_default()])
}

/// What stands for what the file at `path` holds, of which the system said `is` as it was opened to be read. `None` where nobody can say it: of a device, a pipe or a file that the kernel makes up as
/// it's read ([`FileId::tells_content`]), of one that's another by now, and of one that the system refuses.
///
/// [`FileId::tells_content`]: crate::file::FileId::tells_content
pub fn held(path: &Path, is: Seen) -> Option<Answer> {
    let is = match is {
        Seen::There(is) => is,
        Seen::Nothing => return Some(answer(None)),
        Seen::Refused => return None,
    };
    if is.kind() == Kind::Dir {
        return Some(answer(Some(b"a directory")));
    }
    if !is.tells_content(path) {
        return None;
    }
    let file = std::fs::File::open(path).ok()?;
    let is_it = || crate::file::of_open(&file).is_ok_and(|(_, now)| now == is);
    let (_, digest) = crate::hash::digest_of(&file).ok().filter(|_| is_it())?;
    Some(answer(Some(&digest)))
}

/// What stands for there being something, and of which kind it is.
pub fn is(seen: Seen) -> Answer {
    match seen {
        Seen::There(file) => answer(Some(&[file.kind() as u8])),
        Seen::Nothing => answer(None),
        Seen::Refused => answer(Some(b"refused")),
    }
}

/// What stands for all that the system says of a file. `None` where it refuses to say it: who asked was told why.
pub fn stat(seen: Seen) -> Option<Answer> {
    Some(match seen {
        Seen::There(file) => {
            let words = file.words().map(u64::to_le_bytes);
            answer(Some(words.as_flattened()))
        }
        Seen::Nothing => answer(None),
        Seen::Refused => return None,
    })
}

/// What stands for when a file was last read.
pub fn last_read((seconds, nanoseconds): (i64, i64)) -> Answer {
    answer(Some(
        [seconds, nanoseconds].map(i64::to_le_bytes).as_flattened(),
    ))
}

/// What stands for a directory's entries, in the order that it gives them in.
pub fn entries<T: AsRef<[u8]>>(names: Option<&[T]>) -> Answer {
    let all = names.map(|names| {
        let mut all = Vec::new();
        for name in names.iter().map(AsRef::as_ref) {
            all.extend_from_slice(&(name.len() as u64).to_le_bytes());
            all.extend_from_slice(name);
        }
        all
    });
    answer(all.as_deref())
}

/// What stands for the answer to `what` of the file or directory at `path`, if a program asked now. `None` where nobody can say it: also where the system has nothing there and slean gives it to a program
/// all the same (`served`: a module's `.olean`, whose pack holds it), as it does from the first build of that module on.
fn now(what: Asks, path: &Path, served: &dyn Fn(&Path) -> bool) -> Option<Answer> {
    use crate::file::{look, read_at};
    let is_the_disk_s = |seen: &Seen| *seen != Seen::Nothing || !served(path);
    let seen = |follow| Some(Seen::at(path, follow)).filter(is_the_disk_s);
    let looked = |follow| look(&slean_os::files::as_libuv_reads(path), follow);
    Some(match what {
        Asks::Holds => return held(path, seen(true)?),
        Asks::Is => is(seen(true)?),
        Asks::Stat => stat(seen(true)?)?,
        Asks::StatOfLink => stat(seen(false)?)?,
        Asks::LastRead => last_read(read_at(&looked(true).ok()?.0)),
        Asks::LastReadOfLink => last_read(read_at(&looked(false).ok()?.0)),
        // (with what slean gives beside the disk's there are more of them)
        Asks::Entries if served(path) => return None,
        Asks::Entries => {
            let names = std::fs::read_dir(path).map(|names| {
                let names = names.filter_map(std::io::Result::ok);
                let names = names.map(|its| its.file_name().into_encoded_bytes());
                names.collect::<Vec<_>>()
            });
            match names {
                Ok(names) => entries(Some(&names)),
                Err(e) if Seen::nothing(&e) != Seen::Nothing => return None,
                // (Windows has no entries, and no error, for a program that asks a link to a directory that isn't there)
                Err(_) if cfg!(windows) && Seen::at(path, false) != Seen::Nothing => return None,
                Err(_) => entries::<Vec<u8>>(None),
            }
        }
        // (whatever keeps the system from saying it, a program is told that there's nothing)
        Asks::Real => match crate::toolchain::real_path(path) {
            Ok(real) => answer(Some(real.as_os_str().as_encoded_bytes())),
            // (and Windows gives what can be opened and has none the name that it was asked by)
            Err(_) if cfg!(windows) && Seen::at(path, true) != Seen::Nothing => return None,
            Err(_) if served(path) => return None,
            Err(_) => answer(None),
        },
        Asks::Variable | Asks::Directory => return None,
    })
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
    const HEAD: [u8; 8] = *b"slean-a7";
    fn write(self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_le_bytes());
    }
    fn read(bytes: &[u8]) -> Option<(u64, &[u8])> {
        let (its, rest) = bytes.split_first_chunk()?;
        Some((u64::from_le_bytes(*its), rest))
    }
}

impl Stands for Id {
    const HEAD: [u8; 8] = *b"slean-i4";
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
        let is_of_a_file = |what: Asks| !matches!(what, Asks::Variable | Asks::Directory);
        let files = self.outside.keys().filter(|(what, _)| is_of_a_file(*what));
        let files: BTreeSet<_> = files.map(|(_, path)| path).collect();
        let env = self
            .outside
            .keys()
            .filter(|(what, _)| *what == Asks::Variable);
        let (tables, files, env) = (self.tables.len(), files.len(), env.count());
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
            outside: self.outside.clone(),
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
        for (asked, answer) in &of.outside {
            self.told(asked.clone(), *answer);
        }
        self.whole.extend(of.whole.iter().cloned());
        self.races |= of.races;
    }
}

impl<N: Ord> Record<N> {
    /// A program asked for `asked` outside Lean, and was told what `answer` stands for. (Where it's told something else the second time, nobody can say by what its run came out so.)
    pub fn told(&mut self, asked: (Asks, Vec<u8>), answer: Answer) {
        match self.outside.entry(asked) {
            Entry::Vacant(place) => _ = place.insert(answer),
            Entry::Occupied(was) if *was.get() == answer => {}
            Entry::Occupied(_) => _ = self.whole.insert(CHANGED.into()),
        }
    }
}

/// How `asked` is shown.
fn shown((what, of): &(Asks, Vec<u8>)) -> String {
    let of = String::from_utf8_lossy(of);
    match what {
        Asks::Holds => format!("the file {of}"),
        Asks::Is => format!("whether there's {of}"),
        Asks::Stat | Asks::StatOfLink => format!("what the system says of {of}"),
        Asks::LastRead | Asks::LastReadOfLink => format!("when {of} was last read"),
        Asks::Entries => format!("the entries of {of}"),
        Asks::Real => format!("the real path of {of}"),
        Asks::Variable => format!("the variable {of}"),
        Asks::Directory => "the directory".to_string(),
    }
}

impl Record<Id> {
    /// Something that `of` asked and this one didn't: of what's outside Lean, whether, not what it was told. (Where this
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
        let outside = || (of.outside.keys()).find(|asked| !self.outside.contains_key(*asked));
        let whole = || of.whole.difference(&self.whole).next();
        let races = || (of.races && !self.races).then(|| "a program's task".to_string());
        (name.map(|id| format!("a name, {id}")))
            .or_else(|| sets.into_iter().find_map(lacking))
            .or_else(|| table().map(|(t, m)| format!("the table {t} of {m}")))
            .or_else(|| outside().map(shown))
            .or_else(|| whole().map(|w| w.to_string()))
            .or_else(races)
    }

    /// What a program of the run asked outside Lean and would be told otherwise now, in the directory `dir` where the run was: of a variable of the environment `var` tells what the next run would be
    /// given, and `served` whether slean gives a program a file at a path where the system has none. (A program's names are Lean's strings. One that isn't text counts as told otherwise: nobody would
    /// look for the same here.)
    pub fn moved(
        &self,
        dir: &Path,
        var: &dyn Fn(&std::ffi::OsStr) -> Option<std::ffi::OsString>,
        served: &dyn Fn(&Path) -> bool,
    ) -> Option<String> {
        let bytes = |text: std::ffi::OsString| text.into_encoded_bytes();
        let now = |what: Asks, of: &str| match what {
            Asks::Variable => Some(answer(var(of.as_ref()).map(bytes).as_deref())),
            Asks::Directory => Some(answer(Some(&bytes(dir.as_os_str().to_owned())))),
            // (there's nothing by no name)
            _ if of.is_empty() => now(what, Path::new(""), served),
            _ => now(what, &dir.join(of), served),
        };
        let is_so = |(what, of): &(Asks, Vec<u8>), answer: &Answer| {
            let of = std::str::from_utf8(of).ok();
            of.and_then(|of| now(*what, of)).as_ref() == Some(answer)
        };
        let other = self.outside.iter().find(|(asked, its)| !is_so(asked, its));
        other.map(|(asked, _)| shown(asked))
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
            self.outside.len(),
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
        for ((what, of), answer) in &self.outside {
            out.push(*what as u8);
            text(&mut out, of);
            out.extend_from_slice(answer);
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
        let mut sizes = [0u64; 10];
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
            outside,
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
            outside: BTreeMap::new(),
            whole: BTreeSet::new(),
            races: (races < 2).then_some(races == 1)?,
        };
        for _ in 0..tables {
            out.tables.insert((r.one()?, r.one()?));
        }
        for _ in 0..outside {
            let what = *Asks::ALL.get(usize::from(r.byte()?))?;
            out.outside.insert((what, r.text()?), r.answer()?);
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

    fn byte(&mut self) -> Option<u8> {
        let (b, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*b)
    }

    fn answer(&mut self) -> Option<Answer> {
        let (its, rest) = self.0.split_first_chunk()?;
        self.0 = rest;
        Some(*its)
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
    use crate::file;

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
            outside: (Asks::ALL.into_iter())
                .flat_map(|what| [(what, b"a\xff".to_vec()), (what, vec![])])
                .zip((0..).map(|i| answer((i > 0).then_some(&[i; 40][..2 * usize::from(i)]))))
                .collect(),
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

    /// spec 043 FR34: what a program was told outside Lean is asked again, each question under its own name. The same answer is the same though the file was written again; any other
    /// one is another. A name that is no text counts as answered otherwise, also where a file has the name that it would be shown by.
    #[test]
    fn what_a_program_asked_is_asked_again() {
        use Asks::*;
        let dir = std::env::temp_dir().join(format!("slean-record-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("d/sub")).unwrap();
        let shown = String::from_utf8_lossy(b"a\xff").into_owned();
        let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).unwrap();
        for file in ["file", "d/one", &shown] {
            write(file, "x");
        }
        let var = |name: &std::ffi::OsStr| (name == "HOME").then(|| "/".into());
        let asked = |what, of: &[u8], answer| Record::<Id> {
            outside: [((what, of.to_vec()), answer)].into(),
            ..Record::default()
        };
        let served = |path: &Path| path.ends_with("served");
        let moved = |r: &Record<Id>| r.moved(&dir, &var, &served);
        // what each says now, by the functions that a run notes it by
        let at = |of: &str| match of {
            "" => "".into(),
            of => dir.join(of),
        };
        let now = |what: Asks, of: &str| {
            let seen = Seen::at(&at(of), what != StatOfLink);
            match what {
                Holds => held(&at(of), seen).unwrap(),
                Is => is(seen),
                Stat | StatOfLink => stat(seen).unwrap(),
                LastRead | LastReadOfLink => {
                    last_read(file::read_at(&file::look(&at(of), true).unwrap().0))
                }
                Entries => {
                    let names = std::fs::read_dir(at(of)).ok();
                    let name = |its: std::io::Result<std::fs::DirEntry>| {
                        its.unwrap().file_name().into_encoded_bytes()
                    };
                    let names: Option<Vec<_>> = names.map(|names| names.map(name).collect());
                    entries(names.as_deref())
                }
                Real => {
                    let real = crate::toolchain::real_path(&at(of)).ok();
                    answer(
                        real.as_ref()
                            .map(|real| real.as_os_str().as_encoded_bytes()),
                    )
                }
                Variable => answer(var(of.as_ref()).as_ref().map(|v| v.as_encoded_bytes())),
                Directory => answer(Some(dir.as_os_str().as_encoded_bytes())),
            }
        };
        // (a stat of a file that's written again in the clock's same step would be the same)
        let steps = || std::thread::sleep(std::time::Duration::from_millis(30));
        let ask = |what: Asks, of: &str| asked(what, of.as_bytes(), now(what, of));
        let all: Vec<Record<Id>> = [
            (Holds, "file"),
            (Is, "file"),
            (Is, "d"),
            (Stat, "file"),
            (StatOfLink, "file"),
            (LastRead, "file"),
            (LastReadOfLink, "file"),
            (Entries, "d"),
            (Real, "d/../file"),
            (Variable, "HOME"),
            (Variable, "NONE"),
            (Directory, ""),
            (Holds, "none"),
            (Is, "none"),
            (Stat, "none"),
            (StatOfLink, "none"),
            (Entries, "none"),
            (Real, "none"),
            (Holds, ""),
            (Is, ""),
            (Holds, "below/it"),
            (Is, "below/it"),
            (Stat, "below/it"),
            (StatOfLink, "below/it"),
            (Entries, "below/it"),
        ]
        .map(|(what, of)| ask(what, of))
        .into();
        let others = || -> Vec<String> { all.iter().filter_map(moved).collect() };
        assert_eq!(others(), [""; 0]);
        // that there's nothing isn't what's said where a file stands in the way: who was told why is told something else now. (Windows says there, too, that there's nothing.)
        write("below", "x");
        let (of_it, refuses) = (others(), !cfg!(windows));
        assert_eq!(of_it.len(), if refuses { 5 } else { 0 });
        assert!(of_it.iter().all(|other| other.ends_with(" below/it")));
        let is_refused = ask(Is, "below/it");
        assert_eq!(moved(&is_refused), None);
        std::fs::remove_file(dir.join("below")).unwrap();
        assert!(others().is_empty());
        assert_eq!(moved(&is_refused).is_some(), refuses);
        // (nor is it what a program gets where slean has something in the place of a file)
        for (what, of) in [
            (Holds, "served"),
            (Is, "served"),
            (Stat, "served"),
            (Entries, "served"),
            (Real, "served"),
        ] {
            assert!(moved(&ask(what, of)).is_some(), "{what:?}");
        }
        // the same text written again is told by the times alone
        steps();
        write("file", "x");
        let by_times = ["what the system says of file"; 2];
        assert_eq!(others()[..2], by_times);
        write("file", "y");
        assert_eq!(others()[..3], ["the file file", by_times[0], by_times[1]]);
        write("file", "x");
        // what comes into a directory, and what comes where nothing was
        write("d/two", "");
        assert!(others().contains(&"the entries of d".to_string()));
        std::fs::remove_file(dir.join("d/two")).unwrap();
        std::fs::create_dir(dir.join("none")).unwrap();
        let of_none = others();
        let of_none = of_none.iter().filter(|other| other.ends_with(" none"));
        let kinds = [
            "the file none",
            "whether there's none",
            "what the system says of none",
            "what the system says of none",
            "the entries of none",
            "the real path of none",
        ];
        assert!(of_none.eq(&kinds), "{:?}", others());
        // (a file whose place has become a directory's is no file any more)
        std::fs::remove_file(dir.join("file")).unwrap();
        std::fs::create_dir(dir.join("file")).unwrap();
        assert!(others().contains(&"whether there's file".to_string()));
        for (what, of, answer) in [
            (Holds, &b"a\xff"[..], now(Holds, &shown)),
            (Is, b"a\xff", is(Seen::Nothing)),
            (Variable, b"H\xff", answer(None)),
            (Variable, b"HOME", answer(Some(b"/other"))),
            (Variable, b"HOME", answer(None)),
            (Directory, b"", answer(Some(b"/other"))),
        ] {
            assert!(moved(&asked(what, of, answer)).is_some(), "{what:?}");
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 043 FR34: nobody can say by its bytes what a device holds, or a file that the kernel makes up as it's read; nor what one held that's another by now.
    #[cfg(unix)]
    #[test]
    fn what_no_bytes_tell_has_no_answer() {
        let holds = |path: &str| held(path.as_ref(), Seen::at(path.as_ref(), true));
        assert_eq!(holds("/dev/null"), None);
        #[cfg(target_os = "linux")]
        assert_eq!(holds("/proc/uptime"), None);
        let file = std::env::temp_dir().join(format!("slean-held-{}", std::process::id()));
        std::fs::write(&file, "one").unwrap();
        let was = Seen::at(&file, true);
        assert_eq!(
            held(&file, was),
            Some(answer(Some(&crate::hash::digest(b"one"))))
        );
        std::fs::write(&file, "three").unwrap();
        assert_eq!(held(&file, was), None);
        // (what's below it the system refuses, and who asks is told why)
        let below = Seen::at(&file.join("below"), true);
        assert_eq!(
            (below, held(&file, below), stat(below)),
            (Seen::Refused, None, None)
        );
        std::fs::remove_file(&file).unwrap();
        assert_eq!(held(&file, was), None);
        assert_eq!(held(&file, Seen::Nothing), Some(answer(None)));
    }

    /// spec 043 FR34: a run that's told two answers to one question has nothing that can be said of it, whoever asked: itself, or the run whose import it was given.
    #[test]
    fn two_answers_to_one_question_say_nothing() {
        let asked = || (Asks::Holds, b"file".to_vec());
        let [one, other] = [b"one", b"two"].map(|told| answer(Some(told)));
        let mut r = Record::default();
        r.told(asked(), one.clone());
        r.told(asked(), one.clone());
        assert!(r.whole.is_empty());
        let mut of = Record::default();
        of.told(asked(), other.clone());
        for given in [false, true] {
            let mut r = r.clone();
            match given {
                true => r.add(&of),
                false => r.told(asked(), other.clone()),
            }
            assert_eq!(r.whole, [CHANGED.into()].into(), "{given}");
        }
    }
}
