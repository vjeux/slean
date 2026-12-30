//! spec 043 FR34: what `lake build` writes down in a module's pack, so that a module above one that changed needn't run again.
//!
//! - **Of its official files** ([`Hashes`], spec 017 FR50): Lake's hash of each, for the traces of the modules above.
//! - **Of a module below** ([`Grown`]): the versions that there were of it, each by the hashes that Lake's traces give its files, and of which names
//!   each says something else than the one before. (So who edits a proof, builds, and takes that back, changes nothing for a module above.)
//! - **Of a module above** ([`Asked`]): the record of its last run ([`Record`]), and the modules that it was given then, as one digest.
//!
//! The modules that it's given now, as they were at the time that [`Asked`] names, have that digest, or nobody can say anything. If they
//! have, and the record has nothing of what's otherwise since, then the module is what it would be if it ran again (proofs/ChangedNames.lean).
//!
//! A module above sees of one below what it's given ([`View`]): most see what an edit inside of a proof leaves as it was. So each module's
//! versions are written down as each kind of importer has them.
#![forbid(unsafe_code)]

use crate::changes::{Changed, Names, View};
use slean_base::hash::Digest;
use slean_base::part::Part;
use slean_base::record::{Id, Record};
use std::collections::BTreeSet;

/// What stands for what an importer sees of a module, as Lake's traces have it: the hash of the files that it's given.
pub type Seen = u64;

/// A version of a module, as one kind of importer sees it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Version {
    /// Since when it's there, in nanoseconds since the epoch; 0 for one that was there before anybody wrote that down.
    pub since: u64,
    pub seen: Seen,
    /// Of what it says something else than the one before it; nothing for the first. What a later one does so, too, is only told by that one:
    /// who asks for this one's asks for all since.
    pub changed: Changed,
}

/// The versions of a module by each [`View`], as one build of slean has told them. **Nobody goes by what another build told:** which edits are told by names, and which table alone, is
/// one thing with what the runs of that build write down (Dec 29, 2026: a build whose runs don't say who asked a program's table went by one that tells such an edit by the table).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Grown {
    /// That build.
    by: u64,
    each: [Versions; 2],
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Versions {
    /// Those since which it's known what's otherwise, the last of them the one that's there.
    of: Vec<Version>,
    /// The others, by their times: what each was, for whoever finds the same one there again.
    others: Vec<(u64, Seen)>,
}

impl Versions {
    fn first(since: u64, seen: Seen) -> Versions {
        let changed = Changed::default();
        Versions {
            of: vec![Version {
                since,
                seen,
                changed,
            }],
            others: Vec::new(),
        }
    }

    /// The one that's there is `seen` from `since` on, and differs from the last one as `how` says.
    fn then(&mut self, since: u64, seen: Seen, how: Result<Changed, String>) {
        let changed = how.unwrap_or_else(|_| {
            let all = self.of.drain(..).map(|v| (v.since, v.seen));
            self.others.extend(all);
            Changed::default()
        });
        self.of.iter_mut().for_each(|v| v.changed.without(&changed));
        self.of.push(Version {
            since,
            seen,
            changed,
        });
    }

    /// What was there at `time`; and the versions since then, if it's known how they differ from it.
    fn at(&self, time: u64) -> Option<(Seen, Option<&[Version]>)> {
        let of = self.of.iter().map(|v| (v.since, v.seen));
        let all = of.chain(self.others.iter().copied());
        let (_, seen) = all
            .filter(|(since, _)| *since <= time)
            .max_by_key(|(since, _)| *since)?;
        // (the last one that's the same: whatever was between was taken back)
        let is = self.of.iter().rposition(|v| v.seen == seen);
        Some((seen, is.map(|i| &self.of[i + 1..])))
    }
}

impl Grown {
    /// Those of a module that the build `by` finds, and of which it hasn't written down anything.
    pub fn found(by: u64, seen: [Seen; 2]) -> Grown {
        let each = seen.map(|seen| Versions::first(0, seen));
        Grown { by, each }
    }

    /// Whether the build `by` has told them, and the last ones are `seen`: else they were written down of another module.
    pub fn is_at(&self, by: u64, seen: [Seen; 2]) -> bool {
        let mut each = self.each.iter().zip(seen);
        self.by == by && each.all(|(v, seen)| v.of.last().is_some_and(|v| v.seen == seen))
    }

    /// Those of the module once it's `seen`, from `since` on, and differs from the last one as `how` says (an error where more is otherwise than
    /// what it says of names).
    pub fn then(mut self, since: u64, seen: [Seen; 2], how: [Result<Changed, String>; 2]) -> Grown {
        for ((versions, seen), how) in self.each.iter_mut().zip(seen).zip(how) {
            if versions.of.last().is_none_or(|v| v.seen != seen) {
                versions.then(since, seen, how);
            }
        }
        self
    }

    /// What was there at `time` for whoever sees that much of it; and the versions since then, if it's known how they differ from it. None where
    /// nobody wrote down what was there.
    pub fn at(&self, view: View, time: u64) -> Option<(Seen, Option<&[Version]>)> {
        self.each[view as usize].at(time)
    }

    fn write(&self, out: &mut Writer) {
        out.number(self.by);
        for Versions { of, others } in &self.each {
            out.number(others.len() as u64);
            for (since, seen) in others {
                out.number(*since);
                out.number(*seen);
            }
            out.number(of.len() as u64);
            for Version {
                since,
                seen,
                changed,
            } in of
            {
                let Changed {
                    names,
                    codes,
                    proofs,
                    ends,
                    spaces,
                    moved,
                    tables,
                } = changed;
                out.number(*since);
                out.number(*seen);
                for names in [names, proofs, spaces, moved, tables] {
                    out.number(names.len() as u64);
                    for (hash, name) in names {
                        out.number(*hash);
                        out.number(name.len() as u64);
                        out.bytes(name.as_bytes());
                    }
                }
                for all in [codes, ends] {
                    out.number(all.len() as u64);
                    all.iter().for_each(|n| out.number(*n));
                }
            }
        }
    }

    fn read(from: &mut Reader<'_>) -> Option<Grown> {
        let mut all = Grown {
            by: from.number()?,
            ..Grown::default()
        };
        for Versions { of, others } in &mut all.each {
            for _ in 0..from.number()? {
                others.push((from.number()?, from.number()?));
            }
            for _ in 0..from.number()? {
                let (since, seen) = (from.number()?, from.number()?);
                let mut each: [Names; 5] = Default::default();
                for names in &mut each {
                    for _ in 0..from.number()? {
                        let hash = from.number()?;
                        let name = from.bytes()?.to_vec();
                        names.insert(hash, String::from_utf8(name).ok()?);
                    }
                }
                let [names, proofs, spaces, moved, tables] = each;
                let mut sets: [BTreeSet<u64>; 2] = Default::default();
                for set in &mut sets {
                    for _ in 0..from.number()? {
                        set.insert(from.number()?);
                    }
                }
                let [codes, ends] = sets;
                let changed = Changed {
                    names,
                    codes,
                    proofs,
                    ends,
                    spaces,
                    moved,
                    tables,
                };
                of.push(Version {
                    since,
                    seen,
                    changed,
                });
            }
        }
        Some(all)
    }
}

/// What a module keeps of its last run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Asked {
    /// A time at which all that the run was given was there, in nanoseconds since the epoch.
    pub time: u64,
    /// The digest of all that.
    pub given: Digest,
    pub record: Record<Id>,
}

/// spec 017 FR50: Lake's hashes of a module's official files, as official Lean writes them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hashes {
    /// The content id of the pack that gives these files: they're nobody else's.
    pub of: Digest,
    pub each: Vec<(Part, u64)>,
}

/// What's written down of a module in its pack.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Kept {
    pub hashes: Option<Hashes>,
    /// The last find that its last run knew of, 0 for none: `lake build` gives each a number, where a module turns out to have stayed as it was wrongly.
    pub finds: u64,
    /// Whether the module stayed as it was since that run, above an edit. Else it's what the run made of the inputs that its trace names.
    pub stayed: bool,
    pub asked: Option<Asked>,
    pub grown: Option<Grown>,
}

impl Kept {
    /// None where there's nothing to write down.
    pub fn to_bytes(&self) -> Vec<u8> {
        let Kept {
            hashes,
            finds,
            stayed,
            asked,
            grown,
        } = self;
        if hashes.is_none() && !stayed && asked.is_none() && grown.is_none() {
            return Vec::new();
        }
        let mut out = Writer(HEAD.to_vec());
        out.number(*finds);
        out.number(u64::from(*stayed));
        out.number(hashes.as_ref().map_or(0, |its| its.each.len() as u64));
        if let Some(Hashes { of, each }) = hashes {
            out.bytes(of);
            for (part, hash) in each {
                out.number(part.level().map_or(u64::MAX, u64::from));
                out.number(*hash);
            }
        }
        out.number(u64::from(grown.is_some()));
        grown.iter().for_each(|grown| grown.write(&mut out));
        if let Some(Asked {
            time,
            given,
            record,
        }) = asked
        {
            out.number(*time);
            out.bytes(given);
            out.bytes(&record.to_bytes());
        }
        out.0
    }

    /// What [`Kept::to_bytes`] gave; none for what isn't of that form. (Whether it's whole, and stands behind the records that it was written with, one checksum says of both:
    /// `lake_traces::read_whole`.)
    pub fn from_bytes(bytes: &[u8]) -> Option<Kept> {
        let (mut kept, mut from) = Kept::begin(bytes)?;
        if !from.0.is_empty() {
            kept.asked = Some(Asked {
                time: from.number()?,
                given: *from.chunk()?,
                record: Record::from_bytes(from.0)?,
            });
        }
        Some(kept)
    }

    /// Its versions alone, as [`Kept::from_bytes`] gives them.
    pub(crate) fn grown_of(bytes: &[u8]) -> Option<Grown> {
        Kept::begin(bytes)?.0.grown
    }

    /// Its files' hashes alone.
    pub(crate) fn hashes_of(bytes: &[u8]) -> Option<Hashes> {
        Kept::begin(bytes)?.0.hashes
    }

    /// What [`Kept::to_bytes`] gave of a module, `bytes`, once the module has stayed as it was.
    pub(crate) fn once_it_stayed(bytes: &[u8]) -> Option<Vec<u8>> {
        Kept::begin(bytes)?;
        let mut all = bytes.to_vec();
        let stayed = all.get_mut(HEAD.len() + 8..)?.first_chunk_mut()?;
        *stayed = 1_u64.to_le_bytes();
        Some(all)
    }

    /// Whether the module stayed as it was since its last run, and then the last find that this run knew of, by what [`Kept::to_bytes`] gave, `bytes`. (Of one of which
    /// nobody can read that, it's said, too, with none.)
    pub(crate) fn stayed_of(bytes: &[u8]) -> Option<u64> {
        match Kept::begin(bytes) {
            Some((kept, _)) => kept.stayed.then_some(kept.finds),
            None => (!bytes.is_empty()).then_some(0),
        }
    }

    /// All but what the last run asked, and that, which stands behind it.
    fn begin(bytes: &[u8]) -> Option<(Kept, Reader<'_>)> {
        let mut from = Reader(bytes.strip_prefix(HEAD)?);
        let finds = from.number()?;
        let stayed = from.is()?;
        let hashes = match from.number()? {
            0 => None,
            many => {
                let of = *from.chunk()?;
                let mut each = Vec::new();
                for _ in 0..many {
                    let part = Part::of_level(u8::try_from(from.number()?).ok()?)?;
                    each.push((part, from.number()?));
                }
                Some(Hashes { of, each })
            }
        };
        let grown = match from.is()? {
            true => Some(Grown::read(&mut from)?),
            false => None,
        };
        let kept = Kept {
            hashes,
            finds,
            stayed,
            asked: None,
            grown,
        };
        Some((kept, from))
    }
}

const HEAD: &[u8; 8] = b"slean-k5";

struct Writer(Vec<u8>);

impl Writer {
    fn number(&mut self, n: u64) {
        self.bytes(&n.to_le_bytes());
    }

    fn bytes(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }
}

/// What's left to be read.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn chunk<const N: usize>(&mut self) -> Option<&'a [u8; N]> {
        let (chunk, rest) = self.0.split_first_chunk()?;
        self.0 = rest;
        Some(chunk)
    }

    fn number(&mut self) -> Option<u64> {
        self.chunk().map(|n| u64::from_le_bytes(*n))
    }

    fn is(&mut self) -> Option<bool> {
        match self.number()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn bytes(&mut self) -> Option<&'a [u8]> {
        let n = usize::try_from(self.number()?).ok()?;
        let (bytes, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::random::Random;
    use std::collections::BTreeMap;

    fn names<'a>(all: impl IntoIterator<Item = &'a str>) -> Names {
        let hash = |name: &'a str| (slean_base::hash::string_hash(name.as_bytes()), name.into());
        all.into_iter().map(hash).collect()
    }

    /// One with a name of each kind.
    fn added(all: &[&str]) -> Changed {
        let names = || names(all.iter().copied());
        Changed {
            names: names(),
            codes: names().into_keys().collect(),
            proofs: names(),
            ends: names().into_keys().map(|hash| !hash).collect(),
            spaces: names(),
            moved: names(),
            tables: names(),
        }
    }

    fn adds(all: &[&str]) -> Result<Changed, String> {
        Ok(added(all))
    }

    /// spec 043 FR34: who saw a module at some time is told of all that each later version has more, and of nothing else: also where a later
    /// one has something more once again, which only that one tells. Who saw one that the last one has more than nothing of is told that, and of
    /// one of which nobody wrote nothing is said.
    #[test]
    fn each_later_version_is_told_of() {
        let seen = |n: u64| [n, n + 100];
        let otherwise = || Err("a".to_string());
        let all = Grown::found(7, seen(1))
            .then(10, seen(2), [adds(&["a", "b"]), adds(&["a"])])
            .then(20, seen(3), [adds(&["b", "c"]), otherwise()])
            // (nothing new for the first kind)
            .then(30, [seen(3)[0], seen(4)[1]], [adds(&["d"]), adds(&["d"])]);
        let told = |view, time| {
            let (seen, after) = all.at(view, time).expect("it was there");
            let names = after.map(|after| {
                let mut names: Vec<&str> = Vec::new();
                for v in after {
                    let Changed { moved, proofs, .. } = &v.changed;
                    for its in [moved, proofs, &v.changed.spaces, &v.changed.tables] {
                        assert_eq!(v.changed.names, *its);
                    }
                    assert_eq!(v.changed.ends.len(), v.changed.names.len());
                    names.extend(v.changed.names.values().map(String::as_str));
                }
                names.sort();
                names
            });
            (seen, names)
        };
        let plain = |time| told(View::Plain, time);
        assert_eq!(plain(0), (1, Some(vec!["a", "b", "c"])));
        assert_eq!(plain(9), plain(0));
        assert_eq!(plain(10), (2, Some(vec!["b", "c"])));
        assert_eq!(plain(20), (3, Some(vec![])));
        assert_eq!(plain(u64::MAX), plain(20));
        let whole = |time| told(View::All, time);
        assert_eq!([whole(0), whole(19)], [(101, None), (102, None)]);
        assert_eq!(whole(20), (103, Some(vec!["d"])));
        assert_eq!(whole(30), (104, Some(vec![])));
        assert!(all.is_at(7, [3, 104]) && !all.is_at(7, seen(3)));
        // (another build of slean tells an edit in another way, it may be, than the one whose runs wrote down what they asked)
        assert!(!all.is_at(8, [3, 104]));
        // the first one is there again, and then has one more
        let all = all.then(40, seen(1), [otherwise(), otherwise()]).then(
            50,
            seen(5),
            [adds(&["e"]), adds(&["e"])],
        );
        let told = |time| all.at(View::Plain, time).expect("it was there");
        for time in [0, 9, 40, 49] {
            let (seen, after) = told(time);
            let after = after.expect("the last one has more");
            assert!(seen == 1 && after.len() == 1 && after[0].changed == added(&["e"]));
        }
        assert_eq!([10, 20, 39].map(told), [2, 3, 3].map(|seen| (seen, None)));
        assert_eq!(Grown::default().at(View::All, 5), None);
        let kept = Kept {
            grown: Some(all.clone()),
            ..Kept::default()
        };
        assert_eq!(Kept::from_bytes(&kept.to_bytes()), Some(kept));
    }

    /// spec 043 FR34 (proofs/ChangedNames.lean: `later_right`, `UpTo.since`): modules that are a map from names to what they say, edited at random, sometimes so that
    /// nobody can say how. What was there at some time is what's said of it. Whoever saw it is told of each name of which the last one says
    /// something else; if nobody can say so, then nobody could at some step since it was last there.
    #[test]
    fn what_is_told_is_what_the_module_says_otherwise() {
        const NAMES: [&str; 6] = ["a", "b", "c", "d", "e", "f"];
        type Module = BTreeMap<&'static str, u64>;
        let seen = |m: &Module| slean_base::hash::string_hash(format!("{m:?}").as_bytes());
        let mut random = Random::new(7);
        let (mut told_of, mut unknown, mut again) = (0, 0, 0);
        for _ in 0..400 {
            let mut all: Vec<(Module, bool)> = vec![(Module::new(), false)];
            let mut grown = Grown::found(1, [seen(&all[0].0), 0]);
            for time in 1..=12 {
                let was = all.last().expect("the first").0.clone();
                let mut is = was.clone();
                for _ in 0..=random.below(2) {
                    let name = *random.pick(&NAMES);
                    match random.below(5) {
                        0 => _ = is.remove(name),
                        _ => _ = is.insert(name, random.below(3) as u64),
                    }
                }
                let differs = |n: &&&str| was.get(**n) != is.get(**n);
                let names = names(NAMES.iter().filter(differs).copied());
                let ends = names.keys().map(|hash| !hash).collect();
                let codes = names.keys().copied().collect();
                let step = Changed {
                    names,
                    codes,
                    ends,
                    ..Changed::default()
                };
                let is_known = random.below(8) > 0 || was == is;
                let step = if is_known {
                    Ok(step)
                } else {
                    adds(&[]).and(Err("x".into()))
                };
                grown = grown.then(time, [seen(&is), time], [step, Err("a".to_string())]);
                all.push((is, is_known));
            }
            let last = &all.last().expect("the last").0;
            for (time, (was, _)) in all.iter().enumerate() {
                let (its, after) = grown.at(View::Plain, time as u64).expect("it was there");
                assert_eq!(its, seen(was));
                let there = all.iter().rposition(|(is, _)| is == was);
                let there = there.expect("at least then");
                assert_eq!(
                    after.is_some(),
                    all[there + 1..].iter().all(|(_, known)| *known)
                );
                unknown += usize::from(after.is_none());
                let Some(after) = after else { continue };
                let told: BTreeSet<&str> = after
                    .iter()
                    .flat_map(|v| v.changed.names.values().map(String::as_str))
                    .collect();
                let otherwise = |n: &&str| last.get(n) != was.get(n);
                assert!(
                    NAMES
                        .into_iter()
                        .filter(otherwise)
                        .all(|n| told.contains(n))
                );
                assert!(
                    after
                        .iter()
                        .all(|v| v.changed.ends.len() == v.changed.names.len())
                );
                told_of += usize::from(!told.is_empty());
                again += usize::from(there > time);
            }
        }
        assert!(
            told_of > 1000 && unknown > 100 && again > 50,
            "{told_of} {unknown} {again}"
        );
    }

    /// spec 043 FR34: what's written down of a module is read as it was written, and what isn't of that form isn't read. (That it's whole one checksum of it and of Lake's records says:
    /// `lake_traces`' `a_write_that_was_cut_short_leaves_nothing`.)
    #[test]
    fn what_is_written_down_of_a_module_is_read_as_it_was_written() {
        let record = Record {
            names: [7 << 32].into(),
            ..Record::default()
        };
        let asked = Asked {
            time: 1,
            given: [2; 32],
            record: record.in_short(),
        };
        let grown = Grown::found(9, [1, 1]).then(3, [2, 2], [adds(&["a"]), adds(&["a"])]);
        let hashes = Hashes {
            of: [3; 32],
            each: vec![(Part::Olean, 5), (Part::Ir, 1 << 63)],
        };
        for which in 0..16 {
            let is = |bit: usize| which & bit != 0;
            let (stayed, asked) = (is(1), is(2).then(|| asked.clone()));
            let kept = Kept {
                hashes: is(4).then(|| hashes.clone()),
                finds: 5,
                stayed,
                asked,
                grown: is(8).then(|| grown.clone()),
            };
            let bytes = kept.to_bytes();
            // (nothing goes by the finds alone)
            if bytes.is_empty() {
                assert_eq!(which, 0);
                continue;
            }
            assert_eq!(Kept::from_bytes(&bytes).as_ref(), Some(&kept));
            assert_eq!(Kept::hashes_of(&bytes), kept.hashes);
            assert_eq!(Kept::grown_of(&bytes), kept.grown);
            assert_eq!(Kept::stayed_of(&bytes), stayed.then_some(5));
            // (of what nobody can read nobody knows whether it stayed)
            let is_read = |b: &[u8]| {
                let is = Kept::from_bytes(b).is_some() || Kept::once_it_stayed(b).is_some();
                is || Kept::stayed_of(b) != Some(0)
            };
            assert!((1..HEAD.len() + 8).all(|n| !is_read(&bytes[..n])));
            for i in 0..HEAD.len() {
                let mut other = bytes.clone();
                other[i] ^= 1;
                assert!(!is_read(&other), "byte {i}");
            }
            let stayed = Kept::once_it_stayed(&bytes).expect("it's whole");
            let kept = Kept {
                stayed: true,
                ..kept
            };
            assert_eq!(Kept::from_bytes(&stayed), Some(kept));
        }
    }
}
