//! The daemon's fast path for an edit inside one command (spec 030 FR18). Lean's language
//! processor reuses every command before an edit and elaborates every command after it again;
//! when the edit stays inside one command, keeps every line break, and the edited command leaves
//! the state the later commands read as it was, the daemon elaborates that command alone and
//! reports the later commands' messages from the previous run. This module holds the decisions
//! that need no Lean objects: where the edit is, and whether a later command's recorded reads
//! (slean-record, collected with the tasks it spawned) touch what the edited command changed.

use slean_record::{ConstPart, Fp, Read};
use std::collections::{HashMap, HashSet};

/// The bytes that differ between two texts: the edit replaced `old[start..old_end]` by
/// `new[start..new_end]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edit {
    pub start: usize,
    pub old_end: usize,
    pub new_end: usize,
}

/// The edit that turns `old` into `new` (the common prefix and suffix left out, the suffix not
/// overlapping the prefix), or `None` for equal texts.
pub fn edit(old: &str, new: &str) -> Option<Edit> {
    let (a, b) = (old.as_bytes(), new.as_bytes());
    let start = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    if start == a.len() && start == b.len() {
        return None;
    }
    let max_suffix = a.len().min(b.len()) - start;
    let suffix = a
        .iter()
        .rev()
        .zip(b.iter().rev())
        .take(max_suffix)
        .take_while(|(x, y)| x == y)
        .count();
    Some(Edit {
        start,
        old_end: a.len() - suffix,
        new_end: b.len() - suffix,
    })
}

/// How many lines the edit adds (removes, when negative): every later line moves by as many, and
/// so do the later commands' messages (their columns stay).
pub fn line_shift(old: &str, new: &str, e: &Edit) -> i64 {
    let breaks = |s: &[u8]| s.iter().filter(|&&c| c == b'\n').count() as i64;
    breaks(&new.as_bytes()[e.start..e.new_end]) - breaks(&old.as_bytes()[e.start..e.old_end])
}

/// Whether the edit keeps the number of line breaks ([`line_shift`] 0).
pub fn keeps_lines(old: &str, new: &str, e: &Edit) -> bool {
    line_shift(old, new, e) == 0
}

/// The commands an edit replaces, `first..after` among the old text's commands (each command's
/// byte range runs to the next command's start, its trailing whitespace and comments included;
/// `spans` ends with the end of the input): the command holding the edit's start, up to the first
/// command starting at or after the edit's end, when a command other than the end of the input
/// follows (otherwise Lean's own reuse already elaborates nothing after the edit).
pub fn edited_commands(spans: &[(usize, usize)], e: &Edit) -> Option<(usize, usize)> {
    let first = spans
        .iter()
        .position(|&(s, end)| s <= e.start && e.start < end)?;
    let after = (first + 1..spans.len()).find(|&j| spans[j].0 >= e.old_end)?;
    (after + 1 < spans.len()).then_some((first, after))
}

/// Whether `text` mentions the declaration `name`: its last component, as a whole identifier
/// (`foo` in `foo.mp`, `List.foo` or `:= foo`, not in `foobar`). A later command that names a
/// declaration whose statement changed may read it where recordings do not see (a message that
/// formats the declaration's signature when it is printed, after its command).
pub fn mentions(text: &str, name: &str) -> bool {
    let last = name
        .rsplit('.')
        .next()
        .unwrap_or(name)
        .trim_matches(|c| c == '\u{ab}' || c == '\u{bb}');
    if last.is_empty() {
        return false;
    }
    let ident = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?');
    text.match_indices(last).any(|(i, _)| {
        !text[..i].chars().next_back().is_some_and(ident)
            && !text[i + last.len()..].chars().next().is_some_and(ident)
    })
}

/// What the edited command changed, against the previous run, as recording keys.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Changed {
    /// Constants by name fingerprint, with the first of their parts that changed (in the order
    /// existence, kind, interface, body: a change to a part changes what later parts read).
    pub consts: HashMap<Fp, ConstPart>,
    /// Whether the set of constants changed (one added or removed): iterations over constants
    /// see it.
    pub const_set: bool,
    /// Extensions whose state changed, by fingerprint, with the keys that changed when only
    /// some keys did (`None`: any key may have).
    pub exts: HashMap<Fp, Option<HashSet<Fp>>>,
    /// Names of the changed constants and extensions, for the daemon's reasons.
    pub names: HashMap<Fp, String>,
    /// Extensions keyed by declaration whose whole-state readers only look at the declarations
    /// at or after their own command (Lean's `declRangeExt`: the linters' `getNamesFrom` and
    /// `Position.getDeclsAfter`): a change to the keys of the edited command's declarations,
    /// which all come before the later commands, is invisible to their whole reads.
    pub positional: HashSet<Fp>,
}

impl Changed {
    /// Notes a change to `part` of the constant `name`.
    pub fn constant(&mut self, name: Fp, part: ConstPart) {
        let e = self.consts.entry(name).or_insert(part);
        *e = (*e).min(part);
        if part == ConstPart::Exists {
            self.const_set = true;
        }
    }

    /// Notes a change to the extension `ext`, to the keys `keys` only when known.
    pub fn extension(&mut self, ext: Fp, keys: Option<HashSet<Fp>>) {
        match (self.exts.get_mut(&ext), keys) {
            (Some(Some(old)), Some(keys)) => old.extend(keys),
            (Some(slot), None) => *slot = None,
            (Some(None), Some(_)) => {}
            (None, keys) => {
                self.exts.insert(ext, keys);
            }
        }
    }
}

/// The first read of a later command that saw something the edited command changed, if any:
/// such a command (and every command after it) must be elaborated again. The daemon also
/// compares what recordings do not cover (the command state's scopes, options and name
/// generators, the line numbers) before it trusts this.
/// A read as a reason: the constant or extension it names (from what the edited commands changed).
pub fn read_name(r: &Read, changed: &Changed) -> String {
    let named = |fp: &u128| changed.names.get(fp).cloned().unwrap_or_default();
    match r {
        Read::Const { name, part } => format!("{part:?} of {}", named(name)),
        Read::Ext { ext } => format!("extension {}", named(ext)),
        Read::ExtKey { ext, .. } => format!("a key of extension {}", named(ext)),
        other => format!("{other:?}")
            .split([' ', '{'])
            .next()
            .unwrap_or("")
            .to_string(),
    }
}

pub fn conflict(reads: &[(Read, Fp)], changed: &Changed) -> Option<Read> {
    reads.iter().map(|&(r, _)| r).find(|r| match *r {
        Read::Const { name, part } => changed
            .consts
            .get(&name)
            .is_some_and(|&first| part >= first),
        Read::ConstSet { .. } => changed.const_set,
        Read::Ext { ext } => match changed.exts.get(&ext) {
            Some(Some(_)) => !changed.positional.contains(&ext),
            Some(None) => true,
            None => false,
        },
        Read::ExtKey { ext, key } => match changed.exts.get(&ext) {
            Some(Some(keys)) => keys.contains(&key),
            Some(None) => true,
            None => false,
        },
        Read::Index { index, .. } | Read::IndexAll { index, .. } => {
            changed.exts.contains_key(&index)
        }
        Read::Realized { for_const, .. } => changed.consts.contains_key(&for_const),
        // Compared directly: the options and scopes, the name generators, the environment.
        Read::Option { .. } | Read::FreshIdBase | Read::IoEnv { .. } | Read::TcCache { .. } => {
            false
        }
        // The text and the positions moved; files, globals and the clock are not tracked.
        Read::Source
        | Read::Position
        | Read::IoFile { .. }
        | Read::Global { .. }
        | Read::Volatile => true,
    })
}

/// Whether the quotation contexts the edited command took instead of the previous run's (`diff`,
/// as (module, index): Lean's `withInitQuotContext` names a context `module.num index |>.str
/// "_hygCtx"`) leave every later command's contexts as they were. Lean gives a command the first
/// context from the hash of its text up (`hints`, the later commands') that is not taken yet, so
/// a later command's context moves only when its search starts at a context of `diff` or runs into
/// one, which it does only through the context just below, taken at the end of the previous run
/// (`taken`). A declaration's contexts start from the hash of its names instead; one landing
/// exactly on a context of `diff` (a 32-bit hash collision) is not ruled out here, and the full
/// run in the background still compares the reports.
pub fn quot_contexts_kept(
    diff: &[(String, u64)],
    taken: &HashSet<(String, u64)>,
    hints: &[u64],
) -> bool {
    diff.iter().all(|(m, idx)| {
        !hints.contains(idx) && (*idx == 0 || !taken.contains(&(m.clone(), idx - 1)))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 030 FR18: the edit is the differing middle of the two texts, its suffix never
    /// overlapping its prefix (an insertion of text that repeats its neighbor).
    #[test]
    fn edits_are_the_differing_middle() {
        assert_eq!(edit("abc", "abc"), None);
        assert_eq!(
            edit("theorem a := x\n", "theorem a := yz\n"),
            Some(Edit {
                start: 13,
                old_end: 14,
                new_end: 15
            })
        );
        // Inserting "aa" into "aaaa": the suffix stops where the prefix ends.
        assert_eq!(
            edit("aaaa", "aaaaaa"),
            Some(Edit {
                start: 4,
                old_end: 4,
                new_end: 6
            })
        );
        assert_eq!(
            edit("ab", "b"),
            Some(Edit {
                start: 0,
                old_end: 1,
                new_end: 0
            })
        );
        let e = edit("a\nb\nc", "a\nB\nc").unwrap();
        assert!(keeps_lines("a\nb\nc", "a\nB\nc", &e));
        let e = edit("a\nb\nc", "a\nb\n\nc").unwrap();
        assert!(!keeps_lines("a\nb\nc", "a\nb\n\nc", &e));
        assert_eq!(line_shift("a\nb\nc", "a\nb\n\nc", &e), 1);
        let e = edit("a\nb\nc\nd", "a\nd").unwrap();
        assert_eq!(line_shift("a\nb\nc\nd", "a\nd", &e), -2);
    }

    /// spec 030 FR18: an edit replaces the commands from the one holding its start up to the first
    /// starting at or after its end, across commands too, and takes the fast path only with a
    /// command after those.
    #[test]
    fn the_edited_commands_hold_the_whole_edit() {
        // Four commands, then the end of the input.
        let spans = [(0, 10), (10, 25), (25, 40), (40, 55), (55, 56)];
        let at = |start, old_end| Edit {
            start,
            old_end,
            new_end: old_end,
        };
        assert_eq!(edited_commands(&spans, &at(12, 20)), Some((1, 2)));
        assert_eq!(edited_commands(&spans, &at(10, 25)), Some((1, 2)));
        // Across two commands, and text inserted where a command starts.
        assert_eq!(edited_commands(&spans, &at(20, 30)), Some((1, 3)));
        assert_eq!(edited_commands(&spans, &at(10, 40)), Some((1, 3)));
        assert_eq!(edited_commands(&spans, &at(10, 10)), Some((1, 2)));
        assert_eq!(edited_commands(&spans, &at(9, 9)), Some((0, 1)));
        // Nothing but the end of the input after the edit.
        assert_eq!(edited_commands(&spans, &at(45, 50)), None);
        assert_eq!(edited_commands(&spans, &at(30, 50)), None);
        assert_eq!(edited_commands(&spans, &at(56, 56)), None);
    }

    /// spec 030 FR18: a later command conflicts with the edited command's changes exactly when it
    /// read a changed part of a constant (or a later part), the set of constants after a
    /// constant came or went, a changed extension (a changed key of a keyed one), or something
    /// the daemon does not track.
    /// spec 030 FR18: a later command mentions a declaration when its text holds the name's last
    /// component as a whole identifier.
    #[test]
    fn mentions_find_whole_identifiers() {
        let text =
            "protected alias \u{27e8}A.mp, B.mpr\u{27e9} := sortedGE_map_toDual\n#check foo.mp\n";
        assert!(mentions(text, "List.sortedGE_map_toDual"));
        assert!(mentions(text, "_private.M.0.foo"));
        assert!(mentions(text, "foo"));
        assert!(!mentions(text, "fo"));
        assert!(!mentions(text, "sortedGE_map"));
        assert!(!mentions("theorem foo' : True", "foo"));
        assert!(mentions(
            "example := \u{ab}my thm\u{bb}",
            "\u{ab}my thm\u{bb}"
        ));
        assert!(!mentions("", "foo"));
    }

    #[test]
    fn later_commands_conflict_only_on_what_changed() {
        let mut changed = Changed::default();
        changed.constant(1, ConstPart::Body);
        changed.extension(10, Some([100].into_iter().collect()));
        changed.extension(11, None);
        let read = |r: Read| vec![(r, 0)];
        let c = |name, part| Read::Const { name, part };
        assert_eq!(conflict(&read(c(1, ConstPart::Interface)), &changed), None);
        assert!(conflict(&read(c(1, ConstPart::Body)), &changed).is_some());
        assert_eq!(conflict(&read(c(2, ConstPart::Body)), &changed), None);
        assert_eq!(conflict(&read(Read::ConstSet { scope: 0 }), &changed), None);
        assert_eq!(
            conflict(&read(Read::ExtKey { ext: 10, key: 101 }), &changed),
            None
        );
        assert!(conflict(&read(Read::ExtKey { ext: 10, key: 100 }), &changed).is_some());
        assert!(conflict(&read(Read::ExtKey { ext: 11, key: 5 }), &changed).is_some());
        assert!(conflict(&read(Read::Ext { ext: 10 }), &changed).is_some());
        assert_eq!(conflict(&read(Read::Ext { ext: 12 }), &changed), None);
        assert!(conflict(&read(Read::Volatile), &changed).is_some());
        assert_eq!(conflict(&read(Read::Option { name: 3 }), &changed), None);
        // A constant that came or went: its existence, and every iteration over constants.
        changed.constant(2, ConstPart::Exists);
        assert!(conflict(&read(c(2, ConstPart::Exists)), &changed).is_some());
        assert!(conflict(&read(Read::ConstSet { scope: 0 }), &changed).is_some());
        // The earliest changed part wins; a whole-extension change covers every key.
        changed.constant(1, ConstPart::Kind);
        assert!(conflict(&read(c(1, ConstPart::Interface)), &changed).is_some());
        changed.extension(10, None);
        assert!(conflict(&read(Read::ExtKey { ext: 10, key: 101 }), &changed).is_some());
    }

    /// spec 030 FR18: a later command keeps its quotation context unless its text's hash is a
    /// context the edit traded, or its search could run into one (the context below is taken).
    #[test]
    fn quotation_contexts_move_only_through_collisions() {
        let m = |i| ("M".to_string(), i);
        let taken: HashSet<(String, u64)> = [m(10), m(20), m(21)].into_iter().collect();
        assert!(quot_contexts_kept(&[m(50), m(70)], &taken, &[10, 20]));
        // A later command whose text hashes to a traded context.
        assert!(!quot_contexts_kept(&[m(50)], &taken, &[50]));
        // A search from 20 runs through 21 into 22.
        assert!(!quot_contexts_kept(&[m(22)], &taken, &[]));
        assert!(quot_contexts_kept(&[], &taken, &[1]));
    }

    /// spec 030 FR18: a whole read of a positional extension (declaration ranges) does not see a
    /// key-by-key change to the edited command's declarations; a key read of a changed key, and
    /// a whole read after a whole change, do.
    #[test]
    fn positional_extensions_hide_earlier_declarations_from_whole_reads() {
        let mut changed = Changed::default();
        changed.positional.insert(10);
        changed.extension(10, Some([100].into_iter().collect()));
        let read = |r: Read| vec![(r, 0)];
        assert_eq!(conflict(&read(Read::Ext { ext: 10 }), &changed), None);
        assert!(conflict(&read(Read::ExtKey { ext: 10, key: 100 }), &changed).is_some());
        changed.extension(10, None);
        assert!(conflict(&read(Read::Ext { ext: 10 }), &changed).is_some());
    }
}
