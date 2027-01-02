//! The fast path for an edit inside one command (spec 031 FR99). Lean's language processor
//! reuses every command before an edit and elaborates every command after it again; when the
//! edit stays inside one command, keeps every line break, and the edited command leaves the state
//! the later commands read as it was, the later commands' messages can be reported from the
//! previous run before they are elaborated again. This module holds the decisions
//! that need no Lean objects: where the edit is, and whether a later command's recorded reads
//! (slean-record, collected with the tasks it spawned) touch what the edited command changed.

use slean_base::names::Name;
use slean_lean::reuse::shift::{Edit, Moved};
use slean_record::{ConstPart, Fp, Read, Recording};
use std::collections::{HashMap, HashSet};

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
pub fn mentions(text: &str, name: &Name) -> bool {
    let last = name.last().map_or_else(String::new, |p| p.to_string());
    if last.is_empty() {
        return false;
    }
    let ident = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?');
    text.match_indices(&last).any(|(i, _)| {
        !text[..i].chars().next_back().is_some_and(ident)
            && !text[i + last.len()..].chars().next().is_some_and(ident)
    })
}

/// Whether the generators of names stand elsewhere where the commands below an edit begin (spec 043 FR38).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Numbers {
    /// That of fresh names (`ngen`).
    pub fresh: bool,
    /// That of auxiliary declarations (`auxDeclNGen`).
    pub aux: bool,
}

/// What the edited command changed, against the previous run, as recording keys.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Changed {
    /// Constants by name fingerprint, with the first of their parts that changed (in the order
    /// existence, kind, interface, body: a change to a part changes what later parts read).
    pub consts: HashMap<Fp, ConstPart>,
    /// Whether the set of constants changed (one added or removed), or their order: iterations over constants
    /// see it.
    pub const_set: bool,
    /// Extensions whose state changed, by fingerprint, with the keys that changed when only
    /// some keys did (`None`: any key may have).
    pub exts: HashMap<Fp, Option<HashSet<Fp>>>,
    /// Those of `exts` whose states the commands' own branch has otherwise, too, not the kernel's environment alone, which has what every proof added
    /// on a branch of its own; and the keys that changed there.
    pub own_exts: HashMap<Fp, Option<HashSet<Fp>>>,
    /// The constants that one of the two runs has alone, and only on such a branch of a proof's, by fingerprints: what it had
    /// worked out for a constant from above. No command below has them on its own branch, unless it asked for them itself. (Those under the name of the
    /// proof's own theorem aren't among them: whoever looks for a name that he doesn't have asks the constant of the longest name before it.)
    pub nested: HashSet<Fp>,
    /// Extensions whose states a constant left otherwise on the branch that it was made on, each with the constant, by fingerprints.
    pub branches: HashSet<(Fp, Fp)>,
    /// The constants with which something else is kept now for what's worked out of them later, by fingerprints.
    pub realized: HashSet<Fp>,
    /// The type class questions whose kept answers are others ([`crate::answers`]).
    pub answers: HashSet<Fp>,
    /// Names of the changed constants and extensions, for the fast path's reasons.
    pub names: HashMap<Fp, Name>,
    /// Whether the stateful linters of the commands above hand something else on.
    pub handed: bool,
    /// Where the later commands stand now.
    pub moved: Moved,
    /// Whether the later commands' fresh names begin with another number now, and their auxiliary declarations that the file's own counter names.
    pub numbers: Numbers,
    /// Whether what the later commands leave stays, too: their constants, states and info trees, not their messages alone.
    pub given_back: bool,
    /// Whether the later commands' recordings are another process's (a loaded snapshot's).
    pub loaded: bool,
    /// Whether the process has loaded code that slean does not compile, or did not for it
    /// ([`slean_base::natives::foreign_code`]): what that did is in no recording.
    pub foreign: bool,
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

    /// Notes what `more` has beside.
    pub fn add(&mut self, more: Changed) {
        // (a constant is a branch's alone only where it was each time that something was otherwise of it)
        let is_a_branch_s =
            |of: &Changed, name: &Fp| !of.consts.contains_key(name) || of.nested.contains(name);
        let both = self.nested.union(&more.nested).copied();
        let nested = both.filter(|n| is_a_branch_s(self, n) && is_a_branch_s(&more, n));
        let nested: HashSet<Fp> = nested.collect();
        more.consts
            .iter()
            .for_each(|(name, part)| self.constant(*name, *part));
        self.const_set |= more.const_set;
        for (ext, keys) in more.exts {
            self.extension(ext, keys);
        }
        for (ext, keys) in more.own_exts {
            let all = self
                .own_exts
                .entry(ext)
                .or_insert_with(|| Some(HashSet::new()));
            match (all.as_mut(), keys) {
                (Some(all), Some(keys)) => all.extend(keys),
                _ => *all = None,
            }
        }
        self.nested = nested;
        self.branches.extend(more.branches);
        self.realized.extend(more.realized);
        self.answers.extend(more.answers);
        self.names.extend(more.names);
        self.foreign |= more.foreign;
        self.handed |= more.handed;
    }

    /// Whether nothing is otherwise. (The numbers of names aren't asked, nor what linters hand on: the states say those themselves.)
    pub fn is_nothing(&self) -> bool {
        let constants = self.consts.is_empty() && !self.const_set;
        let states = self.exts.is_empty() && self.own_exts.is_empty() && self.branches.is_empty();
        constants && states && self.realized.is_empty() && self.answers.is_empty()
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

/// A read as a reason: the constant or extension it names (from what the edited commands changed).
pub fn read_name(r: &Read, changed: &Changed) -> String {
    let named = |fp: &u128| {
        changed
            .names
            .get(fp)
            .map_or_else(String::new, Name::to_string)
    };
    match r {
        Read::Const { name, part } => format!("{part:?} of {}", named(name)),
        Read::Consts { part } => format!("{part:?} of every constant"),
        Read::Ext { ext } => format!("extension {}", named(ext)),
        Read::ExtKey { ext, .. } => format!("a key of extension {}", named(ext)),
        Read::OwnConst { name, part } => format!("{part:?} of its branch's {}", named(name)),
        Read::Checked { name, part } => format!("{part:?} of the kernel's {}", named(name)),
        Read::OwnExt { ext } => format!("its branch's extension {}", named(ext)),
        Read::OwnExtKey { ext, .. } => format!("a key of its branch's extension {}", named(ext)),
        Read::Branch { of, .. } | Read::OwnBranch { of, .. } => {
            format!("an extension's state on the branch of {}", named(of))
        }
        Read::Realized { for_const } => format!("what's kept to work out of {}", named(for_const)),
        other => format!("{other:?}")
            .split([' ', '{'])
            .next()
            .unwrap_or("")
            .to_string(),
    }
}

/// Whether the read `r` may see what `changed` lists.
pub fn conflicts(r: &Read, changed: &Changed) -> bool {
    match *r {
        Read::Const { name, part } | Read::Checked { name, part } => changed
            .consts
            .get(&name)
            .is_some_and(|&first| part >= first),
        Read::OwnConst { name, part } => {
            !changed.nested.contains(&name) && conflicts(&Read::Const { name, part }, changed)
        }
        Read::Consts { part } => {
            changed.const_set || changed.consts.values().any(|&first| part >= first)
        }
        Read::Ext { ext } => changed.exts.contains_key(&ext),
        Read::ExtKey { ext, key } => match changed.exts.get(&ext) {
            Some(Some(keys)) => keys.contains(&key),
            Some(None) => true,
            None => false,
        },
        Read::OwnExt { ext } => changed.own_exts.contains_key(&ext),
        Read::OwnExtKey { ext, key } => {
            let keys = changed.own_exts.get(&ext);
            keys.is_some_and(|keys| keys.as_ref().is_none_or(|keys| keys.contains(&key)))
        }
        Read::Branch { ext, of } => {
            let first = changed.consts.get(&of);
            changed.branches.contains(&(ext, of)) || first.is_some_and(|&p| p <= ConstPart::Kind)
        }
        Read::OwnBranch { ext, of } if changed.nested.contains(&of) => {
            changed.branches.contains(&(ext, of))
        }
        Read::OwnBranch { ext, of } => conflicts(&Read::Branch { ext, of }, changed),
        Read::Index { index, .. } | Read::IndexAll { index, .. } => {
            changed.exts.contains_key(&index)
        }
        Read::Realized { for_const } => {
            let first = changed.consts.get(&for_const);
            changed.realized.contains(&for_const) || first.is_some_and(|&p| p <= ConstPart::Kind)
        }
        Read::TcCache { key } => changed.answers.contains(&key),
        // Compared directly: the options and scopes, the environment.
        Read::Option { .. } | Read::IoEnv { .. } => false,
        Read::FreshIdBase => changed.numbers.fresh,
        Read::AuxNames => changed.numbers.aux,
        Read::Position => changed.moved.lines,
        Read::Byte => changed.moved.bytes,
        Read::Label => changed.moved.lines && changed.given_back,
        // The text is another; files and the clock are not tracked.
        Read::Source | Read::IoFile { .. } | Read::Volatile => true,
        // [`slean_record::cells::moved`] looks at the cells.
        Read::Global { .. } => false,
        // Asked where nobody has any ([`super::given`]).
        Read::InfoTrees => false,
        Read::LinterStates => changed.handed,
        // (`Volatile` is noted with it)
        Read::Whole => false,
    }
}

/// Why the later command recorded as `rec` (or what printing its messages reads) must be elaborated
/// again, and every command after it, if it must: it read something the edited commands changed, or
/// did something with a reference cell that it or another would do again. The fast path also
/// compares what recordings do not cover (the command state's scopes, options and name generators,
/// the line numbers) before it trusts this.
pub fn conflict(rec: &Recording, changed: &Changed) -> Option<String> {
    rec.parts()
        .find_map(|r| conflict_of_part(r, changed, |_| false))
}

/// [`conflict`] for one part of a command's recording: what the command did itself, or its linters. `again`: whether a command between the edit and this
/// one gave the read the same answer in either run.
pub fn conflict_of_part(
    rec: &Recording,
    changed: &Changed,
    again: impl Fn(&Read) -> bool,
) -> Option<String> {
    if changed.foreign {
        return Some("ran in a process with a library's native code".into());
    }
    if let Some(why) = slean_record::cells::moved(rec, changed.loaded) {
        return Some(why.into());
    }
    rec.reads
        .iter()
        .find(|(r, _)| conflicts(r, changed) && !again(r))
        .map(|(r, _)| format!("read {}", read_name(r, changed)))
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
    diff: &[(Name, u64)],
    taken: &HashSet<(Name, u64)>,
    hints: &[u64],
) -> bool {
    diff.iter().all(|(m, idx)| {
        !hints.contains(idx) && (*idx == 0 || !taken.contains(&(m.clone(), idx - 1)))
    })
}
