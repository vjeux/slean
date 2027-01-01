//! What the kernel took into an environment, and what it says since (spec 014 FR98).
//!
//! Lean's environment is made of objects: each constant is one, and so is the map that has them. Whatever writes into
//! memory that isn't its own can change them after the kernel accepted a constant: another letter in its type, or
//! another constant under its name. (GitHub #43 to #46 each did, with a value that compiled code got wrong.) So the
//! kernel doesn't believe those objects. When a constant gets in, by whichever way, a [`Record`] keeps its fingerprint,
//! taken of the terms that the check itself read. What a later check reads of the constant has to have it still.
//!
//! The records of an environment's own constants are a map of the kernel's ([`Records`]), which it finds by Lean's
//! ([`of`]) and doesn't look up in Lean's: a name, as the kernel's own store has it, leads to what got in under it in
//! that very environment, whatever Lean's map says by now. The imported constants aren't in it: they're read from
//! Lean's objects as before.

use crate::environment::Imports;
use crate::headers::ImportRead;
use crate::known::{If, Known};
use crate::nbe_bridge::import_terms::Terms;
use crate::open::Open;
use lean_obj::{Nat, Obj, Shared};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::declaration::{ConstantInfo, QuotValApi};
use lean_types::lean::environment::{EnvironmentHeader, KernelEnvironment};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::hash::{Digest, digest_parts};
use slean_base::sync::OnceLock;
use slean_kernel::fingerprint::Fingerprint;
use slean_kernel::said::Said;
use slean_rt::containers::HashMapExt as _;
use slean_rt::containers::const_map::ConstMapExt as _;
use slean_rt::containers::phash_map::PersistentHashMapExt as _;
use std::sync::Arc;

/// A constant that a file declares, as it got into its environment.
pub(crate) struct Record {
    /// The constant, which stays alive with its record.
    info: Shared<ConstantInfo>,
    /// What the kernel read when it got in.
    pub(crate) fingerprint: Fingerprint,
    /// The same as a text ([`Read::said`]).
    said: Option<Arc<Said>>,
    /// Where it got in without a check, or names one that did: what is to be asked yet (spec 014 FR103).
    pub(crate) open: Option<Arc<Open>>,
}

/// What the kernel read of a constant.
#[derive(Clone)]
pub(crate) struct Read {
    pub(crate) fingerprint: Fingerprint,
    /// All of it, where Lean's objects can be compared with that; most of the time they can.
    pub(crate) said: Option<Arc<Said>>,
}

impl Record {
    pub(crate) fn new(info: ConstantInfo, read: Read, open: Option<Arc<Open>>) -> Arc<Record> {
        let Read { fingerprint, said } = read;
        Arc::new(Record {
            info: Shared::new(info),
            fingerprint,
            said,
            open,
        })
    }

    /// What the kernel read of it.
    pub(crate) fn read(&self) -> Read {
        Read {
            fingerprint: self.fingerprint,
            said: self.said.clone(),
        }
    }

    /// The same as a text, where there is one ([`Read::said`]).
    pub(crate) fn said(&self) -> Option<&Said> {
        self.said.as_deref()
    }

    pub(crate) fn info(&self) -> &ConstantInfo {
        self.info.get()
    }
}

/// What to say of the constant `n` when it isn't what got into the environment any more. (The same in a run that found it
/// in a snapshot, spec 043.)
pub(crate) fn changed(n: &Name) -> String {
    changed_name(&crate::name::name_to_string(n))
}

/// [`changed`] of the constant whose name is written `n`.
pub(crate) fn changed_name(n: &str) -> String {
    format!("'{n}' was changed after it was added to the environment")
}

/// What to say of an environment whose imported constants aren't those that its imports have (spec 014 FR105).
pub(crate) const OTHER_IMPORTS: &str = "the imported constants aren't known to be those that the imports have: the file's own code put \
     others in their place, or finished an import by itself";

/// What to say of a constant `n` that Lean's map has and that never got into the environment.
pub(crate) fn never_got_in(n: &Name) -> String {
    let n = crate::name::name_to_string(n);
    format!("'{n}' is in the environment, but the kernel never took it in")
}

pub(crate) fn name_of(info: &ConstantInfo) -> &Name {
    use lean_types::lean::declaration::ConstantInfoView as V;
    match info.view() {
        V::AxiomInfo { val } => val.to_constant_val(),
        V::DefnInfo { val } => val.to_constant_val(),
        V::ThmInfo { val } => val.to_constant_val(),
        V::OpaqueInfo { val } => val.to_constant_val(),
        V::QuotInfo { val } => val.to_constant_val(),
        V::InductInfo { val } => val.to_constant_val(),
        V::CtorInfo { val } => val.to_constant_val(),
        V::RecInfo { val } => val.to_constant_val(),
    }
    .name()
}

/// The records of an environment's own constants, by name. One with a constant more shares the rest with the one before.
#[derive(Clone, Default)]
pub(crate) struct Records {
    all: Option<Arc<Node>>,
    /// Whether one of them got in open ([`Record::open`]).
    any_open: bool,
}

/// Names go by their fingerprints ([`Fingerprint::name`]), 5 bits a level.
enum Node {
    One(Arc<Record>),
    /// Those below, by the bits that `which` has.
    More {
        which: u32,
        below: Box<[Arc<Node>]>,
    },
}

impl Records {
    /// The constant whose name has the fingerprint `name`.
    pub(crate) fn get(&self, name: &Digest) -> Option<&Arc<Record>> {
        let mut at = self.all.as_ref()?;
        for level in 0.. {
            match &**at {
                Node::One(r) => return (r.fingerprint.name == *name).then_some(r),
                Node::More { which, below } => at = &below[place(*which, slot(name, level))?],
            }
        }
        unreachable!("two names part before their fingerprints end")
    }

    /// These and `r`, in place of one of its name.
    pub(crate) fn with(&self, r: Arc<Record>) -> Records {
        Records {
            any_open: self.any_open || r.open.is_some(),
            all: Some(match &self.all {
                Some(n) => n.with(r, 0),
                None => Arc::new(Node::One(r)),
            }),
        }
    }

    /// These but the one whose name has the fingerprint `name`, as they'd be if it had never got in.
    pub(crate) fn without(&self, name: &Digest) -> Records {
        Records {
            any_open: self.any_open,
            all: self.all.as_ref().and_then(|n| n.without(name, 0)),
        }
    }

    /// Whether one of them may be open.
    pub(crate) fn any_open(&self) -> bool {
        self.any_open
    }

    /// Each of them.
    pub(crate) fn each(&self, f: &mut impl FnMut(&Arc<Record>)) {
        fn walk(n: &Node, f: &mut impl FnMut(&Arc<Record>)) {
            match n {
                Node::One(r) => f(r),
                Node::More { below, .. } => below.iter().for_each(|n| walk(n, f)),
            }
        }
        if let Some(n) = &self.all {
            walk(n, f);
        }
    }

    /// A digest of what all of them say, whatever the order in which they got in: names lead to the same nodes in every order. `done` has
    /// those of the nodes that were asked for before, by their addresses: whoever has it has their records too.
    pub(crate) fn digest(&self, done: &mut FxHashMap<usize, Digest>) -> Digest {
        fn of(n: &Arc<Node>, done: &mut FxHashMap<usize, Digest>) -> Digest {
            let at = Arc::as_ptr(n).addr();
            if let Some(d) = done.get(&at) {
                return *d;
            }
            let d = match &**n {
                Node::One(r) => {
                    let Fingerprint {
                        name,
                        statement,
                        value,
                    } = &r.fingerprint;
                    let value = value.as_ref().map_or(&[][..], |v| v);
                    digest_parts(&[b"one", name, statement, value])
                }
                Node::More { which, below } => {
                    let below: Vec<u8> = below.iter().flat_map(|n| of(n, done)).collect();
                    digest_parts(&[b"more", &which.to_le_bytes(), &below])
                }
            };
            done.insert(at, d);
            d
        }
        let none = || digest_parts(&[b"none"]);
        self.all.as_ref().map_or_else(none, |n| of(n, done))
    }
}

/// The slot of the name of the fingerprint `name`, `level` levels down.
fn slot(name: &Digest, level: usize) -> u32 {
    let (byte, bit) = (5 * level / 8, 5 * level % 8);
    let next = name.get(byte + 1).copied().unwrap_or_default();
    u32::from(u16::from_le_bytes([name[byte], next]) >> bit) & 31
}

/// Where the slot `s` is among those that `which` has.
fn place(which: u32, s: u32) -> Option<usize> {
    let bit = 1u32 << s;
    (which & bit != 0).then(|| (which & (bit - 1)).count_ones() as usize)
}

impl Node {
    /// This node, `level` levels down, and `r`.
    fn with(self: &Arc<Node>, r: Arc<Record>, level: usize) -> Arc<Node> {
        let s = slot(&r.fingerprint.name, level);
        Arc::new(match &**self {
            Node::One(old) if old.fingerprint.name == r.fingerprint.name => Node::One(r),
            // (another name: they part at some level, their fingerprints being two)
            Node::One(old) => {
                let alone = Node::More {
                    which: 1 << slot(&old.fingerprint.name, level),
                    below: Box::new([self.clone()]),
                };
                return Arc::new(alone).with(r, level);
            }
            Node::More { which, below } => match place(*which, s) {
                Some(i) => {
                    let mut below = below.clone();
                    below[i] = below[i].with(r, level + 1);
                    Node::More {
                        which: *which,
                        below,
                    }
                }
                None => {
                    let which = which | 1 << s;
                    let i = place(which, s).expect("just put there");
                    let mut below = below.to_vec();
                    below.insert(i, Arc::new(Node::One(r)));
                    Node::More {
                        which,
                        below: below.into(),
                    }
                }
            },
        })
    }
}

impl Node {
    /// This node, `level` levels down, without what has that name; `None` where nothing is left of it. (Two names part as soon as they can, and
    /// one that's left alone stands where it would if there had never been another.)
    fn without(self: &Arc<Node>, name: &Digest, level: usize) -> Option<Arc<Node>> {
        let (which, below) = match &**self {
            Node::One(r) => return (r.fingerprint.name != *name).then(|| self.clone()),
            Node::More { which, below } => (*which, below),
        };
        let s = slot(name, level);
        let Some(i) = place(which, s) else {
            return Some(self.clone());
        };
        let mut left = below.to_vec();
        let which = match left[i].without(name, level + 1) {
            Some(n) => {
                left[i] = n;
                which
            }
            None => {
                left.remove(i);
                which & !(1 << s)
            }
        };
        if let [one] = &left[..]
            && matches!(**one, Node::One(_))
        {
            return Some(one.clone());
        }
        (which != 0).then(|| {
            Arc::new(Node::More {
                which,
                below: left.into(),
            })
        })
    }
}

/// An environment's constants of its own.
struct Own {
    /// Lean's map of its imports' constants, kept as well: with another one it is another environment.
    imports: Shared<Obj>,
    records: Records,
}

/// What the kernel knows of an import that gave constants.
pub(crate) struct Import {
    pub(crate) read: Arc<ImportRead>,
    /// Which of its modules each constant is of (`const2ModIdx`), kept as well.
    modules: Shared<HashMap<Name, Nat>>,
    /// Where it was read from a snapshot, the environments of that which the run that saved it says are right ([`taken_over`]).
    saved: Arc<FxHashSet<Digest>>,
    /// Where many files begin with it, what was read of its constants for all of them (spec 014 FR118).
    pub(crate) terms: OnceLock<Arc<Terms>>,
}

impl Import {
    /// Which of its modules the constant `n` is of, by what the import said, and where that one's data lies. (Of two that have it the first, as in
    /// Lean.)
    pub(crate) fn module_of(&self, n: &Name) -> Option<(usize, usize)> {
        slean_rt::containers::asked::name(n);
        let at = self.modules.get().get(n)?;
        let at = usize::try_from(at.to_u64()?).ok()?;
        Some((at, self.read.modules.get(at)?.data))
    }
}

/// What the kernel took into each environment, by Lean's map of the environment's own constants. The process's: an environment goes from one session
/// to another (the REPL's).
static ENVIRONMENTS: Known<Own> = Known::new();
/// The imports, by the maps of constants that they gave.
static IMPORTS: Known<Arc<Import>> = Known::new();

/// The imported constants that `env` has are what the import gave that `read` this (spec 014 FR105). Where it's a snapshot's,
/// `saved` has what that says of the environments over them.
pub(crate) fn note_import(
    env: &KernelEnvironment,
    read: Arc<ImportRead>,
    saved: Arc<FxHashSet<Digest>>,
) {
    // (the constants of an import are many: those of the one before go now, if it's over)
    let_go();
    let map = env.constants_unrecorded().imported_obj();
    // (made without a lock: to share so many names between threads takes milliseconds)
    let import = Import {
        read,
        modules: Shared::new(env.const2_mod_idx().clone()),
        saved,
        terms: OnceLock::new(),
    };
    // (each import makes a map of its own; one that has nothing to show can have it for both scopes)
    IMPORTS.note(map, Arc::new(import), If::New);
}

/// What the import read, if one gave the imported constants that `env` has, whose header `header` is by what it says now; or that nothing
/// was read, if there are none and it says so (an environment that nobody made by an import: `mkEmptyEnvironment`).
pub(crate) fn import_of(env: &Imports, header: &EnvironmentHeader) -> Option<Arc<ImportRead>> {
    if let Some(import) = import(env) {
        let read = &import.read;
        return read.is_said_by(header).then(|| read.clone());
    }
    let nothing = Arc::new(ImportRead::by(header));
    let is_so = nothing.is_nothing()
        && nothing.is_said_by(header)
        && env.object().constants_unrecorded().imports_nothing();
    is_so.then_some(nothing)
}

/// Whether the imported constants that `env` has are what the import gave that `read` this ([`import_of`]). `import`: the one that gave them
/// ([`import`]).
pub(crate) fn is_given_by(import: Option<&Import>, env: &Imports, read: &Arc<ImportRead>) -> bool {
    match import {
        Some(i) => Arc::ptr_eq(&i.read, read),
        None => read.is_nothing() && env.object().constants_unrecorded().imports_nothing(),
    }
}

/// Whether the imported constants that `env` has are what some import gave, `import`, or there are none.
pub(crate) fn is_an_import_s(import: Option<&Import>, env: &Imports) -> bool {
    import.is_some() || env.object().constants_unrecorded().imports_nothing()
}

/// The import that gave the imported constants of `env`. `None` where none did. (Whoever asks has `env` all the while, so that the regions in which
/// the import's objects lie are freed by nobody meanwhile, spec 003 FR17.)
pub(crate) fn import(env: &Imports) -> Option<Arc<Import>> {
    given_by(&env.imports_identity())
}

/// The import that gave the map `imports` ([`Imports::imports_identity`]), as [`import`].
pub(crate) fn given_by(imports: &Obj) -> Option<Arc<Import>> {
    IMPORTS.of(imports, Arc::clone)
}

/// spec 014 FR118: reads for all what the files that begin with an import have asked for of its constants.
pub(crate) fn reads_for_all() {
    let mut all = Vec::new();
    IMPORTS.each(|i| all.extend(i.terms.get().cloned()));
    all.iter().for_each(|terms| terms.reads_on());
}

/// The constants of each environment here that has the map `imports` of imported ones, of those that somebody else has still.
pub(crate) fn over(imports: &Obj) -> Vec<Records> {
    let_go();
    let mut all = Vec::new();
    ENVIRONMENTS.each(|own| {
        if own.imports.get().ptr_eq(imports) {
            all.push(own.records.clone());
        }
    });
    all
}

/// What the snapshot said from which the imported constants of `env` were read ([`Import::saved`]); nothing where they were read from none.
pub(crate) fn saved_over(env: &Imports) -> Arc<FxHashSet<Digest>> {
    import(env).map(|i| i.saved.clone()).unwrap_or_default()
}

/// Whether somebody has an environment over other imported constants than those of `its`: another import's, or one that the kernel took a constant
/// into.
pub(crate) fn are_others(its: &[Imports]) -> bool {
    let_go();
    let maps: Vec<Obj> = its.iter().map(Imports::imports_identity).collect();
    let imports: Vec<Arc<Import>> = its.iter().filter_map(import).collect();
    let mut others = false;
    IMPORTS.each(|i| others |= !imports.iter().any(|its| Arc::ptr_eq(its, i)));
    ENVIRONMENTS.each(|own| others |= !maps.iter().any(|map| own.imports.get().ptr_eq(map)));
    others
}

/// The records of `env`'s own constants; or the name of one that is there and that the kernel never took in.
pub(crate) fn of(env: &Imports) -> Result<Records, Name> {
    let constants = env.object().constants_unrecorded();
    let own = constants.local();
    if own.is_empty() {
        return Ok(Records::default());
    }
    // (with another map of imported ones it's another environment)
    let is_it = |known: &Own| known.imports.get().ptr_eq(constants.imported_obj());
    let known = ENVIRONMENTS.of(own.obj(), |known| {
        is_it(known).then(|| known.records.clone())
    });
    if let Some(records) = known.flatten() {
        return Ok(records);
    }
    let records = in_a_snapshot(env, own).ok_or_else(|| stranger(own))?;
    note(env.object(), records.clone());
    Ok(records)
}

/// The name of a constant of `own` that is in no environment that the kernel knows, if there's one, else that of its first.
fn stranger(own: &PersistentHashMap<Name, ConstantInfo>) -> Name {
    let mut known: FxHashSet<usize> = FxHashSet::default();
    ENVIRONMENTS.each(|own| {
        own.records.each(&mut |r| {
            known.insert(r.info().obj().addr());
        });
    });
    let (first, unknown) = own.foldl((None, None), |(first, unknown), n, c| {
        let is_known = known.contains(&c.obj().addr());
        let unknown: Option<Name> = unknown.or_else(|| (!is_known).then(|| n.clone()));
        (first.or_else(|| Some(n.clone())), unknown)
    });
    unknown.or(first).unwrap_or_else(Name::anonymous)
}

/// The records of the constants that `own` has, as they are now, when the kernel first meets the environment `env`: where it's one of a
/// snapshot, and one that the run which saved it says is right.
fn in_a_snapshot(env: &Imports, own: &PersistentHashMap<Name, ConstantInfo>) -> Option<Records> {
    let saved = saved_over(env);
    if saved.is_empty() {
        return None;
    }
    let constants = own.foldl(Vec::new(), |mut all, _, c| {
        all.push(c.clone());
        all
    });
    let read = crate::nbe_bridge::read(env, &constants);
    let each = constants.into_iter().zip(read);
    let one = |rs: Records, (c, f)| rs.with(Record::new(c, f, None));
    let records = each.fold(Records::default(), one);
    let is_one = saved.contains(&records.digest(&mut FxHashMap::default()));
    is_one.then_some(records)
}

/// `env`'s own constants are those of `records` from now on.
pub(crate) fn note(env: &KernelEnvironment, records: Records) {
    let constants = env.constants_unrecorded();
    let own = Own {
        imports: Shared::new(constants.imported_obj().clone()),
        records,
    };
    ENVIRONMENTS.note(constants.local().obj(), own, If::Any);
}

/// Lets go of the environments that nobody else has. That's asked once a session has ended and all else that was kept of it is
/// freed (spec 044 FR47), and when a program is about to free a region, in which what is held here may lie ([`regions::at_free`]).
pub(crate) fn let_go() {
    // (first the environments, then the imports that they were the last ones to have. Twice: one that waits for its check has the environment
    // that it got into, spec 014 FR103.)
    for _ in 0..2 {
        ENVIRONMENTS.let_go();
        IMPORTS.let_go();
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use lean_obj::{LString, Nat, Value as _};
    use lean_types::List;
    use lean_types::lean::declaration::{AxiomVal, ConstantInfoApi, ConstantVal};
    use lean_types::lean::expr::Expr;
    use lean_types::lean::level::Level;

    /// An axiom, by the name of the fingerprint of `name`, that says `says`.
    pub(crate) fn a_record(name: u64, says: u8) -> Arc<Record> {
        a_record_with(name, says, None)
    }

    /// One that waits for `open`.
    pub(crate) fn an_open_record(name: u64, open: Arc<Open>) -> Arc<Record> {
        a_record_with(name, 0, Some(open))
    }

    fn a_record_with(name: u64, says: u8, open: Option<Arc<Open>>) -> Arc<Record> {
        let n = Name::str(Name::anonymous(), LString::new("c"));
        let val = ConstantVal::mk(n, List::from_vec(Vec::new()), Expr::sort(Level::zero()));
        let fingerprint = Fingerprint {
            name: key(name),
            statement: [says; 32],
            value: None,
        };
        let info = ConstantInfo::axiom_info(AxiomVal::mk(val, false));
        let said = None;
        Record::new(info, Read { fingerprint, said }, open)
    }

    /// The fingerprints of names: some that part late, too.
    fn key(i: u64) -> Digest {
        let mut k = slean_base::hash::digest(&(i / 3).to_le_bytes());
        k[usize::from(k[0]) % 32] ^= (i % 3) as u8;
        k
    }

    /// spec 014 FR98: a name leads to the constant that got in last under it, and to none where there was none. An
    /// environment with more constants takes nothing from the one it was made of, nor gives it any.
    #[test]
    fn a_name_leads_to_what_got_in_under_it() {
        let says = |r: &Records, i: u64| r.get(&key(i)).map(|r| r.fingerprint.statement[0]);
        let mut all = vec![Records::default()];
        for i in 0..600 {
            let last = all.last().expect("one");
            all.push(last.with(a_record(i, (i % 200) as u8)));
        }
        for (many, r) in all.iter().enumerate().step_by(37) {
            for i in 0..620 {
                let want = (i < many as u64).then_some((i % 200) as u8);
                assert_eq!(says(r, i), want, "name {i} among {many}");
            }
        }
        let last = all.last().expect("one");
        let again = last.with(a_record(5, 250));
        assert_eq!((says(&again, 5), says(last, 5)), (Some(250), Some(5)));
        assert_eq!((says(&again, 6), says(&again, 601)), (Some(6), None));
    }

    /// spec 014 FR98, spec 043 FR3: an environment without one of its constants is the one that never had it, whichever others it has.
    #[test]
    fn one_that_is_taken_out_never_got_in() {
        let of = |all: &mut dyn Iterator<Item = u64>| {
            all.fold(Records::default(), |rs, i| rs.with(a_record(i, 1)))
        };
        let digest = |rs: &Records| rs.digest(&mut FxHashMap::default());
        for many in [1, 2, 3, 40, 300] {
            let all = of(&mut (0..many));
            for i in 0..many.min(60) {
                let left = all.without(&key(i));
                assert_eq!(
                    digest(&left),
                    digest(&of(&mut (0..many).filter(|&j| j != i)))
                );
                assert!(left.get(&key(i)).is_none());
            }
            assert_eq!(digest(&all.without(&key(many))), digest(&all));
            let none = (0..many).fold(all, |rs, i| rs.without(&key(i)));
            assert_eq!(digest(&none), digest(&Records::default()));
        }
    }

    /// spec 014 FR98: two environments have one digest exactly if they have the same constants, whatever the order they got in.
    #[test]
    fn a_digest_says_which_constants_an_environment_has() {
        let of = |all: &mut dyn Iterator<Item = u64>, says: u8| {
            let all = all.fold(Records::default(), |rs, i| rs.with(a_record(i, says)));
            (all.digest(&mut FxHashMap::default()), all)
        };
        let (all, records) = of(&mut (0..300), 1);
        assert_eq!(of(&mut (0..300).rev(), 1).0, all);
        assert_eq!(of(&mut (0..300).map(|i| i * 7 % 300), 1).0, all);
        let mut others = FxHashSet::default();
        others.insert(all);
        for i in 0..300 {
            // (one says something else, or isn't there)
            others.insert(records.with(a_record(i, 2)).digest(&mut Default::default()));
            others.insert(of(&mut (0..300).filter(|&j| j != i), 1).0);
        }
        others.insert(Records::default().digest(&mut Default::default()));
        assert_eq!(others.len(), 602);
        // with those of the nodes that it shares with another
        let done = &mut FxHashMap::default();
        let one_more = records.with(a_record(300, 1));
        assert_eq!(records.digest(done), all);
        assert_eq!(one_more.digest(done), of(&mut (0..301), 1).0);
    }

    /// spec 014 FR105, spec 044 FR47: an import's constants go once nobody has them any more, neither somebody else nor an
    /// environment of the import that is here.
    #[test]
    fn an_import_goes_with_its_last_environment() {
        let object = |i: u64| LString::new(&i.to_string()).into_obj();
        let (environments, imports) = (Known::new(), Known::new());
        let (map, own) = (object(0), object(1));
        let read = ImportRead {
            itself: crate::headers::asked(false, &lean_obj::LArray::new()),
            modules: Vec::new(),
            files: crate::headers::files(std::iter::empty()),
        };
        let import = Import {
            read: Arc::new(read),
            modules: Shared::new(HashMap::empty()),
            saved: Default::default(),
            terms: OnceLock::new(),
        };
        let of = Own {
            imports: Shared::new(map.clone()),
            records: Records::default().with(a_record(0, 0)),
        };
        imports.note(&map, import, If::New);
        environments.note(&own, of, If::Any);
        let left = || {
            environments.let_go();
            imports.let_go();
            let (mut a, mut b) = (0, 0);
            environments.each(|_| a += 1);
            imports.each(|_| b += 1);
            (a, b)
        };
        assert_eq!(left(), (1, 1));
        drop(map);
        assert_eq!(left(), (1, 1));
        drop(own);
        assert_eq!(left(), (0, 0));
    }

    /// spec 014 FR98: what is said of a constant that was changed names it.
    #[test]
    fn a_change_is_told_with_the_constant_s_name() {
        let n = Name::str(Name::anonymous(), LString::new("c"));
        let n = Name::num(n, Nat::from_u64(1));
        assert_eq!(
            changed(&n),
            "'c.1' was changed after it was added to the environment"
        );
    }
}
