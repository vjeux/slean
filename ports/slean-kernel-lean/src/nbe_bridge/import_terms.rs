//! spec 014 FR118: the constants of an import, read into a store once for all the files that begin with it.
//!
//! A check reads each imported constant that it needs from Lean's objects, or by its file's rows, into a store of its session's. Where many files of a process begin with one import, as in `slean check`, each of them read the same
//! ones again: 75,000 constants 11 million times for 10,000 proofs. Now what a session has read by itself is read once more, for all, and a store that's made later begins with it ([`Terms::newest`]). A session gets the same constant
//! whether it's there already or not (`proofs/ConstantsReadOnce.lean`), for:
//!
//! * **Only what the import has gets here.** A session says which constants it has read by their names alone ([`Terms::asks_for`]). Whoever reads them for all takes them from the map that the import gave (FR105), where the session
//!   would find the same objects.
//! * **It's only what a constant is:** its terms, and no type, form or pair that a check found (FR85).
//! * **A [`Version`] stays as it is.** It's a frozen store, and what's read later goes into another one that begins with the same terms by the same numbers. So a store that begins with a version has each term once, whatever is read
//!   meanwhile.
//! * **It has nothing of Lean's,** no object and no address, so it's as good once a region is freed (spec 003 FR17). The map isn't: nobody asks it any more then.
//! * **What isn't terms alone stays out,** and each session reads it by itself as before: metadata and the projections of a field past 2^31, which a store knows by numbers of its own ([`KvTable`](super::KvTable)).
//!
//! What a session reads itself costs no heartbeats ([`Loader`](super::Loader)), since it goes by what others have read.

use super::{
    BUILTINS, Dec, Memo, SharedKvTable, SharedObj, has_value, info_value, locked, log_all,
    set_value,
};
use crate::environment::Imports;
use lean_obj::{Shared, Value as _};
use lean_types::compat::KernelConstants;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::{KernelEnvironment, KernelEnvironmentApi as _};
use slean_base::hash::table::FxHashSet;
use slean_base::regions::{self, Kept};
use slean_base::sync::{Arc, Mutex, MutexGuard, TryLockError};
use slean_kernel::Env;
use slean_leanobj::abi::OffTheCount;
use slean_rt::containers::const_map::ConstMapExt as _;
use slean_term::{Frozen, NameId, Store};

/// What was read of an import's constants for all, and what's to be read.
pub(crate) struct Terms {
    /// The constants, as the import gave them; none once a region was freed.
    of: Kept<Shared<KernelConstants>>,
    newest: Mutex<Option<Version>>,
    /// What each store of a session's has handed in ([`Terms::asks_for`]).
    asked: Mutex<Vec<Kept<Vec<Asked>>>>,
    /// Whoever holds this reads for all. None after one who didn't come to the end.
    next: Mutex<Option<Next>>,
}

/// An imported constant that a session has read by itself: its name, and whether its value was read, too.
pub(super) type Asked = (SharedObj, bool);

/// What had been read when this was made. (By [`Next::freeze`] alone, and nothing gets into that but by [`Next::read`], from the import's own map.)
#[derive(Clone)]
struct Version {
    store: Arc<Frozen>,
    /// The constants, those without their values whose values nobody had asked for.
    env: Arc<Env<'static>>,
}

/// What the next version has.
struct Next {
    store: Store,
    env: Env<'static>,
    /// So many constants, and as many in the version that it goes on from.
    many: usize,
    before: usize,
    /// Those of which something stays out.
    left_out: FxHashSet<NameId>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

impl Terms {
    /// From now on what's read of the constants of the import that gave `env` is read for all, too.
    pub(super) fn begin(env: &KernelEnvironment) {
        if let Some(import) = crate::records::import(&Imports::from_obj(env.obj().clone())) {
            let new = || Arc::new(Terms::new(env.constants_unrecorded()));
            let new = || slean_base::mem::for_the_process(new);
            import.terms.get_or_init(new);
        }
    }

    /// For the import that gave the constants `of`. (Those that every check begins with are to be read first.)
    pub(crate) fn new(of: &KernelConstants) -> Terms {
        let builtins = BUILTINS.iter().map(|path| super::mk_name(path));
        let builtins = builtins.map(|n| (Shared::new(n.into_obj()), false));
        Terms {
            of: Kept::new(Shared::new(of.clone())),
            newest: Mutex::new(None),
            asked: Mutex::new(vec![Kept::new(builtins.collect())]),
            next: Mutex::new(Some(Next {
                store: slean_kernel::names::Names::new_store(),
                env: Env::new(),
                many: 0,
                before: 0,
                left_out: FxHashSet::default(),
            })),
        }
    }

    /// A store that begins with what was read for all, and the constants in it. None where nothing was.
    pub(super) fn newest(&self) -> Option<(Store, Env<'static>)> {
        self.of.current()?;
        let its = lock(&self.newest).clone()?;
        let env = Env::on(its.env, its.store.first_name_behind());
        Some((Store::on(&its.store), env))
    }

    /// A session has read `these` by itself, all since [`regions::generation`] was `since`: they're read for all as soon as somebody comes to it ([`Terms::reads_on`]).
    pub(super) fn asks_for(&self, since: u64, these: Vec<Asked>) {
        if !these.is_empty() {
            let these = Kept::since(since, these);
            slean_base::mem::with_room(&mut *lock(&self.asked)).push(these);
        }
    }

    /// Reads what was asked for, unless somebody is at it. (It lasts as long as the import, and costs nobody a heartbeat.)
    pub(crate) fn reads_on(&self) {
        // (Whoever finds somebody at it has asked before, and that one looks here once more when he has stopped.)
        while !lock(&self.asked).is_empty() {
            let mut next = match self.next.try_lock() {
                Ok(next) => next,
                Err(TryLockError::Poisoned(e)) => e.into_inner(),
                Err(TryLockError::WouldBlock) => return,
            };
            let asked = std::mem::take(&mut *lock(&self.asked));
            if let Some(its) = next.take() {
                let _reads = OffTheCount::from_here();
                *next = Some(slean_base::mem::for_the_process(|| self.reads(its, asked)));
            }
        }
    }

    /// `next` with the constants `asked`, and a version of that where it has twice as many by now as the last one. (So all copies together take no longer than two of the last. How many more there have to be makes no difference:
    /// with a tenth more 10,000 files took as long.)
    fn reads(&self, mut next: Next, asked: Vec<Kept<Vec<Asked>>>) -> Next {
        for these in &asked {
            for i in 0.. {
                // (a region that somebody frees meanwhile has its bytes until this is done)
                let one = regions::reading(|| {
                    let (of, (name, value)) = (self.of.current()?, these.current()?.get(i)?);
                    next.read(of.get(), Name::cast_ref(name.get()), *value);
                    Some(())
                });
                if one.is_none() {
                    break;
                }
            }
        }
        if next.many <= 2 * next.before {
            return next;
        }
        if let Some(t) = log_all() {
            let many = next.many;
            t.write(&format!("slean-kernel: {many} constants read for all\n"));
        }
        let (version, next) = next.freeze();
        let last = lock(&self.newest).replace(version);
        // (without the lock, for which whoever begins waits)
        drop(last);
        next
    }
}

impl Next {
    /// Reads what isn't there yet of the constant that `of` has imported by the name `name`: with its value if `value`.
    fn read(&mut self, of: &KernelConstants, name: &Name, value: bool) {
        let mut b = self.store.builder();
        let Ok(id) = crate::names::name_id(&mut b, name, &mut ()) else {
            return;
        };
        let there = self.env.get(id).map(|its| its.info);
        if there.is_some_and(|its| !value || has_value(its)) || self.left_out.contains(&id) {
            return b.give_back();
        }
        // (By the name as it was read, as a session's loader asks: what the object says of its hash isn't asked.)
        let Some(c) = of.imported_get(&crate::names::name_obj(&b, id, &mut ())) else {
            return b.give_back();
        };
        let kvt = SharedKvTable::default();
        // (A memo for this one alone: a term that it knows by its address could have metadata in it, of which this table would hear nothing.)
        let mut dec = Dec::new(&mut b, Memo::scratch(), false, &kvt);
        dec.scratch = true;
        dec.values = false;
        let is_new = there.is_none();
        let mut its = there.cloned().unwrap_or_else(|| dec.constant(&c));
        if let Some(value) = info_value(&c).filter(|_| value) {
            set_value(&mut its, dec.expr(value));
        }
        // (Its terms stay in the store in any case. A term is what it's made of there, and a number of this table's in one stands for nothing.)
        let is_whole = its.name() == id
            && dec.unsupported.is_none()
            && dec.m.fvars.is_empty()
            && locked(&kvt).is_empty();
        match is_whole {
            false => _ = self.left_out.insert(id),
            true if is_new => {
                self.env.add(its, 0);
                self.many += 1;
            }
            true => self.env.replace(its),
        }
        std::mem::take(&mut dec.m).give_back();
        drop(dec);
        b.give_back();
    }

    /// What's there, for others to begin with, and one that goes on from it.
    fn freeze(self) -> (Version, Next) {
        let (store, env) = (Arc::new(self.store.freeze()), Arc::new(self.env));
        let next = Next {
            store: Store::going_on(&store),
            env: Env::clone(&env),
            before: self.many,
            many: self.many,
            left_out: self.left_out,
        };
        (Version { store, env }, next)
    }
}

#[cfg(test)]
mod tests {
    use super::super::*;
    use super::{Terms, lock};
    use crate::environment::Environment;
    use crate::headers::ImportRead;
    use crate::records::Records;
    use lean_obj::Nat;
    use lean_types::lean::declaration::{
        AxiomVal, ConstantInfoApi as _, OpaqueVal, ReducibilityHints, TheoremVal,
    };
    use lean_types::lean::expr::{BinderInfo, Literal};
    use slean_kernel::EnvLoader as _;

    fn name(i: u64) -> Name {
        Name::num(mk_name(&["Imported"]), Nat::from_u64(i))
    }

    fn c(i: u64) -> Expr {
        Expr::r#const(name(i), List::nil())
    }

    /// The constant `i` of an import: definitions, theorems, opaque constants and axioms in turn. Their terms name other constants, share parts, and have texts and long numbers. One that [`is_odd`] has besides, in its value or in
    /// its type, what a store knows by a number of its table's: metadata or a projection of a field past 2^31.
    fn constant(i: u64) -> LInfo {
        made(i, true)
    }

    /// That, or with `Prop` for its value, if it has one.
    fn made(i: u64, valued: bool) -> LInfo {
        let bound = |i| Expr::bvar(Nat::from_u64(i));
        let body = Expr::app(bound(0), c(i / 2));
        let one = Expr::lam(name(i % 5), c(i + 1), body, BinderInfo::Default);
        let long = Expr::lit(Literal::nat_val(Nat::from_limbs(&[i, i + 1])));
        let text = Expr::lit(Literal::str_val(LString::new(&format!("text {i}"))));
        let mut value = Expr::app(Expr::app(one.clone(), long), Expr::app(one, text));
        let mut ty = Expr::sort(Level::succ(Level::param(name(i % 3))));
        let its = |n: u64| {
            let n = LDataValue::of_nat(Nat::from_u64(n));
            LKVMap::mk(List::from_vec(vec![lean_types::Prod::new(
                mk_name(&["kind"]),
                n,
            )]))
        };
        let odd = match (i % 7, i % 11) {
            // (two constants have the same)
            (0, _) => Some(Expr::mdata(its(i / 14), c(i))),
            (_, 0) => Some(Expr::proj(name(1), Nat::from_u64((1 << 31) + i), c(i))),
            _ => None,
        };
        match (odd, is_odd(i)) {
            (Some(odd), Some(Odd::Value)) => value = Expr::app(value, odd),
            (Some(odd), _) => ty = Expr::forall_e(name(i), odd, ty, BinderInfo::Implicit),
            (None, _) => {}
        }
        if !valued {
            value = Expr::sort(Level::zero());
        }
        let val = LConstantVal::mk(name(i), List::from_vec(vec![name(i % 3)]), ty);
        let all = List::from_vec(vec![name(i)]);
        match i % 4 {
            0 => {
                let hints = ReducibilityHints::abbrev();
                LInfo::defn_info(LDefn::mk(val, value, hints, LSafety::Safe, all))
            }
            1 => LInfo::thm_info(TheoremVal::mk(val, value, all)),
            2 => LInfo::opaque_info(OpaqueVal::mk(val, value, false, all)),
            _ => LInfo::axiom_info(AxiomVal::mk(val, false)),
        }
    }

    #[derive(PartialEq)]
    enum Odd {
        Value,
        Type,
    }

    fn is_odd(i: u64) -> Option<Odd> {
        let is_so = i.is_multiple_of(7) || i.is_multiple_of(11);
        let has_value = i % 4 != 3;
        is_so.then_some(match has_value && i.is_multiple_of(2) {
            true => Odd::Value,
            false => Odd::Type,
        })
    }

    /// An environment that begins with an import of the constants 0 to `many`, as one that slean made: noted, with objects that stay for good.
    fn an_import(many: u64) -> Environment {
        an_import_of((0..many).map(|i| (name(i), constant(i))))
    }

    /// One of the constants `all`, each under a name.
    fn an_import_of(all: impl Iterator<Item = (Name, LInfo)>) -> Environment {
        let all = all.inspect(|(_, c)| c.obj().mark_persistent());
        let map = slean_rt::containers::const_map::imported(all);
        let env = crate::ahead::tests::an_environment(&map, Records::default());
        let read = ImportRead::by(&crate::headers::tests::header(false, &[], &[]));
        crate::environment::note_import(env.object(), Arc::new(read));
        env
    }

    /// Its constants are read once for all from now on.
    fn read_for_all(env: &Environment) -> Arc<Terms> {
        Terms::begin(env.object());
        let import = crate::records::import(env).expect("the import");
        import.terms.get().expect("read for all").clone()
    }

    /// The constant `i` of `env` as a check with the store `known` has it, as Lean's object: found there, or read by itself; and its value, if `value`, else `Prop` in its place. And how many of the two it had to read.
    fn has(known: &mut Known, env: &Environment, i: u64, value: bool) -> (LInfo, usize) {
        let mut local = known.store.as_ref().expect("frozen").local();
        let id = crate::names::name_id(&mut local, &name(i), &mut ());
        let id = id.ok().expect("a name");
        let skip = FxHashSet::default();
        let loader = Loader::new(
            env,
            Constants::Kernels(env),
            false,
            &skip,
            &known.locals_held,
            &known.names,
            &known.kvt,
            &known.memo,
        );
        let mut its = match known.env.get(id) {
            Some(there) => there.info.clone(),
            None => loader.load(id, &mut local).ok().flatten().expect("read"),
        };
        if value && its.value() == Some(ExprId::NONE) {
            set_value(&mut its, loader.value(id, &mut local).expect("read"));
        }
        let (imported, asked) = (loader.imported.take(), loader.asked.take());
        let read = imported.len() + asked.len();
        drop(loader);
        if !value {
            let prop = local.mk_sort(LevelId::ZERO);
            set_value(&mut its, prop);
        }
        let own = OwnKvTable::default();
        let mut enc = Enc::new(&local);
        enc.w.kvs = Some((&known.kvt, &own));
        let its = enc.constant(&its).expect("objects");
        drop(enc);
        drop(local);
        known.keep_loaded(imported, Vec::new(), asked);
        (its, read)
    }

    /// Whether `has` gives what the import has.
    fn is_right(known: &mut Known, env: &Environment, i: u64, value: bool) -> usize {
        let (its, read) = has(known, env, i, value);
        let theirs = made(i, value);
        let mut walk = lean_obj::graph::Walk::new(1 << 20);
        let differ = walk.differ(its.obj(), theirs.obj());
        assert_eq!(differ, None, "the constant {i}, with its value: {value}");
        read
    }

    /// What `known` read goes into its store, as the next check brings it.
    fn next_check(known: &mut Known, env: &Environment) {
        let store = thaw_for(known, env);
        let brought = decode_query(env, &store, known);
        known.store = Some(store.freeze());
        assert!(brought.is_ok());
    }

    /// spec 014 FR118: what one session has read by itself the next one has as it begins, and reads nothing: the same constants, as the import has them, value for value. What a store knows by numbers of its own, metadata and big
    /// fields, each session reads by itself, and it's right there, too, beside what others have read.
    #[test]
    fn a_session_has_what_others_have_read() {
        const MANY: u64 = 160;
        let env = an_import(MANY);
        let imports = || env.imports_identity();
        let terms = read_for_all(&env);
        // (which of them were asked for with their values)
        let value = |i: u64| i.is_multiple_of(3);
        for round in 0..4 {
            let mut known = Known::of(false, imports());
            assert_eq!(known.env.is_empty(), round == 0);
            let mut read = Vec::new();
            for i in 0..MANY {
                read.push(is_right(&mut known, &env, i, value(i)));
                if i % 40 == 39 {
                    next_check(&mut known, &env);
                }
            }
            for (i, read) in (0..MANY).zip(read) {
                // (a constant whose value has it is there as it's stated)
                let left = match is_odd(i) {
                    Some(Odd::Type) => 1 + usize::from(value(i) && i % 4 != 3),
                    Some(Odd::Value) => usize::from(value(i)),
                    None => 0,
                };
                let all = 1 + usize::from(value(i) && i % 4 != 3);
                assert_eq!(
                    read,
                    if round == 0 { all } else { left },
                    "{i}, round {round}"
                );
            }
            // (again, from its own store)
            for i in (0..MANY).step_by(9) {
                assert_eq!(is_right(&mut known, &env, i, value(i)), 0, "{i}");
            }
            drop(known);
            terms.reads_on();
        }
        assert!(lock(&terms.asked).is_empty());
    }

    /// spec 014 FR118, FR105: another map of imported constants, one that Lean code put there, is another import: a session over it gets nothing of what was read for all, and nothing that it reads gets there. What it hands in, whoever's
    /// constants those were, is a name, by which the import's own constant is read.
    #[test]
    fn another_map_has_nothing_of_it() {
        let env = an_import(40);
        let terms = read_for_all(&env);
        // (the same names, each of the constant behind it)
        let others = (0..40).map(|i| (name(i), constant(i + 1)));
        let others = slean_rt::containers::const_map::imported(others);
        let others = crate::ahead::tests::an_environment(&others, Records::default());
        assert!(crate::records::import(&others).is_none());
        let mut theirs = Known::of(false, others.imports_identity());
        assert!(theirs.for_all.is_none() && theirs.env.is_empty());
        // (a constant that isn't what its name says is none, in either way)
        let store = thaw_for(&mut theirs, &others);
        theirs
            .persist
            .push(lean_obj::Shared::new(name(3).into_obj()));
        assert!(decode_query(&others, &store, &mut theirs).is_ok());
        assert!(theirs.env.is_empty());
        // what a session says that it has read, though nobody has it, or it's another one's
        let says = |names: &[u64]| {
            let names = names
                .iter()
                .map(|&i| (lean_obj::Shared::new(name(i).into_obj()), true));
            terms.asks_for(regions_epoch(), names.collect());
            terms.reads_on();
        };
        says(&[1, 1000, 2, 3, 1, 4000]);
        let mut known = Known::of(false, env.imports_identity());
        assert_eq!(known.env.len(), 3);
        for i in 0..40 {
            let read = is_right(&mut known, &env, i, true);
            assert_eq!(read == 0, (1..=3).contains(&i), "{i}");
        }
    }

    /// spec 014 FR118, FR98: a file can say anything. A constant that has another name than the one that it's imported by is none there, for a session as for all, and it doesn't stand under its own name either: there the import
    /// has another one, or none.
    #[test]
    fn a_constant_under_anothers_name_is_read_for_nobody() {
        // (1 is imported as the constant 2, and 5 as one that the import doesn't have)
        let of = |i: u64| match i {
            1 => 2,
            5 => 50,
            i => i,
        };
        let env = an_import_of((0..8).map(|i| (name(i), constant(of(i)))));
        let terms = read_for_all(&env);
        let handed_in = |i: u64| lean_obj::Shared::new(name(i).into_obj());
        let mut first = Known::of(false, env.imports_identity());
        first.persist.extend([1, 5].map(handed_in));
        next_check(&mut first, &env);
        for i in [1, 5, 2, 3, 4, 6, 50] {
            terms.asks_for(regions_epoch(), vec![(handed_in(i), true)]);
            terms.reads_on();
        }
        for mut known in [first, Known::of(false, env.imports_identity())] {
            for i in [1, 5, 50] {
                let mut local = known.store.as_ref().expect("frozen").local();
                let id = crate::names::name_id(&mut local, &name(i), &mut ()).ok();
                assert!(known.env.get(id.expect("a name")).is_none(), "{i}");
            }
            for i in [2, 3, 4, 6] {
                is_right(&mut known, &env, i, true);
            }
        }
    }

    /// spec 014 FR118: modules' files share their terms. Where two constants have one object with metadata in it, that object's number is one of the table's for each of them, so both stay out, whichever is read first. And what they
    /// share besides doesn't keep a third one out.
    #[test]
    fn two_constants_with_one_term_that_has_metadata_stay_out() {
        let kind = LDataValue::of_nat(Nat::from_u64(1));
        let kind = LKVMap::mk(List::from_vec(vec![lean_types::Prod::new(
            mk_name(&["kind"]),
            kind,
        )]));
        let marked = Expr::mdata(kind, c(0));
        let plain = Expr::app(c(1), c(2));
        let its = |i: u64| {
            let of = [&marked, &marked, &plain, &plain][i as usize].clone();
            let val = LConstantVal::mk(name(i), List::nil(), Expr::app(plain.clone(), of));
            (name(i), LInfo::axiom_info(AxiomVal::mk(val, false)))
        };
        let env = an_import_of((0..4).map(its));
        let terms = read_for_all(&env);
        for i in [3, 0, 1, 2] {
            terms.asks_for(
                regions_epoch(),
                vec![(lean_obj::Shared::new(name(i).into_obj()), false)],
            );
        }
        terms.reads_on();
        let mut known = Known::of(false, env.imports_identity());
        for i in 0..4 {
            let (got, read) = has(&mut known, &env, i, false);
            let differ = lean_obj::graph::Walk::new(1 << 12).differ(got.obj(), its(i).1.obj());
            assert_eq!((differ, read), (None, usize::from(i < 2)), "{i}");
        }
    }

    /// spec 014 FR118: sessions on many threads that each read constants by themselves, hand them in and read for all, while others begin: each has every constant as the import has it, at any moment, and once nobody asks for anything
    /// more all of them are there.
    #[test]
    fn sessions_beside_one_another_have_the_same_constants() {
        const MANY: u64 = 240;
        let env = lean_obj::Shared::new(an_import(MANY).into_obj());
        let environment =
            || Environment::of_records(Imports::from_obj(env.get().clone()), Records::default());
        let terms = read_for_all(&environment());
        slean_base::sync::scope(|s| {
            for t in 0..8u64 {
                let (environment, terms) = (&environment, &terms);
                s.spawn(move || {
                    let env = environment();
                    let mut random = slean_base::random::Random::of_case(118, t);
                    for _ in 0..12 {
                        let mut known = Known::of(false, env.imports_identity());
                        for step in 0..30 {
                            let i = random.below(MANY);
                            is_right(&mut known, &env, i, random.below(2) == 0);
                            if step % 10 == 9 {
                                next_check(&mut known, &env);
                            }
                        }
                        drop(known);
                        terms.reads_on();
                    }
                });
            }
        });
        let all = (0..MANY).map(|i| (lean_obj::Shared::new(name(i).into_obj()), true));
        terms.asks_for(regions_epoch(), all.collect());
        terms.reads_on();
        let whole = (0..MANY).filter(|&i| is_odd(i).is_none()).count();
        let next = lock(&terms.next)
            .as_ref()
            .map(|next| (next.env.len(), next.many));
        let stated = (0..MANY).filter(|&i| is_odd(i) == Some(Odd::Value)).count();
        assert!(next.is_some_and(|(n, many)| n == many && (whole..=whole + stated).contains(&n)));
        assert!(lock(&terms.asked).is_empty());
    }

    /// spec 014 FR118, spec 003 FR17: once a region was freed nobody asks the import's map any more. A session that had begun before has what it had, and one that begins then reads each constant by itself.
    #[test]
    fn nothing_is_read_for_all_after_a_region_was_freed() {
        // (in a process of its own: how many were freed is the process's)
        let alone = slean_base::env::SLEAN_INTERNAL_TEST_ALONE;
        if alone.get().is_none() {
            let test =
                "nbe_bridge::import_terms::tests::nothing_is_read_for_all_after_a_region_was_freed";
            let out = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", test, "--nocapture", "--test-threads=1"])
                .env(alone.name, "1")
                .output()
                .unwrap();
            let said = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
            assert!(out.status.success() && said.contains("1 passed"), "{said}");
            return;
        }
        let env = an_import(20);
        let terms = read_for_all(&env);
        let hands_in = |i: u64| {
            let name = lean_obj::Shared::new(name(i).into_obj());
            terms.asks_for(regions_epoch(), vec![(name, true)]);
        };
        hands_in(1);
        terms.reads_on();
        let (store, constants) = terms.newest().expect("one was read");
        hands_in(2);
        regions::count_freed();
        terms.reads_on();
        assert!(terms.newest().is_none() && lock(&terms.asked).is_empty());
        let many = lock(&terms.next).as_ref().map(|next| next.many);
        assert_eq!(many, Some(1), "of a map that may be gone nothing is read");
        // (what others had begun with is theirs)
        let mut its = Known::with(false, store, constants);
        assert_eq!(is_right(&mut its, &env, 1, true), 0);
        let mut new = Known::of(false, env.imports_identity());
        assert!(new.env.is_empty());
        assert_eq!(is_right(&mut new, &env, 1, true), 2);
        drop(new);
        terms.reads_on();
        assert!(terms.newest().is_none());
    }

    /// spec 014 FR118: whoever reads for all and doesn't come to the end, for a panic, leaves the last version, and nobody reads for all after that. Each session has all constants still.
    #[test]
    fn one_who_does_not_come_to_the_end_leaves_the_last_version() {
        let env = an_import(20);
        let terms = read_for_all(&env);
        let hands_in = |i: u64| {
            let name = lean_obj::Shared::new(name(i).into_obj());
            terms.asks_for(regions_epoch(), vec![(name, true)]);
            terms.reads_on();
        };
        hands_in(1);
        let ended = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _its = lock(&terms.next).take();
            let _held = terms.next.lock();
            panic!("in the middle");
        }));
        assert!(ended.is_err());
        hands_in(2);
        assert!(lock(&terms.asked).is_empty());
        let mut known = Known::of(false, env.imports_identity());
        assert_eq!(known.env.len(), 1);
        for i in 0..20 {
            assert_eq!(is_right(&mut known, &env, i, true) == 0, i == 1);
        }
    }

    /// spec 014 FR118, FR15: what a session reads by itself costs no heartbeats, and nor does what it reads for all: a file's count doesn't go by what others have read.
    #[test]
    fn what_a_session_reads_costs_no_heartbeats() {
        let env = an_import(60);
        let terms = read_for_all(&env);
        let all: Vec<Name> = (0..60).filter(|&i| is_odd(i).is_none()).map(name).collect();
        for round in 0..2 {
            let mut known = Known::of(false, env.imports_identity());
            let before = slean_leanobj::abi::heartbeats();
            let mut local = known.store.as_ref().expect("frozen").local();
            let skip = FxHashSet::default();
            let (constants, held, names) =
                (Constants::Kernels(&env), &known.locals_held, &known.names);
            let loader = Loader::new(
                &env,
                constants,
                false,
                &skip,
                held,
                names,
                &known.kvt,
                &known.memo,
            );
            for n in &all {
                let id = crate::names::name_id(&mut local, n, &mut ()).ok();
                let id = id.expect("a name");
                let its = known.env.get(id).map(|e| e.info.clone());
                assert_eq!(its.is_some(), round == 1);
                let its = its
                    .or_else(|| loader.load(id, &mut local).ok().flatten())
                    .expect("read");
                if its.value() == Some(ExprId::NONE) {
                    loader.value(id, &mut local).expect("read");
                }
            }
            assert_eq!(slean_leanobj::abi::heartbeats(), before);
            let (imported, asked) = (loader.imported.take(), loader.asked.take());
            drop(loader);
            drop(local);
            known.keep_loaded(imported, Vec::new(), asked);
            let before = slean_leanobj::abi::heartbeats();
            next_check(&mut known, &env);
            drop(known);
            terms.reads_on();
            assert_eq!(slean_leanobj::abi::heartbeats(), before);
        }
    }
}
