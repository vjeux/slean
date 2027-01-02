//! `specCacheExt`'s table: which copies of functions the specializer has made, by what each was made for (spec 017 FR101, spec 023 FR130).
//!
//! Lean makes it at the import, of all entries of all modules. Of the 34,000 copies that Lean's own library has, a file that compiles something asks for a few. So the table is made when somebody
//! reads it, and a question about one key is answered without it: by those copies alone whose keys look like that one ([`outline_of`]). What nobody has read of a file is asked of its rows, and no
//! object is made for that (spec 017 FR83).

use lean_obj::later::Later;
use lean_obj::{LArray, Nat, Obj, Persistent, Shared, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::specialize::{CacheEntry, CacheEntryApi as _};
use lean_types::lean::data::s_map::{SMap, SMapApi as _};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use slean_base::buckets::{Buckets, Numbered};
use slean_base::hash::table::FxHashMap;
use slean_base::sync::{Arc, OnceLock};
use slean_leanobj::form::{Objects, Term};
use slean_pages::{ByRow, Hashes};
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::smap::SMapExt as _;
use slean_rt::containers::{HashMapExt as _, Key as _};
use slean_term::form::{Nodes, View};

/// What the table has for a copy that isn't right for each call with its key, in the place of that key: a projection, which none of
/// Lean's keys is.
pub struct Kept {
    /// Lean's key.
    pub key: Expr,
    /// Whether it's the first with this key. That's the one that Lean makes, and the module's file has it by the key.
    pub first: bool,
    /// All that its call says (`of_call` of slean-lean's `copies`).
    pub call: Expr,
    /// All that it is (`whole`, there). None if an error came before it was finished.
    pub copy: Option<Expr>,
}

/// What a projection says by its number: that it's a [`Kept`], the first one or another, or what one is found by.
const OTHER: usize = 0;
const FIRST: usize = 1;
const SOME: usize = 2;
const BY_CALL: usize = 3;
const BY_COPY: usize = 4;

fn mark(idx: usize, e: Expr) -> Expr {
    Expr::proj(Name::anonymous(), Nat::small(idx), e)
}

/// The table has something by this if there's a [`Kept`] with the key.
pub fn some_with(key: &Expr) -> Expr {
    mark(SOME, key.clone())
}

/// A [`Kept`] is found by this for a call with the same key that says the same.
pub fn by_call(key: &Expr, call: &Expr) -> Expr {
    mark(BY_CALL, Expr::app(call.clone(), key.clone()))
}

/// A [`Kept`] is found by this for a call with the same key whose copy would be the same.
pub fn by_copy(key: &Expr, copy: &Expr) -> Expr {
    mark(BY_COPY, Expr::app(copy.clone(), key.clone()))
}

/// What stands for a copy that wasn't finished: `lcErased`, which no copy is.
fn none() -> Expr {
    let name = lean_types::names::of(slean_base::name!("lcErased"));
    Expr::r#const(name, lean_types::List::nil())
}

fn is_none(copy: &Expr) -> bool {
    let is = |n| lean_types::names::is(n, slean_base::name!("lcErased"));
    matches!(copy.view(), ExprView::Const { decl_name, .. } if is(decl_name))
}

impl Kept {
    pub fn to_expr(&self) -> Expr {
        let copy = self.copy.clone().unwrap_or_else(none);
        let both = Expr::app(self.call.clone(), copy);
        let idx = if self.first { FIRST } else { OTHER };
        mark(idx, Expr::app(both, self.key.clone()))
    }

    /// `e` as one of these. None if it's a key of Lean's.
    pub fn of(e: &Expr) -> Option<Self> {
        let ExprView::Proj { idx, r#struct, .. } = e.view() else {
            return None;
        };
        let two = |e: &Expr| match e.view() {
            ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
            _ => unreachable!("a projection that `Kept` didn't make"),
        };
        let (both, key) = two(r#struct);
        let (call, copy) = two(&both);
        Some(Kept {
            key,
            first: idx.to_small() == Some(FIRST),
            call,
            copy: (!is_none(&copy)).then_some(copy),
        })
    }

    /// All that the table has it by.
    pub fn found_by(&self) -> impl Iterator<Item = Expr> {
        let copy = self.copy.as_ref().map(|copy| by_copy(&self.key, copy));
        [some_with(&self.key), by_call(&self.key, &self.call)]
            .into_iter()
            .chain(copy)
    }
}

pub type Cache = SMap<Expr, Name>;

/// `addEntry cache e`: `cache.insert e.key e.declName` (the extension's `addEntryFn`); of a [`Kept`], by all that finds it.
pub fn add_entry(cache: Cache, e: &CacheEntry) -> Cache {
    let name = || e.decl_name().clone();
    match Kept::of(e.key()) {
        None => cache.insert(e.key().clone(), name()),
        Some(kept) => (kept.found_by()).fold(cache, |c, key| c.insert(key, name())),
    }
}

/// An object that a module's file has, and that's never freed, or one of this process's own.
enum Held<T: Value> {
    ForGood(Persistent<T>),
    Ours(Shared<T>),
}

impl<T: Value> Held<T> {
    fn of(its: &T) -> Held<T> {
        let ours = || Held::Ours(Shared::new(its.clone()));
        Persistent::of(its).map_or_else(ours, Held::ForGood)
    }

    fn get(&self) -> &T {
        match self {
            Held::ForGood(its) => its.get(),
            Held::Ours(its) => its.get(),
        }
    }

    /// One more reference to it, for which it isn't read.
    fn to_obj(&self) -> Obj {
        match self {
            Held::ForGood(its) => its.to_owned().into_obj(),
            Held::Ours(its) => its.get().clone().into_obj(),
        }
    }
}

/// A copy, by one key that it's found by.
struct Copied {
    key: Held<Expr>,
    name: Held<Name>,
}

impl Copied {
    /// The copy `name` of an entry with the key `key`, by all that finds it. Only a projection is read for that.
    fn all(key: Held<Expr>, name: Held<Name>, is_projection: bool) -> Vec<Copied> {
        match is_projection.then(|| Kept::of(key.get())).flatten() {
            None => vec![Copied { key, name }],
            Some(kept) => {
                let by = |key| {
                    let (key, name) = (Held::of(&key), Held::of(name.get()));
                    Copied { key, name }
                };
                kept.found_by().map(by).collect()
            }
        }
    }

    /// `Expr.hash` of its key.
    fn hash(&self, hashes: &mut Hashes) -> u32 {
        let key = self.key.get();
        // (an expression's has 32 bits)
        let of_an_object = || key.key_hash() as u32;
        hashes.expr(key.as_obj()).unwrap_or_else(of_an_object)
    }

    /// Whether its key is `other`'s, as `Expr.eqv` says.
    fn has_key_of(&self, other: &Copied) -> bool {
        let [a, b] = [self, other].map(|its| its.key.get());
        let by_rows = || slean_pages::same(a.as_obj(), b.as_obj());
        a.as_obj().ptr_eq(b.as_obj()) || by_rows().unwrap_or_else(|| a.key_eq(b))
    }
}

/// What's seen of a key without going through it: how many functions, definitions and applications are around the constant that it has in the end, and which one that is. Keys that are the same have
/// the same, as no binder's name or info is in it.
fn outline<N: Nodes>(
    terms: &N,
    mut key: N::Expr,
    hash: impl FnOnce(N::Name) -> u64,
) -> Result<u64, N::Unread> {
    use slean_base::hash::mix_hash;
    let mut seen = 0;
    loop {
        let (kind, inside) = match terms.node(key)? {
            View::Lam(_, _, body, _) => (1, body),
            View::Pi(_, _, body, _) => (2, body),
            View::Let(_, _, _, body, _) => (3, body),
            View::App(function, _) => (4, function),
            View::MData(_, e) => (5, e),
            View::Proj(_, _, e) => (6, e),
            View::Const(name, _) => return Ok(mix_hash(seen, hash(name))),
            _ => return Ok(seen),
        };
        (seen, key) = (mix_hash(seen, kind), inside);
    }
}

/// The [`outline`] of `key`, by its rows or as the object that it is.
fn outline_of(key: &Expr, hashes: &mut Hashes) -> u64 {
    let mut by_rows = || {
        let (rows, e) = ByRow::of(key.as_obj().addr())?;
        let mut is_known = true;
        let seen = outline(&rows, e, |n| {
            let hash = hashes.name_at(n.at());
            is_known = hash.is_some();
            hash.unwrap_or_default()
        });
        // (whoever reads what can't be read is told so)
        seen.ok().filter(|_| is_known)
    };
    by_rows().unwrap_or_else(|| {
        let mut none = slean_leanobj::form::Kept::default();
        let Ok(seen) = outline(&Objects::new(&mut none), Term(key), |n: &Name| n.key_hash());
        seen
    })
}

/// How whoever has the files finds a module's entries.
pub struct Files {
    /// Whether a program can free some of them ([`Later::may_be_freed`]).
    pub may_be_freed: bool,
    /// Of each of a module's entries, read in its file, the key and the copy's name, and whether the key is a projection. `None`: they're there as objects, or `there` makes them.
    pub in_file: fn(&LArray<Obj>) -> Option<Vec<(Persistent<Expr>, Persistent<Name>, bool)>>,
    /// Makes the entries of these modules, where they aren't there yet.
    pub there: fn(&[&LArray<Obj>]),
}

/// Those copies of an import whose keys have one [`outline`], by their numbers; and the hashes of their keys, once somebody asks for one of them.
#[derive(Default)]
struct Alike {
    its: Vec<u32>,
    hashes: OnceLock<Box<[u32]>>,
}

/// The copies that the modules of an import have.
struct Imported {
    entries: Shared<LArray<LArray<Obj>>>,
    files: Files,
    /// All of them, in the order in which `addEntry` gets them: of two with one key the table has the later one.
    all: OnceLock<Vec<Copied>>,
    alike: OnceLock<FxHashMap<u64, Alike>>,
    /// [`Imported::leans`].
    leans: OnceLock<Shared<Obj>>,
}

/// The extension's state after an import of modules with these entries: `(mkStateFromImportedEntries addEntry {} entries).switch`.
pub fn state(entries: LArray<LArray<Obj>>, files: Files) -> Cache {
    let its = Arc::new(Imported {
        entries: Shared::new(entries),
        files,
        all: Default::default(),
        alike: Default::default(),
        leans: Default::default(),
    });
    Cache::over(lean_obj::later::later(None, its, false))
}

/// Runs `f`, for which nobody counts heartbeats: when it runs goes by who asks first.
fn uncounted<T>(f: impl FnOnce() -> T) -> T {
    let heartbeats = slean_rt::alloc::get_num_heartbeats();
    let made = f();
    slean_rt::alloc::set_heartbeats(heartbeats);
    made
}

/// `f` of each of `all`, on all threads; each has a [`Hashes`] of its own.
fn each<T: Sync, R: Send>(all: &[T], f: impl Fn(&T, &mut Hashes) -> R + Sync) -> Vec<R> {
    const AT_ONCE: usize = 64;
    let some = |hashes: &mut Hashes, i: usize| {
        let its = all[i * AT_ONCE..].iter().take(AT_ONCE);
        its.map(|one| f(one, hashes)).collect::<Vec<R>>()
    };
    let n = all.len().div_ceil(AT_ONCE);
    let made = slean_base::desks::each_with(n, Hashes::default, some);
    made.into_iter().flatten().collect()
}

impl Imported {
    fn all(&self) -> &[Copied] {
        self.all.get_or_init(|| {
            let entries = self.entries.get().iter();
            let some = entries.filter(|its| !its.stays_empty());
            let some: Vec<_> = some.map(Held::of).collect();
            let in_files = slean_base::desks::each(some.len(), |i| {
                let its = (self.files.in_file)(some[i].get())?.into_iter();
                let its = its.flat_map(|(key, name, is_projection)| {
                    Copied::all(Held::ForGood(key), Held::ForGood(name), is_projection)
                });
                Some(its.collect::<Vec<_>>())
            });
            let others = some.iter().zip(&in_files).filter(|(_, its)| its.is_none());
            (self.files.there)(&others.map(|(its, _)| its.get()).collect::<Vec<_>>());
            let there = |e: &Obj| {
                let e = CacheEntry::cast_ref(e);
                let is_projection = matches!(e.key().view(), ExprView::Proj { .. });
                Copied::all(Held::of(e.key()), Held::of(e.decl_name()), is_projection)
            };
            let others = slean_base::desks::each(some.len(), |i| {
                let its = in_files[i].is_none().then(|| some[i].get().iter());
                let its = its.into_iter().flatten().flat_map(there);
                its.collect::<Vec<_>>()
            });
            let all = in_files.into_iter().zip(others);
            let all = all.flat_map(|(its, others)| its.unwrap_or(others));
            all.collect()
        })
    }

    fn alike(&self) -> &FxHashMap<u64, Alike> {
        self.alike.get_or_init(|| {
            let seen = each(self.all(), |its, hashes| outline_of(its.key.get(), hashes));
            let mut alike = FxHashMap::<u64, Alike>::default();
            for (at, seen) in (0..).zip(seen) {
                alike.entry(seen).or_default().its.push(at);
            }
            alike
        })
    }

    /// The copy that the table has by `key`: the last one with that key. `None`: there are two keys that look like this one and have its hash, and how many heartbeats the search counts is the table's to
    /// say, in which the other one may come first.
    fn copy(&self, key: &Expr) -> Option<Option<&Copied>> {
        let found = uncounted(|| {
            let all = self.all();
            let Alike { its, hashes } =
                self.alike().get(&outline_of(key, &mut Hashes::default()))?;
            let of_each = || each(its, |at, hashes| all[*at as usize].hash(hashes)).into();
            let (hashes, hash) = (hashes.get_or_init(of_each), key.key_hash() as u32);
            let its = its.iter().zip(hashes).filter(|(_, its)| **its == hash);
            let its: Vec<_> = its.map(|(at, _)| &all[*at as usize]).collect();
            let (last, others) = its.split_last()?;
            let have_one = others.iter().all(|other| other.has_key_of(last));
            Some(have_one.then_some(*last))
        });
        match found {
            None => Some(None),
            // (As the objects that they are: so many heartbeats are counted for that as by Lean's own search, which reads no key with another hash.)
            Some(Some(its)) => Some(its.key.get().key_eq(key).then_some(its)),
            Some(None) => None,
        }
    }

    /// All of them in a table, as Lean's `insert` makes it, one after the other: its size and its buckets.
    fn table(&self) -> (usize, LArray<Obj>) {
        use std::collections::hash_map::Entry;
        let all = self.all();
        let hashes = each(all, |its, hashes| its.hash(hashes));
        // (The first one with each hash, and whether another one's key is the same as that one's, as it nearly always is: that takes longer than all else, and all threads do it.)
        let mut firsts = FxHashMap::<u32, usize>::default();
        let first = |(at, hash): (usize, &u32)| match firsts.entry(*hash) {
            Entry::Occupied(first) => (at, *first.get()),
            Entry::Vacant(none) => (at, *none.insert(at)),
        };
        let firsts: Vec<_> = hashes.iter().enumerate().map(first).collect();
        let is_as_first = |(at, first): &(usize, usize), _: &mut Hashes| {
            at == first || all[*first].has_key_of(&all[*at])
        };
        let is_as_first = each(&firsts, is_as_first);
        let is_same = |a: usize, b: usize| match firsts[a].1 == firsts[b].1 {
            true if is_as_first[a] || is_as_first[b] => is_as_first[a] == is_as_first[b],
            _ => all[a].has_key_of(&all[b]),
        };
        let (mut table, mut its) = (Numbered::default(), Vec::<usize>::new());
        for (copy, hash) in hashes.iter().enumerate() {
            let hash = Buckets::short((*hash).into());
            // (`insert`: the last one with a key stays, and its key)
            match table.find(hash, |at| is_same(its[at as usize], copy)) {
                Some(at) => its[at as usize] = copy,
                None => {
                    table.add(hash);
                    its.push(copy);
                }
            }
        }
        let bucket = |of: Vec<u32>| {
            let cells = of.into_iter().rev().map(|at| &all[its[at as usize]]);
            cells.fold(Obj::boxed(0), |tail, copy| {
                let (key, name) = (copy.key.to_obj(), copy.name.to_obj());
                Obj::new_ctor(1, [key, name, tail], 0).finish()
            })
        };
        let buckets: Vec<Vec<u32>> = table.buckets().map(Iterator::collect).collect();
        let buckets = buckets.into_iter().map(bucket).collect();
        (table.len(), LArray::from_vec(buckets))
    }

    /// `SLEAN_DEBUG=recheck`: the map that Lean makes, by [`add_entry`] alone.
    fn leans(&self) -> &Obj {
        let made = self.leans.get_or_init(|| {
            let entries = self.entries.get();
            (self.files.there)(&entries.iter().collect::<Vec<_>>());
            let all = entries.iter().flat_map(|its| its.iter());
            let add = |cache, e: &Obj| add_entry(cache, CacheEntry::cast_ref(e));
            Shared::new(all.fold(Cache::empty(), add).map1().as_obj().clone())
        });
        made.get()
    }

    /// Ends the process where Lean's map has something else by `key` than `found`.
    fn recheck(&self, key: &Expr, found: Option<(&Obj, &Obj)>) {
        let leans = HashMap::<Expr, Name>::cast_ref(self.leans());
        let leans = leans.get_key(key).zip(leans.get(key));
        let same = |a: &Obj, b: &Obj| lean_obj::graph::Walk::new(usize::MAX).same(a, b);
        let is_leans = match (found, leans) {
            (Some((key, name)), Some((k, n))) => same(key, k.as_obj()) && same(name, n.as_obj()),
            (found, leans) => found.is_none() && leans.is_none(),
        };
        assert!(
            is_leans,
            "slean recheck (spec 017 FR101): a copy of a function"
        );
    }
}

impl Later for Imported {
    fn make(&self) -> (usize, LArray<Obj>) {
        let (size, buckets) = self.table();
        if slean_base::rechecking() {
            let leans = (raw::size(self.leans()), raw::bucket_array(self.leans()));
            let mut walk = lean_obj::graph::Walk::new(usize::MAX);
            let differ = walk.differ(buckets.as_obj(), leans.1.as_obj());
            assert_eq!(
                (size, differ),
                (leans.0, None),
                "slean recheck (spec 017 FR101)"
            );
        }
        (size, buckets)
    }

    fn find(&self, key: &Obj) -> Option<Option<(&Obj, &Obj)>> {
        let key = Expr::cast_ref(key);
        let found = self.copy(key)?;
        let found = found.map(|its| (its.key.get().as_obj(), its.name.get().as_obj()));
        if slean_base::rechecking() {
            uncounted(|| self.recheck(key, found));
        }
        Some(found)
    }

    fn made_of(&self) -> Option<&Obj> {
        Some(self.entries.get().as_obj())
    }

    fn may_be_freed(&self) -> bool {
        self.files.may_be_freed
    }
}
