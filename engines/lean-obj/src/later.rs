//! A `Std.HashMap` that's made when somebody first reads it (spec 017 FR101).
//!
//! It's a map's object, `{ size, buckets }`, whose buckets say nothing at first (`box(0)`, which no map has there), and its size neither where that isn't known yet. Behind them slean keeps what
//! the map is made of ([`Later`]), as it keeps the store of a `grind` goal (spec 016 FR18): that's no part of the object where it's copied, compared or written to a file. Its constructor's
//! number is one that no other object has ([`NUMBER`]). Nobody reads a structure's, so the head alone tells that this may be such a map.
//!
//! **Who makes it:** whoever reads its buckets, and before it reads them.
//! - slean's own code reads a structure by [`Obj::structure`], which makes it, as does everybody who asks how many fields an object has (`slean_rt::object::own_fields`), for a copy or a
//!   file. Only a question about one key may be answered without that ([`Later::find`]).
//! - Lean's code reads the fields itself. slean-lean's `raw_fields` is told where interpreted and just-in-time code reads the second field of such an object. Nobody is told of a first field:
//!   whoever gives Lean's code a map whose size isn't known has made it before ([`made`]). Such maps are in two places: `const2ModIdx` of an environment, which `raw_fields` makes where that
//!   code takes it out of there, and what an extension has made of its imported entries (`env/pack_read.rs`' `build_in_state`).
//! - Native code that nobody here compiled reads objects without telling: before any runs all maps that wait are made ([`make_all`]), and from then on each at once.
//!
//! The object itself never changes but for that: threads share it from the start, so nobody writes into it, and a copy is an ordinary map.

use crate::external::{ManagedClass, ManagedValue};
use crate::threads::{Persistent, Shared};
use crate::{LArray, Nat, Obj, Value};
use slean_base::sync::{Arc, LazyLock, Mutex, MutexGuard, OnceLock};
use slean_rt::lean::{lean_ctor_obj_cptr, lean_inc};
use std::any::Any;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering, fence};

/// What a map is made of: what files say, and nothing of a run's own. The list of the maps that wait is one more reference to it, of which a program that frees the regions of an environment knows nothing
/// (spec 003 FR17): so either it's never freed as long as the process runs, or it says that it can be ([`Later::may_be_freed`]).
pub trait Later: Any + Send + Sync {
    /// Its size and its buckets, as Lean's own would be. Asked once a map; who comes meanwhile waits. No heartbeats are counted for it. (It may not read that map.)
    fn make(&self) -> (usize, LArray<Obj>);

    /// What it has for `key`, the key that it holds and the value, where that can be said without making it: `Some(None)`, there's nothing. `None`: make it. It's asked once the map is
    /// made, too, and gives the same objects then.
    fn find(&self, _key: &Obj) -> Option<Option<(&Obj, &Obj)>> {
        None
    }

    /// Whether it has `key`, where that can be said without making it: what [`Later::find`] says, for which nothing that it finds need be made.
    fn has(&self, key: &Obj) -> Option<bool> {
        self.find(key).map(|found| found.is_some())
    }

    /// An object that has all that the map's entries have, for who looks for something in them; `None` where nobody can say without making it.
    fn made_of(&self) -> Option<&Obj> {
        None
    }

    /// Whether some of it lies where a program can free it, and write over it then (spec 003 FR17): such a map is made before that ([`before_a_free`]).
    fn may_be_freed(&self) -> bool {
        false
    }
}

/// What's kept behind a map's fields.
struct Kept {
    of: Arc<dyn Later>,
    is_made: OnceLock<()>,
    /// Whether [`WAITING`] has the map: from the start until it lets go of it, which is said first.
    is_listed: AtomicBool,
    /// The map stays for good, and is read-only (`slean_rt::given`).
    for_good: bool,
}

/// How many maps there are that aren't made.
static UNMADE: AtomicUsize = AtomicUsize::new(0);

impl Drop for Kept {
    fn drop(&mut self) {
        if self.is_made.get().is_none() {
            UNMADE.fetch_sub(1, Ordering::AcqRel);
        }
    }
}

/// Whether there's any map that isn't made.
pub fn any_waits() -> bool {
    UNMADE.load(Ordering::Acquire) != 0
}

/// (By an `Arc`, since a value that slean keeps is one that can be copied. Nobody copies this one.)
type Behind = Arc<Kept>;

impl ManagedValue for Behind {
    const IS_BEHIND: bool = true;

    /// (What it holds is shared by threads since it was made.)
    fn visit_objs(&self, _: &mut dyn FnMut(&Obj)) {}
}

fn class() -> ManagedClass<Behind> {
    static CLASS: LazyLock<ManagedClass<Behind>> = LazyLock::new(|| {
        let class = ManagedClass::<Behind>::of();
        // (whoever reads it first makes it, of what doesn't change)
        class.is_everyones();
        class
    });
    *CLASS
}

/// The maps that wait.
static WAITING: Mutex<Vec<Shared<Obj>>> = Mutex::new(Vec::new());

fn waiting() -> MutexGuard<'static, Vec<Shared<Obj>>> {
    WAITING.lock().unwrap_or_else(|e| e.into_inner())
}

/// A map that `of` makes when somebody first reads it. `size`: how many entries it has, where that's known by now. One that stays `for_good` is never freed, and nobody writes into it but [`make`] (spec
/// 003 FR33).
pub fn later(size: Option<usize>, of: Arc<dyn Later>, for_good: bool) -> Obj {
    slean_rt::object::set_fields_of(|o| {
        // SAFETY: a live constructor's object, borrowed for the call.
        made(unsafe { crate::ffi::borrow(&o) })
    });
    let is_made = OnceLock::new();
    UNMADE.fetch_add(1, Ordering::AcqRel);
    let kept = Arc::new(Kept {
        of,
        is_made,
        is_listed: AtomicBool::new(true),
        for_good,
    });
    let size = size.unwrap_or(0);
    let map = match for_good {
        true => class().three_for_good(NUMBER, [size, 0], kept),
        false => Obj::new_ctor(
            NUMBER,
            [Obj::boxed(size), Obj::boxed(0), class().wrap(kept)],
            0,
        )
        .finish(),
    };
    // (threads share it from the start: whoever marks it so later stops there, and reads no field that another one is about to write)
    let map = Shared::new(map);
    let_go();
    waiting().push(map.clone());
    // (asked once it's among those that wait: `make_all`, run once there is such code, finds it there, or this finds the code)
    if slean_base::natives::foreign_code() {
        made(map.get());
    }
    map.into_inner()
}

/// Lets go of the maps that wait for nobody any more: a program frees the regions of an environment that nobody has (spec 003 FR17), or another map comes.
pub fn let_go() {
    // (whoever has the only reference to an object is the only one who can take another)
    let waits = |m: &Shared<Obj>| m.get().rc() != -1 && !is_made(m.get());
    let mut all = waiting();
    let (stay, over): (Vec<_>, Vec<_>) = std::mem::take(&mut *all).into_iter().partition(waits);
    *all = stay;
    drop(all);
    let kept = over.iter().filter_map(|m| kept(m.get()));
    kept.for_each(|kept| kept.is_listed.store(false, Ordering::Release));
    // (outside the lock: what they hold can be much)
    drop(over);
}

/// A program is about to free a region (spec 003 FR17), and may write over the file then. What nobody has any more is let go of, and what still waits and may lie there is made, and let go of: whoever has it finds it
/// as it was, and this list reads nothing there later.
pub fn before_a_free() {
    let_go();
    let all = waiting().clone();
    let may_be_freed = |map: &&Shared<Obj>| of(map.get()).is_some_and(|of| of.may_be_freed());
    let its = all.iter().filter(may_be_freed);
    its.for_each(|map| made(map.get()));
    drop(all);
    let_go();
}

/// Whether nobody has `o` any more but whoever asks, and the maps that wait, if it's one of these: nobody is given it by them. (So a table that keeps an object for its address alone knows when to
/// let go of it, spec 014 FR108; and once it has, so do these. With both waiting for the other each import of a process stayed: Dec 30, 2026.)
pub fn is_left(o: &Obj) -> bool {
    let n = o.rc();
    // (Asked in this order: the list says that it lets go of a map before it does. So where two have it and it's said to be listed, one of the two was the list.)
    fence(Ordering::Acquire);
    n == 1
        || n == -1
        || n == -2 && kept(o).is_some_and(|kept| kept.is_listed.load(Ordering::Relaxed))
}

/// The number of such a map's constructor.
pub const NUMBER: u8 = slean_rt::object::MADE_LATER;

/// What's kept behind the fields of `map`, if it's such a map.
#[inline]
fn kept(map: &Obj) -> Option<&Kept> {
    #[cold]
    fn of_one(map: &Obj) -> Option<&Kept> {
        Some(&**class().get(map.ctor()?.field(2))?)
    }
    map.is_exactly(NUMBER, 3, 0).then(|| of_one(map)).flatten()
}

/// What the map is made of. `None` for any other object.
#[inline]
pub fn of(map: &Obj) -> Option<&Arc<dyn Later>> {
    kept(map).map(|kept| &kept.of)
}

/// Whether the map has been made, or is any other object. This doesn't make it.
#[inline]
pub fn is_made(map: &Obj) -> bool {
    kept(map).is_none_or(|kept| kept.is_made.get().is_some())
}

/// How many entries the map will have, if it isn't made yet and says so.
pub fn size_to_be(map: &Obj) -> Option<usize> {
    let waits = map.ctor().filter(|_| !is_made(map))?;
    waits.field(0).unbox().filter(|&n| n != 0)
}

/// Makes the map, if it isn't yet. (Any other object stays as it is.)
#[inline]
pub fn made(map: &Obj) {
    if let Some(kept) = kept(map) {
        make(map, kept);
    }
}

#[cold]
#[inline(never)]
fn make(map: &Obj, kept: &Kept) {
    kept.is_made.get_or_init(|| {
        fill(map, kept);
        UNMADE.fetch_sub(1, Ordering::AcqRel);
    });
}

/// Gives the map, which has neither, its size and its buckets.
fn fill(map: &Obj, kept: &Kept) {
    let heartbeats = slean_rt::alloc::get_num_heartbeats();
    let (size, buckets) = kept.of.make();
    let was = map.ctor().expect("a map").field(0).unbox();
    assert!(
        was == Some(0) || was == Some(size),
        "it has {size} entries, not {was:?}"
    );
    let (size, buckets) = (Nat::small(size).into_obj(), buckets.into_obj());
    // (as the map is: what's never freed holds nothing that threads count references to)
    if Persistent::of(map).is_some() {
        buckets.mark_persistent();
        size.mark_persistent();
    }
    let fields = [size, buckets].map(Shared::new);
    slean_rt::alloc::set_heartbeats(heartbeats);
    if kept.for_good {
        let fields = fields.each_ref().map(|field| Persistent::of(field.get()));
        return class().fill_two(map, fields.map(|field| field.expect("as the map is")));
    }
    // SAFETY: a live constructor's object with three fields (`kept`). Its first one is a small number and its second one `box(0)`, which own nothing, and what they get here is shared by
    // threads already, each with a reference of its own. Once: who comes meanwhile waits for all of this. Nobody else writes them, for threads share the object. And nobody reads them
    // before, but for a size that's there already and stays the same (the module's text), or a thread that marks the map as never freed and finds one or the other.
    unsafe {
        let slots = lean_ctor_obj_cptr(map.as_raw());
        for (i, field) in fields.iter().enumerate() {
            let o = field.get().as_raw();
            lean_inc(o);
            AtomicPtr::from_ptr(slots.add(i)).store(o, Ordering::Release);
        }
    }
}

/// `map`, one that somebody is about to change, as an ordinary map.
pub fn to_change(map: Obj) -> Obj {
    match of(&map) {
        Some(_) => map.copy_ctor().expect("a map"),
        None => map,
    }
}

/// Makes all maps that wait: native code that may read any of them is about to run (`slean_base::natives::before_foreign_code`).
pub fn make_all() {
    let all = waiting().clone();
    all.iter().for_each(|map| made(map.get()));
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;

    /// The maps that wait are one list for all of the process, and each of these tests lets go of some there or makes all: one at a time. (Dec 30, 2026: with others beside it
    /// `a_map_that_nobody_reads_any_more_is_left` was red 6 times of 100: another test's thread had the map in its hands for a moment.)
    fn alone() -> MutexGuard<'static, ()> {
        static ALONE: Mutex<()> = Mutex::new(());
        ALONE.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// A map of one bucket, with `asked` counting who made it. It knows its first key by itself.
    struct One {
        asked: Arc<AtomicUsize>,
        entry: (Shared<Obj>, Shared<Obj>),
    }

    impl One {
        fn new(asked: &Arc<AtomicUsize>) -> Arc<One> {
            let text = |s| Shared::new(crate::LString::new(s).into_obj());
            Arc::new(One {
                asked: asked.clone(),
                entry: (text("key"), text("value")),
            })
        }
    }

    impl Later for One {
        fn make(&self) -> (usize, LArray<Obj>) {
            self.asked.fetch_add(1, Ordering::SeqCst);
            std::thread::sleep(std::time::Duration::from_millis(2));
            let (k, v) = (self.entry.0.get().clone(), self.entry.1.get().clone());
            let list = Obj::new_ctor(1, [k, v, Obj::boxed(0)], 0).finish();
            (1, LArray::from_vec(vec![list]))
        }
        fn find(&self, key: &Obj) -> Option<Option<(&Obj, &Obj)>> {
            let (k, v) = (self.entry.0.get(), self.entry.1.get());
            key.ptr_eq(k).then_some(Some((k, v)))
        }
    }

    /// spec 017 FR101: many threads that read a map have it made once, and each finds both fields, also in a copy that it takes meanwhile, which is an ordinary map; one that stays for good, too.
    #[test]
    fn a_map_is_made_once_whoever_reads_it() {
        let _alone = alone();
        for round in 0..50 {
            let asked = Arc::new(AtomicUsize::new(0));
            let map = later(
                (round % 2 == 0).then_some(1),
                One::new(&asked),
                round % 3 == 0,
            );
            assert!(!is_made(&map) && of(&map).is_some());
            let map = Shared::new(map);
            slean_base::sync::scope(|s| {
                for i in 0..8 {
                    let map = map.clone();
                    s.spawn(move || {
                        let copy = (i % 2 == 0).then(|| map.get().copy_ctor()).flatten();
                        let m = copy.as_ref().unwrap_or(map.get());
                        assert_eq!(copy.is_none(), of(m).is_some());
                        let c = m.structure(2, 0).expect("a structure with two fields");
                        assert_eq!(c.field(0).unbox(), Some(1));
                        assert_eq!(LArray::<Obj>::cast_ref(c.field(1)).len(), 1);
                    });
                }
            });
            assert_eq!(asked.load(Ordering::SeqCst), 1);
            assert!(
                is_made(map.get()) && of(map.get()).is_some(),
                "it answers on"
            );
        }
    }

    /// spec 017 FR101: a map that's to be changed is an ordinary one, and the first one stays as it was. One that's never freed gets fields that aren't either.
    #[test]
    fn a_map_that_s_to_be_changed_is_an_ordinary_one() {
        let _alone = alone();
        let asked = Arc::new(AtomicUsize::new(0));
        let map = later(None, One::new(&asked), false);
        map.mark_persistent();
        let mut other = to_change(map.clone());
        assert!(other.is_exactly(0, 2, 0) && of(&other).is_none() && of(&map).is_some());
        other.make_mut().expect("a map").set(0, Obj::boxed(7));
        let c = map.ctor().expect("a map");
        assert_eq!(c.field(0).unbox(), Some(1));
        assert!(Persistent::of(c.field(1)).is_some());
        assert!(to_change(other).is_exactly(0, 2, 0));
        assert_eq!(asked.load(Ordering::SeqCst), 1);
    }

    /// spec 012 FR45: whether a map has a key is what it finds for it, and one that knows it by itself is asked for no more than that. Neither makes the map.
    #[test]
    fn whether_a_map_has_a_key_is_asked_without_making_it() {
        let _alone = alone();
        struct Has(Arc<One>);
        impl Later for Has {
            fn make(&self) -> (usize, LArray<Obj>) {
                self.0.make()
            }
            fn find(&self, _: &Obj) -> Option<Option<(&Obj, &Obj)>> {
                panic!("what it has for a key is made for it");
            }
            fn has(&self, key: &Obj) -> Option<bool> {
                Some(key.ptr_eq(self.0.entry.0.get()))
            }
        }
        let asked = Arc::new(AtomicUsize::new(0));
        let one = One::new(&asked);
        let (key, value) = (one.entry.0.get().clone(), one.entry.1.get().clone());
        let maps = [
            (later(None, one.clone(), false), None),
            (later(None, Arc::new(Has(one)), false), Some(false)),
        ];
        for (map, no) in maps {
            let its = of(&map).expect("it waits");
            assert_eq!((its.has(&key), its.has(&value)), (Some(true), no));
            assert!(!is_made(&map));
        }
        assert_eq!(asked.load(Ordering::SeqCst), 0);
    }

    /// spec 014 FR108: a map that waits is somebody's until only one who keeps it for its address has it, and the list; with that one it goes. One that was made is no more on the list.
    #[test]
    fn a_map_that_nobody_reads_any_more_is_left() {
        let _alone = alone();
        struct Gone(Arc<AtomicUsize>);
        impl Drop for Gone {
            fn drop(&mut self) {
                self.0.fetch_add(1, Ordering::SeqCst);
            }
        }
        impl Later for Gone {
            fn make(&self) -> (usize, LArray<Obj>) {
                (0, LArray::from_vec(vec![Obj::boxed(0)]))
            }
        }
        let gone = Arc::new(AtomicUsize::new(0));
        for is_read in [false, true] {
            let map = Shared::new(later(None, Arc::new(Gone(gone.clone())), false));
            let kept = map.clone();
            assert!(!is_left(kept.get()), "somebody has it");
            if is_read {
                made(map.get());
                let_go();
                assert!(
                    !is_left(kept.get()),
                    "somebody has it, and the list doesn't"
                );
            }
            drop(map);
            assert!(is_left(kept.get()));
            let_go();
            assert_eq!(
                gone.load(Ordering::SeqCst),
                usize::from(is_read),
                "whoever keeps it has it still"
            );
            drop(kept);
            let_go();
            assert_eq!(gone.load(Ordering::SeqCst), 1 + usize::from(is_read));
        }
        let other = Shared::new(crate::LString::new("any other object").into_obj());
        assert!(is_left(other.get()));
        let more = other.clone();
        assert!(!is_left(other.get()));
        drop(more);
    }

    /// spec 017 FR101, FR72: once all are made, none waits, and those that nobody has any more aren't.
    #[test]
    fn all_that_wait_are_made() {
        let _alone = alone();
        let [gone, had] = [(); 2].map(|()| Arc::new(AtomicUsize::new(0)));
        drop(later(None, One::new(&gone), false));
        let map = later(None, One::new(&had), false);
        make_all();
        assert!(is_made(&map));
        assert_eq!(
            (gone.load(Ordering::SeqCst), had.load(Ordering::SeqCst)),
            (0, 1)
        );
    }
}
