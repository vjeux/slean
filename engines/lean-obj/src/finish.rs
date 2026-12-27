//! spec 044 FR19: what several files see leads to nothing that can still be written. [`Walk::finds`] says so, whatever the
//! objects are: it reads each of them once, however many of the things that it's asked about lead there.
//!
//! Proved of the walk (proofs/WalkOfABase.lean), for any objects, cycles too: a thing in which it finds nothing leads to
//! nothing that's in the way, whatever was read for the things before it; where it finds something there is something, or a
//! cycle; what it says of one thing stays so while it goes on with the next; and it ends.

use crate::graph::{Node, is_global_cell, node};
use crate::obj::{Obj, Value};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_rt::lean::{LeanExternal, LeanPromise, LeanTask};

/// What the walks have read, and where they stop.
pub struct Walk<'p> {
    /// Objects that hold nothing that's in the way, by what the caller knows of them: they aren't entered.
    past: &'p dyn Fn(&Obj) -> bool,
    /// What else is in the way than what [`step`] says, of an object that isn't `past`.
    also: &'p dyn Fn(&Obj) -> Option<&'static str>,
    /// Each object that was entered, or is known to hold nothing that's in the way, by its address.
    seen: FxHashSet<usize>,
    /// The objects whose walk hasn't ended: one reached again before its walk ends closes a cycle (only through a cell or a
    /// lazy value, which a walk doesn't enter; counted as in the way).
    open: FxHashSet<usize>,
    /// Those that lead to something that's in the way, with what.
    found: FxHashMap<usize, &'static str>,
}

/// The objects that the walk goes on to from one that it read ([`step`]).
enum Next<'a> {
    None,
    One(&'a Obj),
    Many(&'a [Obj]),
}

impl<'a> Next<'a> {
    fn iter(&self) -> impl Iterator<Item = &'a Obj> + use<'a> {
        let (one, many): (Option<&'a Obj>, &'a [Obj]) = match *self {
            Next::None => (None, &[]),
            Next::One(o) => (Some(o), &[]),
            Next::Many(m) => (None, m),
        };
        one.into_iter().chain(many.iter())
    }
}

/// What's in the way about the object `o`, if anything, and the objects that the walk goes on to: a constructor's and an array's fields, the
/// arguments that a closure's code receives ([`crate::states::received`]), a computed thunk's value, a finished task's value. In the way are
/// a cell (but for the process's own, of which each session has a copy), an unfinished task, a promise, a thunk that has no value yet, and
/// an external object: a mutex, a channel, `RealizeParts`, which hold what their code changes, and a Rust function that holds more than plain data
/// ([`crate::closure::is_plain_function`]).
///
/// What a thunk will hold goes by whoever asks first, and is everybody's from then on: its code may read a cell of an `initialize` block, of
/// which that one has his own, and hold nothing that says so. (A closure's code may read the same, but each runs it for himself.)
fn step(o: &Obj) -> (Option<&'static str>, Next<'_>) {
    match node(o) {
        Node::Ctor { fields, .. } | Node::Array(fields) => (None, Next::Many(fields)),
        Node::Closure { fun, fixed, .. } => (None, Next::Many(crate::states::received(fun, fixed))),
        Node::Thunk(Some(v)) => (None, Next::One(v)),
        Node::Thunk(None) => (Some("a thunk without a value"), Next::None),
        Node::Ref(_) if is_global_cell(o) => (None, Next::None),
        Node::Ref(_) => (Some("a reference cell"), Next::None),
        Node::Opaque(t) if t == LeanTask as u8 => {
            match crate::containers::LTask::<Obj>::cast_ref(o).try_get() {
                Some(v) => (None, Next::One(v)),
                None => (Some("an unfinished task"), Next::None),
            }
        }
        Node::Opaque(t) if t == LeanPromise as u8 => (Some("a promise"), Next::None),
        Node::Opaque(t) if t == LeanExternal as u8 && !crate::closure::is_plain_function(o) => {
            (Some("an external object"), Next::None)
        }
        _ => (None, Next::None),
    }
}

impl<'p> Walk<'p> {
    /// One that has read nothing yet. It doesn't enter the objects at the addresses `known`.
    pub fn new(
        past: &'p dyn Fn(&Obj) -> bool,
        also: &'p dyn Fn(&Obj) -> Option<&'static str>,
        known: impl IntoIterator<Item = usize>,
    ) -> Walk<'p> {
        Walk {
            past,
            also,
            seen: known.into_iter().collect(),
            open: FxHashSet::default(),
            found: FxHashMap::default(),
        }
    }

    /// Makes room for `n` objects more.
    pub fn expects(&mut self, n: usize) {
        self.seen.reserve(n);
    }

    /// How many objects it has read, with those that it knew.
    pub fn read(&self) -> usize {
        self.seen.len()
    }

    /// What `root` leads to that's in the way ([`step`]), if anything, also through an object that was read for another root. It borrows
    /// what it reads: no reference count moves. `told` gets each thing that's in the way where it's first met, with the path to it.
    pub fn finds(
        &mut self,
        root: &Obj,
        mut told: Option<&mut dyn FnMut(&'static str, &str)>,
    ) -> Option<&'static str> {
        // depth first, each object left once every object it reaches was: what they reach is its
        enum Visit<'a> {
            Enter(&'a Obj, String),
            Leave(&'a Obj),
        }
        let mut todo = vec![Visit::Enter(root, String::new())];
        while let Some(v) = todo.pop() {
            match v {
                Visit::Enter(o, path) => {
                    if o.is_scalar() || (self.past)(o) || !self.seen.insert(o.addr()) {
                        continue;
                    }
                    let (what, next) = step(o);
                    if let Some(what) = (self.also)(o).or(what) {
                        if let Some(told) = &mut told {
                            told(what, &path);
                        }
                        self.found.insert(o.addr(), what);
                        continue;
                    }
                    self.open.insert(o.addr());
                    todo.push(Visit::Leave(o));
                    for (i, n) in next.iter().enumerate() {
                        let at = match told.is_some() {
                            true => format!("{path}/{}.{i}", o.tag().unwrap_or(0)),
                            false => String::new(),
                        };
                        todo.push(Visit::Enter(n, at));
                    }
                }
                Visit::Leave(o) => {
                    self.open.remove(&o.addr());
                    let (_, next) = step(o);
                    let what = next.iter().find_map(|n| {
                        let is_open = || self.open.contains(&n.addr()).then_some("a cycle");
                        self.found.get(&n.addr()).copied().or_else(is_open)
                    });
                    if let Some(what) = what {
                        self.found.insert(o.addr(), what);
                    }
                }
            }
        }
        self.found.get(&root.addr()).copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::closure::Closure;
    use crate::{LArray, LString, LThunk, Shared};

    fn cell(v: Obj) -> Obj {
        // SAFETY: an owned value goes into a new cell, whose one reference comes back.
        unsafe { Obj::from_raw(slean_rt::lean::lean_st_mk_ref(v.into_raw())) }
    }

    fn thunk(run: Closure) -> Obj {
        // SAFETY: a closure of one argument goes into a new thunk, whose one reference comes back.
        unsafe { Obj::from_raw(slean_rt::lean::lean_mk_thunk(run.into_obj().into_raw())) }
    }

    fn finds(o: &Obj) -> Option<&'static str> {
        Walk::new(&|_| false, &|_| None, []).finds(o, None)
    }

    /// spec 044 FR19 (proofs/WalkOfABase.lean): whatever the objects are and in whichever order the walk is asked about them, it finds
    /// something in those that lead to what's in the way, by any path, and in no others; and so it does where it doesn't enter some that lead
    /// to nothing of the kind.
    #[test]
    fn a_walk_finds_what_is_there() {
        let mut random = slean_base::random::Random::new(7);
        let mut upto = |k: usize| random.below(k);
        let (mut free, mut not) = (0, 0);
        for round in 0..400 {
            // (some rounds have none that's in the way, or few)
            let rare = 1 + round % 40;
            let mut all: Vec<(Obj, bool)> = vec![(LString::new("a").into_obj(), false)];
            for _ in 0..60 {
                let mut bad = false;
                let mut held = |upto: &mut dyn FnMut(usize) -> usize| {
                    let (o, is_bad) = &all[upto(all.len())];
                    bad |= is_bad;
                    o.clone()
                };
                let kind = upto(8);
                // (the last four hold one object each)
                let of = if kind < 4 { 1 + upto(3) } else { 1 };
                let holds: Vec<Obj> = (0..of).map(|_| held(&mut upto)).collect();
                let first = holds[0].clone();
                let o = match kind {
                    0 => Obj::new_ctor_from(1, holds, &[]),
                    1 => LArray::from_vec(holds).into_obj(),
                    2 => Closure::from_fn_with(holds, 1, |held, _| held[0].clone()).into_obj(),
                    3 => {
                        let plain = round;
                        let f = move |held: &mut [Obj], _| held[plain % held.len()].clone();
                        Closure::from_fn_with(holds, 1, f).into_obj()
                    }
                    4 => {
                        let t = thunk(Closure::from_fn_with(holds, 1, |held, _| held[0].clone()));
                        LThunk::<Obj>::cast_ref(&t).get();
                        t
                    }
                    5 => LThunk::pure(first).into_obj(),
                    6 => crate::LTask::pure(first).into_obj(),
                    _ => first,
                };
                if upto(rare) > 0 || rare == 1 {
                    all.push((o, bad));
                    continue;
                }
                let kind = upto(3);
                if kind == 0 {
                    all.push((cell(o), true));
                } else if kind == 1 {
                    let nobody_asked = Closure::from_fn_with(vec![o], 1, |held, _| held[0].clone());
                    all.push((thunk(nobody_asked), true));
                } else {
                    let hidden = Shared::new(LString::new("hidden"));
                    let f = move |_| hidden.get().clone().into_obj();
                    all.push((Closure::from_fn(1, f).into_obj(), true));
                }
            }
            let passed: Vec<usize> = all
                .iter()
                .filter(|(_, bad)| !bad && round % 2 == 0)
                .map(|(o, _)| o.addr())
                .step_by(3)
                .collect();
            let past = |o: &Obj| passed.contains(&o.addr());
            let mut walk = Walk::new(&past, &|_| None, []);
            for _ in 0..80 {
                let (o, bad) = &all[upto(all.len())];
                assert_eq!(walk.finds(o, None).is_some(), *bad, "round {round}");
                match bad {
                    true => not += 1,
                    false => free += 1,
                }
            }
        }
        assert!(free > 5_000 && not > 5_000, "{free} and {not}");
    }

    /// spec 044 FR19: what a Rust function holds is no part of the closure that a walk could see. One that holds plain data alone is
    /// passed over, and any other one is in the way.
    #[test]
    fn a_function_that_holds_a_lean_value_is_in_the_way() {
        let (number, text) = (7usize, Shared::new(LString::new("held")));
        let plain = Closure::from_fn(1, move |_| Obj::boxed(number));
        assert_eq!(finds(plain.as_obj()), None);
        let holds = Closure::from_fn(1, move |_| text.get().clone().into_obj());
        assert_eq!(finds(holds.as_obj()), Some("an external object"));
        let said = Closure::over(LString::new("held"), 1, |text, _| text.into_obj());
        assert_eq!(finds(said.as_obj()), None);
        let over_a_cell = Closure::over(cell(Obj::boxed(1)), 1, |c, _| c);
        assert_eq!(finds(over_a_cell.as_obj()), Some("a reference cell"));
    }

    /// spec 044 FR19: what a thunk will hold goes by whoever asks for it first, so one without a value is in the way, whatever its closure holds:
    /// one that nobody has asked for, and one that a thread is computing just then. With its value it's as that is.
    #[test]
    fn a_thunk_without_a_value_is_in_the_way() {
        let (begun, goes_on) = (std::sync::Barrier::new(2), std::sync::Barrier::new(2));
        let (begun, goes_on): (&'static _, &'static _) =
            (Box::leak(Box::new(begun)), Box::leak(Box::new(goes_on)));
        let t = Shared::new(LThunk::<Obj>::from_obj(thunk(Closure::from_fn(1, |_| {
            begun.wait();
            goes_on.wait();
            Obj::boxed(3)
        }))));
        let without = Some("a thunk without a value");
        assert_eq!(finds(t.get().as_obj()), without);
        let asks = t.clone();
        let asker = slean_base::thread::spawn(move || asks.get().get().unbox());
        begun.wait();
        assert_eq!(finds(t.get().as_obj()), without);
        goes_on.wait();
        assert_eq!(asker.join().unwrap(), Some(3));
        assert_eq!(finds(t.get().as_obj()), None);
        let of_a_cell = thunk(Closure::from_fn(1, |_| cell(Obj::boxed(1))));
        LThunk::<Obj>::cast_ref(&of_a_cell).get();
        assert_eq!(finds(&of_a_cell), Some("a reference cell"));
    }

    /// spec 044 FR19: a walk beside a thread that asks for the thunks that it comes by touches nothing that this one frees (it went into the closure of
    /// a thunk that nobody had asked for, and the thread that ran it freed that one meanwhile: the process crashed).
    #[test]
    fn a_walk_beside_one_who_asks_for_thunks() {
        for _ in 0..20 {
            let made = |i: usize| {
                let held = LString::new(&format!("held {i}")).into_obj();
                thunk(Closure::from_fn_with(vec![held], 1, |held, _| {
                    held[0].clone()
                }))
            };
            // (`Shared` marks all of it for several threads)
            let all = Shared::new(LArray::<Obj>::from_vec((0..2000).map(made).collect()));
            let asked = all.clone();
            let asker = slean_base::thread::spawn(move || {
                for t in asked.get().iter() {
                    LThunk::<Obj>::cast_ref(t).get();
                }
            });
            for _ in 0..20 {
                finds(all.get().as_obj());
            }
            asker.join().unwrap();
            assert_eq!(finds(all.get().as_obj()), None);
        }
    }
}
