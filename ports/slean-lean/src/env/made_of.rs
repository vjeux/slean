//! spec 044 FR18: what an extension's state was made of beside the modules' data, so that a later import of the same modules can have it.
//!
//! Some of Lean's own extensions make more of their entries than a table: the parsers, the macros and the elaborators evaluate what an entry names, and begin with what Lean's own
//! references hold (the builtin tokens, the parsers' aliases), which a program can change. What such a function goes by:
//! 1. the modules' data, which is the same for an import of the same modules, as Lean's own tables find it by their names, and the options
//!    ([`Kept::is_alike`](super::session_base::Kept::is_alike)): the code of what's evaluated is looked up in one of these tables. And the native code that the process has, since a
//!    library that a program loads can have some for a module's declarations;
//! 2. what its references hold ([`Step::Reads`](super::parallel_import::Step::Reads)): **the very objects are compared**;
//! 3. the constants that it evaluates: **each has to have one value for every environment** (`slean_ir::fixed::is_everyones`), which slean-ir works out from all the code that
//!    computing it can run. One that an `initialize` sets hasn't, nor one that reads a reference, a clock or the count of heartbeats, nor a function of a program's, whose closure
//!    holds the environment.
//!
//! **That it does nothing else is seen as it runs:** it's a step ([`slean_base::step`]), which whoever runs a program's code, reads another reference or makes a task spoils: an alias
//! that is a program's function, say. The state of one that was spoiled is this import's alone.
//!
//! Why that's right: `proofs/StatesHandedOn.lean`.

use lean_obj::{LArray, Obj, Shared};
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;
use slean_base::natives::initializers_generation;
use slean_base::step;
use slean_base::sync::OnceLock;
use std::cell::{Cell, RefCell};

/// What a state was made of beside the modules' data. (Nothing by default: a function that goes by the entries alone.)
#[derive(Default)]
pub(crate) struct MadeOf {
    /// References of Lean's own, each with what it held: an object that nobody changes in place, as this holds it, too.
    held: Vec<(Shared<Obj>, Shared<Obj>)>,
    /// The declarations that were evaluated.
    evaluated: Vec<Shared<Name>>,
    /// Which native code there was for them ([`initializers_generation`]).
    natives: u64,
    /// Whether each of these has one value for everyone, once somebody asked: for an import that no other one goes by, nobody does.
    are_everyones: OnceLock<bool>,
}

thread_local! {
    /// The number of the step whose evaluations are listed, 0 for none.
    static LISTS: Cell<u64> = const { Cell::new(0) };
    /// What it has evaluated so far.
    static EVALUATED: RefCell<Vec<Name>> = const { RefCell::new(Vec::new()) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { lists: cell(LISTS), evaluated: stack(EVALUATED) }
}

/// The step that this thread makes evaluates the declaration `n`. Whether that's listed: then it's no part of the step.
pub(crate) fn evaluates(n: &Name) -> bool {
    let now = step::now();
    let lists = now != 0 && LISTS.get() == now;
    if lists {
        EVALUATED.with_borrow_mut(|names| names.push(n.clone()));
    }
    lists
}

/// What the reference `r` holds, as a function finds it that begins with that: with the entries that still wait for their table (spec 017 FR24).
fn held(r: &Obj) -> Shared<Obj> {
    super::keyed_decls_attribute::flush_pending(r);
    let r = lean_obj::monad::LeanRef::<Obj>::new(r.clone());
    Shared::new(r.expect("an IO.Ref").get())
}

/// `f`, an extension's function that begins with what `references` hold, and what it was made of beside the modules' data, if that's all that it goes by.
pub(crate) fn making<R>(references: &[Shared<Obj>], f: impl FnOnce() -> R) -> (R, Option<MadeOf>) {
    let cells = references.iter().map(|r| r.get().addr()).collect();
    let before: Vec<_> = references
        .iter()
        .map(|r| (r.clone(), held(r.get())))
        .collect();
    let natives = initializers_generation();
    let list = slean_base::scoped::replace(&EVALUATED, Vec::new());
    let (r, spoiled) = step::make(|| {
        let _lists = slean_base::scoped::set(&LISTS, step::now());
        step::compared(cells, f)
    });
    let evaluated = list.finish();
    if let Some(why) = spoiled {
        slean_base::logln!("env-loader", "a state for this import alone: {why}");
        return (r, None);
    }
    let made_of = MadeOf {
        held: before,
        evaluated: evaluated.into_iter().map(Shared::new).collect(),
        natives,
        are_everyones: OnceLock::new(),
    };
    // (what it wrote into one of them itself is another start for the next one)
    (r, Some(made_of).filter(MadeOf::holds_the_same))
}

impl MadeOf {
    /// Whether the references hold the very objects that they held then.
    fn holds_the_same(&self) -> bool {
        let same = |(r, had): &(Shared<Obj>, Shared<Obj>)| held(r.get()).get().ptr_eq(had.get());
        self.held.iter().all(same)
    }

    /// Whether an import of the same modules as `env`'s, whose import made the state, would make the same now, where the thread's session is.
    pub(crate) fn is_the_same_now(&self, env: &LeanEnvironment) -> bool {
        let asks = || {
            let names = self.evaluated.iter().map(|n| n.get().clone().into_obj());
            let options = crate::data::data::options::empty();
            are_everyones(env, &options, &LArray::from_iter(names)) != 0
        };
        let are =
            || self.natives == initializers_generation() && *self.are_everyones.get_or_init(asks);
        self.holds_the_same() && (self.evaluated.is_empty() || are())
    }
}

lean_obj::import! {
    /// slean-ir-capi's: whether evaluating each of `names` gives every environment with the modules of `env` the same.
    fn are_everyones(env: &LeanEnvironment, opts: &Options, names: &LArray<Obj>) -> u8 = "slean_ir_are_everyones";
}
