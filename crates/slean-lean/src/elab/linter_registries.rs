//! spec 011 FR32: the linter registries' entries tagged with the module whose initializers
//! registered them. `lintersRef`, `moduleLintersRef` and `statefulLintersRef` are process-wide:
//! a process that imports several closures (the REPL, verify-batch, persistent lake workers) runs
//! each module's `initialize addLinter …` once, and a later file importing another closure would
//! run the earlier closure's linters (perf-daemon's workers failed tests/pkg/stateful_linter). Each
//! entry is tagged with [`initializing_module`] as it is registered (index-aligned tags, kept here
//! and in import images through a participant), and each environment runs the linters of its own
//! imports, in the order a fresh process importing them registers them ([`closure_rank`]).

use crate::env::environment::{closure_rank, initializing_module, visible_order};
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::environment::LeanEnvironment;
use std::sync::Mutex;

/// One of the three linter registries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Registry {
    /// `lintersRef`: the command linters.
    Linters,
    /// `moduleLintersRef`: the module linters.
    Module,
    /// `statefulLintersRef`: the stateful linters (their states are kept by index).
    Stateful,
}

static LINTER_TAGS: Mutex<Vec<Option<u64>>> = Mutex::new(Vec::new());
static MODULE_LINTER_TAGS: Mutex<Vec<Option<u64>>> = Mutex::new(Vec::new());
static STATEFUL_LINTER_TAGS: Mutex<Vec<Option<u64>>> = Mutex::new(Vec::new());

impl Registry {
    fn cell(self) -> &'static Obj {
        use crate::lean_globals::lean::elab::command as c;
        match self {
            Registry::Linters => c::LINTERS_REF.get(),
            Registry::Module => c::MODULE_LINTERS_REF.get(),
            Registry::Stateful => c::STATEFUL_LINTERS_REF.get(),
        }
    }

    /// The registry's tags, index-aligned with its array.
    fn tags(self) -> &'static Mutex<Vec<Option<u64>>> {
        match self {
            Registry::Linters => &LINTER_TAGS,
            Registry::Module => &MODULE_LINTER_TAGS,
            Registry::Stateful => &STATEFUL_LINTER_TAGS,
        }
    }

    fn array(self) -> LeanRef<LArray<Obj>> {
        LeanRef::<LArray<Obj>>::new(self.cell().clone()).expect("the linters are a reference")
    }

    /// Every entry, the registry's whole array (whatever closure registered it).
    pub fn all<T: Value>(self) -> LArray<T> {
        LArray::from_obj(self.array().get().into_obj())
    }

    /// Appends `l`, tagged with the module whose initializers this thread runs (`None` in the
    /// binary's builtin initialization).
    pub fn push(self, l: Obj) {
        self.push_with(|_| l);
    }

    /// Appends the entry `f` makes from its index, tagged as [`Registry::push`] tags; returns the
    /// index.
    pub fn push_with(self, f: impl FnOnce(usize) -> Obj) -> usize {
        participate();
        let mut tags = self.tags().lock().unwrap_or_else(|e| e.into_inner());
        let r = self.array();
        let ls = r.get();
        let idx = ls.len();
        // Entries added before their tag (none, through this function) count as builtin.
        tags.resize(idx, None);
        tags.push(initializing_module());
        r.set(ls.push(f(idx)));
        idx
    }

    /// The registry's array and, when `env` sees anything but all of it in order, the indices of
    /// the entries it sees, in order.
    fn view(self, env: &LeanEnvironment) -> (LArray<Obj>, Option<Vec<usize>>) {
        let all = self.array().get();
        let tags = self.tags().lock().unwrap_or_else(|e| e.into_inner());
        let order = if tags.iter().all(Option::is_none) {
            None
        } else {
            visible_order(&tags, all.len(), closure_rank(env))
        };
        (all, order)
    }

    /// `env`'s view of the registry: the entries its imports registered, with their indices,
    /// ordered as a fresh process importing them registers them.
    pub fn visible<T: Value>(self, env: &LeanEnvironment) -> Vec<(usize, T)> {
        let (all, order) = self.view(env);
        let order = order.unwrap_or_else(|| (0..all.len()).collect());
        order
            .into_iter()
            .map(|i| (i, T::from_obj(all.get(i).expect("a visible index").clone())))
            .collect()
    }

    /// [`Registry::visible`]'s entries, as the array a fresh process registers.
    pub fn visible_array<T: Value>(self, env: &LeanEnvironment) -> LArray<T> {
        match self.view(env) {
            (all, None) => LArray::from_obj(all.into_obj()),
            (all, Some(order)) => LArray::from_vec(
                order
                    .into_iter()
                    .map(|i| T::from_obj(all.get(i).expect("a visible index").clone()))
                    .collect(),
            ),
        }
    }
}

fn participate() {
    use lean_obj::init_snapshot::{Participant, encode_tags, participate, restore_tags};
    static ONCE: std::sync::Once = std::sync::Once::new();
    fn lock(r: Registry) -> std::sync::MutexGuard<'static, Vec<Option<u64>>> {
        r.tags().lock().unwrap_or_else(|e| e.into_inner())
    }
    ONCE.call_once(|| {
        participate(Participant {
            name: "linter-modules",
            save: || encode_tags(&lock(Registry::Linters)),
            restore: |b| restore_tags(&mut lock(Registry::Linters), b),
        });
        participate(Participant {
            name: "module-linter-modules",
            save: || encode_tags(&lock(Registry::Module)),
            restore: |b| restore_tags(&mut lock(Registry::Module), b),
        });
        participate(Participant {
            name: "stateful-linter-modules",
            save: || encode_tags(&lock(Registry::Stateful)),
            restore: |b| restore_tags(&mut lock(Registry::Stateful), b),
        });
    });
}
