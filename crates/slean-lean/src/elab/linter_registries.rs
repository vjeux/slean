//! spec 011 FR32: the linter registries' entries tagged with the module whose initializers
//! registered them. `lintersRef`, `moduleLintersRef` and `statefulLintersRef` are process-wide:
//! a process that imports several closures (the REPL, verify-batch, persistent lake workers) runs
//! each module's `initialize addLinter …` once, and a later file importing another closure would
//! run the earlier closure's linters (perf-daemon's workers failed tests/pkg/stateful_linter). Each
//! entry is tagged with [`initializing_module`] as it is registered (index-aligned tags, kept here
//! and in import images through a participant), and each environment runs the linters of its own
//! imports, in the order a fresh process importing them registers them ([`closure_rank`]).

use crate::env::environment::{closure_rank, initializing_module};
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

/// The indices of the visible entries of a registry of `len` entries tagged `tags` (an entry past
/// the tags is builtin), sorted stably by `rank`; `None` when that is every entry in index order
/// (a process that imported one closure).
fn visible_order(
    tags: &[Option<u64>],
    len: usize,
    rank: impl Fn(Option<u64>) -> Option<usize>,
) -> Option<Vec<usize>> {
    let ranked: Vec<(usize, Option<usize>)> = (0..len)
        .map(|i| (i, rank(tags.get(i).copied().flatten())))
        .collect();
    let in_order =
        ranked.iter().all(|(_, r)| r.is_some()) && ranked.windows(2).all(|w| w[0].1 <= w[1].1);
    if in_order {
        return None;
    }
    let mut kept: Vec<(usize, usize)> = ranked
        .into_iter()
        .filter_map(|(i, r)| r.map(|r| (r, i)))
        .collect();
    kept.sort_by_key(|&(r, i)| (r, i));
    Some(kept.into_iter().map(|(_, i)| i).collect())
}

/// The three registries' tags in an import image's initializers' state (spec 011 FR19): a hit
/// replaces the arrays with the saving process's, and these with their tags. Registered before any
/// import saves or restores (the builtin linters register first, at the binary's initialization).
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

#[cfg(test)]
mod tests {
    use super::visible_order;

    /// spec 011 FR32: an environment runs the linters its imports registered, builtin ones first,
    /// then each module's in the environment's order; another closure's are left out.
    #[test]
    fn each_environment_sees_its_own_imports_linters_in_fresh_order() {
        // Modules 10, 20, 30 registered in that order; the environment imports 30 then 10.
        let tags = [None, Some(10), None, Some(20), Some(30), Some(10)];
        let rank = |t: Option<u64>| match t {
            None => Some(0),
            Some(30) => Some(1),
            Some(10) => Some(2),
            _ => None,
        };
        assert_eq!(visible_order(&tags, 6, rank), Some(vec![0, 2, 4, 1, 5]));
        // An entry past the tags is builtin.
        assert_eq!(visible_order(&tags, 7, rank), Some(vec![0, 2, 6, 4, 1, 5]));
    }

    /// spec 011 FR32: a process that imported one closure keeps the registry as it is.
    #[test]
    fn one_closure_keeps_the_registry_as_registered() {
        let tags = [None, None, Some(10), Some(20)];
        let rank = |t: Option<u64>| match t {
            None => Some(0),
            Some(10) => Some(1),
            Some(20) => Some(2),
            _ => None,
        };
        assert_eq!(visible_order(&tags, 4, rank), None);
    }
}
