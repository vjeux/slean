//! Meta's `isDefEq` caches, `Cache.defEqPerm` and `Cache.defEqTrans` (Lean v4.36.0
//! `src/Lean/Meta/Basic.lean`), from one question to the next (spec 027 FR59).
//!
//! An `isDefEq` empties them when it starts, so what one leaves there only a call of
//! `isExprDefEqAux` of a program's own finds. The answers therefore stay on the engine's side, by the
//! engine's terms, and Meta's cache gets a map with one entry that holds their number, for a pair of
//! terms nobody asks about. The cache is a field of Meta's state like any other: one put back, copied or
//! emptied has the answers that were its own.

use super::*;
use lean_types::Boxed;
use lean_types::lean::data::persistent_hash_map::{
    Node, NodeApi, NodeView, PersistentHashMap, PersistentHashMapApi,
};
use lean_types::lean::meta::basic::{DefEqCacheKey, DefEqCacheKeyApi, State};
use slean_meta_arena::DefEqAnswers;
use std::collections::VecDeque;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

type Cache = PersistentHashMap<DefEqCacheKey, Boxed<bool>>;

/// The caches a question's answers are for, `defEqPerm` and `defEqTrans`, as the fields of
/// `Meta.Cache`.
const FIELDS: [usize; 2] = [
    crate::meta::imports::CACHE_DEF_EQ_PERM,
    crate::meta::imports::CACHE_DEF_EQ_TRANS,
];

/// How many questions' answers are kept: those of the states a program still has at hand, one or two of
/// them in all but a few programs.
const KEPT: usize = 16;

/// The answers the last questions on one arena left, each with its number, the newest last.
#[derive(Default)]
pub(crate) struct Answers(VecDeque<(u64, Rc<DefEqAnswers>)>);

impl Answers {
    fn numbered(&self, n: u64) -> Option<Rc<DefEqAnswers>> {
        let (_, answers) = self.0.iter().rev().find(|(k, _)| *k == n)?;
        Some(answers.clone())
    }

    fn keep(&mut self, answers: DefEqAnswers) -> u64 {
        static LAST: AtomicU64 = AtomicU64::new(0);
        let n = LAST.fetch_add(1, Ordering::Relaxed) + 1;
        self.0.push_back((n, Rc::new(answers)));
        n
    }

    /// An empty table, one that is not needed any more where there is one.
    fn table(&mut self) -> DefEqAnswers {
        if self.0.len() < KEPT {
            return DefEqAnswers::default();
        }
        let oldest = self.0.pop_front().map(|(_, answers)| answers);
        let mut table = oldest.and_then(Rc::into_inner).unwrap_or_default();
        table.clear();
        table
    }
}

/// The numbers of the answers in Meta's caches, `None` for an empty one or one no question of the
/// engine's left.
pub(super) fn numbers(st: &State) -> [Option<u64>; 2] {
    use lean_types::lean::meta::basic::{CacheApi as _, StateApi as _};
    let c = st.cache();
    [c.def_eq_perm(), c.def_eq_trans()].map(number_of)
}

names! {
    N_ANSWERS = "_slean.defEqAnswers";
}

fn number_of(cache: &Cache) -> Option<u64> {
    let NodeView::Collision { ks, .. } = cache.root().view() else {
        return None;
    };
    let [k] = ks.as_slice() else {
        return None;
    };
    match k.lhs().view() {
        ExprView::Const { decl_name, .. } if decl_name == N_ANSWERS.get() => Some(k.config_key()),
        _ => None,
    }
}

/// What Meta's cache holds for the answers numbered `n`.
fn holding(n: Option<u64>) -> Cache {
    use slean_rt::containers::PersistentHashMapExt as _;
    let Some(n) = n else {
        return Cache::empty();
    };
    let e = Expr::r#const(N_ANSWERS.get().clone(), lean_types::List::nil());
    let key = DefEqCacheKey::mk(e.clone(), e, n);
    Cache::mk(Node::collision(
        lean_obj::LArray::from_vec(vec![key]),
        lean_obj::LArray::from_vec(vec![Boxed::new(true)]),
    ))
}

/// The question on `chk` starts with what Meta's caches have (`numbers`).
pub(super) fn begin(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    numbers: [Option<u64>; 2],
) {
    let answers = numbers.map(|n| n.and_then(|n| chk.ctx.imported.borrow().answers.numbered(n)));
    for (cache, before) in chk.ctx.arena.def_eq_caches().into_iter().zip(answers) {
        cache.begin(before);
    }
}

/// The question on `chk` ends: the numbers of what it leaves in Meta's caches, `None` for one it did not
/// change.
pub(super) fn end(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> [Option<Option<u64>>; 2] {
    let answers = &mut chk.ctx.imported.borrow_mut().answers;
    chk.ctx.arena.def_eq_caches().map(|cache| {
        let left = cache.end(|| answers.table())?;
        Some((!left.is_empty()).then(|| answers.keep(left)))
    })
}

/// Writes what a question left ([`end`]) into Meta's caches in `m`.
pub(super) fn write(m: &mut MetaM<'_>, left: [Option<Option<u64>>; 2]) {
    use lean_types::lean::meta::basic::{CacheApi as _, StateApi as _};
    use slean_rt::containers::PersistentHashMapExt as _;
    if left == [None; 2] {
        return;
    }
    let empty = m.with_state(|s| {
        let c = s.cache();
        [c.def_eq_perm(), c.def_eq_trans()].map(|c| c.as_obj().ptr_eq(Cache::empty().as_obj()))
    });
    for ((field, left), empty) in FIELDS.into_iter().zip(left).zip(empty) {
        if let Some(n) = left
            && !(n.is_none() && empty)
        {
            crate::meta::imports::modify_meta_cache_field(m, field, |_: Cache| holding(n));
        }
    }
}
