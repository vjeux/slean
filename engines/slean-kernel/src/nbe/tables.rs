//! What a check has found, as Lean's kernel keeps it in its tables: the forms of terms, their types as they were inferred, and the pairs of terms found equal
//! or different (spec 014 FR85). What is in them decides later comparisons, so they have to have what Lean's have, no more and no less.
//!
//! **Where a question is left to the machine they lack what Lean's kernel finds on its way to the answer** ([`super::closed`], FR111). Lean's kernel
//! compares two applications of one definition by their arguments, but no longer once it has reduced one of them in full: so from there on nobody may ask
//! the tables. Whoever does has the check made again, from nothing and by this kernel's own way alone ([`Vk::with_the_rules`]).
//! `proofs/StatesOfAReduction.lean` proves that a check which comes to its end without them, and whose question the machine finds `true`, says what Lean's
//! kernel says. That nobody goes around it is Rust's to see to: what the tables hold is private here, and each function that gives some of it asks first
//! ([`Vk::ask`]).
//!
//! Two kinds of answers aren't among them. The types that a check has found ([`super::value::Memo::checked_ty`]) are Lean's: no comparison checks anything,
//! so the machine leaves none out. And what's said of terms alone is the same whenever it's asked for: their keys, what they evaluate to, a definition's value
//! at some levels.

use super::memomap::MemoMap;
use super::value::V;
use super::{Vk, decline};
use crate::error::R;
use crate::loader::EnvLoader;

/// What was found about a term, at the value that's its key.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Found {
    /// `whnf_core`: its full form, `V::NONE` if not found. For an application of a constant, which has none in Lean's table, that of what it led to
    /// ([`Vk::keep_reduct_form`]).
    whnf_core: V,
    /// `whnf`.
    whnf: V,
    /// Its type as it was inferred: Lean's `m_infer_type[infer_only]`, which only another inference asks (spec 014 FR85).
    ty: V,
}

impl Found {
    pub(super) const NOTHING: Found = Found {
        whnf_core: V::NONE,
        whnf: V::NONE,
        ty: V::NONE,
    };

    /// All of it, for two checks to be held against each other ([`super::both`]): nothing is decided by it.
    pub(super) fn all(&self) -> [V; 3] {
        [self.whnf_core, self.whnf, self.ty]
    }
}

/// The pairs of terms compared, by their keys, the smaller one first.
pub(super) struct Pairs {
    /// Those found equal, which Lean's kernel never forgets in a check (`m_success`).
    equal: MemoMap<(u32, u32), ()>,
    /// Applications of one definition whose arguments were found different (lazy delta), which Lean's kernel never compares again in a check
    /// (`m_failure`).
    different: MemoMap<(u32, u32), ()>,
}

impl Pairs {
    pub(super) fn new() -> Pairs {
        Pairs {
            equal: MemoMap::unbounded(1 << 10),
            different: MemoMap::unbounded(1 << 8),
        }
    }

    /// Forgets them all. `keep`: the size of a normal session's indexes ([`super::Buffers`]).
    pub(super) fn forget(&mut self, keep: usize) {
        self.equal.reset(keep / 2);
        self.different.reset(keep / 4);
    }

    /// The bytes that the two hold.
    pub(super) fn bytes(&self) -> [usize; 2] {
        [self.equal.bytes(), self.different.bytes()]
    }

    /// All of them, for two checks to be held against each other ([`super::both`]): nothing is decided by it.
    pub(super) fn all(&self) -> [Vec<(u32, u32)>; 2] {
        [self.equal.keys().collect(), self.different.keys().collect()]
    }
}

#[inline]
fn pair(a: V, b: V) -> (u32, u32) {
    if a.0 <= b.0 { (a.0, b.0) } else { (b.0, a.0) }
}

/// What a check's tables are beside those of Lean's kernel at the same place.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Tables(Have);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Have {
    /// What Lean's have.
    #[default]
    All,
    /// Less: a question was left, and what Lean's kernel finds on its way to the answer isn't there.
    Less,
    /// Less, and somebody has asked them all the same: what the check says is nothing.
    LessThanAsked,
}

/// What a check ends with that asks its tables after it has left a question: nobody hears of it.
const TOO_LATE: &str = "the tables lack what comes before the answer to the question that's left";

impl<const OVERLAY: bool, const FLAT: bool, L: EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// Whoever reads a table begins with this, and whoever answers with a form or a type ends with it.
    #[inline(always)]
    pub(super) fn ask(&mut self) -> R<()> {
        match self.tables {
            Tables(Have::All) => Ok(()),
            _ => self.again_alone(),
        }
    }

    /// The check ends here, and is made again by this kernel's own way alone ([`Vk::with_the_rules`]).
    #[cold]
    #[inline(never)]
    pub(super) fn again_alone<T>(&mut self) -> R<T> {
        self.tables = Tables(Have::LessThanAsked);
        decline(TOO_LATE)
    }

    /// A question is left: from here on nobody may ask.
    pub(super) fn tables_have_less(&mut self) {
        self.tables = Tables(Have::Less);
    }

    /// Tests: whether they have less than Lean's.
    #[cfg(test)]
    pub(super) fn has_less(&self) -> bool {
        self.tables != Tables(Have::All)
    }

    /// Whether somebody has all the same.
    pub(super) fn tables_were_asked(&self) -> bool {
        self.tables == Tables(Have::LessThanAsked)
    }

    /// The form that Lean's `m_whnf_core` has for the term of the key `k`, `V::NONE` if none.
    #[inline(always)]
    pub(super) fn found_form(&mut self, k: V) -> R<V> {
        self.ask()?;
        Ok(self.memo(k).found.whnf_core)
    }

    /// The form that Lean's `m_whnf` has for it.
    #[inline(always)]
    pub(super) fn found_whnf(&mut self, k: V) -> R<V> {
        self.ask()?;
        Ok(self.memo(k).found.whnf)
    }

    /// The type that Lean's `m_infer_type[infer_only]` has for it.
    #[inline(always)]
    pub(super) fn found_type(&mut self, k: V) -> R<V> {
        self.ask()?;
        Ok(self.memo(k).found.ty)
    }

    #[inline(always)]
    pub(super) fn keep_form(&mut self, k: V, form: V) -> R<()> {
        let kept = self.keep(self.memo(k).found.whnf_core, form)?;
        self.memo_mut(k).found.whnf_core = kept;
        Ok(())
    }

    #[inline(always)]
    pub(super) fn keep_whnf(&mut self, k: V, form: V) -> R<()> {
        let kept = self.keep(self.memo(k).found.whnf, form)?;
        self.memo_mut(k).found.whnf = kept;
        Ok(())
    }

    #[inline(always)]
    pub(super) fn keep_type(&mut self, k: V, ty: V) -> R<()> {
        let kept = self.keep(self.memo(k).found.ty, ty)?;
        self.memo_mut(k).found.ty = kept;
        Ok(())
    }

    /// The answer `new` for a question whose answer Lean's kernel keeps, where the table has `old`. What's there stays, as in Lean's (`insert`).
    ///
    /// A question can be asked again before it's answered, and get another answer then, which is kept first. From there on what is passed again and
    /// what Lean's kernel has kept of it can differ: so the check is made again, and keeps all that Lean's keeps (spec 014 FR109).
    ///
    /// (So this goes by what the table has, and asks. A term can have been asked about before a question was left, and be answered only now.)
    #[inline(always)]
    pub(super) fn keep(&mut self, old: V, new: V) -> R<V> {
        self.ask()?;
        self.kept += 1;
        if old.is_none() || old == new || self.keeps_all() {
            return Ok(if old.is_none() { new } else { old });
        }
        self.keep_another(old, new)
    }

    #[cold]
    #[inline(never)]
    fn keep_another(&mut self, old: V, new: V) -> R<V> {
        if self.key(old)? == self.key(new)? {
            return Ok(old);
        }
        self.with_all_kept()
    }

    /// Keeps `form`, what came of the lambda applied to arguments that `v`, an application of a constant, led to by its unfolding or by its recursor's
    /// step. Lean's kernel keeps it for that lambda's application, which is passed here and asked for by nobody; but `v` leads there each time. So it's
    /// kept for `v`, whose own place is free: Lean has no form for an application of a constant ([`Vk::may_be_kept`]). What's there stays.
    ///
    /// Without it a form that thousands of terms come to was worked out thousands of times, with all that follows from it (spec 014 FR109). It says
    /// nothing that the check didn't know: the steps from `v` ask only for what has its answer by now (`Re` in proofs/StatesOfAReduction.lean).
    #[inline(always)]
    pub(super) fn keep_reduct_form(&mut self, v: V, form: V) {
        let found = &mut self.memo_mut(v).found;
        if found.whnf_core.is_none() {
            found.whnf_core = form;
        }
    }

    /// The form that [`Vk::keep_reduct_form`] has for `v`, if that's an application of a constant: any other term has its own there. (A check that keeps
    /// all has it by Lean's own table.)
    #[inline(always)]
    pub(super) fn reduct_form(&mut self, v: V) -> R<Option<V>> {
        let form = self.found_form(v)?;
        let its = !form.is_none() && self.const_head(v).is_some() && !self.keeps_all();
        Ok(its.then_some(form))
    }

    /// Whether the terms of the keys `kt` and `ks` were found equal: Lean's `succeeded_before` (`quick_is_def_eq`), which answers either way round and in every
    /// mode.
    #[inline(always)]
    pub(super) fn equal_before(&mut self, kt: V, ks: V) -> R<bool> {
        self.ask()?;
        Ok(self.pairs.equal.contains_key(&pair(kt, ks)))
    }

    #[inline(always)]
    pub(super) fn keep_equal(&mut self, kt: V, ks: V) {
        self.pairs.equal.insert(pair(kt, ks), ());
    }

    /// Whether the terms of the keys `kt` and `ks`, applications of one definition, were found to have different arguments: Lean's `failed_before`.
    #[inline(always)]
    pub(super) fn different_before(&mut self, kt: V, ks: V) -> R<bool> {
        self.ask()?;
        Ok(self.pairs.different.contains_key(&pair(kt, ks)))
    }

    #[inline(always)]
    pub(super) fn keep_different(&mut self, kt: V, ks: V) {
        self.pairs.different.insert(pair(kt, ks), ());
    }
}
