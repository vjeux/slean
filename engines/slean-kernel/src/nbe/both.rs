//! spec 014 FR109: a check that passes the lambdas applied to arguments on its way, beside one that keeps all that Lean's kernel keeps.
//!
//! `proofs/StatesOfAReduction.lean` proves that both come to one answer and know the same by then. This is what a check knows, for both ways to be
//! held against each other: `slean-kcheck` does so with each declaration under `SLEAN_DEBUG=recheck`, and `cargo xtask kernel-exports` with stock
//! Lean's `Init` and `Std`.

use super::Vk;
use super::value::V;
use crate::error::R;
use slean_base::hash::table::FxHashSet;

/// What a check knows, by the hashes of terms, for its values' numbers are its own. (An inductive type's check keeps everything anyway.)
#[derive(Debug, Default)]
pub(super) struct Knows {
    /// How many variables it opened.
    locals: usize,
    /// The pairs found equal, and the applications whose arguments were found different.
    pairs: [FxHashSet<(u64, u64)>; 2],
    /// The answers in its tables: which table, the question and the answer.
    kept: FxHashSet<(u8, u64, u64)>,
}

impl Knows {
    /// An error unless this check knows what `all` does, one that kept all that Lean's kernel keeps: each of its answers is one of that one's.
    pub(super) fn is_part_of(&self, all: &Knows) -> Result<(), String> {
        if (self.locals, &self.pairs) != (all.locals, &all.pairs) {
            let of = |k: &Knows| (k.locals, k.pairs[0].len(), k.pairs[1].len());
            return Err(format!(
                "variables, pairs found equal and different: {:?}, and {:?} where all is kept",
                of(self),
                of(all)
            ));
        }
        match self.kept.difference(&all.kept).count() {
            0 => Ok(()),
            n => Err(format!(
                "{n} of {} answers aren't those of a check that keeps all",
                self.kept.len()
            )),
        }
    }
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    pub(super) fn knows(&mut self) -> R<Knows> {
        let mut all = Knows {
            locals: self.lctx.len(),
            ..Knows::default()
        };
        let pairs = [
            self.deq_memo.keys().collect::<Vec<_>>(),
            self.deq_fail.keys().collect(),
        ];
        for (to, from) in all.pairs.iter_mut().zip(pairs) {
            for (a, b) in from {
                let (a, b) = (
                    self.term_hash(V::of_field(a))?,
                    self.term_hash(V::of_field(b))?,
                );
                to.insert((a.min(b), a.max(b)));
            }
        }
        for v in 0..slean_term::number(self.vals.len(), u32::MAX).unwrap_or(0) {
            let v = V::of_field(v);
            let m = self.memo(v);
            for (table, answer) in (0..).zip([m.whnf_core, m.whnf, m.ty]) {
                if !answer.is_none() {
                    let of = self.term_hash(v)?;
                    all.kept.insert((table, of, self.term_hash(answer)?));
                }
            }
        }
        Ok(all)
    }
}

#[cfg(test)]
mod tests {
    use super::super::value::*;
    use super::super::{Limits, Vk};
    use crate::error::{KernelError, Limit, R};
    use slean_term::*;

    /// spec 014 FR109: a check that comes to the limit of nested calls is made again with everything kept, and only that one may refuse. Lean's kernel
    /// has the form of the second term by its table, a few calls deep; the steps to it again are more than are left.
    #[test]
    fn a_check_at_the_limit_of_calls_is_made_again_as_lean_makes_it() {
        const STEPS: u32 = 30;
        let store = Store::new();
        let term = {
            let mut b = store.builder();
            // Each step gives a lambda applied to the rest: `f f … f` with `f := fun x => x`.
            let ty = b.mk_sort(LevelId::ZERO);
            let x = b.mk_bvar(0);
            let id = b.mk_lam(NameId::ANONYMOUS, ty, x, BinderInfo::Default);
            (0..STEPS).fold(id, |f, _| b.mk_app(f, id))
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let depth_of = |all: bool, limit: Option<usize>| {
            let mut w: Vk<'_> = Vk::new(&store, &env);
            w.keeps_all = all;
            w.set_limits(Limits {
                rec_depth: limit,
                ..Limits::default()
            });
            let mut runs = 0;
            let r = w.with_lean_s_depth(&mut |k| {
                runs += 1;
                let v = k.eval(term, EnvId::EMPTY, Sub::ID)?;
                let (head, args) = (k.head(v).0, k.args(v));
                k.whnf_core_at(k_applied(head, &args), false)?;
                // the same again, further down
                k.deep += STEPS;
                let r = k.whnf_core_at(k_applied(head, &args), false);
                k.deep -= STEPS;
                r
            });
            (
                r.map_err(|e| matches!(*e, KernelError::Stopped(Limit::RecDepth))),
                runs,
            )
        };
        let least = (1..1000)
            .find(|&limit| depth_of(true, Some(limit)).0.is_ok())
            .expect("a limit that is enough where all is kept");
        let (r, runs) = depth_of(false, Some(least));
        assert!(r.is_ok() && runs == 2, "{r:?} after {runs} at {least}");
        // one less is too little either way, and with more nothing is made again
        let (r, runs) = depth_of(false, Some(least - 1));
        assert_eq!((r.err(), runs), (Some(true), 2));
        assert_eq!(depth_of(false, None).1, 1);
    }

    /// spec 014 FR109: while a lambda applied to arguments is passed, a comparison and a form that `whnf_core` finds are answers that nobody keeps for
    /// every term: the check is made again, with everything kept. One that a kept answer is found by is no such question.
    #[test]
    fn a_question_whose_answer_is_not_kept_ends_a_run_that_passes_something() {
        let store = Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let (one, two) = (w.mk_nat_small(1), w.mk_nat_small(2));
        assert!(!is_made_again(w.def_eq(one, two)));
        w.passing = true;
        assert!(is_made_again(w.def_eq(one, two)));
        let kept = w.with_kept_answer(|k| k.def_eq(one, two).map(|_| one));
        assert!(!is_made_again(kept) && w.passing);
        let mut runs = 0;
        let r = w.with_lean_s_depth(&mut |k| {
            runs += 1;
            let (one, two) = (k.mk_nat_small(1), k.mk_nat_small(2));
            k.passing = !k.keeps_all;
            k.def_eq(one, two)
        });
        assert_eq!((r.ok(), runs), (Some(false), 2));
    }

    /// spec 014 FR109, FR63: whether `Nat`'s operations are Lean's is asked of the environment, not by the step under way: they're found the same in the
    /// middle of one from a lambda applied to arguments.
    #[test]
    fn the_native_operations_are_the_same_while_something_is_passed() {
        let z = include_bytes!("../../tests/data/bad-prelude/nat-native.ndjson.zst");
        let text = zstd::decode_all(z.as_slice()).expect("decompress the export");
        let ex = slean_olean::ndjson::read_bytes(&text, 1).expect("read the export");
        let env = crate::build_env(&ex.store, &ex.decls).expect("the environment");
        let mut w: Vk<'_> = Vk::new(&ex.store, &env);
        let first = w.builtins().nat_ops;
        assert!(first.count_ones() > 7, "Lean's own prelude: {first:b}");
        w.reset_session();
        w.verified = None;
        w.passing = true;
        assert_eq!((w.builtins().nat_ops, w.passing), (first, true));
    }

    /// spec 014 FR109: what the table has stays, as in Lean's (`insert`), and another answer for a question that has one makes the check be made again. No
    /// term that Lean accepts is known to have two: the proof needs that such a run says nothing.
    #[test]
    fn a_second_answer_for_a_question_ends_the_run() {
        let store = Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let (one, two) = (w.mk_nat_small(1), w.mk_nat_small(2));
        assert_eq!(w.keep(V::NONE, one).ok(), Some(one));
        assert_eq!(w.keep(one, one).ok(), Some(one));
        assert!(is_made_again(w.keep(one, two)));
        assert_eq!(w.kept, 3);
        w.keeps_all = true;
        assert_eq!(w.keep(one, two).ok(), Some(one));
    }

    fn is_made_again<T>(r: R<T>) -> bool {
        matches!(r, Err(e) if matches!(*e, KernelError::Stopped(Limit::RecDepth)))
    }

    fn k_applied(f: V, args: &[V]) -> super::super::whnf::At {
        super::super::whnf::At::Applied(f, args.iter().copied().collect())
    }
}
