//! The proofs that `grind` reads off its E-graph (`Lean/Meta/Tactic/Grind/Proof.lean`, Lean v4.36.0, Copyright (c) 2024
//! Amazon.com, Inc., Apache 2.0), built from their steps in one question. Who walks the E-graph says which steps a proof has.

use crate::app_builder as build;
use crate::terms::{is_app_of, mk_const};
use crate::typing::get_level;
use crate::{ArenaCtx, Checker, R};
use slean_base::hash::table::FxHashMap;
use slean_base::name;
use slean_term::{ExprId, ExprView, Terms as _, TermsMut as _};
use smallvec::SmallVec;

/// What a step is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    /// A term that was given, by its place.
    Given(u32),
    /// What an earlier step made, by its place.
    Made(u32),
}

/// How a step makes its term.
#[derive(Clone, Debug)]
pub enum Rule {
    /// `mkRefl a heq`
    Refl(Part, bool),
    /// `mkTrans h₁ h₂ heq`
    Trans(Part, Part, bool),
    /// `flipProof h flipped heq`
    Flip(Part, bool, bool),
    /// `mkHEqOfEq h`
    HEqOfEq(Part),
    /// `mkEqOfHEq h (check := false)`
    EqOfHEq(Part),
    /// `mkCongrArg f h`
    CongrArg(Part, Part),
    /// `mkCongrFun h a`
    CongrFun(Part, Part),
    /// `mkCongr h₁ h₂`
    Congr(Part, Part),
    /// `mkEqNDRec motive h₁ h₂`
    NdRec(Part, Part, Part),
    /// The first one applied to the others.
    Apply(Part, SmallVec<[Part; 8]>),
    /// `withDefault <| getLevel type`, as its sort.
    Level(Part),
    /// `implies_congr` at the levels of the first two, applied to the others.
    Implies([Part; 2], [Part; 6]),
}

impl Rule {
    /// `f` on each part.
    fn each(&mut self, mut f: impl FnMut(&mut Part)) {
        match self {
            Rule::Refl(a, _)
            | Rule::Flip(a, ..)
            | Rule::HEqOfEq(a)
            | Rule::EqOfHEq(a)
            | Rule::Level(a) => f(a),
            Rule::Trans(a, b, _)
            | Rule::CongrArg(a, b)
            | Rule::CongrFun(a, b)
            | Rule::Congr(a, b) => [a, b].into_iter().for_each(f),
            Rule::NdRec(a, b, c) => [a, b, c].into_iter().for_each(f),
            Rule::Apply(a, args) => {
                f(a);
                args.iter_mut().for_each(f);
            }
            Rule::Implies(us, args) => us.iter_mut().chain(args).for_each(f),
        }
    }
}

/// A step that isn't made yet.
#[derive(Clone, Debug)]
struct Step {
    rule: Rule,
    /// How many frames of `withIncRecDepth` it is under, from the proof's begin.
    deeper: u32,
    /// Whether a later one uses what it makes. (Each part of a proof is used once.)
    used: bool,
}

/// So many steps wait to be made, at most. A proof has more than 2ⁿ of them where each of `n` terms has the one before twice, and
/// what ends it, a limit or a cancel, is seen as they're made.
const MOST_STEPS: usize = 1 << 12;

/// The steps of a proof, in the order in which Lean's code makes them. They are made when somebody asks for the terms, when there
/// are many, or before code runs that Lean's runs between two of them.
#[derive(Debug, Default)]
pub struct Plan {
    /// The steps that aren't made yet.
    steps: Vec<Step>,
    /// How many were made before these.
    done: u32,
    /// What of theirs nobody has used yet: by which one made it, the place of the term among the given ones.
    left: FxHashMap<u32, u32>,
    /// How many frames of `withIncRecDepth` the plan is under now.
    pub deeper: u32,
}

impl Plan {
    /// Adds the step `rule`.
    pub fn add(&mut self, mut rule: Rule) -> Part {
        let (steps, left, done) = (&mut self.steps, &mut self.left, self.done);
        rule.each(|part| {
            let Part::Made(i) = *part else { return };
            *part = match i.checked_sub(done) {
                Some(i) => {
                    steps[i as usize].used = true;
                    Part::Made(i)
                }
                None => Part::Given(left.remove(&i).expect("a part is used once")),
            };
        });
        let deeper = self.deeper;
        self.steps.push(Step {
            rule,
            deeper,
            used: false,
        });
        // (A doubled proof without a limit has so many after some hours. Its parts would get the numbers of others.)
        let after = done.checked_add(self.steps.len() as u32);
        Part::Made(after.expect("a proof of fewer than 2^32 steps") - 1)
    }

    /// Whether every step is made.
    pub fn is_made(&self) -> bool {
        self.steps.is_empty()
    }

    /// Whether the steps are to be made before there are more ([`MOST_STEPS`]).
    pub fn is_full(&self) -> bool {
        self.steps.len() >= MOST_STEPS
    }

    /// The places of the given terms that the steps name, in order.
    pub fn named(&mut self) -> Vec<u32> {
        let mut named = Vec::new();
        for step in &mut self.steps {
            step.rule.each(|part| {
                if let Part::Given(i) = *part {
                    named.push(i);
                }
            });
        }
        named.sort_unstable();
        named.dedup();
        named
    }

    /// Makes the steps, a given term by its place: what each makes that no other one uses, in their order.
    pub fn make<C: ArenaCtx>(
        &self,
        chk: &mut Checker<'_, C>,
        given: impl Fn(u32) -> ExprId,
    ) -> R<Vec<ExprId>> {
        let here = chk.rec_depth;
        let begin = here.saturating_sub(self.deeper);
        let mut made: Vec<ExprId> = Vec::with_capacity(self.steps.len());
        for step in &self.steps {
            chk.rec_depth = begin.saturating_add(step.deeper);
            let part = |p| match p {
                Part::Given(i) => given(i),
                Part::Made(i) => made[i as usize],
            };
            let r = make(chk, part, &step.rule);
            chk.rec_depth = here;
            made.push(r?);
        }
        let steps = self.steps.iter().zip(made);
        Ok(steps.filter(|(s, _)| !s.used).map(|(_, e)| e).collect())
    }

    /// The steps are made: what [`Plan::make`] has given is among the given terms from the place `first` on.
    pub fn made(&mut self, first: u32) {
        let begin = self.done;
        self.done += self.steps.len() as u32;
        let unused = (begin..).zip(self.steps.drain(..)).filter(|(_, s)| !s.used);
        self.left.extend(unused.map(|(i, _)| i).zip(first..));
    }

    /// The place among the given terms of `part`, where every step is made.
    pub fn place(&self, part: Part) -> u32 {
        match part {
            Part::Given(i) => i,
            Part::Made(i) => self.left[&i],
        }
    }
}

fn make<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    part: impl Fn(Part) -> ExprId,
    rule: &Rule,
) -> R<ExprId> {
    match *rule {
        Rule::Refl(a, true) => build::mk_heq_refl(chk, part(a)),
        Rule::Refl(a, false) => build::mk_eq_refl(chk, part(a)),
        Rule::Trans(h1, h2, true) => build::mk_heq_trans(chk, part(h1), part(h2)),
        Rule::Trans(h1, h2, false) => build::mk_eq_trans(chk, part(h1), part(h2)),
        Rule::Flip(h, flipped, heq) => {
            let mut h = part(h);
            if heq && is_eq_proof(chk, h)? {
                h = build::mk_heq_of_eq(chk, h)?;
            }
            match (flipped, heq) {
                (false, _) => Ok(h),
                (true, true) => build::mk_heq_symm(chk, h),
                (true, false) => build::mk_eq_symm(chk, h),
            }
        }
        Rule::HEqOfEq(h) => build::mk_heq_of_eq(chk, part(h)),
        Rule::EqOfHEq(h) => build::mk_eq_of_heq(chk, part(h), false),
        Rule::CongrArg(f, h) => build::mk_congr_arg(chk, part(f), part(h)),
        Rule::CongrFun(h, a) => build::mk_congr_fun(chk, part(h), part(a)),
        Rule::Congr(h1, h2) => build::mk_congr(chk, part(h1), part(h2)),
        Rule::NdRec(motive, h1, h2) => build::mk_eq_nd_rec(chk, part(motive), part(h1), part(h2)),
        Rule::Apply(f, ref args) => {
            let args: SmallVec<[ExprId; 8]> = args.iter().map(|&a| part(a)).collect();
            Ok(chk.st.mk_apps(part(f), &args))
        }
        Rule::Level(ty) => {
            let u = C::at_default(chk, |chk| get_level(chk, part(ty)))?;
            Ok(chk.st.mk_sort(u))
        }
        Rule::Implies(levels, args) => {
            let us = levels.map(|u| match chk.st.expr_view(part(u)) {
                ExprView::Sort(u) => u,
                _ => unreachable!("a level's step makes a sort"),
            });
            let c = mk_const(chk, name!("implies_congr"), &us);
            Ok(chk.st.mk_apps(c, &args.map(part)))
        }
    }
}

/// `isEqProof h`
fn is_eq_proof<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId) -> R<bool> {
    let ty = build::infer(chk, h)?;
    Ok(is_app_of(chk, ty, name!("Eq")))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR26: a part that a later question's step uses is the term that an earlier one made, by its place among the given
    /// ones, and the steps wait up to a bound.
    #[test]
    fn a_part_made_by_an_earlier_question_is_one_of_the_given_terms() {
        let mut plan = Plan::default();
        let [a, b] = [0, 1].map(|i| plan.add(Rule::Refl(Part::Given(i), false)));
        let c = plan.add(Rule::Trans(a, Part::Given(2), false));
        assert_eq!(plan.named(), [0, 1, 2]);
        // `b` and `c` are what no step used: they get the places 3 and 4.
        plan.made(3);
        assert!(plan.is_made());
        assert_eq!([b, c].map(|part| plan.place(part)), [3, 4]);
        let d = plan.add(Rule::Trans(c, b, false));
        assert_eq!(plan.named(), [3, 4]);
        plan.made(5);
        assert_eq!(plan.place(d), 5);
        for i in 0..MOST_STEPS {
            assert!(!plan.is_full(), "{i} steps wait");
            plan.add(Rule::Refl(Part::Given(0), false));
        }
        assert!(plan.is_full());
    }
}
