//! How long an array was before it was given away (spec 015 FR127).
//!
//! `(xs.push v, xs.size)`: whoever gives a new entry of a table its number writes it so. Lean's compiler keeps `xs` for the question that comes behind the call, so `push` finds
//! that two hold it, and copies all of it, each time. Here the question comes first, and the array is given away:
//!
//! ```text
//! inc x;                            let n := Array.size ◾ x;
//! let z := Array.push ◾ x v;        let z := Array.push ◾ x v;
//! …                                 …
//! let n := Array.size ◾ x;
//! dec x;
//! …                                 …
//! ```
//!
//! That's done only where the call takes such a thing itself, by the C function that it is: `x` holds an array there, or the old code is wrong at that very call. Elsewhere it may
//! hold a number, of a type that says what it is only behind a `case`. Whether the new code does what the old one does, [`own::taken`](super::own::taken) says.

#![forbid(unsafe_code)]

use super::own::Sigs;
use super::slot::names;
use super::take::{At, at};
use crate::c_fn::CFn;
use crate::code::{FxMap, FxSet};
use crate::name::Name;
use crate::types::{Alt, Arg, Decl, Expr, FnBody, Instr, IrType, Terminal, VarId};

/// The first object that a call of `f` with `ys` is given, if it's a C function's.
fn first(f: &Name, ys: &[Arg], sigs: &Sigs) -> Option<(CFn, VarId)> {
    let sig = sigs(f)?;
    let looked_at = |p: &IrType| !matches!(p, IrType::Erased | IrType::Void);
    let mut given = sig.params.iter().zip(ys).filter(|(p, _)| looked_at(&p.ty));
    match given.next()? {
        (_, Arg::Var(x)) => Some((sig.c_fn?, *x)),
        _ => None,
    }
}

/// Whether `b` counts something once more right before a call that changes such a thing as has a length.
fn counts_for_a_change(b: &FnBody, sigs: &Sigs) -> bool {
    let here = |is: &[Instr]| match is {
        [
            Instr::Inc { x, n: 1, .. },
            Instr::Vdecl(_, _, Expr::Fap(f, ys)),
        ] if ys.contains(&Arg::Var(*x)) => {
            first(f, ys, sigs).is_some_and(|(f, y)| y == *x && f.takes_a_length())
        }
        _ => false,
    };
    b.instrs.windows(2).any(here) || b.inner().any(|b| counts_for_a_change(b, sigs))
}

/// How many instructions and ends name each variable.
type Named = FxMap<VarId, u32>;

fn note(named: &mut Named, x: VarId) {
    *named.entry(x).or_default() += 1;
}

fn note_all(b: &FnBody, named: &mut Named) {
    b.instrs
        .iter()
        .for_each(|i| i.uses(&mut |x| note(named, x)));
    b.term.uses(&mut |x| note(named, x));
    b.inner().for_each(|b| note_all(b, named));
}

struct Asking<'a> {
    sigs: &'a Sigs<'a>,
    /// In the whole function, and in what was gone over by now.
    named: Named,
    before: Named,
    /// Whether the call whose result this variable holds may come behind the questions.
    may: &'a dyn Fn(VarId) -> bool,
    /// The lengths that were asked for early, and the variables whose array was given away on the way here.
    early: FxSet<VarId>,
    given: FxSet<VarId>,
    /// Of each place the variables that hold the lengths, and the one that holds the result of the call.
    places: Vec<(Vec<VarId>, VarId)>,
}

impl Asking<'_> {
    /// How long what `x` holds is: each question for that in this piece goes to `asked`. `None`: it names `x` otherwise, or doesn't let go of it on some way. `f`: who takes it;
    /// `found`: how many name `x` by now.
    fn questions<'b>(
        &self,
        x: VarId,
        f: CFn,
        (instrs, term): At<'b>,
        asked: &mut Vec<&'b Instr>,
        found: &mut u32,
    ) -> Option<()> {
        for (k, i) in instrs.iter().enumerate() {
            match i {
                Instr::Dec { x: y, n: 1, .. } if *y == x => {
                    *found += 1;
                    // (nearly always that was the last that names it)
                    let last = self.named.get(&x) == Some(found);
                    let behind = || names((&instrs[k + 1..], term), x);
                    return (last || !behind()).then_some(());
                }
                Instr::Vdecl(_, _, Expr::Fap(g, ys))
                    if let Some((l, y)) = first(g, ys, self.sigs)
                        && y == x
                        && l.tells_length_for(f) =>
                {
                    *found += 1;
                    asked.push(i);
                }
                i if names((std::slice::from_ref(i), &Terminal::Unreachable), x) => return None,
                _ => {}
            }
        }
        match term {
            Terminal::Unreachable => Some(()),
            Terminal::Case { x: y, alts, .. } if *y != x => {
                let mut on = |a: &'b Alt| self.questions(x, f, at(a.body()), asked, found);
                alts.iter().try_for_each(&mut on)
            }
            _ => None,
        }
    }

    /// The questions, and what holds the result of the call, if this piece begins with a call that's given `x`, and behind it `x` is only asked for its length.
    fn asked<'b>(&self, x: VarId, (instrs, term): At<'b>) -> Option<(Vec<&'b Instr>, VarId)> {
        let (Instr::Vdecl(z, _, Expr::Fap(f, ys)), rest) = instrs.split_first()? else {
            return None;
        };
        let (f, array) = first(f, ys, self.sigs)?;
        let once = ys.iter().filter(|y| **y == Arg::Var(x)).count() == 1;
        if array != x || !once || !f.takes_a_length() || !(self.may)(*z) {
            return None;
        }
        let mut asked = Vec::new();
        // (what came before, the count and the call)
        let mut found = self.before.get(&x).copied().unwrap_or(0) + 2;
        self.questions(x, f, (rest, term), &mut asked, &mut found)?;
        (!asked.is_empty()).then_some((asked, *z))
    }

    fn body(&mut self, b: &FnBody) -> FnBody {
        let mut instrs: Vec<Instr> = Vec::with_capacity(b.instrs.len());
        let mut here = Vec::new();
        for (k, i) in b.instrs.iter().enumerate() {
            match i {
                // (asked for before the call, and given away with it)
                Instr::Vdecl(n, ..) if self.early.contains(n) => {}
                Instr::Dec { x, n: 1, .. } if self.given.contains(x) => {}
                Instr::Inc { x, n: 1, .. }
                    if let Some((asked, z)) = self.asked(*x, (&b.instrs[k + 1..], &b.term)) =>
                {
                    let bound = |i: &&Instr| match i {
                        Instr::Vdecl(n, ..) => Some(*n),
                        _ => None,
                    };
                    let lengths: Vec<VarId> = asked.iter().filter_map(bound).collect();
                    self.early.extend(&lengths);
                    self.places.push((lengths, z));
                    self.given.insert(*x);
                    here.push(*x);
                    instrs.extend(asked.into_iter().cloned());
                }
                Instr::Jdecl(j, ps, jb) => {
                    instrs.push(Instr::Jdecl(*j, ps.clone(), self.body(jb)));
                }
                i => instrs.push(i.clone()),
            }
            i.uses(&mut |x| note(&mut self.before, x));
        }
        b.term.uses(&mut |x| note(&mut self.before, x));
        let mut term = b.term.clone();
        if let Terminal::Case { alts, .. } = &mut term {
            for a in alts {
                *a.body_mut() = self.body(a.body());
            }
        }
        here.iter().for_each(|x| _ = self.given.remove(x));
        FnBody { instrs, term }
    }
}

/// `d` with that; and of each place the variables that hold the lengths, and the one that holds the call's result. `may`: whether that may be done for the call with that result.
pub fn asked(
    d: &Decl,
    sigs: &Sigs,
    may: &dyn Fn(VarId) -> bool,
) -> Option<(Decl, Vec<(Vec<VarId>, VarId)>)> {
    let Decl::Fdecl { body, .. } = d else {
        return None;
    };
    // (nearly every function ends here)
    if !counts_for_a_change(body, sigs) {
        return None;
    }
    let mut named = Named::default();
    note_all(body, &mut named);
    let mut a = Asking {
        sigs,
        named,
        before: Named::default(),
        may,
        early: FxSet::default(),
        given: FxSet::default(),
        places: Vec::new(),
    };
    let new = a.body(body);
    if a.places.is_empty() {
        return None;
    }
    let mut d = d.clone();
    if let Decl::Fdecl { body, .. } = &mut d {
        *body = new;
    }
    Some((d, a.places))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opt::own::{Placed, taken};
    use crate::opt::slot::tests::{call, count, defined, release, ret, sigs};
    use crate::opt::take::asks;

    /// `T.g x_1 x_2 := …; ret x_9`.
    fn function(instrs: &[Instr]) -> Decl {
        defined("T.g", instrs.to_vec(), ret(9))
    }

    fn push(x: VarId) -> Instr {
        call(x, "Array.push", &[0, 1, 2])
    }

    fn size(n: VarId) -> Instr {
        call(n, "Array.size", &[0, 1])
    }

    /// `let x_9 := T.pair x_3 x`.
    fn pair(x: VarId) -> Instr {
        call(9, "T.pair", &[3, x])
    }

    fn made(old: &Decl) -> Option<(Decl, Vec<VarId>)> {
        let (new, places) = asked(old, &sigs, &|_| true)?;
        Some((new, places.into_iter().flat_map(|(ns, _)| ns).collect()))
    }

    fn says(old: &Decl, new: &Decl, early: &[VarId]) -> Result<(), String> {
        let early = early.to_vec();
        let placed = Placed {
            early,
            ..Placed::default()
        };
        taken(old, new, &placed, &sigs).0
    }

    /// spec 015 FR127, spec 048 FR22: the length of an array that a call is given, and that's kept to be asked for it, is asked for before the call: right behind it, behind others, on
    /// one of two ways or on both, more than one, and behind each other.
    #[test]
    fn a_length_is_asked_for_before_the_array_is_given_away() {
        let straight = function(&[count(1), push(3), size(4), release(1), pair(4)]);
        let new = function(&[size(4), push(3), pair(4)]);
        assert_eq!(made(&straight), Some((new.clone(), vec![4])), "{straight}");
        assert_eq!(says(&straight, &new, &[4]), Ok(()));
        let look = [call(5, "T.looks", &[3]), release(5)];
        let far = [&[count(1), push(3)][..], &look, &[size(4), size(6)]].concat();
        let far = function(&[&far[..], &[release(1), pair(4)]].concat());
        let text = function(&[
            count(1),
            call(3, "String.append", &[1, 2]),
            call(4, "String.length", &[1]),
            release(1),
            release(2),
            pair(4),
        ]);
        let next = call(6, "Array.push", &[0, 3, 4]);
        let two = [count(1), push(3), size(4), release(1), count(3), next];
        let last = [call(7, "Array.size", &[0, 3]), release(3)];
        let two = [&two[..], &last, &[call(9, "T.pair", &[6, 7])]].concat();
        for (old, n) in [(far, 2), (text, 1), (function(&two), 2)] {
            let (new, early) = made(&old).expect("a place");
            assert_eq!(
                (says(&old, &new, &early), early.len()),
                (Ok(()), n),
                "{new}"
            );
        }
        // on two ways, only one of which asks
        let way = |instrs: &[Instr]| FnBody {
            instrs: instrs.to_vec(),
            term: ret(9),
        };
        let asked = way(&[size(4), release(1), pair(4)]);
        let mut other = way(&[release(1), call(10, "T.keeps", &[3])]);
        other.term = ret(10);
        let test = call(8, "Nat.decLt", &[2, 2]);
        let start = vec![count(2), test, count(1), push(3), release(2)];
        let old = defined("T.g", start, asks(8, asked, other));
        let (new, early) = made(&old).expect("a place");
        assert_eq!(
            (says(&old, &new, &early), early),
            (Ok(()), vec![4]),
            "{new}"
        );
    }

    /// Each reason to keep the array: it's looked at, counted, kept or returned behind the call, named where two ways meet, or given twice; the length is another array's; or who takes it
    /// isn't known to take arrays. The pass doesn't propose it, and the check refuses it.
    #[test]
    fn an_array_that_is_needed_behind_the_call_is_kept() {
        let look = [call(5, "T.looks", &[1]), release(5)];
        let keeps = call(3, "T.keeps", &[1]);
        let twice = call(3, "T.pair", &[1, 1]);
        let olds = [
            [
                &[count(1), push(3)][..],
                &look,
                &[size(4), release(1), pair(4)],
            ]
            .concat(),
            [
                &[count(1), push(3), size(4)][..],
                &look,
                &[release(1), pair(4)],
            ]
            .concat(),
            vec![
                count(1),
                push(3),
                size(4),
                count(1),
                release(1),
                release(1),
                pair(4),
            ],
            vec![count(1), push(3), size(4), release(4), pair(1)],
            vec![count(1), keeps, size(4), release(1), pair(4)],
            vec![count(1), twice, size(4), release(1), pair(4)],
        ];
        for old in olds {
            let old = function(&old);
            assert_eq!(made(&old), None, "{old}");
            // (as if the pass had said so)
            let Decl::Fdecl { body, .. } = &old else {
                unreachable!()
            };
            let is = |i: &&Instr| **i != count(1) && **i != release(1) && **i != size(4);
            let rest: Vec<Instr> = body.instrs.iter().filter(is).cloned().collect();
            let new = function(&[&[size(4)], &rest[..]].concat());
            assert!(says(&old, &new, &[4]).is_err(), "{new}");
        }
        let kept = vec![count(1), push(3), size(4), release(3), release(4)];
        assert_eq!(made(&defined("T.g", kept, ret(1))), None);
        // where two ways meet
        let there = FnBody {
            instrs: vec![size(4), release(1), pair(4)],
            term: ret(9),
        };
        let test = call(8, "Nat.decLt", &[2, 2]);
        let joined = Instr::Jdecl(7, Vec::new(), there);
        let to = |instrs| FnBody {
            instrs,
            term: Terminal::Jmp(7, Vec::new()),
        };
        let start = vec![count(2), test, count(1), push(3), release(2), joined];
        let old = defined("T.g", start, asks(8, to(Vec::new()), to(Vec::new())));
        assert_eq!(made(&old), None, "{old}");
    }

    /// Each mistake that a pass could make, each for itself: another array's length, one that's asked for behind the call, or of another kind of thing; a length that isn't told of, or
    /// another variable told of; the array counted all the same, or let go of twice; other calls; and a length that nobody asks for any more though the old code reads it.
    #[test]
    fn a_length_that_is_asked_for_wrong_is_refused() {
        let old = function(&[count(1), push(3), size(4), release(1), pair(4)]);
        let right = [size(4), push(3), pair(4)];
        assert_eq!(says(&old, &function(&right), &[4]), Ok(()));
        let other = |n, x| call(n, "Array.size", &[0, x]);
        let wrong: [&[Instr]; 8] = [
            &[other(4, 2), push(3), pair(4)],
            &[push(3), size(4), pair(4)],
            &[push(3), other(4, 3), pair(4)],
            &[call(4, "String.length", &[1]), push(3), pair(4)],
            &[size(4), count(1), push(3), pair(4)],
            &[size(4), push(3), release(1), pair(4)],
            &[size(4), call(3, "T.pair", &[1, 2]), pair(4)],
            &[size(5), push(3), pair(5)],
        ];
        for new in wrong {
            let new = function(new);
            assert!(says(&old, &new, &[4]).is_err(), "{new}");
        }
        for early in [&[][..], &[3], &[9]] {
            assert!(says(&old, &function(&right), early).is_err(), "{early:?}");
        }
        assert!(says(&old, &function(&[push(3), pair(2)]), &[]).is_err());
    }
}
