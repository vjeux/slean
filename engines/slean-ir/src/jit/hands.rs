//! spec 015 FR130: an object's fields that go over to the function where it releases the object. Lean's compiler takes an object apart by
//! reading its fields, counting each that it needs, and then releasing the object:
//!
//! ```text
//! let f := proj[0] x;
//! inc f;
//! let g := proj[1] x;
//! inc g;
//! dec x;
//! ```
//!
//! If nobody else holds `x`, its release takes each of these counts back at once: the object has held its fields until then, and now the
//! function does. So whether anybody else holds it is asked before the counts, not behind them: `f` and `g` only change hands then, the
//! fields that weren't counted are released, and the cell is free. `proofs/ir-ownership/Own/Hands.lean` proves that this comes to the same in
//! a function that the check of ownership says yes to (`Own.hands_ok`), and it's done in no other.

#![forbid(unsafe_code)]

use super::{InstBuilder as _, IntCC, NOTRAP, Translator, ir, name_of, types};
use crate::abi::Runtime::lean_free_object;
use crate::code::{FxMap, FxSet};
use crate::types::{Expr, Instr, VarId};

/// A field that's counted before its object's release: which one, by which variable, and the count (`Own.Taking`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Taking<F> {
    pub field: u32,
    pub f: F,
    pub n: u32,
    pub check: bool,
}

/// One reference less of each field, by its first count: that one is the object's own (`Own.oneLess`).
fn one_less<F: Copy>(takes: &[Taking<F>]) -> Vec<Taking<F>> {
    let mut seen: FxSet<u32> = FxSet::default();
    let less = |t: &Taking<F>| Taking {
        n: t.n - u32::from(seen.insert(t.field)),
        ..*t
    };
    takes.iter().map(less).filter(|t| t.n > 0).collect()
}

/// A run of instructions that only count, or read a field, and what some of these counts have of the release of an object right behind it.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Hands {
    /// Where the run ends. That's the release, if any count goes with one.
    end: usize,
    /// Where the counts are that go with it.
    counts: Vec<usize>,
    takes: Vec<Taking<VarId>>,
}

impl Hands {
    /// Whether the instruction at `k` is behind the run.
    pub fn is_over(&self, k: usize) -> bool {
        k >= self.end
    }

    /// Whether the count at `k` goes with the release.
    pub fn has(&self, k: usize) -> bool {
        self.counts.binary_search(&k).is_ok()
    }

    /// Whether the instruction at `k` is the release that counts go with.
    pub fn is_release(&self, k: usize) -> bool {
        k == self.end && !self.takes.is_empty()
    }

    /// This, or the same run with no count that goes with its release, if there's one and it isn't `right`.
    fn if_right(self, right: impl FnOnce() -> bool) -> Hands {
        match self.takes.is_empty() || right() {
            true => self,
            false => Hands {
                end: self.end,
                ..Hands::default()
            },
        }
    }
}

/// What `i` binds, and what it reads, where it does nothing else than read a field (`Own.readOf`).
fn read_of(i: &Instr) -> Option<(VarId, &Expr)> {
    match i {
        Instr::Vdecl(f, _, e @ (Expr::Proj(..) | Expr::UProj(..) | Expr::SProj(..))) => {
            Some((*f, e))
        }
        _ => None,
    }
}

/// The run of counts and reads of fields that has the count at `from` in `is`, and what its counts from there on have of the release of an object
/// behind it. A count goes with that which is of a field of the object, read in this run: so nobody can have written into the object since
/// (`Own.stretch`, which also asks that no read there binds the object's variable or a counted one anew: a function binds each once,
/// [`crate::types::Decl::binds_once`], or isn't lowered). `known`: how many object fields an object has whose constructor is known and that's
/// released here; `counts`: whether a variable is counted by code of its own.
fn find(
    is: &[Instr],
    from: usize,
    known: &dyn Fn(VarId) -> Option<u32>,
    counts: &dyn Fn(VarId) -> bool,
) -> Hands {
    let goes_by = |i: &&Instr| matches!(i, Instr::Inc { .. }) || read_of(i).is_some();
    let end = from + is[from..].iter().take_while(goes_by).count();
    let none = Hands {
        end,
        ..Hands::default()
    };
    let Some(&Instr::Dec { x, n: 1, .. }) = is.get(end) else {
        return none;
    };
    let Some(objs) = known(x) else {
        return none;
    };
    let before = is[..from].iter().rev().take_while(|i| read_of(i).is_some());
    let first = from - before.count();
    let mut hands = none;
    // (of the object's fields, by the variable that each was read into)
    let mut read: FxMap<VarId, u32> = FxMap::default();
    for (k, i) in is.iter().enumerate().take(end).skip(first) {
        match *i {
            Instr::Vdecl(f, _, Expr::Proj(field, of)) if of == x && field < objs => {
                read.insert(f, field);
            }
            Instr::Inc { x: f, n, check, .. } if n > 0 && counts(f) => {
                if let Some(&field) = read.get(&f) {
                    hands.counts.push(k);
                    hands.takes.push(Taking { field, f, n, check });
                }
            }
            _ => {}
        }
    }
    hands
}

impl Translator<'_, '_> {
    /// The run of counts and reads of fields that has the count at `k` in `is`, and which counts of it go with the release of an object behind it:
    /// none in a function that the check of ownership doesn't say yes to.
    pub(super) fn hands(&self, is: &[Instr], k: usize) -> Hands {
        let known = |x: VarId| {
            let of_its_own = self.multi.contains_key(&x) || self.jit.stack_ctors.contains_key(&x);
            let here = self.jit.inline_rc && !of_its_own;
            let of = self.facts.ctors.get(&x).filter(|_| here);
            of.map(|(objs, _)| *objs)
        };
        let counts = |f: VarId| {
            let small = self.facts.small.contains_key(&f) || self.asks.of(f).is_some();
            !small && !self.multi.contains_key(&f)
        };
        find(is, k, &known, &counts).if_right(|| self.jit.right_to_hand_over())
    }

    /// The release `hands` of `x`, whose constructor has `objs` object fields, with the counts that go with it.
    pub(super) fn hand_over(&mut self, hands: &Hands, x: VarId, objs: u32) {
        slean_base::logln!(
            "jit",
            "hands: {}: {} counts",
            name_of(self.self_id),
            hands.takes.len()
        );
        let o = self.get(x);
        let takes = hands.takes.iter().map(|t| Taking {
            f: self.get(t.f),
            field: t.field,
            n: t.n,
            check: t.check,
        });
        let takes: Vec<Taking<ir::Value>> = takes.collect();
        self.take_over(o, &takes, objs);
    }

    /// The release of the object `o` with `takes` before it (`Own.RunH`): it's no small number, since a field of it was read. Where somebody else
    /// holds it, or nobody counts it, these are the counts and the release as they are. (A persistent object's fields are counted one by one, too:
    /// while an import makes its extensions' states there are some that hold a task or a reference which isn't persistent yet, spec 010 FR26.)
    pub(super) fn take_over(&mut self, o: ir::Value, takes: &[Taking<ir::Value>], objs: u32) {
        let [alone, held, done] = [(); 3].map(|()| self.b.create_block());
        let rc = self.b.ins().load(types::I32, NOTRAP, o, 0);
        let excl = self.b.ins().icmp_imm_s(IntCC::Equal, rc, 1);
        self.b.ins().brif(excl, alone, &[], held, &[]);
        self.b.switch_to_block(alone);
        for t in one_less(takes) {
            self.inc(t.f, t.n, t.check);
        }
        // (`Own.fieldsBut`)
        for i in (0..objs).filter(|i| takes.iter().all(|t| t.field != *i)) {
            let f = (self.b.ins()).load(types::I64, NOTRAP, o, (8 + 8 * i) as i32);
            self.dec(f, true);
        }
        self.c_call(lean_free_object, &[types::I64], types::INVALID, &[o]);
        self.b.ins().jump(done, &[]);
        self.b.switch_to_block(held);
        for t in takes {
            self.inc(t.f, t.n, t.check);
        }
        self.dec(o, false);
        self.b.ins().jump(done, &[]);
        self.b.switch_to_block(done);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::IrType;

    fn proj(f: VarId, i: u32, x: VarId) -> Instr {
        Instr::Vdecl(f, IrType::Object, Expr::Proj(i, x))
    }

    fn inc(x: VarId, n: u32) -> Instr {
        Instr::Inc {
            x,
            n,
            check: true,
            persistent: false,
        }
    }

    fn dec(x: VarId, n: u32) -> Instr {
        Instr::Dec {
            x,
            n,
            check: true,
            persistent: false,
        }
    }

    /// Which counts of `is`, from the one at `from` on, go with the release behind them, of an object with three fields: each by its place, and
    /// the field that it's of.
    fn found(is: &[Instr], from: usize) -> Option<(usize, Vec<(usize, u32)>)> {
        // (`x_9` is no object that's known, and `x_8` isn't counted by code of its own)
        let hands = find(is, from, &|x| (x != 9).then_some(3), &|f| f != 8);
        let fields = hands.takes.iter().map(|t| t.field);
        let of: Vec<_> = hands.counts.iter().copied().zip(fields).collect();
        assert!((0..from).all(|k| !hands.is_over(k)) && hands.is_over(hands.end));
        assert!(of.iter().all(|(k, _)| hands.has(*k)) && !hands.has(hands.end));
        hands.is_release(hands.end).then_some((hands.end, of))
    }

    /// spec 015 FR130: the counts of an object's fields right before its release go with that; not those of other things among them, and none at
    /// all where anything else than a count or a read of a field comes between the reads and the release.
    #[test]
    fn counts_of_fields_go_with_the_release_behind_them() {
        let two = [
            proj(2, 0, 1),
            inc(2, 1),
            proj(3, 1, 1),
            inc(3, 2),
            dec(1, 1),
        ];
        assert_eq!(found(&two, 1), Some((4, vec![(1, 0), (3, 1)])));
        // the reads first, and a count of something else among the others
        let reads_first = [
            proj(2, 2, 1),
            proj(3, 0, 1),
            inc(3, 1),
            inc(7, 1),
            inc(2, 1),
            dec(1, 1),
        ];
        assert_eq!(found(&reads_first, 2), Some((5, vec![(2, 0), (4, 2)])));
        // one field in two variables, counted by both, or twice by one
        let by_both = [
            proj(2, 1, 1),
            proj(3, 1, 1),
            inc(2, 1),
            inc(3, 1),
            inc(2, 1),
            dec(1, 1),
        ];
        let all = Some((5, vec![(2, 1), (3, 1), (4, 1)]));
        assert_eq!(found(&by_both, 2), all);
        // a number of the object is read in between, and another object's field is counted
        let number = Instr::Vdecl(5, IrType::UInt8, Expr::SProj(3, 0, 1));
        let others = [
            proj(2, 0, 1),
            inc(2, 1),
            number,
            proj(4, 0, 6),
            inc(4, 1),
            dec(1, 1),
        ];
        assert_eq!(found(&others, 1), Some((5, vec![(1, 0)])));

        let without = |is: &[Instr], from: usize| assert_eq!(found(is, from), None, "{is:?}");
        // nothing of the object's is counted; its constructor isn't known; it's held more than once less
        without(&[proj(2, 0, 6), inc(2, 1), dec(1, 1)], 1);
        without(&[proj(2, 0, 9), inc(2, 1), dec(9, 1)], 1);
        without(&[proj(2, 0, 1), inc(2, 1), dec(1, 2)], 1);
        // what's counted has no code of its own (a small number), or is a field that the constructor doesn't have
        without(&[proj(8, 0, 1), inc(8, 1), dec(1, 1)], 1);
        without(&[proj(2, 3, 1), inc(2, 1), dec(1, 1)], 1);
        // the field was read before something else ran: that may have written another value into it
        let set = Instr::Set(1, 0, crate::types::Arg::Var(5));
        without(&[proj(2, 0, 1), set.clone(), inc(2, 1), dec(1, 1)], 2);
        without(&[proj(2, 0, 1), inc(2, 1), set, dec(1, 1)], 1);
        without(&[proj(2, 0, 1), inc(2, 1), dec(5, 1), dec(1, 1)], 1);
        // a count of the object itself among them is one as any other
        let itself = [proj(2, 0, 1), inc(2, 1), inc(1, 1), dec(1, 1)];
        assert_eq!(found(&itself, 1), Some((3, vec![(1, 0)])));
    }

    /// spec 015 FR130: in a function that the check of ownership says no to each count stays where it is, and where no count would go with a release
    /// nobody asks the check.
    #[test]
    fn nothing_goes_over_in_a_function_that_the_check_refuses() {
        let is = [proj(2, 0, 1), inc(2, 1), dec(1, 1)];
        let found = || find(&is, 1, &|_| Some(3), &|_| true);
        assert!(found().if_right(|| true).is_release(2));
        let refused = found().if_right(|| false);
        assert!(!refused.is_release(2) && !refused.has(1) && !refused.is_over(1));
        let none = find(&is, 1, &|_| None, &|_| true);
        assert!(!none.if_right(|| panic!("asked")).is_release(2));
    }
}
