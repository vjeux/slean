//! spec 015 FR125: slots of the frame that are never needed at the same time are one. Cranelift's register allocator has a variable that
//! several ways give on to a join point in one slot for the whole stretch from the first of these ways to its last use, and what a way in
//! between keeps for itself can't be there: a function with many ways takes more of the stack at each level of a recursion than its values
//! need. The quick one has a slot for each variable. [`shared`] goes by where each value is still read, puts the values into as few slots as
//! it finds and makes the frame smaller.
//!
//! [`propose`] needn't be right: [`check`] is `Slots.check` of `proofs/registers/Slots.lean`, rule by rule, which is proved there: whatever
//! the function does with its values in the new slots, it does with them in the allocator's (spec 048 FR23). What it refuses keeps those.
#![forbid(unsafe_code)]

mod faults;

use super::moves::{Stands, each_step};
use regalloc2::{
    Allocation, Block as Id, Edit, Function, OperandKind, OperandPos, Output, RegClass, Shown,
    SpillSlot,
};

/// The number of a slot, the first of those that a value takes.
type Slot = u16;

/// No slot, or no value.
const NONE: Slot = Slot::MAX;

/// How many slots a function may have, and how many values in them, for them to be gone through: a table of them all by one another takes
/// 8 MiB then.
const MOST: usize = 8192;

/// Where what the allocator gave names a slot: in an operand's place, or where a move takes a value from or puts it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum At {
    Operand(u32),
    From(u32),
    To(u32),
}

/// Something that reads a slot or writes it. (An instruction reads before it writes, but for what [`Code::apart`] says.)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Step {
    slot: Slot,
    writes: bool,
    at: At,
}

/// What there is of slots in a function.
struct Code {
    slots: usize,
    /// How many slots the value takes that begins at each; 0: none begins there.
    size: Vec<u8>,
    steps: Vec<Step>,
    /// Where each block's steps end.
    ends: Vec<usize>,
    /// Two steps of an instruction that writes in both, or writes in the one maybe before it has read in the other.
    apart: Vec<(usize, usize)>,
}

impl Code {
    fn steps(&self, b: usize) -> std::ops::Range<usize> {
        b.checked_sub(1).map_or(0, |b| self.ends[b])..self.ends[b]
    }

    /// The new slots of a value of the slot `s` that begins at `to`.
    fn at(&self, s: Slot, to: Slot) -> std::ops::Range<usize> {
        let to = usize::from(to);
        to..to + usize::from(self.size[usize::from(s)])
    }
}

/// What `made` has of slots in the function that is shown. `None`: too many, or two values that share a slot aren't of one size and in the same
/// place.
fn read(func: &dyn Function, made: &Output) -> Option<Code> {
    let slots = made.num_spillslots;
    if slots > MOST {
        return None;
    }
    let mut code = Code {
        slots,
        size: vec![0; slots],
        steps: Vec::with_capacity(made.edits.len()),
        ends: Vec::with_capacity(func.num_blocks()),
        apart: Vec::new(),
    };
    let steps = &mut code.steps;
    let mut names =
        |a: Allocation, class: RegClass, writes: bool, at: At, steps: &mut Vec<Step>| {
            let s = a.as_stack()?.index();
            let n = func.spillslot_size(class) as u8;
            let its = code.size.get_mut(s)?;
            let one = (*its == 0 || *its == n) && s + usize::from(n) <= slots;
            *its = n;
            let slot = s as Slot;
            one.then(|| steps.push(Step { slot, writes, at }))
        };
    each_step(func, made, |stands| {
        let i = match stands {
            Stands::Move(k, from, to) => {
                let class = from.as_reg().or(to.as_reg())?.class();
                if from.is_stack() {
                    names(from, class, false, At::From(k), steps)?;
                }
                if to.is_stack() {
                    names(to, class, true, At::To(k), steps)?;
                }
                return Some(());
            }
            Stands::End => {
                code.ends.push(steps.len());
                return Some(());
            }
            Stands::Inst(i) => i,
        };
        let places = made.inst_allocs(i);
        if !places.iter().any(|a| a.is_stack()) {
            return Some(());
        }
        let first = made.inst_alloc_offsets[i.index()];
        let of = |kind| {
            let all = func.inst_operands(i).iter().zip(places).zip(first..);
            all.filter(move |((o, a), _)| {
                a.is_stack() && o.kind() == kind && o.as_fixed_nonallocatable().is_none()
            })
        };
        let (reads, writes) = (of(OperandKind::Use), of(OperandKind::Def));
        let begin = steps.len();
        for ((o, a), k) in reads.clone() {
            names(*a, o.class(), false, At::Operand(k), steps)?;
        }
        let write = steps.len();
        for ((o, a), k) in writes.clone() {
            names(*a, o.class(), true, At::Operand(k), steps)?;
        }
        for (((d, _), _), w) in writes.zip(write..) {
            let odd = |o: &regalloc2::Operand| {
                o.pos() == OperandPos::Late || d.pos() == OperandPos::Early
            };
            let before = reads.clone().zip(begin..);
            let before = before.filter(|(((o, _), _), _)| odd(o));
            code.apart.extend(before.map(|(_, r)| (r, w)));
            code.apart.extend((write..w).map(|v| (v, w)));
        }
        Some(())
    })?;
    let mut size = code.size.iter();
    while let Some(n) = size.next() {
        // (none begins in the middle of another one)
        let rest = usize::from(*n).saturating_sub(1);
        if !size.by_ref().take(rest).all(|n| *n == 0) {
            return None;
        }
    }
    Some(code)
}

/// Sets of numbers, one after the other, each of `words` words.
struct Sets {
    words: usize,
    bits: Vec<u64>,
}

impl Sets {
    fn new(n: usize, of: usize) -> Sets {
        let words = of.div_ceil(64).max(1);
        let bits = vec![0; n * words];
        Sets { words, bits }
    }

    fn of(&self, k: usize) -> &[u64] {
        &self.bits[k * self.words..][..self.words]
    }

    fn of_mut(&mut self, k: usize) -> &mut [u64] {
        &mut self.bits[k * self.words..][..self.words]
    }
}

fn add(set: &mut [u64], s: usize) {
    set[s / 64] |= 1 << (s % 64);
}

fn remove(set: &mut [u64], s: usize) {
    set[s / 64] &= !(1 << (s % 64));
}

fn has(set: &[u64], s: usize) -> bool {
    set[s / 64] >> (s % 64) & 1 != 0
}

/// `set` has all of `other` as well.
fn unite(set: &mut [u64], other: &[u64]) {
    set.iter_mut().zip(other).for_each(|(a, b)| *a |= b);
}

fn meet(a: &[u64], b: &[u64]) -> bool {
    a.iter().zip(b).any(|(a, b)| a & b != 0)
}

/// The numbers in a set.
fn each(set: &[u64]) -> impl Iterator<Item = usize> + '_ {
    set.iter().enumerate().flat_map(|(w, bits)| {
        let mut left = *bits;
        std::iter::from_fn(move || {
            let s = (left != 0).then(|| w * 64 + left.trailing_zeros() as usize);
            left &= left.wrapping_sub(1);
            s
        })
    })
}

/// The slots that are needed where each block begins: what is there is still read.
fn needed(func: &dyn Function, code: &Code) -> Sets {
    let n = func.num_blocks();
    let (mut reads, mut writes) = (Sets::new(n, code.slots), Sets::new(n, code.slots));
    for b in 0..n {
        let (reads, writes) = (reads.of_mut(b), writes.of_mut(b));
        for step in &code.steps[code.steps(b)] {
            let s = step.slot.into();
            if step.writes {
                add(writes, s);
            } else if !has(writes, s) {
                add(reads, s);
            }
        }
    }
    let (mut needed, words) = (reads, writes.words);
    loop {
        let mut again = false;
        for b in (0..n).rev() {
            for to in func.block_succs(Id::new(b)) {
                for w in 0..words {
                    let its = needed.bits[to.index() * words + w] & !writes.bits[b * words + w];
                    let here = &mut needed.bits[b * words + w];
                    // (what a block behind this one needs has yet to come round to those before it)
                    again |= its & !*here != 0;
                    *here |= its;
                }
            }
        }
        if !again {
            return needed;
        }
    }
}

/// What is in the slots, by numbers of its own: a value is in one from where it's written to where it's read last.
struct Values {
    /// The slot that each has,
    slot: Vec<Slot>,
    /// which one each step is about,
    of: Vec<Slot>,
    /// and which are needed where each block begins.
    begins: Sets,
}

/// The first number in `one` of the numbers that are one with `x`.
fn first(one: &mut [u32], mut x: u32) -> u32 {
    while one[x as usize] != x {
        one[x as usize] = one[one[x as usize] as usize];
        x = one[x as usize];
    }
    x
}

impl Values {
    /// Those of a function in which a slot is one variable's alone, `needed` being the slots that are needed where each block begins.
    fn one_each(code: &Code, needed: Sets) -> Values {
        Values {
            slot: (0..code.slots).map(|s| s as Slot).collect(),
            of: code.steps.iter().map(|step| step.slot).collect(),
            begins: needed,
        }
    }

    /// Those of a function in which a slot has one after the other. `None`: too many.
    fn several_each(func: &dyn Function, code: &Code, needed: &Sets) -> Option<Values> {
        let n = func.num_blocks();
        // a value's stretch goes through blocks: which piece of a stretch each step belongs to, the first pieces being those that blocks begin
        // with, and which pieces are one
        let (mut slot_of, mut ends) = (Vec::new(), Vec::with_capacity(n));
        for b in 0..n {
            slot_of.extend(each(needed.of(b)).map(|s| s as Slot));
            ends.push(slot_of.len());
        }
        let pieces = |b: usize| b.checked_sub(1).map_or(0, |b| ends[b])..ends[b];
        let mut one: Vec<u32> = (0..slot_of.len() as u32).collect();
        let mut of_step = vec![0; code.steps.len()];
        let mut now = vec![u32::MAX; code.slots];
        let join = |one: &mut [u32], x, y| {
            let (x, y) = (first(one, x), first(one, y));
            one[x as usize] = y;
        };
        for b in 0..n {
            for x in (func.block_succs(Id::new(b)).iter()).flat_map(|to| pieces(to.index())) {
                let its = &mut now[usize::from(slot_of[x])];
                match *its {
                    u32::MAX => *its = x as u32,
                    y => join(&mut one, x as u32, y),
                }
            }
            for k in code.steps(b).rev() {
                let Step { slot, writes, .. } = code.steps[k];
                let its = &mut now[usize::from(slot)];
                if *its == u32::MAX {
                    *its = one.len() as u32;
                    one.push(*its);
                    slot_of.push(slot);
                }
                of_step[k] = *its;
                if writes {
                    *its = u32::MAX;
                }
            }
            // (what is read here first, or behind it: that's all that's needed where it begins)
            for x in pieces(b) {
                let its = &mut now[usize::from(slot_of[x])];
                join(&mut one, x as u32, *its);
                *its = u32::MAX;
            }
        }
        let mut value = vec![NONE; one.len()];
        let mut slot = Vec::new();
        for x in 0..one.len() {
            let y = first(&mut one, x as u32) as usize;
            if value[y] == NONE {
                if slot.len() == MOST {
                    return None;
                }
                value[y] = slot.len() as Slot;
                slot.push(slot_of[x]);
            }
            value[x] = value[y];
        }
        let mut begins = Sets::new(n, slot.len());
        for b in 0..n {
            pieces(b).for_each(|x| add(begins.of_mut(b), value[x].into()));
        }
        let of = of_step.iter().map(|x| value[*x as usize]).collect();
        Some(Values { slot, of, begins })
    }

    /// A new slot for each, where none is written while another one that has it is needed; and how many slots these are.
    fn new_slots(&self, func: &dyn Function, code: &Code) -> (Vec<Slot>, usize) {
        let n = self.slot.len();
        // who is needed where another one is written
        let mut beside = Sets::new(n, n);
        let mut need = vec![0; beside.words];
        for b in 0..func.num_blocks() {
            need.fill(0);
            for to in func.block_succs(Id::new(b)) {
                unite(&mut need, self.begins.of(to.index()));
            }
            for k in code.steps(b).rev() {
                let v = self.of[k].into();
                if code.steps[k].writes {
                    remove(&mut need, v);
                    unite(beside.of_mut(v), &need);
                } else {
                    add(&mut need, v);
                }
            }
        }
        for &(j, k) in &code.apart {
            add(beside.of_mut(self.of[j].into()), self.of[k].into());
        }
        let one_way = beside.bits.clone();
        for (v, its) in one_way.chunks(beside.words).enumerate() {
            each(its).for_each(|w| add(beside.of_mut(w), v));
        }
        // those with the most beside them first; those of several slots before the others, so that they begin where they may
        let size = |v: usize| code.size[usize::from(self.slot[v])];
        let many = |v: usize| beside.of(v).iter().map(|w| w.count_ones()).sum::<u32>();
        let mut order: Vec<_> = (0..n)
            .filter(|v| size(*v) > 0)
            .map(|v| (std::cmp::Reverse((size(v), many(v))), v))
            .collect();
        order.sort_unstable();
        let mut to = vec![0; n];
        let mut slots = 0;
        // the new slots: where each begins, how many it is, and whose values are there
        let mut new: Vec<(usize, u8)> = Vec::new();
        let mut there = Sets::new(0, n);
        for (_, v) in order {
            let free = |k: &usize| new[*k].1 == size(v) && !meet(there.of(*k), beside.of(v));
            let k = (0..new.len()).find(free).unwrap_or_else(|| {
                new.push((slots, size(v)));
                slots += usize::from(size(v));
                there.bits.resize(there.bits.len() + there.words, 0);
                new.len() - 1
            });
            add(there.of_mut(k), v);
            to[v] = new[k].0 as Slot;
        }
        (to, slots)
    }
}

/// Where the values go.
struct Plan {
    /// The allocator's slots, each with a new one that has its value somewhere, in this order;
    pairs: Vec<(Slot, Slot)>,
    /// which of these each step is about,
    of: Vec<Slot>,
    /// and which are needed where each block begins.
    begins: Sets,
    /// How many new slots there are.
    slots: usize,
}

/// The new slots for a function's values. `one_each`: each slot is one variable's alone. `None`: they'd be no fewer, or there's too much to go
/// through.
fn propose(func: &dyn Function, code: &Code, one_each: bool) -> Option<Plan> {
    let needed = needed(func, code);
    let values = match one_each {
        true => Values::one_each(code, needed),
        false => Values::several_each(func, code, &needed)?,
    };
    let (to, slots) = values.new_slots(func, code);
    if slots >= code.slots {
        return None;
    }
    let of_value: Vec<_> = values.slot.iter().copied().zip(to).collect();
    let mut plan = Plan {
        pairs: of_value,
        of: values.of,
        begins: values.begins,
        slots,
    };
    if !plan.pairs.is_sorted_by(|x, y| x < y) {
        let of_value = plan.pairs.clone();
        plan.pairs.sort_unstable();
        plan.pairs.dedup();
        let pair = |v: usize| plan.pairs.partition_point(|x| *x < of_value[v]);
        let pairs: Vec<usize> = (0..of_value.len()).map(pair).collect();
        let mut begins = Sets::new(func.num_blocks(), plan.pairs.len());
        for b in 0..func.num_blocks() {
            each(plan.begins.of(b)).for_each(|v| add(begins.of_mut(b), pairs[v]));
        }
        plan.begins = begins;
        for v in &mut plan.of {
            *v = pairs[usize::from(*v)] as Slot;
        }
    }
    Some(plan)
}

/// The proved check: whether the function does with its values in the new slots what it does with them in the allocator's. What is needed at a
/// place is a set of pairs, as there: a slot of the allocator's, and the new one that has its value.
fn check(func: &dyn Function, code: &Code, plan: &Plan) -> bool {
    let pairs = &plan.pairs[..];
    let known = |(step, p): (&Step, &Slot)| {
        let its = pairs.get(usize::from(*p));
        its.is_some_and(|(s, _)| *s == step.slot)
    };
    if !pairs.is_sorted_by(|x, y| x < y) || !code.steps.iter().zip(&plan.of).all(known) {
        return false;
    }
    // whose values each new slot has; those that have one of them begin at the same
    let mut there = Sets::new(plan.slots, pairs.len());
    let mut begin = vec![NONE; plan.slots];
    for (p, (s, to)) in pairs.iter().enumerate() {
        let Some(its) = begin.get_mut(code.at(*s, *to)) else {
            return false;
        };
        if its.iter().any(|at| *at != NONE && at != to) {
            return false;
        }
        if !its.is_empty() {
            its.fill(*to);
            add(there.of_mut(usize::from(*to)), p);
        }
    }
    // whether another pair of the same slot of the allocator's is needed
    let others = |need: &[u64], p: usize| {
        let same = |q: &usize| pairs[*q].0 == pairs[p].0;
        let mut before = (0..p).rev().take_while(same);
        let mut behind = (p + 1..pairs.len()).take_while(same);
        before.any(|q| has(need, q)) || behind.any(|q| has(need, q))
    };
    let mut need = vec![0; there.words];
    let block = |b: usize| {
        need.fill(0);
        for to in func.block_succs(Id::new(b)) {
            unite(&mut need, plan.begins.of(to.index()));
        }
        let right = code.steps(b).rev().all(|k| {
            let p = usize::from(plan.of[k]);
            if !code.steps[k].writes {
                add(&mut need, p);
                return true;
            }
            // (what is needed behind it isn't in the slot that it writes, neither the old one nor the new)
            remove(&mut need, p);
            !meet(&need, there.of(pairs[p].1.into())) && !others(&need, p)
        });
        let said = plan.begins.of(b);
        right && need.iter().zip(said).all(|(need, said)| need & !said == 0)
    };
    let apart = |&(j, k): &(usize, usize)| {
        let [(s, a), (t, b)] = [j, k].map(|k| pairs[usize::from(plan.of[k])]);
        let (a, b) = (code.at(s, a), code.at(t, b));
        s == t || a.end <= b.start || b.end <= a.start
    };
    plan.begins.words == there.words
        && plan.begins.of(0).iter().all(|w| *w == 0)
        && code.apart.iter().all(apart)
        && (0..func.num_blocks()).all(block)
}

/// `made` with its values in the new slots.
fn moved(made: &Output, code: &Code, plan: &Plan) -> Output {
    let mut new = made.clone();
    for (step, p) in code.steps.iter().zip(&plan.of) {
        let place = match step.at {
            At::Operand(k) => &mut new.allocs[k as usize],
            At::From(k) | At::To(k) => {
                let Edit::Move { from, to } = &mut new.edits[k as usize].1;
                match step.writes {
                    true => to,
                    false => from,
                }
            }
        };
        let (_, to) = plan.pairs[usize::from(*p)];
        *place = Allocation::stack(SpillSlot::new(usize::from(to)));
    }
    new.num_spillslots = plan.slots;
    new
}

/// `made` for the function that is shown, with one slot for those that are never needed at the same time. `one_each`: each slot is one
/// variable's alone, as in what the quick allocator makes. `None`: nothing would be fewer.
pub(super) fn shared(shown: &Shown<'_>, made: &Output, one_each: bool) -> Option<Output> {
    if made.num_spillslots < 2 {
        return None;
    }
    let code = read(shown.func, made)?;
    let plan = propose(shown.func, &code, one_each)?;
    if let Some(log) = slean_base::log("frame-slots") {
        log.write(&faults::lines(shown, made, &code, &plan));
    }
    check(shown.func, &code, &plan).then(|| moved(made, &code, &plan))
}

#[cfg(test)]
mod tests {
    use super::super::moves::tests::Is::Move;
    use super::super::moves::tests::{Is, Of, env, not_asked, of, r, reads, s, writes};
    use super::super::registers;
    use super::faults::Told;
    use super::*;
    use regalloc2::{Operand, VReg};

    fn put(n: usize) -> Is {
        Move(r(1), s(n))
    }
    fn take(n: usize) -> Is {
        Move(s(n), r(1))
    }

    /// How many slots the function has afterwards. (Each block's steps, and where it may go on to.)
    fn left(blocks: &[(&[Is], &[usize])], one_each: bool) -> usize {
        let f = of(blocks);
        let shown = Shown {
            func: &f,
            env: &env(),
            made: &f.made,
            steps: &not_asked,
        };
        let new = shared(&shown, &f.made, one_each);
        new.unwrap_or(f.made).num_spillslots
    }

    /// spec 015 FR125: what two ways keep is in one slot, also where a block of the first comes behind the second; what is needed at one
    /// time is in slots of its own, also in a loop that comes back to it. (Each slot is one variable's alone here.)
    #[test]
    fn slots_that_are_never_needed_at_once_are_one() {
        let left = |blocks: &[(&[Is], &[usize])]| {
            let [slots, same] = [true, false].map(|one_each| left(blocks, one_each));
            assert_eq!(slots, same);
            slots
        };
        let ways = |first: &[Is], second: &[Is], end: &[Is]| {
            left(&[
                (&[writes(r(1))], &[1, 2]),
                (first, &[3]),
                (second, &[4]),
                (end, &[]),
                (&[take(1), reads(r(1))], &[]),
            ])
        };
        assert_eq!(ways(&[put(0)], &[put(1)], &[take(0), reads(r(1))]), 1);
        // the first way needs them both
        let both: &[Is] = &[take(0), take(1), reads(r(1))];
        assert_eq!(ways(&[put(0), put(1)], &[put(1), put(2)], both), 2);
        // the slot 0 is written before the loop and read after it, the slots 1 and 2 are for one turn each
        let around: &[Is] = &[put(1), take(1), put(2), take(2)];
        let end: &[Is] = &[take(0), reads(r(1))];
        let start = [writes(r(1)), put(0)];
        assert_eq!(left(&[(&start, &[1]), (around, &[1, 2]), (end, &[])]), 2);
        // (nothing would be fewer)
        let all = [writes(r(1)), put(0), put(1), put(2), put(3), take(0)];
        let end: &[Is] = &[take(1), take(2), take(3)];
        assert_eq!(left(&[(&all, &[1]), (end, &[])]), 4);
    }

    /// spec 015 FR125: a slot of the allocator's has one value after the other, and each goes where there's room for it: of three slots
    /// any two are needed at once somewhere, but never all.
    #[test]
    fn each_value_of_a_slot_goes_where_there_is_room() {
        let two = |a: usize, b: usize| [put(a), put(b), take(a), take(b)];
        let all = [&[writes(r(1))][..], &two(0, 1), &two(1, 2), &two(2, 0)].concat();
        assert_eq!(left(&[(&all, &[])], false), 2);
        assert_eq!(left(&[(&all, &[])], true), 3);
        // and on three ways, which meet with one value each
        let ways = [two(0, 1), two(1, 2), two(2, 0)].map(|way| [&way[..], &[put(3)]].concat());
        let [a, b, c] = &ways;
        let end: &[Is] = &[take(3), reads(r(1))];
        let start: &[Is] = &[writes(r(1))];
        let blocks: [(&[Is], &[usize]); 5] = [
            (start, &[1, 2, 3]),
            (a, &[4]),
            (b, &[4]),
            (c, &[4]),
            (end, &[]),
        ];
        assert_eq!(left(&blocks, false), 2);
    }

    /// A function of one instruction with the operands `ops` in the slots 0 and 1, the first of which has a value.
    fn with_instruction(ops: [Operand; 2]) -> Of {
        let both = Is::Inst(vec![], vec![s(0), s(1)], vec![]);
        let mut f = of(&[(&[put(0), both], &[])]);
        f.insts[0].0 = ops.to_vec();
        f
    }

    /// spec 048 FR23: the check goes by what it's told only as far as that's right, each of its rules for itself.
    #[test]
    fn what_the_check_of_slots_is_told_is_checked() {
        let accepts = |f: &Of, change: &dyn Fn(&mut Told)| {
            let code = read(f, &f.made).unwrap();
            let needed = needed(f, &code);
            let own = |b| each(needed.of(b)).map(|s| (s as Slot, s as Slot)).collect();
            let mut told = Told {
                to: code.steps.iter().map(|x| x.slot).collect(),
                begins: (0..f.num_blocks()).map(own).collect(),
                slots: code.slots,
            };
            assert!(check(f, &code, &told.plan(&code)), "with its own slots");
            change(&mut told);
            check(f, &code, &told.plan(&code))
        };
        // the steps 0 to 3 are in the first block, and the second one reads the slots 0 and 1
        let two = of(&[
            (&[writes(r(1)), put(0), put(1), put(2), take(2)], &[1]),
            (&[take(0), take(1), reads(r(1))], &[]),
        ]);
        let all = |p: &mut Told, was: Slot, to: Slot| {
            let its = p.begins.iter_mut().flatten().map(|x| &mut x.1);
            its.chain(&mut p.to)
                .filter(|x| **x == was)
                .for_each(|x| *x = to);
        };
        assert!(accepts(&two, &|p| all(p, 1, 3)), "nobody else is there");
        assert!(accepts(&two, &|p| {
            all(p, 0, 3);
            all(p, 1, 0);
        }));
        assert!(!accepts(&two, &|p| all(p, 1, 0)), "both are needed");
        assert!(!accepts(&two, &|p| all(p, 2, 1)), "one is needed behind it");
        // what one step does alone: a write, or a read, in another slot than the others of the value
        assert!(!accepts(&two, &|p| p.to[0] = 3));
        assert!(!accepts(&two, &|p| p.to[2] = 3));
        assert!(!accepts(&two, &|p| p.to[4] = 3));
        // a slot that isn't in the frame
        assert!(!accepts(&two, &|p| p.slots = 2));
        assert!(accepts(&two, &|p| p.slots = 3));
        // what isn't said to be needed where a block begins, is said to be elsewhere, or for nothing, or by the first block
        assert!(!accepts(&two, &|p| p.begins[1].truncate(1)));
        assert!(!accepts(&two, &|p| p.begins[1][0].1 = 3));
        assert!(!accepts(&two, &|p| p.begins[1].push((3, 3))));
        assert!(!accepts(&two, &|p| p.begins[0].push((3, 3))));
        // one value in two places: the first way reads it from another slot than the second
        let ways = of(&[
            (&[writes(r(1)), put(0)], &[1, 2]),
            (&[take(0), reads(r(1))], &[]),
            (&[take(0), put(1), take(1)], &[]),
        ]);
        assert!(!accepts(&ways, &|p| (p.begins[1][0].1, p.to[1]) = (1, 1)));
        // an instruction that writes two, one that reads the one late or writes the other early, and one that does neither
        let v = |n| VReg::new(n, RegClass::Int);
        let any = regalloc2::OperandConstraint::Any;
        let def = Operand::any_def;
        let first = Operand::any_use(v(0));
        let late = Operand::new(v(0), any, OperandKind::Use, OperandPos::Late);
        let early = Operand::new(v(1), any, OperandKind::Def, OperandPos::Early);
        let is_one = |ops| accepts(&with_instruction(ops), &|p| p.to[2] = 0);
        assert!(!is_one([def(v(0)), def(v(1))]));
        assert!(!is_one([late, def(v(1))]));
        assert!(!is_one([first, early]));
        assert!(is_one([first, def(v(1))]));
    }

    /// spec 048 FR23: a value that takes two slots meets one in either of them.
    #[test]
    fn a_slot_in_the_middle_of_a_larger_one_is_refused() {
        let float = Allocation::reg(regalloc2::PReg::new(1, RegClass::Float));
        let steps = [
            writes(r(1)),
            Move(float, s(0)),
            put(2),
            Move(s(0), float),
            take(2),
        ];
        let f = of(&[(&steps, &[])]);
        let code = read(&f, &f.made).unwrap();
        assert_eq!(code.size, [2, 0, 1, 0]);
        let plan = Told::of(&propose(&f, &code, false).unwrap());
        assert_eq!((&plan.to[..], plan.slots), (&[0, 2, 0, 2][..], 3));
        for n in [0, 1] {
            let mut bad = plan.clone();
            (bad.to[1], bad.to[3]) = (n, n);
            assert!(!check(&f, &code, &bad.plan(&code)), "slot {n}");
        }
        // (one that the allocator gave so isn't gone through)
        let f = of(&[(&[writes(r(1)), Move(float, s(0)), put(1)], &[])]);
        assert!(read(&f, &f.made).is_none());
    }

    const WAYS: usize = 8;
    /// (more than any system has a called function keep for its caller: 10 registers of ARM64, 8 of Windows)
    const VALUES: usize = 24;

    /// How many slots a function has with as many ways that meet at last, each of which keeps as many values across a call and gives others
    /// on, by the quick allocator or the thorough one, and afterwards. What is compiled is right by the check of registers, and each fault
    /// that is planted is refused where a run goes wrong.
    fn with_many_ways(quick: bool) -> (usize, usize) {
        use cranelift_codegen::ir::{self, AbiParam, InstBuilder, types::I64};
        use cranelift_module::Module;
        let isa = super::super::isa_of(false, quick).unwrap();
        let builder =
            cranelift_jit::JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        let mut module = cranelift_jit::JITModule::new(builder);
        let mut ctx = module.make_context();
        ctx.func.signature.params.extend([AbiParam::new(I64); 6]);
        ctx.func.signature.returns.push(AbiParam::new(I64));
        let id = module
            .declare_anonymous_function(&ctx.func.signature)
            .unwrap();
        let mut called = module.make_signature();
        called.returns.push(AbiParam::new(I64));
        let mut fctx = cranelift_frontend::FunctionBuilderContext::new();
        let mut b = cranelift_frontend::FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let called = b.import_signature(called);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let params = b.block_params(entry).to_vec();
        let call = |b: &mut cranelift_frontend::FunctionBuilder| {
            let c = b.ins().call_indirect(called, params[5], &[]);
            b.inst_results(c)[0]
        };
        let end = b.create_block();
        let given: Vec<_> = (0..VALUES)
            .map(|_| b.append_block_param(end, I64))
            .collect();
        for k in 0..WAYS {
            let [way, next] = [(); 2].map(|()| b.create_block());
            let asks = b.ins().band_imm_s(params[0], 1 << k);
            b.ins().brif(asks, way, &[], next, &[]);
            b.switch_to_block(way);
            let all: Vec<_> = (0..VALUES)
                .map(|v| {
                    b.ins()
                        .imul_imm_s(params[1 + v % 5], (k * 10 + v) as i64 + 3)
                })
                .collect();
            let said = call(&mut b);
            let sum = all.into_iter().fold(said, |x, y| b.ins().bxor(x, y));
            // (what it gives on, once its own values are used up)
            let flags = ir::MemFlagsData::trusted();
            let gives: Vec<ir::BlockArg> = (0..VALUES)
                .map(|v| b.ins().load(I64, flags, sum, 8 * v as i32).into())
                .collect();
            b.ins().jump(end, &gives);
            b.switch_to_block(next);
        }
        b.ins().return_(&[params[1]]);
        b.switch_to_block(end);
        let said = call(&mut b);
        let sum = given.into_iter().fold(said, |x, y| b.ins().bxor(x, y));
        b.ins().return_(&[sum]);
        b.seal_all_blocks();
        b.finalize(module.target_config());
        let seen = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
        let to = seen.clone();
        let sees = move |shown: &Shown<'_>| {
            let new = shared(shown, shown.made, quick).unwrap();
            let right = registers::right(&Shown {
                made: &new,
                ..*shown
            });
            let code = read(shown.func, shown.made).unwrap();
            let plan = propose(shown.func, &code, quick).unwrap();
            let lines = faults::lines(shown, shown.made, &code, &plan);
            let slots = (shown.made.num_spillslots, new.num_spillslots);
            to.borrow_mut().push((right, slots, lines));
            Some(new)
        };
        regalloc2::shown(std::rc::Rc::new(sees), || {
            module.define_function(id, &mut ctx)
        })
        .unwrap();
        let [(right, slots, lines)] = &seen.take()[..] else {
            panic!("not shown once");
        };
        assert_eq!(*right, Ok(()));
        assert!(lines.starts_with("none right yes "), "{lines}");
        let of = |kind: &str| lines.lines().filter(|l| l.contains(kind)).count();
        assert!(of(" stray no") > 1 && of(" stray yes") == 0, "{lines}");
        *slots
    }

    /// spec 015 FR125, spec 048 FR23, FR24: a function with many ways needs the slots of one.
    #[test]
    fn a_function_with_many_ways_takes_the_slots_of_one() {
        let [thorough, quick] = [false, true].map(with_many_ways);
        // (each value and what is given on for it)
        let (before, after) = thorough;
        assert!(after < VALUES && VALUES < before, "{before} {after}");
        // (each variable of each way, and what is given on for it)
        let (before, after) = quick;
        assert!(
            after < 2 * VALUES && WAYS * VALUES < before,
            "{before} {after}"
        );
    }
}
