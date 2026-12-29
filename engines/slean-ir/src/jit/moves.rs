//! spec 015 FR112: moves that change nothing. Cranelift's register allocator puts moves between the instructions, and one in five of them
//! gives a place what it has already: the allocator looks for such moves within a block only. [`fewer`] goes over the whole function with
//! the registers that have each place's value, and leaves those moves out; what a move would load from the frame and another register has,
//! it takes from there; and what is stored for nobody isn't stored.
//!
//! [`propose`] needn't be right: [`check`] is `Moves.check` of `proofs/registers/Moves.lean`, rule by rule, which is proved there: whatever
//! the function does with these moves, it does with the allocator's (spec 048 FR15). What it refuses is compiled with the allocator's.
#![forbid(unsafe_code)]

mod faults;

use regalloc2::{
    Allocation, Block as Id, Edit, Function, OperandKind, Output, PReg, PRegSet, ProgPoint,
    RegClass, Shown,
};

/// One of the machine's first registers for whole numbers, by its number, or behind these a slot of the frame. A move of anything else (a
/// floating-point number, a slot far out in a large frame) stays as it is.
type Place = u8;

/// How many places there are at the most.
const MOST: usize = 256;

/// What there is between two instructions that matters here.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    /// These registers get another value.
    Writes(u32),
    /// So does this slot.
    WritesSlot(Place),
    /// The function's next move, from the first place to the second.
    Move(Place, Place),
}

/// What becomes of a move.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fate {
    Stays,
    Goes,
    /// It takes the value from this register.
    Takes(Place),
}

/// Where a block's steps end, and its moves.
#[derive(Clone, Copy)]
struct Ends {
    steps: usize,
    moves: usize,
}

/// A set of places.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
struct Places([u64; MOST / 64]);

impl Places {
    fn add(&mut self, p: Place) {
        self.0[usize::from(p / 64)] |= 1 << (p % 64);
    }

    fn has(&self, p: Place) -> bool {
        self.0[usize::from(p / 64)] >> (p % 64) & 1 != 0
    }
}

/// A function's moves and what is written between them.
struct Code {
    /// How many places are registers, which of these may hold variables, and how many places there are.
    regs: usize,
    may: u32,
    places: usize,
    steps: Vec<Step>,
    blocks: Vec<Ends>,
    /// Which one of the allocator's each move is.
    edits: Vec<u32>,
    /// The slots that something else than these moves reads.
    reads: Places,
}

/// What stands in a function whose variables have places.
pub(super) enum Stands {
    /// The allocator's move of this number, from the first place to the second.
    Move(u32, Allocation, Allocation),
    Inst(regalloc2::Inst),
    /// A block ends.
    End,
}

/// `does` with all that stands in the function's blocks, one after the other, by the places that `made` gives. `None` if it once is that, or if
/// there's a move where nobody looks for one.
pub(super) fn each_step(
    func: &dyn Function,
    made: &Output,
    mut does: impl FnMut(Stands) -> Option<()>,
) -> Option<()> {
    let mut at = 0;
    for b in (0..func.num_blocks()).map(Id::new) {
        let insts = func.block_insns(b);
        // (behind a block's last instruction there is none: the allocator's own iterator wouldn't show it)
        let begins = ProgPoint::before(insts.first());
        if made.edits.get(at).is_some_and(|e| e.0 < begins) {
            return None;
        }
        for i in insts.iter() {
            while let Some((_, Edit::Move { from, to })) =
                made.edits.get(at).filter(|e| e.0 <= ProgPoint::before(i))
            {
                does(Stands::Move(at as u32, *from, *to))?;
                at += 1;
            }
            does(Stands::Inst(i))?;
        }
        does(Stands::End)?;
    }
    (at == made.edits.len()).then_some(())
}

/// What `made` gives to the function that is shown, as far as it matters here. `None`: a machine that this doesn't know its way about on.
fn read(shown: &Shown<'_>, made: &Output) -> Option<Code> {
    let (func, env) = (shown.func, shown.env);
    let int = RegClass::Int as usize;
    let hold = [
        env.preferred_regs_by_class[int],
        env.non_preferred_regs_by_class[int],
        env.scratch_by_class[int].into_iter().collect(),
    ];
    let hold = hold.into_iter().flat_map(IntoIterator::into_iter);
    let may = hold.fold(0u32, |all, r| all | 1 << r.hw_enc());
    let regs = (u32::BITS - may.leading_zeros()) as usize;
    if func.spillslot_size(RegClass::Int) != 1 || func.entry_block() != Id::new(0) {
        return None;
    }
    let first: PRegSet = (0..regs).map(|r| PReg::new(r, RegClass::Int)).collect();
    let places = (regs + made.num_spillslots).min(MOST);
    let place = |a: Allocation| -> Option<Place> {
        let p = match a.as_reg() {
            Some(r) if first.contains(r) => r.hw_enc(),
            Some(_) => return None,
            None => regs + a.as_stack()?.index(),
        };
        (p < places).then_some(p as Place)
    };
    // (a value may take more than one slot)
    let slots = |a: Allocation, class: RegClass| {
        let from = a.as_stack().map_or(places, |s| regs + s.index());
        (from..(from + func.spillslot_size(class)).min(places)).map(|s| s as Place)
    };
    let mut code = Code {
        regs,
        may,
        places,
        steps: Vec::with_capacity(made.edits.len() * 2 + func.num_blocks()),
        blocks: Vec::with_capacity(func.num_blocks()),
        edits: Vec::with_capacity(made.edits.len()),
        reads: Places::default(),
    };
    let steps = &mut code.steps;
    let written = |a: Allocation, class: RegClass, writes: &mut u32, steps: &mut Vec<Step>| {
        if a.is_stack() {
            steps.extend(slots(a, class).map(Step::WritesSlot));
        } else if let Some(r) = place(a) {
            *writes |= 1 << r;
        }
    };
    let mut writes = 0u32;
    each_step(func, made, |stands| {
        match stands {
            Stands::Move(k, from, to) => {
                if let (Some(from), Some(to)) = (place(from), place(to)) {
                    if writes != 0 {
                        steps.push(Step::Writes(std::mem::take(&mut writes)));
                    }
                    steps.push(Step::Move(from, to));
                    code.edits.push(k);
                } else {
                    let class = from.as_reg().or(to.as_reg())?.class();
                    written(to, class, &mut writes, steps);
                    slots(from, class).for_each(|s| code.reads.add(s));
                }
            }
            Stands::Inst(i) => {
                for (o, a) in func.inst_operands(i).iter().zip(made.inst_allocs(i)) {
                    if o.kind() == OperandKind::Def || o.as_fixed_nonallocatable().is_some() {
                        written(*a, o.class(), &mut writes, steps);
                    } else if a.is_stack() {
                        slots(*a, o.class()).for_each(|s| code.reads.add(s));
                    }
                }
                for r in func.inst_clobbers(i) & first {
                    writes |= 1 << r.hw_enc();
                }
            }
            Stands::End => {
                if writes != 0 {
                    steps.push(Step::Writes(std::mem::take(&mut writes)));
                }
                let (steps, moves) = (steps.len(), code.edits.len());
                code.blocks.push(Ends { steps, moves });
            }
        }
        Some(())
    })?;
    Some(code)
}

/// For each place the registers that have its value too, itself among them, as far as that's known.
type Has = [u32];

/// Whether all that `less` says is so by `has`.
fn says(has: &Has, less: &Has) -> bool {
    has.iter().zip(less).fold(0, |all, (a, b)| all | b & !a) == 0
}

impl Code {
    fn is_reg(&self, p: Place) -> bool {
        usize::from(p) < self.regs
    }

    /// Whether a variable may be there.
    fn may_hold(&self, p: Place) -> bool {
        !self.is_reg(p) || self.may >> p & 1 != 0
    }

    /// Where nothing is known.
    fn nothing(&self) -> Vec<u32> {
        let alone = |p| if p < self.regs { 1u32 << p } else { 0 };
        (0..self.places).map(alone).collect()
    }

    /// Whether two places have the same value: one of them is a register that is known to have the other's.
    fn same(&self, has: &Has, a: Place, b: Place) -> bool {
        let (p, r) = if self.is_reg(b) { (a, b) } else { (b, a) };
        self.is_reg(r) && has[usize::from(p)] >> r & 1 != 0
    }

    /// After the registers `regs` got other values.
    fn written(&self, has: &mut Has, regs: u32) {
        for like in has.iter_mut() {
            *like &= !regs;
        }
        let mut left = regs;
        while left != 0 {
            let r = left.trailing_zeros();
            has[r as usize] = 1 << r;
            left &= left - 1;
        }
    }

    /// After a move.
    fn moved(&self, has: &mut Has, from: Place, to: Place) {
        let (f, t) = (usize::from(from), usize::from(to));
        if !self.is_reg(to) {
            has[t] = has[f];
            return;
        }
        // (who has a register's value in common with `from` has `to`'s from now on)
        let its = 1 << t;
        let like = has[f] & !its;
        for l in has.iter_mut() {
            let others = *l & !its;
            *l = others | if others & like != 0 { its } else { 0 };
        }
        has[f] |= its;
        has[t] = like | its;
    }

    /// What is so behind the block `b` where `has` is so before it. `each` is told of each move, by its number, and of what is so there.
    fn through(&self, b: usize, has: &mut Has, mut each: impl FnMut(&Has, usize, Place, Place)) {
        let start = Ends { steps: 0, moves: 0 };
        let before = b.checked_sub(1).map_or(start, |b| self.blocks[b]);
        let mut k = before.moves;
        for step in &self.steps[before.steps..self.blocks[b].steps] {
            match *step {
                Step::Writes(regs) => self.written(has, regs),
                Step::WritesSlot(s) => has[usize::from(s)] = 0,
                Step::Move(from, to) => {
                    each(has, k, from, to);
                    self.moved(has, from, to);
                    k += 1;
                }
            }
        }
    }

    fn moves(&self) -> impl Iterator<Item = (Place, Place)> + '_ {
        self.steps.iter().filter_map(|s| match s {
            Step::Move(from, to) => Some((*from, *to)),
            _ => None,
        })
    }

    /// The slots that something reads where that becomes of the moves.
    fn reads(&self, fates: &[Fate]) -> Places {
        let mut reads = self.reads;
        for ((from, _), fate) in self.moves().zip(fates) {
            if *fate == Fate::Stays {
                reads.add(from);
            }
        }
        reads
    }

    /// The moves `edits` of the allocator's, with what becomes of them.
    fn left(&self, edits: &[(ProgPoint, Edit)], fates: &[Fate]) -> Vec<(ProgPoint, Edit)> {
        let mut left = edits.to_vec();
        let mut goes = vec![false; edits.len()];
        for (&k, fate) in self.edits.iter().zip(fates) {
            match fate {
                Fate::Stays => {}
                Fate::Goes => goes[k as usize] = true,
                Fate::Takes(r) => {
                    let Edit::Move { from, .. } = &mut left[k as usize].1;
                    *from = Allocation::reg(PReg::new((*r).into(), RegClass::Int));
                }
            }
        }
        let mut goes = goes.into_iter();
        left.retain(|_| !goes.next().unwrap_or(false));
        left
    }
}

/// What becomes of each move, and what is so where each block begins, one after the other.
#[derive(Clone)]
struct Plan {
    fates: Vec<Fate>,
    begins: Vec<u32>,
}

impl Plan {
    fn begins(&self, code: &Code, b: usize) -> &Has {
        &self.begins[b * code.places..][..code.places]
    }
}

/// How often a function is gone through before it's left as it is.
const ROUNDS: usize = 16;

fn propose(func: &dyn Function, code: &Code) -> Option<Plan> {
    let (n, len) = (code.blocks.len(), code.places);
    let mut begins = vec![0; n * len];
    let mut fates = vec![Fate::Stays; code.edits.len()];
    let (mut reached, mut waits) = (vec![false; n], vec![false; n]);
    begins[..len].copy_from_slice(&code.nothing());
    (reached[0], waits[0]) = (true, true);
    let mut has = vec![0; len];
    for _ in 0..ROUNDS {
        let mut again = false;
        for b in 0..n {
            if !std::mem::take(&mut waits[b]) {
                continue;
            }
            has.copy_from_slice(&begins[b * len..][..len]);
            code.through(b, &mut has, |has, k, from, to| {
                let loads = !code.is_reg(from) && code.is_reg(to);
                fates[k] = match has[usize::from(from)] & code.may {
                    _ if code.same(has, from, to) => Fate::Goes,
                    like if loads && like != 0 => Fate::Takes(like.trailing_zeros() as Place),
                    _ => Fate::Stays,
                };
            });
            for to in func.block_succs(Id::new(b)) {
                let to = to.index();
                let its = &mut begins[to * len..][..len];
                // (a way that nobody has gone yet says nothing)
                let other = if std::mem::replace(&mut reached[to], true) {
                    let other = !says(&has, its);
                    its.iter_mut().zip(&has).for_each(|(a, b)| *a &= *b);
                    other
                } else {
                    its.copy_from_slice(&has);
                    true
                };
                waits[to] |= other;
                again |= other && to <= b;
            }
        }
        if !again {
            let reads = code.reads(&fates);
            for ((_, to), fate) in code.moves().zip(&mut fates) {
                if !code.is_reg(to) && !reads.has(to) {
                    *fate = Fate::Goes;
                }
            }
            return Some(Plan { fates, begins });
        }
    }
    None
}

/// The proved check: whether the function does with what `plan` leaves of its moves what it does with the allocator's.
fn check(func: &dyn Function, code: &Code, plan: &Plan) -> bool {
    let reads = code.reads(&plan.fates);
    let right = |has: &Has, fate: Fate, from, to| match fate {
        Fate::Stays => true,
        Fate::Goes => code.same(has, from, to) || (!code.is_reg(to) && !reads.has(to)),
        Fate::Takes(r) => {
            code.is_reg(r) && code.may_hold(r) && code.may_hold(to) && code.same(has, from, r)
        }
    };
    let mut has = code.nothing();
    says(&has, plan.begins(code, 0))
        && (0..code.blocks.len()).all(|b| {
            let mut all = true;
            has.copy_from_slice(plan.begins(code, b));
            code.through(b, &mut has, |has, k, from, to| {
                all &= right(has, plan.fates[k], from, to);
            });
            let next = func.block_succs(Id::new(b));
            all && (next.iter()).all(|to| says(&has, plan.begins(code, to.index())))
        })
}

/// The moves of the function that is shown without those that change nothing. `None`: the allocator's stay.
pub(super) fn fewer(shown: &Shown<'_>) -> Option<Vec<(ProgPoint, Edit)>> {
    let (func, made) = (shown.func, shown.made);
    // (within one block the allocator has looked itself)
    if made.edits.is_empty() || func.num_blocks() == 1 {
        return None;
    }
    let code = read(shown, made)?;
    let plan = propose(func, &code)?;
    if plan.fates.iter().all(|f| *f == Fate::Stays) {
        return None;
    }
    if let Some(log) = slean_base::log("moves") {
        log.write(&faults::lines(shown, &code, &plan));
    }
    check(func, &code, &plan).then(|| code.left(&made.edits, &plan.fates))
}

#[cfg(test)]
pub(in crate::jit) mod tests {
    use super::super::registers;
    use super::*;
    use regalloc2::{Inst as At, InstRange, MachineEnv, Operand, SpillSlot, VReg};

    const INT: RegClass = RegClass::Int;

    pub(in crate::jit) fn r(n: usize) -> Allocation {
        Allocation::reg(PReg::new(n, INT))
    }

    pub(in crate::jit) fn s(n: usize) -> Allocation {
        Allocation::stack(SpillSlot::new(n))
    }

    /// What stands in a block: an instruction that writes the places of the first list with new values, reads those of the second and
    /// spoils the registers of the third; or a move.
    #[derive(Clone)]
    pub(in crate::jit) enum Is {
        Inst(Vec<Allocation>, Vec<Allocation>, Vec<usize>),
        Move(Allocation, Allocation),
    }
    use Is::Move;

    pub(in crate::jit) fn writes(a: Allocation) -> Is {
        Is::Inst(vec![a], vec![], vec![])
    }
    pub(in crate::jit) fn reads(a: Allocation) -> Is {
        Is::Inst(vec![], vec![a], vec![])
    }

    /// A function of such blocks, each with the blocks that it may go on to.
    pub(in crate::jit) struct Of {
        pub insts: Vec<(Vec<Operand>, PRegSet)>,
        blocks: Vec<(InstRange, Vec<Id>)>,
        pub made: Output,
    }

    pub(in crate::jit) fn of(blocks: &[(&[Is], &[usize])]) -> Of {
        let mut f = Of {
            insts: vec![],
            blocks: vec![],
            made: Output {
                num_spillslots: 4,
                ..Output::default()
            },
        };
        let operand = |kind: OperandKind| match kind {
            OperandKind::Def => Operand::any_def(VReg::new(0, INT)),
            OperandKind::Use => Operand::any_use(VReg::new(0, INT)),
        };
        for (steps, next) in blocks {
            let first = f.insts.len();
            // (each block ends with an instruction, as a branch or a return is one)
            for x in steps.iter().chain([&Is::Inst(vec![], vec![], vec![])]) {
                match x {
                    Is::Inst(defs, uses, spoiled) => {
                        f.made.inst_alloc_offsets.push(f.made.allocs.len() as u32);
                        f.made.allocs.extend(defs.iter().chain(uses));
                        let ops = (defs.iter().map(|_| OperandKind::Def))
                            .chain(uses.iter().map(|_| OperandKind::Use));
                        let spoiled = spoiled.iter().map(|n| PReg::new(*n, INT));
                        f.insts
                            .push((ops.map(operand).collect(), spoiled.collect()));
                    }
                    Move(from, to) => {
                        let at = ProgPoint::before(At::new(f.insts.len()));
                        let (from, to) = (*from, *to);
                        f.made.edits.push((at, Edit::Move { from, to }));
                    }
                }
            }
            let range = InstRange::new(At::new(first), At::new(f.insts.len()));
            f.blocks
                .push((range, next.iter().map(|b| Id::new(*b)).collect()));
        }
        f
    }

    impl Function for Of {
        fn num_insts(&self) -> usize {
            self.insts.len()
        }
        fn num_blocks(&self) -> usize {
            self.blocks.len()
        }
        fn entry_block(&self) -> Id {
            Id::new(0)
        }
        fn block_insns(&self, b: Id) -> InstRange {
            self.blocks[b.index()].0
        }
        fn block_succs(&self, b: Id) -> &[Id] {
            &self.blocks[b.index()].1
        }
        fn block_preds(&self, _: Id) -> &[Id] {
            unreachable!("the pass goes forwards")
        }
        fn block_params(&self, _: Id) -> &[VReg] {
            &[]
        }
        fn is_ret(&self, _: At) -> bool {
            false
        }
        fn is_branch(&self, _: At) -> bool {
            false
        }
        fn branch_blockparams(&self, _: Id, _: At, _: usize) -> &[VReg] {
            &[]
        }
        fn inst_operands(&self, i: At) -> &[Operand] {
            &self.insts[i.index()].0
        }
        fn inst_clobbers(&self, i: At) -> PRegSet {
            self.insts[i.index()].1
        }
        fn num_vregs(&self) -> usize {
            1
        }
        fn spillslot_size(&self, class: RegClass) -> usize {
            if class == INT { 1 } else { 2 }
        }
    }

    /// The machine has registers with the numbers 0 to 5, of which 3 and 4 hold no variables.
    pub(in crate::jit) fn env() -> MachineEnv {
        let ints = |all: &[usize]| all.iter().map(|n| PReg::new(*n, INT)).collect();
        let none = PRegSet::empty;
        MachineEnv {
            preferred_regs_by_class: [ints(&[0, 1, 2]), none(), none()],
            non_preferred_regs_by_class: [ints(&[5]), none(), none()],
            scratch_by_class: [None; 3],
            fixed_stack_slots: vec![],
        }
    }

    /// (the check of registers asks for these)
    pub(in crate::jit) fn not_asked(_: &Output) -> Vec<Vec<regalloc2::InstOrEdit<'_>>> {
        unreachable!()
    }

    /// The moves that are left of the function's, by [`fewer`].
    fn left(blocks: &[(&[Is], &[usize])]) -> Vec<(Allocation, Allocation)> {
        let f = of(blocks);
        let shown = Shown {
            func: &f,
            env: &env(),
            made: &f.made,
            steps: &not_asked,
        };
        let edits = fewer(&shown).unwrap_or(f.made.edits.clone());
        let move_ = |(_, Edit::Move { from, to }): (_, Edit)| (from, to);
        edits.into_iter().map(move_).collect()
    }

    /// spec 015 FR112: a move goes that gives a place what it has on every way there, and only then.
    #[test]
    fn a_move_to_a_place_that_has_the_value_goes() {
        let (put, take) = (Move(r(1), s(0)), Move(s(0), r(1)));
        let end: &[Is] = &[take.clone(), reads(r(1)), reads(s(0))];
        let start = |more: &[Is]| [&[writes(r(1)), put.clone()], more].concat();
        assert_eq!(left(&[(&start(&[]), &[1]), (end, &[])]), [(r(1), s(0))]);
        // (another value in the register, or in the slot, or a register that a call spoils)
        for between in [
            writes(r(1)),
            writes(s(0)),
            Is::Inst(vec![], vec![], vec![1]),
        ] {
            let both = [(r(1), s(0)), (s(0), r(1))];
            assert_eq!(left(&[(&start(&[between]), &[1]), (end, &[])]), both);
        }
        // on one of two ways it has another one
        let ways = |other: &[Is]| {
            let start = start(&[]);
            left(&[(&start, &[1, 2]), (other, &[3]), (&[], &[3]), (end, &[])])
        };
        assert_eq!(ways(&[writes(r(2))]), [(r(1), s(0))]);
        assert_eq!(ways(&[writes(r(1))]), [(r(1), s(0)), (s(0), r(1))]);
        // and a loop comes back to its head with another one
        let around = |body: &[Is]| {
            let start = start(&[]);
            left(&[
                (&start, &[1]),
                (&[take.clone(), reads(r(1))], &[2, 3]),
                (body, &[1]),
                (end, &[]),
            ])
        };
        assert_eq!(around(&[writes(r(2))]), [(r(1), s(0))]);
        assert_eq!(around(&[writes(r(1))]), [(r(1), s(0)), (s(0), r(1))]);
    }

    /// spec 015 FR112: what would be loaded comes from a register that has it, if one does that may hold variables; also from one that has
    /// it by way of another.
    #[test]
    fn what_a_register_has_is_not_loaded() {
        let after = |start: &[Is]| {
            let end: &[Is] = &[Move(s(0), r(2)), reads(r(2)), reads(s(0))];
            left(&[(start, &[1]), (end, &[])]).pop()
        };
        let put = Move(r(1), s(0));
        assert_eq!(after(&[writes(r(1)), put.clone()]), Some((r(1), r(2))));
        let copied = [writes(r(0)), Move(r(0), r(1)), put.clone(), writes(r(1))];
        assert_eq!(after(&copied), Some((r(0), r(2))));
        assert_eq!(
            after(&[writes(r(1)), put, writes(r(1))]),
            Some((s(0), r(2)))
        );
        assert_eq!(after(&[writes(r(4)), Move(r(4), s(0))]), Some((s(0), r(2))));
        assert_eq!(after(&[writes(r(5)), Move(r(5), s(0))]), Some((r(5), r(2))));
    }

    /// spec 015 FR112: a store goes that nothing reads: no instruction, and no move that is left.
    #[test]
    fn what_nobody_reads_is_not_stored() {
        let start: &[Is] = &[writes(r(1)), Move(r(1), s(0)), Move(r(1), s(1))];
        let of = |end: &[Is]| left(&[(start, &[1]), (end, &[])]);
        assert_eq!(of(&[reads(s(1))]), [(r(1), s(1))]);
        // (the load is all that reads the slot, and it goes as well)
        assert_eq!(of(&[Move(s(0), r(1)), reads(r(1))]), []);
        let other = [writes(r(1)), Move(s(0), r(1)), reads(r(1))];
        assert_eq!(of(&other), [(r(1), s(0)), (s(0), r(1))]);
    }

    /// spec 048 FR15: the check goes by what it's told that a block begins with only as far as it finds that so, and by what becomes of a
    /// move only where that's right.
    #[test]
    fn what_the_check_of_moves_is_told_is_checked() {
        let start: &[Is] = &[writes(r(1)), Move(r(1), s(0))];
        let end: &[Is] = &[Move(s(0), r(1)), reads(r(1)), Move(s(0), r(2)), reads(r(2))];
        let f = of(&[(start, &[1]), (end, &[])]);
        let shown = Shown {
            func: &f,
            env: &env(),
            made: &f.made,
            steps: &not_asked,
        };
        let code = read(&shown, &f.made).unwrap();
        let plan = propose(&f, &code).unwrap();
        use Fate::{Goes, Stays, Takes};
        // (once both loads are gone, nobody reads the slot)
        assert_eq!(plan.fates, [Goes, Goes, Takes(1)]);
        let accepts = |fates: [Fate; 3], begins: &dyn Fn(&mut [u32])| {
            let mut plan = Plan {
                fates: fates.to_vec(),
                ..plan.clone()
            };
            begins(&mut plan.begins);
            check(&f, &code, &plan)
        };
        let is = |_: &mut [u32]| {};
        assert!(accepts([Goes, Goes, Takes(1)], &is) && accepts([Stays; 3], &is));
        assert!(accepts([Stays, Goes, Stays], &is));
        assert!(!accepts([Goes, Goes, Stays], &is), "a load reads the slot");
        assert!(!accepts([Stays, Stays, Goes], &is), "r2 has something else");
        assert!(!accepts([Stays, Stays, Takes(0)], &is), "and so has r0");
        assert!(!accepts([Stays, Stays, Takes(4)], &is), "it holds nothing");
        // (what a block is told to begin with has to be so behind the one before it, and at the start nothing is)
        let (r2, slot, second) = (2, code.regs, code.places);
        let believed = |has: &mut [u32]| has[second + slot] |= 1 << r2;
        assert!(!accepts([Stays, Stays, Goes], &believed));
        assert!(!accepts([Stays; 3], &|has| has[slot] = 1 << r2));
        // (what it isn't told it doesn't know)
        assert!(!accepts([Stays, Goes, Stays], &|has| has[second + slot] = 0));
    }

    /// spec 015 FR112, spec 048 FR15, FR16: a function with more values than the machine has registers has moves that change nothing; what
    /// is left is right by the check of registers, and each fault that is planted is refused where a run goes wrong.
    #[test]
    fn a_function_with_many_values_has_fewer_moves() {
        use cranelift_codegen::ir::{AbiParam, InstBuilder, types::I64};
        use cranelift_module::Module;
        let isa = super::super::isa_of(false, false).unwrap();
        let builder =
            cranelift_jit::JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        let mut module = cranelift_jit::JITModule::new(builder);
        let mut ctx = module.make_context();
        ctx.func.signature.params.extend([AbiParam::new(I64); 6]);
        ctx.func.signature.returns.push(AbiParam::new(I64));
        let id = module
            .declare_anonymous_function(&ctx.func.signature)
            .unwrap();
        let mut fctx = cranelift_frontend::FunctionBuilderContext::new();
        let mut b = cranelift_frontend::FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let params = b.block_params(entry).to_vec();
        let mut all: Vec<_> = (0..30)
            .map(|k| b.ins().imul_imm_s(params[k % 6], k as i64 + 3))
            .collect();
        // (ways that part and meet again, each of which uses some of them)
        for k in 0..12 {
            let [yes, no, end] = [(); 3].map(|()| b.create_block());
            let sum = b.append_block_param(end, I64);
            b.ins().brif(all[k], yes, &[], no, &[]);
            for (way, by) in [(yes, 7), (no, 11)] {
                b.switch_to_block(way);
                let v = b.ins().iadd(all[(k * by) % 30], all[(k * by + 5) % 30]);
                b.ins().jump(end, &[v.into()]);
            }
            b.switch_to_block(end);
            all[k * 2] = sum;
        }
        let sum = all.into_iter().reduce(|x, y| b.ins().bxor(x, y)).unwrap();
        b.ins().return_(&[sum]);
        b.seal_all_blocks();
        b.finalize(module.target_config());
        let seen = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
        let to = seen.clone();
        let sees = move |shown: &Shown<'_>| {
            let made = Output {
                edits: fewer(shown).unwrap(),
                ..shown.made.clone()
            };
            let right = registers::right(&Shown {
                made: &made,
                ..*shown
            });
            let code = read(shown, shown.made).unwrap();
            let plan = propose(shown.func, &code).unwrap();
            let lines = faults::lines(shown, &code, &plan);
            let less = shown.made.edits.len() - made.edits.len();
            to.borrow_mut().push((right, less, lines));
            Some(made)
        };
        regalloc2::shown(std::rc::Rc::new(sees), || {
            module.define_function(id, &mut ctx)
        })
        .unwrap();
        let [(right, less, lines)] = &seen.take()[..] else {
            panic!("not shown once");
        };
        assert_eq!(*right, Ok(()));
        assert!(*less > 0);
        assert!(lines.starts_with("none right yes "), "{lines}");
        let of = |kind: &str| lines.lines().filter(|l| l.contains(kind)).count();
        assert!(of(" stray no") > 1 && of(" stray yes") == 0, "{lines}");
    }
}
