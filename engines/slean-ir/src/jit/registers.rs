//! spec 048 FR11: whether the places that Cranelift's register allocator gave a function's variables are right.
//!
//! [`check`] is `Registers.check` of `proofs/registers/Registers.lean`, rule by rule on the same data, which is proved there: whatever code
//! that passes does on the machine is what the function meant. What each block relies on (`known`) needn't be trusted, so [`known`] finds it
//! by going from the function's ends to its beginning. [`read`] makes the data of what the allocator was given and gave.
#![forbid(unsafe_code)]

pub(super) mod faults;

use hashbrown::HashMap;
use regalloc2::{
    Allocation, Block as Id, Edit, Inst as At, InstOrEdit, OperandConstraint, OperandKind,
    OperandPos, Output, PReg, RegClass, Shown,
};

/// Where a value can be: a register of the machine, or `size` slots of the frame from the slot `n` on.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(super) enum Place {
    Reg(u32),
    Slot(u32, u32),
}

impl Place {
    /// Whether two places have something in common, so that who writes to one spoils the other.
    fn meets(self, other: Place) -> bool {
        match (self, other) {
            (Place::Reg(a), Place::Reg(b)) => a == b,
            (Place::Slot(a, m), Place::Slot(b, n)) => {
                (a == b && m == n) || (a < b.saturating_add(n) && b < a.saturating_add(m))
            }
            _ => false,
        }
    }

    fn is_reg(self) -> bool {
        matches!(self, Place::Reg(_))
    }
}

/// What an instruction asks of the place of a variable. `Under(n)`: one of the first `n` registers of its kind; `Like(k)`: where the
/// instruction's `k`th read is, whose register it works in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Ask {
    Any,
    Reg,
    Slot,
    Fixed(u32),
    Under(u32),
    Like(usize),
}

/// A variable that an instruction reads or writes, and the place that it was given. `odd`: for one that's read, maybe only once the
/// instruction has written (`late`); for one that's written, maybe before it has read all that it reads (`early`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct Operand {
    pub var: u32,
    pub place: Place,
    pub odd: bool,
    pub kind: u32,
    pub asks: Ask,
}

/// An instruction, `spoiled` being the places that it leaves with anything.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub(super) struct Inst {
    pub id: usize,
    pub uses: Vec<Operand>,
    pub defs: Vec<Operand>,
    pub spoiled: Vec<Place>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) enum Step {
    Move(Place, Place),
    Inst(Inst),
}

/// A way to the block `to`, each of whose own variables gets the value of another as it's gone: `(its, other)`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct Edge {
    pub to: usize,
    pub gives: Vec<(u32, u32)>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct Block {
    pub steps: Vec<Step>,
    pub next: Vec<Edge>,
}

/// A function begins with its block 0. `regs`: the registers that may hold variables; `slots`: how many the frame has.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct Func {
    pub regs: Vec<u32>,
    pub slots: u32,
    pub blocks: Vec<Block>,
}

/// `(p, v)`: the value of `v` is at `p`.
pub(super) type Fact = (Place, u32);

/// A register's number is 64 times its kind's and its own.
const OF_A_KIND: u32 = 64;

impl Func {
    /// Whether a variable of the kind `kind` may be at `p`: in a register of its kind that may hold variables, or in the frame.
    fn has(&self, kind: u32, p: Place) -> bool {
        match p {
            Place::Reg(n) => self.regs.contains(&n) && n / OF_A_KIND == kind,
            Place::Slot(n, size) => {
                0 < size && n.checked_add(size).is_some_and(|end| end <= self.slots)
            }
        }
    }

    /// Whether an instruction that reads `uses` can have the variable of `o` where it is.
    fn allows(&self, uses: &[Operand], o: &Operand) -> bool {
        let (kind, p) = (o.kind, o.place);
        match o.asks {
            Ask::Any => self.has(kind, p),
            Ask::Reg => p.is_reg() && self.has(kind, p),
            Ask::Slot => !p.is_reg() && self.has(kind, p),
            Ask::Fixed(n) => p == Place::Reg(n) && n / OF_A_KIND == kind,
            Ask::Under(n) => self.has(kind, p) && matches!(p, Place::Reg(r) if r % OF_A_KIND < n),
            Ask::Like(k) => {
                p.is_reg() && self.has(kind, p) && uses.get(k).is_some_and(|u| u.place == p)
            }
        }
    }

    /// Whether the machine has the step at all: a form of the instruction with its operands there, a move of that kind.
    fn forms(&self, s: &Step) -> bool {
        match s {
            Step::Move(a @ Place::Reg(n), b) | Step::Move(a, b @ Place::Reg(n)) => {
                let kind = n / OF_A_KIND;
                self.has(kind, *a) && self.has(kind, *b)
            }
            Step::Move(Place::Slot(..), Place::Slot(..)) => false,
            Step::Inst(i) => i
                .uses
                .iter()
                .chain(&i.defs)
                .all(|o| self.allows(&i.uses, o)),
        }
    }
}

/// Whether nothing that `ps` names meets `q`.
fn spares(ps: &[Place], q: Place) -> bool {
    ps.iter().all(|p| !p.meets(q))
}

impl Inst {
    /// Whether it can be run with its places, whatever is there: it doesn't write over what it still reads, nor twice to one place.
    fn fits(&self) -> bool {
        let reads = |u: &Operand| {
            // (the places that may have been written when it reads `u`)
            let written = |d: &Operand| (u.odd || d.odd) && d.place.meets(u.place);
            !self.defs.iter().any(written) && (!u.odd || spares(&self.spoiled, u.place))
        };
        let apart = |(k, d): (usize, &Operand)| {
            let other =
                |e: &Operand| e.var != d.var && !e.place.meets(d.place) && !d.place.meets(e.place);
            self.defs[k + 1..].iter().all(other) && spares(&self.spoiled, d.place)
        };
        self.uses.iter().all(reads) && self.defs.iter().enumerate().all(apart)
    }

    /// Whether the fact `x` is so after it because it wrote it.
    fn makes(&self, x: Fact) -> bool {
        self.defs.iter().any(|d| (d.place, d.var) == x)
    }

    /// Whether it leaves the fact `x` alone.
    fn leaves(&self, x: Fact) -> bool {
        let other = |d: &Operand| !d.place.meets(x.0) && d.var != x.1;
        spares(&self.spoiled, x.0) && self.defs.iter().all(other)
    }
}

/// What has to be so before `step` for `need` to be so after it, and for it to read what it should; `None`: nothing would do.
fn before(need: Vec<Fact>, step: &Step) -> Option<Vec<Fact>> {
    match step {
        Step::Move(a, b) => {
            let ok = need.iter().all(|x| x.0 == *b || !b.meets(x.0));
            let from = |x: Fact| if x.0 == *b { (*a, x.1) } else { x };
            ok.then(|| need.into_iter().map(from).collect())
        }
        Step::Inst(i) => {
            let ok = i.fits() && need.iter().all(|&x| i.makes(x) || i.leaves(x));
            let read = i.uses.iter().map(|u| (u.place, u.var));
            ok.then(|| {
                read.chain(need.iter().copied().filter(|&x| !i.makes(x)))
                    .collect()
            })
        }
    }
}

fn each_once(mut facts: Vec<Fact>) -> Vec<Fact> {
    facts.sort_unstable();
    facts.dedup();
    facts
}

/// What has to be so where `b` begins for each instruction in it to read what it should and each block behind it to have what `known` says
/// that it relies on; or which step nothing would do for.
fn needs(b: &Block, known: &[Vec<Fact>]) -> Result<Vec<Fact>, usize> {
    let mut need = Vec::new();
    for e in &b.next {
        let mut source: HashMap<u32, u32> = HashMap::new();
        for &(its, other) in &e.gives {
            source.entry(its).or_insert(other);
        }
        let facts = known.get(e.to).into_iter().flatten();
        need.extend(facts.map(|&(p, v)| (p, *source.get(&v).unwrap_or(&v))));
    }
    for (k, step) in b.steps.iter().enumerate().rev() {
        need = before(each_once(need), step).ok_or(k)?;
    }
    Ok(each_once(need))
}

/// What each block of `f` relies on where it begins, the least that will do; or which step of which block nothing would do for.
pub(super) fn known(f: &Func) -> Result<Vec<Vec<Fact>>, String> {
    let n = f.blocks.len();
    let mut from: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (b, block) in f.blocks.iter().enumerate() {
        for e in &block.next {
            from.get_mut(e.to).ok_or("a way to no block")?.push(b);
        }
    }
    let mut known: Vec<Vec<Fact>> = vec![Vec::new(); n];
    let (mut todo, mut waits): (Vec<usize>, _) = ((0..n).collect(), vec![true; n]);
    while let Some(b) = todo.pop() {
        waits[b] = false;
        let nothing = |k| {
            format!(
                "block{b}, step {k}: {:?}: a value isn't where it should be",
                f.blocks[b].steps[k]
            )
        };
        let need = needs(&f.blocks[b], &known).map_err(nothing)?;
        if need != known[b] {
            known[b] = need;
            for &p in &from[b] {
                if !std::mem::replace(&mut waits[p], true) {
                    todo.push(p);
                }
            }
        }
    }
    Ok(known)
}

/// The proved check: whether the places of `f`'s variables are right, `known` being what each block relies on, the first one on nothing.
pub(super) fn check(f: &Func, known: &[Vec<Fact>]) -> bool {
    let right = |(b, fs): (&Block, &Vec<Fact>)| {
        b.steps.iter().all(|s| f.forms(s))
            && needs(b, known).is_ok_and(|need| need.iter().all(|x| fs.contains(x)))
    };
    known.first().is_none_or(Vec::is_empty)
        && f.blocks.len() == known.len()
        && f.blocks.iter().zip(known).all(right)
}

/// The function as the allocator was given it, with the places that `made` gives.
pub(super) fn read(shown: &Shown<'_>, made: &Output) -> Result<Func, String> {
    let (func, env) = (shown.func, shown.env);
    if func.entry_block() != Id::new(0) {
        return Err("it doesn't begin with its first block".into());
    }
    let reg = |r: PReg| Place::Reg(r.index() as u32);
    let place = |a: Allocation, class: RegClass| -> Option<Place> {
        let slot = |s: regalloc2::SpillSlot| {
            Place::Slot(s.index() as u32, func.spillslot_size(class) as u32)
        };
        a.as_reg().map(reg).or(a.as_stack().map(slot))
    };
    let moves = |from: Allocation, to: Allocation| -> Option<Step> {
        let class = from.as_reg().or(to.as_reg())?.class();
        Some(Step::Move(place(from, class)?, place(to, class)?))
    };
    let inst = |i: At| -> Option<Inst> {
        let (ops, at) = (func.inst_operands(i), made.inst_allocs(i));
        let mut inst = Inst {
            id: i.index(),
            spoiled: func.inst_clobbers(i).into_iter().map(reg).collect(),
            ..Inst::default()
        };
        // (which read each operand is, for one that asks to be where another is)
        let mut reads = vec![None; ops.len()];
        for (k, (o, &a)) in ops.iter().zip(at).enumerate() {
            // (a register that holds no variable: the instruction names it, and nothing of a variable's is there afterwards)
            if let Some(r) = o.as_fixed_nonallocatable() {
                (a == Allocation::reg(r)).then(|| inst.spoiled.push(reg(r)))?;
                continue;
            }
            if o.kind() == OperandKind::Use {
                reads[k] = Some(inst.uses.len());
            }
            let operand = |odd| {
                let asks = match o.constraint() {
                    OperandConstraint::Any => Ask::Any,
                    OperandConstraint::Reg => Ask::Reg,
                    OperandConstraint::Stack => Ask::Slot,
                    OperandConstraint::FixedReg(r) => Ask::Fixed(r.index() as u32),
                    OperandConstraint::Limit(n) => Ask::Under(n as u32),
                    OperandConstraint::Reuse(_) => Ask::Any,
                };
                let (var, kind) = (o.vreg().vreg() as u32, o.class() as u32);
                Some(Operand {
                    var,
                    place: place(a, o.class())?,
                    odd,
                    kind,
                    asks,
                })
            };
            match o.kind() {
                OperandKind::Use => inst.uses.push(operand(o.pos() == OperandPos::Late)?),
                OperandKind::Def => inst.defs.push(operand(o.pos() == OperandPos::Early)?),
            }
        }
        let defs = ops
            .iter()
            .filter(|o| o.as_fixed_nonallocatable().is_none() && o.kind() == OperandKind::Def);
        for (d, o) in inst.defs.iter_mut().zip(defs) {
            if let OperandConstraint::Reuse(k) = o.constraint() {
                d.asks = Ask::Like((*reads.get(k)?)?);
            }
        }
        (ops.len() == at.len()).then_some(inst)
    };
    let step = |x: &InstOrEdit| match x {
        InstOrEdit::Edit(Edit::Move { from, to }) => {
            moves(*from, *to).ok_or_else(|| format!("no move from {from} to {to}"))
        }
        InstOrEdit::Inst(i) => {
            let i = *i;
            let none = || format!("inst{}: its operands aren't all somewhere", i.index());
            inst(i).map(Step::Inst).ok_or_else(none)
        }
    };
    let block = |(b, steps): (usize, &Vec<InstOrEdit>)| -> Result<Block, String> {
        let b = Id::new(b);
        let edge = |(k, &to): (usize, &Id)| {
            let its = func.block_params(to);
            let given = match its {
                [] => &[],
                _ => func.branch_blockparams(b, func.block_insns(b).last(), k),
            };
            let gives = its
                .iter()
                .zip(given)
                .map(|(p, g)| (p.vreg() as u32, g.vreg() as u32));
            Edge {
                to: to.index(),
                gives: gives.collect(),
            }
        };
        Ok(Block {
            steps: steps.iter().map(step).collect::<Result<_, _>>()?,
            next: func.block_succs(b).iter().enumerate().map(edge).collect(),
        })
    };
    let kinds = [RegClass::Int, RegClass::Float, RegClass::Vector].map(|c| c as usize);
    let regs = kinds.into_iter().flat_map(|c| {
        let sets = [
            env.preferred_regs_by_class[c],
            env.non_preferred_regs_by_class[c],
        ];
        sets.into_iter()
            .flat_map(|s| s.into_iter())
            .chain(env.scratch_by_class[c])
    });
    Ok(Func {
        regs: regs.map(|r| r.index() as u32).collect(),
        slots: made.num_spillslots as u32,
        blocks: (shown.steps)(made)
            .iter()
            .enumerate()
            .map(block)
            .collect::<Result<_, _>>()?,
    })
}

/// Whether the places that the allocator gave a function's variables are right, or why not.
pub(super) fn right(shown: &Shown<'_>) -> Result<(), String> {
    let f = read(shown, shown.made)?;
    let known = known(&f)?;
    if check(&f, &known) {
        return Ok(());
    }
    let form = |s: &&Step| !f.forms(s);
    let none = f.blocks.iter().flat_map(|b| &b.steps).find(form);
    Err(match none {
        Some(s) => format!("the machine has no {s:?}"),
        None => format!("it reads what nothing wrote: {:?}", known.first()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(var: u32, place: Place) -> Operand {
        Operand {
            var,
            place,
            odd: false,
            kind: 0,
            asks: Ask::Any,
        }
    }

    fn inst(uses: &[Operand], defs: &[Operand], spoiled: &[Place]) -> Step {
        Step::Inst(Inst {
            id: 0,
            uses: uses.to_vec(),
            defs: defs.to_vec(),
            spoiled: spoiled.to_vec(),
        })
    }

    /// A function of one block after another, each going on to the next.
    fn of(blocks: &[&[Step]]) -> Func {
        let next = |k: usize| {
            (k + 1 < blocks.len()).then(|| Edge {
                to: k + 1,
                gives: vec![],
            })
        };
        let block = |(k, b): (usize, &&[Step])| Block {
            steps: b.to_vec(),
            next: next(k).into_iter().collect(),
        };
        Func {
            regs: vec![0, 1, 2, 64],
            slots: 4,
            blocks: blocks.iter().enumerate().map(block).collect(),
        }
    }

    fn is_right(f: &Func) -> bool {
        known(f).is_ok_and(|k| check(f, &k))
    }

    const A: Place = Place::Reg(0);
    const B: Place = Place::Reg(1);
    const S: Place = Place::Slot(0, 1);

    /// spec 048 FR11: a value is read where it was written or moved to, in this block or one before it, and nowhere else.
    #[test]
    fn a_value_is_read_where_it_is() {
        let (makes, reads) = (inst(&[], &[at(7, A)], &[]), |p| inst(&[at(7, p)], &[], &[]));
        assert!(is_right(&of(&[&[makes.clone(), reads(A)]])));
        assert!(is_right(&of(&[
            &[makes.clone(), Step::Move(A, S)],
            &[Step::Move(S, B), reads(B), reads(A)]
        ])));
        assert!(!is_right(&of(&[&[reads(A)]])), "nothing wrote it");
        assert!(!is_right(&of(&[&[makes.clone(), reads(B)]])), "elsewhere");
        assert!(
            !is_right(&of(&[&[makes.clone(), Step::Move(B, A), reads(A)]])),
            "written over by a move"
        );
        assert!(
            !is_right(&of(&[&[makes.clone(), inst(&[], &[], &[A]), reads(A)]])),
            "spoiled"
        );
        let other = inst(&[], &[at(8, A)], &[]);
        assert!(
            !is_right(&of(&[&[makes.clone(), other, reads(A)]])),
            "another's"
        );
        let wide = inst(&[], &[at(8, Place::Slot(1, 2))], &[]);
        let to = Step::Move(A, Place::Slot(2, 1));
        assert!(
            !is_right(&of(&[&[makes, to, wide, reads(Place::Slot(2, 1))]])),
            "slots that overlap"
        );
    }

    /// spec 048 FR11: a block's own variable gets the value that the way to it gives, on each way.
    #[test]
    fn a_way_gives_the_next_blocks_variables_their_values() {
        let loops = |its: u32, other: u32| {
            let mut f = of(&[
                &[inst(&[], &[at(1, A), at(2, B)], &[])],
                &[inst(&[at(5, A)], &[at(6, A)], &[])],
            ]);
            f.blocks[0].next[0].gives = vec![(5, its)];
            f.blocks[1].next = vec![Edge {
                to: 1,
                gives: vec![(5, other)],
            }];
            f
        };
        assert!(is_right(&loops(1, 6)));
        assert!(
            !is_right(&loops(2, 6)),
            "at the start it's in the other register"
        );
        assert!(!is_right(&loops(1, 5)), "the old value, which is gone");
    }

    /// spec 048 FR11: an instruction doesn't write over what it still reads: early, late, or by what it spoils; nor twice to one place.
    #[test]
    fn what_an_instruction_still_reads_is_there() {
        let odd = |o: Operand| Operand { odd: true, ..o };
        let run = |uses: &[Operand], defs: &[Operand], spoiled: &[Place]| {
            is_right(&of(&[&[
                inst(&[], &[at(1, A)], &[]),
                inst(uses, defs, spoiled),
            ]]))
        };
        let (reads, writes) = (at(1, A), at(2, A));
        assert!(
            run(&[reads.clone()], &[writes.clone()], &[]),
            "read, then written"
        );
        assert!(
            !run(&[reads.clone()], &[odd(writes.clone())], &[]),
            "written early"
        );
        assert!(
            !run(&[odd(reads.clone())], &[writes.clone()], &[]),
            "read late"
        );
        assert!(run(&[reads.clone()], &[], &[A]));
        assert!(!run(&[odd(reads)], &[], &[A]), "read late, and spoiled");
        assert!(
            !run(&[], &[writes.clone(), at(3, A)], &[]),
            "two in one place"
        );
        assert!(
            !run(&[], &[writes.clone(), at(2, B)], &[]),
            "one variable twice"
        );
        assert!(!run(&[], &[writes], &[A]), "written, and spoiled");
    }

    /// spec 048 FR11: the machine has the instruction with its operands there, and the move.
    #[test]
    fn what_the_machine_has_no_form_of_is_refused() {
        let run = |place: Place, kind: u32, asks: Ask| {
            let o = Operand {
                kind,
                asks,
                ..at(1, place)
            };
            is_right(&of(&[&[inst(&[], &[o], &[])]]))
        };
        let float = Place::Reg(64);
        assert!(run(A, 0, Ask::Any) && run(S, 0, Ask::Any) && run(float, 1, Ask::Reg));
        assert!(!run(float, 0, Ask::Any), "of another kind");
        assert!(
            !run(Place::Reg(9), 0, Ask::Any),
            "a register that holds no variable"
        );
        assert!(
            run(Place::Reg(9), 0, Ask::Fixed(9)),
            "but the instruction can ask for it"
        );
        assert!(
            !run(Place::Slot(4, 1), 0, Ask::Any)
                && !run(Place::Slot(3, 2), 0, Ask::Any)
                && !run(Place::Slot(0, 0), 0, Ask::Any)
        );
        assert!(!run(S, 0, Ask::Reg) && !run(A, 0, Ask::Slot) && !run(B, 0, Ask::Fixed(0)));
        assert!(run(B, 0, Ask::Under(2)) && !run(B, 0, Ask::Under(1)) && !run(S, 0, Ask::Under(2)));
        let like = |place| {
            let o = Operand {
                asks: Ask::Like(0),
                ..at(2, place)
            };
            is_right(&of(&[&[
                inst(&[], &[at(1, A)], &[]),
                inst(&[at(1, A)], &[o], &[]),
            ]]))
        };
        assert!(like(A) && !like(B));
        let moved = |a, b| is_right(&of(&[&[Step::Move(a, b)]]));
        assert!(moved(A, B) && moved(A, S) && moved(S, A));
        assert!(!moved(S, Place::Slot(1, 1)) && !moved(A, float) && !moved(A, Place::Slot(4, 1)));
    }

    /// spec 048 FR11: the check goes by what it's told that a block relies on only as far as it finds it so.
    #[test]
    fn what_a_block_relies_on_is_checked() {
        let f = of(&[
            &[inst(&[], &[at(1, A)], &[])],
            &[inst(&[at(1, A)], &[], &[])],
        ]);
        assert_eq!(known(&f).unwrap(), [vec![], vec![(A, 1)]]);
        assert!(check(&f, &[vec![], vec![(A, 1)]]));
        assert!(!check(&f, &[vec![], vec![]]), "it needs more");
        assert!(!check(&f, &[vec![], vec![(A, 1), (B, 1)]]), "that isn't so");
        assert!(
            !check(&f, &[vec![(A, 1)], vec![(A, 1)]]),
            "nothing is there at the start"
        );
        assert!(!check(&f, &[vec![]]), "a block is left out");
        let mut nowhere = f;
        nowhere.blocks[1].next = vec![Edge {
            to: 9,
            gives: vec![],
        }];
        assert!(known(&nowhere).is_err());
    }

    /// A function of one block, whose instructions have these operands and spoil these registers.
    struct Of(Vec<(Vec<regalloc2::Operand>, Vec<PReg>)>);

    impl regalloc2::Function for Of {
        fn num_insts(&self) -> usize {
            self.0.len()
        }
        fn num_blocks(&self) -> usize {
            1
        }
        fn entry_block(&self) -> Id {
            Id::new(0)
        }
        fn block_insns(&self, _: Id) -> regalloc2::InstRange {
            regalloc2::InstRange::new(At::new(0), At::new(self.0.len()))
        }
        fn block_succs(&self, _: Id) -> &[Id] {
            &[]
        }
        fn block_preds(&self, _: Id) -> &[Id] {
            &[]
        }
        fn block_params(&self, _: Id) -> &[regalloc2::VReg] {
            &[]
        }
        fn is_ret(&self, i: At) -> bool {
            i.index() + 1 == self.0.len()
        }
        fn is_branch(&self, _: At) -> bool {
            false
        }
        fn branch_blockparams(&self, _: Id, _: At, _: usize) -> &[regalloc2::VReg] {
            &[]
        }
        fn inst_operands(&self, i: At) -> &[regalloc2::Operand] {
            &self.0[i.index()].0
        }
        fn inst_clobbers(&self, i: At) -> regalloc2::PRegSet {
            self.0[i.index()].1.iter().copied().collect()
        }
        fn num_vregs(&self) -> usize {
            16
        }
        fn spillslot_size(&self, class: RegClass) -> usize {
            match class {
                RegClass::Vector => 2,
                RegClass::Int | RegClass::Float => 1,
            }
        }
    }

    fn steps_of(func: &Of) -> impl for<'m> Fn(&'m Output) -> Vec<Vec<InstOrEdit<'m>>> {
        move |made| vec![made.block_insts_and_edits(func, Id::new(0)).collect()]
    }

    /// spec 048 FR11: what the check goes by says what the allocator was given and gave: which read is late and which write early, how many
    /// slots a variable of its kind takes, which read a write works in, and which registers are spoiled.
    #[test]
    fn the_checked_function_is_the_allocators() {
        use OperandConstraint as Asks;
        use regalloc2::{MachineEnv, Operand as Given, SpillSlot, VReg};
        let (int, float, vector) = (RegClass::Int, RegClass::Float, RegClass::Vector);
        let reg = |n, class| PReg::new(n, class);
        let given =
            |var, class, asks, kind, pos| Given::new(VReg::new(var, class), asks, kind, pos);
        let (reads, writes) = (OperandKind::Use, OperandKind::Def);
        let (early, late) = (OperandPos::Early, OperandPos::Late);
        let (at_reg, at_slot) = (
            |n, class| Allocation::reg(reg(n, class)),
            |n| Allocation::stack(SpillSlot::new(n)),
        );
        // each operand as the allocator is given it, and where it puts it
        let first = [
            (given(1, int, Asks::Reg, reads, early), at_reg(1, int)),
            (given(2, int, Asks::Any, reads, late), at_slot(5)),
            (Given::fixed_nonallocatable(reg(9, int)), at_reg(9, int)),
            (given(3, vector, Asks::Stack, reads, early), at_slot(2)),
            (given(4, int, Asks::Limit(4), reads, early), at_reg(3, int)),
            (given(5, int, Asks::Reuse(4), writes, late), at_reg(3, int)),
            (given(6, float, Asks::Reg, writes, early), at_reg(2, float)),
            (
                given(7, int, Asks::FixedReg(reg(8, int)), writes, late),
                at_reg(8, int),
            ),
        ];
        let func = Of(vec![
            (
                first.iter().map(|x| x.0).collect(),
                vec![reg(7, int), reg(1, vector)],
            ),
            (vec![], vec![]),
        ]);
        let env = MachineEnv {
            preferred_regs_by_class: [
                [1, 3].into_iter().map(|n| reg(n, int)).collect(),
                [2].into_iter().map(|n| reg(n, float)).collect(),
                regalloc2::PRegSet::empty(),
            ],
            non_preferred_regs_by_class: [
                [8].into_iter().map(|n| reg(n, int)).collect(),
                regalloc2::PRegSet::empty(),
                regalloc2::PRegSet::empty(),
            ],
            scratch_by_class: [Some(reg(11, int)), None, None],
            fixed_stack_slots: vec![],
        };
        let made = Output {
            num_spillslots: 6,
            edits: vec![(
                regalloc2::ProgPoint::before(At::new(1)),
                Edit::Move {
                    from: at_reg(2, float),
                    to: at_slot(4),
                },
            )],
            allocs: first.iter().map(|x| x.1).collect(),
            inst_alloc_offsets: vec![0, first.len() as u32],
            ..Output::default()
        };
        let steps = steps_of(&func);
        let shown = Shown {
            func: &func,
            env: &env,
            made: &made,
            steps: &steps,
        };
        let is = |var, place, odd, kind, asks| Operand {
            var,
            place,
            odd,
            kind,
            asks,
        };
        let (of_float, of_vector) = (float as u32, vector as u32);
        let number = |n, class| reg(n, class).index() as u32;
        let first = Inst {
            id: 0,
            uses: vec![
                is(1, Place::Reg(1), false, 0, Ask::Reg),
                is(2, Place::Slot(5, 1), true, 0, Ask::Any),
                is(3, Place::Slot(2, 2), false, of_vector, Ask::Slot),
                is(4, Place::Reg(3), false, 0, Ask::Under(4)),
            ],
            defs: vec![
                is(5, Place::Reg(3), false, 0, Ask::Like(3)),
                is(6, Place::Reg(number(2, float)), true, of_float, Ask::Reg),
                is(7, Place::Reg(8), false, 0, Ask::Fixed(8)),
            ],
            spoiled: vec![Place::Reg(7), Place::Reg(number(1, vector)), Place::Reg(9)],
        };
        let func = Func {
            regs: vec![1, 3, 8, 11, number(2, float)],
            slots: 6,
            blocks: vec![Block {
                steps: vec![
                    Step::Inst(first),
                    Step::Move(Place::Reg(number(2, float)), Place::Slot(4, 1)),
                    Step::Inst(Inst {
                        id: 1,
                        ..Inst::default()
                    }),
                ],
                next: vec![],
            }],
        };
        assert_eq!(read(&shown, &made), Ok(func));
    }

    /// spec 048 FR11: a function that is compiled is shown to the check, once, whichever of Cranelift's allocators it goes through; what's
    /// planted in it is refused where a run goes wrong.
    #[test]
    fn a_compiled_function_is_shown_and_a_planted_fault_refused() {
        use cranelift_codegen::ir::{AbiParam, InstBuilder, types::I64};
        use cranelift_module::Module;
        for quick in [false, true] {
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
            let mut fctx = cranelift_frontend::FunctionBuilderContext::new();
            let mut b = cranelift_frontend::FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            b.seal_block(entry);
            // (more values at once than the machine has registers)
            let params = b.block_params(entry).to_vec();
            let times = |b: &mut cranelift_frontend::FunctionBuilder, k: usize| {
                let by = b.ins().iconst(I64, k as i64 + 3);
                b.ins().imul(params[k % 6], by)
            };
            let all: Vec<_> = (0..40).map(|k| times(&mut b, k)).collect();
            let sum = all.into_iter().reduce(|x, y| b.ins().iadd(x, y)).unwrap();
            b.ins().return_(&[sum]);
            b.finalize(module.target_config());
            let seen = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
            let to = seen.clone();
            let sees = move |f: &Shown<'_>| {
                to.borrow_mut().push((right(f), faults::lines(f)));
                None
            };
            regalloc2::shown(std::rc::Rc::new(sees), || {
                module.define_function(id, &mut ctx)
            })
            .unwrap();
            let [(right, lines)] = &seen.take()[..] else {
                panic!("not shown once");
            };
            assert_eq!(*right, Ok(()));
            assert!(lines.starts_with("none right yes "), "{lines}");
            let of = |kind: &str| lines.lines().filter(|l| l.contains(kind)).count();
            assert!(of(" stray no") > 0 && of(" stray yes") == 0, "{lines}");
        }
    }
}
