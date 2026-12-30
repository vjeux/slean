//! spec 048 FR12: the test of the check of registers, on what the compiler compiles: faults planted in what the register allocator made of a
//! function, eight kinds of them, and a second judge of each, which knows nothing of the check. It runs the function along paths taken at
//! random, with its variables beside the places that they were given, and says where an instruction reads another value than it should.
//! With `SLEAN_LOG=registers=<file>` each function is written down with some such copies, what this judge says of each, and what the check
//! does; `cargo xtask oracle registers` holds the check's answers against those of the proved one.
#![forbid(unsafe_code)]

use std::fmt::Write;

use hashbrown::HashMap;
use regalloc2::{
    Allocation, Edit, Function, Inst as At, InstOrEdit, OperandConstraint, OperandKind, OperandPos,
    Output, PReg, ProgPoint, Shown, SpillSlot, VReg,
};

use slean_base::random::Random;

use super::{Ask, Edge, Fact, Func, Operand, Place, Step, check, known, read};

/// What registers and slots hold: a value for each, and how many slots it takes.
#[derive(Default)]
struct Holds(HashMap<Allocation, (Option<u64>, usize)>);

impl Holds {
    fn write(&mut self, to: Allocation, value: Option<u64>, slots: usize) {
        if let Some(s) = to.as_stack() {
            let (from, end) = (s.index(), s.index() + slots);
            let apart = |a: &Allocation, n: usize| {
                a.as_stack()
                    .is_none_or(|t| t.index() + n <= from || end <= t.index())
            };
            self.0.retain(|a, (_, n)| apart(a, *n));
        }
        self.0.insert(to, (value, slots));
    }

    fn at(&self, a: Allocation) -> Option<u64> {
        self.0.get(&a).and_then(|x| x.0)
    }
}

/// How many blocks a path has at most.
const LONG: usize = 300;

/// Where an instruction of `shown`'s function reads another value than it should, with the places that `made` gives, along a path that
/// `any` takes.
pub(in crate::jit) fn strays(shown: &Shown<'_>, made: &Output, any: &mut Random) -> Option<String> {
    let func = shown.func;
    let steps = (shown.steps)(made);
    let slots = |v: VReg| func.spillslot_size(v.class()).max(1);
    let (mut values, mut holds, mut new) = (HashMap::<VReg, u64>::new(), Holds::default(), 0u64);
    let mut block = func.entry_block();
    for _ in 0..LONG {
        for x in &steps[block.index()] {
            let i = match x {
                InstOrEdit::Edit(Edit::Move { from, to }) => {
                    let of = |r: PReg| func.spillslot_size(r.class()).max(1);
                    let n = from.as_reg().or(to.as_reg()).map_or(1, of);
                    holds.write(*to, holds.at(*from), n);
                    continue;
                }
                InstOrEdit::Inst(i) => *i,
            };
            let (ops, at) = (func.inst_operands(i), made.inst_allocs(i));
            let of_variables = || {
                ops.iter()
                    .zip(at)
                    .filter(|(o, _)| o.as_fixed_nonallocatable().is_none())
            };
            for (o, a) in of_variables() {
                if let OperandConstraint::Reuse(k) = o.constraint()
                    && *a != at[k]
                {
                    return Some(format!("inst{}: {o} isn't at {}", i.index(), at[k]));
                }
            }
            // what it should read, by the variables; then what is there at each time, written before it's read where both may be first
            let should: HashMap<VReg, u64> = values.clone();
            for pos in [OperandPos::Early, OperandPos::Late] {
                let here =
                    |kind| of_variables().filter(move |(o, _)| o.pos() == pos && o.kind() == kind);
                let mut written = Vec::new();
                for (o, a) in here(OperandKind::Def) {
                    new += 1;
                    values.insert(o.vreg(), new);
                    written.push((*a, Some(new), slots(o.vreg())));
                }
                if pos == OperandPos::Late {
                    written.extend(
                        func.inst_clobbers(i)
                            .into_iter()
                            .map(|r| (Allocation::reg(r), None, 1)),
                    );
                }
                while !written.is_empty() {
                    let (a, v, n) = written.swap_remove(any.below(written.len()));
                    holds.write(a, v, n);
                }
                for (o, a) in here(OperandKind::Use) {
                    if holds.at(*a) != should.get(&o.vreg()).copied() {
                        return Some(format!("inst{}: {o} at {a}", i.index()));
                    }
                }
            }
        }
        let ways = func.block_succs(block);
        if ways.is_empty() {
            return None;
        }
        let k = any.below(ways.len());
        let its = func.block_params(ways[k]);
        let given: Vec<Option<u64>> = match its {
            [] => Vec::new(),
            _ => {
                let last = func.block_insns(block).last();
                let given = func.branch_blockparams(block, last, k).iter();
                given.map(|v| values.get(v).copied()).collect()
            }
        };
        for (p, v) in its.iter().zip(given) {
            values.remove(p);
            v.map(|v| values.insert(*p, v));
        }
        block = ways[k];
    }
    None
}

/// The kinds of faults.
const KINDS: [&str; 8] = [
    "dropped",
    "turned",
    "swapped",
    "elsewhere",
    "later",
    "over",
    "apart",
    "slot",
];

/// `made` with a fault of the kind `kind`, if there's a place for one.
fn with(kind: &str, func: &dyn Function, made: &Output, any: &mut Random) -> Option<Output> {
    let mut bad = made.clone();
    let edits = bad.edits.len();
    let k = any.below(edits);
    // (an instruction that writes a variable in a register, by the operand `k`, and another operand of it in one)
    let writes = |any: &mut Random, reuses: bool| {
        (0..40).find_map(|_| {
            let i = At::new(any.below(func.num_insts()));
            let (ops, at) = (func.inst_operands(i), made.inst_allocs(i));
            let k = (!ops.is_empty()).then(|| any.below(ops.len()))?;
            let is = matches!(ops[k].constraint(), OperandConstraint::Reuse(_)) == reuses;
            let free = matches!(
                ops[k].constraint(),
                OperandConstraint::Reg | OperandConstraint::Any | OperandConstraint::Reuse(_)
            );
            let fits = ops[k].kind() == OperandKind::Def
                && at[k].is_reg()
                && free
                && is
                && !func.is_branch(i)
                && !func.is_ret(i);
            fits.then_some((i, k))
        })
    };
    // (what the instruction `i` writes, by its operand `k`, in the register `there`, and from there moved to where it was)
    let put = |bad: &mut Output, i: At, k: usize, there: Allocation| {
        let was = made.inst_allocs(i)[k];
        let at = made.inst_alloc_offsets[i.index()] as usize + k;
        bad.allocs[at] = there;
        let p = ProgPoint::after(i);
        let e = bad.edits.partition_point(|e| e.0 < p);
        let back = Edit::Move {
            from: there,
            to: was,
        };
        bad.edits.insert(e, (p, back));
    };
    match kind {
        "dropped" if edits > 0 => {
            bad.edits.remove(k);
        }
        "turned" if edits > 0 => {
            let Edit::Move { from, to } = &mut bad.edits[k].1;
            std::mem::swap(from, to);
        }
        "swapped" if edits > 1 => {
            let k = any.below(edits - 1);
            if bad.edits[k].0 != bad.edits[k + 1].0 {
                return None;
            }
            let (a, b) = (bad.edits[k].1.clone(), bad.edits[k + 1].1.clone());
            (bad.edits[k].1, bad.edits[k + 1].1) = (b, a);
        }
        "elsewhere" if edits > 0 => {
            // (a register that the function uses, of the same kind)
            let other = bad.allocs[any.below(bad.allocs.len())].as_reg()?;
            let Edit::Move { from, to } = &mut bad.edits[k].1;
            let end = if any.below(2) == 0 { from } else { to };
            if end.as_reg()?.class() != other.class() || end.as_reg() == Some(other) {
                return None;
            }
            *end = Allocation::reg(other);
        }
        "later" if edits > 0 => {
            let i = bad.edits[k].0.inst();
            let p = ProgPoint::before(i.next());
            let next = bad.edits.get(k + 1).is_some_and(|n| n.0 < p);
            if func.is_branch(i) || func.is_ret(i) || next || i.index() + 1 >= func.num_insts() {
                return None;
            }
            bad.edits[k].0 = p;
        }
        "over" => {
            // (in the register of another operand of the instruction)
            let (i, k) = writes(any, false)?;
            let (ops, at) = (func.inst_operands(i), made.inst_allocs(i));
            let l = any.below(ops.len());
            if at[l] == at[k] || !at[l].is_reg() || ops[l].class() != ops[k].class() {
                return None;
            }
            put(&mut bad, i, k, at[l]);
        }
        "apart" => {
            // (an instruction that works in the register of what it reads, with its result in another one)
            let (i, k) = writes(any, true)?;
            let other = made.allocs[any.below(made.allocs.len())];
            let was = made.inst_allocs(i)[k];
            if other == was || other.as_reg().map(PReg::class) != was.as_reg().map(PReg::class) {
                return None;
            }
            put(&mut bad, i, k, other);
        }
        "slot" if edits > 0 && bad.num_spillslots > 1 => {
            let to = Allocation::stack(SpillSlot::new(any.below(bad.num_spillslots)));
            let Edit::Move { from, to: t } = &mut bad.edits[k].1;
            let end = [from, t].into_iter().find(|a| a.is_stack())?;
            if *end == to {
                return None;
            }
            *end = to;
        }
        _ => return None,
    }
    Some(bad)
}

/// `f` and what its blocks rely on as numbers, for the check in Lean (`proofs/registers/Tie.lean`).
pub(in crate::jit) fn numbers(f: &Func, known: &[Vec<Fact>]) -> String {
    let mut out = String::new();
    let mut put = |n: usize| write!(out, " {n}").unwrap_or_default();
    fn place(p: Place, put: &mut dyn FnMut(usize)) {
        match p {
            Place::Reg(n) => [0, n].map(|n| put(n as usize)).len(),
            Place::Slot(n, size) => [1, n, size].map(|n| put(n as usize)).len(),
        };
    }
    fn operands(os: &[Operand], put: &mut dyn FnMut(usize)) {
        put(os.len());
        for o in os {
            put(o.var as usize);
            place(o.place, put);
            put(o.odd as usize);
            put(o.kind as usize);
            let (asks, n) = match o.asks {
                Ask::Any => (0, 0),
                Ask::Reg => (1, 0),
                Ask::Slot => (2, 0),
                Ask::Fixed(n) => (3, n as usize),
                Ask::Under(n) => (4, n as usize),
                Ask::Like(k) => (5, k),
            };
            put(asks);
            put(n);
        }
    }
    put(f.regs.len());
    f.regs.iter().for_each(|r| put(*r as usize));
    put(f.slots as usize);
    put(f.blocks.len());
    for b in &f.blocks {
        put(b.steps.len());
        for s in &b.steps {
            match s {
                Step::Move(from, to) => {
                    put(0);
                    place(*from, &mut put);
                    place(*to, &mut put);
                }
                Step::Inst(i) => {
                    put(1);
                    put(i.id);
                    operands(&i.uses, &mut put);
                    operands(&i.defs, &mut put);
                    put(i.spoiled.len());
                    i.spoiled.iter().for_each(|p| place(*p, &mut put));
                }
            }
        }
        put(b.next.len());
        for Edge { to, gives } in &b.next {
            put(*to);
            put(gives.len());
            gives
                .iter()
                .for_each(|(its, other)| [its, other].into_iter().for_each(|v| put(*v as usize)));
        }
    }
    put(known.len());
    for facts in known {
        put(facts.len());
        for (p, v) in facts {
            place(*p, &mut put);
            put(*v as usize);
        }
    }
    out
}

/// How many paths are taken through each copy.
const PATHS: usize = 20;

/// The function with the places `was` and with those that `is` gives, each as numbers for the checks in Lean. `None`: this one can't read them.
pub(in crate::jit) fn both(shown: &Shown<'_>, was: &Output, is: &Output) -> Option<[String; 2]> {
    let of = |made: &Output| Some(numbers(&read(shown, made).ok()?, &[]));
    Some([of(was)?, of(is)?])
}

/// A change of what the allocator made, right or with a fault in it.
pub(in crate::jit) struct Tried {
    /// What is compiled by it,
    pub(in crate::jit) made: Output,
    /// whether slean's check of such changes accepts it,
    pub(in crate::jit) says: bool,
    /// and all that the proved check asks, as numbers. `None`: the check of registers can't read it.
    pub(in crate::jit) numbers: Option<String>,
}

/// spec 048 FR16, FR24: a line for the change `plan`, and one for each copy with a fault of these `kinds`, where `with` finds a place for one: the
/// kind (`none` for `plan` itself), whether a path went astray, what the check says, and the numbers.
pub(in crate::jit) fn lines_of_a_change<P>(
    shown: &Shown<'_>,
    plan: &P,
    kinds: &[&str],
    any: &mut Random,
    with: impl Fn(&str, &mut Random) -> Option<P>,
    tried: impl Fn(&P) -> Tried,
) -> String {
    let mut out = String::new();
    let mut line = |kind: &str, plan: &P, any: &mut Random| {
        let its = tried(plan);
        let stray = (0..PATHS).any(|_| strays(shown, &its.made, any).is_some());
        let judge = if stray { "stray" } else { "right" };
        let says = if its.says { "yes" } else { "no" };
        match its.numbers {
            Some(numbers) => writeln!(out, "{kind} {judge} {says}{numbers}"),
            None => writeln!(out, "{kind} {judge} unread"),
        }
        .unwrap_or_default();
    };
    line("none", plan, any);
    for kind in kinds {
        if let Some(bad) = (0..20).find_map(|_| with(kind, any)) {
            line(kind, &bad, any);
        }
    }
    out
}

/// A line for the function as it was compiled, and one for each copy with a fault planted: its kind (`none` for the function itself), whether
/// a path went astray, what the check says, and for some of them the numbers.
pub(in crate::jit) fn lines(shown: &Shown<'_>) -> String {
    let (allocs, edits) = (
        shown.made.allocs.len() as u64,
        shown.made.edits.len() as u64,
    );
    let mut any = Random::of_case(allocs, edits);
    let mut out = String::new();
    let of_it = read(shown, shown.made).and_then(|f| known(&f));
    let mut line = |kind: &str, made: &Output, any: &mut Random| {
        let stray = (0..PATHS).any(|_| strays(shown, made, any).is_some());
        let (says, numbers) = match read(shown, made) {
            Err(_) => ("unread", String::new()),
            Ok(f) => {
                // (what the blocks of the function itself rely on, where nothing would do for the copy)
                let relies = known(&f).or(of_it.clone()).unwrap_or_default();
                let says = if check(&f, &relies) { "yes" } else { "no" };
                (says, numbers(&f, &relies))
            }
        };
        let judge = if stray { "stray" } else { "right" };
        writeln!(out, "{kind} {judge} {says}{numbers}").unwrap_or_default();
    };
    line("none", shown.made, &mut any);
    for kind in KINDS {
        if let Some(bad) = with(kind, shown.func, shown.made, &mut any) {
            line(kind, &bad, &mut any);
        }
    }
    out
}
