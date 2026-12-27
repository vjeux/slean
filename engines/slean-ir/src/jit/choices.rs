//! spec 015 FR111: a choice between words without a branch. Where a block ends on a condition, and each of its two ways only computes words
//! and goes on to one and the same block, or returns, the machine computes both, and a `select` takes the words of the right one. It can't
//! foretell a branch on data, and one that it foretells wrongly costs as much as twenty instructions.
//!
//! [`propose`] writes such a choice into Cranelift's function, and [`check`] holds what came of it against the function as it was: that is
//! `Choices.check` of `proofs/choices/Choices.lean`, rule by rule on the same data ([`read`]), which is proved there: the two do the same.
//! What it refuses stays as it was (spec 048 FR13).
#![forbid(unsafe_code)]

pub(super) mod faults;

use cranelift_codegen::cursor::{Cursor as _, FuncCursor};
use cranelift_codegen::entity::{EntityRef as _, SecondaryMap};
use cranelift_codegen::ir::{
    self, Block, BlockArg, BlockCall, Function, InstBuilder as _, InstructionData as I,
    Opcode as O, Value,
};

use smallvec::SmallVec;

use crate::code::FxSet;

/// The most instructions that both ways have together: what LLVM computes for nothing (`TwoEntryPHINodeFoldingThreshold`); and the most
/// words that they may differ in.
const MOST_COMPUTED: usize = 4;
const MOST_CHOSEN: usize = 2;

/// How often a function is gone through, for a choice in a way of another one.
const ROUNDS: usize = 2;

/// Makes the choices of `f` that need no branch. `Err`: the check refused what [`propose`] made of it, and `f` is as it was.
pub(super) fn make(f: &mut Function) -> Result<(), String> {
    for _ in 0..ROUNDS {
        let choices = find(f);
        if choices.is_empty() {
            return Ok(());
        }
        let old = read(f)?;
        or_as_it_was(f, |f, _| {
            propose(f, choices);
            let new = read(f);
            if let Some(log) = slean_base::log("choices") {
                log.write(&match &new {
                    Ok(new) => faults::lines(&old, new),
                    Err(_) => faults::unread(&old),
                });
            }
            match check(&old, &new?) {
                true => Ok(()),
                false => Err("they differ".into()),
            }
        })?;
    }
    Ok(())
}

/// What `change` makes of `f`, which it's given as it was, too. `Err`: it's refused, and `f` is that again.
pub(super) fn or_as_it_was<T>(
    f: &mut Function,
    change: impl FnOnce(&mut Function, &Function) -> Result<T, String>,
) -> Result<T, String> {
    let before = f.clone();
    let made = change(f, &before);
    if made.is_err() {
        *f = before;
    }
    made
}

/// What is known of an instruction by its name (`Choices.Kind`): it computes words from words, and can neither raise nor do anything
/// else; it's a choice between two words; or it may do anything.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Kind {
    Other,
    Total,
    Choice,
}

fn kind(op: O) -> Kind {
    match op {
        O::Select => Kind::Choice,
        O::Iconst | O::Iadd | O::Isub | O::Imul | O::Ineg => Kind::Total,
        O::Band | O::Bor | O::Bxor | O::Bnot | O::Ishl | O::Ushr | O::Sshr => Kind::Total,
        O::Icmp | O::Uextend | O::Sextend | O::Ireduce | O::Clz => Kind::Total,
        _ => Kind::Other,
    }
}

/// The values that an instruction reads or writes. (Few have more than three.)
type Values = SmallVec<[Value; 4]>;

/// An instruction: what Cranelift says of it but for the values that it reads and the blocks that it goes on to, with the type of what it
/// gives (`Choices.Inst.id`: two that say the same do the same with the same values), and the values that it reads and writes.
#[derive(Clone, PartialEq, Debug)]
pub(super) struct Inst {
    pub id: (I, ir::Type),
    pub kind: Kind,
    pub reads: Values,
    pub writes: Values,
}

/// A way to a block, whose parameters get these values.
#[derive(Clone, PartialEq, Debug)]
pub(super) struct Edge {
    pub to: Block,
    pub gives: Vec<Value>,
}

/// How a block ends (`Choices.Last`).
#[derive(Clone, PartialEq, Debug)]
pub(super) enum Last {
    Jump(Edge),
    Branch(Value, Edge, Edge),
    Ret(Vec<Value>),
    /// By an instruction that says itself on which way it goes on, if any.
    Other(Inst, Vec<Edge>),
}

#[derive(Clone, PartialEq, Debug)]
pub(super) struct Body {
    pub params: Vec<Value>,
    pub insts: Vec<Inst>,
    pub last: Last,
}

/// A function for [`check`]: its blocks by their numbers, and the one it begins with.
#[derive(Clone, Debug)]
pub(super) struct Func {
    pub entry: Block,
    pub blocks: Vec<Option<Body>>,
}

impl Func {
    pub fn block(&self, b: Block) -> Option<&Body> {
        self.blocks.get(b.index())?.as_ref()
    }
}

fn edge(f: &Function, call: &BlockCall) -> Result<Edge, String> {
    let lists = &f.dfg.value_lists;
    let gives = call.args(lists).map(|a| match a {
        BlockArg::Value(v) => Ok(f.dfg.resolve_aliases(v)),
        a => Err(format!("a block is given {a}")),
    });
    Ok(Edge {
        to: call.block(lists),
        gives: gives.collect::<Result<_, _>>()?,
    })
}

/// What `i` says but for its values and its ways, which stand elsewhere.
fn says(mut i: I) -> I {
    let none = Value::new(0);
    match &mut i {
        I::Call { args, .. }
        | I::CallIndirect { args, .. }
        | I::TryCall { args, .. }
        | I::TryCallIndirect { args, .. }
        | I::MultiAry { args, .. } => *args = ir::ValueList::new(),
        I::BranchTable { arg, table, .. } => (*arg, *table) = (none, ir::JumpTable::new(0)),
        // (the lists that it takes are its values)
        i => (i.arguments_mut(&mut ir::ValueListPool::new())).fill(none),
    }
    i
}

/// `f` as the check reads it.
pub(super) fn read(f: &Function) -> Result<Func, String> {
    let mut blocks = vec![None; f.dfg.num_blocks()];
    let of = |v: &Value| f.dfg.resolve_aliases(*v);
    for b in f.layout.blocks() {
        let mut insts: Vec<Inst> = (f.layout.block_insts(b))
            .map(|i| Inst {
                id: (says(f.dfg.insts[i]), f.dfg.ctrl_typevar(i)),
                kind: kind(f.dfg.insts[i].opcode()),
                reads: f.dfg.inst_args(i).iter().map(of).collect(),
                writes: f.dfg.inst_results(i).into(),
            })
            .collect();
        let end = insts.pop().ok_or(format!("{b} is empty"))?;
        let ends = f.layout.last_inst(b).map(|i| &f.dfg.insts[i]);
        let ways = || -> Result<Vec<Edge>, String> {
            let to =
                ends.map(|i| i.branch_destination(&f.dfg.jump_tables, &f.dfg.exception_tables));
            { to }
                .into_iter()
                .flatten()
                .map(|call| edge(f, call))
                .collect()
        };
        let last = match ends {
            Some(I::Jump { destination, .. }) => Last::Jump(edge(f, destination)?),
            Some(I::Brif {
                arg,
                blocks: [yes, no],
                ..
            }) => Last::Branch(of(arg), edge(f, yes)?, edge(f, no)?),
            Some(I::MultiAry {
                opcode: O::Return, ..
            }) => Last::Ret(end.reads.into_vec()),
            _ => Last::Other(end, ways()?),
        };
        blocks[b.index()] = Some(Body {
            params: f.dfg.block_params(b).to_vec(),
            insts,
            last,
        });
    }
    let entry = f.layout.entry_block().ok_or("a function without a block")?;
    Ok(Func { entry, blocks })
}

/// Whose values the values that only the new function has are (`Choices.nameOf`): the latest first.
type Names = Vec<(Value, Value)>;

fn name_of(extra: &FxSet<Value>, names: &Names, v: Value) -> Option<Value> {
    if !extra.contains(&v) {
        return Some(v);
    }
    names.iter().rev().find(|n| n.0 == v).map(|n| n.1)
}

/// What the instructions `es` of the new function give where the condition `c` is `yes`, and the old one has `is` on that way
/// (`Choices.follow`).
fn follow(
    extra: &FxSet<Value>,
    c: Value,
    yes: bool,
    es: &[Inst],
    mut is: &[Inst],
) -> Option<Names> {
    let mut names = Names::new();
    for e in es {
        if is.first() == Some(e) {
            if !(e.reads.iter()).all(|r| name_of(extra, &names, *r) == Some(*r)) {
                return None;
            }
            is = &is[1..];
            names.extend(e.writes.iter().rev().map(|w| (*w, *w)));
        } else if let (Kind::Choice, [of, a, b], [v]) = (e.kind, &e.reads[..], &e.writes[..])
            && let Some(u) = name_of(extra, &names, if yes { *a } else { *b })
            && *of == c
        {
            names.push((*v, u));
        }
    }
    is.is_empty().then_some(names)
}

/// Whether the new function's block ends as the old one's (`Choices.goesOn`).
fn goes_on(extra: &FxSet<Value>, names: &Names, old: &Last, new: &Last) -> bool {
    let same = |old: &[Value], new: &[Value]| {
        let name = |v: &Value| name_of(extra, names, *v);
        new.iter().map(name).eq(old.iter().map(|v| Some(*v)))
    };
    match (old, new) {
        (Last::Jump(e), Last::Jump(n)) => e.to == n.to && same(&e.gives, &n.gives),
        (Last::Ret(e), Last::Ret(n)) => same(e, n),
        _ => false,
    }
}

/// Whether the new function, which does `es` and ends its block with `last`, stands where the old one does that goes the way `e`
/// (`Choices.way`).
fn way(
    (old, extra): (&Func, &FxSet<Value>),
    (c, yes): (Value, bool),
    (es, last): (&[Inst], &Last),
    e: &Edge,
) -> bool {
    let ends = |is: &[Inst], old: &Last| {
        let names = follow(extra, c, yes, es, is);
        names.is_some_and(|names| goes_on(extra, &names, old, last))
    };
    let own = |b: &Body| {
        let computes = b.insts.iter().all(|i| i.kind != Kind::Other);
        b.params.is_empty() && computes && ends(&b.insts, &b.last)
    };
    ends(&[], &Last::Jump(e.clone())) || old.block(e.to).is_some_and(own)
}

/// Whether the block `new` does what `b` of the old function does, and the block on the way behind it (`Choices.blockOk`).
fn block_ok(old: &Func, extra: &FxSet<Value>, b: &Body, new: &Body) -> bool {
    let free = |vs: &[Value]| !vs.iter().any(|v| extra.contains(v));
    let edge_is_free = |e: &Edge| free(&e.gives);
    if b.params != new.params || !b.insts.iter().all(|i| free(&i.reads)) {
        return false;
    }
    if b.insts == new.insts && b.last == new.last {
        return match &b.last {
            Last::Jump(e) => edge_is_free(e),
            Last::Branch(c, yes, no) => free(&[*c]) && edge_is_free(yes) && edge_is_free(no),
            Last::Ret(vs) => free(vs),
            Last::Other(i, next) => free(&i.reads) && next.iter().all(edge_is_free),
        };
    }
    let Last::Branch(c, yes, no) = &b.last else {
        return false;
    };
    let Some(es) = new.insts.strip_prefix(&b.insts[..]) else {
        return false;
    };
    let mut written = FxSet::default();
    let new_values = es.iter().flat_map(|e| &e.writes);
    let once = |v: &Value| extra.contains(v) && written.insert(*v);
    free(&[*c])
        && es.iter().all(|e| e.kind != Kind::Other)
        && { new_values }.all(once)
        && way((old, extra), (*c, true), (es, &new.last), yes)
        && way((old, extra), (*c, false), (es, &new.last), no)
}

/// Whether `new` does what `old` does (`Choices.check`).
pub(super) fn check(old: &Func, new: &Func) -> bool {
    // (`Choices.extraOf`)
    let extra: FxSet<Value> = (old.blocks.iter().zip(&new.blocks))
        .filter_map(|(b, n)| {
            let (b, n) = (b.as_ref()?, n.as_ref()?);
            (b.insts != n.insts).then(|| n.insts.iter().skip(b.insts.len()))
        })
        .flat_map(|es| es.flat_map(|e| e.writes.iter().copied()))
        .collect();
    let there = |e: &Edge| new.block(e.to).is_some();
    let ok = |(j, n): (usize, &Option<Body>)| {
        let Some(n) = n else {
            return true;
        };
        let same = old.blocks[j]
            .as_ref()
            .is_some_and(|b| block_ok(old, &extra, b, n));
        same && match &n.last {
            Last::Jump(e) => there(e),
            Last::Branch(_, yes, no) => there(yes) && there(no),
            Last::Ret(_) => true,
            Last::Other(_, next) => next.iter().all(there),
        }
    };
    new.entry == old.entry
        && new.block(new.entry).is_some()
        && new.blocks.len() <= old.blocks.len()
        && new.blocks.iter().enumerate().all(ok)
}

/// Where a way leads: to a block with the values that it's given, or back to the caller with these.
struct Way {
    to: Option<Block>,
    values: Vec<Value>,
    /// The block of its own that it goes through, and how many instructions it computes there.
    through: Option<Block>,
    computed: usize,
}

/// A block that ends on a choice, its condition, and the two ways.
struct Choice {
    at: Block,
    of: Value,
    yes: Way,
    no: Way,
}

/// Where `call` leads. `once`: whether a block is entered by one way alone.
fn way_of(f: &Function, call: &BlockCall, once: &dyn Fn(Block) -> bool) -> Option<Way> {
    let direct = || {
        let e = edge(f, call).ok()?;
        Some(Way {
            to: Some(e.to),
            values: e.gives,
            through: None,
            computed: 0,
        })
    };
    let b = call.block(&f.dfg.value_lists);
    if !once(b) || !f.dfg.block_params(b).is_empty() || f.layout.is_cold(b) {
        return direct();
    }
    let last = f.layout.last_inst(b)?;
    let mut computed = 0;
    for i in f.layout.block_insts(b).filter(|i| *i != last) {
        let op = f.dfg.insts[i].opcode();
        if kind(op) == Kind::Other {
            return direct();
        }
        computed += usize::from(op != O::Iconst);
    }
    let (to, values) = match &f.dfg.insts[last] {
        I::Jump { destination, .. } => {
            let e = edge(f, destination).ok()?;
            (Some(e.to), e.gives)
        }
        I::MultiAry {
            opcode: O::Return, ..
        } => {
            let of = |v: &Value| f.dfg.resolve_aliases(*v);
            (None, f.dfg.inst_args(last).iter().map(of).collect())
        }
        _ => return direct(),
    };
    Some(Way {
        to,
        values,
        through: Some(b),
        computed,
    })
}

/// The choice of the block `at`, if that ends on one which is cheaper than a branch that the machine doesn't foretell.
fn choice(f: &Function, at: Block, once: &dyn Fn(Block) -> bool) -> Option<Choice> {
    let I::Brif { arg, blocks, .. } = &f.dfg.insts[f.layout.last_inst(at)?] else {
        return None;
    };
    let (yes, no) = (way_of(f, &blocks[0], once)?, way_of(f, &blocks[1], once)?);
    if yes.to != no.to || yes.values.len() != no.values.len() {
        return None;
    }
    let is_word = |v: &Value| {
        let ty = f.dfg.value_type(*v);
        ty.is_int() && ty.bits() <= 64
    };
    let pairs = yes.values.iter().zip(&no.values);
    let mut chosen = 0;
    let words = pairs.filter(|(a, b)| a != b).all(|(a, _)| {
        chosen += 1;
        is_word(a)
    });
    let cheap = yes.computed + no.computed <= MOST_COMPUTED && chosen <= MOST_CHOSEN;
    let of = f.dfg.resolve_aliases(*arg);
    (words && cheap).then_some(Choice { at, of, yes, no })
}

fn find(f: &Function) -> Vec<Choice> {
    let hot = f.layout.blocks().filter(|b| !f.layout.is_cold(*b));
    // (most functions have none, whoever enters their blocks)
    let maybe: Vec<Block> = hot.filter(|b| choice(f, *b, &|_| true).is_some()).collect();
    if maybe.is_empty() {
        return Vec::new();
    }
    let mut entered: SecondaryMap<Block, u32> = SecondaryMap::new();
    for i in f.layout.blocks().filter_map(|b| f.layout.last_inst(b)) {
        let to = f.dfg.insts[i].branch_destination(&f.dfg.jump_tables, &f.dfg.exception_tables);
        (to.iter()).for_each(|call| entered[call.block(&f.dfg.value_lists)] += 1);
    }
    let once = |b| entered[b] == 1;
    (maybe.into_iter().filter_map(|b| choice(f, b, &once))).collect()
}

/// Writes `choices` into `f`: what both ways compute goes before the end of the block, then what is chosen, and the ways' own blocks go.
fn propose(f: &mut Function, choices: Vec<Choice>) {
    for Choice { at, of, yes, no } in choices {
        let end = f.layout.last_inst(at).expect("a block that ends");
        for own in [yes.through, no.through].into_iter().flatten() {
            let last = f.layout.last_inst(own).expect("a block that ends");
            let insts: Vec<ir::Inst> = f.layout.block_insts(own).filter(|i| *i != last).collect();
            for i in insts {
                f.layout.remove_inst(i);
                f.layout.insert_inst(i, end);
            }
            f.layout.remove_block_and_insts(own);
        }
        let mut at = FuncCursor::new(f).at_inst(end);
        let chosen: Vec<Value> = (yes.values.iter().zip(&no.values))
            .map(|(a, b)| {
                if a == b {
                    *a
                } else {
                    at.ins().select(of, *a, *b)
                }
            })
            .collect();
        match yes.to {
            Some(to) => {
                let chosen: Vec<BlockArg> = chosen.into_iter().map(BlockArg::Value).collect();
                at.ins().jump(to, &chosen);
            }
            None => {
                at.ins().return_(&chosen);
            }
        }
        f.layout.remove_inst(end);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_codegen::ir::condcodes::IntCC;
    use cranelift_codegen::ir::types::{F64, I64};
    use cranelift_codegen::ir::{AbiParam, MemFlagsData, Type};
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch};

    fn target() -> cranelift_codegen::isa::TargetFrontendConfig {
        super::super::isa_of(true, false).unwrap().frontend_config()
    }

    /// What a way computes of the function's three parameters.
    type Computes<'a> = &'a dyn Fn(&mut FunctionBuilder, [Value; 3]) -> Vec<Value>;

    /// A function of three words that asks whether the first two are equal, computes `yes` or `no`, and gives a word made of what it has
    /// then behind both ways; or, `at_once`, returns that on each way.
    fn asks(of: Type, yes: Computes, no: Computes, at_once: bool) -> Function {
        let mut f = Function::new();
        f.signature.params.extend([AbiParam::new(I64); 3]);
        let mut fctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut f, &mut fctx);
        let [entry, on_yes, on_no, behind] = [(); 4].map(|()| b.create_block());
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let params = [0, 1, 2].map(|k| b.block_params(entry)[k]);
        let same = b.ins().icmp(IntCC::Equal, params[0], params[1]);
        b.ins().brif(same, on_yes, &[], on_no, &[]);
        let mut results = 0;
        for (way, computes) in [(on_yes, yes), (on_no, no)] {
            b.switch_to_block(way);
            let has = computes(&mut b, params);
            results = has.len();
            if at_once {
                b.ins().return_(&has);
            } else {
                let has: Vec<BlockArg> = has.into_iter().map(BlockArg::Value).collect();
                b.ins().jump(behind, &has);
            }
        }
        if !at_once {
            b.switch_to_block(behind);
            let has: Vec<Value> = (0..results)
                .map(|_| b.append_block_param(behind, of))
                .collect();
            b.ins().return_(&has);
        }
        b.seal_all_blocks();
        b.finalize(target());
        f
    }

    fn third(_: &mut FunctionBuilder, [_, _, c]: [Value; 3]) -> Vec<Value> {
        vec![c]
    }

    fn one_more(b: &mut FunctionBuilder, [_, _, c]: [Value; 3]) -> Vec<Value> {
        vec![b.ins().iadd_imm_s(c, 1)]
    }

    fn opcodes(f: &Function) -> Vec<O> {
        let insts = f.layout.blocks().flat_map(|b| f.layout.block_insts(b));
        insts.map(|i| f.dfg.insts[i].opcode()).collect()
    }

    /// The function before and after the choices written into it.
    fn made(mut f: Function) -> (Func, Func, Vec<O>) {
        let old = read(&f).unwrap();
        make(&mut f).unwrap();
        (old, read(&f).unwrap(), opcodes(&f))
    }

    /// spec 015 FR111: what two ways compute of words is chosen from without a branch, where they meet and where they return.
    #[test]
    fn a_choice_between_words_needs_no_branch() {
        for at_once in [false, true] {
            let (_, _, ops) = made(asks(I64, &one_more, &third, at_once));
            assert!(
                ops.contains(&O::Select) && !ops.contains(&O::Brif),
                "{ops:?}"
            );
        }
        // (a word that both ways have isn't chosen)
        let both: Computes = &|b, p| [one_more(b, p), vec![p[0]]].concat();
        let other: Computes = &|_, p| vec![p[2], p[0]];
        let (_, _, ops) = made(asks(I64, both, other, false));
        assert_eq!(ops.iter().filter(|op| **op == O::Select).count(), 1);
    }

    /// spec 015 FR111: a way that does more than compute a few words keeps its branch: one that reads or writes memory, may raise, computes
    /// more than the machine does while it finds out that it went the wrong way, has more to choose, or no words.
    #[test]
    fn what_does_more_than_compute_a_few_words_keeps_its_branch() {
        let plain = MemFlagsData::new();
        let loads: Computes = &|b, [_, _, c]| vec![b.ins().load(I64, plain, c, 0)];
        let stores: Computes = &|b, [_, a, c]| {
            b.ins().store(plain, a, c, 0);
            vec![c]
        };
        let raises: Computes = &|b, [_, a, c]| vec![b.ins().udiv(a, c)];
        let long: Computes = &|b, [_, a, c]| {
            let c = (0..5).fold(c, |c, _| b.ins().imul(c, a));
            vec![c]
        };
        let three: Computes = &|_, [a, b, c]| vec![a, b, c];
        let turned: Computes = &|_, [a, b, c]| vec![b, c, a];
        let floats =
            |k: i64| move |b: &mut FunctionBuilder, _: [Value; 3]| vec![b.ins().f64const(k as f64)];
        for (of, yes, no) in [
            (I64, loads, &third as Computes),
            (I64, stores, &third),
            (I64, &third, raises),
            (I64, long, &third),
            (I64, three, turned),
            (F64, &floats(1), &floats(2)),
        ] {
            let f = asks(of, yes, no, false);
            let before = opcodes(&f);
            let (_, _, after) = made(f);
            assert_eq!(before, after);
        }
    }

    /// spec 048 FR13: what isn't the choice between what the two ways give is refused: each rule of the check for itself.
    #[test]
    fn what_is_no_choice_between_the_two_ways_is_refused() {
        let twice: Computes = &|b, [_, a, c]| {
            let sum = b.ins().iadd(a, c);
            vec![b.ins().imul(sum, c)]
        };
        let (old, new, _) = made(asks(I64, twice, &one_more, false));
        assert!(check(&old, &new) && check(&old, &old));
        let from = old.block(new.entry).unwrap().insts.len();
        let has = |k: Kind| {
            let all = &new.block(new.entry).unwrap().insts;
            (from..all.len()).find(|&i| all[i].kind == k).unwrap()
        };
        let (total, choice) = (has(Kind::Total), has(Kind::Choice));
        let refused = |what: &str, change: &dyn Fn(&mut Body)| {
            let mut bad = new.clone();
            change(bad.blocks[new.entry.index()].as_mut().unwrap());
            assert!(!check(&old, &bad), "{what}");
        };
        refused("the other way's word", &|b| {
            b.insts[choice].reads.swap(1, 2)
        });
        refused("another condition", &|b| {
            b.insts[choice].reads[0] = b.params[0]
        });
        refused("another word", &|b| b.insts[choice].reads[1] = b.params[0]);
        refused("an instruction is missing", &|b| _ = b.insts.remove(total));
        refused("one reads something else", &|b| {
            b.insts[total].reads[0] = b.params[0]
        });
        refused("one that may do anything", &|b| {
            b.insts[total].kind = Kind::Other
        });
        refused("two write one value", &|b| {
            b.insts[choice].writes[0] = b.insts[total].writes[0]
        });
        refused("what was there before is another", &|b| {
            b.insts.swap(0, total)
        });
        refused("the block behind gets another word", &|b| {
            let given = b.params[2];
            let Last::Jump(e) = &mut b.last else { panic!() };
            e.gives[0] = given;
        });
        refused("it goes on elsewhere", &|b| {
            let Last::Jump(e) = &mut b.last else { panic!() };
            e.to = new.entry;
        });
        refused("other parameters", &|b| b.params.swap(0, 1));
        // a value of the new function alone is read where the old one has none
        let mut bad = new.clone();
        let extra = new.block(new.entry).unwrap().insts[choice].writes[0];
        let behind = bad.blocks.iter_mut().flatten().last().unwrap();
        behind.last = Last::Ret(vec![extra]);
        assert!(!check(&old, &bad), "a value from nowhere");
        // the function begins elsewhere; a way leads to no block; a block that the old one doesn't have
        let mut bad = new.clone();
        bad.entry = Block::new(3);
        assert!(!check(&old, &bad), "it begins elsewhere");
        let mut bad = new.clone();
        bad.blocks[3] = None;
        assert!(!check(&old, &bad), "a way to no block");
        let mut bad = new.clone();
        bad.blocks.push(bad.blocks[3].clone());
        assert!(!check(&old, &bad), "one block more");
    }

    /// spec 048 FR14: the second judge finds what's planted, and what it finds the check refuses.
    #[test]
    fn a_planted_fault_is_found_and_refused() {
        let sum: Computes = &|b, [a, _, c]| vec![b.ins().iadd(a, c)];
        let (old, new, _) = made(asks(I64, sum, &one_more, false));
        let lines = faults::lines(&old, &new);
        assert!(lines.starts_with("none right yes "), "{lines}");
        let planted: Vec<Vec<&str>> = lines
            .lines()
            .skip(1)
            .map(|l| l.splitn(4, ' ').take(3).collect())
            .collect();
        assert!(planted.iter().filter(|l| l[1] == "stray").count() > 4);
        assert!(
            !planted.iter().any(|l| l[1..] == ["stray", "yes"]),
            "{planted:?}"
        );
    }

    /// spec 015 FR111: a block that more than one way enters stays for the others.
    #[test]
    fn a_block_that_others_enter_stays() {
        let mut f = Function::new();
        f.signature.params.extend([AbiParam::new(I64); 2]);
        let mut fctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut f, &mut fctx);
        let blocks: Vec<Block> = (0..5).map(|_| b.create_block()).collect();
        b.append_block_params_for_function_params(blocks[0]);
        b.switch_to_block(blocks[0]);
        let (x, y) = (b.block_params(blocks[0])[0], b.block_params(blocks[0])[1]);
        let mut to = Switch::new();
        to.set_entry(0, blocks[1]);
        to.set_entry(1, blocks[2]);
        to.emit(&mut b, x, blocks[3]);
        b.switch_to_block(blocks[1]);
        let less = b.ins().icmp(IntCC::UnsignedLessThan, x, y);
        b.ins().brif(less, blocks[2], &[], blocks[3], &[]);
        let r = b.append_block_param(blocks[4], I64);
        for (k, way) in [(2, blocks[2]), (3, blocks[3])] {
            b.switch_to_block(way);
            let v = b.ins().iadd_imm_s(y, k);
            b.ins().jump(blocks[4], &[v.into()]);
        }
        b.switch_to_block(blocks[4]);
        b.ins().return_(&[r]);
        b.seal_all_blocks();
        b.finalize(target());
        let before = opcodes(&f);
        make(&mut f).unwrap();
        assert_eq!(before, opcodes(&f));
    }
}
