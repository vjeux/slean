//! spec 015 FR119: tests of numbers whose answer is known. A natural number that's small has its tag, and whatever works with one asks for it; what
//! takes one away asks whether the number was 0, though the loop's own test has just said that it isn't. Of what each block knows of its words
//! ([`facts`]) follows what is left out: a branch that always goes one way is a jump, a choice that's decided is one of its two words, and a
//! difference that nobody asks whether it's below 0 is a plain one. And a loop that asks for a number's tag on each turn gets a copy for small
//! numbers, which are asked for once, before it: with a number that isn't small it's the loop as it was.
//!
//! [`find`] says what can go, [`write()`] writes it into Cranelift's function, and [`check`] holds what came of it against the function as it was: that is
//! `Known.Ctx.check` of `proofs/known/Known.lean`, rule by rule on the same data ([`super::choices::read`]), which is proved there: the two do
//! the same. What it refuses stays as it was (spec 048 FR19), and so does what Cranelift's verifier refuses.
#![forbid(unsafe_code)]

mod check;
mod facts;
mod faults;

use std::collections::BTreeSet;

use cranelift_codegen::cursor::{Cursor as _, FuncCursor};
use cranelift_codegen::dominator_tree::DominatorTree;
use cranelift_codegen::entity::EntityRef as _;
use cranelift_codegen::flowgraph::ControlFlowGraph;
use cranelift_codegen::ir::{
    self, Block, BlockArg, Function, InstBuilder as _, InstructionData as I, Opcode as O, Value,
    ValueDef, types,
};
use cranelift_codegen::isa::TargetIsa;
use cranelift_codegen::verifier::verify_function;

use super::choices::{self, Body, Edge, Func, Inst, Kind, Last};
use crate::code::{FxMap, FxSet};
use check::{Check, Facts, Op, Stands, Widths, op};
use facts::{Fact, parity};

/// The most instructions of a loop that gets a copy, and of all of them in a function.
const MOST_COPIED: usize = 400;
const MOST_COPIES: usize = 1200;

/// How much a copy of a loop with loops in it has to leave out of what's around these, if it leaves nothing out of them: it may cost them a
/// register. (Two programs say where the bound is: a lookup in a tree, 1, was 3% slower with a copy, `nqueens`, 4, is 8% faster.)
const LEAST_AROUND: usize = 2;

/// The most blocks of a function that is looked at.
const MOST_BLOCKS: usize = 2000;

/// How often what's known at a block may get less before nothing is known any more of the bound that moves.
const PATIENCE: u32 = 6;

/// Leaves out of `f` what is known. `Err`: the check refused what came of it, and `f` is as it was.
pub(super) fn make(f: &mut Function, isa: &dyn TargetIsa) -> Result<(), String> {
    if !is_worth_it(f) {
        return Ok(());
    }
    let (mut old, mut left) = (choices::read(f)?, MOST_COPIES);
    while let Some(found) = find(f, &old, &mut left) {
        old = choices::or_as_it_was(f, |f, before| {
            let (extra, stands) = write(f, &found);
            let (new, widths) = (choices::read(f)?, widths(f));
            let check = Check {
                old: &old,
                new: &new,
                extra: &extra,
                widths: &widths,
                stands: &stands,
            };
            if let Some(log) = slean_base::log("known") {
                log.write(&faults::lines(&check));
            }
            if !check.right() {
                return Err("they differ".into());
            }
            is_taken(before, f, isa).map(|()| new)
        })?;
        if !found.has_more {
            break;
        }
    }
    Ok(())
}

/// Whether Cranelift takes `new`, made of `old`, and has the same of all that isn't in its blocks. The check doesn't read either: it knows how wide a
/// value is and not its type, and an instruction by what it says, which may be the number of something in one of the function's tables.
fn is_taken(old: &Function, new: &Function, isa: &dyn TargetIsa) -> Result<(), String> {
    if !has_the_same(old, new) {
        return Err("they differ outside their blocks".into());
    }
    verify_function(new, isa).map_err(|e| format!("Cranelift doesn't take it: {e}"))
}

/// Whether both have the same of what an instruction names by a number: how the function is called, its stack slots, the functions that it calls and
/// how, its constants, and what is said of its memory. (The ways of a jump table are its block's, which the check reads. Stack maps, places in a
/// source, marks for a debugger and names of values aren't compared: slean's code has none.)
fn has_the_same(old: &Function, new: &Function) -> bool {
    let (d, e) = (&old.dfg, &new.dfg);
    old.signature == new.signature
        && old.sized_stack_slots == new.sized_stack_slots
        && old.dynamic_stack_slots == new.dynamic_stack_slots
        && old.global_values == new.global_values
        && old.stack_limit == new.stack_limit
        && old.params.user_named_funcs() == new.params.user_named_funcs()
        && d.signatures == e.signatures
        && d.ext_funcs == e.ext_funcs
        && d.constants == e.constants
        && d.immediates == e.immediates
        && d.exception_tables == e.exception_tables
        && d.dynamic_types == e.dynamic_types
        && d.mem_flags == e.mem_flags
        && d.alias_regions == e.alias_regions
}

/// Whether there is what this is for: within a loop, and not as a rare case, a test of a number's tag, where one that isn't small is rare, or an
/// operation that says whether it had room.
fn is_worth_it(f: &Function) -> bool {
    if f.dfg.num_blocks() > MOST_BLOCKS {
        return false;
    }
    let calls = |i: ir::Inst| {
        let to = f.dfg.insts[i].branch_destination(&f.dfg.jump_tables, &f.dfg.exception_tables);
        to.iter().map(|call| call.block(&f.dfg.value_lists))
    };
    let asks = |b: Block| {
        let over = |i| matches!(f.dfg.insts[i].opcode(), O::UsubOverflow | O::UaddOverflow);
        let end = f.layout.last_inst(b);
        let tested = end.is_some_and(|end| match f.dfg.insts[end] {
            I::Brif { arg, blocks, .. } => {
                f.layout.is_cold(blocks[1].block(&f.dfg.value_lists)) && !tags(f, arg).is_empty()
            }
            _ => false,
        });
        tested || f.layout.block_insts(b).any(over)
    };
    // (a loop is what lies between where it begins and where a way goes back to it)
    let mut places = vec![usize::MAX; f.dfg.num_blocks()];
    let mut last_asked = None;
    for (k, b) in f
        .layout
        .blocks()
        .filter(|b| !f.layout.is_cold(*b))
        .enumerate()
    {
        places[b.index()] = k;
        if asks(b) {
            last_asked = Some(k);
        }
        let Some((asked, end)) = last_asked.zip(f.layout.last_inst(b)) else {
            continue;
        };
        if calls(end).any(|to| places[to.index()] <= asked) {
            return true;
        }
    }
    false
}

/// The numbers whose tags `c` asks for, all at once, if that's what it is.
fn tags(f: &Function, c: Value) -> Vec<Value> {
    let made = |v: Value| match f.dfg.value_def(f.dfg.resolve_aliases(v)) {
        ValueDef::Result(i, 0) => Some(f.dfg.insts[i]),
        _ => None,
    };
    let and = |v: Value| match made(v)? {
        I::Binary {
            opcode: O::Band,
            args,
        } => Some(args),
        _ => None,
    };
    let is_one = |v: Value| matches!(made(v), Some(I::UnaryImm { opcode: O::Iconst, imm }) if imm.bits() == 1);
    let (mut all, mut found) = match and(c) {
        Some([a, one]) if is_one(one) && f.dfg.value_type(a) == types::I64 => (vec![a], vec![]),
        _ => return Vec::new(),
    };
    while let Some(v) = all.pop() {
        match and(v) {
            Some(args) => all.extend(args),
            None => found.push(f.dfg.resolve_aliases(v)),
        }
    }
    found
}

fn widths(f: &Function) -> Widths {
    let mut all = vec![0; f.dfg.num_values()];
    for v in f.dfg.values() {
        all[v.index()] = f.dfg.value_type(v).bits().try_into().unwrap_or(u8::MAX);
    }
    all
}

/// A block of the function that is made: which of its choices are decided, and for which operand; which of its differences and sums are plain
/// ones, for nobody asks whether they had room; and which way its branch always goes.
#[derive(Default)]
struct Fates {
    chosen: Vec<(usize, usize)>,
    plain: Vec<usize>,
    way: Option<usize>,
}

impl Fates {
    /// How much is left out.
    fn count(&self) -> usize {
        usize::from(self.way.is_some()) + self.chosen.len() + self.plain.len()
    }
}

/// What is known where each block begins that is reached.
type At = FxMap<Block, Facts>;

/// A loop that gets a copy: where it begins, the numbers asked for before it, and what is known in the copy. `within`: its blocks, and those
/// behind it that are only reached through it.
struct Copy {
    head: Block,
    asked: Vec<Value>,
    at: At,
    made: FxMap<Block, Fates>,
    within: Vec<Block>,
}

struct Found {
    at: At,
    made: FxMap<Block, Fates>,
    copies: Vec<Copy>,
    /// Of what the loops with copies give.
    live: Live,
    /// Whether one of the copies has a loop in it, which may ask for other numbers.
    has_more: bool,
}

/// What can be left out of `f`, which is `old`. `None`: nothing.
fn find(f: &Function, old: &Func, left: &mut usize) -> Option<Found> {
    let cfg = ControlFlowGraph::with_function(f);
    let dom = DominatorTree::with_function(f, &cfg);
    let order: Vec<Block> = dom.cfg_rpo().copied().collect();
    let widths = widths(f);
    let asked = asked_about(f, old, &cfg, &order, &widths);
    let known = Known {
        old,
        widths: &widths,
        order: &order.iter().copied().zip(0..).collect(),
        live: &Live::new(old, &order, &asked),
        steps: &steps(old, &order, &widths, &asked),
    };
    let (at, _) = known.from(old.entry, Facts::default(), &|_| true, false);
    let made = known.fates(&at);
    let (mut copies, mut has_more) = (Vec::<Copy>::new(), false);
    // (a loop before those in it)
    for head in order.iter().copied().filter(|b| at.contains_key(b)) {
        let within = |b: Block| dom.block_dominates(head, b);
        let is_loop = cfg
            .pred_iter(head)
            .any(|p| at.contains_key(&p.block) && within(p.block));
        if !is_loop || head == old.entry || f.layout.is_cold(head) {
            continue;
        }
        if copies.iter().any(|c| dom.block_dominates(c.head, head)) {
            has_more = true;
            continue;
        }
        let blocks: Vec<Block> = order.iter().copied().filter(|b| within(*b)).collect();
        // the numbers that it's given or that were there before it, and whose tags it asks for, one that isn't small being the rare case
        let is_there = |v: &Value| match f.dfg.value_def(*v) {
            ValueDef::Result(i, _) => f.layout.inst_block(i).is_some_and(|b| !within(b)),
            ValueDef::Param(b, _) => b == head || !within(b),
            ValueDef::Union(..) => false,
        };
        let mut asked: Vec<Value> = Vec::new();
        for b in blocks.iter().filter(|b| !f.layout.is_cold(**b)) {
            if let Some(Last::Branch(c, _, no)) = old.block(*b).map(|b| &b.last)
                && made.get(b).is_some_and(|m| m.way.is_none())
                && f.layout.is_cold(no.to)
            {
                asked.extend(tags(f, *c).into_iter().filter(is_there));
            }
        }
        asked.sort_unstable();
        asked.dedup();
        let Some(at) = known.where_small(head, &at[&head], &mut asked, &within) else {
            continue;
        };
        // (a copy that asks on each turn what the loop asks gains nothing: `end` may stay small, where `at & end` is what's asked)
        let fates = known.fates(&at);
        let left_out = |b: &Block| match (fates.get(b), made.get(b)) {
            (Some(is), Some(was)) if !f.layout.is_cold(*b) => {
                is.count().saturating_sub(was.count())
            }
            _ => 0,
        };
        let in_all = |blocks: &FxSet<Block>| blocks.iter().map(left_out).sum::<usize>();
        let (own, inner) = (turn(&cfg, &dom, head), innermost(f, &cfg, &dom, head));
        let least = if inner.len() < own.len() {
            LEAST_AROUND
        } else {
            1
        };
        if in_all(&inner) == 0 && in_all(&own) < least {
            continue;
        }
        let size: usize = at.keys().map(|b| f.layout.block_insts(*b).count()).sum();
        if size <= MOST_COPIED.min(*left) {
            *left -= size;
            copies.push(Copy {
                head,
                asked,
                made: fates,
                at,
                within: blocks,
            });
        }
    }
    // (what's left out of rare cases alone gains nobody anything)
    let gains = |(b, m): (&Block, &Fates)| {
        !f.layout.is_cold(*b) && (m.way.is_some() || m.chosen.len() + m.plain.len() > 0)
    };
    if copies.is_empty() && !made.iter().any(gains) {
        return None;
    }
    // (of what a loop gives with a copy each function has its own)
    let mut own = vec![false; widths.len()];
    let within = copies.iter().flat_map(|c| &c.within);
    for v in within.filter_map(|b| old.block(*b)).flat_map(gives) {
        own[v.index()] = true;
    }
    Some(Found {
        at,
        made,
        copies,
        live: Live::new(old, &order, &own),
        has_more,
    })
}

/// The blocks that a turn of the loop from `head` on may come to.
fn turn(cfg: &ControlFlowGraph, dom: &DominatorTree, head: Block) -> FxSet<Block> {
    let mut all = FxSet::from_iter([head]);
    let before = |b| cfg.pred_iter(b).map(|p| p.block);
    let mut todo: Vec<Block> = before(head).collect();
    while let Some(b) = todo.pop() {
        if dom.block_dominates(head, b) && all.insert(b) {
            todo.extend(before(b));
        }
    }
    all
}

/// The blocks of the loop from `head` on where its time goes: those of the loops in it that have no other one in them, if there are any.
fn innermost(
    f: &Function,
    cfg: &ControlFlowGraph,
    dom: &DominatorTree,
    head: Block,
) -> FxSet<Block> {
    let own = turn(cfg, dom, head);
    let goes_back = |h: Block| cfg.pred_iter(h).any(|p| dom.block_dominates(h, p.block));
    let is_inner = |h: &&Block| **h != head && !f.layout.is_cold(**h) && goes_back(**h);
    let inner: Vec<_> = own
        .iter()
        .filter(is_inner)
        .map(|h| (*h, turn(cfg, dom, *h)))
        .collect();
    if inner.is_empty() {
        return own;
    }
    let has_none = |(h, its): &&(Block, FxSet<Block>)| {
        !(inner.iter()).any(|(other, _)| other != h && its.contains(other))
    };
    inner
        .iter()
        .filter(has_none)
        .flat_map(|(_, its)| its.iter().copied())
        .collect()
}

/// Which values an answer depends on: the conditions of branches and choices, and whatever these are computed from.
fn asked_about(
    f: &Function,
    old: &Func,
    cfg: &ControlFlowGraph,
    order: &[Block],
    t: &Widths,
) -> Vec<bool> {
    let bodies = || order.iter().filter_map(|b| old.block(*b));
    let mut todo: Vec<Value> = Vec::new();
    for b in bodies() {
        if let Last::Branch(c, ..) = b.last {
            todo.push(c);
        }
        let choices = b.insts.iter().filter(|i| i.kind == Kind::Choice);
        todo.extend(choices.map(|i| i.reads[0]));
    }
    let mut asked = vec![false; t.len()];
    while let Some(v) = todo.pop() {
        if std::mem::replace(&mut asked[v.index()], true) {
            continue;
        }
        match f.dfg.value_def(v) {
            ValueDef::Result(i, _) => {
                let args = f.dfg.inst_args(i);
                if op(t, &(f.dfg.insts[i], f.dfg.ctrl_typevar(i)), args) != Op::Other {
                    todo.extend(args.iter().map(|v| f.dfg.resolve_aliases(*v)));
                }
            }
            ValueDef::Param(b, k) => {
                let from = cfg.pred_iter(b).filter_map(|p| old.block(p.block));
                let ways = from.flat_map(|b| edges(&b.last)).filter(|e| e.to == b);
                todo.extend(ways.filter_map(|e| e.gives.get(k)));
            }
            ValueDef::Union(..) => {}
        }
    }
    asked
}

fn edges(last: &Last) -> Vec<&Edge> {
    match last {
        Last::Jump(e) => vec![e],
        Last::Branch(_, yes, no) => vec![yes, no],
        Last::Ret(_) => Vec::new(),
        Last::Other(_, es) => es.iter().collect(),
    }
}

/// The instructions of each block that matter: those that give what's `asked` about, choices, and those that say whether they had room.
fn steps(old: &Func, order: &[Block], t: &Widths, asked: &[bool]) -> Vec<Vec<usize>> {
    let mut all = vec![Vec::new(); old.blocks.len()];
    for b in order {
        let insts = old.block(*b).map_or(&[][..], |b| &b.insts);
        let matters = |i: &Inst| {
            i.writes.iter().any(|w| asked[w.index()])
                || i.kind == Kind::Choice
                || matches!(op(t, &i.id, &i.reads), Op::SubOver | Op::AddOver)
        };
        all[b.index()] = (0..insts.len()).filter(|k| matters(&insts[*k])).collect();
    }
    all
}

/// Which values each block, or one behind it, reads and another one gives.
struct Live {
    /// The values that this is about, and each one's place among them.
    values: Vec<Value>,
    places: Vec<u32>,
    /// For each block a bit for each of them.
    words: usize,
    bits: Vec<u64>,
}

const NONE: u32 = u32::MAX;

impl Live {
    /// Of the values of `f` that `matter`. `order`: its blocks, one behind those that lead to it.
    fn new(f: &Func, order: &[Block], matter: &[bool]) -> Live {
        let mut places = vec![NONE; matter.len()];
        let mut values = Vec::new();
        for (k, _) in matter.iter().enumerate().filter(|(_, m)| **m) {
            places[k] = values.len() as u32;
            values.push(Value::new(k));
        }
        let words = values.len().div_ceil(64);
        let mut live = Live {
            values,
            places,
            words,
            bits: vec![0; words * f.blocks.len()],
        };
        let (mut now, mut changed) = (vec![0; words], words > 0);
        while changed {
            changed = false;
            for b in order.iter().rev() {
                let Some(body) = f.block(*b) else {
                    continue;
                };
                now.fill(0);
                for to in edges(&body.last) {
                    let its = &live.bits[live.of(to.to)];
                    now.iter_mut().zip(its).for_each(|(n, its)| *n |= its);
                }
                live.set(&mut now, reads(body, None).into_iter(), true);
                live.set(&mut now, gives(body), false);
                let at = live.of(*b);
                if live.bits[at.clone()] != now[..] {
                    live.bits[at].copy_from_slice(&now);
                    changed = true;
                }
            }
        }
        live
    }

    fn of(&self, b: Block) -> std::ops::Range<usize> {
        b.index() * self.words..(b.index() + 1) * self.words
    }

    fn set(&self, bits: &mut [u64], values: impl Iterator<Item = Value>, is: bool) {
        for at in values
            .map(|v| self.places[v.index()])
            .filter(|at| *at != NONE)
        {
            let bit = 1 << (at % 64);
            let word = &mut bits[at as usize / 64];
            *word = if is { *word | bit } else { *word & !bit };
        }
    }

    fn has(&self, b: Block, v: Value) -> bool {
        let at = self.places.get(v.index()).copied().unwrap_or(NONE);
        at != NONE && self.bits[self.of(b)][at as usize / 64] >> (at % 64) & 1 == 1
    }

    /// All of them that `b` or one behind it reads and another one gives.
    fn at(&self, b: Block) -> impl Iterator<Item = Value> {
        self.bits[self.of(b)]
            .iter()
            .enumerate()
            .flat_map(move |(k, word)| {
                let mut word = *word;
                std::iter::from_fn(move || {
                    let bit = (word != 0).then(|| word.trailing_zeros() as usize)?;
                    word &= word - 1;
                    Some(self.values[64 * k + bit])
                })
            })
    }
}

/// The values that a block gives.
fn gives(b: &Body) -> impl Iterator<Item = Value> {
    let last = match &b.last {
        Last::Other(i, _) => &i.writes[..],
        _ => &[],
    };
    let insts = b.insts.iter().flat_map(|i| &i.writes);
    b.params.iter().chain(insts).chain(last).copied()
}

/// The values that a block reads, once it is as `made` says.
fn reads(b: &Body, made: Option<&Fates>) -> Vec<Value> {
    let mut all = Vec::new();
    for (k, i) in b.insts.iter().enumerate() {
        match made.and_then(|m| m.chosen.iter().find(|c| c.0 == k)) {
            Some((_, n)) => all.push(i.reads[*n]),
            None => all.extend(&i.reads),
        }
    }
    let way = made.and_then(|m| m.way);
    match &b.last {
        Last::Jump(e) => all.extend(&e.gives),
        Last::Ret(vs) => all.extend(vs),
        Last::Branch(c, yes, no) => {
            all.extend(way.is_none().then_some(c));
            let goes = [yes, no].into_iter().enumerate();
            let goes = goes.filter(|(k, _)| way.is_none_or(|w| w == *k));
            all.extend(goes.flat_map(|(_, e)| &e.gives));
        }
        Last::Other(i, es) => {
            all.extend(&i.reads);
            all.extend(es.iter().flat_map(|e| &e.gives));
        }
    }
    all
}

/// Finds out what is known in the function `old`, block by block, until nothing changes.
struct Known<'a> {
    old: &'a Func,
    widths: &'a Widths,
    /// Each block's place in an order in which it comes behind those that lead to it, but for the ways back of loops.
    order: &'a FxMap<Block, u32>,
    live: &'a Live,
    steps: &'a [Vec<usize>],
}

impl Known<'_> {
    /// The instructions of `b` that matter, by their numbers.
    fn steps<'b>(&self, b: Block, body: &'b Body) -> impl Iterator<Item = (usize, &'b Inst)> {
        self.steps[b.index()].iter().map(|k| (*k, &body.insts[*k]))
    }

    /// The ways out of `b` that may be gone, with what's known on each; `at`: where it begins.
    fn ways<'b>(&self, b: Block, body: &'b Body, at: &Facts) -> Vec<(&'b Edge, Facts)> {
        let (t, mut s) = (self.widths, at.clone());
        self.steps(b, body).for_each(|(_, i)| s.after(t, i));
        match &body.last {
            Last::Jump(e) => vec![(e, s)],
            Last::Ret(_) => Vec::new(),
            // (it gives nothing that anything is known of)
            Last::Other(_, es) => es.iter().map(|e| (e, s.clone())).collect(),
            Last::Branch(c, yes, no) => {
                let on = |is, e| Some((e, s.on(t, &body.insts, *c, is)?));
                [on(true, yes), on(false, no)]
                    .into_iter()
                    .flatten()
                    .collect()
            }
        }
    }

    /// What is known where the block begins that `e` leads to, `s` being known where it comes from.
    fn entered(&self, e: &Edge, s: &Facts) -> Facts {
        let params = self.old.block(e.to).map_or(&[][..], |b| &b.params);
        // (its parameters aren't among them)
        let kept = s.all().iter().filter(|(v, _)| self.live.has(e.to, *v));
        let mut new = Facts::new(kept.copied().collect());
        for (p, v) in params.iter().zip(&e.gives) {
            if let Some(f) = s.get(*v) {
                new.put(*p, Some(f));
            }
        }
        new
    }

    /// What is known by `was` and by `new` alike. `at_once`: a bound that moves is given up.
    fn both(&self, was: &Facts, new: &Facts, at_once: bool) -> Facts {
        let both = was.all().iter().filter_map(|(v, f)| {
            let any = facts::any(check::bits(self.widths, *v));
            let mut g = f.either(&new.get(*v)?);
            if at_once && g.lo != f.lo {
                g.lo = any.lo;
            }
            if at_once && g.hi != f.hi {
                g.hi = any.hi;
            }
            (g != any).then(|| (*v, g.tidy()))
        });
        Facts::new(both.collect())
    }

    /// What is known at each block that's reached from `from`, where `begins` is; and what is known where a way comes back to it, if the ways
    /// back aren't to be gone (`once`). `within`: the blocks to look at.
    fn from(
        &self,
        from: Block,
        begins: Facts,
        within: &dyn Fn(Block) -> bool,
        once: bool,
    ) -> (At, Vec<Facts>) {
        let mut at = At::from_iter([(from, begins)]);
        let mut changed: FxMap<Block, u32> = FxMap::default();
        let mut back: FxMap<Block, Vec<Facts>> = FxMap::default();
        let mut todo = BTreeSet::from([(self.order[&from], from)]);
        while let Some((_, b)) = todo.pop_first() {
            let Some(body) = self.old.block(b) else {
                continue;
            };
            back.remove(&b);
            for (e, s) in self.ways(b, body, &at[&b]) {
                if !within(e.to) {
                    continue;
                }
                let new = self.entered(e, &s);
                if once && e.to == from {
                    back.entry(b).or_default().push(new);
                    continue;
                }
                let times = changed.entry(e.to).or_default();
                let new = match at.get(&e.to) {
                    None => new,
                    Some(was) => self.both(was, &new, *times > PATIENCE),
                };
                if at.get(&e.to) != Some(&new) {
                    *times += 1;
                    at.insert(e.to, new);
                    todo.insert((self.order[&e.to], e.to));
                }
            }
        }
        (at, back.into_values().flatten().collect())
    }

    /// What is known in the loop from `head` on where `asked` are small before it, `at` being known there anyway. Those that needn't be small
    /// on each turn then go from `asked`; `None`: none is left.
    fn where_small(
        &self,
        head: Block,
        at: &Facts,
        asked: &mut Vec<Value>,
        within: &dyn Fn(Block) -> bool,
    ) -> Option<At> {
        let mut begins = at.clone();
        for v in asked.iter() {
            begins.put(*v, Some(at.of(64, *v).both(&parity(64, true))));
        }
        while !asked.is_empty() {
            let (inside, back) = self.from(head, begins.clone(), within, true);
            let is_kept = |v: Value, f: &Fact| {
                (back.iter()).all(|s| s.of(check::bits(self.widths, v), v).says(f))
            };
            let lost = begins.all().iter().filter(|(v, f)| !is_kept(*v, f));
            let lost: Vec<Value> = lost.map(|(v, _)| *v).collect();
            if lost.is_empty() {
                return Some(inside);
            }
            for v in lost {
                // (what is so anyway stays, but where even that isn't seen to)
                let was_asked = asked.iter().position(|a| *a == v);
                begins.put(v, was_asked.and_then(|_| at.get(v)));
                was_asked.map(|k| asked.remove(k));
            }
        }
        None
    }

    /// What becomes of the blocks that are reached.
    fn fates(&self, at: &At) -> FxMap<Block, Fates> {
        let t = self.widths;
        let mut read = vec![false; t.len()];
        let mut all: FxMap<Block, Fates> = FxMap::default();
        for (b, s) in at {
            let Some(body) = self.old.block(*b) else {
                continue;
            };
            let (mut made, mut s) = (Fates::default(), s.clone());
            for (k, i) in self.steps(*b, body) {
                match op(t, &i.id, &i.reads) {
                    Op::Select => {
                        let c = s.of(check::width(t, &i.reads), i.reads[0]);
                        if c.lo > 0 {
                            made.chosen.push((k, 1));
                        } else if c.hi == 0 {
                            made.chosen.push((k, 2));
                        }
                    }
                    Op::SubOver | Op::AddOver => made.plain.push(k),
                    _ => {}
                }
                s.after(t, i);
            }
            if let Last::Branch(c, ..) = &body.last {
                let goes = [true, false].map(|is| s.on(t, &body.insts, *c, is).is_some());
                made.way = match goes {
                    [true, false] => Some(0),
                    [false, true] => Some(1),
                    _ => None,
                };
            }
            for v in reads(body, Some(&made)) {
                read[v.index()] = true;
            }
            all.insert(*b, made);
        }
        for (b, made) in &mut all {
            let insts = self.old.block(*b).map_or(&[][..], |b| &b.insts);
            made.plain.retain(|k| !read[insts[*k].writes[1].index()]);
        }
        all
    }
}

/// Whose value each value of a copy has.
type New = FxMap<Value, Value>;

/// Writes into `f`, which is `old`, what was `found`: which values aren't the same ones in both, and what each block of it stands for.
fn write(f: &mut Function, found: &Found) -> (Vec<bool>, Vec<Option<Stands>>) {
    // (a copy reads the values themselves)
    f.dfg.resolve_all_aliases();
    let mut stands: Vec<Option<Stands>> = vec![None; f.dfg.num_blocks()];
    let mut extra: Vec<Value> = Vec::new();
    // (of the blocks as they were)
    for copy in &found.copies {
        let names = copy_loop(f, found, copy, &mut stands);
        extra.extend(names);
        // (a way into the loop enters it by its copy, but the ones from a block of its own)
        let entrance = Block::new(stands.len() - 1);
        for b in found.at.keys().filter(|b| !copy.within.contains(b)) {
            if let Some(end) = f.layout.last_inst(*b) {
                lead(f, end, &|to| if to == copy.head { entrance } else { to });
            }
        }
    }
    for (b, made) in &found.made {
        let insts: Vec<ir::Inst> = f.layout.block_insts(*b).collect();
        for k in &made.plain {
            extra.extend(f.dfg.inst_results(insts[*k]).get(1));
        }
        leave_out(f, &insts, made);
        // (what is known of a value that's the copy's, too, is said by its name there)
        stands[b.index()] = Some(Stands {
            old: *b,
            names: Vec::new(),
            facts: found.at[b].clone(),
            asks: false,
        });
    }
    let mut is_extra = vec![false; f.dfg.num_values()];
    extra.iter().for_each(|v| is_extra[v.index()] = true);
    // the names of what isn't the same in both: a block that was there before has its own values still
    for (b, s) in stands.iter_mut().enumerate() {
        let Some(s) = s.as_mut().filter(|s| s.old.index() == b) else {
            continue;
        };
        let has = f
            .dfg
            .block_params(s.old)
            .iter()
            .copied()
            .chain(found.live.at(s.old));
        s.names = has
            .filter(|v| is_extra[v.index()])
            .map(|v| (v, v))
            .collect();
    }
    (is_extra, stands)
}

/// Leaves out of the block with the instructions `insts` what `made` says.
fn leave_out(f: &mut Function, insts: &[ir::Inst], made: &Fates) {
    for (k, n) in &made.chosen {
        let (i, ty) = (insts[*k], f.dfg.ctrl_typevar(insts[*k]));
        let v = f.dfg.inst_args(i)[*n];
        f.dfg.insts[i] = I::Binary {
            opcode: O::Bor,
            args: [v, v],
        };
        debug_assert_eq!(ty, f.dfg.ctrl_typevar(i));
    }
    for k in &made.plain {
        let i = insts[*k];
        let I::Binary { opcode, args } = f.dfg.insts[i] else {
            continue;
        };
        let opcode = match opcode {
            O::UsubOverflow => O::Isub,
            _ => O::Iadd,
        };
        let (result, ty) = (f.dfg.first_result(i), f.dfg.ctrl_typevar(i));
        f.dfg.clear_results(i);
        f.dfg.insts[i] = I::Binary { opcode, args };
        f.dfg
            .make_inst_results_reusing(i, ty, [Some(result)].into_iter());
    }
    if let Some((way, end)) = made.way.zip(insts.last().copied())
        && let I::Brif { blocks, .. } = f.dfg.insts[end]
    {
        f.dfg.insts[end] = I::Jump {
            opcode: O::Jump,
            destination: blocks[way],
        };
    }
}

/// Has the ways out of a block that `end` ends lead to other blocks.
fn lead(f: &mut Function, end: ir::Inst, to: &dyn Fn(Block) -> Block) {
    let dfg = &mut f.dfg;
    let ways =
        dfg.insts[end].branch_destination_mut(&mut dfg.jump_tables, &mut dfg.exception_tables);
    for call in ways {
        let new = to(call.block(&dfg.value_lists));
        call.set_block(new, &mut dfg.value_lists);
    }
}

/// Writes the copy of a loop before it, and its entrance, which asks for the numbers' tags. Which values aren't the same any more in both
/// functions.
fn copy_loop(
    f: &mut Function,
    found: &Found,
    copy: &Copy,
    stands: &mut Vec<Option<Stands>>,
) -> Vec<Value> {
    // (in the loop's own order)
    let of: Vec<Block> = (copy.within.iter().copied())
        .filter(|b| copy.at.contains_key(b))
        .collect();
    let blocks: FxMap<Block, Block> = of.iter().map(|b| (*b, f.dfg.make_block())).collect();
    let mut new = New::default();
    for b in &of {
        for p in f.dfg.block_params(*b).to_vec() {
            let ty = f.dfg.value_type(p);
            new.insert(p, f.dfg.append_block_param(blocks[b], ty));
        }
        f.layout.insert_block(blocks[b], copy.head);
        if f.layout.is_cold(*b) {
            f.layout.set_cold(blocks[b]);
        }
    }
    // (a value may be read in a block that comes before the one that gives it: that's a loop's, by its parameters, so never)
    for b in &of {
        let insts: Vec<ir::Inst> = f.layout.block_insts(*b).collect();
        let mut copied = Vec::with_capacity(insts.len());
        for i in insts {
            let j = copy_inst(f, i);
            f.dfg
                .map_inst_values(j, |v| new.get(&v).copied().unwrap_or(v));
            let gives = f.dfg.inst_results(i).to_vec().into_iter();
            new.extend(gives.zip(f.dfg.inst_results(j).to_vec()));
            f.layout.append_inst(j, blocks[b]);
            copied.push(j);
        }
        leave_out(f, &copied, &copy.made[b]);
        lead(f, copied[copied.len() - 1], &|to| {
            blocks.get(&to).copied().unwrap_or(to)
        });
    }
    let entrance = f.dfg.make_block();
    f.layout.insert_block(entrance, blocks[&copy.head]);
    let params = f.dfg.block_params(copy.head).to_vec();
    let mut given = New::default();
    for p in &params {
        let ty = f.dfg.value_type(*p);
        given.insert(*p, f.dfg.append_block_param(entrance, ty));
    }
    let args: Vec<BlockArg> = params.iter().map(|p| given[p].into()).collect();
    let mut at = FuncCursor::new(f).at_bottom(entrance);
    let asked = copy
        .asked
        .iter()
        .map(|v| given.get(v).copied().unwrap_or(*v));
    let all = asked.reduce(|a, v| at.ins().band(a, v));
    let one = at.ins().iconst(types::I64, 1);
    let small = at.ins().band(all.unwrap_or(one), one);
    at.ins()
        .brif(small, blocks[&copy.head], &args, copy.head, &args);
    // (whoever comes with a number that isn't small)
    for b in &copy.within {
        f.layout.set_cold(*b);
    }
    // what the check is told: whose value each value has, where it's there
    stands.resize(f.dfg.num_blocks(), None);
    for b in &of {
        let has = f
            .dfg
            .block_params(*b)
            .iter()
            .copied()
            .chain(found.live.at(*b));
        stands[blocks[b].index()] = Some(Stands {
            old: *b,
            names: has.filter_map(|v| Some((*new.get(&v)?, v))).collect(),
            facts: copy.at[b].clone(),
            asks: false,
        });
    }
    stands[entrance.index()] = Some(Stands {
        old: copy.head,
        names: given.iter().map(|(v, n)| (*n, *v)).collect(),
        facts: found.at[&copy.head].clone(),
        asks: true,
    });
    let own = f
        .layout
        .block_insts(entrance)
        .flat_map(|i| f.dfg.inst_results(i));
    let copied = new.iter().flat_map(|(v, n)| [*v, *n]);
    copied
        .chain(given.into_values())
        .chain(own.copied())
        .collect()
}

/// A copy of an instruction, with ways of its own.
fn copy_inst(f: &mut Function, i: ir::Inst) -> ir::Inst {
    let j = f.dfg.clone_inst(i);
    if let I::BranchTable { opcode, arg, table } = f.dfg.insts[j] {
        let mut ways = f.dfg.jump_tables[table].clone();
        for call in ways.all_branches_mut() {
            *call = call.deep_clone(&mut f.dfg.value_lists);
        }
        let table = f.dfg.jump_tables.push(ways);
        f.dfg.insts[j] = I::BranchTable { opcode, arg, table };
    }
    j
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_codegen::ir::condcodes::IntCC;
    use cranelift_codegen::ir::types::I64;
    use cranelift_codegen::ir::{AbiParam, ExtFuncData, ExternalName, FuncRef, Signature};
    use cranelift_codegen::isa::CallConv;
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

    fn make_it(f: &mut Function) -> Result<(), String> {
        make(f, &*super::super::isa_of(true, false).unwrap())
    }

    /// A loop that counts a natural number down to 0 and gives how many turns it took, as the code generator writes one: a number that is an
    /// object goes to a function in `rare` blocks. `back`: what the number of the next turn is, of the one before it.
    fn counts_down(back: &dyn Fn(&mut FunctionBuilder, Value, FuncRef) -> Value) -> Function {
        counts_down_beside(false, back)
    }

    /// The same. `beside`: it asks for the tag of the number and of a second one at once, which stays as it is.
    fn counts_down_beside(
        beside: bool,
        back: &dyn Fn(&mut FunctionBuilder, Value, FuncRef) -> Value,
    ) -> Function {
        let mut f = Function::new();
        f.signature.params.push(AbiParam::new(I64));
        f.signature.params.push(AbiParam::new(I64));
        f.signature.returns.push(AbiParam::new(I64));
        let mut fctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut f, &mut fctx);
        let mut sig = Signature::new(CallConv::SystemV);
        sig.params.push(AbiParam::new(I64));
        sig.returns.push(AbiParam::new(I64));
        let signature = b.import_signature(sig);
        let of_an_object = b.import_function(ExtFuncData {
            name: ExternalName::testcase("of_an_object"),
            signature,
            colocated: false,
            patchable: false,
        });
        let [entry, head, small, rare, more, out] = [(); 6].map(|()| b.create_block());
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let [n, other] = [0, 1].map(|k| b.block_params(entry)[k]);
        let zero = b.ins().iconst(I64, 0);
        b.ins().jump(head, &[n.into(), zero.into()]);
        b.switch_to_block(head);
        let [n, turns] = [(); 2].map(|()| b.append_block_param(head, I64));
        let one = b.ins().iconst(I64, 1);
        let asked = if beside { b.ins().band(n, other) } else { n };
        let tag = b.ins().band(asked, one);
        b.set_cold_block(rare);
        b.ins().brif(tag, small, &[], rare, &[]);
        b.switch_to_block(rare);
        let call = b.ins().call(of_an_object, &[n]);
        let next = b.inst_results(call)[0];
        let turns_then = b.ins().iadd(turns, one);
        b.ins().jump(head, &[next.into(), turns_then.into()]);
        b.switch_to_block(small);
        let is_0 = b.ins().icmp(IntCC::Equal, n, one);
        b.ins().brif(is_0, out, &[], more, &[]);
        b.switch_to_block(more);
        let next = back(&mut b, n, of_an_object);
        let turns_then = b.ins().iadd(turns, one);
        b.ins().jump(head, &[next.into(), turns_then.into()]);
        b.switch_to_block(out);
        b.ins().return_(&[turns]);
        b.seal_all_blocks();
        let target = super::super::isa_of(true, false).unwrap();
        b.finalize(target.frontend_config());
        f
    }

    /// `n - k` as the code generator writes it.
    fn minus(b: &mut FunctionBuilder, n: Value, k: i64) -> Value {
        let by = b.ins().iconst(I64, 2 * k);
        let (less, below) = b.ins().usub_overflow(n, by);
        let zero = b.ins().iconst(I64, 1);
        b.ins().select(below, zero, less)
    }

    fn one_less(b: &mut FunctionBuilder, n: Value, _: FuncRef) -> Value {
        minus(b, n, 1)
    }

    /// The instructions of the blocks that aren't rare cases, and of those that are.
    fn opcodes(f: &Function) -> [Vec<O>; 2] {
        [false, true].map(|cold| {
            let blocks = f.layout.blocks().filter(|b| f.layout.is_cold(*b) == cold);
            let insts = blocks.flat_map(|b| f.layout.block_insts(b));
            insts.map(|i| f.dfg.insts[i].opcode()).collect()
        })
    }

    fn count(ops: &[O], op: O) -> usize {
        ops.iter().filter(|o| **o == op).count()
    }

    /// How many branches ask for a number's tag, in the blocks that aren't rare cases and in those that are. (What they asked by stands there
    /// still. Nobody reads it, so Cranelift leaves it out.)
    fn asks(f: &Function) -> [usize; 2] {
        [false, true].map(|cold| {
            let blocks = f.layout.blocks().filter(|b| f.layout.is_cold(*b) == cold);
            let ends = blocks.filter_map(|b| f.layout.last_inst(b));
            let asks = |i: &ir::Inst| match f.dfg.insts[*i] {
                I::Brif { arg, .. } => !tags(f, arg).is_empty(),
                _ => false,
            };
            ends.filter(asks).count()
        })
    }

    /// spec 015 FR119: a loop on a small number asks for its tag once, before it, and `n - 1` behind the test that `n` isn't 0 is a plain
    /// difference. With a number that's an object the loop is as it was.
    #[test]
    fn a_loop_asks_for_its_number_once() {
        let mut f = counts_down(&one_less);
        assert_eq!(asks(&f), [1, 0]);
        make_it(&mut f).unwrap();
        // (before the loop, and in the loop as it was)
        assert_eq!(asks(&f), [1, 1]);
        let [hot, rare] = opcodes(&f);
        // (and whether it's 0)
        assert_eq!(
            (count(&hot, O::Brif), count(&hot, O::Call)),
            (2, 0),
            "{hot:?}"
        );
        assert_eq!(count(&hot, O::Isub), 1, "{hot:?}");
        assert!(
            count(&hot, O::UsubOverflow) + count(&hot, O::Select) == 0,
            "{hot:?}"
        );
        assert_eq!(count(&rare, O::Call), 1, "{rare:?}");
        // (nothing is left to be found)
        let made = opcodes(&f);
        make_it(&mut f).unwrap();
        assert_eq!(made, opcodes(&f));
    }

    /// spec 015 FR119: a number that comes from elsewhere on each turn is asked for on each turn, and one that may be below what is taken away
    /// is asked whether it is.
    #[test]
    fn what_is_not_known_is_asked() {
        let calls = |b: &mut FunctionBuilder, n: Value, f: FuncRef| {
            let call = b.ins().call(f, &[n]);
            b.inst_results(call)[0]
        };
        // (nor is anything gained where one that stays small is asked for beside it)
        for beside in [false, true] {
            let mut f = counts_down_beside(beside, &calls);
            let before = opcodes(&f);
            make_it(&mut f).unwrap();
            assert_eq!(before, opcodes(&f), "{beside}");
        }
        let mut f = counts_down_beside(true, &one_less);
        make_it(&mut f).unwrap();
        assert_eq!(asks(&f), [1, 1]);
        let mut f = counts_down(&|b, n, _| minus(b, n, 2));
        make_it(&mut f).unwrap();
        assert_eq!(asks(&f), [1, 1]);
        let [hot, _] = opcodes(&f);
        assert_eq!(
            (count(&hot, O::UsubOverflow), count(&hot, O::Select)),
            (1, 1),
            "{hot:?}"
        );
    }

    /// spec 015 FR119: a loop with a loop in it gets a copy only for more than one thing around that one, if nothing is left out of it.
    #[test]
    fn a_loop_around_another_one_gets_a_copy_for_more_than_one_thing() {
        // (counts to 0 itself, by a word that is no natural number)
        let a_loop = |b: &mut FunctionBuilder| {
            let [head, more, out] = [(); 3].map(|()| b.create_block());
            let ten = b.ins().iconst(I64, 10);
            b.ins().jump(head, &[ten.into()]);
            b.switch_to_block(head);
            let i = b.append_block_param(head, I64);
            b.ins().brif(i, more, &[], out, &[]);
            b.switch_to_block(more);
            let next = b.ins().iadd_imm_s(i, -1);
            b.ins().jump(head, &[next.into()]);
            b.switch_to_block(out);
        };
        // (`n & 7` is small if `n` is)
        let some_bits = |b: &mut FunctionBuilder, n: Value| b.ins().band_imm_u(n, 7);
        for (inner, much, copy) in [
            (false, false, true),
            (true, false, false),
            (true, true, true),
        ] {
            let mut f = counts_down(&|b, n, _| {
                if inner {
                    a_loop(b);
                }
                match much {
                    true => minus(b, n, 1),
                    false => some_bits(b, n),
                }
            });
            let before = opcodes(&f);
            make_it(&mut f).unwrap();
            assert_eq!(before != opcodes(&f), copy, "{inner} {much}");
        }
    }

    /// A function before and after, with what is said of it.
    fn made(mut f: Function) -> (Func, Func, Vec<bool>, Widths, Vec<Option<Stands>>) {
        let (old, mut left) = (choices::read(&f).unwrap(), MOST_COPIES);
        let found = find(&f, &old, &mut left).unwrap();
        let (extra, stands) = write(&mut f, &found);
        let new = choices::read(&f).unwrap();
        (old, new, extra, widths(&f), stands)
    }

    /// What the check says of a function that leaves out the branch on whether `n + 5` has room, and goes on as if it hadn't (`no_room`) or as if it had.
    /// `n` is the lowest bits of a word that the function takes, `most` at most, and that it's at most `said` is said where the sum is (`None`: nothing
    /// is); or, with `chosen_by`, it's one of two such words, by a condition of that type.
    fn room_for_five(
        chosen_by: Option<ir::Type>,
        no_room: bool,
        most: u64,
        said: Option<u128>,
    ) -> bool {
        let mut f = Function::new();
        let mut fctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut f, &mut fctx);
        let [entry, adds, over, fits] = [(); 4].map(|()| b.create_block());
        b.switch_to_block(entry);
        let words = [(); 2].map(|()| b.append_block_param(entry, I64));
        let condition = chosen_by.map(|ty| b.append_block_param(entry, ty));
        let [n, m] = words.map(|word| b.ins().band_imm_u(word, most as i64));
        b.ins().jump(adds, &[]);
        b.switch_to_block(adds);
        let sum_of = condition.map_or(n, |c| b.ins().select(c, n, m));
        let five = b.ins().iconst(I64, 5);
        let (_, had_no_room) = b.ins().uadd_overflow(sum_of, five);
        b.ins().brif(had_no_room, over, &[], fits, &[]);
        for end in [over, fits] {
            b.switch_to_block(end);
            b.ins().return_(&[]);
        }
        b.seal_all_blocks();
        let target = super::super::isa_of(true, false).unwrap();
        b.finalize(target.frontend_config());
        let old = choices::read(&f).unwrap();
        let mut new = old.clone();
        let (to, gives) = (if no_room { over } else { fits }, Default::default());
        new.blocks[adds.index()].as_mut().unwrap().last = Last::Jump(Edge { to, gives });
        let stands = [entry, adds, over, fits].map(|old| {
            let mut facts = Facts::default();
            for hi in said.into_iter().filter(|_| old == adds) {
                let at_most = Fact {
                    hi,
                    ..facts::any(64)
                };
                for word in [n, m] {
                    facts.put(word, Some(at_most));
                }
            }
            Some(Stands {
                old,
                names: vec![],
                facts,
                asks: false,
            })
        });
        let check = Check {
            old: &old,
            new: &new,
            extra: &vec![false; f.dfg.num_values()],
            widths: &widths(&f),
            stands: &stands,
        };
        check.right()
    }

    /// spec 048 FR19: no bound goes past its word, though any word is as it would say: a sum of it and another one would go past 128 bits and begin at 0
    /// again, and `n + 5` would be said to have room. Neither one that's said of a block, nor one that comes from a choice whose condition is wider.
    #[test]
    fn a_bound_past_its_word_is_refused() {
        // (a number of at most 100 has room, whichever it is)
        for by in [None, Some(types::I8), Some(I64)] {
            assert!(room_for_five(by, false, 100, Some(100)), "{by:?}");
            assert!(!room_for_five(by, true, 100, Some(100)), "{by:?}");
        }
        let any = u64::MAX;
        for no_room in [false, true] {
            for said in [any.into(), 1 << 64, u128::MAX - 5, u128::MAX] {
                let is = room_for_five(None, no_room, any, Some(said));
                assert!(!is, "at most {said}, {no_room}");
            }
            // (of two words of which nothing is known)
            for ty in [types::I8, I64, types::I128] {
                let is = room_for_five(Some(ty), no_room, any, None);
                assert!(!is, "by {ty}, {no_room}");
            }
        }
    }

    /// spec 048 FR19: a block gets words as wide as it says, those too that nobody reads and nothing is said of: Cranelift would take no other.
    #[test]
    fn a_word_of_another_width_is_no_word_for_a_block() {
        let mut f = Function::new();
        let mut fctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut f, &mut fctx);
        let [entry, next] = [(); 2].map(|()| b.create_block());
        b.switch_to_block(entry);
        let [wide, narrow] = [I64, types::I8].map(|ty| b.append_block_param(entry, ty));
        b.ins().jump(next, &[wide.into()]);
        b.switch_to_block(next);
        let unread = b.append_block_param(next, I64);
        b.ins().return_(&[]);
        b.seal_all_blocks();
        let target = super::super::isa_of(true, false).unwrap();
        b.finalize(target.frontend_config());
        let old = choices::read(&f).unwrap();
        let mut extra = vec![false; f.dfg.num_values()];
        extra[unread.index()] = true;
        let stands = [entry, next].map(|old| {
            Some(Stands {
                old,
                names: vec![],
                facts: Facts::default(),
                asks: false,
            })
        });
        let gets = |v: Value| {
            let mut new = old.clone();
            let Last::Jump(e) = &mut new.blocks[entry.index()].as_mut().unwrap().last else {
                panic!()
            };
            e.gives[0] = v;
            let check = Check {
                old: &old,
                new: &new,
                extra: &extra,
                widths: &widths(&f),
                stands: &stands,
            };
            check.right()
        };
        assert!(gets(wide));
        assert!(!gets(narrow));
    }

    /// spec 048 FR19: a function that Cranelift doesn't take, or that has something else outside its blocks, isn't compiled.
    #[test]
    fn what_the_check_does_not_read_is_compared_or_verified() {
        let isa = super::super::isa_of(true, false).unwrap();
        let old = counts_down(&one_less);
        let taken = |change: &dyn Fn(&mut Function)| {
            let mut new = old.clone();
            change(&mut new);
            is_taken(&old, &new, &*isa)
        };
        assert_eq!(taken(&|_| {}), Ok(()));
        // (another function behind the same number, and called otherwise)
        let named = |f: &mut Function| {
            let callee = f.dfg.ext_funcs.keys().next().unwrap();
            f.dfg.ext_funcs[callee].name = ExternalName::testcase("of_another");
        };
        let differ = Err("they differ outside their blocks".into());
        assert_eq!(taken(&named), differ);
        assert_eq!(taken(&|f| f.signature.call_conv = CallConv::Tail), differ);
        // (a value that's read and that nothing gives any more)
        let cut = |f: &mut Function| {
            let entry = f.layout.entry_block().unwrap();
            let first = f.layout.first_inst(entry).unwrap();
            f.layout.remove_inst(first);
        };
        assert!(
            taken(&cut)
                .unwrap_err()
                .contains("Cranelift doesn't take it")
        );
    }

    /// spec 048 FR19: what isn't what the function did, or is said without a reason, is refused: each rule of the check for itself.
    #[test]
    fn what_is_left_out_without_a_reason_is_refused() {
        let (old, new, extra, widths, stands) = made(counts_down(&one_less));
        let right = |new: &Func, extra: &[bool], stands: &[Option<Stands>]| {
            let (old, widths) = (&old, &widths);
            let check = Check {
                old,
                new,
                extra,
                widths,
                stands,
            };
            check.right()
        };
        assert!(right(&new, &extra, &stands));
        let entrance = (stands.iter())
            .position(|s| s.as_ref().is_some_and(|s| s.asks))
            .unwrap();
        let head = stands[entrance].as_ref().unwrap().old;
        let is_copy = |j: &usize| {
            let s = stands[*j].as_ref();
            s.is_some_and(|s| s.old.index() != *j && !s.asks)
        };
        let of = |b: Block| {
            let is = |j: &usize| is_copy(j) && stands[*j].as_ref().is_some_and(|s| s.old == b);
            (0..stands.len()).find(is).unwrap()
        };
        let copy = of(head);
        let does = |op: O| {
            let is = |j: &usize| {
                let body = new.block(Block::new(*j)).unwrap();
                is_copy(j) && body.insts.iter().any(|i| i.id.0.opcode() == op)
            };
            (0..stands.len()).find(is).unwrap()
        };
        let refused = |what: &str, change: &dyn Fn(&mut Func, &mut Vec<Option<Stands>>)| {
            let (mut new, mut stands) = (new.clone(), stands.clone());
            change(&mut new, &mut stands);
            assert!(!right(&new, &extra, &stands), "{what}");
        };
        let params = |f: &Func, j: usize| f.block(Block::new(j)).unwrap().params.clone();
        let (n, was_n) = (params(&new, copy)[0], params(&old, head.index())[0]);
        // the function
        refused("the way of a number that's an object", &|new, _| {
            let body = new.blocks[copy].as_mut().unwrap();
            let Last::Jump(e) = &mut body.last else {
                panic!()
            };
            let Some(Last::Branch(_, _, no)) = old.block(head).map(|b| &b.last) else {
                panic!()
            };
            *e = no.clone();
        });
        refused("the loop goes round where the number is 0", &|new, _| {
            let body = new.blocks[does(O::Icmp)].as_mut().unwrap();
            let Last::Branch(_, yes, no) = &mut body.last else {
                panic!()
            };
            std::mem::swap(yes, no);
        });
        refused("an instruction is missing", &|new, _| {
            _ = new.blocks[does(O::Isub)].as_mut().unwrap().insts.pop();
        });
        refused("one reads something else", &|new, _| {
            let insts = &mut new.blocks[does(O::Isub)].as_mut().unwrap().insts;
            let i = insts
                .iter_mut()
                .find(|i| i.id.0.opcode() == O::Isub)
                .unwrap();
            i.reads.swap(0, 1);
        });
        refused("the other word of a choice", &|new, _| {
            let insts = &mut new.blocks[does(O::Bor)].as_mut().unwrap().insts;
            let i = insts
                .iter_mut()
                .find(|i| i.id.0.opcode() == O::Bor)
                .unwrap();
            i.reads.fill(n);
        });
        refused("the next turn gets another number", &|new, _| {
            let body = new.blocks[does(O::Isub)].as_mut().unwrap();
            let Last::Jump(e) = &mut body.last else {
                panic!()
            };
            e.gives[0] = n;
        });
        refused("the entrance asks nothing", &|new, _| {
            let body = new.blocks[entrance].as_mut().unwrap();
            let Last::Branch(_, yes, _) = &body.last else {
                panic!()
            };
            body.last = Last::Jump(yes.clone());
        });
        refused("the entrance's ways are the wrong way round", &|new, _| {
            let body = new.blocks[entrance].as_mut().unwrap();
            let Last::Branch(_, yes, no) = &mut body.last else {
                panic!()
            };
            std::mem::swap(yes, no);
        });
        refused("the entrance does more than ask", &|new, _| {
            let rare = (new.blocks.iter().flatten().flat_map(|b| &b.insts))
                .find(|i| i.id.0.opcode() == O::Call);
            let mut call = rare.unwrap().clone();
            call.writes = std::iter::once(n).collect();
            new.blocks[entrance].as_mut().unwrap().insts.push(call);
        });
        refused("a block is missing", &|new, _| new.blocks[copy] = None);
        refused("it begins elsewhere", &|new, _| new.entry = head);
        // what is said of it
        let fact = |f: Fact| {
            move |s: &mut Vec<Option<Stands>>| {
                s[copy].as_mut().unwrap().facts.put(was_n, Some(f));
            }
        };
        refused("a number is said to be 7", &|_, s| fact(facts::exact(7))(s));
        refused("a number is said not to be 0", &|_, s| {
            let odd = Some(true);
            fact(Fact {
                lo: 3,
                odd,
                ..facts::any(64)
            })(s);
        });
        refused("nothing is known of the number", &|_, s| {
            s[copy].as_mut().unwrap().facts.put(was_n, None);
        });
        refused("something is known where the function begins", &|_, s| {
            let begins = s[old.entry.index()].as_mut().unwrap();
            begins
                .facts
                .put(params(&old, old.entry.index())[0], Some(parity(64, true)));
        });
        refused(
            "the numbers of the loop have each other's names",
            &|_, s| {
                let names = &mut s[copy].as_mut().unwrap().names;
                (names[0].1, names[1].1) = (names[1].1, names[0].1);
            },
        );
        refused("a block stands for another one", &|_, s| {
            s[copy].as_mut().unwrap().old = old.entry;
        });
        refused("nothing is said of a block", &|_, s| s[copy] = None);
        refused("a block that the old one has is an entrance", &|_, s| {
            s[head.index()].as_mut().unwrap().asks = true;
        });
        // an instruction that says the same and reads a word of another width
        let is_new = |v: &Value| (new.blocks[copy].as_ref().unwrap().params).contains(v);
        let narrow: Vec<u8> = (widths.iter().enumerate())
            .map(|(v, w)| if is_new(&Value::new(v)) { *w / 2 } else { *w })
            .collect();
        let check = Check {
            old: &old,
            new: &new,
            extra: &extra,
            widths: &narrow,
            stands: &stands,
        };
        assert!(!check.right(), "a word of half the width");
        // what the function is called with
        let first = old.entry.index();
        refused(
            "the function takes its words in another order",
            &|new, _| {
                new.blocks[first].as_mut().unwrap().params.swap(0, 1);
            },
        );
        refused("the function takes a word less", &|new, _| {
            new.blocks[first].as_mut().unwrap().params.pop();
        });
        // a value of one function alone that is taken for the same one in both
        let mut own = extra.clone();
        own.fill(false);
        assert!(
            !right(&new, &own, &stands),
            "a value that both functions have"
        );
    }

    /// spec 048 FR20: the second judge finds what's planted, and what it finds the check refuses.
    #[test]
    fn a_fault_in_what_is_known_is_found_and_refused() {
        let (old, new, extra, widths, stands) = made(counts_down(&one_less));
        let check = Check {
            old: &old,
            new: &new,
            extra: &extra,
            widths: &widths,
            stands: &stands,
        };
        let lines = faults::lines(&check);
        assert!(lines.starts_with("none right yes "), "{lines}");
        let planted: Vec<Vec<&str>> = (lines.lines().skip(1))
            .map(|l| l.splitn(4, ' ').take(3).collect())
            .collect();
        let stray = planted.iter().filter(|l| l[1] == "stray");
        assert!({ stray }.count() > 1, "{planted:?}");
        assert!(
            !planted.iter().any(|l| l[1..] == ["stray", "yes"]),
            "{planted:?}"
        );
    }
}
