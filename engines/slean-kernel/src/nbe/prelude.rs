//! What the kernel computes by itself has to be Lean's in an export, too (spec 014 FR63, FR64).
//!
//! The kernel computes `Nat.add` and its kin on literals with machine arithmetic, and gives a string literal its bytes. That is sound only when
//! the constants of those names are Lean's definitions, which an export may forge: `def Nat.add n m := 0` has the right type, and
//! `Nat.add 2 2` computed natively proves `0 = 4` (the arena's `bad-prelude/nat-add-native` and `forged-nat-*`). So each is asked first:
//!
//! - the structurally recursive operations (`add`, `sub`, `mul`, `pow`, `beq`, `ble`, `shiftLeft`, `shiftRight`), by this kernel with the operation
//!   not native yet, whether they meet their defining equations over free variables: these determine a function on numerals by induction,
//!   given the operations they name (checked before them);
//! - those by well-founded recursion (`div`, `mod`, `gcd`, `land`, `lor`, `xor`), what a string literal is (`String`), and what it's
//!   taken apart into (`String.ofList`, `Char.ofNat`), whether they are a Lean release's own, with all that they're made of ([`crate::own`]).
//!   No equation of these operations holds by unfolding, and their values at some arguments say nothing of the others (the arena's
//!   `nat-lor-sampled`). A `String` of the right shape alone can be empty, and a `String.ofList` with a literal in it can make that literal
//!   longer than itself.
//!
//! This is asked for an export's check (`slean-kcheck`, `leanchecker --from-export`): the kernel on `addDecl` trusts the names, as Lean's does.
//!
//! An operation that isn't Lean's is not native: its applications unfold as any definition's. A worker keeps the equations' verdicts across sessions.

use slean_base::hash::table::FxHashMap;
use slean_term::decl::*;
use slean_term::*;

use super::Vk;
use super::value::*;
use crate::builtins::{Builtins, Held, nat_ops, string_shape};
use crate::error::{KernelError, Limit, R};

/// Steps the check of one operation may take.
const BUDGET: u64 = 1 << 18;

const ADD: usize = 0;
const SUB: usize = 1;
const MUL: usize = 2;
const POW: usize = 3;
const GCD: usize = 4;
const MOD: usize = 5;
const DIV: usize = 6;
const BEQ: usize = 7;
const BLE: usize = 8;
const LAND: usize = 9;
const LOR: usize = 10;
const XOR: usize = 11;
const SHL: usize = 12;
const SHR: usize = 13;

/// The operations that equations determine, by their [`nat_ops`] positions, in the order they are checked: an operation's
/// equations name only those before it, and `div`.
const BY_EQUATIONS: [usize; 8] = [ADD, SUB, MUL, POW, BEQ, BLE, SHL, SHR];

/// Those that are Lean's by what they're made of.
const BY_DEFINITION: [usize; 6] = [DIV, MOD, GCD, LAND, LOR, XOR];

/// The verdicts a worker keeps: what they are about (the constants' types and values, by
/// store id, and which operations are Lean's by their definitions), and the operations found native.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Verified {
    key: Vec<u64>,
    nat_ops: u16,
}

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Vk<'a, OVERLAY, FLAT, L>
{
    /// `b` with only what is Lean's (spec 014 FR63, FR64), `found` the constants [`Vk::find_builtins`] read.
    #[allow(clippy::indexing_slicing)] // `op` runs below the operations' count
    pub(super) fn verify_builtins(
        &mut self,
        mut b: Builtins,
        found: &FxHashMap<NameId, ConstantInfo>,
    ) -> Builtins {
        #[cfg(test)]
        if self.trusted
            || crate::rules::followed::OVER
                .get()
                .is_some_and(|o| o.by_shape)
        {
            return b;
        }
        // The kernel on `addDecl` (a worker with a loader) checks what Lean elaborates, as Lean's
        // kernel does: it trusts the names, and its loaded definitions' proofs (well-founded
        // recursion's) may not be loaded for the checks to unfold. An export's check
        // (`slean-kcheck`, `leanchecker --from-export`) checks everything.
        if L::LOADS {
            return b;
        }
        let typed = b.nat_ops;
        let ops = nat_ops(&self.names);
        let is_own = self.own();
        let n = &self.names;
        b.string_literal = match string_shape(&self.st, n, &|c| found.get(&c).cloned()) {
            true if is_own(n.string) => Held::Leans,
            true => Held::Unknown,
            false => Held::No,
        };
        b.string_expand &= is_own(n.string_of_list) && is_own(n.char_of_nat);
        b.nat_ops = (BY_DEFINITION.iter())
            .filter(|&&op| typed & (1 << op) != 0 && is_own(ops[op]))
            .fold(0, |all, op| all | 1 << op);
        if typed == 0 {
            return b;
        }

        let mut key = self.verified_key(found);
        key.iter_mut().for_each(|k| k.push(b.nat_ops.into()));
        if let (Some(k), Some(v)) = (&key, &self.verified)
            && *k == v.key
        {
            b.nat_ops = typed & v.nat_ops;
            return b;
        }
        self.builtins = Some(b);
        // The checks are the environment's, not the declaration's: their steps count against
        // no budget of its, and an enclosing probe's budget does not stop them.
        // They see every constant of the environment, whatever the declaration being checked
        // sees: the verdicts are the environment's.
        let (budget, hit) = (self.budget, self.budget_hit);
        let taken = (self.steps, self.poll_left, self.poll_interval);
        let limit = self.limit;
        // Nor are they asked by the step that is under way (spec 014 FR109).
        let passing = std::mem::take(&mut self.passing);
        // Nor is one of them left, or ended by the machine: whatever ends one of these is read as "not Lean's own". And what they ask for is no part of the
        // declaration's check.
        let question = self.question.take();
        let beside = self.beside.take();
        let tables = std::mem::take(&mut self.tables);
        self.budget = u64::MAX;
        self.budget_hit = false;
        self.limit = u32::MAX;
        let mut settled = true;
        for op in BY_EQUATIONS {
            if typed & (1 << op) == 0 || !is_defn(found, ops[op]) {
                continue;
            }
            match self.verdict(|k| k.nat_op_holds(op, ops[op])) {
                Some(true) => {
                    b.nat_ops |= 1 << op;
                    self.builtins = Some(b);
                }
                Some(false) => {}
                None => settled = false,
            }
        }
        self.budget = budget;
        self.budget_hit = hit;
        (self.steps, self.poll_left, self.poll_interval) = taken;
        self.limit = limit;
        self.passing = passing;
        self.question = question;
        self.beside = beside;
        self.tables = tables;
        if settled && let Some(key) = key {
            self.verified = Some(Verified {
                key,
                nat_ops: b.nat_ops,
            });
        }
        b
    }

    /// Whether a constant is a Lean release's own here: of those that the kernel asks for ([`crate::own`]).
    fn own(&self) -> impl Fn(NameId) -> bool + use<'a, OVERLAY, FLAT, L> {
        let (n, ops) = (&self.names, nat_ops(&self.names));
        let ops = BY_DEFINITION.iter().filter_map(|&op| ops.get(op).copied());
        let all: Vec<NameId> = ops
            .chain([n.string, n.string_of_list, n.char_of_nat])
            .collect();
        let own = self.env.own(self.base, &all);
        |c| own.contains(&c)
    }

    /// Checks the native operations' definitions before the worker's first check, in a session of its
    /// own (spec 014 FR63, FR85): what it asks, Lean's kernel never does, and asked in the middle of
    /// a declaration's check it would leave its reductions for that declaration's comparisons.
    pub(super) fn verify_builtins_first(&mut self) {
        if L::LOADS || self.verified_first {
            return;
        }
        self.builtins();
        // Cut short (its run gave the declaration up, or put it off), it is made before the next one.
        let put_off = self.heavy_put_off.take().is_some();
        self.verified_first = !put_off && self.stopped().is_none();
        self.reset_session();
    }

    /// Tests: makes the operations of the built-ins' types native whatever their definitions.
    #[cfg(test)]
    pub(crate) fn trust_builtins(&mut self) {
        self.trusted = true;
        self.builtins = None;
    }

    /// The verdict of one check: whether the operation is Lean's. One that rejects, declines or runs out
    /// of its steps would again: the operation is not native. `None` when it was cancelled, stopped at
    /// the process's memory limit or put off for its memory: no verdict, which the next session may
    /// reach.
    fn verdict(&mut self, f: impl FnOnce(&mut Self) -> R<bool>) -> Option<bool> {
        let eager = self.eager;
        let r = self.probe(BUDGET, f);
        self.eager = eager;
        match r {
            Ok(Some(ok)) => Some(ok),
            Err(e) if matches!(*e, KernelError::Stopped(Limit::Cancelled | Limit::Memory)) => None,
            Err(_) if self.stopped().is_some() || self.heavy_put_off.is_some() => None,
            Ok(None) | Err(_) => Some(false),
        }
    }

    /// The serial of constant `c`: the loader's ([`crate::EnvLoader::serial`]), none for the
    /// declaration's own constants; without a loader, 0 for one the environment holds (fixed
    /// for the worker's life).
    fn const_serial(&self, c: super::value::BaseNameId) -> Option<u64> {
        let raw = c.get();
        if L::LOADS {
            // The loader answers for the environment's constants too: it may hold one of the
            // file's own for a check.
            if self.own_consts.contains_key(&raw) {
                return None;
            }
            return self.loading.and_then(|l| l.loader().serial(raw));
        }
        self.env.get(raw).map(|_| 0)
    }

    /// The store ids of the types and values of `found`'s constants and their serials (the same
    /// constant means the same dependencies), in name order; `None` when one is a session's own term or the declaration's own constant,
    /// which the next session does not hold.
    fn verified_key(&self, found: &FxHashMap<NameId, ConstantInfo>) -> Option<Vec<u64>> {
        let mut cs: Vec<(&NameId, &ConstantInfo)> = found.iter().collect();
        // (one list for one set of constants; no more is asked of it)
        // order: a map's keys
        cs.sort_by_key(|(n, _)| n.any_order());
        let mut key = Vec::with_capacity(4 * cs.len());
        for (&n, c) in cs {
            let bn = super::value::BaseNameId::new(n)?;
            let bty = super::value::BaseExprId::new(c.cval().ty)?;
            let value = match c {
                ConstantInfo::Defn(d) if d.value != ExprId::NONE => {
                    super::value::BaseExprId::new(d.value)?.get()
                }
                _ => ExprId::NONE,
            };
            let serial = self.const_serial(bn)?;
            key.extend([
                u64::from(bn.get().raw()),
                u64::from(bty.get().raw()),
                u64::from(value.raw()),
                serial,
            ]);
        }
        Some(key)
    }

    /// `f a b`
    fn app2(&mut self, f: V, a: V, b: V) -> V {
        self.mk_apps(f, &[a, b])
    }

    /// The constant of a `Nat` operation checked already, if it is native.
    #[allow(clippy::indexing_slicing)] // `op` is one of the built-in operations
    fn native_op(&mut self, op: usize) -> Option<V> {
        let c = nat_ops(&self.names)[op];
        self.builtins
            .is_some_and(|b| b.nat_op(op))
            .then(|| self.mk_const(c, LevelsId::EMPTY))
    }

    /// Whether `Nat` operation `op`, the constant `c`, meets its definition's equations.
    fn nat_op_holds(&mut self, op: usize, c: NameId) -> R<bool> {
        let nat = self.w.nat;
        let (z, s) = (self.w.nat_zero, self.w.nat_succ);
        let f = self.mk_const(c, LevelsId::EMPTY);
        self.with_local(nat, V::NONE, |k, x| {
            k.with_local(nat, V::NONE, |k, y| k.nat_equations(op, f, x, y, z, s))
        })
    }

    /// The defining equations of a structurally recursive `Nat` operation `f` (Lean's
    /// `Init/Prelude.lean` and `Init/Data/Nat/Basic.lean`), `x` and `y` free variables.
    fn nat_equations(&mut self, op: usize, f: V, x: V, y: V, z: V, s: V) -> R<bool> {
        let sx = self.mk_app(s, x);
        let sy = self.mk_app(s, y);
        let fxy = self.app2(f, x, y);
        let fxz = self.app2(f, x, z);
        let fxsy = self.app2(f, x, sy);
        Ok(match op {
            // `n + 0 = n`, `n + (m+1) = (n + m) + 1`
            ADD => {
                let r = self.mk_app(s, fxy);
                self.def_eq(fxz, x)? && self.def_eq(fxsy, r)?
            }
            // `n - 0 = n`, `n - (m+1) = pred (n - m)`, with `pred 0 = 0`, `pred (n+1) = n`
            SUB => {
                let pred = self.names.nat_pred;
                if !self.is_defn_const(pred) {
                    return Ok(false);
                }
                let p = self.mk_const(pred, LevelsId::EMPTY);
                let pz = self.mk_app(p, z);
                let psx = self.mk_app(p, sx);
                let r = self.mk_app(p, fxy);
                self.def_eq(pz, z)?
                    && self.def_eq(psx, x)?
                    && self.def_eq(fxz, x)?
                    && self.def_eq(fxsy, r)?
            }
            // `n * 0 = 0`, `n * (m+1) = n * m + n`
            MUL => {
                let Some(add) = self.native_op(ADD) else {
                    return Ok(false);
                };
                let r = self.app2(add, fxy, x);
                self.def_eq(fxz, z)? && self.def_eq(fxsy, r)?
            }
            // `n ^ 0 = 1`, `n ^ (m+1) = n ^ m * n`
            POW => {
                let Some(mul) = self.native_op(MUL) else {
                    return Ok(false);
                };
                let one = self.mk_app(s, z);
                let r = self.app2(mul, fxy, x);
                self.def_eq(fxz, one)? && self.def_eq(fxsy, r)?
            }
            // `beq 0 0`, `¬beq 0 (m+1)`, `¬beq (n+1) 0`, `beq (n+1) (m+1) = beq n m`
            BEQ => {
                let (t, ff) = (self.w.bool_true, self.w.bool_false);
                let fzz = self.app2(f, z, z);
                let fzsy = self.app2(f, z, sy);
                let fsxz = self.app2(f, sx, z);
                let fsxsy = self.app2(f, sx, sy);
                self.def_eq(fzz, t)?
                    && self.def_eq(fzsy, ff)?
                    && self.def_eq(fsxz, ff)?
                    && self.def_eq(fsxsy, fxy)?
            }
            // `ble 0 m`, `¬ble (n+1) 0`, `ble (n+1) (m+1) = ble n m`
            BLE => {
                let (t, ff) = (self.w.bool_true, self.w.bool_false);
                let fzy = self.app2(f, z, y);
                let fsxz = self.app2(f, sx, z);
                let fsxsy = self.app2(f, sx, sy);
                self.def_eq(fzy, t)? && self.def_eq(fsxz, ff)? && self.def_eq(fsxsy, fxy)?
            }
            // `n <<< 0 = n`, `n <<< (m+1) = (2 * n) <<< m`
            SHL => {
                let Some(mul) = self.native_op(MUL) else {
                    return Ok(false);
                };
                let two = self.mk_nat_small(2);
                let tx = self.app2(mul, two, x);
                let r = self.app2(f, tx, y);
                self.def_eq(fxz, x)? && self.def_eq(fxsy, r)?
            }
            // `n >>> 0 = n`, `n >>> (m+1) = (n >>> m) / 2`
            SHR => {
                let Some(div) = self.native_op(DIV) else {
                    return Ok(false);
                };
                let two = self.mk_nat_small(2);
                let r = self.app2(div, fxy, two);
                self.def_eq(fxz, x)? && self.def_eq(fxsy, r)?
            }
            _ => false,
        })
    }

    /// Whether the constant `c` is a definition (no axiom or opaque constant is computed). A
    /// loaded definition's value may be loaded only when it is unfolded ([`Vk::def_value`]).
    fn is_defn_const(&mut self, c: NameId) -> bool {
        self.ensure_const(c).is_ok() && matches!(self.decl_any(c), Some(ConstantInfo::Defn(_)))
    }
}

/// Whether `found` holds `c` as a definition. A loaded definition's value may be loaded only when
/// it is unfolded ([`Vk::def_value`]): the kernel on `addDecl` holds no value before.
fn is_defn(found: &FxHashMap<NameId, ConstantInfo>, c: NameId) -> bool {
    matches!(found.get(&c), Some(ConstantInfo::Defn(_)))
}
