//! The native operations' definitions, checked before the kernel computes them (spec 014 FR63).
//!
//! The kernel computes `Nat.add` and its kin on literals with machine arithmetic, and
//! `ByteArray.size` and `ByteArray.getAsNat!` on byte-array literals. That is sound only when
//! those constants are Lean's definitions, which an export may forge: `def Nat.add n m := 0`
//! with the right type, and `Nat.add 2 2` computed natively proves `0 = 4` (the arena's
//! `bad-prelude/nat-add-native` and `forged-nat-*`). So each operation's definition is checked
//! first, by this kernel with the operation not native yet:
//!
//! - the structurally recursive ones (`add`, `sub`, `mul`, `pow`, `beq`, `ble`, `shiftLeft`,
//!   `shiftRight`) by their defining equations over free variables, which determine a function
//!   on numerals by induction, given the operations they name (checked before them);
//! - the ones by well-founded recursion (`div`, `mod`, `gcd`, `land`, `lor`, `xor`) and the
//!   byte-array ones by their values at fixed arguments, which no forged constant definition
//!   (`:= 0`, `:= 1`, another operation) meets; a definition crafted to agree there and differ
//!   elsewhere is not caught (spec 014 FR63's limit).
//!
//! The checks run for an export's check (`slean-kcheck`, `slean check`): the kernel on `addDecl`
//! trusts the names, as Lean's kernel does (spec 014 FR63).
//!
//! An operation whose check fails or runs out is not native: its applications unfold as any
//! definition's. A worker keeps the verdicts of an environment's constants across sessions, and
//! its buffers from one check to the next (the kernel on `addDecl` makes a worker per check).

use rustc_hash::FxHashMap;
use slean_term::decl::*;
use slean_term::*;

use super::Vk;
use super::value::*;
use crate::builtins::Builtins;
use crate::error::R;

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

/// [`crate::builtins::nat_ops`] positions in the order they are checked: an operation's
/// equations name only those before it.
const ORDER: [usize; 14] = [
    ADD, SUB, MUL, POW, BEQ, BLE, DIV, MOD, GCD, LAND, LOR, XOR, SHL, SHR,
];

/// The values `(a, b, op a b)` a well-founded operation's definition must have.
fn points(op: usize) -> &'static [(u64, u64, u64)] {
    match op {
        DIV => &[
            (0, 3, 0),
            (7, 0, 0),
            (7, 2, 3),
            (13, 4, 3),
            (6, 3, 2),
            (5, 7, 0),
            (100, 7, 14),
        ],
        MOD => &[
            (0, 3, 0),
            (7, 0, 7),
            (7, 2, 1),
            (6, 3, 0),
            (13, 5, 3),
            (5, 7, 5),
            (100, 7, 2),
        ],
        GCD => &[(0, 5, 5), (5, 0, 5), (12, 8, 4), (7, 5, 1), (18, 12, 6)],
        LAND => &[(0, 5, 0), (6, 3, 2), (5, 3, 1), (12, 10, 8), (255, 15, 15)],
        LOR => &[(0, 5, 5), (6, 3, 7), (4, 1, 5), (12, 10, 14), (5, 0, 5)],
        XOR => &[(0, 5, 5), (6, 3, 5), (5, 5, 0), (12, 10, 6), (5, 0, 5)],
        _ => &[],
    }
}

/// The verdicts a worker keeps: the constants they are about (their types and values, by
/// store id), and the operations found native.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Verified {
    key: Vec<u64>,
    nat_ops: u16,
    byte_array_size: bool,
    byte_array_get_as_nat: bool,
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// `b` with only the native operations whose definitions are Lean's (spec 014 FR63), `found`
    /// the constants [`Vk::find_builtins`] read.
    pub(super) fn verify_builtins(
        &mut self,
        mut b: Builtins,
        found: &FxHashMap<NameId, ConstantInfo>,
    ) -> Builtins {
        let (typed, size, get) = (b.nat_ops, b.byte_array_size, b.byte_array_get_as_nat);
        #[cfg(test)]
        if self.trusted {
            return b;
        }
        // The kernel on `addDecl` (a worker with a loader) checks what Lean elaborates, as Lean's
        // kernel does: it trusts the names, and its loaded definitions' proofs (well-founded
        // recursion's) may not be loaded for the checks to unfold. An export's check
        // (`slean-kcheck`, `slean check`) checks everything.
        if L::LOADS {
            return b;
        }
        if typed == 0 && !size && !get {
            return b;
        }

        let key = self.verified_key(found);
        if let (Some(k), Some(v)) = (&key, &self.verified)
            && *k == v.key
        {
            b.nat_ops = typed & v.nat_ops;
            b.byte_array_size = size && v.byte_array_size;
            b.byte_array_get_as_nat = get && v.byte_array_get_as_nat;
            return b;
        }
        b.nat_ops = 0;
        b.byte_array_size = false;
        b.byte_array_get_as_nat = false;
        self.builtins = Some(b);
        // The checks are the environment's, not the declaration's: their steps count against
        // no budget of its, and an enclosing probe's budget does not stop them.
        // They see every constant of the environment, whatever the declaration being checked
        // sees: the verdicts are the environment's.
        let (budget, hit, steps, poll) = (self.budget, self.budget_hit, self.steps, self.poll_left);
        let limit = self.limit;
        self.budget = u64::MAX;
        self.budget_hit = false;
        self.limit = u32::MAX;
        let mut settled = true;
        let ops = crate::builtins::nat_ops(&self.names);
        for op in ORDER {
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
        let n = self.names.clone();
        if size && is_defn(found, n.byte_array_size) {
            match self.verdict(|k| k.byte_array_size_holds()) {
                Some(ok) => b.byte_array_size = ok,
                None => settled = false,
            }
        }
        if get && is_defn(found, n.byte_array_get_as_nat) {
            match self.verdict(|k| k.byte_array_get_holds()) {
                Some(ok) => b.byte_array_get_as_nat = ok,
                None => settled = false,
            }
        }
        self.budget = budget;
        self.budget_hit = hit;
        self.steps = steps;
        self.poll_left = poll;
        self.limit = limit;
        if settled && let Some(key) = key {
            self.verified = Some(Verified {
                key,
                nat_ops: b.nat_ops,
                byte_array_size: b.byte_array_size,
                byte_array_get_as_nat: b.byte_array_get_as_nat,
            });
        }
        b
    }

    /// Tests: makes the operations of the built-ins' types native whatever their definitions.
    #[cfg(test)]
    pub(super) fn trust_builtins(&mut self) {
        self.trusted = true;
        self.builtins = None;
    }

    /// The verdict of one check: `Some` when it settles the question (it holds, it fails, or it
    /// rejects: the environment's terms say no), `None` when it ran out of steps or declined (no
    /// verdict, which the next session may reach).
    fn verdict(&mut self, f: impl FnOnce(&mut Self) -> R<bool>) -> Option<bool> {
        let eager = self.eager;
        let r = self.probe(BUDGET, f);
        self.eager = eager;
        match r {
            Ok(Some(ok)) => Some(ok),
            Ok(None) => None,
            Err(e) if e.failure == crate::error::Failure::Reject => Some(false),
            Err(_) => None,
        }
    }

    /// The store ids of the types and values of `found`'s constants and their serials (what
    /// [`super::closed`] keys a kept value by: the same constant means the same dependencies), in
    /// name order; `None` when one is a session's own term or the declaration's own constant,
    /// which the next session does not hold.
    fn verified_key(&self, found: &FxHashMap<NameId, ConstantInfo>) -> Option<Vec<u64>> {
        let mut cs: Vec<(&NameId, &ConstantInfo)> = found.iter().collect();
        cs.sort_by_key(|(n, _)| n.raw());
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
            let serial = self.closed_serial(bn)?;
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

    /// Whether `f a b ≡ r` for every `(a, b, r)` of `pts`, `f` not native.
    fn points_hold(&mut self, f: V, pts: &[(u64, u64, u64)]) -> R<bool> {
        for &(a, b, r) in pts {
            let (a, b, r) = (self.nat_lit(a), self.nat_lit(b), self.nat_lit(r));
            let x = self.app2(f, a, b);
            if !self.def_eq(x, r)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The literal `k`, `Nat.zero` for 0 (the value literals reduce to).
    fn nat_lit(&mut self, k: u64) -> V {
        if k == 0 {
            self.w.nat_zero
        } else {
            self.mk_nat_small(k)
        }
    }

    /// The constant of a `Nat` operation checked already, if it is native.
    fn native_op(&mut self, op: usize) -> Option<V> {
        let c = crate::builtins::nat_ops(&self.names)[op];
        self.builtins
            .is_some_and(|b| b.nat_op(op))
            .then(|| self.mk_const(c, LevelsId::EMPTY))
    }

    /// Whether `Nat` operation `op`, the constant `c`, meets its definition's equations or
    /// values (the module's doc).
    fn nat_op_holds(&mut self, op: usize, c: NameId) -> R<bool> {
        let nat = self.w.nat;
        let (z, s) = (self.w.nat_zero, self.w.nat_succ);
        let f = self.mk_const(c, LevelsId::EMPTY);
        if !points(op).is_empty() {
            let pts = points(op);
            return self.points_hold(f, pts);
        }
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

    /// A byte-array literal of `bytes`.
    fn byte_lit(&mut self, bytes: &[u8]) -> V {
        let id = self.st.intern_bytes(bytes);
        self.mk_bytes(id)
    }

    /// `ByteArray.size` at literals of 0, 2 and 3 bytes.
    fn byte_array_size_holds(&mut self) -> R<bool> {
        let size = self.w.byte_array_size;
        for bytes in [&[][..], &[7, 200][..], &[1, 2, 3][..]] {
            let a = self.byte_lit(bytes);
            let x = self.mk_app(size, a);
            let r = self.nat_lit(bytes.len() as u64);
            if !self.def_eq(x, r)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `ByteArray.getAsNat!` at a two-byte literal, in its bounds and past them.
    fn byte_array_get_holds(&mut self) -> R<bool> {
        let get = self.w.byte_array_get_as_nat;
        let a = self.byte_lit(&[7, 200]);
        for (i, r) in [(0, 7), (1, 200), (5, 0)] {
            let (i, r) = (self.nat_lit(i), self.nat_lit(r));
            let x = self.app2(get, a, i);
            if !self.def_eq(x, r)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Whether `found` holds `c` as a definition. A loaded definition's value may be loaded only when
/// it is unfolded ([`Vk::def_value`]): the kernel on `addDecl` holds no value before.
fn is_defn(found: &FxHashMap<NameId, ConstantInfo>, c: NameId) -> bool {
    matches!(found.get(&c), Some(ConstantInfo::Defn(_)))
}
