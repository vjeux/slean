//! Natural numbers that compiled code has found to be small, which have no reference count (spec 047 FR17).

use super::{Translator, ops};
use crate::name::Name;
use crate::types::{Arg, Callable as _, Expr, FnBody, Instr, IrType, VarId};

impl Translator<'_, '_> {
    /// The variables among `ys` that the machine code for `f ys` tests to be small numbers.
    fn tested(&self, f: &Name, ys: &[Arg]) -> Vec<VarId> {
        let Some(sig) = self.jit.env.signature(f) else {
            return Vec::new();
        };
        let tested = sig.c_fn().map_or(&[][..], ops::tested);
        // (a C function has no parameter for what is erased)
        let given = sig.params().iter().zip(ys);
        let given = given.filter(|(p, _)| !matches!(p.ty, IrType::Void | IrType::Erased));
        let of = given.enumerate().filter_map(|(i, (_, a))| match a {
            Arg::Var(x) if tested.contains(&i) => Some(*x),
            _ => None,
        });
        of.collect()
    }

    /// spec 047 FR17: how many instructions behind the `k`th of `b`, an operation on numbers, count its operands. They
    /// are nothing to its fast path, which has tested that these are small.
    pub(super) fn counts_behind(&self, b: &FnBody, k: usize, e: &Expr) -> usize {
        let behind = &b.instrs[k + 1..];
        match (e, behind.first()) {
            (Expr::Fap(f, ys), Some(Instr::Inc { .. } | Instr::Dec { .. })) => {
                counts_of(&self.tested(f, ys), behind)
            }
            _ => 0,
        }
    }
}

/// How many of `instrs`, from the first, count one of `xs`.
fn counts_of(xs: &[VarId], instrs: &[Instr]) -> usize {
    let counts =
        |i: &&Instr| matches!(i, Instr::Inc { x, .. } | Instr::Dec { x, .. } if xs.contains(x));
    instrs.iter().take_while(counts).count()
}
