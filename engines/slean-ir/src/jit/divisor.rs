//! spec 015 FR118: a small natural number divided by a literal.
//!
//! A small number has 63 bits, one less than a word. So a multiplication by one word and a shift give the quotient by any divisor, where a
//! word of 64 bits can need a product of 129. `proofs/MachineCode.lean` has the proofs (`Divisor`, `quotient_by_literal`).

use cranelift_codegen::ir::{self, InstBuilder as _, types};

use super::Translator;
use crate::abi::Runtime;

/// How to divide a small number by a literal.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum Divisor {
    /// By 2 to this power.
    Power(u32),
    /// The quotient is the high word of `times` times the dividend, shifted by `shift`.
    Other { times: u64, shift: u32 },
}

impl Divisor {
    /// The one of `d`, a small number; none of 0.
    ///
    /// With `p` 2 to the power of `64 + shift`, where `2^(shift + 1)` is the first power of two above `d`, `times` is the first number for
    /// which `times * d` is above `p`. It's above by `d` at most, which isn't enough to come to another quotient for any dividend.
    pub fn of(d: u64) -> Option<Divisor> {
        if d.is_power_of_two() {
            return (d < 1 << 63).then_some(Divisor::Power(d.trailing_zeros()));
        }
        let shift = d.checked_ilog2()?;
        let p = 1u128 << (64 + shift);
        let times = u64::try_from(p / u128::from(d) + 1).ok()?;
        // (what the proof asks for)
        let above = (u128::from(times) * u128::from(d)).checked_sub(p)?;
        let right = shift < 63 && above > 0 && above <= 2 << shift;
        right.then_some(Divisor::Other { times, shift })
    }
}

impl Translator<'_, '_> {
    /// `lean_nat_div` (`div`) or `lean_nat_mod` of `a` by `b`, the box of the literal that `by` is of. `small`: `a` is known to be a small
    /// number; `slow`: the runtime's function for one that isn't.
    pub(super) fn nat_by_literal(
        &mut self,
        a: ir::Value,
        b: ir::Value,
        small: bool,
        slow: Runtime,
        div: bool,
        by: Divisor,
    ) -> ir::Value {
        self.nat_binop_known(a, b, [small, true], types::I64, slow, |t, a, b| match by {
            Divisor::Power(k) if div => {
                // `box(x >> k) == ((a >> (k + 1)) << 1) | 1`.
                let q = t.b.ins().ushr_imm_u(a, i64::from(k) + 1);
                t.box_usize_small(q)
            }
            Divisor::Power(k) => {
                // `box(x & (2^k - 1)) == (a & (2^(k + 1) - 1)) | 1`.
                let r = t.b.ins().band_imm_u(a, ((2u64 << k) - 1) as i64);
                t.b.ins().bor_imm_u(r, 1)
            }
            Divisor::Other { times, shift } => {
                let x = t.unbox_small(a);
                let times = t.b.ins().iconst(types::I64, times as i64);
                let high = t.b.ins().umulhi(x, times);
                let q = t.b.ins().ushr_imm_u(high, i64::from(shift));
                if div {
                    return t.box_usize_small(q);
                }
                let d = t.unbox_small(b);
                let whole = t.b.ins().imul(q, d);
                let left = t.b.ins().isub(x, whole);
                t.box_usize_small(left)
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Divisor;

    /// spec 015 FR118: every small number but 0 has its way to divide by it, and by that each quotient is right: at both ends of the
    /// dividends, around the divisor's multiples, and at the edges of words.
    #[test]
    fn a_literal_has_the_numbers_that_divide_by_it() {
        let most = (1u64 << 63) - 1;
        let edges = (1..63).flat_map(|k| [(1u64 << k) - 1, 1 << k, (1 << k) + 1]);
        let some = [
            100000,
            1000003,
            1_000_000_007,
            most / 2,
            most / 3,
            most - 1,
            most,
        ];
        for d in (1..3000).chain(edges).chain(some) {
            let by = Divisor::of(d).unwrap_or_else(|| panic!("{d} has none"));
            let around =
                [0, 1, 2, most / d / 2, most / d - 1, most / d].map(|q| q.min(most / d) * d);
            let around = around
                .into_iter()
                .flat_map(|n| [n.saturating_sub(1), n, n + 1]);
            for x in around
                .chain([0, 1 << 31, 1 << 32, most - 1, most])
                .filter(|x| *x <= most)
            {
                let quotient = match by {
                    Divisor::Power(k) => x >> k,
                    Divisor::Other { times, shift } => {
                        ((u128::from(x) * u128::from(times)) >> 64) as u64 >> shift
                    }
                };
                assert_eq!(quotient, x / d, "{x} / {d} by {by:?}");
            }
        }
        assert_eq!(Divisor::of(0), None);
        assert_eq!(Divisor::of(8), Some(Divisor::Power(3)));
    }
}
