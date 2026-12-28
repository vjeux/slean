//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Den.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): clearing the inverses of numerals from ring
//! constraints of fields of characteristic zero before they become linarith constraints.

use super::known::{Given, RingDiseq, RingEqn, RingIneq};
use super::linear_m::{get_struct, with_ring_m};
use super::ring_poly::{RingPoly, power};
use crate::grind::handles::Res;
use lean_types::monad::LinearM;
use lean_types::prelude::*;
use slean_base::sync::Arc;
use slean_meta_arena::grind::linear::cnstr::{RingDiseqCnstr, RingEqCnstr, RingIneqCnstr, RingWhy};
use slean_meta_arena::grind::shared::shared;

/// `cleanupDenominators' c getPoly updateCnstr`: in a field of characteristic zero, each variable
/// with an inverted numeral is cancelled by multiplying through by the numeral's power.
fn cleanup<C>(
    m: &mut LinearM<'_>,
    mut c: Arc<C>,
    poly: impl Fn(&C) -> &RingPoly,
    made: impl Fn(&C, RingPoly, RingWhy<Given, C>) -> C,
) -> Res<Arc<C>> {
    let s = get_struct(m)?;
    let char_is_zero = s.char_inst_q().get().is_some_and(|c| c.snd().is_zero());
    if s.field_inst_q().get().is_none() || !char_is_zero {
        return Ok(c);
    }
    with_ring_m(m, |r| {
        while let Some((val, x)) = poly(&c).inverse(r)? {
            let n = poly(&c).degree_of(&x);
            let p = poly(&c).times(&power(&val, &n)).cancel(&val, &x);
            let why = RingWhy::CancelDen(Arc::clone(&c), val, x, n);
            c = shared(made(&c, p, why));
        }
        Ok(c)
    })
}

/// `c.cleanupDenominators`
pub(super) fn ineq(m: &mut LinearM<'_>, c: RingIneq) -> Res<RingIneq> {
    let made = |c: &RingIneqCnstr<Given>, p, why| RingIneqCnstr {
        p,
        strict: c.strict,
        why,
    };
    cleanup(m, c, |c| &c.p, made)
}

/// `c.cleanupDenominators`
pub(super) fn eq(m: &mut LinearM<'_>, c: RingEqn) -> Res<RingEqn> {
    cleanup(m, c, |c| &c.p, |_, p, why| RingEqCnstr { p, why })
}

/// `c.cleanupDenominators` (only without nat zero divisors).
pub(super) fn diseq(m: &mut LinearM<'_>, c: RingDiseq) -> Res<RingDiseq> {
    if get_struct(m)?.no_nat_div_inst_q().get().is_none() {
        return Ok(c);
    }
    cleanup(m, c, |c| &c.p, |_, p, why| RingDiseqCnstr { p, why })
}
