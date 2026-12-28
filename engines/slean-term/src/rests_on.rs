//! What a constant rests on: the constants that a check of it comes to from it alone.
//!
//! Whoever puts constants in an order, looks whether a module sees all that its constants need, or decodes what a check will come to, goes by
//! this one answer (spec 014 FR16). Where one of them forgets something the check still finds it, by its name, wherever it is declared: that was a
//! wrong yes of `leanchecker` more than once.

use crate::decl::{ConstantInfo, QuotKind};
use crate::{ExprId, ExprView, NameId, NatValue, Terms, TermsMut};
use slean_base::hash::table::FxHashSet;
use slean_base::name;

/// The names of the constants that the kernel asks for by itself when it checks a constant that need not name them.
#[derive(Clone, Copy, Debug)]
pub struct RestsOn {
    eq: NameId,
    quot: NameId,
    quot_mk: NameId,
}

impl RestsOn {
    /// For constants whose names and terms are `t`'s.
    pub fn new(t: &mut impl TermsMut) -> RestsOn {
        RestsOn {
            eq: t.mk_name_lit(name!("Eq")),
            quot: t.mk_name_lit(name!("Quot")),
            quot_mk: t.mk_name_lit(name!("Quot.mk")),
        }
    }

    /// Adds to `out` what `c` rests on: what its terms name, what belongs with it ([`ConstantInfo::related`]), and what the kernel asks for by
    /// itself. `visited` is scratch, the terms that were walked through already. Whether its terms have a literal: that rests on `Nat` or
    /// `String` besides, and on what these are made of. (A value that was left out, `ExprId::NONE`, is no term.)
    pub fn of(
        &self,
        t: &impl Terms,
        c: &ConstantInfo,
        visited: &mut FxHashSet<u32>,
        out: &mut FxHashSet<NameId>,
    ) -> bool {
        out.extend(c.related());
        out.extend(self.by_itself(c));
        let terms = c.exprs().filter(|&e| e != ExprId::NONE);
        terms.fold(false, |lit, e| names_in(t, e, visited, out) | lit)
    }

    /// What the kernel asks for by itself when it checks `c`: for a constant of the quotient package `Eq`, of which it has to be the one that Lean
    /// has (`quot.cpp`, `check_eq_type`), and those of the package that come before it.
    fn by_itself(&self, c: &ConstantInfo) -> impl Iterator<Item = NameId> {
        let its: &[NameId] = match c {
            ConstantInfo::Quot(q) => match q.kind {
                QuotKind::Type => &[self.eq],
                QuotKind::Ctor | QuotKind::Lift => &[self.eq, self.quot],
                QuotKind::Ind => &[self.eq, self.quot, self.quot_mk],
            },
            _ => &[],
        };
        let name = c.name();
        its.to_vec().into_iter().filter(move |n| *n != name)
    }
}

/// Adds the constants that `e` names to `out` (a projection names its structure). `visited` is scratch, the terms that were walked through already.
/// Whether `e` has a literal.
pub fn names_in(
    t: &impl Terms,
    e: ExprId,
    visited: &mut FxHashSet<u32>,
    out: &mut FxHashSet<NameId>,
) -> bool {
    let mut lit = false;
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !visited.insert(e.0) {
            continue;
        }
        let v = t.expr_view(e);
        match v {
            ExprView::Const(n, _) | ExprView::Proj(n, ..) => _ = out.insert(n),
            ExprView::Nat(NatValue::Small(_) | NatValue::Big(_)) | ExprView::Str(_) => lit = true,
            _ => {}
        }
        stack.extend(v.subterms().into_iter().flatten());
    }
    lit
}
