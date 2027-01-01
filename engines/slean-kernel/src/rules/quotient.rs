//! `Quot`: `Quot.lift f h (Quot.mk r a)` is `f a` to the kernel, whatever types and proofs stand beside them (`quot_reduce_rec`). That's what a recursor does on a type with one
//! constructor. So that's what the two are here: `Quot.mk` a constructor with two parameters and one field, `Quot.lift` a recursor whose rule is `fun α r β f h a => f a`.
//!
//! One thing isn't the same: the kernel takes a field only of an inductive type's constructor. So whoever takes one of what's called `Quot` is left to it
//! (`Machine::is_no_structure`). And it goes by the name `Quot.lift`, whatever constant has that. An import can give it to anything, so it's known here only where it's the quotients' own.

use super::*;
use slean_term::decl::{ConstantVal, ConstructorVal, QuotKind, RecursorRule, RecursorVal};
use slean_term::{BinderInfo, Shape};

impl Machine {
    /// `Quot.mk` as a constructor, `Quot.lift` as a recursor. A definition that's called `Quot.mk` is that definition.
    pub(super) fn of_a_quotient<'a, W: World<'a>>(
        &self,
        w: &mut W,
        c: NameId,
    ) -> Option<&'a ConstantInfo> {
        let (quot, mk) = (self.n.quot, self.n.quot_mk);
        let is_ctor =
            |c: &ConstantInfo| matches!(c, ConstantInfo::Quot(q) if q.kind == QuotKind::Ctor);
        match w.info(c)? {
            its if c == mk && is_ctor(its) => w.made(c, |_| {
                Some(ConstantInfo::Ctor(ConstructorVal {
                    cval: its.cval().clone(),
                    induct: quot,
                    cidx: 0,
                    num_params: 2,
                    num_fields: 1,
                    is_unsafe: false,
                }))
            }),
            other if c == mk => Some(other),
            ConstantInfo::Quot(q)
                if q.kind == QuotKind::Lift && w.info(mk).is_some_and(is_ctor) =>
            {
                w.made(c, |st| {
                    Some(ConstantInfo::Rec(lift(st, q.cval.clone(), quot, mk)?))
                })
            }
            _ => None,
        }
    }
}

/// `Quot.lift`, by its own type: `{α} {r} {β} (f) (h) (q : Quot r) → β`. `None` where that has fewer binders.
fn lift(
    st: &mut (impl Terms + TermsMut),
    cval: ConstantVal,
    quot: NameId,
    mk: NameId,
) -> Option<RecursorVal> {
    const BEFORE: usize = 5;
    let mut types = [ExprId::NONE; BEFORE];
    let mut at = cval.ty;
    for t in &mut types {
        let Shape::Pi(a, b) = st.expr(at).shape() else {
            return None;
        };
        (*t, at) = (a, b);
    }
    // under all five: `fun a : α => f a`
    let [alpha, f, a] = [4, 2, 0].map(|i| st.mk_bvar(i));
    let fa = st.mk_app(f, a);
    let given =
        |st: &mut _, t, b| TermsMut::mk_lam(st, NameId::ANONYMOUS, t, b, BinderInfo::Default);
    let rhs = given(st, alpha, fa);
    let rhs = types.iter().rev().fold(rhs, |b, t| given(st, *t, b));
    Some(RecursorVal {
        cval,
        all: vec![quot],
        num_params: 2,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        rules: vec![RecursorRule {
            ctor: mk,
            nfields: 1,
            rhs,
        }],
        k: false,
        is_unsafe: false,
    })
}
