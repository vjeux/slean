//! What a constant rests on: the constants that a check of it comes to from it alone.
//!
//! Whoever puts constants in an order, looks whether a module sees all that its constants need, or decodes what a check will come to, goes by
//! this one answer (spec 014 FR16). Where one of them forgets something the check still finds it, by its name, wherever it is declared: that was a
//! wrong yes of `leanchecker` more than once.

use crate::decl::{ConstantInfo, QuotKind};
use crate::{ExprId, ExprView, NameId, NatValue, Terms, TermsMut};
use slean_base::hash::table::FxHashSet;
use slean_base::name;
use slean_base::names::NameLit;

/// The constants that the kernel asks for by itself when it checks one that need not name them: those of them that are declared.
#[derive(Clone, Copy, Debug)]
pub struct RestsOn {
    eq: Option<NameId>,
    quot: Option<NameId>,
    quot_mk: Option<NameId>,
    /// A number's type, and a text's.
    nat: Option<NameId>,
    string: Option<NameId>,
    /// What a text is taken apart into, `String.ofList [Char.ofNat 97, …]`, where these are there. (What it's made of besides comes by the types of
    /// these two and by `String`'s constructor.)
    of_list: Option<NameId>,
    of_nat: Option<NameId>,
}

impl RestsOn {
    /// For constants whose names and terms are `t`'s, or of what `t` lies on. `is_declared`: whether one of them has this name.
    pub fn new(t: &mut impl TermsMut, is_declared: impl Fn(NameId) -> bool) -> RestsOn {
        let mut there = |n: NameLit| Some(t.mk_name_lit(n)).filter(|n| is_declared(*n));
        RestsOn {
            eq: there(name!("Eq")),
            quot: there(name!("Quot")),
            quot_mk: there(name!("Quot.mk")),
            nat: there(name!("Nat")),
            string: there(name!("String")),
            of_list: there(name!("String.ofList")),
            of_nat: there(name!("Char.ofNat")),
        }
    }

    /// What a text is taken apart into, and no term need name. A module that declares one of these can be put in an order in which a check that needs it
    /// comes before it ([`RestsOn::needs`]).
    pub fn of_texts(&self) -> impl Iterator<Item = NameId> {
        self.of_list.into_iter().chain(self.of_nat)
    }

    /// Adds to `out` what `c` rests on: what its terms do ([`RestsOn::of_term`]), what belongs with it ([`ConstantInfo::related`]), and what the
    /// kernel asks for by itself. `visited` is scratch, the terms that were walked through already. (A value that was left out, `ExprId::NONE`,
    /// is no term.)
    pub fn of(
        &self,
        t: &impl Terms,
        c: &ConstantInfo,
        visited: &mut FxHashSet<u32>,
        out: &mut FxHashSet<NameId>,
    ) {
        if self.needs(t, c, visited, out) {
            out.extend(self.of_texts());
        }
    }

    /// Of these those that have to be declared before `c`: all but what a text is taken apart into, which can be made with texts itself. Whether
    /// `c` has a text.
    pub fn needs(
        &self,
        t: &impl Terms,
        c: &ConstantInfo,
        visited: &mut FxHashSet<u32>,
        out: &mut FxHashSet<NameId>,
    ) -> bool {
        out.extend(c.related());
        out.extend(self.by_itself(c));
        let terms = c.exprs().filter(|&e| e != ExprId::NONE);
        terms.fold(false, |text, e| self.in_term(t, e, visited, out) | text)
    }

    /// Adds to `out` what the term `e` rests on: the constants that it names, and what its literals stand for.
    pub fn of_term(
        &self,
        t: &impl Terms,
        e: ExprId,
        visited: &mut FxHashSet<u32>,
        out: &mut FxHashSet<NameId>,
    ) {
        if self.in_term(t, e, visited, out) {
            out.extend(self.of_texts());
        }
    }

    /// Adds what `e` names and its literals' types to `out`. Whether it has a text.
    fn in_term(
        &self,
        t: &impl Terms,
        e: ExprId,
        visited: &mut FxHashSet<u32>,
        out: &mut FxHashSet<NameId>,
    ) -> bool {
        let its = names_in(t, e, visited, out);
        out.extend(self.nat.filter(|_| its.number));
        out.extend(self.string.filter(|_| its.text));
        its.text
    }

    /// What the kernel asks for by itself when it checks `c`: for a constant of the quotient package `Eq`, of which it has to be the one that Lean
    /// has (`quot.cpp`, `check_eq_type`), and those of the package that come before it.
    fn by_itself(&self, c: &ConstantInfo) -> impl Iterator<Item = NameId> {
        let its = match c {
            ConstantInfo::Quot(q) => match q.kind {
                QuotKind::Type => [self.eq, None, None],
                QuotKind::Ctor | QuotKind::Lift => [self.eq, self.quot, None],
                QuotKind::Ind => [self.eq, self.quot, self.quot_mk],
            },
            _ => [None; 3],
        };
        let name = c.name();
        its.into_iter().flatten().filter(move |n| *n != name)
    }
}

/// `Expr.getUsedConstants` of `e` (Lean/Util/FoldConsts.lean), behind those that `out` has already: a function's constants before its argument's, a type's before those of what's
/// below it, a projection's structure before what it's a part of; each once in a call.
pub fn used_constants(t: &impl Terms, e: ExprId, out: &mut Vec<NameId>) {
    let (mut visited, mut met) = (FxHashSet::default(), FxHashSet::default());
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !visited.insert(e.0) {
            continue;
        }
        let v = t.expr_view(e);
        if let ExprView::Const(n, _) | ExprView::Proj(n, ..) = v
            && met.insert(n)
        {
            out.push(n);
        }
        stack.extend(v.subterms().into_iter().rev().flatten());
    }
}

/// Which literals a term has: no constant's name in it says so.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Literals {
    /// A `Nat`.
    pub number: bool,
    /// A `String`.
    pub text: bool,
}

/// Adds the constants that `e` names to `out` (a projection names its structure). `visited` is scratch, the terms that were walked through already.
pub fn names_in(
    t: &impl Terms,
    e: ExprId,
    visited: &mut FxHashSet<u32>,
    out: &mut FxHashSet<NameId>,
) -> Literals {
    let mut its = Literals::default();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !visited.insert(e.0) {
            continue;
        }
        let v = t.expr_view(e);
        match v {
            ExprView::Const(n, _) | ExprView::Proj(n, ..) => _ = out.insert(n),
            ExprView::Nat(NatValue::Small(_) | NatValue::Big(_)) => its.number = true,
            ExprView::Str(_) => its.text = true,
            _ => {}
        }
        stack.extend(v.subterms().into_iter().flatten());
    }
    its
}
