//! `omega`'s delayed proofs as terms: `Justification.proof`, `Problem.proveFalse` and the rest of `Core.lean` and `Frontend.lean`
//! that runs once a contradiction is found.
//!
//! Lean's builds a proof at each use, and a contradiction can use one a million times. Here it's built once for the same atoms, in
//! cases where `Meta` says the same of them ([`With`]). The names that Lean's calls take are taken again at each use, as many as the
//! second build takes: from then on `Meta`'s caches have what the first one asked (spec 027 FR18). Where something is traced nothing
//! is shared, since each build traces.

use super::problem::{Coeffs, Constraint, Justification, Linear, Why, combo};
use super::{Proof, ProofId, Run, app, app_at, int, mk_refl_as, terms, zero};
use crate::app_builder::{
    dec_level, mk_app_m, mk_decide_proof, mk_eq, mk_eq_symm, mk_eq_trans, mk_expected_prop_hint,
};
use crate::assign::lctx_code;
use crate::ctx::Effects;
use crate::defeq::eqv;
use crate::offset::mk_nat_lit;
use crate::simp_arith::int_to_expr;
use crate::terms::{head_const, mk_const, name};
use crate::{ArenaCtx, Checker, FxHashMap, R};
use slean_base::name;
use slean_base::names::NameLit;
use slean_term::{ExprId, ExprView, Integer, LevelId, NameId, Terms as _, TermsMut as _};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

/// What a proof is of.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Of {
    Justification(This),
    Assumption(usize),
    Linear(ProofId),
}

/// This justification, not one that says the same. (It stays as long as something is known of it, and with it its address.)
#[derive(Clone)]
pub(super) struct This(Rc<Justification>);

impl PartialEq for This {
    fn eq(&self, other: &This) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for This {}

impl Hash for This {
    fn hash<H: Hasher>(&self, h: &mut H) {
        Rc::as_ptr(&self.0).hash(h);
    }
}

/// What each build after the first does besides.
#[derive(Clone, Copy)]
enum Again {
    /// It was built once: the next build tells.
    Unknown,
    /// This.
    Does(Effects),
    /// It has a metavariable, and may be another term once that's assigned.
    Anew,
}

/// What a proof is built with, besides what it's of.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct With {
    /// `atomsCoeffs`
    atoms: ExprId,
    /// How many of its variables are out of scope. `CanonM` keeps the first of several atoms that are the same, and that can be one of an
    /// earlier case, about its hypothesis; `mkAppM` refuses a term with such a variable. (Each case's hypothesis is a new variable, so
    /// one that's out of scope never comes back: of two times with the same atoms, as many are the same ones.)
    gone: usize,
    /// The last local instance, a case's hypothesis: whichever others there are were there before it.
    instance: Option<(NameId, u32)>,
}

/// The terms made so far.
#[derive(Default)]
pub(super) struct Built {
    proofs: FxHashMap<(Of, With), (ExprId, Again)>,
    /// `atomsCoeffs`, of the atoms as they are, and how many of its variables are [`With::gone`].
    atoms: Option<(ExprId, usize)>,
    numbers: FxHashMap<Integer, ExprId>,
    lists: FxHashMap<Coeffs, ExprId>,
}

impl Built {
    pub(super) fn atoms_changed(&mut self) {
        self.atoms = None;
    }
}

/// `coordinate_eval_0` to `coordinate_eval_9`
const COORDINATES: [NameLit; 10] = [
    name!("Lean.Omega.LinearCombo.coordinate_eval_0"),
    name!("Lean.Omega.LinearCombo.coordinate_eval_1"),
    name!("Lean.Omega.LinearCombo.coordinate_eval_2"),
    name!("Lean.Omega.LinearCombo.coordinate_eval_3"),
    name!("Lean.Omega.LinearCombo.coordinate_eval_4"),
    name!("Lean.Omega.LinearCombo.coordinate_eval_5"),
    name!("Lean.Omega.LinearCombo.coordinate_eval_6"),
    name!("Lean.Omega.LinearCombo.coordinate_eval_7"),
    name!("Lean.Omega.LinearCombo.coordinate_eval_8"),
    name!("Lean.Omega.LinearCombo.coordinate_eval_9"),
];

/// How many variables of `e` aren't in the local context.
fn out_of_scope<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> usize {
    if !chk.st.expr(e).has_own_fvar() {
        return 0;
    }
    let there = chk.ctx.mctx().current_lctx();
    let xs = slean_kernel::walk::fvars(&chk.st, e).into_iter();
    let codes = xs.filter_map(|x| lctx_code(chk, x));
    codes.filter(|c| !there.contains(c)).count()
}

impl Run {
    // Numbers as terms.

    /// `toExpr (i : Int)`
    fn number<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, i: &Integer) -> ExprId {
        if let Some(&e) = self.built.numbers.get(i) {
            return e;
        }
        let e = int_to_expr(chk, i);
        self.built.numbers.insert(i.clone(), e);
        e
    }

    /// `toExpr (xs : List Int)`
    pub(super) fn list<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, xs: &Coeffs) -> ExprId {
        if let Some(&e) = self.built.lists.get(xs) {
            return e;
        }
        let items: Vec<_> = xs.iter().map(|x| self.number(chk, x)).collect();
        let e = terms::coeffs(chk, &items);
        self.built.lists.insert(xs.clone(), e);
        e
    }

    /// `toExpr (s : Constraint)`
    fn constraint<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, s: &Constraint) -> ExprId {
        let bounds = [&s.lower, &s.upper].map(|x| x.as_ref().map(|x| self.number(chk, x)));
        terms::constraint(chk, bounds)
    }

    /// `toExpr (lc : LinearCombo)`
    fn combination<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, lc: &Linear) -> ExprId {
        let (c, xs) = (self.number(chk, &lc.constant), self.list(chk, &lc.coeffs));
        terms::combination(chk, c, xs)
    }

    /// `mkListLit Int` of the atoms from `first` on; all of them: `atomsList`.
    pub(super) fn atoms_list<C: ArenaCtx>(
        &self,
        chk: &mut Checker<'_, C>,
        first: usize,
    ) -> R<ExprId> {
        let int = int(chk);
        let u = dec_level(chk, int)?;
        let atoms: Vec<_> = self.atoms[first..].iter().map(|a| a.0).collect();
        Ok(terms::int_list(chk, u, &atoms))
    }

    /// `atomsCoeffs`
    pub(super) fn atoms_term<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>) -> R<ExprId> {
        if let Some((v, _)) = self.built.atoms
            && !C::asked(chk).any()
        {
            return Ok(v);
        }
        let atoms = self.atoms_list(chk, 0)?;
        let v = app(chk, name!("Lean.Omega.Coeffs.ofList"), &[atoms]);
        self.built.atoms = Some((v, out_of_scope(chk, v)));
        Ok(v)
    }

    // Proofs as terms.

    /// The proof of `of`, `build`'s: see above.
    fn once<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        of: Of,
        build: impl FnOnce(&mut Self, &mut Checker<'_, C>) -> R<ExprId>,
    ) -> R<ExprId> {
        chk.check_stack()?;
        // (`atomsCoeffs` does nothing but make its term.)
        self.atoms_term(chk)?;
        let Some((atoms, gone)) = self.built.atoms.filter(|_| !C::asked(chk).any()) else {
            return build(self, chk);
        };
        let instance = chk.ctx.mctx().open.insts().last().copied();
        let with = With {
            atoms,
            gone,
            instance,
        };
        let of = (of, with);
        let known = self.built.proofs.get(&of).copied();
        if let Some((e, Again::Does(effects))) = known {
            if effects != Effects::default() {
                chk.ctx.repeat(effects);
            }
            return Ok(e);
        }
        let done = |chk: &Checker<'_, C>| chk.ctx.effects().unwrap_or_default().0;
        let before = done(chk);
        let e = build(self, chk)?;
        let effects = done(chk).since(before);
        let again = match known {
            _ if chk.st.expr(e).has_mvar() => Again::Anew,
            // (What `Meta`'s caches have only grows, so that a second build does nothing either.)
            None if effects != Effects::default() => Again::Unknown,
            _ => Again::Does(effects),
        };
        self.built.proofs.insert(of, (e, again));
        Ok(e)
    }

    /// `proveFalse j assumptions`
    pub(super) fn prove_false<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        j: &Rc<Justification>,
    ) -> R<ExprId> {
        let v = self.atoms_term(chk)?;
        let prf = self.justification(chk, v, j)?;
        let (s, xs) = self.said(chk, j);
        impossible(chk, [s, xs, v, prf])
    }

    /// The constraint that `j` is for and its coefficients.
    fn said<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        j: &Justification,
    ) -> (ExprId, ExprId) {
        (
            self.constraint(chk, &j.constraint),
            self.list(chk, &j.coeffs),
        )
    }

    /// `j.proof v assumptions`
    fn justification<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        v: ExprId,
        j: &Rc<Justification>,
    ) -> R<ExprId> {
        self.once(chk, Of::Justification(This(j.clone())), |run, chk| {
            run.justification_anew(chk, v, j)
        })
    }

    /// `tidyProof s x v prf`, of `j`'s proof. (Nothing else uses `j`, so that nothing is known of it.)
    fn tidied<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        v: ExprId,
        j: &Justification,
    ) -> R<ExprId> {
        let prf = self.justification_anew(chk, v, j)?;
        let (s, xs) = self.said(chk, j);
        Ok(app(chk, name!("Lean.Omega.tidy_sat"), &[s, xs, v, prf]))
    }

    fn justification_anew<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        v: ExprId,
        j: &Justification,
    ) -> R<ExprId> {
        match &j.why {
            &Why::Assumption(_, i) => {
                self.once(chk, Of::Assumption(i), |run, chk| run.assumption(chk, i))
            }
            Why::Tidy(k) => self.tidied(chk, v, k),
            Why::TidyCombo(a, k, b, l) => self.tidied(chk, v, &combo(a.clone(), k, b.clone(), l)),
            Why::Combine(k, l) => {
                let ps = self.justification(chk, v, k)?;
                let pt = self.justification(chk, v, l)?;
                let ((s, xs), (t, _)) = (self.said(chk, k), self.said(chk, l));
                let lemma = name!("Lean.Omega.Constraint.combine_sat'");
                Ok(app(chk, lemma, &[s, t, xs, v, ps, pt]))
            }
            Why::Combo(a, k, b, l) => {
                let px = self.justification(chk, v, k)?;
                let py = self.justification(chk, v, l)?;
                let ((s, xs), (t, ys)) = (self.said(chk, k), self.said(chk, l));
                let (a, b) = (self.number(chk, a), self.number(chk, b));
                let lemma = name!("Lean.Omega.combo_sat'");
                Ok(app(chk, lemma, &[s, t, a, xs, b, ys, v, px, py]))
            }
            Why::Bmod(m, r, i, k) => {
                let w = self.justification(chk, v, k)?;
                let (m, i) = (mk_nat_lit(chk, m), mk_nat_lit(chk, i));
                let (r, xs) = (self.number(chk, r), self.said(chk, k).1);
                bmod_proof(chk, [m, r, i, xs, v, w])
            }
        }
    }

    /// `addEquality_proof` or `addInequality_proof`, with the proof that `addIntEquality` or `addIntInequality` gives it.
    fn assumption<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, i: usize) -> R<ExprId> {
        let of = &self.assumptions[i];
        let (equality, h, lc, proof) = (of.equality, of.h, of.lc.clone(), of.proof);
        let v = self.atoms_term(chk)?;
        let prf = self.linear_proof(chk, proof)?;
        let (lemma, prf) = match equality {
            true => {
                let symm = mk_eq_symm(chk, prf)?;
                let prf = mk_eq_trans(chk, symm, h)?;
                (name!("Lean.Omega.Constraint.addEquality_sat"), prf)
            }
            false => {
                let prf = mk_app_m(chk, name!("le_of_le_of_eq"), &[h, prf])?;
                (name!("Lean.Omega.Constraint.addInequality_sat"), prf)
            }
        };
        let (c, xs) = (self.number(chk, &lc.constant), self.list(chk, &lc.coeffs));
        Ok(app(chk, lemma, &[c, xs, v, prf]))
    }

    /// The proof that a linear combination of the atoms as they are now is its term.
    fn linear_proof<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, p: ProofId) -> R<ExprId> {
        self.once(chk, Of::Linear(p), |run, chk| run.linear_proof_anew(chk, p))
    }

    fn linear_proof_anew<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        p: ProofId,
    ) -> R<ExprId> {
        let eval = |s: &'static [NameLit; 2]| *s;
        const ADD: [NameLit; 2] = [
            name!("Lean.Omega.LinearCombo.add_eval"),
            name!("Lean.Omega.Int.add_congr"),
        ];
        const SUB: [NameLit; 2] = [
            name!("Lean.Omega.LinearCombo.sub_eval"),
            name!("Lean.Omega.Int.sub_congr"),
        ];
        match self.proofs[p.0 as usize].clone() {
            Proof::Rfl(e, lc) => {
                let lc = self.combination(chk, &lc);
                let v = self.atoms_term(chk)?;
                let value = app(chk, name!("Lean.Omega.LinearCombo.eval"), &[lc, v]);
                mk_refl_as(chk, e, value)
            }
            Proof::Atom(e, i) => self.coordinate(chk, e, i),
            Proof::Rewrite(rw, p) => {
                let prf = self.linear_proof(chk, p)?;
                mk_eq_trans(chk, rw, prf)
            }
            of @ (Proof::Add(_) | Proof::Sub(_)) => {
                let (sides, [lemma, congr]) = match &of {
                    Proof::Add(sides) => (sides, eval(&ADD)),
                    Proof::Sub(sides) => (sides, eval(&SUB)),
                    _ => unreachable!("one of the two"),
                };
                let [(l, p), (r, q)] = &**sides;
                let (l, r) = (self.combination(chk, l), self.combination(chk, r));
                let v = self.atoms_term(chk)?;
                let value = app(chk, lemma, &[l, r, v]);
                self.congruence(chk, congr, &[*p, *q], value)
            }
            Proof::Neg(l, p) => {
                let l = self.combination(chk, &l);
                let v = self.atoms_term(chk)?;
                let value = app(chk, name!("Lean.Omega.LinearCombo.neg_eval"), &[l, v]);
                self.congruence(chk, name!("Lean.Omega.Int.neg_congr"), &[p], value)
            }
            Proof::Mul(sides) => {
                let [(l, p), (r, q)] = &*sides;
                let [a, b] = [l, r].map(|l| {
                    let xs = self.list(chk, &l.coeffs);
                    app(chk, name!("Lean.Omega.Coeffs.isZero"), &[xs])
                });
                let or = app(chk, name!("Or"), &[a, b]);
                let h = mk_decide_proof(chk, or)?;
                let (l, r) = (self.combination(chk, l), self.combination(chk, r));
                let v = self.atoms_term(chk)?;
                let lemma = name!("Lean.Omega.LinearCombo.mul_eval");
                let value = app(chk, lemma, &[l, r, v, h]);
                self.congruence(chk, name!("Lean.Omega.Int.mul_congr"), &[*p, *q], value)
            }
            Proof::Default => Ok(mk_const(chk, name!("_inhabitedExprDummy"), &[])),
        }
    }

    /// `mkEqTrans (← mkAppM congr (← ps…)) (← mkEqSymm value)`
    fn congruence<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        congr: NameLit,
        ps: &[ProofId],
        value: ExprId,
    ) -> R<ExprId> {
        let ps = ps.iter().map(|&p| self.linear_proof(chk, p));
        let ps = ps.collect::<R<Vec<_>>>()?;
        let h = mk_app_m(chk, congr, &ps)?;
        let value = mk_eq_symm(chk, value)?;
        mk_eq_trans(chk, h, value)
    }

    /// `mkCoordinateEvalAtomsEq e i`
    fn coordinate<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        i: usize,
    ) -> R<ExprId> {
        if let Some(&lemma) = COORDINATES.get(i) {
            let tail = self.atoms_list(chk, i + 1)?;
            let mut args: Vec<_> = self.atoms[..=i].iter().map(|a| a.0).collect();
            args.push(tail);
            let value = app(chk, lemma, &args);
            return mk_eq_symm(chk, value);
        }
        let v = self.atoms_term(chk)?;
        let n = mk_nat_lit(chk, &i.into());
        let get = app(chk, name!("Lean.Omega.Coeffs.get"), &[v, n]);
        let value = app(
            chk,
            name!("Lean.Omega.LinearCombo.coordinate_eval"),
            &[n, v],
        );
        if unfolds(chk, e) {
            return self.looked_up(chk, e, i, [v, n, get, value]);
        }
        let eq = mk_refl_as(chk, e, get)?;
        let value = mk_eq_symm(chk, value)?;
        mk_eq_trans(chk, eq, value)
    }

    /// spec 027 FR19: the same for an atom that a kernel would unfold, `v` being the atoms, `get` `v.get n` and `value` the proof
    /// that the combination's value is `get`. `IntList.get L n` is `(some a).getD 0` by `rfl`, where only the lookup can be
    /// unfolded, and that is `a`.
    fn looked_up<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        i: usize,
        [v, n, get, value]: [ExprId; 4],
    ) -> R<ExprId> {
        let a = self.atoms[i].0;
        let (int, zero) = (int(chk), zero(chk));
        let (none, one) = ([LevelId::ZERO], [chk.st.mk_succ(LevelId::ZERO)]);
        let ExprView::App(_, atoms) = chk.st.expr_view(v) else {
            unreachable!("`Coeffs.ofList` of the atoms")
        };
        let get_a = app(chk, name!("Lean.Omega.IntList.get"), &[atoms, n]);
        let some = app_at(chk, name!("Option.some"), &none, &[int, a]);
        let found = app_at(chk, name!("Option.getD"), &none, &[int, some, zero]);
        let lookup = {
            let h = app_at(chk, name!("Eq.refl"), &one, &[int, get_a]);
            let p = app_at(chk, name!("Eq"), &one, &[int, get_a, found]);
            mk_expected_prop_hint(chk, h, p)
        };
        let is_a = app_at(chk, name!("Option.getD_some"), &none, &[int, a, zero]);
        let (symm, trans) = (name!("Eq.symm"), name!("Eq.trans"));
        let to_a = app_at(chk, trans, &one, &[int, get_a, found, a, lookup, is_a]);
        let from_a = app_at(chk, symm, &one, &[int, get_a, a, to_a]);
        let lc = app(chk, name!("Lean.Omega.LinearCombo.coordinate"), &[n]);
        let eval = app(chk, name!("Lean.Omega.LinearCombo.eval"), &[lc, v]);
        let value = app_at(chk, symm, &one, &[int, eval, get, value]);
        let prf = app_at(chk, trans, &one, &[int, a, get, eval, from_a, value]);
        if eqv(chk, a, e) {
            return Ok(prf);
        }
        let eq = mk_eq(chk, e, eval)?;
        Ok(mk_expected_prop_hint(chk, prf, eq))
    }
}

/// `bmodProof m r i x v w`
pub(super) fn bmod_proof<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    [m, r, i, xs, v, w]: [ExprId; 6],
) -> R<ExprId> {
    let len = app(chk, name!("Lean.Omega.Coeffs.length"), &[xs]);
    let nat = mk_const(chk, name!("Nat"), &[]);
    let le = mk_const(chk, name!("instLENat"), &[]);
    let le = app_at(chk, name!("LE.le"), &[LevelId::ZERO], &[nat, le, len, i]);
    let h = mk_decide_proof(chk, le)?;
    let lhs = app(chk, name!("Lean.Omega.Coeffs.get"), &[v, i]);
    let rhs = app(chk, name!("Lean.Omega.bmod_div_term"), &[m, xs, v]);
    let p = mk_refl_as(chk, lhs, rhs)?;
    let lemma = name!("Lean.Omega.bmod_sat");
    Ok(app(chk, lemma, &[m, r, i, xs, v, h, p, w]))
}

/// The end of `proveFalse`: a proof of `False` from `prf : s.sat' xs v`, the constraint `s` being impossible.
pub(super) fn impossible<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    [s, xs, v, prf]: [ExprId; 4],
) -> R<ExprId> {
    let is_impossible = app(chk, name!("Lean.Omega.Constraint.isImpossible"), &[s]);
    let yes = mk_const(chk, name!("Bool.true"), &[]);
    let p = mk_eq(chk, is_impossible, yes)?;
    let h = mk_decide_proof(chk, p)?;
    let lemma = name!("Lean.Omega.Constraint.not_sat'_of_isImpossible");
    Ok(app(chk, lemma, &[s, h, xs, v, prf]))
}

/// Whether a kernel that checks `rfl : e = atoms.get n` may unfold the atom `e`: its head is a definition, but no cast, which
/// becomes a constructor at once.
fn unfolds<C: ArenaCtx>(chk: &mut Checker<'_, C>, mut e: ExprId) -> bool {
    while let ExprView::MData(_, x) = chk.st.expr_view(e) {
        e = x;
    }
    let Some(c) = head_const(chk, e) else {
        return false;
    };
    let casts = [
        name!("Nat.cast"),
        name!("NatCast.natCast"),
        name!("Int.ofNat"),
        name!("IntCast.intCast"),
    ];
    casts.into_iter().all(|k| c != name(chk, k))
}
