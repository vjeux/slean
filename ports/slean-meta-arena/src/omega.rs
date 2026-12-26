//! `omega` on the engine's terms: `src/Lean/Elab/Tactic/Omega/{Frontend,Core,OmegaM}.lean`
//! (Lean v4.36.0; Copyright (c) 2023 Lean FRO, LLC, and 2024 Lean FRO, LLC, Apache 2.0).
//!
//! A whole call is one question. What Lean asks `Meta` on the way is asked here in the same order (spec 027 FR18), and its delayed
//! proofs are data ([`Proof`], [`problem::Why`]) that are made into terms once a contradiction is found ([`proofs`]).

mod problem;
mod proofs;
pub mod terms;

use crate::app_builder::{eq_q, mk_app_m, mk_decide_proof, mk_eq, mk_eq_refl};
use crate::defeq::eqv;
use crate::offset::mk_nat_lit;
use crate::simp_arith::{int_to_expr, match_app_meta, match_app_pure};
use crate::terms::{mk_const, name};
use crate::trace::{self, Class, Piece};
use crate::{
    ArenaCtx, Checker, FxHashMap, FxHashSet, R, Throw, Transparency, canonicalizer, eqv_key_of,
    error, infer, inst, typing,
};
pub use problem::{Constraint, Justification, Why, list, max_abs, min_abs, nonzero_minimum};
use problem::{Elimination, Linear, Next, Problem};
use slean_base::name;
use slean_base::names::NameLit;
use slean_term::{
    BinderInfo, ExprId, ExprView, Integer, LevelId, NameId, Natural, Terms as _, TermsMut as _,
};
use std::rc::Rc;
use terms::{App, Op, Reads};

/// `OmegaConfig`
#[derive(Clone, Copy, Debug)]
pub struct OmegaConfig {
    /// `splitDisjunctions`
    pub split_disjunctions: bool,
    /// `splitNatSub`
    pub split_nat_sub: bool,
    /// `splitNatAbs`
    pub split_nat_abs: bool,
    /// `splitMinMax`
    pub split_min_max: bool,
}

/// What a problem without a contradiction is left with: the coefficients of each constraint, and it.
pub type Constraints = Vec<(Vec<Integer>, Constraint)>;

/// What `omega` is asked, about some terms.
#[derive(Clone, Copy, Debug)]
pub enum Question {
    /// `omegaImpl { facts }` in a new `OmegaM`: the proof of `False` from the terms after the first.
    Contradiction(OmegaConfig),
    /// The facts about an atom that is new ([`Question::Facts`]), and what `lookup` traces of it.
    NewAtom(OmegaConfig),
    /// `analyzeAtom e`
    Facts(OmegaConfig),
    /// `mkEqReflWithExpectedType a b`
    Refl,
    /// `bmodProof m r i x v w`
    Bmod,
    /// The end of `proveFalse`: a proof of `False` from `s`, `x`, `v` and a proof of `s.sat' x v`.
    Impossible,
}

impl Question {
    /// The answer: one term, or an atom's facts.
    pub fn answer<C: ArenaCtx>(self, chk: &mut Checker<'_, C>, terms: &[ExprId]) -> R<Vec<ExprId>> {
        let prf = match (self, terms) {
            (Question::Contradiction(cfg), [_, facts @ ..]) => {
                let m = MetaProblem {
                    facts: facts.iter().rev().copied().collect(),
                    ..MetaProblem::default()
                };
                Run::new(cfg).solve(chk, m)
            }
            (Question::NewAtom(cfg), &[e]) => return new_atom(chk, cfg, e),
            (Question::Facts(cfg), &[e]) => return analyze(chk, cfg, e),
            (Question::Refl, &[a, b]) => mk_refl_as(chk, a, b),
            (Question::Bmod, &[m, r, i, xs, v, w]) => proofs::bmod_proof(chk, [m, r, i, xs, v, w]),
            (Question::Impossible, &[s, xs, v, w]) => proofs::impossible(chk, [s, xs, v, w]),
            _ => unreachable!("{self:?} of {} terms", terms.len()),
        };
        prf.map(|e| vec![e])
    }
}

/// A delayed proof that a linear combination has the value of its term, by its place in [`Run::proofs`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ProofId(u32);

/// What it's made of.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Proof {
    /// `mkEvalRflProof e lc`
    Rfl(ExprId, Linear),
    /// `mkCoordinateEvalAtomsEq e n`
    Atom(ExprId, usize),
    /// `mkEqTrans rw prf`
    Rewrite(ExprId, ProofId),
    /// A sum.
    Add(Rc<[(Linear, ProofId); 2]>),
    /// A difference.
    Sub(Rc<[(Linear, ProofId); 2]>),
    /// A product of which one side is a constant.
    Mul(Rc<[(Linear, ProofId); 2]>),
    /// A negation.
    Neg(Linear, ProofId),
    /// The default, after a `panic!`.
    Default,
}

/// An assumption of a [`Problem`]: `h : x = 0` or `h : 0 ≤ x`, `x` being `lc` by `proof`.
struct Assumption {
    equality: bool,
    h: ExprId,
    lc: Linear,
    proof: ProofId,
}

/// What `asLinearCombo` gives.
type Combination = (Linear, ProofId, Vec<ExprId>);

/// `MetaProblem`
#[derive(Clone, Default)]
struct MetaProblem {
    problem: Problem,
    /// The next one last.
    facts: Vec<ExprId>,
    /// The next one last.
    disjunctions: Vec<ExprId>,
    /// (By their [`eqv_key_of`].)
    processed: Rc<FxHashSet<ExprId>>,
}

/// `Canonicalizer.State`
#[derive(Default)]
struct Canon {
    keys: FxHashMap<ExprId, u64>,
    /// The last one last.
    seen: FxHashMap<u64, Vec<ExprId>>,
}

/// (Two terms have the same key here where they do in Lean, whose key is another number that nobody sees.)
impl<C: ArenaCtx> canonicalizer::State<Checker<'_, C>> for Canon {
    fn key(&self, e: ExprId) -> Option<u64> {
        self.keys.get(&e).copied()
    }

    fn keep_key(&mut self, e: ExprId, k: u64) {
        self.keys.insert(e, k);
    }

    fn seen(&self, _: &mut Checker<'_, C>, k: u64) -> Vec<ExprId> {
        let seen = self.seen.get(&k).into_iter().flatten();
        seen.rev().copied().collect()
    }

    fn add(&mut self, k: u64, e: ExprId) {
        self.seen.entry(k).or_default().push(e);
    }

    fn hash(_: &Checker<'_, C>, e: ExprId) -> u64 {
        e.raw().into()
    }

    fn hash_name(_: &Checker<'_, C>, c: NameId) -> u64 {
        !u64::from(c.raw())
    }

    fn hash_index(i: u32) -> u64 {
        i.into()
    }
}

/// The state of an `OmegaM`, and what was made in it.
struct Run {
    cfg: OmegaConfig,
    /// The atoms with their keys, and where they are.
    atoms: Vec<(ExprId, ExprId)>,
    index: FxHashMap<ExprId, usize>,
    /// The terms with their combinations, by the term's key, and in the order in which they came.
    cache: FxHashMap<ExprId, (Linear, ProofId)>,
    cached: Vec<ExprId>,
    /// `CanonM`'s state, which nothing takes back.
    canon: Canon,
    assumptions: Vec<Assumption>,
    proofs: Vec<Proof>,
    numbers: FxHashMap<Proof, ProofId>,
    built: proofs::Built,
}

/// What of an engine's terms [`Reads`] asks.
fn reads<'a, C: ArenaCtx>() -> Reads<Checker<'a, C>> {
    Reads {
        nat: nat_q,
        int: int_q,
        pow: C::nat_pow,
    }
}

/// `c args`, `c` without universe parameters.
fn app<C: ArenaCtx>(chk: &mut Checker<'_, C>, c: NameLit, args: &[ExprId]) -> ExprId {
    let c = mk_const(chk, c, &[]);
    chk.st.mk_apps(c, args)
}

/// `c args`, at these universe levels.
fn app_at<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    c: NameLit,
    us: &[LevelId],
    args: &[ExprId],
) -> ExprId {
    let c = mk_const(chk, c, us);
    chk.st.mk_apps(c, args)
}

/// `Classical.propDecidable p`
fn decidable<C: ArenaCtx>(chk: &mut Checker<'_, C>, p: ExprId) -> ExprId {
    app(chk, name!("Classical.propDecidable"), &[p])
}

fn int<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> ExprId {
    mk_const(chk, name!("Int"), &[])
}

/// `toExpr (0 : Int)`
fn zero<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> ExprId {
    int_to_expr(chk, &Integer::ZERO)
}

/// `e.nat?`
fn nat_q<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<Natural> {
    let args = match_app_pure(chk, e, name!("OfNat.ofNat"), 3)?;
    chk.nat_value(args[1])
}

/// `e.int?`
fn int_q<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<Integer> {
    match match_app_pure(chk, e, name!("Neg.neg"), 3) {
        None => nat_q(chk, e).map(Integer::from),
        Some(args) => {
            let n = nat_q(chk, args[2]).filter(|n| !n.is_zero())?;
            Some(-Integer::from(n))
        }
    }
}

/// `groundNat? e`
fn ground_nat_q<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<Natural> {
    reads().ground_nat(chk, e)
}

/// `groundInt? e`
fn ground_int_q<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<Integer> {
    reads().ground_int(chk, e)
}

/// `succ? e`
fn succ_q<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<ExprId> {
    let a = App::of(chk, e)?;
    if a.is(chk, name!("Nat.succ"), 1) {
        return Some(a.args[0]);
    }
    if a.is(chk, name!("HAdd.hAdd"), 6) {
        let one = mk_nat_lit(chk, &Natural::ONE);
        return eqv(chk, a.args[5], one).then_some(a.args[4]);
    }
    None
}

/// `mkEqReflWithExpectedType a b`
fn mk_refl_as<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    let h = mk_eq_refl(chk, a)?;
    let ty = mk_eq(chk, a, b)?;
    Ok(crate::app_builder::mk_expected_prop_hint(chk, h, ty))
}

/// `(b : Int) > 0` or `(b : Nat) > 0`, as `0 < b`.
fn positive<C: ArenaCtx>(chk: &mut Checker<'_, C>, nat: bool, b: ExprId) -> ExprId {
    let (ty, lt, zero) = match nat {
        true => {
            let zero = mk_nat_lit(chk, &Natural::ZERO);
            (name!("Nat"), name!("instLTNat"), zero)
        }
        false => (name!("Int"), name!("Int.instLTInt"), zero(chk)),
    };
    let (ty, lt) = (mk_const(chk, ty, &[]), mk_const(chk, lt, &[]));
    app_at(chk, name!("LT.lt"), &[LevelId::ZERO], &[ty, lt, zero, b])
}

/// `List.insert a l`
fn insert<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: &mut Vec<ExprId>, a: ExprId) {
    if !l.iter().any(|&b| eqv(chk, b, a)) {
        l.insert(0, a);
    }
}

/// What `match_expr` sees the type of an equation or inequality as.
enum Of {
    Nat,
    Int,
    Fin(ExprId),
    Other,
}

fn type_of<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> Of {
    if match_app_meta(chk, ty, name!("Int"), 0).is_some() {
        Of::Int
    } else if match_app_meta(chk, ty, name!("Nat"), 0).is_some() {
        Of::Nat
    } else if let Some(a) = match_app_meta(chk, ty, name!("Fin"), 1) {
        Of::Fin(a[0])
    } else {
        Of::Other
    }
}

/// The theorems about integers, natural numbers and `Fin` by which a fact gets another form: applied to both sides and the
/// fact, `Fin`'s to the bound first.
type Theorems = [Option<NameLit>; 3];

/// `theorems` at the type `ty` for `x`, `y` and `h`.
fn by_type<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    [int, nat, fin]: Theorems,
    [x, y, h]: [ExprId; 3],
) -> Option<ExprId> {
    match type_of(chk, ty) {
        Of::Int => Some(app(chk, int?, &[x, y, h])),
        Of::Nat => Some(app(chk, nat?, &[x, y, h])),
        Of::Fin(n) => Some(app(chk, fin?, &[n, x, y, h])),
        Of::Other => None,
    }
}

/// The relations of `addFact`, but `=` and `≤`, with how many arguments they have.
const RELATIONS: [(NameLit, usize, Theorems); 5] = [
    (
        name!("LT.lt"),
        4,
        [
            Some(name!("Int.add_one_le_of_lt")),
            Some(name!("Lean.Omega.Int.ofNat_lt_of_lt")),
            Some(name!("Fin.val_add_one_le_of_lt")),
        ],
    ),
    (
        name!("GT.gt"),
        4,
        [
            Some(name!("Lean.Omega.Int.lt_of_gt")),
            Some(name!("Lean.Omega.Nat.lt_of_gt")),
            Some(name!("Fin.val_add_one_le_of_gt")),
        ],
    ),
    (
        name!("GE.ge"),
        4,
        [
            Some(name!("Lean.Omega.Int.le_of_ge")),
            Some(name!("Lean.Omega.Nat.le_of_ge")),
            Some(name!("Fin.val_le_of_ge")),
        ],
    ),
    (
        name!("Ne"),
        3,
        [
            Some(name!("Int.lt_or_gt_of_ne")),
            Some(name!("Nat.lt_or_gt_of_ne")),
            None,
        ],
    ),
    (
        name!("Dvd.dvd"),
        4,
        [
            Some(name!("Int.emod_eq_zero_of_dvd")),
            Some(name!("Nat.mod_eq_zero_of_dvd")),
            None,
        ],
    ),
];

/// Those that `pushNot` turns around.
const NEGATED: [(NameLit, usize, Theorems); 4] = [
    (
        name!("LT.lt"),
        4,
        [
            Some(name!("Lean.Omega.Int.le_of_not_lt")),
            Some(name!("Nat.le_of_not_lt")),
            Some(name!("Lean.Omega.Fin.le_of_not_lt")),
        ],
    ),
    (
        name!("LE.le"),
        4,
        [
            Some(name!("Lean.Omega.Int.lt_of_not_le")),
            Some(name!("Nat.lt_of_not_le")),
            Some(name!("Lean.Omega.Fin.lt_of_not_le")),
        ],
    ),
    (
        name!("Eq"),
        3,
        [
            Some(name!("Int.lt_or_gt_of_ne")),
            Some(name!("Nat.lt_or_gt_of_ne")),
            Some(name!("Lean.Omega.Fin.lt_or_gt_of_ne")),
        ],
    ),
    (
        name!("Dvd.dvd"),
        4,
        [
            Some(name!("Int.emod_pos_of_not_dvd")),
            Some(name!("Nat.emod_pos_of_not_dvd")),
            None,
        ],
    ),
];

/// `whnfR e`
fn whnf_r<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Reducible;
    C::with_config(chk, cfg, |chk| chk.whnf(e))
}

/// `pushNot h p`
fn push_not<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId, p: ExprId) -> R<Option<ExprId>> {
    let p = whnf_r(chk, p)?;
    trace::line(chk, Class::Omega, || {
        [Piece::Text("pushing negation: "), Piece::Term(p)]
    });
    if let ExprView::Pi(_, t, b, _) = chk.st.expr_view(p) {
        let props = (typing::is_prop(chk, t)?, typing::is_prop(chk, b)?);
        if props != (true, true) {
            return Ok(None);
        }
        let d = decidable(chk, t);
        let lemma = name!("Lean.Omega.Decidable.and_not_of_not_imp");
        return Ok(Some(app(chk, lemma, &[t, b, d, h])));
    }
    for (c, n, theorems) in NEGATED {
        if let Some(a) = match_app_meta(chk, p, c, n) {
            return Ok(by_type(chk, a[0], theorems, [a[n - 2], a[n - 1], h]));
        }
    }
    if match_app_meta(chk, p, name!("Prod.Lex"), 6).is_some() {
        return mk_app_m(chk, name!("Lean.Omega.Prod.of_not_lex"), &[h]).map(Some);
    }
    if let Some(a) = match_app_meta(chk, p, name!("Not"), 1) {
        let d = decidable(chk, a[0]);
        return Ok(Some(app(chk, name!("Decidable.of_not_not"), &[a[0], d, h])));
    }
    if let Some(a) = match_app_meta(chk, p, name!("Or"), 2) {
        let lemma = name!("Lean.Omega.and_not_not_of_not_or");
        return Ok(Some(app(chk, lemma, &[a[0], a[1], h])));
    }
    for (c, lemma) in [
        (
            name!("And"),
            name!("Lean.Omega.Decidable.or_not_not_of_not_and"),
        ),
        (
            name!("Iff"),
            name!("Lean.Omega.Decidable.and_not_or_not_and_of_not_iff"),
        ),
    ] {
        if let Some(a) = match_app_meta(chk, p, c, 2) {
            let ds = (decidable(chk, a[0]), decidable(chk, a[1]));
            return Ok(Some(app(chk, lemma, &[a[0], a[1], ds.0, ds.1, h])));
        }
    }
    Ok(None)
}

/// `x` and `y` of `Prod.mk _ _ x y` with its levels: a constant with four arguments, no metadata between them.
fn pair<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    p: ExprId,
) -> Option<([LevelId; 2], ExprId, ExprId)> {
    let (f, args) = chk.spine(p);
    let ExprView::Const(c, us) = chk.st.expr_view(f) else {
        return None;
    };
    let us = chk.st.levels(us).try_into().ok()?;
    (args.len() == 4 && c == name(chk, name!("Prod.mk"))).then(|| (us, args[2], args[3]))
}

/// `lookup`'s part for an atom that's new: the facts about it, and what it traces.
fn new_atom<C: ArenaCtx>(chk: &mut Checker<'_, C>, cfg: OmegaConfig, e: ExprId) -> R<Vec<ExprId>> {
    trace::line(chk, Class::Omega, || {
        [Piece::Text("New atom: "), Piece::Term(e)]
    });
    let facts = analyze(chk, cfg, e)?;
    if C::traces(chk, Class::Omega) && !facts.is_empty() {
        let tys = facts.iter().map(|&h| infer::infer_type(chk, h));
        let tys = tys.collect::<R<Vec<_>>>()?;
        trace::line(chk, Class::Omega, || {
            [Piece::Text("New facts: "), Piece::list(&tys)]
        });
    }
    Ok(facts)
}

/// `analyzeAtom e`
fn analyze<C: ArenaCtx>(chk: &mut Checker<'_, C>, cfg: OmegaConfig, e: ExprId) -> R<Vec<ExprId>> {
    let Some(a) = App::of(chk, e) else {
        return Ok(Vec::new());
    };
    // (`.const ``Int []`)
    let int = int(chk);
    if a.is(chk, name!("Nat.cast"), 3) {
        if a.args[0] != int {
            return Ok(Vec::new());
        }
        return Ok(analyze_cast(chk, cfg, a.args[2]));
    }
    if a.is(chk, name!("HDiv.hDiv"), 6) {
        let (x, k) = (a.args[4], a.args[5]);
        if reads().nat_cast(chk, k).is_none_or(|k| k.is_zero()) {
            return Ok(Vec::new());
        }
        let one = chk.st.mk_succ(LevelId::ZERO);
        let zero = zero(chk);
        let ne_zero = app_at(chk, name!("Ne"), &[one], &[int, k, zero]);
        let pos = positive(chk, false, k);
        let h = mk_decide_proof(chk, ne_zero)?;
        let le = app(chk, name!("Int.mul_ediv_self_le"), &[x, k, h]);
        let h = mk_decide_proof(chk, pos)?;
        let lt = app(chk, name!("Int.lt_mul_ediv_self_add"), &[x, k, h]);
        return Ok(vec![le, lt]);
    }
    if a.is(chk, name!("HMod.hMod"), 6) {
        return analyze_mod(chk, a.args[4], a.args[5]);
    }
    for (c, left, right) in [
        (
            name!("Min.min"),
            name!("Int.min_le_left"),
            name!("Int.min_le_right"),
        ),
        (
            name!("Max.max"),
            name!("Int.le_max_left"),
            name!("Int.le_max_right"),
        ),
    ] {
        if a.is(chk, c, 4) {
            let xy = &a.args[2..];
            return Ok(vec![app(chk, left, xy), app(chk, right, xy)]);
        }
    }
    if a.is(chk, name!("ite"), 5) && a.args[0] == int {
        let lemma = name!("Lean.Omega.ite_disjunction");
        return Ok(vec![app_at(chk, lemma, &[LevelId::ZERO], &a.args)]);
    }
    Ok(Vec::new())
}

/// Of the atom `((n : Nat) : Int)`.
fn analyze_cast<C: ArenaCtx>(chk: &mut Checker<'_, C>, cfg: OmegaConfig, n: ExprId) -> Vec<ExprId> {
    let mut r = vec![app(chk, name!("Int.natCast_nonneg"), &[n])];
    let Some(a) = App::of(chk, n) else {
        return r;
    };
    if cfg.split_nat_sub && a.is(chk, name!("HSub.hSub"), 6) {
        let lemma = name!("Lean.Omega.Int.ofNat_sub_dichotomy");
        let h = app(chk, lemma, &a.args[4..]);
        insert(chk, &mut r, h);
    } else if a.is(chk, name!("Int.natAbs"), 1) {
        for lemma in [
            name!("Int.le_natAbs"),
            name!("Lean.Omega.Int.neg_le_natAbs"),
        ] {
            let h = app(chk, lemma, &a.args);
            insert(chk, &mut r, h);
        }
    } else {
        for (c, lemma) in [
            (name!("Fin.val"), name!("Fin.isLt")),
            (name!("BitVec.toNat"), name!("BitVec.isLt")),
        ] {
            if a.is(chk, c, 2) {
                let h = app(chk, lemma, &a.args);
                insert(chk, &mut r, h);
            }
        }
    }
    r
}

/// Of the atom `x % k`.
fn analyze_mod<C: ArenaCtx>(chk: &mut Checker<'_, C>, x: ExprId, k: ExprId) -> R<Vec<ExprId>> {
    let none = Ok(Vec::new());
    let Some(a) = App::of(chk, k) else {
        return none;
    };
    // `k` is `b ^ exp`, or a natural number's `b ^ exp`.
    let (b, exp, cast) = if a.is(chk, name!("HPow.hPow"), 6) {
        (a.args[4], a.args[5], None)
    } else if a.is(chk, name!("Nat.cast"), 3) && a.args[0] == int(chk) {
        let n = a.args[2];
        match App::of(chk, n) {
            Some(p) if p.is(chk, name!("HPow.hPow"), 6) => (p.args[4], p.args[5], Some(n)),
            _ => {
                return Ok(match App::of(chk, x) {
                    Some(y) if y.is(chk, name!("Nat.cast"), 3) && y.args[0] == int(chk) => {
                        let lemma = name!("Lean.Omega.Int.emod_ofNat_nonneg");
                        vec![app(chk, lemma, &[y.args[2], k])]
                    }
                    _ => Vec::new(),
                });
            }
        }
    } else {
        return none;
    };
    if reads().nat_cast(chk, b).is_none_or(|b| b.is_zero()) {
        return none;
    }
    let b_pos = positive(chk, cast.is_some(), b);
    let h = mk_decide_proof(chk, b_pos)?;
    let pos = match cast {
        None => app(chk, name!("Lean.Omega.Int.pos_pow_of_pos"), &[b, exp, h]),
        Some(n) => {
            let h = app(chk, name!("Nat.pow_pos"), &[b, exp, h]);
            app(chk, name!("Lean.Omega.Int.ofNat_pos_of_pos"), &[n, h])
        }
    };
    let zero = zero(chk);
    let ne = app(chk, name!("Int.ne_of_gt"), &[k, zero, pos]);
    let nonneg = app(chk, name!("Int.emod_nonneg"), &[x, k, ne]);
    let lt = app(chk, name!("Int.emod_lt_of_pos"), &[x, k, pos]);
    Ok(vec![nonneg, lt])
}

impl Run {
    fn new(cfg: OmegaConfig) -> Run {
        Run {
            cfg,
            atoms: Vec::new(),
            index: FxHashMap::default(),
            cache: FxHashMap::default(),
            cached: Vec::new(),
            canon: Canon::default(),
            assumptions: Vec::new(),
            proofs: Vec::new(),
            numbers: FxHashMap::default(),
            built: proofs::Built::default(),
        }
    }

    /// The state that `commitWhen` puts back ([`Run::restore`]).
    fn mark(&self) -> (usize, usize) {
        (self.atoms.len(), self.cached.len())
    }

    fn restore(&mut self, (atoms, cached): (usize, usize)) {
        if self.atoms.len() != atoms {
            self.built.atoms_changed();
        }
        for (_, k) in self.atoms.drain(atoms..) {
            self.index.remove(&k);
        }
        for k in self.cached.drain(cached..) {
            self.cache.remove(&k);
        }
    }

    fn proof(&mut self, p: Proof) -> ProofId {
        if let Some(&i) = self.numbers.get(&p) {
            return i;
        }
        let i = ProofId(u32::try_from(self.proofs.len()).expect("fewer than 2^32 proofs"));
        self.proofs.push(p.clone());
        self.numbers.insert(p, i);
        i
    }

    // `OmegaM.lean`

    /// `lookup e`: the atom's number, and where it's new the facts about it.
    fn lookup<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
    ) -> R<(usize, Option<Vec<ExprId>>)> {
        let e = canonicalizer::canon(chk, &mut self.canon, e, Transparency::Instances)?;
        let k = eqv_key_of(chk, e);
        if let Some(&i) = self.index.get(&k) {
            return Ok((i, None));
        }
        let facts = new_atom(chk, self.cfg, e)?;
        let i = self.atoms.len();
        self.atoms.push((e, k));
        self.index.insert(k, i);
        self.built.atoms_changed();
        Ok((i, Some(facts)))
    }

    // `Frontend.lean`

    /// `mkAtomLinearCombo e`
    fn atom<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<Combination> {
        let (i, facts) = self.lookup(chk, e)?;
        let proof = self.proof(Proof::Atom(e, i));
        Ok((Linear::coordinate(i), proof, facts.unwrap_or_default()))
    }

    /// `asLinearCombo e`
    fn linear<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<Combination> {
        chk.check_stack()?;
        let k = eqv_key_of(chk, e);
        if let Some((lc, proof)) = self.cache.get(&k) {
            trace::line(chk, Class::Omega, || {
                [Piece::Text("Found in cache: "), Piece::Term(e)]
            });
            return Ok((lc.clone(), *proof, Vec::new()));
        }
        let (lc, proof, facts) = self.linear_anew(chk, e)?;
        if self.cache.insert(k, (lc.clone(), proof)).is_none() {
            self.cached.push(k);
        }
        Ok((lc, proof, facts))
    }

    /// `rewrite lhs rw`: the right side of the equation that `rw` proves.
    fn rewrite<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        lhs: ExprId,
        rw: ExprId,
    ) -> R<Combination> {
        let ty = infer::infer_type(chk, rw)?;
        trace::line(chk, Class::Omega, || {
            [
                Piece::Text("rewriting "),
                Piece::Term(lhs),
                Piece::Text(" via "),
                Piece::Term(rw),
                Piece::Text(" : "),
                Piece::Term(ty),
            ]
        });
        let Some((_, _, rhs)) = eq_q(chk, ty) else {
            C::report_panic(
                "PANIC at _private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.asLinearComboImpl.rewrite \
                 Lean.Elab.Tactic.Omega.Frontend:254:14: Invalid rewrite rule in `asLinearCombo`",
            );
            let proof = self.proof(Proof::Default);
            return Ok((Linear::constant(Integer::ONE), proof, Vec::new()));
        };
        let (lc, proof, facts) = self.linear(chk, rhs)?;
        let proof = self.proof(Proof::Rewrite(rw, proof));
        Ok((lc, proof, facts))
    }

    /// [`Run::rewrite`] of `e` by `lemma args`.
    fn by<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        lemma: NameLit,
        args: &[ExprId],
    ) -> R<Combination> {
        let rw = app(chk, lemma, args);
        self.rewrite(chk, e, rw)
    }

    /// `asLinearComboImpl e`
    fn linear_anew<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<Combination> {
        trace::line(chk, Class::Omega, || {
            [Piece::Text("processing "), Piece::Term(e)]
        });
        if let Some(i) = ground_int_q(chk, e) {
            let lc = Linear::constant(i);
            let proof = self.proof(Proof::Rfl(e, lc.clone()));
            return Ok((lc, proof, Vec::new()));
        }
        if let ExprView::FVar(_) = chk.st.expr_view(e) {
            return match infer::fvar_decl(chk, e)?.value {
                Some(v) => {
                    let rw = mk_refl_as(chk, e, v)?;
                    self.rewrite(chk, e, rw)
                }
                None => self.atom(chk, e),
            };
        }
        let Some(a) = App::of(chk, e) else {
            return self.atom(chk, e);
        };
        let args = &a.args;
        match a.op(chk) {
            Some(op @ (Op::Add | Op::Sub)) => {
                let (l, p, mut facts) = self.linear(chk, args[4])?;
                let (r, q, more) = self.linear(chk, args[5])?;
                facts.extend(more);
                let (lc, sides) = match op {
                    Op::Add => (l.add(&r), Proof::Add as fn(_) -> _),
                    _ => (l.sub(&r), Proof::Sub as fn(_) -> _),
                };
                let proof = self.proof(sides(Rc::new([(l, p), (r, q)])));
                return Ok((lc, proof, facts));
            }
            Some(Op::Mul) => {
                let before = self.mark();
                let (l, p, mut facts) = self.linear(chk, args[4])?;
                let (r, q, more) = self.linear(chk, args[5])?;
                if problem::is_zero(&l.coeffs) || problem::is_zero(&r.coeffs) {
                    facts.extend(more);
                    let lc = l.mul(&r);
                    let proof = self.proof(Proof::Mul(Rc::new([(l, p), (r, q)])));
                    return Ok((lc, proof, facts));
                }
                self.restore(before);
                return self.atom(chk, e);
            }
            Some(Op::Div) => {
                let x = args[4];
                let Some(i) = ground_int_q(chk, args[5]) else {
                    return self.atom(chk, e);
                };
                if i.is_zero() {
                    return self.by(chk, e, name!("Int.ediv_zero"), &[x]);
                }
                let k = int_to_expr(chk, &i);
                let e = mk_app_m(chk, name!("HDiv.hDiv"), &[x, k])?;
                if !i.is_below_zero() {
                    return self.atom(chk, e);
                }
                let k = int_to_expr(chk, &-i);
                return self.by(chk, e, name!("Int.ediv_neg"), &[x, k]);
            }
            Some(Op::Pow) => {
                let (b, k) = (args[4], args[5]);
                if let Some(k) = succ_q(chk, k)
                    && ground_int_q(chk, b).is_some()
                {
                    return self.by(chk, e, name!("Int.pow_succ"), &[b, k]);
                }
                return self.atom(chk, e);
            }
            None => {}
        }
        if a.is(chk, name!("Neg.neg"), 3) {
            let (l, p, facts) = self.linear(chk, args[2])?;
            let lc = l.neg();
            let proof = self.proof(Proof::Neg(l, p));
            return Ok((lc, proof, facts));
        }
        if a.is(chk, name!("HMod.hMod"), 6) {
            let Some(k) = ground_nat_q(chk, args[5]) else {
                return self.atom(chk, e);
            };
            let k = int_to_expr(chk, &k.into());
            let e = mk_app_m(chk, name!("HMod.hMod"), &[args[4], k])?;
            return self.by(chk, e, name!("Int.emod_def"), &[args[4], k]);
        }
        for (c, lemma) in [
            (name!("Min.min"), name!("Int.min_def")),
            (name!("Max.max"), name!("Int.max_def")),
        ] {
            if self.cfg.split_min_max && a.is(chk, c, 4) {
                return self.by(chk, e, lemma, &args[2..]);
            }
        }
        if a.is(chk, name!("Nat.cast"), 3) {
            return match type_of(chk, args[0]) {
                Of::Int => self.cast(chk, e, args[1], args[2]),
                _ => self.atom(chk, e),
            };
        }
        for (c, lemma) in [
            (name!("Prod.fst"), name!("Lean.Omega.Prod.fst_mk")),
            (name!("Prod.snd"), name!("Lean.Omega.Prod.snd_mk")),
        ] {
            if a.is(chk, c, 3)
                && let Some((us, x, y)) = pair(chk, args[2])
            {
                let rw = app_at(chk, lemma, &us, &[args[0], x, args[1], y]);
                return self.rewrite(chk, e, rw);
            }
        }
        if a.is(chk, name!("Int.negSucc"), 1) {
            return self.by(chk, e, name!("Int.negSucc_eq"), args);
        }
        self.atom(chk, e)
    }

    /// `rewrite e (rfl : e = c)` for the cast `c` of `v` by the instance `i`.
    fn cast_of<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        i: ExprId,
        v: ExprId,
    ) -> R<Combination> {
        let int = int(chk);
        let c = app_at(chk, name!("Nat.cast"), &[LevelId::ZERO], &[int, i, v]);
        let rw = mk_refl_as(chk, e, c)?;
        self.rewrite(chk, e, rw)
    }

    /// `handleNatCast e i n`
    fn cast<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        i: ExprId,
        n: ExprId,
    ) -> R<Combination> {
        if let ExprView::FVar(_) = chk.st.expr_view(n) {
            return match infer::fvar_decl(chk, n)?.value {
                Some(v) => self.cast_of(chk, e, i, v),
                None => self.atom(chk, e),
            };
        }
        let Some(a) = App::of(chk, n) else {
            return self.atom(chk, e);
        };
        let args = &a.args;
        /// Those that push the cast inside, always, onto the last arguments of the function: how many it has, and how many go.
        const PUSHED: [(NameLit, usize, usize, NameLit); 10] = [
            (name!("Nat.succ"), 1, 1, name!("Int.natCast_succ")),
            (name!("HAdd.hAdd"), 6, 2, name!("Int.natCast_add")),
            (name!("HMul.hMul"), 6, 2, name!("Int.natCast_mul")),
            (name!("HDiv.hDiv"), 6, 2, name!("Int.natCast_ediv")),
            (name!("HMod.hMod"), 6, 2, name!("Int.natCast_emod")),
            (name!("Min.min"), 4, 2, name!("Lean.Omega.Int.ofNat_min")),
            (name!("Max.max"), 4, 2, name!("Lean.Omega.Int.ofNat_max")),
            (name!("Int.toNat"), 1, 1, name!("Int.toNat_eq_max")),
            (
                name!("HShiftLeft.hShiftLeft"),
                6,
                2,
                name!("Lean.Omega.Int.ofNat_shiftLeft_eq"),
            ),
            (
                name!("HShiftRight.hShiftRight"),
                6,
                2,
                name!("Lean.Omega.Int.ofNat_shiftRight_eq_div_pow"),
            ),
        ];
        for (c, arity, last, lemma) in PUSHED {
            if !a.is(chk, c, arity) {
                continue;
            }
            let args = &args[arity - last..];
            let mut r = self.by(chk, e, lemma, args)?;
            if a.is(chk, name!("HMul.hMul"), 6) {
                let h = app(chk, name!("Lean.Omega.Int.ofNat_mul_nonneg"), args);
                insert(chk, &mut r.2, h);
            }
            return Ok(r);
        }
        if a.is(chk, name!("OfNat.ofNat"), 3) {
            let lemma = name!("Lean.Omega.Int.natCast_ofNat");
            return self.by(chk, e, lemma, &args[1..2]);
        }
        if a.is(chk, name!("HSub.hSub"), 6) {
            return match App::of(chk, args[4]) {
                Some(b) if b.is(chk, name!("HSub.hSub"), 6) => {
                    let lemma = name!("Lean.Omega.Int.ofNat_sub_sub");
                    self.by(chk, e, lemma, &[b.args[4], b.args[5], args[5]])
                }
                _ => self.atom(chk, e),
            };
        }
        if a.is(chk, name!("HPow.hPow"), 6) && ground_nat_q(chk, args[4]).is_some() {
            return self.by(chk, e, name!("Lean.Omega.Int.ofNat_pow"), &args[4..]);
        }
        if a.is(chk, name!("Prod.fst"), 3)
            && let Some(([LevelId::ZERO, v], x, y)) = pair(chk, args[2])
        {
            let lemma = name!("Lean.Omega.Int.ofNat_fst_mk");
            let rw = app_at(chk, lemma, &[v], &[args[1], x, y]);
            return self.rewrite(chk, e, rw);
        }
        if a.is(chk, name!("Prod.snd"), 3)
            && let Some(([u, LevelId::ZERO], x, y)) = pair(chk, args[2])
        {
            let lemma = name!("Lean.Omega.Int.ofNat_snd_mk");
            let rw = app_at(chk, lemma, &[u], &[args[0], x, y]);
            return self.rewrite(chk, e, rw);
        }
        if self.cfg.split_nat_abs && a.is(chk, name!("Int.natAbs"), 1) {
            return self.by(chk, e, name!("Lean.Omega.Int.ofNat_natAbs"), args);
        }
        if a.is(chk, name!("Fin.val"), 2) {
            return self.fin(chk, e, i, args[0], args[1]);
        }
        self.atom(chk, e)
    }

    /// `handleFinVal e i n x`
    fn fin<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        i: ExprId,
        n: ExprId,
        x: ExprId,
    ) -> R<Combination> {
        if let ExprView::FVar(_) = chk.st.expr_view(x) {
            return match infer::fvar_decl(chk, x)?.value {
                Some(v) => {
                    let v = app(chk, name!("Fin.val"), &[n, v]);
                    self.cast_of(chk, e, i, v)
                }
                None => self.atom(chk, e),
            };
        }
        let Some(a) = App::of(chk, x) else {
            return self.atom(chk, e);
        };
        let args = &a.args;
        let bound = nat_q(chk, n);
        for (c, of_number, lemma) in [
            (
                name!("HAdd.hAdd"),
                false,
                name!("Lean.Omega.Fin.ofNat_val_add"),
            ),
            (
                name!("HMul.hMul"),
                false,
                name!("Lean.Omega.Fin.ofNat_val_mul"),
            ),
            (
                name!("HSub.hSub"),
                true,
                name!("Lean.Omega.Fin.ofNat_val_sub"),
            ),
        ] {
            if (!of_number || bound.is_some()) && a.is(chk, c, 6) {
                return self.by(chk, e, lemma, &[n, args[4], args[5]]);
            }
        }
        if a.is(chk, name!("OfNat.ofNat"), 3)
            && let Some(m) = bound.filter(|m| !m.is_zero())
            && let Some(y) = chk.nat_value(args[1])
        {
            let r = &y % &m;
            let [m, y] = [&(m - Natural::ONE), &y].map(|n| mk_nat_lit(chk, n));
            let (lit, r) = (chk.st.mk_nat_lit(&r), mk_nat_lit(chk, &r));
            let h = mk_eq_refl(chk, r)?;
            let lemma = name!("Lean.Omega.Fin.ofNat_val_natCast");
            return self.by(chk, e, lemma, &[m, y, lit, h]);
        }
        self.atom(chk, e)
    }

    /// `addIntEquality m h x` (`h : x = 0`), or `addIntInequality m h x` (`h : 0 ≤ x`).
    fn assume<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        m: &mut MetaProblem,
        equality: bool,
        h: ExprId,
        x: ExprId,
    ) -> R<()> {
        let (lc, proof, facts) = self.linear(chk, x)?;
        for h in facts.into_iter().rev() {
            if !m.processed.contains(&eqv_key_of(chk, h)) {
                m.facts.push(h);
            }
        }
        if C::traces(chk, Class::Omega) {
            let lc = lc.to_string();
            trace::line(chk, Class::Omega, || {
                let of = if equality { " = 0" } else { " ≥ 0" };
                [
                    Piece::Text("Adding proof of "),
                    Piece::Lines(lc),
                    Piece::Text(of),
                ]
            });
        }
        let which = self.assumptions.len();
        Self::charged(chk, &mut m.problem, |p| p.assume(&lc, equality, which));
        self.assumptions.push(Assumption {
            equality,
            h,
            lc,
            proof,
        });
        self.solve_equalities(chk, &mut m.problem)
    }

    /// `step` of `p`, with the heartbeats that Lean's code takes for it.
    fn charged<C: ArenaCtx, T>(
        chk: &mut Checker<'_, C>,
        p: &mut Problem,
        step: impl FnOnce(&mut Problem) -> T,
    ) -> T {
        let r = step(p);
        chk.ctx.charge_heartbeats(std::mem::take(&mut p.made));
        r
    }

    /// `p.solveEqualities`
    fn solve_equalities<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        p: &mut Problem,
    ) -> R<()> {
        while let Next::Hard(m, f) = Self::charged(chk, p, Problem::solve) {
            // `dealWithHardEquality`
            let (n, xs) = (mk_nat_lit(chk, &m), self.list(chk, &f.coeffs));
            let v = self.atoms_term(chk)?;
            let x = app(chk, name!("Lean.Omega.bmod_div_term"), &[n, xs, v]);
            let what = match self.lookup(chk, x)? {
                (i, Some(facts)) if facts.is_empty() => {
                    p.add_bmod(m, f, i);
                    continue;
                }
                (_, None) => "When solving hard equality, new atom had been seen before!",
                _ => "When solving hard equality, there were unexpected new facts!",
            };
            return error::throw(chk, Throw::Text(what));
        }
        Ok(())
    }

    /// `m.addFact h`: how many new facts it gives.
    fn add_fact<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        m: &mut MetaProblem,
        mut h: ExprId,
    ) -> R<usize> {
        // (Each turn is a call of `addFact` in the place of the last one.)
        loop {
            if !m.problem.possible() {
                return Ok(0);
            }
            let ty = infer::infer_type(chk, h)?;
            let ty = whnf_r(chk, ty)?;
            let t = inst(chk, ty);
            trace::line(chk, Class::Omega, || {
                [Piece::Text("adding fact: "), Piece::Term(t)]
            });
            if let ExprView::Pi(_, x, y, _) = chk.st.expr_view(t) {
                if chk.st.expr(y).loose_bvar_range() == 0
                    && typing::is_prop(chk, x)?
                    && typing::is_prop(chk, y)?
                {
                    let d = decidable(chk, x);
                    h = app(chk, name!("Decidable.not_or_of_imp"), &[x, y, d, h]);
                    continue;
                }
                const NO: &str = "rejecting forall: it's not an arrow, or not propositional";
                trace::line(chk, Class::Omega, || [Piece::Text(NO)]);
                return Ok(0);
            }
            if !matches!(chk.st.expr_view(t), ExprView::App(..)) {
                return Ok(0);
            }
            if let Some(a) = match_app_meta(chk, t, name!("Eq"), 3) {
                let (x, y) = (a[1], a[2]);
                let theorems = [
                    Some(name!("Int.sub_eq_zero_of_eq")),
                    Some(name!("Lean.Omega.Int.ofNat_congr")),
                    Some(name!("Fin.val_congr")),
                ];
                if matches!(type_of(chk, a[0]), Of::Int)
                    && int_q(chk, y).is_some_and(|y| y.is_zero())
                {
                    self.assume(chk, m, true, h, x)?;
                    return Ok(1);
                }
                match by_type(chk, a[0], theorems, [x, y, h]) {
                    Some(g) => h = g,
                    None => return Ok(0),
                }
                continue;
            }
            if let Some(a) = match_app_meta(chk, t, name!("LE.le"), 4) {
                let (x, y) = (a[2], a[3]);
                let of = type_of(chk, a[0]);
                h = match of {
                    Of::Int if int_q(chk, x).is_some_and(|x| x.is_zero()) => {
                        self.assume(chk, m, false, h, y)?;
                        return Ok(1);
                    }
                    Of::Int => app(chk, name!("Int.sub_nonneg_of_le"), &[y, x, h]),
                    Of::Nat => app(chk, name!("Lean.Omega.Int.ofNat_le_of_le"), &[x, y, h]),
                    Of::Fin(n) => app(chk, name!("Fin.val_le_of_le"), &[n, x, y, h]),
                    Of::Other => return Ok(0),
                };
                continue;
            }
            let mut relation = None;
            for (c, n, theorems) in RELATIONS {
                if let Some(a) = match_app_meta(chk, t, c, n) {
                    relation = Some(by_type(chk, a[0], theorems, [a[n - 2], a[n - 1], h]));
                    break;
                }
            }
            if let Some(g) = relation {
                match g {
                    Some(g) => h = g,
                    None => return Ok(0),
                }
                continue;
            }
            if let Some(a) = match_app_meta(chk, t, name!("Not"), 1) {
                match push_not(chk, h, a[0])? {
                    Some(g) => h = g,
                    None => return Ok(0),
                }
                continue;
            }
            if match_app_meta(chk, t, name!("Prod.Lex"), 6).is_some() {
                h = mk_app_m(chk, name!("Lean.Omega.Prod.of_lex"), &[h])?;
                continue;
            }
            if let Some(a) = match_app_meta(chk, t, name!("And"), 2) {
                chk.check_stack()?;
                let left = app(chk, name!("And.left"), &[a[0], a[1], h]);
                let n = self.add_fact(chk, m, left)?;
                let right = app(chk, name!("And.right"), &[a[0], a[1], h]);
                return Ok(n + self.add_fact(chk, m, right)?);
            }
            let mut sort = None;
            for (c, lemma) in [
                (name!("Exists"), name!("Exists.choose_spec")),
                (name!("Subtype"), name!("Subtype.property")),
            ] {
                if let Some(a) = match_app_meta(chk, t, c, 2) {
                    let u = typing::get_level(chk, a[0])?;
                    sort = Some(app_at(chk, lemma, &[u], &[a[0], a[1], h]));
                    break;
                }
            }
            if let Some(g) = sort {
                h = g;
                continue;
            }
            if let Some(a) = match_app_meta(chk, t, name!("Iff"), 2) {
                let d = decidable(chk, a[1]);
                let lemma = name!("Lean.Omega.Decidable.and_or_not_and_not_of_iff");
                h = app(chk, lemma, &[a[0], a[1], d, h]);
                continue;
            }
            if self.cfg.split_disjunctions && match_app_meta(chk, t, name!("Or"), 2).is_some() {
                if !m.disjunctions.iter().any(|&g| eqv(chk, g, h)) {
                    m.disjunctions.push(h);
                }
                return Ok(1);
            }
            return Ok(0);
        }
    }

    /// `m.processFacts`: how many new facts there were.
    fn process<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, m: &mut MetaProblem) -> R<usize> {
        let mut n = 0;
        while let Some(h) = m.facts.pop() {
            let k = eqv_key_of(chk, h);
            if m.processed.contains(&k) {
                continue;
            }
            Rc::make_mut(&mut m.processed).insert(k);
            n += self.add_fact(chk, m, h)?;
        }
        Ok(n)
    }

    /// `trace[omega] "…{← atomsList}\n{p}"`
    fn trace_problem<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        what: &'static str,
        p: &Problem,
    ) -> R<()> {
        if C::traces(chk, Class::Omega) {
            let atoms = self.atoms_list(chk, 0)?;
            let p = p.text();
            trace::line(chk, Class::Omega, || {
                [
                    Piece::Text(what),
                    Piece::Term(atoms),
                    Piece::Text("\n"),
                    Piece::Lines(p),
                ]
            });
        }
        Ok(())
    }

    /// `omegaImpl m`
    fn solve<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, mut m: MetaProblem) -> R<ExprId> {
        chk.check_stack()?;
        self.process(chk, &mut m)?;
        let what = "Extracted linear arithmetic problem:\nAtoms: ";
        self.trace_problem(chk, what, &m.problem)?;
        let p = self.eliminate(chk, m.problem.clone())?;
        self.trace_problem(chk, "After elimination:\nAtoms: ", &p)?;
        let Some(j) = p.contradiction else {
            return self.split(chk, m);
        };
        if C::traces(chk, Class::Omega) {
            let text = j.text();
            trace::line(chk, Class::Omega, || {
                [Piece::Text("Justification:\n"), Piece::Lines(text)]
            });
        }
        let prf = self.prove_false(chk, &j)?;
        let prf = inst(chk, prf);
        if C::traces(chk, Class::Omega) {
            let ty = infer::infer_type(chk, prf)?;
            trace::line(chk, Class::Omega, || {
                let found = "omega found a contradiction, proving ";
                [Piece::Text(found), Piece::Term(ty)]
            });
        }
        Ok(prf)
    }

    /// `p.elimination`
    fn eliminate<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, mut p: Problem) -> R<Problem> {
        while p.possible() && !p.is_empty() {
            let line = |chk: &mut Checker<'_, C>, what, p: &Problem| {
                if C::traces(chk, Class::Omega) {
                    let p = p.text();
                    let says = || [Piece::Text(what), Piece::Lines(p)];
                    trace::line(chk, Class::Omega, says);
                }
            };
            line(chk, "Running Fourier-Motzkin elimination on:\n", &p);
            let var = Self::select(chk, &mut p)?;
            Self::charged(chk, &mut p, |p| *p = p.eliminate(var));
            line(chk, "Running omega on:\n", &p);
            self.solve_equalities(chk, &mut p)?;
        }
        Ok(p)
    }

    /// `fourierMotzkinSelect p.fourierMotzkinData`: the variable.
    fn select<C: ArenaCtx>(chk: &mut Checker<'_, C>, p: &mut Problem) -> R<usize> {
        let data = Self::charged(chk, p, Problem::eliminable);
        trace::line(chk, Class::Omega, || {
            let what = "Selecting variable to eliminate from (idx, size, exact) triples:\n";
            let triples = data.iter().map(|d| (d.var, d.size(), d.exact()));
            [Piece::Text(what), Piece::Triples(triples.collect())]
        });
        // (No variable has a bound: `data[0]!` is the default then.)
        let none = Elimination::default();
        let (d, to_the_end) = if data.is_empty() {
            C::report_panic("Error: index out of bounds");
            (&none, true)
        } else {
            problem::select(&data)
        };
        trace::line(chk, Class::Omega, || {
            let end = if to_the_end { "." } else { "" };
            [
                Piece::Text("Selected variable "),
                Piece::Number(d.var.into()),
                Piece::Text(end),
            ]
        });
        Ok(d.var)
    }

    /// `splitDisjunction m`
    fn split<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, mut m: MetaProblem) -> R<ExprId> {
        while let Some(h) = m.disjunctions.pop() {
            let ty = infer::infer_type(chk, h)?;
            let ty = crate::funinfo::default_whnf(chk, ty)?;
            trace::line(chk, Class::Omega, || {
                [Piece::Text("Case splitting on "), Piece::Term(ty)]
            });
            let Some(sides) = match_app_pure(chk, ty, name!("Or"), 2) else {
                return error::throw(chk, Throw::With("Unexpected disjunction ", ty));
            };
            let before = self.mark();
            let left = self.branch(chk, name!("«h₁»"), sides[0], &m, |run, chk, m, x| {
                if run.process(chk, m)? == 0 {
                    return Ok(None);
                }
                let prf = run.solve(chk, std::mem::take(m))?;
                run.close(chk, x, prf).map(Some)
            })?;
            self.restore(before);
            let Some(left) = left else {
                trace::line(chk, Class::Omega, || [Piece::Text("No new facts found.")]);
                continue;
            };
            let no = mk_const(chk, name!("False"), &[]);
            let (a, b) = (sides[0], sides[1]);
            return self.branch(chk, name!("«h₂»"), b, &m, |run, chk, m, x| {
                let prf = run.solve(chk, std::mem::take(m))?;
                let right = run.close(chk, x, prf)?;
                Ok(app(chk, name!("Or.elim"), &[a, b, no, h, left, right]))
            });
        }
        // `throwError "omega could not prove the goal:\n{← formatErrorMessage m.problem}"`
        let atoms = self.atoms_list(chk, 0)?;
        let left = m.problem.constraints();
        let left = left.map(|(xs, s)| (xs.to_vec(), s.clone())).collect();
        error::throw(chk, Throw::OmegaFailed(atoms, left))
    }

    /// `k` with `x : ty` in the local context and as the one fact of `m`, in a trace node.
    fn branch<C: ArenaCtx, T: trace::Answered>(
        &mut self,
        chk: &mut Checker<'_, C>,
        x: NameLit,
        ty: ExprId,
        m: &MetaProblem,
        k: impl FnOnce(&mut Run, &mut Checker<'_, C>, &mut MetaProblem, ExprId) -> R<T>,
    ) -> R<T> {
        let x = name(chk, x);
        let x = crate::fresh_local(chk, x, ty, BinderInfo::Default, None);
        let mut m = m.clone();
        m.facts = vec![x];
        crate::synth::scoped(chk, |chk| {
            crate::synth::open_binders(chk, &[x])?;
            let says = |_: &mut Checker<'_, C>, _: &R<T>| {
                Ok([Piece::Text("Assuming fact:"), Piece::Indented(ty)])
            };
            trace::node_after(chk, Class::Omega, says, |chk| k(self, chk, &mut m, x))
        })
    }

    /// `mkLambdaFVars #[x] e`
    fn close<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, x: ExprId, e: ExprId) -> R<ExprId> {
        crate::mk_binding::mk_lambda_fvars(chk, &[x], e, false)
    }
}
