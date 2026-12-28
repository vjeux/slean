//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/AC/Proof.lean`: the proof terms of the AC solver's constraints
//! (`EqCnstr.toExprProof`, `DiseqCnstr.toExprProof`), with the declarations of the variables, expressions and sequences that they name,
//! which `mkContext` binds as `let`s, for `DiseqCnstr.setUnsat` and `propagateEq`.
//!
//! Every `(← …)` of a Lean `mkAppN` runs in source order here too: a declaration gets a fresh free variable where it's first named. The
//! declarations stand in Lean's `Std.HashMap`s, whose order `mkContext` shows ([`Map`]).

use super::store::{Diseqn, Eqn, Given, denote_var};
use super::to_expr::{expr_of, seq_expr};
use super::util::get_struct;
use crate::grind::handles::{self, Res, throw_error};
use crate::m;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::grind::ac::Expr as AcExpr;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::ac::proof::ContextApi as _;
use lean_types::lean::meta::tactic::grind::ac::types::Struct;
use lean_types::monad::{ACM, ACProofM, GoalM};
use lean_types::prelude::*;
use slean_base::ac::Seq;
use slean_base::hash::table::FxHashMap;
use slean_base::number::Natural;
use slean_base::sync::Arc;
use slean_init::tactics::init::grind::ac::block_of;
use slean_meta_arena::grind::ac::cnstr::{At, EqWhy, Why};
use slean_meta_arena::lean_map::{Key, Map};
use std::collections::BTreeSet;

names! {
    EQ_NORM_A = "Lean.Grind.AC.eq_norm_a";
    EQ_NORM_AI = "Lean.Grind.AC.eq_norm_ai";
    EQ_NORM_AC = "Lean.Grind.AC.eq_norm_ac";
    EQ_NORM_ACI = "Lean.Grind.AC.eq_norm_aci";
    REFL = "Lean.Grind.AC.refl";
    EQ_ERASE_DUP = "Lean.Grind.AC.eq_erase_dup";
    EQ_ERASE_DUP_RHS = "Lean.Grind.AC.eq_erase_dup_rhs";
    EQ_ERASE0 = "Lean.Grind.AC.eq_erase0";
    EQ_ERASE0_RHS = "Lean.Grind.AC.eq_erase0_rhs";
    EQ_SIMP_LHS_EXACT = "Lean.Grind.AC.eq_simp_lhs_exact";
    EQ_SIMP_RHS_EXACT = "Lean.Grind.AC.eq_simp_rhs_exact";
    EQ_SIMP_LHS_PREFIX = "Lean.Grind.AC.eq_simp_lhs_prefix";
    EQ_SIMP_RHS_PREFIX = "Lean.Grind.AC.eq_simp_rhs_prefix";
    EQ_SIMP_LHS_SUFFIX = "Lean.Grind.AC.eq_simp_lhs_suffix";
    EQ_SIMP_RHS_SUFFIX = "Lean.Grind.AC.eq_simp_rhs_suffix";
    EQ_SIMP_LHS_MIDDLE = "Lean.Grind.AC.eq_simp_lhs_middle";
    EQ_SIMP_RHS_MIDDLE = "Lean.Grind.AC.eq_simp_rhs_middle";
    EQ_SIMP_LHS_AC = "Lean.Grind.AC.eq_simp_lhs_ac";
    EQ_SIMP_RHS_AC = "Lean.Grind.AC.eq_simp_rhs_ac";
    EQ_ORIENT = "Lean.Grind.AC.eq_orient";
    SUPERPOSE_AC = "Lean.Grind.AC.superpose_ac";
    SUPERPOSE = "Lean.Grind.AC.superpose";
    SUPERPOSE_AC_IDEMPOTENT = "Lean.Grind.AC.superpose_ac_idempotent";
    SUPERPOSE_HEAD_IDEMPOTENT = "Lean.Grind.AC.superpose_head_idempotent";
    SUPERPOSE_TAIL_IDEMPOTENT = "Lean.Grind.AC.superpose_tail_idempotent";
    DISEQ_NORM_A = "Lean.Grind.AC.diseq_norm_a";
    DISEQ_NORM_AI = "Lean.Grind.AC.diseq_norm_ai";
    DISEQ_NORM_AC = "Lean.Grind.AC.diseq_norm_ac";
    DISEQ_NORM_ACI = "Lean.Grind.AC.diseq_norm_aci";
    DISEQ_ERASE_DUP = "Lean.Grind.AC.diseq_erase_dup";
    DISEQ_ERASE0 = "Lean.Grind.AC.diseq_erase0";
    DISEQ_SIMP_LHS_EXACT = "Lean.Grind.AC.diseq_simp_lhs_exact";
    DISEQ_SIMP_RHS_EXACT = "Lean.Grind.AC.diseq_simp_rhs_exact";
    DISEQ_SIMP_LHS_PREFIX = "Lean.Grind.AC.diseq_simp_lhs_prefix";
    DISEQ_SIMP_RHS_PREFIX = "Lean.Grind.AC.diseq_simp_rhs_prefix";
    DISEQ_SIMP_LHS_SUFFIX = "Lean.Grind.AC.diseq_simp_lhs_suffix";
    DISEQ_SIMP_RHS_SUFFIX = "Lean.Grind.AC.diseq_simp_rhs_suffix";
    DISEQ_SIMP_LHS_MIDDLE = "Lean.Grind.AC.diseq_simp_lhs_middle";
    DISEQ_SIMP_RHS_MIDDLE = "Lean.Grind.AC.diseq_simp_rhs_middle";
    DISEQ_SIMP_LHS_AC = "Lean.Grind.AC.diseq_simp_lhs_ac";
    DISEQ_SIMP_RHS_AC = "Lean.Grind.AC.diseq_simp_rhs_ac";
    NORM_A = "Lean.Grind.AC.norm_a";
    NORM_AI = "Lean.Grind.AC.norm_ai";
    NORM_AC = "Lean.Grind.AC.norm_ac";
    NORM_ACI = "Lean.Grind.AC.norm_aci";
    EQ_EXPR_SEQ_SEQ = "Lean.Grind.AC.eq_expr_seq_seq";
    C_PLIFT = "PLift";
    C_PLIFT_UP = "PLift.up";
    C_AC_SEQ = "Lean.Grind.AC.Seq";
    C_AC_EXPR = "Lean.Grind.AC.Expr";
    C_AC_CONTEXT = "Lean.Grind.AC.Context";
    C_AC_CONTEXT_MK = "Lean.Grind.AC.Context.mk";
    C_EQ = "Eq";
    C_AC_DISEQ_UNSAT = "Lean.Grind.AC.diseq_unsat";
    C_AC_IMP_EQ = "Lean.Grind.AC.imp_eq";
    N_LET_S = "s";
    N_LET_E = "e";
    N_LET_CTX = "ctx";
}

pub(crate) fn app_n(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `eagerReflBoolTrue`
pub(crate) fn rfl_true() -> Expr {
    crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone()
}

/// The instances that a theorem asks for behind the type and the context: `mkPrefix` none, `mkAPrefix` that the operator is associative,
/// the others besides that it's `C`ommutative, has a neutral element (`I`), is idempotent (`D`).
#[derive(Clone, Copy)]
enum With {
    None,
    A,
    AC,
    AI,
    ACI,
    AD,
    ACD,
}

/// `mkPrefix declName` (private) and the others, for the operator `st` and the context `ctx`.
fn prefix(g: &mut GoalM<'_>, st: &Struct, ctx: &Expr, name: &Name, with: With) -> Res<Expr> {
    let head = Expr::r#const(name.clone(), List::from_vec(vec![st.u().clone()]));
    let mut h = app_n(head, [st.r#type().clone(), ctx.clone()]);
    if !matches!(with, With::None) {
        h = Expr::app(h, st.assoc_inst().clone());
    }
    let is = [
        (
            matches!(with, With::AC | With::ACI | With::ACD),
            st.comm_inst_q(),
            "is not commutative",
        ),
        (
            matches!(with, With::AI | With::ACI),
            st.neutral_inst_q(),
            "does not have a neutral element",
        ),
        (
            matches!(with, With::AD | With::ACD),
            st.idempotent_inst_q(),
            "is not idempotent",
        ),
    ];
    for (asks, inst, what) in is {
        if !asks {
            continue;
        }
        let Some(inst) = inst.get() else {
            let op = st.op().clone();
            return throw_error(g, m!("`grind` internal error, `", op, "` ", what));
        };
        h = Expr::app(h, inst.clone());
    }
    Ok(h)
}

/// An expression as a key of `exprDecls` (`instHashableExpr_lean`, `instBEqExpr`).
struct Ac(AcExpr);

impl PartialEq for Ac {
    fn eq(&self, other: &Ac) -> bool {
        use lean_types::init::grind::ac::lean_grind_ac_inst_beq_expr_beq as beq;
        beq::<crate::data::derive_rt::Rt>(&self.0, &other.0)
    }
}

impl Key for Ac {
    fn hash(&self) -> u64 {
        crate::derived::lean_meta_grind_ac_inst_hashable_expr_lean_hash(&self.0)
    }
}

/// `ProofM`'s context and state, and the operator.
struct Proof {
    st: Struct,
    ctx: Expr,
    /// The proofs so far, by the constraint's address, as in Lean: whoever asks for one holds it.
    cache: FxHashMap<usize, Expr>,
    vars: Map<Natural, Expr>,
    exprs: Map<Ac, Expr>,
    seqs: Map<Seq, Expr>,
}

/// An argument of a theorem's.
enum Arg<'a> {
    Seq(&'a Seq),
    Var(&'a Seq),
    Expr(&'a AcExpr),
    /// `eagerReflBoolTrue`
    Rfl,
    Eq(&'a Eqn),
    Diseq(&'a Diseqn),
    /// `mkEqProof a b`, `mkDiseqProof a b`
    Given(&'a Given, fn(&mut GoalM<'_>, Expr, Expr) -> Res<Expr>),
}

/// `declare! decls k`
pub(crate) fn declare<K: Key>(decls: &mut Map<K, Expr>, k: K, g: &mut GoalM<'_>) -> Expr {
    decls.get_or_insert_with(k, || fresh_fvar(g)).clone()
}

/// `mkFVar (← mkFreshFVarId)`
pub(crate) fn fresh_fvar(g: &mut GoalM<'_>) -> Expr {
    let id = crate::meta::basic::MetaOps::mk_fresh_fvar_id(handles::meta(g));
    Expr::fvar(id)
}

/// One theorem of the four for a new fact: by whether the operator is commutative and has a neutral element.
fn normed(st: &Struct, names: [&'static lean_obj::LeanLazy<Name>; 4]) -> (With, &'static Name) {
    let commutative = st.comm_inst_q().get().is_some();
    let i = match (commutative, st.neutral_inst_q().get().is_some()) {
        (false, false) => 0,
        (false, true) => 1,
        (true, false) => 2,
        (true, true) => 3,
    };
    ([With::A, With::AI, With::AC, With::ACI][i], names[i].get())
}

/// The names of the theorems that both kinds of constraint have.
struct Names {
    norm: [&'static lean_obj::LeanLazy<Name>; 4],
    erase_dup: &'static lean_obj::LeanLazy<Name>,
    erase0: &'static lean_obj::LeanLazy<Name>,
    /// `exact`, `ac`, `suffix`, `prefix`, `middle`, each for the left side and the right.
    simp: [[&'static lean_obj::LeanLazy<Name>; 2]; 5],
}

const OF_EQ: Names = Names {
    norm: [&EQ_NORM_A, &EQ_NORM_AI, &EQ_NORM_AC, &EQ_NORM_ACI],
    erase_dup: &EQ_ERASE_DUP,
    erase0: &EQ_ERASE0,
    simp: [
        [&EQ_SIMP_LHS_EXACT, &EQ_SIMP_RHS_EXACT],
        [&EQ_SIMP_LHS_AC, &EQ_SIMP_RHS_AC],
        [&EQ_SIMP_LHS_SUFFIX, &EQ_SIMP_RHS_SUFFIX],
        [&EQ_SIMP_LHS_PREFIX, &EQ_SIMP_RHS_PREFIX],
        [&EQ_SIMP_LHS_MIDDLE, &EQ_SIMP_RHS_MIDDLE],
    ],
};

const OF_DISEQ: Names = Names {
    norm: [
        &DISEQ_NORM_A,
        &DISEQ_NORM_AI,
        &DISEQ_NORM_AC,
        &DISEQ_NORM_ACI,
    ],
    erase_dup: &DISEQ_ERASE_DUP,
    erase0: &DISEQ_ERASE0,
    simp: [
        [&DISEQ_SIMP_LHS_EXACT, &DISEQ_SIMP_RHS_EXACT],
        [&DISEQ_SIMP_LHS_AC, &DISEQ_SIMP_RHS_AC],
        [&DISEQ_SIMP_LHS_SUFFIX, &DISEQ_SIMP_RHS_SUFFIX],
        [&DISEQ_SIMP_LHS_PREFIX, &DISEQ_SIMP_RHS_PREFIX],
        [&DISEQ_SIMP_LHS_MIDDLE, &DISEQ_SIMP_RHS_MIDDLE],
    ],
};

impl Proof {
    /// `mkPrefix` and the others, on `args`, each worked out in turn.
    fn apply(&mut self, g: &mut GoalM<'_>, with: With, name: &Name, args: &[Arg<'_>]) -> Res<Expr> {
        let mut h = prefix(g, &self.st, &self.ctx, name, with)?;
        for arg in args {
            let x = match arg {
                Arg::Seq(s) => declare(&mut self.seqs, (*s).clone(), g),
                Arg::Var(x) => declare(&mut self.vars, x.numbers().swap_remove(0), g),
                Arg::Expr(e) => declare(&mut self.exprs, Ac((*e).clone()), g),
                Arg::Rfl => rfl_true(),
                Arg::Eq(c) => self.eq(g, c)?,
                Arg::Diseq(c) => self.diseq(g, c)?,
                Arg::Given(of, proof) => proof(g, of.a.clone(), of.b.clone())?,
            };
            h = Expr::app(h, x);
        }
        Ok(h)
    }

    /// The step `why` that both kinds of constraint have, of a constraint between `sides`: `sides_of` and `proof_of` for the one that it's of.
    fn common<'a, C>(
        &mut self,
        g: &mut GoalM<'_>,
        names: &Names,
        why: &'a Why<Given, C>,
        sides: [&'a Seq; 2],
        given: fn(&mut GoalM<'_>, Expr, Expr) -> Res<Expr>,
        of: impl Fn(&'a Arc<C>) -> ([&'a Seq; 2], Arg<'a>),
    ) -> Res<Expr> {
        let [l, r] = sides.map(Arg::Seq);
        match why {
            Why::Gone => unreachable!("one that's in use"),
            Why::Given(facts) => {
                let (with, name) = normed(&self.st, names.norm);
                let (ea, eb) = (Arg::Expr(&facts.ea), Arg::Expr(&facts.eb));
                let args = [ea, eb, l, r, Arg::Rfl, Arg::Given(facts, given)];
                self.apply(g, with, name, &args)
            }
            Why::EraseDup(c) | Why::Erase0(c) => {
                let (with, name) = match why {
                    Why::EraseDup(_) => (With::AD, names.erase_dup),
                    _ => (With::AI, names.erase0),
                };
                let ([l1, r1], p) = of(c);
                let args = [Arg::Seq(l1), Arg::Seq(r1), l, r, Arg::Rfl, p];
                self.apply(g, with, name.get(), &args)
            }
            Why::Simp { lhs, at, by, of: c } => {
                let ([l2, r2], p2) = of(c);
                let (i, with) = match at {
                    At::Exact => (0, With::None),
                    At::Ac(_) => (1, With::AC),
                    At::Suffix(_) => (2, With::A),
                    At::Prefix(_) => (3, With::A),
                    At::Middle(..) => (4, With::A),
                };
                let name = names.simp[i][usize::from(!*lhs)].get();
                let new = if *lhs { l } else { r };
                let (l1, r1) = (Arg::Seq(&by.lhs), Arg::Seq(&by.rhs));
                let mut args = match at {
                    At::Exact => vec![l1, r1, Arg::Seq(if *lhs { r2 } else { l2 })],
                    At::Ac(s) => vec![Arg::Seq(s), l1, r1],
                    At::Suffix(s) | At::Prefix(s) => vec![l1, r1, Arg::Seq(s)],
                    At::Middle(p, s) => vec![l1, r1, Arg::Seq(p), Arg::Seq(s)],
                };
                if !matches!(at, At::Exact) {
                    args.extend([Arg::Seq(l2), Arg::Seq(r2), new, Arg::Rfl]);
                }
                args.extend([Arg::Eq(by), p2]);
                self.apply(g, with, name, &args)
            }
        }
    }

    /// `c.toExprProof`
    fn eq(&mut self, g: &mut GoalM<'_>, c: &Eqn) -> Res<Expr> {
        let key = Arc::as_ptr(c).addr();
        if let Some(h) = self.cache.get(&key) {
            return Ok(h.clone());
        }
        let h = self.eq_core(g, c)?;
        self.cache.insert(key, h.clone());
        Ok(h)
    }

    fn eq_core(&mut self, g: &mut GoalM<'_>, c: &Eqn) -> Res<Expr> {
        use Arg::{Eq, Rfl, Seq as S, Var as X};
        let (l, r) = (S(&c.lhs), S(&c.rhs));
        match &c.why {
            EqWhy::Common(why) => {
                let given = crate::grind::proof::mk_eq_proof;
                self.common(g, &OF_EQ, why, [&c.lhs, &c.rhs], given, |c| {
                    ([&c.lhs, &c.rhs], Eq(c))
                })
            }
            EqWhy::Refl(s) => self.apply(g, With::None, REFL.get(), &[S(s)]),
            EqWhy::EraseDupRhs(c1) => {
                let args = [S(&c1.lhs), S(&c1.rhs), r, Rfl, Eq(c1)];
                self.apply(g, With::AD, EQ_ERASE_DUP_RHS.get(), &args)
            }
            EqWhy::Erase0Rhs(c1) => {
                let args = [S(&c1.lhs), S(&c1.rhs), r, Rfl, Eq(c1)];
                self.apply(g, With::AI, EQ_ERASE0_RHS.get(), &args)
            }
            EqWhy::Swap(c1) => {
                let args = [S(&c1.lhs), S(&c1.rhs), Eq(c1)];
                self.apply(g, With::None, EQ_ORIENT.get(), &args)
            }
            EqWhy::SuperposeAc(parts, c1, c2) | EqWhy::Superpose(parts, c1, c2) => {
                let (with, name) = match &c.why {
                    EqWhy::Superpose(..) => (With::A, SUPERPOSE.get()),
                    _ => (With::AC, SUPERPOSE_AC.get()),
                };
                let mut args: Vec<Arg<'_>> = parts.iter().map(S).collect();
                args.extend([S(&c1.lhs), S(&c1.rhs), S(&c2.lhs), S(&c2.rhs), l, r]);
                args.extend([Rfl, Eq(c1), Eq(c2)]);
                self.apply(g, with, name, &args)
            }
            EqWhy::SuperposeAcIdempotent(x, c1)
            | EqWhy::SuperposeHeadIdempotent(x, c1)
            | EqWhy::SuperposeTailIdempotent(x, c1) => {
                let (with, name) = match &c.why {
                    EqWhy::SuperposeHeadIdempotent(..) => {
                        (With::AD, SUPERPOSE_HEAD_IDEMPOTENT.get())
                    }
                    EqWhy::SuperposeTailIdempotent(..) => {
                        (With::AD, SUPERPOSE_TAIL_IDEMPOTENT.get())
                    }
                    _ => (With::ACD, SUPERPOSE_AC_IDEMPOTENT.get()),
                };
                let args = [X(x), S(&c1.lhs), S(&c1.rhs), r, Rfl, Eq(c1)];
                self.apply(g, with, name, &args)
            }
        }
    }

    /// `DiseqCnstr.toExprProof c`
    fn diseq(&mut self, g: &mut GoalM<'_>, c: &Diseqn) -> Res<Expr> {
        let key = Arc::as_ptr(c).addr();
        if let Some(h) = self.cache.get(&key) {
            return Ok(h.clone());
        }
        let given = crate::grind::diseq::mk_diseq_proof;
        let sides = [&c.lhs, &c.rhs];
        let h = self.common(g, &OF_DISEQ, &c.why, sides, given, |c| {
            ([&c.lhs, &c.rhs], Arg::Diseq(c))
        })?;
        self.cache.insert(key, h.clone());
        Ok(h)
    }

    /// `mkExprEqSeqProof e c` (`e`'s denotation equals `c.rhs`'s, through `c`)
    fn expr_eq_seq(&mut self, g: &mut GoalM<'_>, e: &AcExpr, c: &Eqn) -> Res<Expr> {
        let (l, r) = (Arg::Seq(&c.lhs), Arg::Seq(&c.rhs));
        let (with, name) = normed(&self.st, [&NORM_A, &NORM_AI, &NORM_AC, &NORM_ACI]);
        let h1 = self.apply(g, with, name, &[Arg::Expr(e), Arg::Seq(&c.lhs), Arg::Rfl])?;
        let h2 = self.eq(g, c)?;
        let h = self.apply(g, With::None, EQ_EXPR_SEQ_SEQ.get(), &[Arg::Expr(e), l, r])?;
        Ok(app_n(h, [h1, h2]))
    }

    /// `mkContext h` (private): the sequences and expressions declared as `let`s over `h`, their
    /// variables renamed densely (the neutral element's variable `0` kept), and the context bound
    /// when used.
    fn bind(&self, g: &mut GoalM<'_>, h: Expr) -> Res<Expr> {
        let mut used: BTreeSet<Natural> = self.vars.iter().map(|(x, _)| x.clone()).collect();
        used.extend(self.seqs.iter().flat_map(|(s, _)| s.numbers()));
        used.extend(
            self.exprs
                .iter()
                .flat_map(|(e, _)| block_of(&e.0).numbers()),
        );
        if self.st.neutral_inst_q().get().is_some() {
            used.insert(Natural::ZERO);
        }
        let used: Vec<Natural> = used.into_iter().collect();
        let renamed = |x: &Natural| Nat::small(used.binary_search(x).expect("a used variable"));
        let default = || crate::data::vocab::expr_consts::inst_inhabited_expr();
        let decl = |x: &Natural| self.vars.get(x).cloned().unwrap_or_else(default);
        let fvars: LArray<Expr> = used.iter().map(decl).collect();
        let id = |i| crate::grind::arith::linear::proof::nat_e(&Nat::small(i));
        let ids: LArray<Expr> = (0..used.len()).map(id).collect();
        let h = crate::data::vocab::expr2::replace_fvars(&h, &fvars, &ids);
        let us = || List::from_vec(vec![self.st.u().clone()]);
        let ty = self.st.r#type();
        let up = Expr::app(Expr::r#const(C_PLIFT_UP.get().clone(), us()), ty.clone());
        let vars: Vec<Expr> = used
            .iter()
            .map(|x| Expr::app(up.clone(), denote_var(&self.st, x)))
            .collect();
        let seqs = self.seqs.iter().map(|(s, x)| (seq_expr(s, &renamed), x));
        let h = lets(h, seqs, N_LET_S.get(), C_AC_SEQ.get());
        let exprs = self.exprs.iter().map(|(e, x)| (expr_of(&e.0, &renamed), x));
        let h = lets(h, exprs, N_LET_E.get(), C_AC_EXPR.get());
        let_in(h, &self.ctx, N_LET_CTX.get().clone(), || {
            // `toContextExpr vars`: (never empty, for whoever names the context names a variable)
            if vars.is_empty() {
                let of =
                    "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.toContextExpr";
                let at = "Lean.Meta.Tactic.Grind.AC.Proof:104:7";
                let what = "unreachable code has been reached";
                return handles::panic_goal(g, &format!("PANIC at {of} {at}: {what}"));
            }
            let lifted = Expr::app(Expr::r#const(C_PLIFT.get().clone(), us()), ty.clone());
            let mk = crate::sym::arith::to_expr::mk_context;
            let vars = mk(handles::meta(g), &lifted, &vars[0], &vars)?;
            let ctx_type = Expr::app(Expr::r#const(C_AC_CONTEXT.get().clone(), us()), ty.clone());
            let made = Expr::r#const(C_AC_CONTEXT_MK.get().clone(), us());
            let value = app_n(made, [ty.clone(), vars, self.st.op().clone()]);
            Ok((ctx_type, value))
        })
    }
}

/// `h` with the context `ctx` bound to the type and the value that `of` gives, by a `let`, if `h` has it.
pub(crate) fn let_in(
    h: Expr,
    ctx: &Expr,
    name: Name,
    of: impl FnOnce() -> Res<(Expr, Expr)>,
) -> Res<Expr> {
    let h = slean_leanobj::abstract_::abstract_(&h, &LArray::from_vec(vec![ctx.clone()]));
    if h.loose_bvar_range() == 0 {
        return Ok(h);
    }
    let (ty, value) = of()?;
    Ok(Expr::let_e(name, ty, value, h, false))
}

/// `mkLetOfMap m e varPrefix varType toExpr`: `decls`, in the map's order, abstracted out of `e` and bound by `let`s.
pub(crate) fn lets<'a>(
    e: Expr,
    decls: impl Iterator<Item = (Expr, &'a Expr)>,
    prefix: &Name,
    ty: &Name,
) -> Expr {
    let (values, fvars): (Vec<Expr>, Vec<Expr>) = decls.map(|(v, x)| (v, x.clone())).unzip();
    if values.is_empty() {
        return e;
    }
    let e = slean_leanobj::abstract_::abstract_(&e, &LArray::from_vec(fvars));
    let ty = Expr::r#const(ty.clone(), List::nil());
    let values = values.into_iter().enumerate().rev();
    values.fold(e, |e, (i, value)| {
        let name = slean_init::core_data::init::meta::defs::name_append_index_after;
        let name = name(prefix.clone(), Nat::small(i + 1));
        Expr::let_e(name, ty.clone(), value, e, false)
    })
}

/// `withProofContext x` (private): what `x` gives over a fresh context variable, its declarations then bound by `mkContext`.
fn with_proof_context(
    m: &mut ACM<'_>,
    x: impl FnOnce(&mut Proof, &mut GoalM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    let st = get_struct(m)?;
    let g = m.inner_mut();
    let mut p = Proof {
        st,
        ctx: fresh_fvar(g),
        cache: FxHashMap::default(),
        vars: Map::default(),
        exprs: Map::default(),
        seqs: Map::default(),
    };
    let h = x(&mut p, g)?;
    p.bind(g, h)
}

/// `DiseqCnstr.setUnsat c`: the goal closed by the disequality's contradiction.
pub(super) fn set_unsat(m: &mut ACM<'_>, c: &Diseqn) -> Res<()> {
    let h = with_proof_context(m, |p, g| {
        let args = [Arg::Seq(&c.lhs), Arg::Seq(&c.rhs), Arg::Rfl, Arg::Diseq(c)];
        p.apply(g, With::None, C_AC_DISEQ_UNSAT.get(), &args)
    })?;
    crate::grind::types_misc::close_goal(m.inner_mut(), h)
}

/// `propagateEq a b ea eb ca cb`: `a = b` from the normal forms of `ea` and `eb` reaching the same
/// sequence.
pub(super) fn propagate_eq(
    m: &mut ACM<'_>,
    [a, b]: [&Expr; 2],
    [ea, eb]: [&AcExpr; 2],
    [ca, cb]: [&Eqn; 2],
) -> Res<()> {
    // (`assert! ca.rhs == cb.rhs`: whoever calls found the one by the other)
    let h = with_proof_context(m, |p, g| {
        let h1 = p.expr_eq_seq(g, ea, ca)?;
        let h2 = p.expr_eq_seq(g, eb, cb)?;
        let args = [Arg::Expr(ea), Arg::Expr(eb), Arg::Seq(&ca.rhs)];
        let h = p.apply(g, With::None, C_AC_IMP_EQ.get(), &args)?;
        Ok(app_n(h, [h1, h2]))
    })?;
    let s = get_struct(m)?;
    let eq = Expr::r#const(C_EQ.get().clone(), List::from_vec(vec![s.u().clone()]));
    let eq = app_n(eq, [s.r#type().clone(), a.clone(), b.clone()]);
    let p = crate::grind::meta_calls::mk_expected_prop_hint(h, eq);
    crate::grind::goal_types::push_eq(m.inner_mut(), a.clone(), b.clone(), p)
}

macro_rules! prefix_entries {
    ($($(#[$entry_lean:meta])* $entry:ident => $with:ident;)*) => {$(
        /// A theorem's prefix, for a program that has Lean's `ProofM`.
        $(#[$entry_lean])* pub fn $entry(m: &mut ACProofM<'_>, decl_name: Name) -> Res<Expr> {
            let ctx = m.ctx().ctx().clone();
            let ac = m.inner_mut().inner_mut();
            let st = get_struct(ac)?;
            prefix(ac.inner_mut(), &st, &ctx, &decl_name, With::$with)
        }
    )*};
}

prefix_entries! {
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_prefix => None;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkAPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_a_prefix => A;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkACPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_ac_prefix => AC;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkAIPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_ai_prefix => AI;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkACIPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_aci_prefix => ACI;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkADPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_ad_prefix => AD;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkACDPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_acd_prefix => ACD;
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_num_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_num___override";
        fn f_l_lean_name_str_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_str___override";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__", module = "Lean.Meta.Tactic.Grind.AC.Proof")] pub c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_30();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_0 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_0" = {
        let x_1 = s("_private");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_1 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_1" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_0();
        let x_2 = boxed(0);
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_10 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_10" = {
        let x_1 = s("AC");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_11 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_11" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_9();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_12 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_12" = {
        let x_1 = s("Proof");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_13 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_13" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_12();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_11();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_14 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_14" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_13();
        let x_3 = f_l_lean_name_num_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_15 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_15" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_14();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_16 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_16" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_4();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_15();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_17 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_17" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_16();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_18 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_18" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_17();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_19 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_19" = {
        let x_1 = s("termDeclare!__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_2 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_2" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_20 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_20" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_19();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_18();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_21 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_21" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_22 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_22" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_21();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_23 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_23" = {
        let x_1 = s("declare! ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_24 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_24" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_23();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_25 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_25" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_26 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_26" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_25();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_27 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_27" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_26();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_28 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_28" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_27();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_24();
        let x_3 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_22();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_29 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_29" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_27();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_28();
        let x_3 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_22();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_3 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_3" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_1();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_30 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_30" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_29();
        let x_2 = boxed(1022);
        let x_3 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_20();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_4 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_4" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_5 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_5" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_4();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_3();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_6 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_6" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_7 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_7" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_6();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_5();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_8 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_8" = {
        let x_1 = s("Grind");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_9 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_9" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_7();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
}
