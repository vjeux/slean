//! `acLt` (Lean v4.36.0's `src/Lean/Meta/ACLt.lean`, Copyright (c) 2022 Microsoft Corporation, Apache 2.0):
//! the AC-compatible order that `simp` checks a permutation theorem's result against, for both forms of a
//! term (spec 027 FR66).

use crate::discr::reduce_dt;
use crate::form::MetaForm;
use slean_base::hash::table::FxHashMap;
use slean_term::form::{View, ctor_weight, level_norm_lt, literal_lt, name_cmp};
use std::rc::Rc;

/// `ACLt.ReduceMode`
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReduceMode {
    /// `.reduce`
    Reduce,
    /// `.reduceSimpleOnly`
    ReduceSimpleOnly,
    /// `.none`
    None,
}

/// spec 001 FR5: the heartbeats that a step (`lpo`) charges, fewer than Lean's allocates: Lean takes 6 to 13 for one on two
/// terms that it doesn't reduce ([`Ac::reduces`]), and 4 to 15 more for each that it does ([`REDUCED`]). Lean checks its
/// budget at every step (`checkSystem "Lean.Meta.acLt"`): the exponential comparison of tests/elab/acLt_timeout.lean runs
/// out of the default 200,000 after some 25 million.
const STEP: u64 = 5;
/// What `DiscrTree.reduce` adds for each side that it looks at.
const REDUCED: u64 = 3;

/// `acLt a b mode`
pub fn ac_lt<M: MetaForm>(
    m: &mut M,
    a: M::Expr,
    b: M::Expr,
    mode: ReduceMode,
) -> Result<bool, M::Error> {
    let mut ac = Ac {
        m,
        mode,
        reduced: FxHashMap::default(),
        params: Vec::new(),
    };
    ac.lt(a, b)
}

/// One call of `acLt`. It compares the same subterms again and again (each child of one side with the whole
/// other side, and the reverse), so it keeps what `Meta` said of them: the context, the environment and the
/// metavariables' values stay the same while it runs.
struct Ac<'m, M: MetaForm> {
    m: &'m mut M,
    mode: ReduceMode,
    /// `reduce e`
    reduced: FxHashMap<M::Expr, M::Expr>,
    /// `getParamsInfo f n`, by `f` and `n`.
    params: Vec<(M::Expr, usize, Rc<[bool]>)>,
}

impl<M: MetaForm> Ac<'_, M> {
    /// Whether `reduce e` looks at `e`: not where it has loose bound variables.
    fn reduces(&self, e: M::Expr) -> bool {
        self.mode != ReduceMode::None && !self.m.has_loose_bvars(e)
    }

    /// `reduce e`
    fn reduce(&mut self, e: M::Expr) -> Result<M::Expr, M::Error> {
        if !self.reduces(e) {
            return Ok(e);
        }
        if let Some(&r) = self.reduced.get(&e) {
            return Ok(r);
        }
        let r = match self.mode {
            ReduceMode::ReduceSimpleOnly => {
                self.m.with_simple_reduction(|m| reduce_dt(m, e, false))?
            }
            _ => reduce_dt(self.m, e, false)?,
        };
        self.reduced.insert(e, r);
        Ok(r)
    }

    fn lt(&mut self, a: M::Expr, b: M::Expr) -> Result<bool, M::Error> {
        if self.m.eqv(a, b) {
            return Ok(false);
        }
        if let View::MData(_, x) = self.m.view(a) {
            return self.lt(x, b);
        }
        if let View::MData(_, y) = self.m.view(b) {
            return self.lt(a, y);
        }
        let reduced = u64::from(self.reduces(a)) + u64::from(self.reduces(b));
        let (a, b) = (self.reduce(a)?, self.reduce(b)?);
        self.m
            .check_system(STEP + REDUCED * reduced, "Lean.Meta.acLt")?;
        self.lpo(a, b)
    }

    /// `some (lt a b)` where one of the two is less than the other.
    fn decided(&mut self, a: M::Expr, b: M::Expr) -> Result<Option<bool>, M::Error> {
        if self.lt(a, b)? {
            return Ok(Some(true));
        }
        Ok(self.lt(b, a)?.then_some(false))
    }

    /// `ltPair a₁ a₂ b₁ b₂`
    fn lt_pair(&mut self, a: [M::Expr; 2], b: [M::Expr; 2]) -> Result<bool, M::Error> {
        match self.decided(a[0], b[0])? {
            Some(r) => Ok(r),
            None => self.lt(a[1], b[1]),
        }
    }

    /// `getParamsInfo f n`: which parameters are instances, whose arguments don't count; none are known
    /// of a function with loose bound variables.
    fn params_info(&mut self, f: M::Expr, n: usize) -> Result<Rc<[bool]>, M::Error> {
        if self.m.has_loose_bvars(f) {
            return Ok(Rc::new([]));
        }
        if let Some((.., r)) = self.params.iter().find(|(g, k, _)| (*g, *k) == (f, n)) {
            return Ok(r.clone());
        }
        let params = self.m.params(f, Some(n))?;
        let r: Rc<[bool]> = params.iter().map(|p| p.is_instance).collect();
        self.params.push((f, n, r.clone()));
        Ok(r)
    }

    /// `ltApp a b`
    fn lt_app(&mut self, a: M::Expr, b: M::Expr) -> Result<bool, M::Error> {
        let ((f, a_args), (g, b_args)) = (self.m.spine(a), self.m.spine(b));
        if let Some(r) = self.decided(f, g)? {
            return Ok(r);
        }
        if a_args.len() != b_args.len() {
            return Ok(a_args.len() < b_args.len());
        }
        let infos = self.params_info(f, a_args.len())?;
        for (i, (&x, &y)) in a_args.iter().zip(&b_args).enumerate() {
            if infos.get(i) == Some(&true) {
                continue;
            }
            if let Some(r) = self.decided(x, y)? {
                return Ok(r);
            }
        }
        Ok(false)
    }

    /// `lexSameCtor a b`, of two terms made by the same constructor.
    fn lex_same_ctor(&mut self, a: M::Expr, b: M::Expr) -> Result<bool, M::Error> {
        match (self.m.view(a), self.m.view(b)) {
            (View::BVar(i), View::BVar(j)) => Ok(i < j),
            (View::FVar(x), View::FVar(y)) => Ok(self.m.declared_before(x, y)),
            (View::MVar(m), View::MVar(n)) | (View::Const(m, _), View::Const(n, _)) => {
                Ok(name_cmp(self.m, m, n).is_lt())
            }
            (View::Sort(u), View::Sort(v)) => Ok(level_norm_lt(self.m, u, v)),
            (View::Proj(_, i, _), View::Proj(_, j, _)) if i != j => Ok(i < j),
            (View::Proj(_, _, x), View::Proj(_, _, y)) => self.lt(x, y),
            (View::App(..), View::App(..)) => self.lt_app(a, b),
            (View::Lam(_, d, x, _), View::Lam(_, e, y, _))
            | (View::Pi(_, d, x, _), View::Pi(_, e, y, _))
            | (View::Let(_, _, d, x, _), View::Let(_, _, e, y, _)) => self.lt_pair([d, x], [e, y]),
            (a, b) => Ok(literal_lt(self.m, a, b)),
        }
    }

    /// `allChildrenLt a b`
    fn all_children_lt(&mut self, a: M::Expr, b: M::Expr) -> Result<bool, M::Error> {
        match self.m.view(a) {
            View::Proj(_, _, x) => self.lt(x, b),
            View::App(..) => {
                let (f, args) = self.m.spine(a);
                let infos = self.params_info(f, args.len())?;
                for (i, &x) in args.iter().enumerate() {
                    if infos.get(i) != Some(&true) && !self.lt(x, b)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            View::Lam(_, x, y, _) | View::Pi(_, x, y, _) | View::Let(_, _, x, y, _) => {
                Ok(self.lt(x, b)? && self.lt(y, b)?)
            }
            _ => Ok(true),
        }
    }

    /// `lpo a b`, after its `checkSystem`.
    fn lpo(&mut self, a: M::Expr, b: M::Expr) -> Result<bool, M::Error> {
        // Case 1: some child of `b` is at least `a` (`someChildGe b a`).
        if !self.all_children_lt(b, a)? {
            return Ok(true);
        }
        let (wa, wb) = (ctor_weight(self.m, a), ctor_weight(self.m, b));
        if wa > wb || !self.all_children_lt(a, b)? {
            return Ok(false);
        }
        // Cases 2 and 3: `a`'s constructor weighs less, or the same and its parts come first.
        if wa < wb {
            return Ok(true);
        }
        self.lex_same_ctor(a, b)
    }
}
