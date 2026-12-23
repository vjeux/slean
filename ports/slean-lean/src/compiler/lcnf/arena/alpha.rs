//! `Code.alphaEqv` (src/Lean/Compiler/LCNF/AlphaEqv.lean) on arena code: the object port's
//! comparison (compiler/lcnf/alpha_eqv.rs), its binders mapped by variable.

use super::{AltN, Arena, ArgN, C, CodeN, Kind, Span, V, Val};
use crate::compiler::lcnf::basic::FKey;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_rt::containers::key::Key;

/// The comparison's state: each binder of the second code mapped to the first's.
struct Eqv<'a> {
    a: &'a Arena,
    map: FxHashMap<FKey, FVarId>,
}

impl Eqv<'_> {
    fn fvar_ids(&self, f1: &FVarId, f2: &FVarId) -> bool {
        match self.map.get(&FKey(f2.clone())) {
            Some(g) => f1.key_eq(g),
            None => f1.key_eq(f2),
        }
    }

    fn var(&self, x1: V, x2: V) -> bool {
        self.fvar_ids(&self.a.var(x1).fvar, &self.a.var(x2).fvar)
    }

    fn ty(&self, e1: &Expr, e2: &Expr) -> bool {
        match (e1.view(), e2.view()) {
            (ExprView::App { r#fn: f1, arg: a1 }, ExprView::App { r#fn: f2, arg: a2 }) => {
                self.ty(a1, a2) && self.ty(f1, f2)
            }
            (ExprView::Fvar { fvar_id: x1 }, ExprView::Fvar { fvar_id: x2 }) => {
                self.fvar_ids(x1, x2)
            }
            (
                ExprView::ForallE {
                    binder_type: d1,
                    body: b1,
                    ..
                },
                ExprView::ForallE {
                    binder_type: d2,
                    body: b2,
                    ..
                },
            ) => self.ty(d1, d2) && self.ty(b1, b2),
            _ => e1.key_eq(e2),
        }
    }

    fn arg(&self, a1: &ArgN, a2: &ArgN) -> bool {
        match (a1, a2) {
            (ArgN::Type(e1), ArgN::Type(e2)) => self.ty(e1, e2),
            (ArgN::Var(x1), ArgN::Var(x2)) => self.var(*x1, *x2),
            (ArgN::Erased, ArgN::Erased) => true,
            _ => false,
        }
    }

    fn args(&self, s1: Span, s2: Span) -> bool {
        s1.len == s2.len
            && self
                .a
                .args_of(s1)
                .iter()
                .zip(self.a.args_of(s2).iter())
                .all(|(x, y)| self.arg(x, y))
    }

    fn val(&self, v1: &Val, v2: &Val) -> bool {
        match (v1, v2) {
            (Val::Lit(x), Val::Lit(y)) => {
                ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_lit_value_beq::<
                    crate::data::derive_rt::Rt,
                >(x, y)
            }
            (Val::Erased, Val::Erased) => true,
            (Val::Proj(s1, i1, x1), Val::Proj(s2, i2, x2)) => {
                s1.key_eq(s2) && i1 == i2 && self.var(*x1, *x2)
            }
            (Val::Const(n1, u1, a1), Val::Const(n2, u2, a2)) => {
                n1.key_eq(n2)
                    && u1.len() == u2.len()
                    && u1.iter().zip(u2.iter()).all(|(x, y)| x.key_eq(y))
                    && self.args(*a1, *a2)
            }
            (Val::Var(f1, a1), Val::Var(f2, a2)) => self.var(*f1, *f2) && self.args(*a1, *a2),
            _ => false,
        }
    }

    fn with_var(&mut self, x1: V, x2: V, k: impl FnOnce(&mut Self) -> bool) -> bool {
        let key = FKey(self.a.var(x2).fvar.clone());
        let prev = self.map.insert(key.clone(), self.a.var(x1).fvar.clone());
        let r = k(self);
        match prev {
            Some(p) => self.map.insert(key, p),
            None => self.map.remove(&key),
        };
        r
    }

    fn with_params(&mut self, p1: &[V], p2: &[V], k: impl FnOnce(&mut Self) -> bool) -> bool {
        if p1.len() != p2.len() {
            return false;
        }
        match (p1.split_first(), p2.split_first()) {
            (Some((&x1, r1)), Some((&x2, r2))) => {
                if !self.ty(&self.a.var(x1).ty, &self.a.var(x2).ty) {
                    return false;
                }
                self.with_var(x1, x2, |s| s.with_params(r1, r2, k))
            }
            _ => k(self),
        }
    }

    fn alts(&mut self, s1: Span, s2: Span) -> bool {
        if s1.len != s2.len {
            return false;
        }
        let (a1, a2) = (self.sorted(s1), self.sorted(s2));
        for (x, y) in a1.iter().zip(a2.iter()) {
            let ok = match (x, y) {
                (AltN::Alt(c1, ps1, k1), AltN::Alt(c2, ps2, k2)) => {
                    let (p1, p2) = (
                        self.a.params_of(*ps1).to_vec(),
                        self.a.params_of(*ps2).to_vec(),
                    );
                    c1.key_eq(c2) && self.with_params(&p1, &p2, |s| s.code(*k1, *k2))
                }
                (AltN::Default(k1), AltN::Default(k2)) => self.code(*k1, *k2),
                _ => false,
            };
            if !ok {
                return false;
            }
        }
        true
    }

    /// `sortAlts`: the constructors' alternatives by name, the default last.
    fn sorted(&self, s: Span) -> Vec<AltN> {
        let mut v: Vec<AltN> = self.a.alts_of(s).to_vec();
        v.sort_by(|x, y| match (x, y) {
            (AltN::Alt(a, ..), AltN::Alt(b, ..)) => slean_leanobj::form::name_cmp(a, b),
            (AltN::Alt(..), AltN::Default(_)) => std::cmp::Ordering::Less,
            (AltN::Default(_), AltN::Alt(..)) => std::cmp::Ordering::Greater,
            _ => std::cmp::Ordering::Equal,
        });
        v
    }

    fn fun(&mut self, v1: V, v2: V, k1: C, k2: C) -> bool {
        let (d1, d2) = (self.a.var(v1), self.a.var(v2));
        let (
            Kind::Fun {
                params: ps1,
                body: b1,
            },
            Kind::Fun {
                params: ps2,
                body: b2,
            },
        ) = (&d1.kind, &d2.kind)
        else {
            return false;
        };
        let (b1, b2) = (*b1, *b2);
        let (p1, p2) = (
            self.a.params_of(*ps1).to_vec(),
            self.a.params_of(*ps2).to_vec(),
        );
        self.ty(&d1.ty, &d2.ty)
            && self.with_params(&p1, &p2, |s| s.code(b1, b2))
            && self.with_var(v1, v2, |s| s.code(k1, k2))
    }

    fn code(&mut self, c1: C, c2: C) -> bool {
        match (self.a.code(c1), self.a.code(c2)) {
            (CodeN::Let(v1, k1), CodeN::Let(v2, k2)) => {
                let (v1, v2, k1, k2) = (*v1, *v2, *k1, *k2);
                let (d1, d2) = (self.a.var(v1), self.a.var(v2));
                let (Kind::Let(x1), Kind::Let(x2)) = (&d1.kind, &d2.kind) else {
                    return false;
                };
                self.ty(&d1.ty, &d2.ty)
                    && self.val(x1, x2)
                    && self.with_var(v1, v2, |s| s.code(k1, k2))
            }
            (CodeN::Fun(v1, k1), CodeN::Fun(v2, k2)) | (CodeN::Jp(v1, k1), CodeN::Jp(v2, k2)) => {
                let (v1, v2, k1, k2) = (*v1, *v2, *k1, *k2);
                self.fun(v1, v2, k1, k2)
            }
            (CodeN::Return(x1), CodeN::Return(x2)) => self.var(*x1, *x2),
            (CodeN::Unreach(t1), CodeN::Unreach(t2)) => self.ty(t1, t2),
            (CodeN::Jmp(j1, a1), CodeN::Jmp(j2, a2)) => self.var(*j1, *j2) && self.args(*a1, *a2),
            (CodeN::Cases(i1), CodeN::Cases(i2)) => {
                let (x, y) = (&self.a.cases[*i1 as usize], &self.a.cases[*i2 as usize]);
                let (s1, s2) = (x.alts, y.alts);
                self.var(x.discr, y.discr)
                    && self.ty(&x.result_type, &y.result_type)
                    && self.alts(s1, s2)
            }
            _ => false,
        }
    }
}

impl Arena {
    /// `Code.alphaEqv c1 c2`.
    pub fn alpha_eqv(&self, c1: C, c2: C) -> bool {
        Eqv {
            a: self,
            map: FxHashMap::default(),
        }
        .code(c1, c2)
    }
}
