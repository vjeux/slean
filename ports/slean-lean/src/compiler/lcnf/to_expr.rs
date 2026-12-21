//! Port of `Lean.Compiler.LCNF.ToExpr` (`src/Lean/Compiler/LCNF/ToExpr.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: LCNF code as an `Expr` (local variables as de Bruijn
//! indices), the key specialization and caches compare.

use crate::compiler::lcnf::basic::FKey;
use lean_obj::{LArray, Nat};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, CasesApi as _, Code, CodeView, CtorInfoApi as _, FunDecl,
    FunDeclApi as _, LetDeclApi as _, Param, ParamApi as _,
};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId};
use lean_types::lean::level::Level;
use lean_types::prelude::*;
use std::collections::HashMap;

use crate::core::rt::names::name;

fn mk_const(parts: &[&str]) -> Expr {
    Expr::r#const(name(parts), lean_types::List::nil())
}

fn app_n(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `ToExprM`: the offset (a reader) and the level map (a state, never restored).
struct ToExprM {
    offset: usize,
    map: HashMap<FKey, usize>,
    /// The insertions into the level map, in order, when the entries must return Lean's map.
    log: Option<Vec<(FVarId, usize)>>,
}

impl ToExprM {
    /// `FVarId.toExpr offset m fvarId`.
    fn fvar_to_expr(&self, offset: usize, f: &FVarId) -> Expr {
        match self.map.get(&FKey(f.clone())) {
            Some(level) => Expr::bvar(Nat::small(offset.saturating_sub(*level).saturating_sub(1))),
            None => Expr::fvar(f.clone()),
        }
    }

    /// `e.abstract' offset m`.
    fn abstract_at(&self, o: usize, e: &Expr) -> Expr {
        match e.view() {
            ExprView::Fvar { fvar_id } => self.fvar_to_expr(o, fvar_id),
            ExprView::Lit { .. }
            | ExprView::Const { .. }
            | ExprView::Sort { .. }
            | ExprView::Mvar { .. }
            | ExprView::Bvar { .. } => e.clone(),
            ExprView::App { r#fn, arg } => {
                Expr::app(self.abstract_at(o, r#fn), self.abstract_at(o, arg))
            }
            ExprView::Mdata { data_0, expr } => {
                Expr::mdata(data_0.clone(), self.abstract_at(o, expr))
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => Expr::proj(
                type_name.clone(),
                idx.clone(),
                self.abstract_at(o, r#struct),
            ),
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => Expr::forall_e(
                binder_name.clone(),
                self.abstract_at(o, binder_type),
                self.abstract_at(o + 1, body),
                binder_info,
            ),
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => Expr::lam(
                binder_name.clone(),
                self.abstract_at(o, binder_type),
                self.abstract_at(o + 1, body),
                binder_info,
            ),
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => Expr::let_e(
                decl_name.clone(),
                self.abstract_at(o, r#type),
                self.abstract_at(o, value),
                self.abstract_at(o + 1, body),
                nondep,
            ),
        }
    }

    /// `abstractM e`.
    fn abstract_m(&self, e: &Expr) -> Expr {
        self.abstract_at(self.offset, e)
    }

    /// `mkLambdaM params e`.
    fn mk_lambda_m(&self, params: &LArray<Param>, e: Expr) -> Expr {
        let ps: Vec<Param> = params.iter().cloned().collect();
        let mut offset = self.offset;
        let mut e = e;
        for p in ps.iter().rev() {
            let domain = self.abstract_at(offset.saturating_sub(1), p.r#type());
            offset = offset.saturating_sub(1);
            e = Expr::lam(p.binder_name().clone(), domain, e, BinderInfo::Default);
        }
        e
    }

    /// `withFVar fvarId k`.
    fn with_fvar<T>(&mut self, f: &FVarId, k: impl FnOnce(&mut Self) -> T) -> T {
        self.map.insert(FKey(f.clone()), self.offset);
        if let Some(log) = &mut self.log {
            log.push((f.clone(), self.offset));
        }
        self.offset += 1;
        let r = k(self);
        self.offset -= 1;
        r
    }

    /// `withParams params k`.
    fn with_params<T>(&mut self, params: &LArray<Param>, k: impl FnOnce(&mut Self) -> T) -> T {
        let ps: Vec<Param> = params.iter().cloned().collect();
        for p in &ps {
            self.map.insert(FKey(p.fvar_id().clone()), self.offset);
            if let Some(log) = &mut self.log {
                log.push((p.fvar_id().clone(), self.offset));
            }
            self.offset += 1;
        }
        let r = k(self);
        self.offset -= ps.len();
        r
    }

    /// `Arg.toExprM arg`.
    fn arg_to_expr_m(&self, a: &Arg) -> Expr {
        let e = match a.view() {
            ArgView::Erased => crate::compiler::lcnf::types::erased_expr(),
            ArgView::Fvar { fvar_id } => Expr::fvar(fvar_id.clone()),
            ArgView::Type { expr, .. } => expr.clone(),
        };
        self.abstract_m(&e)
    }

    /// `FunDecl.toExprM decl`.
    fn fun_decl_to_expr_m(&mut self, decl: &FunDecl) -> Expr {
        let params = decl.params().clone();
        let value = decl.value().clone();
        self.with_params(&params, |s| {
            let body = s.code_to_expr_m(&value);
            s.mk_lambda_m(&params, body)
        })
    }

    fn unit_let(&mut self, value: Expr, body: Expr) -> Expr {
        Expr::let_e(name(&["dummy"]), mk_const(&["Unit"]), value, body, true)
    }

    /// `Code.toExprM code`.
    fn code_to_expr_m(&mut self, code: &Code) -> Expr {
        match code.view() {
            CodeView::Let { decl, k } => {
                let ty = self.abstract_m(decl.r#type());
                let value = self.abstract_m(
                    &crate::compiler::lcnf::basic_ports::entries::let_value_to_expr(
                        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                        decl.value().clone(),
                    ),
                );
                let k = k.clone();
                let body = self.with_fvar(decl.fvar_id(), |s| s.code_to_expr_m(&k));
                Expr::let_e(decl.binder_name().clone(), ty, value, body, true)
            }
            CodeView::Fun { decl, k, .. } | CodeView::Jp { decl, k } => {
                let ty = self.abstract_m(decl.r#type());
                let value = self.fun_decl_to_expr_m(decl);
                let k = k.clone();
                let body = self.with_fvar(decl.fvar_id(), |s| s.code_to_expr_m(&k));
                Expr::let_e(decl.binder_name().clone(), ty, value, body, true)
            }
            CodeView::Return { fvar_id } => self.fvar_to_expr(self.offset, fvar_id),
            CodeView::Jmp { fvar_id, args } => {
                let f = self.fvar_to_expr(self.offset, fvar_id);
                let args: Vec<Expr> = args.iter().map(|a| self.arg_to_expr_m(a)).collect();
                app_n(f, args)
            }
            CodeView::Unreach { r#type } => {
                Expr::app(mk_const(&["lcUnreachable"]), self.abstract_m(r#type))
            }
            CodeView::Cases { cases } => {
                let alts: Vec<Alt> = cases.alts().iter().cloned().collect();
                let mut out = Vec::with_capacity(alts.len() + 1);
                for alt in &alts {
                    out.push(match alt.view() {
                        AltView::Alt {
                            ctor_name,
                            params,
                            code,
                            ..
                        } => {
                            let (params, code) = (params.clone(), code.clone());
                            let body = self.with_params(&params, |s| {
                                let b = s.code_to_expr_m(&code);
                                s.mk_lambda_m(&params, b)
                            });
                            Expr::app(
                                Expr::r#const(ctor_name.clone(), lean_types::List::nil()),
                                body,
                            )
                        }
                        AltView::Default { code } => self.code_to_expr_m(code),
                        AltView::CtorAlt { info, code, .. } => {
                            let body = self.code_to_expr_m(code);
                            Expr::app(
                                Expr::r#const(info.name().clone(), lean_types::List::nil()),
                                body,
                            )
                        }
                    });
                }
                let discr = self.fvar_to_expr(self.offset, cases.discr());
                app_n(mk_const(&["cases"]), std::iter::once(discr).chain(out))
            }
            CodeView::Sset {
                fvar_id,
                i,
                offset,
                y,
                ty,
                k,
                ..
            } => {
                let value = app_n(
                    mk_const(&["sset"]),
                    [
                        Expr::fvar(fvar_id.clone()),
                        nat_lit(i),
                        nat_lit(offset),
                        Expr::fvar(y.clone()),
                        ty.clone(),
                    ],
                );
                let k = k.clone();
                let body = self.with_fvar(fvar_id, |s| s.code_to_expr_m(&k));
                self.unit_let(value, body)
            }
            CodeView::Oset {
                fvar_id, i, y, k, ..
            } => {
                let value = app_n(
                    mk_const(&["oset"]),
                    [
                        Expr::fvar(fvar_id.clone()),
                        nat_lit(i),
                        self.arg_to_expr_m(y),
                    ],
                );
                let k = k.clone();
                let body = self.with_fvar(fvar_id, |s| s.code_to_expr_m(&k));
                self.unit_let(value, body)
            }
            CodeView::Uset {
                fvar_id, i, y, k, ..
            } => {
                let value = app_n(
                    mk_const(&["uset"]),
                    [
                        Expr::fvar(fvar_id.clone()),
                        nat_lit(i),
                        Expr::fvar(y.clone()),
                    ],
                );
                let k = k.clone();
                let body = self.with_fvar(fvar_id, |s| s.code_to_expr_m(&k));
                self.unit_let(value, body)
            }
            CodeView::SetTag {
                fvar_id, cidx, k, ..
            } => {
                let k = k.clone();
                let body = self.with_fvar(fvar_id, |s| s.code_to_expr_m(&k));
                let value = app_n(
                    mk_const(&["setTag"]),
                    [Expr::fvar(fvar_id.clone()), nat_lit(cidx)],
                );
                self.unit_let(value, body)
            }
            CodeView::Inc {
                fvar_id,
                n,
                check,
                persistent,
                k,
                ..
            } => {
                let value = app_n(
                    mk_const(&["inc"]),
                    [
                        Expr::fvar(fvar_id.clone()),
                        nat_lit(n),
                        bool_expr(check),
                        bool_expr(persistent),
                    ],
                );
                let k = k.clone();
                let body = self.with_fvar(fvar_id, |s| s.code_to_expr_m(&k));
                self.unit_let(value, body)
            }
            CodeView::Dec {
                fvar_id,
                n,
                check,
                persistent,
                objs_q,
                k,
                ..
            } => {
                let k = k.clone();
                let body = self.with_fvar(fvar_id, |s| s.code_to_expr_m(&k));
                let value = app_n(
                    mk_const(&["dec"]),
                    [
                        Expr::fvar(fvar_id.clone()),
                        nat_lit(n),
                        bool_expr(check),
                        bool_expr(persistent),
                        option_nat_expr(objs_q.get()),
                    ],
                );
                self.unit_let(value, body)
            }
            CodeView::Del { fvar_id, k, .. } => {
                let k = k.clone();
                let body = self.with_fvar(fvar_id, |s| s.code_to_expr_m(&k));
                let value = Expr::app(mk_const(&["del"]), Expr::fvar(fvar_id.clone()));
                self.unit_let(value, body)
            }
        }
    }
}

/// `toExpr n` for a `Nat`: `mkNatLit`.
fn nat_lit(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

/// `toExpr b` for a `Bool`.
fn bool_expr(b: bool) -> Expr {
    mk_const(&["Bool", if b { "true" } else { "false" }])
}

/// `toExpr o` for an `Option Nat`.
fn option_nat_expr(o: Option<&Nat>) -> Expr {
    let lvl = || lean_types::List::from_vec(vec![Level::zero()]);
    match o {
        None => Expr::app(
            Expr::r#const(name(&["Option", "none"]), lvl()),
            mk_const(&["Nat"]),
        ),
        Some(n) => app_n(
            Expr::r#const(name(&["Option", "some"]), lvl()),
            [mk_const(&["Nat"]), nat_lit(n)],
        ),
    }
}

/// `run' x xs`: the state with `xs` bound to levels `0, 1, …`.
fn run_prime(xs: &LArray<FVarId>) -> ToExprM {
    let mut map = HashMap::new();
    for x in xs.iter() {
        let level = map.len();
        map.insert(FKey(x.clone()), level);
    }
    ToExprM {
        offset: xs.len(),
        map,
        log: None,
    }
}

/// `ToExpr.run do withParams params do mkLambdaM params (← abstractM e)`: `e` abstracted over
/// `params` under lambdas binding them (`Specialize.mkKey`'s key).
pub fn lambda_over_params(params: &LArray<Param>, e: &Expr) -> Expr {
    let mut s = run_prime(&LArray::new());
    s.with_params(params, |s| {
        let body = s.abstract_m(e);
        s.mk_lambda_m(params, body)
    })
}

/// `Code.toExpr code xs`.
pub fn code_to_expr(code: &Code, xs: &LArray<FVarId>) -> Expr {
    run_prime(xs).code_to_expr_m(code)
}

/// `FunDecl.toExpr decl xs`.
pub fn fun_decl_to_expr(decl: &FunDecl, xs: &LArray<FVarId>) -> Expr {
    run_prime(xs).fun_decl_to_expr_m(decl)
}

/// Port entries of `Lean.Compiler.LCNF.ToExpr`.
pub mod entries {
    use super::*;

    /// `Code.toExpr`.
    pub fn code_to_expr(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        code: Code,
        xs: &LArray<FVarId>,
    ) -> Expr {
        super::code_to_expr(&code, xs)
    }
    /// `FunDecl.toExpr`.
    pub fn fun_decl_to_expr(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        decl: FunDecl,
        xs: &LArray<FVarId>,
    ) -> Expr {
        super::fun_decl_to_expr(&decl, xs)
    }
}

// ----- the pure helpers as entries, over Lean's `LevelMap` (`FVarIdMap Nat`, a `Std.TreeMap`
// ordered by `Name.quickCmp` on the variables' names)
