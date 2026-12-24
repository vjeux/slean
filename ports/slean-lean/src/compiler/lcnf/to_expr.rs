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
    /// Lean's offset where this began, a number of any size.
    base: Nat,
    /// How many variables are open since then.
    offset: usize,
    map: HashMap<FKey, VarLevel>,
    /// The insertions into the level map, in order, when the entries must return Lean's map.
    log: Option<Vec<(FVarId, usize)>>,
}

/// The level of a variable.
enum VarLevel {
    /// So many above [`ToExprM::base`].
    Above(usize),
    /// What Lean's map had for it.
    Given(Nat),
}

impl ToExprM {
    /// `FVarId.toExpr offset m fvarId`.
    fn fvar_to_expr(&self, offset: usize, f: &FVarId) -> Expr {
        match self.map.get(&FKey(f.clone())) {
            Some(VarLevel::Above(level)) => {
                Expr::bvar(Nat::small(offset.saturating_sub(*level).saturating_sub(1)))
            }
            Some(VarLevel::Given(level)) => {
                let offset = self.base.add(&Nat::small(offset));
                Expr::bvar(offset.sub(level).sub(&Nat::small(1)))
            }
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
        let level = VarLevel::Above(self.offset);
        self.map.insert(FKey(f.clone()), level);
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
            let level = VarLevel::Above(self.offset);
            self.map.insert(FKey(p.fvar_id().clone()), level);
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
        let level = VarLevel::Above(map.len());
        map.insert(FKey(x.clone()), level);
    }
    ToExprM {
        base: Nat::small(0),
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
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.toExpr", boxed, repr(x0 = u8))]
    pub fn code_to_expr(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        code: Code,
        xs: &LArray<FVarId>,
    ) -> Expr {
        super::code_to_expr(&code, xs)
    }
    /// `FunDecl.toExpr`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.toExpr", boxed, repr(x0 = u8))]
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

type LevelMap = lean_types::lean_std::data::tree_map::basic::TreeMap<FVarId, Nat>;

fn level_of(m: &LevelMap, f: &FVarId) -> Option<Nat> {
    use slean_rt::containers::TreeMapExt;
    m.get(
        |a: &FVarId, b: &FVarId| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
        f,
    )
    .cloned()
}

/// `FVarId.toExpr offset m fvarId`: its de Bruijn index when `m` gives its level.
fn fvar_to_expr_lean(offset: &Nat, m: &LevelMap, f: &FVarId) -> Expr {
    match level_of(m, f) {
        Some(level) => Expr::bvar(offset.sub(&level).sub(&Nat::small(1))),
        None => Expr::fvar(f.clone()),
    }
}

/// `Expr.abstract'.go m o e`.
fn abstract_go(m: &LevelMap, o: &Nat, e: &Expr) -> Expr {
    let o1 = || o.add(&Nat::small(1));
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_to_expr_lean(o, m, fvar_id),
        ExprView::Lit { .. }
        | ExprView::Const { .. }
        | ExprView::Sort { .. }
        | ExprView::Mvar { .. }
        | ExprView::Bvar { .. } => e.clone(),
        ExprView::App { r#fn, arg } => Expr::app(abstract_go(m, o, r#fn), abstract_go(m, o, arg)),
        ExprView::Mdata { data_0, expr } => Expr::mdata(data_0.clone(), abstract_go(m, o, expr)),
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => Expr::proj(type_name.clone(), idx.clone(), abstract_go(m, o, r#struct)),
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::forall_e(
            binder_name.clone(),
            abstract_go(m, o, binder_type),
            abstract_go(m, &o1(), body),
            binder_info,
        ),
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::lam(
            binder_name.clone(),
            abstract_go(m, o, binder_type),
            abstract_go(m, &o1(), body),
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
            abstract_go(m, o, r#type),
            abstract_go(m, o, value),
            abstract_go(m, &o1(), body),
            nondep,
        ),
    }
}

/// `mkLambdaM.go params offset m i e`.
fn mk_lambda_go(
    pu: u8,
    params: &LArray<Param>,
    offset: Nat,
    m: &LevelMap,
    i: Nat,
    e: Expr,
) -> Expr {
    let mut offset = offset;
    let mut i = i;
    let mut e = e;
    let one = Nat::small(1);
    while i > Nat::small(0) {
        let idx = i.sub(&one);
        let param = match idx.to_u64().and_then(|k| params.get(k as usize)) {
            Some(p) => p.clone(),
            None => {
                let d = ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_inhabited_param_default::<crate::data::derive_rt::Rt, _>(pu);
                let none = lean_types::init::prelude::Inhabited::mk(d);
                ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
                    ::lean_obj::retype_ref(&none),
                    lean_obj::LString::new("Error: index out of bounds"),
                ))
            }
        };
        let o = offset.sub(&one);
        let domain = abstract_go(m, &o, param.r#type());
        offset = o;
        i = idx;
        e = Expr::lam(param.binder_name().clone(), domain, e, BinderInfo::Default);
    }
    e
}

pub mod pure_entries {
    use super::*;
    use lean_obj::Value as _;

    /// `FVarId.toExpr offset m fvarId`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToExpr.0.Lean.FVarId.toExpr", boxed)]
    pub fn fvar_id_to_expr(offset: &Nat, m: &lean_obj::Obj, fvar_id: FVarId) -> Expr {
        fvar_to_expr_lean(offset, LevelMap::cast_ref(m), &fvar_id)
    }

    /// `Expr.abstract' offset m e`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToExpr.0.Lean.Expr.abstract'", boxed)]
    pub fn expr_abstract_prime(offset: &Nat, m: &lean_obj::Obj, e: Expr) -> Expr {
        abstract_go(LevelMap::cast_ref(m), offset, &e)
    }

    /// `Expr.abstract'.go m o e`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToExpr.0.Lean.Expr.abstract'.go", boxed)]
    pub fn expr_abstract_prime_go(m: &lean_obj::Obj, o: &Nat, e: Expr) -> Expr {
        abstract_go(LevelMap::cast_ref(m), o, &e)
    }

    /// `mkLambdaM.go params offset m i e`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToExpr.0.Lean.Compiler.LCNF.ToExpr.mkLambdaM.go", boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4, x5), red_arg_boxed, repr(x0 = u8))]
    pub fn mk_lambda_m_go(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        params: &LArray<Param>,
        offset: Nat,
        m: &lean_obj::Obj,
        i: Nat,
        e: Expr,
    ) -> Expr {
        mk_lambda_go(_pu as u8, params, offset, LevelMap::cast_ref(m), i, e)
    }

    /// `mkLambdaM params e` (`ToExprM`: the offset read, the map threaded).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ToExpr.mkLambdaM", boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4), red_arg_boxed, repr(x0 = u8))]
    pub fn mk_lambda_m(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        params: &LArray<Param>,
        e: Expr,
        offset: &Nat,
        m: lean_obj::Obj,
    ) -> lean_types::Prod<Expr, lean_obj::Obj> {
        let r = mk_lambda_go(
            _pu as u8,
            params,
            offset.clone(),
            LevelMap::cast_ref(&m),
            Nat::from_u64(params.len() as u64),
            e,
        );
        lean_types::Prod::new(r, m)
    }

    /// `FVarId.toExprM fvarId`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToExpr.0.Lean.FVarId.toExprM", boxed)]
    pub fn fvar_id_to_expr_m(
        fvar_id: FVarId,
        offset: &Nat,
        m: lean_obj::Obj,
    ) -> lean_types::Prod<Expr, lean_obj::Obj> {
        let r = fvar_to_expr_lean(offset, LevelMap::cast_ref(&m), &fvar_id);
        lean_types::Prod::new(r, m)
    }

    /// `abstractM e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ToExpr.abstractM", boxed)]
    pub fn abstract_m(
        e: Expr,
        offset: &Nat,
        m: lean_obj::Obj,
    ) -> lean_types::Prod<Expr, lean_obj::Obj> {
        let r = abstract_go(LevelMap::cast_ref(&m), offset, &e);
        lean_types::Prod::new(r, m)
    }

    /// `Arg.toExprM arg`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToExpr.0.Lean.Compiler.LCNF.Arg.toExprM", boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed, repr(x0 = u8))]
    pub fn arg_to_expr_m(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        arg: Arg,
        offset: &Nat,
        m: lean_obj::Obj,
    ) -> lean_types::Prod<Expr, lean_obj::Obj> {
        let e = match arg.view() {
            ArgView::Erased => crate::compiler::lcnf::types::erased_expr(),
            ArgView::Fvar { fvar_id } => Expr::fvar(fvar_id.clone()),
            ArgView::Type { expr, .. } => expr.clone(),
        };
        let r = abstract_go(LevelMap::cast_ref(&m), offset, &e);
        lean_types::Prod::new(r, m)
    }
}

/// `FVarIdMap.insert m fvarId level` on Lean's level map.
fn level_insert(m: lean_obj::Obj, f: FVarId, level: Nat) -> lean_obj::Obj {
    use slean_rt::containers::TreeMapExt;
    LevelMap::from_obj(m)
        .insert(
            |a: &FVarId, b: &FVarId| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
            f,
            level,
        )
        .into_obj()
}

/// The Rust `ToExprM` over Lean's offset and level map, logging its insertions.
fn to_expr_m_of(offset: &Nat, m: &lean_obj::Obj) -> ToExprM {
    use lean_obj::Value as _;
    use slean_rt::containers::TreeMapExt;
    let map = LevelMap::cast_ref(m).foldl(HashMap::new(), |mut acc, k, v| {
        acc.insert(FKey(k.clone()), VarLevel::Given(v.clone()));
        acc
    });
    ToExprM {
        base: offset.clone(),
        offset: 0,
        map,
        log: Some(Vec::new()),
    }
}

/// Lean's level map after the Rust `ToExprM`'s insertions, replayed in order.
fn replay(m: lean_obj::Obj, st: ToExprM) -> lean_obj::Obj {
    st.log
        .unwrap_or_default()
        .into_iter()
        .fold(m, |acc, (f, level)| {
            level_insert(acc, f, st.base.add(&Nat::small(level)))
        })
}

/// Port entries of `ToExpr`'s monadic definitions (`ToExprM := ReaderT Nat (StateM LevelMap)`:
/// the offset read, the level map threaded and returned with the result).
pub mod monadic_entries {
    use super::*;
    use lean_obj::Value as _;

    /// `withFVar fvarId k`: `k` one level deeper, `fvarId` at the current offset.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ToExpr.withFVar", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4), red_arg_boxed)]
    pub fn with_fvar(
        fvar_id: FVarId,
        k: lean_obj::Obj,
        offset: &Nat,
        m: lean_obj::Obj,
    ) -> lean_obj::Obj {
        let m = level_insert(m, fvar_id, offset.clone());
        lean_obj::closure::Closure::from_obj(k)
            .into_apply2(offset.add(&Nat::small(1)).into_obj(), m)
    }

    /// `withParams.go params k i`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToExpr.0.Lean.Compiler.LCNF.ToExpr.withParams.go", erased = [1], boxed, red_arg(x2 borrowed, x3, x4, x5, x6), red_arg_boxed, repr(x0 = u8))]
    pub fn with_params_go(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        params: &LArray<Param>,
        k: lean_obj::Obj,
        i: Nat,
        offset: &Nat,
        m: lean_obj::Obj,
    ) -> lean_obj::Obj {
        let mut m = m;
        let mut offset = offset.clone();
        let start = i.to_u64().unwrap_or(u64::MAX) as usize;
        for p in params.iter().skip(start) {
            m = level_insert(m, p.fvar_id().clone(), offset.clone());
            offset = offset.add(&Nat::small(1));
        }
        lean_obj::closure::Closure::from_obj(k).into_apply2(offset.into_obj(), m)
    }

    /// `withParams params k`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ToExpr.withParams", erased = [1], boxed, red_arg(x2 borrowed, x3, x4 borrowed, x5), red_arg_boxed, repr(x0 = u8))]
    pub fn with_params(
        pu: lean_types::lean::compiler::lcnf::basic::Purity,
        params: &LArray<Param>,
        k: lean_obj::Obj,
        offset: &Nat,
        m: lean_obj::Obj,
    ) -> lean_obj::Obj {
        with_params_go(pu, params, k, Nat::small(0), offset, m)
    }

    /// `run x offset levelMap`: the result without the final map.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ToExpr.run", erased = [0], red_arg(x1, x2, x3))]
    pub fn run(x: lean_obj::Obj, offset: Nat, level_map: lean_obj::Obj) -> lean_obj::Obj {
        let r = lean_obj::closure::Closure::from_obj(x).into_apply2(offset.into_obj(), level_map);
        lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(r)
            .fst()
            .clone()
    }

    /// `run' x xs`: `xs` at levels `0, 1, …`, the offset past them.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ToExpr.run'", erased = [0], red_arg(x1, x2))]
    pub fn run_prime(x: lean_obj::Obj, xs: LArray<FVarId>) -> lean_obj::Obj {
        use slean_rt::containers::TreeMapExt;
        let mut m = LevelMap::empty().into_obj();
        let mut size = 0u64;
        for f in xs.iter() {
            m = level_insert(m, f.clone(), Nat::from_u64(size));
            size = LevelMap::cast_ref(&m).size() as u64;
        }
        run(x, Nat::from_u64(xs.len() as u64), m)
    }

    /// `FunDecl.toExprM decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.toExprM", boxed, repr(x0 = u8))]
    pub fn fun_decl_to_expr_m(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        decl: FunDecl,
        offset: &Nat,
        m: lean_obj::Obj,
    ) -> lean_types::Prod<Expr, lean_obj::Obj> {
        let mut st = to_expr_m_of(offset, &m);
        let e = st.fun_decl_to_expr_m(&decl);
        lean_types::Prod::new(e, replay(m, st))
    }

    /// `Code.toExprM code`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.toExprM", boxed, repr(x0 = u8))]
    pub fn code_to_expr_m(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        code: Code,
        offset: &Nat,
        m: lean_obj::Obj,
    ) -> lean_types::Prod<Expr, lean_obj::Obj> {
        let mut st = to_expr_m_of(offset, &m);
        let e = st.code_to_expr_m(&code);
        lean_types::Prod::new(e, replay(m, st))
    }
}
