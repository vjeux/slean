//! The simplifier's middle layer on the arena: occurrence counts (`FunDeclInfoMap`,
//! Simp/FunDeclInfo.lean), used variables (Simp/Used.lean), internalization (`Code.internalize`,
//! Internalize.lean), `Code.bind` (Bind.lean), eta-expansion, `DiscrM` (Simp/DiscrM.lean).

use super::simp::{
    ASimp, CtorInfo, CtorKey, Decl, ExprKey, FDI_MANY, FDI_MUST, FDI_ONCE, FSubst, JpSet, LeanArg,
    Res, name1, norm_expr_with, refresh_binder_name,
};
use super::{AltN, ArgN, C, CasesN, CodeN, Kind, Span, Sync, V, Val, Var};
use crate::compiler::lcnf::compiler_m::mk_fresh_fvar_id;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::key::Key;

impl ASimp {
    // --- FunDeclInfo.lean

    pub fn fdi_get(&self, v: V) -> u8 {
        self.fdi.get(v as usize).copied().unwrap_or(0)
    }

    pub fn fdi_set(&mut self, v: V, i: u8) {
        if let Some(log) = &mut self.fdi_log {
            log.push((v, i));
        }
        let k = v as usize;
        if self.fdi.len() <= k {
            self.fdi.resize(k + 1, 0);
        }
        self.fdi[k] = i;
    }

    /// `FunDeclInfoMap.add`.
    pub(super) fn add_fun_occ_pub(&mut self, f: V) {
        self.add_fun_occ(f)
    }

    pub(super) fn add_fun_ho_occ_pub(&mut self, f: V) {
        self.add_fun_ho_occ(f)
    }

    fn add_fun_occ(&mut self, f: V) {
        match self.fdi_get(f) {
            FDI_ONCE => self.fdi_set(f, FDI_MANY),
            0 => self.fdi_set(f, FDI_ONCE),
            _ => {}
        }
    }

    /// `FunDeclInfoMap.addHo`.
    fn add_fun_ho_occ(&mut self, f: V) {
        if matches!(self.fdi_get(f), FDI_ONCE | 0) {
            self.fdi_set(f, FDI_MANY);
        }
    }

    /// `findFunDecl'?`: through `let`s of a variable with no arguments.
    pub fn find_fun_decl_follow(&self, v: V) -> Option<V> {
        let mut v = v;
        loop {
            if !self.live(v) {
                return None;
            }
            match &self.a.var(v).kind {
                Kind::Fun { .. } => return Some(v),
                Kind::Let(Val::Var(g, args)) if args.is_empty() => v = *g,
                _ => return None,
            }
        }
    }

    /// `findLetDecl?`'s value.
    pub fn find_let_val(&self, v: V) -> Option<&Val> {
        if !self.live(v) {
            return None;
        }
        match &self.a.var(v).kind {
            Kind::Let(val) => Some(val),
            _ => None,
        }
    }

    fn add_arg_occ(&mut self, a: &ArgN) {
        if let ArgN::Var(x) = a
            && let Some(f) = self.find_fun_decl_follow(*x)
        {
            self.add_fun_ho_occ(f);
        }
    }

    /// `FunDeclInfoMap.update`.
    pub fn update_fun_decl_info(
        &mut self,
        m: &mut CompilerM<'_>,
        c: C,
        must_inline: bool,
    ) -> Res<()> {
        let mut c = c;
        loop {
            match self.a.code(c).clone() {
                CodeN::Let(v, k) => {
                    match self.a.var(v).kind.clone() {
                        Kind::Let(Val::Const(_, _, args)) => {
                            for a in self.a.args_of(args).to_vec() {
                                self.add_arg_occ(&a);
                            }
                        }
                        Kind::Let(Val::Var(f, args)) => {
                            if let Some(fd) = self.find_fun_decl_follow(f) {
                                self.add_fun_occ(fd);
                                for a in self.a.args_of(args).to_vec() {
                                    self.add_arg_occ(&a);
                                }
                            }
                        }
                        _ => {}
                    }
                    c = k;
                }
                CodeN::Fun(v, k) => {
                    if must_inline {
                        self.fdi_set(v, FDI_MUST);
                    }
                    let Kind::Fun { body, .. } = self.a.var(v).kind else {
                        unreachable!()
                    };
                    self.update_fun_decl_info(m, body, must_inline)?;
                    c = k;
                }
                CodeN::Jp(v, k) => {
                    let Kind::Fun { body, .. } = self.a.var(v).kind else {
                        unreachable!()
                    };
                    self.update_fun_decl_info(m, body, must_inline)?;
                    c = k;
                }
                CodeN::Cases(i) => {
                    let alts = self.a.cases[i as usize].alts;
                    for ai in alts.range() {
                        let k = match self.a.alts[ai] {
                            AltN::Alt(_, _, k) | AltN::Default(k) => k,
                        };
                        self.update_fun_decl_info(m, k, must_inline)?;
                    }
                    return Ok(());
                }
                CodeN::Jmp(j, args) => {
                    // `getFunDecl`: an unknown join point is an error.
                    if !self.live(j) || !matches!(self.a.var(j).kind, Kind::Fun { .. }) {
                        let f = self.a.var(j).fvar.clone();
                        let msg = crate::m!("unknown local function ", f.name().clone());
                        return crate::compiler::lcnf::compiler_m::throw_error(m, msg);
                    }
                    self.add_fun_occ(j);
                    for a in self.a.args_of(args).to_vec() {
                        self.add_arg_occ(&a);
                    }
                    return Ok(());
                }
                _ => return Ok(()),
            }
        }
    }

    pub fn is_once_or_must_inline(&self, v: V) -> bool {
        matches!(self.fdi_get(v), FDI_ONCE | FDI_MUST)
    }

    /// `Code.sizeLe c n`.
    pub fn size_le(&self, c: C, n: u64) -> bool {
        let mut count = 0u64;
        self.size_le_go(c, &mut count, n).is_ok()
    }

    fn size_le_go(&self, c: C, count: &mut u64, limit: u64) -> Result<(), ()> {
        let inc = |count: &mut u64| {
            *count += 1;
            if *count <= limit { Ok(()) } else { Err(()) }
        };
        let mut c = c;
        loop {
            match self.a.code(c) {
                CodeN::Let(_, k) => {
                    inc(count)?;
                    c = *k;
                }
                CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    inc(count)?;
                    let Kind::Fun { body, .. } = self.a.var(*v).kind else {
                        unreachable!()
                    };
                    self.size_le_go(body, count, limit)?;
                    c = *k;
                }
                CodeN::Cases(i) => {
                    inc(count)?;
                    for alt in self.a.alts_of(self.a.cases[*i as usize].alts) {
                        let (AltN::Alt(_, _, k) | AltN::Default(k)) = alt;
                        self.size_le_go(*k, count, limit)?;
                    }
                    return Ok(());
                }
                CodeN::Jmp(..) => return inc(count),
                CodeN::Return(_) | CodeN::Unreach(_) => return Ok(()),
            }
        }
    }

    /// `isSmall`.
    pub fn is_small(&self, m: &CompilerM<'_>, c: C) -> bool {
        let n = crate::compiler::lcnf::simp::config_options(m)
            .small_threshold()
            .clone();
        self.size_le(c, n.to_u64().unwrap_or(u64::MAX))
    }

    /// `shouldInlineLocal`.
    pub fn should_inline_local(&self, m: &CompilerM<'_>, v: V) -> bool {
        let Kind::Fun { body, .. } = self.a.var(v).kind else {
            return false;
        };
        self.is_once_or_must_inline(v) || self.is_small(m, body)
    }

    // --- Used.lean

    pub fn mark_used(&mut self, v: V) {
        let i = v as usize;
        if self.used.len() <= i {
            self.used.resize(i + 1, false);
        }
        self.used[i] = true;
    }

    pub fn is_used(&self, v: V) -> bool {
        self.used.get(v as usize).copied().unwrap_or(false)
    }

    pub fn mark_used_args(&mut self, s: Span) {
        for i in s.range() {
            if let ArgN::Var(x) = self.a.args[i] {
                self.mark_used(x);
            }
        }
    }

    pub fn mark_used_let(&mut self, v: V) {
        match self.a.var(v).kind.clone() {
            Kind::Let(Val::Proj(_, _, s)) => self.mark_used(s),
            Kind::Let(Val::Const(_, _, args)) => self.mark_used_args(args),
            Kind::Let(Val::Var(f, args)) => {
                self.mark_used(f);
                self.mark_used_args(args);
            }
            _ => {}
        }
    }

    pub fn mark_used_code(&mut self, c: C) {
        let mut c = c;
        loop {
            match self.a.code(c).clone() {
                CodeN::Let(v, k) => {
                    self.mark_used_let(v);
                    c = k;
                }
                CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    self.mark_used_fun(v);
                    c = k;
                }
                CodeN::Return(x) => return self.mark_used(x),
                CodeN::Jmp(j, args) => {
                    self.mark_used(j);
                    self.mark_used_args(args);
                    return;
                }
                CodeN::Cases(i) => {
                    let cs = self.a.cases[i as usize].clone();
                    self.mark_used(cs.discr);
                    for ai in cs.alts.range() {
                        let (AltN::Alt(_, _, k) | AltN::Default(k)) = self.a.alts[ai];
                        self.mark_used_code(k);
                    }
                    return;
                }
                CodeN::Unreach(_) => return,
            }
        }
    }

    pub fn mark_used_fun(&mut self, v: V) {
        if let Kind::Fun { body, .. } = self.a.var(v).kind {
            self.mark_used_code(body);
        }
    }

    /// `Simp.attachCodeDecls`.
    pub fn attach_code_decls(&mut self, decls: &[Decl], code: C) -> C {
        let mut code = code;
        for &d in decls.iter().rev() {
            let v = d.var();
            if self.is_used(v) {
                code = match d {
                    Decl::Let(v) => {
                        self.mark_used_let(v);
                        self.a.mk_code(CodeN::Let(v, code))
                    }
                    Decl::Fun(v) => {
                        self.mark_used_fun(v);
                        self.a.mk_code(CodeN::Fun(v, code))
                    }
                };
            } else {
                self.erase_code_decl(d);
            }
        }
        code
    }

    // --- Internalize.lean (`run'`: its substitution is the caller's, extended)

    /// `internalizeExpr.go`.
    fn int_expr(&self, s: &FSubst, e: &Expr) -> Expr {
        if !e.has_fvar() {
            return e.clone();
        }
        norm_expr_with(
            e,
            &|f: &FVarId| {
                let a = s.get(&f)?;
                Some(match a {
                    // In LCNF, types cannot depend on let-bound variables.
                    ArgN::Var(w) => {
                        let var = self.a.var(*w);
                        if matches!(var.kind, Kind::Param { .. }) && self.live(*w) {
                            LeanArg::Fvar(var.fvar.clone())
                        } else {
                            LeanArg::Type(crate::compiler::lcnf::types::any_expr())
                        }
                    }
                    ArgN::Erased => LeanArg::Erased,
                    ArgN::Type(t) => LeanArg::Type(t.clone()),
                })
            },
            true,
        )
    }

    fn int_arg(&self, s: &FSubst, a: &ArgN) -> ArgN {
        match a {
            ArgN::Var(x) => match s.get(&self.a.var(*x).fvar) {
                Some(n) => n.clone(),
                None => a.clone(),
            },
            ArgN::Type(e) => ArgN::Type(self.int_expr(s, e)),
            ArgN::Erased => ArgN::Erased,
        }
    }

    pub(super) fn int_args(&mut self, s: &FSubst, args: Span) -> Span {
        if args.is_empty() {
            return args;
        }
        let v: Vec<ArgN> = self
            .a
            .args_of(args)
            .iter()
            .map(|a| self.int_arg(s, a))
            .collect();
        self.a.mk_args(v)
    }

    /// `normFVar` (translator): one lookup.
    fn int_fvar(&self, s: &FSubst, x: V) -> Option<V> {
        match s.get(&self.a.var(x).fvar) {
            Some(ArgN::Var(w)) => Some(*w),
            Some(_) => None,
            None => Some(x),
        }
    }

    fn int_new_fvar(&mut self, m: &mut CompilerM<'_>, s: &mut FSubst, old: &FVarId) -> FVarId {
        let fresh = mk_fresh_fvar_id(m);
        // The arena variable comes right after; the substitution names it.
        s.insert(&old, ArgN::Var(self.a.vars.len() as V));
        fresh
    }

    /// Notes, if the step is being written down, that the next variable is a copy of `of`.
    fn copied(&mut self, of: V) {
        let next = self.a.vars.len() as V;
        if let Some(dump) = &mut self.dump {
            dump.copied(next, of);
        }
    }

    /// Notes `what`, if the step is being written down.
    pub(super) fn did(&mut self, what: &'static str) {
        if let Some(dump) = &mut self.dump {
            dump.did(what);
        }
    }

    pub(super) fn int_param(&mut self, m: &mut CompilerM<'_>, s: &mut FSubst, p: V) -> V {
        let var = self.a.var(p).clone();
        let name = refresh_binder_name(m, &var.name);
        let ty = self.int_expr(s, &var.ty);
        let fvar = self.int_new_fvar(m, s, &var.fvar);
        self.copied(p);
        self.a.add_fresh_var(Var {
            fvar,
            name,
            ty,
            kind: var.kind,
            sync: Sync::Absent,
            erased: false,
            template: false,
        })
    }

    fn int_params(&mut self, m: &mut CompilerM<'_>, s: &mut FSubst, ps: Span) -> Span {
        if ps.is_empty() {
            return ps;
        }
        let olds: Vec<V> = self.a.params_of(ps).to_vec();
        let news: Vec<V> = olds.into_iter().map(|p| self.int_param(m, s, p)).collect();
        self.a.mk_plist(news)
    }

    fn int_val(&mut self, s: &FSubst, val: &Val) -> Val {
        match val {
            Val::Erased | Val::Lit(_) => val.clone(),
            Val::Proj(t, i, x) => match self.int_fvar(s, *x) {
                Some(w) => Val::Proj(t.clone(), i.clone(), w),
                None => Val::Erased,
            },
            Val::Const(n, us, args) => Val::Const(n.clone(), us.clone(), self.int_args(s, *args)),
            Val::Var(f, args) => match self.int_fvar(s, *f) {
                Some(w) => Val::Var(w, self.int_args(s, *args)),
                None => Val::Erased,
            },
        }
    }

    pub(super) fn int_let(&mut self, m: &mut CompilerM<'_>, s: &mut FSubst, v: V) -> V {
        let var = self.a.var(v).clone();
        let name = refresh_binder_name(m, &var.name);
        let ty = self.int_expr(s, &var.ty);
        let Kind::Let(val) = &var.kind else {
            unreachable!()
        };
        let val = self.int_val(s, val);
        let fvar = self.int_new_fvar(m, s, &var.fvar);
        self.copied(v);
        self.a.add_fresh_var(Var {
            fvar,
            name,
            ty,
            kind: Kind::Let(val),
            sync: Sync::Absent,
            erased: false,
            template: false,
        })
    }

    pub(super) fn int_fun(&mut self, m: &mut CompilerM<'_>, s: &mut FSubst, v: V) -> Res<V> {
        let var = self.a.var(v).clone();
        let ty = self.int_expr(s, &var.ty);
        let name = refresh_binder_name(m, &var.name);
        let Kind::Fun { params, body } = var.kind else {
            unreachable!()
        };
        let params = self.int_params(m, s, params);
        let body = self.int_code(m, s, body)?;
        let fvar = self.int_new_fvar(m, s, &var.fvar);
        self.copied(v);
        Ok(self.a.add_fresh_var(Var {
            fvar,
            name,
            ty,
            kind: Kind::Fun { params, body },
            sync: Sync::Absent,
            erased: false,
            template: false,
        }))
    }

    /// `Code.internalize` under `s` (extended with each binder's fresh variable).
    pub fn int_code(&mut self, m: &mut CompilerM<'_>, s: &mut FSubst, c: C) -> Res<C> {
        enum F {
            Let(V),
            Fun(V),
            Jp(V),
        }
        let mut frames = Vec::new();
        let mut c = c;
        let mut k = loop {
            match self.a.code(c).clone() {
                CodeN::Let(v, k) => {
                    frames.push(F::Let(self.int_let(m, s, v)));
                    c = k;
                }
                CodeN::Fun(v, k) => {
                    frames.push(F::Fun(self.int_fun(m, s, v)?));
                    c = k;
                }
                CodeN::Jp(v, k) => {
                    frames.push(F::Jp(self.int_fun(m, s, v)?));
                    c = k;
                }
                CodeN::Return(x) => match self.int_fvar(s, x) {
                    Some(w) => break self.a.mk_code(CodeN::Return(w)),
                    None => break self.mk_return_erased(m),
                },
                CodeN::Jmp(j, args) => match self.int_fvar(s, j) {
                    Some(w) => {
                        let args = self.int_args(s, args);
                        break self.a.mk_code(CodeN::Jmp(w, args));
                    }
                    None => break self.mk_return_erased(m),
                },
                CodeN::Unreach(t) => {
                    let t = self.int_expr(s, &t);
                    break self.a.mk_code(CodeN::Unreach(t));
                }
                CodeN::Cases(i) => {
                    let cs = self.a.cases[i as usize].clone();
                    match self.int_fvar(s, cs.discr) {
                        Some(discr) => {
                            let result_type = self.int_expr(s, &cs.result_type);
                            let mut alts = Vec::with_capacity(cs.alts.len as usize);
                            for ai in cs.alts.range() {
                                alts.push(match self.a.alts[ai].clone() {
                                    AltN::Alt(n, ps, k) => {
                                        let ps = self.int_params(m, s, ps);
                                        AltN::Alt(n, ps, self.int_code(m, s, k)?)
                                    }
                                    AltN::Default(k) => AltN::Default(self.int_code(m, s, k)?),
                                });
                            }
                            let alts = self.a.mk_alts(alts);
                            break self.a.mk_cases(CasesN {
                                type_name: cs.type_name,
                                result_type,
                                discr,
                                alts,
                            });
                        }
                        None => break self.mk_return_erased(m),
                    }
                }
            }
        };
        while let Some(f) = frames.pop() {
            k = self.a.mk_code(match f {
                F::Let(v) => CodeN::Let(v, k),
                F::Fun(v) => CodeN::Fun(v, k),
                F::Jp(v) => CodeN::Jp(v, k),
            });
        }
        Ok(k)
    }

    /// `betaReduce params code args mustInline`.
    pub fn beta_reduce(
        &mut self,
        m: &mut CompilerM<'_>,
        params: Span,
        code: C,
        args: &[ArgN],
        must_inline: bool,
    ) -> Res<C> {
        let mut s = super::simp::fsubst();
        for (p, a) in self.a.params_of(params).iter().zip(args.iter()) {
            s.insert(&self.a.var(*p).fvar, a.clone());
        }
        let code = self.int_code(m, &mut s, code)?;
        self.update_fun_decl_info(m, code, must_inline)?;
        Ok(code)
    }

    // --- Bind.lean

    /// `Code.bind c f`.
    pub fn bind(
        &mut self,
        m: &mut CompilerM<'_>,
        c: C,
        f: &mut dyn FnMut(&mut ASimp, &mut CompilerM<'_>, V) -> Res<C>,
    ) -> Res<C> {
        let mut jps = JpSet::default();
        self.bind_go(m, c, f, &mut jps)
    }

    fn bind_go(
        &mut self,
        m: &mut CompilerM<'_>,
        c: C,
        f: &mut dyn FnMut(&mut ASimp, &mut CompilerM<'_>, V) -> Res<C>,
        jps: &mut JpSet,
    ) -> Res<C> {
        match self.a.code(c).clone() {
            CodeN::Let(v, k) => {
                let k = self.bind_go(m, k, f, jps)?;
                Ok(self.a.mk_code(CodeN::Let(v, k)))
            }
            CodeN::Fun(v, k) => {
                let k = self.bind_go(m, k, f, jps)?;
                Ok(self.a.mk_code(CodeN::Fun(v, k)))
            }
            CodeN::Jp(v, k) => {
                let Kind::Fun { params, body } = self.a.var(v).kind else {
                    unreachable!()
                };
                let value = self.bind_go(m, body, f, jps)?;
                let ps: Vec<V> = self.a.params_of(params).to_vec();
                let ty = self.a.infer_param_type(m, &ps, value)?;
                {
                    let var = self.a.var_mut(v);
                    var.ty = ty;
                    var.kind = Kind::Fun {
                        params,
                        body: value,
                    };
                }
                self.a.touch(v);
                let added = jps.insert(v);
                let k = self.bind_go(m, k, f, jps);
                if added {
                    jps.remove(&v);
                }
                Ok(self.a.mk_code(CodeN::Jp(v, k?)))
            }
            CodeN::Cases(i) => {
                let cs = self.a.cases[i as usize].clone();
                let mut alts = Vec::with_capacity(cs.alts.len as usize);
                let mut codes = Vec::with_capacity(cs.alts.len as usize);
                for ai in cs.alts.range() {
                    let alt = self.a.alts[ai].clone();
                    let (AltN::Alt(_, _, k) | AltN::Default(k)) = alt;
                    let k = self.bind_go(m, k, f, jps)?;
                    codes.push(k);
                    alts.push(match alt {
                        AltN::Alt(n, ps, _) => AltN::Alt(n, ps, k),
                        AltN::Default(_) => AltN::Default(k),
                    });
                }
                let result_type = self.a.mk_cases_result_type(m, &codes)?;
                let alts = self.a.mk_alts(alts);
                Ok(self.a.mk_cases(CasesN {
                    type_name: cs.type_name,
                    result_type,
                    discr: cs.discr,
                    alts,
                }))
            }
            CodeN::Return(x) => f(self, m, x),
            CodeN::Jmp(j, _) => {
                if !jps.contains(&j) {
                    return crate::compiler::lcnf::compiler_m::throw_error(
                        m,
                        "`Code.bind` failed, it contains an out-of-scope join point",
                    );
                }
                Ok(c)
            }
            CodeN::Unreach(t) => {
                let aux = self.mk_aux_param(m, t, false);
                let k = f(self, m, aux)?;
                let type_new = self.a.infer_code_type(m, k)?;
                self.a.erase_code(k);
                self.a.erase_var(aux);
                Ok(self.a.mk_code(CodeN::Unreach(type_new)))
            }
        }
    }

    /// `mkNewParams type`.
    pub fn mk_new_params(&mut self, m: &mut CompilerM<'_>, ty: &Expr) -> Vec<V> {
        let mut ty = ty.clone();
        let mut xs: Vec<Expr> = Vec::new();
        let mut ps = Vec::new();
        loop {
            if let ExprView::ForallE {
                binder_type, body, ..
            } = ty.view()
            {
                let d = slean_leanobj::instantiate::instantiate_rev(
                    binder_type,
                    &LArray::from_vec(xs.clone()),
                );
                let borrowed =
                    crate::compiler_ir::compiler::borrowed_annotation::is_marked_borrowed(&d);
                let p = self.mk_aux_param(m, d, borrowed);
                xs.push(Expr::fvar(self.a.var(p).fvar.clone()));
                ps.push(p);
                let b = body.clone();
                ty = b;
                continue;
            }
            let t = slean_leanobj::instantiate::instantiate_rev(&ty, &LArray::from_vec(xs.clone()));
            let t2 = crate::data::vocab::expr2::head_beta(t.clone());
            if !t2.key_eq(&t) {
                ty = t2;
                xs.clear();
                continue;
            }
            return ps;
        }
    }

    /// `isEtaExpandCandidateCore type params`.
    pub fn is_eta_expand_candidate(&self, v: V) -> bool {
        let var = self.a.var(v);
        let Kind::Fun { params, .. } = var.kind else {
            return false;
        };
        let arity = crate::compiler::lcnf::types::get_arrow_arity(&var.ty);
        arity
            .to_u64()
            .is_none_or(|a| a as usize > params.len as usize)
    }

    /// `FunDecl.etaExpand`, in place.
    pub fn fun_decl_eta_expand(&mut self, m: &mut CompilerM<'_>, v: V) -> Res<()> {
        if !self.is_eta_expand_candidate(v) {
            return Ok(());
        }
        let var = self.a.var(v).clone();
        let Kind::Fun { params, body } = var.kind else {
            unreachable!()
        };
        let xs0: Vec<Expr> = self
            .a
            .params_of(params)
            .iter()
            .map(|&p| Expr::fvar(self.a.var(p).fvar.clone()))
            .collect();
        let value_type =
            crate::compiler::lcnf::types::instantiate_forall(m.inner_mut(), &var.ty, &xs0)?;
        let ps_new = self.mk_new_params(m, &value_type);
        let all: Vec<V> = self
            .a
            .params_of(params)
            .iter()
            .copied()
            .chain(ps_new.iter().copied())
            .collect();
        let params2 = self.a.mk_plist(all);
        let xs = self.a.mk_args(ps_new.iter().map(|&p| ArgN::Var(p)));
        let body2 = self.bind(m, body, &mut |s, m, x| {
            let aux = s.mk_aux_let_decl(m, Val::Var(x, xs), name1("_x"))?;
            let r = s.a.mk_code(CodeN::Return(aux));
            Ok(s.a.mk_code(CodeN::Let(aux, r)))
        })?;
        self.a.var_mut(v).kind = Kind::Fun {
            params: params2,
            body: body2,
        };
        self.a.touch(v);
        Ok(())
    }

    // --- DiscrM.lean

    /// `findCtor?`: a variable bound to a constant's application is a constructor only if that
    /// constant is one, whatever the current alternative says of it (Lean v4.36.0 asks the
    /// alternative first).
    pub fn find_ctor(&self, m: &CompilerM<'_>, v: V) -> Option<CtorInfo> {
        match self.find_let_val(v) {
            Some(Val::Lit(l)) => {
                if let lean_types::lean::compiler::lcnf::basic::LitValueView::Nat { val } = l.view()
                {
                    return Some(CtorInfo::NatVal(val.clone()));
                }
            }
            Some(Val::Const(n, _, args)) => {
                let val = self.ctor_val(m, n)?;
                return Some(CtorInfo::Ctor {
                    val,
                    args: self.a.args_of(*args).to_vec(),
                });
            }
            _ => {}
        }
        self.discr.discr_ctor_map.get(&v).cloned()
    }

    /// `withDiscrCtor`'s `updateCtx`: what to restore.
    #[allow(clippy::type_complexity)]
    pub fn discr_enter(
        &mut self,
        m: &mut CompilerM<'_>,
        discr: V,
        ctor_name: &Name,
        fields: Span,
    ) -> Res<(V, Option<CtorInfo>, Option<CtorKey>, Option<V>)> {
        let Some(ctor_val) = self.ctor_val(m, ctor_name) else {
            let msg = crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(ctor_name.clone(), false),
                "` is not a constructor"
            );
            return crate::compiler::lcnf::compiler_m::throw_error(m, msg);
        };
        let field_args: Vec<ArgN> = self
            .a
            .params_of(fields)
            .iter()
            .map(|&p| ArgN::Var(p))
            .collect();
        let discr_type = self.a.var(discr).ty.clone();
        let key = (ExprKey(discr_type), ctor_val.induct().clone());
        let ind = match self.ind_info.get(&key) {
            Some(r) => r.clone(),
            None => {
                let r = crate::compiler::lcnf::simp::get_ind_info(
                    m.inner_mut(),
                    &key.0.0,
                    ctor_val.induct(),
                )?
                .map(|(us, params)| {
                    let params: Vec<ArgN> = params
                        .iter()
                        .map(|p| match p.view() {
                            lean_types::lean::compiler::lcnf::basic::ArgView::Fvar { fvar_id } => {
                                match self.a.lookup(fvar_id) {
                                    Some(x) => ArgN::Var(x),
                                    None => ArgN::Type(Expr::fvar(fvar_id.clone())),
                                }
                            }
                            lean_types::lean::compiler::lcnf::basic::ArgView::Type { expr } => {
                                ArgN::Type(expr.clone())
                            }
                            _ => ArgN::Erased,
                        })
                        .collect();
                    (us, params)
                });
                self.ind_info.insert(key, r.clone());
                r
            }
        };
        Ok(match ind {
            Some((us, params)) => {
                let mut ctor_args: Vec<ArgN> = Vec::with_capacity(params.len() + field_args.len());
                ctor_args.extend(params);
                ctor_args.extend(field_args);
                let head = ctor_val.to_constant_val().name().clone();
                let ekey = CtorKey::of_args(&self.a, &head, &us, &ctor_args);
                let info = CtorInfo::Ctor {
                    val: ctor_val.clone(),
                    args: ctor_args,
                };
                let saved_info = self.discr.discr_ctor_map.insert(discr, info);
                let saved_discr = self.discr.ctor_discr_map.insert(ekey.clone(), discr);
                if saved_discr.is_none() {
                    *self.discr.ctor_heads.entry(head.clone()).or_insert(0) += 1;
                }
                (discr, saved_info, Some(ekey), saved_discr)
            }
            None => {
                let np = crate::compiler::lcnf::simp::nat(ctor_val.num_params());
                let args: Vec<ArgN> = std::iter::repeat_n(ArgN::Erased, np)
                    .chain(field_args)
                    .collect();
                let saved_info = self.discr.discr_ctor_map.insert(
                    discr,
                    CtorInfo::Ctor {
                        val: ctor_val.clone(),
                        args,
                    },
                );
                (discr, saved_info, None, None)
            }
        })
    }

    pub fn discr_exit(&mut self, s: (V, Option<CtorInfo>, Option<CtorKey>, Option<V>)) {
        let (d, saved_info, ekey, saved_discr) = s;
        match saved_info {
            Some(v) => self.discr.discr_ctor_map.insert(d, v),
            None => self.discr.discr_ctor_map.remove(&d),
        };
        if let Some(ekey) = ekey {
            let head = ekey.head().clone();
            match saved_discr {
                Some(v) => {
                    self.discr.ctor_discr_map.insert(ekey, v);
                }
                None => {
                    self.discr.ctor_discr_map.remove(&ekey);
                    let k = head;
                    if let Some(n) = self.discr.ctor_heads.get_mut(&k) {
                        *n -= 1;
                        if *n == 0 {
                            self.discr.ctor_heads.remove(&k);
                        }
                    }
                }
            }
        }
    }

    /// `simpCtorDiscrCore? e` for the constructor application `val` (`e` its `toExpr`): the
    /// discriminant known to be `e`, if its type is `e`'s.
    pub fn simp_ctor_discr_core(&mut self, m: &mut CompilerM<'_>, val: &Val) -> Res<Option<V>> {
        let Val::Const(n, us, args) = val else {
            return Ok(None);
        };
        let key = CtorKey::of_args(&self.a, n, us, self.a.args_of(*args));
        let Some(&discr) = self.discr.ctor_discr_map.get(&key) else {
            return Ok(None);
        };
        let discr_type = self.a.var(discr).ty.clone();
        let e_type = self.a.infer_val_type(m, val)?;
        if !crate::compiler::lcnf::infer_type::eqv_types(&discr_type, &e_type) {
            return Ok(None);
        }
        Ok(Some(discr))
    }

    /// Whether some key of the constructor map applies `c`.
    pub fn may_hold(&self, c: &Name) -> bool {
        !self.discr.ctor_heads.is_empty() && self.discr.ctor_heads.contains_key(c)
    }
}

/// `Nat` to `usize` (saturating).
pub(super) fn nat(n: &Nat) -> usize {
    crate::compiler::lcnf::simp::nat(n)
}
