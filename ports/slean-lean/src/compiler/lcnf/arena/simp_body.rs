//! `simp` itself on the arena (src/Lean/Compiler/LCNF/Simp/Main.lean: `simp`, `inlineApp?`,
//! `simpFunDecl`, `simpCasesOnCtor?`), and the step loop of `Decl.simp` (Simp.lean's `Decl.simp?`
//! and `Decl.simp.go`, with `simpJpCases?` and `reduceJpArity` between the steps).

use super::simp::{ASimp, Config, CtorInfo, Decl, Res, name1};
use super::simp::{FDI_MANY, FDI_ONCE};
use super::simp_main::alt_code;
use super::simp_ops::nat;
use super::{AltN, Arena, ArgN, C, CasesN, CodeN, Kind, Sync, V, Val};
use crate::compiler::lcnf::compiler_m::{rec_depth, throw_error, with_rec_depth};
use crate::compiler::lcnf::simp::{add_trace, cls, tracing};
use crate::core::rt::core_m::CoreOps as _;
use lean_obj::Nat;
use lean_types::lean::compiler::lcnf::basic::Purity;
use lean_types::lean::compiler::lcnf::basic::{
    CodeDeclView, Decl as LDecl, DeclValue, DeclValueView, LitValue,
};
use lean_types::lean::compiler::lcnf::simp::fun_decl_info::{
    FunDeclInfo, FunDeclInfoMap, FunDeclInfoMapApi as _,
};
use lean_types::lean::expr::ExprView;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::key::Key;

impl ASimp {
    /// `simp`, under `withIncRecDepth`.
    pub fn simp(&mut self, m: &mut CompilerM<'_>, c: C) -> Res<C> {
        if self.max_depth != 0 && self.depth == self.max_depth {
            return self.throw_max_rec_depth(m);
        }
        self.depth += 1;
        let r = self.simp_body(m, c);
        self.depth -= 1;
        r
    }

    /// `withIncRecDepth.throwMaxRecDepth`.
    fn throw_max_rec_depth<T>(&self, m: &mut CompilerM<'_>) -> Res<T> {
        let Some((decl_name, stack)) = self.inline_stack.split_last() else {
            let msg = slean_init::lean_globals::init::prelude::MAX_REC_DEPTH_ERROR_MESSAGE
                .get()
                .clone();
            return throw_error(m, msg.as_str());
        };
        let of_const = |n: &lean_types::init::prelude::Name| {
            crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
        };
        let mut fmt = crate::m!(of_const(decl_name), "\n");
        let mut prev = decl_name.clone();
        let mut ellipsis = false;
        for d in stack.iter().rev() {
            if prev.key_eq(d) {
                if !ellipsis {
                    ellipsis = true;
                    fmt = crate::m!(fmt, "...\n");
                }
            } else {
                fmt = crate::m!(fmt, crate::m!(of_const(d), "\n"));
                prev = d.clone();
                ellipsis = false;
            }
        }
        let msg = crate::m!(
            "maximum recursion depth reached in the code generator\nfunction inline stack:\n",
            fmt
        );
        throw_error(m, msg)
    }

    /// The constant folders (`ConstantFold.applyFolders`), on `v`'s declaration: the
    /// object-level folders, the local context brought up to date first (they read the
    /// arguments' `let` values).
    fn apply_folders(&mut self, m: &mut CompilerM<'_>, v: V) -> Res<Option<Vec<Decl>>> {
        let Kind::Let(Val::Const(decl_name, ..)) = &self.a.var(v).kind else {
            return Ok(None);
        };
        let folders = match &self.folders {
            Some(f) => f.clone(),
            None => {
                let f = crate::compiler::lcnf::constant_fold::get_folders(m.inner_mut())?;
                self.folders = Some(f.clone());
                f
            }
        };
        let Some(rust) = crate::compiler::lcnf::constant_fold::folder_kind(decl_name, &folders)
        else {
            return Ok(None);
        };
        let decl = self.a.encode_let_decl(v);
        let depth = self.depth;
        let r = if rust {
            // The Rust folders read the arguments' declarations through the local context's
            // lookups: the arena answers them.
            super::with_active(&mut self.a, || {
                with_rec_depth(m, depth, |m| {
                    crate::compiler::lcnf::constant_fold::apply_folders(m, decl, &folders)
                })
            })
        } else {
            // A folder written in Lean reads the local context itself.
            self.a.sync_lctx(m);
            with_rec_depth(m, depth, |m| {
                crate::compiler::lcnf::constant_fold::apply_folders(m, decl, &folders)
            })
        }?;
        let Some(decls) = r else {
            return Ok(None);
        };
        let fv = self.a.var(v).fvar.clone();
        let mut out = Vec::with_capacity(decls.len());
        for d in decls.iter() {
            match d.view() {
                CodeDeclView::Let { decl } if decl.fvar_id().key_eq(&fv) => {
                    // `v`'s declaration with the folded value (the local context has it).
                    let val = self.a.decode_val(m, decl.value()).expect("a pure value");
                    self.a.dirty[v as usize] = true;
                    let var = self.a.var_mut(v);
                    var.ty = decl.r#type().clone();
                    var.kind = Kind::Let(val);
                    if var.sync == Sync::Stale {
                        var.sync = Sync::Synced;
                    }
                    out.push(Decl::Let(v));
                }
                CodeDeclView::Let { decl } => {
                    let x = self
                        .a
                        .decode_let_decl(m, decl, Sync::Synced, false)
                        .expect("a folder's pure declaration");
                    out.push(Decl::Let(x));
                }
                _ => unreachable!("a constant folder's declaration is a `let`"),
            }
        }
        Ok(Some(out))
    }

    /// `inlineApp?`.
    pub(crate) fn inline_app(&mut self, m: &mut CompilerM<'_>, v: V, k: C) -> Res<Option<C>> {
        let Some(info) = self.inline_candidate(m, v)? else {
            return Ok(None);
        };
        let Kind::Let(value) = self.a.var(v).kind.clone() else {
            unreachable!()
        };
        let recursive = info.recursive;
        self.with_inlining(m, &value, recursive, |this, m| {
            let num_args = info.args.len();
            let arity = info.params.len as usize;
            if num_args < arity {
                let f = this.specialize_partial_app(m, &info)?;
                this.add_fvar_subst(v, f);
                this.mark_simplified();
                let c = this.a.mk_code(CodeN::Fun(f, k));
                return Ok(Some(this.simp(m, c)?));
            }
            let args: Vec<ArgN> = info.args[..arity].to_vec();
            let code = this.beta_reduce(m, info.params, info.value, &args, false)?;
            let k_is_return = matches!(this.a.code(k), CodeN::Return(x) if *x == v);
            if k_is_return && num_args == arity {
                this.mark_simplified();
                return Ok(Some(this.simp(m, code)?));
            }
            let code = this.simp(m, code)?;
            this.mark_simplified();
            let rest = this.a.mk_args(info.args[arity..].iter().cloned());
            let simp_k = |this: &mut ASimp, m: &mut CompilerM<'_>, result: V| -> Res<C> {
                if num_args > arity {
                    let d = this.mk_aux_let_decl(m, Val::Var(result, rest), name1("_x"))?;
                    this.add_fvar_subst(v, d);
                    let c = this.a.mk_code(CodeN::Let(d, k));
                    this.simp(m, c)
                } else {
                    this.add_fvar_subst(v, result);
                    this.simp(m, k)
                }
            };
            if this.one_exit_point_quick(code) {
                return Ok(Some(this.bind(m, code, &mut |this, m, f| {
                    this.mark_used(f);
                    simp_k(this, m, f)
                })?));
            }
            let expected = this.a.infer_app_type_of(m, info.f_type.clone(), &args)?;
            if matches!(
                crate::data::vocab::expr2::head_beta(expected.clone()).view(),
                ExprView::ForallE { .. }
            ) {
                let empty = this.a.mk_plist([]);
                let aux = this.mk_aux_fun_decl(m, empty, code, name1("_f"))?;
                this.fun_decl_eta_expand(m, aux)?;
                let k2 = simp_k(this, m, aux)?;
                return Ok(Some(this.attach_code_decls(&[Decl::Fun(aux)], k2)));
            }
            let jp_param = this.mk_aux_param(m, expected, false);
            let jp_value = simp_k(this, m, jp_param)?;
            let ps = this.a.mk_plist([jp_param]);
            let jp = this.mk_aux_fun_decl(m, ps, jp_value, name1("_jp"))?;
            let code = this.bind(m, code, &mut |this, _, f| {
                let args = this.a.mk_args([ArgN::Var(f)]);
                Ok(this.a.mk_code(CodeN::Jmp(jp, args)))
            })?;
            Ok(Some(this.a.mk_code(CodeN::Jp(jp, code))))
        })
    }

    /// `oneExitPointQuick`.
    fn one_exit_point_quick(&self, c: C) -> bool {
        let mut c = c;
        loop {
            match self.a.code(c) {
                CodeN::Let(_, k) | CodeN::Fun(_, k) => c = *k,
                CodeN::Cases(i) => {
                    let alts = self.a.cases[*i as usize].alts;
                    if alts.len != 1 {
                        return false;
                    }
                    c = alt_code(&self.a.alts[alts.start as usize]);
                }
                CodeN::Return(_) => return true,
                _ => return false,
            }
        }
    }

    /// `simpFunDecl`, in place.
    pub(crate) fn simp_fun_decl(&mut self, m: &mut CompilerM<'_>, v: V) -> Res<()> {
        let ty = self.a.var(v).ty.clone();
        let ty2 = self.norm_expr(&ty);
        let Kind::Fun { params, body } = self.a.var(v).kind else {
            unreachable!()
        };
        self.norm_params(params);
        let body2 = self.simp(m, body)?;
        if !ty2.ptr_eq(&ty) || body2 != body {
            let var = self.a.var_mut(v);
            var.ty = ty2;
            var.kind = Kind::Fun {
                params,
                body: body2,
            };
            self.a.touch(v);
        }
        Ok(())
    }

    /// `simpCasesOnCtor?`.
    pub(crate) fn simp_cases_on_ctor(&mut self, m: &mut CompilerM<'_>, i: u32) -> Res<Option<C>> {
        let cs = self.a.cases[i as usize].clone();
        let Some(discr) = self.norm_fvar(cs.discr) else {
            return Ok(Some(self.mk_return_erased(m)));
        };
        let Some(ctor_info) = self.find_ctor(m, discr) else {
            return Ok(None);
        };
        let ctor_name = match &ctor_info {
            CtorInfo::Ctor { val, .. } => val.to_constant_val().name().clone(),
            CtorInfo::NatVal(n) if n.to_u64() == Some(0) => nat_name("zero"),
            CtorInfo::NatVal(_) => nat_name("succ"),
        };
        let Some(ctor_val) = self.ctor_val(m, &ctor_name) else {
            return Ok(None);
        };
        if !cs.type_name.key_eq(ctor_val.induct()) {
            return Ok(None);
        }
        // `Cases.extractAlt!`, the rest erased.
        let alts: Vec<AltN> = self.a.alts_of(cs.alts).to_vec();
        let idx = alts
            .iter()
            .position(|a| matches!(a, AltN::Alt(c, ..) if c.key_eq(&ctor_name)))
            .or_else(|| alts.iter().position(|a| matches!(a, AltN::Default(_))))
            .expect("Cases.extractAlt!: no alternative");
        for (j, a) in alts.iter().enumerate() {
            if j != idx {
                if let AltN::Alt(_, ps, _) = a {
                    self.a.erase_params(*ps);
                }
                self.a.erase_code(alt_code(a));
            }
        }
        self.mark_simplified();
        match alts[idx].clone() {
            AltN::Default(k) => Ok(Some(self.simp(m, k)?)),
            AltN::Alt(_, ps, k) => match ctor_info {
                CtorInfo::Ctor { val, args } => {
                    let params: Vec<V> = self.a.params_of(ps).to_vec();
                    for (p, field) in params.iter().zip(args.iter().skip(nat(val.num_params()))) {
                        self.add_subst(*p, field.clone());
                    }
                    let k = self.simp(m, k)?;
                    self.a.erase_params(ps);
                    Ok(Some(k))
                }
                CtorInfo::NatVal(n) if n.to_u64() == Some(0) => Ok(Some(self.simp(m, k)?)),
                CtorInfo::NatVal(n) => {
                    let pred = n.sub(&Nat::small(1));
                    let aux =
                        self.mk_aux_let_decl(m, Val::Lit(LitValue::nat(pred)), name1("_x"))?;
                    let p0 = self.a.params_of(ps)[0];
                    self.add_fvar_subst(p0, aux);
                    let k = self.simp(m, k)?;
                    self.a.erase_params(ps);
                    Ok(Some(self.a.mk_code(CodeN::Let(aux, k))))
                }
            },
        }
    }

    fn simp_body(&mut self, m: &mut CompilerM<'_>, c: C) -> Res<C> {
        self.visited += 1;
        if self.visited % 128 == 0 {
            m.inner_mut().check_system("LCNF simp")?;
        }
        match self.a.code(c).clone() {
            CodeN::Let(v, k) => {
                if self.norm_let_decl(v) {
                    self.mark_simplified();
                }
                let Kind::Let(val) = self.a.var(v).kind.clone() else {
                    unreachable!()
                };
                if let Some(val2) = self.simp_value(m, &val)? {
                    self.mark_simplified();
                    self.a.var_mut(v).kind = Kind::Let(val2);
                    self.a.touch(v);
                }
                let erased_ty = crate::compiler::lcnf::types::is_erased(&self.a.var(v).ty);
                if erased_ty && !matches!(self.a.var(v).kind, Kind::Let(Val::Erased)) {
                    self.add_subst(v, ArgN::Erased);
                    self.erase_let(v);
                    return self.simp(m, k);
                }
                if let Some(decls) = self.apply_folders(m, v)? {
                    self.mark_simplified();
                    let k = self.simp(m, k)?;
                    return Ok(self.attach_code_decls(&decls, k));
                }
                if let Some(f) = self.eta_poly_app(m, v)? {
                    let c2 = self.a.mk_code(CodeN::Fun(f, k));
                    return self.simp(m, c2);
                }
                if let Kind::Let(Val::Var(f, args)) = self.a.var(v).kind.clone()
                    && args.is_empty()
                {
                    self.add_fvar_subst(v, f);
                    self.erase_let(v);
                    return self.simp(m, k);
                }
                if let Some(code) = self.inline_app(m, v, k)? {
                    self.erase_let(v);
                    return Ok(code);
                }
                if let Some((decls, f)) = self.inline_proj_inst(m, v)? {
                    self.add_fvar_subst(v, f);
                    self.erase_let(v);
                    let k = self.simp(m, k)?;
                    return Ok(self.attach_code_decls(&decls, k));
                }
                let k2 = self.simp(m, k)?;
                if self.is_used(v) {
                    self.mark_used_let(v);
                    Ok(if k2 == k {
                        c
                    } else {
                        self.a.mk_code(CodeN::Let(v, k2))
                    })
                } else {
                    self.erase_let(v);
                    Ok(k2)
                }
            }
            CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                let is_fun = matches!(self.a.code(c), CodeN::Fun(..));
                let to_be_inlined = self.is_once_or_must_inline(v);
                if to_be_inlined {
                    self.norm_fun_decl(m, v)?;
                } else {
                    if is_fun && self.is_eta_expand_candidate(v) {
                        self.norm_fun_decl(m, v)?;
                        self.fun_decl_eta_expand(m, v)?;
                        self.mark_simplified();
                    }
                    self.simp_fun_decl(m, v)?;
                }
                let k2 = self.simp(m, k)?;
                if self.is_used(v) {
                    if to_be_inlined {
                        self.mark_used_fun(v);
                    }
                    // (`Code.updateFun!`: the node itself while its continuation is)
                    Ok(if k2 == k {
                        c
                    } else {
                        self.a.mk_code(if is_fun {
                            CodeN::Fun(v, k2)
                        } else {
                            CodeN::Jp(v, k2)
                        })
                    })
                } else {
                    self.erase_fun(v);
                    Ok(k2)
                }
            }
            CodeN::Return(x) => match self.norm_fvar(x) {
                Some(w) => {
                    self.mark_used(w);
                    Ok(if w == x {
                        c
                    } else {
                        self.a.mk_code(CodeN::Return(w))
                    })
                }
                None => Ok(self.mk_return_erased(m)),
            },
            CodeN::Unreach(t) => {
                let t2 = self.norm_expr(&t);
                Ok(if t2.ptr_eq(&t) {
                    c
                } else {
                    self.a.mk_code(CodeN::Unreach(t2))
                })
            }
            CodeN::Jmp(j, args0) => match self.norm_fvar(j) {
                Some(w) => {
                    let args = self.norm_args(args0);
                    if let Some(c2) = self.inline_jp(m, w, args)? {
                        return self.simp(m, c2);
                    }
                    self.mark_used(w);
                    self.mark_used_args(args);
                    Ok(if w == j && args == args0 {
                        c
                    } else {
                        self.a.mk_code(CodeN::Jmp(w, args))
                    })
                }
                None => Ok(self.mk_return_erased(m)),
            },
            CodeN::Cases(i) => {
                if let Some(k) = self.simp_cases_on_ctor(m, i)? {
                    return Ok(k);
                }
                let cs = self.a.cases[i as usize].clone();
                let Some(discr) = self.norm_fvar(cs.discr) else {
                    return Ok(self.mk_return_erased(m));
                };
                let result_type = self.norm_expr(&cs.result_type);
                let mut alts = Vec::with_capacity(cs.alts.len as usize);
                for ai in cs.alts.range() {
                    let alt = self.a.alts[ai].clone();
                    alts.push(match alt {
                        AltN::Alt(ctor_name, ps, k) => {
                            let unreach = matches!(self.a.code(k), CodeN::Unreach(_));
                            let mut no_ctors = false;
                            if !unreach {
                                for &p in self.a.params_of(ps).to_vec().iter() {
                                    let ty = self.a.var(p).ty.clone();
                                    let key = super::simp::ExprKey(ty);
                                    let r = match self.no_ctors.get(&key) {
                                        Some(&r) => r,
                                        None => {
                                            let r = crate::compiler::lcnf::types::is_inductive_with_no_ctors(
                                                m.inner_mut(),
                                                &key.0,
                                            );
                                            self.no_ctors.insert(key, r);
                                            r
                                        }
                                    };
                                    if r {
                                        no_ctors = true;
                                        break;
                                    }
                                }
                            }
                            if !unreach && no_ctors {
                                let ty = self.a.infer_code_type(m, k)?;
                                self.a.erase_code(k);
                                self.mark_simplified();
                                let u = self.a.mk_code(CodeN::Unreach(ty));
                                AltN::Alt(ctor_name, ps, u)
                            } else {
                                let saved = self.discr_enter(m, discr, &ctor_name, ps)?;
                                let r = self.simp(m, k);
                                self.discr_exit(saved);
                                AltN::Alt(ctor_name, ps, r?)
                            }
                        }
                        AltN::Default(k) => AltN::Default(self.simp(m, k)?),
                    });
                }
                let alts = self.add_default_alt(alts);
                if alts.len() == 1 {
                    match alts[0].clone() {
                        AltN::Default(k) => return Ok(k),
                        AltN::Alt(_, ps, k) => {
                            if !self.a.params_of(ps).iter().any(|&p| self.is_used(p)) {
                                self.a.erase_params(ps);
                                self.mark_simplified();
                                return Ok(k);
                            }
                        }
                    }
                }
                if alts
                    .iter()
                    .all(|a| matches!(self.a.code(alt_code(a)), CodeN::Unreach(_)))
                {
                    for a in &alts {
                        if let AltN::Alt(_, ps, _) = a {
                            self.a.erase_params(*ps);
                        }
                    }
                    self.mark_simplified();
                    return Ok(self.a.mk_code(CodeN::Unreach(result_type)));
                }
                self.mark_used(discr);
                // (`Code.updateCases!`: the node itself while its parts are)
                let orig = self.a.alts_of(cs.alts);
                if discr == cs.discr
                    && result_type.ptr_eq(&cs.result_type)
                    && alts.len() == orig.len()
                    && alts.iter().zip(orig.iter()).all(|(x, y)| match (x, y) {
                        (AltN::Alt(n1, p1, k1), AltN::Alt(n2, p2, k2)) => {
                            n1.ptr_eq(n2) && p1 == p2 && k1 == k2
                        }
                        (AltN::Default(k1), AltN::Default(k2)) => k1 == k2,
                        _ => false,
                    })
                {
                    return Ok(c);
                }
                let alts = self.a.mk_alts(alts);
                Ok(self.a.mk_cases(CasesN {
                    type_name: cs.type_name,
                    result_type,
                    discr,
                    alts,
                }))
            }
        }
    }

    /// Whether some join point of `c` is a `simpJpCases?` candidate's (`isJpCases?`: parameters,
    /// and a `cases` on one of them after at most `small` `let`s).
    fn has_jp_cases(&self, c: C, small: u64) -> bool {
        let mut c = c;
        loop {
            match self.a.code(c) {
                CodeN::Let(_, k) => c = *k,
                CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    let Kind::Fun { params, body } = self.a.var(*v).kind else {
                        unreachable!()
                    };
                    if matches!(self.a.code(c), CodeN::Jp(..))
                        && !params.is_empty()
                        && self.is_jp_cases(params, body, small)
                    {
                        return true;
                    }
                    if self.has_jp_cases(body, small) {
                        return true;
                    }
                    c = *k;
                }
                CodeN::Cases(i) => {
                    let alts = self.a.cases[*i as usize].alts;
                    return self
                        .a
                        .alts_of(alts)
                        .iter()
                        .any(|a| self.has_jp_cases(alt_code(a), small));
                }
                _ => return false,
            }
        }
    }

    /// `isJpCases?`.
    fn is_jp_cases(&self, params: super::Span, body: C, small: u64) -> bool {
        let mut c = body;
        let mut prefix = 0u64;
        loop {
            if prefix > small {
                return false;
            }
            match self.a.code(c) {
                CodeN::Let(_, k) => {
                    c = *k;
                    prefix += 1;
                }
                CodeN::Cases(i) => {
                    let d = self.a.cases[*i as usize].discr;
                    return self.a.params_of(params).contains(&d);
                }
                _ => return false,
            }
        }
    }

    /// `binderRenaming` applied to `c` (`Code.applyRenaming`): the names of its `let`s, local
    /// functions and alternatives' fields (a local function's own parameters keep theirs).
    fn apply_renaming(&mut self, c: C) {
        if self.binder_renaming.is_empty() {
            return;
        }
        let r = std::mem::take(&mut self.binder_renaming);
        self.rename_code(c, &r);
    }

    fn rename_var(
        &mut self,
        v: V,
        r: &slean_base::hash::table::FxHashMap<V, lean_types::init::prelude::Name>,
    ) {
        if let Some(n) = r.get(&v) {
            self.a.var_mut(v).name = n.clone();
            self.a.touch(v);
        }
    }

    fn rename_code(
        &mut self,
        c: C,
        r: &slean_base::hash::table::FxHashMap<V, lean_types::init::prelude::Name>,
    ) {
        let mut c = c;
        loop {
            match self.a.code(c).clone() {
                CodeN::Let(v, k) => {
                    self.rename_var(v, r);
                    c = k;
                }
                CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    self.rename_var(v, r);
                    let Kind::Fun { body, .. } = self.a.var(v).kind else {
                        unreachable!()
                    };
                    self.rename_code(body, r);
                    c = k;
                }
                CodeN::Cases(i) => {
                    let alts = self.a.cases[i as usize].alts;
                    for ai in alts.range() {
                        match self.a.alts[ai].clone() {
                            AltN::Alt(_, ps, k) => {
                                for p in self.a.params_of(ps).to_vec() {
                                    self.rename_var(p, r);
                                }
                                self.rename_code(k, r);
                            }
                            AltN::Default(k) => self.rename_code(k, r),
                        }
                    }
                    return;
                }
                _ => return,
            }
        }
    }
}

fn nat_name(s: &str) -> lean_types::init::prelude::Name {
    use lean_obj::LString;
    use lean_types::init::prelude::Name;
    Name::str(
        Name::str(Name::anonymous(), LString::new("Nat")),
        LString::new(s),
    )
}

/// `Decl.simp.go` on the arena: `Decl.simp?` steps until one changes nothing (each step's state
/// fresh, the arena kept: decoded once, encoded when the loop ends or `simpJpCases?` needs the
/// code).
pub(crate) fn simp_loop(m: &mut CompilerM<'_>, decl: &LDecl, config: Config) -> Res<LDecl> {
    let DeclValueView::Code { code } = decl.value().view() else {
        return Ok(decl.clone());
    };
    let mut a = Arena::default();
    a.decode_params(decl.to_signature().params(), Sync::Synced, false);
    let c = a
        .decode_code(m, code, Sync::Synced, false)
        .expect("Decl.simp: pure code");
    let mut s = ASimp::new(a, config);
    let mut decl = decl.clone();
    let mut c = c;
    // Whether `c` differs from `decl`'s code (encoded when the loop ends).
    let mut pending = false;
    let small = crate::compiler::lcnf::simp::config_options(m)
        .small_threshold()
        .to_u64()
        .unwrap_or(u64::MAX);
    loop {
        s.reset_step();
        let name = decl.to_signature().name().clone();
        let c_info = cls(&["Compiler", "simp", "inline", "info"]);
        let trace_info = tracing(m, &c_info);
        if trace_info {
            s.fdi_log = Some(Vec::new());
        }
        s.update_fun_decl_info(m, c, false)?;
        if let Some(log) = s.fdi_log.take() {
            // The names are read from the local context.
            s.a.sync_lctx(m);
            use slean_rt::containers::hash_map::HashMapExt;
            let mut map: lean_types::lean_std::data::hash_map::basic::HashMap<
                lean_types::lean::expr::FVarId,
                lean_types::Boxed<FunDeclInfo>,
            > = HashMapExt::empty();
            for (v, i) in log {
                let info = match i {
                    FDI_ONCE => FunDeclInfo::Once,
                    FDI_MANY => FunDeclInfo::Many,
                    _ => FunDeclInfo::MustInline,
                };
                map = map.insert(s.a.var(v).fvar.clone(), lean_types::Boxed::new(info));
            }
            let map = FunDeclInfoMap::mk(map);
            let fmt = crate::compiler::lcnf::simp::fun_decl_info::entries::format(m, &map)?;
            let nested = lean_types::init::data::format::basic::Format::nest(
                lean_obj::Int::from_i64(2),
                fmt,
            );
            let msg = crate::m!(
                name.clone(),
                ":",
                crate::core::rt::message::of_format(nested)
            );
            add_trace(m, &c_info, msg)?;
        }
        let c_step = cls(&["Compiler", "simp", "step"]);
        if tracing(m, &c_step) {
            // The printer names variables from the local context.
            s.a.sync_lctx(m);
            let cur = decl.clone().with_value(DeclValue::code(s.a.encode_code(c)));
            let fmt = crate::compiler::lcnf::pretty_printer::pp_decl(m, Purity::Pure, &cur)?;
            add_trace(m, &c_step, crate::core::rt::message::of_format(fmt))?;
        }
        let (curr, max) = rec_depth(m);
        s.depth = curr;
        s.max_depth = max;
        let c2 = s.simp(m, c)?;
        s.apply_renaming(c2);
        let c_new = cls(&["Compiler", "simp", "step", "new"]);
        let c_stat = cls(&["Compiler", "simp", "stat"]);
        let (trace_new, trace_stat) = (tracing(m, &c_new), tracing(m, &c_stat));
        if trace_new || trace_stat {
            s.a.sync_lctx(m);
            let code = s.a.encode_code(c2);
            if trace_new {
                let fmt = crate::compiler::lcnf::pretty_printer::pp_code(m, Purity::Pure, &code)?;
                let msg = crate::m!(
                    name.clone(),
                    " :=\n",
                    crate::core::rt::message::of_format(fmt)
                );
                add_trace(m, &c_new, msg)?;
            }
            if trace_stat {
                let size = crate::compiler::lcnf::simp::nat(
                    &crate::compiler::lcnf::basic::code_size(Purity::Pure, &code),
                );
                let msg = crate::m!(
                    name.clone(),
                    ", size: ",
                    size,
                    ", # visited: ",
                    s.visited,
                    ", # inline: ",
                    s.inline,
                    ", # inline local: ",
                    s.inline_local
                );
                add_trace(m, &c_stat, msg)?;
            }
        }
        // `simpJpCases?` and `reduceJpArity` on the object code, when a join point could be a
        // candidate (`isJpCases?`): otherwise `simpJpCases?` is `none`.
        if s.has_jp_cases(c2, small) {
            s.a.sync_lctx(m);
            let obj = s.a.encode_code(c2);
            if let Some(code) = crate::compiler::lcnf::simp::jp_cases::simp_jp_cases(m, &obj)? {
                let d = decl.clone().with_value(DeclValue::code(code));
                decl = crate::compiler::lcnf::reduce_jp_arity::decl_reduce_jp_arity(m, d)?;
                pending = false;
                // Decoded afresh: the local context is the object code's.
                let DeclValueView::Code { code } = decl.value().view() else {
                    unreachable!("reduceJpArity keeps the code")
                };
                let mut a = Arena::default();
                a.decode_params(decl.to_signature().params(), Sync::Synced, false);
                c = a
                    .decode_code(m, code, Sync::Synced, false)
                    .expect("pure code");
                s = ASimp::new(a, config);
                continue;
            }
        }
        if s.simplified {
            pending = true;
            c = c2;
            continue;
        }
        break;
    }
    if pending {
        s.a.sync_lctx(m);
        decl = decl.clone().with_value(DeclValue::code(s.a.encode_code(c)));
    } else {
        s.a.sync_lctx(m);
    }
    Ok(decl)
}
