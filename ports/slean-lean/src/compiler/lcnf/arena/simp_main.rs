//! The simplification's helpers on the arena: inline candidates (Simp/InlineCandidate.lean),
//! projections of instances (Simp/InlineProj.lean), `simpValue?` (Simp/SimpValue.lean), default
//! alternatives (Simp/DefaultAlt.lean), and Simp/Main.lean's `specializePartialApp`, `inlineJp?`,
//! `etaPolyApp?` and `withInlining`.

use super::simp::{ASimp, CtorInfo, Decl, FSubst, Inst, Res, name1};
use super::simp_ops::nat;
use super::{AltN, Arena, ArgN, C, CodeN, Kind, Span, Sync, V, Val};
use crate::compiler::lcnf::basic::FKey;
use crate::compiler::lcnf::compiler_m::throw_error;
use crate::compiler::lcnf::simp::{add_trace, cls, has_inline_attr, tracing};
use crate::core::rt::core_m::CoreOps;
use lean_obj::LArray;
use lean_types::List;
use lean_types::lean::compiler::inline_attrs::InlineAttributeKind;
use lean_types::lean::compiler::lcnf::basic::{Decl as LDecl, DeclValueView, Purity};
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::key::Key;

/// Where the projections leave an instance's spine ([`ASimp::proj_spine`]).
pub(super) enum SpineExit {
    /// The projections end at this variable.
    Done(V),
    /// The projections continue at this variable.
    Var(V),
    /// The projections reach a call of another instance (its arguments internalized).
    Call((lean_types::init::prelude::Name, List<Level>, Vec<ArgN>)),
}

/// A binder of skipped code, as `findFunDecl'?` would see its internalized copy.
enum Skipped {
    Fun,
    Opaque,
    Alias(V),
}

/// An occurrence `FunDeclInfoMap.update` would count in skipped code.
enum Occ {
    Arg(V),
    App(Option<V>, Vec<V>),
}

/// What skipping declarations leaves to do: the fresh ids and binder-name indices their
/// internalization would have taken, their binders, and their occurrences.
#[derive(Default)]
struct Skip {
    fresh_ids: u64,
    name_idxs: u64,
    binders: slean_base::hash::table::FxHashMap<V, Skipped>,
    occs: Vec<Occ>,
}

/// What `inlineCandidate?` returns.
pub(crate) struct Candidate {
    pub params: Span,
    pub value: C,
    pub f_type: Expr,
    pub args: Vec<ArgN>,
    pub recursive: bool,
}

impl ASimp {
    // --- InlineCandidate.lean

    /// `decl`'s parameters, code and type at the levels `us`, as a template (once per
    /// declaration and levels).
    fn instantiate(
        &mut self,
        m: &CompilerM<'_>,
        decl: &LDecl,
        code: lean_types::lean::compiler::lcnf::basic::Code,
        us: &List<Level>,
    ) -> Res<(Span, C, Expr)> {
        let addr = lean_obj::Value::as_obj(decl).addr();
        let same = |a: &List<Level>, b: &List<Level>| {
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.key_eq(y))
        };
        if let Some(hit) = self
            .insts
            .get(&addr)
            .and_then(|v| v.iter().find(|i| same(&i.us, us)))
        {
            return Ok((hit.params, hit.value, hit.f_type.clone()));
        }
        use crate::compiler::lcnf::basic_ports::entries as bp;
        let params =
            bp::decl_instantiate_params_level_params(Purity::Pure, decl.clone(), us.clone());
        let value = bp::code_instantiate_value_level_params(
            code,
            decl.to_signature().level_params().clone(),
            us.clone(),
        );
        let f_type = bp::decl_instantiate_type_level_params(Purity::Pure, decl.clone(), us.clone());
        let (ps, c) = self
            .a
            .decode_template(m, &params, &value)
            .map_err(|_| unsupported(m))?;
        self.insts.entry(addr).or_default().push(Inst {
            _decl: decl.clone(),
            us: us.clone(),
            params: ps,
            value: c,
            f_type: f_type.clone(),
        });
        Ok((ps, c, f_type))
    }

    /// `inlineCandidate?`.
    pub(super) fn inline_candidate(
        &mut self,
        m: &mut CompilerM<'_>,
        v: V,
    ) -> Res<Option<Candidate>> {
        let Kind::Let(mut e) = self.a.var(v).kind.clone() else {
            return Ok(None);
        };
        let mut must_inline = false;
        let inline_arg = match &e {
            Val::Const(n, _, args) if n.key_eq(&cls(&["inline"])) && args.len == 2 => {
                match self.a.args_of(*args)[1] {
                    ArgN::Var(x) => Some(x),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(x) = inline_arg {
            must_inline = true;
            if let Some(f) = self.find_fun_decl_follow(x) {
                let empty = self.a.mk_args([]);
                e = Val::Var(f, empty);
            } else if let Some(val) = self.find_let_val(x).cloned() {
                e = val;
                if let Val::Const(n, ..) = &e {
                    if self.ctor_val(m, n).is_some() {
                        let msg = crate::m!(
                            "`inline` applied to constructor '",
                            n.clone(),
                            "' is invalid"
                        );
                        return throw_error(m, msg);
                    } else if crate::compiler::lcnf::phase_ext::get_local_decl_q(m, n)?
                        .get()
                        .is_none()
                    {
                        let msg = crate::m!(
                            "`inline` applied to non-local declaration '",
                            n.clone(),
                            "' is invalid"
                        );
                        return throw_error(m, msg);
                    }
                }
            } else {
                return throw_error(m, "`inline` applied to parameters is invalid");
            }
        }
        match e {
            Val::Const(decl_name, us, args) => {
                if !self.config.inline_defs {
                    return Ok(None);
                }
                let Some(sig) = crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?
                    .get()
                    .cloned()
                else {
                    return Ok(None);
                };
                if sig.fst().get() as u8 != Purity::Pure as u8 {
                    return Ok(None);
                }
                let decl = <LDecl as lean_obj::Value>::cast_ref(sig.snd()).clone();
                let DeclValueView::Code { code } = decl.value().view() else {
                    return Ok(None);
                };
                let code = code.clone();
                let inline_if_reduce = has_inline_attr(&decl, InlineAttributeKind::InlineIfReduce);
                let should_inline = if !inline_if_reduce && decl.recursive() {
                    false
                } else if must_inline {
                    true
                } else {
                    let mut base_veto = false;
                    if crate::compiler::lcnf::compiler_m_ports::entries::in_base_phase(m)? {
                        // v4.33 and v4.34: `instDecidableEqBool` is exempt (a `Decidable` hack).
                        let exempt = name1("instDecidableEqBool");
                        if !decl.to_signature().name().key_eq(&exempt)
                            && crate::meta::instances::exports::is_instance(
                                m.inner_mut(),
                                decl.to_signature().name(),
                            )?
                        {
                            base_veto = true;
                        } else if let lean_types::init::prelude::NameView::Str { str, .. } =
                            decl.to_signature().name().view()
                            && str.as_str() == "_override"
                        {
                            base_veto = true;
                        }
                    }
                    if base_veto {
                        false
                    } else if has_inline_attr(&decl, InlineAttributeKind::AlwaysInline) {
                        true
                    } else if has_inline_attr(&decl, InlineAttributeKind::Inline)
                        || inline_if_reduce
                    {
                        true
                    } else if has_inline_attr(&decl, InlineAttributeKind::Noinline) {
                        false
                    } else {
                        let n = crate::compiler::lcnf::simp::config_options(m)
                            .small_threshold()
                            .clone();
                        crate::compiler::lcnf::basic::size_le(Purity::Pure, &code, &n)
                    }
                };
                if !should_inline {
                    return Ok(None);
                }
                let arity = decl.to_signature().params().len();
                if !must_inline && !self.config.inline_partial && (args.len as usize) < arity {
                    return Ok(None);
                }
                if inline_if_reduce {
                    let Some(param_idx) =
                        crate::compiler::lcnf::basic_ports::entries::decl_is_cases_on_param_q(
                            Purity::Pure,
                            &decl,
                        )
                        .get()
                        .cloned()
                    else {
                        return Ok(None);
                    };
                    let param_idx = nat(&param_idx);
                    if param_idx >= args.len as usize {
                        return Ok(None);
                    }
                    let ArgN::Var(x) = self.a.args_of(args)[param_idx] else {
                        return Ok(None);
                    };
                    let is_ctor = matches!(self.find_let_val(x),
                        Some(Val::Const(n, ..)) if self.ctor_val(m, n).is_some());
                    if !is_ctor {
                        return Ok(None);
                    }
                }
                let (params, value, f_type) = self.instantiate(m, &decl, code, &us)?;
                if let Some(dump) = &mut self.dump {
                    dump.put_in(&decl_name, params, value);
                }
                self.inline += 1;
                Ok(Some(Candidate {
                    params,
                    value,
                    f_type,
                    args: self.a.args_of(args).to_vec(),
                    recursive: decl.recursive(),
                }))
            }
            Val::Var(f, args) => {
                let Some(d) = self.find_fun_decl_follow(f) else {
                    return Ok(None);
                };
                if !must_inline && args.is_empty() {
                    return Ok(None);
                }
                if !must_inline && !self.should_inline_local(m, d) {
                    return Ok(None);
                }
                self.inline_local += 2;
                let Kind::Fun { params, body } = self.a.var(d).kind else {
                    unreachable!()
                };
                Ok(Some(Candidate {
                    params,
                    value: body,
                    f_type: self.a.var(f).ty.clone(),
                    args: self.a.args_of(args).to_vec(),
                    recursive: false,
                }))
            }
            _ => Ok(None),
        }
    }

    // --- InlineProj.lean

    /// `inlineProjInst?`.
    pub(super) fn inline_proj_inst(
        &mut self,
        m: &mut CompilerM<'_>,
        v: V,
    ) -> Res<Option<(Vec<Decl>, V)>> {
        let Kind::Let(Val::Proj(_, i, s)) = self.a.var(v).kind.clone() else {
            return Ok(None);
        };
        let s_type = self.a.var(s).ty.clone();
        if crate::compiler::lcnf::types::is_class_q(m.inner_mut(), &s_type).is_none() {
            return Ok(None);
        }
        let Kind::Let(val) = self.a.var(v).kind.clone() else {
            unreachable!()
        };
        let e_type = self.a.infer_val_type(m, &val)?;
        if crate::compiler::lcnf::types::is_class_q(m.inner_mut(), &e_type).is_some() {
            return Ok(None);
        }
        let mut decls = Vec::new();
        match self.proj_visit(m, s, vec![nat(&i)], &mut decls)? {
            Some(f) => Ok(Some((decls, f))),
            None => {
                for d in &decls {
                    self.erase_code_decl(*d);
                }
                Ok(None)
            }
        }
    }

    /// `inlineProjInst?.visit` (projections: the next one last). A call of an instance is
    /// beta-reduced, but only the declarations the projections reach are internalized
    /// ([`ASimp::proj_spine`]); when its code is not a plain spine, the whole of it is.
    fn proj_visit(
        &mut self,
        m: &mut CompilerM<'_>,
        x: V,
        mut projs: Vec<usize>,
        decls: &mut Vec<Decl>,
    ) -> Res<Option<V>> {
        let mut x = x;
        let mut call: Option<(lean_types::init::prelude::Name, List<Level>, Vec<ArgN>)> = None;
        loop {
            let (decl_name, us, args) = match call.take() {
                Some(c) => c,
                None => {
                    let Some(val) = self.find_let_val(x).cloned() else {
                        return Ok(None);
                    };
                    match val {
                        Val::Proj(_, i, st) => {
                            projs.push(nat(&i));
                            x = st;
                            continue;
                        }
                        Val::Const(n, us, args) => (n, us, self.a.args_of(args).to_vec()),
                        _ => return Ok(None),
                    }
                }
            };
            if let Some(ctor_val) = self.ctor_val(m, &decl_name) {
                let i = projs.pop().expect("inlineProjInst?: a projection");
                let k = nat(ctor_val.num_params()) + i;
                let arg = args.get(k).cloned().unwrap_or(ArgN::Erased);
                let f = match arg {
                    ArgN::Var(f) => f,
                    ArgN::Erased | ArgN::Type(_) => {
                        let n = self.fresh_binder_name(m, name1("_x"));
                        let aux = self.mk_let_decl(
                            m,
                            n,
                            crate::compiler::lcnf::types::erased_expr(),
                            Val::Erased,
                        );
                        decls.push(Decl::Let(aux));
                        aux
                    }
                };
                if projs.is_empty() {
                    return Ok(Some(f));
                }
                x = f;
                continue;
            }
            let Some(sig) = crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?
                .get()
                .cloned()
            else {
                return Ok(None);
            };
            if sig.fst().get() as u8 != Purity::Pure as u8 {
                return Ok(None);
            }
            let decl = <LDecl as lean_obj::Value>::cast_ref(sig.snd()).clone();
            let DeclValueView::Code { code } = decl.value().view() else {
                return Ok(None);
            };
            if decl.recursive() || decl.to_signature().params().len() != args.len() {
                return Ok(None);
            }
            let (params, value, _) = self.instantiate(m, &decl, code.clone(), &us)?;
            if let Some(dump) = &mut self.dump {
                dump.put_in(&decl_name, params, value);
            }
            match self.proj_spine(m, params, value, &args, &mut projs, decls)? {
                Some(SpineExit::Done(f)) => return Ok(Some(f)),
                Some(SpineExit::Var(f)) => {
                    x = f;
                    continue;
                }
                Some(SpineExit::Call(c)) => {
                    call = Some(c);
                    continue;
                }
                None => {}
            }
            let code = self.beta_reduce(m, params, value, &args, true)?;
            // `visitCode`.
            let mut c = code;
            loop {
                match self.a.code(c).clone() {
                    CodeN::Let(d, k) => {
                        decls.push(Decl::Let(d));
                        c = k;
                    }
                    CodeN::Fun(d, k) => {
                        decls.push(Decl::Fun(d));
                        c = k;
                    }
                    CodeN::Return(f) => {
                        x = f;
                        break;
                    }
                    _ => {
                        self.a.erase_code(c);
                        return Ok(None);
                    }
                }
            }
        }
    }

    /// `betaReduce params code args (mustInline := true)`, `visitCode` and the visit of the
    /// variable the code returns, for an instance whose code is a spine of `let`s and `fun`s
    /// ending in `return`, internalizing only the declarations the projections reach: the rest
    /// would be erased unused by `attachCodeDecls`. Everything else is as the full
    /// internalization leaves it: the internalized declarations get the same fresh ids and
    /// binder names (the skipped ones advance the counters as their internalization would), and
    /// `FunDeclInfoMap.update` counts the same occurrences. `None`, before any effect, when the
    /// projections leave the spine in a way the full path must handle.
    fn proj_spine(
        &mut self,
        m: &mut CompilerM<'_>,
        params: Span,
        code: C,
        args: &[ArgN],
        projs: &mut Vec<usize>,
        decls: &mut Vec<Decl>,
    ) -> Res<Option<SpineExit>> {
        let mut spine: Vec<V> = Vec::new();
        let mut c = code;
        let ret = loop {
            match self.a.code(c) {
                CodeN::Let(v, k) | CodeN::Fun(v, k) => {
                    spine.push(*v);
                    c = *k;
                }
                CodeN::Return(x) => break *x,
                _ => return Ok(None),
            }
        };
        let index: slean_base::hash::table::FxHashMap<V, usize> =
            spine.iter().enumerate().map(|(k, &v)| (v, k)).collect();
        let mut subst = super::simp::fsubst();
        for (p, a) in self.a.params_of(params).iter().zip(args.iter()) {
            subst.insert(&self.a.var(*p).fvar, a.clone());
        }
        enum Exit {
            Done(V),
            Var(V),
            Call(usize),
        }
        let erased_ref = |this: &ASimp, s: &FSubst, x: V| {
            matches!(
                s.get(&this.a.var(x).fvar),
                Some(ArgN::Erased | ArgN::Type(_))
            )
        };
        let mut ps = projs.clone();
        let mut cur = ret;
        let exit = loop {
            match index.get(&cur) {
                Some(&k) => {
                    let Kind::Let(val) = &self.a.var(spine[k]).kind else {
                        return Ok(None);
                    };
                    match val {
                        Val::Proj(_, idx, st) => {
                            if erased_ref(self, &subst, *st) {
                                return Ok(None);
                            }
                            ps.push(nat(idx));
                            cur = *st;
                        }
                        Val::Const(n, _, cargs) => {
                            let Some(ctor_val) = self.ctor_val(m, n) else {
                                break Exit::Call(k);
                            };
                            let j = ps.pop().expect("inlineProjInst?: a projection");
                            let arg = self.a.args_of(*cargs).get(nat(ctor_val.num_params()) + j);
                            match arg {
                                Some(ArgN::Var(x)) if !erased_ref(self, &subst, *x) => {
                                    if ps.is_empty() {
                                        break Exit::Done(*x);
                                    }
                                    cur = *x;
                                }
                                _ => return Ok(None),
                            }
                        }
                        _ => return Ok(None),
                    }
                }
                None => match subst.get(&self.a.var(cur).fvar) {
                    Some(ArgN::Var(x)) => break Exit::Var(*x),
                    Some(_) => return Ok(None),
                    None => break Exit::Var(cur),
                },
            }
        };
        // The declarations to internalize: what the exit reaches, closed under dependencies
        // (types included), which only point to earlier declarations.
        let findex: slean_base::hash::table::FxHashMap<FKey, usize> = spine
            .iter()
            .enumerate()
            .map(|(k, &v)| (FKey(self.a.var(v).fvar.clone()), k))
            .collect();
        let mut needed = vec![false; spine.len()];
        let mut work: Vec<V> = Vec::new();
        match &exit {
            Exit::Done(x) => work.push(*x),
            Exit::Call(k) => {
                if let Kind::Let(val) = &self.a.var(spine[*k]).kind {
                    self.val_refs(val, &findex, &spine, &mut work);
                }
            }
            Exit::Var(_) => {}
        }
        for v in work.drain(..) {
            if let Some(&k) = index.get(&v) {
                needed[k] = true;
            }
        }
        for k in (0..spine.len()).rev() {
            if !needed[k] {
                continue;
            }
            let mut refs = Vec::new();
            self.decl_refs(spine[k], &findex, &spine, &mut refs);
            for v in refs {
                if let Some(&j) = index.get(&v) {
                    needed[j] = true;
                }
            }
        }
        let mut skip = Skip::default();
        let mut out: Vec<Decl> = Vec::new();
        for (k, &v) in spine.iter().enumerate() {
            let is_fun = matches!(self.a.var(v).kind, Kind::Fun { .. });
            if needed[k] {
                self.take_skipped(m, &mut skip);
                out.push(if is_fun {
                    Decl::Fun(self.int_fun(m, &mut subst, v)?)
                } else {
                    Decl::Let(self.int_let(m, &mut subst, v))
                });
            } else if is_fun {
                self.skip_fun(&subst, v, &mut skip);
            } else {
                self.skip_let(&subst, v, &mut skip);
            }
        }
        self.take_skipped(m, &mut skip);
        let exit = match exit {
            Exit::Done(x) => SpineExit::Done(match subst.get(&self.a.var(x).fvar) {
                Some(ArgN::Var(f)) => *f,
                _ => x,
            }),
            Exit::Var(x) => SpineExit::Var(x),
            Exit::Call(k) => {
                let Kind::Let(Val::Const(n, us, cargs)) = self.a.var(spine[k]).kind.clone() else {
                    unreachable!("a call is a constant application")
                };
                let cargs = self.int_args(&subst, cargs);
                SpineExit::Call((n, us, self.a.args_of(cargs).to_vec()))
            }
        };
        // `FunDeclInfoMap.update code (mustInline := true)`: the internalized declarations, then
        // the skipped ones' occurrences.
        let mut chain = self
            .a
            .mk_code(CodeN::Unreach(crate::compiler::lcnf::types::erased_expr()));
        for d in out.iter().rev() {
            chain = self.a.mk_code(match d {
                Decl::Let(v) => CodeN::Let(*v, chain),
                Decl::Fun(v) => CodeN::Fun(*v, chain),
            });
        }
        self.update_fun_decl_info(m, chain, true)?;
        for occ in std::mem::take(&mut skip.occs) {
            match occ {
                Occ::Arg(t) => {
                    if let Some(fd) = self.find_fun_decl_follow(t) {
                        self.add_fun_ho_occ_pub(fd);
                    }
                }
                Occ::App(head, ts) => {
                    let found = match head {
                        None => true,
                        Some(h) => match self.find_fun_decl_follow(h) {
                            Some(fd) => {
                                self.add_fun_occ_pub(fd);
                                true
                            }
                            None => false,
                        },
                    };
                    if found {
                        for t in ts {
                            if let Some(fd) = self.find_fun_decl_follow(t) {
                                self.add_fun_ho_occ_pub(fd);
                            }
                        }
                    }
                }
            }
        }
        decls.extend(out);
        *projs = ps;
        Ok(Some(exit))
    }

    /// The spine declarations an expression refers to.
    fn expr_refs(
        &self,
        e: &Expr,
        findex: &slean_base::hash::table::FxHashMap<FKey, usize>,
        spine: &[V],
        out: &mut Vec<V>,
    ) {
        use lean_types::lean::expr::ExprView;
        if !e.has_fvar() {
            return;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => {
                if let Some(&k) = findex.get(&FKey(fvar_id.clone())) {
                    out.push(spine[k]);
                }
            }
            ExprView::App { r#fn, arg } => {
                self.expr_refs(r#fn, findex, spine, out);
                self.expr_refs(arg, findex, spine, out);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                self.expr_refs(binder_type, findex, spine, out);
                self.expr_refs(body, findex, spine, out);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                self.expr_refs(r#type, findex, spine, out);
                self.expr_refs(value, findex, spine, out);
                self.expr_refs(body, findex, spine, out);
            }
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                self.expr_refs(expr, findex, spine, out)
            }
            _ => {}
        }
    }

    fn arg_refs(
        &self,
        a: &ArgN,
        findex: &slean_base::hash::table::FxHashMap<FKey, usize>,
        spine: &[V],
        out: &mut Vec<V>,
    ) {
        match a {
            ArgN::Var(x) => out.push(*x),
            ArgN::Type(e) => self.expr_refs(e, findex, spine, out),
            ArgN::Erased => {}
        }
    }

    fn val_refs(
        &self,
        val: &Val,
        findex: &slean_base::hash::table::FxHashMap<FKey, usize>,
        spine: &[V],
        out: &mut Vec<V>,
    ) {
        match val {
            Val::Erased | Val::Lit(_) => {}
            Val::Proj(_, _, s) => out.push(*s),
            Val::Const(_, _, args) => {
                for a in self.a.args_of(*args) {
                    self.arg_refs(a, findex, spine, out);
                }
            }
            Val::Var(f, args) => {
                out.push(*f);
                for a in self.a.args_of(*args) {
                    self.arg_refs(a, findex, spine, out);
                }
            }
        }
    }

    /// The spine declarations `v`'s declaration refers to (types included).
    fn decl_refs(
        &self,
        v: V,
        findex: &slean_base::hash::table::FxHashMap<FKey, usize>,
        spine: &[V],
        out: &mut Vec<V>,
    ) {
        let var = self.a.var(v);
        self.expr_refs(&var.ty, findex, spine, out);
        match &var.kind {
            Kind::Let(val) => self.val_refs(val, findex, spine, out),
            Kind::Param { .. } => {}
            Kind::Fun { params, body } => {
                for &p in self.a.params_of(*params) {
                    self.expr_refs(&self.a.var(p).ty, findex, spine, out);
                }
                self.code_refs(*body, findex, spine, out);
            }
        }
    }

    fn code_refs(
        &self,
        c: C,
        findex: &slean_base::hash::table::FxHashMap<FKey, usize>,
        spine: &[V],
        out: &mut Vec<V>,
    ) {
        let mut c = c;
        loop {
            match self.a.code(c) {
                CodeN::Let(v, k) | CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    self.decl_refs(*v, findex, spine, out);
                    c = *k;
                }
                CodeN::Return(x) => return out.push(*x),
                CodeN::Jmp(j, args) => {
                    out.push(*j);
                    for a in self.a.args_of(*args) {
                        self.arg_refs(a, findex, spine, out);
                    }
                    return;
                }
                CodeN::Unreach(t) => return self.expr_refs(t, findex, spine, out),
                CodeN::Cases(i) => {
                    let cs = &self.a.cases[*i as usize];
                    out.push(cs.discr);
                    self.expr_refs(&cs.result_type, findex, spine, out);
                    for alt in self.a.alts_of(cs.alts) {
                        if let AltN::Alt(_, ps, _) = alt {
                            for &p in self.a.params_of(*ps) {
                                self.expr_refs(&self.a.var(p).ty, findex, spine, out);
                            }
                        }
                        self.code_refs(alt_code(alt), findex, spine, out);
                    }
                    return;
                }
            }
        }
    }

    // --- skipped internalization (Internalize.lean's counts without building anything)

    fn take_skipped(&mut self, m: &mut CompilerM<'_>, skip: &mut Skip) {
        crate::compiler::lcnf::compiler_m::advance_fresh_fvar_ids(m, skip.fresh_ids);
        crate::compiler::lcnf::compiler_m::advance_next_idx(m, skip.name_idxs);
        skip.fresh_ids = 0;
        skip.name_idxs = 0;
    }

    fn skip_erased_ref(&self, s: &FSubst, x: V) -> bool {
        matches!(
            s.get(&self.a.var(x).fvar),
            Some(ArgN::Erased | ArgN::Type(_))
        )
    }

    /// Where `findFunDecl'?` lands for `x` (a variable of skipped code, before substitution).
    fn skip_target(&self, s: &FSubst, skip: &Skip, x: V) -> Option<V> {
        let mut x = x;
        loop {
            match skip.binders.get(&x) {
                Some(Skipped::Fun) => return None,
                Some(Skipped::Opaque) => return None,
                Some(Skipped::Alias(y)) => {
                    x = *y;
                    continue;
                }
                None => {}
            }
            return match s.get(&self.a.var(x).fvar) {
                Some(ArgN::Var(t)) => Some(*t),
                Some(_) => None,
                None => Some(x),
            };
        }
    }

    /// Whether `x`'s target is a skipped local function (found, but never counted).
    fn skip_is_fun(&self, s: &FSubst, skip: &Skip, x: V) -> bool {
        let mut x = x;
        loop {
            match skip.binders.get(&x) {
                Some(Skipped::Fun) => return true,
                Some(Skipped::Alias(y)) => x = *y,
                _ => return false,
            }
            if s.contains_key(&self.a.var(x).fvar) {
                return false;
            }
        }
    }

    fn skip_arg_targets(&self, s: &FSubst, skip: &Skip, args: Span) -> Vec<V> {
        self.a
            .args_of(args)
            .iter()
            .filter_map(|a| match a {
                ArgN::Var(x) => self.skip_target(s, skip, *x),
                _ => None,
            })
            .collect()
    }

    fn skip_name(&self, n: &lean_types::init::prelude::Name, skip: &mut Skip) {
        if matches!(n.view(), lean_types::init::prelude::NameView::Num { .. }) {
            skip.name_idxs += 1;
        }
    }

    fn skip_param(&self, p: V, skip: &mut Skip) {
        self.skip_name(&self.a.var(p).name, skip);
        skip.fresh_ids += 1;
        skip.binders.insert(p, Skipped::Opaque);
    }

    fn skip_let(&self, s: &FSubst, v: V, skip: &mut Skip) {
        let var = self.a.var(v);
        self.skip_name(&var.name, skip);
        let Kind::Let(val) = &var.kind else {
            unreachable!()
        };
        match val {
            Val::Const(_, _, args) => {
                for t in self.skip_arg_targets(s, skip, *args) {
                    skip.occs.push(Occ::Arg(t));
                }
            }
            Val::Var(f, args) => {
                if self.skip_is_fun(s, skip, *f) {
                    let ts = self.skip_arg_targets(s, skip, *args);
                    skip.occs.push(Occ::App(None, ts));
                } else if let Some(t) = self.skip_target(s, skip, *f) {
                    let ts = self.skip_arg_targets(s, skip, *args);
                    skip.occs.push(Occ::App(Some(t), ts));
                }
            }
            _ => {}
        }
        skip.fresh_ids += 1;
        let kind = match val {
            Val::Var(f, args) if args.is_empty() && !self.skip_erased_ref(s, *f) => {
                Skipped::Alias(*f)
            }
            _ => Skipped::Opaque,
        };
        skip.binders.insert(v, kind);
    }

    fn skip_fun(&self, s: &FSubst, v: V, skip: &mut Skip) {
        let var = self.a.var(v);
        self.skip_name(&var.name, skip);
        let Kind::Fun { params, body } = var.kind else {
            unreachable!()
        };
        for &p in self.a.params_of(params) {
            self.skip_param(p, skip);
        }
        self.skip_code(s, body, skip);
        skip.fresh_ids += 1;
        skip.binders.insert(v, Skipped::Fun);
    }

    fn skip_return_erased(skip: &mut Skip) {
        skip.name_idxs += 1;
        skip.fresh_ids += 1;
    }

    fn skip_code(&self, s: &FSubst, c: C, skip: &mut Skip) {
        let mut c = c;
        loop {
            match self.a.code(c) {
                CodeN::Let(v, k) => {
                    self.skip_let(s, *v, skip);
                    c = *k;
                }
                CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    self.skip_fun(s, *v, skip);
                    c = *k;
                }
                CodeN::Return(x) => {
                    if self.skip_erased_ref(s, *x) {
                        Self::skip_return_erased(skip);
                    }
                    return;
                }
                CodeN::Jmp(j, args) => {
                    if self.skip_erased_ref(s, *j) {
                        Self::skip_return_erased(skip);
                    } else {
                        let head = if self.skip_is_fun(s, skip, *j) {
                            None
                        } else {
                            self.skip_target(s, skip, *j)
                        };
                        let ts = self.skip_arg_targets(s, skip, *args);
                        skip.occs.push(Occ::App(head, ts));
                    }
                    return;
                }
                CodeN::Unreach(_) => return,
                CodeN::Cases(i) => {
                    let cs = &self.a.cases[*i as usize];
                    if self.skip_erased_ref(s, cs.discr) {
                        Self::skip_return_erased(skip);
                        return;
                    }
                    for alt in self.a.alts_of(cs.alts) {
                        if let AltN::Alt(_, ps, _) = alt {
                            for &p in self.a.params_of(*ps) {
                                self.skip_param(p, skip);
                            }
                        }
                        self.skip_code(s, alt_code(alt), skip);
                    }
                    return;
                }
            }
        }
    }

    // --- SimpValue.lean

    /// `simpValue?`.
    pub(super) fn simp_value(&mut self, m: &mut CompilerM<'_>, val: &Val) -> Res<Option<Val>> {
        if let Val::Proj(_, i, s) = val
            && let Some(CtorInfo::Ctor { val: cv, args }) = self.find_ctor(m, *s)
        {
            let arg = args
                .get(nat(cv.num_params()) + nat(i))
                .cloned()
                .unwrap_or(ArgN::Erased);
            self.did("constructor-field");
            return Ok(Some(match arg {
                ArgN::Var(f) => {
                    let empty = self.a.mk_args([]);
                    Val::Var(f, empty)
                }
                _ => Val::Erased,
            }));
        }
        if let Val::Var(g, args) = val
            && let Some(gv) = self.find_let_val(*g).cloned()
        {
            match gv {
                Val::Var(f, args2) if !args.is_empty() => {
                    let all: Vec<ArgN> = self
                        .a
                        .args_of(args2)
                        .iter()
                        .chain(self.a.args_of(*args).iter())
                        .cloned()
                        .collect();
                    let all = self.a.mk_args(all);
                    self.did("applied-twice");
                    return Ok(Some(Val::Var(f, all)));
                }
                Val::Const(n, us, args2) if !args.is_empty() => {
                    let all: Vec<ArgN> = self
                        .a
                        .args_of(args2)
                        .iter()
                        .chain(self.a.args_of(*args).iter())
                        .cloned()
                        .collect();
                    let all = self.a.mk_args(all);
                    self.did("applied-twice");
                    return Ok(Some(Val::Const(n, us, all)));
                }
                Val::Erased => return Ok(Some(Val::Erased)),
                _ => {}
            }
        }
        if let Val::Const(n, _, _) = val
            && self.may_hold(n)
            && self.ctor_val(m, n).is_some()
            && let Some(f) = self.simp_ctor_discr_core(m, val)?
        {
            self.did("constructor-again");
            let empty = self.a.mk_args([]);
            return Ok(Some(Val::Var(f, empty)));
        }
        if self.config.implemented_by
            && let Val::Const(n, us, args) = val
            && let Some(new) =
                crate::compiler_ir::compiler::implemented_by_attr::get_implemented_by_q(
                    m.inner().env(),
                    n.clone(),
                )
                .get()
        {
            crate::compiler::lcnf::names_here::implements(m, n, new)?;
            self.did("implemented-by");
            if let Some(dump) = &mut self.dump {
                dump.implemented_by(n, new);
            }
            return Ok(Some(Val::Const(new.clone(), us.clone(), *args)));
        }
        Ok(None)
    }

    // --- DefaultAlt.lean

    /// `getMaxOccs`: the first alternative whose code the most alternatives have, and how many.
    fn max_occs(&self, alts: &[AltN]) -> (usize, usize) {
        let occs = |i: usize| {
            let code = alt_code(&alts[i]);
            let later = alts[i + 1..].iter();
            1 + later
                .filter(|a| self.a.alpha_eqv(alt_code(a), code))
                .count()
        };
        let (mut at, mut max) = (0, occs(0));
        for i in 1..alts.len() {
            let n = occs(i);
            if n > max {
                (at, max) = (i, n);
            }
        }
        (at, max)
    }

    /// `addDefaultAlt`.
    pub(super) fn add_default_alt(&mut self, alts: Vec<AltN>) -> Vec<AltN> {
        if alts.len() <= 1 || alts.iter().any(|a| matches!(a, AltN::Default(_))) {
            return alts;
        }
        let (at, occs) = self.max_occs(&alts);
        if occs == 1 {
            return alts;
        }
        self.did("equal-alternatives");
        self.mark_simplified();
        let max = alt_code(&alts[at]);
        let mut rest = Vec::new();
        let mut first = true;
        for alt in alts {
            if !self.a.alpha_eqv(alt_code(&alt), max) {
                rest.push(alt);
                continue;
            }
            if let AltN::Alt(_, ps, k) = alt {
                self.a.erase_params(ps);
                if !first {
                    self.a.erase_code(k);
                }
                first = false;
            }
        }
        rest.push(AltN::Default(max));
        rest
    }

    // --- Main.lean

    /// `specializePartialApp`.
    pub(crate) fn specialize_partial_app(
        &mut self,
        m: &mut CompilerM<'_>,
        info: &Candidate,
    ) -> Res<V> {
        let mut s = super::simp::fsubst();
        let params: Vec<V> = self.a.params_of(info.params).to_vec();
        for (p, a) in params.iter().zip(info.args.iter()) {
            s.insert(&self.a.var(*p).fvar, a.clone());
        }
        let mut params_new = Vec::new();
        for &p in params.iter().skip(info.args.len()) {
            let ty0 = self.a.var(p).ty.clone();
            let ty = super::simp::norm_expr_with(
                &ty0,
                &|f| s.get(f).map(|a| self.a.lean_arg_expr(a)),
                true,
            );
            let np = self.mk_aux_param(m, ty, false);
            s.insert(&self.a.var(p).fvar.clone(), ArgN::Var(np));
            params_new.push(np);
        }
        let code = self.int_code(m, &mut s, info.value)?;
        self.update_fun_decl_info(m, code, false)?;
        let ps = self.a.mk_plist(params_new);
        self.mk_aux_fun_decl(m, ps, code, name1("_f"))
    }

    /// `inlineJp?`.
    pub(crate) fn inline_jp(&mut self, m: &mut CompilerM<'_>, j: V, args: Span) -> Res<Option<C>> {
        if !self.live(j) {
            return Ok(None);
        }
        let Kind::Fun { params, body } = self.a.var(j).kind else {
            return Ok(None);
        };
        if !self.should_inline_local(m, j) {
            return Ok(None);
        }
        self.did("put-in-jp");
        self.mark_simplified();
        let args: Vec<ArgN> = self.a.args_of(args).to_vec();
        Ok(Some(self.beta_reduce(m, params, body, &args, false)?))
    }

    /// `etaPolyApp?`.
    pub(crate) fn eta_poly_app(&mut self, m: &mut CompilerM<'_>, v: V) -> Res<Option<V>> {
        if !self.config.eta_poly {
            return Ok(None);
        }
        let Kind::Let(Val::Const(decl_name, us, args)) = self.a.var(v).kind.clone() else {
            return Ok(None);
        };
        let env = m.inner().env();
        let Some(info) = crate::env::environment::find_q(env.clone(), decl_name.clone(), false)
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        let info_type = crate::data::vocab::declaration::ci_type(&info);
        if !crate::compiler::lcnf::basic_ports::entries::has_local_inst(m.inner_mut(), info_type)? {
            return Ok(None);
        }
        if crate::env::reducibility_attrs::is_instance_reducible_core(env, decl_name.clone()) {
            return Ok(None);
        }
        let Some(sig) = crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        if sig.fst().get() as u8 != Purity::Pure as u8 {
            return Ok(None);
        }
        let decl = <LDecl as lean_obj::Value>::cast_ref(sig.snd()).clone();
        if decl.to_signature().params().len() <= args.len as usize {
            return Ok(None);
        }
        let ty = self.a.var(v).ty.clone();
        let params = self.mk_new_params(m, &ty);
        let all: Vec<ArgN> = self
            .a
            .args_of(args)
            .iter()
            .cloned()
            .chain(params.iter().map(|&p| ArgN::Var(p)))
            .collect();
        let all = self.a.mk_args(all);
        let aux = self.mk_aux_let_decl(m, Val::Const(decl_name, us, all), name1("_x"))?;
        let r = self.a.mk_code(CodeN::Return(aux));
        let body = self.a.mk_code(CodeN::Let(aux, r));
        let ps = self.a.mk_plist(params);
        let f = self.mk_aux_fun_decl(m, ps, body, name1("_f"))?;
        self.add_fvar_subst(v, f);
        self.erase_let(v);
        Ok(Some(f))
    }

    /// `withInlining`.
    pub(super) fn with_inlining<R>(
        &mut self,
        m: &mut CompilerM<'_>,
        value: &Val,
        recursive: bool,
        x: impl FnOnce(&mut Self, &mut CompilerM<'_>) -> Res<R>,
    ) -> Res<R> {
        let Val::Const(decl_name, ..) = value else {
            return x(self, m);
        };
        let c = cls(&["Compiler", "simp", "inline"]);
        if tracing(m, &c) {
            let msg =
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false);
            add_trace(m, &c, crate::m!(msg))?;
        }
        let key = decl_name.clone();
        let num_occs = self.inline_stack_occs.get(&key).copied().unwrap_or(0) + 1;
        let inline_if_reduce =
            match crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?.get() {
                Some(sig) => has_inline_attr(
                    <LDecl as lean_obj::Value>::cast_ref(sig.snd()),
                    InlineAttributeKind::InlineIfReduce,
                ),
                None => false,
            };
        let max = nat(crate::compiler::lcnf::simp::config_options(m).max_rec_inline_if_reduce());
        if recursive && inline_if_reduce && num_occs > max {
            let msg = crate::m!(
                "function `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` has been recursively inlined more than #",
                max,
                ", consider removing the attribute `[inline_if_reduce]` from this declaration or increasing the limit using `set_option compiler.maxRecInlineIfReduce <num>`"
            );
            return throw_error(m, msg);
        }
        self.inline_stack.push(decl_name.clone());
        let saved = self.inline_stack_occs.insert(key.clone(), num_occs);
        let r = x(self, m);
        self.inline_stack.pop();
        match saved {
            Some(v) => self.inline_stack_occs.insert(key, v),
            None => self.inline_stack_occs.remove(&key),
        };
        r
    }
}

/// An alternative's code.
pub(super) fn alt_code(a: &AltN) -> C {
    match a {
        AltN::Alt(_, _, k) | AltN::Default(k) => *k,
    }
}

/// The error a decoding failure becomes (impure code where pure code was expected).
fn unsupported(_m: &CompilerM<'_>) -> lean_types::lean::exception::Exception {
    panic!("arena simp: impure code in a pure declaration")
}

impl Arena {
    /// An inlined declaration's parameters and code as a template: copied, never synced.
    pub fn decode_template(
        &mut self,
        m: &CompilerM<'_>,
        params: &LArray<lean_types::lean::compiler::lcnf::basic::Param>,
        code: &lean_types::lean::compiler::lcnf::basic::Code,
    ) -> Result<(Span, C), super::Unsupported> {
        // The template's own ids are resolved by a scoped index (the fresh variables' included):
        // the same declaration may be instantiated at other levels, and its ids may look like the
        // live variables' (`_uniq.<n>` both).
        let saved = std::mem::take(&mut self.index);
        let fresh = std::mem::take(&mut self.fresh);
        let ps = self.decode_params(params, Sync::Absent, true);
        let c = self.decode_code(m, code, Sync::Absent, true);
        self.index = saved;
        self.fresh = fresh;
        Ok((ps, c?))
    }
}
