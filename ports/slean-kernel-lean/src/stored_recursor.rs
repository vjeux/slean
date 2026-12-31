//! The recursor construction of Lean v4.37.0's kernel (`kernel/inductive.cpp`: `add_inductive_fn`'s
//! `check_inductive_types` parameters, `mk_rec_infos`, `mk_rec_rules`, `declare_recursors`, and
//! `kernel/expr.cpp`'s `infer_implicit`) on Lean objects, for an inductive block without nested
//! occurrences.
//!
//! slean-kernel checks the block and builds its recursors on its arena; their terms, encoded back,
//! are structurally Lean's but maximally shared, and that sharing is observable: v4.37's
//! `Meta.Cache.inferType` is a `BudgetedCache` whose candidate check (`Expr.equalBudgeted`, budget
//! 64) finishes or not depending on pointer sharing, and a miss mints fresh names (spec 036 FR5).
//! `cases` on a declaration's own inductive family builds its goals from `T.rec` (through
//! `T.casesOn`), so the recursors are built here the way Lean's kernel builds them: the same
//! locals, `instantiate`s and `mk_pi`/`mk_lambda`s, in the same order; but what all of a block's
//! recursors and rules bind first is made once ([`Outer`]). Where the kernel's `whnf`
//! would reduce a type (an unfolded definition, a beta or `let` redex, metadata), this declines
//! and the checker's terms are used.

use crate::environment::Environment;
use crate::local_ctx::{Abstract, LocalCtx, LocalDecl, NameGenerator};
use lean_obj::{LString, Value as _};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfoView, DeclarationView as LDeclView};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::prelude::*;

lean_obj::import! {
    /// `Expr.consumeTypeAnnotations` (`lean_expr_consume_type_annotations`).
    fn consume_type_annotations(e: Expr) -> Expr = "lean_expr_consume_type_annotations";
    /// `Name.appendAfter` (`lean_name_append_after`).
    fn name_append_after(n: Name, s: LString) -> Name = "lean_name_append_after";
    /// `Name.appendIndexAfter` (`lean_name_append_index_after`).
    fn name_append_index_after(n: Name, i: lean_obj::Nat) -> Name = "lean_name_append_index_after";
}

/// A recursor as Lean's kernel stores it: its name, type, and its rules' right-hand sides.
pub(crate) struct StoredRecursor {
    pub(crate) name: Name,
    pub(crate) ty: Expr,
    pub(crate) rhs: Vec<Expr>,
}

/// A constructor's type as `elim_nested_inductive_fn` rebuilds it (src/kernel/inductive.cpp): its
/// `nparams` parameters made fresh locals one at a time (`get_params`: `instantiate(binding_body(
/// type), param)`), no nested occurrence replaced (`replace_all_nested` gives the term itself), then
/// `lctx.mk_pi(As, type)`; `None` when the type has fewer parameters (the check refuses it).
pub(crate) fn stored_ctor_type(ty: &Expr, nparams: usize) -> Option<Expr> {
    let mut lctx = LocalCtx::new();
    let mut ngen = NameGenerator::new(&Name::str(Name::anonymous(), LString::new("_nested_fresh")));
    let mut params: Vec<Expr> = Vec::with_capacity(nparams);
    let mut t = ty.clone();
    for _ in 0..nparams {
        let ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = t.view()
        else {
            return None;
        };
        let p = lctx.mk_local_decl(&mut ngen, binder_name, binder_type, binder_info);
        let b = slean_leanobj::instantiate::instantiate1(body, &p);
        params.push(p);
        t = b;
    }
    Some(lctx.mk_pi(&params, &t, false))
}

/// `rec_info`.
struct RecInfo {
    c: Expr,
    minors: Vec<Expr>,
    indices: Vec<Expr>,
    major: Expr,
}

/// What all recursors of a block and all their rules bind first: its parameters, its motives and its minor premises.
///
/// Lean's kernel makes the types of these binders anew for each of them: with `n` constructors, those of `n` minor premises for each of `n` rules. Here they're
/// made once. Each term by itself has the objects that Lean's has, and shares them as Lean's does; two of them have one object where Lean's have two. That one always
/// has a variable which a binder of its own term binds, so nobody meets it in both terms who doesn't compare these as a whole, and no two of them are equal.
struct Outer<'a> {
    /// Outermost first, each type over the binders before it.
    binders: Vec<(Name, Expr, BinderInfo)>,
    minors: (Abstract<'a>, usize),
    motives: (Abstract<'a>, usize),
    params: Abstract<'a>,
}

impl<'a> Outer<'a> {
    /// (A minor premise's type has no other's variable, nor a motive's another motive's.)
    fn new(
        lctx: &LocalCtx,
        params: &'a [Expr],
        cs: &'a [Expr],
        minors: &'a [Expr],
    ) -> Option<Self> {
        let mut outer = Outer {
            binders: Vec::with_capacity(params.len() + cs.len() + minors.len()),
            minors: (Abstract::new(minors), minors.len()),
            motives: (Abstract::new(cs), cs.len()),
            params: Abstract::new(params),
        };
        for (i, x) in params.iter().enumerate() {
            let d = lctx.find_fvar(x)?;
            let ty = Abstract::new(&params[..i]).part(d.get_type().clone(), 0);
            outer.binder(&d, ty);
        }
        for (i, x) in cs.iter().enumerate() {
            let d = lctx.find_fvar(x)?;
            let ty = outer.params.part(d.get_type().clone(), i);
            outer.binder(&d, ty);
        }
        for (i, x) in minors.iter().enumerate() {
            let d = lctx.find_fvar(x)?;
            let ty = outer.motives.0.part(d.get_type().clone(), i);
            let ty = outer.params.part(ty, cs.len() + i);
            outer.binder(&d, ty);
        }
        Some(outer)
    }

    fn binder(&mut self, d: &LocalDecl, ty: Expr) {
        let name = d.get_user_name().clone();
        self.binders.push((name, ty, d.get_info()));
    }

    /// `mk_lambda(params, mk_lambda(Cs, mk_lambda(minors, e)))`, or the same with `mk_pi`, whichever `mk` makes.
    fn bind(&mut self, e: Expr, mk: fn(Name, Expr, Expr, BinderInfo) -> Expr) -> Expr {
        let e = self.minors.0.part(e, 0);
        let e = self.motives.0.part(e, self.minors.1);
        let e = self.params.part(e, self.minors.1 + self.motives.1);
        let binders = self.binders.iter().rev();
        binders.fold(e, |e, (n, ty, bi)| mk(n.clone(), ty.clone(), e, *bi))
    }
}

struct Builder<'a> {
    env: &'a Environment,
    lctx: LocalCtx,
    ngen: NameGenerator,
    nparams: usize,
    /// `(name, type, constructors (name, type))`.
    types: Vec<(Name, Expr, Vec<(Name, Expr)>)>,
    levels: List<Level>,
    params: Vec<Expr>,
    ind_cnsts: Vec<Expr>,
    nindices: Vec<usize>,
    elim_level: Level,
    rec_infos: Vec<RecInfo>,
}

/// `name(prefix, s)`.
fn mk_name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `n.replace_prefix(prefix, new_prefix)` (util/name.cpp).
fn replace_prefix(n: &Name, prefix: &Name, new_prefix: &Name) -> Name {
    use lean_types::init::prelude::NameView;
    if n == prefix {
        return new_prefix.clone();
    }
    match n.view() {
        NameView::Anonymous => n.clone(),
        NameView::Str { pre, str } => {
            let p = replace_prefix(pre, prefix, new_prefix);
            if p.as_obj().addr() == pre.as_obj().addr() {
                n.clone()
            } else {
                Name::str(p, str.clone())
            }
        }
        NameView::Num { pre, i } => {
            let p = replace_prefix(pre, prefix, new_prefix);
            if p.as_obj().addr() == pre.as_obj().addr() {
                n.clone()
            } else {
                Name::num(p, i.clone())
            }
        }
    }
}

/// `mk_app(f, args)`.
fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

/// `get_app_args(e, args)`: the head and the arguments.
fn app_args(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e.clone();
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        let next = r#fn.clone();
        f = next;
    }
    args.reverse();
    (f, args)
}

impl Builder<'_> {
    /// The kernel's `whnf` where it gives the term itself back: a binder, a sort, a variable, a
    /// literal, or an application whose head is a variable or a constant that does not reduce
    /// (an inductive type or constructor of the environment or of this block, an axiom). `None`
    /// where it would reduce or might: the caller declines.
    fn whnf(&self, t: &Expr) -> Option<Expr> {
        match t.view() {
            ExprView::ForallE { .. }
            | ExprView::Sort { .. }
            | ExprView::Fvar { .. }
            | ExprView::Lit { .. } => Some(t.clone()),
            ExprView::App { .. } | ExprView::Const { .. } => {
                let (f, _) = app_args(t);
                match f.view() {
                    ExprView::Fvar { .. } => Some(t.clone()),
                    ExprView::Const { decl_name, .. } => {
                        if self.types.iter().any(|(n, _, _)| n == decl_name) {
                            return Some(t.clone());
                        }
                        // (what's made of it is compared with the checker's terms: `keep_if_checked`)
                        match crate::cases_on::as_lean_has(self.env, decl_name)
                            .ok()?
                            .view()
                        {
                            ConstantInfoView::InductInfo { .. }
                            | ConstantInfoView::CtorInfo { .. }
                            | ConstantInfoView::AxiomInfo { .. } => Some(t.clone()),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// `mk_local_decl(n, t, bi)`: the type's annotations consumed.
    fn mk_local_decl(&mut self, n: &Name, t: &Expr, bi: BinderInfo) -> Expr {
        let t = consume_type_annotations(t.clone());
        self.lctx.mk_local_decl(&mut self.ngen, n, &t, bi)
    }

    /// `mk_local_decl_for(t)`: a local for the binder of the Π-type `t`.
    fn mk_local_decl_for(&mut self, t: &Expr) -> Expr {
        let ExprView::ForallE {
            binder_name,
            binder_type,
            binder_info,
            ..
        } = t.view()
        else {
            unreachable!("mk_local_decl_for: a Π-type");
        };
        let (n, d) = (binder_name.clone(), binder_type.clone());
        self.mk_local_decl(&n, &d, binder_info)
    }

    fn mk_pi(&self, fvars: &[Expr], e: &Expr) -> Expr {
        self.lctx.mk_pi(fvars, e, false)
    }

    fn mk_lambda(&self, fvars: &[Expr], e: &Expr) -> Expr {
        self.lctx.mk_lambda(fvars, e, false)
    }

    /// The local's type (`infer_type` of a free variable).
    fn local_type(&self, fv: &Expr) -> Option<Expr> {
        Some(self.lctx.find_fvar(fv)?.get_type().clone())
    }

    /// `is_valid_ind_app(t)`: the index of the block's type `t` applies, to the parameters and to indices
    /// none of its types occurs in.
    fn is_valid_ind_app(&self, t: &Expr) -> Option<usize> {
        let (f, args) = app_args(t);
        (0..self.types.len()).find(|&i| {
            let ExprView::Const { decl_name, .. } = f.view() else {
                return false;
            };
            let ExprView::Const { decl_name: c, .. } = self.ind_cnsts[i].view() else {
                return false;
            };
            decl_name == c
                && f == self.ind_cnsts[i]
                && args.len() == self.nparams + self.nindices[i]
                && (0..self.nparams).all(|j| args[j] == self.params[j])
                && !args[self.nparams..].iter().any(|a| self.has_ind_occ(a))
        })
    }

    /// `has_ind_occ(t)`: whether one of the block's types occurs in `t`.
    fn has_ind_occ(&self, t: &Expr) -> bool {
        let mut todo = vec![t.clone()];
        let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
        while let Some(e) = todo.pop() {
            if !seen.insert(e.as_obj().addr()) {
                continue;
            }
            match e.view() {
                ExprView::Const { decl_name, .. } => {
                    if self.types.iter().any(|(n, _, _)| n == decl_name) {
                        return true;
                    }
                }
                ExprView::App { r#fn, arg } => {
                    todo.push(r#fn.clone());
                    todo.push(arg.clone());
                }
                ExprView::Lam {
                    binder_type, body, ..
                }
                | ExprView::ForallE {
                    binder_type, body, ..
                } => {
                    todo.push(binder_type.clone());
                    todo.push(body.clone());
                }
                ExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => {
                    todo.push(r#type.clone());
                    todo.push(value.clone());
                    todo.push(body.clone());
                }
                ExprView::Mdata { expr, .. } => todo.push(expr.clone()),
                ExprView::Proj { r#struct, .. } => todo.push(r#struct.clone()),
                _ => {}
            }
        }
        false
    }

    /// `is_rec_argument(t)`. A domain the block's types do not occur in is not a recursive argument
    /// whatever the kernel's `whnf` would make of it (nothing defined before the block names it),
    /// and only that answer is used.
    fn is_rec_argument(&mut self, t: &Expr) -> Option<Option<usize>> {
        if !self.has_ind_occ(t) {
            return Some(None);
        }
        let mut t = self.whnf(t)?;
        while matches!(t.view(), ExprView::ForallE { .. }) {
            let local = self.mk_local_decl_for(&t);
            let ExprView::ForallE { body, .. } = t.view() else {
                unreachable!()
            };
            let b = slean_leanobj::instantiate::instantiate1(body, &local);
            t = self.whnf(&b)?;
        }
        Some(self.is_valid_ind_app(&t))
    }

    /// `get_I_indices(t, indices)`.
    fn get_i_indices(&self, t: &Expr) -> Option<(usize, Vec<Expr>)> {
        let r = self.is_valid_ind_app(t)?;
        let (_, args) = app_args(t);
        Some((r, args[self.nparams..].to_vec()))
    }

    /// `check_inductive_types`' parameters (`m_params`) and index counts.
    fn params(&mut self) -> Option<()> {
        let types: Vec<Expr> = self.types.iter().map(|(_, t, _)| t.clone()).collect();
        let mut first = true;
        for ty in &types {
            self.nindices.push(0);
            let mut i = 0;
            let mut t = self.whnf(ty)?;
            while let ExprView::ForallE { body, .. } = t.view() {
                let body = body.clone();
                if i < self.nparams {
                    if first {
                        let param = self.mk_local_decl_for(&t);
                        t = slean_leanobj::instantiate::instantiate1(&body, &param);
                        self.params.push(param);
                    } else {
                        t = slean_leanobj::instantiate::instantiate1(&body, &self.params[i]);
                    }
                    i += 1;
                } else {
                    let local = self.mk_local_decl_for(&t);
                    t = slean_leanobj::instantiate::instantiate1(&body, &local);
                    *self.nindices.last_mut().expect("an index count") += 1;
                }
                t = self.whnf(&t)?;
            }
            if i != self.nparams {
                return None;
            }
            first = false;
        }
        Some(())
    }

    /// `mk_rec_infos`.
    fn rec_infos(&mut self) -> Option<()> {
        let types = self.types.clone();
        for (d_idx, (_, ty, _)) in types.iter().enumerate() {
            let mut indices = Vec::new();
            let mut i = 0;
            let mut t = self.whnf(ty)?;
            while let ExprView::ForallE { body, .. } = t.view() {
                let body = body.clone();
                if i < self.nparams {
                    t = slean_leanobj::instantiate::instantiate1(&body, &self.params[i]);
                } else {
                    let idx = self.mk_local_decl_for(&t);
                    t = slean_leanobj::instantiate::instantiate1(&body, &idx);
                    indices.push(idx);
                }
                i += 1;
                t = self.whnf(&t)?;
            }
            let major_ty = mk_app_n(
                mk_app_n(self.ind_cnsts[d_idx].clone(), &self.params),
                &indices,
            );
            let major = self.mk_local_decl(&mk_name(&["t"]), &major_ty, BinderInfo::Default);
            let c_ty = Expr::sort(self.elim_level.clone());
            let c_ty = self.mk_pi(std::slice::from_ref(&major), &c_ty);
            let c_ty = self.mk_pi(&indices, &c_ty);
            let mut c_name = mk_name(&["motive"]);
            if self.types.len() > 1 {
                c_name =
                    name_append_index_after(c_name, lean_obj::Nat::from_u64((d_idx + 1) as u64));
            }
            let c = self.mk_local_decl(&c_name, &c_ty, BinderInfo::Default);
            self.rec_infos.push(RecInfo {
                c,
                minors: Vec::new(),
                indices,
                major,
            });
        }
        for (d_idx, (ind_name, _, ctors)) in types.iter().enumerate() {
            for (cnstr_name, cnstr_ty) in ctors {
                let (b_u, u, t) = self.fields(cnstr_ty)?;
                let (it_idx, it_indices) = self.get_i_indices(&t)?;
                let c_app = mk_app_n(self.rec_infos[it_idx].c.clone(), &it_indices);
                let intro_app = mk_app_n(
                    mk_app_n(
                        Expr::r#const(cnstr_name.clone(), self.levels.clone()),
                        &self.params,
                    ),
                    &b_u,
                );
                let c_app = Expr::app(c_app, intro_app);
                let mut v = Vec::new();
                for u_i in &u {
                    let (xs, u_i_ty) = self.rec_arg_telescope(u_i)?;
                    let (it_idx, it_indices) = self.get_i_indices(&u_i_ty)?;
                    let c_app = mk_app_n(self.rec_infos[it_idx].c.clone(), &it_indices);
                    let u_app = mk_app_n(u_i.clone(), &xs);
                    let c_app = Expr::app(c_app, u_app);
                    let v_i_ty = self.mk_pi(&xs, &c_app);
                    let u_name = self.lctx.find_fvar(u_i)?.get_user_name().clone();
                    let ih = name_append_after(u_name, LString::new("_ih"));
                    let v_i = self.mk_local_decl(&ih, &v_i_ty, BinderInfo::Default);
                    v.push(v_i);
                }
                let minor_ty = self.mk_pi(&b_u, &self.mk_pi(&v, &c_app));
                let minor_name = replace_prefix(cnstr_name, ind_name, &Name::anonymous());
                let minor = self.mk_local_decl(&minor_name, &minor_ty, BinderInfo::Default);
                self.rec_infos[d_idx].minors.push(minor);
            }
        }
        Some(())
    }

    /// A constructor type's fields after the parameters (`b_u`), its recursive ones (`u`), and its
    /// resulting type.
    fn fields(&mut self, cnstr_ty: &Expr) -> Option<(Vec<Expr>, Vec<Expr>, Expr)> {
        let mut b_u = Vec::new();
        let mut u = Vec::new();
        let mut t = cnstr_ty.clone();
        let mut i = 0;
        while let ExprView::ForallE {
            binder_type, body, ..
        } = t.view()
        {
            let (dom, body) = (binder_type.clone(), body.clone());
            if i < self.nparams {
                t = slean_leanobj::instantiate::instantiate1(&body, &self.params[i]);
            } else {
                let l = self.mk_local_decl_for(&t);
                b_u.push(l.clone());
                if self.is_rec_argument(&dom)?.is_some() {
                    u.push(l.clone());
                }
                t = slean_leanobj::instantiate::instantiate1(&body, &l);
            }
            i += 1;
        }
        Some((b_u, u, t))
    }

    /// `u_i_ty = whnf(infer_type(u_i))` opened into locals `xs` (`whnf` after each step).
    fn rec_arg_telescope(&mut self, u_i: &Expr) -> Option<(Vec<Expr>, Expr)> {
        let ty = self.local_type(u_i)?;
        let mut u_i_ty = self.whnf(&ty)?;
        let mut xs = Vec::new();
        while let ExprView::ForallE { body, .. } = u_i_ty.view() {
            let body = body.clone();
            let x = self.mk_local_decl_for(&u_i_ty);
            let b = slean_leanobj::instantiate::instantiate1(&body, &x);
            xs.push(x);
            u_i_ty = self.whnf(&b)?;
        }
        Some((xs, u_i_ty))
    }

    /// `get_rec_levels`.
    fn rec_levels(&self) -> List<Level> {
        if matches!(
            self.elim_level.view(),
            lean_types::lean::level::LevelView::Param { .. }
        ) {
            List::cons(self.elim_level.clone(), self.levels.clone())
        } else {
            self.levels.clone()
        }
    }

    /// `mk_rec_rules(d_idx, Cs, minors, minor_idx)`: the rules' right-hand sides.
    fn rec_rules(
        &mut self,
        d_idx: usize,
        cs: &[Expr],
        minors: &[Expr],
        outer: &mut Outer<'_>,
        minor_idx: &mut usize,
    ) -> Option<Vec<Expr>> {
        let lvls = self.rec_levels();
        let ctors = self.types[d_idx].2.clone();
        let mut rules = Vec::new();
        for (_, cnstr_ty) in &ctors {
            let (b_u, u, _) = self.fields(cnstr_ty)?;
            let mut v = Vec::new();
            for u_i in &u {
                let (xs, u_i_ty) = self.rec_arg_telescope(u_i)?;
                let (it_idx, it_indices) = self.get_i_indices(&u_i_ty)?;
                let rec_name = Name::str(self.types[it_idx].0.clone(), LString::new("rec"));
                let rec_app = Expr::r#const(rec_name, lvls.clone());
                let rec_app = mk_app_n(
                    mk_app_n(mk_app_n(mk_app_n(rec_app, &self.params), cs), minors),
                    &it_indices,
                );
                let rec_app = Expr::app(rec_app, mk_app_n(u_i.clone(), &xs));
                v.push(self.mk_lambda(&xs, &rec_app));
            }
            let e_app = mk_app_n(mk_app_n(minors[*minor_idx].clone(), &b_u), &v);
            rules.push(outer.bind(self.mk_lambda(&b_u, &e_app), Expr::lam));
            *minor_idx += 1;
        }
        Some(rules)
    }

    /// `declare_recursors`.
    fn recursors(&mut self) -> Option<Vec<StoredRecursor>> {
        let cs: Vec<Expr> = self.rec_infos.iter().map(|r| r.c.clone()).collect();
        let minors: Vec<Expr> = self
            .rec_infos
            .iter()
            .flat_map(|r| r.minors.iter().cloned())
            .collect();
        let params = self.params.clone();
        let mut outer = Outer::new(&self.lctx, &params, &cs, &minors)?;
        let mut minor_idx = 0;
        let mut out = Vec::new();
        for d_idx in 0..self.types.len() {
            let (c, indices, major) = {
                let info = &self.rec_infos[d_idx];
                (info.c.clone(), info.indices.clone(), info.major.clone())
            };
            let c_app = Expr::app(mk_app_n(c, &indices), major.clone());
            let rec_ty = self.mk_pi(std::slice::from_ref(&major), &c_app);
            let rec_ty = outer.bind(self.mk_pi(&indices, &rec_ty), Expr::forall_e);
            let rec_ty = infer_implicit(&rec_ty, usize::MAX, true);
            let rhs = self.rec_rules(d_idx, &cs, &minors, &mut outer, &mut minor_idx)?;
            let name = Name::str(self.types[d_idx].0.clone(), LString::new("rec"));
            out.push(StoredRecursor {
                name,
                ty: rec_ty,
                rhs,
            });
        }
        Some(out)
    }
}

/// `has_loose_bvars_in_domain(b, vidx, strict)` (kernel/expr.cpp).
fn has_loose_bvars_in_domain(b: &Expr, vidx: u32, strict: bool) -> bool {
    use slean_leanobj::loose_bvars::has_loose_bvar;
    match b.view() {
        ExprView::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } => {
            if has_loose_bvar(binder_type, vidx) {
                if binder_info == BinderInfo::Default {
                    return true;
                } else if has_loose_bvars_in_domain(body, 0, strict) {
                    return true;
                }
            }
            has_loose_bvars_in_domain(body, vidx + 1, strict)
        }
        _ if !strict => has_loose_bvar(b, vidx),
        _ => false,
    }
}

/// `infer_implicit(t, num_params, strict)` (kernel/expr.cpp): each explicit binder a later
/// binder's domain mentions becomes implicit; `update_binding` keeps unchanged nodes.
fn infer_implicit(t: &Expr, num_params: usize, strict: bool) -> Expr {
    if num_params == 0 {
        return t.clone();
    }
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = t.view()
    else {
        return t.clone();
    };
    let new_body = infer_implicit(body, num_params - 1, strict);
    let bi = if binder_info != BinderInfo::Default {
        binder_info
    } else if has_loose_bvars_in_domain(&new_body, 0, strict) {
        BinderInfo::Implicit
    } else {
        binder_info
    };
    if new_body.as_obj().addr() == body.as_obj().addr() && bi == binder_info {
        t.clone()
    } else {
        Expr::forall_e(binder_name.clone(), binder_type.clone(), new_body, bi)
    }
}

/// The recursors Lean's kernel stores for the inductive declaration `d` (no nested occurrences),
/// given the elimination level the checker chose (`motive`'s universe: the recursor's first level
/// parameter when it has one more than the block, else zero). `None` where the construction would
/// need a reduction this port does not make.
pub(crate) fn stored_recursors(
    env: &Environment,
    d: &lean_types::lean::declaration::Declaration,
    elim_level: Level,
) -> Option<Vec<StoredRecursor>> {
    let LDeclView::InductDecl {
        lparams,
        nparams,
        types,
        ..
    } = d.view()
    else {
        return None;
    };
    let nparams = nparams.to_u64()? as usize;
    let levels = List::from_vec(lparams.iter().map(|p| Level::param(p.clone())).collect());
    let mut tys = Vec::new();
    let mut ind_cnsts = Vec::new();
    for t in types.iter() {
        let ctors = t
            .ctors()
            .iter()
            .map(|c| (c.name().clone(), c.r#type().clone()))
            .collect();
        ind_cnsts.push(Expr::r#const(t.name().clone(), levels.clone()));
        tys.push((t.name().clone(), t.r#type().clone(), ctors));
    }
    let mut b = Builder {
        env,
        lctx: LocalCtx::new(),
        ngen: NameGenerator::new(&mk_name(&["_ind_fresh"])),
        nparams,
        types: tys,
        levels,
        params: Vec::new(),
        ind_cnsts,
        nindices: Vec::new(),
        elim_level,
        rec_infos: Vec::new(),
    };
    b.params()?;
    b.rec_infos()?;
    b.recursors()
}
