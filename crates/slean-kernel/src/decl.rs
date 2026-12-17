//! Checking declarations: axioms, definitions, theorems, opaque constants, quotients and
//! inductive blocks as an export states them.
//!
//! Ported from Lean 4's `src/kernel/environment.cpp` and `quot.cpp` (v4.36.0).

use slean_term::decl::*;
use slean_term::*;

use crate::expr::expr_eqv;
use crate::inductive::{BlockChecker, BlockVis, IndCtor, IndDecl, IndType};
use crate::tc::{Checker, R, reject};

impl Checker<'_> {
    /// `check_constant_val`
    fn check_constant_val(&mut self, cv: &ConstantVal) -> R<()> {
        // A constant may have the anonymous name (Lean's parser recovery makes one, and Lean's
        // kernel accepts it); the environment never resolves that name ([`crate::Env::add`]).
        self.check_name_free(cv.name)?;
        self.check_duplicated_univ_params(&cv.level_params)?;
        self.check_no_mvar_no_fvar(cv.name, cv.ty)?;
        let s = self.check(cv.ty, &cv.level_params)?;
        self.ensure_sort_for(s, cv.ty)?;
        Ok(())
    }

    fn check_value(&mut self, cv: &ConstantVal, value: ExprId) -> R<()> {
        self.check_no_mvar_no_fvar(cv.name, value)?;
        let vt = self.check(value, &cv.level_params)?;
        if !self.is_def_eq(vt, cv.ty)? {
            return self.reject_at(
                format!(
                    "declaration type mismatch, '{}'",
                    self.st.name_to_string(cv.name)
                ),
                crate::tc::Detail::DeclTypeMismatch(vt),
            );
        }
        Ok(())
    }

    /// Checks one constant (not part of an inductive block) whose order is
    /// `self.limit`. `block` lists the other members of an unsafe/partial mutual block,
    /// visible while checking the value.
    pub fn check_constant(&mut self, c: &ConstantInfo, block: &[ConstantInfo]) -> R<()> {
        self.value_missing = false;
        let r = self.check_constant_impl(c, block);
        self.settle(r)
    }

    fn check_constant_impl(&mut self, c: &ConstantInfo, block: &[ConstantInfo]) -> R<()> {
        match c {
            ConstantInfo::Axiom(a) => {
                let safety = if a.is_unsafe {
                    DefinitionSafety::Unsafe
                } else {
                    DefinitionSafety::Safe
                };
                self.begin_declaration(None, safety);
                self.check_constant_val(&a.cval)
            }
            ConstantInfo::Defn(d) => {
                if d.safety != DefinitionSafety::Safe {
                    // Lean adds unsafe and partial definitions with `add_mutual`: the
                    // headers are checked, the whole block is added, then the values are
                    // checked in the block's safety mode (a partial `_unsafe_rec` may call
                    // itself).
                    self.begin_declaration(None, d.safety);
                    self.check_constant_val(&d.cval)?;

                    // An export does not say whether Lean added it alone or as a block
                    // (`add_mutual`, how `partial def` reaches the kernel: its `_unsafe_rec` is a
                    // partial definition that calls itself), so it sees itself and its block.
                    self.overlay.clear();
                    self.overlay
                        .insert(d.cval.name, std::rc::Rc::new(c.clone()));
                    for b in block {
                        self.overlay.insert(b.name(), std::rc::Rc::new(b.clone()));
                    }
                    // Lean's exception for the value holds the environment with the block (spec 014
                    // FR31).
                    self.in_value = true;
                    let r = self.check_value(&d.cval, d.value);
                    self.in_value = false;
                    self.overlay.clear();
                    // What the check learnt about the block's members holds only while they
                    // are visible (spec 014 FR20).
                    self.clear_caches();
                    r
                } else {
                    self.begin_declaration(None, DefinitionSafety::Safe);
                    self.check_constant_val(&d.cval)?;
                    self.check_value(&d.cval, d.value)
                }
            }
            ConstantInfo::Thm(t) => {
                self.begin_declaration(None, DefinitionSafety::Safe);
                self.check_constant_val(&t.cval)?;
                if !self.is_prop(t.cval.ty)? {
                    return self.reject_at(
                        format!(
                            "theorem type is not Prop, '{}'",
                            self.st.name_to_string(t.cval.name)
                        ),
                        crate::tc::Detail::ThmTypeIsNotProp(t.cval.name, t.cval.ty),
                    );
                }
                let v = self.theorem_value(t.cval.name, t.value)?;
                self.check_value(&t.cval, v)
            }
            ConstantInfo::Opaque(o) => {
                self.begin_declaration(None, DefinitionSafety::Safe);
                self.check_constant_val(&o.cval)?;
                self.check_value(&o.cval, o.value)
            }
            ConstantInfo::Quot(q) => self.check_quot(q),
            ConstantInfo::Induct(_) | ConstantInfo::Ctor(_) | ConstantInfo::Rec(_) => reject(
                "inductive types, constructors and recursors must come in an inductive block",
            ),
        }
    }

    /// `check_eq_type` of `quot.cpp`.
    fn check_eq_type(&mut self) -> R<()> {
        let eq = self.names.eq;
        self.ensure(eq)?;
        let info = self.get_const(eq)?;
        let ConstantInfo::Induct(eqv) = &*info else {
            return reject("failed to initialize quot module, environment does not have 'Eq' type");
        };
        if eqv.cval.level_params.len() != 1 {
            return reject(
                "failed to initialize quot module, unexpected number of universe params at 'Eq' type",
            );
        }
        if eqv.ctors.len() != 1 {
            return reject(
                "failed to initialize quot module, unexpected number of constructors for 'Eq' type",
            );
        }
        let u = self.st.mk_param(eqv.cval.level_params[0]);
        let sort_u = self.st.mk_sort(u);
        let prop = self.st.mk_sort(LevelId::ZERO);
        let (an, xn) = (self.names.alpha, self.names.a_);
        // (α : Sort u) → α → α → Prop
        let b0 = self.st.mk_bvar(0);
        let b1 = self.st.mk_bvar(1);
        let inner = self.st.mk_pi(xn, b1, prop, BinderInfo::Default);
        let mid = self.st.mk_pi(xn, b0, inner, BinderInfo::Default);
        let expected = self.st.mk_pi(an, sort_u, mid, BinderInfo::Implicit);
        if !expr_eqv(&self.st, expected, eqv.cval.ty) {
            return reject("failed to initialize quot module, 'Eq' has an expected type");
        }
        let refl = self.get_const(eqv.ctors[0])?;
        let rl = refl.cval().level_params.clone();
        if rl.len() != 1 {
            return reject(
                "failed to initialize quot module, unexpected type for 'Eq' type constructor",
            );
        }
        let u = self.st.mk_param(rl[0]);
        let sort_u = self.st.mk_sort(u);
        let ls = self.st.intern_levels(&[u]);
        let eqc = self.st.mk_const(eq, ls);
        // {α : Sort u} → (a : α) → @Eq α a a
        let (b0, b1) = (self.st.mk_bvar(0), self.st.mk_bvar(1));
        let app = self.st.mk_apps(eqc, &[b1, b0, b0]);
        let inner = self.st.mk_pi(xn, b0, app, BinderInfo::Default);
        let expected = self.st.mk_pi(an, sort_u, inner, BinderInfo::Implicit);
        if !expr_eqv(&self.st, expected, refl.cval().ty) {
            return reject(
                "failed to initialize quot module, unexpected type for 'Eq' type constructor",
            );
        }
        Ok(())
    }

    /// The type `add_quot` gives the quotient constant of kind `k`, over the universe
    /// parameters `ps` (one for `Quot`, `Quot.mk`, `Quot.ind`; two for `Quot.lift`).
    fn quot_type(&mut self, k: QuotKind, ps: &[NameId]) -> R<ExprId> {
        let n = self.names.clone();
        let u = self.st.mk_param(ps[0]);
        let sort_u = self.st.mk_sort(u);
        let prop = self.st.mk_sort(LevelId::ZERO);
        let lu = self.st.intern_levels(&[u]);
        let quot_c = self.st.mk_const(n.quot, lu);
        let quot_mk_c = self.st.mk_const(n.quot_mk, lu);
        let bv = |st: &mut Local<'_>, i: u32| st.mk_bvar(i);
        // r's type under k binders where α is #k: α → α → Prop
        let rel_ty = |st: &mut Local<'_>, alpha: u32| {
            let a1 = st.mk_bvar(alpha + 1);
            let inner = st.mk_pi(n.a_, a1, prop, BinderInfo::Default);
            let a0 = st.mk_bvar(alpha);
            st.mk_pi(n.a_, a0, inner, BinderInfo::Default)
        };
        let ty = match k {
            QuotKind::Type => {
                // {α : Sort u} → (r : α → α → Prop) → Sort u
                let r = rel_ty(&mut self.st, 0);
                let body = self.st.mk_pi(n.r_, r, sort_u, BinderInfo::Default);
                self.st.mk_pi(n.alpha, sort_u, body, BinderInfo::Implicit)
            }
            QuotKind::Ctor => {
                // {α : Sort u} → (r : α → α → Prop) → (a : α) → @Quot α r
                let r = rel_ty(&mut self.st, 0);
                let (b2, b1) = (bv(&mut self.st, 2), bv(&mut self.st, 1));
                let q = self.st.mk_apps(quot_c, &[b2, b1]);
                let a_ty = bv(&mut self.st, 1);
                let body = self.st.mk_pi(n.a_, a_ty, q, BinderInfo::Default);
                let body = self.st.mk_pi(n.r_, r, body, BinderInfo::Default);
                self.st.mk_pi(n.alpha, sort_u, body, BinderInfo::Implicit)
            }
            QuotKind::Lift => {
                // {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β)
                //   → (∀ a b : α, r a b → f a = f b) → @Quot α r → β
                if ps.len() < 2 {
                    return reject("Quot.lift needs two universe parameters");
                }
                let v = self.st.mk_param(ps[1]);
                let sort_v = self.st.mk_sort(v);
                let lv = self.st.intern_levels(&[v]);
                let eq_c = self.st.mk_const(n.eq, lv);
                let r = rel_ty(&mut self.st, 0);
                // under α r β: f : α → β  (α = #2, β = #0 → inside the arrow β = #1)
                let (b2, b1) = (bv(&mut self.st, 2), bv(&mut self.st, 1));
                let f_ty = self.st.mk_pi(n.a_, b2, b1, BinderInfo::Default);
                // under α r β f: sanity = (a b : α) → r a b → f a = f b
                // α = #3, r = #2, β = #1, f = #0; under a: α=#4; under a b: r=#4, β=#3, f=#2, a=#1, b=#0
                let (b3, b4) = (bv(&mut self.st, 3), bv(&mut self.st, 4));
                let (b0, b1_) = (bv(&mut self.st, 0), bv(&mut self.st, 1));
                let r_ab = self.st.mk_apps(b4, &[b1_, b0]);
                // under a b (r a b): β=#4, f=#3, a=#2, b=#1
                let (c4, c3, c2, c1) = (
                    bv(&mut self.st, 4),
                    bv(&mut self.st, 3),
                    bv(&mut self.st, 2),
                    bv(&mut self.st, 1),
                );
                let fa = self.st.mk_app(c3, c2);
                let fb = self.st.mk_app(c3, c1);
                let eq_app = self.st.mk_apps(eq_c, &[c4, fa, fb]);
                let imp = self.st.mk_pi(n.a_, r_ab, eq_app, BinderInfo::Default);
                let in_b = self.st.mk_pi(n.b_, b4, imp, BinderInfo::Default);
                let sanity = self.st.mk_pi(n.a_, b3, in_b, BinderInfo::Default);
                // under α r β f sanity: @Quot α r → β  with α=#4, r=#3, β=#2; inside arrow β=#3
                let (d4, d3) = (bv(&mut self.st, 4), bv(&mut self.st, 3));
                let qar = self.st.mk_apps(quot_c, &[d4, d3]);
                let d3b = bv(&mut self.st, 3);
                let last = self.st.mk_pi(n.a_, qar, d3b, BinderInfo::Default);
                let body = self.st.mk_pi(n.a_, sanity, last, BinderInfo::Default);
                let body = self.st.mk_pi(n.f_, f_ty, body, BinderInfo::Default);
                let body = self.st.mk_pi(n.beta, sort_v, body, BinderInfo::Implicit);
                let body = self.st.mk_pi(n.r_, r, body, BinderInfo::Implicit);
                self.st.mk_pi(n.alpha, sort_u, body, BinderInfo::Implicit)
            }
            QuotKind::Ind => {
                // {α : Sort u} {r : α → α → Prop} {β : @Quot α r → Prop}
                //   → (mk : ∀ a : α, β (@Quot.mk α r a)) → ∀ q : @Quot α r, β q
                let r = rel_ty(&mut self.st, 0);
                let (b1, b0) = (bv(&mut self.st, 1), bv(&mut self.st, 0));
                let qar = self.st.mk_apps(quot_c, &[b1, b0]);
                let beta_ty = self.st.mk_pi(n.a_, qar, prop, BinderInfo::Default);
                // under α r β: mk ty = (a : α) → β (Quot.mk α r a): α=#2; under a: α=#3, r=#2, β=#1, a=#0
                let b2 = bv(&mut self.st, 2);
                let (c3, c2, c1, c0) = (
                    bv(&mut self.st, 3),
                    bv(&mut self.st, 2),
                    bv(&mut self.st, 1),
                    bv(&mut self.st, 0),
                );
                let mk_a = self.st.mk_apps(quot_mk_c, &[c3, c2, c0]);
                let beta_mk = self.st.mk_app(c1, mk_a);
                let all_quot = self.st.mk_pi(n.a_, b2, beta_mk, BinderInfo::Default);
                // under α r β mk: (q : @Quot α r) → β q : α=#3, r=#2, β=#1; under q: β=#2, q=#0
                let (d3, d2) = (bv(&mut self.st, 3), bv(&mut self.st, 2));
                let qq = self.st.mk_apps(quot_c, &[d3, d2]);
                let (e2, e0) = (bv(&mut self.st, 2), bv(&mut self.st, 0));
                let beta_q = self.st.mk_app(e2, e0);
                let last = self.st.mk_pi(n.q_, qq, beta_q, BinderInfo::Default);
                let body = self.st.mk_pi(n.mk_, all_quot, last, BinderInfo::Default);
                let body = self.st.mk_pi(n.beta, beta_ty, body, BinderInfo::Implicit);
                let body = self.st.mk_pi(n.r_, r, body, BinderInfo::Implicit);
                self.st.mk_pi(n.alpha, sort_u, body, BinderInfo::Implicit)
            }
        };
        Ok(ty)
    }

    /// `environment::add_quot` (kernel/quot.cpp): the four constants of the quotient package, as
    /// Lean's kernel declares them (universe parameters `u`, and `v` for `Quot.lift`), once `Eq`
    /// is checked to be the expected type; the environment is not changed (spec 014 FR15).
    pub fn add_quot(&mut self) -> R<Vec<ConstantInfo>> {
        let r = self.add_quot_core();
        self.loaded_verdict(r)
    }

    fn add_quot_core(&mut self) -> R<Vec<ConstantInfo>> {
        self.begin_declaration(None, DefinitionSafety::Safe);
        self.check_eq_type()?;
        let n = self.names.clone();
        let u = self.st.mk_name_str(NameId::ANONYMOUS, "u");
        let v = self.st.mk_name_str(NameId::ANONYMOUS, "v");
        let mut out = Vec::with_capacity(4);
        for (kind, name, params) in [
            (QuotKind::Type, n.quot, vec![u]),
            (QuotKind::Ctor, n.quot_mk, vec![u]),
            (QuotKind::Lift, n.quot_lift, vec![u, v]),
            (QuotKind::Ind, n.quot_ind, vec![u]),
        ] {
            self.check_name_free(name)?;
            let ty = self.quot_type(kind, &params)?;
            out.push(ConstantInfo::Quot(QuotVal {
                cval: ConstantVal {
                    name,
                    level_params: params,
                    ty,
                },
                kind,
            }));
        }
        Ok(out)
    }

    /// A quotient constant must be exactly what `add_quot` declares.
    fn check_quot(&mut self, q: &QuotVal) -> R<()> {
        self.begin_declaration(None, DefinitionSafety::Safe);
        self.check_eq_type()?;
        let n = self.names.clone();
        let (want_name, nparams) = match q.kind {
            QuotKind::Type => (n.quot, 1),
            QuotKind::Ctor => (n.quot_mk, 1),
            QuotKind::Lift => (n.quot_lift, 2),
            QuotKind::Ind => (n.quot_ind, 1),
        };
        if q.cval.name != want_name {
            return reject("unexpected quotient declaration name");
        }
        if q.cval.level_params.len() != nparams {
            return reject("unexpected universe parameters of a quotient declaration");
        }
        self.check_name_free(q.cval.name)?;
        self.check_duplicated_univ_params(&q.cval.level_params)?;
        // The package's constants come after its `Quot` (their types name it), `Quot.ind` after
        // `Quot.mk` too (its type names it); `Quot.lift` may come before `Quot.mk`, as a
        // references-first order of the records puts it (slean-olean's, for leanchecker),
        // since Lean adds the four at once (spec 014 FR20).
        let needs: &[(NameId, QuotKind)] = match q.kind {
            QuotKind::Type => &[],
            QuotKind::Ctor | QuotKind::Lift => &[(n.quot, QuotKind::Type)],
            QuotKind::Ind => &[(n.quot, QuotKind::Type), (n.quot_mk, QuotKind::Ctor)],
        };
        for &(c, k) in needs {
            self.ensure(c)?;
            if !matches!(self.find_const(c).as_deref(), Some(ConstantInfo::Quot(x)) if x.kind == k)
            {
                return reject(format!(
                    "quotient declaration '{}' before the quotient package's '{}'",
                    self.st.name_to_string(q.cval.name),
                    self.st.name_to_string(c)
                ));
            }
        }
        let expected = self.quot_type(q.kind, &q.cval.level_params.clone())?;
        if !expr_eqv(&self.st, expected, q.cval.ty) {
            return reject(format!(
                "unexpected type for quotient declaration '{}'",
                self.st.name_to_string(q.cval.name)
            ));
        }
        Ok(())
    }

    /// Checks an inductive block as an export states it: the block's types and
    /// constructors are checked as Lean's kernel does, and every constant the kernel
    /// generates must equal (up to binder names and binder infos) the one the export
    /// states, with no extra constants.
    pub fn check_inductive_block(
        &mut self,
        types: &[InductiveVal],
        ctors: &[ConstructorVal],
        recs: &[RecursorVal],
    ) -> R<()> {
        self.check_inductive_block_with(types, ctors, recs, None)
    }

    /// [`Checker::check_inductive_block`], with `nbe` type-checking the block's own terms
    /// (see [`crate::inductive::BlockChecker`]).
    pub(crate) fn check_inductive_block_with(
        &mut self,
        types: &[InductiveVal],
        ctors: &[ConstructorVal],
        recs: &[RecursorVal],
        nbe: Option<&mut dyn BlockChecker>,
    ) -> R<()> {
        self.value_missing = false;
        let r = self.check_inductive_block_impl(types, ctors, recs, nbe);
        self.settle(r)
    }

    fn check_inductive_block_impl(
        &mut self,
        types: &[InductiveVal],
        ctors: &[ConstructorVal],
        recs: &[RecursorVal],
        mut nbe: Option<&mut dyn BlockChecker>,
    ) -> R<()> {
        let Some(first) = types.first() else {
            return reject("invalid empty (mutual) inductive datatype declaration");
        };
        let mut used = vec![false; ctors.len()];
        let mut itypes = Vec::new();
        for t in types {
            let mut ics = Vec::new();
            for &cn in &t.ctors {
                let Some(k) = ctors.iter().position(|c| c.cval.name == cn) else {
                    return reject(format!(
                        "missing constructor '{}'",
                        self.st.name_to_string(cn)
                    ));
                };
                if used[k] {
                    return reject("constructor listed twice");
                }
                used[k] = true;
                ics.push(IndCtor {
                    name: cn,
                    ty: ctors[k].cval.ty,
                });
            }
            itypes.push(IndType {
                name: t.cval.name,
                ty: t.cval.ty,
                ctors: ics,
                flags: self.env.ind_flags(t.cval.name),
            });
        }
        if used.iter().any(|u| !u) {
            return reject("a constructor does not belong to any inductive type of its block");
        }
        let decl = IndDecl {
            lparams: first.cval.level_params.clone(),
            nparams: first.num_params,
            types: itypes,
            is_unsafe: first.is_unsafe,
        };
        let safety = if decl.is_unsafe {
            DefinitionSafety::Unsafe
        } else {
            DefinitionSafety::Safe
        };
        self.begin_declaration(None, safety);
        let (generated, deferred) = self.add_inductive_with(&decl, reborrow(&mut nbe))?;
        let mut exported: Vec<ConstantInfo> = Vec::new();
        exported.extend(types.iter().cloned().map(ConstantInfo::Induct));
        exported.extend(ctors.iter().cloned().map(ConstantInfo::Ctor));
        exported.extend(recs.iter().cloned().map(ConstantInfo::Rec));
        if generated.len() != exported.len() {
            return reject("the inductive block does not have the constants the kernel generates");
        }
        for g in &generated {
            let Some(e) = exported.iter().find(|e| e.name() == g.name()) else {
                return reject(format!(
                    "the export lacks the generated constant '{}'",
                    self.st.name_to_string(g.name())
                ));
            };
            if !self.same_constant(g, e) {
                return reject(format!(
                    "the exported '{}' differs from the one the kernel generates",
                    self.st.name_to_string(g.name())
                ));
            }
        }
        // The recursors' types, which Lean's kernel checks once the whole block is declared:
        // the export's equal the generated ones (up to binder names and infos), so the block
        // checker checks them, with the whole block visible.
        if deferred && let Some(nbe) = reborrow(&mut nbe) {
            for r in recs {
                if !nbe.check_block_term(
                    &self.st,
                    r.cval.ty,
                    &r.cval.level_params,
                    BlockVis::All,
                )? {
                    // Not checked there (it declined): check the whole block here.
                    return self.check_inductive_block_with(types, ctors, recs, None);
                }
            }
        }
        Ok(())
    }

    fn same_cval(&self, a: &ConstantVal, b: &ConstantVal) -> bool {
        a.name == b.name && a.level_params == b.level_params && expr_eqv(&self.st, a.ty, b.ty)
    }

    fn same_constant(&self, g: &ConstantInfo, e: &ConstantInfo) -> bool {
        match (g, e) {
            (ConstantInfo::Induct(a), ConstantInfo::Induct(b)) => {
                self.same_cval(&a.cval, &b.cval)
                    && a.num_params == b.num_params
                    && a.num_indices == b.num_indices
                    && a.all == b.all
                    && a.ctors == b.ctors
                    && a.num_nested == b.num_nested
                    && a.is_rec == b.is_rec
                    && a.is_unsafe == b.is_unsafe
                    // lean4export 3.1's records (Lean 4.38) have no `isReflexive` (spec 014 FR27).
                    && (a.is_reflexive == b.is_reflexive || !self.env.reflexive_written(a.cval.name))
            }
            (ConstantInfo::Ctor(a), ConstantInfo::Ctor(b)) => {
                self.same_cval(&a.cval, &b.cval)
                    && a.induct == b.induct
                    && a.cidx == b.cidx
                    && a.num_params == b.num_params
                    && a.num_fields == b.num_fields
                    && a.is_unsafe == b.is_unsafe
            }
            (ConstantInfo::Rec(a), ConstantInfo::Rec(b)) => {
                self.same_cval(&a.cval, &b.cval)
                    && a.all == b.all
                    && a.num_params == b.num_params
                    && a.num_indices == b.num_indices
                    && a.num_motives == b.num_motives
                    && a.num_minors == b.num_minors
                    && a.k == b.k
                    && a.is_unsafe == b.is_unsafe
                    && a.rules.len() == b.rules.len()
                    && a.rules.iter().zip(&b.rules).all(|(x, y)| {
                        x.ctor == y.ctor
                            && x.nfields == y.nfields
                            && expr_eqv(&self.st, x.rhs, y.rhs)
                    })
            }
            _ => false,
        }
    }
}

/// A shorter-lived reborrow of an optional block checker (`as_deref_mut` keeps the trait
/// object's lifetime, which a `&mut` cannot shorten inside an `Option`).
fn reborrow<'a>(nbe: &'a mut Option<&mut dyn BlockChecker>) -> Option<&'a mut dyn BlockChecker> {
    match nbe {
        Some(b) => Some(&mut **b),
        None => None,
    }
}
