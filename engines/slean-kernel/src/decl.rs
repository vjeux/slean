//! Checking the declarations Lean's kernel generates constants for: the quotient package and
//! inductive blocks, as `addDecl` gives them and as an export states them.
//!
//! Ported from Lean 4's `src/kernel/environment.cpp` and `quot.cpp` (v4.36.0).

use slean_term::decl::*;
use slean_term::*;

use crate::error::{R, reject};
use crate::expr::expr_eqv;
use crate::inductive::{IndCtor, IndDecl, IndTc, IndType, check_name};

/// `check_eq_type` of `quot.cpp`.
fn check_eq_type(tc: &mut dyn IndTc<'_>) -> R<()> {
    let n = tc.names().clone();
    let info = tc.get_const(n.eq)?;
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
    let st = tc.st();
    let u = st.mk_param(eqv.cval.level_params[0]);
    let sort_u = st.mk_sort(u);
    let prop = st.mk_sort(LevelId::ZERO);
    let (an, xn) = (n.alpha, n.a_);
    // (α : Sort u) → α → α → Prop
    let b0 = st.mk_bvar(0);
    let b1 = st.mk_bvar(1);
    let inner = st.mk_pi(xn, b1, prop, BinderInfo::Default);
    let mid = st.mk_pi(xn, b0, inner, BinderInfo::Default);
    let expected = st.mk_pi(an, sort_u, mid, BinderInfo::Implicit);
    if !expr_eqv(&*st, expected, eqv.cval.ty) {
        return reject("failed to initialize quot module, 'Eq' has an expected type");
    }
    let refl = tc.get_const(eqv.ctors[0])?;
    let rl = refl.cval().level_params.clone();
    if rl.len() != 1 {
        return reject(
            "failed to initialize quot module, unexpected type for 'Eq' type constructor",
        );
    }
    let st = tc.st();
    let u = st.mk_param(rl[0]);
    let sort_u = st.mk_sort(u);
    let ls = st.intern_levels(&[u]);
    let eqc = st.mk_const(n.eq, ls);
    // {α : Sort u} → (a : α) → @Eq α a a
    let (b0, b1) = (st.mk_bvar(0), st.mk_bvar(1));
    let app = st.mk_apps(eqc, &[b1, b0, b0]);
    let inner = st.mk_pi(xn, b0, app, BinderInfo::Default);
    let expected = st.mk_pi(an, sort_u, inner, BinderInfo::Implicit);
    if !expr_eqv(&*st, expected, refl.cval().ty) {
        return reject(
            "failed to initialize quot module, unexpected type for 'Eq' type constructor",
        );
    }
    Ok(())
}

/// The type `add_quot` gives the quotient constant of kind `k`, over the universe parameters `ps`
/// (one for `Quot`, `Quot.mk`, `Quot.ind`; two for `Quot.lift`).
fn quot_type(tc: &mut dyn IndTc<'_>, k: QuotKind, ps: &[NameId]) -> R<ExprId> {
    let n = tc.names().clone();
    let st = tc.st();
    let u = st.mk_param(ps[0]);
    let sort_u = st.mk_sort(u);
    let prop = st.mk_sort(LevelId::ZERO);
    let lu = st.intern_levels(&[u]);
    let quot_c = st.mk_const(n.quot, lu);
    let quot_mk_c = st.mk_const(n.quot_mk, lu);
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
            let r = rel_ty(st, 0);
            let body = st.mk_pi(n.r_, r, sort_u, BinderInfo::Default);
            st.mk_pi(n.alpha, sort_u, body, BinderInfo::Implicit)
        }
        QuotKind::Ctor => {
            // {α : Sort u} → (r : α → α → Prop) → (a : α) → @Quot α r
            let r = rel_ty(st, 0);
            let (b2, b1) = (bv(st, 2), bv(st, 1));
            let q = st.mk_apps(quot_c, &[b2, b1]);
            let a_ty = bv(st, 1);
            let body = st.mk_pi(n.a_, a_ty, q, BinderInfo::Default);
            let body = st.mk_pi(n.r_, r, body, BinderInfo::Default);
            st.mk_pi(n.alpha, sort_u, body, BinderInfo::Implicit)
        }
        QuotKind::Lift => {
            // {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β)
            //   → (∀ a b : α, r a b → f a = f b) → @Quot α r → β
            if ps.len() < 2 {
                return reject("Quot.lift needs two universe parameters");
            }
            let v = st.mk_param(ps[1]);
            let sort_v = st.mk_sort(v);
            let lv = st.intern_levels(&[v]);
            let eq_c = st.mk_const(n.eq, lv);
            let r = rel_ty(st, 0);
            // under α r β: f : α → β  (α = #2, β = #0 → inside the arrow β = #1)
            let (b2, b1) = (bv(st, 2), bv(st, 1));
            let f_ty = st.mk_pi(n.a_, b2, b1, BinderInfo::Default);
            // under α r β f: sanity = (a b : α) → r a b → f a = f b
            // α = #3, r = #2, β = #1, f = #0; under a: α=#4; under a b: r=#4, β=#3, f=#2, a=#1, b=#0
            let (b3, b4) = (bv(st, 3), bv(st, 4));
            let (b0, b1_) = (bv(st, 0), bv(st, 1));
            let r_ab = st.mk_apps(b4, &[b1_, b0]);
            // under a b (r a b): β=#4, f=#3, a=#2, b=#1
            let (c4, c3, c2, c1) = (bv(st, 4), bv(st, 3), bv(st, 2), bv(st, 1));
            let fa = st.mk_app(c3, c2);
            let fb = st.mk_app(c3, c1);
            let eq_app = st.mk_apps(eq_c, &[c4, fa, fb]);
            let imp = st.mk_pi(n.a_, r_ab, eq_app, BinderInfo::Default);
            let in_b = st.mk_pi(n.b_, b4, imp, BinderInfo::Default);
            let sanity = st.mk_pi(n.a_, b3, in_b, BinderInfo::Default);
            // under α r β f sanity: @Quot α r → β  with α=#4, r=#3, β=#2; inside arrow β=#3
            let (d4, d3) = (bv(st, 4), bv(st, 3));
            let qar = st.mk_apps(quot_c, &[d4, d3]);
            let d3b = bv(st, 3);
            let last = st.mk_pi(n.a_, qar, d3b, BinderInfo::Default);
            let body = st.mk_pi(n.a_, sanity, last, BinderInfo::Default);
            let body = st.mk_pi(n.f_, f_ty, body, BinderInfo::Default);
            let body = st.mk_pi(n.beta, sort_v, body, BinderInfo::Implicit);
            let body = st.mk_pi(n.r_, r, body, BinderInfo::Implicit);
            st.mk_pi(n.alpha, sort_u, body, BinderInfo::Implicit)
        }
        QuotKind::Ind => {
            // {α : Sort u} {r : α → α → Prop} {β : @Quot α r → Prop}
            //   → (mk : ∀ a : α, β (@Quot.mk α r a)) → ∀ q : @Quot α r, β q
            let r = rel_ty(st, 0);
            let (b1, b0) = (bv(st, 1), bv(st, 0));
            let qar = st.mk_apps(quot_c, &[b1, b0]);
            let beta_ty = st.mk_pi(n.a_, qar, prop, BinderInfo::Default);
            // under α r β: mk ty = (a : α) → β (Quot.mk α r a): α=#2; under a: α=#3, r=#2, β=#1, a=#0
            let b2 = bv(st, 2);
            let (c3, c2, c1, c0) = (bv(st, 3), bv(st, 2), bv(st, 1), bv(st, 0));
            let mk_a = st.mk_apps(quot_mk_c, &[c3, c2, c0]);
            let beta_mk = st.mk_app(c1, mk_a);
            let all_quot = st.mk_pi(n.a_, b2, beta_mk, BinderInfo::Default);
            // under α r β mk: (q : @Quot α r) → β q : α=#3, r=#2, β=#1; under q: β=#2, q=#0
            let (d3, d2) = (bv(st, 3), bv(st, 2));
            let qq = st.mk_apps(quot_c, &[d3, d2]);
            let (e2, e0) = (bv(st, 2), bv(st, 0));
            let beta_q = st.mk_app(e2, e0);
            let last = st.mk_pi(n.q_, qq, beta_q, BinderInfo::Default);
            let body = st.mk_pi(n.mk_, all_quot, last, BinderInfo::Default);
            let body = st.mk_pi(n.beta, beta_ty, body, BinderInfo::Implicit);
            let body = st.mk_pi(n.r_, r, body, BinderInfo::Implicit);
            st.mk_pi(n.alpha, sort_u, body, BinderInfo::Implicit)
        }
    };
    Ok(ty)
}

/// `environment::add_quot` (kernel/quot.cpp): the four constants of the quotient package, as Lean's
/// kernel declares them (universe parameters `u`, and `v` for `Quot.lift`), once `Eq` is checked
/// to be the expected type (spec 014 FR15).
pub(crate) fn add_quot(tc: &mut dyn IndTc<'_>) -> R<Vec<ConstantInfo>> {
    tc.set_safety(DefinitionSafety::Safe);
    check_eq_type(tc)?;
    let n = tc.names().clone();
    let u = tc.st().mk_name_str(NameId::ANONYMOUS, "u");
    let v = tc.st().mk_name_str(NameId::ANONYMOUS, "v");
    let mut out = Vec::with_capacity(4);
    for (kind, name, params) in [
        (QuotKind::Type, n.quot, vec![u]),
        (QuotKind::Ctor, n.quot_mk, vec![u]),
        (QuotKind::Lift, n.quot_lift, vec![u, v]),
        (QuotKind::Ind, n.quot_ind, vec![u]),
    ] {
        check_name(tc, name)?;
        let ty = quot_type(tc, kind, &params)?;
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

/// A quotient constant of an export must be exactly what `add_quot` declares.
pub(crate) fn check_quot(tc: &mut dyn IndTc<'_>, q: &QuotVal) -> R<()> {
    tc.set_safety(DefinitionSafety::Safe);
    check_eq_type(tc)?;
    let n = tc.names().clone();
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
    check_name(tc, q.cval.name)?;
    crate::inductive::check_duplicated_univ_params(tc, &q.cval.level_params)?;
    // The package's constants come after its `Quot` (their types name it), `Quot.ind` after
    // `Quot.mk` too (its type names it); `Quot.lift` may come before `Quot.mk`, as a
    // references-first order of the records puts it (slean-olean's, for leanchecker), since Lean
    // adds the four at once (spec 014 FR20).
    let needs: &[(NameId, QuotKind)] = match q.kind {
        QuotKind::Type => &[],
        QuotKind::Ctor | QuotKind::Lift => &[(n.quot, QuotKind::Type)],
        QuotKind::Ind => &[(n.quot, QuotKind::Type), (n.quot_mk, QuotKind::Ctor)],
    };
    for &(c, k) in needs {
        if !matches!(tc.find_const(c)?.as_deref(), Some(ConstantInfo::Quot(x)) if x.kind == k) {
            return reject(format!(
                "quotient declaration '{}' before the quotient package's '{}'",
                tc.st().name_to_string(q.cval.name),
                tc.st().name_to_string(c)
            ));
        }
    }
    let expected = quot_type(tc, q.kind, &q.cval.level_params.clone())?;
    if !expr_eqv(&*tc.st(), expected, q.cval.ty) {
        return reject(format!(
            "unexpected type for quotient declaration '{}'",
            tc.st().name_to_string(q.cval.name)
        ));
    }
    Ok(())
}

/// Checks an inductive block as an export states it: the block's types and constructors are
/// checked as Lean's kernel does, and every constant the kernel generates must equal (up to binder
/// names and binder infos) the one the export states, with no extra constants.
pub(crate) fn check_inductive_block(
    tc: &mut dyn IndTc<'_>,
    types: &[InductiveVal],
    ctors: &[ConstructorVal],
    recs: &[RecursorVal],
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
                    tc.st().name_to_string(cn)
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
    let generated = crate::inductive::add_inductive(tc, &decl)?;
    let mut exported: Vec<ConstantInfo> = Vec::new();
    exported.extend(types.iter().cloned().map(ConstantInfo::Induct));
    exported.extend(ctors.iter().cloned().map(ConstantInfo::Ctor));
    exported.extend(recs.iter().cloned().map(ConstantInfo::Rec));
    if generated.len() != exported.len() {
        return reject("the inductive block does not have the constants the kernel generates");
    }
    let st = tc.st();
    for g in &generated {
        let Some(e) = exported.iter().find(|e| e.name() == g.name()) else {
            return reject(format!(
                "the export lacks the generated constant '{}'",
                st.name_to_string(g.name())
            ));
        };
        if !same_constant(&*st, g, e) {
            return reject(format!(
                "the exported '{}' differs from the one the kernel generates",
                st.name_to_string(g.name())
            ));
        }
    }
    Ok(())
}

fn same_cval<T: Terms>(st: &T, a: &ConstantVal, b: &ConstantVal) -> bool {
    a.name == b.name && a.level_params == b.level_params && expr_eqv(st, a.ty, b.ty)
}

fn same_constant<T: Terms>(st: &T, g: &ConstantInfo, e: &ConstantInfo) -> bool {
    match (g, e) {
        (ConstantInfo::Induct(a), ConstantInfo::Induct(b)) => {
            same_cval(st, &a.cval, &b.cval)
                && a.num_params == b.num_params
                && a.num_indices == b.num_indices
                && a.all == b.all
                && a.ctors == b.ctors
                && a.num_nested == b.num_nested
                && a.is_rec == b.is_rec
                && a.is_unsafe == b.is_unsafe
                && a.is_reflexive == b.is_reflexive
        }
        (ConstantInfo::Ctor(a), ConstantInfo::Ctor(b)) => {
            same_cval(st, &a.cval, &b.cval)
                && a.induct == b.induct
                && a.cidx == b.cidx
                && a.num_params == b.num_params
                && a.num_fields == b.num_fields
                && a.is_unsafe == b.is_unsafe
        }
        (ConstantInfo::Rec(a), ConstantInfo::Rec(b)) => {
            same_cval(st, &a.cval, &b.cval)
                && a.all == b.all
                && a.num_params == b.num_params
                && a.num_indices == b.num_indices
                && a.num_motives == b.num_motives
                && a.num_minors == b.num_minors
                && a.k == b.k
                && a.is_unsafe == b.is_unsafe
                && a.rules.len() == b.rules.len()
                && a.rules.iter().zip(&b.rules).all(|(x, y)| {
                    x.ctor == y.ctor && x.nfields == y.nfields && expr_eqv(st, x.rhs, y.rhs)
                })
        }
        _ => false,
    }
}

/// Checks the declaration `d` whose constants Lean's kernel generates: an inductive block, or a
/// constant of the quotient package.
pub(crate) fn check_generated(tc: &mut dyn IndTc<'_>, d: &ExportDecl) -> R<()> {
    match d {
        ExportDecl::Inductive { types, ctors, recs } => {
            check_inductive_block(tc, types, ctors, recs)
        }
        ExportDecl::Constant(ConstantInfo::Quot(q)) => check_quot(tc, q),
        ExportDecl::Constant(_) => reject("a constant whose kernel check generates no constants"),
    }
}
