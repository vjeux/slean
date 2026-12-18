//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/SimpCongrTheorems.lean` (Copyright
//! Microsoft Corporation, Apache 2.0) on SAFETY.md's safe API: the user congruence theorems
//! (`@[congr]`): lookup, insertion by priority and `mkSimpCongrTheorem`. The extension
//! (`congrExtension`, `addSimpCongrTheorem`, `getSimpCongrTheorems`) stays compiled.

use crate::core::rt::message::indent_expr;
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use lean_types::lean::meta::tactic::simp::simp_congr_theorems::{
    SimpCongrTheorem, SimpCongrTheoremApi, SimpCongrTheorems, SimpCongrTheoremsApi,
};
use slean_rt::containers::SMapExt as _;

/// `SimpCongrTheorems.get d declName`.
pub fn get(d: &SimpCongrTheorems, decl_name: &Name) -> List<SimpCongrTheorem> {
    match d.lemmas().find(decl_name) {
        None => List::nil(),
        Some(cs) => cs.clone(),
    }
}

/// `addSimpCongrTheoremEntry d e`.
pub fn add_simp_congr_theorem_entry(
    d: SimpCongrTheorems,
    e: SimpCongrTheorem,
) -> SimpCongrTheorems {
    let lemmas = d.lemmas().clone();
    let es = match lemmas.find(e.fun_name()) {
        None => List::cons(e.clone(), List::nil()),
        Some(es) => insert(&e, es),
    };
    let lemmas = lemmas.insert(e.fun_name().clone(), es);
    SimpCongrTheorems::mk(lemmas)
}

/// `addSimpCongrTheoremEntry.insert`: before the first theorem of lower or equal priority.
fn insert(e: &SimpCongrTheorem, es: &List<SimpCongrTheorem>) -> List<SimpCongrTheorem> {
    let items: Vec<SimpCongrTheorem> = es.iter().cloned().collect();
    let mut i = 0;
    while i < items.len() && !(e.priority() >= items[i].priority()) {
        i += 1;
    }
    let mut out = List::nil();
    for x in items[i..].iter().rev() {
        out = List::cons(x.clone(), out);
    }
    out = List::cons(e.clone(), out);
    for x in items[..i].iter().rev() {
        out = List::cons(x.clone(), out);
    }
    out
}

fn mvar_id(e: &Expr) -> Option<&MVarId> {
    match e.view() {
        ExprView::Mvar { mvar_id } => Some(mvar_id),
        _ => None,
    }
}

fn contains(set: &[MVarId], id: &MVarId) -> bool {
    set.iter().any(|x| x.name() == id.name())
}

/// `e.collectMVars`'s metavariables, added to `set`.
fn collect_mvars(e: &Expr, set: &mut Vec<MVarId>) {
    if !e.has_mvar() {
        return;
    }
    match e.view() {
        ExprView::Proj { r#struct, .. } => collect_mvars(r#struct, set),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => {
            collect_mvars(binder_type, set);
            collect_mvars(body, set);
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            collect_mvars(r#type, set);
            collect_mvars(value, set);
            collect_mvars(body, set);
        }
        ExprView::App { r#fn, arg } => {
            collect_mvars(r#fn, set);
            collect_mvars(arg, set);
        }
        ExprView::Mdata { expr, .. } => collect_mvars(expr, set),
        ExprView::Mvar { mvar_id } => {
            if !contains(set, mvar_id) {
                set.push(mvar_id.clone());
            }
        }
        _ => {}
    }
}

/// `mkSimpCongrTheorem.onlyMVarsAt t mvarSet`: no metavariable of `t` outside `mvarSet`.
fn only_mvars_at(t: &Expr, set: &[MVarId]) -> bool {
    if !t.has_mvar() {
        return true;
    }
    match t.view() {
        ExprView::Mvar { mvar_id } => contains(set, mvar_id),
        ExprView::Proj { r#struct, .. } => only_mvars_at(r#struct, set),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => only_mvars_at(binder_type, set) && only_mvars_at(body, set),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => only_mvars_at(r#type, set) && only_mvars_at(value, set) && only_mvars_at(body, set),
        ExprView::App { r#fn, arg } => only_mvars_at(r#fn, set) && only_mvars_at(arg, set),
        ExprView::Mdata { expr, .. } => only_mvars_at(expr, set),
        _ => true,
    }
}

fn throw_error<T>(m: &mut MetaM<'_>, msg: MessageData) -> MetaResult<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

fn eq_or_iff(e: &Expr) -> Option<(Expr, Expr)> {
    crate::data::util::recognizers::eq_or_iff_q(e)
        .get()
        .map(|p| (p.fst().clone(), p.snd().clone()))
}

fn num(n: usize) -> MessageData {
    crate::core::rt::message::of_text(&n.to_string())
}

/// `mkSimpCongrTheorem declName prio`.
pub fn mk_simp_congr_theorem(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    prio: Nat,
) -> MetaResult<SimpCongrTheorem> {
    use lean_types::lean::declaration::ConstantValApi as _;
    m.with_transparency(TransparencyMode::Reducible, |m| {
        let cinfo = crate::meta::imports::get_const_val(m, decl_name.clone())?;
        let us = cinfo
            .level_params()
            .iter()
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .fold(List::nil(), |l, n| List::cons(Level::param(n.clone()), l));
        let c = Expr::r#const(decl_name.clone(), us);
        let ct = m.infer_type(c)?;
        let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(m, ct, lean_types::Option::none(), lean_types::lean::metavar_context::MetavarKind::from_repr(0))?;
        let xs: Vec<Expr> = r.fst().iter().cloned().collect();
        let bis: Vec<BinderInfo> = r.snd().fst().iter().map(|b| b.get()).collect();
        let ty = r.snd().snd().clone();
        let Some((lhs, rhs)) = eq_or_iff(&ty) else {
            return throw_error(m, m!("Invalid `congr` theorem: Theorem is not an equality or iff", indent_expr(&ty)));
        };
        let (lhs_fn, lhs_args) = (lhs.get_app_fn(), lhs.get_app_args());
        let (rhs_fn, rhs_args) = (rhs.get_app_fn(), rhs.get_app_args());
        let same = match (lhs_fn.view(), rhs_fn.view()) {
            (ExprView::Const { decl_name: a, .. }, ExprView::Const { decl_name: b, .. }) => {
                a == b && lhs_args.len() == rhs_args.len()
            }
            _ => false,
        };
        if !same {
            return throw_error(m, m!("Invalid `congr` theorem: The left- and right-hand sides of the equality are not applications of the same function", indent_expr(&ty)));
        }
        let fun_name = lhs_fn.const_name().cloned().expect("a constant");
        let mut found: Vec<MVarId> = Vec::new();
        for a in lhs_args.iter() {
            collect_mvars(a, &mut found);
        }
        let mut hypotheses_pos: Vec<Nat> = Vec::new();
        for (i, (x, bi)) in xs.iter().zip(bis.iter()).enumerate() {
            let x_id = mvar_id(x).cloned().expect("a metavariable");
            if *bi == BinderInfo::Default && !contains(&found, &x_id) {
                let xt = m.infer_type(x.clone())?;
                let found_now = found.clone();
                let rhs_fn_q = m.forall_telescope_reducing(xt, false, false, |m, ys, x_type| {
                    let Some((x_lhs, x_rhs)) = eq_or_iff(&x_type) else {
                        return Ok(None);
                    };
                    for (j, y) in ys.iter().enumerate() {
                        let y_type = m.infer_type(y.clone())?;
                        if !only_mvars_at(&y_type, &found_now) {
                            return throw_error(m, m!("Invalid `congr` theorem: Argument #", num(j + 1), " of parameter #", num(i + 1), " contains unresolved parameter", indent_expr(&y_type)));
                        }
                    }
                    if !only_mvars_at(&x_lhs, &found_now) {
                        return throw_error(m, m!("Invalid `congr` theorem: Parameter #", num(i + 1), " is not a valid hypothesis because its left-hand side contains unresolved parameters", indent_expr(&x_lhs)));
                    }
                    let x_rhs_fn = x_rhs.get_app_fn();
                    let Some(rid) = mvar_id(&x_rhs_fn).cloned() else {
                        return throw_error(m, m!("Invalid `congr` theorem: Parameter #", num(i + 1), " is not a valid hypothesis because its right-hand side head is not a metavariable", indent_expr(&x_rhs)));
                    };
                    if contains(&found_now, &rid) {
                        return throw_error(m, m!("Invalid `congr` theorem: Parameter #", num(i + 1), " is not a valid hypothesis because its right-hand side head was already resolved", indent_expr(&x_rhs)));
                    }
                    for arg in x_rhs.get_app_args().iter() {
                        if !matches!(arg.view(), ExprView::Fvar { .. }) {
                            return throw_error(m, m!("Invalid `congr` theorem: Parameter #", num(i + 1), " is not a valid hypothesis because its right-hand side argument is not a local variable", indent_expr(&x_rhs)));
                        }
                    }
                    Ok(Some(rid))
                })?;
                if let Some(rid) = rhs_fn_q {
                    if !contains(&found, &x_id) {
                        found.push(x_id.clone());
                    }
                    if !contains(&found, &rid) {
                        found.push(rid);
                    }
                    hypotheses_pos.push(Nat::small(i));
                }
            }
        }
        Ok(SimpCongrTheorem::mk(decl_name.clone(), fun_name, LArray::from_vec(hypotheses_pos), prio))
    })
}

/// `addSimpCongrTheorem declName attrKind prio`: the theorem's congruence lemma added to the
/// congruence extension at the attribute kind.
pub fn add_simp_congr_theorem(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    attr_kind: u8,
    prio: Nat,
) -> MetaResult<()> {
    let lemma = mk_simp_congr_theorem(m, decl_name, prio)?;
    crate::simp::attr::ext_add_entry(
        m,
        crate::lean_globals::lean::meta::tactic::simp::simp_congr_theorems::CONGR_EXTENSION.get(),
        lemma,
        attr_kind,
    );
    Ok(())
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    /// `addSimpCongrTheorem declName attrKind prio`.
    #[lean_obj::lean_export("Lean.Meta.addSimpCongrTheorem", boxed, repr(x1 = u8))]
    pub fn add_simp_congr_theorem(
        m: &mut MetaM<'_>,
        decl_name: Name,
        attr_kind: lean_types::lean::attributes::AttributeKind,
        prio: Nat,
    ) -> MetaResult<()> {
        super::add_simp_congr_theorem(m, &decl_name, attr_kind as u8, prio)
    }

    /// `getSimpCongrTheorems`: the congruence extension's state in the current environment.
    #[lean_obj::lean_export("Lean.Meta.getSimpCongrTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_simp_congr_theorems_core(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
    ) -> Result<
        lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorems,
        lean_types::lean::exception::Exception,
    > {
        use crate::core::rt::core_m::CoreOps as _;
        use lean_obj::Value as _;
        use lean_types::lean::environment::EnvExtensionApi as _;
        use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
        let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
            lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorem,
            lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorem,
            lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorems,
        >::cast_ref(
            crate::lean_globals::lean::meta::tactic::simp::simp_congr_theorems::CONGR_EXTENSION
                .get(),
        );
        let async_mode = ext.ext().to_env_extension().async_mode().clone();
        Ok(crate::core::rt::compat::scoped_ext_get_state(
            crate::lean_globals::lean::meta::tactic::simp::simp_congr_theorems::INST_INHABITED_SIMP_CONGR_THEOREMS.get(),
            ext,
            m.env(),
            &async_mode,
            false,
        ))
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.SimpCongrTheorems.get", boxed)]
    pub fn get(d: &SimpCongrTheorems, n: &Name) -> List<SimpCongrTheorem> {
        super::get(d, n)
    }
    #[lean_obj::lean_export("Lean.Meta.addSimpCongrTheoremEntry")]
    pub fn add_simp_congr_theorem_entry(
        d: SimpCongrTheorems,
        e: SimpCongrTheorem,
    ) -> SimpCongrTheorems {
        super::add_simp_congr_theorem_entry(d, e)
    }
    #[lean_obj::lean_export("Lean.Meta.mkSimpCongrTheorem", boxed)]
    pub fn mk_simp_congr_theorem(
        m: &mut MetaM<'_>,
        n: Name,
        prio: Nat,
    ) -> MetaResult<SimpCongrTheorem> {
        super::mk_simp_congr_theorem(m, &n, prio)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "simp_congr_theorems/derived.rs"]
pub mod derived;
