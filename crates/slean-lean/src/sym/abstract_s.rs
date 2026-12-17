//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/AbstractS.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): abstracting free variables of maximally shared terms into de Bruijn
//! indices (`abstractFVarsRange`, `abstractFVarsPrefix`), and `mkLambdaFVarsS` and
//! `mkForallFVarsS` on top of them, skipping the subterms whose maximal free variable
//! (`Sym.State.maxFVar`) precedes the abstracted ones.
//!
//! Safe code over lean-types handles and lean-containers, calling compiled Lean through
//! lean-calls; its C entries are generated (`ports.txt`, `gen/exports.rs`).

use crate::sym::alpha_share_builder::{
    ShareCommon, lift_builder, mk_bvar_s, mk_forall_s, mk_lambda_s,
};
use crate::sym::replace_s::replace_s_prime;
use crate::sym::sym_m::{fvar_id_bang, lctx_index_bang, option_get_bang};
use lean_containers::PersistentHashMapExt;
use lean_obj::{LArray, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId};
use lean_types::lean::local_context::{LocalContext, LocalDecl, LocalDeclView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;
/// `Sym.State.maxFVar`.
type MaxFVar = PersistentHashMap<ExprPtr, LOption<FVarId>>;

/// `abstractFVarsCore e lctx maxFVar minFVarId toDeBruijn?` (inline): the free variables that
/// `to_de_bruijn` maps replaced by bound variables, skipping the subterms whose maximal free
/// variable precedes `min_fvar_id`.
pub fn abstract_fvars_core<B: ShareCommon>(
    b: &mut B,
    e: &Expr,
    lctx: &LocalContext,
    max_fvar: &MaxFVar,
    min_fvar_id: &FVarId,
    to_de_bruijn: impl Fn(&FVarId) -> Option<usize>,
) -> Result<Expr, B::Error> {
    let min_index = lctx_index_bang(lctx, min_fvar_id);
    replace_s_prime(b, e, |b, e, offset| match e.view() {
        ExprView::Fvar { fvar_id } => match to_de_bruijn(fvar_id) {
            Some(bidx) => Ok(Some(mk_bvar_s(b, Nat::small(offset + bidx))?)),
            None => Ok(Some(e.clone())),
        },
        ExprView::Lit { .. }
        | ExprView::Mvar { .. }
        | ExprView::Bvar { .. }
        | ExprView::Const { .. }
        | ExprView::Sort { .. } => Ok(Some(e.clone())),
        _ => {
            if !e.has_fvar() {
                return Ok(Some(e.clone()));
            }
            let Some(max_fvar_id) = max_fvar.find(&ExprPtr::mk(e.clone())).cloned() else {
                return Ok(None);
            };
            let max_fvar_id = option_get_bang(&max_fvar_id, || FVarId::mk(Name::anonymous()));
            let max_index = lctx_index_bang(lctx, &max_fvar_id);
            if max_index < min_index {
                Ok(Some(e.clone()))
            } else {
                Ok(None)
            }
        }
    })
}

/// `getLCtx` and `(← get).maxFVar`.
fn lctx_and_max_fvar(s: &SymM<'_>) -> (LocalContext, MaxFVar) {
    let lctx = s.inner().ctx().lctx().clone();
    let max_fvar = s.with_state(|st| MaxFVar::cast_ref(st.max_f_var()).clone());
    (lctx, max_fvar)
}

/// `abstractFVarsRange e start xs`: `xs[start:]` abstracted (`xs[xs.size-1]` is `#0`).
pub fn abstract_fvars_range(
    s: &mut SymM<'_>,
    e: &Expr,
    start: usize,
    xs: &LArray<Expr>,
) -> Res<Expr> {
    if !e.has_fvar() {
        return Ok(e.clone());
    }
    if start >= xs.len() {
        return Ok(e.clone());
    }
    let ids: Vec<FVarId> = xs.iter().map(fvar_id_bang).collect();
    let to_de_bruijn = |fvar_id: &FVarId| {
        let mut bidx = 0;
        let mut i = ids.len() - 1;
        loop {
            if ids[i] == *fvar_id {
                return Some(bidx);
            } else if i > start {
                bidx += 1;
                i -= 1;
            } else {
                return None;
            }
        }
    };
    let (lctx, max_fvar) = lctx_and_max_fvar(s);
    let min = ids[start].clone();
    lift_builder(s, |b| {
        abstract_fvars_core(b, e, &lctx, &max_fvar, &min, to_de_bruijn)
    })
}

/// `abstractFVarsPrefix e n xs`: `xs[0:n]` abstracted (`xs[n-1]` is `#0`).
pub fn abstract_fvars_prefix(s: &mut SymM<'_>, e: &Expr, n: usize, xs: &LArray<Expr>) -> Res<Expr> {
    if !e.has_fvar() {
        return Ok(e.clone());
    }
    let n = n.min(xs.len());
    if n == 0 {
        return Ok(e.clone());
    }
    let ids: Vec<FVarId> = xs.iter().take(n).map(fvar_id_bang).collect();
    let to_de_bruijn = |fvar_id: &FVarId| {
        let mut bidx = 0;
        let mut i = n - 1;
        loop {
            if ids[i] == *fvar_id {
                return Some(bidx);
            } else if i > 0 {
                bidx += 1;
                i -= 1;
            } else {
                return None;
            }
        }
    };
    let (lctx, max_fvar) = lctx_and_max_fvar(s);
    let min = ids[0].clone();
    lift_builder(s, |b| {
        abstract_fvars_core(b, e, &lctx, &max_fvar, &min, to_de_bruijn)
    })
}

/// `abstractFVars e xs` (`abstractFVarsRange e 0 xs`).
pub fn abstract_fvars(s: &mut SymM<'_>, e: &Expr, xs: &LArray<Expr>) -> Res<Expr> {
    abstract_fvars_range(s, e, 0, xs)
}

/// A declaration's user name, binder information and type.
fn decl_parts(d: &LocalDecl) -> (Name, BinderInfo, Expr) {
    match d.view() {
        LocalDeclView::Cdecl {
            user_name,
            r#type,
            bi,
            ..
        } => (user_name.clone(), bi, r#type.clone()),
        LocalDeclView::Ldecl {
            user_name, r#type, ..
        } => (user_name.clone(), BinderInfo::Default, r#type.clone()),
        LocalDeclView::_Phantom(..) => unreachable!(),
    }
}

/// `mkLambdaFVarsS xs e` and `mkForallFVarsS xs e`.
fn mk_binders_fvars_s(s: &mut SymM<'_>, xs: &LArray<Expr>, e: &Expr, lambda: bool) -> Res<Expr> {
    let mut b = abstract_fvars(s, e, xs)?;
    for i in (0..xs.len()).rev() {
        let x = xs.get(i).expect("in bounds");
        let decl =
            crate::meta::meta_basic::exports::fvar_id_get_decl(s.inner_mut(), fvar_id_bang(x))?;
        let (user_name, bi, ty) = decl_parts(&decl);
        let ty = abstract_fvars_prefix(s, &ty, i, xs)?;
        b = if lambda {
            mk_lambda_s(s, user_name, bi, ty, b)?
        } else {
            mk_forall_s(s, user_name, bi, ty, b)?
        };
    }
    Ok(b)
}

/// `mkLambdaFVarsS xs e`: like `mkLambdaFVars`, with the assumptions of `abstractFVars`.
pub fn mk_lambda_fvars_s(s: &mut SymM<'_>, xs: &LArray<Expr>, e: &Expr) -> Res<Expr> {
    mk_binders_fvars_s(s, xs, e, true)
}

/// `mkForallFVarsS xs e`: like `mkForallFVars`, with the assumptions of `abstractFVars`.
pub fn mk_forall_fvars_s(s: &mut SymM<'_>, xs: &LArray<Expr>, e: &Expr) -> Res<Expr> {
    mk_binders_fvars_s(s, xs, e, false)
}

// ----- C entries (the compiled signatures' argument forms)

/// `abstractFVarsRange e start xs`.
#[lean_obj::lean_export("Lean.Meta.Sym.abstractFVarsRange", boxed)]
pub fn entry_abstract_fvars_range(
    s: &mut SymM<'_>,
    e: Expr,
    start: Nat,
    xs: LArray<Expr>,
) -> Res<Expr> {
    abstract_fvars_range(s, &e, crate::sym::loose_bvars_s::small(&start), &xs)
}

/// `abstractFVarsPrefix e n xs`.
#[lean_obj::lean_export("Lean.Meta.Sym.abstractFVarsPrefix", boxed)]
pub fn entry_abstract_fvars_prefix(
    s: &mut SymM<'_>,
    e: Expr,
    n: Nat,
    xs: LArray<Expr>,
) -> Res<Expr> {
    abstract_fvars_prefix(s, &e, crate::sym::loose_bvars_s::small(&n), &xs)
}

/// `abstractFVars e xs`.
#[lean_obj::lean_export("Lean.Meta.Sym.abstractFVars", boxed)]
pub fn entry_abstract_fvars(s: &mut SymM<'_>, e: Expr, xs: LArray<Expr>) -> Res<Expr> {
    abstract_fvars(s, &e, &xs)
}

/// `mkLambdaFVarsS xs e`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkLambdaFVarsS", boxed)]
pub fn entry_mk_lambda_fvars_s(s: &mut SymM<'_>, xs: LArray<Expr>, e: Expr) -> Res<Expr> {
    mk_lambda_fvars_s(s, &xs, &e)
}

/// `mkForallFVarsS xs e`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkForallFVarsS", boxed)]
pub fn entry_mk_forall_fvars_s(s: &mut SymM<'_>, xs: LArray<Expr>, e: Expr) -> Res<Expr> {
    mk_forall_fvars_s(s, &xs, &e)
}
