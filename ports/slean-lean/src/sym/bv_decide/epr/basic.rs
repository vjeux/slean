//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/EPR/Basic.lean` (Copyright (c) 2026
//! Lean FRO, LLC, Apache 2.0): many-sorted EPR problems and their `BitVec` encoding (the types
//! are lean-types' `epr::basic`), and the instantiation of quantified facts.

use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    QuantifiedFact, QuantifiedFactApi, SortInfo, SortInfoApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi};
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `SortInfo.card info`: the number of elements of the sort.
pub fn sort_info_card(info: &SortInfo) -> usize {
    info.elements().len()
}

/// `SortInfo.default info`: the sort's first element (`elements[0]!`).
pub fn sort_info_default(info: &SortInfo) -> Expr {
    match info.elements().get(0) {
        Some(e) => e.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            default_expr()
        }
    }
}

/// `(default : Expr)`.
pub fn default_expr() -> Expr {
    crate::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone()
}

/// `BvSortInfo.bvType info`: `BitVec info.width`.
pub fn bv_type(width: &Nat) -> Expr {
    Expr::app(
        Expr::r#const(crate::sym::names::make("BitVec"), lean_types::List::nil()),
        crate::data::vocab::expr::mk_nat_lit(width.clone()),
    )
}

/// `QuantifiedFact.instantiateType fact args`: the fact's body under its `boundSorts.size`
/// leading quantifiers, instantiated with `args`.
pub fn instantiate_type(fact: &QuantifiedFact, args: &[Expr]) -> Expr {
    let body = crate::data::vocab::expr::get_forall_body_max_depth(
        Nat::from_u64(fact.bound_sorts().len() as u64),
        fact.hyp().r#type(),
    );
    crate::meta::imports::instantiate_rev_range_slice(&body, 0, args.len(), args)
}

/// `QuantifiedFact.instantiateParts fact args`: the instantiated fact's guards (one implication
/// premise per argument) and its conclusion.
pub fn instantiate_parts(fact: &QuantifiedFact, args: &[Expr]) -> (Vec<Expr>, Expr) {
    let mut ty = instantiate_type(fact, args);
    let mut guards = Vec::with_capacity(args.len());
    for _ in args {
        let ExprView::ForallE {
            binder_type, body, ..
        } = ty.view()
        else {
            break;
        };
        let (dom, body) = (binder_type.clone(), body.clone());
        guards.push(dom);
        ty = body;
    }
    if crate::data::vocab::expr::has_loose_bvars(&ty) {
        // `assert!`: the panic, then `default`.
        crate::sym::sym_m::lean_panic(
            "PANIC at Lean.Meta.Tactic.BVDecide.EPR.QuantifiedFact.instantiateParts Lean.Meta.Tactic.BVDecide.EPR.Basic:109:2: assertion violation: !type.hasLooseBVars\n  ",
        );
        return (Vec::new(), default_expr());
    }
    (guards, ty)
}

/// `QuantifiedFact.instantiate fact args`: the fact instantiated with `args` as a hypothesis
/// named `<name>.inst`, its type shared.
pub fn instantiate(s: &mut SymM<'_>, fact: &QuantifiedFact, args: &[Expr]) -> Res<Hyp> {
    let hyp = fact.hyp();
    let name = slean_init::core_data::init::prelude::name_append(
        hyp.name().clone(),
        Name::str(Name::anonymous(), lean_obj::LString::new("inst")),
    );
    let ty = crate::sym::sym_m::share_common(s, instantiate_type(fact, args))?;
    let value = args
        .iter()
        .fold(hyp.value().clone(), |f, a| Expr::app(f, a.clone()));
    Ok(Hyp::mk(name, ty, value, hyp.source().clone()))
}

// ----- C entries

/// `QuantifiedFact.instantiateType fact args`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.QuantifiedFact.instantiateType", boxed)]
pub fn entry_instantiate_type(fact: &QuantifiedFact, args: &LArray<Expr>) -> Expr {
    instantiate_type(fact, args.as_slice())
}

/// `QuantifiedFact.instantiateParts fact args`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.QuantifiedFact.instantiateParts", boxed)]
pub fn entry_instantiate_parts(
    fact: &QuantifiedFact,
    args: &LArray<Expr>,
) -> lean_types::Prod<LArray<Expr>, Expr> {
    let (guards, ty) = instantiate_parts(fact, args.as_slice());
    lean_types::Prod::new(LArray::from_vec(guards), ty)
}

/// `QuantifiedFact.instantiate fact args`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.QuantifiedFact.instantiate", boxed)]
pub fn entry_instantiate(s: &mut SymM<'_>, fact: &QuantifiedFact, args: &LArray<Expr>) -> Res<Hyp> {
    instantiate(s, fact, args.as_slice())
}

// ----- `SymM` lifts of the telescopes (`map2MetaM`): the binders opened in `MetaM`, then the
// continuation run in `SymM` under the local context they leave.

/// `k` under the local context and instances `lctx`/`insts`.
fn with_meta_context<R>(
    s: &mut SymM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    insts: LArray<lean_types::lean::metavar_context::LocalInstance>,
    k: impl FnOnce(&mut SymM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::basic::ContextApi;
    let meta_ctx = crate::core::rt::core_m::copy_of(s.inner().ctx())
        .with_lctx(lctx)
        .with_local_instances(insts);
    s.with_inner(|meta| meta.rebind(&meta_ctx), k)
}

/// `forallBoundedTelescope type maxFVars? k` at `SymM`.
pub fn sym_forall_bounded_telescope<R>(
    s: &mut SymM<'_>,
    ty: Expr,
    max_fvars: Option<usize>,
    k: impl FnOnce(&mut SymM<'_>, &[Expr], Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::basic::ContextApi;
    let (xs, body, lctx, insts) = s.inner_mut().forall_telescope_reducing_aux(
        ty,
        max_fvars,
        false,
        false,
        |mm, xs, body| {
            Ok((
                xs.to_vec(),
                body,
                mm.ctx().lctx().clone(),
                mm.ctx().local_instances().clone(),
            ))
        },
    )?;
    with_meta_context(s, lctx, insts, |s| k(s, &xs, body))
}

/// `withLocalDeclsDND decls k` at `SymM`: the declarations (default binder info) opened one
/// after the other.
pub fn sym_with_local_decls_dnd<R>(
    s: &mut SymM<'_>,
    decls: &[(Name, Expr)],
    k: impl FnOnce(&mut SymM<'_>, &[Expr]) -> Res<R>,
) -> Res<R> {
    type Opened = (
        Vec<Expr>,
        lean_types::lean::local_context::LocalContext,
        LArray<lean_types::lean::metavar_context::LocalInstance>,
    );
    fn open(
        mm: &mut lean_types::monad::MetaM<'_>,
        decls: &[(Name, Expr)],
        acc: Vec<Expr>,
    ) -> Res<Opened> {
        use crate::meta::basic::MetaOps;
        use lean_types::lean::meta::basic::ContextApi;
        if acc.len() < decls.len() {
            let (n, ty) = decls[acc.len()].clone();
            mm.with_local_decl(
                n,
                lean_types::lean::expr::BinderInfo::Default,
                ty,
                move |mm, x| {
                    let mut acc = acc;
                    acc.push(x);
                    open(mm, decls, acc)
                },
            )
        } else {
            Ok((
                acc,
                mm.ctx().lctx().clone(),
                mm.ctx().local_instances().clone(),
            ))
        }
    }
    let (xs, lctx, insts) = open(s.inner_mut(), decls, Vec::new())?;
    with_meta_context(s, lctx, insts, |s| k(s, &xs))
}
