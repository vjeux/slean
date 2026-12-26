//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/Filter.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): `grind_filter` syntax elaborated to `Grind.Filter`s.
//!
//! The quotation patterns are matched on the parser's node kinds (`grind_filter_&&_`, ...).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::m;
use crate::tactic::syntax::{arg, is_ident, is_of_kind};
use crate::tactic_meta::grind_elab::runtime::stx_kind as kind;
use crate::tactic_meta::grind_elab::runtime::{Res, term, throw_error_at};
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::expr::ExprView;
use lean_types::lean::meta::tactic::grind::filter::{Filter, FilterApi};
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;

names! {
    K_IDENT = "Lean.Parser.Tactic.Grind.grind_filter_";
    K_AND = "Lean.Parser.Tactic.Grind.«grind_filter_&&_»";
    K_OR = "Lean.Parser.Tactic.Grind.«grind_filter_||_»";
    K_NOT = "Lean.Parser.Tactic.Grind.grind_filter!_";
    K_PAREN = "Lean.Parser.Tactic.Grind.«grind_filter(_)»";
    K_GEN_EQ = "Lean.Parser.Tactic.Grind.«grind_filterGen=_»";
    K_GEN_GT = "Lean.Parser.Tactic.Grind.«grind_filterGen>_»";
    K_GEN_GE_U = "Lean.Parser.Tactic.Grind.«grind_filterGen≥_»";
    K_GEN_GE = "Lean.Parser.Tactic.Grind.«grind_filterGen>=_»";
    K_GEN_LE_U = "Lean.Parser.Tactic.Grind.«grind_filterGen≤_»";
    K_GEN_LE = "Lean.Parser.Tactic.Grind.«grind_filterGen<=_»";
    K_GEN_LT = "Lean.Parser.Tactic.Grind.«grind_filterGen<_»";
    K_GEN_NE = "Lean.Parser.Tactic.Grind.«grind_filterGen!=_»";
    K_NUM = "num";
}

/// `elabFilter filter?`: `.true` without a filter.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.elabFilter", boxed)]
pub fn elab_filter(t: &mut GrindTacticM<'_>, filter: lean_types::Option<TSyntax>) -> Res<Filter> {
    let Some(f) = filter.get().cloned() else {
        return Ok(Filter::r#true());
    };
    elab_filter_go(t, &Syntax::from_obj(f.into_obj()))
}

/// `.gen fun x => cmp x n`.
fn gen_filter(n: Nat, cmp: fn(&Nat, &Nat) -> bool) -> Filter {
    let pred = Closure::from_fn_with(vec![n.into_obj()], 1, move |caps, mut args| {
        let x = Nat::from_obj(args.remove(0));
        Obj::boxed(cmp(&x, Nat::cast_ref(&caps[0])) as usize)
    });
    Filter::r#gen(pred.into_obj())
}

/// `elabFilter.go filter`.
pub fn elab_filter_go(t: &mut GrindTacticM<'_>, filter: &Syntax) -> Res<Filter> {
    let k = kind(filter);
    let id = arg(filter, 0);
    if &k == K_IDENT.get() && is_ident(&id) {
        let r = crate::elab::term::term_elab_m::resolve_id_q(
            term(t),
            id.clone(),
            LString::new("term"),
            false,
        )?;
        return match r.get().map(|e| e.view()) {
            Some(ExprView::Const { decl_name, .. }) => Ok(Filter::r#const(decl_name.clone())),
            Some(ExprView::Fvar { fvar_id }) => Ok(Filter::fvar(fvar_id.clone())),
            _ => throw_error_at(t, &id, m!("invalid identifier")),
        };
    }
    if &k == K_AND.get() {
        let a = elab_filter_go(t, &arg(filter, 0))?;
        let b = elab_filter_go(t, &arg(filter, 2))?;
        return Ok(Filter::and(a, b));
    }
    if &k == K_OR.get() {
        let a = elab_filter_go(t, &arg(filter, 0))?;
        let b = elab_filter_go(t, &arg(filter, 2))?;
        return Ok(Filter::or(a, b));
    }
    if &k == K_NOT.get() {
        return Ok(Filter::not(elab_filter_go(t, &arg(filter, 1))?));
    }
    if &k == K_PAREN.get() {
        return elab_filter_go(t, &arg(filter, 1));
    }
    let gens: [(&Name, fn(&Nat, &Nat) -> bool); 8] = [
        (K_GEN_EQ.get(), |x, n| x == n),
        (K_GEN_GT.get(), |x, n| x > n),
        (K_GEN_GE_U.get(), |x, n| x >= n),
        (K_GEN_GE.get(), |x, n| x >= n),
        (K_GEN_LE_U.get(), |x, n| x <= n),
        (K_GEN_LE.get(), |x, n| x <= n),
        (K_GEN_LT.get(), |x, n| x < n),
        (K_GEN_NE.get(), |x, n| x != n),
    ];
    let num = arg(filter, 2);
    for (gk, cmp) in gens {
        if &k == gk && is_of_kind(&num, K_NUM.get()) {
            let num = slean_init::core_data::init::meta::defs::syntax_to_nat(&num);
            return Ok(gen_filter(num, cmp));
        }
    }
    crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax()
}

/// The export of `elabFilter.go` (the syntax owned).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Filter.0.Lean.Elab.Tactic.Grind.elabFilter.go",
    boxed
)]
pub fn entry_elab_filter_go(t: &mut GrindTacticM<'_>, filter: TSyntax) -> Res<Filter> {
    elab_filter_go(t, &Syntax::from_obj(filter.into_obj()))
}
