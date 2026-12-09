//! Port of part of Lean v4.36.0's `src/Lean/PrettyPrinter/Delaborator/Basic.lean` (Copyright
//! Microsoft Corporation, Apache 2.0) on lean-obj's safe API: the delaborator's expression kinds,
//! per-position options, position annotations and the omission tests the main loop runs at every
//! step.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{
    Name, NameApi, SourceInfo, SourceInfoApi, Syntax, TSyntax, TSyntaxApi,
};
use lean_types::lean::data::options::Options;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::pretty_printer::delaborator::basic::{
    ContextApi, OmissionReason, OmissionReasonView,
};
use lean_types::lean::sub_expr::SubExprApi;
use lean_types::monad::DelabM;
use lean_types::prelude::*;

type Exception = lean_types::lean::exception::Exception;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `n₁ ++ n₂` on names.
fn append(a: Name, b: &Name) -> Name {
    lean_calls::init::prelude::name_append(a, b.clone())
}

/// `getExpr`: the subexpression being delaborated.
pub fn get_expr(m: &DelabM<'_>) -> Expr {
    m.ctx().sub_expr().expr().clone()
}

/// `getPos`: its position.
pub fn get_pos(m: &DelabM<'_>) -> Nat {
    m.ctx().sub_expr().pos().clone()
}

/// `getExprKind`: the key the delaborators of the current expression are registered under.
pub fn expr_kind(e: &Expr) -> Name {
    match e.view() {
        ExprView::Bvar { .. } => name(&["bvar"]),
        ExprView::Fvar { .. } => name(&["fvar"]),
        ExprView::Mvar { .. } => name(&["mvar"]),
        ExprView::Sort { .. } => name(&["sort"]),
        ExprView::Const { decl_name, .. } => append(name(&["app"]), decl_name),
        ExprView::App { r#fn, .. } => {
            let f = lean_calls::lean::expr::get_app_fn(r#fn);
            match f.view() {
                ExprView::Const { decl_name, .. } => append(name(&["app"]), decl_name),
                _ => name(&["app"]),
            }
        }
        ExprView::Lam { .. } => name(&["lam"]),
        ExprView::ForallE { .. } => name(&["forallE"]),
        ExprView::LetE { .. } => name(&["letE"]),
        ExprView::Lit { .. } => name(&["lit"]),
        ExprView::Mdata { data_0, .. } => {
            // `m.entries`: a one-entry map names its key
            let entries =
                lean_types::List::<lean_types::Prod<Name, Obj>>::cast_ref(data_0.as_obj());
            let mut it = entries.iter();
            match (it.next(), it.next()) {
                (Some(kv), None) => append(name(&["mdata"]), kv.fst()),
                _ => name(&["mdata"]),
            }
        }
        ExprView::Proj { .. } => name(&["proj"]),
    }
}

/// `getExprKind`.
pub fn get_expr_kind(m: &mut DelabM<'_>) -> Result<Name, Exception> {
    Ok(expr_kind(&get_expr(m)))
}

/// `getOptionsAtCurrPos`: the options, overridden by those set for the current position.
pub fn get_options_at_curr_pos(m: &mut DelabM<'_>) -> Result<Options, Exception> {
    use lean_containers::TreeMapExt;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let mut opts = m.inner().inner().ctx().to_cold().options().clone();
    let pos = get_pos(m);
    let per_pos: &lean_types::lean_std::data::tree_map::basic::TreeMap<Nat, Options> =
        m.ctx().options_per_pos();
    if let Some(over) = per_pos.get(|a, b| a.cmp(b), &pos) {
        // `for (k, v) in opts' do opts := opts.set k v`, over its name map in key order
        use lean_types::lean::data::options::OptionsApi;
        opts = lean_containers::tree_map::raw::foldl(over.map(), opts, |o, k, v| {
            lean_calls::lean::data::options::insert(
                o,
                Name::from_obj(k.clone()),
                Value::from_obj(v.clone()),
            )
        });
    }
    Ok(opts)
}

/// `annotatePos pos stx`: `stx` with synthetic source information at `pos`.
pub fn annotate_pos(pos: &Nat, stx: &Syntax) -> Syntax {
    let p = lean_types::init::prelude::PosRaw::from_obj(pos.clone().into_obj());
    let info = SourceInfo::synthetic(p.clone(), p, false);
    lean_calls::init::meta::defs::set_info(info, stx.clone())
}

/// `annotateCurPos stx`.
pub fn annotate_cur_pos(m: &mut DelabM<'_>, stx: TSyntax) -> Result<TSyntax, Exception> {
    Ok(TSyntax::mk(annotate_pos(&get_pos(m), stx.raw())))
}

/// `OmissionReason.toString`.
pub fn omission_reason_to_string(r: &OmissionReason) -> String {
    match r.view() {
        OmissionReasonView::Deep => "Term omitted due to its depth (see option `pp.deepTerms`).".to_owned(),
        OmissionReasonView::Proof => "Proof omitted (see option `pp.proofs`).".to_owned(),
        OmissionReasonView::MaxSteps => "Term omitted due to reaching the maximum number of steps allowed for pretty printing this expression (see option `pp.maxSteps`).".to_owned(),
        OmissionReasonView::String { s } => s.as_str().to_owned(),
    }
}

/// `isShallowExpression threshold e`: the expression's approximate depth is at most the threshold
/// (capped at 254, below the depth field's saturation).
pub fn is_shallow_expression(threshold: &Nat, e: &Expr) -> bool {
    let t = threshold.to_u64().unwrap_or(u64::MAX).min(254);
    u64::from(lean_calls::lean::expr::expr_approx_depth(e)) <= t
}

/// `Expr.isAtomic`.
fn is_atomic(e: &Expr) -> bool {
    matches!(
        e.view(),
        ExprView::Const { .. }
            | ExprView::Sort { .. }
            | ExprView::Bvar { .. }
            | ExprView::Lit { .. }
            | ExprView::Mvar { .. }
            | ExprView::Fvar { .. }
    )
}

/// `shouldOmitExpr e`: past `pp.deepTerms.threshold`, terms deeper than the shrinking threshold are
/// omitted.
pub fn should_omit_expr(m: &mut DelabM<'_>, e: &Expr) -> Result<bool, Exception> {
    if is_atomic(e) {
        return Ok(false);
    }
    let opts = get_options_at_curr_pos(m)?;
    if crate::delab_options::get_pp_deep_terms(&opts) {
        return Ok(false);
    }
    let depth = m.ctx().depth().to_u64().unwrap_or(u64::MAX);
    let threshold = crate::delab_options::get_pp_deep_terms_threshold(&opts)
        .to_u64()
        .unwrap_or(u64::MAX);
    let excess = depth.saturating_sub(threshold);
    let t = (threshold / 4).saturating_sub(excess);
    Ok(excess > 0 && !is_shallow_expression(&Nat::from_u64(t), e))
}

/// `HoleIterator.next iter`.
pub fn hole_iterator_next(curr: &Nat, top: &Nat) -> (Nat, Nat) {
    // `SubExpr.Pos.maxChildren` (Lean/SubExpr.lean)
    let max_children = Nat::small(4);
    if curr.add(&Nat::small(1)) == *top {
        (Nat::small(2).mul(top), max_children.mul(top))
    } else {
        (curr.add(&Nat::small(1)), top.clone())
    }
}

/// Port entries of `Lean.PrettyPrinter.Delaborator.Basic`, with abi-gen's signatures.
pub mod entries {
    use super::*;
    use lean_types::lean::pretty_printer::delaborator::sub_expr::{HoleIterator, HoleIteratorApi};

    /// `getExprKind`.
    pub fn get_expr_kind(m: &mut DelabM<'_>) -> Result<Name, Exception> {
        super::get_expr_kind(m)
    }
    /// `getOptionsAtCurrPos`.
    pub fn get_options_at_curr_pos(m: &mut DelabM<'_>) -> Result<Options, Exception> {
        super::get_options_at_curr_pos(m)
    }
    /// `annotatePos`.
    pub fn annotate_pos(pos: Nat, stx: TSyntax) -> TSyntax {
        TSyntax::mk(super::annotate_pos(&pos, stx.raw()))
    }
    /// `annotateCurPos`.
    pub fn annotate_cur_pos(m: &mut DelabM<'_>, stx: TSyntax) -> Result<TSyntax, Exception> {
        super::annotate_cur_pos(m, stx)
    }
    /// `OmissionReason.toString`.
    pub fn omission_reason_to_string(r: &OmissionReason) -> LString {
        LString::new(&super::omission_reason_to_string(r))
    }
    /// `isShallowExpression`.
    pub fn is_shallow_expression(threshold: &Nat, e: &Expr) -> bool {
        super::is_shallow_expression(threshold, e)
    }
    /// `shouldOmitExpr`.
    pub fn should_omit_expr(m: &mut DelabM<'_>, e: &Expr) -> Result<bool, Exception> {
        super::should_omit_expr(m, e)
    }
    /// `SubExpr.HoleIterator.next`.
    pub fn hole_iterator_next(it: HoleIterator) -> HoleIterator {
        let (curr, top) = super::hole_iterator_next(it.curr(), it.top());
        HoleIterator::mk(curr, top)
    }
}

// ---------------------------------------------------------------------------------------------
// Omissions

/// `addOmissionInfo pos stx e reason`: the term info of an omission, its reason as docstring.
pub fn add_omission_info(
    m: &mut DelabM<'_>,
    pos: Nat,
    stx: Syntax,
    e: Expr,
    reason: &OmissionReason,
) -> Result<Obj, Exception> {
    let doc = LString::new(&omission_reason_to_string(reason));
    lean_calls::lean::pretty_printer::delaborator::basic::add_delab_term_info(
        m,
        pos,
        stx,
        e,
        false,
        lean_types::Option::none(),
        lean_types::Option::some(doc),
        lean_types::Option::none(),
        false,
    )
}

/// `omission reason`: `⋯`, annotated at the current position with the reason.
pub fn omission(m: &mut DelabM<'_>, reason: &OmissionReason) -> Result<TSyntax, Exception> {
    use lean_types::init::prelude::SyntaxApi;
    use lean_types::lean::core_m::ContextApi as _;
    let r = m.inner().inner().ctx().r#ref().clone();
    let info = lean_calls::init::prelude::from_ref(&r, false);
    let dots = Syntax::atom(info.clone(), LString::new("⋯"));
    let stx = Syntax::node(
        info,
        name(&["Lean", "Parser", "Term", "omission"]),
        lean_obj::LArray::from_vec(vec![dots]),
    );
    let stx = annotate_cur_pos(m, TSyntax::mk(stx))?;
    let pos = get_pos(m);
    let e = get_expr(m);
    add_omission_info(m, pos, stx.raw().clone(), e, reason)?;
    Ok(stx)
}

/// Port entries of the omission functions.
pub mod entries2 {
    use super::*;

    /// `omission`.
    pub fn omission(m: &mut DelabM<'_>, reason: &OmissionReason) -> Result<TSyntax, Exception> {
        super::omission(m, reason)
    }
    /// `addOmissionInfo`.
    pub fn add_omission_info(
        m: &mut DelabM<'_>,
        pos: Nat,
        stx: Syntax,
        e: Expr,
        reason: &OmissionReason,
    ) -> Result<Obj, Exception> {
        super::add_omission_info(m, pos, stx, e, reason)
    }
}
