//! Port of part of Lean v4.37.0's `src/Lean/PrettyPrinter/Delaborator/Basic.lean` (Copyright
//! Microsoft Corporation, Apache 2.0) on lean-obj's safe API: the delaborator's expression kinds,
//! per-position options, position annotations and the omission tests the main loop runs at every
//! step.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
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

/// `n₁ ++ n₂` on names.
fn append(a: Name, b: &Name) -> Name {
    slean_init::core_data::init::prelude::name_append(a, b.clone())
}

/// `getExpr`: the subexpression being delaborated.
pub fn get_expr(m: &DelabM<'_>) -> Expr {
    m.ctx().sub_expr().expr().clone()
}

/// `getPos`: its position.
pub fn get_pos(m: &DelabM<'_>) -> Nat {
    m.ctx().sub_expr().pos().clone()
}

/// The delaborator keys and node kinds this module names (closed terms in compiled Lean).
mod kinds {
    crate::static_name! {
        BVAR = "bvar"; FVAR = "fvar"; MVAR = "mvar"; SORT = "sort"; APP = "app"; LAM = "lam";
        FORALL_E = "forallE"; LET_E = "letE"; LIT = "lit"; MDATA = "mdata"; PROJ = "proj";
        DELAB = "Delab"; OMISSION = "Lean.Parser.Term.omission";
    }
}

/// `getExprKind`: the key the delaborators of the current expression are registered under.
pub fn expr_kind(e: &Expr) -> Name {
    match e.view() {
        ExprView::Bvar { .. } => kinds::BVAR.get().clone(),
        ExprView::Fvar { .. } => kinds::FVAR.get().clone(),
        ExprView::Mvar { .. } => kinds::MVAR.get().clone(),
        ExprView::Sort { .. } => kinds::SORT.get().clone(),
        ExprView::Const { decl_name, .. } => append(kinds::APP.get().clone(), decl_name),
        ExprView::App { r#fn, .. } => {
            let f = crate::data::vocab::expr::get_app_fn(r#fn);
            match f.view() {
                ExprView::Const { decl_name, .. } => append(kinds::APP.get().clone(), decl_name),
                _ => kinds::APP.get().clone(),
            }
        }
        ExprView::Lam { .. } => kinds::LAM.get().clone(),
        ExprView::ForallE { .. } => kinds::FORALL_E.get().clone(),
        ExprView::LetE { .. } => kinds::LET_E.get().clone(),
        ExprView::Lit { .. } => kinds::LIT.get().clone(),
        ExprView::Mdata { data_0, .. } => {
            // `m.entries`: a one-entry map names its key
            let entries =
                lean_types::List::<lean_types::Prod<Name, Obj>>::cast_ref(data_0.as_obj());
            let mut it = entries.iter();
            match (it.next(), it.next()) {
                (Some(kv), None) => append(kinds::MDATA.get().clone(), kv.fst()),
                _ => kinds::MDATA.get().clone(),
            }
        }
        ExprView::Proj { .. } => kinds::PROJ.get().clone(),
    }
}

/// `getExprKind`.
pub fn get_expr_kind(m: &mut DelabM<'_>) -> Result<Name, Exception> {
    Ok(expr_kind(&get_expr(m)))
}

/// `getOptionsAtCurrPos`: the options, overridden by those set for the current position.
pub fn get_options_at_curr_pos(m: &mut DelabM<'_>) -> Result<Options, Exception> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use slean_rt::containers::TreeMapExt;
    let mut opts = m.inner().inner().ctx().to_cold().options().clone();
    let pos = get_pos(m);
    let per_pos: &lean_types::lean_std::data::tree_map::basic::TreeMap<Nat, Options> =
        m.ctx().options_per_pos();
    if let Some(over) = per_pos.get(|a, b| a.cmp(b), &pos) {
        // `for (k, v) in opts' do opts := opts.set k v`, over its name map in key order
        use lean_types::lean::data::options::OptionsApi;
        opts = slean_rt::containers::tree_map::raw::foldl(over.map(), opts, |o, k, v| {
            crate::data::data::options::insert(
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
    slean_init::core_data::init::meta::defs::syntax_set_info(info, stx.clone())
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
    u64::from(crate::data::vocab::expr::approx_depth(e)) <= t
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
    if crate::pp::delab_options::get_pp_deep_terms(&opts) {
        return Ok(false);
    }
    let depth = m.ctx().depth().to_u64().unwrap_or(u64::MAX);
    let threshold = crate::pp::delab_options::get_pp_deep_terms_threshold(&opts)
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
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.getExprKind", boxed)]
    pub fn get_expr_kind(m: &mut DelabM<'_>) -> Result<Name, Exception> {
        super::get_expr_kind(m)
    }
    /// `getOptionsAtCurrPos`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.getOptionsAtCurrPos", boxed)]
    pub fn get_options_at_curr_pos(m: &mut DelabM<'_>) -> Result<Options, Exception> {
        super::get_options_at_curr_pos(m)
    }
    /// `annotatePos`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.annotatePos")]
    pub fn annotate_pos(pos: Nat, stx: TSyntax) -> TSyntax {
        TSyntax::mk(super::annotate_pos(&pos, stx.raw()))
    }
    /// `annotateCurPos`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.annotateCurPos", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn annotate_cur_pos(m: &mut DelabM<'_>, stx: TSyntax) -> Result<TSyntax, Exception> {
        super::annotate_cur_pos(m, stx)
    }
    /// `OmissionReason.toString`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.OmissionReason.toString", boxed)]
    pub fn omission_reason_to_string(r: &OmissionReason) -> LString {
        LString::new(&super::omission_reason_to_string(r))
    }
    /// `isShallowExpression`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.isShallowExpression", boxed)]
    pub fn is_shallow_expression(threshold: &Nat, e: &Expr) -> bool {
        super::is_shallow_expression(threshold, e)
    }
    /// `shouldOmitExpr`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.shouldOmitExpr", boxed)]
    pub fn should_omit_expr(m: &mut DelabM<'_>, e: &Expr) -> Result<bool, Exception> {
        super::should_omit_expr(m, e)
    }
    /// `SubExpr.HoleIterator.next`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.HoleIterator.next")]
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
    crate::pp::delab_basic::entries3::add_delab_term_info(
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
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let dots = Syntax::atom(info.clone(), LString::new("⋯"));
    let stx = Syntax::node(
        info,
        kinds::OMISSION.get().clone(),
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
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.omission", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x3 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn omission(m: &mut DelabM<'_>, reason: &OmissionReason) -> Result<TSyntax, Exception> {
        super::omission(m, reason)
    }
    /// `addOmissionInfo`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.addOmissionInfo", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(ret = "()"))]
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

// ---------------------------------------------------------------------------------------------
// Term information

use lean_types::lean::elab::info_tree::types::{
    DelabTermInfo, DelabTermInfoApi, ElabInfo, ElabInfoApi, FieldInfo, FieldInfoApi, Info, InfoApi,
    TermInfo, TermInfoApi,
};
use lean_types::lean::pretty_printer::delaborator::basic::StateApi as DelabStateApi;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use slean_rt::containers::TreeMapExt as _;

lean_obj::import! {
    /// `fun _ => pure s`: the docstring closure `addDelabTermInfo` makes of `docString?`, as
    /// compiled code builds it.
    pap fn doc_string_lam_pap(s: Obj) -> lean_obj::closure::Closure = "l_Lean_PrettyPrinter_Delaborator_addDelabTermInfo___redArg___lam__0___boxed" / 3;
}

/// `getLCtx`.
pub fn lctx(m: &DelabM<'_>) -> lean_types::lean::local_context::LocalContext {
    use lean_types::lean::meta::basic::ContextApi as _;
    m.inner().ctx().lctx().clone()
}

/// `modify fun s => { s with infos := s.infos.insert pos info }`.
fn insert_info(m: &mut DelabM<'_>, pos: Nat, info: Info) {
    m.state().update(|s| {
        // take the map out (a scalar placeholder in its field) so the insert updates it in place
        let infos: TreeMap<Nat, Info> = TreeMap::from_obj(s.infos().clone());
        let s = s.with_infos(lean_obj::Obj::boxed(0));
        let infos = infos.insert(|a: &Nat, b: &Nat| a.cmp(b), pos, info);
        s.with_infos(infos.into_obj())
    });
}

/// `addTermInfo.mkTermInfo stx e isBinder`.
fn mk_term_info(m: &DelabM<'_>, stx: Syntax, e: Expr, is_binder: bool) -> TermInfo {
    TermInfo::mk(
        ElabInfo::mk(kinds::DELAB.get().clone(), stx),
        lctx(m),
        lean_types::Option::none(),
        e,
        is_binder,
        false,
    )
}

/// `addTermInfo pos stx e isBinder`.
pub fn add_term_info(m: &mut DelabM<'_>, pos: Nat, stx: Syntax, e: Expr, is_binder: bool) {
    let ti = mk_term_info(m, stx, e, is_binder);
    insert_info(m, pos, Info::of_term_info(ti));
}

/// `addFieldInfo pos projName fieldName stx val`.
pub fn add_field_info(
    m: &mut DelabM<'_>,
    pos: Nat,
    proj_name: Name,
    field_name: Name,
    stx: Syntax,
    val: Expr,
) {
    let fi = FieldInfo::mk(proj_name, field_name, lctx(m), val, stx);
    insert_info(m, pos, Info::of_field_info(fi));
}

/// `addDelabTermInfo pos stx e isBinder location? docString? mkDocString? explicit`.
#[allow(clippy::too_many_arguments)]
pub fn add_delab_term_info(
    m: &mut DelabM<'_>,
    pos: Nat,
    stx: Syntax,
    e: Expr,
    is_binder: bool,
    location: lean_types::Option<lean_types::lean::data::declaration_range::DeclarationLocation>,
    doc_string: lean_types::Option<LString>,
    mk_doc_string: lean_types::Option<Obj>,
    explicit: bool,
) {
    let ti = mk_term_info(m, stx, e, is_binder);
    // `mkDocString? <|> docString?.map (fun _ => pure ·)`
    let mk = match (mk_doc_string.get(), doc_string.get()) {
        (Some(f), _) => lean_types::Option::some(f.clone()),
        (None, Some(s)) => {
            lean_types::Option::some(doc_string_lam_pap(s.clone().into_obj()).into_obj())
        }
        (None, None) => lean_types::Option::none(),
    };
    let dti = DelabTermInfo::mk(ti, location, mk, explicit);
    insert_info(m, pos, Info::of_delab_term_info(dti));
}

/// `annotateTermInfo stx`: annotated at the current position, with its term information.
pub fn annotate_term_info(m: &mut DelabM<'_>, stx: TSyntax) -> Result<TSyntax, Exception> {
    let stx = annotate_cur_pos(m, stx)?;
    let pos = get_pos(m);
    let e = get_expr(m);
    add_term_info(m, pos, stx.raw().clone(), e, false);
    Ok(stx)
}

/// `annotateTermInfoUnlessAnnotated stx`.
pub fn annotate_term_info_unless_annotated(
    m: &mut DelabM<'_>,
    stx: TSyntax,
) -> Result<TSyntax, Exception> {
    use lean_types::init::prelude::SourceInfoView;
    if let Some(info) = slean_init::core_data::init::prelude::syntax_get_info_q(stx.raw()).get() {
        if let SourceInfoView::Synthetic { pos, end_pos, .. } = info.view() {
            if pos.byte_idx() == end_pos.byte_idx() {
                let p = pos.byte_idx().clone();
                let annotated = m.with_state(|s| {
                    TreeMap::<Nat, Info>::from_obj(s.infos().clone())
                        .contains(|a: &Nat, b: &Nat| a.cmp(b), &p)
                });
                if annotated {
                    return Ok(stx);
                }
            }
        }
    }
    annotate_term_info(m, stx)
}

/// Port entries of the term-information functions.
pub mod entries3 {
    use super::*;

    fn run(m: &mut DelabM<'_>, d: Obj) -> Result<TSyntax, Exception> {
        lean_obj::closure::Closure::from_obj(d)
            .call(m, Vec::new())
            .map(TSyntax::from_obj)
            .map_err(Exception::from_obj)
    }

    /// `addTermInfo`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.addTermInfo", boxed, red_arg(x0, x1, x2, x3, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn add_term_info(
        m: &mut DelabM<'_>,
        pos: Nat,
        stx: Syntax,
        e: Expr,
        is_binder: bool,
    ) -> Result<Obj, Exception> {
        super::add_term_info(m, pos, stx, e, is_binder);
        Ok(Obj::boxed(0))
    }
    /// `addFieldInfo`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.addFieldInfo", boxed, red_arg(x0, x1, x2, x3, x4, x6 borrowed, x7 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn add_field_info(
        m: &mut DelabM<'_>,
        pos: Nat,
        proj_name: Name,
        field_name: Name,
        stx: Syntax,
        val: Expr,
    ) -> Result<Obj, Exception> {
        super::add_field_info(m, pos, proj_name, field_name, stx, val);
        Ok(Obj::boxed(0))
    }
    /// `addDelabTermInfo`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.addDelabTermInfo", boxed, red_arg(x0, x1, x2, x3, x4, x5, x6, x7, x9 borrowed, x10 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn add_delab_term_info(
        m: &mut DelabM<'_>,
        pos: Nat,
        stx: Syntax,
        e: Expr,
        is_binder: bool,
        location: lean_types::Option<
            lean_types::lean::data::declaration_range::DeclarationLocation,
        >,
        doc_string: lean_types::Option<LString>,
        mk_doc_string: lean_types::Option<Obj>,
        explicit: bool,
    ) -> Result<Obj, Exception> {
        super::add_delab_term_info(
            m,
            pos,
            stx,
            e,
            is_binder,
            location,
            doc_string,
            mk_doc_string,
            explicit,
        );
        Ok(Obj::boxed(0))
    }
    /// `annotateTermInfo`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.annotateTermInfo", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn annotate_term_info(m: &mut DelabM<'_>, stx: TSyntax) -> Result<TSyntax, Exception> {
        super::annotate_term_info(m, stx)
    }
    /// `annotateTermInfoUnlessAnnotated`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.annotateTermInfoUnlessAnnotated", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn annotate_term_info_unless_annotated(
        m: &mut DelabM<'_>,
        stx: TSyntax,
    ) -> Result<TSyntax, Exception> {
        super::annotate_term_info_unless_annotated(m, stx)
    }
    /// `withAnnotateTermInfo`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.withAnnotateTermInfo", boxed)]
    pub fn with_annotate_term_info(m: &mut DelabM<'_>, d: Obj) -> Result<TSyntax, Exception> {
        let stx = run(m, d)?;
        super::annotate_term_info(m, stx)
    }
    /// `withAnnotateTermInfoUnlessAnnotated`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Delaborator.withAnnotateTermInfoUnlessAnnotated",
        boxed
    )]
    pub fn with_annotate_term_info_unless_annotated(
        m: &mut DelabM<'_>,
        d: Obj,
    ) -> Result<TSyntax, Exception> {
        let stx = run(m, d)?;
        super::annotate_term_info_unless_annotated(m, stx)
    }
}

// ---------------------------------------------------------------------------------------------
// The main loop: `delab`, `delabFor`, `shouldOmitProof`

use lean_types::init::prelude::{
    PosRaw, PosRawApi, Preresolved, PreresolvedApi, SubstringRaw, SubstringRawApi,
};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::pretty_printer::delaborator::basic::OmissionReasonApi;

type R<T> = Result<T, Exception>;

fn delab_failure_idx() -> usize {
    crate::lean_globals::lean::pretty_printer::delaborator::basic::DELAB_FAILURE_ID
        .get()
        .idx()
        .to_small()
        .unwrap_or(usize::MAX)
}

/// `failure`: `throw (Exception.internal delabFailureId)`.
fn failure<T: Value>(_m: &mut DelabM<'_>) -> R<T> {
    Err(Exception::internal(
        crate::lean_globals::lean::pretty_printer::delaborator::basic::DELAB_FAILURE_ID
            .get()
            .clone(),
        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
    ))
}

/// `d₁ <|> d₂` (`Delaborator.orElse`): `d₂` when `d₁` throws the delaborator's failure.
pub fn or_else<T>(
    m: &mut DelabM<'_>,
    d1: impl FnOnce(&mut DelabM<'_>) -> R<T>,
    d2: impl FnOnce(&mut DelabM<'_>) -> R<T>,
) -> R<T> {
    lean_obj::except::catch_internal_id(m, delab_failure_idx(), d1, |m, _| d2(m))
}

/// `descend child childIdx x`.
pub fn descend<T>(
    m: &mut DelabM<'_>,
    child: Expr,
    idx: usize,
    x: impl FnOnce(&mut DelabM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::sub_expr::SubExpr;
    let ctx = m.ctx().clone();
    let pos = ctx
        .sub_expr()
        .pos()
        .mul(&Nat::small(4))
        .add(&Nat::small(idx));
    let ctx2 = ctx.with_sub_expr(SubExpr::mk(child, pos));
    m.with_ctx(&ctx2, |m| x(m))
}

/// `withType x`: `x` on the type of the current subexpression, at its phantom type position.
pub fn with_type<T>(m: &mut DelabM<'_>, x: impl FnOnce(&mut DelabM<'_>) -> R<T>) -> R<T> {
    let e = get_expr(m);
    let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e)?;
    descend(m, ty, 3, x)
}

/// `withIncDepth act`.
pub fn with_inc_depth<T>(m: &mut DelabM<'_>, x: impl FnOnce(&mut DelabM<'_>) -> R<T>) -> R<T> {
    let ctx = m.ctx().clone();
    let d = ctx.depth().add(&Nat::small(1));
    let ctx2 = ctx.with_depth(d);
    m.with_ctx(&ctx2, |m| x(m))
}

/// `shouldOmitProof e`: a proof that is not shallow, unless `pp.proofs`.
pub fn should_omit_proof(m: &mut DelabM<'_>, e: &Expr) -> R<bool> {
    if crate::data::vocab::expr2::is_atomic(e) {
        return Ok(false);
    }
    let opts = get_options_at_curr_pos(m)?;
    if crate::pp::delab_options::get_pp_proofs(&opts) {
        return Ok(false);
    }
    if crate::data::vocab::expr::has_loose_bvars(e) {
        return Ok(false);
    }
    let e2 = e.clone();
    let is_proof = lean_obj::except::try_catch(
        m,
        |m| crate::meta::infer_type::exports::is_proof(m.inner_mut(), e2),
        |_, _| Ok(false),
    )?;
    if !is_proof {
        return Ok(false);
    }
    let opts = get_options_at_curr_pos(m)?;
    Ok(!is_shallow_expression(
        &crate::pp::delab_options::get_pp_proofs_threshold(&opts),
        e,
    ))
}

pub fn env(m: &DelabM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    m.inner().inner().with_state(|s| s.env().clone())
}

/// `delabFor k`: the delaborators registered for `k`, then for its root.
pub fn delab_for(m: &mut DelabM<'_>, k: &Name) -> R<TSyntax> {
    if crate::data::data::name::is_anonymous(k) {
        return failure(m);
    }
    or_else(
        m,
        |m| {
            let vals = crate::env::keyed_decls_attribute::get_values(
                crate::lean_globals::lean::pretty_printer::delaborator::basic::DELAB_ATTRIBUTE
                    .get(),
                env(m),
                k,
            );
            let ds: Vec<Obj> = vals.iter().cloned().collect();
            let stx = first_m(m, &ds)?;
            annotate_term_info_unless_annotated(m, stx)
        },
        |m| {
            if crate::data::data::name::is_atomic(k) {
                failure(m)
            } else {
                delab_for(
                    m,
                    &slean_init::core_data::init::meta::defs::name_get_root(k),
                )
            }
        },
    )
}

/// `ds.firstM id`.
fn first_m(m: &mut DelabM<'_>, ds: &[Obj]) -> R<TSyntax> {
    match ds.split_first() {
        None => failure(m),
        Some((d, rest)) => or_else(
            m,
            |m| {
                lean_obj::closure::Closure::from_obj(d.clone())
                    .call(m, Vec::new())
                    .map(TSyntax::from_obj)
                    .map_err(Exception::from_obj)
            },
            |m| first_m(m, rest),
        ),
    }
}

/// `($x : $y)`, the hygienic quotation `delab` builds: a `hygienicLParen` whose `hygieneInfo`
/// ident carries the quotation's macro scope and the namespaces open at its site.
/// The namespaces open where `delab`'s quotations are written (Delaborator/Basic.lean).
pub const BASIC_OPENS: &[&[&str]] = &[
    &["Lean", "PrettyPrinter", "Delaborator"],
    &["Lean", "PrettyPrinter", "Delaborator", "SubExpr"],
    &["Lean", "SubExpr"],
    &["Lean", "Meta"],
];

fn type_ascription(m: &DelabM<'_>, x: TSyntax, y: TSyntax) -> TSyntax {
    type_ascription_with(m, x, y, BASIC_OPENS)
}

/// `($x : $y)` as the compiled quotation at a site whose open namespaces are `opens`.
pub fn type_ascription_with(m: &DelabM<'_>, x: TSyntax, y: TSyntax, opens: &[&[&str]]) -> TSyntax {
    let core = m.inner().inner().ctx();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(core.r#ref(), false);
    let cold = core.to_cold();
    let val = slean_init::core_data::init::prelude::add_macro_scope(
        cold.quot_context().clone(),
        Name::anonymous(),
        cold.curr_macro_scope().clone(),
    );
    let preresolved = lean_types::List::from_vec(
        opens
            .iter()
            .map(|parts| Preresolved::namespace(name(parts)))
            .collect(),
    );
    let empty = SubstringRaw::mk(
        LString::new(""),
        PosRaw::mk(Nat::small(0)),
        PosRaw::mk(Nat::small(0)),
    );
    let id = Syntax::ident(info.clone(), empty, val, preresolved);
    let arr = |v: Vec<Syntax>| lean_obj::LArray::from_vec(v);
    let hyg = Syntax::node(info.clone(), name(&["hygieneInfo"]), arr(vec![id]));
    let lp = Syntax::node(
        info.clone(),
        name(&["Lean", "Parser", "Term", "hygienicLParen"]),
        arr(vec![Syntax::atom(info.clone(), LString::new("(")), hyg]),
    );
    let ty = Syntax::node(info.clone(), name(&["null"]), arr(vec![y.raw().clone()]));
    TSyntax::mk(Syntax::node(
        info.clone(),
        name(&["Lean", "Parser", "Term", "typeAscription"]),
        arr(vec![
            lp,
            x.raw().clone(),
            Syntax::atom(info.clone(), LString::new(":")),
            ty,
            Syntax::atom(info, LString::new(")")),
        ]),
    ))
}

/// `throwError "don't know how to delaborate `{k}`"` in `MetaM`.
fn throw_dont_know<T>(m: &mut DelabM<'_>, k: &Name) -> R<T> {
    use crate::core::rt::trace::TraceM;
    let text = |s: &str| {
        crate::core::rt::message::of_format(lean_types::init::data::format::basic::Format::text(
            LString::new(s),
        ))
    };
    let msg = MessageData::compose(
        MessageData::compose(
            text("don't know how to delaborate `"),
            crate::core::rt::message::of_format(
                lean_types::init::data::format::basic::Format::text(
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        k.clone(),
                        true,
                    ),
                ),
            ),
        ),
        text("`"),
    );
    let r = m.inner().inner().ctx().r#ref().clone();
    let msg = m.inner_mut().add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `delab`: the delaborator's main loop.
pub fn delab(m: &mut DelabM<'_>) -> R<TSyntax> {
    crate::env::core_m_ops::check_system(m.inner_mut().inner_mut(), LString::new("delab"))?;
    let steps = m.with_state(|s| s.steps().clone());
    let opts = get_options_at_curr_pos(m)?;
    if steps >= crate::pp::delab_options::get_pp_max_steps(&opts) {
        return omission(m, &OmissionReason::max_steps());
    }
    m.state().update(|s| {
        let n = s.steps().add(&Nat::small(1));
        s.with_steps(n)
    });
    let e = get_expr(m);
    if should_omit_expr(m, &e)? {
        return omission(m, &OmissionReason::deep());
    }
    if should_omit_proof(m, &e)? {
        let pf = omission(m, &OmissionReason::proof())?;
        let opts = get_options_at_curr_pos(m)?;
        if crate::pp::delab_options::get_pp_proofs_with_type(&opts) {
            let stx = with_type(m, delab)?;
            let q = type_ascription(m, pf, stx);
            return annotate_cur_pos(m, q);
        }
        return Ok(pf);
    }
    let k = get_expr_kind(m)?;
    let stx = with_inc_depth(m, |m| {
        or_else(m, |m| delab_for(m, &k), |m| throw_dont_know(m, &k))
    })?;
    let opts = get_options_at_curr_pos(m)?;
    let ascribe = crate::pp::delab_options::get_pp_analyze_type_ascriptions(&opts)
        && {
            let opts = get_options_at_curr_pos(m)?;
            crate::pp::delab_options::get_pp_analysis_needs_type(&opts)
        }
        && !crate::data::vocab::expr::is_mdata(&e);
    if ascribe {
        let ty = with_type(m, delab)?;
        let q = type_ascription(m, stx, ty);
        annotate_cur_pos(m, q)
    } else {
        Ok(stx)
    }
}

/// Port entries of the main loop.
pub mod entries4 {
    use super::*;

    /// `delab`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delab", boxed)]
    pub fn delab(m: &mut DelabM<'_>) -> R<TSyntax> {
        super::delab(m)
    }
    /// `delabFor`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabFor", boxed)]
    pub fn delab_for(m: &mut DelabM<'_>, k: Name) -> R<TSyntax> {
        super::delab_for(m, &k)
    }
    /// `shouldOmitProof`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.shouldOmitProof", boxed)]
    pub fn should_omit_proof(m: &mut DelabM<'_>, e: Expr) -> R<bool> {
        super::should_omit_proof(m, &e)
    }
}

// ---------------------------------------------------------------------------------------------
// Names, options and levels

/// `getUnusedName suggestion body preserveName avoid`.
pub fn get_unused_name(
    m: &mut DelabM<'_>,
    suggestion: &Name,
    body: &Expr,
    preserve_name: bool,
    avoid: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
) -> R<Name> {
    let (has_scopes, suggestion) = if crate::data::data::name::is_anonymous(suggestion) {
        (true, name(&["a"]))
    } else {
        (
            slean_init::core_data::init::prelude::name_has_macro_scopes(suggestion),
            slean_init::core_data::init::prelude::name_erase_macro_scopes(suggestion),
        )
    };
    let l = lctx(m);
    if !crate::data::vocab::local_context::uses_user_name(&l, &suggestion)
        || (preserve_name && !has_scopes)
    {
        return Ok(suggestion);
    }
    if preserve_name {
        // `withFreshMacroScope <| MonadQuotation.addMacroScope suggestion`
        let core = m.inner_mut().inner_mut();
        let fresh = core.with_state(|s| s.next_macro_scope().clone());
        core.state().update(|s| {
            let n = s.next_macro_scope().add(&Nat::small(1));
            s.with_next_macro_scope(n)
        });
        let quot = core.ctx().to_cold().quot_context().clone();
        return Ok(slean_init::core_data::init::prelude::add_macro_scope(
            quot, suggestion, fresh,
        ));
    }
    let opts = get_options_at_curr_pos(m)?;
    if crate::pp::delab_options::get_pp_safe_shadowing(&opts)
        && !crate::data::data::name_map::basic::name_set_contains(avoid, &suggestion)
        && !body_uses_suggestion(&l, body, &suggestion)
    {
        return Ok(suggestion);
    }
    Ok(crate::data::vocab::local_context::odb_entries::get_unused_name(&l, &suggestion))
}

/// `getUnusedName.bodyUsesSuggestion lctx suggestion'`: a free variable of `body` has that name.
fn body_uses_suggestion(
    l: &lean_types::lean::local_context::LocalContext,
    body: &Expr,
    suggestion: &Name,
) -> bool {
    let caps = vec![l.clone().into_obj(), suggestion.clone().into_obj()];
    let p = lean_obj::closure::Closure::from_fn_with(caps, 1, |c, args| {
        let l2 = lean_types::lean::local_context::LocalContext::from_obj(c[0].clone());
        let s2 = Name::from_obj(c[1].clone());
        let e = Expr::from_obj(args[0].clone());
        let hit = matches!(e.view(), ExprView::Fvar { .. })
            && match crate::data::vocab::local_context::find_fvar_q(l2, &e).get() {
                Some(d) => crate::data::vocab::local_context::user_name(d) == s2,
                None => false,
            };
        Obj::boxed(usize::from(hit))
    });
    crate::data::util::find_expr::find_q(&p.into_obj(), body)
        .get()
        .is_some()
}

/// `mkAnnotatedIdent n e`: an identifier at the next extra position, with its term information.
pub fn mk_annotated_ident(m: &mut DelabM<'_>, n: Name, e: Expr) -> R<TSyntax> {
    let pos = next_extra_pos(m);
    let stx = annotate_pos(
        &pos,
        slean_init::core_data::init::meta::defs::mk_ident(n).raw(),
    );
    add_term_info(m, pos, stx.clone(), e, false);
    Ok(TSyntax::mk(stx))
}

fn run_closure(m: &mut DelabM<'_>, x: &Obj) -> R<Obj> {
    lean_obj::closure::Closure::from_obj(x.clone())
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// `withOptionAtCurrPos k v x`.
pub fn with_option_at_curr_pos(
    m: &mut DelabM<'_>,
    k: Name,
    v: lean_types::lean::data::kv_map::DataValue,
    x: impl FnOnce(&mut DelabM<'_>) -> R<Obj>,
) -> R<Obj> {
    let pos = get_pos(m);
    let ctx = m.ctx().clone();
    let per_pos: TreeMap<Nat, Options> = ctx.options_per_pos().clone();
    let cmp = |a: &Nat, b: &Nat| a.cmp(b);
    let opts = per_pos.get(cmp, &pos).cloned().unwrap_or_else(|| {
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone()
    });
    let opts = crate::data::data::options::insert(opts, k, v);
    let ctx2 = ctx.with_options_per_pos(per_pos.insert(cmp, pos, opts));
    m.with_ctx(&ctx2, |m| x(m))
}

/// `delabLevel l prec` in `DelabM`.
pub fn delab_level(
    m: &mut DelabM<'_>,
    l: lean_types::lean::level::Level,
    prec: &Nat,
) -> R<TSyntax> {
    use lean_types::lean::meta::basic::StateApi as _;
    let opts = get_options_at_curr_pos(m)?;
    let mvars = crate::pp::delab_options::get_pp_mvars_levels(&opts);
    let mctx = m.inner().with_state(|s| s.mctx().clone());
    let l_index = find_level_index_pap(mctx.into_obj());
    Ok(::lean_obj::retype(
        crate::data::vocab::level_pp::entries::level_quote(l, prec, mvars, l_index.into_obj()),
    ))
}

lean_obj::import! {
    /// `mctx.findLevelIndex?`, as the closure compiled code builds.
    pap fn find_level_index_pap(mctx: Obj) -> lean_obj::closure::Closure = "l_Lean_MetavarContext_findLevelIndex_x3f___boxed" / 2;
}

/// Port entries of the name, option and level functions.
pub mod entries5 {
    use super::*;

    /// `getUnusedName`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.getUnusedName", boxed)]
    pub fn get_unused_name(
        m: &mut DelabM<'_>,
        suggestion: &Name,
        body: &Expr,
        preserve_name: bool,
        avoid: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    ) -> R<Name> {
        super::get_unused_name(m, suggestion, body, preserve_name, avoid)
    }
    /// `mkAnnotatedIdent`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.mkAnnotatedIdent", boxed)]
    pub fn mk_annotated_ident(m: &mut DelabM<'_>, n: Name, e: Expr) -> R<TSyntax> {
        super::mk_annotated_ident(m, n, e)
    }
    /// `withOptionAtCurrPos`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.withOptionAtCurrPos", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_option_at_curr_pos(
        m: &mut DelabM<'_>,
        k: Name,
        v: lean_types::lean::data::kv_map::DataValue,
        x: Obj,
    ) -> R<Obj> {
        super::with_option_at_curr_pos(m, k, v, |m| run_closure(m, &x))
    }
    /// `getPPOption`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.getPPOption", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn get_pp_option(m: &mut DelabM<'_>, opt: Obj) -> R<Obj> {
        let opts = get_options_at_curr_pos(m)?;
        Ok(lean_obj::closure::Closure::from_obj(opt).apply1(opts.into_obj()))
    }
    /// `whenPPOption`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.whenPPOption", boxed)]
    pub fn when_pp_option(m: &mut DelabM<'_>, opt: Obj, d: Obj) -> R<TSyntax> {
        let opts = get_options_at_curr_pos(m)?;
        let b = lean_obj::closure::Closure::from_obj(opt).apply1(opts.into_obj());
        if b.unbox().unwrap_or(0) != 0 {
            run_closure(m, &d).map(TSyntax::from_obj)
        } else {
            failure(m)
        }
    }
    /// `whenNotPPOption`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.whenNotPPOption", boxed)]
    pub fn when_not_pp_option(m: &mut DelabM<'_>, opt: Obj, d: Obj) -> R<TSyntax> {
        let opts = get_options_at_curr_pos(m)?;
        let b = lean_obj::closure::Closure::from_obj(opt).apply1(opts.into_obj());
        if b.unbox().unwrap_or(0) != 0 {
            failure(m)
        } else {
            run_closure(m, &d).map(TSyntax::from_obj)
        }
    }
    /// `withIncDepth`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.withIncDepth", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_inc_depth(m: &mut DelabM<'_>, act: Obj) -> R<Obj> {
        super::with_inc_depth(m, |m| run_closure(m, &act))
    }
    /// `delabLevel` (`DelabM`).
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabLevel", boxed)]
    pub fn delab_level(
        m: &mut DelabM<'_>,
        l: lean_types::lean::level::Level,
        prec: &Nat,
    ) -> R<TSyntax> {
        super::delab_level(m, l, prec)
    }
}

// ---------------------------------------------------------------------------------------------
// SubExpr navigation (Delaborator/SubExpr.lean) and per-mdata options (Builtins.lean)

fn pow4(n: usize) -> Nat {
    (0..n).fold(Nat::small(1), |a, _| a.mul(&Nat::small(4)))
}

/// Runs `x` with the subexpression replaced by `e` at `pos`.
pub fn with_sub_expr_at<T>(
    m: &mut DelabM<'_>,
    e: Expr,
    pos: Nat,
    x: impl FnOnce(&mut DelabM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::sub_expr::SubExpr;
    let ctx = m.ctx().clone().with_sub_expr(SubExpr::mk(e, pos));
    m.with_ctx(&ctx, |m| x(m))
}

/// `withAppFn x`.
pub fn with_app_fn<T>(m: &mut DelabM<'_>, x: impl FnOnce(&mut DelabM<'_>) -> R<T>) -> R<T> {
    let f = crate::data::vocab::expr::app_fn_bang(&get_expr(m));
    descend(m, f, 0, x)
}

/// `withAppArg x`.
pub fn with_app_arg<T>(m: &mut DelabM<'_>, x: impl FnOnce(&mut DelabM<'_>) -> R<T>) -> R<T> {
    let a = crate::data::vocab::expr::app_arg_bang(&get_expr(m));
    descend(m, a, 1, x)
}

fn num_args(e: &Expr) -> usize {
    crate::data::vocab::expr::get_app_num_args(e)
        .to_small()
        .unwrap_or(usize::MAX)
}

/// `withBoundedAppFn maxArgs xf`.
pub fn with_bounded_app_fn<T>(
    m: &mut DelabM<'_>,
    max_args: usize,
    x: impl FnOnce(&mut DelabM<'_>) -> R<T>,
) -> R<T> {
    let e = get_expr(m);
    let n = max_args.min(num_args(&e));
    let pos = get_pos(m).mul(&pow4(n));
    let f = crate::data::vocab::expr::get_bounded_app_fn(Nat::small(n), &e);
    with_sub_expr_at(m, f, pos, x)
}

/// `withNaryFn x`.
pub fn with_nary_fn<T>(m: &mut DelabM<'_>, x: impl FnOnce(&mut DelabM<'_>) -> R<T>) -> R<T> {
    let e = get_expr(m);
    let pos = get_pos(m).mul(&pow4(num_args(&e)));
    with_sub_expr_at(m, crate::data::vocab::expr::get_app_fn(&e), pos, x)
}

/// `withNaryArg argIdx x`.
pub fn with_nary_arg<T>(
    m: &mut DelabM<'_>,
    idx: usize,
    x: impl FnOnce(&mut DelabM<'_>) -> R<T>,
) -> R<T> {
    let e = get_expr(m);
    let e2 = e.clone();
    let args = crate::data::vocab::expr::get_app_args(e);
    let n = args.len();
    let pos = get_pos(m)
        .mul(&pow4(n.saturating_sub(idx)))
        .add(&Nat::small(1));
    // callers pass an index below the argument count
    let arg = match args.get(idx) {
        Some(a) => a.clone(),
        None => crate::data::vocab::expr_odb::more_entries::get_arg_bang(
            &e2,
            &Nat::small(idx),
            &Nat::small(n),
        ),
    };
    with_sub_expr_at(m, arg, pos, x)
}

/// `withMDataExpr x` at an `mdata` node: its expression, at the same position.
pub fn with_mdata_expr<T>(m: &mut DelabM<'_>, x: impl FnOnce(&mut DelabM<'_>) -> R<T>) -> R<T> {
    let e = get_expr(m);
    let ExprView::Mdata { expr, .. } = e.view() else {
        // `withMDataExpr` is only called at an `mdata` node
        return x(m);
    };
    let inner = expr.clone();
    let pos = get_pos(m);
    with_sub_expr_at(m, inner, pos, x)
}

/// `withMDataOptions x`: the `pp.*` entries of an `mdata` node become options at this position.
pub fn with_mdata_options<T>(m: &mut DelabM<'_>, x: impl FnOnce(&mut DelabM<'_>) -> R<T>) -> R<T> {
    use lean_types::lean::data::kv_map::KVMapApi;
    let e = get_expr(m);
    let ExprView::Mdata { data_0: data, .. } = e.view() else {
        return x(m);
    };
    let pos = get_pos(m);
    let cmp = |a: &Nat, b: &Nat| a.cmp(b);
    let pp = name(&["pp"]);
    let mut per_pos: TreeMap<Nat, Options> = m.ctx().options_per_pos().clone();
    for kv in data.entries().iter() {
        use lean_types::ProdApi;
        let (k, v) = (kv.fst().clone(), kv.snd().clone());
        if crate::data::data::name::is_prefix_of(&pp, &k) {
            let opts = per_pos.get(cmp, &pos).cloned().unwrap_or_else(|| {
                crate::lean_globals::lean::data::options::EMPTY
                    .get()
                    .clone()
            });
            per_pos = per_pos.insert(
                cmp,
                pos.clone(),
                crate::data::data::options::insert(opts, k, v),
            );
        }
    }
    let ctx = m.ctx().clone().with_options_per_pos(per_pos);
    m.with_ctx(&ctx, |m| with_mdata_expr(m, x))
}

/// `withMDatasOptions x`: `withMDataOptions` through every `mdata` layer.
pub fn with_mdatas_options<T>(m: &mut DelabM<'_>, x: impl FnOnce(&mut DelabM<'_>) -> R<T>) -> R<T> {
    if crate::data::vocab::expr::is_mdata(&get_expr(m)) {
        with_mdata_options(m, |m| with_mdatas_options(m, x))
    } else {
        x(m)
    }
}

// ---------------------------------------------------------------------------------------------
// Binders: `withBindingBody'`, `withBindingBodyUnusedName`, `withLetBody` (Delaborator/SubExpr.lean)

/// Runs `k` with the Meta context's local context `lctx` (holding the new `fvar` of type `ty`),
/// registering it as a local instance when `ty` is a class, as `withLocalDeclImp` and
/// `withLetDeclImp` do.
fn with_new_decl<T>(
    m: &mut DelabM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    fvar: Expr,
    ty: Expr,
    k: impl FnOnce(&mut DelabM<'_>, Expr) -> R<T>,
) -> R<T> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi};
    let meta_ctx = crate::core::rt::core_m::copy_of(m.inner().ctx()).with_lctx(lctx);
    let class = m.inner_mut().with_ctx(&meta_ctx, |mm| mm.is_class(ty))?;
    let ctx2 = match class {
        // the new declaration is never an implementation detail
        Some(c) => {
            let insts = meta_ctx
                .local_instances()
                .clone()
                .push(LocalInstance::mk(c, fvar.clone()));
            crate::core::rt::core_m::copy_of(&meta_ctx).with_local_instances(insts)
        }
        None => meta_ctx,
    };
    m.with_inner(|meta| meta.reborrow_with_ctx(&ctx2), |m2| k(m2, fvar))
}

/// The binder of a `lam` or `forallE`: its info, domain, body and name.
fn binder_parts(e: &Expr) -> Option<(lean_types::lean::expr::BinderInfo, Expr, Expr, Name)> {
    match e.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        }
        | ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Some((
            binder_info,
            binder_type.clone(),
            body.clone(),
            binder_name.clone(),
        )),
        _ => None,
    }
}

/// `withBindingBody' n v x`: a local declaration `n` for the binder, `v` on its free variable,
/// then `x` on the body.
pub fn with_binding_body_prime<B, T>(
    m: &mut DelabM<'_>,
    n: Name,
    v: impl FnOnce(&mut DelabM<'_>, Expr) -> R<B>,
    x: impl FnOnce(&mut DelabM<'_>, B) -> R<T>,
) -> R<T> {
    use crate::meta::basic::MetaOps;
    let e = get_expr(m);
    let (bi, dom, body, _) = binder_parts(&e).unwrap_or_else(|| {
        (
            lean_types::lean::expr::BinderInfo::Default,
            crate::data::vocab::expr::binding_domain_bang(&e),
            crate::data::vocab::expr::binding_body_bang(&e),
            Name::anonymous(),
        )
    });
    let fvar_id = m.inner_mut().mk_fresh_fvar_id();
    let lctx = crate::meta::imports::local_context_mk_local_decl(
        lctx(m),
        fvar_id.clone(),
        n,
        dom.clone(),
        bi,
        0,
    );
    let fvar = Expr::fvar(fvar_id);
    with_new_decl(m, lctx, fvar, dom, |m, fvar| {
        let b = v(m, fvar.clone())?;
        let body = slean_leanobj::instantiate::instantiate1(&body, &fvar);
        descend(m, body, 1, |m| x(m, b))
    })
}

/// `withBindingBody n x`.
pub fn with_binding_body<T>(
    m: &mut DelabM<'_>,
    n: Name,
    x: impl FnOnce(&mut DelabM<'_>) -> R<T>,
) -> R<T> {
    with_binding_body_prime(m, n, |_, _| Ok(()), |m, ()| x(m))
}

/// `withBindingDomain x`.
pub fn with_binding_domain<T>(m: &mut DelabM<'_>, x: impl FnOnce(&mut DelabM<'_>) -> R<T>) -> R<T> {
    let d = crate::data::vocab::expr::binding_domain_bang(&get_expr(m));
    descend(m, d, 0, x)
}

/// `withBindingBodyUnusedName d preserveName avoid`: the body under a fresh, unused name for the
/// binder, `d` given its annotated identifier.
pub fn with_binding_body_unused_name<T>(
    m: &mut DelabM<'_>,
    preserve_name: bool,
    avoid: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    d: impl FnOnce(&mut DelabM<'_>, TSyntax) -> R<T>,
) -> R<T> {
    let e = get_expr(m);
    let n0 = crate::data::vocab::expr::binding_name_bang(&e);
    let body = crate::data::vocab::expr::binding_body_bang(&e);
    let n = get_unused_name(m, &n0, &body, preserve_name, avoid)?;
    let n2 = n.clone();
    with_binding_body_prime(m, n, move |m, fvar| mk_annotated_ident(m, n2, fvar), d)
}

/// `withLetBody x`: a let declaration for the binder, then `x` on the body.
pub fn with_let_body<T>(m: &mut DelabM<'_>, x: impl FnOnce(&mut DelabM<'_>) -> R<T>) -> R<T> {
    use crate::meta::basic::MetaOps;
    let e = get_expr(m);
    let ExprView::LetE {
        decl_name,
        r#type,
        value,
        body,
        nondep,
    } = e.view()
    else {
        return x(m);
    };
    let (n, t, v, b, nd) = (
        decl_name.clone(),
        r#type.clone(),
        value.clone(),
        body.clone(),
        nondep,
    );
    let fvar_id = m.inner_mut().mk_fresh_fvar_id();
    let lctx = crate::meta::imports::local_context_mk_let_decl(
        lctx(m),
        fvar_id.clone(),
        n,
        t.clone(),
        v,
        nd,
        0,
    );
    let fvar = Expr::fvar(fvar_id);
    with_new_decl(m, lctx, fvar, t, |m, fvar| {
        let b = slean_leanobj::instantiate::instantiate1(&b, &fvar);
        descend(m, b, 2, x)
    })
}

/// `Meta.withLetDecl n t v k (nondep)` for a DelabM continuation.
pub fn with_let_decl<T>(
    m: &mut DelabM<'_>,
    n: Name,
    t: Expr,
    v: Expr,
    nondep: bool,
    k: impl FnOnce(&mut DelabM<'_>, Expr) -> R<T>,
) -> R<T> {
    use crate::meta::basic::MetaOps;
    let fvar_id = m.inner_mut().mk_fresh_fvar_id();
    let lctx = crate::meta::imports::local_context_mk_let_decl(
        lctx(m),
        fvar_id.clone(),
        n,
        t.clone(),
        v,
        nondep,
        0,
    );
    with_new_decl(m, lctx, Expr::fvar(fvar_id), t, k)
}

/// `nextExtraPos`: the hole iterator's position, then the iterator advanced.
pub fn next_extra_pos(m: &mut DelabM<'_>) -> Nat {
    use lean_types::lean::pretty_printer::delaborator::sub_expr::{HoleIterator, HoleIteratorApi};
    let it = m.with_state(|s| s.hole_iter().clone());
    let pos = it.curr().clone();
    let (c, t) = hole_iterator_next(it.curr(), it.top());
    m.state()
        .update(|s| s.with_hole_iter(HoleIterator::mk(c, t)));
    pos
}

/// `Meta.withLocalDecl n bi type k (kind)` for a DelabM continuation.
pub fn with_local_decl_kind<T>(
    m: &mut DelabM<'_>,
    n: Name,
    bi: lean_types::lean::expr::BinderInfo,
    ty: Expr,
    kind: u8,
    k: impl FnOnce(&mut DelabM<'_>, Expr) -> R<T>,
) -> R<T> {
    use crate::meta::basic::MetaOps;
    let fvar_id = m.inner_mut().mk_fresh_fvar_id();
    let lctx = crate::meta::imports::local_context_mk_local_decl(
        lctx(m),
        fvar_id.clone(),
        n,
        ty.clone(),
        bi,
        kind,
    );
    with_new_decl(m, lctx, Expr::fvar(fvar_id), ty, k)
}

/// `forallTelescopeReducing type k` with a DelabM continuation: the telescope's local context
/// and local instances, built by MetaM's `forallTelescopeReducing`, are the Meta context `k` runs
/// in (the telescope does nothing after its continuation but restore the context).
pub fn forall_telescope_reducing<T>(
    m: &mut DelabM<'_>,
    ty: Expr,
    k: impl FnOnce(&mut DelabM<'_>, &[Expr], Expr) -> R<T>,
) -> R<T> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::basic::ContextApi as _;
    let (lctx2, insts, xs, body) =
        m.inner_mut()
            .forall_telescope_reducing(ty, false, false, |mm, xs, body| {
                Ok((
                    mm.lctx().clone(),
                    mm.local_instances().clone(),
                    xs.to_vec(),
                    body,
                ))
            })?;
    let meta_ctx = crate::core::rt::core_m::copy_of(m.inner().ctx())
        .with_lctx(lctx2)
        .with_local_instances(insts);
    m.with_inner(
        |meta| meta.reborrow_with_ctx(&meta_ctx),
        |m2| k(m2, &xs, body),
    )
}

// ---------------------------------------------------------------------------------------------
// Running the delaborator (Basic.lean: delabCore, delab at MetaM)

/// The Core context `withOptions (fun _ => opts)` runs in (CoreM's `MonadWithOptions`):
/// `withOptionsUnrestricted`'s fields, or the options unchanged (after `reportViolation`'s panic)
/// inside a computation recording its dependencies. The kernel's diagnostics flag follows in the
/// environment.
fn core_ctx_with_options(
    core: &mut lean_types::monad::CoreM<'_>,
    opts: Options,
) -> lean_types::lean::core_m::Context {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ctx = core.ctx();
    let options = if ctx.is_recording_deps() {
        crate::env::globals::core_report_violation(ctx.to_cold().options().clone())
    } else {
        opts
    };
    let flags = crate::core::rt::imports::option_flags_of_options(&options);
    let diag = flags & crate::core::rt::core_m::OPTION_FLAG_DIAG != 0;
    if crate::core::rt::imports::kernel_is_diagnostics_enabled(&core.env()) != diag {
        core.modify_env(|env| crate::core::rt::imports::kernel_enable_diag(env, diag));
    }
    let (rec_name, rec_default) = crate::core::rt::imports::max_rec_depth_option();
    let max_rec_depth = crate::core::rt::options::get_nat(&options, &rec_name, rec_default);
    let ctx = core.ctx();
    let cold = ctx
        .to_cold()
        .clone()
        .with_options(options)
        .with_max_rec_depth(Nat::small(max_rec_depth));
    lean_types::lean::core_m::ContextApi::with_option_flags(
        crate::core::rt::core_m::copy_of(ctx).with_to_cold(cold),
        flags,
    )
}

/// `delabCore e optionsPerPos delab`: runs `delab` on `e` (after the `pp.proofs`,
/// `pp.instantiateMVars`, `pp.beta` and `pp.analyze` preparations), with the info map it builds.
pub fn delab_core<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
    options_per_pos: TreeMap<Nat, Options>,
    d: impl FnOnce(&mut DelabM<'_>) -> R<T>,
) -> R<(T, Obj)> {
    use crate::meta::basic::MetaOps;
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
    use lean_types::lean::pretty_printer::delaborator::basic::{Context, State, StateApi};
    use lean_types::lean::pretty_printer::delaborator::sub_expr::{HoleIterator, HoleIteratorApi};
    use lean_types::lean::sub_expr::SubExpr;
    // one delaboration's `unresolveNameGlobalAvoidingLocals?` answers (`crate::pp::delab_memo`)
    let _memo = crate::pp::delab_memo::Scope::enter();
    let e = crate::meta::transform::exports::erase_pattern_ref_annotations(m.inner_mut(), e)?;
    let cls = name(&["PrettyPrinter", "delab", "input"]);
    let e2 = e.clone();
    crate::core::rt::trace::trace(m, &cls, move || {
        crate::core::rt::message::of_format(Format::text(slean_leanobj::print::dbg_to_string(&e2)))
    })?;
    let mut opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    let proofs = name(&["pp", "proofs"]);
    // `pp.proofs.get? opts == none`: unset, or not a `Bool`
    let proofs_set = matches!(
        crate::data::data::options::find_q(&opts, &proofs)
            .get()
            .map(|v| v.view()),
        Some(lean_types::lean::data::kv_map::DataValueView::OfBool { .. })
    );
    if !proofs_set
        && !matches!(e.view(), ExprView::Const { .. })
        && !crate::data::vocab::expr::has_loose_bvars(&e)
    {
        let is_proof = lean_obj::except::try_catch(
            m,
            |m| crate::meta::infer_type::exports::is_proof(m, e.clone()).map(Some),
            |_, _| Ok(None),
        )?;
        if is_proof == Some(true) {
            opts = crate::data::data::options::insert(opts, proofs, DataValue::of_bool(true));
        }
    }
    let core2 = core_ctx_with_options(m.inner_mut(), opts.clone());
    m.with_inner(
        |core| core.reborrow_with_ctx(&core2),
        |m| {
            let mut e = e;
            if crate::pp::delab_options::get_pp_instantiate_mvars(&opts) {
                e = m.instantiate_mvars(e);
            }
            if crate::pp::delab_options::get_pp_beta(&opts) {
                e = crate::meta::transform::exports::beta_reduce(m.inner_mut(), e)?;
            }
            let options_per_pos = if !crate::pp::delab_options::get_pp_all(&opts)
                && crate::pp::delab_options::get_pp_analyze(&opts)
                && options_per_pos.is_empty()
            {
                crate::pp::delab_analyze::entries2::top_down_analyze(m, e.clone())?
            } else {
                options_per_pos
            };
            let cold = {
                use lean_types::lean::core_m::ColdApi as _;
                let c = m.inner().ctx().to_cold();
                (c.curr_namespace().clone(), c.open_decls().clone())
            };
            let ctx = Context::mk(
                options_per_pos,
                cold.0,
                cold.1,
                crate::data::data::options::get_in_pattern(&opts),
                SubExpr::mk(e, Nat::small(1)),
                Nat::small(0),
                crate::data::vocab::local_context::num_indices(m.lctx().clone()),
            );
            let init = State::mk(
                Nat::small(0),
                TreeMap::<Nat, Obj>::empty().into_obj(),
                HoleIterator::mk(Nat::small(2), Nat::small(4)),
            );
            // `MonadRef.withRef .missing`: quotations start with blank source information
            let core3 =
                crate::core::rt::core_m::copy_of(m.inner().ctx()).with_ref(Syntax::missing());
            m.with_inner(
                |core| core.reborrow_with_ctx(&core3),
                |m| {
                    lean_obj::except::catch_internal_id(
                        m,
                        delab_failure_idx(),
                        |m| {
                            use lean_obj::monad::MonadHandle;
                            let (r, st) =
                                lean_obj::monad::Layer::run(&ctx, init, m.reborrow(), |dm| {
                                    d(&mut dm.reborrow())
                                });
                            Ok((r?, st.infos().clone()))
                        },
                        |m, _| {
                            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                                &LString::new("Lean.PrettyPrinter.Delaborator.Basic"),
                                &LString::new("Lean.PrettyPrinter.delabCore"),
                                Nat::small(541),
                                Nat::small(18),
                                &LString::new("unreachable code has been reached"),
                            );
                            let _ = m;
                            Err(lean_types::lean::exception::Exception::error(
                                Syntax::missing(),
                                crate::core::rt::message::of_format(Format::text(msg)),
                            ))
                        },
                    )
                },
            )
        },
    )
}

/// `delab e optionsPerPos` at `MetaM`: `delabCore` with the main delaborator.
pub fn delab_meta(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
    options_per_pos: TreeMap<Nat, Options>,
) -> R<TSyntax> {
    Ok(delab_core(m, e, options_per_pos, delab)?.0)
}

/// Port entries of the delaborator's entry points.
pub mod entries7 {
    use super::*;

    /// `delabCore` (`delab` a compiled `DelabM α` closure).
    #[lean_obj::lean_export("Lean.PrettyPrinter.delabCore", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn delab_core(
        m: &mut lean_types::monad::MetaM<'_>,
        e: Expr,
        options_per_pos: TreeMap<Nat, Options>,
        d: Obj,
    ) -> R<lean_types::Prod<Obj, Obj>> {
        use lean_types::ProdApi;
        let (r, infos) = super::delab_core(m, e, options_per_pos, move |dm| run_closure(dm, &d))?;
        Ok(lean_types::Prod::new(r, infos))
    }
    /// `delab` (at `MetaM`).
    #[lean_obj::lean_export("Lean.PrettyPrinter.delab", boxed)]
    pub fn delab_at_meta(
        m: &mut lean_types::monad::MetaM<'_>,
        e: Expr,
        options_per_pos: TreeMap<Nat, Options>,
    ) -> R<TSyntax> {
        super::delab_meta(m, e, options_per_pos)
    }
}

/// Port entries of the delaborator's combinators.
pub mod entries8 {
    use super::*;

    /// `Delaborator.orElse` (`d₁` a `DelabM α` closure, `d₂` a `Unit → DelabM α` closure).
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.orElse", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn or_else(m: &mut DelabM<'_>, d1: Obj, d2: Obj) -> R<Obj> {
        super::or_else(
            m,
            |m| run_closure(m, &d1),
            |m| {
                lean_obj::closure::Closure::from_obj(d2)
                    .call(m, vec![Obj::boxed(0)])
                    .map_err(Exception::from_obj)
            },
        )
    }
    /// `Delaborator.failure`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.failure", erased = [0], boxed, red_arg(void), red_arg_boxed)]
    pub fn failure(m: &mut DelabM<'_>) -> R<Obj> {
        super::failure(m)
    }
    /// `withBindingBodyUnusedName` (`d` a `Syntax → DelabM α` closure).
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.withBindingBodyUnusedName", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_binding_body_unused_name(
        m: &mut DelabM<'_>,
        d: Obj,
        preserve_name: bool,
        avoid: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    ) -> R<Obj> {
        super::with_binding_body_unused_name(m, preserve_name, avoid, |m, stx| {
            lean_obj::closure::Closure::from_obj(d)
                .call(m, vec![stx.into_obj()])
                .map_err(Exception::from_obj)
        })
    }
    /// `withMDataOptions` (`x` a `DelabM α` closure).
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.withMDataOptions", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_mdata_options(
        m: &mut DelabM<'_>,
        _inst: lean_types::init::prelude::Inhabited<Obj>,
        x: Obj,
    ) -> R<Obj> {
        super::with_mdata_options(m, |m| run_closure(m, &x))
    }
    /// `withMDatasOptions` (`x` a `DelabM α` closure).
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.withMDatasOptions", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_mdatas_options(
        m: &mut DelabM<'_>,
        _inst: lean_types::init::prelude::Inhabited<Obj>,
        x: Obj,
    ) -> R<Obj> {
        super::with_mdatas_options(m, |m| run_closure(m, &x))
    }
}

/// `Lean.PrettyPrinter.delabLevel l prec : MetaM Syntax.Level`
/// (src/Lean/PrettyPrinter/Delaborator/Basic.lean): the level (its metavariables instantiated
/// under `pp.instantiateMVars`) quoted at `prec`, its metavariables shown per `pp.mvars.levels`.
#[lean_obj::lean_export("Lean.PrettyPrinter.delabLevel", boxed)]
pub fn pp_delab_level(
    m: &mut lean_types::monad::MetaM<'_>,
    l: lean_types::lean::level::Level,
    prec: &Nat,
) -> R<TSyntax> {
    use lean_types::lean::meta::basic::StateApi as _;
    let opts = m.inner().ctx().to_cold().options().clone();
    let l = if crate::pp::delab_options::get_pp_instantiate_mvars(&opts) {
        crate::meta::imports::instantiate_level_mvars(m, l)
    } else {
        l
    };
    let mvars = crate::pp::delab_options::get_pp_mvars_levels(&opts);
    let mctx = m.with_state(|s| s.mctx().clone());
    Ok(::lean_obj::retype(
        crate::data::vocab::level_pp::entries::level_quote(
            l,
            prec,
            mvars,
            find_level_index_pap(mctx.into_obj()).into_obj(),
        ),
    ))
}

/// `addDelabTermInfo._lam_0` (src/Lean/PrettyPrinter/Delaborator/Basic.lean): `fun _ => pure s`,
/// the documentation closure made of `docString?`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Delaborator.addDelabTermInfo._redArg._lam_0",
    world,
    boxed
)]
pub fn add_delab_term_info_lam_0(s: Obj, _pp_ctx: &Obj) -> Obj {
    // an `IO` result: `EST.Out`
    lean_obj::closure::est_out(Ok(s))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_instmonadeio_redarg() -> lean_obj::Obj = "l_instMonadEIO___redArg";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_lean_meta_instmonadmetam_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__0___boxed" / 7;
        pap fn p_l_lean_meta_instmonadmetam_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__1___boxed" / 9;
        pap fn p_l_lean_prettyprinter_delaborator_failure_boxed_0() -> lean_obj::closure::Closure = "l_Lean_PrettyPrinter_Delaborator_failure___boxed" / 8;
        pap fn p_l_lean_prettyprinter_delaborator_orelse_boxed_0() -> lean_obj::closure::Closure = "l_Lean_PrettyPrinter_Delaborator_orElse___boxed" / 10;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_pure_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_pure___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.attrApp_delab_", module = "Lean.PrettyPrinter.Delaborator.Basic")] pub c_l_lean_prettyprinter_delaborator_attrapp_delab "Lean.PrettyPrinter.Delaborator.attrApp_delab_" = {
        let v1621_x_1 = s("ident");
        let v1622_x_1 = f_l_lean_name_mkstr1(v1621_x_1.clone());
        let v1623_x_1 = ctor(0, [v1622_x_1.clone()], 0).finish();
        let v1619_x_1 = 0u8;
        let v1619_x_2 = s("app_delab");
        let v1623_x_2 = ctor(6, [v1619_x_2.clone()], 1).u8(0, v1619_x_1).finish();
        let v1617_x_1 = s("andthen");
        let v1623_x_3 = f_l_lean_name_mkstr1(v1617_x_1.clone());
        let v1615_x_1 = ctor(2, [v1623_x_3.clone(), v1623_x_2.clone(), v1623_x_1.clone()], 0).finish();
        let v1615_x_2 = nat(1022);
        let v1614_x_1 = s("attrApp_delab_");
        let v1614_x_2 = s("Delaborator");
        let v1614_x_3 = s("PrettyPrinter");
        let v1614_x_4 = s("Lean");
        let v1615_x_3 = f_l_lean_name_mkstr4(v1614_x_4.clone(), v1614_x_3.clone(), v1614_x_2.clone(), v1614_x_1.clone());
        ctor(3, [v1615_x_3.clone(), v1615_x_2.clone(), v1615_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.instAlternativeDelabM", module = "Lean.PrettyPrinter.Delaborator.Basic")] pub c_l_lean_prettyprinter_delaborator_instalternativedelabm "Lean.PrettyPrinter.Delaborator.instAlternativeDelabM" = {
        let v1634_x_1 = f_l_instmonadeio_redarg();
        let x_1 = f_l_statereft_x27_instmonad_redarg(v1634_x_1.clone());
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0());
        let x_8 = obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0());
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = obj(p_l_lean_meta_instmonadmetam_lam_0_boxed_0());
        let x_28 = obj(p_l_lean_meta_instmonadmetam_lam_1_boxed_0());
        let x_29 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_30 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_31 = ctor(0, [x_29.clone(), x_30.clone()], 0).finish();
        let x_32 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_33 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_60 = ctor(0, [x_31.clone(), x_27.clone(), x_34.clone(), x_33.clone(), x_32.clone()], 0).finish();
        let x_35 = x_60.clone();
        let x_59 = ctor(0, [x_35.clone(), x_28.clone()], 0).finish();
        let x_36 = x_59.clone();
        let x_37 = f_l_statereft_x27_instmonad_redarg(x_36.clone());
        let x_38 = x_37.ctor().expect("a constructor object").field(0).clone();
        let x_39 = x_38.ctor().expect("a constructor object").field(0).clone();
        let x_40 = x_38.ctor().expect("a constructor object").field(2).clone();
        let x_41 = x_38.ctor().expect("a constructor object").field(3).clone();
        let x_42 = x_38.ctor().expect("a constructor object").field(4).clone();
        let _x_43 = boxed(0);
        let x_45 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_42.clone()));
        let x_46 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_41.clone()));
        let x_47 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_40.clone()));
        let x_48 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_39.clone()));
        let x_49 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_39.clone()));
        let x_50 = ctor(0, [x_48.clone(), x_49.clone()], 0).finish();
        let x_51 = obj(p_l_readert_pure_boxed_3(boxed(0), boxed(0), x_37.clone()));
        let x_56 = ctor(0, [x_50.clone(), x_51.clone(), x_47.clone(), x_46.clone(), x_45.clone()], 0).finish();
        let x_52 = x_56.clone();
        let x_53 = obj(p_l_lean_prettyprinter_delaborator_failure_boxed_0());
        let x_54 = obj(p_l_lean_prettyprinter_delaborator_orelse_boxed_0());
        ctor(0, [x_52.clone(), x_53.clone(), x_54.clone()], 0).finish()
    } }
}
