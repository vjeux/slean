//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/EPR/Pass.lean` (Copyright (c) 2026 Lean
//! FRO, LLC, Apache 2.0): the preprocessing pass that detects a many-sorted EPR problem among the
//! hypotheses (its sorts, elements and predicates from the local context, its ground and
//! quantified facts) and encodes it into bit vectors.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::level::{Level, LevelView};
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    EprBvProblem, EprBvProblemApi, EprProblem, EprProblemApi, PredEncoding, PredInfo, PredInfoApi,
    QuantifiedFact, QuantifiedFactApi, SortId, SortIdApi, SortInfo, SortInfoApi,
};
use lean_types::lean::meta::tactic::bv_decide::epr::pass::{SortCandidate, SortCandidateApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    Pass, PassApi, PreProcessStateApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::tactic::bv_decide::syntax::{BVDecideConfigApi, EprSymBreak};
use lean_types::monad::{MetaM, PreProcessM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, HashSetExt};

use crate::core::rt::message::{MessageData, ToMessageData};
use crate::meta::expr_match::safe::app_args_m;

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV_EPR = "Meta.Tactic.bv.epr",
    BOOL = "Bool",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
    BOOL_NOT = "Bool.not",
    BOOL_AND = "Bool.and",
    BOOL_OR = "Bool.or",
    BOOL_XOR = "Bool.xor",
    BEQ_BEQ = "BEq.beq",
    DECIDE = "Decidable.decide",
    COND = "cond",
    ITE = "ite",
    TRUE = "True",
    FALSE = "False",
    NOT = "Not",
    AND = "And",
    OR = "Or",
    IFF = "Iff",
    EQ = "Eq",
    NONEMPTY = "Nonempty",
    CLASSICAL_OF_NONEMPTY = "Classical.ofNonempty",
}

fn ptr(e: &Expr) -> ExprPtr {
    ExprPtr::mk(e.clone())
}

fn sort_id(n: usize) -> SortId {
    SortId::mk(Nat::from_u64(n as u64))
}

fn default_sort_candidate() -> SortCandidate {
    <SortCandidate as lean_types::derive::Inhabited>::default_value()
}

/// `DetectState`.
struct DetectState {
    /// The sort candidates.
    sorts: HashMap<SortId, SortCandidate>,
    /// Each sort's type (by pointer).
    sort_ids: HashMap<ExprPtr, SortId>,
    next_sort_id: usize,
    /// Each sort element's sort (by pointer).
    elements: HashMap<ExprPtr, SortId>,
    /// The predicate candidates (by pointer).
    preds: HashMap<ExprPtr, PredInfo>,
    ground_facts: Vec<Hyp>,
    quantified_facts: Vec<QuantifiedFact>,
    /// The hypotheses outside of the problem.
    remaining_hyps: Vec<Hyp>,
}

impl DetectState {
    fn new() -> Self {
        DetectState {
            sorts: HashMap::empty(),
            sort_ids: HashMap::empty(),
            next_sort_id: 0,
            elements: HashMap::empty(),
            preds: HashMap::empty(),
            ground_facts: Vec::new(),
            quantified_facts: Vec::new(),
            remaining_hyps: Vec::new(),
        }
    }

    /// `DetectM.getSort? type`.
    fn get_sort_q(&self, ty: &Expr) -> Option<SortId> {
        self.sort_ids.get(&ptr(ty)).cloned()
    }

    /// `DetectM.registerSort type level`.
    fn register_sort(&mut self, s: &mut SymM<'_>, ty: Expr, level: Level) -> Res<()> {
        let ty = crate::sym::sym_m::share(s, ty)?;
        let id = sort_id(self.next_sort_id);
        let sorts = std::mem::replace(&mut self.sorts, HashMap::empty());
        self.sorts = sorts.insert(
            id.clone(),
            SortCandidate::mk(ty.clone(), level, LArray::new()),
        );
        let ids = std::mem::replace(&mut self.sort_ids, HashMap::empty());
        self.sort_ids = ids.insert(ptr(&ty), id);
        self.next_sort_id += 1;
        Ok(())
    }

    /// `DetectM.registerElement elem sort`.
    fn register_element(&mut self, elem: Expr, sort: SortId) {
        if let Some(info) = self.sorts.get(&sort).cloned() {
            let elems = info.elements().clone().push(elem.clone());
            let sorts = std::mem::replace(&mut self.sorts, HashMap::empty());
            self.sorts = sorts.insert(sort.clone(), info.with_elements(elems));
        }
        let elements = std::mem::replace(&mut self.elements, HashMap::empty());
        self.elements = elements.insert(ptr(&elem), sort);
    }

    /// `DetectM.registerPred pred argumentSorts encoding`.
    fn register_pred(
        &mut self,
        s: &mut SymM<'_>,
        pred: Expr,
        argument_sorts: Vec<SortId>,
        encoding: PredEncoding,
    ) -> Res<()> {
        let pred = crate::sym::sym_m::share(s, pred)?;
        let preds = std::mem::replace(&mut self.preds, HashMap::empty());
        self.preds = preds.insert(
            ptr(&pred),
            PredInfo::mk(LArray::from_vec(argument_sorts), encoding),
        );
        Ok(())
    }

    /// `DetectM.predType? type`: `α₁ → … → αₙ → Prop/Bool` (non-dependent, `n > 0`) over sorts.
    fn pred_type_q(&self, ty: &Expr) -> Option<(Vec<SortId>, PredEncoding)> {
        let mut acc = Vec::new();
        let mut ty = ty.clone();
        loop {
            match ty.view() {
                ExprView::Sort { u } if matches!(u.view(), LevelView::Zero) => {
                    return (!acc.is_empty()).then_some((acc, PredEncoding::Prop));
                }
                ExprView::Const { decl_name, us }
                    if *decl_name == *BOOL.get() && us.iter().next().is_none() =>
                {
                    return (!acc.is_empty()).then_some((acc, PredEncoding::Bool));
                }
                ExprView::ForallE {
                    binder_type, body, ..
                } => {
                    if crate::data::vocab::expr::has_loose_bvars(body) {
                        return None;
                    }
                    acc.push(self.get_sort_q(binder_type)?);
                    let b = body.clone();
                    ty = b;
                }
                _ => return None,
            }
        }
    }

    /// `DetectM.processLocalDecl decl`: a type (`α : Type u`) becomes a sort candidate, a member
    /// of one its element, a predicate over them a predicate candidate.
    fn process_local_decl(&mut self, s: &mut SymM<'_>, decl: &LocalDecl) -> Res<()> {
        use crate::data::vocab::local_context as lc;
        if lc::is_implementation_detail(decl) || lc::is_let(decl, false) {
            return Ok(());
        }
        let ty = crate::sym::instantiate_mvars_s::instantiate_mvars_s(s, lc::ty(decl))?;
        if let ExprView::Sort { u } = ty.view()
            && let LevelView::Succ { a0: u } = u.view()
        {
            let u = u.clone();
            let e = crate::sym::sym_m::share(s, lc::to_expr(decl.clone()))?;
            return self.register_sort(s, e, u);
        }
        if let Some(sort) = self.get_sort_q(&ty) {
            let e = crate::sym::sym_m::share(s, lc::to_expr(decl.clone()))?;
            self.register_element(e, sort);
            return Ok(());
        }
        if let Some((sorts, encoding)) = self.pred_type_q(&ty) {
            let e = crate::sym::sym_m::share(s, lc::to_expr(decl.clone()))?;
            return self.register_pred(s, e, sorts, encoding);
        }
        Ok(())
    }
}

/// `ScanM`'s context and state: the sorts of the leading quantifiers, whether the fact mentions a
/// sort's element or predicate, and the `(term, depth)` pairs already checked.
struct Scan<'d> {
    det: &'d DetectState,
    bound_sorts: Vec<SortId>,
    mentions_sort: bool,
    cache: HashSet<lean_types::Prod<ExprPtr, Nat>>,
}

impl Scan<'_> {
    /// `ScanM.checkTerm e depth`: the sort of a bound variable or of a sort element.
    fn check_term(&mut self, e: &Expr, depth: usize) -> Option<SortId> {
        if let ExprView::Bvar { de_bruijn_index } = e.view() {
            let idx = de_bruijn_index.to_u64().map_or(usize::MAX, |i| i as usize);
            if idx < depth {
                return None;
            }
            let idx = idx - depth;
            let pos = self.bound_sorts.len().saturating_sub(1).saturating_sub(idx);
            return self.bound_sorts.get(pos).cloned();
        }
        let sort = self.det.elements.get(&ptr(e)).cloned()?;
        self.mentions_sort = true;
        Some(sort)
    }

    /// `ScanM.checkEq α lhs rhs depth`.
    fn check_eq(&mut self, alpha: &Expr, lhs: &Expr, rhs: &Expr, depth: usize) -> bool {
        let Some(sort) = self.det.get_sort_q(alpha) else {
            return false;
        };
        let Some(lhs_sort) = self.check_term(lhs, depth) else {
            return false;
        };
        let Some(rhs_sort) = self.check_term(rhs, depth) else {
            return false;
        };
        lhs_sort.idx() == sort.idx() && rhs_sort.idx() == sort.idx()
    }

    /// `ScanM.checkPredApp e depth`.
    fn check_pred_app(&mut self, e: &Expr, depth: usize) -> bool {
        let pred = crate::data::vocab::expr::get_app_fn(e);
        let args = crate::data::vocab::expr::get_app_args(e.clone());
        let Some(info) = self.det.preds.get(&ptr(&pred)).cloned() else {
            return false;
        };
        if args.len() != info.argument_sorts().len() {
            return false;
        }
        for (arg, sort) in args.iter().zip(info.argument_sorts().iter()) {
            let Some(arg_sort) = self.check_term(arg, depth) else {
                return false;
            };
            if arg_sort.idx() != sort.idx() {
                return false;
            }
        }
        self.mentions_sort = true;
        true
    }

    /// `ScanM.withCheckCache e depth k`: a `(term, depth)` pair already found good is good.
    fn with_check_cache(
        &mut self,
        m: &mut MetaM<'_>,
        e: &Expr,
        depth: usize,
        k: fn(&mut Self, &mut MetaM<'_>, &Expr, usize) -> Res<bool>,
    ) -> Res<bool> {
        let key = lean_types::Prod::new(ptr(e), Nat::from_u64(depth as u64));
        if self.cache.contains(&key) {
            return Ok(true);
        }
        if k(self, m, e, depth)? {
            let c = std::mem::replace(&mut self.cache, HashSet::empty());
            self.cache = c.insert(key);
            return Ok(true);
        }
        Ok(false)
    }

    /// `ScanM.checkBool e depth`.
    fn check_bool(&mut self, m: &mut MetaM<'_>, e: &Expr, depth: usize) -> Res<bool> {
        self.with_check_cache(m, e, depth, Self::check_bool_go)
    }

    fn check_bool_go(&mut self, m: &mut MetaM<'_>, e: &Expr, depth: usize) -> Res<bool> {
        if app_args_m(m, e, BOOL_TRUE.get(), 0).is_some()
            || app_args_m(m, e, BOOL_FALSE.get(), 0).is_some()
        {
            return Ok(true);
        }
        if let Some(a) = app_args_m(m, e, BOOL_NOT.get(), 1) {
            return self.check_bool(m, &a[0], depth);
        }
        for n in [BOOL_AND.get(), BOOL_OR.get(), BOOL_XOR.get()] {
            if let Some(a) = app_args_m(m, e, n, 2) {
                return Ok(self.check_bool(m, &a[0], depth)? && self.check_bool(m, &a[1], depth)?);
            }
        }
        if let Some(a) = app_args_m(m, e, BEQ_BEQ.get(), 4) {
            if crate::meta::expr_match::safe::is_const_of(&a[0], BOOL.get()) {
                return Ok(self.check_bool(m, &a[2], depth)? && self.check_bool(m, &a[3], depth)?);
            }
            return Ok(false);
        }
        if let Some(a) = app_args_m(m, e, DECIDE.get(), 2) {
            return self.check_prop(m, &a[0], depth);
        }
        if let Some(a) = app_args_m(m, e, COND.get(), 4) {
            return Ok(self.check_bool(m, &a[1], depth)?
                && self.check_bool(m, &a[2], depth)?
                && self.check_bool(m, &a[3], depth)?);
        }
        if let Some(a) = app_args_m(m, e, ITE.get(), 5) {
            return Ok(self.check_prop(m, &a[1], depth)?
                && self.check_bool(m, &a[3], depth)?
                && self.check_bool(m, &a[4], depth)?);
        }
        if self.check_pred_app(e, depth) {
            return Ok(true);
        }
        // `isBoolAtom e`
        if let ExprView::Fvar { fvar_id } = e.view() {
            let ty = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar_id.clone())?;
            return Ok(crate::meta::expr_match::safe::is_const_of(&ty, BOOL.get()));
        }
        Ok(false)
    }

    /// `ScanM.checkProp e depth`: whether `e` is (approximately) a quantifier free EPR
    /// proposition under `depth` binders.
    fn check_prop(&mut self, m: &mut MetaM<'_>, e: &Expr, depth: usize) -> Res<bool> {
        self.with_check_cache(m, e, depth, Self::check_prop_go)
    }

    fn check_prop_go(&mut self, m: &mut MetaM<'_>, e: &Expr, depth: usize) -> Res<bool> {
        if let ExprView::ForallE {
            binder_type, body, ..
        } = e.view()
        {
            if crate::meta::imports::expr_has_loose_bvar(body, 0) {
                return Ok(false);
            }
            let (dom, body) = (binder_type.clone(), body.clone());
            return Ok(self.check_prop(m, &dom, depth)? && self.check_prop(m, &body, depth + 1)?);
        }
        if app_args_m(m, e, TRUE.get(), 0).is_some() || app_args_m(m, e, FALSE.get(), 0).is_some() {
            return Ok(true);
        }
        if let Some(a) = app_args_m(m, e, NOT.get(), 1) {
            return self.check_prop(m, &a[0], depth);
        }
        for n in [AND.get(), OR.get(), IFF.get()] {
            if let Some(a) = app_args_m(m, e, n, 2) {
                return Ok(self.check_prop(m, &a[0], depth)? && self.check_prop(m, &a[1], depth)?);
            }
        }
        if let Some(a) = app_args_m(m, e, EQ.get(), 3) {
            let (alpha, lhs, rhs) = (&a[0], &a[1], &a[2]);
            if crate::data::vocab::expr::is_prop(alpha) {
                return Ok(self.check_prop(m, lhs, depth)? && self.check_prop(m, rhs, depth)?);
            }
            if crate::meta::expr_match::safe::is_const_of(alpha, BOOL.get()) {
                return Ok(self.check_bool(m, lhs, depth)? && self.check_bool(m, rhs, depth)?);
            }
            return Ok(self.check_eq(alpha, lhs, rhs, depth));
        }
        if let Some(a) = app_args_m(m, e, COND.get(), 4) {
            return Ok(self.check_bool(m, &a[1], depth)?
                && self.check_prop(m, &a[2], depth)?
                && self.check_prop(m, &a[3], depth)?);
        }
        if let Some(a) = app_args_m(m, e, ITE.get(), 5) {
            return Ok(self.check_prop(m, &a[1], depth)?
                && self.check_prop(m, &a[3], depth)?
                && self.check_prop(m, &a[4], depth)?);
        }
        if self.check_pred_app(e, depth) {
            return Ok(true);
        }
        // `isPropAtom e`
        if let ExprView::Fvar { fvar_id } = e.view() {
            let ty = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar_id.clone())?;
            return Ok(crate::data::vocab::expr::is_prop(&ty));
        }
        Ok(false)
    }
}

/// `checkFact? hyp`: the sorts of the leading quantifiers of an EPR hypothesis (none for a ground
/// one that mentions a sort), `none` when it is not one.
fn check_fact_q(s: &mut SymM<'_>, det: &DetectState, hyp: &Hyp) -> Res<Option<Vec<SortId>>> {
    // `stripQuantifiers`
    let mut bound_sorts = Vec::new();
    let mut body = hyp.r#type().clone();
    while let ExprView::ForallE {
        binder_type,
        body: b,
        ..
    } = body.view()
    {
        let Some(sort) = det.get_sort_q(binder_type) else {
            break;
        };
        bound_sorts.push(sort);
        let b = b.clone();
        body = b;
    }
    let empty_sort = bound_sorts.iter().any(|sort| match det.sorts.get(sort) {
        Some(info) => info.elements().is_empty(),
        None => {
            crate::sym::sym_m::lean_panic(
                "PANIC at Std.DHashMap.Internal.AssocList.get! Std.Data.DHashMap.Internal.AssocList.Basic:163:11: key is not present in hash table",
            );
            default_sort_candidate().elements().is_empty()
        }
    });
    if empty_sort {
        let t = hyp.r#type().clone();
        crate::core::rt::trace::trace(s, META_TACTIC_BV_EPR.get(), move || {
            crate::m!("Discarding fact as it mentions empty sorts: ", t)
        })?;
        return Ok(None);
    }
    let bound_empty = bound_sorts.is_empty();
    let mut scan = Scan {
        det,
        bound_sorts,
        mentions_sort: false,
        cache: HashSet::empty(),
    };
    let ok = scan.check_prop(s.inner_mut(), &body, 0)?;
    if !ok || (bound_empty && !scan.mentions_sort) {
        return Ok(None);
    }
    Ok(Some(scan.bound_sorts))
}

/// `detectEprProblem hyps`: the sort, element and predicate candidates from the local context,
/// an element from a `Nonempty` instance for each sort that has none, the hypotheses sorted into
/// ground facts, quantified facts and the rest, and the problem assembled.
pub fn detect_epr_problem(s: &mut SymM<'_>, hyps: &[Hyp]) -> Res<(EprProblem, Vec<Hyp>)> {
    use lean_types::lean::meta::basic::ContextApi;
    let mut det = DetectState::new();
    let lctx = s.inner().ctx().lctx().clone();
    for decl in crate::meta::meta_tactic::calls::lctx_decls(&lctx) {
        det.process_local_decl(s, &decl)?;
    }
    // `ensureHasElement`
    let sorts: Vec<(SortId, SortCandidate)> = det.sorts.fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    for (sort, info) in sorts {
        if !info.elements().is_empty() {
            continue;
        }
        let u = Level::succ(info.level().clone());
        let us = lean_types::List::from_vec(vec![u]);
        let query = crate::sym::sym_m::share(
            s,
            Expr::app(
                Expr::r#const(NONEMPTY.get().clone(), us.clone()),
                info.r#type().clone(),
            ),
        )?;
        if let Some(inst) = crate::sym::synth_instance::synth_instance_q(s, query)?
            .get()
            .cloned()
        {
            let elem = crate::sym::sym_m::share(
                s,
                Expr::app(
                    Expr::app(
                        Expr::r#const(CLASSICAL_OF_NONEMPTY.get().clone(), us),
                        info.r#type().clone(),
                    ),
                    inst,
                ),
            )?;
            det.register_element(elem, sort);
        }
    }
    for hyp in hyps {
        match check_fact_q(s, &det, hyp)? {
            None => det.remaining_hyps.push(hyp.clone()),
            Some(bound) if bound.is_empty() => det.ground_facts.push(hyp.clone()),
            Some(bound) => det
                .quantified_facts
                .push(QuantifiedFact::mk(hyp.clone(), LArray::from_vec(bound))),
        }
    }
    // `assemble`
    let mut sort_info: HashMap<SortId, SortInfo> = HashMap::empty();
    let mut sort_map: HashMap<Expr, SortId> = HashMap::empty();
    let sorts: Vec<(SortId, SortCandidate)> = det.sorts.fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    for (sort, info) in sorts {
        if info.elements().is_empty() {
            continue;
        }
        sort_info = sort_info.insert(
            sort.clone(),
            SortInfo::mk(
                info.r#type().clone(),
                info.level().clone(),
                info.elements().clone(),
            ),
        );
        for elem in info.elements().iter() {
            sort_map = sort_map.insert(elem.clone(), sort.clone());
        }
    }
    let preds: Vec<(ExprPtr, PredInfo)> = det.preds.fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    let mut pred_info: HashMap<Expr, PredInfo> = HashMap::empty();
    for (pred, info) in preds {
        if info
            .argument_sorts()
            .iter()
            .all(|sort| sort_info.contains(sort))
        {
            pred_info = pred_info.insert(pred.expr().clone(), info);
        }
    }
    let problem = EprProblem::mk(
        sort_info,
        sort_map,
        pred_info,
        HashMap::empty(),
        LArray::from_vec(det.ground_facts),
        LArray::from_vec(det.quantified_facts),
    );
    Ok((problem, det.remaining_hyps))
}

/// A message's `(a, b)` (`ToMessageData (α × β)`: `.paren (a ++ "," ++ Format.line ++ b)`).
fn msg_pair(a: MessageData, b: MessageData) -> MessageData {
    use crate::data::vocab::message as vm;
    vm::message_paren(MessageData::compose(
        MessageData::compose(
            MessageData::compose(a, crate::core::rt::message::of_str(",")),
            crate::core::rt::message::of_format(
                lean_types::init::data::format::basic::Format::line(),
            ),
        ),
        b,
    ))
}

/// A message's list `[a, b, …]` (`ToMessageData (Array α)`, through the list).
fn msg_list(items: Vec<MessageData>) -> MessageData {
    crate::core::rt::message::of_list(lean_types::List::from_vec(items))
}

fn nat_msg(n: &Nat) -> MessageData {
    crate::core::rt::message::of_text(&n.to_string())
}

/// `traceProblem problem`: the detected problem's sorts, predicates and facts.
fn trace_problem(m: &mut MetaM<'_>, problem: &EprProblem) -> Res<()> {
    crate::core::rt::trace::with_trace_node(
        m,
        META_TACTIC_BV_EPR.get(),
        crate::core::rt::trace::default_trace_result,
        |_, _| Ok(crate::core::rt::message::of_str("Detected EPR problem")),
        |m| {
            let mut sorts: Vec<(SortId, SortInfo)> =
                problem.sort_info().fold(Vec::new(), |mut v, k, x| {
                    v.push((k.clone(), x.clone()));
                    v
                });
            crate::sym::bv_decide::normalize::rewrite::qsort(&mut sorts, &|a, b| {
                a.0.idx() < b.0.idx()
            });
            for (sort_id, info) in &sorts {
                let elems: Vec<MessageData> = info
                    .elements()
                    .iter()
                    .map(|e| e.to_message_data())
                    .collect();
                let msg = crate::m!(
                    "sort ",
                    nat_msg(sort_id.idx()),
                    " : ",
                    info.r#type().clone(),
                    " with elements ",
                    msg_list(elems)
                );
                crate::core::rt::trace::trace(m, META_TACTIC_BV_EPR.get(), move || msg)?;
            }
            let mut preds: Vec<(Expr, PredInfo)> =
                problem.pred_info().fold(Vec::new(), |mut v, k, x| {
                    v.push((k.clone(), x.clone()));
                    v
                });
            crate::sym::bv_decide::normalize::rewrite::qsort(&mut preds, &|a, b| {
                slean_leanobj::expr_lt::lt(&a.0, &b.0)
            });
            for (pred, info) in &preds {
                let args: Vec<MessageData> = info
                    .argument_sorts()
                    .iter()
                    .map(|s| {
                        let ty = match problem.sort_info().get(s) {
                            Some(si) => si.r#type().clone(),
                            None => {
                                crate::sym::sym_m::lean_panic(
                                    "PANIC at Std.DHashMap.Internal.AssocList.get! Std.Data.DHashMap.Internal.AssocList.Basic:163:11: key is not present in hash table",
                                );
                                super::basic::default_expr()
                            }
                        };
                        msg_pair(nat_msg(s.idx()), ty.to_message_data())
                    })
                    .collect();
                let msg = crate::m!("predicate ", pred.clone(), " over ", msg_list(args));
                crate::core::rt::trace::trace(m, META_TACTIC_BV_EPR.get(), move || msg)?;
            }
            for fact in problem.ground_facts().iter() {
                let t = fact.r#type().clone();
                crate::core::rt::trace::trace(m, META_TACTIC_BV_EPR.get(), move || {
                    crate::m!("ground fact: ", t)
                })?;
            }
            for fact in problem.quantified_facts().iter() {
                let idxs: Vec<MessageData> = fact
                    .bound_sorts()
                    .iter()
                    .map(|s| nat_msg(s.idx()))
                    .collect();
                let t = fact.hyp().r#type().clone();
                crate::core::rt::trace::trace(m, META_TACTIC_BV_EPR.get(), move || {
                    crate::m!("quantified fact ", msg_list(idxs), " : ", t)
                })?;
            }
            Ok(())
        },
        true,
        "",
    )
}

/// `detectAndEncode g hyps symBreak`: in `g`'s context, the EPR problem among `hyps` (none
/// without facts), its sorts inferred, and its `BitVec` encoding; with the hypotheses left out.
fn detect_and_encode(
    s: &mut SymM<'_>,
    g: &MVarId,
    hyps: &[Hyp],
    sym_break: EprSymBreak,
) -> Res<Option<(Vec<Hyp>, EprBvProblem)>> {
    use lean_types::lean::meta::basic::ContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), g.clone())?;
    let meta_ctx = crate::core::rt::core_m::copy_of(s.inner().ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    s.with_inner(
        |meta| meta.rebind(&meta_ctx),
        |s| {
            let (problem, remaining) = detect_epr_problem(s, hyps)?;
            if problem.ground_facts().is_empty() && problem.quantified_facts().is_empty() {
                return Ok(None);
            }
            let problem = super::sort_inference::infer_sorts(s.inner_mut(), &problem)?;
            trace_problem(s.inner_mut(), &problem)?;
            let bv_problem = super::bit_vec::epr2_bit_vec(s, &problem, g, sym_break)?;
            Ok(Some((remaining, bv_problem)))
        },
    )
}

/// `eprDetectPass.run'`: the EPR problem detected among the hypotheses and encoded into bit
/// vectors, its facts replaced by the encoding's ground facts (the quantified ones kept for the
/// CEGAR loop); never closes the goal.
pub fn epr_detect_run(m: &mut PreProcessM<'_>) -> Res<bool> {
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::PreProcessContextApi;
    let g = m.with_state(|s| crate::sym::bv_decide::normalize::basic::target_mvar_id(s.target()));
    let sym_break = m.ctx().config().epr_sym_break();
    let hyps: Vec<Hyp> = m.with_state(|s| s.hypotheses().iter().cloned().collect());
    let r = detect_and_encode(
        crate::sym::bv_decide::normalize::basic::sym(m),
        &g,
        &hyps,
        sym_break,
    )?;
    let Some((remaining, bv_problem)) = r else {
        return Ok(false);
    };
    let ground: Vec<Hyp> = bv_problem.ground_facts().iter().cloned().collect();
    m.state().update(|s| {
        s.with_hypotheses(LArray::from_vec(remaining))
            .with_epr_bv_problem(bv_problem)
    });
    crate::sym::bv_decide::normalize::basic::add_hyps(m, ground)?;
    Ok(false)
}

/// `eprDetectPass._lam_0`: the pass's `run'`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.EPR.eprDetectPass._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_epr_detect_run(m: &mut PreProcessM<'_>) -> Res<lean_obj::Obj> {
    Ok(lean_obj::Obj::boxed(epr_detect_run(m)? as usize))
}

lean_obj::import! {
    /// `eprDetectPass._lam_0` (`_boxed`: `PreProcessM`'s eleven context arguments and the world).
    pap fn epr_detect_run_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_EPR_eprDetectPass___lam__0___boxed" / 12;
}

/// `eprDetectPass`: the pass named `eprDetectPass`, its `run'` the exported body (a closure over
/// it, as the compiled constant holds it).
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.EPR.eprDetectPass",
    module = "Lean.Meta.Tactic.BVDecide.EPR.Pass"
)]
pub fn epr_detect_pass() -> Pass {
    Pass::mk(
        Name::str(Name::anonymous(), lean_obj::LString::new("eprDetectPass")),
        epr_detect_run_pap().into_obj(),
    )
}
