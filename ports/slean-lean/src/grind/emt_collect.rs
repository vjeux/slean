//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean`, part three: pattern
//! inference. The `CollectorM` collectors (`OldCollector.collect` and the new `collect` with
//! `normalizePattern?`), `collectPatterns?`, `collectGroundPattern?`, `collectSingletons`,
//! `collectUsedPriorities`, `getPropTypes`, `EMatchTheoremKind.gen`,
//! `mkEMatchTheoremUsingSingletonPatterns` and `mkEMatchTheoremWithKind?`.
//!
//! `CollectorM` (`ReaderT Collector.Context (StateRefT Collector.State NormalizePattern.M)`) is
//! the struct `Coll` here: the proof and the theorem's variables, the patterns found, `done`,
//! and NormalizePattern's state (`crate::grind::normalize_pattern::St`); `set saved` restores a clone.
//!
//! Safe code over MetaM, lean-types views and lean-containers; entries from export!.

use crate::grind::normalize_pattern::{
    St, is_candidate_symbol, normalize, symbol_priorities_get_prio,
};
/// The `EMatchTheorem` items this file calls (their ports and option globals).
mod emt {
    pub use crate::grind::e_match_theorem::log_pattern_when;
    pub use crate::grind::emt_misc::entry_pp_pattern as pp_pattern;
    pub use crate::lean_globals::lean::meta::tactic::grind::e_match_theorem::{
        CHECK_INFER_PATTERN_DISCREPANCY, INFER_PATTERN,
    };
}
use crate::core::rt::message::indent_d;
use crate::m;
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::head_index::HeadIndex;
use lean_types::lean::meta::tactic::grind::e_match_theorem::{
    CheckCoverageResultView, PatternArgKind,
};
use lean_types::lean::meta::tactic::grind::extension::SymbolPriorities;
use lean_types::lean::meta::tactic::grind::extension::{
    EMatchTheorem, EMatchTheoremApi, EMatchTheoremKind, EMatchTheoremKindView,
};
use lean_types::lean::meta::tactic::grind::theorems::Origin;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::hash_set::HashSetExt;

type Res<T> = Result<T, lean_types::lean::exception::Exception>;

names! {
    CLS_PATTERN = "grind.debug.ematch.pattern";
    CLS_EMATCH_PATTERN = "grind.ematch.pattern";
}

/// `CollectorM`'s context and state with NormalizePattern's.
struct Coll<'p> {
    proof: Expr,
    xs: LArray<Expr>,
    patterns: Vec<Expr>,
    done: bool,
    np: St<'p>,
}

fn trace(
    m: &mut MetaM<'_>,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> Res<()> {
    crate::core::rt::trace::trace(m, CLS_PATTERN.get(), msg)
}

fn is_rethrown(ex: &lean_types::lean::exception::Exception) -> bool {
    crate::env::exception::is_interrupt(ex) || crate::env::core_m::is_runtime(ex.clone())
}

fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

fn app_args(e: &Expr) -> Vec<Expr> {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    args
}

fn is_support(k: &PatternArgKind) -> bool {
    !matches!(k, PatternArgKind::Relevant)
}

fn abstract_xs(e: &Expr, xs: &LArray<Expr>) -> Expr {
    slean_leanobj::abstract_::abstract_(e, xs)
}

fn has_loose_bvars(e: &Expr) -> bool {
    use lean_types::expr_data::ExprDataApi;
    e.loose_bvar_range() > 0
}

/// `getPropTypes xs` (private): the types of the propositional `xs`.
fn get_prop_types(m: &mut MetaM<'_>, xs: &[Expr]) -> Res<Vec<Expr>> {
    let mut out = Vec::new();
    for x in xs {
        let ty = crate::grind::meta_calls::infer_type(m, x.clone())?;
        if crate::grind::meta_calls::is_prop(m, ty.clone())? {
            out.push(ty);
        }
    }
    Ok(out)
}

/// `isPatternFnCandidate f` (private).
fn is_pattern_fn_candidate(c: &Coll<'_>, f: &Expr) -> bool {
    match f.view() {
        ExprView::Const { decl_name, .. } => is_candidate_symbol(&c.np, decl_name, true),
        ExprView::Fvar { .. } => !c.xs.iter().any(|x| x == f),
        _ => false,
    }
}

fn bvars_set(np: &St<'_>) -> HashSet<Nat> {
    let mut set = <HashSet<Nat> as HashSetExt<Nat>>::empty();
    for b in np.bvars_found.iter() {
        set = set.insert(b.clone());
    }
    set
}

/// `addNewPattern p` (private).
fn add_new_pattern(m: &mut MetaM<'_>, c: &mut Coll<'_>, p: Expr) -> Res<()> {
    let pp = p.clone();
    trace(m, || m!("found pattern: ", emt::pp_pattern(pp)))?;
    let found = bvars_set(&c.np);
    let num_params = Nat::from_u64(c.xs.len() as u64);
    let cov = crate::grind::emt_core::check_coverage(m, &c.proof, &num_params, &found)?;
    let done = matches!(cov.view(), CheckCoverageResultView::Ok);
    if done {
        trace(m, || m!("found full coverage"))?;
    }
    c.patterns.push(p);
    c.done = done;
    Ok(())
}

/// `collectPatternBVars p` (private): the pattern variables of `p`, newest first.
fn collect_pattern_bvars(p: &Expr) -> Vec<Nat> {
    fn go(e: &Expr, s: &mut Vec<Nat>) {
        match e.view() {
            ExprView::App { r#fn, arg } => {
                go(r#fn, s);
                go(arg, s);
            }
            ExprView::Mdata { expr, .. } => go(expr, s),
            ExprView::Bvar { de_bruijn_index } => {
                if !s.contains(de_bruijn_index) {
                    s.insert(0, de_bruijn_index.clone());
                }
            }
            _ => {}
        }
    }
    let mut s = Vec::new();
    go(p, &mut s);
    s
}

/// `OldCollector.diff s found` (private).
fn diff(s: Vec<Nat>, found: &[Nat]) -> Vec<Nat> {
    if found.is_empty() {
        s
    } else {
        s.into_iter().filter(|x| !found.contains(x)).collect()
    }
}

/// `OldCollector.hasChildWithSameNewBVars p argKinds alreadyFound` (private).
fn has_child_with_same_new_bvars(
    p: &Expr,
    arg_kinds: &[PatternArgKind],
    already_found: &[Nat],
) -> bool {
    let s = diff(collect_pattern_bvars(p), already_found);
    for (arg, kind) in app_args(p).iter().zip(arg_kinds.iter()) {
        if is_support(kind) {
            continue;
        }
        if matches!(arg.view(), ExprView::Bvar { .. }) {
            continue;
        }
        if crate::grind::e_match_theorem::is_offset_pattern_q(arg)
            .get()
            .is_some()
        {
            continue;
        }
        let s_arg = diff(collect_pattern_bvars(arg), already_found);
        if s.iter().all(|x| s_arg.contains(x)) {
            return true;
        }
    }
    false
}

fn arg_kinds(m: &mut MetaM<'_>, f: &Expr, num_args: usize) -> Res<Vec<PatternArgKind>> {
    let ks = get_pattern_arg_kinds(m, f.clone(), Nat::from_u64(num_args as u64))?;
    Ok(ks.iter().map(|k| k.get()).collect())
}

/// `OldCollector.collect e` (private).
fn old_collect(m: &mut MetaM<'_>, c: &mut Coll<'_>, e: &Expr) -> Res<()> {
    if c.done {
        return Ok(());
    }
    match e.view() {
        ExprView::App { .. } => {
            let ee = e.clone();
            trace(m, || m!("collect: ", ee))?;
            let f = app_fn(e).clone();
            let args = app_args(e);
            let kinds = arg_kinds(m, &f, args.len())?;
            if is_pattern_fn_candidate(c, &f) {
                let saved = c.np.clone();
                let r: Res<bool> = (|| {
                    let ee = e.clone();
                    trace(m, || m!("candidate: ", ee))?;
                    let p = abstract_xs(e, &c.xs);
                    if !has_loose_bvars(&p) {
                        trace(m, || m!("skip, does not contain pattern variables"))?;
                        return Ok(true);
                    }
                    let p = normalize(m, &mut c.np, &p)?;
                    if saved.bvars_found.len() < c.np.bvars_found.len()
                        && !has_child_with_same_new_bvars(&p, &kinds, &saved.bvars_found)
                    {
                        add_new_pattern(m, c, p)?;
                        return Ok(true);
                    }
                    trace(m, || m!("skip, no new variables covered"))?;
                    c.np = saved.clone();
                    Ok(false)
                })();
                match r {
                    Ok(true) => return Ok(()),
                    Ok(false) => {}
                    Err(ex) if is_rethrown(&ex) => return Err(ex),
                    Err(ex) => {
                        let msg = crate::env::exception::to_message_data(ex.clone());
                        trace(m, || {
                            m!("skip, exception during normalization", indent_d(msg))
                        })?;
                        c.np = saved;
                    }
                }
            }
            for (arg, kind) in args.iter().zip(kinds.iter()) {
                let (a, sup) = (arg.clone(), is_support(kind));
                trace(m, || {
                    m!(
                        "arg: ",
                        a,
                        ", support: ",
                        if sup { "true" } else { "false" }
                    )
                })?;
                if !sup {
                    old_collect(m, c, arg)?;
                }
            }
            Ok(())
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            if is_arrow_props(m, e, binder_type, body)? {
                old_collect(m, c, binder_type)?;
                old_collect(m, c, body)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// `e.isArrow <&&> isProp d <&&> isProp b` (short-circuiting).
fn is_arrow_props(m: &mut MetaM<'_>, e: &Expr, d: &Expr, b: &Expr) -> Res<bool> {
    if !crate::data::vocab::expr::is_arrow(e) {
        return Ok(false);
    }
    if !crate::grind::meta_calls::is_prop(m, d.clone())? {
        return Ok(false);
    }
    crate::grind::meta_calls::is_prop(m, b.clone())
}

/// `sizeOfDiff s₁ s₂` (private): the elements of `s₁` not in `s₂`.
fn size_of_diff(s1: &[Nat], s2: &[Nat]) -> usize {
    s1.len() - s2.iter().filter(|x| s1.contains(x)).count()
}

/// `normalizePattern? e argKinds minIndexable` (private).
fn normalize_pattern_q(
    m: &mut MetaM<'_>,
    c: &mut Coll<'_>,
    e: &Expr,
    kinds: &[PatternArgKind],
    min_indexable: bool,
) -> Res<Option<Expr>> {
    let p = abstract_xs(e, &c.xs);
    if !has_loose_bvars(&p) {
        trace(m, || m!("skip, does not contain pattern variables"))?;
        return Ok(None);
    }
    let before = c.np.clone();
    let r: Res<Option<Expr>> = (|| {
        let p = normalize(m, &mut c.np, &p)?;
        let num_new = size_of_diff(&c.np.bvars_found, &before.bvars_found);
        if num_new == 0 {
            trace(m, || m!("skip, no new variables covered"))?;
            c.np = before.clone();
            return Ok(None);
        }
        if min_indexable {
            let after = c.np.clone();
            for (arg, kind) in app_args(e).iter().zip(kinds.iter()) {
                if is_support(kind) || matches!(arg.view(), ExprView::Fvar { .. }) {
                    continue;
                }
                if crate::grind::e_match_theorem::is_offset_pattern_q(arg)
                    .get()
                    .is_some()
                {
                    continue;
                }
                if is_pattern_fn_candidate(c, app_fn(arg)) {
                    let p_arg = abstract_xs(arg, &c.xs);
                    c.np = before.clone();
                    let _ = normalize(m, &mut c.np, &p_arg)?;
                    let num_arg_new = size_of_diff(&c.np.bvars_found, &before.bvars_found);
                    if num_arg_new == num_new {
                        trace(m, || m!("skip, subsumed by argument"))?;
                        c.np = before.clone();
                        return Ok(None);
                    }
                }
            }
            c.np = after;
        }
        Ok(Some(p))
    })();
    match r {
        Err(ex) if is_rethrown(&ex) => Err(ex),
        Err(ex) => {
            let msg = crate::env::exception::to_message_data(ex.clone());
            trace(m, || {
                m!("skip, exception during normalization", indent_d(msg))
            })?;
            c.np = before;
            Ok(None)
        }
        ok => ok,
    }
}

/// `collect e minIndexable` (private, the new collector's `go`).
fn collect(m: &mut MetaM<'_>, c: &mut Coll<'_>, e: &Expr, min_indexable: bool) -> Res<()> {
    if c.done {
        return Ok(());
    }
    match e.view() {
        ExprView::App { .. } => {
            let ee = e.clone();
            trace(m, || m!("collect: ", ee))?;
            let f = app_fn(e).clone();
            let args = app_args(e);
            let kinds = arg_kinds(m, &f, args.len())?;
            if is_pattern_fn_candidate(c, &f) {
                let ee = e.clone();
                trace(m, || m!("candidate: ", ee))?;
                if let Some(p) = normalize_pattern_q(m, c, e, &kinds, min_indexable)? {
                    add_new_pattern(m, c, p)?;
                    return Ok(());
                }
            }
            for (arg, kind) in args.iter().zip(kinds.iter()) {
                if crate::grind::e_match_theorem::is_offset_pattern_q(arg)
                    .get()
                    .is_some()
                {
                    continue;
                }
                let (a, sup) = (arg.clone(), is_support(kind));
                trace(m, || {
                    m!(
                        "arg: ",
                        a,
                        ", support: ",
                        if sup { "true" } else { "false" }
                    )
                })?;
                if !sup {
                    collect(m, c, arg, min_indexable)?;
                }
            }
            Ok(())
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            if is_arrow_props(m, e, binder_type, body)? {
                collect(m, c, binder_type, min_indexable)?;
                collect(m, c, body, min_indexable)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn get_bool_opt(
    m: &mut MetaM<'_>,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
) -> bool {
    let opts = m.inner().ctx().to_cold().options().clone();
    crate::data::data::options::get(&opts, opt)
}

/// One run of `collectPatterns?.collect? useOld`.
#[allow(clippy::too_many_arguments)]
fn collect_q(
    m: &mut MetaM<'_>,
    proof: &Expr,
    xs: &LArray<Expr>,
    search_places: &[Expr],
    sym_prios: &SymbolPriorities,
    min_prio: &Nat,
    min_indexable: bool,
    use_old: bool,
) -> Res<Option<(List<Expr>, List<HeadIndex>)>> {
    let mut c = Coll {
        proof: proof.clone(),
        xs: xs.clone(),
        patterns: Vec::new(),
        done: false,
        np: St::new(sym_prios, min_prio),
    };
    for place in search_places {
        let pl = place.clone();
        trace(m, || m!("place: ", pl))?;
        let place = preprocess_pattern(m, place.clone(), true)?;
        if use_old {
            old_collect(m, &mut c, &place)?;
        } else {
            collect(m, &mut c, &place, min_indexable)?;
        }
        if c.done {
            let ps = List::from_vec(c.patterns.clone());
            return Ok(Some((ps, List::from_vec(c.np.symbols.clone()))));
        }
    }
    Ok(None)
}

fn pp_pattern_list(
    r: &Option<(List<Expr>, List<HeadIndex>)>,
) -> lean_types::lean::message::MessageData {
    let pats: Vec<lean_types::lean::message::MessageData> = match r {
        Some((ps, _)) => ps.iter().map(|p| emt::pp_pattern(p.clone())).collect(),
        None => Vec::new(),
    };
    crate::core::rt::message::of_list(List::from_vec(pats))
}

fn results_eq(
    a: &Option<(List<Expr>, List<HeadIndex>)>,
    b: &Option<(List<Expr>, List<HeadIndex>)>,
) -> bool {
    use slean_rt::containers::key::KeyOps;
    match (a, b) {
        (None, None) => true,
        (Some((pa, sa)), Some((pb, sb))) => {
            pa.len() == pb.len()
                && pa.iter().zip(pb.iter()).all(|(x, y)| x == y)
                && sa.len() == sb.len()
                && sa
                    .iter()
                    .zip(sb.iter())
                    .all(|(x, y)| crate::grind::internalize::HeadIndexOps.eq(x.obj(), y.obj()))
        }
        _ => false,
    }
}

/// `collectPatterns? proof xs searchPlaces symPrios minPrio minIndexable` (private).
#[allow(clippy::too_many_arguments)]
fn collect_patterns_q(
    m: &mut MetaM<'_>,
    proof: &Expr,
    xs: &LArray<Expr>,
    search_places: &[Expr],
    sym_prios: &SymbolPriorities,
    min_prio: &Nat,
    min_indexable: bool,
) -> Res<Option<(List<Expr>, List<HeadIndex>)>> {
    let use_old = get_bool_opt(m, emt::INFER_PATTERN.get());
    if get_bool_opt(m, emt::CHECK_INFER_PATTERN_DISCREPANCY.get()) {
        let old = collect_q(
            m,
            proof,
            xs,
            search_places,
            sym_prios,
            min_prio,
            min_indexable,
            true,
        )?;
        let new = collect_q(
            m,
            proof,
            xs,
            search_places,
            sym_prios,
            min_prio,
            min_indexable,
            false,
        )?;
        if !results_eq(&old, &new) {
            let msg = m!(
                "found discrepancy between old and new `grind` pattern inference procedures, old:",
                indent_d(pp_pattern_list(&old)),
                "\nnew:",
                indent_d(pp_pattern_list(&new))
            );
            crate::core::rt::log::log_warning(m, msg)?;
        }
        return Ok(if use_old { old } else { new });
    }
    collect_q(
        m,
        proof,
        xs,
        search_places,
        sym_prios,
        min_prio,
        min_indexable,
        use_old,
    )
}

/// `collectGroundPattern?.visit? e` (private).
fn visit_ground(m: &mut MetaM<'_>, c: &mut Coll<'_>, e: &Expr) -> Res<Option<Expr>> {
    match e.view() {
        ExprView::App { .. } => {
            let f = app_fn(e).clone();
            if is_pattern_fn_candidate(c, &f) {
                return Ok(Some(normalize(m, &mut c.np, e)?));
            }
            let args = app_args(e);
            let kinds = arg_kinds(m, &f, args.len())?;
            for (arg, kind) in args.iter().zip(kinds.iter()) {
                if !is_support(kind) {
                    if let Some(r) = visit_ground(m, c, arg)? {
                        return Ok(Some(r));
                    }
                }
            }
            Ok(None)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            if is_arrow_props(m, e, binder_type, body)? {
                if let Some(d) = visit_ground(m, c, binder_type)? {
                    return Ok(Some(d));
                }
                visit_ground(m, c, body)
            } else {
                Ok(None)
            }
        }
        _ => Ok(None),
    }
}

/// `collectGroundPattern? proof xs searchPlaces symPrios minPrio` (private).
fn collect_ground_pattern_q(
    m: &mut MetaM<'_>,
    proof: &Expr,
    xs: &LArray<Expr>,
    search_places: &[Expr],
    sym_prios: &SymbolPriorities,
    min_prio: &Nat,
) -> Res<Option<(Expr, List<HeadIndex>)>> {
    let num_params = Nat::from_u64(xs.len() as u64);
    let empty = <HashSet<Nat> as HashSetExt<Nat>>::empty();
    let cov = crate::grind::emt_core::check_coverage(m, proof, &num_params, &empty)?;
    if !matches!(cov.view(), CheckCoverageResultView::Ok) {
        return Ok(None);
    }
    let mut c = Coll {
        proof: proof.clone(),
        xs: xs.clone(),
        patterns: Vec::new(),
        done: false,
        np: St::new(sym_prios, min_prio),
    };
    for place in search_places {
        let place = preprocess_pattern(m, place.clone(), true)?;
        let place = abstract_xs(&place, xs);
        if let Some(r) = visit_ground(m, &mut c, &place)? {
            return Ok(Some((r, List::from_vec(c.np.symbols.clone()))));
        }
    }
    Ok(None)
}

/// `EMatchTheoremKind.gen k`.
pub fn ematch_theorem_kind_gen(k: &EMatchTheoremKind) -> bool {
    match k.view() {
        EMatchTheoremKindView::EqLhs { r#gen }
        | EMatchTheoremKindView::EqRhs { r#gen }
        | EMatchTheoremKindView::EqBoth { r#gen }
        | EMatchTheoremKindView::Default { r#gen }
        | EMatchTheoremKindView::Bwd { r#gen } => r#gen,
        _ => false,
    }
}

/// The constant names of `e`, each once.
fn const_names(e: &Expr, seen: &mut std::collections::HashSet<usize>, out: &mut Vec<Name>) {
    if !seen.insert(e.obj().addr()) {
        return;
    }
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            if !out.iter().any(|n| n == decl_name) {
                out.push(decl_name.clone());
            }
        }
        ExprView::App { r#fn, arg } => {
            const_names(r#fn, seen, out);
            const_names(arg, seen, out);
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            const_names(binder_type, seen, out);
            const_names(body, seen, out);
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            const_names(r#type, seen, out);
            const_names(value, seen, out);
            const_names(body, seen, out);
        }
        ExprView::Mdata { expr, .. } => const_names(expr, seen, out),
        ExprView::Proj { r#struct, .. } => const_names(r#struct, seen, out),
        _ => {}
    }
}

/// `collectUsedPriorities prios searchPlaces` (private): the positive priorities of the
/// constants in `searchPlaces`, highest first (`[default]` when there are none).
fn collect_used_priorities(prios: &SymbolPriorities, search_places: &[Expr]) -> Vec<Nat> {
    let mut seen = std::collections::HashSet::new();
    let mut names = Vec::new();
    for place in search_places {
        const_names(place, &mut seen, &mut names);
    }
    let mut r: Vec<Nat> = Vec::new();
    for n in &names {
        let prio = symbol_priorities_get_prio(prios, n);
        if prio > Nat::small(0) && !r.contains(&prio) {
            r.push(prio);
        }
    }
    if r.is_empty() {
        return vec![Nat::small(1000)];
    }
    slean_base::sort::qsort(&mut r, |a, b| a > b);
    r
}

/// `collectSingletons e` (private).
fn collect_singletons(
    m: &mut MetaM<'_>,
    c: &mut Coll<'_>,
    acc: &mut Vec<(Expr, List<HeadIndex>)>,
    e: &Expr,
) -> Res<()> {
    match e.view() {
        ExprView::App { .. } => {
            let ee = e.clone();
            trace(m, || m!("collect: ", ee))?;
            let f = app_fn(e).clone();
            let args = app_args(e);
            let kinds = arg_kinds(m, &f, args.len())?;
            if is_pattern_fn_candidate(c, &f) {
                c.np.reset();
                c.patterns.clear();
                c.done = false;
                // `Ok(true)`: the `return ()` that skips the arguments.
                let r: Res<bool> = (|| {
                    let ee = e.clone();
                    trace(m, || m!("candidate: ", ee))?;
                    let p = abstract_xs(e, &c.xs);
                    if !has_loose_bvars(&p) {
                        trace(m, || m!("skip, does not contain pattern variables"))?;
                        return Ok(true);
                    }
                    let p = normalize(m, &mut c.np, &p)?;
                    add_new_pattern(m, c, p)?;
                    if c.done {
                        let p = c.patterns.last().cloned().expect("pattern just pushed");
                        if acc.iter().all(|(p2, _)| &p != p2) {
                            acc.push((p, List::from_vec(c.np.symbols.clone())));
                        }
                    }
                    Ok(false)
                })();
                match r {
                    Ok(true) => return Ok(()),
                    Ok(false) => {}
                    Err(ex) if is_rethrown(&ex) => return Err(ex),
                    Err(ex) => {
                        let msg = crate::env::exception::to_message_data(ex.clone());
                        trace(m, || {
                            m!("skip, exception during normalization", indent_d(msg))
                        })?;
                    }
                }
            }
            for (arg, kind) in args.iter().zip(kinds.iter()) {
                let (a, sup) = (arg.clone(), is_support(kind));
                trace(m, || {
                    m!(
                        "arg: ",
                        a,
                        ", support: ",
                        if sup { "true" } else { "false" }
                    )
                })?;
                if !sup {
                    collect_singletons(m, c, acc, arg)?;
                }
            }
            Ok(())
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            if is_arrow_props(m, e, binder_type, body)? {
                collect_singletons(m, c, acc, binder_type)?;
                collect_singletons(m, c, acc, body)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// `mkEMatchTheoremUsingSingletonPatterns origin levelParams proof minPrio symPrios showInfo`.
pub fn mk_ematch_theorem_using_singleton_patterns(
    m: &mut MetaM<'_>,
    origin: Origin,
    level_params: LArray<Name>,
    proof: Expr,
    min_prio: Nat,
    sym_prios: SymbolPriorities,
    show_info: bool,
) -> Res<LArray<EMatchTheorem>> {
    let ty = crate::grind::emt_eq::entry_infer_ematch_proof_type(m, proof.clone(), false)?;
    m.with_reducible(|m| {
        m.forall_telescope_reducing(ty, false, false, |m, xs, ty| {
            m.with_transparency(
                lean_types::init::meta_types::TransparencyMode::Default,
                |m| {
                    let xs_arr = LArray::from_vec(xs.to_vec());
                    let mut c = Coll {
                        proof: proof.clone(),
                        xs: xs_arr,
                        patterns: Vec::new(),
                        done: false,
                        np: St::new(&sym_prios, &min_prio),
                    };
                    let mut acc = Vec::new();
                    for x in xs {
                        let t = crate::grind::meta_calls::infer_type(m, x.clone())?;
                        collect_singletons(m, &mut c, &mut acc, &t)?;
                    }
                    collect_singletons(m, &mut c, &mut acc, &ty)?;
                    let num_params = Nat::from_u64(xs.len() as u64);
                    let mut thms = Vec::new();
                    for (p, symbols) in acc {
                        let patterns = List::from_vec(vec![p]);
                        emt::log_pattern_when(m, show_info, origin.clone(), patterns.clone())?;
                        thms.push(EMatchTheorem::mk(
                            level_params.clone(),
                            proof.clone(),
                            num_params.clone(),
                            patterns,
                            symbols,
                            origin.clone(),
                            EMatchTheoremKind::default(false),
                            false,
                            List::nil(),
                        ));
                    }
                    Ok(LArray::from_vec(thms))
                },
            )
        })
    })
}

/// `mkEMatchTheoremWithKind? origin levelParams proof kind symPrios groundPatterns showInfo
/// minIndexable`.
#[allow(clippy::too_many_arguments)]
pub fn mk_ematch_theorem_with_kind_q(
    m: &mut MetaM<'_>,
    origin: Origin,
    level_params: LArray<Name>,
    proof: Expr,
    kind: EMatchTheoremKind,
    sym_prios: SymbolPriorities,
    ground_patterns: bool,
    show_info: bool,
    min_indexable: bool,
) -> Res<LOption<EMatchTheorem>> {
    match kind.view() {
        EMatchTheoremKindView::EqLhs { r#gen } => {
            let t = crate::grind::emt_eq::mk_ematch_eq_theorem_core(
                m,
                origin,
                level_params,
                proof,
                true,
                true,
                r#gen,
                show_info,
            )?;
            return Ok(LOption::some(t));
        }
        EMatchTheoremKindView::EqRhs { r#gen } => {
            let t = crate::grind::emt_eq::mk_ematch_eq_theorem_core(
                m,
                origin,
                level_params,
                proof,
                true,
                false,
                r#gen,
                show_info,
            )?;
            return Ok(LOption::some(t));
        }
        EMatchTheoremKindView::EqBwd => {
            let t = crate::grind::emt_eq::mk_ematch_eq_bwd_theorem_core(
                m,
                origin,
                level_params,
                proof,
                show_info,
            )?;
            return Ok(LOption::some(t));
        }
        _ => {}
    }
    let ty = crate::grind::emt_eq::entry_infer_ematch_proof_type(
        m,
        proof.clone(),
        ematch_theorem_kind_gen(&kind),
    )?;
    m.with_reducible(|m| {
        m.forall_telescope_reducing(ty, false, false, |m, xs, ty| {
            m.with_transparency(
                lean_types::init::meta_types::TransparencyMode::Default,
                |m| {
                    let search_places: Vec<Expr> = match kind.view() {
                        EMatchTheoremKindView::Fwd => {
                            let ps = get_prop_types(m, xs)?;
                            if ps.is_empty() {
                                let o = crate::grind::theorems::pp(origin.clone());
                                return crate::meta::synth_instance::throw_error(
                                    m,
                                    m!(
                                        "invalid `grind` forward theorem, theorem `",
                                        o,
                                        "` does not have propositional hypotheses"
                                    ),
                                );
                            }
                            ps
                        }
                        EMatchTheoremKindView::Bwd { .. } => vec![ty.clone()],
                        EMatchTheoremKindView::LeftRight => {
                            let mut ps = get_prop_types(m, xs)?;
                            ps.push(ty.clone());
                            ps
                        }
                        EMatchTheoremKindView::RightLeft => {
                            let mut ps = vec![ty.clone()];
                            let mut hs = get_prop_types(m, xs)?;
                            hs.reverse();
                            ps.extend(hs);
                            ps
                        }
                        EMatchTheoremKindView::Default { .. } => {
                            let mut ps = vec![ty.clone()];
                            ps.extend(get_prop_types(m, xs)?);
                            ps
                        }
                        _ => {
                            return crate::meta::imports::unreachable_core(
                                "Lean.Meta.Grind.mkEMatchTheoremWithKind?",
                                "Lean.Meta.Tactic.Grind.EMatchTheorem",
                                1376,
                                13,
                            );
                        }
                    };
                    let xs_arr = LArray::from_vec(xs.to_vec());
                    // `go xs searchPlaces` with `collect xs searchPlaces`.
                    let mut found = None;
                    for min_prio in collect_used_priorities(&sym_prios, &search_places) {
                        if let Some(r) = collect_patterns_q(
                            m,
                            &proof,
                            &xs_arr,
                            &search_places,
                            &sym_prios,
                            &min_prio,
                            min_indexable,
                        )? {
                            found = Some(r);
                            break;
                        } else if ground_patterns {
                            if let Some((p, symbols)) = collect_ground_pattern_q(
                                m,
                                &proof,
                                &xs_arr,
                                &search_places,
                                &sym_prios,
                                &min_prio,
                            )? {
                                found = Some((List::from_vec(vec![p]), symbols));
                                break;
                            }
                        }
                    }
                    let Some((patterns, symbols)) = found else {
                        return Ok(LOption::none());
                    };
                    let num_params = Nat::from_u64(xs.len() as u64);
                    {
                        let o = crate::grind::theorems::pp(origin.clone());
                        let pats: Vec<lean_types::lean::message::MessageData> = patterns
                            .iter()
                            .map(|p| emt::pp_pattern(p.clone()))
                            .collect();
                        let pats = crate::core::rt::message::of_list(List::from_vec(pats));
                        crate::core::rt::trace::trace(m, CLS_EMATCH_PATTERN.get(), || {
                            m!(o, ": ", pats)
                        })?;
                    }
                    emt::log_pattern_when(m, show_info, origin.clone(), patterns.clone())?;
                    Ok(LOption::some(EMatchTheorem::mk(
                        level_params.clone(),
                        proof.clone(),
                        num_params,
                        patterns,
                        symbols,
                        origin.clone(),
                        kind.clone(),
                        min_indexable,
                        List::nil(),
                    )))
                },
            )
        })
    })
}

/// `getPatternArgKinds f numArgs` (`NormalizePattern`, EMatchTheorem.lean): how each of the first
/// `numArgs` arguments of `f` takes part in a pattern.
pub fn get_pattern_arg_kinds(
    m: &mut MetaM<'_>,
    f: Expr,
    num_args: Nat,
) -> Res<LArray<lean_types::Boxed<PatternArgKind>>> {
    use lean_types::lean::meta::basic::{FunInfoApi, ParamInfoApi};
    let n = num_args.to_u64().unwrap_or(u64::MAX) as usize;
    let pinfos =
        crate::meta::fun_info::exports::get_fun_info_n_args(m, f.clone(), num_args.clone())?;
    let pinfos: Vec<bool> = pinfos
        .param_info()
        .iter()
        .map(|p| p.has_fwd_deps())
        .collect();
    let ty = crate::grind::meta_calls::infer_type(m, f)?;
    m.forall_telescope_reducing_aux(ty, Some(n), false, false, |m, xs, _| {
        let mut out = Vec::with_capacity(xs.len());
        for (idx, x) in xs.iter().enumerate() {
            let k = if crate::grind::meta_calls::is_prop(m, x.clone())? {
                PatternArgKind::Relevant
            } else if crate::grind::meta_calls::is_proof(m, x.clone())? {
                PatternArgKind::Proof
            } else if crate::meta::infer_type::exports::is_type_former(m, x.clone())? {
                match pinfos.get(idx) {
                    Some(true) => PatternArgKind::TypeFormer,
                    Some(false) => PatternArgKind::Relevant,
                    None => PatternArgKind::TypeFormer,
                }
            } else {
                let decl = m.get_fvar_decl(&crate::data::vocab::expr::fvar_id_bang(x))?;
                if (crate::data::vocab::local_context::binder_info(&decl) as u8) == 3 {
                    PatternArgKind::InstImplicit
                } else {
                    let ty = crate::data::vocab::local_context::ty(&decl);
                    if crate::meta::basic_misc::exports::is_class_q(m, ty.clone())?
                        .get()
                        .is_some()
                    {
                        PatternArgKind::InstImplicit
                    } else if crate::data::vocab::expr2::is_out_param(&ty) {
                        PatternArgKind::OutParam
                    } else {
                        PatternArgKind::Relevant
                    }
                }
            };
            out.push(lean_types::Boxed::new(k));
        }
        Ok(LArray::from_vec(out))
    })
}

/// `preprocessPattern pat normalizePattern`: a pattern instantiated, reducible definitions
/// unfolded, normalized (when asked) and eta-reduced, offsets detected and projections folded.
pub fn preprocess_pattern(m: &mut MetaM<'_>, pat: Expr, normalize_pattern: bool) -> Res<Expr> {
    let pat = m.instantiate_mvars(pat);
    let pat = crate::sym::sym_m::entry_unfold_reducible(m, pat)?;
    let pat = if normalize_pattern {
        let cfg = crate::grind::e_match_theorem::norm_config();
        let n = crate::grind::normalizer::normalize_imp(m, pat, cfg)?;
        crate::sym::eta::eta_reduce_all(m.inner_mut(), n)?
    } else {
        pat
    };
    let pat = crate::grind::e_match_theorem::detect_offsets(m, &pat)?;
    crate::grind::util::fold_projs(m, pat)
}
