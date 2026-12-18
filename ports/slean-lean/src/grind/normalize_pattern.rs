//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean`, namespace
//! `NormalizePattern`: E-matching patterns normalized for the matcher (support arguments,
//! proofs and metavariable-containing terms as don't-cares, ground subterms marked, offsets
//! re-encoded), collecting the indexing symbols and the pattern variables found
//! (`isCandidateSymbol`, `saveSymbol`, `saveSymbolsAt`, `getPatternFn?`, `toParentKind`, `go`
//! with `goArg`, `main`), and `SymbolPriorities.getPrio`. `getPatternArgKinds` and
//! `expandOffsetPatterns` stay Lean's.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::e_match_theorem::{
    is_offset_pattern_q, is_pattern_dont_care, mk_ground_pattern, mk_offset_pattern,
};
use crate::grind::handles::Res;
use crate::grind::internalize::HeadIndexOps;
use crate::m;
use crate::name;
use lean_obj::{LArray, Nat, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::head_index::{HeadIndex, HeadIndexApi, HeadIndexView};
use lean_types::lean::meta::tactic::grind::e_match_theorem::PatternArgKind;
use lean_types::lean::meta::tactic::grind::extension::{SymbolPriorities, SymbolPrioritiesApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::hash_set::HashSetExt;
use slean_rt::containers::key::KeyOps;

name! {
    GEN_PATTERN = "Lean.Grind.genPattern",
    GEN_HEQ_PATTERN = "Lean.Grind.genHEqPattern",
    EQ_BWD_PATTERN = "Lean.Grind.eqBwdPattern",
    DONT_CARE = "[grind_dontcare]",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    NESTED_PROOF = "Lean.Grind.nestedProof",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
    ITE = "ite",
}

/// `SymbolPriorities.getPrio s declName` (`eval_prio default` = 1000 when absent).
#[lean_obj::lean_export("Lean.Meta.Grind.SymbolPriorities.getPrio", boxed)]
pub fn symbol_priorities_get_prio(s: &SymbolPriorities, decl_name: &Name) -> Nat {
    match PersistentHashMap::<Name, Nat>::cast_ref(s.map()).find(decl_name) {
        Some(p) => p.clone(),
        None => Nat::small(1000),
    }
}

fn dont_care() -> Expr {
    Expr::r#const(DONT_CARE.get().clone(), List::nil())
}

/// `NormalizePattern.State` and `Context`.
#[derive(Clone)]
pub(crate) struct St<'p> {
    sym_prios: &'p SymbolPriorities,
    min_prio: &'p Nat,
    pub(crate) symbols: Vec<HeadIndex>,
    pub(crate) bvars_found: Vec<Nat>,
}

impl<'p> St<'p> {
    /// The initial state for `symPrios` and `minPrio`.
    pub(crate) fn new(sym_prios: &'p SymbolPriorities, min_prio: &'p Nat) -> St<'p> {
        St {
            sym_prios,
            min_prio,
            symbols: Vec::new(),
            bvars_found: Vec::new(),
        }
    }
    /// `set { : NormalizePattern.State }`.
    pub(crate) fn reset(&mut self) {
        self.symbols.clear();
        self.bvars_found.clear();
    }
}

impl St<'_> {
    fn contains_symbol(&self, h: &HeadIndex) -> bool {
        self.symbols
            .iter()
            .any(|s| HeadIndexOps.eq(s.obj(), h.obj()))
    }
    fn found_bvar(&self, idx: &Nat) -> bool {
        self.bvars_found.iter().any(|b| b == idx)
    }
    /// `saveBVar idx` (private): `bvarsFound.insert idx` (a set: kept once, in insertion order).
    fn save_bvar(&mut self, idx: Nat) {
        if !self.found_bvar(&idx) {
            self.bvars_found.push(idx);
        }
    }
}

/// `isCandidateSymbol declName root` (private).
pub(crate) fn is_candidate_symbol(st: &St<'_>, decl_name: &Name, root: bool) -> bool {
    let prio = symbol_priorities_get_prio(st.sym_prios, decl_name);
    if prio == Nat::small(0) {
        return false;
    }
    if root { prio >= *st.min_prio } else { true }
}

/// `saveSymbol h` (private).
fn save_symbol(st: &mut St<'_>, h: HeadIndex) {
    if let HeadIndexView::Const { const_name } = h.view() {
        if const_name == GEN_HEQ_PATTERN.get() || const_name == GEN_PATTERN.get() {
            return;
        }
    }
    if !st.contains_symbol(&h) {
        st.symbols.push(h);
    }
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

/// `saveSymbolsAt e` (private): the constants of `e` (`Expr.forEach'`, each distinct subterm
/// once), not entering applications of symbols opaque for indexing.
fn save_symbols_at(st: &mut St<'_>, e: &Expr) {
    struct Key(Expr);
    impl PartialEq for Key {
        fn eq(&self, o: &Self) -> bool {
            lean_glue::instances::lean_expr_eqv(self.0.obj(), o.0.obj())
        }
    }
    impl Eq for Key {}
    impl std::hash::Hash for Key {
        fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
            h.write_u64(ExprDataApi::hash(&self.0));
        }
    }
    fn visit(st: &mut St<'_>, e: &Expr, seen: &mut std::collections::HashSet<Key>) {
        if !seen.insert(Key(e.clone())) {
            return;
        }
        if matches!(e.view(), ExprView::App { .. } | ExprView::Const { .. }) {
            // Function symbols with special handling in the internalizer are ignored.
            if let ExprView::Const { decl_name, .. } = app_fn(e).view() {
                if decl_name == OF_NAT_OF_NAT.get()
                    || decl_name == NESTED_PROOF.get()
                    || decl_name == EQ_BWD_PATTERN.get()
                    || decl_name == NESTED_DECIDABLE.get()
                    || decl_name == ITE.get()
                {
                    return;
                }
            }
        }
        match e.view() {
            ExprView::Const { decl_name, .. } => {
                save_symbol(st, HeadIndex::r#const(decl_name.clone()));
            }
            ExprView::App { r#fn, arg } => {
                visit(st, r#fn, seen);
                visit(st, arg, seen);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                visit(st, binder_type, seen);
                visit(st, body, seen);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                visit(st, r#type, seen);
                visit(st, value, seen);
                visit(st, body, seen);
            }
            ExprView::Mdata { expr, .. } => visit(st, expr, seen),
            ExprView::Proj { r#struct, .. } => visit(st, r#struct, seen),
            _ => {}
        }
    }
    let mut seen = std::collections::HashSet::new();
    visit(st, e, &mut seen);
}

/// `ParentKind` (private).
#[derive(Clone, Copy, PartialEq)]
enum ParentKind {
    Regular,
    EqBwdPattern,
    GenPattern,
}

/// `toParentKind f` (private).
fn to_parent_kind(f: &Expr) -> ParentKind {
    match f.view() {
        ExprView::Const { decl_name, .. } => {
            if decl_name == EQ_BWD_PATTERN.get() {
                ParentKind::EqBwdPattern
            } else if decl_name == GEN_HEQ_PATTERN.get() || decl_name == GEN_PATTERN.get() {
                ParentKind::GenPattern
            } else {
                ParentKind::Regular
            }
        }
        _ => ParentKind::Regular,
    }
}

fn is_support(k: &PatternArgKind) -> bool {
    !matches!(k, PatternArgKind::Relevant)
}

/// `getPatternFn? pattern inSupport root argKind` (private).
fn get_pattern_fn_q(
    m: &mut MetaM<'_>,
    st: &St<'_>,
    pattern: &Expr,
    in_support: bool,
    root: bool,
    arg_kind: &PatternArgKind,
) -> Res<Option<Expr>> {
    if !matches!(
        pattern.view(),
        ExprView::App { .. } | ExprView::Const { .. }
    ) {
        return Ok(None);
    }
    let f = app_fn(pattern);
    match f.view() {
        ExprView::Const { decl_name, .. } => {
            if !is_candidate_symbol(st, decl_name, root) {
                return Ok(None);
            }
            if decl_name == GEN_PATTERN.get() || decl_name == GEN_HEQ_PATTERN.get() {
                return Ok(Some(f.clone()));
            }
            if in_support {
                if matches!(
                    arg_kind,
                    PatternArgKind::TypeFormer | PatternArgKind::Relevant
                ) {
                    let env = crate::core::rt::core_m::CoreOps::env(m.inner_mut());
                    let info = crate::env::environment::find_q(env, decl_name.clone(), false);
                    if matches!(
                        info.get().map(|i| i.view()),
                        Some(lean_types::lean::declaration::ConstantInfoView::InductInfo { .. })
                    ) {
                        return Ok(Some(f.clone()));
                    }
                }
                return Ok(None);
            }
            Ok(Some(f.clone()))
        }
        ExprView::Fvar { .. } => {
            if in_support {
                Ok(None)
            } else {
                Ok(Some(f.clone()))
            }
        }
        _ => Ok(None),
    }
}

fn core<'b, 'a>(m: &'b mut MetaM<'a>) -> &'b mut CoreM<'a> {
    m.inner_mut()
}

/// `go.goArg arg inSupport argKind parentKind` (private).
fn go_arg(
    m: &mut MetaM<'_>,
    st: &mut St<'_>,
    arg: &Expr,
    in_support: bool,
    arg_kind: &PatternArgKind,
    parent_kind: ParentKind,
) -> Res<Expr> {
    if arg.loose_bvar_range() == 0 {
        if arg.has_expr_mvar() || arg.has_level_mvar() {
            return Ok(dont_care());
        }
        if crate::grind::meta_calls::is_proof(m, arg.clone())? {
            return Ok(dont_care());
        }
        let arg = crate::grind::e_match_theorem::expand_offset_patterns(core(m), &arg)?;
        if !in_support && parent_kind == ParentKind::Regular {
            save_symbols_at(st, &arg);
        }
        return Ok(mk_ground_pattern(crate::grind::e_match_theorem::canon_lit(
            m, arg,
        )?));
    }
    if let ExprView::Bvar { de_bruijn_index } = arg.view() {
        let idx = de_bruijn_index.clone();
        if in_support && st.found_bvar(&idx) && parent_kind != ParentKind::GenPattern {
            return Ok(dont_care());
        }
        st.save_bvar(idx);
        return Ok(arg.clone());
    }
    if get_pattern_fn_q(m, st, arg, in_support, false, arg_kind)?.is_some() {
        go(m, st, arg, in_support, false)
    } else {
        Ok(dont_care())
    }
}

/// `NormalizePattern.go pattern inSupport root` (private).
fn go(
    m: &mut MetaM<'_>,
    st: &mut St<'_>,
    pattern: &Expr,
    in_support: bool,
    root: bool,
) -> Res<Expr> {
    let relevant = PatternArgKind::Relevant;
    if let Some(r) = is_offset_pattern_q(pattern).get().cloned() {
        let (e, k) = (r.fst().clone(), r.snd().clone());
        let e = go_arg(m, st, &e, in_support, &relevant, ParentKind::Regular)?;
        if is_pattern_dont_care(&e) {
            return Ok(dont_care());
        }
        return Ok(mk_offset_pattern(e, k));
    }
    let Some(f) = get_pattern_fn_q(m, st, pattern, in_support, root, &relevant)? else {
        let pp = crate::grind::emt_misc::entry_pp_pattern(pattern.clone());
        return crate::meta::synth_instance::throw_error(
            m,
            m!(
                "invalid pattern, (non-forbidden) application expected",
                crate::core::rt::message::indent_d(pp)
            ),
        );
    };
    let parent_kind = to_parent_kind(&f);
    if parent_kind == ParentKind::Regular {
        save_symbol(st, crate::core::head_index::to_head_index(f.clone()));
    }
    let mut args = app_args(pattern);
    let kinds = crate::grind::emt_collect::get_pattern_arg_kinds(
        m,
        f.clone(),
        Nat::from_u64(args.len() as u64),
    )?;
    for i in 0..args.len() {
        let kind = match kinds.get(i) {
            Some(k) => k.get(),
            None => PatternArgKind::Relevant,
        };
        let a = args[i].clone();
        args[i] = go_arg(
            m,
            st,
            &a,
            in_support || is_support(&kind),
            &kind,
            parent_kind,
        )?;
    }
    Ok(args.into_iter().fold(f, Expr::app))
}

/// `NormalizePattern.main patterns symPrios minPrio`: the normalized patterns, the symbols
/// found (in order) and the pattern variables found.
pub fn main(
    m: &mut MetaM<'_>,
    patterns: List<Expr>,
    sym_prios: &SymbolPriorities,
    min_prio: &Nat,
) -> Res<Prod<List<Expr>, Prod<List<HeadIndex>, HashSet<Nat>>>> {
    let mut st = St {
        sym_prios,
        min_prio,
        symbols: Vec::new(),
        bvars_found: Vec::new(),
    };
    let mut out = Vec::new();
    for p in patterns.iter() {
        out.push(go(m, &mut st, p, false, true)?);
    }
    let mut set = <HashSet<Nat> as HashSetExt<Nat>>::empty();
    for b in st.bvars_found.iter() {
        set = set.insert(b.clone());
    }
    Ok(Prod::new(
        List::from_vec(out),
        Prod::new(List::from_vec(st.symbols), set),
    ))
}

#[allow(dead_code)]
fn _unused(_: LArray<Expr>) {}

/// `NormalizePattern.main`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.NormalizePattern.main", boxed)]
pub fn entry_main(
    m: &mut MetaM<'_>,
    patterns: List<Expr>,
    sym_prios: SymbolPriorities,
    min_prio: Nat,
) -> Res<Prod<List<Expr>, Prod<List<HeadIndex>, HashSet<Nat>>>> {
    main(m, patterns, &sym_prios, &min_prio)
}

/// `NormalizePattern.normalizePattern e` (private): `go e (inSupport := false) (root := true)`.
pub(crate) fn normalize(m: &mut MetaM<'_>, st: &mut St<'_>, e: &Expr) -> Res<Expr> {
    go(m, st, e, false, true)
}

/// `PatternArgKind.isSupport k`: every kind but `relevant` (constructor 0).
#[lean_obj::lean_export("Lean.Meta.Grind.NormalizePattern.PatternArgKind.isSupport", boxed, repr(x0 = u8))]
pub fn pattern_arg_kind_is_support(
    k: lean_types::lean::meta::tactic::grind::e_match_theorem::PatternArgKind,
) -> bool {
    !matches!(
        k,
        lean_types::lean::meta::tactic::grind::e_match_theorem::PatternArgKind::Relevant
    )
}
