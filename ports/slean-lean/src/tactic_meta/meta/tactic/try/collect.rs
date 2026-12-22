//! `Lean.Meta.Tactic.Try.Collect` (`Lean/Meta/Tactic/Try/Collect.lean`): what `try?` collects
//! from a goal: the constants it mentions, the unfolding, equation and functional induction
//! candidates, the induction candidates among the local hypotheses, and (with `harder`) the
//! library search results.
//!
//! The collector's monad `M := ReaderT Context (StateRefT Result MetaM)` is a Rust function over
//! the configuration and a `&mut Result`; its pointer cache is a Rust set of the visited
//! expressions. `OrdSet.insert` runs compiled, at the module's own specializations.

use std::collections::HashMap;

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::views::ExprExt;
use crate::meta::basic::{LocalDeclExt, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Value};
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::init::r#try::{Config, ConfigApi};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::meta::tactic::grind::extension::{EMatchTheoremKind, EMatchTheoremKindApi};
use lean_types::lean::meta::tactic::r#try::collect::{
    InductionCandidate, InductionCandidateApi, OrdSet, OrdSetApi, Result as CollectResult,
    ResultApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

crate::name! {
    EQ_DEF = "eq_def",
}

/// The collector's state: `Result`, threaded by `&mut`.
struct St {
    config: Config,
    result: CollectResult,
}

/// An empty `OrdSet`: `{ elems := #[], set := {} }`.
fn empty_ord_set<T: Value>() -> OrdSet<T> {
    use slean_rt::containers::HashSetExt;
    let set = lean_types::lean_std::data::hash_set::basic::HashSet::<Name>::empty();
    OrdSet::mk(
        LArray::new(),
        lean_types::lean_std::data::hash_set::basic::HashSet::from_obj(set.into_obj()),
    )
}

/// `{} : Result`.
fn empty_result() -> CollectResult {
    let seen = lean_types::lean::meta::tactic::fun_ind_collect::SeenCalls::from_obj(
        crate::lean_globals::lean::meta::tactic::fun_ind_collect::INST_EMPTY_COLLECTION_SEEN_CALLS
            .get()
            .clone()
            .into_obj(),
    );
    CollectResult::mk(
        empty_ord_set(),
        empty_ord_set(),
        empty_ord_set(),
        seen,
        LArray::new(),
        empty_ord_set(),
    )
}

/// `OrdSet.insert s n` at `Name`: `s` when its set has `n`, else `n` appended to both.
fn ord_set_insert_name(s: &OrdSet<Name>, n: &Name) -> OrdSet<Name> {
    use lean_types::lean::meta::tactic::r#try::collect::OrdSetApi as _;
    use slean_rt::containers::HashSetExt as _;
    if s.set().contains(n) {
        return s.clone();
    }
    OrdSet::mk(
        s.elems().clone().push(n.clone()),
        s.set().clone().insert(n.clone()),
    )
}

/// `OrdSet.insert s a` at `Name × EMatchTheoremKind` (lean-types' `HashEq` for the pair: Lean's
/// `Hashable`/`BEq` instances).
fn ord_set_insert_lib_search(
    s: &OrdSet<Prod<Name, lean_types::lean::meta::tactic::grind::extension::EMatchTheoremKind>>,
    a: &Prod<Name, lean_types::lean::meta::tactic::grind::extension::EMatchTheoremKind>,
) -> OrdSet<Prod<Name, lean_types::lean::meta::tactic::grind::extension::EMatchTheoremKind>> {
    use lean_types::lean::meta::tactic::r#try::collect::OrdSetApi as _;
    use slean_rt::containers::HashSetExt as _;
    if s.set().contains(a) {
        return s.clone();
    }
    OrdSet::mk(
        s.elems().clone().push(a.clone()),
        s.set().clone().insert(a.clone()),
    )
}

/// `getConfig`.
fn get_config(st: &St) -> Config {
    st.config.clone()
}

/// `saveConst declName`.
fn save_const(st: &mut St, decl_name: &Name) {
    let s = ord_set_insert_name(st.result.all_consts(), decl_name);
    st.result = st.result.clone().with_all_consts(s);
}

/// `inCurrentModule declName`: whether `declName` is in the module being compiled.
pub fn in_current_module(
    env: &lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> bool {
    crate::env::environment::get_module_idx_for_q(env, decl_name)
        .get()
        .is_none()
}

/// `isEligible declName`.
fn is_eligible(m: &mut MetaM<'_>, config: &Config, decl_name: &Name) -> MetaResult<bool> {
    if crate::tactic::calls::has_macro_scopes(decl_name) {
        return Ok(false);
    }
    if config.main() {
        return Ok(in_current_module(&m.env(), decl_name));
    }
    if config.name() {
        let ns = m.inner().ctx().to_cold().curr_namespace().clone();
        return Ok(crate::data::data::name::is_prefix_of(&ns, decl_name));
    }
    Ok(false)
}

/// `Grind.grindExt.isEMatchTheorem declName`.
fn is_e_match_theorem(m: &mut MetaM<'_>, decl_name: &Name) -> MetaResult<bool> {
    let ext = crate::lean_globals::lean::meta::tactic::grind::attr::GRIND_EXT.get();
    // spec 036 FR4: slean-grind's Rust is left out of <= v4.35 and >= v4.37 builds (held whole there).

    crate::grind::e_match_theorem::extension_is_e_match_theorem(
        m.inner_mut(),
        ext,
        decl_name.clone(),
    )
}

#[allow(dead_code)] // used on <= v4.35 and >= v4.37 where slean-grind is held whole
/// slean-grind's functions that try? reads: their compiled originals on <= v4.35 and >= v4.37.
mod v435 {
    use lean_types::init::prelude::Name;
    use lean_types::lean::exception::Exception;
    use lean_types::monad::CoreM;
    lean_obj::import! {
        /// `Grind.Extension.isEMatchTheorem ext declName`.
        pub fn extension_is_e_match_theorem(m: &mut CoreM<'_>, ext0: &lean_obj::Obj, n1: Name) -> core::result::Result<bool, Exception> = "l_Lean_Meta_Grind_Extension_isEMatchTheorem"(ext0, n1, m..2);
        /// `Grind.isGlobalSplit declName`.
        pub fn is_global_split(m: &mut CoreM<'_>, n0: &Name) -> core::result::Result<bool, Exception> = "l_Lean_Meta_Grind_isGlobalSplit"(n0, m..2);
    }
}

/// `saveEqnCandidate declName`.
fn save_eqn_candidate(m: &mut MetaM<'_>, st: &mut St, decl_name: &Name) -> MetaResult<()> {
    if is_eligible(m, &st.config, decl_name)? {
        let Some(eqns) = crate::meta::eqns::exports::get_eqns_for_q(m, decl_name.clone())?
            .get()
            .cloned()
        else {
            return Ok(());
        };
        if eqns.is_empty() {
            return Ok(());
        }
        let first = eqns
            .get(0)
            .cloned()
            .unwrap_or_else(crate::tactic_meta::ext::anonymous);
        if !is_e_match_theorem(m, &first)? {
            let s = ord_set_insert_name(st.result.eqn_candidates(), decl_name);
            st.result = st.result.clone().with_eqn_candidates(s);
        }
    }
    Ok(())
}

/// `getEqDefDecl? declName`: `declName.eq_def`, realized, unless it is an E-matching theorem.
pub fn get_eq_def_decl_q(m: &mut MetaM<'_>, decl_name: &Name) -> MetaResult<Option<Name>> {
    let decl_name =
        slean_init::core_data::init::prelude::name_append(decl_name.clone(), EQ_DEF.get().clone());
    if is_e_match_theorem(m, &decl_name)? {
        return Ok(None);
    }
    lean_obj::except::try_catch(
        m,
        |m| {
            let r = crate::meta::reserved_name_action::realize_global_const_no_overload_core(
                m.inner_mut(),
                decl_name.clone(),
            )?;
            Ok(Some(r))
        },
        |_, _| Ok(None),
    )
}

/// `saveUnfoldCandidate declName`.
fn save_unfold_candidate(m: &mut MetaM<'_>, st: &mut St, decl_name: &Name) -> MetaResult<()> {
    if is_eligible(m, &st.config, decl_name)? {
        let Some(eq_def_name) = get_eq_def_decl_q(m, decl_name)? else {
            return Ok(());
        };
        let s = ord_set_insert_name(st.result.unfold_candidates(), &eq_def_name);
        st.result = st.result.clone().with_unfold_candidates(s);
    }
    Ok(())
}

/// `visitConst declName`.
fn visit_const(m: &mut MetaM<'_>, st: &mut St, decl_name: &Name) -> MetaResult<()> {
    save_const(st, decl_name);
    save_unfold_candidate(m, st, decl_name)
}

/// `saveFunInd e declName args`.
fn save_fun_ind(
    m: &mut MetaM<'_>,
    st: &mut St,
    e: &Expr,
    decl_name: &Name,
    args: &[Expr],
) -> MetaResult<()> {
    if is_eligible(m, &st.config, decl_name)? {
        if let Some(fun_ind_info) =
            crate::tactic::meta::tactic::fun_ind_info::exports::get_fun_ind_info_q(
                m.inner_mut(),
                false,
                true,
                decl_name.clone(),
            )?
            .get()
            .cloned()
        {
            let sc = st.result.fun_ind_candidates().clone();
            let sc2 = crate::tactic::meta::tactic::fun_ind_collect::seen_calls_push(
                e.clone(),
                &fun_ind_info,
                &LArray::from_vec(args.to_vec()),
                sc,
            );
            st.result = st.result.clone().with_fun_ind_candidates(sc2);
        }
    }
    Ok(())
}

/// `saveLibSearchCandidates e`.
fn save_lib_search_candidates(m: &mut MetaM<'_>, st: &mut St, e: &Expr) -> MetaResult<()> {
    use lean_types::lean::meta::tactic::library_search::DeclMod;
    if get_config(st).harder() {
        let decls =
            crate::tactic::meta::tactic::library_search::lib_search_find_decls(m, e.clone())?;
        for p in decls.iter() {
            let decl_name = p.fst().clone();
            if !is_e_match_theorem(m, &decl_name)? {
                let kind = match p.snd().get() {
                    DeclMod::None => EMatchTheoremKind::default(false),
                    DeclMod::Mp => EMatchTheoremKind::left_right(),
                    DeclMod::Mpr => EMatchTheoremKind::right_left(),
                };
                let s = ord_set_insert_lib_search(
                    st.result.lib_search_results(),
                    &Prod::new(decl_name, kind),
                );
                st.result = st.result.clone().with_lib_search_results(s);
            }
        }
    }
    Ok(())
}

/// `visitApp e declName args`.
fn visit_app(
    m: &mut MetaM<'_>,
    st: &mut St,
    e: &Expr,
    decl_name: &Name,
    args: &[Expr],
) -> MetaResult<()> {
    save_eqn_candidate(m, st, decl_name)?;
    save_fun_ind(m, st, e, decl_name, args)?;
    save_unfold_candidate(m, st, decl_name)?;
    save_lib_search_candidates(m, st, e)
}

/// `checkInductive localDecl`.
fn check_inductive(m: &mut MetaM<'_>, st: &mut St, local_decl: &LocalDecl) -> MetaResult<()> {
    let ty = crate::meta::meta_basic::exports::whnf_d(m, local_decl.type_().clone())?;
    // `getAppFn`, for both `T` and `T α β ...`.
    let ExprView::Const { decl_name, .. } = ty.get_app_fn().view() else {
        return Ok(());
    };
    let decl_name = decl_name.clone();
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return Ok(());
    };
    let val = val.clone();
    if is_eligible(m, &st.config, &decl_name)? {
        let global_split = crate::grind::attr::is_global_split(m.inner_mut(), &decl_name)?;
        if !global_split {
            let c = InductionCandidate::mk(local_decl.fvar_id().clone(), val);
            let cs = st.result.ind_candidates().clone().push(c);
            st.result = st.result.clone().with_ind_candidates(cs);
        }
    }
    Ok(())
}

/// `visit e`, with the cache of visited expressions (`PtrSet Expr`).
fn visit(
    m: &mut MetaM<'_>,
    st: &mut St,
    cache: &mut HashMap<usize, Expr>,
    e: &Expr,
) -> MetaResult<()> {
    let key = e.as_obj().addr();
    if cache.contains_key(&key) {
        return Ok(());
    }
    cache.insert(key, e.clone());
    match e.view() {
        ExprView::Const { decl_name, .. } => visit_const(m, st, &decl_name.clone()),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => {
            let (d, b) = (binder_type.clone(), body.clone());
            visit(m, st, cache, &d)?;
            visit(m, st, cache, &b)
        }
        ExprView::Mdata { expr, .. } => {
            let b = expr.clone();
            visit(m, st, cache, &b)
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
            visit(m, st, cache, &t)?;
            visit(m, st, cache, &v)?;
            visit(m, st, cache, &b)
        }
        ExprView::App { .. } => {
            let f = e.get_app_fn().clone();
            let args = e.get_app_args();
            if let ExprView::Const { decl_name, .. } = f.view() {
                let decl_name = decl_name.clone();
                save_const(st, &decl_name);
                if !crate::data::vocab::expr::has_loose_bvars(e) {
                    visit_app(m, st, e, &decl_name, &args)?;
                }
            } else {
                visit(m, st, cache, &f)?;
            }
            for a in &args {
                visit(m, st, cache, a)?;
            }
            Ok(())
        }
        ExprView::Proj { r#struct, .. } => {
            let b = r#struct.clone();
            visit(m, st, cache, &b)
        }
        _ => Ok(()),
    }
}

/// `Collector.main mvarId config`.
pub fn main(m: &mut MetaM<'_>, mvar_id: &MVarId, config: &Config) -> MetaResult<CollectResult> {
    m.with_mvar_context(mvar_id, |m| {
        let mut st = St {
            config: config.clone(),
            result: empty_result(),
        };
        let mut cache = HashMap::new();
        main_go(m, &mut st, &mut cache, mvar_id)?;
        Ok(st.result)
    })
}

/// `Collector.main.go`.
fn main_go(
    m: &mut MetaM<'_>,
    st: &mut St,
    cache: &mut HashMap<usize, Expr>,
    mvar_id: &MVarId,
) -> MetaResult<()> {
    if !get_config(st).target_only() {
        let decls = crate::tactic::calls::lctx_decls(&m.lctx());
        for local_decl in &decls {
            if !crate::data::vocab::local_context::is_aux_decl(local_decl) {
                if let Some(val) = crate::data::vocab::local_context::value_q(local_decl, false)
                    .get()
                    .cloned()
                {
                    visit(m, st, cache, &val)?;
                } else {
                    check_inductive(m, st, local_decl)?;
                    let ty = local_decl.type_().clone();
                    visit(m, st, cache, &ty)?;
                }
            }
        }
    }
    let ty = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
    visit(m, st, cache, &ty)
}

/// `Try.collect mvarId config`.
pub fn collect(m: &mut MetaM<'_>, mvar_id: &MVarId, config: &Config) -> MetaResult<CollectResult> {
    main(m, mvar_id, config)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Try.Collector.inCurrentModule", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn in_current_module(
        m: &mut lean_types::monad::CoreM<'_>,
        decl_name: &Name,
    ) -> crate::core::rt::core_m::CoreResult<bool> {
        crate::tactic_meta::init_ports();
        Ok(super::in_current_module(&m.env(), decl_name))
    }

    #[lean_obj::lean_export("Lean.Meta.Try.Collector.getEqDefDecl?", boxed, red_arg(x0, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn get_eq_def_decl_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
    ) -> MetaResult<lean_types::Option<Name>> {
        crate::tactic_meta::init_ports();
        super::get_eq_def_decl_q(m, &decl_name).map(lean_types::Option::from_option)
    }

    #[lean_obj::lean_export("Lean.Meta.Try.Collector.main", boxed)]
    pub fn main(m: &mut MetaM<'_>, mvar_id: MVarId, config: Config) -> MetaResult<CollectResult> {
        crate::tactic_meta::init_ports();
        super::main(m, &mvar_id, &config)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Try.Collect.0.Lean.Meta.Try.collect.unsafe_1",
        boxed
    )]
    pub fn collect_unsafe_1(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        config: Config,
    ) -> MetaResult<CollectResult> {
        crate::tactic_meta::init_ports();
        super::collect(m, &mvar_id, &config)
    }

    #[lean_obj::lean_export("Lean.Meta.Try.collect", boxed)]
    pub fn collect(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        config: Config,
    ) -> MetaResult<CollectResult> {
        crate::tactic_meta::init_ports();
        super::collect(m, &mvar_id, &config)
    }
}

/// The collector's functions at Lean's `Collector.M` (`ReaderT Context (StateRefT Result
/// MetaM)`), over the Rust ones above: the configuration and the result cell read into `St`, the
/// result written back whatever the outcome.
pub mod m_entries {
    use super::*;
    use lean_types::monad::TryCollectorM;

    fn at_m<T>(
        m: &mut TryCollectorM<'_>,
        f: impl FnOnce(&mut MetaM<'_>, &mut St) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let mut st = St {
            config: m.ctx().config().clone(),
            result: m.with_state(|s| s.clone()),
        };
        let r = f(m.inner_mut(), &mut st);
        m.state().set(st.result);
        r
    }

    /// `getConfig`.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.getConfig", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn get_config(m: &mut TryCollectorM<'_>) -> MetaResult<Config> {
        Ok(m.ctx().config().clone())
    }
    /// `saveConst declName`.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.saveConst", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn save_const(m: &mut TryCollectorM<'_>, decl_name: Name) -> MetaResult<()> {
        // (`_redArg` has no context)
        m.state().update(|r| {
            let s = ord_set_insert_name(r.all_consts(), &decl_name);
            r.with_all_consts(s)
        });
        Ok(())
    }
    /// `isEligible declName`.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.isEligible", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn is_eligible(m: &mut TryCollectorM<'_>, decl_name: &Name) -> MetaResult<bool> {
        // (`_redArg` has no state)
        let config = m.ctx().config().clone();
        super::is_eligible(m.inner_mut(), &config, decl_name)
    }
    /// `saveEqnCandidate declName`.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.saveEqnCandidate", boxed)]
    pub fn save_eqn_candidate(m: &mut TryCollectorM<'_>, decl_name: Name) -> MetaResult<()> {
        at_m(m, |m, st| super::save_eqn_candidate(m, st, &decl_name))
    }
    /// `saveUnfoldCandidate declName`.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.saveUnfoldCandidate", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn save_unfold_candidate(m: &mut TryCollectorM<'_>, decl_name: Name) -> MetaResult<()> {
        at_m(m, |m, st| super::save_unfold_candidate(m, st, &decl_name))
    }
    /// `visitConst declName`.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.visitConst", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn visit_const(m: &mut TryCollectorM<'_>, decl_name: Name) -> MetaResult<()> {
        at_m(m, |m, st| super::visit_const(m, st, &decl_name))
    }
    /// `saveFunInd e declName args`.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.saveFunInd", boxed)]
    pub fn save_fun_ind(
        m: &mut TryCollectorM<'_>,
        e: Expr,
        decl_name: Name,
        args: &LArray<Expr>,
    ) -> MetaResult<()> {
        let args: Vec<Expr> = args.iter().cloned().collect();
        at_m(m, |m, st| super::save_fun_ind(m, st, &e, &decl_name, &args))
    }
    /// `saveLibSearchCandidates e`.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.saveLibSearchCandidates", boxed)]
    pub fn save_lib_search_candidates(m: &mut TryCollectorM<'_>, e: Expr) -> MetaResult<()> {
        at_m(m, |m, st| super::save_lib_search_candidates(m, st, &e))
    }
    /// `visitApp e declName args`.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.visitApp", boxed)]
    pub fn visit_app(
        m: &mut TryCollectorM<'_>,
        e: Expr,
        decl_name: Name,
        args: &LArray<Expr>,
    ) -> MetaResult<()> {
        let args: Vec<Expr> = args.iter().cloned().collect();
        at_m(m, |m, st| super::visit_app(m, st, &e, &decl_name, &args))
    }
    /// `checkInductive localDecl`.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.checkInductive", boxed)]
    pub fn check_inductive(m: &mut TryCollectorM<'_>, local_decl: &LocalDecl) -> MetaResult<()> {
        at_m(m, |m, st| super::check_inductive(m, st, local_decl))
    }
}

/// `OrdSet`'s functions (`Collect.lean`), at any element type with its `Hashable` and `BEq`.
pub mod ord_set_entries {
    use lean_obj::Obj;
    use lean_types::init::prelude::{BEq, Hashable};
    use lean_types::lean::meta::tactic::r#try::collect::{OrdSet, OrdSetApi as _};

    /// `OrdSet.insert s a`: `s` when it has `a`, else `a` appended.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.OrdSet.insert", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn insert(
        inst_hash: Hashable<Obj>,
        inst_beq: BEq<Obj>,
        s: OrdSet<Obj>,
        a: Obj,
    ) -> OrdSet<Obj> {
        if slean_init::core_data::lean_std::data::hash_set::basic::hash_set_contains(
            inst_beq.clone(),
            inst_hash.clone(),
            s.set(),
            a.clone(),
        ) {
            return s;
        }
        s.update_elems(|elems| elems.push(a.clone()))
            .update_set(|set| {
                slean_init::core_data::lean_std::data::hash_set::basic::hash_set_insert(
                    inst_beq, inst_hash, set, a,
                )
            })
    }

    /// `OrdSet.isEmpty s`.
    #[lean_obj::lean_export("Lean.Meta.Try.Collector.OrdSet.isEmpty", erased = [0], boxed, red_arg(x3 borrowed), red_arg_boxed)]
    pub fn is_empty(_inst_hash: &Hashable<Obj>, _inst_beq: &BEq<Obj>, s: &OrdSet<Obj>) -> bool {
        s.elems().is_empty()
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "collect/derived.rs"]
pub mod derived;
