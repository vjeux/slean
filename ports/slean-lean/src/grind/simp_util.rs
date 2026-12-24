//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/SimpUtil.lean`: the normalizer's
//! simprocs on `Meta.Simp` by their names (`simpEq`, `simpDIte`, `pushNot`, `simpOr`,
//! `reduceCtorEqCheap`, `unfoldReducibleSimproc`), which the engine has ([`own`]), the normalizer's set-up: `getNormTheorems`,
//! `getSimprocs` and (tactic-meta track) `getSimpContext`, `registerNormTheorems`, and
//! `normalizeImp` (Lean's `lean_grind_normalize`).
//!
//! Safe code over the `MetaSimpM` handle and lean-types views; entries from export!.

use crate::grind::handles::Res;
use crate::simp::builtin_simprocs::own;
use crate::simp::runtime::SimpOps as _;
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::simp::types::Step;
use lean_types::lean::meta::transform::TransformStep;
use lean_types::monad::{MetaM, MetaSimpM};
use lean_types::prelude::*;
use slean_meta_arena::simp::simproc::{grind_simp_dite, grind_simp_or};

names! {
    BOOL_AND = "Bool.and";
    BOOL_OR = "Bool.or";
    BOOL_NOT = "Bool.not";
    BEQ_BEQ = "BEq.beq";
    DECIDE = "Decidable.decide";
}

/// `isBoolEqTarget declName` (private).
pub fn is_bool_eq_target(decl_name: &Name) -> bool {
    [
        BOOL_AND.get(),
        BOOL_OR.get(),
        BOOL_NOT.get(),
        BEQ_BEQ.get(),
        DECIDE.get(),
    ]
    .contains(&decl_name)
}

/// `simpEq e`: `Bool` equalities oriented and split into propositions, `a = a`, `p = True` and
/// `p = False` simplified.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.simpEq",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:40",
    keys = "c:Eq:3 * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.simpEq", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn simp_eq(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    own::meta_simproc(m.meta_m(), "Lean.Meta.Grind.simpEq", &e)
}

/// `simpDIte e`: a `dite` whose branches ignore their hypothesis as an `ite`.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.simpDIte",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:67",
    keys = "c:dite:5 * * * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.simpDIte", boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
pub fn simp_d_ite(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    Ok(own::rewritten(m.meta_m(), &e, |f, e| grind_simp_dite(f, e)))
}

/// `pushNot e`: a negation pushed into its proposition.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.pushNot",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:77",
    keys = "c:Not:1 *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.pushNot", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn push_not(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    own::meta_simproc(m.meta_m(), "Lean.Meta.Grind.pushNot", &e)
}

/// `simpOr e`: `True`/`False` disjuncts, right association, and universal disjuncts moved first.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.simpOr",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:115",
    keys = "c:Or:2 * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.simpOr", boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
pub fn simp_or(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    Ok(own::rewritten(m.meta_m(), &e, |f, e| grind_simp_or(f, e)))
}

/// `reduceCtorEqCheap e`: an equality between applications of distinct constructors is `False`.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.reduceCtorEqCheap",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:132",
    keys = "c:Eq:3 * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.reduceCtorEqCheap", boxed)]
pub fn reduce_ctor_eq_cheap(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    own::simproc(m, "Lean.Meta.Grind.reduceCtorEqCheap", &e)
}

/// `unfoldReducibleSimproc e` (a `dsimproc`): `Sym.unfoldReducibleStep e`.
#[lean_obj::builtin_dsimproc(
    decl = "Lean.Meta.Grind.unfoldReducibleSimproc",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:140",
    keys = "*",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.unfoldReducibleSimproc", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn unfold_reducible_simproc(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
    own::meta_dsimproc(m.meta_m(), "Lean.Meta.Grind.unfoldReducibleSimproc", &e)
}

names! {
    UNFOLD_GE = "GE.ge";
    UNFOLD_GT = "GT.gt";
    UNFOLD_NAT_CAST = "Nat.cast";
    UNFOLD_BOOL_XOR = "Bool.xor";
    UNFOLD_NE = "Ne";
}

/// `getNormTheorems`: the `[grind norm]` theorems, with `GE.ge`, `GT.gt`, `Nat.cast`, `Bool.xor`
/// and `Ne` unfolded.
pub fn get_norm_theorems(
    m: &mut MetaM<'_>,
) -> Res<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems> {
    let ext = crate::lean_globals::lean::meta::tactic::grind::attr::NORM_EXT
        .get()
        .clone();
    let mut thms =
        crate::simp::simp_theorems::exports::simp_extension_get_theorems(m.inner_mut(), &ext)?;
    let env = m.inner_mut().with_state(|s| s.env().clone());
    for n in [
        UNFOLD_GE.get(),
        UNFOLD_GT.get(),
        UNFOLD_NAT_CAST.get(),
        UNFOLD_BOOL_XOR.get(),
        UNFOLD_NE.get(),
    ] {
        if crate::env::environment::contains(env.clone(), n.clone(), false) {
            thms = crate::simp::simp_theorems::exports::add_decl_to_unfold(m, thms, n.clone())?;
        }
    }
    Ok(thms)
}

/// `Grind.getSimprocs`: the `seval` simprocs without `List.reduceReplicate` and `reduceCtorEq`,
/// with grind's (match-discriminant, pre-match-condition, arithmetic, quantifier, equality,
/// disjunction, `dite`, negation and reducible-unfolding simprocs) added in order.
///
/// The result depends on the environment only through `simprocSEvalExtension`'s state: every
/// simproc added is an imported builtin whose procedure (`getSimprocFromDecl`) and keys
/// (`getSimprocDeclKeys?`, the defining module's entries) the current module cannot change. So the
/// last result is kept per thread with that state (by identity, the state kept alive) and returned
/// while the environment's state is the same object: `[grind]` attributes and the normalizer call
/// this once per theorem, and each rebuild re-inserted some 30 simprocs into their discrimination
/// trees.
pub fn get_simprocs(
    m: &mut MetaM<'_>,
) -> Res<lean_obj::LArray<lean_types::lean::meta::tactic::simp::types::Simprocs>> {
    type Procs = lean_obj::LArray<lean_types::lean::meta::tactic::simp::types::Simprocs>;
    type Seval = lean_types::lean::meta::tactic::simp::types::Simprocs;
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        static LAST: std::cell::RefCell<Option<(Seval, Procs)>> =
            const { std::cell::RefCell::new(None) };
    }
    let seval = crate::simp::simproc::exports::get_seval_simprocs(m.inner_mut())?;
    let hit = LAST.with_fresh(|c| {
        c.borrow().as_ref().and_then(|(k, v)| {
            (lean_obj::Value::as_obj(k).addr() == lean_obj::Value::as_obj(&seval).addr())
                .then(|| v.clone())
        })
    });
    if let Some(v) = hit {
        return Ok(v);
    }
    let v = build_simprocs(m, seval.clone())?;
    LAST.with_fresh(|c| *c.borrow_mut() = Some((seval, v.clone())));
    Ok(v)
}

/// `Grind.getSimprocs`'s construction from the `seval` simprocs.
fn build_simprocs(
    m: &mut MetaM<'_>,
    s: lean_types::lean::meta::tactic::simp::types::Simprocs,
) -> Res<lean_obj::LArray<lean_types::lean::meta::tactic::simp::types::Simprocs>> {
    let nm = |parts: &[&str]| {
        parts.iter().fold(Name::anonymous(), |p, s| {
            Name::str(p, lean_obj::LString::new(s))
        })
    };
    let g = |n: &str| nm(&["Lean", "Meta", "Grind", n]);
    let core = m.inner_mut();
    let s = crate::simp::simproc::exports::simprocs_erase(s, nm(&["List", "reduceReplicate"]));
    let s = crate::simp::simproc::exports::simprocs_erase(s, nm(&["reduceCtorEq"]));
    let s = crate::simp::simproc::simprocs_add(core, s, g("reduceCtorEqCheap"), true)?;
    let s = crate::grind::match_discr_only::add_simp_match_discrs_only(core, s)?;
    let s = crate::grind::util::add_pre_match_cond_simproc(core, s)?;
    let s = crate::grind::arith::simproc::add_simproc(core, s)?;
    let s = crate::grind::forall_prop::add_forall_simproc(core, s)?;
    let s = crate::simp::simproc::simprocs_add(core, s, g("simpEq"), true)?;
    let s = crate::simp::simproc::simprocs_add(core, s, g("simpOr"), true)?;
    let s = crate::simp::simproc::simprocs_add(core, s, g("simpDIte"), true)?;
    let s = crate::simp::simproc::simprocs_add(core, s, g("pushNot"), false)?;
    let s = crate::simp::simproc::simprocs_add(core, s, g("unfoldReducibleSimproc"), false)?;
    Ok(lean_obj::LArray::from_vec(vec![s]))
}

/// `Grind.getSimpContext config` (tactic-meta track): the normalizer's `Simp.Context` — the
/// normalization theorems, simp's congruence theorems, and arithmetic on, `zeta`/`zetaDelta` from
/// `config`, `bitVecOfNat`, `catchRuntime`, `warnExponents` and `implicitDefEqProofs` off (the
/// other fields at their defaults).
pub fn get_simp_context(
    m: &mut MetaM<'_>,
    config: &lean_types::init::grind::config::Config,
) -> Res<lean_types::lean::meta::tactic::simp::types::Context> {
    use lean_types::init::grind::config::ConfigApi as _;
    use lean_types::init::meta_types::{EtaStructMode, SimpConfig, SimpConfigApi as _};
    let thms = get_norm_theorems(m)?;
    let congr =
        crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
    let cfg = SimpConfig::mk(
        lean_obj::Nat::small(100000),
        lean_obj::Nat::small(2),
        false, // contextual
        true,  // memoize
        false, // singlePass
        config.zeta(),
        true, // beta
        true, // eta
        EtaStructMode::All,
        true,  // iota
        true,  // proj
        false, // decide
        true,  // arith
        false, // autoUnfold
        true,  // dsimp
        true,  // failIfUnchanged
        false, // ground
        false, // unfoldPartialApp
        config.zeta_delta(),
        true,  // index
        false, // implicitDefEqProofs
        true,  // zetaUnused
        false, // catchRuntime
        true,  // zetaHave
        true,  // letToHave
        true,  // congrConsts
        false, // bitVecOfNat
        false, // warnExponents
        false, // suggestions
        LOption::none(),
        false, // locals
        false, // instances
    );
    crate::simp::types::exports::mk_context(
        m,
        cfg,
        lean_obj::LArray::from_vec(vec![thms]),
        congr,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    )
}

/// `registerNormTheorems preDeclNames postDeclNames` (tactic-meta track): the `grind`
/// normalizer's pre and post simp theorems, registered once (`init_grind_norm`).
pub fn register_norm_theorems(
    m: &mut MetaM<'_>,
    pre_decl_names: &lean_obj::LArray<Name>,
    post_decl_names: &lean_obj::LArray<Name>,
) -> Res<()> {
    use lean_obj::Value as _;
    use lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheoremsApi as _;
    let norm_ext = crate::lean_globals::lean::meta::tactic::grind::attr::NORM_EXT.get();
    let thms =
        crate::simp::simp_theorems::exports::simp_extension_get_theorems(m.inner_mut(), norm_ext)?;
    // `thms.lemmaNames.isEmpty`: the set's map's root node has no entries.
    let root =
        lean_types::lean::data::persistent_hash_map::Node::<lean_obj::Obj, lean_obj::Obj>::cast_ref(
            thms.lemma_names(),
        );
    if !crate::data::data::persistent_hash_map::node_is_empty(root) {
        return crate::meta::synth_instance::throw_error(
            m,
            crate::m!("`grind` normalization theorems have already been initialized"),
        );
    }
    let prio = || lean_obj::Nat::small(1000);
    for (names, post) in [(pre_decl_names, false), (post_decl_names, true)] {
        for decl_name in names.iter() {
            crate::simp::simp_theorems::exports::meta_add_simp_theorem(
                m,
                norm_ext.clone(),
                decl_name.clone(),
                post,
                false,
                lean_types::lean::attributes::AttributeKind::from_repr(0), // `.global`
                prio(),
            )?;
        }
    }
    Ok(())
}

/// `normalizeImp e config` (`lean_grind_normalize`): `e` simplified with `grind`'s `simp` context
/// and simprocs.
#[lean_obj::lean_export("Lean.Meta.Grind.normalizeImp", symbol = "lean_grind_normalize", owned_slots = [0, 1, 2, 3], boxed)]
pub fn normalize_imp(
    m: &mut MetaM<'_>,
    e: Expr,
    config: lean_types::init::grind::config::Config,
) -> Res<Expr> {
    let ctx = get_simp_context(m, &config)?;
    let simprocs = get_simprocs(m)?;
    let stats =
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT.get();
    let r = crate::simp::main::exports::meta_simp(
        m,
        e,
        ctx,
        simprocs,
        LOption::<lean_obj::Obj>::none(),
        stats,
    )?;
    Ok(r.fst().expr().clone())
}
