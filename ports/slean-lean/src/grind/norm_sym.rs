//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/NormSym.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): `getNormSymTheorems` (`normSymExt`'s state, see `attr.rs`) and
//! the `Sym.simp`/`Sym.dsimp` methods approximating the legacy normalizer
//! (`mkNormSymMethods`/`mkNormSymDSimpMethods`). `normSym` is in `simp.rs`.

use crate::grind::handles::Res;
use lean_obj::{Obj, Value};
use lean_types::lean::meta::tactic::grind::attr::NormSymTheorems;

/// `getNormSymTheorems`: the `grind` normalization theorems as `Sym.simp` theorem sets
/// (`normSymExt`'s state).
#[lean_obj::lean_export("Lean.Meta.Grind.getNormSymTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_norm_sym_theorems(m: &mut lean_types::monad::CoreM<'_>) -> Res<NormSymTheorems> {
    let env = crate::core::rt::core_m::CoreOps::env(m).clone();
    Ok(crate::grind::attr::norm_sym_ext_state(env))
}

lean_obj::import! {
    /// `Sym.Simp.Simproc.andThen f g` as a closure (`f >> g`, `>>` right-associative).
    pap fn simproc_and_then(f: Obj, g: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_Simproc_andThen___boxed" / 13;
    /// `Sym.DSimp.DSimproc.andThen f g` as a closure.
    pap fn dsimproc_and_then(f: Obj, g: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_DSimproc_andThen___boxed" / 13;
    /// `thms.rewrite d`.
    pap fn theorems_rewrite(thms: Obj, d: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_Theorems_rewrite___boxed" / 13;
    /// `Sym.Simp.evalGround config`.
    pap fn simp_eval_ground(config: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_evalGround___boxed" / 12;
    /// `Sym.DSimp.evalGround config`.
    pap fn dsimp_eval_ground(config: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_evalGround___boxed" / 12;
    pap fn sym_simp_beta() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_beta___boxed" / 11;
    pap fn sym_simp_reduce_proj() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_reduceProj___boxed" / 11;
    pap fn sym_simp_reduce_control() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_reduceControl___boxed" / 11;
    pap fn sym_simp_exists_prop_domain() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_simpExistsPropDomain___boxed" / 11;
    pap fn sym_simp_zeta() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_zeta___boxed" / 11;
    pap fn sym_simp_zeta_delta_all() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_zetaDeltaAll___boxed" / 11;
    pap fn sym_simp_nat_rel() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_simpNatRel___boxed" / 11;
    pap fn sym_discharge_simp_self() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_dischargeSimpSelf___boxed" / 11;
    pap fn sym_dsimp_beta() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_beta___boxed" / 11;
    pap fn sym_dsimp_proj() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_dsimpProj___boxed" / 11;
    pap fn sym_dsimp_match() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_dsimpMatch___boxed" / 11;
    pap fn sym_dsimp_zeta() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_zeta___boxed" / 11;
    pap fn sym_dsimp_zeta_delta_all() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_zetaDeltaAll___boxed" / 11;
    pap fn erase_m_data() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_eraseMData___boxed" / 11;
    pap fn eta_reduce() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_etaReduce___boxed" / 11;
    pap fn pre_match_cond() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_preMatchCond___boxed" / 11;
    pap fn simp_match_discrs_only() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___boxed" / 11;
    pap fn push_not() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_pushNot___boxed" / 11;
    pap fn simp_eq() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpEq___boxed" / 11;
    pap fn simp_or() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpOr___boxed" / 11;
    pap fn simp_d_ite() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpDIte___boxed" / 11;
    pap fn reduce_ctor_eq() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_reduceCtorEq___boxed" / 11;
    pap fn simp_forall() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpForall___boxed" / 11;
    pap fn simp_exists() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpExists___boxed" / 11;
}

/// `Sym.Simp.simpArith d lhsOnly distrib maxChar?`.
fn simp_arith(d: Obj, lhs_only: Obj, distrib: Obj, max_char: Obj) -> lean_obj::closure::Closure {
    lean_obj::import! {
        pap fn p(d: Obj, lhs_only: Obj, distrib: Obj, max_char: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_simpArith___boxed" / 15;
    }
    p(d, lhs_only, distrib, max_char)
}

/// `Sym.Simp.simpNatSub distrib`.
fn simp_nat_sub(distrib: Obj) -> lean_obj::closure::Closure {
    lean_obj::import! {
        pap fn p(distrib: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_simpNatSub___boxed" / 12;
    }
    p(distrib)
}

/// `decls.toDSimproc`.
fn decls_to_dsimproc(decls: Obj) -> lean_obj::closure::Closure {
    {
        lean_obj::import! {
            pap fn p(decls: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_Decls_toDSimproc___boxed" / 12;
        }
        p(decls)
    }
}

/// `f₁ >> f₂ >> … >> fₙ` over `andThen` (`>>` is right-associative: `f₁ >> (f₂ >> …)`).
fn chain(and_then: fn(Obj, Obj) -> lean_obj::closure::Closure, fs: Vec<Obj>) -> Obj {
    let mut it = fs.into_iter().rev();
    let last = it.next().expect("a non-empty chain");
    it.fold(last, |acc, f| and_then(f, acc).into_obj())
}

crate::name! {
    ARITH_CLASS = "Lean.Grind.Ring.OfSemiring.Q",
}

/// `mkNormSymMethods config thms`: the `Sym.simp` methods approximating the legacy `grind`
/// normalizer: `pre` erases metadata, simplifies match conditions and discriminants, reduces
/// (beta, eta of lambda arguments, projections, control flow, `∃` over propositions,
/// `zeta`/`zetaDelta` per the configuration), pushes negations, normalizes arithmetic on the
/// left-hand side (up to the configuration's `maxChar`) and rewrites with the `↓` theorems; `post`
/// rewrites with the other theorems, evaluates ground terms (bit-vector literals kept as
/// `OfNat.ofNat`), normalizes `Nat` relations and subtractions and applies the `grind` simprocs.
pub fn mk_norm_sym_methods(
    env: &lean_types::lean::environment::LeanEnvironment,
    config: &lean_types::init::grind::config::Config,
    thms: NormSymTheorems,
) -> lean_types::lean::meta::sym::simp::simp_m::Methods {
    use lean_types::OptionApi as _;
    use lean_types::init::grind::config::ConfigApi as _;
    use lean_types::lean::meta::sym::simp::eval_ground::{EvalStepConfig, EvalStepConfigApi as _};
    use lean_types::lean::meta::sym::simp::simp_m::{Methods, MethodsApi as _};
    use lean_types::lean::meta::tactic::grind::attr::NormSymTheoremsApi as _;
    // The arithmetic normalizer needs the `Grind` ring classes, which parts of `Init` do not import.
    let arith = crate::env::environment::contains_name(env, ARITH_CLASS.get(), true);
    let d = sym_discharge_simp_self().into_obj();
    let mut pre = chain(
        simproc_and_then,
        vec![
            erase_m_data().into_obj(),
            pre_match_cond().into_obj(),
            simp_match_discrs_only().into_obj(),
            sym_simp_beta().into_obj(),
            eta_reduce().into_obj(),
            sym_simp_reduce_proj().into_obj(),
            sym_simp_reduce_control().into_obj(),
            sym_simp_exists_prop_domain().into_obj(),
        ],
    );
    if config.zeta() {
        pre = simproc_and_then(pre, sym_simp_zeta().into_obj()).into_obj();
    }
    if config.zeta_delta() {
        pre = simproc_and_then(pre, sym_simp_zeta_delta_all().into_obj()).into_obj();
    }
    pre = simproc_and_then(pre, push_not().into_obj()).into_obj();
    if arith {
        let a = simp_arith(
            d.clone(),
            Obj::boxed(1),
            Obj::boxed(config.distrib() as usize),
            lean_types::Option::some(config.max_char().clone()).into_obj(),
        );
        pre = simproc_and_then(pre, a.into_obj()).into_obj();
    }
    let pre = simproc_and_then(
        pre,
        theorems_rewrite(thms.pre().clone().into_obj(), d.clone()).into_obj(),
    )
    .into_obj();
    let ground = EvalStepConfig::mk(
        lean_obj::Nat::from_u64(255),
        lean_obj::Nat::from_u64(65536),
        false,
    );
    // `grind` keeps bit-vector literals in `OfNat.ofNat` form.
    let mut post = chain(
        simproc_and_then,
        vec![
            theorems_rewrite(thms.post().clone().into_obj(), d).into_obj(),
            simp_eval_ground(ground.into_obj()).into_obj(),
            sym_simp_nat_rel().into_obj(),
        ],
    );
    if arith {
        post = simproc_and_then(
            post,
            simp_nat_sub(Obj::boxed(config.distrib() as usize)).into_obj(),
        )
        .into_obj();
    }
    let rest = chain(
        simproc_and_then,
        vec![
            simp_eq().into_obj(),
            simp_or().into_obj(),
            simp_d_ite().into_obj(),
            reduce_ctor_eq().into_obj(),
            simp_forall().into_obj(),
            simp_exists().into_obj(),
        ],
    );
    let post = simproc_and_then(post, rest).into_obj();
    Methods::mk(pre, post)
}

/// `mkNormSymMethods`'s C entry signature (v4.38 runs in `CoreM`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.mkNormSymMethods",
    boxed,
    red_arg(x0, x1, x3 borrowed, void),
    red_arg_boxed
)]
pub fn entry_mk_norm_sym_methods(
    m: &mut lean_types::monad::CoreM<'_>,
    config: lean_types::init::grind::config::Config,
    thms: NormSymTheorems,
) -> Result<
    lean_types::lean::meta::sym::simp::simp_m::Methods,
    lean_types::lean::exception::Exception,
> {
    use crate::core::rt::core_m::CoreOps as _;
    let env = m.env();
    Ok(mk_norm_sym_methods(&env, &config, thms))
}

/// `mkNormSymDSimpMethods config thms`: the `Sym.dsimp` methods approximating the legacy `grind`
/// `dsimp` step: `pre` reduces beta, projections and matches (`zeta`/`zetaDelta` per the
/// configuration); `post` rewrites with the `rfl` theorems and unfolds, then evaluates ground terms.
#[lean_obj::lean_export("Lean.Meta.Grind.mkNormSymDSimpMethods", boxed)]
pub fn mk_norm_sym_d_simp_methods(
    config: &lean_types::init::grind::config::Config,
    thms: NormSymTheorems,
) -> lean_types::lean::meta::sym::d_simp::d_simp_m::Methods {
    use lean_types::init::grind::config::ConfigApi as _;
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{Methods, MethodsApi as _};
    use lean_types::lean::meta::tactic::grind::attr::NormSymTheoremsApi as _;
    let mut pre = chain(
        dsimproc_and_then,
        vec![
            sym_dsimp_beta().into_obj(),
            sym_dsimp_proj().into_obj(),
            sym_dsimp_match().into_obj(),
        ],
    );
    if config.zeta() {
        pre = dsimproc_and_then(pre, sym_dsimp_zeta().into_obj()).into_obj();
    }
    if config.zeta_delta() {
        pre = dsimproc_and_then(pre, sym_dsimp_zeta_delta_all().into_obj()).into_obj();
    }
    // `Sym.DSimp.evalGround` with its default configuration (`maxExponent := 255`,
    // `maxShiftLeft := 65536`).
    let ground = {
        use lean_types::lean::meta::sym::d_simp::eval_ground::{
            EvalStepConfig, EvalStepConfigApi as _,
        };
        EvalStepConfig::mk(lean_obj::Nat::from_u64(255), lean_obj::Nat::from_u64(65536))
    };
    let post = dsimproc_and_then(
        decls_to_dsimproc(thms.dsimp().clone().into_obj()).into_obj(),
        dsimp_eval_ground(ground.into_obj()).into_obj(),
    )
    .into_obj();
    Methods::mk(pre, post)
}
