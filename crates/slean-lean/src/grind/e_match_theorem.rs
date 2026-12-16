//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean`, the pattern
//! gadgets E-matching reads on every argument: offset patterns (`mkOffsetPattern`,
//! `isOffsetPattern?`), backward equality patterns (`isEqBwdPattern`, `isEqBwdPattern?`),
//! generalized patterns (`mkGenPattern`, `mkGenHEqPattern`, `isGenPattern?`), ground patterns
//! (`mkGroundPattern`, `groundPattern?`), the don't-care pattern (`isPatternDontCare`), and
//! `isOpaqueForIndexing`.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, LiteralView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::grind::e_match_theorem::{GenPatternInfo, GenPatternInfoApi};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

name! {
    OFFSET = "Lean.Grind.offset",
    EQ_BWD_PATTERN = "Lean.Grind.eqBwdPattern",
    GEN_PATTERN = "Lean.Grind.genPattern",
    GEN_HEQ_PATTERN = "Lean.Grind.genHEqPattern",
    GROUND_PAT = "grind.ground_pat",
    DONT_CARE = "[grind_dontcare]",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    NESTED_PROOF = "Lean.Grind.nestedProof",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
    ITE = "ite",
}

fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

/// `mkOffsetPattern pat k`.
pub fn mk_offset_pattern(pat: Expr, k: Nat) -> Expr {
    mk_app_n(
        Expr::r#const(OFFSET.get().clone(), List::nil()),
        &[pat, crate::data::vocab::expr::mk_raw_nat_lit(k)],
    )
}

/// `isOffsetPattern? pat`: `Grind.offset pat k` with a raw literal `k`.
pub fn is_offset_pattern_q(pat: &Expr) -> LOption<Prod<Expr, Nat>> {
    let (h, a) = spine(pat);
    let Some([p, k]) = app_of(&h, &a, OFFSET.get(), 2) else {
        return LOption::none();
    };
    match k.view() {
        ExprView::Lit { a0: lit } => match lit.view() {
            LiteralView::NatVal { val } => LOption::some(Prod::new(p.clone(), val.clone())),
            _ => LOption::none(),
        },
        _ => LOption::none(),
    }
}

fn is_app_of_arity(e: &Expr, n: &Name, arity: usize) -> bool {
    let mut f = e;
    let mut k = 0;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        k += 1;
    }
    k == arity && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `isEqBwdPattern e`.
pub fn is_eq_bwd_pattern(e: &Expr) -> bool {
    is_app_of_arity(e, EQ_BWD_PATTERN.get(), 3)
}

/// `isEqBwdPattern? e`: its two sides.
pub fn is_eq_bwd_pattern_q(e: &Expr) -> LOption<Prod<Expr, Expr>> {
    let (h, a) = spine(e);
    if let Some([_, lhs, rhs]) = app_of(&h, &a, EQ_BWD_PATTERN.get(), 3) {
        LOption::some(Prod::new(lhs.clone(), rhs.clone()))
    } else {
        LOption::none()
    }
}

/// `mkGenPattern u α h x val`.
pub fn mk_gen_pattern(u: List<Level>, alpha: Expr, h: Expr, x: Expr, val: Expr) -> Expr {
    mk_app_n(
        Expr::r#const(GEN_PATTERN.get().clone(), u),
        &[alpha, h, x, val],
    )
}

/// `mkGenHEqPattern u α β h x val`.
pub fn mk_gen_heq_pattern(
    u: List<Level>,
    alpha: Expr,
    beta: Expr,
    h: Expr,
    x: Expr,
    val: Expr,
) -> Expr {
    mk_app_n(
        Expr::r#const(GEN_HEQ_PATTERN.get().clone(), u),
        &[alpha, beta, h, x, val],
    )
}

/// `unreachable!` in `isGenPattern?`'s `Id.run` blocks: Lean's panic message, then the default
/// `none`.
fn gen_unreachable(line: u32) -> LOption<Prod<GenPatternInfo, Expr>> {
    let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
    let msg = format!(
        "PANIC at Lean.Meta.Grind.isGenPattern? Lean.Meta.Tactic.Grind.EMatchTheorem:{line}:26: unreachable code has been reached"
    );
    let _ = slean_init::core_data::init::prelude::panic(&none, lean_obj::LString::new(&msg));
    LOption::none()
}

/// `isGenPattern? pat`: a generalized pattern's information and its pattern.
pub fn is_gen_pattern_q(pat: &Expr) -> LOption<Prod<GenPatternInfo, Expr>> {
    let (h, a) = spine(pat);
    let (heq, hh, x, p, lines) = if let Some([_, hh, x, p]) = app_of(&h, &a, GEN_PATTERN.get(), 4) {
        (false, hh, x, p, (131, 132))
    } else if let Some([_, _, hh, x, p]) = app_of(&h, &a, GEN_HEQ_PATTERN.get(), 5) {
        (true, hh, x, p, (135, 136))
    } else {
        return LOption::none();
    };
    let ExprView::Bvar {
        de_bruijn_index: h_idx,
    } = hh.view()
    else {
        return gen_unreachable(lines.0);
    };
    let ExprView::Bvar {
        de_bruijn_index: x_idx,
    } = x.view()
    else {
        return gen_unreachable(lines.1);
    };
    LOption::some(Prod::new(
        GenPatternInfo::mk(heq, h_idx.clone(), x_idx.clone()),
        p.clone(),
    ))
}

/// `mkGroundPattern e`: `e` under the `grind.ground_pat` annotation.
pub fn mk_ground_pattern(e: Expr) -> Expr {
    crate::data::vocab::expr3::mk_annotation(GROUND_PAT.get().clone(), e)
}

/// `groundPattern? e`.
pub fn ground_pattern_q(e: &Expr) -> LOption<Expr> {
    crate::data::vocab::expr3::annotation_q(GROUND_PAT.get(), e)
}

/// `isPatternDontCare e`: `e == dontCare` (the constant `[grind_dontcare]`).
pub fn is_pattern_dont_care(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, us } if decl_name == DONT_CARE.get() && us.is_nil())
}

/// `isOpaqueForIndexing declName`.
pub fn is_opaque_for_indexing(decl_name: &Name) -> bool {
    [
        OF_NAT_OF_NAT.get(),
        NESTED_PROOF.get(),
        EQ_BWD_PATTERN.get(),
        NESTED_DECIDABLE.get(),
        ITE.get(),
    ]
    .contains(&decl_name)
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `isOffsetPattern?`'s C entry signature.
pub fn entry_is_offset_pattern_q(pat: Expr) -> LOption<Prod<Expr, Nat>> {
    is_offset_pattern_q(&pat)
}

/// `isGenPattern?`'s C entry signature.
pub fn entry_is_gen_pattern_q(pat: Expr) -> LOption<Prod<GenPatternInfo, Expr>> {
    is_gen_pattern_q(&pat)
}

/// `isEqBwdPattern?`'s C entry signature.
pub fn entry_is_eq_bwd_pattern_q(e: Expr) -> LOption<Prod<Expr, Expr>> {
    is_eq_bwd_pattern_q(&e)
}

/// `Core.transform input pre` at `MetaM` (Lean's `detectOffsets` runs it in `MetaM`): `pre` sees
/// subterms with loose bound variables, binders are not instantiated (no fresh free variables),
/// results are cached by `ExprStructEq`, and `post` is `.done`.
fn core_transform_meta(
    m: &mut lean_types::monad::MetaM<'_>,
    input: &Expr,
    pre: &mut dyn FnMut(
        &mut lean_types::monad::MetaM<'_>,
        &Expr,
    ) -> crate::grind::handles::Res<crate::meta::transform::Step>,
) -> crate::grind::handles::Res<Expr> {
    use crate::core::rt::views::*;
    use crate::meta::basic::MetaOps;
    use crate::meta::transform::{Cache, ExprStructEq, Step};
    fn visit(
        m: &mut lean_types::monad::MetaM<'_>,
        e: &Expr,
        pre: &mut dyn FnMut(
            &mut lean_types::monad::MetaM<'_>,
            &Expr,
        ) -> crate::grind::handles::Res<Step>,
        cache: &mut Cache,
    ) -> crate::grind::handles::Res<Expr> {
        let key = ExprStructEq(e.clone());
        if let Some(r) = cache.get(&key) {
            return Ok(r.clone());
        }
        let r = m.with_inc_rec_depth(|m| {
            m.check_system("transform")?;
            match pre(m, e)? {
                Step::Done(e) => Ok(e),
                Step::Visit(e) => visit(m, &e, pre, cache),
                Step::Continue(e2) => {
                    let e = e2.unwrap_or_else(|| e.clone());
                    Ok(match e.view() {
                        ExprView::ForallE {
                            binder_type, body, ..
                        } => {
                            let d = visit(m, binder_type, pre, cache)?;
                            let b = visit(m, body, pre, cache)?;
                            e.update_forall(d, b)
                        }
                        ExprView::Lam {
                            binder_type, body, ..
                        } => {
                            let d = visit(m, binder_type, pre, cache)?;
                            let b = visit(m, body, pre, cache)?;
                            e.update_lambda(d, b)
                        }
                        ExprView::LetE {
                            r#type,
                            value,
                            body,
                            ..
                        } => {
                            let t = visit(m, r#type, pre, cache)?;
                            let v = visit(m, value, pre, cache)?;
                            let b = visit(m, body, pre, cache)?;
                            e.update_let(t, v, b)
                        }
                        ExprView::App { .. } => {
                            let f = visit(m, e.get_app_fn(), pre, cache)?;
                            let mut r = f;
                            for a in e.get_app_args().iter() {
                                r = Expr::app(r, visit(m, a, pre, cache)?);
                            }
                            r
                        }
                        ExprView::Mdata { expr, .. } => {
                            let b = visit(m, expr, pre, cache)?;
                            e.update_mdata(b)
                        }
                        ExprView::Proj { r#struct, .. } => {
                            let b = visit(m, r#struct, pre, cache)?;
                            e.update_proj(b)
                        }
                        _ => e.clone(),
                    })
                }
            }
        })?;
        cache.insert(key, r.clone());
        Ok(r)
    }
    let mut cache = Cache::default();
    visit(m, input, pre, &mut cache)
}

/// `detectOffsets pat` (private): the nested offset terms of `pat` (`isOffset?`, outside
/// binders) as offset patterns (`Core.transform` with this `pre`).
pub fn detect_offsets(
    m: &mut lean_types::monad::MetaM<'_>,
    pat: &Expr,
) -> crate::grind::handles::Res<Expr> {
    use crate::meta::transform::Step;
    let root = pat.clone();
    let mut pre =
        |m: &mut lean_types::monad::MetaM<'_>, e: &Expr| -> crate::grind::handles::Res<Step> {
            if *e == root {
                return Ok(Step::Continue(Some(e.clone())));
            }
            match e.view() {
                ExprView::LetE { .. } | ExprView::Lam { .. } | ExprView::ForallE { .. } => {
                    Ok(Step::Done(e.clone()))
                }
                _ => {
                    let Some((b, k)) = crate::meta::offset::is_offset_q(m, e)? else {
                        return Ok(Step::Continue(Some(e.clone())));
                    };
                    // `let some (e, k) ← isOffset? e`: `e` is the offset's base from here on.
                    if k == Nat::small(0) {
                        return Ok(Step::Continue(Some(b)));
                    }
                    Ok(Step::Continue(Some(mk_offset_pattern(b, k))))
                }
            }
        };
    core_transform_meta(m, pat, &mut pre)
}

/// `expandOffsetPatterns pat` (private): `detectOffsets`' inverse, each offset pattern `p + k`
/// expanded to `p + k` (`mkNatAdd p (mkNatLit k)`).
pub fn expand_offset_patterns(
    m: &mut lean_types::monad::CoreM<'_>,
    pat: &Expr,
) -> crate::grind::handles::Res<Expr> {
    use crate::meta::transform::Step;
    let mut pre =
        |_: &mut lean_types::monad::CoreM<'_>, e: &Expr| -> crate::grind::handles::Res<Step> {
            match e.view() {
                ExprView::LetE { .. } | ExprView::Lam { .. } | ExprView::ForallE { .. } => {
                    Ok(Step::Done(e.clone()))
                }
                _ => {
                    let Some(p) = is_offset_pattern_q(e).get().cloned() else {
                        return Ok(Step::Continue(Some(e.clone())));
                    };
                    let (b, k) = (p.fst().clone(), p.snd().clone());
                    if k == Nat::small(0) {
                        return Ok(Step::Continue(Some(b)));
                    }
                    Ok(Step::Continue(Some(crate::data::vocab::expr3::mk_nat_add(
                        b,
                        crate::data::vocab::expr::mk_nat_lit(k),
                    ))))
                }
            }
        };
    let mut post = |_: &mut lean_types::monad::CoreM<'_>,
                    e: &Expr|
     -> crate::grind::handles::Res<Step> { Ok(Step::Done(e.clone())) };
    crate::meta::transform::core_transform(m, pat, &mut pre, &mut post)
}

/// `detectOffsets`' C entry signature.
pub fn entry_detect_offsets(
    m: &mut lean_types::monad::MetaM<'_>,
    pat: Expr,
) -> crate::grind::handles::Res<Expr> {
    let pat = &pat;
    detect_offsets(m, pat)
}

/// `expandOffsetPatterns`' C entry signature.
pub fn entry_expand_offset_patterns(
    m: &mut lean_types::monad::CoreM<'_>,
    pat: Expr,
) -> crate::grind::handles::Res<Expr> {
    let pat = &pat;
    expand_offset_patterns(m, pat)
}

static DONT_CARE_EXPR: lean_obj::LeanLazy<Expr> =
    lean_obj::LeanLazy::new(|| Expr::r#const(DONT_CARE.get().clone(), lean_types::List::nil()));

/// `dontCare` (private): `mkConst (Name.mkSimple "[grind_dontcare]")`, built once.
pub fn dont_care() -> Expr {
    DONT_CARE_EXPR.get().clone()
}

static NORM_CONFIG: lean_obj::LeanLazy<lean_types::init::grind::config::Config> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::init::grind::config::{Config, ConfigApi};
        let n = |x: u64| lean_obj::Nat::from_u64(x);
        // `Init/Grind/Config.lean`'s defaults, in field order (v4.37 added `branches`, `maxChar`,
        // `liaReorders` and `liaReorderCases`, and `verbose` became `false`).
        slean_version::if_else_ge_4_37!({
            Config::mk(
                false,                      // trace
                false,                      // markInstances
                false,                      // lax
                false,                      // suggestions
                false,                      // locals
                n(1024),                    // branches
                n(9),                       // splits
                n(5),                       // ematch
                n(8),                       // gen
                n(8),                       // genLocal
                n(1000),                    // instances
                true,                       // matchEqs
                true,                       // splitMatch
                true,                       // splitIte
                false,                      // splitIndPred
                false,                      // splitImp
                n(1000),                    // canonHeartbeats
                true,                       // ext
                false,                      // extAll
                true,                       // etaStruct
                true,                       // funext
                true,                       // lookahead
                false,                      // verbose
                true,                       // clean
                false,                      // qlia
                true,                       // mbtc
                true,                       // zetaDelta
                true,                       // zeta
                false,                      // distrib
                n(0),                       // maxChar
                true,                       // ring
                n(100000),                  // ringSteps
                n(1024),                    // ringMaxDegree
                true,                       // linarith
                true,                       // lia
                n(10000),                   // liaSteps
                n(8),                       // liaReorders
                n(16),                      // liaReorderCases
                true,                       // hom
                true,                       // ac
                n(1000),                    // acSteps
                n(1 << 20),                 // exp
                true,                       // abstractProof
                true,                       // inj
                true,                       // order
                n(10),                      // min
                n(50),                      // detailed
                true,                       // useSorry
                false,                      // revert
                true,                       // funCC
                true,                       // reducible
                lean_types::Option::none(), // maxSuggestions
            )
        } else {
            slean_version::if_else_ge_4_36!({
            Config::mk(
                false,                      // trace
                false,                      // markInstances
                false,                      // lax
                false,                      // suggestions
                false,                      // locals
                n(9),                       // splits
                n(5),                       // ematch
                n(8),                       // gen
                n(8),                       // genLocal
                n(1000),                    // instances
                true,                       // matchEqs
                true,                       // splitMatch
                true,                       // splitIte
                false,                      // splitIndPred
                false,                      // splitImp
                n(1000),                    // canonHeartbeats
                true,                       // ext
                false,                      // extAll
                true,                       // etaStruct
                true,                       // funext
                true,                       // lookahead
                true,                       // verbose
                true,                       // clean
                false,                      // qlia
                true,                       // mbtc
                true,                       // zetaDelta
                true,                       // zeta
                false,                      // distrib
                true,                       // ring
                n(100000),                  // ringSteps
                n(1024),                    // ringMaxDegree
                true,                       // linarith
                true,                       // lia
                n(10000),                   // liaSteps
                true,                       // hom
                true,                       // ac
                n(1000),                    // acSteps
                n(1 << 20),                 // exp
                true,                       // abstractProof
                true,                       // inj
                true,                       // order
                n(10),                      // min
                n(50),                      // detailed
                true,                       // useSorry
                false,                      // revert
                true,                       // funCC
                true,                       // reducible
                lean_types::Option::none(), // maxSuggestions
            )
        } else {
            Config::mk(
                false,                      // trace
                false,                      // markInstances
                false,                      // lax
                false,                      // suggestions
                false,                      // locals
                n(9),                       // splits
                n(5),                       // ematch
                n(8),                       // gen
                n(8),                       // genLocal
                n(1000),                    // instances
                true,                       // matchEqs
                true,                       // splitMatch
                true,                       // splitIte
                false,                      // splitIndPred
                false,                      // splitImp
                n(1000),                    // canonHeartbeats
                true,                       // ext
                false,                      // extAll
                true,                       // etaStruct
                true,                       // funext
                true,                       // lookahead
                true,                       // verbose
                true,                       // clean
                false,                      // qlia
                true,                       // mbtc
                true,                       // zetaDelta
                true,                       // zeta
                true,                       // ring
                n(100000),                  // ringSteps
                n(1024),                    // ringMaxDegree
                true,                       // linarith
                true,                       // lia
                n(10000),                   // liaSteps
                true,                       // hom
                true,                       // ac
                n(1000),                    // acSteps
                n(1 << 20),                 // exp
                true,                       // abstractProof
                true,                       // inj
                true,                       // order
                n(10),                      // min
                n(50),                      // detailed
                true,                       // useSorry
                false,                      // revert
                true,                       // funCC
                true,                       // reducible
                lean_types::Option::none(), // maxSuggestions
            )
        })
        })
    });

/// `normConfig` (private): `{}`, the default `Grind.Config`, built once.
pub fn norm_config() -> lean_types::init::grind::config::Config {
    NORM_CONFIG.get().clone()
}

/// `isGroundPattern e` (private): `groundPattern? e |>.isSome`.
pub fn is_ground_pattern(e: &Expr) -> bool {
    ground_pattern_q(e).get().is_some()
}

/// `symbolPrioExt.getState (← getEnv)`.
fn symbol_prio_state(
    m: &lean_types::monad::CoreM<'_>,
) -> lean_types::lean::meta::tactic::grind::extension::SymbolPriorities {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_types::lean::meta::tactic::grind::extension::SymbolPriorities,
    >::from_obj(
        crate::lean_globals::lean::meta::tactic::grind::e_match_theorem::SYMBOL_PRIO_EXT
            .get()
            .clone(),
    );
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    crate::core::rt::compat::scoped_ext_get_state(
        crate::lean_globals::lean::meta::tactic::grind::extension::INST_INHABITED_SYMBOL_PRIORITIES
            .get(),
        &ext,
        crate::core::rt::core_m::CoreOps::env(m),
        &async_mode,
        false,
    )
}

/// `getGlobalSymbolPriorities` (tactic-meta track): the symbol priorities set with
/// `[grind symbol prio]`.
pub fn get_global_symbol_priorities(
    m: &mut lean_types::monad::CoreM<'_>,
) -> crate::grind::handles::Res<lean_types::lean::meta::tactic::grind::extension::SymbolPriorities>
{
    Ok(symbol_prio_state(m))
}

/// `ext.isEMatchTheorem declName` (tactic-meta track).
pub fn extension_is_e_match_theorem(
    m: &mut lean_types::monad::CoreM<'_>,
    ext: &lean_obj::Obj,
    decl_name: Name,
) -> crate::grind::handles::Res<bool> {
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi as _;
    use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginApi as _, Theorems};
    let s = crate::grind::main_driver::ext_state(ext, crate::core::rt::core_m::CoreOps::env(m));
    let ematch = Theorems::<lean_obj::Obj>::from_obj(s.ematch().clone().into_obj());
    Ok(crate::grind::theorems::contains(
        &ematch,
        &Origin::decl(decl_name),
    ))
}

/// `ext.getEMatchTheorems` (tactic-meta track).
pub fn extension_get_e_match_theorems(
    m: &mut lean_types::monad::CoreM<'_>,
    ext: &lean_obj::Obj,
) -> crate::grind::handles::Res<
    lean_types::lean::meta::tactic::grind::theorems::Theorems<
        lean_types::lean::meta::tactic::grind::extension::EMatchTheorem,
    >,
> {
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi as _;
    let s = crate::grind::main_driver::ext_state(ext, crate::core::rt::core_m::CoreOps::env(m));
    Ok(s.ematch().clone())
}

/// `resetSymbolPrioExt` (tactic-meta track): the symbol priorities emptied.
pub fn reset_symbol_prio_ext(
    m: &mut lean_types::monad::CoreM<'_>,
) -> crate::grind::handles::Res<()> {
    use lean_obj::Value as _;
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_types::lean::meta::tactic::grind::extension::SymbolPriorities,
    >::from_obj(
        crate::lean_globals::lean::meta::tactic::grind::e_match_theorem::SYMBOL_PRIO_EXT
            .get()
            .clone(),
    );
    // `fun _ => {}`.
    let f = lean_obj::closure::Closure::from_fn(1, |_| {
        crate::lean_globals::lean::meta::tactic::grind::extension::INST_INHABITED_SYMBOL_PRIORITIES_DEFAULT
            .get()
            .clone()
            .into_obj()
    });
    crate::core::rt::core_m::CoreOps::modify_env(m, |env| {
        crate::env::scoped_env_extension::modify_state(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext)),
            env,
            f.into_obj(),
        )
    });
    Ok(())
}

/// `addSymbolPriorityAttr declName attrKind prio` (tactic-meta track).
pub fn add_symbol_priority_attr(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
    prio: Nat,
) -> crate::grind::handles::Res<()> {
    use lean_types::lean::meta::tactic::grind::e_match_theorem::{
        SymbolPriorityEntry, SymbolPriorityEntryApi as _,
    };
    let entry = SymbolPriorityEntry::mk(decl_name, prio);
    crate::grind::handles::scoped_env_extension_add(
        m,
        crate::lean_globals::lean::meta::tactic::grind::e_match_theorem::SYMBOL_PRIO_EXT.get(),
        entry.into_obj(),
        attr_kind,
    )
}

/// `ensureNoMinIndexable minIndexable` (tactic-meta track).
pub fn ensure_no_min_indexable(
    m: &mut lean_types::monad::MetaM<'_>,
    min_indexable: bool,
) -> crate::grind::handles::Res<()> {
    if min_indexable {
        return crate::meta::synth_instance::throw_error(
            m,
            crate::m!("redundant modifier `!` in `grind` attribute"),
        );
    }
    Ok(())
}

/// `ext.add entry attrKind` in `MetaM`.
fn ext_add_meta(
    m: &mut lean_types::monad::MetaM<'_>,
    ext: &lean_obj::Obj,
    entry: lean_types::lean::meta::tactic::grind::extension::Entry,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> crate::grind::handles::Res<()> {
    crate::grind::handles::scoped_env_extension_add(m, ext, entry.into_obj(), attr_kind)
}

/// `ext.addEMatchAttr declName attrKind thmKind prios showInfo minIndexable` (tactic-meta
/// track): an equational modifier, or a declaration that is not a theorem, constructor or axiom,
/// goes through `addGrindEqAttr`; any other declaration becomes an E-matching theorem.
#[allow(clippy::too_many_arguments)]
pub fn extension_add_e_match_attr(
    m: &mut lean_types::monad::MetaM<'_>,
    ext: lean_obj::Obj,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
    thm_kind: lean_types::lean::meta::tactic::grind::extension::EMatchTheoremKind,
    prios: lean_types::lean::meta::tactic::grind::extension::SymbolPriorities,
    show_info: bool,
    min_indexable: bool,
) -> crate::grind::handles::Res<()> {
    use lean_types::lean::environment::{AsyncConstantInfoApi as _, ConstantKind};
    use lean_types::lean::meta::tactic::grind::extension::{
        EMatchTheoremKindView, Entry, EntryApi as _,
    };
    let add_eq = |m: &mut lean_types::monad::MetaM<'_>, use_lhs: bool| {
        add_grind_eq_attr(
            m,
            ext.clone(),
            decl_name.clone(),
            attr_kind,
            &thm_kind,
            use_lhs,
            show_info,
        )
    };
    match thm_kind.view() {
        EMatchTheoremKindView::EqLhs { .. } => {
            ensure_no_min_indexable(m, min_indexable)?;
            add_eq(m, true)
        }
        EMatchTheoremKindView::EqRhs { .. } => {
            ensure_no_min_indexable(m, min_indexable)?;
            add_eq(m, false)
        }
        EMatchTheoremKindView::EqBoth { .. } => {
            ensure_no_min_indexable(m, min_indexable)?;
            add_eq(m, true)?;
            add_eq(m, false)
        }
        _ => {
            let info =
                crate::core::rt::monad_env::get_async_const_info(m, decl_name.clone(), false)?;
            if !matches!(
                info.kind(),
                ConstantKind::Thm | ConstantKind::Ctor | ConstantKind::Axiom
            ) {
                ensure_no_min_indexable(m, min_indexable)?;
                add_eq(m, true)
            } else {
                let thm = crate::grind::emt_eq::mk_ematch_theorem_for_decl(
                    m,
                    decl_name.clone(),
                    thm_kind.clone(),
                    prios,
                    show_info,
                    min_indexable,
                )?;
                ext_add_meta(m, &ext, Entry::ematch(thm), attr_kind)
            }
        }
    }
}

/// `ext.addEMatchTheorem declName numParams patterns kind minIndexable attrKind cnstrs`
/// (tactic-meta track).
#[allow(clippy::too_many_arguments)]
pub fn extension_add_e_match_theorem(
    m: &mut lean_types::monad::MetaM<'_>,
    ext: lean_obj::Obj,
    decl_name: Name,
    num_params: Nat,
    patterns: List<Expr>,
    kind: lean_types::lean::meta::tactic::grind::extension::EMatchTheoremKind,
    min_indexable: bool,
    attr_kind: lean_types::lean::attributes::AttributeKind,
    cnstrs: List<lean_types::lean::meta::tactic::grind::extension::EMatchTheoremConstraint>,
) -> crate::grind::handles::Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::{Entry, EntryApi as _};
    let thm = crate::grind::emt_eq::mk_ematch_theorem(
        m,
        decl_name,
        num_params,
        patterns,
        kind,
        min_indexable,
        cnstrs,
    )?;
    ext_add_meta(m, &ext, Entry::ematch(thm), attr_kind)
}

/// `ext.addEMatchEqTheorem declName` (tactic-meta track).
pub fn extension_add_e_match_eq_theorem(
    m: &mut lean_types::monad::MetaM<'_>,
    ext: lean_obj::Obj,
    decl_name: Name,
) -> crate::grind::handles::Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::{Entry, EntryApi as _};
    let thm = crate::grind::emt_eq::mk_ematch_eq_theorem(m, decl_name, true, true, false, false)?;
    ext_add_meta(
        m,
        &ext,
        Entry::ematch(thm),
        lean_types::lean::attributes::AttributeKind::Global,
    )
}

/// `logPatternWhen showInfo origin patterns` (tactic-meta track): with `showInfo`, the
/// theorem's patterns as an info message.
pub fn log_pattern_when(
    m: &mut lean_types::monad::MetaM<'_>,
    show_info: bool,
    origin: lean_types::lean::meta::tactic::grind::theorems::Origin,
    patterns: List<Expr>,
) -> crate::grind::handles::Res<()> {
    if !show_info {
        return Ok(());
    }
    let pats: Vec<lean_types::lean::message::MessageData> = patterns
        .iter()
        .map(crate::grind::emt_misc::pp_pattern)
        .collect();
    let msg = crate::m!(
        crate::grind::theorems::pp(origin),
        ": ",
        crate::data::vocab::message::message_of_list(List::from_vec(pats))
    );
    crate::core::rt::log::log_info(m, msg)
}

/// `ext.getEMatchTheoremsForNamespace namespaceName` (tactic-meta track): the E-matching theorems
/// among the extension's scoped entries of the namespace, in entry order.
pub fn extension_get_e_match_theorems_for_namespace(
    m: &mut lean_types::monad::CoreM<'_>,
    ext: &lean_obj::Obj,
    namespace_name: &Name,
) -> crate::grind::handles::Res<
    lean_obj::LArray<lean_types::lean::meta::tactic::grind::extension::EMatchTheorem>,
> {
    use lean_containers::SMapExt as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::meta::tactic::grind::extension::{Entry, EntryView};
    use lean_types::lean::scoped_env_extension::{
        ScopedEntries, ScopedEntriesApi as _, ScopedEnvExtensionApi as _, StateStack,
        StateStackApi as _,
    };
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    >::from_obj(ext.clone());
    let pext = ext.ext().clone();
    let async_mode = pext.to_env_extension().async_mode().clone();
    // `instInhabitedStateStack`'s default: no states, no scoped entries, no new entries.
    let default = StateStack::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::mk(
        List::nil(),
        ScopedEntries::mk(lean_types::lean::data::s_map::SMap::empty()),
        List::nil(),
    );
    let inst = lean_types::init::prelude::Inhabited::from_obj(default.into_obj());
    let stack: StateStack<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj> =
        crate::core::rt::compat::persistent_ext_get_state(
            inst,
            &pext,
            crate::core::rt::core_m::CoreOps::env(m),
            &async_mode,
            Name::anonymous(),
            false,
        );
    let Some(entries) = stack.scoped_entries().map().find(namespace_name).cloned() else {
        return Ok(lean_obj::LArray::new());
    };
    let entries =
        lean_types::lean::data::persistent_array::PersistentArray::<lean_obj::Obj>::from_obj(
            entries,
        );
    let mut out = Vec::new();
    for i in 0..lean_containers::PersistentArrayExt::size(&entries) {
        let Some(e) = lean_containers::PersistentArrayExt::get(&entries, i) else {
            break;
        };
        let e = Entry::from_obj(e.clone());
        if let EntryView::Ematch { thm } = e.view() {
            out.push(thm.clone());
        }
    }
    Ok(lean_obj::LArray::from_vec(out))
}

/// `Extension.addGrindEqAttr ext declName attrKind thmKind useLhs showInfo` (private): an
/// equational theorem's E-matching theorem (patterns normalized, `gen` from the kind), or a
/// definition's equation theorems (left-hand sides only), added to `ext`; otherwise an error.
pub fn add_grind_eq_attr(
    m: &mut lean_types::monad::MetaM<'_>,
    ext: lean_obj::Obj,
    decl_name: lean_types::init::prelude::Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
    thm_kind: &lean_types::lean::meta::tactic::grind::extension::EMatchTheoremKind,
    use_lhs: bool,
    show_info: bool,
) -> crate::grind::handles::Res<()> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::meta::tactic::grind::extension::{Entry, EntryApi as _};
    let env = m.inner_mut().env();
    if crate::core::original_const_kind::was_originally_theorem(env, decl_name.clone()) {
        let thm = crate::grind::emt_eq::mk_ematch_eq_theorem(
            m,
            decl_name,
            true,
            use_lhs,
            crate::grind::emt_collect::ematch_theorem_kind_gen(thm_kind),
            show_info,
        )?;
        return crate::grind::handles::scoped_env_extension_add(
            m,
            &ext,
            Entry::ematch(thm).into_obj(),
            attr_kind,
        );
    }
    if let Some(thms) =
        crate::grind::emt_eq::mk_ematch_eq_theorems_for_def_q(m, decl_name.clone(), show_info)?
            .get()
            .cloned()
    {
        if !use_lhs {
            return crate::meta::synth_instance::throw_error(
                m,
                crate::m!(
                    "`",
                    crate::data::vocab::message_format::of_const_name_port(decl_name, false),
                    "` is a definition, you must only use the left-hand side for extracting patterns"
                ),
            );
        }
        for thm in thms.iter() {
            crate::grind::handles::scoped_env_extension_add(
                m,
                &ext,
                Entry::ematch(thm.clone()).into_obj(),
                attr_kind,
            )?;
        }
        return Ok(());
    }
    crate::meta::synth_instance::throw_error(
        m,
        crate::m!(crate::core::rt::message::of_text(&format!(
            "`{}` attribute can only be applied to equational theorems or function definitions",
            crate::grind::emt_eq::to_attribute(thm_kind, false)
        ))),
    )
}
