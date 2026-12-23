//! Port of Lean v4.37.0's `src/Lean/Meta/WHNF.lean` (Copyright Microsoft Corporation, Apache 2.0)
//! on SAFETY.md's safe API: `whnf` (`@[export lean_whnf]`), `whnfCore`, `unfoldDefinition?`,
//! `reduceMatcher?`, recursor and quotient reduction, `getStuckMVar?`, smart unfolding, `Nat`
//! literal arithmetic and the `whnf` cache.

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
use crate::m;
use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta::imports::{self as lean, MetaResult};
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView, ConstructorVal};
use lean_types::lean::expr::LiteralView;
use lean_types::lean::meta::basic::ExprConfigCacheKey;
use slean_rt::containers::PersistentHashMapExt;

use crate::core::rt::trace::{default_trace_result, with_trace_node};

use crate::core::rt::views::*;

crate::static_name! {
    N_NAT_ZERO = "Nat.zero";
    N_NAT_SUCC = "Nat.succ";
    N_SUNFOLD_MATCH = "sunfoldMatch";
    N_SUNFOLD_MATCH_ALT = "sunfoldMatchAlt";
    C_WHNF = "Meta.whnf";
}

fn trace(
    m: &mut MetaM<'_>,
    cls: &Name,
    msg: impl FnOnce(&mut MetaM<'_>) -> crate::core::rt::message::MessageData,
) -> MetaResult<()> {
    if is_tracing_enabled_for(m.inner(), cls) {
        let msg = msg(m);
        add_trace(m, cls, msg)?;
    }
    Ok(())
}

fn transparency(m: &MetaM<'_>) -> TransparencyMode {
    m.transparency()
}

fn tag(e: &Expr) -> u8 {
    e.as_obj().tag().unwrap_or(u8::MAX)
}

/// `(← getEnv).find? n` lent to `f` (slean-env's lending lookup: the constant is not cloned, and
/// the same read is recorded). `f` reads fields only: no lookups, no `MetaM`.
fn find_with<R>(m: &MetaM<'_>, n: &Name, f: impl FnOnce(Option<&ConstantInfo>) -> R) -> R {
    m.with_env_ref(|env| crate::env::environment::find_non_thm_with(env, n, false, f))
}

/// The kind of an application's head constant, as the `whnf` fast door asks it.
enum HeadConst {
    Missing,
    Rec,
    Quot,
    Defn,
    Axiom,
    Other,
}

fn head_const(m: &MetaM<'_>, n: &Name) -> HeadConst {
    use crate::env::environment::{AsyncOrInfo, find_async_either_with};
    use lean_types::lean::environment::ConstantKind;
    m.with_env_ref(|env| {
        find_async_either_with(env, n, false, |found| match found {
            None => HeadConst::Missing,
            Some(AsyncOrInfo::Info(c)) => match c.view() {
                ConstantInfoView::RecInfo { .. } => HeadConst::Rec,
                ConstantInfoView::QuotInfo { .. } => HeadConst::Quot,
                ConstantInfoView::DefnInfo { .. } => HeadConst::Defn,
                ConstantInfoView::AxiomInfo { .. } => HeadConst::Axiom,
                _ => HeadConst::Other,
            },
            Some(AsyncOrInfo::Async(a)) => match a.kind() {
                ConstantKind::Thm
                | ConstantKind::Opaque
                | ConstantKind::Induct
                | ConstantKind::Ctor => HeadConst::Other,
                ConstantKind::Defn => HeadConst::Defn,
                ConstantKind::Axiom => HeadConst::Axiom,
                ConstantKind::Recursor => HeadConst::Rec,
                ConstantKind::Quot => HeadConst::Quot,
            },
        })
    })
}

fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

// ---------------------------------------------------------------------------------------------
// Literals and smart unfolding names.

/// `e.toCtorIfLit`.
pub fn to_ctor_if_lit(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    {
        if let ExprView::Lit { a0 } = e.view() {
            match a0.view() {
                LiteralView::NatVal { val } => {
                    if val.to_small() == Some(0) {
                        return Ok(Expr::r#const(N_NAT_ZERO.get().clone(), List::nil()));
                    }
                    let pred = val.sub(&Nat::small(1));
                    return Ok(Expr::app(
                        Expr::r#const(N_NAT_SUCC.get().clone(), List::nil()),
                        crate::data::vocab::expr::mk_raw_nat_lit(pred),
                    ));
                }
                LiteralView::StrVal { val } => {
                    // A reduction step needs the literal's constructor: only with
                    // `Config.stringLitToCtor`, else the internal exception `stringLitToCtor`.
                    if !m.config_ref().string_lit_to_ctor() {
                        return crate::meta::basic_misc::throw_string_lit_to_ctor();
                    }
                    // `Lean.Meta.whnf (mkApp (mkConst ``String.ofList) (toExpr v.toList))`.
                    let char_ty = Expr::r#const(
                        Name::str(Name::anonymous(), LString::new("Char")),
                        List::nil(),
                    );
                    let lvl = List::cons(Level::zero(), List::nil());
                    let nil = Expr::app(
                        Expr::r#const(
                            Name::str(
                                Name::str(Name::anonymous(), LString::new("List")),
                                LString::new("nil"),
                            ),
                            lvl.clone(),
                        ),
                        char_ty.clone(),
                    );
                    let cons = Expr::app(
                        Expr::r#const(
                            Name::str(
                                Name::str(Name::anonymous(), LString::new("List")),
                                LString::new("cons"),
                            ),
                            lvl,
                        ),
                        char_ty,
                    );
                    let of_nat = Expr::r#const(
                        Name::str(
                            Name::str(Name::anonymous(), LString::new("Char")),
                            LString::new("ofNat"),
                        ),
                        List::nil(),
                    );
                    let chars: Vec<char> = val.as_str().chars().collect();
                    let list = chars.iter().rev().fold(nil, |rest, c| {
                        let ce = Expr::app(
                            of_nat.clone(),
                            crate::data::vocab::expr::mk_raw_nat_lit(Nat::small(*c as usize)),
                        );
                        Expr::app(Expr::app(cons.clone(), ce), rest)
                    });
                    let of_list = Expr::r#const(
                        Name::str(
                            Name::str(Name::anonymous(), LString::new("String")),
                            LString::new("ofList"),
                        ),
                        List::nil(),
                    );
                    return m.whnf(Expr::app(of_list, list));
                }
            }
        }
        Ok(e)
    }
}

/// `builtin_initialize structuralRecArgPosExt : MapDeclarationExtension Nat ←
/// mkMapDeclarationExtension (logWrites := true) (exportEntriesFn := …)`: the position of the
/// recursive argument of each definition compiled by structural recursion
/// (`Lean.Elab.Structural.registerEqnsInfo` inserts it); a non-exposed definition's entry is
/// exported at the private level only. Its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.WHNF.0.Lean.Meta.initFn._@.Lean.Meta.WHNF.1782607645._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_structural_rec_arg_pos_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
    // `exportEntriesFn env s`: `{ exported, server := exported, private := s.toArray }`, with
    // `exported` the entries of the definitions whose body is exposed.
    let export = lean_obj::closure::Closure::from_fn_with(vec![], 2, |_, args| {
        use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
        use slean_rt::containers::TreeMapExt as _;
        let mut it = args.into_iter();
        let env = lean_types::lean::environment::LeanEnvironment::from_obj(
            it.next().expect("the environment"),
        );
        let s = lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Nat>::from_obj(
            it.next().expect("the map"),
        );
        let entry = |k: &Name, v: &Nat| lean_types::Prod::new(k.clone(), v.clone()).into_obj();
        let all = s.foldl(Vec::new(), |mut a, k, v| {
            a.push(entry(k, v));
            a
        });
        let exported = s.foldl(Vec::new(), |mut a, k, v| {
            if crate::env::environment::has_exposed_body(env.clone(), k.clone()) {
                a.push(entry(k, v));
            }
            a
        });
        let exported = LArray::<lean_obj::Obj>::from_vec(exported);
        OLeanEntries::<LArray<lean_obj::Obj>>::mk(exported.clone(), exported, LArray::from_vec(all))
            .into_obj()
    });
    crate::env::typed::mk_map_declaration_extension::<lean_obj::Obj>(
        lean_obj::Shared::new(crate::data::data::options::name(
            "Lean.Meta.structuralRecArgPosExt",
        ))
        .into_inner(),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        true,
        lean_obj::Shared::new(export.into_obj()).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `getStructuralRecArgPos? declName`: the recursive argument's position of a definition compiled
/// by structural recursion (`structuralRecArgPosExt.find? env declName`).
pub fn get_structural_rec_arg_pos_q(
    c: &mut crate::core::rt::core_m::CoreM<'_>,
    decl_name: &Name,
) -> Option<Nat> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::env_extension::MapDeclarationExtensionApi as _;
    use lean_types::lean::environment::{
        EnvExtensionApi as _, OLeanLevel, PersistentEnvExtensionApi as _,
    };
    let ext = crate::lean_globals::lean::meta::whnf::STRUCTURAL_REC_ARG_POS_EXT.get();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    crate::env::env_extension::map_find(
        lean_types::init::prelude::Inhabited::mk(Obj::boxed(0)),
        ext,
        c.env(),
        decl_name.clone(),
        &mode,
        OLeanLevel::Exported,
    )
    .get()
    .map(|n| Nat::cast_ref(n).clone())
}

/// The `"_sunfold"` component, one shared string (the compiled code's closed literal).
static SUNFOLD: lean_obj::LeanLazy<LString> = lean_obj::LeanLazy::new(|| LString::new("_sunfold"));

/// `mkSmartUnfoldingNameFor declName`.
pub fn mk_smart_unfolding_name_for(n: &Name) -> Name {
    Name::str(n.clone(), SUNFOLD.get().clone())
}

fn smart_unfolding_match_q(e: &Expr) -> Option<Expr> {
    crate::data::vocab::expr3::annotation_q(N_SUNFOLD_MATCH.get(), e)
        .get()
        .cloned()
}

/// `isAuxDef constName`.
///
/// spec 027 FR14: whnfCore asks it of every definition at an application's head, and for an
/// imported constant the answer (`auxRecExt`'s tag, read from the imported module's sorted
/// entries, or one of the `Eq.ndrec` names) never changes. Such answers are kept per thread, by
/// name object (held, so its address is not reused), for the environment header they were read under (also
/// held): a header change clears them. Names of the current module are always asked.
fn is_aux_def(m: &MetaM<'_>, n: &Name) -> bool {
    // the environment and the name borrowed (kernel-perf's borrowed `isAuxRecursor`)
    m.with_env_ref(|env| {
        let header = crate::env::environment::header_ref(env).as_obj();
        let exporting = env.is_exporting();
        let slot = ((n.as_obj().addr() >> 4) as usize) & (AUX_DEF_SLOTS - 1);
        let known = AUX_DEF.with(|c| {
            let mut c = c.borrow_mut();
            if c.header.as_ref().map(|h| h.addr()) != Some(header.addr())
                || c.is_exporting != exporting
            {
                c.header = Some(header.clone());
                c.is_exporting = exporting;
                c.slots.iter_mut().for_each(|s| *s = None);
            }
            match &c.slots[slot] {
                Some((k, v)) if k.as_obj().addr() == n.as_obj().addr() => Some(*v),
                _ => None,
            }
        });
        if let Some(v) = known {
            return v;
        }
        let v = crate::meta::completion_name::is_aux_recursor(env, n);
        if crate::env::environment::get_module_idx_for_q(env, n)
            .get()
            .is_some()
        {
            AUX_DEF.with(|c| c.borrow_mut().slots[slot] = Some((n.clone(), v)));
        }
        v
    })
}

const AUX_DEF_SLOTS: usize = 4096;

struct AuxDefMemo {
    header: Option<lean_obj::Obj>,
    is_exporting: bool,
    slots: Vec<Option<(Name, bool)>>,
}

impl Default for AuxDefMemo {
    fn default() -> Self {
        AuxDefMemo {
            header: None,
            is_exporting: false,
            slots: vec![None; AUX_DEF_SLOTS],
        }
    }
}

const AUX_DEF: crate::session::Field<std::cell::RefCell<AuxDefMemo>> =
    crate::session::Field(|s| &s.whnf.aux_def);

// ---------------------------------------------------------------------------------------------
// Recursors.

fn nat_usize(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `mkProjFn ctorVal us params i major`.
pub fn mk_proj_fn(
    m: &MetaM<'_>,
    ctor_val: &ConstructorVal,
    us: &List<Level>,
    params: &[Expr],
    i: usize,
    major: &Expr,
) -> Expr {
    let induct = ctor_val.induct().clone();
    match crate::env::structure::get_structure_info_q(m.env(), induct.clone()).get() {
        None => Expr::proj(induct, Nat::small(i), major.clone()),
        Some(info) => match crate::env::structure::get_proj_fn_q(info, &Nat::small(i)).get() {
            None => Expr::proj(induct, Nat::small(i), major.clone()),
            Some(proj_fn) => Expr::app(
                mk_app_n(Expr::r#const(proj_fn.clone(), us.clone()), params),
                major.clone(),
            ),
        },
    }
}

// ---------------------------------------------------------------------------------------------
// Stuck terms.

// ---------------------------------------------------------------------------------------------
// Easy cases and delta.

/// `whnfEasyCases e k`.
pub fn whnf_easy_cases(
    m: &mut MetaM<'_>,
    e: Expr,
    k: &mut dyn FnMut(&mut MetaM<'_>, Expr) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    let mut e = e;
    loop {
        // The common cases by constructor tag, before building a view.
        match tag(&e) {
            3 | 6 | 7 | 9 => return Ok(e),
            4 | 5 | 8 | 11 => return k(m, e),
            _ => {}
        }
        match e.view() {
            ExprView::ForallE { .. }
            | ExprView::Lam { .. }
            | ExprView::Sort { .. }
            | ExprView::Lit { .. } => {
                return Ok(e);
            }
            ExprView::Bvar { .. } => {
                return lean::panic_meta(
                    m,
                    "Lean.Meta.whnfEasyCases",
                    "Lean.Meta.WHNF",
                    429,
                    22,
                    "loose bvar in expression",
                );
            }
            ExprView::LetE { .. }
            | ExprView::Const { .. }
            | ExprView::App { .. }
            | ExprView::Proj { .. } => {
                return k(m, e);
            }
            ExprView::Mdata { expr, .. } => {
                let b = expr.clone();
                e = b;
            }
            ExprView::Fvar { fvar_id } => {
                let id = fvar_id.clone();
                let decl = lean::get_local_decl(m, &id)?;
                match decl.view() {
                    lean_types::lean::local_context::LocalDeclView::Ldecl {
                        value,
                        nondep: false,
                        ..
                    } => {
                        let v = value.clone();
                        let cfg = m.config_ref();
                        if !crate::data::vocab::local_context::is_implementation_detail(&decl)
                            && !cfg.zeta_delta()
                            && !lean::fvar_id_set_contains(m.context().zeta_delta_set(), &id)
                        {
                            return Ok(e);
                        }
                        if m.context().track_zeta_delta() {
                            crate::meta::basic_misc::exports::add_zeta_delta_fvar_id(m, id)?;
                        }
                        e = v;
                    }
                    _ => return Ok(e),
                }
            }
            ExprView::Mvar { mvar_id } => match m.get_expr_mvar_assignment(mvar_id) {
                Some(v) => e = v,
                None => return Ok(e),
            },
            _ => unreachable!("Expr: a constructor"),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Matchers.

/// `reduceMatcher? e`.
pub fn reduce_matcher_q(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> MetaResult<lean_types::lean::meta::whnf::ReduceMatcherResult> {
    crate::meta::arena::reduce_matcher_native(m, e)
}

// ---------------------------------------------------------------------------------------------
// Projections.

/// `projectCore? e i`.
pub fn project_core_q(m: &mut MetaM<'_>, e: Expr, i: usize) -> MetaResult<Option<Expr>> {
    let e = to_ctor_if_lit(m, e)?;
    // `matchConstCtor e.getAppFn`: the head and its number of parameters read in place, then
    // `e.getArg! idx` by walking the spine (no argument vector).
    let mut f = &e;
    let mut num_args = 0;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        num_args += 1;
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(None);
    };
    let Some(num_params) = find_with(m, decl_name, |ci| match ci.map(|c| c.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => Some(nat_usize(val.num_params())),
        _ => None,
    }) else {
        return Ok(None);
    };
    // An index past a machine word (`nat_usize`'s `usize::MAX`) is past every field.
    let Some(idx) = num_params.checked_add(i) else {
        return Ok(None);
    };
    if idx >= num_args {
        return Ok(None);
    }
    let mut f = &e;
    for _ in 0..(num_args - idx - 1) {
        if let ExprView::App { r#fn, .. } = f.view() {
            f = r#fn;
        }
    }
    match f.view() {
        ExprView::App { arg, .. } => Ok(Some(arg.clone())),
        _ => Ok(None),
    }
}

/// `reduceProj? e`.
pub fn reduce_proj_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    crate::meta::arena::reduce_proj_native(m, e)
}

/// `expandLet e vs zetaHave`.
pub fn expand_let(e: &Expr, vs: Vec<Expr>, zeta_have: bool) -> Expr {
    let mut e = e.clone();
    let mut vs = vs;
    loop {
        if let ExprView::LetE {
            value,
            body,
            nondep,
            ..
        } = e.view()
        {
            if !nondep || zeta_have {
                let v = slean_leanobj::instantiate::instantiate_rev(
                    value,
                    &LArray::from_vec(vs.clone()),
                );
                vs.push(v);
                let b = body.clone();
                e = b;
                continue;
            }
        }
        return slean_leanobj::instantiate::instantiate_rev(&e, &LArray::from_vec(vs));
    }
}

// ---------------------------------------------------------------------------------------------
// `whnfCore`.

/// Fast 5-ns check for expressions already in WHNF after `whnf_easy_cases`:
/// avoids entering `slean-meta-arena` for heads that can never reduce in `whnf` or `whnfCore`
/// (`Induct`, `Ctor`, `Thm`, `Missing`, `Opaque` when `transparency != All`, `Sort`, `ForallE`,
/// `Lit`, `cdecl` `FVar`, and unassigned non-delayed `MVar`), and for `whnfCore` what its own
/// cases leave as it is (`whnfCore.go`, Lean/Meta/WHNF.lean): a bare constant (`.const .. => pure
/// e`), and an application of a definition that is neither a matcher (`reduceMatcher?`) nor an
/// auxiliary recursor (`isAuxDef`: `List.casesOn`, `Eq.ndrec`, `deltaBetaDefinition`). Every other
/// `Defn` head (and every one for `whnf`: delta, projections, Nat operations) goes through
/// `whnf_native`. Without the `whnfCore` cases, the evaluation of a `LazyDiscrTree` node
/// (`pushArgs`: `whnfCore` of each entry's argument) entered the native engine once per argument,
/// most of them applications of definitions already in `whnfCore` form: 3.2 s of serial work in
/// `exact?`'s first search over `import Mathlib`.
#[inline]
fn is_trivially_whnf_after_easy(m: &MetaM<'_>, e: &Expr, core: bool) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            if core {
                return true;
            }
            if m.context().custom_can_unfold_predicate_q().get().is_some() {
                return false;
            }
            if !core && transparency(m) == TransparencyMode::All {
                return false;
            }
            matches!(
                head_const(m, decl_name),
                HeadConst::Other | HeadConst::Missing
            )
        }
        ExprView::App { .. } => {
            // Walk only raw `App` spine (never stripping `MData` so `App(MData(Lam), x)` reduces).
            let mut f = e;
            while let ExprView::App { r#fn, .. } = f.view() {
                f = r#fn;
            }
            match f.view() {
                ExprView::Sort { .. } | ExprView::ForallE { .. } | ExprView::Lit { .. } => true,
                ExprView::Fvar { fvar_id } => {
                    // A `cdecl` free variable head (`m α` in monadic `do` blocks) never reduces.
                    m.lctx().fvar_id_to_decl().find(fvar_id).is_some_and(|d| {
                        matches!(
                            d.view(),
                            lean_types::lean::local_context::LocalDeclView::Cdecl { .. }
                        )
                    })
                }
                ExprView::Mvar { mvar_id } => {
                    // An unassigned, non-delayed metavariable head never reduces.
                    m.get_expr_mvar_assignment(mvar_id).is_none()
                        && crate::meta::meta_basic::mctx_delayed_assignment(&m.mctx(), mvar_id)
                            .is_none()
                }
                ExprView::Const { decl_name, .. } => {
                    if m.context().custom_can_unfold_predicate_q().get().is_some() {
                        return false;
                    }
                    if !core && transparency(m) == TransparencyMode::All {
                        return false;
                    }
                    // `whnfImp`'s `reduceNat?` folds `Nat.succ a` of a numeral (`Nat.succ 0`,
                    // `Nat.succ Nat.zero`) into a literal, a constructor head notwithstanding.
                    if !core
                        && decl_name == N_NAT_SUCC.get()
                        && matches!(e.view(), ExprView::App { r#fn, .. } if std::ptr::eq(r#fn, f))
                    {
                        return false;
                    }
                    let matcher =
                        || m.with_env_ref(|env| lean::get_matcher_info_q(env, decl_name).is_some());
                    match head_const(m, decl_name) {
                        // `reduceMatcher?` throws at a matcher without a value (spec 027 FR65).
                        HeadConst::Other => !matcher(),
                        // `whnf` (`!core`) on an application headed by a missing constant must
                        // reach `MetaCtx::delta` so `getUnfoldableConst?` throws `Unknown constant`
                        // when hidden by `is_exporting`.
                        HeadConst::Missing if core => true,
                        HeadConst::Defn if core => !matcher() && !is_aux_def(m, decl_name),
                        _ => false,
                    }
                }
                _ => false,
            }
        }
        _ => false,
    }
}

/// `whnfCore e` (Stage 5C): runs natively on `slean-meta-arena::Checker::whnf_core` behind the
/// O(1) `whnf_easy_cases` + non-reducible head fast door; the superseded Obj `whnf_core_hard`
/// engine is deleted (spec 006 FR11, spec 027 FR20).
pub fn whnf_core(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    whnf_easy_cases(m, e, &mut |m, e| {
        if is_tracing_enabled_for(m.inner(), C_WHNF.get()) {
            trace(m, C_WHNF.get(), |_| m!(e.clone()))?;
        }
        if is_trivially_whnf_after_easy(m, &e, true) {
            return Ok(e);
        }
        crate::meta::arena::whnf_native(m, &e, true)
    })
}

// ---------------------------------------------------------------------------------------------
// Unfolding.

/// `unfoldProjInst? e`.
pub fn unfold_proj_inst_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    crate::meta::arena::unfold_proj_inst_native(m, e)
}

/// `unfoldDefinition? e ignoreTransparency`: `none` where Lean finds it from the head alone
/// ([`head_stays_folded`]), else on the native engine (spec 027 FR42).
pub fn unfold_definition_q(m: &mut MetaM<'_>, e: &Expr, ignore: bool) -> MetaResult<Option<Expr>> {
    if !ignore && head_stays_folded(m, e) {
        return Ok(None);
    }
    crate::meta::arena::unfold_definition_native(m, e, ignore)
}

/// Whether `unfoldDefinition? e` is `none` by its first cases (Lean/Meta/WHNF.lean:
/// `matchConstAux`, `getConstInfoNoEx?`; Lean/Meta/GetUnfoldableConst.lean: `getUnfoldableConst?`):
/// the head of `e` is no constant, a constant that is no definition, or a definition the
/// transparency leaves folded. `DiscrTree.reduce` asks it of every node, and nearly every head is
/// one of these. `false` where Lean does more than say `none`: an unknown constant (it throws), one
/// whose body this module does not see (`recordUnfoldAxiom` counts it), a custom `canUnfold?`
/// predicate (a Lean function), and an application of a definition at `instances` or `implicit`
/// (`unfoldProjInstWhenInstances?` unfolds a class projection to its instance's field).
fn head_stays_folded(m: &MetaM<'_>, e: &Expr) -> bool {
    let ExprView::Const { decl_name, .. } = e.get_app_fn().view() else {
        return true;
    };
    if m.context().custom_can_unfold_predicate_q().get().is_some() {
        return false;
    }
    match head_const(m, decl_name) {
        HeadConst::Other | HeadConst::Rec | HeadConst::Quot => true,
        HeadConst::Missing | HeadConst::Axiom => false,
        HeadConst::Defn => {
            let mode = transparency(m);
            let tries_the_instance = matches!(e.view(), ExprView::App { .. })
                && matches!(
                    mode,
                    TransparencyMode::Instances | TransparencyMode::Implicit
                );
            let at_matcher = m.config_ref().can_unfold_predicate_config();
            !tries_the_instance
                && !m.with_env_ref(|env| {
                    crate::meta::get_unfoldable_const::can_unfold_name_env(
                        env, mode, at_matcher, decl_name,
                    )
                })
        }
    }
}

/// `unfoldDefinition e`.
pub fn unfold_definition(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    match unfold_definition_q(m, e, false)? {
        Some(e) => Ok(e),
        None => lean::throw_error_meta(m, m!("failed to unfold definition", indent_expr(e))),
    }
}

/// `whnfHeadPred e pred`.
pub fn whnf_head_pred(
    m: &mut MetaM<'_>,
    e: Expr,
    pred: &mut dyn FnMut(&mut MetaM<'_>, &Expr) -> MetaResult<bool>,
) -> MetaResult<Expr> {
    whnf_easy_cases(m, e, &mut |m, e| {
        let e = whnf_core(m, e)?;
        if pred(m, &e)? {
            match unfold_definition_q(m, &e, false)? {
                Some(e) => whnf_head_pred(m, e, pred),
                None => Ok(e),
            }
        } else {
            Ok(e)
        }
    })
}

/// `whnfUntil e declName`.
pub fn whnf_until(m: &mut MetaM<'_>, e: Expr, decl_name: &Name) -> MetaResult<Option<Expr>> {
    let e = whnf_head_pred(m, e, &mut |_, e| {
        Ok(!crate::data::vocab::expr::is_app_of(e, decl_name))
    })?;
    Ok(if crate::data::vocab::expr::is_app_of(&e, decl_name) {
        Some(e)
    } else {
        None
    })
}

/// `whnfCoreUnfoldingAnnotations e`.
pub fn whnf_core_unfolding_annotations(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    whnf_head_pred(m, e, &mut |_, e| {
        Ok(crate::data::vocab::expr2::is_type_annotation(e))
    })
}

/// `reduceRecMatcher? e`.
pub fn reduce_rec_matcher_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    crate::meta::arena::reduce_rec_matcher_native(m, e)
}

// ---------------------------------------------------------------------------------------------
// `Nat` literals.

// ---------------------------------------------------------------------------------------------
// `whnf`.

/// `useWHNFCache e`.
fn use_whnf_cache(m: &MetaM<'_>, e: &Expr) -> bool {
    let has_custom = m.context().custom_can_unfold_predicate_q().get().is_some();
    !(e.has_fvar() || e.has_expr_mvar() || has_custom)
}

fn whnf_cache_key(m: &MetaM<'_>, e: &Expr) -> ExprConfigCacheKey {
    ExprConfigCacheKey::mk(e.clone(), m.context().keyed_config().key())
}

/// `cache useCache e r`.
fn cache(m: &mut MetaM<'_>, use_cache: bool, e: &Expr, r: Expr) -> MetaResult<Expr> {
    if use_cache {
        let key = whnf_cache_key(m, e);
        let r2 = r.clone();
        lean::modify_meta_cache_field(
            m,
            lean::CACHE_WHNF,
            |w: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                ExprConfigCacheKey,
                Expr,
            >| w.insert(key, r2),
        );
    }
    Ok(r)
}

/// `whnfImp e` (`@[export lean_whnf]`, Stage 5C): runs natively on `slean-meta-arena::Checker::whnf`
/// behind the O(1) `whnf_easy_cases` + `Meta.State.cache.whnf` fast door; the superseded Obj
/// `whnf_imp_go` engine and `whnf_memo` are deleted (spec 006 FR11, spec 027). A term whose head never
/// reduces asks no engine ([`is_trivially_whnf_after_easy`]), but looks at the limits and is kept in
/// the cache as any other.
pub fn whnf_imp(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    m.with_inc_rec_depth(|m| {
        whnf_easy_cases(m, e, &mut |m, e| {
            let use_cache = use_whnf_cache(m, &e);
            if use_cache {
                let key = whnf_cache_key(m, &e);
                if let Some(r) = m.with_state(|s| s.cache().whnf().find(&key).cloned()) {
                    return Ok(r);
                }
            }
            let run = |m: &mut MetaM<'_>| -> MetaResult<Expr> {
                m.check_system("whnf")?;
                let r = if is_trivially_whnf_after_easy(m, &e, false) {
                    e.clone()
                } else {
                    crate::meta::arena::whnf_native(m, &e, false)?
                };
                cache(m, use_cache, &e, r)
            };
            if is_tracing_enabled_for(m.inner(), C_WHNF.get()) {
                let e0 = e.clone();
                with_trace_node(
                    m,
                    C_WHNF.get(),
                    default_trace_result,
                    |_, _| Ok(m!("Non-easy whnf: ", e0.clone())),
                    run,
                    true,
                    "",
                )
            } else {
                run(m)
            }
        })
    })
}

/// `whnf`'s part of this thread's elaboration session ([`crate::session::ElabSession`]).
#[derive(Default)]
pub(crate) struct Session {
    aux_def: std::cell::RefCell<AuxDefMemo>,
}

impl Session {
    pub(crate) fn reset(&self) {
        crate::session::clear(&self.aux_def);
    }
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    /// `whnfEasyCases e k` with `k` a Lean function `Expr → MetaM Expr`.
    #[lean_obj::lean_export("Lean.Meta.whnfEasyCases", boxed)]
    pub fn whnf_easy_cases_e(m: &mut MetaM<'_>, e: Expr, k: lean_obj::Obj) -> MetaResult<Expr> {
        let k = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(k);
        super::whnf_easy_cases(m, e, &mut |m, e| {
            k.clone()
                .into_call(m, vec![lean_obj::Value::into_obj(e)])
                .map(<Expr as lean_obj::Value>::from_obj)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    // The helpers' own entries (the module's sweep).

    use lean_obj::closure::Closure;

    pub fn mk_proj_fn(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        ctor_val: ConstructorVal,
        us: List<Level>,
        params: &lean_obj::LArray<Expr>,
        i: Nat,
        major: Expr,
    ) -> crate::core::rt::core_m::CoreResult<Expr> {
        use crate::core::rt::core_m::CoreOps as _;
        let env = m.env();
        let induct = ctor_val.induct().clone();
        let r = match crate::env::structure::get_structure_info_q(env, induct.clone()).get() {
            None => Expr::proj(induct, i, major),
            Some(info) => match crate::env::structure::get_proj_fn_q(info, &i).get() {
                None => Expr::proj(induct, i, major),
                Some(proj_fn) => {
                    let ps: Vec<Expr> = params.iter().cloned().collect();
                    Expr::app(mk_app_n(Expr::r#const(proj_fn.clone(), us), &ps), major)
                }
            },
        };
        Ok(r)
    }
    pub fn has_smart_unfolding_decl(
        env: lean_types::lean::environment::LeanEnvironment,
        n: Name,
    ) -> bool {
        crate::env::environment::contains(env, super::mk_smart_unfolding_name_for(&n), true)
    }
    pub fn mark_smart_unfolding_match(e: Expr) -> Expr {
        crate::data::vocab::expr3::mk_annotation(N_SUNFOLD_MATCH.get().clone(), e)
    }
    pub fn smart_unfolding_match_q(e: &Expr) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(super::smart_unfolding_match_q(e))
    }
    pub fn mark_smart_unfolding_match_alt(e: Expr) -> Expr {
        crate::data::vocab::expr3::mk_annotation(N_SUNFOLD_MATCH_ALT.get().clone(), e)
    }
    #[lean_obj::lean_export("Lean.Meta.isAuxDef", boxed, red_arg(x0, x4 borrowed, void), red_arg_boxed)]
    pub fn is_aux_def(m: &mut MetaM<'_>, n: Name) -> MetaResult<bool> {
        Ok(super::is_aux_def(m, &n))
    }
    pub fn whnf_head_pred(m: &mut MetaM<'_>, e: Expr, pred: lean_obj::Obj) -> MetaResult<Expr> {
        let c = Closure::from_obj(pred);
        super::whnf_head_pred(m, e, &mut |m, x| {
            let r = c
                .clone()
                .into_call(m, vec![x.clone().into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            Ok(r.unbox() == Some(1))
        })
    }
    use super::*;

    fn opt<T: Value>(o: Option<T>) -> lean_types::Option<T> {
        lean_types::Option::from_option(o)
    }

    /// `whnfImp e` (`@[export lean_whnf]`).
    #[lean_obj::lean_export("Lean.Meta.whnfImp", symbol = "lean_whnf", owned_slots = [0, 1, 2, 3], boxed, slot)]
    pub fn whnf_imp(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::whnf_imp(m, e)
    }

    /// `whnfCore e`.
    #[lean_obj::lean_export("Lean.Meta.whnfCore", boxed)]
    pub fn whnf_core(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::whnf_core(m, e)
    }

    /// `unfoldDefinition? e ignoreTransparency`.
    #[lean_obj::lean_export("Lean.Meta.unfoldDefinition?", boxed)]
    pub fn unfold_definition_q(
        m: &mut MetaM<'_>,
        e: Expr,
        ignore: bool,
    ) -> MetaResult<lean_types::Option<Expr>> {
        super::unfold_definition_q(m, &e, ignore).map(opt)
    }

    /// `unfoldDefinition e`.
    #[lean_obj::lean_export("Lean.Meta.unfoldDefinition", boxed)]
    pub fn unfold_definition(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::unfold_definition(m, &e)
    }

    /// `reduceMatcher? e`.
    #[lean_obj::lean_export("Lean.Meta.reduceMatcher?", boxed)]
    pub fn reduce_matcher_q(
        m: &mut MetaM<'_>,
        e: &Expr,
    ) -> MetaResult<lean_types::lean::meta::whnf::ReduceMatcherResult> {
        super::reduce_matcher_q(m, e)
    }

    /// `unfoldProjInst? e`.
    #[lean_obj::lean_export("Lean.Meta.unfoldProjInst?", boxed)]
    pub fn unfold_proj_inst_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_types::Option<Expr>> {
        super::unfold_proj_inst_q(m, &e).map(opt)
    }

    /// `reduceRecMatcher? e`.
    pub fn reduce_rec_matcher_q(
        m: &mut MetaM<'_>,
        e: &Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        super::reduce_rec_matcher_q(m, e).map(opt)
    }

    /// `whnfUntil e declName`.
    #[lean_obj::lean_export("Lean.Meta.whnfUntil", boxed)]
    pub fn whnf_until(
        m: &mut MetaM<'_>,
        e: Expr,
        decl_name: &Name,
    ) -> MetaResult<lean_types::Option<Expr>> {
        super::whnf_until(m, e, decl_name).map(opt)
    }

    /// `projectCore? e i`.
    pub fn project_core_q(
        m: &mut MetaM<'_>,
        e: Expr,
        i: &Nat,
    ) -> MetaResult<lean_types::Option<Expr>> {
        super::project_core_q(m, e, nat_usize(i)).map(opt)
    }

    /// `reduceProj? e`.
    pub fn reduce_proj_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_types::Option<Expr>> {
        super::reduce_proj_q(m, &e).map(opt)
    }

    /// `expandLet e vs zetaHave`.
    #[lean_obj::lean_export("Lean.Meta.expandLet", boxed)]
    pub fn expand_let(e: &Expr, vs: LArray<Expr>, zeta_have: bool) -> Expr {
        super::expand_let(e, vs.iter().cloned().collect(), zeta_have)
    }
}
