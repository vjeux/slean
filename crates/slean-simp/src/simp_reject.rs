//! spec 022 FR16: an exact test that a simp theorem cannot rewrite a term, run before the
//! unifier. Most candidates the discrimination tree returns fail `isDefEq` on a rigid mismatch:
//! a local hypothesis `f c₁ = f c₂` tried on `f a xs`, a non-linear pattern `?p ∨ ?p` on `a ∨ b`.
//! [`rigid_mismatch`] proves such a failure from the terms' shapes alone: rigid heads (that no
//! reduction at the unifier's transparency can change) that differ, compared through the explicit
//! arguments of equal rigid heads and the bindings of the pattern's metavariables. Whatever it
//! cannot decide (reducible heads, binders, metavariables, literal encodings, structure eta, and
//! terms that may be proofs or elements of unit-like types, which proof irrelevance and unit eta
//! equate) it leaves to `isDefEq`.
//!
//! `SLEAN_TUNE=simp-arena=shadow` runs it beside `isDefEq` and logs every false rejection
//! (`SLEAN_LOG=simp-arena`): one is a bug. `=on` skips `isDefEq` for the candidates it rejects.

use lean_containers::PersistentHashMapExt;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, Literal, LiteralView};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::meta::discr_tree::types::Key;
use lean_types::prelude::*;
use slean_core::rt::views::*;
use slean_meta::basic::{MetaM, MetaOps};

slean_core::static_name! {
    N_NAT = "Nat";
    N_STRING = "String";
}

/// `SLEAN_TUNE=simp-arena=…`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Off,
    Shadow,
    On,
}

/// The mode, read once. The walk models v4.36's unifier only: other versions keep it off.
pub fn mode() -> Mode {
    static MODE: std::sync::OnceLock<Mode> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| {
        let modeled = slean_version::if_else_ge_4_37!({ false } else {
            slean_version::if_else_ge_4_36!({ true } else { false })
        });
        match slean_config::tune::<String>("simp-arena").as_deref() {
            Some("shadow") if modeled => Mode::Shadow,
            Some("on") if modeled => Mode::On,
            _ => Mode::Off,
        }
    })
}

/// What the test reads of the context, fixed for one candidate.
struct Ctx<'a> {
    env: lean_types::lean::environment::LeanEnvironment,
    lctx: lean_types::lean::local_context::LocalContext,
    cfg: lean_types::lean::meta::basic::Config,
    /// The unification hints' tree when hints are on (a hint keyed by a compared head could
    /// equate what the shapes tell apart).
    hints: Option<lean_types::lean::meta::discr_tree::types::DiscrTree<Name>>,
    /// The pattern's metavariables and what the walk assigned them.
    xs: &'a [Expr],
    binds: Vec<Option<Expr>>,
    /// The `isDefEqProofIrrel` calls the unifier's failure makes, in order: their effects (an
    /// `isProp` that infers the type of a function type mints names, uncached on terms with
    /// metavariables) are made only once the walk rejects, so that an unknown verdict leaves
    /// nothing for the unifier to repeat.
    irrel: Vec<(Expr, Expr)>,
    /// The universe metavariables the walk assigned.
    lbinds: Vec<(
        lean_types::lean::level::Level,
        lean_types::lean::level::Level,
    )>,
}

/// Whether `lhs`, a simp theorem's left-hand side over the fresh metavariables `xs` of its
/// telescope, provably fails to unify with `e` under `m`'s configuration (spec 022 FR16):
/// `Some(())` once the failure's effects are made, or `None` ("unknown": the unifier decides).
///
/// The walk follows `isDefEq`'s own steps (`isDefEqArgs`'s order over its `FunInfo`, assignments
/// with their type checks) and makes the same calls with effects, `getFunInfoNArgs` and
/// `inferType`, in the same order, so that a rejected candidate leaves the name generator and the
/// caches as the unifier's failure would have; it gives up on any step whose effects it does not
/// model.
pub fn rigid_mismatch(
    m: &mut MetaM<'_>,
    lhs: &Expr,
    e: &Expr,
    xs: &[Expr],
) -> slean_meta::imports::MetaResult<Option<()>> {
    use lean_types::lean::meta::basic::ContextApi as _;
    use slean_core::rt::core_m::CoreOps as _;
    // A custom unfolding predicate decides what reduces: the shapes then prove nothing.
    let custom = slean_version::if_else_ge_4_34!({
        m.context().custom_can_unfold_predicate_q().get().is_some()
    } else {
        m.context().can_unfold_q().get().is_some()
    });
    if custom {
        return Ok(None);
    }
    let cfg = m.config_ref().clone();
    let hints = if lean_types::lean::meta::basic::ConfigApi::unification_hints(&cfg) {
        let h = slean_meta::unification_hint::recorded_hints(m.inner_mut())?;
        use lean_types::lean::meta::unification_hint::UnificationHintsApi as _;
        let tree = h.discr_tree().clone();
        // A hint keyed by a star or an `other` applies to any term.
        if tree.root().find(&Key::star()).is_some() || tree.root().find(&Key::other()).is_some() {
            return Ok(None);
        }
        Some(tree)
    } else {
        None
    };
    let mut ctx = Ctx {
        env: m.inner().env().clone(),
        lctx: m.lctx().clone(),
        cfg,
        hints,
        xs,
        binds: vec![None; xs.len()],
        irrel: Vec::new(),
        lbinds: Vec::new(),
    };
    if def_eq(m, &mut ctx, lhs, e)? != Step::Fail {
        return Ok(None);
    }
    // The failure's remaining effects.
    for (p, t) in std::mem::take(&mut ctx.irrel) {
        let r = slean_meta::expr_def_eq::exports::is_def_eq_proof_irrel_e(m, p.clone(), t.clone())?;
        if r != lean_types::lean::data::l_bool::LBool::Undef {
            slean_config::logln!(
                "simp-arena",
                "model error: isDefEqProofIrrel decided {} =?= {}",
                slean_leanobj::print::dbg_to_string(&p).as_str(),
                slean_leanobj::print::dbg_to_string(&t).as_str()
            );
        }
    }
    Ok(Some(()))
}

/// The state a shadow check rolls back to: the Meta state (caches included) and the name
/// generator.
pub struct Snapshot {
    meta: lean_types::lean::meta::basic::State,
    ngen: lean_types::init::meta_types::NameGenerator,
}

pub fn snapshot(m: &mut MetaM<'_>) -> Snapshot {
    Snapshot {
        meta: m.with_state(|s: &lean_types::lean::meta::basic::State| s.clone()),
        ngen: m.inner().with_state(|s| s.ngen().clone()),
    }
}

fn ngen_idx(g: &lean_types::init::meta_types::NameGenerator) -> u64 {
    use lean_types::init::meta_types::NameGeneratorApi as _;
    g.idx().to_small().unwrap_or(0) as u64
}

/// The names minted since `s`.
pub fn minted_since(m: &mut MetaM<'_>, s: &Snapshot) -> u64 {
    let now = m.inner().with_state(|st| st.ngen().clone());
    ngen_idx(&now).wrapping_sub(ngen_idx(&s.ngen))
}

/// Rolls the Meta state and the name generator back to `s`.
pub fn restore(m: &mut MetaM<'_>, s: &Snapshot) {
    let meta = s.meta.clone();
    m.state().update(|_| meta);
    let ngen = s.ngen.clone();
    m.inner_mut().state().update(|st| st.with_ngen(ngen));
}

/// One simulated `isDefEq` step: fails, succeeds (an assignment or a syntactic equality, whose
/// effects the walk made), or is beyond the walk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    Fail,
    Pass,
    Unknown,
}

/// `e` without its metadata (the unifier ignores it).
fn strip_mdata(e: &Expr) -> &Expr {
    let mut e = e;
    while let ExprView::Mdata { expr, .. } = e.view() {
        e = expr;
    }
    e
}

/// The index of `e` among the pattern's metavariables.
fn pattern_var(ctx: &Ctx<'_>, e: &Expr) -> Option<usize> {
    match e.view() {
        ExprView::Mvar { .. } => ctx.xs.iter().position(|x| x.ptr_eq(e) || x == e),
        _ => None,
    }
}

/// A head that no reduction at the configuration's transparency rewrites, with whether a term
/// with this head is never a proof nor an element of a unit-like type (see [`never_proof_type`]).
#[derive(Clone)]
enum Rigid {
    /// A local variable without a value.
    Fvar(FVarId, bool),
    /// An axiom, inductive type, opaque constant or definition that does not unfold.
    Const(Name, bool),
    /// A constructor, with `structure_like` when its type has one constructor (eta applies), and
    /// its type's name.
    Ctor(Name, bool, bool, Name),
    /// A natural number or string literal.
    Lit(Literal),
}

/// What the walk reads of a constant: its kind, read once per environment.
#[derive(Clone)]
enum ConstKind {
    /// An axiom, inductive type or opaque constant.
    Rigid,
    /// A constructor: `structure_like`, its type's name.
    Ctor(bool, Name),
    /// A definition: its reducibility status, and whether the unifier unfolds it anyway (a
    /// matcher, a projection function on an instance, or an evaluated `Nat` operation).
    Defn(u8, bool),
    /// A theorem, recursor or quotient constant, or an unknown name: left to the unifier.
    Other,
}

#[derive(Clone)]
struct ConstClass {
    kind: ConstKind,
    never_proof: bool,
}

thread_local! {
    /// [`ConstClass`] by the environment's and the name's identities.
    static CONST_CLASSES: std::cell::RefCell<lean_containers::id_memo::IdMemo<ConstClass>> =
        const { std::cell::RefCell::new(lean_containers::id_memo::IdMemo::new()) };
    /// A local variable's (without a value, never a proof) by the local context's and the
    /// variable's identities.
    static FVAR_CLASSES: std::cell::RefCell<lean_containers::id_memo::IdMemo<Option<bool>>> =
        const { std::cell::RefCell::new(lean_containers::id_memo::IdMemo::new()) };
}

fn classify_const(ctx: &Ctx<'_>, n: &Name) -> ConstClass {
    let Some(info) = slean_env::environment::find(&ctx.env, n, false) else {
        return ConstClass {
            kind: ConstKind::Other,
            never_proof: false,
        };
    };
    let kind = match info.view() {
        ConstantInfoView::AxiomInfo { .. }
        | ConstantInfoView::InductInfo { .. }
        | ConstantInfoView::OpaqueInfo { .. } => ConstKind::Rigid,
        ConstantInfoView::CtorInfo { val } => {
            let induct = val.induct().clone();
            match slean_env::environment::find(&ctx.env, &induct, false)
                .as_ref()
                .map(|i| i.view())
            {
                Some(ConstantInfoView::InductInfo { val: iv }) => {
                    ConstKind::Ctor(iv.ctors().iter().count() == 1, induct)
                }
                _ => ConstKind::Other,
            }
        }
        ConstantInfoView::DefnInfo { .. } => ConstKind::Defn(
            slean_env::reducibility_attrs::get_reducibility_status_core(&ctx.env, n) as u8,
            slean_meta::imports::is_matcher_core(&ctx.env, n)
                // a projection function unfolds on an instance (`unfoldProjInst?`)
                || slean_core::proj_fns::is_projection_fn(ctx.env.clone(), n.clone())
                || evaluated(n),
        ),
        // Theorems, recursors (iota) and the quotient's constants (its reduction rules).
        _ => ConstKind::Other,
    };
    ConstClass {
        kind,
        never_proof: never_proof_type(ctx, &slean_data::vocab::declaration::ci_type(&info)),
    }
}

/// Whether a definition of reducibility status `status` unfolds at the configuration's
/// transparency (`canUnfoldDefault`, crates/slean-meta/src/get_unfoldable_const.rs).
fn unfolds(cfg: &lean_types::lean::meta::basic::Config, status: u8) -> bool {
    use lean_types::init::meta_types::TransparencyMode as T;
    use lean_types::lean::meta::basic::ConfigApi as _;
    const REDUCIBLE: u8 = 0;
    const IRREDUCIBLE: u8 = 2;
    const IMPLICIT_REDUCIBLE: u8 = 3;
    const INSTANCE_REDUCIBLE: u8 = 4;
    match cfg.transparency() {
        T::None => false,
        T::All => true,
        T::Default => status != IRREDUCIBLE,
        mode => {
            status == REDUCIBLE
                || (status == INSTANCE_REDUCIBLE && matches!(mode, T::Instances | T::Implicit))
                || (status == IMPLICIT_REDUCIBLE && mode == T::Implicit)
        }
    }
}

/// `h`'s rigid form, if it has one.
fn rigid_head(ctx: &Ctx<'_>, h: &Expr) -> Option<Rigid> {
    match h.view() {
        ExprView::Fvar { fvar_id } => {
            let class = lean_containers::id_memo::id_memoized(
                &FVAR_CLASSES,
                ctx.lctx.as_obj(),
                h.obj(),
                || {
                    let d =
                        slean_data::vocab::local_context::find_q(ctx.lctx.clone(), fvar_id.clone());
                    match d.get().map(|d| d.view()) {
                        Some(LocalDeclView::Cdecl { r#type, .. }) => {
                            Some(never_proof_type(ctx, r#type))
                        }
                        _ => None,
                    }
                },
            );
            class.map(|never_proof| Rigid::Fvar(fvar_id.clone(), never_proof))
        }
        ExprView::Const { decl_name, .. } => {
            let class = lean_containers::id_memo::id_memoized(
                &CONST_CLASSES,
                ctx.env.as_obj(),
                decl_name.as_obj(),
                || classify_const(ctx, decl_name),
            );
            let np = class.never_proof;
            match class.kind {
                ConstKind::Rigid => Some(Rigid::Const(decl_name.clone(), np)),
                ConstKind::Ctor(structure_like, induct) => {
                    Some(Rigid::Ctor(decl_name.clone(), np, structure_like, induct))
                }
                ConstKind::Defn(status, always) => (!always && !unfolds(&ctx.cfg, status))
                    .then(|| Rigid::Const(decl_name.clone(), np)),
                ConstKind::Other => None,
            }
        }
        ExprView::Lit { a0 } => Some(Rigid::Lit(a0.clone())),
        _ => None,
    }
}

fn same_head(a: &Rigid, b: &Rigid) -> bool {
    match (a, b) {
        (Rigid::Fvar(x, _), Rigid::Fvar(y, _)) => x == y,
        (Rigid::Const(c, _), Rigid::Const(d, _)) => c == d,
        (Rigid::Ctor(c, ..), Rigid::Ctor(d, ..)) => c == d,
        (Rigid::Lit(a), Rigid::Lit(b)) => a == b,
        _ => false,
    }
}

slean_core::static_name! {
    N_REDUCE_BOOL = "Lean.reduceBool";
    N_REDUCE_NAT = "Lean.reduceNat";
    N_OF_NAT = "OfNat.ofNat";
    N_NAT_CAST = "NatCast.natCast";
    N_ZERO = "Zero.zero";
    N_ONE = "One.one";
    N_DEC_EQ = "decEq";
    N_CHAR_OF_NAT = "Char.ofNat";
    N_CHAR_OF_NAT_AUX = "Char.ofNatAux";
    N_STRING_DEC_EQ = "String.decEq";
    N_LIST_HAS_DEC_EQ = "List.hasDecEq";
    N_FIN_OF_NAT = "Fin.ofNat";
    N_UINT8_OF_NAT = "UInt8.ofNat";
    N_UINT8_DEC_EQ = "UInt8.decEq";
    N_UINT16_OF_NAT = "UInt16.ofNat";
    N_UINT16_DEC_EQ = "UInt16.decEq";
    N_UINT32_OF_NAT = "UInt32.ofNat";
    N_UINT32_DEC_EQ = "UInt32.decEq";
    N_UINT64_OF_NAT = "UInt64.ofNat";
    N_UINT64_DEC_EQ = "UInt64.decEq";
    N_HMOD = "HMod.hMod";
    N_MOD = "Mod.mod";
}

/// Definitions the unifier evaluates whatever the transparency: `Nat`'s operations on literals
/// (`reduceNat?`), native reduction, and the constants matchers unfold at literals.
fn evaluated(n: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    if let NameView::Str { pre, .. } = n.view()
        && pre == N_NAT.get()
    {
        return true;
    }
    [
        &N_REDUCE_BOOL,
        &N_REDUCE_NAT,
        &N_OF_NAT,
        &N_NAT_CAST,
        &N_ZERO,
        &N_ONE,
        &N_DEC_EQ,
        &N_CHAR_OF_NAT,
        &N_CHAR_OF_NAT_AUX,
        &N_STRING_DEC_EQ,
        &N_LIST_HAS_DEC_EQ,
        &N_FIN_OF_NAT,
        &N_UINT8_OF_NAT,
        &N_UINT8_DEC_EQ,
        &N_UINT16_OF_NAT,
        &N_UINT16_DEC_EQ,
        &N_UINT32_OF_NAT,
        &N_UINT32_DEC_EQ,
        &N_UINT64_OF_NAT,
        &N_UINT64_DEC_EQ,
        &N_HMOD,
        &N_MOD,
    ]
    .iter()
    .any(|c| n == c.get())
}

/// Whether a unification hint may be keyed by the head `h` applied to `n` arguments.
fn hinted(ctx: &Ctx<'_>, h: &Rigid, n: usize) -> bool {
    let Some(tree) = &ctx.hints else {
        return false;
    };
    let key = match h {
        Rigid::Const(c, _) | Rigid::Ctor(c, ..) => Key::r#const(c.clone(), Nat::small(n)),
        Rigid::Fvar(x, _) => Key::fvar(x.clone(), Nat::small(n)),
        Rigid::Lit(l) => Key::lit(l.clone()),
    };
    tree.root().find(&key).is_some()
}

/// `e`'s type, read off its head's declared type: the conclusion after its binders.
fn conclusion(ty: &Expr) -> &Expr {
    let mut t = ty;
    while let ExprView::ForallE { body, .. } = t.view() {
        t = body;
    }
    strip_mdata(t)
}

/// Whether a term with this head is never a proof nor an element of a unit-like type, which proof
/// irrelevance and unit eta would make equal to anything of its type.
fn never_proof(h: &Rigid) -> bool {
    match h {
        Rigid::Lit(_) => true,
        Rigid::Const(_, np) | Rigid::Ctor(_, np, ..) | Rigid::Fvar(_, np) => *np,
    }
}

/// Whether a term whose head has type `ty` is never a proof nor an element of a unit-like type:
/// the type's conclusion is a sort, or an inductive type (with more than one constructor or with
/// fields) or an axiom, of a universe never zero.
fn never_proof_type(ctx: &Ctx<'_>, ty: &Expr) -> bool {
    let c = conclusion(ty);
    if matches!(c.view(), ExprView::Sort { .. }) {
        return true;
    }
    let Some(d) = c.get_app_fn().const_name() else {
        return false;
    };
    let Some(info) = slean_env::environment::find(&ctx.env, d, false) else {
        return false;
    };
    let never_zero =
        |info: &ConstantInfo| match conclusion(&slean_data::vocab::declaration::ci_type(info))
            .view()
        {
            ExprView::Sort { u } => slean_data::vocab::level::is_never_zero(u),
            _ => false,
        };
    match info.view() {
        ConstantInfoView::AxiomInfo { .. } => never_zero(&info),
        ConstantInfoView::InductInfo { val } => {
            if !never_zero(&info) {
                return false;
            }
            let ctors: Vec<Name> = val.ctors().iter().cloned().collect();
            match ctors.as_slice() {
                [only] => match slean_env::environment::find(&ctx.env, only, false)
                    .as_ref()
                    .map(|i| i.view())
                {
                    Some(ConstantInfoView::CtorInfo { val: cv }) => !cv.num_fields().is_zero(),
                    _ => false,
                },
                _ => true,
            }
        }
        _ => false,
    }
}

/// `isDefEq p t` simulated, `p` over the pattern's metavariables, `t` without any.
fn def_eq(
    m: &mut MetaM<'_>,
    ctx: &mut Ctx<'_>,
    p: &Expr,
    t: &Expr,
) -> slean_meta::imports::MetaResult<Step> {
    if slean_data::vocab::expr::has_loose_bvars(p)
        || slean_data::vocab::expr::has_loose_bvars(t)
        || t.has_expr_mvar()
        || t.has_level_mvar()
    {
        return Ok(Step::Unknown);
    }
    if let Some(i) = pattern_var(ctx, p) {
        return match ctx.binds[i].clone() {
            // An assigned metavariable: `isDefEqQuick` on its value, then `isDefEqProofIrrel` on
            // the metavariable itself and `whnfCore`, which instantiates it.
            Some(b) => {
                if b == *t {
                    return Ok(Step::Pass);
                }
                if let (ExprView::Lit { a0: l1 }, ExprView::Lit { a0: l2 }) = (b.view(), t.view()) {
                    return Ok(if l1 == l2 { Step::Pass } else { Step::Fail });
                }
                quick_irrel(ctx, &b, t);
                ctx.irrel.push((p.clone(), t.clone()));
                def_eq(m, ctx, &b, t)
            }
            None => assign(m, ctx, i, t),
        };
    }
    // `isDefEqQuick`: syntactic equality.
    if p == t {
        return Ok(Step::Pass);
    }
    if matches!(p.view(), ExprView::Mdata { .. }) || matches!(t.view(), ExprView::Mdata { .. }) {
        return Ok(Step::Unknown);
    }
    let (hp, ht) = (p.get_app_fn(), t.get_app_fn());
    let (Some(rp), Some(rt)) = (rigid_head(ctx, hp), rigid_head(ctx, ht)) else {
        return Ok(Step::Unknown);
    };
    let (np, nt) = (p.get_app_num_args(), t.get_app_num_args());
    if hinted(ctx, &rp, np) || hinted(ctx, &rt, nt) {
        return Ok(Step::Unknown);
    }
    // Proof irrelevance and unit eta equate anything of a type that holds proofs or one value.
    if !(never_proof(&rp) || never_proof(&rt)) {
        return Ok(Step::Unknown);
    }
    // `isDefEqOffsetNat` and `Nat` literals' own unification: literals are compared by
    // `isDefEqQuick` only.
    let natish = |r: &Rigid| match r {
        Rigid::Lit(l) => matches!(l.view(), LiteralView::NatVal { .. }),
        Rigid::Ctor(_, _, _, ind) => ind == N_NAT.get(),
        _ => false,
    };
    if (natish(&rp) || natish(&rt))
        && !(np == 0 && nt == 0 && matches!((&rp, &rt), (Rigid::Lit(_), Rigid::Lit(_))))
    {
        return Ok(Step::Unknown);
    }
    if let (Rigid::Lit(a), Rigid::Lit(b)) = (&rp, &rt) {
        // `isDefEqQuick` decides literals.
        return Ok(if a == b {
            Step::Pass
        } else if std::mem::discriminant(&a.view()) == std::mem::discriminant(&b.view()) {
            Step::Fail
        } else {
            Step::Unknown
        });
    }
    // `isDefEqQuick` (two local variables: `isDefEqProofIrrel`), then `isDefEqProofIrrel`.
    quick_irrel(ctx, p, t);
    ctx.irrel.push((p.clone(), t.clone()));
    if !same_head(&rp, &rt) {
        // Different rigid heads. The unifier's own equations between them:
        // - structure eta relates a constructor application to anything of its type;
        let eta = |r: &Rigid| matches!(r, Rigid::Ctor(_, _, true, _));
        if eta(&rp) || eta(&rt) {
            return Ok(Step::Unknown);
        }
        // - a string literal equals `String.mk` of its characters;
        let str_ctor = |r: &Rigid| match r {
            Rigid::Lit(l) => matches!(l.view(), LiteralView::StrVal { .. }),
            Rigid::Ctor(_, _, _, ind) => ind == N_STRING.get(),
            _ => false,
        };
        if str_ctor(&rp) || str_ctor(&rt) {
            return Ok(Step::Unknown);
        }
        // - two applications: `isDefEqApp` unifies the heads first (a whole `isDefEq`, whose
        //   own `isDefEqProofIrrel` the walk records), which fails.
        if np > 0 && nt > 0 {
            return match def_eq(m, ctx, hp, ht)? {
                Step::Fail => Ok(Step::Fail),
                _ => Ok(Step::Unknown),
            };
        }
        return Ok(Step::Fail);
    }
    if np != nt {
        return Ok(Step::Unknown);
    }
    // `isDefEqApp` on equal rigid heads: `isDefEqArgs`, over the head's `FunInfo` (computed as the
    // unifier computes it, the same call); its first pass compares the explicit arguments in order
    // and assigns the unassigned metavariables among the implicit ones, postponing the rest.
    let finfo = slean_meta::fun_info::exports::get_fun_info_n_args(m, hp.clone(), Nat::small(np))?;
    use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfoApi as _};
    let pinfo: Vec<_> = finfo.param_info().iter().cloned().collect();
    let (ap, at) = (p.get_app_args(), t.get_app_args());
    for (i, info) in pinfo.iter().enumerate() {
        let (a1, a2) = (&ap[i], &at[i]);
        let unassigned = |ctx: &Ctx<'_>, a: &Expr| -> Option<bool> {
            // `isAbstractedUnassignedMVar` / `isEtaUnassignedMVar` on the pattern side: a bare
            // metavariable of the pattern answers by the walk's assignments; any other shape with
            // a metavariable is beyond the walk.
            if let Some(j) = pattern_var(ctx, a) {
                return Some(ctx.binds[j].is_none());
            }
            if a.has_expr_mvar() && matches!(a.view(), ExprView::Lam { .. } | ExprView::App { .. })
            {
                let mut h = a;
                while let ExprView::Lam { body, .. } = h.view() {
                    h = body;
                }
                if matches!(h.get_app_fn().view(), ExprView::Mvar { .. }) {
                    return None;
                }
            }
            Some(false)
        };
        let Some(u1) = unassigned(ctx, a1) else {
            return Ok(Step::Unknown);
        };
        if info.depends_on_higher_order_out_param() || info.higher_order_out_param() {
            continue;
        }
        if info.binder_info() == BinderInfo::Default {
            if info.is_prop() && !u1 {
                continue;
            }
            match def_eq(m, ctx, a1, a2)? {
                Step::Pass => {}
                other => return Ok(other),
            }
        } else if u1 {
            match def_eq(m, ctx, a1, a2)? {
                Step::Pass => {}
                other => return Ok(other),
            }
        }
    }
    // Every explicit argument unified: what follows (arguments past the `FunInfo`, the postponed
    // ones, the universe levels) is beyond the walk.
    Ok(Step::Unknown)
}

/// `isDefEqQuick p t` on two distinct local variables without values calls `isDefEqProofIrrel`.
fn quick_irrel(ctx: &mut Ctx<'_>, p: &Expr, t: &Expr) {
    if let (ExprView::Fvar { .. }, ExprView::Fvar { .. }) = (p.view(), t.view())
        && p != t
    {
        ctx.irrel.push((p.clone(), t.clone()));
    }
}

/// The assignment `?x := t` of the pattern's `i`th metavariable simulated: `checkAssignment`, and
/// `checkTypesAndAssign`'s `isDefEq (← inferType ?x) (← inferType t)`, modeled only when that
/// unification is syntactic or assigns a type metavariable (so mints no name).
fn assign(
    m: &mut MetaM<'_>,
    ctx: &mut Ctx<'_>,
    i: usize,
    t: &Expr,
) -> slean_meta::imports::MetaResult<Step> {
    // `inferType` of a binder telescopes (fresh names).
    if matches!(
        t.view(),
        ExprView::Lam { .. }
            | ExprView::ForallE { .. }
            | ExprView::LetE { .. }
            | ExprView::Mvar { .. }
    ) {
        return Ok(Step::Unknown);
    }
    // An instance-typed metavariable's assignment may synthesize an instance (v4.35+).
    if instance_typed(m, &ctx.xs[i]) {
        return Ok(Step::Unknown);
    }
    let Some(xty) = mvar_type(m, &ctx.xs[i]) else {
        return Ok(Step::Unknown);
    };
    let tty = m.infer_type(t.clone())?;
    let xty = strip_mdata(&xty).clone();
    if xty == tty {
        ctx.binds[i] = Some(t.clone());
        return Ok(Step::Pass);
    }
    // A type: `Sort ?u =?= Sort v` assigns a universe.
    if let (ExprView::Sort { u: xu }, ExprView::Sort { u: tu }) =
        (xty.view(), strip_mdata(&tty).view())
    {
        if !assign_level(ctx, xu, tu) {
            return Ok(Step::Unknown);
        }
        ctx.binds[i] = Some(t.clone());
        return Ok(Step::Pass);
    }
    let Some(j) = pattern_var(ctx, &xty) else {
        return Ok(Step::Unknown);
    };
    match ctx.binds[j].clone() {
        Some(a) => {
            if a != tty {
                return Ok(Step::Unknown);
            }
        }
        None => {
            // `?α := T`: its own type check `Sort ?u =?= inferType T` assigns a universe.
            if matches!(
                strip_mdata(&tty).view(),
                ExprView::Lam { .. }
                    | ExprView::ForallE { .. }
                    | ExprView::LetE { .. }
                    | ExprView::Mvar { .. }
            ) {
                return Ok(Step::Unknown);
            }
            let Some(aty) = mvar_type(m, &ctx.xs[j]) else {
                return Ok(Step::Unknown);
            };
            let ExprView::Sort { u: au } = strip_mdata(&aty).view() else {
                return Ok(Step::Unknown);
            };
            let au = au.clone();
            let ttty = m.infer_type(tty.clone())?;
            let ExprView::Sort { u: tu } = strip_mdata(&ttty).view() else {
                return Ok(Step::Unknown);
            };
            if !assign_level(ctx, &au, tu) {
                return Ok(Step::Unknown);
            }
            ctx.binds[j] = Some(tty.clone());
        }
    }
    ctx.binds[i] = Some(t.clone());
    Ok(Step::Pass)
}

/// `isLevelDefEq u v` where `u` is syntactically `v` or an unassigned universe metavariable.
fn assign_level(
    ctx: &mut Ctx<'_>,
    u: &lean_types::lean::level::Level,
    v: &lean_types::lean::level::Level,
) -> bool {
    use lean_types::lean::level::LevelView;
    if u == v {
        return true;
    }
    if let LevelView::Mvar { .. } = u.view() {
        if let Some((_, b)) = ctx.lbinds.iter().find(|(k, _)| k == u) {
            return b == v;
        }
        if v.has_mvar() {
            return false;
        }
        ctx.lbinds.push((u.clone(), v.clone()));
        return true;
    }
    false
}

/// Whether the metavariable `x` is instance-typed (`checkTypesAndAssign` may then synthesize).
fn instance_typed(m: &mut MetaM<'_>, x: &Expr) -> bool {
    let ExprView::Mvar { mvar_id } = x.view() else {
        return true;
    };
    slean_version::if_else_ge_4_35!({
        {
            use lean_types::lean::metavar_context::MetavarContextApi as _;
            m.mctx().instance_typed_m_vars().contains(mvar_id)
        }
    } else {
        {
            let _ = (m, mvar_id);
            false
        }
    })
}

/// The declared type of the metavariable `x`.
fn mvar_type(m: &mut MetaM<'_>, x: &Expr) -> Option<Expr> {
    let ExprView::Mvar { mvar_id } = x.view() else {
        return None;
    };
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let mctx = m.mctx();
    slean_data::vocab::metavar_context::find_decl_q(&mctx, mvar_id)
        .get()
        .map(|d| d.r#type().clone())
}

/// The heartbeats a skipped unification charges: under what Lean's `isDefEq` allocates for the
/// rigid mismatches it rejects (spec 001 FR5).
pub const REJECT_HEARTBEATS: u64 = 4;

/// `=shadow`: after the unifier ran on a rejected candidate from the state before the rejection,
/// a success, a different number of names minted than the rejection's, or a changed metavariable
/// context is a wrong rejection, logged (`SLEAN_LOG=simp-arena`).
#[allow(clippy::too_many_arguments)]
pub fn check_shadow(
    m: &mut crate::runtime::SimpM<'_>,
    thm: &lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem,
    lhs: &Expr,
    e: &Expr,
    unified: bool,
    rejection_minted: u64,
    before: &Snapshot,
    hb: u64,
) {
    use crate::runtime::*;
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheoremApi as _;
    let unifier_minted = minted_since(m.meta_m(), before);
    let minted = unifier_minted != rejection_minted;
    let mctx_changed = !m.meta_m().mctx().ptr_eq(before.meta.mctx());
    let spent = slean_leanobj::abi::heartbeats().saturating_sub(hb);
    STATS.with(|s| {
        let mut s = s.borrow_mut();
        s.min_heartbeats = Some(s.min_heartbeats.map_or(spent, |h| h.min(spent)));
        if unified || minted || mctx_changed {
            s.false_rejects += 1;
        }
    });
    if unified || minted || mctx_changed {
        let name = slean_init::core_data::init::data::to_string::name::name_to_string(
            crate::simp_theorems::origin_key(thm.origin()),
            false,
        );
        slean_config::logln!(
            "simp-arena",
            "false reject: theorem {} unified={unified} minted: unifier {unifier_minted}, rejection {rejection_minted} mctx_changed={mctx_changed} lhs={} e={}",
            name.as_str(),
            slean_leanobj::print::dbg_to_string(lhs).as_str(),
            slean_leanobj::print::dbg_to_string(e).as_str()
        );
    }
}

/// Counts for `SLEAN_LOG=simp-arena`: candidates tested, rejected, and rejected wrongly (shadow).
#[derive(Default)]
pub struct Stats {
    pub tested: u64,
    pub rejected: u64,
    pub false_rejects: u64,
    /// The fewest heartbeats a rejected unification spent (shadow).
    pub min_heartbeats: Option<u64>,
}

thread_local! {
    pub static STATS: std::cell::RefCell<Stats> = std::cell::RefCell::new(Stats::default());
}
