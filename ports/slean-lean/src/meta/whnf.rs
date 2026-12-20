//! Port of Lean v4.37.0's `src/Lean/Meta/WHNF.lean` (Copyright Microsoft Corporation, Apache 2.0)
//! on SAFETY.md's safe API: `whnf` (`@[export lean_whnf]`), `whnfCore`, `unfoldDefinition?`,
//! `reduceMatcher?`, recursor and quotient reduction, `getStuckMVar?`, smart unfolding, `Nat`
//! literal arithmetic and the `whnf` cache.

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
use crate::m;
use crate::meta::basic::{MetaM, MetaOps, TransparencyMode, expr_array};
use crate::meta::imports::{self as lean, MetaResult};
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, ConstructorVal, QuotVal, RecursorRule, RecursorVal,
};
use lean_types::lean::expr::LiteralView;
use lean_types::lean::meta::basic::{ExprConfigCacheKey, ProjReductionKind};
use slean_rt::containers::PersistentHashMapExt;

use crate::core::rt::trace::{default_trace_result, with_trace_node};

use crate::core::rt::views::*;

crate::static_name! {
    N_NAT_ZERO = "Nat.zero";
    N_NAT_SUCC = "Nat.succ";
    N_DITE = "dite";
    N_NAT_ADD = "Nat.add";
    N_NAT_SUB = "Nat.sub";
    N_NAT_MUL = "Nat.mul";
    N_NAT_DIV = "Nat.div";
    N_NAT_MOD = "Nat.mod";
    N_NAT_POW = "Nat.pow";
    N_NAT_GCD = "Nat.gcd";
    N_NAT_BEQ = "Nat.beq";
    N_NAT_BLE = "Nat.ble";
    N_NAT_LAND = "Nat.land";
    N_NAT_LOR = "Nat.lor";
    N_NAT_XOR = "Nat.xor";
    N_NAT_SHIFT_LEFT = "Nat.shiftLeft";
    N_NAT_SHIFT_RIGHT = "Nat.shiftRight";
    N_BOOL_TRUE = "Bool.true";
    N_BOOL_FALSE = "Bool.false";
    N_ACC_REC = "Acc.rec";
    N_WF_REC = "WellFounded.rec";
    N_SUNFOLD_MATCH = "sunfoldMatch";
    N_SUNFOLD_MATCH_ALT = "sunfoldMatchAlt";
    C_WHNF = "Meta.whnf";
    C_REDUCE_BIN_OP = "Meta.isDefEq.whnf.reduceBinOp";
}

const FLAG_REDUCIBLE_CLASS_FIELD: u16 = 0x010;

const FLAG_SMART_UNFOLDING: u16 = 0x080;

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

fn option_flags(m: &MetaM<'_>) -> u16 {
    lean_types::lean::core_m::ContextApi::option_flags(m.inner().ctx())
}

fn transparency(m: &MetaM<'_>) -> TransparencyMode {
    m.transparency()
}

fn with_transparency<R>(
    m: &mut MetaM<'_>,
    mode: TransparencyMode,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    m.with_transparency(mode, k)
}

/// `Expr` constructor tags.
const T_LAM: u8 = 6;

fn tag(e: &Expr) -> u8 {
    e.as_obj().tag().unwrap_or(u8::MAX)
}

fn is_lambda(e: &Expr) -> bool {
    tag(e) == T_LAM
}

/// `as.length == bs.length`, stopping at the shorter list.
fn same_len<A: Value, B: Value>(a: &List<A>, b: &List<B>) -> bool {
    let (mut i, mut j) = (a.iter(), b.iter());
    loop {
        match (i.next(), j.next()) {
            (None, None) => return true,
            (Some(_), Some(_)) => {}
            _ => return false,
        }
    }
}

fn const_name(e: &Expr) -> Option<&Name> {
    match e.view() {
        ExprView::Const { decl_name, .. } => Some(decl_name),
        _ => None,
    }
}

fn find(m: &MetaM<'_>, n: &Name) -> Option<ConstantInfo> {
    m.with_env_ref(|env| lean::environment_find_q(env, n))
}

/// `(← getEnv).find? n` lent to `f` (slean-env's lending lookup: the constant is not cloned, and
/// the same read is recorded). `f` reads fields only: no lookups, no `MetaM`.
fn find_with<R>(m: &MetaM<'_>, n: &Name, f: impl FnOnce(Option<&ConstantInfo>) -> R) -> R {
    m.with_env_ref(|env| crate::env::environment::find_info_with(env, n, false, f))
}

/// What whnf's recursor/definition step needs of an application's head constant: the
/// recursor's or quotient's value (cloned only for those), else the kind.
enum HeadConst {
    Missing,
    Rec(RecursorVal),
    Quot(QuotVal),
    Defn,
    Axiom,
    Other,
}

fn head_const(m: &MetaM<'_>, n: &Name) -> HeadConst {
    find_with(m, n, |ci| match ci.map(|c| c.view()) {
        None => HeadConst::Missing,
        Some(ConstantInfoView::RecInfo { val }) => HeadConst::Rec(val.clone()),
        Some(ConstantInfoView::QuotInfo { val }) => HeadConst::Quot(val.clone()),
        Some(ConstantInfoView::DefnInfo { .. }) => HeadConst::Defn,
        Some(ConstantInfoView::AxiomInfo { .. }) => HeadConst::Axiom,
        Some(_) => HeadConst::Other,
    })
}

fn cval(c: &ConstantInfo) -> &lean_types::lean::declaration::ConstantVal {
    match c.view() {
        ConstantInfoView::AxiomInfo { val } => val.to_constant_val(),
        ConstantInfoView::DefnInfo { val } => val.to_constant_val(),
        ConstantInfoView::ThmInfo { val } => val.to_constant_val(),
        ConstantInfoView::OpaqueInfo { val } => val.to_constant_val(),
        ConstantInfoView::QuotInfo { val } => val.to_constant_val(),
        ConstantInfoView::InductInfo { val } => val.to_constant_val(),
        ConstantInfoView::CtorInfo { val } => val.to_constant_val(),
        ConstantInfoView::RecInfo { val } => val.to_constant_val(),
    }
}

fn level_params_match(c: &ConstantInfo, us: &List<Level>) -> bool {
    same_len(cval(c).level_params(), us)
}

fn const_info_name(c: &ConstantInfo) -> Name {
    cval(c).name().clone()
}

fn has_value(c: &ConstantInfo) -> bool {
    matches!(
        c.view(),
        ConstantInfoView::DefnInfo { .. } | ConstantInfoView::ThmInfo { .. }
    )
}

fn is_axiom(c: &ConstantInfo) -> bool {
    matches!(c.view(), ConstantInfoView::AxiomInfo { .. })
}

/// `recordUnfold n`: a `modifyDiag`, so nothing unless diagnostics are enabled (checked here
/// first: the name gets a new reference only for the compiled call).
fn record_unfold(m: &mut MetaM<'_>, n: &Name) -> MetaResult<()> {
    use crate::core::rt::core_m::CoreOps;
    if !m.inner().is_diagnostics_enabled() {
        return Ok(());
    }
    crate::meta::basic_state::exports::record_unfold(m, n.clone()).map(drop)
}

/// `recordUnfoldAxiom n`: a `modifyDiag`, so nothing unless diagnostics are enabled (checked here
/// first: the compiled call takes the handle's contexts owned).
fn record_unfold_axiom(m: &mut MetaM<'_>, n: Name) -> MetaResult<()> {
    use crate::core::rt::core_m::CoreOps;
    if !m.inner().is_diagnostics_enabled() {
        return Ok(());
    }
    crate::meta::basic_state::exports::record_unfold_axiom(m, n).map(drop)
}

fn get_app_rev_args(e: &Expr) -> LArray<Expr> {
    let mut args = e.get_app_args();
    args.reverse();
    LArray::from_vec(args)
}

fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn instantiate_value_level_params(
    m: &mut MetaM<'_>,
    c: &ConstantInfo,
    us: List<Level>,
) -> MetaResult<Expr> {
    // slean-env's port, called directly (its C entry stays pending while compiled callers remain).
    crate::env::core_m_ops::instantiate_value_level_params(m.inner_mut(), c, us, false)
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
                LiteralView::StrVal { .. } => {
                    // Lean v4.38: `mkApp2 (mkConst ``String.ofByteArray) (.proj ``String 0 e) (.proj ``String 1 e)`
                    if !m.config_ref().string_lit_to_ctor() {
                        return crate::meta::basic_misc::throw_string_lit_to_ctor();
                    }
                    let str_n = Name::str(Name::anonymous(), LString::new("String"));
                    let of_ba = Expr::r#const(
                        Name::str(str_n.clone(), LString::new("ofByteArray")),
                        List::nil(),
                    );
                    let p0 = Expr::proj(str_n.clone(), Nat::small(0), e.clone());
                    let p1 = Expr::proj(str_n, Nat::small(1), e);
                    return Ok(Expr::app(Expr::app(of_ba, p0), p1));
                }
                LiteralView::ByteArrayVal { .. } => {
                    // Lean v4.38: `mkApp (mkConst ``ByteArray.mk) (.proj ``ByteArray 0 e)`
                    if !m.config_ref().string_lit_to_ctor() {
                        return crate::meta::basic_misc::throw_string_lit_to_ctor();
                    }
                    let ba_n = Name::str(Name::anonymous(), LString::new("ByteArray"));
                    let ba_mk =
                        Expr::r#const(Name::str(ba_n.clone(), LString::new("mk")), List::nil());
                    let p0 = Expr::proj(ba_n, Nat::small(0), e);
                    return Ok(Expr::app(ba_mk, p0));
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

static N_SUNFOLD_MATCH_INPUTS: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("sunfoldMatchInputs")));

fn smart_unfolding_match_inputs_q(d: &lean_types::lean::data::kv_map::KVMap) -> Option<Nat> {
    use lean_types::ProdApi as _;
    use lean_types::containers::ListView;
    use lean_types::lean::data::kv_map::{DataValueView, KVMapApi as _};
    match d.entries().view() {
        ListView::Cons { head, tail } if matches!(tail.view(), ListView::Nil) => {
            let k = head.fst();
            let v = head.snd();
            if k == N_SUNFOLD_MATCH.get() && matches!(v.view(), DataValueView::OfBool { v: true }) {
                Some(Nat::small(0))
            } else if k == N_SUNFOLD_MATCH_INPUTS.get() {
                if let DataValueView::OfNat { v } = v.view() {
                    Some(v.clone())
                } else {
                    None
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

fn mark_smart_unfolding_match_imp(e: Expr, inputs: Nat) -> Expr {
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi as _, KVMap, KVMapApi as _};
    if inputs.is_zero() {
        crate::data::vocab::expr3::mk_annotation(N_SUNFOLD_MATCH.get().clone(), e)
    } else {
        let entry = lean_types::Prod::new(
            N_SUNFOLD_MATCH_INPUTS.get().clone(),
            DataValue::of_nat(inputs),
        );
        let md = KVMap::mk(List::cons(entry, List::nil()));
        Expr::mdata(md, e)
    }
}

fn smart_unfolding_match_q(e: &Expr) -> Option<Expr> {
    if let ExprView::Mdata { data_0: data, expr } = e.view() {
        if smart_unfolding_match_inputs_q(data).is_some() {
            return Some(expr.clone());
        }
    }
    None
}

fn smart_unfolding_match_alt_q(e: &Expr) -> Option<Expr> {
    crate::data::vocab::expr3::annotation_q(N_SUNFOLD_MATCH_ALT.get(), e)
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
        let header = env_header(env);
        let slot = ((n.as_obj().addr() >> 4) as usize) & (AUX_DEF_SLOTS - 1);
        let known = AUX_DEF.with(|c| {
            let mut c = c.borrow_mut();
            if c.header.as_ref().map(|h| h.addr()) != Some(header.addr()) {
                c.header = Some(header.clone());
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
    slots: Vec<Option<(Name, bool)>>,
}

impl Default for AuxDefMemo {
    fn default() -> Self {
        AuxDefMemo {
            header: None,
            slots: vec![None; AUX_DEF_SLOTS],
        }
    }
}

const AUX_DEF: crate::session::Field<std::cell::RefCell<AuxDefMemo>> =
    crate::session::Field(|s| &s.whnf.aux_def);

/// The environment's header (the imports it was built from), as an object.
fn env_header(env: &lean_types::lean::environment::LeanEnvironment) -> lean_obj::Obj {
    use lean_types::lean::environment::{
        KernelEnvironmentApi as _, LeanEnvironmentApi as _, VisibilityMapApi as _,
    };
    env.base().private().header().as_obj().clone()
}

/// `getConstInfo? declName ignoreTransparency`.
fn get_const_info_q(m: &mut MetaM<'_>, n: &Name, ignore: bool) -> MetaResult<Option<ConstantInfo>> {
    if ignore {
        Ok(find(m, n))
    } else {
        crate::meta::get_unfoldable_const::get_unfoldable_const_q(m, n)
    }
}

/// `getConstInfoNoEx? declName ignoreTransparency`.
fn get_const_info_no_ex_q(
    m: &mut MetaM<'_>,
    n: &Name,
    ignore: bool,
) -> MetaResult<Option<ConstantInfo>> {
    if ignore {
        Ok(find(m, n))
    } else {
        crate::meta::get_unfoldable_const::get_unfoldable_const_no_ex_q(m, n)
    }
}

// ---------------------------------------------------------------------------------------------
// Recursors.

/// `getFirstCtor d`.
fn get_first_ctor(m: &MetaM<'_>, d: &Name) -> Option<Name> {
    find_with(m, d, |ci| match ci?.view() {
        ConstantInfoView::InductInfo { val } => val.ctors().iter().next().cloned(),
        _ => None,
    })
}

/// `mkNullaryCtor type nparams`.
fn mk_nullary_ctor(m: &MetaM<'_>, ty: &Expr, nparams: usize) -> Option<Expr> {
    let ExprView::Const { decl_name, us } = ty.get_app_fn().view() else {
        return None;
    };
    let ctor = get_first_ctor(m, decl_name)?;
    let args = ty.get_app_args();
    let n = nparams.min(args.len());
    Some(mk_app_n(Expr::r#const(ctor, us.clone()), &args[..n]))
}

/// `getRecRuleFor recVal major`.
fn get_rec_rule_for(rec_val: &RecursorVal, major: &Expr) -> Option<RecursorRule> {
    let f = const_name(major.get_app_fn())?;
    rec_val.rules().iter().find(|r| r.ctor() == f).cloned()
}

fn nat_usize(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `recVal.getMajorIdx`.
fn get_major_idx(rec_val: &RecursorVal) -> usize {
    nat_usize(rec_val.num_params())
        + nat_usize(rec_val.num_motives())
        + nat_usize(rec_val.num_minors())
        + nat_usize(rec_val.num_indices())
}

/// `recVal.getMajorInduct`.
fn get_major_induct(rec_val: &RecursorVal) -> Name {
    let mut t = rec_val.to_constant_val().r#type().clone();
    for _ in 0..get_major_idx(rec_val) {
        let b = match t.view() {
            ExprView::ForallE { body, .. } => body.clone(),
            _ => panic!("getMajorInduct: binding expected"),
        };
        t = b;
    }
    match t.view() {
        ExprView::ForallE { binder_type, .. } => const_name(binder_type.get_app_fn())
            .cloned()
            .expect("getMajorInduct: constant expected"),
        _ => panic!("getMajorInduct: binding expected"),
    }
}

/// `toCtorWhenK recVal major`.
fn to_ctor_when_k(m: &mut MetaM<'_>, rec_val: &RecursorVal, major: Expr) -> MetaResult<Expr> {
    {
        let major_type = m.infer_type(major.clone())?;
        let major_type = m.whnf(major_type)?;
        let major_type = m.instantiate_mvars(major_type);
        let induct = get_major_induct(rec_val);
        if const_name(major_type.get_app_fn()) != Some(&induct) {
            return Ok(major);
        }
        let num_params = nat_usize(rec_val.num_params());
        if major_type.has_expr_mvar() {
            let args = major_type.get_app_args();
            if args.iter().skip(num_params).any(|a| a.has_expr_mvar()) {
                return Ok(major);
            }
        }
        let Some(new_ctor_app) = mk_nullary_ctor(m, &major_type, num_params) else {
            return Ok(major);
        };
        let new_type = m.infer_type(new_ctor_app.clone())?;
        let ok = lean::with_at_least_transparency(m, TransparencyMode::Default, |m| {
            m.with_new_mctx_depth(false, |m| m.is_def_eq(major_type.clone(), new_type.clone()))
        })?;
        Ok(if ok { new_ctor_app } else { major })
    }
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

/// `toCtorWhenStructure recVal major`: `major` eta-expanded into its structure's constructor,
/// for a large-eliminating recursor of a non-recursive structure (no eta for a non-singleton
/// proposition, as in the kernel: a recursor whose block's first type has as many universes as
/// the recursor does not eliminate into large types).
fn to_ctor_when_structure(
    m: &mut MetaM<'_>,
    ind_val: &lean_types::lean::declaration::InductiveVal,
    major: Expr,
) -> MetaResult<Expr> {
    use lean_types::lean::declaration::{ConstantValApi as _, InductiveValApi as _};
    if !ind_val.has_eta() {
        return Ok(major);
    }
    let induct_name = ind_val.to_constant_val().name();
    if !crate::meta::meta_basic::exports::use_eta_struct(m, induct_name)? {
        return Ok(major);
    }
    if crate::meta::dec_level::exports::is_constructor_app_q(m, major.clone())?
        .get()
        .is_some()
    {
        return Ok(major);
    }
    let major_type = m.infer_type(major.clone())?;
    let major_type = m.whnf(major_type)?;
    let major_type = m.instantiate_mvars(major_type);
    if const_name(major_type.get_app_fn()) != Some(induct_name) {
        return Ok(major);
    }
    let ExprView::Const { decl_name: d, us } = major_type.get_app_fn().view() else {
        return Ok(major);
    };
    let (d, us) = (d.clone(), us.clone());
    let Some(ctor_name) = get_first_ctor(m, &d) else {
        return Ok(major);
    };
    let ctor_info = crate::meta_match::constructions::get_const_info_ctor(m, &ctor_name)?;
    let args = major_type.get_app_args();
    let np = nat_usize(ctor_info.num_params()).min(args.len());
    let params = &args[..np];
    let mut result = mk_app_n(Expr::r#const(ctor_name, us.clone()), params);
    for i in 0..nat_usize(ctor_info.num_fields()) {
        result = Expr::app(result, mk_proj_fn(m, &ctor_info, &us, params, i, &major));
    }
    Ok(result)
}

/// `isWFRec declName`.
fn is_wf_rec(n: &Name) -> bool {
    n == N_ACC_REC.get() || n == N_WF_REC.get()
}

/// `isMajorProof recVal recLvls major`: whether a recursor's major premise is a proof. Where
/// `isProofQuick` cannot tell, the major's sort is read from the recursor: a type without large
/// elimination (as many universes as the recursor) has only proofs, else the type former's type at
/// the recursor's levels (`recLvls.tail!`) is asked whether it forms propositions.
fn is_major_proof(
    m: &mut MetaM<'_>,
    rec_val: &RecursorVal,
    ind_val: &lean_types::lean::declaration::InductiveVal,
    rec_lvls: &List<Level>,
    major: &Expr,
) -> MetaResult<bool> {
    use crate::meta::infer_type::LBool;
    match crate::meta::infer_type::is_proof_quick(m, major)? {
        LBool::True => Ok(true),
        LBool::False => Ok(false),
        LBool::Undef => {
            if ind_val.is_impredicative() {
                return Ok(true);
            }
            let head_name = match rec_val.all().view() {
                lean_types::containers::ListView::Cons { head, .. } => head.clone(),
                lean_types::containers::ListView::Nil => get_major_induct(rec_val).clone(),
            };
            let ind_info = crate::meta::imports::get_const_val_ref(m, &head_name)?;
            if ind_info.level_params().iter().count() == rec_lvls.iter().count() {
                return Ok(true);
            }
            // `recLvls.tail!`
            let lvls = match rec_lvls.view() {
                lean_types::containers::ListView::Cons { tail, .. } => tail.clone(),
                lean_types::containers::ListView::Nil => {
                    lean_types::externs::init::prelude::panic_core(
                        &lean_types::init::prelude::Inhabited::mk(List::nil()),
                        LString::new(
                            "PANIC at List.tail! Init.Data.List.BasicAux:99:13: empty list",
                        ),
                    )
                }
            };
            let ty = crate::meta::imports::instantiate_type_level_params(m, ind_info, lvls)?;
            crate::meta::infer_type::is_prop_former_type(m, &ty)
        }
    }
}

/// `reduceRec recVal recLvls recArgs failK successK`: the reduct, or `none` for `failK`.
pub(crate) fn reduce_rec(
    m: &mut MetaM<'_>,
    rec_val: &RecursorVal,
    rec_lvls: &List<Level>,
    rec_args: &[Expr],
) -> MetaResult<Option<Expr>> {
    if matches!(
        rec_val.rules().view(),
        lean_types::containers::ListView::Nil
    ) {
        return Ok(None);
    }
    let induct_name = get_major_induct(rec_val);
    let ind_val = match crate::env::environment::find_q(m.env(), induct_name, false).get() {
        Some(cinfo) => match cinfo.view() {
            lean_types::lean::declaration::ConstantInfoView::InductInfo { val } => val.clone(),
            _ => return Ok(None),
        },
        None => return Ok(None),
    };
    if !ind_val.has_large_elim() {
        return Ok(None);
    }
    let major_idx = get_major_idx(rec_val);
    if major_idx >= rec_args.len() {
        return Ok(None);
    }
    let major = rec_args[major_idx].clone();
    // A proof major premise is left as it is (its value cannot select a rule).
    let mut major = if !is_major_proof(m, rec_val, &ind_val, rec_lvls, &major)? {
        whnf_imp(m, major)?
    } else {
        major
    };
    if rec_val.k() {
        major = to_ctor_when_k(m, rec_val, major)?;
    }
    major = to_ctor_if_lit(m, major)?;
    major = crate::meta::whnf::exports::cleanup_nat_offset_major(m, major)?;
    major = to_ctor_when_structure(m, &ind_val, major)?;
    let Some(rule) = get_rec_rule_for(rec_val, &major) else {
        return Ok(None);
    };
    let major_args = major.get_app_args();
    let lps = rec_val.to_constant_val().level_params();
    let nfields = nat_usize(rule.nfields());
    if !same_len(rec_lvls, lps) || nfields > major_args.len() {
        return Ok(None);
    }
    let n = nat_usize(rec_val.num_params())
        + nat_usize(rec_val.num_motives())
        + nat_usize(rec_val.num_minors());
    let mut rhs_args: Vec<Expr> = rec_args[..n.min(rec_args.len())].to_vec();
    let nparams = major_args.len() - nfields;
    rhs_args.extend_from_slice(&major_args[nparams..]);
    let mut rhs = rule.rhs().clone();
    for _ in 0..rhs_args.len() {
        if let ExprView::Lam { body, .. } = rhs.view() {
            rhs = body.clone();
        } else {
            break;
        }
    }
    rhs = lean::expr_instantiate_level_params(&rhs, lps, rec_lvls);
    rhs = slean_leanobj::instantiate::instantiate_rev(&rhs, &LArray::from_vec(rhs_args));
    let rhs = lean::mk_app_range(rhs, major_idx + 1, rec_args.len(), rec_args);
    Ok(Some(rhs))
}

/// `reduceQuotRec recVal recArgs failK successK`.
fn reduce_quot_rec(
    m: &mut MetaM<'_>,
    rec_val: &QuotVal,
    rec_args: &[Expr],
) -> MetaResult<Option<Expr>> {
    use lean_types::lean::declaration::QuotKind;
    let (major_pos, arg_pos) = match rec_val.kind() {
        QuotKind::Lift => (5, 3),
        QuotKind::Ind => (4, 3),
        _ => return Ok(None),
    };
    if major_pos >= rec_args.len() {
        return Ok(None);
    }
    let major = whnf_imp(m, rec_args[major_pos].clone())?;
    let ExprView::App {
        r#fn: f1,
        arg: major_arg,
    } = major.view()
    else {
        return Ok(None);
    };
    let ExprView::App { r#fn: f2, .. } = f1.view() else {
        return Ok(None);
    };
    let ExprView::App { r#fn: f3, .. } = f2.view() else {
        return Ok(None);
    };
    let ExprView::Const {
        decl_name: major_fn,
        ..
    } = f3.view()
    else {
        return Ok(None);
    };
    let is_quot_mk = find_with(
        m,
        major_fn,
        |ci| matches!(ci.map(|c| c.view()), Some(ConstantInfoView::QuotInfo { val }) if val.kind() == QuotKind::Ctor),
    );
    if !is_quot_mk {
        return Ok(None);
    }
    let f = rec_args
        .get(arg_pos)
        .cloned()
        .unwrap_or_else(|| panic!("index out of bounds"));
    let r = Expr::app(f, major_arg.clone());
    Ok(Some(lean::mk_app_range(
        r,
        major_pos + 1,
        rec_args.len(),
        rec_args,
    )))
}

// ---------------------------------------------------------------------------------------------
// Stuck terms.

fn is_rec_stuck_q(
    m: &mut MetaM<'_>,
    rec_val: &RecursorVal,
    rec_args: &[Expr],
) -> MetaResult<Option<MVarId>> {
    if rec_val.k() {
        return Ok(None);
    }
    let major_idx = get_major_idx(rec_val);
    if major_idx < rec_args.len() {
        let major = whnf_imp(m, rec_args[major_idx].clone())?;
        get_stuck_mvar_q(m, &major)
    } else {
        Ok(None)
    }
}

fn is_quot_rec_stuck_q(
    m: &mut MetaM<'_>,
    rec_val: &QuotVal,
    rec_args: &[Expr],
) -> MetaResult<Option<MVarId>> {
    use lean_types::lean::declaration::QuotKind;
    let major_pos = match rec_val.kind() {
        QuotKind::Lift => 5,
        QuotKind::Ind => 4,
        _ => return Ok(None),
    };
    if major_pos < rec_args.len() {
        let major = whnf_imp(m, rec_args[major_pos].clone())?;
        get_stuck_mvar_q(m, &major)
    } else {
        Ok(None)
    }
}

/// `getStuckMVar? e`: the metavariable blocking the reduction of `e`.
pub fn get_stuck_mvar_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<MVarId>> {
    match e.view() {
        ExprView::Mdata { expr, .. } => get_stuck_mvar_q(m, expr),
        ExprView::Proj { r#struct, .. } => {
            let s = whnf_imp(m, r#struct.clone())?;
            get_stuck_mvar_q(m, &s)
        }
        ExprView::Mvar { .. } => {
            let e = m.instantiate_mvars(e.clone());
            match e.view() {
                ExprView::Mvar { mvar_id } => Ok(Some(mvar_id.clone())),
                _ => get_stuck_mvar_q(m, &e),
            }
        }
        ExprView::App { .. } => {
            let f = e.get_app_fn();
            match f.view() {
                ExprView::Mvar { .. } => {
                    let e = m.instantiate_mvars(e.clone());
                    match e.get_app_fn().view() {
                        ExprView::Mvar { mvar_id } => Ok(Some(mvar_id.clone())),
                        _ => get_stuck_mvar_q(m, &e),
                    }
                }
                ExprView::Const {
                    decl_name: f_name, ..
                } => match head_const(m, f_name) {
                    HeadConst::Rec(val) => is_rec_stuck_q(m, &val, &e.get_app_args()),
                    HeadConst::Quot(val) => is_quot_rec_stuck_q(m, &val, &e.get_app_args()),
                    _ => {
                        if !e.has_expr_mvar() {
                            return Ok(None);
                        }
                        let args = e.get_app_args();
                        let env = m.env();
                        if let Some(proj_info) = crate::core::proj_fns::get_projection_fn_info_q(
                            env.clone(),
                            f_name.clone(),
                        )
                        .get()
                        {
                            if !proj_info.from_class() {
                                return Ok(None);
                            }
                            if let Some(major) = args.get(nat_usize(proj_info.num_params())) {
                                let major = whnf_imp(m, major.clone())?;
                                if let Some(id) = get_stuck_mvar_q(m, &major)? {
                                    return Ok(Some(id));
                                }
                            }
                            let info = crate::meta::fun_info::exports::get_fun_info(
                                m,
                                f.clone(),
                                lean_types::Option::none(),
                            )?;
                            for (pinfo, arg) in info.param_info().iter().zip(args.iter()) {
                                if pinfo.binder_info() == BinderInfo::Default {
                                    if let Some(id) = get_stuck_mvar_q(m, arg)? {
                                        return Ok(Some(id));
                                    }
                                }
                            }
                            Ok(None)
                        } else if let Some(aux) =
                            crate::core::proj_fns::get_aux_parent_projection_info_q(
                                env,
                                f_name.clone(),
                            )
                            .get()
                        {
                            if !aux.from_class() {
                                return Ok(None);
                            }
                            if let Some(major) = args.get(nat_usize(aux.num_params())) {
                                let major = whnf_imp(m, major.clone())?;
                                if let Some(id) = get_stuck_mvar_q(m, &major)? {
                                    return Ok(Some(id));
                                }
                            }
                            Ok(None)
                        } else {
                            Ok(None)
                        }
                    }
                },
                ExprView::Proj { r#struct, .. } => {
                    let s = whnf_imp(m, r#struct.clone())?;
                    get_stuck_mvar_q(m, &s)
                }
                _ => Ok(None),
            }
        }
        _ => Ok(None),
    }
}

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

/// `deltaBetaDefinition c lvls revArgs failK successK preserveMData`: `none` for `failK`.
fn delta_beta_definition(
    m: &mut MetaM<'_>,
    c: &ConstantInfo,
    lvls: &List<Level>,
    rev_args: &LArray<Expr>,
    preserve_mdata: bool,
) -> MetaResult<Option<Expr>> {
    if !level_params_match(c, lvls) {
        return Ok(None);
    }
    let val = instantiate_value_level_params(m, c, lvls.clone())?;
    Ok(Some(crate::data::vocab::expr2::beta_rev(
        val,
        rev_args,
        false,
        preserve_mdata,
    )))
}

// ---------------------------------------------------------------------------------------------
// Matchers.

/// `ReduceMatcherResult`.
pub enum ReduceMatcherResult {
    Reduced(Expr),
    Stuck(Expr),
    NotMatcher,
    PartialApp,
}

/// `whnfMatcher e`.
fn whnf_matcher(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    if matches!(
        transparency(m),
        TransparencyMode::Reducible | TransparencyMode::Instances | TransparencyMode::Implicit
    ) {
        let kc = lean::config_with_key_with_can_unfold_at_matcher_pred(m.context().keyed_config());
        let ctx = crate::core::rt::core_m::copy_of(m.context())
            .with_custom_can_unfold_predicate_q(lean_types::Option::none())
            .with_keyed_config(kc);
        m.with_meta_ctx(&ctx, |m| m.whnf(e))
    } else {
        m.whnf(e)
    }
}

/// `reduceMatcher? e`.
pub fn reduce_matcher_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<ReduceMatcherResult> {
    let e = crate::meta::infer_type::consume_mdata(e);
    // The head read in place: most heads are not matchers.
    let mut head = e;
    while let ExprView::App { r#fn, .. } = head.view() {
        head = r#fn;
    }
    let ExprView::Const {
        decl_name,
        us: decl_levels,
    } = head.view()
    else {
        return Ok(ReduceMatcherResult::NotMatcher);
    };
    if !lean::may_be_matcher_name(decl_name) {
        return Ok(ReduceMatcherResult::NotMatcher);
    }
    let Some(info) = m.with_env_ref(|env| lean::get_matcher_info_q(env, decl_name)) else {
        return Ok(ReduceMatcherResult::NotMatcher);
    };
    let args = e.get_app_args();
    let num_params = nat_usize(info.num_params());
    let num_discrs = nat_usize(info.num_discrs());
    let num_alts = crate::meta_match::match_::matcher_info::exports::num_alts(&info)
        .to_small()
        .unwrap_or(usize::MAX);
    let prefix_sz = num_params + 1 + num_discrs;
    if args.len() < prefix_sz + num_alts {
        return Ok(ReduceMatcherResult::PartialApp);
    }
    let Some(const_info) = find(m, decl_name) else {
        return lean::throw_unknown_constant::<Obj>(m, decl_name.clone())
            .map(|_| ReduceMatcherResult::NotMatcher);
    };
    let mut f = instantiate_value_level_params(m, &const_info, decl_levels.clone())?;
    if matches!(
        transparency(m),
        TransparencyMode::Reducible | TransparencyMode::Instances | TransparencyMode::Implicit
    ) {
        f = crate::meta::whnf::exports::unfold_nested_d_ite(m.inner_mut(), f)?;
    }
    let aux_app = mk_app_n(f, &args[..prefix_sz]);
    let aux_app_type = m.infer_type(aux_app.clone())?;
    let mut out = ReduceMatcherResult::NotMatcher;
    m.forall_telescope_reducing_aux(aux_app_type, Some(num_alts), false, false, |m, hs, _| {
        let aux_app = whnf_matcher(m, mk_app_n(aux_app, hs))?;
        let aux_app_fn = aux_app.get_app_fn();
        for (j, h) in hs.iter().enumerate() {
            if aux_app_fn == h {
                let i = prefix_sz + j;
                let result = mk_app_n(args[i].clone(), &aux_app.get_app_args());
                if args.len() == prefix_sz + num_alts {
                    out =
                        ReduceMatcherResult::Reduced(crate::data::vocab::expr2::head_beta(result));
                } else {
                    let result = mk_app_n(result, &args[prefix_sz + num_alts..]);
                    // Lean v4.38: preserve MData markers when reducing over-applied matchers.
                    let f = result.get_app_fn().clone();
                    let r_args = result.get_app_args();
                    let mut num_lams = 0usize;
                    let mut cur = f.clone();
                    while let ExprView::Lam { body, .. } = cur.view() {
                        num_lams += 1;
                        cur = body.clone();
                    }
                    let num_consumed = num_lams.min(r_args.len());
                    let body = crate::data::vocab::expr2::beta(
                        f,
                        LArray::from_vec(r_args[..num_consumed].to_vec()),
                    );
                    out = ReduceMatcherResult::Reduced(mk_app_n(body, &r_args[num_consumed..]));
                }
                return Ok(());
            }
        }
        out = ReduceMatcherResult::Stuck(aux_app);
        Ok(())
    })?;
    Ok(out)
}

// ---------------------------------------------------------------------------------------------
// Projections.

/// `Lean.Expr.byteArrayLitData` (`Array.mk [UInt8.ofNat b₁, …]`): field 0 of a byte array literal.
#[lean_obj::lean_export("Lean.Expr.byteArrayLitData", boxed)]
pub fn byte_array_lit_data(v: &lean_types::ByteArray) -> Expr {
    let u8_ty = Expr::r#const(
        Name::str(Name::anonymous(), LString::new("UInt8")),
        List::nil(),
    );
    let u8_of_nat = Expr::r#const(
        Name::str(
            Name::str(Name::anonymous(), LString::new("UInt8")),
            LString::new("ofNat"),
        ),
        List::nil(),
    );
    let us0 = List::cons(Level::zero(), List::nil());
    let nil = Expr::app(
        Expr::r#const(
            Name::str(
                Name::str(Name::anonymous(), LString::new("List")),
                LString::new("nil"),
            ),
            us0.clone(),
        ),
        u8_ty.clone(),
    );
    let cons = Expr::app(
        Expr::r#const(
            Name::str(
                Name::str(Name::anonymous(), LString::new("List")),
                LString::new("cons"),
            ),
            us0.clone(),
        ),
        u8_ty.clone(),
    );
    let bytes = lean_obj::LByteArray::cast_ref(v.as_obj()).as_slice();
    let list = bytes.iter().rev().fold(nil, |acc, &b| {
        let elem = Expr::app(
            u8_of_nat.clone(),
            crate::data::vocab::expr::mk_raw_nat_lit(Nat::small(b as usize)),
        );
        Expr::app(Expr::app(cons.clone(), elem), acc)
    });
    Expr::app(
        Expr::app(
            Expr::r#const(
                Name::str(
                    Name::str(Name::anonymous(), LString::new("Array")),
                    LString::new("mk"),
                ),
                us0,
            ),
            u8_ty,
        ),
        list,
    )
}

/// `projectCore? e i`.
pub fn project_core_q(m: &mut MetaM<'_>, e: Expr, i: usize) -> MetaResult<Option<Expr>> {
    // Lean v4.38: as in the kernel, only the first field of a string or byte array literal reduces.
    if let ExprView::Lit { a0 } = e.view() {
        match a0.view() {
            LiteralView::StrVal { val } => {
                if !m.config_ref().string_lit_to_ctor() {
                    return crate::meta::basic_misc::throw_string_lit_to_ctor();
                }
                if i == 0 {
                    let ba = lean_types::ByteArray::from_obj(
                        lean_obj::LByteArray::from_slice(val.as_bytes()).into_obj(),
                    );
                    return Ok(Some(Expr::lit(Literal::byte_array_val(ba))));
                } else {
                    return Ok(None);
                }
            }
            LiteralView::ByteArrayVal { val } => {
                if !m.config_ref().string_lit_to_ctor() {
                    return crate::meta::basic_misc::throw_string_lit_to_ctor();
                }
                if i == 0 {
                    return Ok(Some(byte_array_lit_data(val)));
                } else {
                    return Ok(None);
                }
            }
            LiteralView::NatVal { .. } => {}
        }
    }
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

/// `project? e i`.
pub fn project_q(m: &mut MetaM<'_>, e: Expr, i: usize) -> MetaResult<Option<Expr>> {
    let e = whnf_imp(m, e)?;
    project_core_q(m, e, i)
}

/// `reduceProj? e`.
pub fn reduce_proj_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    match e.view() {
        ExprView::Proj { idx, r#struct, .. } => project_q(m, r#struct.clone(), nat_usize(idx)),
        _ => Ok(None),
    }
}

/// `whnfDelayedAssigned? f' e`.
fn whnf_delayed_assigned_q(m: &mut MetaM<'_>, f2: &Expr, e: &Expr) -> MetaResult<Option<Expr>> {
    let ExprView::Mvar { mvar_id } = f2.view() else {
        return Ok(None);
    };
    let Some(d) = m.with_mctx_ref(|mctx| {
        crate::meta::meta_basic::mctx_delayed_assignment(mctx, mvar_id).cloned()
    }) else {
        return Ok(None);
    };
    let fvars = d.fvars().clone();
    let args = e.get_app_args();
    if fvars.len() > args.len() {
        return Ok(None);
    }
    let new_val = m.instantiate_mvars(Expr::mvar(d.mvar_id_pending().clone()));
    if new_val.has_expr_mvar() {
        return Ok(None);
    }
    let new_val = slean_leanobj::abstract_::abstract_(&new_val, &fvars);
    let result =
        lean::expr_instantiate_rev_range(&new_val, 0, fvars.len(), &LArray::from_vec(args.clone()));
    Ok(Some(lean::mk_app_range(
        result,
        fvars.len(),
        args.len(),
        &args,
    )))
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

/// `consumeUnusedLet e consumeNondep`.
pub fn consume_unused_let(e: &Expr, consume_nondep: bool) -> Expr {
    consume_unused_let_ref(e, consume_nondep).clone()
}

/// [`consume_unused_let`] borrowed: the body reached, a reference into `e`.
pub fn consume_unused_let_ref(e: &Expr, consume_nondep: bool) -> &Expr {
    let mut e = e;
    while let ExprView::LetE { body, nondep, .. } = e.view() {
        if body.loose_bvar_range() > 0 || (nondep && !consume_nondep) {
            break;
        }
        e = body;
    }
    e
}

// ---------------------------------------------------------------------------------------------
// `whnfCore`.

/// `whnfCore e`.
pub fn whnf_core(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    crate::meta::whnf_shadow::whnf_core(m, e, whnf_core_entry)
}

fn whnf_core_entry(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    whnf_core_go(m, e)
}

fn whnf_core_go(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    whnf_easy_cases(m, e, &mut |m, e| whnf_core_hard(m, e))
}

fn whnf_core_hard(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    trace(m, C_WHNF.get(), |_| m!(e.clone()))?;
    match e.view() {
        ExprView::Const { .. } => Ok(e),
        ExprView::LetE {
            value,
            body,
            nondep,
            ..
        } => {
            let cfg = m.config_ref();
            if cfg.zeta() && (!nondep || cfg.zeta_have()) {
                let e2 = expand_let(body, vec![value.clone()], cfg.zeta_have());
                whnf_core_go(m, e2)
            } else if cfg.zeta_unused() && body.loose_bvar_range() == 0 {
                let e2 = consume_unused_let(body, false);
                whnf_core_go(m, e2)
            } else {
                Ok(e)
            }
        }
        ExprView::App { .. } => {
            let cfg = m.config_ref();
            // The head borrowed from `e`: only `go`'s argument gets a new reference.
            let f = e.get_app_fn();
            let f2 = whnf_core_go(m, f.clone())?;
            if is_lambda(&f2) && (cfg.beta() || !is_lambda(f)) {
                let rev = get_app_rev_args(&e);
                return whnf_core_go(
                    m,
                    crate::data::vocab::expr2::beta_rev(f2, &rev, false, false),
                );
            }
            if let Some(e_new) = whnf_delayed_assigned_q(m, &f2, &e)? {
                return whnf_core_go(m, e_new);
            }
            let e = if *f == f2 {
                e
            } else {
                crate::data::vocab::expr3::update_fn(e, &f2)
            };
            if !cfg.iota() {
                return Ok(e);
            }
            match reduce_matcher_q(m, &e)? {
                ReduceMatcherResult::Reduced(e_new) => whnf_core_go(m, e_new),
                ReduceMatcherResult::PartialApp | ReduceMatcherResult::Stuck(_) => Ok(e),
                ReduceMatcherResult::NotMatcher => {
                    let ExprView::Const {
                        decl_name: cname,
                        us: lvls,
                    } = f2.get_app_fn().view()
                    else {
                        return Ok(e);
                    };
                    // `(← getEnv).find? cname`: the head's kind read in place
                    match head_const(m, cname) {
                        HeadConst::Missing | HeadConst::Other => Ok(e),
                        HeadConst::Rec(val) => {
                            match reduce_rec(m, &val, lvls, &e.get_app_args())? {
                                Some(r) => {
                                    record_unfold(m, cname)?;
                                    whnf_core_go(m, r)
                                }
                                None => Ok(e),
                            }
                        }
                        HeadConst::Quot(val) => {
                            match reduce_quot_rec(m, &val, &e.get_app_args())? {
                                Some(r) => {
                                    record_unfold(m, cname)?;
                                    whnf_core_go(m, r)
                                }
                                None => Ok(e),
                            }
                        }
                        HeadConst::Defn => {
                            if is_aux_def(m, cname) {
                                record_unfold(m, cname)?;
                                // the definition itself, for its value
                                let Some(cinfo) = find(m, cname) else {
                                    return Ok(e);
                                };
                                match delta_beta_definition(
                                    m,
                                    &cinfo,
                                    lvls,
                                    &get_app_rev_args(&e),
                                    false,
                                )? {
                                    Some(r) => whnf_core_go(m, r),
                                    None => Ok(e),
                                }
                            } else {
                                Ok(e)
                            }
                        }
                        HeadConst::Axiom => {
                            record_unfold_axiom(m, cname.clone())?;
                            Ok(e)
                        }
                    }
                }
            }
        }
        ExprView::Proj { idx, r#struct, .. } => {
            let i = nat_usize(idx);
            let c = r#struct.clone();
            let c = match m.config_ref().proj() {
                ProjReductionKind::No => return Ok(e),
                ProjReductionKind::Yes => whnf_core_go(m, c)?,
                ProjReductionKind::YesWithDelta => m.whnf(c)?,
                ProjReductionKind::YesWithDeltaI => {
                    crate::meta::meta_basic::exports::whnf_at_most_i(m, c)?
                }
            };
            match project_core_q(m, c, i)? {
                Some(r) => whnf_core_go(m, r),
                None => Ok(e),
            }
        }
        _ => unreachable!("whnfCore: an easy case"),
    }
}

// ---------------------------------------------------------------------------------------------
// Smart unfolding.

type SuCache = std::collections::HashMap<u32, Vec<(Expr, Expr)>>;

fn su_cache_get(cache: &SuCache, e: &Expr) -> Option<Expr> {
    let h = e.data() as u32;
    cache.get(&h).and_then(|bucket| {
        bucket
            .iter()
            .find(|(k, _)| slean_leanobj::expr_eq::expr_eqv(k, e))
            .map(|(_, v)| v.clone())
    })
}

fn su_cache_insert(cache: &mut SuCache, k: Expr, v: Expr) {
    let h = k.data() as u32;
    cache.entry(h).or_default().push((k, v));
}

fn nat_test_bit(n: &Nat, i: usize) -> bool {
    let shifted = crate::meta::whnf::nat_shift_right(n, &Nat::small(i));
    !crate::meta::whnf::nat_land(&shifted, &Nat::small(1)).is_zero()
}

/// `smartUnfoldingReduce? e args` (v4.38): memoized in `ExprStructMap` and supporting
/// `sunfoldMatchInputs` + `ForallE` + `LetE`.
pub fn smart_unfolding_reduce_q_args(
    m: &mut MetaM<'_>,
    e: &Expr,
    args: &[Expr],
) -> MetaResult<Option<Expr>> {
    let mut cache = SuCache::new();
    for a in args {
        su_cache_insert(&mut cache, a.clone(), a.clone());
    }
    su_go(m, &mut cache, e)
}

/// `smartUnfoldingReduce? e`.
pub fn smart_unfolding_reduce_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    smart_unfolding_reduce_q_args(m, e, &[])
}

fn su_is_atomic(e: &Expr) -> bool {
    matches!(
        e.view(),
        ExprView::Bvar { .. }
            | ExprView::Fvar { .. }
            | ExprView::Mvar { .. }
            | ExprView::Sort { .. }
            | ExprView::Const { .. }
            | ExprView::Lit { .. }
    )
}

fn su_go(m: &mut MetaM<'_>, cache: &mut SuCache, e: &Expr) -> MetaResult<Option<Expr>> {
    if su_is_atomic(e) {
        return Ok(Some(e.clone()));
    }
    if let Some(hit) = su_cache_get(cache, e) {
        return Ok(Some(hit));
    }
    let Some(r) = su_visit(m, cache, e)? else {
        return Ok(None);
    };
    su_cache_insert(cache, e.clone(), r.clone());
    Ok(Some(r))
}

fn su_go_forall(
    m: &mut MetaM<'_>,
    cache: &mut SuCache,
    xs: &mut Vec<Expr>,
    e: &Expr,
) -> MetaResult<Option<Expr>> {
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let d = slean_leanobj::instantiate::instantiate_rev(binder_type, &expr_array(xs));
            let Some(d2) = su_go(m, cache, &d)? else {
                return Ok(None);
            };
            let body = body.clone();
            m.with_local_decl(binder_name.clone(), binder_info, d2, |m, x| {
                xs.push(x);
                let res = su_go_forall(m, cache, xs, &body);
                xs.pop();
                res
            })
        }
        _ => {
            let b = slean_leanobj::instantiate::instantiate_rev(e, &expr_array(xs));
            let Some(b2) = su_go(m, cache, &b)? else {
                return Ok(None);
            };
            let r = crate::meta::binding::exports::mk_forall_fvars(
                m,
                &expr_array(xs),
                b2,
                false,
                true,
                true,
                BinderInfo::Implicit,
            )?;
            Ok(Some(r))
        }
    }
}

fn su_go_let(
    m: &mut MetaM<'_>,
    cache: &mut SuCache,
    xs: &mut Vec<Expr>,
    e: &Expr,
) -> MetaResult<Option<Expr>> {
    match e.view() {
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            let v_inst = slean_leanobj::instantiate::instantiate_rev(value, &expr_array(xs));
            let Some(v2) = su_go(m, cache, &v_inst)? else {
                return Ok(None);
            };
            let t_inst = slean_leanobj::instantiate::instantiate_rev(r#type, &expr_array(xs));
            let body = body.clone();
            m.with_let_decl(decl_name.clone(), t_inst, v2, nondep, 0, |m, x| {
                xs.push(x);
                let res = su_go_let(m, cache, xs, &body);
                xs.pop();
                res
            })
        }
        _ => {
            let b = slean_leanobj::instantiate::instantiate_rev(e, &expr_array(xs));
            let Some(b2) = su_go(m, cache, &b)? else {
                return Ok(None);
            };
            let r = crate::meta::binding::exports::mk_let_fvars(
                m,
                &expr_array(xs),
                b2,
                true,
                false,
                BinderInfo::Implicit,
            )?;
            Ok(Some(r))
        }
    }
}

fn su_visit(m: &mut MetaM<'_>, cache: &mut SuCache, e: &Expr) -> MetaResult<Option<Expr>> {
    match e.view() {
        ExprView::LetE { .. } => su_go_let(m, cache, &mut Vec::new(), e),
        ExprView::ForallE { .. } => su_go_forall(m, cache, &mut Vec::new(), e),
        ExprView::Lam { .. } => {
            let mut failed = false;
            let r = lean::lambda_telescope_imp(
                m,
                e.clone(),
                true,
                false,
                true,
                false,
                None,
                false,
                |m, xs, b| match su_go(m, cache, &b)? {
                    Some(b) => crate::meta::binding::exports::mk_lambda_fvars(
                        m,
                        &expr_array(xs),
                        b,
                        false,
                        true,
                        false,
                        true,
                        BinderInfo::Implicit,
                    ),
                    None => {
                        failed = true;
                        Ok(b)
                    }
                },
            )?;
            Ok(if failed { None } else { Some(r) })
        }
        ExprView::App { r#fn, arg } => {
            // spec 036 FR3: Lean v4.37.0 (`src/Lean/Meta/WHNF.lean`, lean4#17079): do not visit
            // the discarded branch of `Bool.and`/`Bool.or`/`cond`/`ite`/`dite` where a marked
            // `match` may be stuck.

            if let Some(reduced) = reduce_smart_unfolding_cond_q(m, e)? {
                return su_go(m, cache, &reduced);
            }

            let Some(f) = su_go(m, cache, r#fn)? else {
                return Ok(None);
            };
            let Some(a) = su_go(m, cache, arg)? else {
                return Ok(None);
            };
            Ok(Some(Expr::app(f, a)))
        }
        ExprView::Proj { r#struct, .. } => {
            let Some(s) = su_go(m, cache, r#struct)? else {
                return Ok(None);
            };
            Ok(Some(e.update_proj(s)))
        }
        ExprView::Mdata { data_0: data, expr } => {
            if let Some(inputs) = smart_unfolding_match_inputs_q(data) {
                if inputs.is_zero() {
                    su_go_match(m, cache, expr)
                } else {
                    let f = expr.get_app_fn().clone();
                    let args = expr.get_app_args();
                    let mut new_args = Vec::with_capacity(args.len());
                    for (i, a) in args.iter().enumerate() {
                        if nat_test_bit(&inputs, i) {
                            let Some(a2) = su_go(m, cache, a)? else {
                                return Ok(None);
                            };
                            new_args.push(a2);
                        } else {
                            new_args.push(a.clone());
                        }
                    }
                    let rebuilt = new_args.into_iter().fold(f, Expr::app);
                    su_go_match(m, cache, &rebuilt)
                }
            } else {
                let Some(b) = su_go(m, cache, expr)? else {
                    return Ok(None);
                };
                Ok(Some(e.update_mdata(b)))
            }
        }
        _ => Ok(Some(e.clone())),
    }
}

/// `reduceSmartUnfoldingCond? e` (`src/Lean/Meta/WHNF.lean:733`, Lean v4.37.0, lean4#17079):
/// `ite`, `dite`, `cond`, `Bool.and`, and `Bool.or` are `match`-expressions in disguise; when
/// `e` applies one and its condition reduces to `Bool.true` or `Bool.false`, return the
/// selected branch without traversing the discarded one.
fn reduce_smart_unfolding_cond_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    use crate::core::rt::names::name;
    use lean_obj::LeanLazy;
    static N_BOOL: LeanLazy<Name> = LeanLazy::new(|| name(&["Bool"]));
    static N_BOOL_TRUE: LeanLazy<Name> = LeanLazy::new(|| name(&["Bool", "true"]));
    static N_BOOL_FALSE: LeanLazy<Name> = LeanLazy::new(|| name(&["Bool", "false"]));
    static N_BOOL_AND: LeanLazy<Name> = LeanLazy::new(|| name(&["Bool", "and"]));
    static N_BOOL_OR: LeanLazy<Name> = LeanLazy::new(|| name(&["Bool", "or"]));
    static N_COND: LeanLazy<Name> = LeanLazy::new(|| name(&["cond"]));
    static N_ITE: LeanLazy<Name> = LeanLazy::new(|| name(&["ite"]));
    static N_DITE: LeanLazy<Name> = LeanLazy::new(|| name(&["dite"]));
    static N_DECIDABLE_DECIDE: LeanLazy<Name> = LeanLazy::new(|| name(&["Decidable", "decide"]));
    static N_EQ_REFL: LeanLazy<Name> = LeanLazy::new(|| name(&["Eq", "refl"]));
    static N_OF_DECIDE_TRUE: LeanLazy<Name> = LeanLazy::new(|| name(&["of_decide_eq_true"]));
    static N_OF_DECIDE_FALSE: LeanLazy<Name> = LeanLazy::new(|| name(&["of_decide_eq_false"]));

    fn mk_const0(n: &Name) -> Expr {
        Expr::r#const(n.clone(), List::nil())
    }
    fn mk_decide(c: &Expr, h: &Expr) -> Expr {
        Expr::app(
            Expr::app(mk_const0(N_DECIDABLE_DECIDE.get()), c.clone()),
            h.clone(),
        )
    }
    fn select(m: &mut MetaM<'_>, c: Expr, t: Expr, f: Expr) -> MetaResult<Option<Expr>> {
        let c = whnf_imp(m, c)?;
        if let ExprView::Const { decl_name, .. } = c.view() {
            if decl_name == N_BOOL_TRUE.get() {
                return Ok(Some(t));
            }
            if decl_name == N_BOOL_FALSE.get() {
                return Ok(Some(f));
            }
        }
        Ok(None)
    }

    let head = e.get_app_fn();
    let ExprView::Const { decl_name, .. } = head.view() else {
        return Ok(None);
    };
    if decl_name == N_BOOL_AND.get() {
        let args = e.get_app_args();
        if args.len() == 2 {
            return select(
                m,
                args[0].clone(),
                args[1].clone(),
                mk_const0(N_BOOL_FALSE.get()),
            );
        }
        return Ok(None);
    }
    if decl_name == N_BOOL_OR.get() {
        let args = e.get_app_args();
        if args.len() == 2 {
            return select(
                m,
                args[0].clone(),
                mk_const0(N_BOOL_TRUE.get()),
                args[1].clone(),
            );
        }
        return Ok(None);
    }
    if decl_name == N_COND.get() {
        let args = e.get_app_args();
        if args.len() == 4 {
            return select(m, args[1].clone(), args[2].clone(), args[3].clone());
        }
        return Ok(None);
    }
    if decl_name == N_ITE.get() {
        let args = e.get_app_args();
        if args.len() == 5 {
            return select(
                m,
                mk_decide(&args[1], &args[2]),
                args[3].clone(),
                args[4].clone(),
            );
        }
        return Ok(None);
    }
    if decl_name == N_DITE.get() {
        let args = e.get_app_args();
        if args.len() == 5 {
            let c = &args[1];
            let h = &args[2];
            let d = mk_decide(c, h);
            let lvl1 = List::cons(Level::succ(Level::zero()), List::nil());
            let eq_refl_bool = Expr::app(
                Expr::r#const(N_EQ_REFL.get().clone(), lvl1),
                mk_const0(N_BOOL.get()),
            );
            let mk_proof = |dn: &Name, b: Expr| {
                let refl = Expr::app(eq_refl_bool.clone(), b);
                Expr::app(
                    Expr::app(Expr::app(mk_const0(dn), c.clone()), h.clone()),
                    refl,
                )
            };
            let t_branch = crate::data::vocab::expr2::beta(
                args[3].clone(),
                LArray::from_vec(vec![mk_proof(
                    N_OF_DECIDE_TRUE.get(),
                    mk_const0(N_BOOL_TRUE.get()),
                )]),
            );
            let e_branch = crate::data::vocab::expr2::beta(
                args[4].clone(),
                LArray::from_vec(vec![mk_proof(
                    N_OF_DECIDE_FALSE.get(),
                    mk_const0(N_BOOL_FALSE.get()),
                )]),
            );
            return select(m, d, t_branch, e_branch);
        }
    }
    Ok(None)
}

fn su_go_match(m: &mut MetaM<'_>, cache: &mut SuCache, e: &Expr) -> MetaResult<Option<Expr>> {
    loop {
        match reduce_matcher_q(m, e)? {
            ReduceMatcherResult::Reduced(r) => {
                return if let Some(alt) = smart_unfolding_match_alt_q(&r) {
                    Ok(Some(alt))
                } else {
                    su_go(m, cache, &r)
                };
            }
            ReduceMatcherResult::Stuck(e2) => {
                let Some(mvar_id) = get_stuck_mvar_q(m, &e2)? else {
                    return Ok(None);
                };
                if !crate::meta::synth_instance::exports::synth_pending_imp(m, mvar_id)? {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Unfolding.

/// `isProjInst declName`.
fn is_proj_inst(m: &MetaM<'_>, n: &Name) -> bool {
    // `(← getProjectionFnInfo? declName)` with `fromClass`: `projectionFnInfoExt.find? env
    // declName` at its default async mode and the exported level, read in place by slean-env
    // (nothing cloned)
    use lean_types::lean::env_extension::MapDeclarationExtension;
    use lean_types::lean::proj_fns::{ProjectionFunctionInfo, ProjectionFunctionInfoApi as _};
    let ext = crate::lean_globals::lean::proj_fns::PROJECTION_FN_INFO_EXT.get();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode();
    let ext = MapDeclarationExtension::<lean_obj::Obj>::cast_ref(ext.as_obj());
    m.with_env_ref(|env| {
        crate::env::env_extension::map_find_with(
            ext,
            env,
            n,
            mode,
            lean_types::lean::environment::OLeanLevel::Exported,
            |v| v.is_some_and(|i| ProjectionFunctionInfo::cast_ref(i).from_class()),
        )
    })
}

/// `unfoldProjInst? e`.
pub fn unfold_proj_inst_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    let ExprView::Const { decl_name, us } = e.get_app_fn().view() else {
        return Ok(None);
    };
    if !is_proj_inst(m, decl_name) {
        return Ok(None);
    }
    let n = decl_name.clone();
    let Some(f_info) = with_transparency(m, TransparencyMode::Default, |m| {
        crate::meta::get_unfoldable_const::get_unfoldable_const_q(m, &n)
    })?
    else {
        return Ok(None);
    };
    let Some(e2) = delta_beta_definition(m, &f_info, us, &get_app_rev_args(e), false)? else {
        return Ok(None);
    };
    let head = e2.get_app_fn().clone();
    let Some(r) = with_transparency(m, TransparencyMode::Instances, |m| reduce_proj_q(m, &head))?
    else {
        return Ok(None);
    };
    record_unfold(m, &n)?;
    Ok(Some(crate::data::vocab::expr2::head_beta(mk_app_n(
        r,
        &e2.get_app_args(),
    ))))
}

/// `unfoldProjInstWhenInstances? e`.
pub fn unfold_proj_inst_when_instances_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    if matches!(
        transparency(m),
        TransparencyMode::Instances | TransparencyMode::Implicit
    ) {
        unfold_proj_inst_q(m, e)
    } else {
        Ok(None)
    }
}

/// `unfoldDefault fInfo us e`.
/// `deltaBetaCached fInfo us e`: `deltaBetaDefinition` for the application `e` of `fInfo` at
/// `us`, through `Cache.unfold` (most applications get unfolded repeatedly, e.g. while `isDefEq`
/// backtracks): `new`'s entry, else `old`'s or the unfolding, then inserted.
fn delta_beta_cached(
    m: &mut MetaM<'_>,
    f_info: &ConstantInfo,
    us: &List<Level>,
    e: &Expr,
) -> MetaResult<Expr> {
    let key = lean_types::lean::expr::ExprStructEq::from_obj(e.clone().into_obj());
    let c = m.with_state(|s| s.cache().unfold().clone());
    let (new, old) = crate::meta::basic_state::unfold_cache_find(&c, &key);
    if let Some(r) = new {
        return Ok(r);
    }
    let r = match old {
        Some(r) => r,
        None => {
            let val = instantiate_value_level_params(m, f_info, us.clone())?;
            crate::data::vocab::expr2::beta_rev(val, &get_app_rev_args(e), false, false)
        }
    };
    crate::meta::imports::modify_meta_cache_field(m, crate::meta::imports::CACHE_UNFOLD, |c| {
        crate::meta::basic_state::unfold_cache_insert(c, key, r.clone())
    });
    Ok(r)
}

fn unfold_default(
    m: &mut MetaM<'_>,
    f_info: &ConstantInfo,
    us: &List<Level>,
    e: &Expr,
) -> MetaResult<Option<Expr>> {
    {
        if has_value(f_info) {
            let name = const_info_name(f_info);
            record_unfold(m, &name)?;
            if !level_params_match(f_info, us) {
                return Ok(None);
            }
            let e = delta_beta_cached(m, f_info, us, e)?;
            if option_flags(m) & FLAG_REDUCIBLE_CLASS_FIELD == 0 {
                return Ok(Some(e));
            }
            if transparency(m) != TransparencyMode::Reducible {
                return Ok(Some(e));
            }
            if is_proj_inst(m, &name) {
                let head = e.get_app_fn().clone();
                let Some(r) =
                    with_transparency(m, TransparencyMode::Instances, |m| reduce_proj_q(m, &head))?
                else {
                    return Ok(Some(e));
                };
                Ok(Some(crate::data::vocab::expr2::head_beta(mk_app_n(
                    r,
                    &e.get_app_args(),
                ))))
            } else {
                Ok(Some(e))
            }
        } else {
            if is_axiom(f_info) {
                record_unfold_axiom(m, const_info_name(f_info))?;
            }
            Ok(None)
        }
    }
}

/// `unfoldDefinition? e ignoreTransparency`.
pub fn unfold_definition_q(m: &mut MetaM<'_>, e: &Expr, ignore: bool) -> MetaResult<Option<Expr>> {
    match e.view() {
        ExprView::App { .. } => {
            let ExprView::Const {
                decl_name,
                us: f_lvls,
            } = e.get_app_fn().view()
            else {
                return unfold_proj_inst_when_instances_q(m, e);
            };
            let Some(f_info) = get_const_info_q(m, decl_name, ignore)? else {
                return unfold_proj_inst_when_instances_q(m, e);
            };
            if !level_params_match(&f_info, f_lvls) {
                return Ok(None);
            }
            if option_flags(m) & FLAG_SMART_UNFOLDING == 0 {
                return unfold_default(m, &f_info, f_lvls, e);
            }
            let f_name = const_info_name(&f_info);
            // `(← getEnv).find? (skipRealize := true) (mkSmartUnfoldingNameFor fInfo.name)` lent by
            // slean-env (no environment handle, no `Option` object), memoized by `fInfo.name` rather
            // than asked with a new name each time (spec 017 FR29); only a definition is cloned.
            let aux = m.with_env_ref(|env| {
                crate::env::environment::find_smart_unfolding_with(
                    env,
                    &f_name,
                    || mk_smart_unfolding_name_for(&f_name),
                    |c| match c {
                        Some(c) if matches!(c.view(), ConstantInfoView::DefnInfo { .. }) => {
                            Some(c.clone())
                        }
                        _ => None,
                    },
                )
            });
            match aux {
                Some(f_aux_info) => {
                    let rev_args = get_app_rev_args(e);
                    let Some(e1) = delta_beta_definition(m, &f_aux_info, f_lvls, &rev_args, true)?
                    else {
                        return Ok(None);
                    };
                    let rev_vec: Vec<Expr> = rev_args.iter().cloned().collect();
                    let r = smart_unfolding_reduce_q_args(m, &e1, &rev_vec)?;
                    let Some(r) = r else {
                        return Ok(None);
                    };
                    let Some(rec_arg_pos) = get_structural_rec_arg_pos_q(m.inner_mut(), &f_name)
                    else {
                        record_unfold(m, &f_name)?;
                        return Ok(Some(r));
                    };
                    let num_args = e.get_app_num_args();
                    let rec_arg_pos = nat_usize(&rec_arg_pos);
                    if rec_arg_pos >= num_args {
                        return Ok(None);
                    }
                    let rec_arg = e.get_app_args()[rec_arg_pos].clone();
                    let rec_arg = whnf_matcher(m, rec_arg)?;
                    if !crate::meta::dec_level::exports::is_constructor_app(m, rec_arg)? {
                        return Ok(None);
                    }
                    record_unfold(m, &f_name)?;
                    Ok(Some(r))
                }
                _ => {
                    if m.with_env_ref(|env| lean::get_matcher_info_q(env, &f_name))
                        .is_some()
                    {
                        Ok(None)
                    } else {
                        unfold_default(m, &f_info, f_lvls, e)
                    }
                }
            }
        }
        ExprView::Const {
            decl_name,
            us: lvls,
        } => {
            let Some(cinfo) = get_const_info_no_ex_q(m, decl_name, ignore)? else {
                return Ok(None);
            };
            if option_flags(m) & FLAG_SMART_UNFOLDING != 0
                && m.with_env_ref(|env| {
                    crate::env::environment::contains_name(
                        env,
                        &mk_smart_unfolding_name_for(decl_name),
                        true,
                    )
                })
            {
                return Ok(None);
            }
            if !has_value(&cinfo) {
                if is_axiom(&cinfo) {
                    record_unfold_axiom(m, const_info_name(&cinfo))?;
                }
                return Ok(None);
            }
            if !level_params_match(&cinfo, lvls) {
                return Ok(None);
            }
            let v = instantiate_value_level_params(m, &cinfo, lvls.clone())?;
            record_unfold(m, decl_name)?;
            Ok(Some(v))
        }
        _ => Ok(None),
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
    {
        let e = crate::meta::infer_type::consume_mdata(e);
        if expr_tag(&e) != expr_tag::APP {
            return Ok(None);
        }
        if let ReduceMatcherResult::Reduced(r) = reduce_matcher_q(m, &e)? {
            return Ok(Some(r));
        }
        let ExprView::Const {
            decl_name: cname,
            us: lvls,
        } = e.get_app_fn().view()
        else {
            return Ok(None);
        };
        match head_const(m, cname) {
            HeadConst::Rec(val) => match reduce_rec(m, &val, lvls, &e.get_app_args())? {
                Some(r) => {
                    record_unfold(m, cname)?;
                    Ok(Some(r))
                }
                None => Ok(None),
            },
            HeadConst::Quot(val) => match reduce_quot_rec(m, &val, &e.get_app_args())? {
                Some(r) => {
                    record_unfold(m, cname)?;
                    Ok(Some(r))
                }
                None => Ok(None),
            },
            HeadConst::Defn => {
                if is_aux_def(m, cname) {
                    let Some(cinfo) = find(m, cname) else {
                        return Ok(None);
                    };
                    match delta_beta_definition(m, &cinfo, lvls, &get_app_rev_args(&e), false)? {
                        Some(r) => {
                            record_unfold(m, cname)?;
                            Ok(Some(r))
                        }
                        None => Ok(None),
                    }
                } else {
                    Ok(None)
                }
            }
            HeadConst::Missing | HeadConst::Axiom | HeadConst::Other => Ok(None),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// `Nat` literals.

/// `withNatValue a k`: `a`'s value as a literal, if it reduces to one.
fn nat_value(m: &mut MetaM<'_>, a: &Expr) -> MetaResult<Option<Nat>> {
    if !a.has_expr_mvar() && a.has_fvar() {
        return Ok(None);
    }
    let a = m.instantiate_mvars(a.clone());
    if a.has_expr_mvar() || a.has_fvar() {
        return Ok(None);
    }
    let a = whnf_imp(m, a)?;
    match a.view() {
        ExprView::Const { decl_name, .. } if decl_name == N_NAT_ZERO.get() => {
            Ok(Some(Nat::small(0)))
        }
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => Ok(Some(val.clone())),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

fn reduce_bin_nat_op(
    m: &mut MetaM<'_>,
    f: &dyn Fn(&Nat, &Nat) -> Nat,
    a: &Expr,
    b: &Expr,
) -> MetaResult<Option<Expr>> {
    let Some(a) = nat_value(m, a)? else {
        return Ok(None);
    };
    let Some(b) = nat_value(m, b)? else {
        return Ok(None);
    };
    trace(m, C_REDUCE_BIN_OP.get(), |_| {
        m!(nat_str(&a), " op ", nat_str(&b))
    })?;
    Ok(Some(crate::data::vocab::expr::mk_raw_nat_lit(f(&a, &b))))
}

/// `reduceShiftLeft a b`: `a <<< b` on literals, when `checkShiftLeft a b` allows it (the shift
/// threshold, else at most one warning).
fn reduce_shift_left(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<Option<Expr>> {
    let Some(a) = nat_value(m, a)? else {
        return Ok(None);
    };
    let Some(b) = nat_value(m, b)? else {
        return Ok(None);
    };
    if !crate::env::safe_exponentiation::check_shift_left(m.inner_mut(), &a, b.clone(), true)? {
        return Ok(None);
    }
    trace(m, C_REDUCE_BIN_OP.get(), |_| {
        m!(nat_str(&a), " <<< ", nat_str(&b))
    })?;
    Ok(Some(crate::data::vocab::expr::mk_raw_nat_lit(
        lean_obj::Nat::shiftl(&a, &b),
    )))
}

fn reduce_pow(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<Option<Expr>> {
    let Some(a) = nat_value(m, a)? else {
        return Ok(None);
    };
    let Some(b) = nat_value(m, b)? else {
        return Ok(None);
    };
    if !crate::env::safe_exponentiation::check_exponent(m.inner_mut(), b.clone(), true)? {
        return Ok(None);
    }
    trace(m, C_REDUCE_BIN_OP.get(), |_| {
        m!(nat_str(&a), " ^ ", nat_str(&b))
    })?;
    Ok(Some(crate::data::vocab::expr::mk_raw_nat_lit(
        slean_rt::nat::pow(&a, &b),
    )))
}

fn reduce_bin_nat_pred(
    m: &mut MetaM<'_>,
    f: &dyn Fn(&Nat, &Nat) -> bool,
    a: &Expr,
    b: &Expr,
) -> MetaResult<Option<Expr>> {
    let Some(a) = nat_value(m, a)? else {
        return Ok(None);
    };
    let Some(b) = nat_value(m, b)? else {
        return Ok(None);
    };
    let n = if f(&a, &b) {
        N_BOOL_TRUE.get()
    } else {
        N_BOOL_FALSE.get()
    };
    Ok(Some(Expr::r#const(n.clone(), List::nil())))
}

/// The hashes of the names `reduceNat?` reduces, to reject other heads without comparing names.
fn nat_op_hashes() -> &'static [u64] {
    static H: std::sync::OnceLock<Vec<u64>> = std::sync::OnceLock::new();
    H.get_or_init(|| {
        [
            &N_NAT_SUCC,
            &N_NAT_ADD,
            &N_NAT_SUB,
            &N_NAT_MUL,
            &N_NAT_DIV,
            &N_NAT_MOD,
            &N_NAT_POW,
            &N_NAT_GCD,
            &N_NAT_BEQ,
            &N_NAT_BLE,
            &N_NAT_LAND,
            &N_NAT_LOR,
            &N_NAT_XOR,
            &N_NAT_SHIFT_LEFT,
            &N_NAT_SHIFT_RIGHT,
        ]
        .iter()
        .map(|n| n.get().hash())
        .collect()
    })
}

/// `withByteArrayValue`: if `a` reduces to a byte array literal, returns its bytes.
fn byte_array_value(m: &mut MetaM<'_>, a: &Expr) -> MetaResult<Option<lean_types::ByteArray>> {
    if !a.has_expr_mvar() && a.has_fvar() {
        return Ok(None);
    }
    let a = m.instantiate_mvars(a.clone());
    if a.has_expr_mvar() || a.has_fvar() {
        return Ok(None);
    }
    let a = whnf_imp(m, a)?;
    match a.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::ByteArrayVal { val } => Ok(Some(val.clone())),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

fn n_byte_array_size() -> &'static Name {
    static N: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(Name::anonymous(), LString::new("ByteArray")),
            LString::new("size"),
        )
    });
    N.get()
}

fn n_byte_array_get_as_nat_bang() -> &'static Name {
    static N: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(Name::anonymous(), LString::new("ByteArray")),
            LString::new("getAsNat!"),
        )
    });
    N.get()
}

/// `reduceNat? e`.
pub fn reduce_nat_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    {
        // Lean's match on `.app (.const fn _) a` and `.app (.app (.const fn _) a1) a2`, read in place
        // (no spine walk for other heads); the operators' hashes filter the second shape.
        let ExprView::App { r#fn, arg } = e.view() else {
            return Ok(None);
        };
        match r#fn.view() {
            ExprView::Const { decl_name, .. } => {
                if decl_name == N_NAT_SUCC.get() {
                    let Some(a) = nat_value(m, arg)? else {
                        return Ok(None);
                    };
                    Ok(Some(crate::data::vocab::expr::mk_raw_nat_lit(
                        a.add(&Nat::small(1)),
                    )))
                } else if decl_name == n_byte_array_size() {
                    let Some(ba) = byte_array_value(m, arg)? else {
                        return Ok(None);
                    };
                    let sz = lean_obj::LByteArray::cast_ref(ba.as_obj()).as_slice().len() as u64;
                    Ok(Some(crate::data::vocab::expr::mk_raw_nat_lit(
                        Nat::from_u64(sz),
                    )))
                } else {
                    Ok(None)
                }
            }
            ExprView::App { r#fn: f2, arg: a1 } => {
                let ExprView::Const {
                    decl_name: fname, ..
                } = f2.view()
                else {
                    return Ok(None);
                };
                if fname == n_byte_array_get_as_nat_bang() {
                    let Some(ba) = byte_array_value(m, a1)? else {
                        return Ok(None);
                    };
                    let Some(idx) = nat_value(m, arg)? else {
                        return Ok(None);
                    };
                    let bs = lean_obj::LByteArray::cast_ref(ba.as_obj()).as_slice();
                    let v = idx
                        .to_u64()
                        .and_then(|i| usize::try_from(i).ok())
                        .and_then(|i| bs.get(i).copied())
                        .unwrap_or(0);
                    return Ok(Some(crate::data::vocab::expr::mk_raw_nat_lit(Nat::small(
                        v as usize,
                    ))));
                }
                if !nat_op_hashes().contains(&fname.hash()) {
                    return Ok(None);
                }
                let a2 = arg;
                let op: Option<fn(&Nat, &Nat) -> Nat> = if fname == N_NAT_ADD.get() {
                    Some(Nat::add)
                } else if fname == N_NAT_SUB.get() {
                    Some(Nat::sub)
                } else if fname == N_NAT_MUL.get() {
                    Some(Nat::mul)
                } else if fname == N_NAT_DIV.get() {
                    Some(Nat::div)
                } else if fname == N_NAT_MOD.get() {
                    Some(Nat::modulo)
                } else if fname == N_NAT_GCD.get() {
                    Some(Nat::gcd)
                } else if fname == N_NAT_LAND.get() {
                    Some(nat_land)
                } else if fname == N_NAT_LOR.get() {
                    Some(nat_lor)
                } else if fname == N_NAT_XOR.get() {
                    Some(nat_xor)
                } else if fname == N_NAT_SHIFT_RIGHT.get() {
                    Some(nat_shift_right)
                } else {
                    None
                };
                if let Some(op) = op {
                    return reduce_bin_nat_op(m, &op, a1, a2);
                }
                if fname == N_NAT_POW.get() {
                    reduce_pow(m, a1, a2)
                } else if fname == N_NAT_SHIFT_LEFT.get() {
                    reduce_shift_left(m, a1, a2)
                } else if fname == N_NAT_BEQ.get() {
                    reduce_bin_nat_pred(m, &|a: &Nat, b: &Nat| a == b, a1, a2)
                } else if fname == N_NAT_BLE.get() {
                    reduce_bin_nat_pred(m, &|a: &Nat, b: &Nat| a <= b, a1, a2)
                } else {
                    Ok(None)
                }
            }
            _ => Ok(None),
        }
    }
}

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

/// `modify fun s => { s with cache.whnf := s.cache.whnf.insert key r }`.
fn cache_insert(m: &mut MetaM<'_>, key: ExprConfigCacheKey, r: &Expr) {
    let r2 = r.clone();
    crate::meta::whnf_memo::log_insert(lean::CACHE_WHNF, key.as_obj(), r.as_obj());
    lean::modify_meta_cache_field(
        m,
        lean::CACHE_WHNF,
        |w: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
            ExprConfigCacheKey,
            Expr,
        >| w.insert(key, r2),
    );
}

/// `whnfImp e` (`@[export lean_whnf]`), through the replay memo of terms with free variables
/// (spec 027 FR12).
pub fn whnf_imp(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    crate::meta::whnf_shadow::whnf(m, e, |m, e| crate::meta::whnf_memo::whnf(m, e, whnf_imp_go))
}

fn whnf_imp_go(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    {
        m.with_inc_rec_depth(|m| {
            whnf_easy_cases(m, e, &mut |m, e| {
                if !use_whnf_cache(m, &e) {
                    return whnf_uncached(m, e);
                }
                // One key for the lookup and the insertion: the configuration does not change in
                // between.
                let key = whnf_cache_key(m, &e);
                let found = m.with_state(|s| s.cache().whnf().find(&key).cloned());
                crate::meta::whnf_memo::log_lookup(
                    lean::CACHE_WHNF,
                    key.as_obj(),
                    found.as_ref().map(|r| r.as_obj()),
                );
                if let Some(r) = found {
                    return Ok(r);
                }
                let r = whnf_uncached(m, e)?;
                cache_insert(m, key, &r);
                Ok(r)
            })
        })
    }
}

/// `whnfImp.whnfUncached e`: `whnfCore`, then a `Nat` literal operation or one unfolding (and
/// `whnfImp` on the result).
fn whnf_uncached(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    let e0 = e.clone();
    with_trace_node(
        m,
        C_WHNF.get(),
        default_trace_result,
        |_, _| Ok(m!("Non-easy whnf: ", e0.clone())),
        |m| {
            m.check_system("whnf")?;
            let e1 = whnf_core(m, e)?;
            if let Some(v) = reduce_nat_q(m, &e1)? {
                return Ok(v);
            }
            match unfold_definition_q(m, &e1, false)? {
                Some(e2) => whnf_imp(m, e2),
                None => Ok(e1),
            }
        },
        true,
        "",
    )
}

/// `reduceProjOf? e p`.
pub fn reduce_proj_of_q(
    m: &mut MetaM<'_>,
    e: &Expr,
    p: impl Fn(&Name) -> bool,
) -> MetaResult<Option<Expr>> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(None);
    }
    let ExprView::Const { decl_name, .. } = e.get_app_fn().view() else {
        return Ok(None);
    };
    match crate::core::proj_fns::get_projection_structure_name_q(m.env(), decl_name.clone()).get() {
        Some(s) if p(s) => unfold_definition_q(m, e, false),
        _ => Ok(None),
    }
}

/// `toString n`.
fn nat_str(n: &Nat) -> String {
    match n.to_small() {
        Some(k) => k.to_string(),
        None => slean_init::core_data::init::data::repr::nat_repr_fast(n.clone())
            .as_str()
            .to_string(),
    }
}

/// The compiled entries (signatures as the IR has them).
// spec 027 FR11: `unfoldNestedDIte` of a term without a `dite` application is the term, and
// `reduceMatcher?` asks it of the same matcher value (the object `instantiateValueLevelParams`
// caches) at every step under reducible or instances transparency: simp's, ring's and
// aesop's reductions searched the whole value again each time (27% of Lean-workbook 29433). A
// search that found none is memoized by object, and a hit charges the heartbeats the search
// charged.

/// The terms a `dite` search found none in: each kept alive (its address stays its own), with
/// the heartbeats its search charged.
struct NoDiteMemo {
    map: slean_leanobj::fx::FxHashMap<usize, (Expr, u64)>,
}

/// At most this many terms per thread: the memo is emptied when it is full.
const NO_DITE_MEMO_MAX: usize = 1 << 14;

/// This thread's memo, in its session. A [`Kept`](slean_rt::containers::regions::Kept): its terms may
/// lie in the imports' regions, which `freeRegions` unmaps (spec 003 FR17).
const NO_DITE_MEMO: crate::session::Field<
    std::cell::RefCell<slean_rt::containers::regions::Kept<NoDiteMemo>>,
> = crate::session::Field(|s| &s.whnf.no_dite);

/// `whnf`'s part of this thread's elaboration session ([`crate::session::ElabSession`]).
#[derive(Default)]
pub(crate) struct Session {
    aux_def: std::cell::RefCell<AuxDefMemo>,
    no_dite: std::cell::RefCell<slean_rt::containers::regions::Kept<NoDiteMemo>>,
}

impl Session {
    pub(crate) fn reset(&self) {
        crate::session::clear(&self.aux_def);
        crate::session::clear(&self.no_dite);
    }
}

/// Records that the term at `addr` (`e`) holds no `dite` application, found by a search that
/// charged `hb` heartbeats.
fn no_dite_memo_insert(addr: usize, e: Expr, hb: u64) {
    let entry = (e, hb);
    let old = NO_DITE_MEMO.with(|c| {
        let mut kept = c.borrow_mut();
        match kept.get_mut() {
            Some(memo) if memo.map.len() < NO_DITE_MEMO_MAX => {
                memo.map.insert(addr, entry);
                None
            }
            _ => {
                let mut map = slean_leanobj::fx::FxHashMap::default();
                map.insert(addr, entry);
                Some(kept.replace(NoDiteMemo { map }))
            }
        }
    });
    // The replaced memo is released (or forgotten, regions freed) outside the borrow.
    drop(old);
}

pub mod exports {
    /// `cleanupNatOffsetMajor e` (private, WHNF.lean:219): an offset `e + k` as `e` (k = 0),
    /// `Nat.succ e` (k = 1) or `Nat.succ (e + (k - 1))` (`toExpr` of the literal); anything else
    /// unchanged.
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.cleanupNatOffsetMajor", boxed)]
    pub fn cleanup_nat_offset_major(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        let Some((b, k)) = crate::meta::offset::is_offset_q(m, &e)? else {
            return Ok(e);
        };
        if k == lean_obj::Nat::small(0) {
            Ok(b)
        } else if k == lean_obj::Nat::small(1) {
            Ok(crate::data::vocab::expr3::mk_nat_succ(b))
        } else {
            let k1 = k.sub(&lean_obj::Nat::small(1));
            Ok(crate::data::vocab::expr3::mk_nat_succ(
                crate::data::vocab::expr3::mk_nat_add(b, crate::data::vocab::expr::mk_nat_lit(k1)),
            ))
        }
    }

    /// `unfoldNestedDIte e` (private, CoreM, WHNF.lean:520): with a `dite` application inside
    /// (`e.find? (·.isAppOf ``dite)`), `Core.transform e (pre := …)` replacing each `dite`
    /// constant by `instantiateValueLevelParams (← getConstInfo ``dite) us` (`.done`: a replaced
    /// constant is not entered); else `e` itself.
    ///
    /// The result must share exactly as Lean's does: `reduceMatcher?` asks `inferType` of the
    /// unfolded matcher applied to its prefix, `Meta.Cache.inferType` is a `BudgetedCache` whose
    /// candidate check (`Expr.equalBudgeted`, budget 64) finishes or not depending on how much of
    /// the two terms is pointer-shared, and a miss mints fresh names (spec 036 FR5, bug-log row
    /// 109). `Core.transform`'s structural-equality cache rebuilds parents of every subterm that
    /// came back as an earlier structurally-equal result; a pointer-preserving `replace` kept 99
    /// of the matcher's 113 nodes where Lean keeps 22, so the cached key was verified within
    /// budget where Lean's exhausts it, and Lean's 6 fresh ids of `inferType`'s miss were never
    /// taken. `instantiateValueLevelParams` is Core's, cached by name (one entry per constant),
    /// as Lean calls it.
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.unfoldNestedDIte", boxed)]
    pub fn unfold_nested_d_ite(
        m: &mut lean_types::monad::CoreM<'_>,
        e: Expr,
    ) -> Result<Expr, lean_types::lean::exception::Exception> {
        use crate::meta::transform::{Step, core_done, core_transform};
        use lean_obj::Value as _;
        use lean_obj::closure::Closure;
        let addr = e.as_obj().addr();
        let hit = super::NO_DITE_MEMO.with(|c| {
            c.borrow_mut()
                .get()
                .and_then(|memo| memo.map.get(&addr))
                .map(|(_, hb)| *hb)
        });
        if let Some(hb) = hit {
            if hb > 0 {
                slean_leanobj::abi::add_heartbeats(hb);
            }
            return Ok(e);
        }
        let hb0 = slean_leanobj::abi::heartbeats();
        let is_dite = Closure::from_fn_with(vec![], 1, |_, args| {
            let sub = Expr::from_obj(args.into_iter().next().expect("the predicate's argument"));
            lean_obj::Obj::boxed(crate::data::vocab::expr::is_app_of(&sub, N_DITE.get()) as usize)
        });
        if slean_leanobj::for_each::find_expr(::lean_obj::retype_ref(is_dite.as_obj()), &e)
            .get()
            .is_none()
        {
            let hb = slean_leanobj::abi::heartbeats().saturating_sub(hb0);
            super::no_dite_memo_insert(addr, e.clone(), hb);
            return Ok(e);
        }
        // `Core.transform e fun e => do if let .const ``dite us := e then … return .done e
        // else return .continue` (the function is `pre`; `post` is the default `.done`).
        let mut pre = |m: &mut lean_types::monad::CoreM<'_>, sub: &Expr| match sub.view() {
            ExprView::Const { decl_name, us } if decl_name == N_DITE.get() => {
                let us = us.clone();
                let info = crate::core::rt::monad_env::get_const_info(m, N_DITE.get().clone())?;
                let v =
                    crate::env::core_m_ops::instantiate_value_level_params(m, &info, us, false)?;
                Ok(Step::Done(v))
            }
            _ => Ok(Step::Continue(None)),
        };
        core_transform(m, &e, &mut pre, &mut core_done)
    }

    /// `whnfEasyCases e k` with `k` a Lean function `Expr → MetaM Expr`.
    #[lean_obj::lean_export("Lean.Meta.whnfEasyCases", boxed)]
    pub fn whnf_easy_cases_e(m: &mut MetaM<'_>, e: Expr, k: lean_obj::Obj) -> MetaResult<Expr> {
        let k = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(k);
        super::whnf_easy_cases(m, e, &mut |m, e| {
            k.call(m, vec![lean_obj::Value::into_obj(e)])
                .map(<Expr as lean_obj::Value>::from_obj)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }
    /// `withNatValue a k` with `k` a Lean function `Nat → MetaM (Option α)`.
    #[lean_obj::lean_export("Lean.Meta.withNatValue", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_nat_value_e(
        m: &mut MetaM<'_>,
        a: Expr,
        k: lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        let Some(n) = super::nat_value(m, &a)? else {
            return Ok(lean_obj::Value::into_obj(
                lean_types::Option::<lean_obj::Obj>::from_option(None),
            ));
        };
        <lean_obj::closure::Closure as lean_obj::Value>::from_obj(k)
            .call(m, vec![lean_obj::Value::into_obj(n)])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    }
    /// `reduceUnaryNatOp f a` with `f` a Lean function `Nat → Nat`.
    #[lean_obj::lean_export("Lean.Meta.reduceUnaryNatOp", boxed)]
    pub fn reduce_unary_nat_op_e(
        m: &mut MetaM<'_>,
        f: lean_obj::Obj,
        a: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let Some(n) = super::nat_value(m, &a)? else {
            return Ok(lean_types::Option::from_option(None));
        };
        let r = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(f)
            .apply1(lean_obj::Value::into_obj(n));
        Ok(lean_types::Option::from_option(Some(
            crate::data::vocab::expr::mk_raw_nat_lit(<Nat as lean_obj::Value>::from_obj(r)),
        )))
    }

    // The helpers' own entries (the module's sweep).

    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.getConstInfo?", boxed)]
    pub fn get_const_info_q_e(
        m: &mut MetaM<'_>,
        n: Name,
        ignore: bool,
    ) -> MetaResult<lean_types::Option<ConstantInfo>> {
        Ok(lean_types::Option::from_option(super::get_const_info_q(
            m, &n, ignore,
        )?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.getConstInfoNoEx?", boxed)]
    pub fn get_const_info_no_ex_q_e(
        m: &mut MetaM<'_>,
        n: Name,
        ignore: bool,
    ) -> MetaResult<lean_types::Option<ConstantInfo>> {
        Ok(lean_types::Option::from_option(
            super::get_const_info_no_ex_q(m, &n, ignore)?,
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.getFirstCtor", boxed, red_arg(x0, x4 borrowed, void), red_arg_boxed)]
    pub fn get_first_ctor_e(m: &mut MetaM<'_>, d: Name) -> MetaResult<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(super::get_first_ctor(
            m, &d,
        )))
    }
    pub fn mk_nullary_ctor_e(
        m: &mut MetaM<'_>,
        ty: Expr,
        nparams: &Nat,
    ) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::mk_nullary_ctor(
            m,
            &ty,
            super::nat_usize(nparams),
        )))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.getRecRuleFor", boxed)]
    pub fn get_rec_rule_for_e(
        rec_val: &RecursorVal,
        major: &Expr,
    ) -> lean_types::Option<RecursorRule> {
        lean_types::Option::from_option(super::get_rec_rule_for(rec_val, major))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.toCtorWhenK", boxed)]
    pub fn to_ctor_when_k_e(
        m: &mut MetaM<'_>,
        ind_val: &lean_types::lean::declaration::InductiveVal,
        _num_params: Nat,
        major: Expr,
    ) -> MetaResult<Expr> {
        let env = m.inner().with_state(|s| s.env().clone());
        let rec_name = Name::str(
            ind_val.to_constant_val().name().clone(),
            LString::new("rec"),
        );
        if let Some(ci) = crate::env::environment::find_q(env, rec_name, false).get()
            && let lean_types::lean::declaration::ConstantInfoView::RecInfo { val } = ci.view()
        {
            return super::to_ctor_when_k(m, val, major);
        }
        Ok(major)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.toCtorWhenStructure", boxed)]
    pub fn to_ctor_when_structure_e(
        m: &mut MetaM<'_>,
        ind_val: &lean_types::lean::declaration::InductiveVal,
        major: Expr,
    ) -> MetaResult<Expr> {
        super::to_ctor_when_structure(m, ind_val, major)
    }

    #[lean_obj::lean_export(
        "Lean.Meta.getStructuralRecArgPos?",
        boxed,
        red_arg(x0, x2 borrowed, void),
        red_arg_boxed
    )]
    pub fn get_structural_rec_arg_pos_q_e(
        c: &mut crate::core::rt::core_m::CoreM<'_>,
        decl_name: Name,
    ) -> MetaResult<lean_types::Option<Nat>> {
        Ok(lean_types::Option::from_option(
            super::get_structural_rec_arg_pos_q(c, &decl_name),
        ))
    }

    #[lean_obj::lean_export("Lean.Meta.reduceShiftLeft", boxed)]
    pub fn reduce_shift_left_e(
        m: &mut MetaM<'_>,
        a: Expr,
        b: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::reduce_shift_left(
            m, &a, &b,
        )?))
    }

    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.isMajorProof", boxed)]
    pub fn is_major_proof_e(
        m: &mut MetaM<'_>,
        rec_val: &RecursorVal,
        ind_val: &lean_types::lean::declaration::InductiveVal,
        rec_lvls: &List<Level>,
        major: Expr,
    ) -> MetaResult<bool> {
        super::is_major_proof(m, rec_val, ind_val, rec_lvls, &major)
    }

    pub fn is_wf_rec_e(n: &Name) -> bool {
        super::is_wf_rec(n)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.whnfMatcher", boxed)]
    pub fn whnf_matcher_e(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::whnf_matcher(m, e)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.whnfDelayedAssigned?", boxed)]
    pub fn whnf_delayed_assigned_q_e(
        m: &mut MetaM<'_>,
        f2: &Expr,
        e: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(
            super::whnf_delayed_assigned_q(m, f2, &e)?,
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.whnfCore.go", boxed)]
    pub fn whnf_core_go_e(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::whnf_core_go(m, e)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.smartUnfoldingReduce?.go", boxed)]
    pub fn smart_unfolding_reduce_go_e(
        m: &mut lean_types::monad::SmartUnfoldingM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let mut cache = super::SuCache::new();
        Ok(lean_types::Option::from_option(super::su_go(
            m.inner_mut(),
            &mut cache,
            &e,
        )?))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.WHNF.0.Lean.Meta.smartUnfoldingReduce?.goMatch",
        boxed
    )]
    pub fn smart_unfolding_reduce_go_match_e(
        m: &mut lean_types::monad::SmartUnfoldingM<'_>,
        e: &Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let mut cache = super::SuCache::new();
        Ok(lean_types::Option::from_option(super::su_go_match(
            m.inner_mut(),
            &mut cache,
            e,
        )?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.isProjInst", boxed, red_arg(x0, x4 borrowed, void), red_arg_boxed)]
    pub fn is_proj_inst_e(m: &mut MetaM<'_>, n: Name) -> MetaResult<bool> {
        Ok(super::is_proj_inst(m, &n))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.unfoldDefault", boxed)]
    pub fn unfold_default_e(
        m: &mut MetaM<'_>,
        f_info: &ConstantInfo,
        us: List<Level>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::unfold_default(
            m, f_info, &us, &e,
        )?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.useWHNFCache", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
    pub fn use_whnf_cache_e(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
        Ok(super::use_whnf_cache(m, e))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.isRecStuck?", boxed)]
    pub fn is_rec_stuck_q_e(
        m: &mut MetaM<'_>,
        rec_val: &RecursorVal,
        rec_args: &LArray<Expr>,
    ) -> MetaResult<lean_types::Option<MVarId>> {
        let args: Vec<Expr> = rec_args.iter().cloned().collect();
        Ok(lean_types::Option::from_option(super::is_rec_stuck_q(
            m, rec_val, &args,
        )?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.isQuotRecStuck?", boxed)]
    pub fn is_quot_rec_stuck_q_e(
        m: &mut MetaM<'_>,
        rec_val: &lean_types::lean::declaration::QuotVal,
        rec_args: &LArray<Expr>,
    ) -> MetaResult<lean_types::Option<MVarId>> {
        let args: Vec<Expr> = rec_args.iter().cloned().collect();
        Ok(lean_types::Option::from_option(super::is_quot_rec_stuck_q(
            m, rec_val, &args,
        )?))
    }

    use lean_obj::closure::Closure;

    #[lean_obj::lean_export("Lean.Meta.mkProjFn", boxed, red_arg(x0, x1, x2 borrowed, x3, x4, x6 borrowed, void), red_arg_boxed)]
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
    #[lean_obj::lean_export("Lean.Meta.mkSmartUnfoldingNameFor")]
    pub fn mk_smart_unfolding_name_for(n: Name) -> Name {
        super::mk_smart_unfolding_name_for(&n)
    }
    #[lean_obj::lean_export("Lean.Meta.hasSmartUnfoldingDecl", boxed)]
    pub fn has_smart_unfolding_decl(
        env: lean_types::lean::environment::LeanEnvironment,
        n: Name,
    ) -> bool {
        crate::env::environment::contains(env, super::mk_smart_unfolding_name_for(&n), true)
    }
    #[lean_obj::lean_export("Lean.Meta.markSmartUnfoldingMatch")]
    pub fn mark_smart_unfolding_match(e: Expr, inputs: Nat) -> Expr {
        super::mark_smart_unfolding_match_imp(e, inputs)
    }
    #[lean_obj::lean_export("Lean.Meta.smartUnfoldingMatch?")]
    pub fn smart_unfolding_match_q(e: Expr) -> lean_types::Option<Expr> {
        let e = &e;
        lean_types::Option::from_option(super::smart_unfolding_match_q(e))
    }
    #[lean_obj::lean_export("Lean.Meta.markSmartUnfoldingMatchAlt")]
    pub fn mark_smart_unfolding_match_alt(e: Expr) -> Expr {
        crate::data::vocab::expr3::mk_annotation(N_SUNFOLD_MATCH_ALT.get().clone(), e)
    }
    #[lean_obj::lean_export("Lean.Meta.smartUnfoldingMatchAlt?", boxed)]
    pub fn smart_unfolding_match_alt_q(e: &Expr) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(super::smart_unfolding_match_alt_q(e))
    }
    #[lean_obj::lean_export("Lean.Meta.isAuxDef", boxed, red_arg(x0, x4 borrowed, void), red_arg_boxed)]
    pub fn is_aux_def(m: &mut MetaM<'_>, n: Name) -> MetaResult<bool> {
        Ok(super::is_aux_def(m, &n))
    }
    #[lean_obj::lean_export("Lean.Meta.reduceBinNatOp", boxed)]
    pub fn reduce_bin_nat_op(
        m: &mut MetaM<'_>,
        f: lean_obj::Obj,
        a: Expr,
        b: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let g = move |x: &Nat, y: &Nat| -> Nat {
            Nat::from_obj(Closure::cast_ref(&f).apply2(x.clone().into_obj(), y.clone().into_obj()))
        };
        Ok(lean_types::Option::from_option(super::reduce_bin_nat_op(
            m, &g, &a, &b,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.reducePow", boxed)]
    pub fn reduce_pow(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::reduce_pow(
            m, &a, &b,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.reduceBinNatPred", boxed)]
    pub fn reduce_bin_nat_pred(
        m: &mut MetaM<'_>,
        f: lean_obj::Obj,
        a: Expr,
        b: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let g = move |x: &Nat, y: &Nat| -> bool {
            Closure::cast_ref(&f)
                .apply2(x.clone().into_obj(), y.clone().into_obj())
                .unbox()
                == Some(1)
        };
        Ok(lean_types::Option::from_option(super::reduce_bin_nat_pred(
            m, &g, &a, &b,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.whnfHeadPred", boxed)]
    pub fn whnf_head_pred(m: &mut MetaM<'_>, e: Expr, pred: lean_obj::Obj) -> MetaResult<Expr> {
        let c = Closure::from_obj(pred);
        super::whnf_head_pred(m, e, &mut |m, x| {
            let r = c
                .call(m, vec![x.clone().into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            Ok(r.unbox() == Some(1))
        })
    }
    #[lean_obj::lean_export("Lean.Meta.reduceProjOf?", boxed)]
    pub fn reduce_proj_of_q(
        m: &mut MetaM<'_>,
        e: Expr,
        p: lean_obj::Obj,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let r = super::reduce_proj_of_q(m, &e, |n| {
            Closure::cast_ref(&p).apply1(n.clone().into_obj()).unbox() == Some(1)
        })?;
        Ok(lean_types::Option::from_option(r))
    }
    use super::*;

    fn rmr(r: ReduceMatcherResult) -> lean_types::lean::meta::whnf::ReduceMatcherResult {
        use lean_types::lean::meta::whnf::ReduceMatcherResult as R;
        match r {
            ReduceMatcherResult::Reduced(e) => R::reduced(e),
            ReduceMatcherResult::Stuck(e) => R::stuck(e),
            ReduceMatcherResult::NotMatcher => R::not_matcher(),
            ReduceMatcherResult::PartialApp => R::partial_app(),
        }
    }

    fn opt<T: Value>(o: Option<T>) -> lean_types::Option<T> {
        lean_types::Option::from_option(o)
    }

    /// `whnfImp e` (`@[export lean_whnf]`).
    #[lean_obj::lean_export("Lean.Meta.whnfImp", symbol = "lean_whnf", boxed)]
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
        super::reduce_matcher_q(m, e).map(rmr)
    }

    /// `getStuckMVar? e`.
    #[lean_obj::lean_export("Lean.Meta.getStuckMVar?", boxed)]
    pub fn get_stuck_mvar_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_types::Option<MVarId>> {
        super::get_stuck_mvar_q(m, &e).map(opt)
    }

    /// `smartUnfoldingReduce? e`.
    #[lean_obj::lean_export("Lean.Meta.smartUnfoldingReduce?", boxed)]
    pub fn smart_unfolding_reduce_q(
        m: &mut MetaM<'_>,
        e: Expr,
        args: &LArray<Expr>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let v: Vec<Expr> = args.iter().cloned().collect();
        super::smart_unfolding_reduce_q_args(m, &e, &v).map(opt)
    }

    /// `unfoldProjInst? e`.
    #[lean_obj::lean_export("Lean.Meta.unfoldProjInst?", boxed)]
    pub fn unfold_proj_inst_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_types::Option<Expr>> {
        super::unfold_proj_inst_q(m, &e).map(opt)
    }

    /// `unfoldProjInstWhenInstances? e`.
    #[lean_obj::lean_export("Lean.Meta.unfoldProjInstWhenInstances?", boxed)]
    pub fn unfold_proj_inst_when_instances_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        super::unfold_proj_inst_when_instances_q(m, &e).map(opt)
    }

    /// `reduceNat? e`.
    #[lean_obj::lean_export("Lean.Meta.reduceNat?", boxed)]
    pub fn reduce_nat_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_types::Option<Expr>> {
        super::reduce_nat_q(m, &e).map(opt)
    }

    /// `reduceRecMatcher? e`.
    #[lean_obj::lean_export("Lean.Meta.reduceRecMatcher?", boxed)]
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

    /// `whnfCoreUnfoldingAnnotations e`.
    #[lean_obj::lean_export("Lean.Meta.whnfCoreUnfoldingAnnotations", boxed)]
    pub fn whnf_core_unfolding_annotations(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::whnf_core_unfolding_annotations(m, e)
    }

    /// `projectCore? e i`.
    #[lean_obj::lean_export("Lean.Meta.projectCore?", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn project_core_q(
        m: &mut MetaM<'_>,
        e: Expr,
        i: &Nat,
    ) -> MetaResult<lean_types::Option<Expr>> {
        super::project_core_q(m, e, nat_usize(i)).map(opt)
    }

    /// `project? e i`.
    #[lean_obj::lean_export("Lean.Meta.project?", boxed)]
    pub fn project_q(m: &mut MetaM<'_>, e: Expr, i: &Nat) -> MetaResult<lean_types::Option<Expr>> {
        super::project_q(m, e, nat_usize(i)).map(opt)
    }

    /// `reduceProj? e`.
    #[lean_obj::lean_export("Lean.Meta.reduceProj?", boxed)]
    pub fn reduce_proj_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_types::Option<Expr>> {
        super::reduce_proj_q(m, &e).map(opt)
    }

    /// `expandLet e vs zetaHave`.
    #[lean_obj::lean_export("Lean.Meta.expandLet", boxed)]
    pub fn expand_let(e: &Expr, vs: LArray<Expr>, zeta_have: bool) -> Expr {
        super::expand_let(e, vs.iter().cloned().collect(), zeta_have)
    }

    /// `consumeUnusedLet e consumeNondep`.
    #[lean_obj::lean_export("Lean.Meta.consumeUnusedLet", boxed)]
    pub fn consume_unused_let(e: &Expr, consume_nondep: bool) -> Expr {
        super::consume_unused_let(e, consume_nondep)
    }

    /// `e.toCtorIfLit`.
    #[lean_obj::lean_export("Lean.Expr.toCtorIfLit", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn to_ctor_if_lit(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::to_ctor_if_lit(m, e)
    }
}

fn limbs_of(a: &Nat) -> Vec<u64> {
    match a.limbs() {
        Some(l) => l.to_vec(),
        None => vec![a.to_u64().expect("a small number")],
    }
}

fn nat_bitwise(a: &Nat, b: &Nat, op: fn(u64, u64) -> u64) -> Nat {
    if let (Some(x), Some(y)) = (a.to_u64(), b.to_u64()) {
        return Nat::from_u64(op(x, y));
    }
    let (la, lb) = (limbs_of(a), limbs_of(b));
    let v: Vec<u64> = (0..la.len().max(lb.len()))
        .map(|i| {
            op(
                la.get(i).copied().unwrap_or(0),
                lb.get(i).copied().unwrap_or(0),
            )
        })
        .collect();
    Nat::from_limbs(&v)
}

/// `Nat.land`.
fn nat_land(a: &Nat, b: &Nat) -> Nat {
    nat_bitwise(a, b, |x, y| x & y)
}

/// `Nat.lor`.
pub(crate) fn nat_lor(a: &Nat, b: &Nat) -> Nat {
    nat_bitwise(a, b, |x, y| x | y)
}

/// Returns `mask ||| (1 <<< bit)` for any `bit` index.
pub(crate) fn nat_set_bit(mask: &Nat, bit: usize) -> Nat {
    let limb_idx = bit / 64;
    let mut limbs = vec![0u64; limb_idx + 1];
    limbs[limb_idx] = 1u64 << (bit % 64);
    let bit_nat = Nat::from_limbs(&limbs);
    nat_lor(mask, &bit_nat)
}

/// `Nat.xor`.
fn nat_xor(a: &Nat, b: &Nat) -> Nat {
    nat_bitwise(a, b, |x, y| x ^ y)
}

/// `Nat.shiftRight`.
fn nat_shift_right(a: &Nat, b: &Nat) -> Nat {
    let Some(s) = b.to_u64() else {
        return Nat::small(0);
    };
    if let Some(x) = a.to_u64() {
        return Nat::from_u64(if s >= 64 { 0 } else { x >> s });
    }
    let l = limbs_of(a);
    let (k, r) = ((s / 64) as usize, (s % 64) as u32);
    if k >= l.len() {
        return Nat::small(0);
    }
    let v: Vec<u64> = (k..l.len())
        .map(|i| {
            let lo = l[i] >> r;
            let hi = if r == 0 {
                0
            } else {
                l.get(i + 1).map_or(0, |h| h << (64 - r))
            };
            lo | hi
        })
        .collect();
    Nat::from_limbs(&v)
}
