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

<<<<<<< branch
fn option_flags(m: &MetaM<'_>) -> u16 {
    lean_types::lean::core_m::ContextApi::option_flags(m.inner().ctx())
}

||||||| base
fn option_flags(m: &MetaM<'_>) -> u16 {
    crate::core::rt::compat::core_ctx_option_flags(m.inner().ctx())
}

=======
>>>>>>> main
fn transparency(m: &MetaM<'_>) -> TransparencyMode {
    m.transparency()
}

fn tag(e: &Expr) -> u8 {
    e.as_obj().tag().unwrap_or(u8::MAX)
}

fn const_name(e: &Expr) -> Option<&Name> {
    match e.view() {
        ExprView::Const { decl_name, .. } => Some(decl_name),
        _ => None,
    }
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

/// `getFirstCtor d`.
fn get_first_ctor(m: &MetaM<'_>, d: &Name) -> Option<Name> {
    find_with(m, d, |ci| match ci?.view() {
        ConstantInfoView::InductInfo { val } => val.ctors().iter().next().cloned(),
        _ => None,
    })
}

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

/// `toCtorWhenStructure recVal major`: `major` eta-expanded into its structure's constructor,
/// for a large-eliminating recursor of a non-recursive structure (no eta for a non-singleton
/// proposition, as in the kernel: a recursor whose block's first type has as many universes as
/// the recursor does not eliminate into large types).
fn to_ctor_when_structure(
    m: &mut MetaM<'_>,
    rec_val: &RecursorVal,
    major: Expr,
) -> MetaResult<Expr> {
    let induct_name = &get_major_induct(rec_val);
    if !crate::meta::meta_basic::exports::use_eta_struct(m, induct_name)? {
        return Ok(major);
    }
    if !crate::env::structure::is_non_rec_structure(m.env(), induct_name.clone()) {
        return Ok(major);
    }
    if crate::meta::dec_level::exports::is_constructor_app_q(m, major.clone())?
        .get()
        .is_some()
    {
        return Ok(major);
    }
    // `recVal.all.head!`: the block's first type.
    let non_nested = rec_val.all().iter().next().cloned().unwrap_or_else(|| {
        lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(Name::anonymous()),
            LString::new("PANIC at List.head! Init.Data.List.BasicAux:80:12: empty list"),
        )
    });
    let non_nested_lps = crate::meta::imports::get_const_val_ref(m, &non_nested)?
        .level_params()
        .iter()
        .count();
    if rec_val.to_constant_val().level_params().iter().count() == non_nested_lps {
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
<<<<<<< branch
    let ctor_info = crate::meta_match::constructions::get_const_info_ctor(m, &ctor_name)?;
||||||| base
    let ctor_info = match find_with(m, &ctor_name, |ci| match ci.map(|c| c.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => Some(val.clone()),
        _ => None,
    }) {
        Some(v) => v,
        None => {
            return crate::meta::whnf::exports::to_ctor_when_structure_e(
                m,
                induct_name.clone(),
                major,
            );
        }
    };
=======
    let ctor_info = match find_with(m, &ctor_name, |ci| match ci.map(|c| c.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => Some(val.clone()),
        _ => None,
    }) {
        Some(v) => v,
        None => {
            return to_ctor_when_structure(m, induct_name, major);
        }
    };
>>>>>>> main
    let args = major_type.get_app_args();
    let np = nat_usize(ctor_info.num_params()).min(args.len());
    let params = &args[..np];
    let mut result = mk_app_n(Expr::r#const(ctor_name, us.clone()), params);
    for i in 0..nat_usize(ctor_info.num_fields()) {
        result = Expr::app(result, mk_proj_fn(m, &ctor_info, &us, params, i, &major));
    }
    Ok(result)
}

<<<<<<< branch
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
    rec_lvls: &List<Level>,
    major: &Expr,
) -> MetaResult<bool> {
    use crate::meta::infer_type::LBool;
    match crate::meta::infer_type::is_proof_quick(m, major)? {
        LBool::True => Ok(true),
        LBool::False => Ok(false),
        LBool::Undef => {
            let ind_info = crate::meta::imports::get_const_val_ref(m, &get_major_induct(rec_val))?;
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
fn reduce_rec(
    m: &mut MetaM<'_>,
    rec_val: &RecursorVal,
    rec_lvls: &List<Level>,
    rec_args: &[Expr],
) -> MetaResult<Option<Expr>> {
    let major_idx = get_major_idx(rec_val);
    if major_idx >= rec_args.len() {
        return Ok(None);
    }
    let major = rec_args[major_idx].clone();
    // A proof major premise is left as it is (its value cannot select a rule).
    let mut major = if is_wf_rec(rec_val.to_constant_val().name())
        && transparency(m) == TransparencyMode::Default
    {
        with_transparency(m, TransparencyMode::All, |m| whnf_imp(m, major))?
    } else if !is_major_proof(m, rec_val, rec_lvls, &major)? {
        whnf_imp(m, major)?
    } else {
        major
    };
    if rec_val.k() {
        major = to_ctor_when_k(m, rec_val, major)?;
    }
    major = to_ctor_if_lit(m, major)?;
    major = crate::meta::whnf::exports::cleanup_nat_offset_major(m, major)?;
    major = to_ctor_when_structure(m, rec_val, major)?;
    let Some(rule) = get_rec_rule_for(rec_val, &major) else {
        return Ok(None);
    };
    let major_args = major.get_app_args();
    let lps = rec_val.to_constant_val().level_params();
    if !same_len(rec_lvls, lps) {
        return Ok(None);
    }
    let rhs = lean::expr_instantiate_level_params(rule.rhs(), lps, rec_lvls);
    let n = nat_usize(rec_val.num_params())
        + nat_usize(rec_val.num_motives())
        + nat_usize(rec_val.num_minors());
    let rhs = lean::mk_app_range(rhs, 0, n, rec_args);
    let nfields = nat_usize(rule.nfields());
    let nparams = major_args.len().saturating_sub(nfields);
    let rhs = lean::mk_app_range(rhs, nparams, major_args.len(), &major_args);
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

||||||| base
/// `isWFRec declName`.
fn is_wf_rec(n: &Name) -> bool {
    n == N_ACC_REC.get() || n == N_WF_REC.get()
}

/// `reduceRec recVal recLvls recArgs failK successK`: the reduct, or `none` for `failK`.
fn reduce_rec(
    m: &mut MetaM<'_>,
    rec_val: &RecursorVal,
    rec_lvls: &List<Level>,
    rec_args: &[Expr],
) -> MetaResult<Option<Expr>> {
    let major_idx = get_major_idx(rec_val);
    if major_idx >= rec_args.len() {
        return Ok(None);
    }
    let major = rec_args[major_idx].clone();
    let mut major = if is_wf_rec(rec_val.to_constant_val().name())
        && transparency(m) == TransparencyMode::Default
    {
        with_transparency(m, TransparencyMode::All, |m| whnf_imp(m, major))?
    } else {
        whnf_imp(m, major)?
    };
    if rec_val.k() {
        major = to_ctor_when_k(m, rec_val, major)?;
    }
    major = to_ctor_if_lit(m, major)?;
    major = crate::meta::whnf::exports::cleanup_nat_offset_major(m, major)?;
    // v4.37's `toCtorWhenStructure` takes the recursor (held there).
    major = to_ctor_when_structure(m, &get_major_induct(rec_val), major)?;
    let Some(rule) = get_rec_rule_for(rec_val, &major) else {
        return Ok(None);
    };
    let major_args = major.get_app_args();
    let lps = rec_val.to_constant_val().level_params();
    if !same_len(rec_lvls, lps) {
        return Ok(None);
    }
    let rhs = lean::expr_instantiate_level_params(rule.rhs(), lps, rec_lvls);
    let n = nat_usize(rec_val.num_params())
        + nat_usize(rec_val.num_motives())
        + nat_usize(rec_val.num_minors());
    let rhs = lean::mk_app_range(rhs, 0, n, rec_args);
    let nfields = nat_usize(rule.nfields());
    let nparams = major_args.len().saturating_sub(nfields);
    let rhs = lean::mk_app_range(rhs, nparams, major_args.len(), &major_args);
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

=======
>>>>>>> main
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

<<<<<<< branch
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
                    match head_const(m, decl_name) {
                        HeadConst::Other => true,
                        // `whnf` (`!core`) on an application headed by a missing constant must
                        // reach `MetaCtx::delta` so `getUnfoldableConst?` throws `Unknown constant`
                        // when hidden by `is_exporting`.
                        HeadConst::Missing if core => true,
                        HeadConst::Defn if core => {
                            m.with_env_ref(|env| lean::get_matcher_info_q(env, decl_name).is_none())
                                && !is_aux_def(m, decl_name)
                        }
                        _ => false,
                    }
                }
                _ => false,
            }
        }
        _ => false,
    }
}

/// `whnfCore e`.
pub fn whnf_core(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    whnf_easy_cases(m, e, &mut |m, e| {
        if is_tracing_enabled_for(m.inner(), C_WHNF.get()) {
            trace(m, C_WHNF.get(), |_| m!(e.clone()))?;
        }
        if is_trivially_whnf_after_easy(m, &e, true) {
            return Ok(e);
        }
        match crate::meta::whnf_shadow::whnf_native(m, &e, true)? {
            Some(r) => Ok(r),
            None => whnf_core_entry(m, e),
        }
    })
}

fn whnf_core_entry(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    whnf_core_go(m, e)
}

fn whnf_core_go(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    whnf_easy_cases(m, e, &mut |m, e| whnf_core_hard(m, e))
}

fn whnf_core_hard(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    trace(m, C_WHNF.get(), |_| m!(e.clone()))?;
||||||| base
/// `whnfCore e`.
pub fn whnf_core(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    crate::meta::whnf_shadow::whnf_core(m, e, whnf_core_entry)
}

fn whnf_core_entry(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    // Held on v4.37 (its `reduceRec` and `toCtorWhenStructure` changed there): Rust callers reach
    // the compiled original.
    whnf_core_go(m, e)
}

fn whnf_core_go(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    whnf_easy_cases(m, e, &mut |m, e| whnf_core_hard(m, e))
}

fn whnf_core_hard(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    trace(m, C_WHNF.get(), |_| m!(e.clone()))?;
=======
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
>>>>>>> main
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
                    match head_const(m, decl_name) {
                        HeadConst::Other => true,
                        // `whnf` (`!core`) on an application headed by a missing constant must
                        // reach `MetaCtx::delta` so `getUnfoldableConst?` throws `Unknown constant`
                        // when hidden by `is_exporting`.
                        HeadConst::Missing if core => true,
                        HeadConst::Defn if core => {
                            m.with_env_ref(|env| lean::get_matcher_info_q(env, decl_name).is_none())
                                && !is_aux_def(m, decl_name)
                        }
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

<<<<<<< branch
            if let Some(reduced) = reduce_smart_unfolding_cond_q(m, e)? {
                return su_go(m, &reduced);
            }

            let Some(f) = su_go(m, r#fn)? else {
                return Ok(None);
            };
            let Some(a) = su_go(m, arg)? else {
                return Ok(None);
            };
            Ok(Some(Expr::app(f, a)))
        }
        ExprView::Proj { r#struct, .. } => {
            let Some(s) = su_go(m, r#struct)? else {
                return Ok(None);
            };
            Ok(Some(e.update_proj(s)))
        }
        ExprView::Mdata { expr, .. } => {
            if let Some(mm) = smart_unfolding_match_q(e) {
                su_go_match(m, &mm)
            } else {
                let Some(b) = su_go(m, expr)? else {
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

fn su_go_match(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    loop {
        match reduce_matcher_q(m, e)? {
            ReduceMatcherResult::Reduced(r) => {
                return if let Some(alt) = smart_unfolding_match_alt_q(&r) {
                    Ok(Some(alt))
                } else {
                    su_go(m, &r)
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
                    let Some(e1) =
                        delta_beta_definition(m, &f_aux_info, f_lvls, &get_app_rev_args(e), true)?
                    else {
                        return Ok(None);
                    };
                    let r = smart_unfolding_reduce_q(m, &e1)?;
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
||||||| base
            let Some(f) = su_go(m, r#fn)? else {
                return Ok(None);
            };
            let Some(a) = su_go(m, arg)? else {
                return Ok(None);
            };
            Ok(Some(Expr::app(f, a)))
        }
        ExprView::Proj { r#struct, .. } => {
            let Some(s) = su_go(m, r#struct)? else {
                return Ok(None);
            };
            Ok(Some(e.update_proj(s)))
        }
        ExprView::Mdata { expr, .. } => {
            if let Some(mm) = smart_unfolding_match_q(e) {
                su_go_match(m, &mm)
            } else {
                let Some(b) = su_go(m, expr)? else {
                    return Ok(None);
                };
                Ok(Some(e.update_mdata(b)))
            }
        }
        _ => Ok(Some(e.clone())),
    }
}

fn su_go_match(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    loop {
        match reduce_matcher_q(m, e)? {
            ReduceMatcherResult::Reduced(r) => {
                return if let Some(alt) = smart_unfolding_match_alt_q(&r) {
                    Ok(Some(alt))
                } else {
                    su_go(m, &r)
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
            let Some(e) = delta_beta_definition(m, f_info, us, &get_app_rev_args(e), false)? else {
                return Ok(None);
            };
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
                    let Some(e1) =
                        delta_beta_definition(m, &f_aux_info, f_lvls, &get_app_rev_args(e), true)?
                    else {
                        return Ok(None);
                    };
                    // Held on v4.37, whose `smartUnfoldingReduce?.go` also selects the branch of a
                    // `Bool.and`/`or`/`cond`/`ite`/`dite` whose condition reduces
                    // (`reduceSmartUnfoldingCond?`): the compiled original runs there.
                    let r = smart_unfolding_reduce_q(m, &e1)?;
                    let Some(r) = r else {
                        return Ok(None);
                    };
                    let Some(rec_arg_pos) = crate::sym::elab::pre_definition::structural::eqns::entry_get_structural_rec_arg_pos_imp_q(
                        m.inner_mut(),
                        f_name.clone(),
                    )?
                    .get()
                    .cloned() else {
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
=======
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
>>>>>>> main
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
<<<<<<< branch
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
||||||| base
    // Held on v4.37 (its `reduceRec` changed there): Rust callers reach the compiled original.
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
=======
    crate::meta::arena::reduce_rec_matcher_native(m, e)
>>>>>>> main
}

// ---------------------------------------------------------------------------------------------
// `Nat` literals.

<<<<<<< branch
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

||||||| base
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
                } else if fname == N_NAT_SHIFT_LEFT.get() {
                    Some(lean_obj::Nat::shiftl)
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

=======
>>>>>>> main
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

<<<<<<< branch
/// `modify fun s => { s with cache.whnf := s.cache.whnf.insert key r }`.
fn cache_insert(m: &mut MetaM<'_>, key: ExprConfigCacheKey, r: &Expr) {
    let r2 = r.clone();
    lean::modify_meta_cache_field(
        m,
        lean::CACHE_WHNF,
        |w: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
            ExprConfigCacheKey,
            Expr,
        >| w.insert(key, r2),
    );
||||||| base
/// `cache useCache e r`.
fn cache(m: &mut MetaM<'_>, use_cache: bool, e: &Expr, r: Expr) -> MetaResult<Expr> {
    if use_cache {
        let key = whnf_cache_key(m, e);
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
    Ok(r)
=======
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
>>>>>>> main
}

/// `whnfImp e` (`@[export lean_whnf]`, Stage 5C): runs natively on `slean-meta-arena::Checker::whnf`
/// behind the O(1) `whnf_easy_cases` + non-reducible head + `Meta.State.cache.whnf` fast door;
/// the superseded Obj `whnf_imp_go` engine and `whnf_memo` are deleted (spec 006 FR11, spec 027).
pub fn whnf_imp(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
<<<<<<< branch
    match crate::meta::whnf_shadow::whnf_native(m, &e, false)? {
        Some(r) => Ok(r),
        None => whnf_imp_go(m, e),
    }
}

fn whnf_imp_go(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    {
        m.with_inc_rec_depth(|m| {
            whnf_easy_cases(m, e, &mut |m, e| {
                if !use_whnf_cache(m, &e) {
                    return whnf_uncached(m, e);
||||||| base
    crate::meta::whnf_shadow::whnf(m, e, |m, e| crate::meta::whnf_memo::whnf(m, e, whnf_imp_go))
}

fn whnf_imp_go(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    {
        m.with_inc_rec_depth(|m| {
            whnf_easy_cases(m, e, &mut |m, e| {
                let use_cache = use_whnf_cache(m, &e);
                if use_cache {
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
=======
    m.with_inc_rec_depth(|m| {
        whnf_easy_cases(m, e, &mut |m, e| {
            if is_trivially_whnf_after_easy(m, &e, false) {
                return Ok(e);
            }
            let use_cache = use_whnf_cache(m, &e);
            if use_cache {
                let key = whnf_cache_key(m, &e);
                if let Some(r) = m.with_state(|s| s.cache().whnf().find(&key).cloned()) {
                    return Ok(r);
>>>>>>> main
                }
<<<<<<< branch
                // One key for the lookup and the insertion: the configuration does not change in
                // between.
                let key = whnf_cache_key(m, &e);
                let found = m.with_state(|s| s.cache().whnf().find(&key).cloned());
                if let Some(r) = found {
                    return Ok(r);
                }
                let r = whnf_uncached(m, e)?;
                cache_insert(m, key, &r);
                Ok(r)
            })
||||||| base
                let e0 = e.clone();
                with_trace_node(
                    m,
                    C_WHNF.get(),
                    default_trace_result,
                    |_, _| Ok(m!("Non-easy whnf: ", e0.clone())),
                    |m| {
                        m.check_system("whnf")?;
                        let e1 = whnf_core(m, e.clone())?;
                        if let Some(v) = reduce_nat_q(m, &e1)? {
                            return cache(m, use_cache, &e, v);
                        }
                        match unfold_definition_q(m, &e1, false)? {
                            Some(e2) => {
                                let r = whnf_imp(m, e2)?;
                                cache(m, use_cache, &e, r)
                            }
                            None => cache(m, use_cache, &e, e1),
                        }
                    },
                    true,
                    "",
                )
            })
=======
            }
            let run = |m: &mut MetaM<'_>| -> MetaResult<Expr> {
                m.check_system("whnf")?;
                let r = crate::meta::arena::whnf_native(m, &e, false)?;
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
>>>>>>> main
        })
<<<<<<< branch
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
||||||| base
    }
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
=======
    })
>>>>>>> main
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
<<<<<<< branch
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
||||||| base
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

    /// `unfoldNestedDIte e` (private, CoreM, WHNF.lean:483): with a `dite` application inside
    /// (`e.find? (·.isAppOf ``dite)`), each `dite` constant replaced by its value at its
    /// universe levels (`Core.transform`'s pre-order: a replaced constant is not entered); else
    /// `e` itself. `getConstInfo ``dite` is slean-core's. The traversals are `Expr.find?` and
    /// `Expr.replace`'s ports (slean-leanobj's `for_each` and `replace`).
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.unfoldNestedDIte", boxed)]
    pub fn unfold_nested_d_ite(
        m: &mut lean_types::monad::CoreM<'_>,
        e: Expr,
    ) -> Result<Expr, lean_types::lean::exception::Exception> {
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
        let info = crate::core::rt::monad_env::get_const_info(m, N_DITE.get().clone())?;
        let f = Closure::from_fn_with(vec![info.into_obj()], 1, |caps, args| {
            let sub = Expr::from_obj(args.into_iter().next().expect("the replacement's argument"));
            match sub.view() {
                ExprView::Const { decl_name, us } if decl_name == N_DITE.get() => {
                    let info = lean_types::lean::declaration::ConstantInfo::cast_ref(&caps[0]);
                    let v = crate::env::environment::instantiate_value_level_params_bang(
                        info,
                        us.clone(),
                        true,
                    );
                    lean_types::Option::some(v).into_obj()
                }
                _ => lean_types::Option::<Expr>::none().into_obj(),
            }
        });
        Ok(slean_leanobj::replace::replace_expr(
            ::lean_obj::retype_ref(f.as_obj()),
            &e,
        ))
    }
=======
>>>>>>> main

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

    // The helpers' own entries (the module's sweep).

<<<<<<< branch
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
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.mkNullaryCtor", boxed, red_arg(x0, x1 borrowed, x5 borrowed, void), red_arg_boxed)]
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
        rec_val: RecursorVal,
        major: Expr,
    ) -> MetaResult<Expr> {
        super::to_ctor_when_k(m, &rec_val, major)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.toCtorWhenStructure", boxed)]
    pub fn to_ctor_when_structure_e(
        m: &mut MetaM<'_>,
        rec_val: RecursorVal,
        major: Expr,
    ) -> MetaResult<Expr> {
        super::to_ctor_when_structure(m, &rec_val, major)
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
        rec_val: RecursorVal,
        rec_lvls: &List<Level>,
        major: Expr,
    ) -> MetaResult<bool> {
        super::is_major_proof(m, &rec_val, rec_lvls, &major)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.isWFRec", boxed)]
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
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::su_go(m, &e)?))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.WHNF.0.Lean.Meta.smartUnfoldingReduce?.goMatch",
        boxed
    )]
    pub fn smart_unfolding_reduce_go_match_e(
        m: &mut MetaM<'_>,
        e: &Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::su_go_match(m, e)?))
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

||||||| base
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
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.mkNullaryCtor", boxed, red_arg(x0, x1 borrowed, x5 borrowed, void), red_arg_boxed)]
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
        rec_val: RecursorVal,
        major: Expr,
    ) -> MetaResult<Expr> {
        super::to_ctor_when_k(m, &rec_val, major)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.toCtorWhenStructure", boxed)]
    pub fn to_ctor_when_structure_e(
        m: &mut MetaM<'_>,
        induct_name: Name,
        major: Expr,
    ) -> MetaResult<Expr> {
        super::to_ctor_when_structure(m, &induct_name, major)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.isWFRec", boxed)]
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
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::su_go(m, &e)?))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.WHNF.0.Lean.Meta.smartUnfoldingReduce?.goMatch",
        boxed
    )]
    pub fn smart_unfolding_reduce_go_match_e(
        m: &mut MetaM<'_>,
        e: &Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::su_go_match(m, e)?))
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
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.cache", boxed, red_arg(x0, x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn cache_e(m: &mut MetaM<'_>, use_cache: bool, e: Expr, r: Expr) -> MetaResult<Expr> {
        super::cache(m, use_cache, &e, r)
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

=======
>>>>>>> main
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
                .call(m, vec![x.clone().into_obj()])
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
