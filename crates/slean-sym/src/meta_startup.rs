//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.BVDecide.Attr

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "BVDecide", "Attr"];
    namespace ["Lean", "Meta", "Tactic", "BVDecide"];
    init_fn_meta_tactic_bv_uf = 1024257597: "Meta.Tactic.bv.uf", false;
    init_fn_meta_tactic_bv = 3575118154: "Meta.Tactic.bv", false;
    init_fn_meta_tactic_sat = 921759773: "Meta.Tactic.sat", false;
}

/// `builtin_initialize … ← registerSimpAttr `int_toBitVec_meta` (Lean.Meta.Tactic.BVDecide.Attr): its `initFn`.
pub fn init_fn_int_to_bit_vec_meta_simp_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        lean_obj::Shared::new(slean_core::rt::names::name(&["int_toBitVec_meta"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(
            "meta simp theorems used to convert UIntX/IntX statements into BitVec ones",
        ))
        .into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Meta",
            "Tactic",
            "BVDecide",
            "metaIntToBitVecExt",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

// ---- Reserved-name actions: they live in a global ref (outside the environment), so they are
// Rust closures, built `Shared`.

type CoreR<T> = Result<T, lean_types::lean::exception::Exception>;

/// `registerReservedNameAction act` (`act : Name → CoreM Bool`).
#[allow(dead_code)]
fn register_reserved_name_action(
    act: impl Fn(&mut lean_types::monad::CoreM<'_>, lean_types::init::prelude::Name) -> CoreR<bool>
    + Send
    + Sync
    + 'static,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let c = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
        vec![],
        1,
        move |c, _, mut args| {
            let n = lean_types::init::prelude::Name::from_obj(args.pop().expect("the name"));
            act(c, n)
                .map(|b| lean_obj::Obj::boxed(b as usize))
                .map_err(lean_obj::Value::into_obj)
        },
    );
    lean_calls::lean::reserved_name_action::register_reserved_name_action(
        lean_obj::Shared::new(c.into_obj()).into_inner(),
    )
}

/// `MetaM.run' x` (the default context and state).
#[allow(dead_code)]
fn run_meta<T>(
    c: &mut lean_types::monad::CoreM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> CoreR<T>,
) -> CoreR<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = lean_calls::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = lean_calls::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, c.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

const MATCH_EQ_COND_SUFFIX: &str = "eq_cond_enumToBitVec";

/// Normalize.Enums' predicate (`_lam_0`): a realized name of a supported suffix, a match
/// condition only for a matcher.
pub fn bv_enums_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    let env = lean_types::lean::environment::LeanEnvironment::from_obj(env);
    let n = lean_types::init::prelude::Name::from_obj(n);
    let Some((decl, suffix)) = crate::bv_decide::normalize::enums::is_realized_name_q(&env, &n)
    else {
        return 0;
    };
    if suffix.as_str() == MATCH_EQ_COND_SUFFIX {
        lean_calls::lean::meta::r#match::matcher_info::is_matcher_core(env, decl) as u8
    } else {
        1
    }
}

/// `isEnumType declName` at `CoreM` (Lean/MonadEnv.lean): an inductive type, not a
/// proposition, one type former, no indices or parameters, constructors without fields, neither
/// recursive nor unsafe.
fn is_enum_type_core(
    c: &mut lean_types::monad::CoreM<'_>,
    n: &lean_types::init::prelude::Name,
) -> CoreR<bool> {
    use lean_types::ListApi as _;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
    };
    let ci = slean_core::rt::monad_env::get_const_info(c, n.clone())?;
    let ConstantInfoView::InductInfo { val: info } = ci.view() else {
        return Ok(false);
    };
    let info = info.clone();
    let ty = info.to_constant_val().r#type().clone();
    let is_prop = matches!(
        ty.view(),
        lean_types::lean::expr::ExprView::Sort { u }
            if matches!(u.view(), lean_types::lean::level::LevelView::Zero)
    );
    let small = |x: &lean_obj::Nat| x.to_small();
    let type_formers = info.all().iter().count() + small(info.num_nested()).unwrap_or(usize::MAX);
    if is_prop
        || type_formers != 1
        || small(info.num_indices()) != Some(0)
        || small(info.num_params()) != Some(0)
        || info.ctors().iter().next().is_none()
        || info.is_rec()
        || info.is_unsafe()
    {
        return Ok(false);
    }
    for ctor in info.ctors().iter() {
        let ci = slean_core::rt::monad_env::get_const_info(c, ctor.clone())?;
        let ConstantInfoView::CtorInfo { val } = ci.view() else {
            return Ok(false);
        };
        if small(val.num_fields()) != Some(0) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Normalize.Enums' `builtin_initialize registerReservedNamePredicate …`: its `initFn`.
pub fn init_fn_bv_enums_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::resolve_name::register_reserved_name_predicate(
        lean_obj::Shared::new(lean_obj::Value::into_obj(bv_enums_predicate_pap())).into_inner(),
    )
}

/// Normalize.Enums' action: a matcher's `eq_cond_enumToBitVec` lemma, or an enum type's
/// `enumToBitVec`, `eq_iff_enumToBitVec_eq` or `enumToBitVec_le`, realized.
pub fn init_fn_bv_enums_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use crate::bv_decide::normalize::enums as en;
    register_reserved_name_action(|c, name| {
        let env = slean_core::rt::core_m::CoreOps::env(c);
        let Some((p, s)) = en::is_realized_name_q(&env, &name) else {
            return Ok(false);
        };
        let s = s.as_str().to_string();
        if s == MATCH_EQ_COND_SUFFIX {
            if lean_calls::lean::meta::r#match::matcher_info::is_matcher_core(env, p.clone()) {
                run_meta(c, |m| en::get_match_eq_cond_for(m, &p))?;
                return Ok(true);
            }
            return Ok(false);
        }
        if !is_enum_type_core(c, &p)? {
            return Ok(false);
        }
        match s.as_str() {
            "enumToBitVec" => run_meta(c, |m| en::get_enum_to_bit_vec_for(m, &p))?,
            "eq_iff_enumToBitVec_eq" => {
                run_meta(c, |m| en::get_eq_iff_enum_to_bit_vec_eq_for(m, &p))?
            }
            "enumToBitVec_le" => run_meta(c, |m| en::get_enum_to_bit_vec_le_for(m, &p))?,
            _ => return Ok(false),
        };
        Ok(true)
    })
}

lean_obj::import! {
    pap fn bv_enums_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Normalize_Enums_0__Lean_Meta_Tactic_BVDecide_Normalize_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Normalize_Enums_4181078009____hygCtx___hyg_2____boxed" / 2;
}
