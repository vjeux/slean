//! Startup code of this crate's Lean.Meta.* modules (Lean v4.33.1's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.BVDecide.Attr

#[allow(unused_imports)]
use crate::meta::startup::*;
crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "BVDecide", "Attr"];
    namespace ["Lean", "Meta", "Tactic", "BVDecide"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.3575118154._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_bv = 3575118154: "Meta.Tactic.bv", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.921759773._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_sat = 921759773: "Meta.Tactic.sat", false;
}

/// `builtin_initialize … ← registerSimpAttr `int_toBitVec_meta` (Lean.Meta.Tactic.BVDecide.Attr): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.2280756816._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_int_to_bit_vec_meta_simp_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::simp::attr::exports::register_simp_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(&["int_toBitVec_meta"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(
            "meta simp theorems used to convert UIntX/IntX statements into BitVec ones",
        ))
        .into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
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

const ENUM_TO_BIT_VEC_SUFFIX: &str = "enumToBitVec";
const EQ_IFF_ENUM_TO_BIT_VEC_EQ_SUFFIX: &str = "eq_iff_enumToBitVec_eq";
const ENUM_TO_BIT_VEC_LE_SUFFIX: &str = "enumToBitVec_le";
const MATCH_EQ_COND_SUFFIX: &str = "eq_cond_enumToBitVec";

/// Normalize.Enums' predicate (`_lam_0`): `p.s` for a supported suffix `s`, the match condition
/// only for a matcher `p`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.initFn._lam_0._@.Lean.Meta.Tactic.BVDecide.Normalize.Enums.3845294214._hygCtx._hyg.2",
    boxed
)]
pub fn bv_enums_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    use lean_types::init::prelude::NameView;
    let env = lean_types::lean::environment::LeanEnvironment::from_obj(env);
    let n = lean_types::init::prelude::Name::from_obj(n);
    let NameView::Str { pre: p, str: s } = n.view() else {
        return 0;
    };
    let s = s.as_str();
    (s == ENUM_TO_BIT_VEC_SUFFIX
        || s == EQ_IFF_ENUM_TO_BIT_VEC_EQ_SUFFIX
        || s == ENUM_TO_BIT_VEC_LE_SUFFIX
        || (s == MATCH_EQ_COND_SUFFIX
            && crate::meta_match::match_::matcher_info::exports::is_matcher_core(env, p.clone())))
        as u8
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
    let ci = crate::core::rt::monad_env::get_const_info(c, n.clone())?;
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
        let ci = crate::core::rt::monad_env::get_const_info(c, ctor.clone())?;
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.initFn._@.Lean.Meta.Tactic.BVDecide.Normalize.Enums.3845294214._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_bv_enums_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let p = bv_enums_predicate_pap();
    crate::env::resolve_name::register_builtin_reserved_name_predicate(lean_obj::Value::as_obj(&p));
    crate::env::resolve_name::register_reserved_name_predicate(
        lean_obj::Shared::new(lean_obj::Value::into_obj(p)).into_inner(),
    )
}

/// Normalize.Enums' action: an enum type's `enumToBitVec`, `eq_iff_enumToBitVec_eq` or
/// `enumToBitVec_le`, realized. (v4.35.0's matcher branch, for `eq_cond_enumToBitVec`, is
/// unreachable: its guard returns `false` for that suffix first.)
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.initFn._@.Lean.Meta.Tactic.BVDecide.Normalize.Enums.2843671805._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_bv_enums_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use crate::sym::bv_decide::normalize::enums as en;
    use lean_types::init::prelude::NameView;
    register_reserved_name_action(|c, name| {
        let NameView::Str { pre: p, str: s } = name.view() else {
            return Ok(false);
        };
        let (p, s) = (p.clone(), s.as_str().to_string());
        if !(s == ENUM_TO_BIT_VEC_SUFFIX
            || s == EQ_IFF_ENUM_TO_BIT_VEC_EQ_SUFFIX
            || s == ENUM_TO_BIT_VEC_LE_SUFFIX)
        {
            return Ok(false);
        }
        if !is_enum_type_core(c, &p)? {
            return Ok(false);
        }
        match s.as_str() {
            ENUM_TO_BIT_VEC_SUFFIX => run_meta(c, |m| en::get_enum_to_bit_vec_for(m, &p))?,
            EQ_IFF_ENUM_TO_BIT_VEC_EQ_SUFFIX => {
                run_meta(c, |m| en::get_eq_iff_enum_to_bit_vec_eq_for(m, &p))?
            }
            _ => run_meta(c, |m| en::get_enum_to_bit_vec_le_for(m, &p))?,
        };
        Ok(true)
    })
}

lean_obj::import! {
    pap fn bv_enums_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Normalize_Enums_0__Lean_Meta_Tactic_BVDecide_Normalize_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Normalize_Enums_3845294214____hygCtx___hyg_2____boxed" / 2;
}

/// `builtin_initialize … : Sym.Simp.SymSimpExtension ← Sym.Simp.registerSymSimpAttr attr descr`
/// (`ref := decl_name%`).
fn register_sym_simp_attr(
    attr: &[&str],
    descr: &str,
    r: &[&str],
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::sym::simp::attr::entry_register_sym_simp_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(attr)).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(descr)).into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(r)).into_inner(),
    )
}

/// BVDecide.Attr's `bvNormalizeExt : Meta.SimpExtension ← Meta.registerSimpAttr `bv_normalize …`
/// (Lean v4.33): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.3513353098._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_bv_normalize_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    crate::simp::attr::exports::register_simp_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(&["bv_normalize"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("simp theorems used by bv_normalize"))
            .into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Meta",
            "Tactic",
            "BVDecide",
            "bvNormalizeExt",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// BVDecide.Attr's `builtinBVNormalizeSimprocsRef : IO.Ref Meta.Simp.Simprocs ← IO.mkRef {}`
/// (Lean v4.33): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.2011030299._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_bv_normalize_simprocs_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(crate::simp::meta_startup::shared_ref(
        crate::simp::meta_startup::empty_simprocs(),
    ))
}

/// BVDecide.Attr's `bvNormalizeSimprocExt : Meta.Simp.SimprocExtension ←
/// Meta.Simp.registerSimprocAttr `bv_normalize_proc "simprocs used by bv_normalize" (some
/// builtinBVNormalizeSimprocsRef)` (Lean v4.33): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.2218032216._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_bv_normalize_simproc_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::OptionApi as _;
    crate::simp::simproc::register_simproc_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(&["bv_normalize_proc"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("simprocs used by bv_normalize")).into_inner(),
        lean_types::Option::some(
            crate::lean_globals::lean::meta::tactic::bv_decide::attr::BUILTIN_BV_NORMALIZE_SIMPROCS_REF
                .get()
                .clone(),
        ),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Meta",
            "Tactic",
            "BVDecide",
            "bvNormalizeSimprocExt",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// BVDecide.Attr's `bvNormalizeProcBuiltinAttr`'s `erase` (`_lam_0`; Lean v4.33).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._lam_0._@.Lean.Meta.Tactic.BVDecide.Attr.1562260944._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn bv_normalize_proc_builtin_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use crate::core::rt::trace::TraceM as _;
    use lean_types::lean::exception::ExceptionApi as _;
    let r = crate::core::rt::core_m::CoreOps::ref_(c);
    let msg = c.add_message_context(crate::core::rt::message::of_text(
        "Not implemented yet, [-builtin_bv_normalize_proc]",
    ))?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// BVDecide.Attr's `bvNormalizeProcBuiltinAttr`'s `add` (`_lam_1`, the strings `Lean`, `Tactic`
/// and `BVDecide` captured; Lean v4.33): `addBuiltin declName stx
/// ``Lean.Elab.Tactic.BVDecide.Frontend.addBVNormalizeProcBuiltinAttr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._lam_1._@.Lean.Meta.Tactic.BVDecide.Attr.1562260944._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn bv_normalize_proc_builtin_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _lean: lean_obj::Obj,
    _tactic: lean_obj::Obj,
    _bv_decide: lean_obj::Obj,
    decl: lean_obj::Obj,
    stx: &lean_obj::Obj,
    _kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    crate::sym::bv_decide::attr::add_builtin(
        c,
        lean_types::init::prelude::Name::from_obj(decl),
        lean_types::init::prelude::Syntax::cast_ref(stx),
        crate::core::rt::names::name(&[
            "Lean",
            "Elab",
            "Tactic",
            "BVDecide",
            "Frontend",
            "addBVNormalizeProcBuiltinAttr",
        ]),
    )?;
    Ok(lean_obj::Obj::boxed(0))
}

/// BVDecide.Attr's `builtin_initialize registerBuiltinAttribute { name :=
/// `bvNormalizeProcBuiltinAttr, … }` (Lean v4.33): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.1562260944._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_bv_normalize_proc_builtin_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "BVDecide", "Attr"],
        &["Lean", "Meta", "Tactic", "BVDecide", "initFn"],
        1562260944,
        2,
    );
    let s = |v: &str| lean_obj::Value::into_obj(lean_obj::LString::new(v));
    register_builtin_attribute(
        r,
        crate::core::rt::names::name(&["bvNormalizeProcBuiltinAttr"]),
        "Builtin bv_normalize simproc",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        bv_normalize_proc_builtin_attr_add_pap(s("Lean"), s("Tactic"), s("BVDecide")),
        bv_normalize_proc_builtin_attr_erase_pap(),
    )
}

/// BVDecide.Attr's `symIntToBitVecExt ← Sym.Simp.registerSymSimpAttr `int_toBitVec_sym …`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.980589113._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sym_int_to_bit_vec_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_sym_simp_attr(
        &["int_toBitVec_sym"],
        "sym simp theorems used to convert UIntX/IntX statements into BitVec ones",
        &["Lean", "Meta", "Tactic", "BVDecide", "symIntToBitVecExt"],
    )
}

/// BVDecide.Attr's `int_toBitVec` attribute's `add` (`_lam_0`): the declaration added by the
/// `int_toBitVec_meta` attribute and then by `int_toBitVec_sym` (`getAttributeImpl` and
/// `IO.ofExcept`; their `add` called at `AttrM`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._lam_0._@.Lean.Meta.Tactic.BVDecide.Attr.846454893._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn int_to_bit_vec_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    decl: lean_obj::Obj,
    stx: lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::attributes::AttributeImplApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    for attr in ["int_toBitVec_meta", "int_toBitVec_sym"] {
        let env = crate::core::rt::core_m::CoreOps::env(c);
        let imp = match crate::env::attributes::get_attribute_impl(
            env,
            crate::core::rt::names::name(&[attr]),
        )
        .view()
        {
            ExceptView::Ok { a0 } => a0.clone(),
            ExceptView::Error { a0: msg } => {
                let r = crate::core::rt::core_m::CoreOps::ref_(c);
                return Err(lean_types::lean::exception::Exception::error(
                    r,
                    crate::core::rt::message::of_text(msg.as_str()),
                ));
            }
        };
        lean_obj::closure::Closure::from_obj(imp.add().clone())
            .into_call(
                c,
                vec![
                    decl.clone(),
                    stx.clone(),
                    lean_obj::Obj::boxed(kind as usize),
                ],
            )
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
    }
    Ok(lean_obj::Obj::boxed(0))
}

/// BVDecide.Attr's `int_toBitVec` attribute's `erase` (`_lam_1`; the attribute's name captured):
/// the default.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._lam_1._@.Lean.Meta.Tactic.BVDecide.Attr.846454893._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn int_to_bit_vec_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// BVDecide.Attr's `builtin_initialize registerBuiltinAttribute { name := `int_toBitVec, … }`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.846454893._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_int_to_bit_vec_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "BVDecide", "Attr"],
        &["Lean", "Meta", "Tactic", "BVDecide", "initFn"],
        846454893,
        2,
    );
    let name = crate::core::rt::names::name(&["int_toBitVec"]);
    register_builtin_attribute(
        r,
        name.clone(),
        "simp theorems used to convert UIntX/IntX statements into BitVec ones",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        int_to_bit_vec_attr_add_pap(),
        int_to_bit_vec_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(name).into_inner(),
        )),
    )
}

lean_obj::import! {
    pap fn bv_normalize_proc_builtin_attr_add_pap(lean: lean_obj::Obj, tactic: lean_obj::Obj, bv_decide: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1562260944____hygCtx___hyg_2____boxed" / 9;
    pap fn bv_normalize_proc_builtin_attr_erase_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1562260944____hygCtx___hyg_2____boxed" / 4;
    pap fn int_to_bit_vec_attr_add_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed" / 6;
    pap fn int_to_bit_vec_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed" / 5;
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
        pap fn p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprbvdecideconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprsolvermode_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_evalterm_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___boxed" / 8;
    }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_10_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2 "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._closed_10._@.Lean.Meta.Tactic.BVDecide.Attr.921759773._hygCtx._hyg.2" = {
        s("BVDecide")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_1_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2 "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._closed_1._@.Lean.Meta.Tactic.BVDecide.Attr.921759773._hygCtx._hyg.2" = {
        s("Tactic")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_6_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2 "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._closed_6._@.Lean.Meta.Tactic.BVDecide.Attr.921759773._hygCtx._hyg.2" = {
        s("Lean")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprBVDecideConfig", module = "Lean.Meta.Tactic.BVDecide.Attr")] pub c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprbvdecideconfig "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprBVDecideConfig" = {
        let v2140_x_1 = boxed(0);
        let v2144_x_1 = s("BVDecideConfig");
        let v2144_x_2 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_10_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let v2144_x_3 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_1_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let v2144_x_4 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_evalterm_closed_0();
        let v2144_x_5 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_6_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let v2140_x_2 = f_l_lean_name_mkstr5(v2144_x_5.clone(), v2144_x_4.clone(), v2144_x_3.clone(), v2144_x_2.clone(), v2144_x_1.clone());
        let v2141_x_1 = f_l_lean_expr_const_override(v2140_x_2.clone(), v2140_x_1.clone());
        let v2142_x_1 = ctor(1, [v2141_x_1.clone()], 0).finish();
        let v2142_x_2 = obj(p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprbvdecideconfig_evalexpr_boxed_0());
        ctor(0, [v2142_x_2.clone(), v2142_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprSolverMode", module = "Lean.Meta.Tactic.BVDecide.Attr")] pub c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprsolvermode "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprSolverMode" = {
        let v2146_x_1 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_closed_1();
        let v2147_x_1 = ctor(1, [v2146_x_1.clone()], 0).finish();
        let v2147_x_2 = obj(p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprsolvermode_evalexpr_boxed_0());
        ctor(0, [v2147_x_2.clone(), v2147_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermSolverMode", module = "Lean.Meta.Tactic.BVDecide.Attr")] pub c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermSolverMode" = {
        let v2149_x_1 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_closed_1();
        let v2149_x_2 = obj(p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_evalterm_boxed_0());
        ctor(0, [v2149_x_2.clone(), v2149_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_closed_1 "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermSolverMode._closed_1" = {
        let x_1 = boxed(0);
        let v2151_x_1 = s("SolverMode");
        let v2151_x_2 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_10_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let v2151_x_3 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_1_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let v2151_x_4 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_evalterm_closed_0();
        let v2151_x_5 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_6_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let x_2 = f_l_lean_name_mkstr5(v2151_x_5.clone(), v2151_x_4.clone(), v2151_x_3.clone(), v2151_x_2.clone(), v2151_x_1.clone());
        f_l_lean_expr_const_override(x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_evalterm_closed_0 "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermSolverMode.evalTerm._closed_0" = {
        s("Elab")
    } }
}
