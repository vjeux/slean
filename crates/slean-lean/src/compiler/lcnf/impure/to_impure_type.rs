//! Port of `Lean.Compiler.LCNF.ToImpureType` (`src/Lean/Compiler/LCNF/ToImpureType.lean`): the
//! impure (IR) types of mono types, an inductive's impure type (`computeImpureType`) and the
//! constructor layouts (`setCtorLayout`) and `compileDecls`' caches for inductive types
//! (`compileInductives`).

use crate::compiler::to_ir_type::name1;
// `MAX_CTOR_NUM_OBJS` only exists in >= v4.36 (spec 036 FR4).
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::compiler::lcnf::basic::{CtorInfo, CtorInfoApi};
use lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfoApi;
use lean_types::lean::compiler::lcnf::to_impure_type::{
    CtorFieldInfo, CtorFieldInfoView, CtorLayout,
};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, OLeanLevel, PersistentEnvExtensionApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, OptionApi};

type Res<T> = Result<T, Exception>;

crate::static_name! {
    TAGGED_N = "tagged";
    OBJ_N = "obj";
    TOBJ_N = "tobj";
    UINT8_N = "UInt8";
    UINT16_N = "UInt16";
    UINT32_N = "UInt32";
    UINT64_N = "UInt64";
    USIZE_N = "USize";
    FLOAT_N = "Float";
    FLOAT32_N = "Float32";
    ERASED_N = "lcErased";
    VOID_N = "lcVoid";
    SPILL_N = "spill";
}

/// `.const n []`, an `ImpureType` value.
fn ty(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `Lean.Compiler.LCNF.impureTypeForEnum`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeForEnum",
    boxed
)]
pub fn impure_type_for_enum(num_ctors: &Nat) -> Expr {
    if *num_ctors == Nat::small(1) {
        ty(TAGGED_N.get())
    } else if *num_ctors < Nat::from_u64(1 << 8) {
        ty(UINT8_N.get())
    } else if *num_ctors < Nat::from_u64(1 << 16) {
        ty(UINT16_N.get())
    } else if *num_ctors < Nat::from_u64(1 << 32) {
        ty(UINT32_N.get())
    } else {
        ty(TAGGED_N.get())
    }
}

/// `Lean.Compiler.LCNF.builtinImpureType?`: the fixed IR types of builtin scalars and the
/// compiler's pseudo-constants (`Int` is represented as `Nat`).
pub fn builtin_impure_type_q(name: &Name) -> Option<Expr> {
    Some(match name1(name)? {
        "UInt8" => ty(UINT8_N.get()),
        "UInt16" => ty(UINT16_N.get()),
        "UInt32" => ty(UINT32_N.get()),
        "UInt64" => ty(UINT64_N.get()),
        "USize" => ty(USIZE_N.get()),
        "Float" => ty(FLOAT_N.get()),
        "Float32" => ty(FLOAT32_N.get()),
        "lcErased" => ty(ERASED_N.get()),
        "Int" => ty(TOBJ_N.get()),
        "lcVoid" => ty(VOID_N.get()),
        _ => return None,
    })
}

fn map_ext(ext: &MapDeclarationExtension<Obj>) -> &MapDeclarationExtension<Obj> {
    ext
}

/// `ext.find? env name` on a `MapDeclarationExtension` (its default mode and level).
fn map_find(ext: &MapDeclarationExtension<Obj>, env: LeanEnvironment, name: Name) -> Option<Obj> {
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    crate::env::env_extension::map_find(
        Inhabited::mk(Obj::boxed(0)),
        map_ext(ext),
        env,
        name,
        &mode,
        OLeanLevel::Exported,
    )
    .get()
    .cloned()
}

fn impure_type_ext() -> &'static MapDeclarationExtension<Obj> {
    MapDeclarationExtension::<Obj>::cast_ref(
        crate::lean_globals::lean::compiler::lcnf::to_impure_type::IMPURE_TYPE_EXT
            .get()
            .as_obj(),
    )
}

fn ctor_layout_ext() -> &'static MapDeclarationExtension<Obj> {
    MapDeclarationExtension::<Obj>::cast_ref(
        crate::lean_globals::lean::compiler::lcnf::to_impure_type::CTOR_LAYOUT_EXT
            .get()
            .as_obj(),
    )
}

/// Whether `name` is an inductive type of the environment.
fn is_induct(env: &LeanEnvironment, name: &Name) -> bool {
    match crate::env::environment::find_q(env.clone(), name.clone(), false).get() {
        Some(ci) => matches!(ci.view(), ConstantInfoView::InductInfo { .. }),
        None => false,
    }
}

/// `computeImpureType name` (private): the IR type of the inductive `name`, from how many of its
/// constructors have a relevant field (one whose mono type is not erased).
pub fn compute_impure_type(m: &mut CoreM<'_>, name: Name) -> Res<Expr> {
    use lean_types::lean::declaration::{
        ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
    };
    if let Some(t) = builtin_impure_type_q(&name) {
        return Ok(t);
    }
    let env = m.env();
    let found = crate::env::environment::find_q(env.clone(), name, false);
    let Some(ConstantInfoView::InductInfo { val }) = found.get().map(|ci| ci.view()) else {
        return Ok(ty(TOBJ_N.get()));
    };
    let ctor_names: Vec<Name> = val.ctors().iter().cloned().collect();
    let num_ctors = ctor_names.len();
    let mut num_scalar_ctors = 0usize;
    for ctor_name in ctor_names {
        let found = crate::env::environment::find_q(env.clone(), ctor_name, false);
        let Some(ConstantInfoView::CtorInfo { val: ctor_info }) = found.get().map(|ci| ci.view())
        else {
            // `unreachable!` at ToImpureType.lean 93:61: the panic, then `CoreM`'s `default`
            // (throwing the default exception).
            let e = crate::compiler_ir::panic_at(
                crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                    .get()
                    .default()
                    .clone(),
                "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.computeImpureType",
                "Lean.Compiler.LCNF.ToImpureType",
                93,
                61,
                "unreachable code has been reached",
            );
            return Err(e);
        };
        let num_params = ctor_info.num_params().to_small().unwrap_or(usize::MAX);
        let ctor_type = ctor_info.to_constant_val().r#type().clone();
        if !has_relevant_field(m, ctor_type, num_params)? {
            num_scalar_ctors += 1;
        }
    }
    Ok(if num_scalar_ctors == num_ctors {
        impure_type_for_enum(&Nat::small(num_ctors))
    } else if num_scalar_ctors == 0 {
        ty(OBJ_N.get())
    } else {
        ty(TOBJ_N.get())
    })
}

/// `computeImpureType`'s `Meta.MetaM.run' <| Meta.forallTelescope ctorInfo.type fun params _ => …`:
/// whether a field after the constructor's parameters has a non-erased mono type.
fn has_relevant_field(m: &mut CoreM<'_>, ctor_type: Expr, num_params: usize) -> Res<bool> {
    use lean_obj::monad::MonadHandle as _;
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        Vec::new(),
        2,
        move |meta, _caps, a| {
            (|| -> Res<Obj> {
                let params = LArray::<Expr>::from_obj(a[0].clone());
                for field in params.iter().skip(num_params) {
                    let ExprView::Fvar { fvar_id } = field.view() else {
                        unreachable!("forallTelescope: a parameter is a free variable");
                    };
                    let field_type =
                        crate::meta::meta_basic::exports::fvar_id_get_type(meta, fvar_id.clone())?;
                    let lcnf_field_type =
                        crate::compiler::lcnf::types::meta_entries::to_lcnf_type(meta, field_type)?;
                    let mono_field_type = crate::compiler::lcnf::mono_types::to_mono_type_entry(
                        meta.inner_mut(),
                        lcnf_field_type,
                    )?;
                    if !is_erased(&mono_field_type) {
                        return Ok(lean_types::Boxed::new(true).into_obj());
                    }
                }
                Ok(lean_types::Boxed::new(false).into_obj())
            })()
            .map_err(Value::into_obj)
        },
    );
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        crate::meta::scoped::exports::forall_telescope_imp(
            &mut m3,
            ctor_type,
            k.into_obj(),
            false,
            false,
        )
        .map(lean_types::Boxed::<bool>::from_obj)
    });
    Ok(r?.get())
}

/// `Expr.isErased`: `e.isAppOf ``lcErased`.
fn is_erased(e: &Expr) -> bool {
    let mut f = e.clone();
    loop {
        f = match f.view() {
            ExprView::App { r#fn, .. } => r#fn.clone(),
            ExprView::Const { decl_name, .. } => return decl_name == ERASED_N.get(),
            _ => return false,
        };
    }
}

/// [`compute_impure_type`]'s export entry.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.computeImpureType",
    boxed
)]
pub fn compute_impure_type_entry(m: &mut CoreM<'_>, name: Name) -> Res<Expr> {
    compute_impure_type(m, name)
}

/// `Lean.Compiler.LCNF.setImpureType`: computes and records the IR type of the inductive `name`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.setImpureType", boxed, types(ret = "()"))]
pub fn set_impure_type(m: &mut CoreM<'_>, name: Name) -> Res<Obj> {
    if builtin_impure_type_q(&name).is_some() {
        return Ok(Obj::boxed(0));
    }
    if map_find(impure_type_ext(), m.env(), name.clone()).is_none() {
        let t = compute_impure_type(m, name.clone())?;
        m.modify_env(|env| {
            crate::env::env_extension::map_insert(
                impure_type_ext().clone(),
                env,
                name,
                t.into_obj(),
                false,
            )
        });
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Compiler.LCNF.nameToImpureType`: the recorded IR type of `name`.
pub fn name_to_impure_type(m: &mut CoreM<'_>, name: &Name) -> Res<Expr> {
    if let Some(t) = builtin_impure_type_q(name) {
        return Ok(t);
    }
    let env = m.env();
    if !is_induct(&env, name) {
        return Ok(ty(TOBJ_N.get()));
    }
    match map_find(impure_type_ext(), env, name.clone()) {
        Some(t) => Ok(Expr::from_obj(t)),
        None => {
            let msg = crate::m!(
                "`",
                name.clone(),
                "` was not compiled; `compileDecls` must run on inductive types first"
            );
            crate::core::rt::monad_env::throw_error(m, msg)
        }
    }
}

/// `Lean.Compiler.LCNF.isAnyProducingType`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.isAnyProducingType",
    boxed
)]
pub fn is_any_producing_type(t: &Expr) -> bool {
    let mut t = t;
    loop {
        match t.view() {
            ExprView::Const { decl_name, .. } => return name1(decl_name) == Some("lcAny"),
            ExprView::ForallE { body, .. } => t = body,
            _ => return false,
        }
    }
}

/// `Lean.Compiler.LCNF.toImpureType`: the IR type of a mono type (head-beta form).
pub fn to_impure_type(m: &mut CoreM<'_>, t: &Expr) -> Res<Expr> {
    match t.view() {
        ExprView::Const { decl_name, .. } => to_impure_type_visit_app(m, decl_name, &LArray::new()),
        ExprView::App { .. } => {
            let f = crate::data::vocab::expr::get_app_fn(t);
            match f.view() {
                ExprView::Const { decl_name, .. } => {
                    let args = crate::data::vocab::expr::get_app_args(t.clone());
                    to_impure_type_visit_app(m, &decl_name.clone(), &args)
                }
                _ => Ok(unreachable_expr(139, 29)),
            }
        }
        ExprView::ForallE { body, .. } => {
            if is_any_producing_type(body) {
                Ok(ty(TOBJ_N.get()))
            } else {
                Ok(ty(OBJ_N.get()))
            }
        }
        ExprView::Mdata { expr, .. } => to_impure_type(m, &expr.clone()),
        _ => Ok(unreachable_expr(151, 9)),
    }
}

/// `unreachable!` at `Expr` in `toImpureType` (Expr's default, `.bvar 0`, after the panic).
fn unreachable_expr(line: u32, col: u32) -> Expr {
    crate::compiler_ir::panic_at(
        Expr::bvar(Nat::small(0)),
        "Lean.Compiler.LCNF.toImpureType",
        "Lean.Compiler.LCNF.ToImpureType",
        line,
        col,
        "unreachable code has been reached",
    )
}

/// `Lean.Compiler.LCNF.toImpureType.visitApp`.
fn to_impure_type_visit_app(m: &mut CoreM<'_>, decl_name: &Name, args: &LArray<Expr>) -> Res<Expr> {
    match has_trivial_impure_structure_q(m, decl_name.clone())?
        .get()
        .cloned()
    {
        Some(info) => {
            let ctor_type = crate::compiler::lcnf::base_types::entries::get_other_decl_base_type(
                m,
                info.ctor_name().clone(),
                List::nil(),
            )?;
            let n = info
                .num_params()
                .to_u64()
                .map_or(usize::MAX, |n| n as usize);
            let params: LArray<Expr> = LArray::from_vec(args.iter().take(n).cloned().collect());
            let inst =
                crate::compiler::lcnf::types::entries::instantiate_forall(m, ctor_type, &params)?;
            let param_types = crate::compiler::lcnf::mono_types::get_param_types_entry(inst);
            let field = info
                .field_idx()
                .to_u64()
                .and_then(|i| param_types.get(i as usize))
                .cloned();
            let field = field.unwrap_or_else(|| {
                crate::compiler_ir::array_get_bang_out_of_bounds(Expr::bvar(Nat::small(0)))
            });
            let mono = crate::compiler::lcnf::mono_types::to_mono_type_entry(m, field)?;
            to_impure_type(m, &mono)
        }
        None => name_to_impure_type(m, decl_name),
    }
}

/// `Lean.Compiler.LCNF.toImpureType` (owned type).
#[lean_obj::lean_export("Lean.Compiler.LCNF.toImpureType", boxed)]
pub fn to_impure_type_entry(m: &mut CoreM<'_>, t: Expr) -> Res<Expr> {
    to_impure_type(m, &t)
}

/// `Lean.Compiler.LCNF.CtorFieldInfo.spillDepth`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.CtorFieldInfo.spillDepth", boxed)]
pub fn ctor_field_info_spill_depth(f: &CtorFieldInfo) -> Nat {
    let _ = f;

    match f.view() {
        CtorFieldInfoView::Spilled { depth, .. } => depth.clone(),
        _ => Nat::small(0),
    }
}

/// `Lean.Compiler.LCNF.spillLinkIdx`: `maxCtorNumObjs - 1`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.spillLinkIdx",
    module = "Lean.Compiler.LCNF.ToImpureType"
)]
pub fn spill_link_idx() -> Nat {
    crate::lean_globals::lean::runtime::MAX_CTOR_NUM_OBJS
        .get()
        .sub(&Nat::small(1))
}

/// `Lean.Compiler.LCNF.numSpillObjs`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.numSpillObjs", boxed)]
pub fn num_spill_objs(num_objs: &Nat) -> Nat {
    let _ = num_objs;

    if num_objs <= crate::lean_globals::lean::runtime::MAX_CTOR_NUM_OBJS.get() {
        Nat::small(0)
    } else {
        num_objs.sub(&Nat::small(1)).div(&spill_link_idx())
    }
}

/// `Lean.Compiler.LCNF.spillCtorInfo`.
pub fn spill_ctor_info(ctor_name: &Name, size: Nat) -> CtorInfo {
    CtorInfo::mk(
        slean_init::core_data::init::prelude::name_append(ctor_name.clone(), SPILL_N.get().clone()),
        Nat::small(0),
        size,
        Nat::small(0),
        Nat::small(0),
    )
}

/// `Lean.Compiler.LCNF.getCtorLayout`: the recorded layout of constructor `ctorName`.
pub fn get_ctor_layout(m: &mut CoreM<'_>, ctor_name: &Name) -> Res<CtorLayout> {
    match map_find(ctor_layout_ext(), m.env(), ctor_name.clone()) {
        Some(l) => Ok(CtorLayout::from_obj(l)),
        None => {
            let msg = crate::m!(
                "`",
                ctor_name.clone(),
                "` was not compiled; `compileDecls` must run on inductive types first"
            );
            crate::core::rt::monad_env::throw_error(m, msg)
        }
    }
}

/// `Lean.Compiler.LCNF.builtinImpureType?` (private).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.builtinImpureType?",
    boxed
)]
pub fn builtin_impure_type_q_entry(name: &Name) -> lean_types::Option<Expr> {
    lean_types::Option::from_option(builtin_impure_type_q(name))
}

/// `Lean.Compiler.LCNF.nameToImpureType` (owned name).
#[lean_obj::lean_export("Lean.Compiler.LCNF.nameToImpureType", boxed)]
pub fn name_to_impure_type_entry(m: &mut CoreM<'_>, name: Name) -> Res<Expr> {
    name_to_impure_type(m, &name)
}

/// `Lean.Compiler.LCNF.spillCtorInfo` (owned name).
#[lean_obj::lean_export("Lean.Compiler.LCNF.spillCtorInfo")]
pub fn spill_ctor_info_entry(ctor_name: Name, size: Nat) -> CtorInfo {
    spill_ctor_info(&ctor_name, size)
}

/// `Lean.Compiler.LCNF.getCtorLayout` (owned name).
#[lean_obj::lean_export("Lean.Compiler.LCNF.getCtorLayout", boxed)]
pub fn get_ctor_layout_entry(m: &mut CoreM<'_>, ctor_name: Name) -> Res<CtorLayout> {
    get_ctor_layout(m, &ctor_name)
}

/// `mkMapDeclarationExtension`'s default `exportEntriesFn`, as each `initFn` below inlines it:
/// the entries of declarations the environment has (`skipRealize := false`), the exported level
/// only those it has when exporting. (`_capacity` is the lifted `#[]`'s initial capacity.)
pub fn map_decl_ext_default_export(_capacity: &Obj, env: Obj, s: &Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    use lean_types::{Prod, ProdApi as _};
    let env = LeanEnvironment::from_obj(env);
    let exporting = crate::env::environment::set_exporting(env.clone(), true);
    let pairs: Vec<(Obj, Obj)> =
        lean_containers::tree_map::raw::foldl(s, Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
    let all: Vec<Obj> = pairs
        .into_iter()
        .filter(|(n, _)| {
            crate::env::environment::contains(env.clone(), Name::cast_ref(n).clone(), false)
        })
        .map(|(n, v)| Prod::<Obj, Obj>::new(n, v).into_obj())
        .collect();
    let exported: Vec<Obj> = all
        .iter()
        .filter(|p| {
            let n = Prod::<Obj, Obj>::cast_ref(p).fst().clone();
            crate::env::environment::contains(exporting.clone(), Name::from_obj(n), false)
        })
        .cloned()
        .collect();
    let exported = lean_obj::LArray::from_iter(exported);
    let all = lean_obj::LArray::from_iter(all);
    OLeanEntries::<lean_obj::LArray<Obj>>::mk(exported.clone(), exported, all).into_obj()
}

/// The private name `_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.<n>`.
fn private_ext_name(n: &str) -> Name {
    let p = crate::core::rt::names::name(&["_private", "Lean", "Compiler", "LCNF", "ToImpureType"]);
    let p = Name::num(p, lean_obj::Nat::from_u64(0));
    let p = Name::str(p, lean_obj::LString::new("Lean"));
    let p = Name::str(p, lean_obj::LString::new("Compiler"));
    let p = Name::str(p, lean_obj::LString::new("LCNF"));
    Name::str(p, lean_obj::LString::new(n))
}

fn mk_map_ext(n: &str, export: Obj) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::env::env_extension::mk_map_declaration_extension(
        crate::compiler_ir::shared(private_ext_name(n)),
        AsyncMode::sync(),
        false,
        crate::compiler_ir::shared(export),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize impureTypeExt : MapDeclarationExtension Expr ← mkMapDeclarationExtension
/// (asyncMode := .sync)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ToImpureType.809789689._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_impure_type_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
    mk_map_ext("impureTypeExt", export_809789689(Obj::boxed(0)).into_obj())
}

/// `builtin_initialize impureTrivialStructureInfoExt : MapDeclarationExtension (Option
/// TrivialStructureInfo) ← mkMapDeclarationExtension (asyncMode := .sync)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ToImpureType.1487298532._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_impure_trivial_structure_info_ext()
-> Result<Obj, lean_types::init::system::io_error::Error> {
    mk_map_ext(
        "impureTrivialStructureInfoExt",
        export_1487298532(Obj::boxed(0)).into_obj(),
    )
}

/// `builtin_initialize ctorLayoutExt : MapDeclarationExtension CtorLayout ←
/// mkMapDeclarationExtension (asyncMode := .sync)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ToImpureType.1917064764._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ctor_layout_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
    mk_map_ext("ctorLayoutExt", export_1917064764(Obj::boxed(0)).into_obj())
}

lean_obj::import! {
    pap fn export_809789689(capacity: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2____boxed" / 3;
    pap fn export_1487298532(capacity: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2____boxed" / 3;
    pap fn export_1917064764(capacity: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2____boxed" / 3;
}

/// `impureTypeExt`'s `initFn`'s default `exportEntriesFn` (`map_decl_ext_default_export`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.initFn._lam_0._@.Lean.Compiler.LCNF.ToImpureType.809789689._hygCtx._hyg.2",
    boxed
)]
pub fn impure_type_ext_export(capacity: &Obj, env: Obj, s: &Obj) -> Obj {
    map_decl_ext_default_export(capacity, env, s)
}

/// `impureTrivialStructureInfoExt`'s `initFn`'s default `exportEntriesFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.initFn._lam_0._@.Lean.Compiler.LCNF.ToImpureType.1487298532._hygCtx._hyg.2",
    boxed
)]
pub fn impure_trivial_structure_info_ext_export(capacity: &Obj, env: Obj, s: &Obj) -> Obj {
    map_decl_ext_default_export(capacity, env, s)
}

/// `ctorLayoutExt`'s `initFn`'s default `exportEntriesFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.initFn._lam_0._@.Lean.Compiler.LCNF.ToImpureType.1917064764._hygCtx._hyg.2",
    boxed
)]
pub fn ctor_layout_ext_export(capacity: &Obj, env: Obj, s: &Obj) -> Obj {
    map_decl_ext_default_export(capacity, env, s)
}

/// `hasTrivialImpureStructure? declName`: `Irrelevant.hasTrivialStructure?` over
/// `impureTrivialStructureInfoExt`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.hasTrivialImpureStructure?", boxed)]
pub fn has_trivial_impure_structure_q(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
) -> Result<
    lean_types::Option<lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfo>,
    lean_types::lean::exception::Exception,
> {
    use lean_types::lean::env_extension::MapDeclarationExtension;
    let ext = MapDeclarationExtension::cast_ref(IMPURE_TRIVIAL_STRUCTURE_INFO_EXT.get());
    crate::compiler::lcnf::irrelevant::entries::has_trivial_structure_q(m, ext, decl_name)
}

lean_obj::global! {
    /// `impureTrivialStructureInfoExt` (this module's own, its initFn ported above).
    pub static IMPURE_TRIVIAL_STRUCTURE_INFO_EXT: lean_obj::Obj = "l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTrivialStructureInfoExt";
}

// `compileDecls`' caches for inductive types (`compileInductives` and the setters it runs).

crate::static_name! {
    SUBTYPE_N = "Subtype";
    VOID_NONEMPTY_TYPE_N = "Void.nonemptyType";
    // v4.37 moved `Void` to `ST.Internal.Void`.
    VOID_NONEMPTY_TYPE_N_V4_37 = "ST.Internal.Void.nonemptyType";
}

/// This module's name and `setCtorLayout.fillCache`'s, for its `unreachable!` panics.
const MODULE: &str = "Lean.Compiler.LCNF.ToImpureType";
const FILL_CACHE: &str =
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.setCtorLayout.fillCache";

/// `unreachable!` at `line:col` of `decl` in `CoreM` or `MetaM`: Lean's panic report, then the
/// monad's `Inhabited` default (`throw default`).
fn unreachable_at<T>(decl: &str, line: usize, col: usize) -> Res<T> {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &lean_obj::LString::new(MODULE),
        &lean_obj::LString::new(decl),
        Nat::small(line),
        Nat::small(col),
        &lean_obj::LString::new("unreachable code has been reached"),
    );
    crate::core::rt::monad_env::panic_throw_default(msg)
}

/// `Meta.MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(
    m: &mut CoreM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> Res<T>,
) -> Res<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `impureIrrelevantType type` (private): a proposition, a type former type, or `Void`'s carrier
/// (`isVoidType`), tried in that order (`<||>`). `void` is erased only from the impure phase on, so
/// the notion is wider than ToMono's.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureIrrelevantType",
    boxed
)]
pub fn impure_irrelevant_type(m: &mut lean_types::monad::MetaM<'_>, ty: Expr) -> Res<bool> {
    Ok(crate::meta::infer_type::exports::is_prop(m, ty.clone())?
        || crate::meta::infer_type::exports::is_type_former_type(m, ty.clone())?
        || is_void_type(&crate::meta::meta_basic::exports::whnf_d(m, ty)?))
}

/// `impureIrrelevantType`'s `isVoidType` on the type's `whnfD`: `Subtype`'s first projection of
/// `Void.nonemptyType _` (`.proj ``Subtype 0 (.app (.const ``Void.nonemptyType []) _)`).
fn is_void_type(t: &Expr) -> bool {
    let ExprView::Proj {
        type_name,
        idx,
        r#struct,
    } = t.view()
    else {
        return false;
    };
    if type_name != SUBTYPE_N.get() || idx.to_small() != Some(0) {
        return false;
    }
    let ExprView::App { r#fn, .. } = r#struct.view() else {
        return false;
    };
    let void = if slean_version::TARGET.minor() >= 37 {
        VOID_NONEMPTY_TYPE_N_V4_37.get()
    } else {
        VOID_NONEMPTY_TYPE_N.get()
    };
    matches!(r#fn.view(), ExprView::Const { decl_name, us } if decl_name == void && us.is_nil())
}

/// `setHasTrivialImpureStructure? declName`: `Irrelevant.setHasTrivialStructure?` over
/// `impureTrivialStructureInfoExt` with `impureIrrelevantType` (its boxed form's closure, as the
/// compiled code passes it).
#[lean_obj::lean_export("Lean.Compiler.LCNF.setHasTrivialImpureStructure?", boxed)]
pub fn set_has_trivial_impure_structure_q(m: &mut CoreM<'_>, decl_name: Name) -> Res<()> {
    lean_obj::import! {
        pap fn impure_irrelevant() -> lean_obj::closure::Closure =
            "l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___boxed" / 6;
    }
    let ext = MapDeclarationExtension::cast_ref(IMPURE_TRIVIAL_STRUCTURE_INFO_EXT.get());
    crate::compiler::lcnf::irrelevant::compute_entries::set_has_trivial_structure_q(
        m,
        ext.clone(),
        impure_irrelevant().into_obj(),
        decl_name,
    )
    .map(drop)
}

/// `.const n []`, the impure type `n`.
fn is_ty(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, us } if decl_name == n && us.is_nil())
}

/// `setCtorLayout ctorName`: computes, checks and records constructor `ctorName`'s layout, unless
/// the environment has it already.
#[lean_obj::lean_export("Lean.Compiler.LCNF.setCtorLayout", boxed)]
pub fn set_ctor_layout(m: &mut CoreM<'_>, ctor_name: Name) -> Res<()> {
    if map_find(ctor_layout_ext(), m.env(), ctor_name.clone()).is_some() {
        return Ok(());
    }
    let layout = set_ctor_layout_fill_cache(m, &ctor_name)?;
    // v4.35 on: the layout is checked against the runtime's limits.

    set_ctor_layout_check_ctor_layout(m, &layout)?;

    m.modify_env(|env| {
        crate::env::env_extension::map_insert(
            ctor_layout_ext().clone(),
            env,
            ctor_name,
            layout.into_obj(),
            false,
        )
    });
    Ok(())
}

/// `setCtorLayout.checkCtorLayout layout`: `layout.ctorInfo.checkValid` (the runtime's tag, object
/// and scalar limits; v4.35 on).
pub fn set_ctor_layout_check_ctor_layout(m: &mut CoreM<'_>, layout: &CtorLayout) -> Res<()> {
    use lean_types::lean::compiler::lcnf::to_impure_type::CtorLayoutApi as _;
    lean_obj::import! {
        fn ctor_info_check_valid(m: &mut CoreM<'_>, info: CtorInfo) -> Result<Obj, Exception> =
            "l_Lean_Compiler_LCNF_CtorInfo_checkValid"(info, m..2);
    }
    ctor_info_check_valid(m, layout.ctor_info().clone()).map(drop)
}

/// `setCtorLayout.fillCache`: the layout of constructor `ctorName` from its fields' impure types
/// (in a telescope of its type): object fields in order (past `maxCtorNumObjs`, spilled into a
/// chain of spill objects), then the `USize` fields, then the scalars by decreasing size.
pub fn set_ctor_layout_fill_cache(m: &mut CoreM<'_>, ctor_name: &Name) -> Res<CtorLayout> {
    use lean_types::lean::declaration::{ConstantValApi as _, ConstructorValApi as _};
    let found = crate::env::environment::find_q(m.env(), ctor_name.clone(), false);
    let Some(ConstantInfoView::CtorInfo { val }) = found.get().map(|ci| ci.view()) else {
        return unreachable_at(FILL_CACHE, 227, 66);
    };
    let cidx = val.cidx().clone();
    let num_params = val.num_params().to_small().unwrap_or(usize::MAX);
    let num_fields = val.num_fields().to_small().unwrap_or(usize::MAX);
    let ctor_type = val.to_constant_val().r#type().clone();
    let name = ctor_name.clone();
    // The constructor's name and index travel as the closure's captured objects.
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![name.into_obj(), cidx.into_obj()],
        2,
        move |meta, caps, a| {
            let params = LArray::<Expr>::from_obj(a[0].clone());
            let (name, cidx) = (Name::cast_ref(&caps[0]), Nat::cast_ref(&caps[1]));
            fill_cache_layout(meta, name, cidx, &params, num_params, num_fields)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    );
    run_meta(m, |mm| {
        crate::meta::scoped::exports::forall_telescope_reducing_imp(
            mm,
            ctor_type,
            k.into_obj(),
            false,
            false,
        )
        .map(CtorLayout::from_obj)
    })
}

/// `fillCache`'s telescope body over the constructor's parameters and fields `params`.
fn fill_cache_layout(
    meta: &mut lean_types::monad::MetaM<'_>,
    ctor_name: &Name,
    cidx: &Nat,
    params: &LArray<Expr>,
    num_params: usize,
    num_fields: usize,
) -> Res<CtorLayout> {
    use lean_types::lean::compiler::lcnf::to_impure_type::{
        CtorFieldInfoApi as _, CtorLayoutApi as _,
    };
    let mut fields: Vec<CtorFieldInfo> = Vec::with_capacity(num_fields);
    let mut next_idx = 0usize;
    let (mut has1, mut has2, mut has4, mut has8) = (false, false, false, false);
    // `params[numParams...(numParams + numFields)]`
    for field in params.iter().skip(num_params).take(num_fields) {
        let ExprView::Fvar { fvar_id } = field.view() else {
            unreachable!("forallTelescopeReducing: a parameter is a free variable");
        };
        let field_type = crate::meta::meta_basic::exports::fvar_id_get_type(meta, fvar_id.clone())?;
        let lcnf_field_type =
            crate::compiler::lcnf::types::meta_entries::to_lcnf_type(meta, field_type)?;
        let mono_field_type = crate::compiler::lcnf::mono_types::to_mono_type_entry(
            meta.inner_mut(),
            lcnf_field_type,
        )?;
        let ir_field_type = to_impure_type(meta.inner_mut(), &mono_field_type)?;
        let t = &ir_field_type;
        let scalar = |sz: usize| CtorFieldInfo::scalar(Nat::small(sz), Nat::small(0), t.clone());
        let f = if is_ty(t, OBJ_N.get()) || is_ty(t, TAGGED_N.get()) || is_ty(t, TOBJ_N.get()) {
            next_idx += 1;
            CtorFieldInfo::object(Nat::small(next_idx - 1), t.clone())
        } else if is_ty(t, USIZE_N.get()) {
            CtorFieldInfo::usize(Nat::small(0))
        } else if is_ty(t, ERASED_N.get()) {
            CtorFieldInfo::erased()
        } else if is_ty(t, VOID_N.get()) {
            CtorFieldInfo::void()
        } else if is_ty(t, UINT8_N.get()) {
            has1 = true;
            scalar(1)
        } else if is_ty(t, UINT16_N.get()) {
            has2 = true;
            scalar(2)
        } else if is_ty(t, UINT32_N.get()) || is_ty(t, FLOAT32_N.get()) {
            has4 = true;
            scalar(4)
        } else if is_ty(t, UINT64_N.get()) || is_ty(t, FLOAT_N.get()) {
            has8 = true;
            scalar(8)
        } else {
            return unreachable_at(FILL_CACHE, 266, 15);
        };
        fields.push(f);
    }

    if num_spill_objs(&Nat::small(next_idx)).to_small() != Some(0) {
        let link = spill_link_idx()
            .to_small()
            .expect("maxCtorNumObjs - 1 is small");
        for f in fields.iter_mut() {
            if let CtorFieldInfoView::Object { i, r#type } = f.view() {
                let i = i.to_small().expect("an object field's index is small");
                if i / link != 0 {
                    *f = CtorFieldInfo::spilled(
                        Nat::small(i / link),
                        Nat::small(i % link),
                        r#type.clone(),
                    );
                }
            }
        }
        next_idx = link + 1;
    }

    let num_objs = next_idx;
    for f in fields.iter_mut() {
        if let CtorFieldInfoView::Usize { .. } = f.view() {
            *f = CtorFieldInfo::usize(Nat::small(next_idx));
            next_idx += 1;
        }
    }
    let num_usize = next_idx - num_objs;
    // `adjustScalarsForSize` for 8, 4, 2 and 1 bytes, each only when such a scalar is present.
    let mut next_offset = 0usize;
    for (present, size) in [(has8, 8usize), (has4, 4), (has2, 2), (has1, 1)] {
        if !present {
            continue;
        }
        for f in fields.iter_mut() {
            if let CtorFieldInfoView::Scalar { sz, r#type, .. } = f.view() {
                if sz.to_small() == Some(size) {
                    *f = CtorFieldInfo::scalar(sz.clone(), Nat::small(next_offset), r#type.clone());
                    next_offset += size;
                }
            }
        }
    }
    Ok(CtorLayout::mk(
        CtorInfo::mk(
            ctor_name.clone(),
            cidx.clone(),
            Nat::small(num_objs),
            Nat::small(num_usize),
            Nat::small(next_offset),
        ),
        LArray::from_vec(fields),
    ))
}

/// `compileInductives typeNames`: computes and records every cross-module compiler cache of the
/// inductive types among `typeNames` and their constructors, phase by phase across the (possibly
/// mutual) block, each phase reading only caches an earlier one filled.
#[lean_obj::lean_export("Lean.Compiler.LCNF.compileInductives", boxed)]
pub fn compile_inductives(m: &mut CoreM<'_>, type_names: &LArray<Name>) -> Res<()> {
    use lean_types::lean::declaration::{ConstantValApi as _, InductiveValApi as _};
    let names: Vec<Name> = type_names
        .iter()
        .filter(|n| is_induct(&m.env(), n))
        .cloned()
        .collect();
    for n in &names {
        crate::compiler::lcnf::mono_types::set_has_trivial_structure_q(m, n.clone())?;
        set_has_trivial_impure_structure_q(m, n.clone())?;
    }
    for n in &names {
        crate::compiler::lcnf::mono_types::set_other_decl_mono_type(m, n.clone())?;
        set_impure_type(m, n.clone())?;
    }
    for n in &names {
        let ci = crate::core::rt::monad_env::get_const_info(m, n.clone())?;
        let ConstantInfoView::InductInfo { val } = ci.view() else {
            return unreachable_at("Lean.Compiler.LCNF.compileInductives", 338, 49);
        };
        let ty = val.to_constant_val().r#type().clone();
        let ctors: Vec<Name> = val.ctors().iter().cloned().collect();
        // v4.36 gives a predicate's constructors no layout; before, every constructor had one.
        let is_pred = slean_version::LEAN_MINOR >= 36
            && run_meta(m, |mm| {
                crate::meta::infer_type::exports::is_prop_former_type(mm, ty)
            })?;
        for c in ctors {
            crate::compiler::lcnf::mono_types::set_other_decl_mono_type(m, c.clone())?;
            if !is_pred {
                set_ctor_layout(m, c)?;
            }
        }
    }
    Ok(())
}
