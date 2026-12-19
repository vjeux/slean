//! Startup code of `Lean.Util.PPExt` (`src/Lean/Util/PPExt.lean`): its `register_builtin_option`s'
//! `initFn`s (each registers the option and returns it). Ported by compiler-ir for runtime (the
//! coordinator's startup work).

crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.Util.PPExt.0.Lean.initFn._@.Lean.Util.PPExt.2520900279._hygCtx._hyg.4", io, boxed)] init_fn_pp_raw = "pp.raw": Bool = false,
        "(pretty printer) print raw expression/syntax tree";
    #[lean_obj::lean_export("_private.Lean.Util.PPExt.0.Lean.initFn._@.Lean.Util.PPExt.2448793243._hygCtx._hyg.4", io, boxed)] init_fn_pp_raw_show_info = "pp.raw.showInfo": Bool = false,
        "(pretty printer) print `SourceInfo` metadata with raw printer";
    #[lean_obj::lean_export("_private.Lean.Util.PPExt.0.Lean.initFn._@.Lean.Util.PPExt.3942376209._hygCtx._hyg.4", io, boxed)] init_fn_pp_raw_max_depth = "pp.raw.maxDepth": Nat = 32,
        "(pretty printer) maximum `Syntax` depth for raw printer";
    #[lean_obj::lean_export("_private.Lean.Util.PPExt.0.Lean.initFn._@.Lean.Util.PPExt.3629515885._hygCtx._hyg.4", io, boxed)] init_fn_pp_raw_on_error = "pp.rawOnError": Bool = false,
        "(pretty printer) fallback to 'raw' printer when pretty printer fails";
}

/// `builtin_initialize ppFnsRef : IO.Ref PPFns ← IO.mkRef { ppExprWithInfos := fun _ e => return
/// format (toString e), ppConstNameWithInfos := …, ppTerm := …, ppLevel := …, ppGoal := … }`: its
/// `initFn` (the five raw printers are the compiled `initFn` lambdas).
#[lean_obj::lean_export(
    "_private.Lean.Util.PPExt.0.Lean.initFn._@.Lean.Util.PPExt.491208886._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_pp_fns_ref() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::util::pp_ext::{PPFns, PPFnsApi as _};
    let fns = PPFns::mk(
        pp_fns_expr().into_obj(),
        pp_fns_const_name().into_obj(),
        pp_fns_term().into_obj(),
        pp_fns_level().into_obj(),
        pp_fns_goal().into_obj(),
    );
    let fns = lean_obj::Shared::new(fns).into_inner();
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(fns.into_obj())
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize ppExt : EnvExtension PPFns ← registerEnvExtension ppFnsRef.get` (`name :=
/// decl_name%`): its `initFn`; the initial state is read from the ref (the compiled `_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Util.PPExt.0.Lean.initFn._@.Lean.Util.PPExt.1764952756._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_pp_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let r = crate::lean_globals::lean::util::pp_ext::PP_FNS_REF
        .get()
        .clone();
    crate::env::environment::register_env_extension(
        lean_obj::Shared::new(pp_ext_mk_initial(r).into_obj()).into_inner(),
        <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
        AsyncMode::main_only(),
        lean_obj::Shared::new(crate::data::data::options::name("Lean.ppExt")).into_inner(),
        false,
        false,
    )
    .map(lean_obj::Value::into_obj)
}

lean_obj::import! {
    pap fn pp_fns_expr() -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__0_00___x40_Lean_Util_PPExt_491208886____hygCtx___hyg_2____boxed" / 3;
    pap fn pp_fns_const_name() -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__1_00___x40_Lean_Util_PPExt_491208886____hygCtx___hyg_2____boxed" / 3;
    pap fn pp_fns_term() -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__2_00___x40_Lean_Util_PPExt_491208886____hygCtx___hyg_2____boxed" / 3;
    pap fn pp_fns_level() -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__3_00___x40_Lean_Util_PPExt_491208886____hygCtx___hyg_2____boxed" / 3;
    pap fn pp_fns_goal() -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__4_00___x40_Lean_Util_PPExt_491208886____hygCtx___hyg_2____boxed" / 3;
    pap fn pp_ext_mk_initial(r: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__0_00___x40_Lean_Util_PPExt_1764952756____hygCtx___hyg_2____boxed" / 2;
}

use lean_obj::{Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi as _};

/// A raw printer's result: the format and no infos.
fn with_empty_infos(f: Format) -> lean_types::lean::util::pp_ext::FormatWithInfos {
    use lean_types::lean::util::pp_ext::{FormatWithInfos, FormatWithInfosApi as _};
    use slean_rt::containers::TreeMapExt as _;
    FormatWithInfos::mk(
        f,
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
    )
}

/// `ppFnsRef`'s `ppExprWithInfos := fun _ e => return format (toString e)`.
#[lean_obj::lean_export(
    "_private.Lean.Util.PPExt.0.Lean.initFn._lam_0._@.Lean.Util.PPExt.491208886._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_pp_fns_ref_lam_0(_ctx: &Obj, e: &Obj) -> Obj {
    let e = <lean_types::lean::expr::Expr as Value>::cast_ref(e);
    let f = Format::text(slean_leanobj::print::dbg_to_string(e));
    lean_obj::closure::est_out(Ok(with_empty_infos(f).into_obj()))
}

/// `ppFnsRef`'s `ppConstNameWithInfos := fun _ n => return format n`.
#[lean_obj::lean_export(
    "_private.Lean.Util.PPExt.0.Lean.initFn._lam_1._@.Lean.Util.PPExt.491208886._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_pp_fns_ref_lam_1(_ctx: &Obj, n: Obj) -> Obj {
    let s = slean_init::core_data::init::data::to_string::name::name_to_string(
        lean_types::init::prelude::Name::from_obj(n),
        true,
    );
    lean_obj::closure::est_out(Ok(with_empty_infos(Format::text(s)).into_obj()))
}

/// `ppFnsRef`'s `ppTerm := fun ctx stx => return formatRawTerm ctx stx`.
#[lean_obj::lean_export(
    "_private.Lean.Util.PPExt.0.Lean.initFn._lam_2._@.Lean.Util.PPExt.491208886._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_pp_fns_ref_lam_2(ctx: &Obj, stx: Obj) -> Obj {
    let ctx = <lean_types::lean::data::pp_context::PPContext as Value>::cast_ref(ctx);
    let f =
        crate::env::pp_ext::format_raw_term(ctx, lean_types::init::prelude::TSyntax::from_obj(stx));
    lean_obj::closure::est_out(Ok(f.into_obj()))
}

/// `ppFnsRef`'s `ppLevel := fun ctx l => return l.format true ctx.mctx.findLevelIndex?`.
#[lean_obj::lean_export(
    "_private.Lean.Util.PPExt.0.Lean.initFn._lam_3._@.Lean.Util.PPExt.491208886._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_pp_fns_ref_lam_3(ctx: Obj, l: Obj) -> Obj {
    use lean_types::lean::data::pp_context::{PPContext, PPContextApi as _};
    let ctx = PPContext::from_obj(ctx);
    let index = find_level_index_q(ctx.mctx().clone().into_obj());
    let f = crate::data::vocab::level_pp::format_entries::level_format(
        lean_types::lean::level::Level::from_obj(l),
        true,
        index.into_obj(),
    );
    lean_obj::closure::est_out(Ok(f.into_obj()))
}

/// `ppFnsRef`'s `ppGoal := fun _ mvarId => return formatRawGoal mvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Util.PPExt.0.Lean.initFn._lam_4._@.Lean.Util.PPExt.491208886._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_pp_fns_ref_lam_4(_ctx: &Obj, mvar_id: Obj) -> Obj {
    let f = crate::env::pp_ext::format_raw_goal(lean_types::lean::expr::MVarId::from_obj(mvar_id));
    lean_obj::closure::est_out(Ok(f.into_obj()))
}

/// `ppExt`'s `ppFnsRef.get`: the ref's value.
#[lean_obj::lean_export(
    "_private.Lean.Util.PPExt.0.Lean.initFn._lam_0._@.Lean.Util.PPExt.1764952756._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_pp_ext_lam_0(r: &Obj) -> Obj {
    let v = lean_obj::monad::LeanRef::<Obj>::new(r.clone())
        .expect("ppFnsRef: an IO.Ref")
        .get();
    lean_obj::closure::est_out(Ok(v))
}

lean_obj::import! {
    /// `MetavarContext.findLevelIndex? mctx` as a closure (its boxed entry).
    pap fn find_level_index_q(mctx: Obj) -> lean_obj::closure::Closure = "l_Lean_MetavarContext_findLevelIndex_x3f___boxed" / 2;
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_instinhabitedppfns_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedPPFns_default___lam__0___boxed" / 3;
        pap fn p_l_lean_instinhabitedppfns_default_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedPPFns_default___lam__1___boxed" / 3;
        pap fn p_l_lean_instinhabitedppfns_default_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedPPFns_default___lam__2___boxed" / 3;
        pap fn p_l_lean_instinhabitedppfns_default_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedPPFns_default___lam__3___boxed" / 3;
        pap fn p_l_lean_instinhabitedppfns_default_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedPPFns_default___lam__4___boxed" / 3;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedPPFns", module = "Lean.Util.PPExt")] pub c_l_lean_instinhabitedppfns "Lean.instInhabitedPPFns" = { c_l_lean_instinhabitedppfns_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedPPFns.default", module = "Lean.Util.PPExt")] pub c_l_lean_instinhabitedppfns_default "Lean.instInhabitedPPFns.default" = {
        let v750_x_1 = obj(p_l_lean_instinhabitedppfns_default_lam_4_boxed_0());
        let v750_x_2 = obj(p_l_lean_instinhabitedppfns_default_lam_3_boxed_0());
        let v750_x_3 = obj(p_l_lean_instinhabitedppfns_default_lam_2_boxed_0());
        let v750_x_4 = obj(p_l_lean_instinhabitedppfns_default_lam_1_boxed_0());
        let v750_x_5 = obj(p_l_lean_instinhabitedppfns_default_lam_0_boxed_0());
        ctor(0, [v750_x_5.clone(), v750_x_4.clone(), v750_x_3.clone(), v750_x_2.clone(), v750_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "pp_ext_startup/derived.rs"]
pub mod derived;
