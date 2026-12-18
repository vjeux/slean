//! Port of Lean v4.37.0's `Lean.Meta.Tactic.Grind.PropagatorAttr`
//! (Lean/Meta/Tactic/Grind/PropagatorAttr.lean): the builtin `grind` propagators, registered by
//! the generated initializers of `[builtin_grind_propagator]` declarations into
//! `builtinPropagatorsRef`. The attribute's registration (the module's initializer) stays
//! compiled; its `add` handler, `addBuiltin`, runs here.

use lean_obj::{LArray, LString, Obj};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi as IoErrorApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::propagator_attr::{
    BuiltinPropagators, BuiltinPropagatorsApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use slean_rt::containers::hash_map::HashMapExt;

type Res<T> = Result<T, lean_types::lean::exception::Exception>;

crate::name! {
    K_SIMP_POST = "Lean.Parser.Tactic.simpPost",
    N_REGISTER_UP = "Lean.Meta.Grind.registerBuiltinUpwardPropagator",
    N_REGISTER_DOWN = "Lean.Meta.Grind.registerBuiltinDownwardPropagator",
    N_DECLARE = "declare",
}

/// `PropagatorMap.insert m declName p`: `p` in front of `declName`'s propagators.
#[lean_obj::lean_export("Lean.Meta.Grind.PropagatorMap.insert")]
pub fn propagator_map_insert(
    m: HashMap<Name, List<Obj>>,
    decl_name: Name,
    p: Obj,
) -> HashMap<Name, List<Obj>> {
    let ps = m.get(&decl_name).cloned().unwrap_or_else(List::nil);
    m.insert(decl_name, List::cons(p, ps))
}

/// `registerBuiltinPropagatorCore declName up proc`: `proc` added to the upward or downward
/// propagators of `declName`, during initialization only.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.PropagatorAttr.0.Lean.Meta.Grind.registerBuiltinPropagatorCore",
    io,
    boxed
)]
pub fn register_builtin_propagator_core(
    decl_name: Name,
    up: bool,
    proc_: Obj,
) -> Result<(), IoError> {
    if !crate::data::util::importing_flag::initializing() {
        return Err(IoError::user_error(LString::new(
            "invalid builtin `grind` propagator declaration, it can only be registered during initialization",
        )));
    }
    let r = lean_obj::monad::LeanRef::<BuiltinPropagators>::new(
        crate::lean_globals::lean::meta::tactic::grind::propagator_attr::BUILTIN_PROPAGATORS_REF
            .get()
            .clone(),
    )
    .expect("builtinPropagatorsRef: an IO.Ref");
    r.modify(|b| {
        let (up_map, down_map) = (b.up().clone(), b.down().clone());
        if up {
            BuiltinPropagators::mk(propagator_map_insert(up_map, decl_name, proc_), down_map)
        } else {
            BuiltinPropagators::mk(up_map, propagator_map_insert(down_map, decl_name, proc_))
        }
    });
    Ok(())
}

/// `registerBuiltinUpwardPropagator declName proc`.
#[lean_obj::lean_export("Lean.Meta.Grind.registerBuiltinUpwardPropagator", io, boxed)]
pub fn register_builtin_upward_propagator(decl_name: Name, proc_: Obj) -> Result<(), IoError> {
    register_builtin_propagator_core(decl_name, true, proc_)
}

/// `registerBuiltinDownwardPropagator declName proc`.
#[lean_obj::lean_export("Lean.Meta.Grind.registerBuiltinDownwardPropagator", io, boxed)]
pub fn register_builtin_downward_propagator(decl_name: Name, proc_: Obj) -> Result<(), IoError> {
    register_builtin_propagator_core(decl_name, false, proc_)
}

/// `withRef ref x` at `MetaM`: `x` with Core's reference at `ref` when it has a position.
fn with_ref<R>(m: &mut MetaM<'_>, r: &Syntax, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), f)
}

/// `throwErrorAt ref msg` at `MetaM`.
fn throw_error_at<T>(
    m: &mut MetaM<'_>,
    r: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Result<T, lean_types::lean::exception::Exception> {
    with_ref(m, r, |m| crate::meta::imports::throw_error_meta(m, msg))
}

/// `resolveGlobalConstNoOverload id` at `MetaM` (src/Lean/ResolveName.lean): the identifier's
/// preresolved declarations, else (at the identifier) its global resolutions without a field
/// projection, which must exist (`throwUnknownConstantAt`); exactly one, else the ambiguity error.
fn resolve_global_const_no_overload(
    m: &mut MetaM<'_>,
    id: &Syntax,
) -> Result<Name, lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{PreresolvedView, SyntaxView};
    let cs: Vec<Name> = match id.view() {
        SyntaxView::Ident {
            val, preresolved, ..
        } => {
            let pre: Vec<Name> = preresolved
                .iter()
                .filter_map(|p| match p.view() {
                    PreresolvedView::Decl { n, fields } if fields.is_nil() => Some(n.clone()),
                    _ => None,
                })
                .collect();
            if !pre.is_empty() {
                pre
            } else {
                let n = val.clone();
                with_ref(m, id, |m| {
                    use crate::core::rt::core_m::CoreOps as _;
                    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
                    let ctx = m.inner().ctx().clone();
                    let opts = crate::env::core_m_ops::checked_options(&ctx);
                    let cs = crate::env::resolve_name::resolve_global_name(
                        m.inner().env(),
                        &opts,
                        ctx.to_cold().curr_namespace().clone(),
                        ctx.to_cold().open_decls().clone(),
                        n.clone(),
                    );
                    let cs: Vec<Name> = cs
                        .iter()
                        .filter(|c| c.snd().is_nil())
                        .map(|c| c.fst().clone())
                        .collect();
                    if cs.is_empty() {
                        return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(
                            m,
                            n.clone(),
                        )
                        .map(|_| Vec::new());
                    }
                    Ok(cs)
                })?
            }
        }
        _ => {
            return throw_error_at(
                m,
                id,
                crate::core::rt::message::of_str("expected identifier"),
            );
        }
    };
    if let [c] = cs.as_slice() {
        return Ok(c.clone());
    }
    // `throwErrorAt id s!"ambiguous identifier `{id}`, possible interpretations: {cs.map mkConst}"`
    // (`resolveGlobalConst` never returns an empty list).
    let to_string = lean_obj::closure::Closure::from_obj(
        slean_init::lean_globals::init::data::format::syntax::INST_TO_STRING
            .get()
            .clone()
            .into_obj(),
    );
    let id_str = lean_obj::LString::from_obj(to_string.apply(vec![id.clone().into_obj()]));
    let consts: Vec<String> = cs
        .iter()
        .map(|c| {
            let e = crate::data::vocab::expr::mk_const(c.clone(), lean_types::List::nil());
            slean_leanobj::print::dbg_to_string(&e).as_str().to_owned()
        })
        .collect();
    let msg = format!(
        "ambiguous identifier `{}`, possible interpretations: [{}]",
        id_str.as_str(),
        consts.join(", ")
    );
    throw_error_at(
        m,
        id,
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            &msg,
        )),
    )
}

/// `addBuiltin propagatorName stx`: the builtin initializer `registerBuiltin(Up|Down)wardPropagator
/// declName propagatorName` declared for the attribute's target (`↑` in the syntax: upward), under
/// `MetaM.run'` and `withoutExporting`.
pub fn add_builtin(c: &mut CoreM<'_>, propagator_name: Name, stx: &Syntax) -> Res<()> {
    use lean_obj::monad::MonadHandle as _;
    let arg = |i: usize| {
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(i))
    };
    let up = slean_init::core_data::init::prelude::syntax_get_kind(arg(1)) == *K_SIMP_POST.get();
    let add_decl_name = if up {
        N_REGISTER_UP.get()
    } else {
        N_REGISTER_DOWN.get()
    }
    .clone();
    let id = arg(2);
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, c.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        let m: &mut MetaM<'_> = &mut m3;
        crate::meta::imports::without_exporting(m, |m| {
            let decl_name = resolve_global_const_no_overload(m, &id)?;
            let nil = || lean_types::List::nil();
            let f = crate::data::vocab::expr::mk_const(add_decl_name.clone(), nil());
            let args = LArray::from_vec(vec![
                crate::data::vocab::to_expr::name_to_expr_aux(decl_name),
                crate::data::vocab::expr::mk_const(propagator_name.clone(), nil()),
            ]);
            let val: Expr = crate::data::vocab::expr::mk_app_n(f, &args);
            let core = m.inner_mut();
            let init_decl_name = crate::env::core_m_ops::mk_fresh_user_name(
                core,
                slean_init::core_data::init::prelude::name_append(
                    propagator_name.clone(),
                    N_DECLARE.get().clone(),
                ),
            )?;
            crate::compiler_ir::compiler::init_attr::declare_builtin(core, init_decl_name, val)
                .map(drop)
        })
    });
    r
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Grind.PropagatorAttr.0.Lean.Meta.Grind.addBuiltin",
        boxed
    )]
    pub fn add_builtin(c: &mut CoreM<'_>, propagator_name: Name, stx: &Syntax) -> Res<()> {
        super::add_builtin(c, propagator_name, stx)
    }
}

// ---- Startup code (spec 002 FR24): `builtinPropagatorsRef` and the `grindPropagatorBuiltinAttr`
// attribute, whose `add`/`erase` are paps of the initFn lambdas' exported entries (FR26).

/// `builtin_initialize builtinPropagatorsRef : IO.Ref BuiltinPropagators ← IO.mkRef {}`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.PropagatorAttr.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.PropagatorAttr.3194545076._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_propagators_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let empty = ::lean_types::lean::meta::tactic::grind::propagator_attr::lean_meta_grind_inst_inhabited_builtin_propagators_default::<crate::data::derive_rt::Rt>();
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty.into_obj())
            .as_obj()
            .clone(),
    )
}

/// The attribute's `add` (`initFn._lam_0`): `addBuiltin declName stx`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.PropagatorAttr.0.Lean.Meta.Grind.initFn._lam_0._@.Lean.Meta.Tactic.Grind.PropagatorAttr.2283482573._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn propagator_attr_add(
    c: &mut CoreM<'_>,
    decl: lean_obj::Obj,
    stx: &lean_obj::Obj,
    _kind: u8,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    add_builtin(c, Name::from_obj(decl), Syntax::cast_ref(stx))?;
    Ok(lean_obj::Obj::boxed(0))
}

/// The attribute's `erase` (`initFn._lam_1`): `throwError "Not implemented yet,
/// [-builtin_simproc]"`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.PropagatorAttr.0.Lean.Meta.Grind.initFn._lam_1._@.Lean.Meta.Tactic.Grind.PropagatorAttr.2283482573._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn propagator_attr_erase(
    c: &mut CoreM<'_>,
    _decl: &lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    let msg = crate::data::vocab::message_format::string_to_message_data_port(
        lean_obj::LString::new("Not implemented yet, [-builtin_simproc]"),
    );
    crate::core::rt::monad_env::throw_error(c, msg)
}

lean_obj::import! {
    pap fn propagator_attr_add_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Meta_Tactic_Grind_PropagatorAttr_0__Lean_Meta_Grind_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_PropagatorAttr_2283482573____hygCtx___hyg_2____boxed" / 6;
    pap fn propagator_attr_erase_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Meta_Tactic_Grind_PropagatorAttr_0__Lean_Meta_Grind_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_PropagatorAttr_2283482573____hygCtx___hyg_2____boxed" / 4;
}

/// `builtin_initialize registerBuiltinAttribute { ref := decl_name%, name :=
/// `grindPropagatorBuiltinAttr, descr := "Builtin `grind` propagator procedure", applicationTime
/// := .afterCompilation, … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.PropagatorAttr.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.PropagatorAttr.2283482573._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_grind_propagator_builtin_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::attributes::AttributeApplicationTime;
    crate::meta::startup::register_builtin_attribute(
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Meta", "Tactic", "Grind", "PropagatorAttr"],
            &["Lean", "Meta", "Grind", "initFn"],
            2283482573,
            2,
        ),
        crate::core::rt::names::name(&["grindPropagatorBuiltinAttr"]),
        "Builtin `grind` propagator procedure",
        AttributeApplicationTime::AfterCompilation,
        propagator_attr_add_pap(),
        propagator_attr_erase_pap(),
    )
}
