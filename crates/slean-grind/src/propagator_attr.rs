//! Port of Lean v4.36.0's `Lean.Meta.Tactic.Grind.PropagatorAttr`
//! (Lean/Meta/Tactic/Grind/PropagatorAttr.lean): the builtin `grind` propagators, registered by
//! the generated initializers of `[builtin_grind_propagator]` declarations into
//! `builtinPropagatorsRef`. The attribute's registration (the module's initializer) stays
//! compiled; its `add` handler, `addBuiltin`, runs here.

use lean_containers::hash_map::HashMapExt;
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

type Res<T> = Result<T, lean_types::lean::exception::Exception>;

slean_sym::name! {
    K_SIMP_POST = "Lean.Parser.Tactic.simpPost",
    N_REGISTER_UP = "Lean.Meta.Grind.registerBuiltinUpwardPropagator",
    N_REGISTER_DOWN = "Lean.Meta.Grind.registerBuiltinDownwardPropagator",
    N_DECLARE = "declare",
}

/// `PropagatorMap.insert m declName p`: `p` in front of `declName`'s propagators.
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
pub fn register_builtin_propagator_core(
    decl_name: Name,
    up: bool,
    proc_: Obj,
) -> Result<(), IoError> {
    if !lean_calls::lean::importing_flag::initializing() {
        return Err(IoError::user_error(LString::new(
            "invalid builtin `grind` propagator declaration, it can only be registered during initialization",
        )));
    }
    let r = lean_obj::monad::LeanRef::<BuiltinPropagators>::new(
        lean_calls::lean::meta::tactic::grind::propagator_attr::BUILTIN_PROPAGATORS_REF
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
pub fn register_builtin_upward_propagator(decl_name: Name, proc_: Obj) -> Result<(), IoError> {
    register_builtin_propagator_core(decl_name, true, proc_)
}

/// `registerBuiltinDownwardPropagator declName proc`.
pub fn register_builtin_downward_propagator(decl_name: Name, proc_: Obj) -> Result<(), IoError> {
    register_builtin_propagator_core(decl_name, false, proc_)
}

lean_obj::import! {
    // `resolveGlobalConstNoOverload` at `MetaM` (this module's specialization).
    #[slot]
    fn resolve_global_const_no_overload(m: &mut MetaM<'_>, id: Syntax) -> core::result::Result<Name, lean_types::lean::exception::Exception> = "l_Lean_resolveGlobalConstNoOverload___at___00__private_Lean_Meta_Tactic_Grind_PropagatorAttr_0__Lean_Meta_Grind_addBuiltin_spec__0"(id, m..4);
}

/// `addBuiltin propagatorName stx`: the builtin initializer `registerBuiltin(Up|Down)wardPropagator
/// declName propagatorName` declared for the attribute's target (`↑` in the syntax: upward), under
/// `MetaM.run'` and `withoutExporting`.
pub fn add_builtin(c: &mut CoreM<'_>, propagator_name: Name, stx: &Syntax) -> Res<()> {
    use lean_obj::monad::MonadHandle as _;
    let arg = |i: usize| lean_calls::init::prelude::get_arg(stx, &lean_obj::Nat::small(i));
    let up = lean_calls::init::prelude::get_kind(arg(1)) == *K_SIMP_POST.get();
    let add_decl_name = if up {
        N_REGISTER_UP.get()
    } else {
        N_REGISTER_DOWN.get()
    }
    .clone();
    let id = arg(2);
    let ctx = lean_calls::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = lean_calls::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, c.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        let m: &mut MetaM<'_> = &mut m3;
        slean_meta::imports::without_exporting(m, |m| {
            let decl_name = resolve_global_const_no_overload(m, id.clone())?;
            let nil = || lean_types::List::nil();
            let f = lean_calls::lean::expr::mk_const(add_decl_name.clone(), nil());
            let args = LArray::from_vec(vec![
                lean_calls::lean::to_expr::name_to_expr_aux(decl_name),
                lean_calls::lean::expr::mk_const(propagator_name.clone(), nil()),
            ]);
            let val: Expr = lean_calls::lean::expr::mk_app_n(f, &args);
            let core = m.inner_mut();
            let init_decl_name = lean_calls::lean::core_m::mk_fresh_user_name(
                core,
                lean_calls::init::prelude::name_append(
                    propagator_name.clone(),
                    N_DECLARE.get().clone(),
                ),
            )?;
            lean_calls::lean::compiler::init_attr::declare_builtin(core, init_decl_name, val)
                .map(drop)
        })
    });
    r
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn add_builtin(c: &mut CoreM<'_>, propagator_name: Name, stx: &Syntax) -> Res<()> {
        super::add_builtin(c, propagator_name, stx)
    }
}
