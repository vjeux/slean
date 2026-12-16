//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/SynthInstance.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): type class synthesis for `sym`, with core's builtin `Nat`/`Int`
//! instances (`getBuiltinInstance?`) and the instances registered by satellite modules
//! (`registerInstance`) taking precedence.
//!
//! `builtinInsts` is built here (a global, read through lean-calls). Safe code over lean-types
//! handles and lean-containers, calling compiled Lean through lean-calls and slean-meta's
//! `SynthInstance`; its C entries are generated (`ports.txt`, `gen/exports.rs`).

use lean_containers::{HashMapExt, PersistentHashMapExt};
use lean_obj::Value;
use lean_obj::except::catch_internal_id;
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_core::rt::trace::TraceM;
use slean_core::rt::views::ExprExt;
use slean_meta::basic::MetaOps;

type Res<T> = Result<T, Exception>;
/// `Sym.State.instanceOverrides`.
type Overrides = PersistentHashMap<Expr, Expr>;

/// `getBuiltinInstance? type`: core's instance for `type` (`HAdd Int Int Int`, ...).
pub fn get_builtin_instance_q(ty: &Expr) -> LOption<Expr> {
    // spec 036 FR4: v4.37 adds parametric numeral and decidability instances: its compiled
    // original there.
    slean_version::if_else_ge_4_37!({ get_builtin_instance_v437(ty) } else {
        LOption::from_option(
            crate::lean_globals::lean::meta::sym::synth_instance::BUILTIN_INSTS
                .get()
                .get(ty)
                .cloned(),
        )
    })
}

/// `synthInstanceMeta? type`'s body: the builtin instance, else `synthInstanceCore? type none`
/// with `isDefEqStuck` read as no instance.
fn synth_instance_meta_body(m: &mut MetaM<'_>, ty: Expr) -> Res<Option<Expr>> {
    if let Some(inst) = get_builtin_instance_q(&ty).get() {
        return Ok(Some(inst.clone()));
    }
    let id = slean_meta::imports::is_def_eq_stuck_exception_id();
    catch_internal_id(
        m,
        id,
        |m| slean_meta::synth_instance::synth_instance_core(m, ty, None),
        |_, _| Ok(None),
    )
}

/// `synthInstanceMeta? type`, under `profileitM Exception "sym typeclass inference"` (decl
/// `type.getAppFn.constName?.getD .anonymous`) when the profiler is on.
#[allow(unreachable_code)]
pub fn synth_instance_meta_q(m: &mut MetaM<'_>, ty: Expr) -> Res<LOption<Expr>> {
    // spec 036 FR4: v4.37's `synthInstanceMeta?` (builtin algebraic instances of `Int`/`Nat`/
    // `Prop`, `IsCharP`/`PowIdentity` queries) is held there: its compiled original.
    slean_version::if_ge_4_37! {
        return synth_instance_meta_v437(m, ty);
    }
    let opts = m.options().clone();
    if !slean_meta::imports::get_profiler(&opts) {
        return synth_instance_meta_body(m, ty).map(LOption::from_option);
    }
    let decl = ty
        .get_app_fn()
        .const_name()
        .cloned()
        .unwrap_or_else(Name::anonymous);
    slean_meta::imports::profileit_meta(m, "sym typeclass inference", &opts, decl, move |m| {
        synth_instance_meta_body(m, ty.clone())
    })
    .map(LOption::from_option)
}

/// `registerInstance type inst`: `inst` is the instance `synthInstance?` returns for `type`.
pub fn register_instance(s: &mut SymM<'_>, ty: Expr, inst: Expr) -> Res<()> {
    s.state().update(|st| {
        let m = Overrides::from_obj(st.instance_overrides().clone()).insert(ty, inst);
        st.with_instance_overrides(m.into_obj())
    });
    Ok(())
}

/// `synthInstance? type`: the registered instance, else [`synth_instance_meta_q`].
pub fn synth_instance_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Expr>> {
    if let Some(inst) = s.with_state(|st| {
        Overrides::cast_ref(st.instance_overrides())
            .find(&ty)
            .cloned()
    }) {
        return Ok(LOption::some(inst));
    }
    synth_instance_meta_q(s.inner_mut(), ty)
}

/// `synthInstance type`: an error when there is no instance.
pub fn synth_instance(s: &mut SymM<'_>, ty: Expr) -> Res<Expr> {
    match synth_instance_q(s, ty.clone())?.get() {
        Some(inst) => Ok(inst.clone()),
        None => {
            let msg = slean_core::m!(
                "`sym` failed to find instance",
                slean_core::rt::message::indent_expr(&ty)
            );
            let r = s.inner().inner().ref_();
            let msg = s.inner_mut().add_message_context(msg)?;
            Err(Exception::error(r, msg))
        }
    }
}

/// `synthInstanceAndAssign x type`: `isDefEq x val` for the instance `val` of `type`, `false`
/// when there is none.
pub fn synth_instance_and_assign(s: &mut SymM<'_>, x: Expr, ty: Expr) -> Res<bool> {
    let Some(val) = synth_instance_q(s, ty)?.get().cloned() else {
        return Ok(false);
    };
    s.inner_mut().is_def_eq(x, val)
}

/// `builtinInsts` (private): core's instances of `Nat` and `Int` arithmetic and order, keyed by
/// their class applications (`Std.HashMap.ofList`, inserted in order).
pub fn builtin_insts() -> lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Expr> {
    use lean_types::lean::level::{Level, LevelApi};
    let nat = || {
        slean_data::lean_globals::lean::expr::NAT_MK_TYPE
            .get()
            .clone()
    };
    let int = || {
        slean_data::lean_globals::lean::expr::INT_MK_TYPE
            .get()
            .clone()
    };
    let c = |n: &str, levels: usize| {
        let name = n.split('.').fold(Name::anonymous(), |p, s| {
            Name::str(p, lean_obj::LString::new(s))
        });
        let us = (0..levels).fold(lean_types::List::nil(), |l, _| {
            lean_types::List::cons(Level::zero(), l)
        });
        slean_data::vocab::expr::mk_const(name, us)
    };
    let h =
        |cls: &str, a: Expr, b: Expr, r: Expr| slean_data::vocab::expr::mk_app3(c(cls, 3), a, b, r);
    let u = |cls: &str, a: Expr| slean_data::vocab::expr::mk_app(c(cls, 1), a);
    let pow = |a: Expr, b: Expr| slean_data::vocab::expr::mk_app2(c("Pow", 2), a, b);
    let entries: Vec<(Expr, Expr)> = vec![
        (
            h("HAdd", nat(), nat(), nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_H_ADD
                .get()
                .clone(),
        ),
        (
            h("HSub", nat(), nat(), nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_H_SUB
                .get()
                .clone(),
        ),
        (
            h("HMul", nat(), nat(), nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_H_MUL
                .get()
                .clone(),
        ),
        (
            h("HDiv", nat(), nat(), nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_H_DIV
                .get()
                .clone(),
        ),
        (
            h("HMod", nat(), nat(), nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_H_MOD
                .get()
                .clone(),
        ),
        (
            h("HPow", nat(), nat(), nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_H_POW
                .get()
                .clone(),
        ),
        (
            u("Add", nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_ADD
                .get()
                .clone(),
        ),
        (
            u("Sub", nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_SUB
                .get()
                .clone(),
        ),
        (
            u("Mul", nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_MUL
                .get()
                .clone(),
        ),
        (
            u("Div", nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_DIV
                .get()
                .clone(),
        ),
        (
            u("Mod", nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_MOD
                .get()
                .clone(),
        ),
        (
            pow(nat(), nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_POW
                .get()
                .clone(),
        ),
        (
            u("NatPow", nat()),
            slean_data::lean_globals::lean::expr::MK_INST_NAT_POW
                .get()
                .clone(),
        ),
        (
            u("LT", nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_LT
                .get()
                .clone(),
        ),
        (
            u("LE", nat()),
            slean_data::lean_globals::lean::expr::NAT_MK_INST_LE
                .get()
                .clone(),
        ),
        (
            h("HAdd", int(), int(), int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_H_ADD
                .get()
                .clone(),
        ),
        (
            h("HSub", int(), int(), int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_H_SUB
                .get()
                .clone(),
        ),
        (
            h("HMul", int(), int(), int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_H_MUL
                .get()
                .clone(),
        ),
        (
            h("HDiv", int(), int(), int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_H_DIV
                .get()
                .clone(),
        ),
        (
            h("HMod", int(), int(), int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_H_MOD
                .get()
                .clone(),
        ),
        (
            h("HPow", int(), nat(), int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_H_POW
                .get()
                .clone(),
        ),
        (
            u("Add", int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_ADD
                .get()
                .clone(),
        ),
        (
            u("Sub", int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_SUB
                .get()
                .clone(),
        ),
        (
            u("Mul", int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_MUL
                .get()
                .clone(),
        ),
        (
            u("Div", int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_DIV
                .get()
                .clone(),
        ),
        (
            u("Mod", int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_MOD
                .get()
                .clone(),
        ),
        (
            pow(int(), nat()),
            slean_data::lean_globals::lean::expr::MK_INST_POW_NAT
                .get()
                .clone(),
        ),
        (
            u("NatPow", int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_POW
                .get()
                .clone(),
        ),
        (
            u("Neg", int()),
            slean_data::lean_globals::lean::expr::MK_INST_NEG
                .get()
                .clone(),
        ),
        (
            u("LT", int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_LT
                .get()
                .clone(),
        ),
        (
            u("LE", int()),
            slean_data::lean_globals::lean::expr::INT_MK_INST_LE
                .get()
                .clone(),
        ),
    ];
    // v4.35's table has no component classes (`Add Nat`, `Pow Int Nat`, `NatPow Int`, `Neg Int`, ...):
    // only the heterogeneous operators and the orders (spec 036 FR4).
    let entries: Vec<(Expr, Expr)> = slean_version::if_else_ge_4_36!({ entries } else {
        entries
            .into_iter()
            .filter(|(k, _)| {
                let lean_types::lean::expr::ExprView::Const { decl_name, .. } = k.get_app_fn().view()
                else {
                    return true;
                };
                !["Add", "Sub", "Mul", "Div", "Mod", "Pow", "NatPow", "Neg"]
                    .iter()
                    .any(|s| *decl_name == Name::str(Name::anonymous(), lean_obj::LString::new(s)))
            })
            .collect()
    });
    entries.into_iter().fold(
        lean_types::lean_std::data::hash_map::basic::HashMap::empty(),
        |m, (k, v)| m.insert(k, v),
    )
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `getBuiltinInstance? type`: v4.37's compiled original.
        fn get_builtin_instance_v437(ty0: &Expr) -> LOption<Expr> = "l_Lean_Meta_Sym_getBuiltinInstance_x3f"(ty0);
        /// `synthInstanceMeta? type`: v4.37's compiled original.
        fn synth_instance_meta_v437(m: &mut MetaM<'_>, ty0: Expr) -> core::result::Result<LOption<Expr>, lean_types::lean::exception::Exception> = "l_Lean_Meta_Sym_synthInstanceMeta_x3f"(ty0, m..4);
    }
}
