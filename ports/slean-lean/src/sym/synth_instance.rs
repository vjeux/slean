//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/SynthInstance.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): type class synthesis for `sym`, with core's builtin `Nat`/`Int`
//! instances (`getBuiltinInstance?`) and the instances registered by satellite modules
//! (`registerInstance`) taking precedence.
//!
//! `builtinInsts` is built here (a global, read through its `lean_globals` reader). Safe code over lean-types
//! handles and lean-containers, calling slean-meta's
//! `SynthInstance`; its C entries are generated (by its `#[lean_export]` attributes).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::trace::TraceM;
use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use lean_obj::Value;
use lean_obj::except::catch_internal_id;
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, PersistentHashMapExt};

type Res<T> = Result<T, Exception>;
/// `Sym.State.instanceOverrides`.
type Overrides = PersistentHashMap<Expr, Expr>;

/// `getBuiltinInstance? type`: core's instance for `type` (`HAdd Int Int Int`, ...).
#[lean_obj::lean_export("Lean.Meta.Sym.getBuiltinInstance?", boxed)]
pub fn get_builtin_instance_q(ty: &Expr) -> LOption<Expr> {
    // spec 036 FR4: v4.37 adds parametric numeral and decidability instances: its compiled
    // original there.

    LOption::from_option(
        crate::lean_globals::lean::meta::sym::synth_instance::BUILTIN_INSTS
            .get()
            .get(ty)
            .cloned(),
    )
}

/// `synthInstanceMeta? type`'s body: the builtin instance, else the thread-local fast cache
/// (spec 027 FR26), else `synthInstanceCore? type none` with `isDefEqStuck` read as no instance.
fn synth_instance_meta_body(m: &mut MetaM<'_>, ty: Expr) -> Res<Option<Expr>> {
    if let Some(inst) = get_builtin_instance_q(&ty).get() {
        return Ok(Some(inst.clone()));
    }
    crate::grind::arena_bridge::synth_instance_cached(m, ty, |m, ty| {
        let id = crate::meta::imports::is_def_eq_stuck_exception_id();
        catch_internal_id(
            m,
            id,
            |m| crate::meta::synth_instance::synth_instance_core(m, ty, None),
            |_, _| Ok(None),
        )
    })
}

/// `synthInstanceMeta? type`, under `profileitM Exception "sym typeclass inference"` (decl
/// `type.getAppFn.constName?.getD .anonymous`) when the profiler is on.
#[allow(unreachable_code)]
#[lean_obj::lean_export("Lean.Meta.Sym.synthInstanceMeta?", boxed)]
pub fn synth_instance_meta_q(m: &mut MetaM<'_>, ty: Expr) -> Res<LOption<Expr>> {
    // spec 036 FR4: v4.37's `synthInstanceMeta?` (builtin algebraic instances of `Int`/`Nat`/
    // `Prop`, `IsCharP`/`PowIdentity` queries) is held there: its compiled original.

    let opts = m.options().clone();
    if !crate::meta::imports::get_profiler(&opts) {
        return synth_instance_meta_body(m, ty).map(LOption::from_option);
    }
    let decl = ty
        .get_app_fn()
        .const_name()
        .cloned()
        .unwrap_or_else(Name::anonymous);
    crate::meta::imports::profileit_meta(m, "sym typeclass inference", &opts, decl, move |m| {
        synth_instance_meta_body(m, ty.clone())
    })
    .map(LOption::from_option)
}

/// `registerInstance type inst`: `inst` is the instance `synthInstance?` returns for `type`.
#[lean_obj::lean_export("Lean.Meta.Sym.registerInstance", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
pub fn register_instance(s: &mut SymM<'_>, ty: Expr, inst: Expr) -> Res<()> {
    s.state().update(|st| {
        let m = Overrides::from_obj(st.instance_overrides().clone()).insert(ty, inst);
        st.with_instance_overrides(m.into_obj())
    });
    Ok(())
}

/// `synthInstance? type`: the registered instance, else [`synth_instance_meta_q`].
#[lean_obj::lean_export("Lean.Meta.Sym.synthInstance?", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Sym.synthInstance", boxed)]
pub fn synth_instance(s: &mut SymM<'_>, ty: Expr) -> Res<Expr> {
    match synth_instance_q(s, ty.clone())?.get() {
        Some(inst) => Ok(inst.clone()),
        None => {
            let msg = crate::m!(
                "`sym` failed to find instance",
                crate::core::rt::message::indent_expr(&ty)
            );
            let r = s.inner().inner().ref_();
            let msg = s.inner_mut().add_message_context(msg)?;
            Err(Exception::error(r, msg))
        }
    }
}

/// `synthInstanceAndAssign x type`: `isDefEq x val` for the instance `val` of `type`, `false`
/// when there is none.
#[lean_obj::lean_export("Lean.Meta.Sym.synthInstanceAndAssign", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn synth_instance_and_assign(s: &mut SymM<'_>, x: Expr, ty: Expr) -> Res<bool> {
    let Some(val) = synth_instance_q(s, ty)?.get().cloned() else {
        return Ok(false);
    };
    s.inner_mut().is_def_eq(x, val)
}

/// `builtinInsts` (private): core's instances of `Nat` and `Int` arithmetic and order, keyed by
/// their class applications (`Std.HashMap.ofList`, inserted in order).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.SynthInstance.0.Lean.Meta.Sym.builtinInsts",
    module = "Lean.Meta.Sym.SynthInstance"
)]
pub fn builtin_insts() -> lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Expr> {
    use lean_types::lean::level::{Level, LevelApi};
    let nat = || crate::lean_globals::lean::expr::NAT_MK_TYPE.get().clone();
    let int = || crate::lean_globals::lean::expr::INT_MK_TYPE.get().clone();
    let c = |n: &str, levels: usize| {
        let name = n.split('.').fold(Name::anonymous(), |p, s| {
            Name::str(p, lean_obj::LString::new(s))
        });
        let us = (0..levels).fold(lean_types::List::nil(), |l, _| {
            lean_types::List::cons(Level::zero(), l)
        });
        crate::data::vocab::expr::mk_const(name, us)
    };
    let h = |cls: &str, a: Expr, b: Expr, r: Expr| {
        crate::data::vocab::expr::mk_app3(c(cls, 3), a, b, r)
    };
    let u = |cls: &str, a: Expr| crate::data::vocab::expr::mk_app(c(cls, 1), a);
    let pow = |a: Expr, b: Expr| crate::data::vocab::expr::mk_app2(c("Pow", 2), a, b);
    let entries: Vec<(Expr, Expr)> = vec![
        (
            h("HAdd", nat(), nat(), nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_H_ADD
                .get()
                .clone(),
        ),
        (
            h("HSub", nat(), nat(), nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_H_SUB
                .get()
                .clone(),
        ),
        (
            h("HMul", nat(), nat(), nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_H_MUL
                .get()
                .clone(),
        ),
        (
            h("HDiv", nat(), nat(), nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_H_DIV
                .get()
                .clone(),
        ),
        (
            h("HMod", nat(), nat(), nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_H_MOD
                .get()
                .clone(),
        ),
        (
            h("HPow", nat(), nat(), nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_H_POW
                .get()
                .clone(),
        ),
        (
            u("Add", nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_ADD
                .get()
                .clone(),
        ),
        (
            u("Sub", nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_SUB
                .get()
                .clone(),
        ),
        (
            u("Mul", nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_MUL
                .get()
                .clone(),
        ),
        (
            u("Div", nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_DIV
                .get()
                .clone(),
        ),
        (
            u("Mod", nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_MOD
                .get()
                .clone(),
        ),
        (
            pow(nat(), nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_POW
                .get()
                .clone(),
        ),
        (
            u("NatPow", nat()),
            crate::lean_globals::lean::expr::MK_INST_NAT_POW
                .get()
                .clone(),
        ),
        (
            u("LT", nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_LT
                .get()
                .clone(),
        ),
        (
            u("LE", nat()),
            crate::lean_globals::lean::expr::NAT_MK_INST_LE
                .get()
                .clone(),
        ),
        (
            h("HAdd", int(), int(), int()),
            crate::lean_globals::lean::expr::INT_MK_INST_H_ADD
                .get()
                .clone(),
        ),
        (
            h("HSub", int(), int(), int()),
            crate::lean_globals::lean::expr::INT_MK_INST_H_SUB
                .get()
                .clone(),
        ),
        (
            h("HMul", int(), int(), int()),
            crate::lean_globals::lean::expr::INT_MK_INST_H_MUL
                .get()
                .clone(),
        ),
        (
            h("HDiv", int(), int(), int()),
            crate::lean_globals::lean::expr::INT_MK_INST_H_DIV
                .get()
                .clone(),
        ),
        (
            h("HMod", int(), int(), int()),
            crate::lean_globals::lean::expr::INT_MK_INST_H_MOD
                .get()
                .clone(),
        ),
        (
            h("HPow", int(), nat(), int()),
            crate::lean_globals::lean::expr::INT_MK_INST_H_POW
                .get()
                .clone(),
        ),
        (
            u("Add", int()),
            crate::lean_globals::lean::expr::INT_MK_INST_ADD
                .get()
                .clone(),
        ),
        (
            u("Sub", int()),
            crate::lean_globals::lean::expr::INT_MK_INST_SUB
                .get()
                .clone(),
        ),
        (
            u("Mul", int()),
            crate::lean_globals::lean::expr::INT_MK_INST_MUL
                .get()
                .clone(),
        ),
        (
            u("Div", int()),
            crate::lean_globals::lean::expr::INT_MK_INST_DIV
                .get()
                .clone(),
        ),
        (
            u("Mod", int()),
            crate::lean_globals::lean::expr::INT_MK_INST_MOD
                .get()
                .clone(),
        ),
        (
            pow(int(), nat()),
            crate::lean_globals::lean::expr::MK_INST_POW_NAT
                .get()
                .clone(),
        ),
        (
            u("NatPow", int()),
            crate::lean_globals::lean::expr::INT_MK_INST_POW
                .get()
                .clone(),
        ),
        (
            u("Neg", int()),
            crate::lean_globals::lean::expr::MK_INST_NEG.get().clone(),
        ),
        (
            u("LT", int()),
            crate::lean_globals::lean::expr::INT_MK_INST_LT
                .get()
                .clone(),
        ),
        (
            u("LE", int()),
            crate::lean_globals::lean::expr::INT_MK_INST_LE
                .get()
                .clone(),
        ),
    ];
    entries.into_iter().fold(
        lean_types::lean_std::data::hash_map::basic::HashMap::empty(),
        |m, (k, v)| m.insert(k, v),
    )
}
