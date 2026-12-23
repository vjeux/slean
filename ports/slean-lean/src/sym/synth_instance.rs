//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/SynthInstance.lean` (Copyright Amazon.com, Inc. or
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

/// `getBuiltinInstance? type`: core's instance for `type` (`HAdd Int Int Int`, ...), else the
/// parametric ones (v4.37): numerals and the decidability of `Int`/`Nat` comparisons.
#[lean_obj::lean_export("Lean.Meta.Sym.getBuiltinInstance?", boxed)]
pub fn get_builtin_instance_q(ty: &Expr) -> LOption<Expr> {
    if let Some(inst) = crate::lean_globals::lean::meta::sym::synth_instance::BUILTIN_INSTS
        .get()
        .get(ty)
        .cloned()
    {
        return LOption::some(inst);
    }
    LOption::from_option(parametric_builtin_instance(ty))
}

/// The constant `n` (dot-separated) at the levels `us`.
fn cnst(n: &str, levels: usize) -> Expr {
    use lean_types::lean::level::{Level, LevelApi};
    let name = n.split('.').fold(Name::anonymous(), |p, s| {
        Name::str(p, lean_obj::LString::new(s))
    });
    let us = (0..levels).fold(lean_types::List::nil(), |l, _| {
        lean_types::List::cons(Level::zero(), l)
    });
    crate::data::vocab::expr::mk_const(name, us)
}

fn is_const_named(e: &Expr, n: &str) -> bool {
    use lean_types::lean::expr::ExprView;
    matches!(e.view(), ExprView::Const { decl_name, .. } if *decl_name == crate::sym::names::make(n))
}

/// `getBuiltinInstance?`'s parametric instances (`match_expr type`): `OfNat Int n`/`OfNat Nat n`
/// and `Decidable` of `≤`, `<` and `=` on `Int`/`Nat` (at their core instances).
fn parametric_builtin_instance(ty: &Expr) -> Option<Expr> {
    use crate::data::vocab::expr::{mk_app, mk_app2};
    use crate::meta::expr_match::safe::SpineRef;
    let n = crate::sym::names::make;
    if let Some(a) = SpineRef::of(ty).app_of(&n("OfNat"), 2) {
        let (alpha, k) = (a[0], a[1]);
        return if is_const_named(alpha, "Int") {
            Some(mk_app(cnst("instOfNat", 0), k.clone()))
        } else if is_const_named(alpha, "Nat") {
            Some(mk_app(cnst("instOfNatNat", 0), k.clone()))
        } else {
            None
        };
    }
    let p = SpineRef::of(ty).app_of(&n("Decidable"), 1)?[0].clone();
    let cmp = |a: &[&Expr], int_inst: &str, int_dec: &str, nat_inst: &str, nat_dec: &str| {
        let (alpha, i, x, y) = (a[0], a[1], a[2], a[3]);
        if is_const_named(alpha, "Int") && is_const_named(i, int_inst) {
            Some(mk_app2(cnst(int_dec, 0), x.clone(), y.clone()))
        } else if is_const_named(alpha, "Nat") && is_const_named(i, nat_inst) {
            Some(mk_app2(cnst(nat_dec, 0), x.clone(), y.clone()))
        } else {
            None
        }
    };
    if let Some(a) = SpineRef::of(&p).app_of(&n("LE.le"), 4) {
        return cmp(&a, "Int.instLEInt", "Int.decLe", "instLENat", "Nat.decLe");
    }
    if let Some(a) = SpineRef::of(&p).app_of(&n("LT.lt"), 4) {
        return cmp(&a, "Int.instLTInt", "Int.decLt", "instLTNat", "Nat.decLt");
    }
    if let Some(a) = SpineRef::of(&p).app_of(&n("Eq"), 3) {
        let (alpha, x, y) = (a[0], a[1], a[2]);
        return if is_const_named(alpha, "Int") {
            Some(mk_app2(
                cnst("Int.instDecidableEq", 0),
                x.clone(),
                y.clone(),
            ))
        } else if is_const_named(alpha, "Nat") {
            Some(mk_app2(cnst("instDecidableEqNat", 0), x.clone(), y.clone()))
        } else {
            None
        };
    }
    None
}

/// `builtinAlgebraicInsts` (private, new in v4.37): the algebraic structure instances of `Int`
/// and `Nat` that `Sym.Arith` classification queries, and the structures `Prop` does not have (a
/// `none` entry is a query without instance), keyed by their class applications
/// (`Std.HashMap.ofList`, inserted in order).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.SynthInstance.0.Lean.Meta.Sym.builtinAlgebraicInsts",
    module = "Lean.Meta.Sym.SynthInstance"
)]
pub fn builtin_algebraic_insts()
-> lean_types::lean_std::data::hash_map::basic::HashMap<Expr, LOption<Expr>> {
    use crate::data::vocab::expr::mk_app_n;
    let nat = || crate::lean_globals::lean::expr::NAT_MK_TYPE.get().clone();
    let int = || crate::lean_globals::lean::expr::INT_MK_TYPE.get().clone();
    let prop = || crate::data::vocab::expr::mk_sort(lean_types::lean::level::LevelApi::zero());
    let app = |n: &str, args: Vec<Expr>| mk_app_n(cnst(n, 1), &lean_obj::LArray::from_vec(args));
    let c = |n: &str| cnst(n, 0);
    // `Int`
    let cr_i = c("Lean.Grind.instCommRingInt");
    let ring_i = app("Lean.Grind.CommRing.toRing", vec![int(), cr_i.clone()]);
    let sr_i = app("Lean.Grind.Ring.toSemiring", vec![int(), ring_i.clone()]);
    let cs_i = app(
        "Lean.Grind.CommRing.toCommSemiring",
        vec![int(), cr_i.clone()],
    );
    let nm_i = app(
        "Lean.Grind.Semiring.toNatModule",
        vec![
            int(),
            app(
                "Lean.Grind.CommSemiring.toSemiring",
                vec![int(), cs_i.clone()],
            ),
        ],
    );
    let lop_i = c("Int.instLinearOrderPackage");
    let lpp_i = app(
        "Std.LinearOrderPackage.toLinearPreorderPackage",
        vec![int(), lop_i.clone()],
    );
    let pre_i = app(
        "Std.PreorderPackage.toIsPreorder",
        vec![
            int(),
            app(
                "Std.LinearPreorderPackage.toPreorderPackage",
                vec![int(), lpp_i.clone()],
            ),
        ],
    );
    let le_i = c("Int.instLEInt");
    let lt_i = c("Int.instLTInt");
    // `Nat`
    let cs_n = c("Lean.Grind.instCommSemiringNat");
    let sr_n = app(
        "Lean.Grind.CommSemiring.toSemiring",
        vec![nat(), cs_n.clone()],
    );
    let nm_n = app("Lean.Grind.Semiring.toNatModule", vec![nat(), sr_n.clone()]);
    let le_n = c("instLENat");
    let lt_n = c("instLTNat");
    let pre_n = c("Lean.Grind.instIsPreorderNat");
    let lin_n = c("Nat.instIsLinearOrder");
    let some = |e: Expr| Some(e);
    let entries: Vec<(Expr, Option<Expr>)> = vec![
        (app("Lean.Grind.CommRing", vec![int()]), some(cr_i.clone())),
        (app("Lean.Grind.Ring", vec![int()]), some(ring_i)),
        (
            app("Lean.Grind.CommSemiring", vec![int()]),
            some(cs_i.clone()),
        ),
        (
            app("Lean.Grind.Semiring", vec![int()]),
            some(app("Lean.Grind.CommSemiring.toSemiring", vec![int(), cs_i])),
        ),
        (app("Lean.Grind.Field", vec![int()]), None),
        (app("Lean.Grind.NatModule", vec![int()]), some(nm_i.clone())),
        (
            app("Lean.Grind.NoNatZeroDivisors", vec![int(), nm_i]),
            some(c("Lean.Grind.instNoNatZeroDivisorsInt")),
        ),
        (
            app("Std.IsPreorder", vec![int(), le_i.clone()]),
            some(pre_i.clone()),
        ),
        (
            app("Std.IsPartialOrder", vec![int(), le_i.clone()]),
            some(app(
                "Std.PartialOrderPackage.toIsPartialOrder",
                vec![
                    int(),
                    app(
                        "Std.LinearOrderPackage.toPartialOrderPackage",
                        vec![int(), lop_i],
                    ),
                ],
            )),
        ),
        (
            app("Std.IsLinearPreorder", vec![int(), le_i.clone()]),
            some(app(
                "Std.LinearPreorderPackage.toIsLinearPreorder",
                vec![int(), lpp_i],
            )),
        ),
        (
            app("Std.IsLinearOrder", vec![int(), le_i.clone()]),
            some(c("Lean.Grind.instIsLinearOrderInt")),
        ),
        (
            app("Std.LawfulOrderLT", vec![int(), lt_i.clone(), le_i.clone()]),
            some(c("Lean.Grind.instLawfulOrderLTInt")),
        ),
        (
            app(
                "Lean.Grind.OrderedRing",
                vec![int(), sr_i, le_i, lt_i, pre_i],
            ),
            some(c("Lean.Grind.instOrderedRingInt")),
        ),
        (app("NatCast", vec![int()]), some(c("instNatCastInt"))),
        (app("Max", vec![int()]), some(c("Int.instMax"))),
        (app("Dvd", vec![int()]), some(c("Int.instDvd"))),
        (app("Lean.Grind.CommRing", vec![nat()]), None),
        (app("Lean.Grind.Ring", vec![nat()]), None),
        (app("Lean.Grind.Field", vec![nat()]), None),
        (app("Lean.Grind.CommSemiring", vec![nat()]), some(cs_n)),
        (app("Lean.Grind.Semiring", vec![nat()]), some(sr_n.clone())),
        (
            app("Lean.Grind.AddRightCancel", vec![nat(), c("instAddNat")]),
            some(c("Lean.Grind.instAddRightCancelNat")),
        ),
        (app("Lean.Grind.NatModule", vec![nat()]), some(nm_n.clone())),
        (
            app("Lean.Grind.NoNatZeroDivisors", vec![nat(), nm_n]),
            some(c("Lean.Grind.instNoNatZeroDivisorsNat")),
        ),
        (
            app("Std.IsPreorder", vec![nat(), le_n.clone()]),
            some(pre_n.clone()),
        ),
        (
            app("Std.IsPartialOrder", vec![nat(), le_n.clone()]),
            some(app(
                "Std.IsLinearOrder.toIsPartialOrder",
                vec![nat(), le_n.clone(), lin_n.clone()],
            )),
        ),
        (
            app("Std.IsLinearPreorder", vec![nat(), le_n.clone()]),
            some(app(
                "Std.IsLinearOrder.toIsLinearPreorder",
                vec![nat(), le_n.clone(), lin_n.clone()],
            )),
        ),
        (
            app("Std.IsLinearOrder", vec![nat(), le_n.clone()]),
            some(lin_n),
        ),
        (
            app("Std.LawfulOrderLT", vec![nat(), lt_n.clone(), le_n.clone()]),
            some(c("Lean.Grind.instLawfulOrderLTNat")),
        ),
        (
            app(
                "Lean.Grind.OrderedRing",
                vec![nat(), sr_n, le_n, lt_n, pre_n],
            ),
            some(c("Lean.Grind.instOrderedRingNat")),
        ),
        (app("NatCast", vec![nat()]), some(c("instNatCastNat"))),
        (app("Max", vec![nat()]), some(c("Nat.instMax"))),
        (app("Dvd", vec![nat()]), some(c("Nat.instDvd"))),
        (app("Lean.Grind.CommRing", vec![prop()]), None),
        (app("Lean.Grind.Ring", vec![prop()]), None),
        (app("Lean.Grind.CommSemiring", vec![prop()]), None),
        (app("Lean.Grind.Semiring", vec![prop()]), None),
    ];
    entries.into_iter().fold(
        lean_types::lean_std::data::hash_map::basic::HashMap::empty(),
        |m, (k, v)| m.insert(k, LOption::from_option(v)),
    )
}

/// `intSemiring` (private, new in v4.37): `Int`'s semiring as `Sym.Arith` classification derives
/// it from its commutative ring.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.SynthInstance.0.Lean.Meta.Sym.intSemiring",
    module = "Lean.Meta.Sym.SynthInstance"
)]
pub fn int_semiring() -> Expr {
    use crate::data::vocab::expr::mk_app2;
    let int = || crate::lean_globals::lean::expr::INT_MK_TYPE.get().clone();
    mk_app2(
        cnst("Lean.Grind.Ring.toSemiring", 1),
        int(),
        mk_app2(
            cnst("Lean.Grind.CommRing.toRing", 1),
            int(),
            cnst("Lean.Grind.instCommRingInt", 0),
        ),
    )
}

/// `natSemiring` (private, new in v4.37): `Nat`'s semiring as `Sym.Arith` classification derives
/// it from its commutative semiring.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.SynthInstance.0.Lean.Meta.Sym.natSemiring",
    module = "Lean.Meta.Sym.SynthInstance"
)]
pub fn nat_semiring() -> Expr {
    crate::data::vocab::expr::mk_app2(
        cnst("Lean.Grind.CommSemiring.toSemiring", 1),
        crate::lean_globals::lean::expr::NAT_MK_TYPE.get().clone(),
        cnst("Lean.Grind.instCommSemiringNat", 0),
    )
}

/// `isDeclared env inst` (private, new in v4.37): whether the environment has the constants of a
/// builtin instance (`grind` also runs in `Init` modules that do not import them). Only constants
/// and applications are visited.
pub fn is_declared(env: &lean_types::lean::environment::LeanEnvironment, e: &Expr) -> bool {
    use lean_types::lean::expr::ExprView;
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            crate::env::environment::contains(env.clone(), decl_name.clone(), true)
        }
        ExprView::App { r#fn, arg } => is_declared(env, r#fn) && is_declared(env, arg),
        _ => true,
    }
}

/// `isDeclared env inst`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.SynthInstance.0.Lean.Meta.Sym.isDeclared",
    boxed
)]
pub fn entry_is_declared(env: lean_types::lean::environment::LeanEnvironment, e: Expr) -> bool {
    is_declared(&env, &e)
}

/// `builtinOutParamInst? type` (private, new in v4.37): the queries of `builtinAlgebraicInsts`
/// with output parameters: `IsCharP α s ?n` for the classified semirings of `Int` and `Nat` (the
/// characteristic `0` assigned, as resolution does), and `PowIdentity α ?s ?p`, which they do not
/// have.
fn builtin_out_param_inst_q(m: &mut MetaM<'_>, ty: &Expr) -> Res<Option<Option<Expr>>> {
    use crate::meta::expr_match::safe::app_args_m;
    let n = crate::sym::names::make;
    if let Some(a) = app_args_m(m, ty, &n("Lean.Grind.IsCharP"), 3) {
        let (alpha, s, k) = (&a[0], &a[1], &a[2]);
        let inst = if is_const_named(alpha, "Int")
            && slean_leanobj::expr_eq::expr_eqv(s, &int_semiring_value())
        {
            cnst("Lean.Grind.instIsCharPIntOfNatNat", 0)
        } else if is_const_named(alpha, "Nat")
            && slean_leanobj::expr_eq::expr_eqv(s, &nat_semiring_value())
        {
            cnst("Lean.Grind.instIsCharPNatOfNat", 0)
        } else {
            return Ok(None);
        };
        if !is_declared(&m.env(), &inst) {
            return Ok(None);
        }
        let inst_ty = crate::meta::imports::infer_type(m, inst.clone())?;
        let char_ = crate::data::vocab::expr::app_arg_bang(&inst_ty);
        if m.is_def_eq(k.clone(), char_)? {
            return Ok(Some(Some(inst)));
        }
        return Ok(None);
    }
    if let Some(a) = app_args_m(m, ty, &n("Lean.Grind.PowIdentity"), 3) {
        let alpha = &a[0];
        if is_const_named(alpha, "Int") || is_const_named(alpha, "Nat") {
            return Ok(Some(None));
        }
        return Ok(None);
    }
    Ok(None)
}

/// `builtinOutParamInst? type`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.SynthInstance.0.Lean.Meta.Sym.builtinOutParamInst?",
    boxed
)]
pub fn entry_builtin_out_param_inst_q(m: &mut MetaM<'_>, ty: Expr) -> Res<LOption<LOption<Expr>>> {
    Ok(LOption::from_option(
        builtin_out_param_inst_q(m, &ty)?.map(LOption::from_option),
    ))
}

fn int_semiring_value() -> Expr {
    crate::lean_globals::lean::meta::sym::synth_instance::INT_SEMIRING
        .get()
        .clone()
}

fn nat_semiring_value() -> Expr {
    crate::lean_globals::lean::meta::sym::synth_instance::NAT_SEMIRING
        .get()
        .clone()
}

/// `synthInstanceMeta? type`'s body: the builtin instance, a builtin algebraic instance (or none)
/// whose constants the environment has, a builtin instance with an output parameter, else the
/// thread-local fast cache (spec 027 FR26), else `synthInstanceCore? type none` with
/// `isDefEqStuck` read as no instance.
fn synth_instance_meta_body(m: &mut MetaM<'_>, ty: Expr) -> Res<Option<Expr>> {
    if let Some(inst) = get_builtin_instance_q(&ty).get() {
        return Ok(Some(inst.clone()));
    }
    if let Some(inst) =
        crate::lean_globals::lean::meta::sym::synth_instance::BUILTIN_ALGEBRAIC_INSTS
            .get()
            .get(&ty)
            .cloned()
    {
        let env = m.env();
        if inst.get().is_none_or(|i| is_declared(&env, i)) {
            return Ok(inst.get().cloned());
        }
    }
    if let Some(inst) = builtin_out_param_inst_q(m, &ty)? {
        return Ok(inst);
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
#[lean_obj::lean_export("Lean.Meta.Sym.synthInstanceMeta?", boxed)]
pub fn synth_instance_meta_q(m: &mut MetaM<'_>, ty: Expr) -> Res<LOption<Expr>> {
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
