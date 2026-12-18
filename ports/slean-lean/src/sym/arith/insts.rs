//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Arith/Insts.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the optional algebraic and order instances of a type
//! (characteristic, power identity, no zero divisors, lawful `<`, preorder, partial order,
//! linear order, linear preorder).
//!
//! Safe code over lean-types handles; its C entries
//! are generated (by its `#[lean_export]` attributes).

use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::arith::eval_num::eval_nat_q;
use crate::sym::sym_m::{report_dbg_issue, with_new_mctx_depth_sym};
use crate::sym::synth_instance::synth_instance_q;
use lean_obj::Nat;
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

name! {
    NAT = "Nat",
    IS_CHAR_P = "Lean.Grind.IsCharP",
    COMM_SEMIRING = "Lean.Grind.CommSemiring",
    POW_IDENTITY = "Lean.Grind.PowIdentity",
    NAT_MODULE = "Lean.Grind.NatModule",
    NO_NAT_ZERO_DIVISORS = "Lean.Grind.NoNatZeroDivisors",
    LAWFUL_ORDER_LT = "Std.LawfulOrderLT",
    IS_PREORDER = "Std.IsPreorder",
    IS_PARTIAL_ORDER = "Std.IsPartialOrder",
    IS_LINEAR_ORDER = "Std.IsLinearOrder",
    IS_LINEAR_PREORDER = "Std.IsLinearPreorder",
}

/// `mkConst n [u]`.
fn c1(n: &Name, u: &Level) -> Expr {
    Expr::r#const(
        n.clone(),
        lean_types::List::cons(u.clone(), lean_types::List::nil()),
    )
}

/// `mkApp f a₁ … aₙ`.
fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `mkFreshExprMVar type` (a natural metavariable, no user name).
fn fresh_mvar(s: &mut SymM<'_>, ty: Expr) -> Res<Expr> {
    crate::meta::imports::mk_fresh_expr_mvar(
        s.inner_mut(),
        Some(ty),
        MetavarKind::Natural,
        Name::anonymous(),
    )
}

/// `CharInfo`: the `IsCharP` instance of a semiring, if any, with its characteristic when it is a
/// numeral (`inst?`), and whether an instance exists whose characteristic is not a numeral
/// (`symbolic`, e.g. `2 ^ w` for `BitVec w`).
#[derive(Clone, Default)]
pub struct CharInfo {
    pub inst: Option<(Expr, Nat)>,
    pub symbolic: bool,
}

/// `getCharInfo u type semiringInst`: the `IsCharP type semiringInst n` instance and `n` evaluated,
/// or `symbolic` when `n` is not a numeral.
pub fn get_char_info(
    s: &mut SymM<'_>,
    u: &Level,
    ty: &Expr,
    semiring_inst: &Expr,
) -> Res<CharInfo> {
    with_new_mctx_depth_sym(s, |s| {
        let n = fresh_mvar(s, Expr::r#const(NAT.get().clone(), lean_types::List::nil()))?;
        let char_type = app(c1(IS_CHAR_P.get(), u), &[ty, semiring_inst, &n]);
        let Some(char_inst) = synth_instance_q(s, char_type)?.get().cloned() else {
            return Ok(CharInfo::default());
        };
        let n = s.inner_mut().instantiate_mvars(n);
        let Some(n) = eval_nat_q(s, &n)? else {
            return Ok(CharInfo {
                inst: None,
                symbolic: true,
            });
        };
        Ok(CharInfo {
            inst: Some((char_inst, n)),
            symbolic: false,
        })
    })
}

/// `getIsCharInst? u type semiringInst`: the `IsCharP` instance of the semiring and its
/// characteristic, when it is a numeral (`getCharInfo`'s `inst?`).
pub fn get_is_char_inst_q(
    s: &mut SymM<'_>,
    u: &Level,
    ty: &Expr,
    semiring_inst: &Expr,
) -> Res<Option<(Expr, Nat)>> {
    Ok(get_char_info(s, u, ty, semiring_inst)?.inst)
}

/// `getPowIdentityInst? u type`: a `PowIdentity` instance, its `CommSemiring` instance and its
/// exponent.
pub fn get_pow_identity_inst_q(
    s: &mut SymM<'_>,
    u: &Level,
    ty: &Expr,
) -> Res<Option<(Expr, Expr, Nat)>> {
    with_new_mctx_depth_sym(s, |s| {
        let cs_inst = fresh_mvar(s, app(c1(COMM_SEMIRING.get(), u), &[ty]))?;
        let p = fresh_mvar(s, Expr::r#const(NAT.get().clone(), lean_types::List::nil()))?;
        let pow_identity_type = app(c1(POW_IDENTITY.get(), u), &[ty, &cs_inst, &p]);
        let Some(inst) = synth_instance_q(s, pow_identity_type)?.get().cloned() else {
            return Ok(None);
        };
        let cs_inst = s.inner_mut().instantiate_mvars(cs_inst);
        let p = s.inner_mut().instantiate_mvars(p);
        let Some(p_val) = eval_nat_q(s, &p)? else {
            return Ok(None);
        };
        Ok(Some((inst, cs_inst, p_val)))
    })
}

/// `getNoZeroDivInst? u type`.
pub fn get_no_zero_div_inst_q(s: &mut SymM<'_>, u: &Level, ty: &Expr) -> Res<Option<Expr>> {
    let nat_module_type = app(c1(NAT_MODULE.get(), u), &[ty]);
    let Some(nat_module_inst) = synth_instance_q(s, nat_module_type)?.get().cloned() else {
        return Ok(None);
    };
    let no_zero_div_type = app(c1(NO_NAT_ZERO_DIVISORS.get(), u), &[ty, &nat_module_inst]);
    Ok(synth_instance_q(s, no_zero_div_type)?.get().cloned())
}

/// The instance of `type`, or a debug issue `what` when there is none.
fn synth_or_issue(s: &mut SymM<'_>, ty: Expr, what: &str) -> Res<Option<Expr>> {
    match synth_instance_q(s, ty.clone())?.get().cloned() {
        Some(inst) => Ok(Some(inst)),
        None => {
            let msg = crate::m!(what, crate::core::rt::message::indent_expr(&ty));
            report_dbg_issue(s, msg)?;
            Ok(None)
        }
    }
}

/// `mkLawfulOrderLTInst? u type ltInst? leInst?`.
pub fn mk_lawful_order_lt_inst_q(
    s: &mut SymM<'_>,
    u: &Level,
    ty: &Expr,
    lt_inst: Option<&Expr>,
    le_inst: Option<&Expr>,
) -> Res<Option<Expr>> {
    let (Some(lt_inst), Some(le_inst)) = (lt_inst, le_inst) else {
        return Ok(None);
    };
    let t = app(c1(LAWFUL_ORDER_LT.get(), u), &[ty, lt_inst, le_inst]);
    synth_or_issue(
        s,
        t,
        "type has `LE` and `LT`, but the `LT` instance is not lawful, failed to synthesize",
    )
}

/// `mkIsPreorderInst? u type leInst?`.
pub fn mk_is_preorder_inst_q(
    s: &mut SymM<'_>,
    u: &Level,
    ty: &Expr,
    le_inst: Option<&Expr>,
) -> Res<Option<Expr>> {
    let Some(le_inst) = le_inst else {
        return Ok(None);
    };
    let t = app(c1(IS_PREORDER.get(), u), &[ty, le_inst]);
    synth_or_issue(
        s,
        t,
        "type has `LE`, but is not a preorder, failed to synthesize",
    )
}

/// `mkIsPartialOrderInst? u type leInst?`.
pub fn mk_is_partial_order_inst_q(
    s: &mut SymM<'_>,
    u: &Level,
    ty: &Expr,
    le_inst: Option<&Expr>,
) -> Res<Option<Expr>> {
    let Some(le_inst) = le_inst else {
        return Ok(None);
    };
    let t = app(c1(IS_PARTIAL_ORDER.get(), u), &[ty, le_inst]);
    synth_or_issue(
        s,
        t,
        "type has `LE`, but is not a partial order, failed to synthesize",
    )
}

/// `mkIsLinearOrderInst? u type leInst?`.
pub fn mk_is_linear_order_inst_q(
    s: &mut SymM<'_>,
    u: &Level,
    ty: &Expr,
    le_inst: Option<&Expr>,
) -> Res<Option<Expr>> {
    let Some(le_inst) = le_inst else {
        return Ok(None);
    };
    let t = app(c1(IS_LINEAR_ORDER.get(), u), &[ty, le_inst]);
    synth_or_issue(
        s,
        t,
        "type has `LE`, but is not a linear order, failed to synthesize",
    )
}

/// `mkIsLinearPreorderInst? u type leInst?`.
pub fn mk_is_linear_preorder_inst_q(
    s: &mut SymM<'_>,
    u: &Level,
    ty: &Expr,
    le_inst: Option<&Expr>,
) -> Res<Option<Expr>> {
    let Some(le_inst) = le_inst else {
        return Ok(None);
    };
    let t = app(c1(IS_LINEAR_PREORDER.get(), u), &[ty, le_inst]);
    synth_or_issue(
        s,
        t,
        "type has `LE`, but is not a linear preorder, failed to synthesize",
    )
}

// ----- C entries (the compiled signatures' argument forms)

/// `getCharInfo u type semiringInst`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.getCharInfo", boxed)]
pub fn entry_get_char_info(
    s: &mut SymM<'_>,
    u: Level,
    ty: Expr,
    semiring_inst: Expr,
) -> Res<lean_types::lean::meta::sym::arith::insts::CharInfo> {
    use lean_types::lean::meta::sym::arith::insts::{CharInfo as LCharInfo, CharInfoApi as _};
    let info = get_char_info(s, &u, &ty, &semiring_inst)?;
    Ok(LCharInfo::mk(
        LOption::from_option(info.inst.map(|(e, n)| lean_types::Prod::new(e, n))),
        info.symbolic,
    ))
}

/// `getIsCharInst? u type semiringInst`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.getIsCharInst?", boxed)]
pub fn entry_get_is_char_inst_q(
    s: &mut SymM<'_>,
    u: Level,
    ty: Expr,
    semiring_inst: Expr,
) -> Res<LOption<lean_types::Prod<Expr, Nat>>> {
    Ok(LOption::from_option(
        get_is_char_inst_q(s, &u, &ty, &semiring_inst)?.map(|(e, n)| lean_types::Prod::new(e, n)),
    ))
}

/// `getPowIdentityInst? u type`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.getPowIdentityInst?", boxed)]
pub fn entry_get_pow_identity_inst_q(
    s: &mut SymM<'_>,
    u: Level,
    ty: Expr,
) -> Res<LOption<lean_types::Prod<Expr, lean_types::Prod<Expr, Nat>>>> {
    Ok(LOption::from_option(
        get_pow_identity_inst_q(s, &u, &ty)?
            .map(|(a, b, n)| lean_types::Prod::new(a, lean_types::Prod::new(b, n))),
    ))
}

/// `getNoZeroDivInst? u type`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.getNoZeroDivInst?", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_get_no_zero_div_inst_q(s: &mut SymM<'_>, u: Level, ty: Expr) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(get_no_zero_div_inst_q(s, &u, &ty)?))
}

/// `mkLawfulOrderLTInst? u type ltInst? leInst?`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.mkLawfulOrderLTInst?", boxed)]
pub fn entry_mk_lawful_order_lt_inst_q(
    s: &mut SymM<'_>,
    u: Level,
    ty: Expr,
    lt_inst: LOption<Expr>,
    le_inst: LOption<Expr>,
) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(mk_lawful_order_lt_inst_q(
        s,
        &u,
        &ty,
        lt_inst.get(),
        le_inst.get(),
    )?))
}

/// `mkIsPreorderInst? u type leInst?`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.mkIsPreorderInst?", boxed)]
pub fn entry_mk_is_preorder_inst_q(
    s: &mut SymM<'_>,
    u: Level,
    ty: Expr,
    le_inst: LOption<Expr>,
) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(mk_is_preorder_inst_q(
        s,
        &u,
        &ty,
        le_inst.get(),
    )?))
}

/// `mkIsPartialOrderInst? u type leInst?`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.mkIsPartialOrderInst?", boxed)]
pub fn entry_mk_is_partial_order_inst_q(
    s: &mut SymM<'_>,
    u: Level,
    ty: Expr,
    le_inst: LOption<Expr>,
) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(mk_is_partial_order_inst_q(
        s,
        &u,
        &ty,
        le_inst.get(),
    )?))
}

/// `mkIsLinearOrderInst? u type leInst?`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.mkIsLinearOrderInst?", boxed)]
pub fn entry_mk_is_linear_order_inst_q(
    s: &mut SymM<'_>,
    u: Level,
    ty: Expr,
    le_inst: LOption<Expr>,
) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(mk_is_linear_order_inst_q(
        s,
        &u,
        &ty,
        le_inst.get(),
    )?))
}

/// `mkIsLinearPreorderInst? u type leInst?`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.mkIsLinearPreorderInst?", boxed)]
pub fn entry_mk_is_linear_preorder_inst_q(
    s: &mut SymM<'_>,
    u: Level,
    ty: Expr,
    le_inst: LOption<Expr>,
) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(mk_is_linear_preorder_inst_q(
        s,
        &u,
        &ty,
        le_inst.get(),
    )?))
}
