//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/ToInt.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the embedding of the terms of a type with a
//! `ToInt α i` instance into `Int` terms. Each such type gets a `ToIntInfo` (its instance, its
//! interval and the theorems the translation uses, the operator ones built on demand), and
//! `toInt a` translates `a` into an `Int` term `a'` with a proof of `toInt a = a'`, the `wrap`
//! of the interval expanded where the cancellation theorems are missing.
//!
//! Safe code over lean-types handles and lean-containers; entries from export!.

use super::to_int_info::{
    bound_is_numeral, interval_hi_q, interval_is_finite, interval_lo_q, interval_wrap,
};
use super::util::{CUTSAT_EXT, get, modify};
use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, meta, panic_m, sym, throw_error, trace, with_new_mctx_depth};
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, Nat, Value};
use lean_types::init::data::int::linear::Poly;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::to_int_info::{
    SymbolicBound, SymbolicIntInterval, SymbolicIntIntervalView, ToIntInfo, ToIntTermInfo,
    ToIntThms,
};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{LeCnstr, LeCnstrProof};
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

name! {
    CLS_DEBUG = "grind.debug.lia.debug",
    CLS_TO_INT = "grind.debug.lia.toInt",
    NAT = "Nat",
    INT = "Int",
    INT_INTERVAL = "Lean.Grind.IntInterval",
    INT_INTERVAL_CO = "Lean.Grind.IntInterval.co",
    INT_INTERVAL_WRAP = "Lean.Grind.IntInterval.wrap",
    TO_INT = "Lean.Grind.ToInt",
    TO_INT_TO_INT = "Lean.Grind.ToInt.toInt",
    OF_EQ_WRAP_CO_0 = "Lean.Grind.ToInt.of_eq_wrap_co_0",
    OF_EQ = "Lean.Grind.ToInt.of_eq",
    OF_DISEQ = "Lean.Grind.ToInt.of_diseq",
    GE_LOWER0 = "Lean.Grind.ToInt.ge_lower0",
    GE_LOWER = "Lean.Grind.ToInt.ge_lower",
    GE_LOWER_P = "Lean.Grind.ToInt.ge_lower'",
    LE_UPPER = "Lean.Grind.ToInt.le_upper",
    LE_UPPER_P = "Lean.Grind.ToInt.le_upper'",
    LE = "LE",
    TO_INT_LE = "Lean.Grind.ToInt.LE",
    OF_LE = "Lean.Grind.ToInt.of_le",
    OF_NOT_LE = "Lean.Grind.ToInt.of_not_le",
    LT = "LT",
    TO_INT_LT = "Lean.Grind.ToInt.LT",
    OF_LT = "Lean.Grind.ToInt.of_lt",
    OF_NOT_LT = "Lean.Grind.ToInt.of_not_lt",
    HPOW_CLS = "HPow",
    POW = "Pow",
    POW_CONGR = "Lean.Grind.ToInt.pow_congr",
    ADD = "Add",
    ADD_CONGR = "Lean.Grind.ToInt.add_congr",
    MUL = "Mul",
    MUL_CONGR = "Lean.Grind.ToInt.mul_congr",
    SUB = "Sub",
    SUB_CONGR = "Lean.Grind.ToInt.sub_congr",
    NEG = "Neg",
    NEG_CONGR = "Lean.Grind.ToInt.neg_congr",
    DIV = "Div",
    DIV_CONGR = "Lean.Grind.ToInt.div_congr",
    MOD = "Mod",
    MOD_CONGR = "Lean.Grind.ToInt.mod_congr",
    ZERO = "Zero",
    ZERO_EQ = "Lean.Grind.ToInt.zero_eq",
    OF_NAT_CLS = "OfNat",
    TO_INT_OF_NAT = "Lean.Grind.ToInt.OfNat",
    OF_NAT_EQ = "Lean.Grind.ToInt.ofNat_eq",
    WW = "ww",
    WL = "wl",
    WR = "wr",
    N = "n",
    HADD = "HAdd.hAdd",
    HMUL = "HMul.hMul",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    HSUB = "HSub.hSub",
    HPOW = "HPow.hPow",
    NEG_NEG = "Neg.neg",
    ZERO_ZERO = "Zero.zero",
    OF_NAT = "OfNat.ofNat",
    BV_OF_NAT = "BitVec.ofNat",
    FIN_INST_OF_NAT = "Fin.instOfNat",
    OF_NAT_FIN_ZERO = "Lean.Grind.ofNat_FinZero",
}

type ToIntIds = PersistentHashMap<ExprPtr, LOption<Nat>>;
type ToIntInfos = PersistentArray<ToIntInfo>;
type ToIntTermMap = PersistentHashMap<ExprPtr, ToIntTermInfo>;

fn konst(n: &Name, us: Vec<Level>) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(us))
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

fn int_type() -> Expr {
    konst(INT.get(), vec![])
}

fn nat_type() -> Expr {
    konst(NAT.get(), vec![])
}

fn eager_refl_bool_true() -> Expr {
    Expr::cast_ref(lean_glue::globals::EAGER_REFL_BOOL_TRUE.get()).clone()
}

fn int_lit(k: &Int) -> Expr {
    crate::data::vocab::expr3::mk_int_lit(k)
}

fn is_const_named(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `isSameExpr a b`: pointer equality.
fn same(a: &Expr, b: &Expr) -> bool {
    a.ptr_eq(b)
}

/// `reportMissingToIntAdapter type instType` (private).
fn report_missing_to_int_adapter(g: &mut GoalM<'_>, ty: &Expr, inst_type: &Expr) -> Res<()> {
    trace(g, CLS_DEBUG.get(), |_| {
        Ok(m!(
            "`ToInt` initialization failure, failed to synthesize",
            indent_expr(inst_type),
            "\nfor type",
            indent_expr(ty)
        ))
    })
}

/// `checkDecl declName` (private): `throwMissingDecl` unless the environment has it.
fn check_decl(g: &mut GoalM<'_>, decl_name: &Name) -> Res<()> {
    if !env_contains(g, decl_name) {
        return throw_error(
            g,
            m!(
                "`grind cutsat`, unexpected missing declaration ",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false)
            ),
        );
    }
    Ok(())
}

/// `(← getEnv).contains n`.
fn env_contains(g: &mut GoalM<'_>, n: &Name) -> bool {
    let env = crate::core::rt::core_m::CoreOps::env(crate::grind::handles::core(g));
    crate::env::environment::contains(env, n.clone(), true)
}

/// `synthInstance? type` (`Sym.synthInstance?`).
fn synth_q(g: &mut GoalM<'_>, ty: Expr) -> Res<Option<Expr>> {
    Ok(crate::sym::synth_instance::synth_instance_q(sym(g), ty)?
        .get()
        .cloned())
}

/// `normalizeBound bound` (private): a numeral bound with its value cached.
fn normalize_bound(g: &mut GoalM<'_>, bound: Expr) -> Res<SymbolicBound> {
    Ok(
        match crate::grind::arith::eval_num::eval_int_q(g.inner_mut(), &bound)? {
            Some(k) => SymbolicBound::mk(int_lit(&k), LOption::some(k)),
            None => SymbolicBound::mk(bound, LOption::none()),
        },
    )
}

/// `SymbolicBound.isZero b`.
pub fn bound_is_zero(b: &SymbolicBound) -> bool {
    matches!(b.ival_q().get(), Some(k) if *k == Int::from_i64(0))
}

/// `SymbolicBound.mkIntNegSucc b`: `-b + 1`.
pub fn bound_mk_int_neg_succ(b: &SymbolicBound) -> Expr {
    match b.ival_q().get() {
        Some(k) => int_lit(&k.neg().add(&Int::from_i64(1))),
        None => crate::data::vocab::expr3::mk_int_add(
            crate::data::vocab::expr3::mk_int_neg(b.val().clone()),
            int_lit(&Int::from_i64(1)),
        ),
    }
}

/// `getToIntId?.toIntInterval? rangeExpr`: the interval of a `ToInt` instance (only `.co` ones are
/// supported).
fn to_int_interval_q(
    g: &mut GoalM<'_>,
    ty: &Expr,
    range_expr: Expr,
) -> Res<Option<SymbolicIntInterval>> {
    let range_expr = crate::meta::meta_basic::exports::whnf_d(meta(g), range_expr)?;
    let (head, args) = spine(&range_expr);
    if let Some([lo, hi]) = app_of(&head, &args, INT_INTERVAL_CO.get(), 2) {
        let (lo, hi) = (lo.clone(), hi.clone());
        let lo = normalize_bound(g, lo)?;
        let hi = normalize_bound(g, hi)?;
        return Ok(Some(SymbolicIntInterval::co(lo, hi)));
    }
    trace(g, CLS_TO_INT.get(), |_| {
        Ok(m!(
            "unsupported `ToInt` interval",
            indent_expr(&range_expr),
            "\nfor type",
            indent_expr(ty)
        ))
    })?;
    Ok(None)
}

/// `getToIntId?.go?`: registers `type`'s `ToIntInfo` when it has a `ToInt` instance with a
/// supported interval.
fn get_to_int_id_go(g: &mut GoalM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    with_new_mctx_depth(g, false, |g| {
        let u2 = crate::grind::meta_calls::get_level(meta(g), ty.clone())?;
        let Some(u) = crate::meta::dec_level::dec_level_q(meta(g), &u2)? else {
            return Ok(None);
        };
        let range_expr = crate::meta::imports::mk_fresh_expr_mvar(
            meta(g),
            Some(konst(INT_INTERVAL.get(), vec![])),
            MetavarKind::Natural,
            Name::anonymous(),
        )?;
        let to_int_type = apps(
            konst(TO_INT.get(), vec![u.clone()]),
            [ty.clone(), range_expr.clone()],
        );
        let Some(to_int_inst) = synth_q(g, to_int_type.clone())? else {
            trace(g, CLS_TO_INT.get(), |_| {
                Ok(m!("failed to synthesize ", indent_expr(&to_int_type)))
            })?;
            return Ok(None);
        };
        let range_expr = crate::grind::handles::instantiate_mvars(meta(g), range_expr);
        let Some(range) = to_int_interval_q(g, ty, range_expr.clone())? else {
            return Ok(None);
        };
        let tri = || [ty.clone(), range_expr.clone(), to_int_inst.clone()];
        let to_int = apps(konst(TO_INT_TO_INT.get(), vec![u.clone()]), tri());
        let wrap = Expr::app(konst(INT_INTERVAL_WRAP.get(), vec![]), range_expr.clone());
        let of_wrap0 = match range.view() {
            SymbolicIntIntervalView::Co { lo, hi } if bound_is_zero(lo) => {
                let hi_val = hi.val().clone();
                let refl = crate::grind::meta_calls::mk_eq_refl(meta(g), range_expr.clone())?;
                Some(apps(
                    konst(OF_EQ_WRAP_CO_0.get(), vec![]),
                    [range_expr.clone(), hi_val, refl],
                ))
            }
            _ => None,
        };
        let of_eq = apps(konst(OF_EQ.get(), vec![u.clone()]), tri());
        let of_diseq = apps(konst(OF_DISEQ.get(), vec![u.clone()]), tri());
        let lower_thm = match interval_lo_q(&range) {
            Some(lo) => Some(match lo.ival_q().get() {
                Some(lo2) if *lo2 == Int::from_i64(0) => apps(
                    konst(GE_LOWER0.get(), vec![u.clone()]),
                    tri().into_iter().chain([eager_refl_bool_true()]),
                ),
                Some(_) => apps(
                    konst(GE_LOWER.get(), vec![u.clone()]),
                    tri()
                        .into_iter()
                        .chain([lo.val().clone(), eager_refl_bool_true()]),
                ),
                None => {
                    // Symbolic case
                    let some_lo =
                        crate::meta::app_builder::mk_some(meta(g), int_type(), lo.val().clone())?;
                    let refl = crate::grind::meta_calls::mk_eq_refl(meta(g), some_lo)?;
                    apps(
                        konst(GE_LOWER_P.get(), vec![u.clone()]),
                        tri().into_iter().chain([lo.val().clone(), refl]),
                    )
                }
            }),
            None => None,
        };
        let upper_thm = match interval_hi_q(&range) {
            Some(hi) if bound_is_numeral(&hi) => Some(apps(
                konst(LE_UPPER.get(), vec![u.clone()]),
                tri()
                    .into_iter()
                    .chain([bound_mk_int_neg_succ(&hi), eager_refl_bool_true()]),
            )),
            Some(hi) => {
                // Symbolic case
                let some_hi =
                    crate::meta::app_builder::mk_some(meta(g), int_type(), hi.val().clone())?;
                let refl = crate::grind::meta_calls::mk_eq_refl(meta(g), some_hi)?;
                Some(apps(
                    konst(LE_UPPER_P.get(), vec![u.clone()]),
                    tri().into_iter().chain([hi.val().clone(), refl]),
                ))
            }
            None => None,
        };
        trace(g, CLS_TO_INT.get(), |_| {
            Ok(m!("registered toInt: ", ty.clone()))
        })?;
        let id = Nat::small(PersistentArrayExt::size(ToIntInfos::cast_ref(
            get(g)?.to_int_infos(),
        )));
        let none2 = || LOption::<LOption<Expr>>::none();
        let info = ToIntInfo::mk(
            id.clone(),
            ty.clone(),
            u,
            to_int_inst,
            range_expr,
            range,
            to_int,
            wrap,
            LOption::from_option(of_wrap0),
            of_eq,
            of_diseq,
            LOption::from_option(lower_thm),
            LOption::from_option(upper_thm),
            none2(),
            none2(),
            none2(),
            none2(),
            LOption::none(),
            LOption::none(),
            none2(),
            none2(),
            none2(),
            none2(),
            none2(),
            none2(),
            none2(),
        );
        modify(g, |s| {
            let a = ToIntInfos::from_obj(s.to_int_infos().clone()).push(info);
            s.with_to_int_infos(a.into_obj())
        });
        Ok(Some(id))
    })
}

/// `getToIntId? type`: the id of `type`'s `ToIntInfo`, registered on first use (failures cached).
pub fn get_to_int_id_q(g: &mut GoalM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let key = ExprPtr::mk(ty.clone());
    if let Some(id) = ToIntIds::cast_ref(get(g)?.to_int_ids()).find(&key) {
        return Ok(id.get().cloned());
    }
    let id = get_to_int_id_go(g, ty)?;
    let v = LOption::from_option(id.clone());
    modify(g, |s| {
        let m = ToIntIds::from_obj(s.to_int_ids().clone()).insert(key, v);
        s.with_to_int_ids(m.into_obj())
    });
    Ok(id)
}

/// `ToIntM`: `GoalM` with the id of the type being translated (`ToIntM.Context.toIntId`).
pub struct ToIntM<'a, 'b> {
    pub g: &'a mut GoalM<'b>,
    pub id: Nat,
}

impl ToIntM<'_, '_> {
    /// `getInfo`: the type's `ToIntInfo`.
    pub fn info(&mut self) -> Res<ToIntInfo> {
        let infos = get(self.g)?.to_int_infos().clone();
        match self
            .id
            .to_small()
            .and_then(|i| ToIntInfos::cast_ref(&infos).get(i).cloned())
        {
            Some(info) => Ok(info),
            None => panic_m("Error: index out of bounds"),
        }
    }

    /// `modifyInfo f`.
    fn modify_info(&mut self, f: impl FnOnce(ToIntInfo) -> ToIntInfo) -> Res<()> {
        let Some(i) = self.id.to_small() else {
            return Ok(());
        };
        modify(self.g, |s| {
            let a = ToIntInfos::from_obj(s.to_int_infos().clone());
            let a = match a.get(i).cloned() {
                Some(info) => a.set(i, f(info)),
                None => a,
            };
            s.with_to_int_infos(a.into_obj())
        });
        Ok(())
    }
}

/// `ToIntM.run? type x`: `x` for `type`'s `ToIntInfo`, `none` when it has none.
pub fn run_q<R>(
    g: &mut GoalM<'_>,
    ty: &Expr,
    x: impl FnOnce(&mut ToIntM<'_, '_>) -> Res<R>,
) -> Res<Option<R>> {
    let Some(id) = get_to_int_id_q(g, ty)? else {
        return Ok(None);
    };
    Ok(Some(x(&mut ToIntM { g, id })?))
}

/// `ToIntM.run type x`.
pub fn run(
    g: &mut GoalM<'_>,
    ty: &Expr,
    x: impl FnOnce(&mut ToIntM<'_, '_>) -> Res<()>,
) -> Res<()> {
    run_q(g, ty, x).map(|_| ())
}

/// `mkOfLE` (private): `of_le` and `of_not_le` when `≤` has a `ToInt.LE` adapter.
fn mk_of_le(m: &mut ToIntM<'_, '_>, lt: bool) -> Res<(Option<Expr>, Option<Expr>)> {
    let info = m.info()?;
    let (cls, adapter, pos, neg) = if lt {
        (LT.get(), TO_INT_LT.get(), OF_LT.get(), OF_NOT_LT.get())
    } else {
        (LE.get(), TO_INT_LE.get(), OF_LE.get(), OF_NOT_LE.get())
    };
    let u = info.u().clone();
    let to_le = Expr::app(konst(cls, vec![u.clone()]), info.r#type().clone());
    let Some(le_inst) = synth_q(m.g, to_le)? else {
        return Ok((None, None));
    };
    let to_int_le = apps(
        konst(adapter, vec![u.clone()]),
        [
            info.r#type().clone(),
            le_inst.clone(),
            info.range_expr().clone(),
            info.to_int_inst().clone(),
        ],
    );
    let Some(to_int_le_inst) = synth_q(m.g, to_int_le.clone())? else {
        report_missing_to_int_adapter(m.g, info.r#type(), &to_int_le)?;
        return Ok((None, None));
    };
    let args = || {
        [
            info.r#type().clone(),
            info.range_expr().clone(),
            info.to_int_inst().clone(),
            le_inst.clone(),
            to_int_le_inst.clone(),
        ]
    };
    Ok((
        Some(apps(konst(pos, vec![u.clone()]), args())),
        Some(apps(konst(neg, vec![u]), args())),
    ))
}

/// `getOfLE?` / `getOfNotLE?` / `getOfLT?` / `getOfNotLT?` (`lt`, `pos`): the cached theorem.
fn get_of_cmp(m: &mut ToIntM<'_, '_>, lt: bool, pos: bool) -> Res<Option<Expr>> {
    let info = m.info()?;
    let cached = match (lt, pos) {
        (false, true) => info.of_le_q(),
        (false, false) => info.of_not_le_q(),
        (true, true) => info.of_lt_q(),
        (true, false) => info.of_not_lt_q(),
    };
    if let Some(r) = cached.get() {
        return Ok(r.get().cloned());
    }
    let (a, b) = mk_of_le(m, lt)?;
    let (sa, sb) = (
        LOption::some(LOption::from_option(a.clone())),
        LOption::some(LOption::from_option(b.clone())),
    );
    m.modify_info(|s| {
        if lt {
            s.with_of_lt_q(sa).with_of_not_lt_q(sb)
        } else {
            s.with_of_le_q(sa).with_of_not_le_q(sb)
        }
    })?;
    Ok(if pos { a } else { b })
}

/// `getOfLE?`.
pub fn get_of_le_q(m: &mut ToIntM<'_, '_>) -> Res<Option<Expr>> {
    get_of_cmp(m, false, true)
}

/// `getOfNotLE?`.
pub fn get_of_not_le_q(m: &mut ToIntM<'_, '_>) -> Res<Option<Expr>> {
    get_of_cmp(m, false, false)
}

/// `getOfLT?`.
pub fn get_of_lt_q(m: &mut ToIntM<'_, '_>) -> Res<Option<Expr>> {
    get_of_cmp(m, true, true)
}

/// `getOfNotLT?`.
pub fn get_of_not_lt_q(m: &mut ToIntM<'_, '_>) -> Res<Option<Expr>> {
    get_of_cmp(m, true, false)
}

/// `mkSimpleOpThmCore? op opSuffix thmName` (private).
fn mk_simple_op_thm_core_q(
    m: &mut ToIntM<'_, '_>,
    op: Expr,
    op_suffix: &Name,
    thm_name: &Name,
) -> Res<Option<Expr>> {
    let Some(op_inst) = synth_q(m.g, op)? else {
        return Ok(None);
    };
    let to_int_op_name =
        slean_init::core_data::init::prelude::name_append(TO_INT.get().clone(), op_suffix.clone());
    check_decl(m.g, &to_int_op_name)?;
    let info = m.info()?;
    let u = info.u().clone();
    let to_int_op = apps(
        konst(&to_int_op_name, vec![u.clone()]),
        [
            info.r#type().clone(),
            op_inst.clone(),
            info.range_expr().clone(),
            info.to_int_inst().clone(),
        ],
    );
    let Some(to_int_op_inst) = synth_q(m.g, to_int_op.clone())? else {
        report_missing_to_int_adapter(m.g, info.r#type(), &to_int_op)?;
        return Ok(None);
    };
    check_decl(m.g, thm_name)?;
    Ok(Some(apps(
        konst(thm_name, vec![u]),
        [
            info.r#type().clone(),
            info.range_expr().clone(),
            info.to_int_inst().clone(),
            op_inst,
            to_int_op_inst,
        ],
    )))
}

/// `mkSimpleOpThm? opBaseName thmName` (private).
fn mk_simple_op_thm_q(
    m: &mut ToIntM<'_, '_>,
    op_base_name: &Name,
    thm_name: &Name,
) -> Res<Option<Expr>> {
    let info = m.info()?;
    let op = Expr::app(
        konst(op_base_name, vec![info.u().clone()]),
        info.r#type().clone(),
    );
    mk_simple_op_thm_core_q(m, op, op_base_name, thm_name)
}

/// `mkPowThm?` (private).
fn mk_pow_thm_q(m: &mut ToIntM<'_, '_>) -> Res<Option<Expr>> {
    let info = m.info()?;
    let u = info.u().clone();
    let op = apps(
        konst(HPOW_CLS.get(), vec![u.clone(), Level::zero(), u]),
        [info.r#type().clone(), nat_type(), info.r#type().clone()],
    );
    mk_simple_op_thm_core_q(m, op, POW.get(), POW_CONGR.get())
}

/// `mkBinOpThms opBaseName thmName` (private): the basic theorem and the `wrap` cancellation ones
/// the environment has (a finite interval's).
fn mk_bin_op_thms(m: &mut ToIntM<'_, '_>, op_base_name: &Name, thm_name: &Name) -> Res<ToIntThms> {
    let Some(c) = mk_simple_op_thm_q(m, op_base_name, thm_name)? else {
        return Ok(ToIntThms::mk(
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        ));
    };
    let ExprView::App {
        r#fn,
        arg: to_int_op_inst,
    } = c.view()
    else {
        unreachable!("mkSimpleOpThm? builds an application")
    };
    let ExprView::App { arg: op_inst, .. } = r#fn.view() else {
        unreachable!("mkSimpleOpThm? builds an application")
    };
    let (op_inst, to_int_op_inst) = (op_inst.clone(), to_int_op_inst.clone());
    let info = m.info()?;
    let finite = interval_is_finite(info.range());
    let mut mk = |suffix: &Name| -> Option<Expr> {
        let n = slean_init::core_data::init::prelude::name_append(thm_name.clone(), suffix.clone());
        (finite && env_contains(m.g, &n)).then(|| {
            apps(
                konst(&n, vec![info.u().clone()]),
                [
                    info.r#type().clone(),
                    info.range_expr().clone(),
                    info.to_int_inst().clone(),
                    op_inst.clone(),
                    to_int_op_inst.clone(),
                    eager_refl_bool_true(),
                ],
            )
        })
    };
    let c_ww = mk(WW.get());
    let c_wl = mk(WL.get());
    let c_wr = mk(WR.get());
    Ok(ToIntThms::mk(
        LOption::some(c),
        LOption::from_option(c_ww),
        LOption::from_option(c_wl),
        LOption::from_option(c_wr),
    ))
}

/// `getAddThms` / `getMulThms`: the cached theorems of `+` / `*`.
fn get_bin_thms(m: &mut ToIntM<'_, '_>, mul: bool) -> Res<ToIntThms> {
    let info = m.info()?;
    let cached = if mul {
        info.mul_thms_q()
    } else {
        info.add_thms_q()
    };
    if let Some(r) = cached.get() {
        return Ok(r.clone());
    }
    let thms = if mul {
        mk_bin_op_thms(m, MUL.get(), MUL_CONGR.get())?
    } else {
        mk_bin_op_thms(m, ADD.get(), ADD_CONGR.get())?
    };
    let v = LOption::some(thms.clone());
    m.modify_info(|s| {
        if mul {
            s.with_mul_thms_q(v)
        } else {
            s.with_add_thms_q(v)
        }
    })?;
    Ok(thms)
}

/// The operator theorems cached in `ToIntInfo`'s `Option (Option Expr)` fields.
#[derive(Clone, Copy)]
enum OpThm {
    Sub,
    Neg,
    Div,
    Mod,
    Pow,
    Zero,
    OfNat,
}

/// `getSubThm?` … `getOfNatThm?`.
fn get_op_thm_q(m: &mut ToIntM<'_, '_>, k: OpThm) -> Res<Option<Expr>> {
    let info = m.info()?;
    let cached = match k {
        OpThm::Sub => info.sub_thm_q(),
        OpThm::Neg => info.neg_thm_q(),
        OpThm::Div => info.div_thm_q(),
        OpThm::Mod => info.mod_thm_q(),
        OpThm::Pow => info.pow_thm_q(),
        OpThm::Zero => info.zero_thm_q(),
        OpThm::OfNat => info.of_nat_thm_q(),
    };
    if let Some(r) = cached.get() {
        return Ok(r.get().cloned());
    }
    let thm = match k {
        OpThm::Sub => mk_simple_op_thm_q(m, SUB.get(), SUB_CONGR.get())?,
        OpThm::Neg => mk_simple_op_thm_q(m, NEG.get(), NEG_CONGR.get())?,
        OpThm::Div => mk_simple_op_thm_q(m, DIV.get(), DIV_CONGR.get())?,
        OpThm::Mod => mk_simple_op_thm_q(m, MOD.get(), MOD_CONGR.get())?,
        OpThm::Pow => mk_pow_thm_q(m)?,
        OpThm::Zero => mk_simple_op_thm_q(m, ZERO.get(), ZERO_EQ.get())?,
        OpThm::OfNat => mk_of_nat_thm_q(m)?,
    };
    let v = LOption::some(LOption::from_option(thm.clone()));
    m.modify_info(|s| match k {
        OpThm::Sub => s.with_sub_thm_q(v),
        OpThm::Neg => s.with_neg_thm_q(v),
        OpThm::Div => s.with_div_thm_q(v),
        OpThm::Mod => s.with_mod_thm_q(v),
        OpThm::Pow => s.with_pow_thm_q(v),
        OpThm::Zero => s.with_zero_thm_q(v),
        OpThm::OfNat => s.with_of_nat_thm_q(v),
    })?;
    Ok(thm)
}

/// `mkOfNatThm?` (private): `ofNat_eq` over `∀ n, OfNat α n` and its `ToInt.OfNat` adapter.
fn mk_of_nat_thm_q(m: &mut ToIntM<'_, '_>) -> Res<Option<Expr>> {
    let info = m.info()?;
    let u = info.u().clone();
    // ∀ n, OfNat α n
    let of_nat = Expr::forall_e(
        N.get().clone(),
        nat_type(),
        apps(
            konst(OF_NAT_CLS.get(), vec![u.clone()]),
            [info.r#type().clone(), Expr::bvar(Nat::small(0))],
        ),
        lean_types::lean::expr::BinderInfo::Default,
    );
    let Some(of_nat_inst) = synth_q(m.g, of_nat.clone())? else {
        report_missing_to_int_adapter(m.g, info.r#type(), &of_nat)?;
        return Ok(None);
    };
    let to_int_of_nat = apps(
        konst(TO_INT_OF_NAT.get(), vec![u.clone()]),
        [
            info.r#type().clone(),
            of_nat_inst.clone(),
            info.range_expr().clone(),
            info.to_int_inst().clone(),
        ],
    );
    let Some(to_int_of_nat_inst) = synth_q(m.g, to_int_of_nat.clone())? else {
        report_missing_to_int_adapter(m.g, info.r#type(), &to_int_of_nat)?;
        return Ok(None);
    };
    Ok(Some(apps(
        konst(OF_NAT_EQ.get(), vec![u]),
        [
            info.r#type().clone(),
            info.range_expr().clone(),
            info.to_int_inst().clone(),
            of_nat_inst,
            to_int_of_nat_inst,
        ],
    )))
}

/// `mkToIntVar e`: `toInt e` with the proof `rfl`, recorded in `toIntTermMap` (and `e` marked as a
/// cutsat term).
pub fn mk_to_int_var(m: &mut ToIntM<'_, '_>, e: &Expr) -> Res<(Expr, Expr)> {
    let key = ExprPtr::mk(e.clone());
    if let Some(info) = ToIntTermMap::cast_ref(get(m.g)?.to_int_term_map()).find(&key) {
        return Ok((info.e_to_int().clone(), info.he().clone()));
    }
    let info = m.info()?;
    let e_to_int = Expr::app(info.to_int().clone(), e.clone());
    // `intRfl` (private): `@Eq.refl Int`, a closed term.
    let int_rfl = Expr::from_obj(
        lean_consts::c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl(),
    );
    let he = Expr::app(int_rfl, e_to_int.clone());
    let entry = ToIntTermInfo::mk(e_to_int.clone(), info.r#type().clone(), he.clone());
    modify(m.g, |s| {
        let t = ToIntTermMap::from_obj(s.to_int_term_map().clone()).insert(key, entry);
        s.with_to_int_term_map(t.into_obj())
    });
    crate::grind::solver_ext::entry_mark_term(
        m.g,
        Value::from_obj(Value::into_obj(CUTSAT_EXT.get().clone())),
        e.clone(),
    )?;
    Ok((e_to_int, he))
}

/// `getToIntTermType? e`: the `ToInt` type of a translated term.
pub fn get_to_int_term_type_q(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<Expr>> {
    Ok(ToIntTermMap::cast_ref(get(g)?.to_int_term_map())
        .find(&ExprPtr::mk(e.clone()))
        .map(|i| i.u3b1().clone()))
}

/// `isToIntTerm e`.
pub fn is_to_int_term(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    Ok(ToIntTermMap::cast_ref(get(g)?.to_int_term_map()).contains(&ExprPtr::mk(e.clone())))
}

/// `isWrap e` (private): the argument of `IntInterval.wrap _ a`.
fn is_wrap(e: &Expr) -> Option<Expr> {
    let (head, args) = spine(e);
    match app_of(&head, &args, INT_INTERVAL_WRAP.get(), 2) {
        Some([_, a]) => Some(a.clone()),
        _ => None,
    }
}

/// `hasNumericLoHi` (private).
fn has_numeric_lo_hi(m: &mut ToIntM<'_, '_>) -> Res<bool> {
    let info = m.info()?;
    let (Some(lo), Some(hi)) = (interval_lo_q(info.range()), interval_hi_q(info.range())) else {
        return Ok(false);
    };
    Ok(bound_is_numeral(&lo) && bound_is_numeral(&hi))
}

/// `b'` preprocessed and internalized, with `h : toInt a = b'` extended by its proof (`expandWrap`'s
/// symbolic cases).
fn preprocess_wrapped(m: &mut ToIntM<'_, '_>, b: &Expr, b2: Expr, h: Expr) -> Res<(Expr, Expr)> {
    let r = crate::grind::simp::preprocess_impl(m.g, b2)?;
    let proof = crate::simp::types::exports::result_get_proof(meta(m.g), r.clone())?;
    let h = crate::meta::app_builder::exports::mk_eq_trans(meta(m.g), h, proof)?;
    let b2 = r.expr().clone();
    let generation = crate::grind::goal_types::get_generation(m.g, b)?;
    crate::grind::internalize::internalize_impl(m.g, b2.clone(), generation, LOption::none())?;
    Ok((b2, h))
}

/// `expandWrap a b h` (private): given `h : toInt a = i.wrap b`, `(b', h')` with `b'` the
/// expanded `i.wrap b` and `h' : toInt a = b'`.
fn expand_wrap(m: &mut ToIntM<'_, '_>, a: &Expr, b: Expr, h: Expr) -> Res<(Expr, Expr)> {
    let info = m.info()?;
    let range = info.range().clone();
    match range.view() {
        SymbolicIntIntervalView::Ii => Ok((b, h)),
        SymbolicIntIntervalView::Co { lo, hi } => {
            if bound_is_zero(lo) {
                let b2 = crate::data::vocab::expr3::mk_int_mod(b.clone(), hi.val().clone());
                let to_a = Expr::app(info.to_int().clone(), a.clone());
                let of_wrap0 = match info.of_wrap0_q().get() {
                    Some(t) => t.clone(),
                    None => {
                        return panic_m(
                            "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
                        );
                    }
                };
                let h = apps(of_wrap0, [to_a, b.clone(), h]);
                if bound_is_numeral(hi) {
                    Ok((b2, h))
                } else {
                    // We must preprocess `b'` because `hi` has not been normalized and may interact
                    // with `%`
                    preprocess_wrapped(m, &b, b2, h)
                }
            } else {
                let b2 = interval_wrap(m.g, &range, b.clone())?;
                if has_numeric_lo_hi(m)? {
                    Ok((b2, h))
                } else {
                    // We must preprocess `b'` because `lo` and/or `hi` are symbolic values that may
                    // interact with the wrap operations and have not been normalized yet.
                    preprocess_wrapped(m, &b, b2, h)
                }
            }
        }
        _ => throw_error(
            m.g,
            m!("`grind cutsat`, `ToInt` interval not supported yet"),
        ),
    }
}

/// `expandIfWrap a b h` (private).
fn expand_if_wrap(m: &mut ToIntM<'_, '_>, a: &Expr, b: Expr, h: Expr) -> Res<(Expr, Expr)> {
    match is_wrap(&b) {
        None => Ok((b, h)),
        Some(b) => expand_wrap(m, a, b, h),
    }
}

/// `mkWrap a` (private).
fn mk_wrap(m: &mut ToIntM<'_, '_>, a: Expr) -> Res<Expr> {
    Ok(Expr::app(m.info()?.wrap().clone(), a))
}

/// `ToIntThms.mkResult toIntThms mkBinOp a b a' b' h₁ h₂` (private): the translation of `a ⊞ b`,
/// with the `wrap` cancellation theorem when one applies.
#[allow(clippy::too_many_arguments)]
fn thms_mk_result(
    m: &mut ToIntM<'_, '_>,
    thms: &ToIntThms,
    mk_bin_op: fn(Expr, Expr) -> Expr,
    a: &Expr,
    b: &Expr,
    a2: Expr,
    b2: Expr,
    h1: Expr,
    h2: Expr,
) -> Res<(Expr, Expr)> {
    let Some(f) = thms.c_q().get().cloned() else {
        return panic_m("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
    };
    let mk = |m: &mut ToIntM<'_, '_>, f: Expr, a2: Expr, b2: Expr| -> Res<(Expr, Expr)> {
        // If the appropriate `wrap` cancellation theorem is missing, we have to expand the nested
        // wrap.
        let (a2, h1) = expand_if_wrap(m, a, a2, h1.clone())?;
        let (b2, h2) = expand_if_wrap(m, b, b2, h2.clone())?;
        let h = apps(f, [a.clone(), b.clone(), a2.clone(), b2.clone(), h1, h2]);
        let r = mk_wrap(m, mk_bin_op(a2, b2))?;
        Ok((r, h))
    };
    match (is_wrap(&a2), is_wrap(&b2)) {
        (None, None) => mk(m, f, a2, b2),
        (Some(a3), None) => match thms.c_wl_q().get().cloned() {
            Some(f2) => mk(m, f2, a3, b2),
            None => mk(m, f, a2, b2),
        },
        (None, Some(b3)) => match thms.c_wr_q().get().cloned() {
            Some(f2) => mk(m, f2, a2, b3),
            None => mk(m, f, a2, b2),
        },
        (Some(a3), Some(b3)) => match thms.c_ww_q().get().cloned() {
            Some(f2) => mk(m, f2, a3, b3),
            None => mk(m, f, a2, b2),
        },
    }
}

/// `isFinInstOfNat? inst` (private): `(n, neZeroInst)` of `Fin.instOfNat n neZeroInst _`.
fn is_fin_inst_of_nat_q(inst: &Expr) -> Option<(Expr, Expr)> {
    let (head, args) = spine(inst);
    match app_of(&head, &args, FIN_INST_OF_NAT.get(), 3) {
        Some([n, ne_zero, _]) => Some((n.clone(), ne_zero.clone())),
        _ => None,
    }
}

fn int_add(a: Expr, b: Expr) -> Expr {
    crate::data::vocab::expr3::mk_int_add(a, b)
}

fn int_mul(a: Expr, b: Expr) -> Expr {
    crate::data::vocab::expr3::mk_int_mul(a, b)
}

/// `toInt' e` (private, partial): the translation of `e` and the proof of `toInt e = e'`, an
/// operator the type has no theorems for kept as the opaque `toInt e`.
fn to_int_prime(m: &mut ToIntM<'_, '_>, e: &Expr) -> Res<(Expr, Expr)> {
    let (head, args) = spine(e);
    let homo = |a: &Expr, b: &Expr, c: &Expr| same(a, b) && same(a, c);
    if let Some([al, be, ga, _, a, b]) = app_of(&head, &args, HADD.get(), 6) {
        if !homo(al, be, ga) {
            return mk_to_int_var(m, e);
        }
        let thms = get_bin_thms(m, false)?;
        return to_int_bin(m, e, &thms, int_add, a, b);
    }
    if let Some([al, be, ga, _, a, b]) = app_of(&head, &args, HMUL.get(), 6) {
        if !homo(al, be, ga) {
            return mk_to_int_var(m, e);
        }
        let thms = get_bin_thms(m, true)?;
        return to_int_bin(m, e, &thms, int_mul, a, b);
    }
    if let Some([al, be, ga, _, a, b]) = app_of(&head, &args, HDIV.get(), 6) {
        if !homo(al, be, ga) {
            return mk_to_int_var(m, e);
        }
        return process_div_mod(m, e, true, a, b);
    }
    if let Some([al, be, ga, _, a, b]) = app_of(&head, &args, HMOD.get(), 6) {
        if !homo(al, be, ga) {
            return mk_to_int_var(m, e);
        }
        return process_div_mod(m, e, false, a, b);
    }
    if let Some([al, be, ga, _, a, b]) = app_of(&head, &args, HSUB.get(), 6) {
        if !homo(al, be, ga) {
            return mk_to_int_var(m, e);
        }
        return process_sub(m, e, a, b);
    }
    if let Some([_, _, a]) = app_of(&head, &args, NEG_NEG.get(), 3) {
        return process_neg(m, e, a);
    }
    if let Some([al, be, ga, _, a, b]) = app_of(&head, &args, HPOW.get(), 6) {
        if !(same(al, ga) && is_const_named(be, NAT.get())) {
            return mk_to_int_var(m, e);
        }
        return process_pow(m, e, a, b);
    }
    if app_of(&head, &args, ZERO_ZERO.get(), 2).is_some() {
        return match get_op_thm_q(m, OpThm::Zero)? {
            Some(thm) => Ok((int_lit(&Int::from_i64(0)), thm)),
            None => mk_to_int_var(m, e),
        };
    }
    if let Some([_, n, inst]) = app_of(&head, &args, OF_NAT.get(), 3) {
        let Some(n) = crate::meta::lit_values::get_nat_value_q(meta(m.g), n)? else {
            return mk_to_int_var(m, e);
        };
        if n.is_zero()
            && let Some((k, ne_zero_inst)) = is_fin_inst_of_nat_q(inst)
        {
            let h = apps(konst(OF_NAT_FIN_ZERO.get(), vec![]), [k, ne_zero_inst]);
            return Ok((int_lit(&Int::from_i64(0)), h));
        }
        return to_int_of_nat(m, e, &n);
    }
    if let Some([_, n]) = app_of(&head, &args, BV_OF_NAT.get(), 2) {
        let Some(n) = crate::meta::lit_values::get_nat_value_q(meta(m.g), n)? else {
            return mk_to_int_var(m, e);
        };
        return to_int_of_nat(m, e, &n);
    }
    mk_to_int_var(m, e)
}

/// `toInt'.toIntOfNat e n`.
fn to_int_of_nat(m: &mut ToIntM<'_, '_>, e: &Expr, n: &Nat) -> Res<(Expr, Expr)> {
    let Some(thm) = get_op_thm_q(m, OpThm::OfNat)? else {
        return mk_to_int_var(m, e);
    };
    let h = Expr::app(thm, crate::data::vocab::expr::mk_nat_lit(n.clone()));
    let lit = int_lit(&n.to_int());
    if has_numeric_lo_hi(m)? {
        let range = m.info()?.range().clone();
        let r = interval_wrap(m.g, &range, lit)?;
        Ok((r, h))
    } else {
        expand_wrap(m, e, lit, h)
    }
}

/// `toInt'.toIntBin toIntOp mkBinOp a b`.
fn to_int_bin(
    m: &mut ToIntM<'_, '_>,
    e: &Expr,
    thms: &ToIntThms,
    mk_bin_op: fn(Expr, Expr) -> Expr,
    a: &Expr,
    b: &Expr,
) -> Res<(Expr, Expr)> {
    if thms.c_q().get().is_none() {
        return mk_to_int_var(m, e);
    }
    let (a2, h1) = to_int_prime(m, a)?;
    let (b2, h2) = to_int_prime(m, b)?;
    thms_mk_result(m, thms, mk_bin_op, a, b, a2, b2, h1, h2)
}

/// `toInt'.toIntAndExpandWrap a`.
fn to_int_and_expand_wrap(m: &mut ToIntM<'_, '_>, a: &Expr) -> Res<(Expr, Expr)> {
    let (a2, h1) = to_int_prime(m, a)?;
    expand_if_wrap(m, a, a2, h1)
}

/// `toInt'.processDivMod isDiv a b`.
fn process_div_mod(
    m: &mut ToIntM<'_, '_>,
    e: &Expr,
    is_div: bool,
    a: &Expr,
    b: &Expr,
) -> Res<(Expr, Expr)> {
    let thm = get_op_thm_q(m, if is_div { OpThm::Div } else { OpThm::Mod })?;
    let Some(thm) = thm else {
        return mk_to_int_var(m, e);
    };
    let (a2, h1) = to_int_and_expand_wrap(m, a)?;
    let (b2, h2) = to_int_and_expand_wrap(m, b)?;
    let r = if is_div {
        crate::data::vocab::expr3::mk_int_div(a2.clone(), b2.clone())
    } else {
        crate::data::vocab::expr3::mk_int_mod(a2.clone(), b2.clone())
    };
    let h = apps(thm, [a.clone(), b.clone(), a2, b2, h1, h2]);
    Ok((r, h))
}

/// `toInt'.processSub a b`.
fn process_sub(m: &mut ToIntM<'_, '_>, e: &Expr, a: &Expr, b: &Expr) -> Res<(Expr, Expr)> {
    let Some(thm) = get_op_thm_q(m, OpThm::Sub)? else {
        return mk_to_int_var(m, e);
    };
    let (a2, h1) = to_int_and_expand_wrap(m, a)?;
    let (b2, h2) = to_int_and_expand_wrap(m, b)?;
    let r = mk_wrap(
        m,
        crate::data::vocab::expr3::mk_int_sub(a2.clone(), b2.clone()),
    )?;
    let h = apps(thm, [a.clone(), b.clone(), a2, b2, h1, h2]);
    Ok((r, h))
}

/// `toInt'.processNeg a`.
fn process_neg(m: &mut ToIntM<'_, '_>, e: &Expr, a: &Expr) -> Res<(Expr, Expr)> {
    let Some(thm) = get_op_thm_q(m, OpThm::Neg)? else {
        return mk_to_int_var(m, e);
    };
    let (a2, h1) = to_int_and_expand_wrap(m, a)?;
    let r = mk_wrap(m, crate::data::vocab::expr3::mk_int_neg(a2.clone()))?;
    let h = apps(thm, [a.clone(), a2, h1]);
    Ok((r, h))
}

/// `toInt'.processPow a b`.
fn process_pow(m: &mut ToIntM<'_, '_>, e: &Expr, a: &Expr, b: &Expr) -> Res<(Expr, Expr)> {
    let Some(thm) = get_op_thm_q(m, OpThm::Pow)? else {
        return mk_to_int_var(m, e);
    };
    let (a2, h1) = to_int_and_expand_wrap(m, a)?;
    let r = mk_wrap(
        m,
        crate::data::vocab::expr3::mk_int_pow_nat(a2.clone(), b.clone()),
    )?;
    let h = apps(thm, [a.clone(), b.clone(), a2, h1]);
    Ok((r, h))
}

/// `toInt a`: `a`'s `Int` image, its outer `wrap` expanded and the result preprocessed, with the
/// proof of `toInt a = a'`.
pub fn to_int(m: &mut ToIntM<'_, '_>, a: &Expr) -> Res<(Expr, Expr)> {
    let (b, h) = to_int_prime(m, a)?;
    let (b, h) = match is_wrap(&b) {
        Some(b2) => expand_wrap(m, a, b2, h)?,
        None => (b, h),
    };
    let r = crate::grind::simp::preprocess_impl(m.g, b)?;
    match r.proof_q().get() {
        Some(proof) => {
            let h = crate::meta::app_builder::exports::mk_eq_trans(meta(m.g), h, proof.clone())?;
            Ok((r.expr().clone(), h))
        }
        None => Ok((r.expr().clone(), h)),
    }
}

/// `toInt? a type`.
pub fn to_int_q(g: &mut GoalM<'_>, a: &Expr, ty: &Expr) -> Res<Option<(Expr, Expr)>> {
    run_q(g, ty, |m| to_int(m, a))
}

/// `isSupportedType type`: `Nat`, `Int`, and the types with a `ToInt` instance.
pub fn is_supported_type(g: &mut GoalM<'_>, ty: &Expr) -> Res<bool> {
    if lean_glue::instances::lean_expr_eqv(ty.obj(), nat_type().obj())
        || lean_glue::instances::lean_expr_eqv(ty.obj(), int_type().obj())
    {
        return Ok(true);
    }
    Ok(get_to_int_id_q(g, ty)?.is_some())
}

/// `assertToIntBounds e x`: for `e` of the form `toInt a` (the denotation of `x`), the bounds of
/// its interval (as constraints when numerals, as facts otherwise).
pub fn assert_to_int_bounds(g: &mut GoalM<'_>, e: &Expr, x: &Nat) -> Res<()> {
    let (head, args) = spine(e);
    let Some([alpha, _, _, a]) = app_of(&head, &args, TO_INT_TO_INT.get(), 4) else {
        return Ok(());
    };
    let (alpha, a) = (alpha.clone(), a.clone());
    run(g, &alpha, |m| {
        let info = m.info()?;
        let i = info.range().clone();
        if let Some(lo) = interval_lo_q(&i) {
            let Some(thm) = info.lower_thm_q().get().cloned() else {
                return panic_m(
                    "PANIC at Lean.Meta.Grind.Arith.Cutsat.assertToIntBounds Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt:510:37: unreachable code has been reached",
                );
            };
            match lo.ival_q().get() {
                Some(lo) => {
                    let p = Poly::add(Int::from_i64(-1), x.clone(), Poly::num(lo.clone()));
                    let c = LeCnstr::mk(p, LeCnstrProof::bound(Expr::app(thm, a.clone())));
                    super::le_cnstr::assert(m.g, c)?;
                }
                None => {
                    crate::grind::simp::push_new_fact(
                        m.g,
                        Expr::app(thm, a.clone()),
                        Nat::small(0),
                    )?;
                }
            }
        }
        if let Some(hi) = interval_hi_q(&i) {
            let Some(thm) = info.upper_thm_q().get().cloned() else {
                return panic_m(
                    "PANIC at Lean.Meta.Grind.Arith.Cutsat.assertToIntBounds Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt:518:37: unreachable code has been reached",
                );
            };
            match hi.ival_q().get() {
                Some(hi) => {
                    let p = Poly::add(
                        Int::from_i64(1),
                        x.clone(),
                        Poly::num(hi.neg().add(&Int::from_i64(1))),
                    );
                    let c = LeCnstr::mk(p, LeCnstrProof::bound(Expr::app(thm, a.clone())));
                    super::le_cnstr::assert(m.g, c)?;
                }
                None => {
                    crate::grind::simp::push_new_fact(
                        m.g,
                        Expr::app(thm, a.clone()),
                        Nat::small(0),
                    )?;
                }
            }
        }
        Ok(())
    })
}

/// `isSupportedType`'s C entry signature (also `Arith.isSupportedType`'s callee).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.isSupportedType", boxed)]
pub fn entry_is_supported_type(g: &mut GoalM<'_>, ty: Expr) -> Res<bool> {
    is_supported_type(g, &ty)
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_expr_app_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_app___override";
        fn f_l_lean_level_ofnat(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Level_ofNat";
        fn f_l_lean_mkconst(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkConst";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
    }
    lean_obj::global! {
        pub static G_L_LEAN_INT_MKTYPE: lean_obj::Obj = "l_Lean_Int_mkType";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt.0.Lean.Meta.Grind.Arith.Cutsat.intRfl", module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt")] pub c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt.0.Lean.Meta.Grind.Arith.Cutsat.intRfl" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_0 "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt.0.Lean.Meta.Grind.Arith.Cutsat.intRfl._closed_0" = {
        let x_1 = s("Eq");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_1 "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt.0.Lean.Meta.Grind.Arith.Cutsat.intRfl._closed_1" = {
        let x_1 = s("refl");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_2 "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt.0.Lean.Meta.Grind.Arith.Cutsat.intRfl._closed_2" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_1();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_0();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_3 "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt.0.Lean.Meta.Grind.Arith.Cutsat.intRfl._closed_3" = {
        let x_1 = boxed(1);
        let x_2 = f_l_lean_level_ofnat(&x_1);
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_4 "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt.0.Lean.Meta.Grind.Arith.Cutsat.intRfl._closed_4" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_5 "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt.0.Lean.Meta.Grind.Arith.Cutsat.intRfl._closed_5" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_4();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_2();
        let x_3 = f_l_lean_mkconst(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_6 "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.ToInt.0.Lean.Meta.Grind.Arith.Cutsat.intRfl._closed_6" = {
        let x_1 = G_L_LEAN_INT_MKTYPE.get().clone();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_cutsat_toint_0_lean_meta_grind_arith_cutsat_intrfl_closed_5();
        let x_3 = f_l_lean_expr_app_override(x_2.clone(), x_1.clone());
        x_3
    } }
}
