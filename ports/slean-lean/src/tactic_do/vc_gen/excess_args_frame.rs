//! `Lean.Elab.Tactic.VCGen.ExcessArgsFrame` (`Lean/Elab/Tactic/VCGen/ExcessArgsFrame.lean`): the
//! frames of a precondition for the excess state arguments of a goal `pre ⊑ X s₁ … sₙ`.

use crate::tactic_do::util::mk_app_n;
use crate::tactic_do_name;
use lean_obj::LArray;
use lean_types::Option as LOption;

use lean_types::lean::elab::tactic::vc_gen::excess_args_frame::{
    ExcessArgsFrameInfo, ExcessArgsFrameInfoApi,
};

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use lean_types::lean::expr::Expr;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

tactic_do_name! {
    U = "u",
    OF_PROP = "Lean.Order.CompleteLattice.ofProp",
    MEET = "Lean.Order.meet",
    LE_APPLY_OF_POINT_MEET_LE = "Lean.Order.le_apply_of_point_meet_le",
    POINT_MEET_LE_OF_LE_APPLY = "Lean.Order.point_meet_le_of_le_apply",
}

/// `ExcessArgsFrameInfo.new pre ss`: the frames of `pre` for the excess state arguments `ss`.
pub fn new(m: &mut MetaM<'_>, pre: &Expr, ss: &[Expr]) -> MetaResult<ExcessArgsFrameInfo> {
    let mut frames = vec![pre.clone()];
    for s in ss.iter().rev() {
        let r = frames.last().cloned().expect("frames.back!");
        let s_ty = m.infer_type(s.clone())?;
        let f = crate::tactic_do::util::with_local_decl_d(m, U.get().clone(), s_ty, |m, u| {
            let r_ty = m.infer_type(r.clone())?;
            let eq = calls::mk_eq(m, u.clone(), s.clone())?;
            let ofp = crate::meta::app_builder::exports::mk_app_opt_m(
                m,
                OF_PROP.get().clone(),
                LArray::from_vec(vec![
                    LOption::some(r_ty),
                    LOption::none(),
                    LOption::some(eq),
                ]),
            )?;
            let body = calls::mk_app_m(m, MEET.get(), &[ofp, r.clone()])?;
            calls::mk_lambda_fvars(m, &[u], body)
        })?;
        frames.push(f);
    }
    frames.reverse();
    Ok(ExcessArgsFrameInfo::mk(LArray::from_vec(frames)))
}

/// `i.frames[j]!`.
fn frame_at(i: &ExcessArgsFrameInfo, j: usize) -> Expr {
    i.frames()
        .get(j)
        .cloned()
        .unwrap_or_else(calls::default_expr)
}

/// `ExcessArgsFrameInfo.frame i`: the frame of `pre` for all excess state arguments.
pub fn frame(i: &ExcessArgsFrameInfo) -> Expr {
    frame_at(i, 0)
}

/// `ExcessArgsFrameInfo.instantiate i X ss h`: `h : frame ⊑ X` turned into a proof of
/// `pre ⊑ X s₁ … sₙ`.
pub fn instantiate(
    m: &mut MetaM<'_>,
    i: &ExcessArgsFrameInfo,
    x: &Expr,
    ss: &[Expr],
    h: &Expr,
) -> MetaResult<Expr> {
    let mut h = h.clone();
    for j in 0..ss.len() {
        h = calls::mk_app_m(
            m,
            LE_APPLY_OF_POINT_MEET_LE.get(),
            &[
                ss[j].clone(),
                frame_at(i, j + 1),
                mk_app_n(x.clone(), &ss[..j]),
                h,
            ],
        )?;
    }
    Ok(h)
}

/// `ExcessArgsFrameInfo.abstract i X ss h`: `h : pre ⊑ X s₁ … sₙ` turned into a proof of
/// `frame ⊑ X`.
pub fn abstract_(
    m: &mut MetaM<'_>,
    i: &ExcessArgsFrameInfo,
    x: &Expr,
    ss: &[Expr],
    h: &Expr,
) -> MetaResult<Expr> {
    let mut h = h.clone();
    for j in (0..ss.len()).rev() {
        h = calls::mk_app_m(
            m,
            POINT_MEET_LE_OF_LE_APPLY.get(),
            &[
                ss[j].clone(),
                frame_at(i, j + 1),
                mk_app_n(x.clone(), &ss[..j]),
                h,
            ],
        )?;
    }
    Ok(h)
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.ExcessArgsFrameInfo.new", boxed)]
    pub fn new(m: &mut MetaM<'_>, pre: Expr, ss: LArray<Expr>) -> MetaResult<ExcessArgsFrameInfo> {
        let ss: Vec<Expr> = ss.iter().cloned().collect();
        super::new(m, &pre, &ss)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.ExcessArgsFrameInfo.frame", boxed)]
    pub fn frame(i: &ExcessArgsFrameInfo) -> Expr {
        super::frame(i)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.ExcessArgsFrameInfo.instantiate", boxed)]
    pub fn instantiate(
        m: &mut MetaM<'_>,
        i: &ExcessArgsFrameInfo,
        x: Expr,
        ss: &LArray<Expr>,
        h: Expr,
    ) -> MetaResult<Expr> {
        let ss: Vec<Expr> = ss.iter().cloned().collect();
        super::instantiate(m, i, &x, &ss, &h)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.ExcessArgsFrameInfo.abstract", boxed)]
    pub fn abstract_(
        m: &mut MetaM<'_>,
        i: &ExcessArgsFrameInfo,
        x: Expr,
        ss: &LArray<Expr>,
        h: Expr,
    ) -> MetaResult<Expr> {
        let ss: Vec<Expr> = ss.iter().cloned().collect();
        super::abstract_(m, i, &x, &ss, &h)
    }
}
