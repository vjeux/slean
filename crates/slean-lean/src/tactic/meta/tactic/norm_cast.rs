//! `Lean.Meta.Tactic.NormCast` (`Lean/Meta/Tactic/NormCast.lean`): counting coercions and
//! classifying `norm_cast` lemmas.
//!
//! The `push_cast` / `norm_cast` extensions and the attribute's registration are startup code
//! (`crate::tactic::meta_startup`).

use crate::core::rt::message::indent_expr;
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use lean_obj::{LeanStatic, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::coe_attr::{CoeFnInfo, CoeFnInfoApi};
use lean_types::lean::meta::congr_theorems::{CongrArgKind, CongrTheoremApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_EQ: LeanStatic<Name> = LeanStatic::new();
static NAME_IFF: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_EQ.set(names::simple("Eq"));
    NAME_IFF.set(names::simple("Iff"));
}

/// `Label`: `elim`, `move`, `squash`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Label {
    Elim = 0,
    Move = 1,
    Squash = 2,
}

fn nat(n: &Nat) -> usize {
    calls::nat_to_usize(n)
}

/// `e.getArg! i` (`n := e.getAppNumArgs`).
fn get_arg(e: &Expr, i: usize) -> Expr {
    e.get_app_args()
        .get(i)
        .cloned()
        .unwrap_or_else(calls::default_expr)
}

fn coe_fn_info(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<CoeFnInfo>> {
    match e.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => Ok(crate::meta::coe_attr::exports::get_coe_fn_info_q(
            m.inner_mut(),
            decl_name,
        )?
        .get()
        .cloned()),
        _ => Ok(None),
    }
}

/// `getSimpArgs e`: the arguments `simp` rewrites in (those of `eq` kind in the congruence
/// theorem), or all of them.
pub fn get_simp_args(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Vec<Expr>> {
    let thm = crate::meta::congr_theorems::exports::mk_congr_simp_q(
        m,
        e.get_app_fn().clone(),
        true,
        lean_types::Option::none(),
    )?;
    let args = e.get_app_args();
    match thm.get() {
        None => Ok(args),
        Some(thm) => {
            let kinds: Vec<CongrArgKind> = thm.arg_kinds().iter().map(|k| k.get()).collect();
            Ok(args
                .into_iter()
                .zip(kinds)
                .filter(|(_, k)| *k == CongrArgKind::Eq)
                .map(|(a, _)| a)
                .collect())
        }
    }
}

/// `countHeadCoes e`.
pub fn count_head_coes(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<usize> {
    if let Some(info) = coe_fn_info(m, e)? {
        if e.get_app_num_args() >= nat(info.num_args()) {
            return Ok(count_head_coes(m, &get_arg(e, nat(info.coercee())))? + 1);
        }
    }
    Ok(0)
}

/// `countCoes e`, including the head coercions.
pub fn count_coes(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<usize> {
    crate::meta::imports::lambda_telescope_imp(
        m,
        e.clone(),
        true,
        false,
        true,
        false,
        None,
        false,
        |m, _, e| {
            if let Some(info) = coe_fn_info(m, &e)? {
                let num_args = nat(info.num_args());
                if e.get_app_num_args() >= num_args {
                    let mut coes = count_head_coes(m, &get_arg(&e, nat(info.coercee())))? + 1;
                    for i in num_args..e.get_app_num_args() {
                        coes += count_coes(m, &get_arg(&e, i))?;
                    }
                    return Ok(coes);
                }
            }
            let mut total = 0;
            for a in get_simp_args(m, &e)? {
                total += count_coes(m, &a)?;
            }
            Ok(total)
        },
    )
}

/// `countInternalCoes e`: the coercions inside, without the head ones.
pub fn count_internal_coes(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<usize> {
    let all = count_coes(m, e)?;
    let head = count_head_coes(m, e)?;
    Ok(all.saturating_sub(head))
}

fn is_app_of_arity(e: &Expr, n: &Name, arity: usize) -> bool {
    e.get_app_num_args() == arity
        && matches!(e.get_app_fn().view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, n))
}

fn coe_fn_note() -> lean_types::lean::message::MessageData {
    crate::data::vocab::message::message_note(m!(
        "coe functions are registered using the `[coe]` attribute"
    ))
}

/// `classifyType ty`: the `norm_cast` label of a lemma of type `ty`.
pub fn classify_type(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Label> {
    m.forall_telescope_reducing(ty.clone(), false, false, |m, _, ty| {
        let ty = m.whnf(ty)?;
        let (lhs, rhs) = if is_app_of_arity(&ty, NAME_EQ.get(), 3) {
            (get_arg(&ty, 1), get_arg(&ty, 2))
        } else if is_app_of_arity(&ty, NAME_IFF.get(), 2) {
            (get_arg(&ty, 0), get_arg(&ty, 1))
        } else {
            let msg = m!(
                "Invalid `norm_cast` lemma: Expected an equality or iff, but found",
                indent_expr(&ty)
            );
            return throw_error(m, msg);
        };
        let lhs_coes = count_coes(m, &lhs)?;
        if lhs_coes == 0 {
            let msg = calls::message_append(
                m!(
                    "Invalid `norm_cast` lemma: At least one coe function must appear in the left-hand side",
                    indent_expr(&lhs)
                ),
                coe_fn_note(),
            );
            return throw_error(m, msg);
        }
        let lhs_head = count_head_coes(m, &lhs)?;
        let rhs_head = count_head_coes(m, &rhs)?;
        let rhs_internal = count_internal_coes(m, &rhs)?;
        if lhs_head == 0 {
            Ok(Label::Elim)
        } else if lhs_head == 1 {
            if rhs_head != 0 {
                let msg = calls::message_append(
                    m!(
                        "Invalid `norm_cast` lemma: The right-hand side cannot start with a coe function",
                        indent_expr(&rhs)
                    ),
                    coe_fn_note(),
                );
                return throw_error(m, msg);
            }
            Ok(if rhs_internal == 0 { Label::Squash } else { Label::Move })
        } else if rhs_head < lhs_head {
            Ok(Label::Squash)
        } else {
            let msg = calls::message_append(
                m!(
                    "Invalid `norm_cast` squash lemma: The right-hand side must have fewer coe functions in head position than the left-hand side",
                    indent_expr(&ty)
                ),
                coe_fn_note(),
            );
            throw_error(m, msg)
        }
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
/// `addSimpTheorem ext decl (post := true) inv kind prio`.
fn add_simp_thm(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    decl: &Name,
    inv: bool,
    kind: u8,
    prio: &Nat,
) -> MetaResult<()> {
    crate::simp::simp_theorems::meta_add_simp_theorem(m, ext, decl, true, inv, kind, prio.clone())
}

/// `addElim decl kind prio`: `decl` as an `elim` lemma (`normCastExt.up`).
pub fn add_elim(m: &mut MetaM<'_>, decl: &Name, kind: u8, prio: &Nat) -> MetaResult<()> {
    use lean_types::lean::meta::tactic::norm_cast::NormCastExtensionApi as _;
    let ext = crate::lean_globals::lean::meta::tactic::norm_cast::NORM_CAST_EXT.get();
    add_simp_thm(m, ext.up(), decl, false, kind, prio)
}

/// `addMove decl kind prio`: `decl` as a `move` lemma (`pushCastExt`, then inverted in
/// `normCastExt.up`, then `normCastExt.down`).
pub fn add_move(m: &mut MetaM<'_>, decl: &Name, kind: u8, prio: &Nat) -> MetaResult<()> {
    use lean_types::lean::meta::tactic::norm_cast::NormCastExtensionApi as _;
    let ext = crate::lean_globals::lean::meta::tactic::norm_cast::NORM_CAST_EXT.get();
    let push = crate::lean_globals::lean::meta::tactic::norm_cast::PUSH_CAST_EXT.get();
    add_simp_thm(m, push, decl, false, kind, prio)?;
    add_simp_thm(m, ext.up(), decl, true, kind, prio)?;
    add_simp_thm(m, ext.down(), decl, false, kind, prio)
}

/// `addSquash decl kind prio`: `decl` as a `squash` lemma (`pushCastExt`, `normCastExt.squash`,
/// `normCastExt.down`).
pub fn add_squash(m: &mut MetaM<'_>, decl: &Name, kind: u8, prio: &Nat) -> MetaResult<()> {
    use lean_types::lean::meta::tactic::norm_cast::NormCastExtensionApi as _;
    let ext = crate::lean_globals::lean::meta::tactic::norm_cast::NORM_CAST_EXT.get();
    let push = crate::lean_globals::lean::meta::tactic::norm_cast::PUSH_CAST_EXT.get();
    add_simp_thm(m, push, decl, false, kind, prio)?;
    add_simp_thm(m, ext.squash(), decl, false, kind, prio)?;
    add_simp_thm(m, ext.down(), decl, false, kind, prio)
}

/// `addInfer decl kind prio`: the label `classifyType` gives the declaration's type decides.
pub fn add_infer(m: &mut MetaM<'_>, decl: &Name, kind: u8, prio: &Nat) -> MetaResult<()> {
    use lean_types::OptionApi as _;
    use lean_types::lean::declaration::ConstantValApi as _;
    // `(← getConstVal decl).type` (`findConstVal?`; when missing, `getConstInfo` throws the same
    // unknown-constant error).
    let found = crate::env::environment::find_const_val_q(m.env(), decl.clone(), false);
    let ty = match found.get() {
        Some(v) => v.r#type().clone(),
        None => {
            let info = crate::core::rt::monad_env::get_const_info(m, decl.clone())?;
            crate::data::vocab::declaration::to_constant_val(&info)
                .r#type()
                .clone()
        }
    };
    match classify_type(m, &ty)? {
        Label::Elim => add_elim(m, decl, kind, prio),
        Label::Squash => add_squash(m, decl, kind, prio),
        Label::Move => add_move(m, decl, kind, prio),
    }
}

pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.NormCast.addElim", boxed, repr(x1 = u8))]
    pub fn add_elim(
        m: &mut MetaM<'_>,
        decl: Name,
        kind: lean_types::lean::attributes::AttributeKind,
        prio: Nat,
    ) -> MetaResult<()> {
        super::add_elim(m, &decl, kind as u8, &prio)
    }

    #[lean_obj::lean_export("Lean.Meta.NormCast.addMove", boxed, repr(x1 = u8))]
    pub fn add_move(
        m: &mut MetaM<'_>,
        decl: Name,
        kind: lean_types::lean::attributes::AttributeKind,
        prio: Nat,
    ) -> MetaResult<()> {
        super::add_move(m, &decl, kind as u8, &prio)
    }

    #[lean_obj::lean_export("Lean.Meta.NormCast.addSquash", boxed, repr(x1 = u8))]
    pub fn add_squash(
        m: &mut MetaM<'_>,
        decl: Name,
        kind: lean_types::lean::attributes::AttributeKind,
        prio: Nat,
    ) -> MetaResult<()> {
        super::add_squash(m, &decl, kind as u8, &prio)
    }

    #[lean_obj::lean_export("Lean.Meta.NormCast.addInfer", boxed, repr(x1 = u8))]
    pub fn add_infer(
        m: &mut MetaM<'_>,
        decl: Name,
        kind: lean_types::lean::attributes::AttributeKind,
        prio: Nat,
    ) -> MetaResult<()> {
        super::add_infer(m, &decl, kind as u8, &prio)
    }

    #[lean_obj::lean_export("Lean.Meta.NormCast.getSimpArgs", boxed)]
    pub fn get_simp_args(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_obj::LArray<Expr>> {
        crate::tactic::init_ports();
        super::get_simp_args(m, &e).map(lean_obj::LArray::from_vec)
    }

    #[lean_obj::lean_export("Lean.Meta.NormCast.countHeadCoes", boxed, red_arg(x0 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn count_head_coes(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Nat> {
        crate::tactic::init_ports();
        super::count_head_coes(m, e).map(|n| Nat::from_u64(n as u64))
    }

    #[lean_obj::lean_export("Lean.Meta.NormCast.countCoes", boxed)]
    pub fn count_coes(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Nat> {
        crate::tactic::init_ports();
        super::count_coes(m, &e).map(|n| Nat::from_u64(n as u64))
    }

    #[lean_obj::lean_export("Lean.Meta.NormCast.countInternalCoes", boxed)]
    pub fn count_internal_coes(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Nat> {
        crate::tactic::init_ports();
        super::count_internal_coes(m, &e).map(|n| Nat::from_u64(n as u64))
    }

    #[lean_obj::lean_export("Lean.Meta.NormCast.classifyType", boxed, ret_repr = u8)]
    pub fn classify_type(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<u8> {
        crate::tactic::init_ports();
        super::classify_type(m, &ty).map(|l| l as u8)
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::ctor;
    lean_obj::import! {
        fn f_l_lean_instinhabitedscopedenvextension_default_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_instInhabitedScopedEnvExtension_default___redArg";
    }
    lean_obj::global! {
        pub static G_L_LEAN_META_INSTINHABITEDSIMPENTRY_DEFAULT: lean_obj::Obj = "l_Lean_Meta_instInhabitedSimpEntry_default";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.NormCast.instInhabitedNormCastExtension", module = "Lean.Meta.Tactic.NormCast")] pub c_l_lean_meta_normcast_instinhabitednormcastextension "Lean.Meta.NormCast.instInhabitedNormCastExtension" = {
        c_l_lean_meta_normcast_instinhabitednormcastextension_default()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.NormCast.instInhabitedNormCastExtension.default", module = "Lean.Meta.Tactic.NormCast")] pub c_l_lean_meta_normcast_instinhabitednormcastextension_default "Lean.Meta.NormCast.instInhabitedNormCastExtension.default" = {
        let v1048_x_1 = G_L_LEAN_META_INSTINHABITEDSIMPENTRY_DEFAULT.get().clone();
        let v1049_x_1 = f_l_lean_instinhabitedscopedenvextension_default_redarg(v1048_x_1.clone());
        ctor(0, [v1049_x_1.clone(), v1049_x_1.clone(), v1049_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "norm_cast/derived.rs"]
pub mod derived;
