//! `Lean.Elab.Tactic.Do.ProofMode.Delab` (`Lean/Elab/Tactic/Do/ProofMode/Delab.lean`): the
//! delaborators that show a proof-mode goal `MGoalEntails σs hyps target` as `h : P ⊢ₛ Q` and
//! strip the hypothesis marker.

use crate::pp::delab_basic::{delab, get_expr, with_app_arg, with_app_fn, with_mdata_expr};
use crate::tactic_do::do_::proof_mode::m_goal::{parse_and_q, parse_empty_hyp_q, parse_hyp_q};
use crate::tactic_do_name;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, SourceInfo, Syntax, SyntaxApi, TSyntax, TSyntaxApi};
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::exception::Exception;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::DelabM;
use lean_types::prelude::*;
use slean_rt::containers::tree_map::TreeMapExt;

tactic_do_name! {
    KIND_MGOAL_STX = "Std.Tactic.Do.mgoalStx",
    KIND_MGOAL_HYP = "Std.Tactic.Do.mgoalHyp",
    KIND_NULL = "null",
}

type R<T> = Result<T, Exception>;

/// `failure`: the delaborator's `throw (Exception.internal delabFailureId)`.
fn failure<T>() -> R<T> {
    Err(Exception::internal(
        crate::lean_globals::lean::pretty_printer::delaborator::basic::DELAB_FAILURE_ID
            .get()
            .clone(),
        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
    ))
}

/// `SPred.Notation.unpack t` at `DelabM` (Std's syntax rewriting).
fn unpack(m: &mut DelabM<'_>, t: TSyntax) -> R<TSyntax> {
    Ok(crate::tactic_do::do_::syntax::spred_unpack(m, t))
}

/// `SourceInfo.fromRef (← getRef)` of the quotations below.
fn ref_info(m: &mut DelabM<'_>) -> SourceInfo {
    let core_ctx = m.inner().inner().ctx().clone();
    slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false)
}

/// `NameMap Nat` (a `TreeMap` by `Name.quickCmp`).
type NameMapNat = TreeMap<Name, Nat>;

fn name_map_find(m: &NameMapNat, n: &Name) -> Option<Nat> {
    m.get(slean_rt::containers::name::quick_cmp, n).cloned()
}

fn name_map_insert(m: NameMapNat, n: Name, v: Nat) -> NameMapNat {
    m.insert(slean_rt::containers::name::quick_cmp, n, v)
}

/// `Name.appendAfter n suffix`: `n.modifyBase fun | .str p s => .mkStr p (s ++ suffix) | n => .mkStr n suffix`.
fn name_append_after(n: &Name, suffix: String) -> Name {
    use lean_types::init::prelude::{NameApi, NameView};
    crate::tactic::calls::modify_base(n, move |b| match b.view() {
        NameView::Str { pre, str } => Name::str(
            pre.clone(),
            LString::new(&format!("{}{}", str.as_str(), suffix)),
        ),
        _ => Name::str(b.clone(), LString::new(&suffix)),
    })
}

/// The accumulator of `delabHypotheses`: the indices of accessible and inaccessible names so far
/// and the hypothesis lines.
struct HypAcc {
    accessibles: NameMapNat,
    inaccessibles: NameMapNat,
    lines: Vec<TSyntax>,
}

/// `delabMGoal.delabHypotheses acc`: the hypotheses of the `SPred.and` tree at the current position
/// as `name : P` lines (right conjunct first), inaccessible names shown with `✝` and an index as
/// `intro` shows them.
fn delab_hypotheses(m: &mut DelabM<'_>, acc: HypAcc) -> R<HypAcc> {
    use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::HypApi;
    let hyps = get_expr(m);
    if parse_empty_hyp_q(&hyps).is_some() {
        return Ok(acc);
    }
    if let Some(hyp) = parse_hyp_q(&hyps) {
        let HypAcc {
            mut accessibles,
            mut inaccessibles,
            mut lines,
        } = acc;
        let name = slean_init::core_data::init::prelude::name_erase_macro_scopes(hyp.name());
        let has_scopes = slean_init::core_data::init::prelude::name_has_macro_scopes(hyp.name());
        // `mintro _ _` names the hypotheses `h✝` and `h✝₁`; `intro _ _` shows them as `h✝₁` and
        // `h✝`. The erased name is looked up in a separate map, starting from index 0 for `✝`.
        let m_idx = if has_scopes {
            Some(name_map_find(&inaccessibles, &name).unwrap_or_else(|| Nat::small(0)))
        } else {
            name_map_find(&accessibles, &name)
        };
        let (idx, name2) = match m_idx {
            Some(idx) => {
                let suffix = if idx == Nat::small(0) {
                    "✝".to_string()
                } else {
                    format!(
                        "✝{}",
                        slean_init::core_data::init::data::repr::nat_to_superscript_string(
                            idx.clone()
                        )
                        .as_str()
                    )
                };
                let n2 = name_append_after(&name, suffix);
                (idx.add(&Nat::small(1)), n2)
            }
            None => (Nat::small(0), name.clone()),
        };
        let ident = slean_init::core_data::init::meta::defs::mk_ident(name2);
        let p = with_mdata_expr(m, delab)?;
        let p = unpack(m, p)?;
        let info = ref_info(m);
        let stx = slean_init::core_data::init::prelude::syntax_node3(
            info.clone(),
            KIND_MGOAL_HYP.get().clone(),
            ident.raw().clone(),
            Syntax::atom(info, LString::new(":")),
            p.raw().clone(),
        );
        if has_scopes {
            inaccessibles = name_map_insert(inaccessibles, name, idx);
        } else {
            accessibles = name_map_insert(accessibles, name, idx);
        }
        lines.push(TSyntax::mk(stx));
        return Ok(HypAcc {
            accessibles,
            inaccessibles,
            lines,
        });
    }
    if parse_and_q(&hyps).is_some() {
        // `SPred.and σs lhs rhs`: first `rhs`, then `lhs`.
        let acc_rhs = with_app_arg(m, |m| delab_hypotheses(m, acc))?;
        with_app_fn(m, |m| with_app_arg(m, |m| delab_hypotheses(m, acc_rhs)))
    } else {
        failure()
    }
}

/// `delabMGoal` (`@[builtin_delab app.Std.Tactic.Do.MGoalEntails]`): `hyps ⊢ₛ target` for an
/// `MGoalEntails` application with at least three arguments.
pub fn delab_mgoal(m: &mut DelabM<'_>) -> R<TSyntax> {
    let e = get_expr(m);
    if crate::data::vocab::expr::get_app_num_args(&e) < Nat::small(3) {
        return failure();
    }
    let acc0 = HypAcc {
        accessibles: TreeMapExt::empty(),
        inaccessibles: TreeMapExt::empty(),
        lines: Vec::new(),
    };
    let acc = with_app_fn(m, |m| with_app_arg(m, |m| delab_hypotheses(m, acc0)))?;
    let t = with_app_arg(m, delab)?;
    let target = unpack(m, t)?;
    let info = ref_info(m);
    let hyps: Vec<Syntax> = acc.lines.iter().rev().map(|h| h.raw().clone()).collect();
    let hyps_node = Syntax::node(
        info.clone(),
        KIND_NULL.get().clone(),
        LArray::from_vec(hyps),
    );
    let stx = slean_init::core_data::init::prelude::syntax_node3(
        info.clone(),
        KIND_MGOAL_STX.get().clone(),
        hyps_node,
        Syntax::atom(info, LString::new("⊢ₛ")),
        target.raw().clone(),
    );
    Ok(TSyntax::mk(stx))
}

/// `delabHypMarker` (`@[builtin_delab app.Std.Tactic.Do.MGoalHypMarker]`): the marked
/// assertion, unpacked.
pub fn delab_hyp_marker(m: &mut DelabM<'_>) -> R<TSyntax> {
    let t = with_app_arg(m, delab)?;
    unpack(m, t)
}

pub mod exports {
    use super::*;

    #[lean_obj::builtin_delab(
        "app.Std.Tactic.Do.MGoalEntails",
        decl = "_private.Lean.Elab.Tactic.Do.ProofMode.Delab.0.Lean.Elab.Tactic.Do.ProofMode.delabMGoal",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Delab.lean:19"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.ProofMode.Delab.0.Lean.Elab.Tactic.Do.ProofMode.delabMGoal",
        boxed
    )]
    pub fn delab_mgoal(m: &mut DelabM<'_>) -> R<TSyntax> {
        crate::tactic_do::util::init();
        super::delab_mgoal(m)
    }

    #[lean_obj::builtin_delab(
        "app.Std.Tactic.Do.MGoalHypMarker",
        decl = "_private.Lean.Elab.Tactic.Do.ProofMode.Delab.0.Lean.Elab.Tactic.Do.ProofMode.delabHypMarker",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Delab.lean:71"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.ProofMode.Delab.0.Lean.Elab.Tactic.Do.ProofMode.delabHypMarker",
        boxed
    )]
    pub fn delab_hyp_marker(m: &mut DelabM<'_>) -> R<TSyntax> {
        crate::tactic_do::util::init();
        super::delab_hyp_marker(m)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.ProofMode.Delab.0.Lean.Elab.Tactic.Do.ProofMode.delabMGoal.delabHypotheses",
        boxed
    )]
    pub fn delab_hypotheses(
        m: &mut DelabM<'_>,
        acc: lean_types::Prod<lean_obj::Obj, lean_types::Prod<lean_obj::Obj, LArray<TSyntax>>>,
    ) -> R<lean_types::Prod<lean_obj::Obj, lean_types::Prod<lean_obj::Obj, LArray<TSyntax>>>> {
        use lean_types::ProdApi;
        crate::tactic_do::util::init();
        let acc = super::HypAcc {
            accessibles: NameMapNat::from_obj(acc.fst().clone()),
            inaccessibles: NameMapNat::from_obj(acc.snd().fst().clone()),
            lines: acc.snd().snd().iter().cloned().collect(),
        };
        let r = super::delab_hypotheses(m, acc)?;
        Ok(lean_types::Prod::new(
            r.accessibles.into_obj(),
            lean_types::Prod::new(r.inaccessibles.into_obj(), LArray::from_vec(r.lines)),
        ))
    }
}
