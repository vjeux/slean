//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/MarkAccessible.lean` (Copyright Lean FRO,
//! LLC, Apache 2.0): the `__grind_mark` user names of grind's preprocessing (`clean := false`).
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`;
//! entries from export!.

use crate::grind::handles::Res;
use crate::meta::basic::MetaOps;
use lean_obj::{LString, Nat};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::expr::{ExprView, MVarId};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

/// `grindMark` (private).
const GRIND_MARK: &str = "__grind_mark";

/// `getOriginalName? name`: `p` for the marked name `p.__grind_mark`.
#[lean_obj::lean_export("Lean.Meta.Grind.getOriginalName?", boxed)]
pub fn get_original_name_q(name: &Name) -> LOption<Name> {
    match name.view() {
        NameView::Str { pre, str } if str.as_str() == GRIND_MARK => LOption::some(pre.clone()),
        _ => LOption::none(),
    }
}

/// `markGrindName userName`.
#[lean_obj::lean_export("Lean.Meta.Grind.markGrindName")]
pub fn mark_grind_name(user_name: Name) -> Name {
    Name::str(user_name, LString::new(GRIND_MARK))
}

/// `mvarId.markAccessible`: a new goal whose accessible hypotheses' names are marked.
#[lean_obj::lean_export("Lean.MVarId.markAccessible", boxed)]
pub fn mvar_id_mark_accessible(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        let decl = m.get_mvar_decl(&mvar_id)?;
        let mut lctx = decl.lctx().clone();
        let n = crate::data::vocab::local_context::num_indices(lctx.clone())
            .to_small()
            .unwrap_or(0);
        for i in 0..n {
            let j = Nat::small(n - i - 1);
            let Some(local_decl) = crate::data::vocab::local_context::get_at_q(&lctx, &j)
                .get()
                .cloned()
            else {
                continue;
            };
            if crate::data::vocab::local_context::is_implementation_detail(&local_decl) {
                continue;
            }
            let user_name = crate::data::vocab::local_context::user_name(&local_decl);
            if slean_init::core_data::init::prelude::name_has_macro_scopes(&user_name) {
                continue;
            }
            lctx = crate::data::vocab::local_context::lctx_set_user_name(
                lctx,
                crate::data::vocab::local_context::fvar_id(&local_decl),
                mark_grind_name(user_name),
            );
        }
        // `MetavarKind.syntheticOpaque` is constructor 2.
        let mvar_new = crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
            m,
            lctx,
            decl.local_instances().clone(),
            decl.r#type().clone(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(2),
            decl.user_name().clone(),
            Nat::small(0),
        )?;
        let id = mvar_id.clone();
        let assigned = mvar_new.clone();
        m.modify_mctx(|mctx| crate::data::vocab::metavar_context::assign_exp(mctx, id, assigned));
        let ExprView::Mvar { mvar_id: new_id } = mvar_new.view() else {
            unreachable!("mkFreshExprMVarAt returns a metavariable");
        };
        Ok(new_id.clone())
    })
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.MarkAccessible.0.Lean.Meta.Grind.grindMark", module = "Lean.Meta.Tactic.Grind.MarkAccessible")] pub c_l_private_lean_meta_tactic_grind_markaccessible_0_lean_meta_grind_grindmark "_private.Lean.Meta.Tactic.Grind.MarkAccessible.0.Lean.Meta.Grind.grindMark" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_markaccessible_0_lean_meta_grind_grindmark_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_markaccessible_0_lean_meta_grind_grindmark_closed_0 "_private.Lean.Meta.Tactic.Grind.MarkAccessible.0.Lean.Meta.Grind.grindMark._closed_0" = {
        let x_1 = s("__grind_mark");
        x_1
    } }
}
