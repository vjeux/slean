//! `Lean.Meta.Tactic.Clear` (`Lean/Meta/Tactic/Clear.lean`): erasing a free variable from a goal.

use crate::calls;
use crate::meta::tactic::util::{check_not_assigned, get_tag, throw_tactic_ex};
use lean_obj::{LArray, LeanStatic};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi, MetavarKind};
use lean_types::prelude::*;
use slean_core::m;
use slean_meta::basic::{MetaM, MetaOps};
use slean_meta::imports::MetaResult;

static NAME_CLEAR: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_CLEAR.set(crate::names::simple("clear"));
}

fn is_fvar_of(e: &Expr, id: &FVarId) -> bool {
    matches!(e.view(), ExprView::Fvar { fvar_id } if fvar_id == id)
}

/// `mvarId.clear fvarId`: the goal without `fvarId`, which nothing else may depend on.
pub fn clear(m: &mut MetaM<'_>, mvar_id: &MVarId, fvar_id: &FVarId) -> MetaResult<MVarId> {
    let clear = NAME_CLEAR.get();
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, clear)?;
        let lctx = m.lctx().clone();
        let x = Expr::fvar(fvar_id.clone());
        if !calls::lctx_contains(&lctx, fvar_id) {
            let msg = m!("unknown variable '", x, "'");
            return throw_tactic_ex(m, clear, mvar_id, Some(&msg));
        }
        let tag = get_tag(m, mvar_id)?;
        // `lctx.forM fun localDecl => unless localDecl.fvarId == fvarId do if (← localDeclDependsOn
        // localDecl fvarId) then throwTacticEx ...`: this module's specialization, whose dependency scan
        // runs at `MetaM` directly.
        lctx_for_m_check_deps(
            m,
            fvar_id.clone(),
            mvar_id.clone(),
            lctx.clone(),
            &lean_obj::Nat::from_u64(0),
        )?;
        let mvar_decl = m.get_mvar_decl(mvar_id)?;
        if expr_depends_on_at_meta(m, mvar_decl.r#type().clone(), fvar_id.clone())? {
            let msg = m!("target depends on '", x, "'");
            return throw_tactic_ex(m, clear, mvar_id, Some(&msg));
        }
        let lctx = calls::lctx_erase(lctx, fvar_id);
        // The context's array itself when no instance is the free variable (`findFinIdx?` is `none`).
        let insts0 = m.local_instances().clone();
        let pos = insts0.iter().position(|i| is_fvar_of(i.fvar(), fvar_id));
        let insts = match pos {
            None => insts0,
            Some(idx) => {
                let mut v: Vec<LocalInstance> = insts0.iter().cloned().collect();
                v.remove(idx);
                LArray::from_vec(v)
            }
        };
        let g = calls::mk_fresh_expr_mvar_at(
            m,
            lctx,
            insts,
            mvar_decl.r#type().clone(),
            MetavarKind::SyntheticOpaque,
            tag,
        )?;
        calls::assign(m, mvar_id, g.clone());
        Ok(mvar_id_of(&g))
    })
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a fresh metavariable"),
    }
}

/// `mvarId.tryClear fvarId`: `clear`, or the goal unchanged when it fails (`<|>` in `MetaM`:
/// the state saved before is restored; interrupts and runtime errors pass).
pub fn try_clear(m: &mut MetaM<'_>, mvar_id: &MVarId, fvar_id: &FVarId) -> MetaResult<MVarId> {
    let s = m.save_state()?;
    lean_obj::except::try_catch(
        m,
        |m| clear(m, mvar_id, fvar_id),
        |m, _| {
            m.restore(&s)?;
            Ok(mvar_id.clone())
        },
    )
}

/// `mvarId.tryClearMany fvarIds`: from the last free variable to the first (they come in
/// context order).
pub fn try_clear_many(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_ids: &[FVarId],
) -> MetaResult<MVarId> {
    let mut g = mvar_id.clone();
    for id in fvar_ids.iter().rev() {
        g = try_clear(m, &g, id)?;
    }
    Ok(g)
}

/// `goal.tryClearMany' fvarIds`: sorted into context order first; the new goal and the free
/// variables actually cleared (last first, as `foldrM` pushes them).
pub fn try_clear_many_prime(
    m: &mut MetaM<'_>,
    goal: &MVarId,
    fvar_ids: &[FVarId],
) -> MetaResult<(MVarId, Vec<FVarId>)> {
    m.with_mvar_context(goal, |m| {
        let fvar_ids = calls::lctx_sort_fvars_by_context_order(m.lctx(), fvar_ids);
        let mut g = goal.clone();
        let mut cleared = Vec::with_capacity(fvar_ids.len());
        for h in fvar_ids.iter().rev() {
            let g2 = try_clear(m, &g, h)?;
            if g != g2 {
                cleared.push(h.clone());
            }
            g = g2;
        }
        Ok((g, cleared))
    })
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;
    use lean_obj::LArray;
    use lean_types::Prod;
    #[allow(unused_imports)]
    use lean_types::prelude::*;

    pub fn clear(m: &mut MetaM<'_>, mvar_id: MVarId, fvar_id: FVarId) -> MetaResult<MVarId> {
        crate::init_ports();
        super::clear(m, &mvar_id, &fvar_id)
    }

    pub fn try_clear(m: &mut MetaM<'_>, mvar_id: MVarId, fvar_id: FVarId) -> MetaResult<MVarId> {
        crate::init_ports();
        super::try_clear(m, &mvar_id, &fvar_id)
    }

    pub fn try_clear_many(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_ids: &LArray<FVarId>,
    ) -> MetaResult<MVarId> {
        crate::init_ports();
        let ids: Vec<FVarId> = fvar_ids.iter().cloned().collect();
        super::try_clear_many(m, &mvar_id, &ids)
    }

    pub fn try_clear_many_prime(
        m: &mut MetaM<'_>,
        goal: MVarId,
        fvar_ids: LArray<FVarId>,
    ) -> MetaResult<Prod<MVarId, LArray<FVarId>>> {
        crate::init_ports();
        let ids: Vec<FVarId> = fvar_ids.iter().cloned().collect();
        let (g, rest) = super::try_clear_many_prime(m, &goal, &ids)?;
        Ok(Prod::new(g, LArray::from_vec(rest)))
    }
}

lean_obj::import! {
    // `LocalContext.forM` specialized in `MVarId.clear` (this module's): the forward-dependency
    // check over the local context from index `start`, throwing `clear`'s tactic error.
    fn lctx_for_m_check_deps(m: &mut MetaM<'_>, fvar_id: FVarId, mvar_id: MVarId, lctx: lean_types::lean::local_context::LocalContext, start: &lean_obj::Nat) -> MetaResult<lean_obj::Obj> = "l_Lean_LocalContext_forM___at___00Lean_MVarId_clear_spec__1"(fvar_id, mvar_id, lctx, start, m..4);
    // `exprDependsOn` specialized at `MetaM` in `MVarId.clear` (this module's).
    fn expr_depends_on_at_meta(m: &mut MetaM<'_>, e: Expr, fvar_id: FVarId) -> MetaResult<bool> = "l_Lean_exprDependsOn___at___00Lean_MVarId_clear_spec__3"(e, fvar_id, m..4);
}
