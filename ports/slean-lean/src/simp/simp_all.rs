//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/SimpAll.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: `simpAll`, the `simp_all` loop that
//! simplifies each propositional hypothesis with the others and the target. `SimpAll.M`'s state
//! never reaches Lean code, so it is a Rust struct here; `SimpAll.main`, `loop` and `initEntries`
//! stay compiled for any compiled caller.

#![forbid(unsafe_code)]

use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
use crate::core::rt::views::*;
use crate::m;
use crate::simp::runtime::*;
use crate::simp::types::R;
use lean_obj::LArray;
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, SimpTheorems};
use lean_types::lean::meta::tactic::simp::types::{
    Context as SimpContext, Diagnostics, Simprocs, Stats, UsedSimps,
};

crate::static_name! {
    C_SIMP_ALL = "Meta.Tactic.simp.all";
}

/// `SimpAll.Entry`.
#[derive(Clone)]
struct Entry {
    fvar_id: FVarId,
    user_name: Name,
    id: Origin,
    orig_type: Expr,
    ty: Expr,
    proof: Expr,
}

/// `SimpAll.State`.
struct State {
    modified: bool,
    mvar_id: MVarId,
    entries: Vec<Entry>,
    ctx: SimpContext,
    simprocs: LArray<Simprocs>,
    used_theorems: UsedSimps,
    diag: Diagnostics,
}

impl State {
    fn stats(&self) -> Stats {
        Stats::mk(self.used_theorems.clone(), self.diag.clone())
    }
    fn set_stats(&mut self, s: &Stats) {
        self.used_theorems = s.used_theorems().clone();
        self.diag = s.diag().clone();
    }
    fn simp_theorems(&self) -> LArray<SimpTheorems> {
        self.ctx.simp_theorems().clone()
    }
}

/// `initEntries`.
fn init_entries(m: &mut MetaM<'_>, s: &mut State) -> R<()> {
    let id = s.mvar_id.clone();
    let hs = m.with_mvar_context(&id, |m| crate::meta::tactic_util::exports::get_prop_hyps(m))?;
    let hs_non_deps =
        crate::meta::tactic_util::exports::get_nondep_prop_hyps(m, s.mvar_id.clone())?;
    let mut simp_thms = s.simp_theorems();
    for h in hs.iter() {
        let origin = Origin::fvar(h.clone());
        if crate::simp::simp_theorems::simp_theorems_array_is_erased(&simp_thms, &origin) {
            continue;
        }
        let local_decl = m.get_fvar_decl(h)?;
        let proof = crate::data::vocab::local_context::to_expr(local_decl.clone());
        let index_config = s.ctx.index_config().clone();
        simp_thms = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
            m,
            simp_thms,
            origin.clone(),
            proof.clone(),
            index_config,
        )?;
        s.ctx = s.ctx.clone().with_simp_theorems(simp_thms.clone());
        if hs_non_deps.iter().any(|x| x == h) {
            let ty = m.instantiate_mvars(local_decl_type(&local_decl));
            s.entries.push(Entry {
                fvar_id: h.clone(),
                user_name: local_decl_user_name(&local_decl),
                id: origin,
                orig_type: ty.clone(),
                ty,
                proof,
            });
        }
    }
    Ok(())
}

fn local_decl_type(d: &LocalDecl) -> Expr {
    use crate::meta::basic::LocalDeclExt as _;
    d.type_().clone()
}

fn local_decl_user_name(d: &LocalDecl) -> Name {
    use lean_types::lean::local_context::LocalDeclView;
    match d.view() {
        LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
            user_name.clone()
        }
        _ => unreachable!("LocalDecl: cdecl or ldecl"),
    }
}

/// `loop`.
fn simp_all_loop(m: &mut MetaM<'_>, s: &mut State) -> R<bool> {
    loop {
        s.modified = false;
        let simprocs = s.simprocs.clone();
        let entries = s.entries.clone();
        for (i, entry) in entries.iter().enumerate() {
            let ctx = s.ctx.clone();
            let without = crate::simp::simp_theorems::simp_theorems_array_erase_theorem(
                &s.simp_theorems(),
                &entry.id,
            );
            let ctx = ctx.with_simp_theorems(without);
            let stats = s.stats();
            let r = crate::simp::main::exports::meta_simp_step(
                m,
                s.mvar_id.clone(),
                entry.proof.clone(),
                entry.ty.clone(),
                ctx.clone(),
                simprocs.clone(),
                lean_types::Option::none(),
                true,
                &stats,
                true,
            )?;
            s.set_stats(r.snd());
            let Some(pair) = lean_types::OptionApi::get(r.fst()).cloned() else {
                return Ok(true);
            };
            let (proof_new, type_new) = (pair.fst().clone(), pair.snd().clone());
            if type_new != entry.ty {
                if is_tracing_enabled_for(m.inner(), C_SIMP_ALL.get()) {
                    let msg = m!(
                        "entry.id: ",
                        crate::simp::simp_theorems::pp_origin(&entry.id),
                        ", ",
                        entry.ty.clone(),
                        " => ",
                        type_new.clone()
                    );
                    add_trace(m, C_SIMP_ALL.get(), msg)?;
                }
                let mut thms_new = crate::simp::simp_theorems::simp_theorems_array_erase_theorem(
                    &s.simp_theorems(),
                    &Origin::fvar(entry.fvar_id.clone()),
                );
                let id_new = m.mk_fresh_id();
                let hint = crate::meta::app_builder::mk_expected_type_hint(
                    m,
                    proof_new.clone(),
                    type_new.clone(),
                )?;
                let origin_new = Origin::other(id_new);
                thms_new = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
                    m,
                    thms_new,
                    origin_new.clone(),
                    hint,
                    ctx.index_config().clone(),
                )?;
                s.modified = true;
                s.ctx = ctx.with_simp_theorems(thms_new);
                s.entries[i] = Entry {
                    ty: type_new,
                    proof: proof_new,
                    id: origin_new,
                    ..entry.clone()
                };
            }
        }
        let mvar_id = s.mvar_id.clone();
        let stats = s.stats();
        let r = crate::simp::main::exports::simp_target(
            m,
            mvar_id.clone(),
            s.ctx.clone(),
            simprocs,
            lean_types::Option::none(),
            true,
            stats,
        )?;
        s.set_stats(r.snd());
        let Some(mvar_id_new) = lean_types::OptionApi::get(r.fst()).cloned() else {
            return Ok(true);
        };
        if mvar_id != mvar_id_new {
            s.modified = true;
            s.mvar_id = mvar_id_new;
        }
        if !s.modified {
            return Ok(false);
        }
    }
}

/// `SimpAll.main`.
fn main(m: &mut MetaM<'_>, s: &mut State) -> R<Option<MVarId>> {
    init_entries(m, s)?;
    if simp_all_loop(m, s)? {
        return Ok(None);
    }
    let mvar_id = s.mvar_id.clone();
    let mut to_assert = Vec::new();
    let mut to_clear = Vec::new();
    let mut modified = false;
    for e in &s.entries {
        if crate::data::vocab::expr2::is_true(e.ty.clone()) {
            to_clear.push(e.fvar_id.clone());
        } else if modified || e.ty != e.orig_type {
            to_clear.push(e.fvar_id.clone());
            to_assert.push(lean_types::lean::meta::tactic::assert::Hypothesis::mk(
                e.user_name.clone(),
                e.ty.clone(),
                e.proof.clone(),
                lean_types::lean::expr::BinderInfo::Default,
                lean_types::lean::local_context::LocalDeclKind::Default,
            ));
            modified = true;
        }
    }
    let r = crate::meta::meta_tactic::assert::exports::assert_hypotheses(
        m,
        mvar_id,
        LArray::from_vec(to_assert),
    )?;
    let mvar_id = r.snd().clone();
    let r = crate::meta::meta_tactic::clear::exports::try_clear_many(
        m,
        mvar_id,
        &LArray::from_vec(to_clear),
    )?;
    Ok(Some(r))
}

/// `simpAll mvarId ctx simprocs stats`.
pub fn simp_all(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    ctx: SimpContext,
    simprocs: LArray<Simprocs>,
    stats: &Stats,
) -> R<(Option<MVarId>, Stats)> {
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        let fail_if_unchanged = {
            use lean_types::init::meta_types::SimpConfigApi as _;
            ctx.config().fail_if_unchanged()
        };
        let mut s = State {
            modified: false,
            mvar_id: mvar_id.clone(),
            entries: Vec::new(),
            ctx,
            simprocs,
            used_theorems: stats.used_theorems().clone(),
            diag: stats.diag().clone(),
        };
        let r = main(m, &mut s)?;
        if let Some(new) = &r {
            if fail_if_unchanged && mvar_id == *new {
                return crate::meta::imports::throw_error_meta(m, m!("simp_all made no progress"));
            }
        }
        Ok((r, s.stats()))
    })
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `Lean.Meta.simpAll`.
    #[lean_obj::lean_export("Lean.Meta.simpAll", boxed)]
    pub fn simp_all(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        stats: &Stats,
    ) -> R<lean_types::Prod<lean_types::Option<MVarId>, Stats>> {
        let (r, s) = super::simp_all(m, mvar_id, ctx, simprocs, stats)?;
        Ok(lean_types::Prod::new(lean_types::Option::from_option(r), s))
    }
}
