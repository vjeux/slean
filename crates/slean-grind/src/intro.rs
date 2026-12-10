//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Intro.lean`, part one: `isAlreadyNorm?`,
//! `preprocessHypothesis`, `mkBaseName`, `mkCleanName` and `intro1`. `introNext`, the
//! hypothesis assertion and the `intro`/`assert` actions stay Lean's (and call these).
//!
//! Safe code over the `GoalM` handle, lean-types views and lean-containers; entries from export!.

use crate::handles::{Res, config, meta, throw_error};
use lean_containers::phash_map::PersistentHashMapExt;
use lean_containers::phash_set::PersistentHashSetExt;
use lean_obj::{Nat, Value};
use lean_types::init::grind::config::ConfigApi;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::meta::tactic::grind::types::{
    CleanState, CleanStateApi, GoalApi, GoalStateApi,
};
use lean_types::lean::meta::tactic::simp::types::{
    Result as SimpResult, ResultApi as SimpResultApi,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_core::m;
use slean_sym::name;

name! {
    ALREADY_NORM = "Lean.Grind.alreadyNorm",
    H = "h",
    X = "x",
    A = "a",
}

/// `isAlreadyNorm? e` (private): `c` for `Lean.Grind.alreadyNorm c`.
fn is_already_norm_q(e: &Expr) -> Option<Expr> {
    slean_meta::expr_match::safe::app_args(e, ALREADY_NORM.get(), 1).map(|a| a[0].clone())
}

/// `preprocessHypothesis e`.
pub fn preprocess_hypothesis(g: &mut GoalM<'_>, e: Expr) -> Res<SimpResult> {
    if crate::cases_match::is_match_cond_candidate(&e) {
        crate::simp::preprocess_impl(g, crate::util::mark_as_pre_match_cond(e))
    } else if let Some(c) = is_already_norm_q(&e) {
        let s = crate::handles::sym(g);
        let c = slean_sym::canon::sym_canon(s, c)?;
        let c = slean_sym::sym_m::share_common(s, c)?;
        Ok(SimpResult::mk(c, lean_types::Option::none(), true))
    } else {
        crate::simp::preprocess_impl(g, e)
    }
}

/// `String.Slice.isNat s`: digits with single `_` separators between them.
fn is_nat(s: &str) -> bool {
    let mut last_was_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_was_digit {
                return false;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return false;
        }
    }
    last_was_digit
}

fn is_prop(g: &mut GoalM<'_>, ty: &Expr) -> Res<bool> {
    lean_calls::lean::meta::infer_type::is_prop(meta(g), ty.clone())
}

/// `mkBaseName name type` (private): `name` without an `_<n>` suffix, or `h`/`x`.
fn mk_base_name(m: &mut lean_types::monad::MetaM<'_>, name: &Name, ty: &Expr) -> Res<Name> {
    if let NameView::Str { str, .. } = name.view() {
        let s = str.as_str();
        match s.find('_') {
            None => return Ok(Name::str(Name::anonymous(), lean_obj::LString::new(s))),
            Some(pos) => {
                let suffix = &s[pos + 1..];
                if !is_nat(suffix) {
                    return Ok(Name::str(Name::anonymous(), lean_obj::LString::new(s)));
                }
                let prefix = &s[..pos];
                if !prefix.is_empty() {
                    return Ok(Name::str(Name::anonymous(), lean_obj::LString::new(prefix)));
                }
            }
        }
    }
    let p = lean_calls::lean::meta::infer_type::is_prop(m, ty.clone())?;
    Ok(if p { H.get().clone() } else { X.get().clone() })
}

fn clean_used(g: &GoalM<'_>) -> PersistentHashSet<Name> {
    PersistentHashSet::<Name>::from_obj(g.with_state(|s| s.to_goal_state().clean().used().clone()))
}

fn update_clean(g: &mut GoalM<'_>, f: impl FnOnce(CleanState) -> CleanState) {
    g.state().update(|goal| {
        let gs = goal.to_goal_state().clone();
        let c = gs.clean().clone();
        goal.with_to_goal_state(gs.with_clean(f(c)))
    });
}

/// `mkCleanName name type` (private).
fn mk_clean_name(g: &mut GoalM<'_>, name: Name, ty: &Expr) -> Res<Name> {
    if config(g).clean() {
        let mut name = name;
        if lean_calls::init::prelude::has_macro_scopes(&name) {
            name = lean_calls::init::prelude::erase_macro_scopes(&name);
            if (&name == X.get() || &name == A.get()) && is_prop(g, ty)? {
                name = H.get().clone();
            }
        }
        if clean_used(g).contains(&name) {
            let base = mk_base_name(meta(g), &name, ty)?;
            let next = g.with_state(|s| s.to_goal_state().clean().next().clone());
            let next = PersistentHashMap::<Name, Nat>::cast_ref(&next).clone();
            let mut i = next.find(&base).cloned().unwrap_or_else(|| Nat::small(1));
            loop {
                name = lean_calls::init::meta::defs::append_index_after(base.clone(), i.clone());
                i = i.add(&Nat::small(1));
                if !clean_used(g).contains(&name) {
                    break;
                }
            }
            let (b, i) = (base, i);
            update_clean(g, move |c| {
                let next = PersistentHashMap::<Name, Nat>::from_obj(c.next().clone());
                let c = c.with_next(lean_obj::Obj::boxed(0));
                c.with_next(next.insert(b, i).into_obj())
            });
        }
        let n = name.clone();
        update_clean(g, move |c| {
            let used = PersistentHashSet::<Name>::from_obj(c.used().clone());
            let c = c.with_used(lean_obj::Obj::boxed(0));
            c.with_used(used.insert(n).into_obj())
        });
        Ok(name)
    } else if let Some(original) = crate::mark_accessible::get_original_name_q(&name).get() {
        Ok(original.clone())
    } else if lean_calls::init::prelude::has_macro_scopes(&name) {
        let name2 = lean_calls::init::prelude::erase_macro_scopes(&name);
        if (&name2 == X.get() || &name2 == A.get()) && is_prop(g, ty)? {
            return lean_calls::lean::core_m::mk_fresh_user_name(
                crate::handles::core(g),
                H.get().clone(),
            );
        }
        Ok(name)
    } else {
        lean_calls::lean::core_m::mk_fresh_user_name(crate::handles::core(g), name)
    }
}

/// `intro1` (private): introduces the target's binder under a clean name.
fn intro1(g: &mut GoalM<'_>) -> Res<FVarId> {
    let mvar_id = g.with_state(|s| s.mvar_id().clone());
    let target = lean_calls::lean::meta::tactic::util::get_type(meta(g), mvar_id.clone())?;
    let (name, ty) = match target.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            ..
        } => (binder_name.clone(), binder_type.clone()),
        ExprView::LetE {
            decl_name, r#type, ..
        } => (decl_name.clone(), r#type.clone()),
        _ => return throw_error(g, m!("`grind` internal error, binder expected")),
    };
    let name = mk_clean_name(g, name, &ty)?;
    let mvar_id = g.with_state(|s| s.mvar_id().clone());
    let r = lean_calls::lean::meta::tactic::intro::intro(meta(g), mvar_id, name)?;
    let (fvar_id, mvar_id) = (r.fst().clone(), r.snd().clone());
    g.state().update(move |s| s.with_mvar_id(mvar_id));
    Ok(fvar_id)
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `mkBaseName`'s C entry signature.
pub fn entry_mk_base_name(m: &mut lean_types::monad::MetaM<'_>, name: Name, ty: Expr) -> Res<Name> {
    mk_base_name(m, &name, &ty)
}

/// `mkCleanName`'s C entry signature.
pub fn entry_mk_clean_name(g: &mut GoalM<'_>, name: Name, ty: Expr) -> Res<Name> {
    mk_clean_name(g, name, &ty)
}

/// `intro1`'s C entry signature.
pub fn entry_intro1(g: &mut GoalM<'_>) -> Res<FVarId> {
    intro1(g)
}

/// `isAlreadyNorm?`'s C entry signature.
pub fn entry_is_already_norm_q(e: Expr) -> lean_types::Option<Expr> {
    lean_types::Option::from_option(is_already_norm_q(&e))
}
