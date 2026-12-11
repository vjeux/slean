//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/NormSym.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0), in part: the `Sym.simp` normalizer's theorem set derived from
//! the legacy `[grind norm]`/`[grind unfold]` set (`addNormSymTheorem`, `mkNormSymTheorems`).
//! `normSym` is in `simp.rs`; `mkNormSymMethods`/`mkNormSymDSimpMethods` (closure chains) stay
//! Lean's.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::handles::Res;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::ExprView;
use lean_types::lean::meta::sym::simp::theorems::Theorems;
use lean_types::lean::meta::tactic::simp::simp_theorems::{SimpTheorem, SimpTheoremApi};
use lean_types::monad::MetaM;
use slean_core::m;
use slean_sym::name;

name! {
    CLS_NORM_SYM = "grind.norm.sym",
    NAT_NOT_LE_EQ = "Nat.not_le_eq",
    INT_NOT_LE_EQ = "Int.not_le_eq",
}

/// `try x catch ex => h ex` in `MetaM`: interrupts and runtime exceptions are rethrown.
fn try_catch<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> Res<T>,
    h: impl FnOnce(&mut MetaM<'_>, lean_types::lean::exception::Exception) -> Res<T>,
) -> Res<T> {
    match x(m) {
        Ok(v) => Ok(v),
        Err(ex) => {
            if lean_calls::lean::exception::is_interrupt(&ex)
                || lean_calls::lean::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                h(m, ex)
            }
        }
    }
}

/// `({} : Sym.Simp.Theorems)`.
fn empty_theorems() -> Theorems {
    use lean_containers::PersistentHashMapExt;
    use lean_types::lean::meta::sym::simp::theorems::TheoremsApi;
    let empty = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            lean_types::lean::meta::sym::expr_ptr::ExprPtr,
            Obj,
        >::empty()
        .into_obj()
    };
    Theorems::mk(Value::from_obj(empty()), Value::from_obj(empty()))
}

/// `addNormSymTheorem thms thm` (private): the global declaration's `Sym.simp` theorem added, or
/// `thms` with a trace (not a global declaration, or not a `Sym.simp` theorem).
fn add_norm_sym_theorem(m: &mut MetaM<'_>, thms: Theorems, thm: &SimpTheorem) -> Res<Theorems> {
    let ExprView::Const { decl_name, .. } = thm.proof().view() else {
        let key = lean_calls::lean::meta::tactic::simp::simp_theorems::key(thm.origin());
        slean_core::rt::trace::trace(m, CLS_NORM_SYM.get(), || {
            m!(
                "skipping `",
                lean_calls::lean::message::of_name(key),
                "`, not a global declaration"
            )
        })?;
        return Ok(thms);
    };
    let decl_name = decl_name.clone();
    let thms0 = thms.clone();
    try_catch(
        m,
        |m| {
            let t = slean_sym::simp::theorems::mk_theorem_from_decl(m, &decl_name)?;
            Ok(slean_sym::simp::theorems::theorems_insert(thms, t))
        },
        |m, ex| {
            let msg = lean_calls::lean::exception::to_message_data(ex.clone());
            slean_core::rt::trace::trace(m, CLS_NORM_SYM.get(), || {
                m!(
                    "skipping `",
                    lean_calls::lean::message::of_const_name(decl_name.clone(), false),
                    "`: ",
                    msg
                )
            })?;
            Ok(thms0)
        },
    )
}

/// `addNormSymTheorem`'s C entry signature.
pub fn entry_add_norm_sym_theorem(
    m: &mut MetaM<'_>,
    thms: Theorems,
    thm: SimpTheorem,
) -> Res<Theorems> {
    add_norm_sym_theorem(m, thms, &thm)
}

/// `mkNormSymTheorems`: `[grind norm ↓]` as `pre` (with `Nat.not_le_eq`/`Int.not_le_eq`), the
/// `[grind norm]` theorems and the equational theorems of the `[grind unfold]` declarations (not
/// reducible ones) as `post`, and the `rfl` ones with the unfolded declarations for `Sym.dsimp`.
pub fn mk_norm_sym_theorems(
    m: &mut MetaM<'_>,
) -> Res<lean_types::lean::meta::tactic::grind::norm_sym::NormSymTheorems> {
    use lean_types::lean::meta::sym::d_simp::rewrite::{Decls, DeclsApi};
    use lean_types::lean::meta::tactic::grind::norm_sym::{NormSymTheorems, NormSymTheoremsApi};
    let simp_thms = crate::simp_util::get_norm_theorems(m)?;
    let v = simp_thms.view();
    let pre_values = slean_meta::discr_tree_util::values(
        lean_types::lean::meta::discr_tree::types::DiscrTree::<Obj>::cast_ref(v.pre.obj()),
    );
    let post_values = slean_meta::discr_tree_util::values(
        lean_types::lean::meta::discr_tree::types::DiscrTree::<Obj>::cast_ref(v.post.obj()),
    );
    // `toUnfold.toList`: the persistent set's fold order, reversed (each element consed in front).
    let mut to_unfold: Vec<Name> =
        lean_containers::phash_map::raw::foldl(v.to_unfold, Vec::new(), |mut acc, k, _| {
            acc.push(Name::cast_ref(k).clone());
            acc
        });
    to_unfold.reverse();
    let mut pre = empty_theorems();
    let mut post = empty_theorems();
    for thm in pre_values.iter() {
        pre = add_norm_sym_theorem(m, pre, SimpTheorem::cast_ref(thm))?;
    }
    for decl_name in [NAT_NOT_LE_EQ.get(), INT_NOT_LE_EQ.get()] {
        let t = slean_sym::simp::theorems::mk_theorem_from_decl(m, decl_name)?;
        pre = slean_sym::simp::theorems::theorems_insert(pre, t);
    }
    let mut dsimp = Decls::mk(
        lean_calls::lean::meta::sym::simp::theorems::INST_INHABITED_THEOREMS_DEFAULT
            .get()
            .clone(),
        lean_containers::TreeSetExt::empty(),
    );
    for thm in post_values.iter() {
        let thm = SimpTheorem::cast_ref(thm);
        post = add_norm_sym_theorem(m, post, thm)?;
        if thm.rfl() {
            if let ExprView::Const { decl_name, .. } = thm.proof().view() {
                dsimp = slean_sym::d_simp::rewrite::decls_add(m, dsimp, decl_name)?;
            }
        }
    }
    for decl_name in to_unfold {
        let env = slean_core::rt::core_m::CoreOps::env(m.inner_mut()).clone();
        if lean_calls::lean::reducibility_attrs::get_reducibility_status_core(
            env,
            decl_name.clone(),
        ) == 0
        {
            continue;
        }
        let (post0, dsimp0) = (post.clone(), dsimp.clone());
        let r = try_catch(
            m,
            |m| {
                let thms = slean_sym::simp::theorems::mk_theorems_from_decl(m, &decl_name)?;
                let mut post = post0;
                for t in thms.iter() {
                    post = slean_sym::simp::theorems::theorems_insert(post, t.clone());
                }
                let dsimp = slean_sym::d_simp::rewrite::decls_add(m, dsimp0, &decl_name)?;
                Ok(Some((post, dsimp)))
            },
            |m, ex| {
                let msg = lean_calls::lean::exception::to_message_data(ex.clone());
                slean_core::rt::trace::trace(m, CLS_NORM_SYM.get(), || {
                    m!(
                        "skipping unfold `",
                        lean_calls::lean::message::of_const_name(decl_name.clone(), false),
                        "`: ",
                        msg
                    )
                })?;
                Ok(None)
            },
        )?;
        if let Some((p, d)) = r {
            post = p;
            dsimp = d;
        }
    }
    Ok(NormSymTheorems::mk(pre, post, dsimp))
}
