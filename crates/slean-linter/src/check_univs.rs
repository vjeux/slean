//! Port of Lean v4.36.0's `src/Lean/Linter/CheckUnivs.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: the `checkUnivs` linter, which every command runs (under the compiled
//! `withSetOptionIn`): universe parameters of a new declaration that only occur together in
//! `max`. `univParamsGrouped`, `badParams` and the linter's body (`checkUnivsLinter._lam_0`).

#![forbid(unsafe_code)]

use lean_containers::hash_map::raw;
use lean_containers::key::Key;
use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `getLinterOptions` at `CommandElabM`, as compiled `checkUnivsLinter` specializes it.
    fn get_linter_options(m: &mut CommandM<'_>) -> Result<LinterOptions, Exception> =
        "l_Lean_Linter_getLinterOptions___at___00Lean_Linter_CheckUnivs_checkUnivsLinter_spec__0"(m..2);
    /// `getInfoTrees` at `CommandElabM`, as compiled `checkUnivsLinter` specializes it.
    fn get_info_trees(m: &mut CommandM<'_>) -> Result<PersistentArray<InfoTree>, Exception> =
        "l_Lean_Elab_getInfoTrees___at___00Lean_Linter_CheckUnivs_checkUnivsLinter_spec__8"(m..2);
    /// `logLintIf` at `CommandElabM`, as compiled `checkUnivsLinter` specializes it.
    fn log_lint_if(m: &mut CommandM<'_>, opt: Obj, stx: lean_types::init::prelude::Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_Linter_logLintIf___at___00Lean_Linter_CheckUnivs_checkUnivsLinter_spec__2"(opt, stx, msg, m..2);
    /// `getNewDecls t`.
    fn get_new_decls(t: InfoTree) -> lean_types::List<Name> = "l_Lean_Linter_getNewDecls";
}

lean_obj::global! {
    /// `linter.checkUnivs : Lean.Option Bool`.
    pub static LINTER_CHECK_UNIVS: Obj = "l_Lean_Linter_linter_checkUnivs";
}

/// `lean_uint64_mix_hash` (lean.h), Lean's `mixHash`.
fn mix_hash(mut h: u64, mut k: u64) -> u64 {
    let m: u64 = 0xc6a4a7935bd1e995;
    let r = 47;
    k = k.wrapping_mul(m);
    k ^= k >> r;
    k ^= m;
    h ^= k;
    h = h.wrapping_mul(m);
    h
}

/// The keys of a `Std.HashSet (Array Name)`: `instHashableArray` (`mixHash` from 7 over the
/// elements' hashes) and `instBEqArray`.
struct NameArrays;

impl lean_containers::key::KeyOps for NameArrays {
    fn hash(&self, k: &Obj) -> u64 {
        LArray::<Name>::from_obj(k.clone())
            .iter()
            .fold(7, |h, n| mix_hash(h, n.key_hash()))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        let (a, b) = (
            LArray::<Name>::from_obj(a.clone()),
            LArray::<Name>::from_obj(b.clone()),
        );
        a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.key_eq(y))
    }
}

/// `s.insert a` on a `Std.HashSet (Array Name)` (`insertIfNew`).
fn set_insert(s: Obj, a: Vec<Name>) -> Obj {
    raw::insert(
        &NameArrays,
        s,
        LArray::from_vec(a).into_obj(),
        Obj::boxed(0),
        false,
    )
}

/// `s.toArray`.
fn set_to_array(s: &Obj) -> Vec<Vec<Name>> {
    raw::fold(s, Vec::new(), |mut v, k, _| {
        v.push(
            LArray::<Name>::from_obj(k.clone())
                .iter()
                .cloned()
                .collect(),
        );
        v
    })
}

/// `(CollectLevelParams.visitLevel u {}).params`.
fn level_params(u: lean_types::lean::level::Level) -> Vec<Name> {
    use lean_types::lean::util::collect_level_params::{State, StateApi as _};
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    // `{}`: empty sets (`emptyWithCapacity 8`) and no parameters.
    let empty = State::mk(
        HashSet::from_obj(raw::empty(8)),
        HashSet::from_obj(raw::empty(8)),
        LArray::new(),
    );
    let st = lean_calls::lean::util::collect_level_params::visit_level(u, empty);
    st.params().iter().cloned().collect()
}

/// `univParamsGrouped e selfNames` (private): for each level of `e` (a sort, or a universe
/// argument of a constant other than `selfNames` and their `.proof_*`), the parameters it
/// mentions, in the set `Expr.forEach` builds (preorder, first occurrences).
pub fn univ_params_grouped(
    e: &Expr,
    self_names: &std::collections::HashSet<Name>,
    init: Obj,
) -> Obj {
    fn go(
        e: &Expr,
        self_names: &std::collections::HashSet<Name>,
        seen: &mut std::collections::HashSet<usize>,
        s: &mut Obj,
    ) {
        // A shared or repeated subexpression only re-inserts the elements already present.
        if !seen.insert(e.obj().addr()) {
            return;
        }
        match e.view() {
            ExprView::Sort { u } => {
                let t = std::mem::replace(s, Obj::boxed(0));
                *s = set_insert(t, level_params(u.clone()));
            }
            ExprView::Const { decl_name: n, us } => {
                if self_names.contains(n) {
                    return;
                }
                if let NameView::Str { pre, str } = n.view() {
                    if self_names.contains(pre) && str.as_str().starts_with("proof_") {
                        return;
                    }
                }
                for u in us.iter() {
                    let t = std::mem::replace(s, Obj::boxed(0));
                    *s = set_insert(t, level_params(u.clone()));
                }
            }
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                go(binder_type, self_names, seen, s);
                go(body, self_names, seen, s);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                go(r#type, self_names, seen, s);
                go(value, self_names, seen, s);
                go(body, self_names, seen, s);
            }
            ExprView::App { r#fn, arg } => {
                go(r#fn, self_names, seen, s);
                go(arg, self_names, seen, s);
            }
            ExprView::Mdata { expr, .. } => go(expr, self_names, seen, s),
            ExprView::Proj { r#struct, .. } => go(r#struct, self_names, seen, s),
            _ => {}
        }
    }
    let mut s = init;
    go(e, self_names, &mut std::collections::HashSet::new(), &mut s);
    s
}

/// `badParams l` (private): the parameters that never occur alone, nor only with parameters
/// that do (recursively), in order of first occurrence.
pub fn bad_params(l: Vec<Vec<Name>>) -> Vec<Name> {
    let good: Vec<Name> = l
        .iter()
        .filter_map(|a| {
            if a.len() == 1 {
                Some(a[0].clone())
            } else {
                None
            }
        })
        .collect();
    if good.is_empty() {
        let mut acc: Vec<Name> = Vec::new();
        for x in l.into_iter().flatten() {
            if !acc.contains(&x) {
                acc.push(x);
            }
        }
        acc
    } else {
        bad_params(
            l.into_iter()
                .map(|a| a.into_iter().filter(|x| !good.contains(x)).collect())
                .collect(),
        )
    }
}

fn s(text: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(text))
}

/// `checkUnivsLinter.run`: every new declaration of the command (and an inductive's
/// constructors) checked for universe parameters that only occur together.
pub fn run(m: &mut CommandM<'_>) -> R<()> {
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi as _};
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    let lo = get_linter_options(m)?;
    if !crate::init::get_linter_value(&name(&["linter", "checkUnivs"]), true, &lo) {
        return Ok(());
    }
    let has_errors = m.with_state(|st| lean_calls::lean::message::has_errors(st.messages()));
    if has_errors {
        return Ok(());
    }
    let env = m.with_state(|st| st.env().clone());
    let mut seen: std::collections::HashSet<Name> = std::collections::HashSet::new();
    let trees = get_info_trees(m)?;
    let trees: Vec<InfoTree> = trees.foldl(Vec::new(), |mut v, t| {
        v.push(t.clone());
        v
    });
    for t in trees {
        let decls: Vec<Name> = get_new_decls(t).iter().cloned().collect();
        for decl_name in &decls {
            if !seen.insert(decl_name.clone()) {
                continue;
            }
            let found = lean_calls::lean::environment::environment_find_q_(
                env.clone(),
                decl_name.clone(),
                false,
            );
            let Some(info) = found.get().cloned() else {
                continue;
            };
            let mut self_names: std::collections::HashSet<Name> = decls.iter().cloned().collect();
            if let ConstantInfoView::InductInfo { val } = info.view() {
                self_names.extend(val.all().iter().cloned());
            }
            let ty = lean_calls::lean::declaration::r_type(&info);
            let mut grouped = univ_params_grouped(&ty, &self_names, raw::empty(8));
            if let ConstantInfoView::InductInfo { val } = info.view() {
                for ctor in val.ctors().iter() {
                    let found = lean_calls::lean::environment::environment_find_q_(
                        env.clone(),
                        ctor.clone(),
                        false,
                    );
                    if let Some(cv) = found.get() {
                        let cty = lean_calls::lean::declaration::r_type(cv);
                        let g = univ_params_grouped(&cty, &self_names, raw::empty(8));
                        for a in set_to_array(&g) {
                            grouped = set_insert(grouped, a);
                        }
                    }
                }
            }
            let bad = bad_params(set_to_array(&grouped));
            if bad.is_empty() {
                continue;
            }
            let parts: Vec<MessageData> = bad
                .iter()
                .map(|u| {
                    [
                        s("`"),
                        lean_calls::lean::message::of_name(u.clone()),
                        s("`"),
                    ]
                    .into_iter()
                    .reduce(MessageData::compose)
                    .unwrap()
                })
                .collect();
            let univs =
                lean_calls::lean::message::join_sep(lean_types::List::from_vec(parts), s(", "));
            let msg = [
                s("`"),
                lean_calls::lean::message::of_const_name(decl_name.clone(), false),
                s("`: universes "),
                univs,
                s(" only occur together. This usually means there is a `max` expression in the type where none of these universes appear on their own."),
            ]
            .into_iter()
            .reduce(MessageData::compose)
            .unwrap();
            let r#ref = m.ctx().r#ref().clone();
            log_lint_if(m, LINTER_CHECK_UNIVS.get().clone(), r#ref, msg)?;
        }
    }
    Ok(())
}

/// Port entries of the `checkUnivs` linter.
pub mod entries {
    use super::*;

    /// `checkUnivsLinter._lam_0` (`run`'s body under `withSetOptionIn`; its syntax argument is
    /// unused).
    pub fn lam_0(m: &mut CommandM<'_>, _stx: &Obj) -> Result<Obj, Exception> {
        run(m)?;
        Ok(Obj::boxed(0))
    }
}
