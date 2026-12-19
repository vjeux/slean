//! `Lean.Meta.Tactic.FunIndCollect` (`Lean/Meta/Tactic/FunIndCollect.lean`): the calls of a
//! function in a goal (and its context) that functional induction could be applied to.
//!
//! Not ported (the compiled originals run): `SeenCalls.push`/`uniques` on Lean's `SeenCalls`
//! (used by `try?`'s collector); `collect` keeps its own Rust copy of that state.

use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use lean_obj::{LArray, Obj, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::local_context::{LocalDeclKind, LocalDeclView};
use lean_types::lean::meta::tactic::fun_ind_info::{FunIndInfo, FunIndInfoApi};
use lean_types::monad::MetaM;
use std::collections::HashMap;

/// `SeenCalls`: the calls in order, and the relevant arguments of each (the function is fixed).
#[derive(Default)]
struct SeenCalls {
    calls: Vec<Expr>,
    seen: Vec<Vec<Expr>>,
}

/// `FunIndParamKind`: `dropped` (0), `param` (1), `target` (2).
fn param_kinds(info: &FunIndInfo) -> Vec<u8> {
    use lean_types::BoxedApi;
    info.params().iter().map(|k| k.get() as u8).collect()
}

impl SeenCalls {
    /// `SeenCalls.push e funIndInfo args`.
    fn push(&mut self, e: &Expr, kinds: &[u8], args: &[Expr]) {
        if kinds.len() != args.len() {
            return;
        }
        let mut keys = Vec::new();
        for (arg, kind) in args.iter().zip(kinds) {
            if *kind == 2 && !matches!(arg.view(), ExprView::Fvar { .. }) {
                return;
            }
            if *kind != 0 {
                keys.push(arg.clone());
            }
        }
        let known = self.seen.iter().any(|k| {
            k.len() == keys.len() && k.iter().zip(&keys).all(|(a, b)| calls::expr_eqv(a, b))
        });
        if known {
            return;
        }
        self.calls.push(e.clone());
        self.seen.push(keys);
    }
}

struct Collector<'a> {
    needle: &'a FunIndInfo,
    kinds: Vec<u8>,
    /// `Cache := PtrSet Expr`: the visited expressions by address, each kept alive (as Lean's
    /// `PtrSet` holds them) until the walk ends. Each local declaration's instantiated value is a
    /// fresh term freed after its visit; with bare addresses a later declaration's term could reuse
    /// one and be skipped as visited, which lost every call in it (spec 001 FR1, corpus:
    /// verse-lab/veil's `fun_cases tryExploreNeighbor`; tests/lean/tactic/fun_cases_collect.lean).
    cache: HashMap<usize, Expr>,
    calls: SeenCalls,
}

impl Collector<'_> {
    /// `Collector.visit e` (with the pointer cache).
    fn visit(&mut self, e: &Expr) {
        let key = e.as_obj().addr();
        if self.cache.contains_key(&key) {
            return;
        }
        self.cache.insert(key, e.clone());
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                let (d, b) = (binder_type.clone(), body.clone());
                self.visit(&d);
                self.visit(&b);
            }
            ExprView::Mdata { expr, .. } => {
                let b = expr.clone();
                self.visit(&b);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
                self.visit(&t);
                self.visit(&v);
                self.visit(&b);
            }
            ExprView::App { .. } => {
                let f = e.get_app_fn().clone();
                let args = e.get_app_args();
                if let ExprView::Const { decl_name, .. } = f.view() {
                    if calls::name_beq(decl_name, self.needle.fun_name())
                        && e.loose_bvar_range() == 0
                    {
                        let kinds = self.kinds.clone();
                        self.calls.push(e, &kinds, &args);
                    }
                } else {
                    self.visit(&f);
                }
                for a in &args {
                    self.visit(a);
                }
            }
            ExprView::Proj { r#struct, .. } => {
                let b = r#struct.clone();
                self.visit(&b);
            }
            _ => {}
        }
    }
}

/// `collect needle mvarId`: the calls of `needle`'s function in the goal's context and target.
pub fn collect(m: &mut MetaM<'_>, needle: &FunIndInfo, mvar_id: &MVarId) -> MetaResult<Vec<Expr>> {
    m.with_mvar_context(mvar_id, |m| {
        let mut c = Collector {
            needle,
            kinds: param_kinds(needle),
            cache: HashMap::new(),
            calls: SeenCalls::default(),
        };
        let lctx = m.lctx();
        for d in calls::lctx_decls(&lctx) {
            let e = match d.view() {
                LocalDeclView::Cdecl { kind, r#type, .. } => {
                    if kind == LocalDeclKind::AuxDecl {
                        continue;
                    }
                    r#type.clone()
                }
                LocalDeclView::Ldecl {
                    kind,
                    r#type,
                    value,
                    nondep,
                    ..
                } => {
                    if kind == LocalDeclKind::AuxDecl {
                        continue;
                    }
                    // `value?` (nondependent lets have none).
                    if nondep {
                        r#type.clone()
                    } else {
                        value.clone()
                    }
                }
                _ => continue,
            };
            let e = m.instantiate_mvars(e);
            c.visit(&e);
        }
        let ty = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
        let ty = m.instantiate_mvars(ty);
        c.visit(&ty);
        Ok(c.calls.calls)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
/// `SeenCalls.uniques calls`: the functions with exactly one candidate application among the seen
/// keys (`try?` writes `fun_induction foo` for those). Only membership in the result is observed.
pub fn seen_calls_uniques(
    calls: &lean_types::lean::meta::tactic::fun_ind_collect::SeenCalls,
) -> lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::init::prelude::Name> {
    use lean_types::ProdApi as _;
    use lean_types::init::prelude::Name;
    use lean_types::lean::meta::tactic::fun_ind_collect::SeenCallsApi as _;
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use slean_rt::containers::tree_set::TreeSetExt as _;
    let qc = slean_rt::containers::name::quick_cmp;
    let (seen, twice) = slean_rt::containers::hash_map::raw::fold(
        calls.seen().obj(),
        (TreeSet::<Name>::empty(), TreeSet::<Name>::empty()),
        |(seen, twice), k, _| {
            let n = lean_types::Prod::<Name, LArray<Expr>>::cast_ref(k).fst();
            if twice.contains(qc, n) {
                (seen, twice)
            } else if seen.contains(qc, n) {
                let twice = twice.insert(qc, n.clone());
                (seen, twice)
            } else {
                (seen.insert(qc, n.clone()), twice)
            }
        },
    );
    // `seen.filter (! seenTwice.contains ·)`
    seen.foldl(TreeSet::<Name>::empty(), |acc, n| {
        if twice.contains(qc, n) {
            acc
        } else {
            acc.insert(qc, n.clone())
        }
    })
}

/// `SeenCalls.push e funIndInfo args calls` on Lean's structure: `e` recorded unless an argument
/// in a target position is not a free variable, or a call with the same function and relevant
/// arguments (the non-dropped ones) was seen.
pub fn seen_calls_push(
    e: Expr,
    info: &FunIndInfo,
    args: &lean_obj::LArray<Expr>,
    calls: lean_types::lean::meta::tactic::fun_ind_collect::SeenCalls,
) -> lean_types::lean::meta::tactic::fun_ind_collect::SeenCalls {
    use lean_types::BoxedApi as _;
    use lean_types::ProdApi as _;
    use lean_types::lean::meta::tactic::fun_ind_collect::{SeenCalls, SeenCallsApi as _};
    use lean_types::lean::meta::tactic::fun_ind_info::{FunIndInfoApi as _, FunIndParamKind};
    use slean_rt::containers::hash_set::HashSetExt as _;
    let params = info.params();
    if params.len() != args.len() {
        return calls;
    }
    let mut keys = Vec::new();
    for (arg, kind) in args.iter().zip(params.iter()) {
        let kind = kind.get();
        if matches!(kind, FunIndParamKind::Target) && !matches!(arg.view(), ExprView::Fvar { .. }) {
            return calls;
        }
        if !matches!(kind, FunIndParamKind::Dropped) {
            keys.push(arg.clone());
        }
    }
    let key = lean_types::Prod::new(info.fun_name().clone(), lean_obj::LArray::from_vec(keys));
    if calls.seen().contains(&key) {
        return calls;
    }
    let (c, s) = (calls.calls().clone(), calls.seen().clone());
    SeenCalls::mk(c.push(e), s.insert(key))
}

pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.FunInd.SeenCalls.push", boxed)]
    pub fn seen_calls_push(
        _m: &mut lean_types::monad::MetaM<'_>,
        e: Expr,
        info: FunIndInfo,
        args: &lean_obj::LArray<Expr>,
        calls: lean_types::lean::meta::tactic::fun_ind_collect::SeenCalls,
    ) -> crate::meta::imports::MetaResult<lean_types::lean::meta::tactic::fun_ind_collect::SeenCalls>
    {
        crate::tactic::init_ports();
        Ok(super::seen_calls_push(e, &info, args, calls))
    }

    #[lean_obj::lean_export("Lean.Meta.FunInd.SeenCalls.uniques", boxed)]
    pub fn seen_calls_uniques(
        calls: &lean_types::lean::meta::tactic::fun_ind_collect::SeenCalls,
    ) -> lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::init::prelude::Name> {
        crate::tactic::init_ports();
        super::seen_calls_uniques(calls)
    }

    #[lean_obj::lean_export("Lean.Meta.FunInd.collect", boxed)]
    pub fn collect(
        m: &mut MetaM<'_>,
        needle: FunIndInfo,
        mvar_id: MVarId,
    ) -> MetaResult<LArray<Expr>> {
        crate::tactic::init_ports();
        super::collect(m, &needle, &mvar_id).map(LArray::from_vec)
    }

    /// `Collector.main needle mvarId` (`collect`'s body; user code that inlines `collect` calls
    /// it).
    #[lean_obj::lean_export("Lean.Meta.FunInd.Collector.main", boxed)]
    pub fn collector_main(
        m: &mut MetaM<'_>,
        needle: FunIndInfo,
        mvar_id: MVarId,
    ) -> MetaResult<LArray<Expr>> {
        collect(m, needle, mvar_id)
    }

    #[allow(dead_code)]
    fn _unused(o: Obj) -> Obj {
        o
    }
}

/// `instEmptyCollectionSeenCalls`: `⟨#[], {}⟩` (no calls, an empty seen set; the empty set's
/// layout does not depend on its key type).
#[lean_obj::lean_export(
    "Lean.Meta.FunInd.instEmptyCollectionSeenCalls",
    module = "Lean.Meta.Tactic.FunIndCollect"
)]
pub fn inst_empty_collection_seen_calls()
-> lean_types::lean::meta::tactic::fun_ind_collect::SeenCalls {
    use lean_types::lean::meta::tactic::fun_ind_collect::{SeenCalls, SeenCallsApi as _};
    let empty: lean_types::lean_std::data::hash_set::basic::HashSet<
        lean_types::init::prelude::Name,
    > = slean_rt::containers::hash_set::HashSetExt::empty();
    SeenCalls::mk(
        lean_obj::LArray::new(),
        lean_obj::Value::from_obj(empty.into_obj()),
    )
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "fun_ind_collect/derived.rs"]
pub mod derived;
