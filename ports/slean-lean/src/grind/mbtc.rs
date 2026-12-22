//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/MBTC.lean`: model-based theory
//! combination. For two applications whose `i`-th arguments have theory variables with equal
//! assignments (and the same masked shape), the equality of the arguments becomes a case split.
//!
//! The candidates are a Lean `Std.HashSet SplitInfo` (its `Hashable`/`BEq` instances), turned
//! into an array in Lean's order and sorted with `Array.qsort`'s algorithm, so the split order
//! matches. The argument map is only looked up, so it is a Rust map.
//!
//! Safe code over the `GoalM` handle, lean-types views and lean-containers; entries from export!.

// v4.37 builds leave out this module's functions that only held ports reach (spec 036 FR4).
use crate::grind::handles::{Res, config, meta};
use crate::m;
use crate::name;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::List;
use lean_types::init::grind::config::ConfigApi;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::mbtc::{
    Context as MbtcContext, ContextApi as MbtcContextApi,
};
use lean_types::lean::meta::tactic::grind::types::{
    GoalApi, GoalStateApi, SplitInfo, SplitInfoApi, SplitInfoView, SplitSource, SplitStateApi,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_rt::containers::key::KeyOps;

name! {
    MAIN_MARK = "__grind_main_arg",
    OTHER_MARK = "__grind_other_arg",
    EQ = "Eq",
    HEQ = "HEq",
    CLS_DEBUG_MBTC = "grind.debug.mbtc",
    CLS_MBTC = "grind.mbtc",
}

/// The solver callbacks of `MBTC.Context`.
pub trait MbtcCtx {
    fn is_interpreted(&self, g: &mut GoalM<'_>, e: &Expr) -> Res<bool>;
    fn has_theory_var(&self, g: &mut GoalM<'_>, e: &Expr) -> Res<bool>;
    fn eq_assignment(&self, g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<bool>;
}

/// A Lean `MBTC.Context`: its closures called in `GoalM`.
struct LeanCtx(MbtcContext);

fn call_bool(g: &mut GoalM<'_>, f: Obj, args: Vec<Obj>) -> Res<bool> {
    let r = Closure::from_obj(f)
        .into_call(g, args)
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    Ok(lean_types::Boxed::<bool>::cast_ref(&r).get())
}

impl MbtcCtx for LeanCtx {
    fn is_interpreted(&self, g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
        call_bool(
            g,
            self.0.is_interpreted().clone(),
            vec![e.clone().into_obj()],
        )
    }
    fn has_theory_var(&self, g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
        call_bool(
            g,
            self.0.has_theory_var().clone(),
            vec![e.clone().into_obj()],
        )
    }
    fn eq_assignment(&self, g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<bool> {
        call_bool(
            g,
            self.0.eq_assignment().clone(),
            vec![a.clone().into_obj(), b.clone().into_obj()],
        )
    }
}

/// `ArgInfo` (private): an argument and its application.
#[derive(Clone)]
struct ArgInfo {
    arg: Expr,
    app: Expr,
}

fn spine(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    (f.clone(), args)
}

fn is_app_of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    let (f, args) = spine(e);
    args.len() == k && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `mkKey e i` (private): `e` with its `i`-th argument marked and its other non-support arguments
/// masked.
fn mk_key(g: &mut GoalM<'_>, e: &Expr, i: usize) -> Res<Expr> {
    use lean_types::lean::meta::basic::FunInfoApi;
    let (f, mut args) = spine(e);
    let info = crate::meta::fun_info::exports::get_fun_info_ported(
        meta(g),
        f.clone(),
        lean_types::Option::none(),
    )?;
    let pinfos = info.param_info().clone();
    let main = main_mark();
    let other = other_mark();
    for j in 0..args.len() {
        if i == j {
            args[j] = main.clone();
        } else if !crate::sym::canon::is_support(meta(g), &pinfos, j, &args[j])? {
            args[j] = other.clone();
        }
    }
    Ok(args.into_iter().fold(f, Expr::app))
}

/// `Key`'s `Hashable` (`mixHash 0 (hash mask)`).
fn key_hash(mask: &Expr) -> u64 {
    use lean_types::expr_data::ExprDataApi;
    crate::grind::types_ematch::mix_hash(0, mask.hash() as u64)
}

/// `SplitInfo`'s `Hashable`/`BEq`.
struct SplitInfoOps;

impl KeyOps for SplitInfoOps {
    fn hash(&self, k: &Obj) -> u64 {
        crate::grind::split_info::split_info_hash(SplitInfo::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        crate::grind::split_info::split_info_beq(SplitInfo::cast_ref(a), SplitInfo::cast_ref(b))
    }
}

/// `mkCandidate a b i` (private): the split on `a.arg = b.arg` (smaller argument first).
fn mk_candidate(g: &mut GoalM<'_>, a: &ArgInfo, b: &ArgInfo, i: usize) -> Res<SplitInfo> {
    let (lhs, rhs) = if slean_leanobj::expr_lt::lt(&a.arg, &b.arg) {
        (a.arg.clone(), b.arg.clone())
    } else {
        (b.arg.clone(), a.arg.clone())
    };
    let eq = crate::grind::meta_calls::mk_eq(meta(g), lhs, rhs)?;
    let eq = crate::sym::canon::sym_canon(crate::grind::handles::sym(g), eq)?;
    let eq = crate::sym::sym_m::share_common(crate::grind::handles::sym(g), eq)?;
    let n = Nat::from_u64(i as u64);
    Ok(SplitInfo::arg(
        a.app.clone(),
        b.app.clone(),
        n.clone(),
        eq,
        SplitSource::mbtc(a.app.clone(), b.app.clone(), n),
    ))
}

/// `isFnInstance f` (private): `f` is an instance-reducible constant.
fn is_fn_instance(g: &mut GoalM<'_>, f: &Expr) -> bool {
    let ExprView::Const { decl_name, .. } = f.view() else {
        return false;
    };
    let env = crate::core::rt::core_m::CoreOps::env(crate::grind::handles::core(g));
    crate::env::reducibility_attrs::is_instance_reducible_core(env, decl_name.clone())
}

/// `Array.qsort` (`Init/Data/Array/QSort/Basic.lean`): the same comparisons and swaps.
fn lean_qsort<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool) {
    fn sort<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool, lo: usize, hi: usize) {
        if lo < hi {
            let mid = (lo + hi) / 2;
            if lt(&v[mid], &v[lo]) {
                v.swap(lo, mid);
            }
            if lt(&v[hi], &v[lo]) {
                v.swap(lo, hi);
            }
            if lt(&v[mid], &v[hi]) {
                v.swap(mid, hi);
            }
            let mut i = lo;
            for k in lo..hi {
                if lt(&v[k], &v[hi]) {
                    v.swap(i, k);
                    i += 1;
                }
            }
            v.swap(i, hi);
            if i < hi {
                sort(v, lt, lo, i);
                sort(v, lt, i + 1, hi);
            }
        }
    }
    if v.len() > 1 {
        let hi = v.len() - 1;
        sort(v, lt, 0, hi);
    }
}

/// `mbtc ctx`: the model-based theory combination split candidates added (whether any were).
pub fn mbtc_with(g: &mut GoalM<'_>, ctx: &dyn MbtcCtx) -> Res<bool> {
    if !config(g).mbtc() {
        return Ok(false);
    }
    if crate::grind::goal_limits::check_max_case_split(g)? {
        return Ok(false);
    }
    let mut map: std::collections::HashMap<u64, Vec<(Expr, Vec<ArgInfo>)>> =
        std::collections::HashMap::new();
    let mut candidates = slean_rt::containers::hash_map::raw::empty(8);
    let exprs_vec: Vec<Expr> = g.with_state(|s| {
        if let Some(v) = crate::grind::egraph_store::goal_exprs_vec(s) {
            return v;
        }
        let exprs = lean_types::lean::data::persistent_array::PersistentArray::<Expr>::cast_ref(
            s.to_goal_state().exprs(),
        );
        let n_exprs = slean_rt::containers::persistent_array::PersistentArrayExt::size(exprs);
        (0..n_exprs)
            .filter_map(|idx| {
                slean_rt::containers::persistent_array::PersistentArrayExt::get(exprs, idx).cloned()
            })
            .collect()
    });
    for e in exprs_vec {
        if !matches!(e.view(), ExprView::App { .. })
            || is_app_of_arity(&e, EQ.get(), 3)
            || is_app_of_arity(&e, HEQ.get(), 4)
        {
            continue;
        }
        if !crate::grind::goal_types::is_congr_root(g, &e)? {
            continue;
        }
        if ctx.is_interpreted(g, &e)? {
            continue;
        }
        let (f, args) = spine(&e);
        if is_fn_instance(g, &f) || crate::grind::cast_like::is_cast_like_fn(&f) {
            continue;
        }
        // `let some arg ← getRoot? arg | pure ()` ends the iteration before `i := i + 1`: `i` counts
        // the arguments with a root.
        let mut i = 0usize;
        for arg in args.iter() {
            let Some(arg) = crate::grind::goal_types::get_root_q(g, arg)?.get().cloned() else {
                continue;
            };
            let cur = i;
            i += 1;
            let i = cur;
            if !ctx.has_theory_var(g, &arg)? {
                continue;
            }
            {
                let (a, ff) = (arg.clone(), f.clone());
                crate::grind::handles::trace(g, CLS_DEBUG_MBTC.get(), |_| {
                    Ok(m!(
                        a,
                        " @ ",
                        ff,
                        ":",
                        crate::core::rt::message::of_text(&i.to_string())
                    ))
                })?;
            }
            let arg_info = ArgInfo {
                arg: arg.clone(),
                app: e.clone(),
            };
            let key = mk_key(g, &e, i)?;
            let h = key_hash(&key);
            let bucket = map.entry(h).or_default();
            let pos = bucket.iter().position(|(k, _)| k == &key);
            match pos {
                Some(p) => {
                    let others = bucket[p].1.clone();
                    if !others.iter().any(|info| arg.ptr_eq(&info.arg)) {
                        for other in &others {
                            if ctx.eq_assignment(g, &arg, &other.arg)? {
                                if crate::grind::goal_types::has_same_type(
                                    meta(g),
                                    arg.clone(),
                                    other.arg.clone(),
                                )? {
                                    let c = mk_candidate(g, &arg_info, other, i)?;
                                    candidates = slean_rt::containers::hash_map::raw::insert(
                                        &SplitInfoOps,
                                        candidates,
                                        c.into_obj(),
                                        Obj::boxed(0),
                                        false,
                                    );
                                }
                            }
                        }
                        let bucket = map.get_mut(&h).expect("bucket exists");
                        bucket[p].1.insert(0, arg_info);
                    }
                }
                None => bucket.push((key, vec![arg_info])),
            }
        }
    }
    let mut result: Vec<SplitInfo> =
        slean_rt::containers::hash_map::raw::fold(&candidates, Vec::new(), |mut acc, k, _| {
            acc.push(SplitInfo::cast_ref(k).clone());
            acc
        });
    if result.is_empty() {
        return Ok(false);
    }
    let num = g.with_state(|s| s.to_goal_state().split().num().clone());
    if &num > config(g).splits() {
        let splits = config(g).splits().clone();
        crate::grind::handles::report_issue(
            g,
            m!(
                "skipping `mbtc`, maximum number of splits has been reached `(splits := ",
                crate::core::rt::message::of_text(&splits.to_string()),
                ")`"
            ),
        )?;
        return Ok(false);
    }
    lean_qsort(&mut result, &|a: &SplitInfo, b: &SplitInfo| {
        crate::grind::split_info::split_info_lt(a, b)
    });
    let mut filtered = Vec::with_capacity(result.len());
    for info in result {
        if crate::grind::split_info::is_known_case_split(g, &info)? {
            continue;
        }
        let SplitInfoView::Arg { a, b, eq, .. } = info.view() else {
            continue;
        };
        let (a, b, eq) = (a.clone(), b.clone(), eq.clone());
        {
            let q = eq.clone();
            crate::grind::handles::trace(g, CLS_MBTC.get(), |_| Ok(m!(q)))?;
        }
        let ga = crate::grind::goal_types::get_generation(g, &a)?;
        let gb = crate::grind::goal_types::get_generation(g, &b)?;
        let generation = if ga >= gb { ga } else { gb };
        crate::grind::internalize::internalize_impl(g, eq, generation, lean_types::Option::none())?;
        filtered.push(info);
    }
    if filtered.is_empty() {
        return Ok(false);
    }
    for info in filtered {
        crate::grind::split_info::add_split_candidate(g, info)?;
    }
    Ok(true)
}

/// `mbtc ctx` with a Lean `MBTC.Context`.
pub fn mbtc(g: &mut GoalM<'_>, ctx: MbtcContext) -> Res<bool> {
    mbtc_with(g, &LeanCtx(ctx))
}

/// `mainMark` (private, `MBTC.lean`): `mkConst `__grind_main_arg`, built once.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.MBTC.0.Lean.Meta.Grind.mainMark",
    module = "Lean.Meta.Tactic.Grind.MBTC"
)]
pub fn main_mark() -> Expr {
    static V: lean_obj::LeanLazy<Expr> =
        lean_obj::LeanLazy::new(|| Expr::r#const(MAIN_MARK.get().clone(), List::nil()));
    V.get().clone()
}

/// `otherMark` (private, `MBTC.lean`): `mkConst `__grind_other_arg`, built once.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.MBTC.0.Lean.Meta.Grind.otherMark",
    module = "Lean.Meta.Tactic.Grind.MBTC"
)]
pub fn other_mark() -> Expr {
    static V: lean_obj::LeanLazy<Expr> =
        lean_obj::LeanLazy::new(|| Expr::r#const(OTHER_MARK.get().clone(), List::nil()));
    V.get().clone()
}
