//! Small Lean/Util modules: `sortExprs` (Lean/Util/SortExprs.lean, with Lean's `Array.qsort`),
//! `hasUnusedForallBindersWhere` (Lean/Util/UnusedBinders.lean) and `determineLakePath`
//! (Lean/Util/LakePath.lean).

use crate::data::vocab::expr2::cleanup_annotations;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use slean_rt::containers::HashMapExt;

/// `Array.qsort as lt` (Init/Data/Array/QSort/Basic.lean), the same steps: median of three into
/// `hi`, the Lomuto partition, then `sort lo mid` and `sort (mid+1) hi`. Not stable, so equal
/// elements end where Lean's puts them.
pub fn lean_qsort<T>(v: &mut [T], lt: &mut impl FnMut(&T, &T) -> bool) {
    if v.len() > 1 {
        sort(v, lt, 0, v.len() - 1);
    }
}
fn qpartition<T>(v: &mut [T], lt: &mut impl FnMut(&T, &T) -> bool, lo: usize, hi: usize) -> usize {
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
    // The pivot is `v[hi]`, which the loop never moves before its final swap.
    let mut i = lo;
    for k in lo..hi {
        if lt(&v[k], &v[hi]) {
            v.swap(i, k);
            i += 1;
        }
    }
    v.swap(i, hi);
    i
}
fn sort<T>(v: &mut [T], lt: &mut impl FnMut(&T, &T) -> bool, lo: usize, hi: usize) {
    if lo < hi {
        let mid = qpartition(v, lt, lo, hi);
        if mid < hi {
            sort(v, lt, lo, mid);
            sort(v, lt, mid + 1, hi);
        }
    }
}

/// `sortExprs es lt`: the expressions sorted by `Expr.lt` (decreasing when `lt` is `false`), and
/// the map from each original index to its new position.
#[lean_obj::lean_export("Lean.sortExprs", boxed)]
pub fn sort_exprs(es: LArray<Expr>, lt: bool) -> Prod<LArray<Expr>, HashMap<Nat, Nat>> {
    let mut v: Vec<(Expr, usize)> = es.iter().cloned().zip(0..).collect();
    if lt {
        lean_qsort(&mut v, &mut |a, b| slean_leanobj::expr_lt::lt(&a.0, &b.0));
    } else {
        lean_qsort(&mut v, &mut |a, b| slean_leanobj::expr_lt::lt(&b.0, &a.0));
    }
    let perm = v
        .iter()
        .enumerate()
        .fold(HashMap::<Nat, Nat>::empty(), |m, (i, (_, j))| {
            m.insert(Nat::small(*j), Nat::small(i))
        });
    Prod::new(
        LArray::from_vec(v.into_iter().map(|(e, _)| e).collect()),
        perm,
    )
}

/// `Expr.hasUnusedForallBindersWhere p e`: a binder satisfying `p` whose variable the rest of the
/// telescope does not use (lets are seen through).
#[lean_obj::lean_export("Lean.Expr.hasUnusedForallBindersWhere", boxed)]
pub fn has_unused_forall_binders_where(p: Obj, e: Expr) -> bool {
    let p = Closure::from_obj(p);
    let zero = Nat::small(0);
    let mut e = e;
    loop {
        let c = cleanup_annotations(e);
        match c.view() {
            ExprView::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } => {
                let hit = p
                    .clone()
                    .into_apply2(
                        Obj::boxed(binder_info as usize),
                        binder_type.clone().into_obj(),
                    )
                    .unbox()
                    == Some(1)
                    && !slean_leanobj::loose_bvars::has_loose_bvar_at(body, &zero);
                if hit {
                    return true;
                }
                e = body.clone();
            }
            ExprView::LetE { body, .. } => e = body.clone(),
            _ => return false,
        }
    }
}

/// `FilePath.join p sub` (`p / sub`): `sub` when it is absolute.
fn join(p: &str, sub: &str) -> String {
    if sub.starts_with('/') {
        sub.to_owned()
    } else {
        format!("{p}/{sub}")
    }
}
/// `determineLakePath`: `$LAKE`, else `$LEAN_SYSROOT/bin/lake`, else `lake` next to this binary.
#[lean_obj::lean_export("Lean.determineLakePath", io, boxed)]
pub fn determine_lake_path() -> Result<FilePath, IoError> {
    let env = |k: &str| {
        lean_types::externs::init::system::io::get_env(&LString::new(k))
            .get()
            .cloned()
    };
    if let Some(p) = env("LAKE") {
        return Ok(FilePath::mk(p));
    }
    let path = match env("LEAN_SYSROOT") {
        Some(sysroot) => join(&join(sysroot.as_str(), "bin"), "lake"),
        None => {
            let dir = slean_init::system::init::system::io::app_dir()?;
            join(dir.to_string().as_str(), "lake")
        }
    };
    Ok(FilePath::mk(LString::new(&path)))
}
