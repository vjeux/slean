//! C exports of Lean v4.36.0's `src/kernel/for_each_fn.cpp` finders, `lean_find_expr`
//! (`Expr.findImpl?`) and `lean_find_ext_expr` (`Expr.findExtImpl?`), ported in
//! [`slean_leanobj::for_each`] (arguments borrowed), cross-checked against the C++ originals
//! under `SLEAN_CROSSCHECK`.

use lean_obj::Value;
use lean_obj::closure::Closure;
use slean_leanobj::crosscheck::{self, ExportShape};
use slean_leanobj::for_each::{ForEach, call, mk_option};
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_find_expr(p: &Closure, e: &Expr) -> lean_types::Option<Expr> = crate::cpp::for_each::find_expr;
    native fn lean_find_ext_expr(p: &Closure, e: &Expr) -> lean_types::Option<Expr> = crate::cpp::for_each::find_ext_expr;
}

/// `Expr.findImpl? p e`: the first subterm (partial applications included) satisfying `p`.
pub fn find_expr(p: &Closure, e: &Expr) -> lean_types::Option<Expr> {
    crosscheck::borrowed_object_call(
        "lean_find_expr",
        ExportShape::OptionByAddress,
        &[p.as_obj(), e.obj()],
        || {
            let mut found: Option<Expr> = None;
            ForEach::<_, true>::new(|e: &Expr| {
                if found.is_some() {
                    return false;
                }
                if call(p, e) != 0 {
                    found = Some(e.clone());
                    return false;
                }
                true
            })
            .apply(e);
            mk_option(found.as_ref())
        },
    )
}

/// `Expr.findExtImpl? p e`: like [`find_expr`] with a `FindStep` (`found`, `visit`, `done`).
pub fn find_ext_expr(p: &Closure, e: &Expr) -> lean_types::Option<Expr> {
    crosscheck::borrowed_object_call(
        "lean_find_ext_expr",
        ExportShape::OptionByAddress,
        &[p.as_obj(), e.obj()],
        || {
            let mut found: Option<Expr> = None;
            ForEach::<_, false>::new(|e: &Expr| {
                if found.is_some() {
                    return false;
                }
                match call(p, e) {
                    0 => {
                        found = Some(e.clone());
                        false
                    }
                    1 => true,
                    2 => false,
                    _ => unreachable!("FindStep has three constructors"),
                }
            })
            .apply(e);
            mk_option(found.as_ref())
        },
    )
}
