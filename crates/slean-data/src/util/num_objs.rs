//! Lean/Util/NumObjs.lean and Lean/Util/NumApps.lean: counts over an expression's distinct
//! objects (by pointer, as their `PtrSet`).

use lean_containers::TreeMapExt;
use lean_containers::name::quick_cmp;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use slean_leanobj::fx::FxHashSet as HashSet;

/// `NumObjs.main e`: the number of distinct `Expr` objects in `e`.
pub fn num_objs_main(e: Expr) -> Nat {
    let mut visited = HashSet::default();
    let mut stack = vec![e];
    let mut counter = 0u64;
    while let Some(e) = stack.pop() {
        if !visited.insert(e.as_obj().addr()) {
            continue;
        }
        counter += 1;
        // Children pushed last first, so they are visited in Lean's order.
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => stack.extend([body.clone(), binder_type.clone()]),
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => stack.extend([body.clone(), value.clone(), r#type.clone()]),
            ExprView::App { r#fn, arg } => stack.extend([arg.clone(), r#fn.clone()]),
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            _ => {}
        }
    }
    Nat::from_u64(counter)
}

/// `NumApps.main e`: for each constant, the number of distinct applications it heads.
pub fn num_apps_main(e: Expr) -> Obj {
    struct S {
        visited: HashSet<usize>,
        counters: TreeMap<Name, Nat>,
    }
    fn visit(e: &Expr, s: &mut S) {
        if !s.visited.insert(e.as_obj().addr()) {
            return;
        }
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                visit(binder_type, s);
                visit(body, s);
            }
            ExprView::Mdata { expr, .. } => visit(expr, s),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                visit(r#type, s);
                visit(value, s);
                visit(body, s);
            }
            ExprView::App { .. } => {
                // `e.withApp fun f args`: the head and the arguments, first to last.
                let mut args = Vec::new();
                let mut f = e;
                while let ExprView::App { r#fn, arg } = f.view() {
                    args.push(arg);
                    f = r#fn;
                }
                if let ExprView::Const { decl_name, .. } = f.view() {
                    let c = s
                        .counters
                        .get(quick_cmp, decl_name)
                        .cloned()
                        .unwrap_or_else(|| Nat::from_u64(0));
                    let counters = std::mem::replace(&mut s.counters, TreeMap::empty());
                    s.counters =
                        counters.insert(quick_cmp, decl_name.clone(), c.add(&Nat::from_u64(1)));
                }
                visit(f, s);
                for a in args.into_iter().rev() {
                    visit(a, s);
                }
            }
            ExprView::Proj { r#struct, .. } => visit(r#struct, s),
            _ => {}
        }
    }
    let mut s = S {
        visited: HashSet::default(),
        counters: TreeMap::empty(),
    };
    visit(&e, &mut s);
    s.counters.into_obj()
}

/// `Expr.numObjs e : IO Nat` (src/Lean/Util/NumObjs.lean): `return unsafe NumObjs.main e`.
pub fn num_objs(e: Expr) -> Result<Nat, lean_types::init::system::io_error::Error> {
    Ok(num_objs_main(e))
}
