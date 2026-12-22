//! Lean/Util/HasConstCache.lean: `HasConstCache.containsUnsafe` (the implementation of
//! `HasConstCache.contains`): whether an expression mentions one of `declNames`, caching each
//! visited compound subterm's answer in the state's `Std.HashMap.Raw`, keyed by address
//! (`ptrEq`) and hashed by `Expr.hash`. A `HasConstCache` is its map (one field).

use lean_obj::{LArray, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::util::has_const_cache::HasConstCache;
use lean_types::prelude::*;
use slean_rt::containers::hash_map::raw as hmap;
use slean_rt::containers::key::KeyOps;

/// The cache's keys: compared by address, hashed by `Expr.hash`.
struct PtrKeys;

impl KeyOps for PtrKeys {
    fn hash(&self, e: &Obj) -> u64 {
        <lean_types::lean::expr::kinds::Expr as lean_obj::HashEq>::lean_hash(e)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        a.ptr_eq(b)
    }
}

struct Run<'a> {
    names: &'a LArray<Name>,
    cache: Obj,
}

impl Run<'_> {
    fn cache(&mut self, e: &Expr, r: bool) -> bool {
        let m = std::mem::replace(&mut self.cache, Obj::boxed(0));
        self.cache = hmap::insert(
            &PtrKeys,
            m,
            e.as_obj().clone(),
            Obj::boxed(r as usize),
            true,
        );
        r
    }
    fn contains(&mut self, e: &Expr) -> bool {
        if let Some((_, r)) = hmap::find_entry(&PtrKeys, &self.cache, e.as_obj()) {
            return r.unbox() == Some(1);
        }
        match e.view() {
            ExprView::Const { decl_name, .. } => {
                use slean_rt::containers::key::Key;
                self.names.iter().any(|n| n.key_eq(decl_name))
            }
            ExprView::App { r#fn, arg } => {
                let r = self.contains(r#fn) || self.contains(arg);
                self.cache(e, r)
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                let r = self.contains(binder_type) || self.contains(body);
                self.cache(e, r)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let r = self.contains(r#type) || self.contains(value) || self.contains(body);
                self.cache(e, r)
            }
            ExprView::Mdata { expr, .. } => {
                let r = self.contains(expr);
                self.cache(e, r)
            }
            ExprView::Proj { r#struct, .. } => {
                let r = self.contains(r#struct);
                self.cache(e, r)
            }
            _ => false,
        }
    }
}

/// `HasConstCache.containsUnsafe e s`: the answer and the updated cache.
#[lean_obj::lean_export("Lean.HasConstCache.containsUnsafe", boxed)]
pub fn contains_unsafe(decl_names: &LArray<Name>, e: Expr, s: HasConstCache) -> Obj {
    let mut run = Run {
        names: decl_names,
        cache: s.into_obj(),
    };
    let r = run.contains(&e);
    Prod::new(Obj::boxed(r as usize), run.cache).into_obj()
}
