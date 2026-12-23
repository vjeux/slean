//! Lean/Util/CollectLooseBVars.lean: the set of loose bound variable indices of an expression
//! (relative to an offset), as Lean's `Std.HashSet Nat` built in traversal order. Subterms are
//! visited once per offset (by pointer; revisiting a structurally equal one adds nothing new).

use crate::data::vocab::expr::{has_loose_bvars, loose_bvar_range};
use lean_obj::Nat;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use slean_base::hash::table::FxHashSet;
use slean_rt::containers::HashSetExt;

struct St {
    visited: FxHashSet<(usize, usize)>,
    bvars: Option<HashSet<Nat>>,
}
impl St {
    fn main(&mut self, e: &Expr, offset: usize) {
        if offset as u64 >= loose_bvar_range(e).to_u64().unwrap_or(u64::MAX) {
            return;
        }
        if !self.visited.insert((offset, e.obj().addr())) {
            return;
        }
        match e.view() {
            ExprView::Bvar { de_bruijn_index } => {
                let i = de_bruijn_index.sub(&Nat::small(offset));
                let s = self.bvars.take().expect("set");
                self.bvars = Some(s.insert(i));
            }
            ExprView::App { r#fn, arg } => {
                self.main(r#fn, offset);
                self.main(arg, offset);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                self.main(binder_type, offset);
                self.main(body, offset + 1);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                self.main(r#type, offset);
                self.main(value, offset);
                self.main(body, offset + 1);
            }
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                self.main(expr, offset)
            }
            _ => {}
        }
    }
}

/// `Expr.collectLooseBVars e offset`.
#[lean_obj::lean_export("Lean.Expr.collectLooseBVars")]
pub fn collect_loose_bvars(e: Expr, offset: Nat) -> HashSet<Nat> {
    let (e, offset) = (&e, &offset);
    let mut st = St {
        visited: FxHashSet::default(),
        bvars: Some(HashSet::empty()),
    };
    if has_loose_bvars(e)
        && let Some(off) = offset.to_u64()
    {
        st.main(e, off as usize);
    }
    st.bvars.take().expect("set")
}
