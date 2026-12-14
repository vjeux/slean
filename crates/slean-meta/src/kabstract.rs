//! Port of Lean v4.36.0's `src/Lean/Meta/KAbstract.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `kabstract`, abstracting the instances of a pattern
//! (up to reducible-free `isDefEq`) by a bound variable.

#![forbid(unsafe_code)]

use crate::basic::MetaM;
use crate::imports::MetaResult;
slean_version::if_ge_4_37! {
    use lean_calls::lean as lc;
}
use lean_types::init::meta_types::Occurrences;
slean_version::if_lt_4_37! {
    // Used up to v4.36 only (the ports below are held on v4.37).
    use crate::basic::MetaOps;
    use lean_obj::{LArray, Nat};
    use lean_types::expr_data::ExprDataApi as _;
    use lean_types::init::meta_types::OccurrencesView;
    use lean_types::lean::head_index::HeadIndex;
}
use slean_core::rt::views::*;

slean_version::if_lt_4_37! {
/// `occs.contains i`.
fn occs_contains(occs: &Occurrences, i: usize) -> bool {
    match occs.view() {
        OccurrencesView::All => true,
        OccurrencesView::Pos { idxs } => idxs.iter().any(|n| n.to_u64() == Some(i as u64)),
        OccurrencesView::Neg { idxs } => !idxs.iter().any(|n| n.to_u64() == Some(i as u64)),
        _ => unreachable!("Occurrences has three constructors"),
    }
}
}

slean_version::if_lt_4_37! {
struct Abstracter<'a> {
    p: &'a Expr,
    p_head_idx: HeadIndex,
    p_num_args: Nat,
    occs: &'a Occurrences,
    /// The `StateRefT Nat`: the next occurrence's index (from 1).
    next: usize,
}
}

slean_version::if_lt_4_37! {
impl Abstracter<'_> {
    fn visit_children(&mut self, m: &mut MetaM<'_>, e: &Expr, offset: u32) -> MetaResult<Expr> {
        Ok(match e.view() {
            ExprView::App { r#fn, arg } => {
                let f = self.visit(m, r#fn, offset)?;
                let a = self.visit(m, arg, offset)?;
                e.update_app(f, a)
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.visit(m, expr, offset)?;
                e.update_mdata(b)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = self.visit(m, r#struct, offset)?;
                e.update_proj(b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.visit(m, r#type, offset)?;
                let v = self.visit(m, value, offset)?;
                let b = self.visit(m, body, offset + 1)?;
                e.update_let(t, v, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.visit(m, binder_type, offset)?;
                let b = self.visit(m, body, offset + 1)?;
                e.update_lambda(d, b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.visit(m, binder_type, offset)?;
                let b = self.visit(m, body, offset + 1)?;
                e.update_forall(d, b)
            }
            _ => e.clone(),
        })
    }

    fn visit(&mut self, m: &mut MetaM<'_>, e: &Expr, offset: u32) -> MetaResult<Expr> {
        if e.loose_bvar_range() > 0 {
            return self.visit_children(m, e, offset);
        }
        let hi = slean_core::head_index::to_head_index(e.clone());
        if !slean_core::derived::lean_inst_beq_head_index_beq(&hi, &self.p_head_idx)
            || slean_core::head_index::head_num_args(e) != self.p_num_args
        {
            return self.visit_children(m, e, offset);
        }
        let mctx = m.mctx();
        if m.is_def_eq(e.clone(), self.p.clone())? {
            let i = self.next;
            self.next += 1;
            if occs_contains(self.occs, i) {
                Ok(Expr::bvar(Nat::small(offset as usize)))
            } else {
                m.set_mctx(mctx);
                self.visit_children(m, e, offset)
            }
        } else {
            self.visit_children(m, e, offset)
        }
    }
}
}

/// `kabstract e p occs`.
pub fn kabstract(m: &mut MetaM<'_>, e: &Expr, p: &Expr, occs: &Occurrences) -> MetaResult<Expr> {
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    slean_version::if_else_ge_4_37!({
        lc::meta::k_abstract::kabstract(m, e.clone(), p.clone(), occs.clone()) // lean-calls: spec 036 FR4 (v4.37 held)
    } else {{
    let e = m.instantiate_mvars(e.clone());
    if p.is_fvar() && matches!(occs.view(), OccurrencesView::All) {
        return Ok(slean_leanobj::abstract_::abstract_(
            &e,
            &LArray::from_vec(vec![p.clone()]),
        ));
    }
    let mut a = Abstracter {
        p,
        p_head_idx: slean_core::head_index::to_head_index(p.clone()),
        p_num_args: slean_core::head_index::head_num_args(p),
        occs,
        next: 1,
    };
    a.visit(m, &e, 0)
    }})
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `Lean.Meta.kabstract`.
    pub fn kabstract(m: &mut MetaM<'_>, e: Expr, p: Expr, occs: Occurrences) -> MetaResult<Expr> {
        super::kabstract(m, &e, &p, &occs)
    }
}
