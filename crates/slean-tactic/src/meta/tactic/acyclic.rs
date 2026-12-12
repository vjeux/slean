//! `Lean.Meta.Tactic.Acyclic` (`Lean/Meta/Tactic/Acyclic.lean`): closing a goal from an
//! equation `x = c … x …` that would make an inductive value its own proper subterm.

use crate::calls;
use crate::names;
use lean_obj::{LArray, LeanStatic};
use lean_types::init::meta_types::SimpConfigApi;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::trace::trace;
use slean_core::rt::views::ExprExt;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;

static NAME_SIZE_OF: LeanStatic<Name> = LeanStatic::new();
static NAME_LT_OF_LT_OF_EQ: LeanStatic<Name> = LeanStatic::new();
static NAME_LT_IRREFL: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ: LeanStatic<Name> = LeanStatic::new();
static TRACE_ACYCLIC: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_SIZE_OF.set(dotted(&["SizeOf", "sizeOf"]));
    NAME_LT_OF_LT_OF_EQ.set(dotted(&["Nat", "lt_of_lt_of_eq"]));
    NAME_LT_IRREFL.set(dotted(&["Nat", "lt_irrefl"]));
    NAME_EQ.set(names::simple("Eq"));
    TRACE_ACYCLIC.set(dotted(&["Meta", "Tactic", "acyclic"]));
}

/// `isTarget lhs rhs`: `lhs` is a variable occurring in the constructor application `rhs`.
fn is_target(m: &mut MetaM<'_>, lhs: &Expr, rhs: &Expr) -> MetaResult<bool> {
    if !matches!(lhs.view(), ExprView::Fvar { .. })
        || !lean_calls::lean::util::find_expr::occurs(lhs.clone(), rhs)
    {
        return Ok(false);
    }
    lean_calls::lean::meta::ctor_recognizer::is_constructor_app_prime(m, rhs.clone())
}

/// `acyclic.go h lhs rhs`: `sizeOf lhs < sizeOf rhs` by `simp (arith)`, then `False`.
fn go(m: &mut MetaM<'_>, mvar_id: &MVarId, h: &Expr, lhs: &Expr, rhs: &Expr) -> MetaResult<bool> {
    lean_obj::except::try_catch(
        m,
        |m| {
            let size_of_lhs = calls::mk_app_m(m, NAME_SIZE_OF.get(), std::slice::from_ref(lhs))?;
            let size_of_rhs = calls::mk_app_m(m, NAME_SIZE_OF.get(), std::slice::from_ref(rhs))?;
            let size_of_eq = lean_calls::lean::meta::app_builder::meta_mk_lt_(
                m,
                size_of_lhs.clone(),
                size_of_rhs,
            )?;
            let hlt = calls::mk_fresh_expr_mvar(
                m,
                size_of_eq,
                lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                names::anonymous(),
            )?;
            // `{ arith := true }`, the default simp set, no congruence theorems.
            let config = lean_calls::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
                .get()
                .clone()
                .with_arith(true);
            let simp_theorems =
                lean_calls::lean::meta::tactic::simp::attr::get_simp_theorems(m.inner_mut())?;
            let ctx = lean_calls::lean::meta::tactic::simp::types::mk_context(
                m,
                config,
                LArray::from_vec(vec![simp_theorems]),
                lean_calls::lean::meta::tactic::simp::simp_congr_theorems::INST_INHABITED_SIMP_CONGR_THEOREMS_DEFAULT
                    .get()
                    .clone(),
                lean_calls::lean::data::options::EMPTY.get().clone(),
            )?;
            let r = lean_calls::lean::meta::tactic::simp::main::simp_target(
                m,
                hlt.mvar_id().clone(),
                ctx,
                LArray::new(),
                lean_types::Option::none(),
                true,
                lean_calls::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                    .get()
                    .clone(),
            )?;
            if r.fst().get().is_some() {
                return Ok(false);
            }
            let size_of_fn = match size_of_lhs.view() {
                ExprView::App { r#fn, .. } => r#fn.clone(),
                _ => calls::default_expr(),
            };
            let symm = lean_calls::lean::meta::app_builder::mk_eq_symm(m, h.clone())?;
            let heq = lean_calls::lean::meta::app_builder::mk_congr_arg(m, size_of_fn, symm)?;
            let hlt_self = calls::mk_app_m(m, NAME_LT_OF_LT_OF_EQ.get(), &[hlt, heq])?;
            let hlt_irrefl = calls::mk_app_m(m, NAME_LT_IRREFL.get(), &[size_of_lhs])?;
            let ty = crate::meta::tactic::util::get_type(m, mvar_id)?;
            let pf = lean_calls::lean::meta::app_builder::mk_false_elim(
                m,
                ty,
                Expr::app(hlt_irrefl, hlt_self),
            )?;
            calls::assign(m, mvar_id, pf);
            trace(m, TRACE_ACYCLIC.get(), || m!("succeeded"))?;
            Ok(true)
        },
        |_, _| Ok(false),
    )
}

/// `mvarId.acyclic h`: closes the goal when `h` is an equation like `as = a :: as`.
pub fn acyclic(m: &mut MetaM<'_>, mvar_id: &MVarId, h: &Expr) -> MetaResult<bool> {
    m.with_mvar_context(mvar_id, |m| {
        let ty = m.infer_type(h.clone())?;
        let ty = lean_calls::lean::meta::basic::whnf_d(m, ty)?;
        trace(m, TRACE_ACYCLIC.get(), || m!("type: ", ty.clone()))?;
        // `type.eq?`.
        let args = ty.get_app_args();
        let is_eq = args.len() == 3
            && matches!(ty.get_app_fn().view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, NAME_EQ.get()));
        if !is_eq {
            return Ok(false);
        }
        let (lhs, rhs) = (args[1].clone(), args[2].clone());
        if is_target(m, &lhs, &rhs)? {
            go(m, mvar_id, h, &lhs, &rhs)
        } else if is_target(m, &rhs, &lhs)? {
            let h2 = lean_calls::lean::meta::app_builder::mk_eq_symm(m, h.clone())?;
            go(m, mvar_id, &h2, &rhs, &lhs)
        } else {
            Ok(false)
        }
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn acyclic(m: &mut MetaM<'_>, mvar_id: MVarId, h: Expr) -> MetaResult<bool> {
        crate::init_ports();
        super::acyclic(m, &mvar_id, &h)
    }
}
