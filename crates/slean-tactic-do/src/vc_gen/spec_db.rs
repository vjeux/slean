//! `Lean.Elab.Tactic.VCGen.SpecDB` (`Lean/Elab/Tactic/VCGen/SpecDB.lean`): the operations `vcgen`
//! needs on the spec database: sharing a pattern, instantiating a spec to `pre ⊑ wp …` form, and
//! looking up the specs of a program.
//!
//! Stays compiled: `addSimpSpecs` (folds over the simp set's persistent containers).

use super::handles::meta_s;
use crate::do_::attr::{Instantiated, spec_proof_instantiate, triple_to_wp_proof_q};
use crate::do_::conjunctive_pre::match_expr;
use crate::name;
use lean_obj::{LArray, Nat, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::r#do::attr::{
    SpecTheoremKindView, VCGenSpecAttrSpecProofView, VCGenSpecAttrSpecTheorem,
    VCGenSpecAttrSpecTheoremApi, VCGenSpecAttrSpecTheorems, VCGenSpecAttrSpecTheoremsApi,
};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::lean::meta::sym::pattern::{Pattern, PatternApi};
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use slean_core::m;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;
use slean_sym::sym_m::share_common;
use slean_tactic::calls;
use slean_tactic::meta::tactic::util::throw_error;

name! { EQ = "Eq" }

/// `Pattern.shareCommon p`: the pattern's expressions internalized into the `SymM` share table.
pub fn pattern_share_common(s: &mut SymM<'_>, p: &Pattern) -> MetaResult<Pattern> {
    let pattern = share_common(s, p.pattern().clone())?;
    let mut var_types = Vec::with_capacity(p.var_types().len());
    for t in p.var_types().iter() {
        var_types.push(share_common(s, t.clone())?);
    }
    Ok(p.clone()
        .with_pattern(pattern)
        .with_var_types(LArray::from_vec(var_types)))
}

/// `SpecTheorem.instantiate specThm`: the spec's proof instantiated, a `Triple`/`⊑ wp` spec
/// normalized to `pre ⊑ wp …`, a function-level equation applied to fresh arguments.
pub fn spec_theorem_instantiate(
    m: &mut MetaM<'_>,
    spec_thm: &VCGenSpecAttrSpecTheorem,
) -> MetaResult<Instantiated> {
    let (xs, bs, prf, ty) = spec_proof_instantiate(m, spec_thm.proof())?;
    let eta_args = match spec_thm.kind().view() {
        SpecTheoremKindView::Simp { eta_args } => eta_args.clone(),
        _ => {
            let Some((prf, ty)) = triple_to_wp_proof_q(m, &prf, &ty)? else {
                return throw_error(
                    m,
                    m!(
                        "expected `Triple` or `⊑ wp` specification, got",
                        slean_core::rt::message::indent_expr(&ty)
                    ),
                );
            };
            return Ok((xs, bs, prf, ty));
        }
    };
    if eta_args.to_small() == Some(0) {
        return Ok((xs, bs, prf, ty));
    }
    let Some(args) = match_expr(&ty, EQ.get(), 3) else {
        return Ok((xs, bs, prf, ty));
    };
    let eq_alpha = args[0].clone();
    let (extra_xs, extra_bs, _) =
        m.with_reducible(|m| calls::forall_meta_bounded_telescope(m, eq_alpha, eta_args))?;
    let mut prf = prf;
    for x in &extra_xs {
        prf = lean_calls::lean::meta::app_builder::mk_congr_fun(m, prf, x.clone())?;
    }
    let ty = m.infer_type(prf.clone())?;
    let mut xs = xs;
    xs.extend(extra_xs);
    let mut bs = bs;
    bs.extend(extra_bs);
    Ok((xs, bs, prf, ty))
}

/// `SpecTheorem.global? specThm`: the declaration of a global spec.
pub fn spec_theorem_global_q(spec_thm: &VCGenSpecAttrSpecTheorem) -> Option<Name> {
    match spec_thm.proof().view() {
        VCGenSpecAttrSpecProofView::Global { decl_name } => Some(decl_name.clone()),
        _ => None,
    }
}

/// `SpecTheorems.findSpecs database e`: the specs the database holds for the program `e`, not
/// erased, by descending priority.
pub fn spec_theorems_find_specs(
    s: &mut SymM<'_>,
    database: &VCGenSpecAttrSpecTheorems,
    e: &Expr,
) -> MetaResult<Vec<VCGenSpecAttrSpecTheorem>> {
    let e = meta_s(s).instantiate_mvars(e.clone());
    let e = share_common(s, e)?;
    let mctx = meta_s(s).mctx();
    let specs: DiscrTree<Obj> = DiscrTree::from_obj(database.specs().clone().into_obj());
    let candidates = slean_sym::simp::discr_tree::get_match(&mctx, &specs, &e);
    let mut candidates: Vec<VCGenSpecAttrSpecTheorem> = candidates
        .iter()
        .map(|o| VCGenSpecAttrSpecTheorem::from_obj(o.clone()))
        .filter(|spec| {
            !lean_calls::lean::elab::tactic::r#do::attr::spec_theorems_is_erased(
                database,
                spec.proof(),
            )
        })
        .collect();
    // `insertionSort (·.priority > ·.priority)`: stable, as `sort_by` is.
    candidates.sort_by(|a, b| b.priority().cmp(a.priority()));
    Ok(candidates)
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;
    use lean_types::{Boxed, Option as LOption, Prod};

    pub fn pattern_share_common(s: &mut SymM<'_>, p: Pattern) -> MetaResult<Pattern> {
        super::pattern_share_common(s, &p)
    }

    pub fn spec_theorem_instantiate(
        m: &mut MetaM<'_>,
        spec_thm: VCGenSpecAttrSpecTheorem,
    ) -> MetaResult<
        Prod<
            LArray<Expr>,
            Prod<LArray<Boxed<lean_types::lean::expr::BinderInfo>>, Prod<Expr, Expr>>,
        >,
    > {
        crate::util::init();
        let (xs, bs, p, t) = super::spec_theorem_instantiate(m, &spec_thm)?;
        Ok(Prod::new(
            LArray::from_vec(xs),
            Prod::new(
                LArray::from_vec(bs.into_iter().map(Boxed::new).collect()),
                Prod::new(p, t),
            ),
        ))
    }

    pub fn spec_theorem_global_q(spec_thm: VCGenSpecAttrSpecTheorem) -> LOption<Name> {
        LOption::from_option(super::spec_theorem_global_q(&spec_thm))
    }

    pub fn spec_theorems_find_specs(
        s: &mut SymM<'_>,
        database: &VCGenSpecAttrSpecTheorems,
        e: Expr,
    ) -> MetaResult<LArray<VCGenSpecAttrSpecTheorem>> {
        Ok(LArray::from_vec(super::spec_theorems_find_specs(
            s, database, &e,
        )?))
    }

    #[allow(dead_code)]
    fn _unused(_: Nat) {}
}
