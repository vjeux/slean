//! `Lean.Elab.Tactic.Do.Internal.VCGen.SpecDB` (`Lean/Elab/Tactic/Do/Internal/VCGen/SpecDB.lean`): the operations `vcgen`
//! needs on the spec database: sharing a pattern, instantiating a spec to `pre ⊑ wp …` form, and
//! looking up the specs of a program.

use super::handles::meta_s;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::sym::sym_m::share_common;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic_do::do_::attr::{Instantiated, spec_proof_instantiate, triple_to_wp_proof_q};
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do_name;
use lean_obj::{LArray, Nat, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::r#do::attr::{
    InternalSpecAttrSpecProofView, InternalSpecAttrSpecTheorem, InternalSpecAttrSpecTheoremApi,
    InternalSpecAttrSpecTheorems, InternalSpecAttrSpecTheoremsApi, SpecTheoremKindView,
};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::lean::meta::sym::pattern::{Pattern, PatternApi};
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;

tactic_do_name! { EQ = "Eq" }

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
    spec_thm: &InternalSpecAttrSpecTheorem,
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
                        crate::core::rt::message::indent_expr(&ty)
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
        prf = crate::meta::app_builder::exports::mk_congr_fun(m, prf, x.clone())?;
    }
    let ty = m.infer_type(prf.clone())?;
    let mut xs = xs;
    xs.extend(extra_xs);
    let mut bs = bs;
    bs.extend(extra_bs);
    Ok((xs, bs, prf, ty))
}

/// `SpecTheorem.global? specThm`: the declaration of a global spec.
pub fn spec_theorem_global_q(spec_thm: &InternalSpecAttrSpecTheorem) -> Option<Name> {
    match spec_thm.proof().view() {
        InternalSpecAttrSpecProofView::Global { decl_name } => Some(decl_name.clone()),
        _ => None,
    }
}

/// `SpecTheorems.findSpecs database e`: the specs the database holds for the program `e`, not
/// erased, by descending priority.
pub fn spec_theorems_find_specs(
    s: &mut SymM<'_>,
    database: &InternalSpecAttrSpecTheorems,
    e: &Expr,
) -> MetaResult<Vec<InternalSpecAttrSpecTheorem>> {
    let e = meta_s(s).instantiate_mvars(e.clone());
    let e = share_common(s, e)?;
    let mctx = meta_s(s).mctx();
    let specs: DiscrTree<Obj> = DiscrTree::from_obj(database.specs().clone().into_obj());
    let candidates = crate::sym::simp::discr_tree::get_match(&mctx, &specs, &e);
    let mut candidates: Vec<InternalSpecAttrSpecTheorem> = candidates
        .iter()
        .map(|o| InternalSpecAttrSpecTheorem::from_obj(o.clone()))
        .filter(|spec| {
            !crate::tactic_do::do_::attr::spec_theorems_is_erased(database, spec.proof())
        })
        .collect();
    // `insertionSort (·.priority > ·.priority)`: stable, as `sort_by` is.
    candidates.sort_by(|a, b| b.priority().cmp(a.priority()));
    Ok(candidates)
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
/// `addSimpSpecs database simpThms`: the spec database extended with the specs a `vcgen [...]`
/// call's simp-style arguments contribute (`simpSpecTheorems` over the simp set's post-rewrite
/// lemmas and definitions to unfold); its erased lemmas join the database's erased proofs.
pub fn add_simp_specs(
    m: &mut MetaM<'_>,
    database: InternalSpecAttrSpecTheorems,
    simp_thms: &lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
) -> MetaResult<InternalSpecAttrSpecTheorems> {
    use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
    use lean_types::lean::meta::tactic::simp::simp_theorems::{
        Origin, SimpEntry, SimpEntryApi, SimpTheorem, SimpTheoremApi, SimpTheoremsApi,
    };
    use slean_rt::containers::phash_set::PersistentHashSetExt;
    let mut specs = database.specs().clone();
    // Erased entries are still inserted into `specs` below; `findSpecs` filters them out at lookup
    // time.
    let simp_erased = PersistentHashSet::<Origin>::from_obj(simp_thms.erased().clone());
    let erased =
        simp_erased.fold(
            PersistentHashSet::<
                lean_types::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecProof,
            >::from_obj(database.erased().clone()),
            |acc, o| match crate::tactic_do::do_::attr::spec_proof_of_origin(o) {
                Some(p) => acc.insert(p),
                None => acc,
            },
        );
    // Only post-rewrite simp lemmas become specs, so a `↓`-marked (pre-rewrite) argument is dropped.
    let pre = crate::meta::discr_tree_util::values(&DiscrTree::<Obj>::from_obj(
        simp_thms.pre().clone().into_obj(),
    ));
    for v in pre.iter() {
        let simp_thm = SimpTheorem::from_obj(v.clone());
        crate::core::rt::log::log_warning(
            m,
            m!(
                "`vcgen` uses only post-rewrite simp lemmas as specs; ignoring the pre-rewrite lemma `",
                crate::simp::simp_theorems::exports::origin_key(simp_thm.origin()),
                "`."
            ),
        )?;
    }
    // `mkSimpContext` splits a bracketed definition into its equations (in `post`) and a `toUnfold`
    // entry; both go back to `simpSpecTheorems` as the `SimpEntry`s the definition would produce.
    let post = crate::meta::discr_tree_util::values(&DiscrTree::<Obj>::from_obj(
        simp_thms.post().clone().into_obj(),
    ));
    let mut entries: Vec<SimpEntry> = post
        .iter()
        .map(|v| SimpEntry::thm(SimpTheorem::from_obj(v.clone())))
        .collect();
    // `toUnfold.toList`: the set's fold consing each name, so the reverse of the fold order.
    let to_unfold = PersistentHashSet::<Name>::from_obj(simp_thms.to_unfold().clone());
    let mut names: Vec<Name> = to_unfold.fold(Vec::new(), |mut acc, n| {
        acc.push(n.clone());
        acc
    });
    names.reverse();
    entries.extend(names.into_iter().map(SimpEntry::to_unfold));
    let beq = lean_types::init::prelude::BEq::<Obj>::from_obj(
        crate::tactic_do::do_::attr::inst_beq_spec_theorem(),
    );
    for new_spec in crate::tactic_do::do_::attr::simp_spec_theorems(
        m,
        &entries,
        &crate::tactic_do::do_::attr::unfold_spec_prio(),
    )? {
        let d = crate::sym::simp::discr_tree::insert_pattern(
            beq.clone(),
            DiscrTree::<Obj>::from_obj(specs.into_obj()),
            new_spec.pattern().clone(),
            new_spec.clone().into_obj(),
        );
        specs = DiscrTree::from_obj(d.into_obj());
    }
    Ok(InternalSpecAttrSpecTheorems::mk(specs, erased.into_obj()))
}

pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.addSimpSpecs", boxed)]
    pub fn add_simp_specs(
        m: &mut MetaM<'_>,
        database: InternalSpecAttrSpecTheorems,
        simp_thms: &lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
    ) -> MetaResult<InternalSpecAttrSpecTheorems> {
        crate::tactic_do::util::init();
        super::add_simp_specs(m, database, simp_thms)
    }
    use lean_types::{Boxed, Option as LOption, Prod};

    #[lean_obj::lean_export("Lean.Meta.Sym.Pattern.shareCommon", boxed)]
    pub fn pattern_share_common(s: &mut SymM<'_>, p: Pattern) -> MetaResult<Pattern> {
        super::pattern_share_common(s, &p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.SpecAttr.SpecTheorem.instantiate", boxed)]
    pub fn spec_theorem_instantiate(
        m: &mut MetaM<'_>,
        spec_thm: InternalSpecAttrSpecTheorem,
    ) -> MetaResult<
        Prod<
            LArray<Expr>,
            Prod<LArray<Boxed<lean_types::lean::expr::BinderInfo>>, Prod<Expr, Expr>>,
        >,
    > {
        crate::tactic_do::util::init();
        let (xs, bs, p, t) = super::spec_theorem_instantiate(m, &spec_thm)?;
        Ok(Prod::new(
            LArray::from_vec(xs),
            Prod::new(
                LArray::from_vec(bs.into_iter().map(Boxed::new).collect()),
                Prod::new(p, t),
            ),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.SpecAttr.SpecTheorem.global?")]
    pub fn spec_theorem_global_q(spec_thm: InternalSpecAttrSpecTheorem) -> LOption<Name> {
        LOption::from_option(super::spec_theorem_global_q(&spec_thm))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.SpecAttr.SpecTheorems.findSpecs", boxed)]
    pub fn spec_theorems_find_specs(
        s: &mut SymM<'_>,
        database: &InternalSpecAttrSpecTheorems,
        e: Expr,
    ) -> MetaResult<LArray<InternalSpecAttrSpecTheorem>> {
        Ok(LArray::from_vec(super::spec_theorems_find_specs(
            s, database, &e,
        )?))
    }

    #[allow(dead_code)]
    fn _unused(_: Nat) {}
}
