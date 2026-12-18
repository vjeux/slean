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
use crate::tactic_do::util::match_expr;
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

/// `Sym.isShared e`: whether `e` is already in the current `SymM` share table (so `shareCommon e`
/// returns `e` unchanged).
pub fn is_shared(s: &mut SymM<'_>, e: &Expr) -> bool {
    use lean_types::lean::meta::sym::alpha_share_common::AlphaShareCommonStateApi as _;
    let set = crate::sym::alpha_share_common_safe::Set::from_obj(s.state().share().set().clone());
    crate::sym::alpha_share_common_safe::find(&set, e).is_some()
}

/// `SpecTheorems.findSpecs database e`: the highest-priority spec of the database (not erased)
/// matching the program `e`, or every candidate when none matches, with the database updated: a
/// spec is internalized (its pattern hash-consed) the first time it is tried and stored back, so
/// later lookups find it in the share table.
pub fn spec_theorems_find_specs(
    s: &mut SymM<'_>,
    database: InternalSpecAttrSpecTheorems,
    e: &Expr,
) -> MetaResult<(
    Result<InternalSpecAttrSpecTheorem, Vec<InternalSpecAttrSpecTheorem>>,
    InternalSpecAttrSpecTheorems,
)> {
    let e = meta_s(s).instantiate_mvars(e.clone());
    let e = share_common(s, e)?;
    let specs: DiscrTree<Obj> = DiscrTree::from_obj(database.specs().clone().into_obj());
    // v4.33.1's `Sym.getMatch` reads no metavariable context (an empty one here).
    let mctx = crate::core::rt::imports::metavar_context_default();
    let candidates = crate::sym::simp::discr_tree::get_match(&mctx, &specs, &e);
    let mut candidates: Vec<InternalSpecAttrSpecTheorem> = candidates
        .iter()
        .map(|o| InternalSpecAttrSpecTheorem::from_obj(o.clone()))
        .filter(|spec| {
            !crate::tactic_do::do_::attr::spec_theorems_is_erased(&database, spec.proof())
        })
        .collect();
    if candidates.len() == 1 {
        return Ok((Ok(candidates.remove(0)), database));
    }
    // `insertionSort (·.priority > ·.priority)`: stable, as `sort_by` is.
    candidates.sort_by(|a, b| b.priority().cmp(a.priority()));
    let beq = lean_types::init::prelude::BEq::<Obj>::from_obj(
        crate::tactic_do::do_::attr::inst_beq_spec_theorem(),
    );
    let mut database = database;
    for spec in &candidates {
        // Match against the internalized pattern so its instance arguments are pointer-equal to
        // the program's.
        let mut spec = spec.clone();
        if !is_shared(s, spec.pattern().pattern()) {
            let pattern = pattern_share_common(s, spec.pattern())?;
            spec = spec.with_pattern(pattern);
            let d = crate::sym::simp::discr_tree::insert_pattern(
                beq.clone(),
                DiscrTree::<Obj>::from_obj(database.specs().clone().into_obj()),
                spec.pattern().clone(),
                spec.clone().into_obj(),
            );
            database = database.with_specs(DiscrTree::from_obj(d.into_obj()));
        }
        if crate::sym::pattern::pattern_match_q(s, spec.pattern(), &e, true)?.is_none() {
            continue;
        }
        return Ok((Ok(spec), database));
    }
    Ok((Err(candidates), database))
}

/// `extendWithSimpSpecs database simpThms`: the `@[spec]` database extended with the equational
/// lemmas registered through the `mvcgen_simp` side of `@[spec]` (simp theorem declarations, and
/// the equation lemmas of the definitions to unfold, stored or from `getEqnsFor?`); its erased
/// lemmas join the database's erased proofs.
pub fn extend_with_simp_specs(
    m: &mut MetaM<'_>,
    database: InternalSpecAttrSpecTheorems,
    simp_thms: &lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
) -> MetaResult<InternalSpecAttrSpecTheorems> {
    use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
    use lean_types::lean::meta::tactic::simp::simp_theorems::{
        Origin, OriginView, SimpTheorem, SimpTheoremApi, SimpTheoremsApi,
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
    let beq = lean_types::init::prelude::BEq::<Obj>::from_obj(
        crate::tactic_do::do_::attr::inst_beq_spec_theorem(),
    );
    let insert = |specs: &mut lean_types::lean::meta::discr_tree::types::DiscrTree<_>,
                  new_spec: InternalSpecAttrSpecTheorem| {
        let d = crate::sym::simp::discr_tree::insert_pattern(
            beq.clone(),
            DiscrTree::<Obj>::from_obj(specs.clone().into_obj()),
            new_spec.pattern().clone(),
            new_spec.into_obj(),
        );
        *specs = DiscrTree::from_obj(d.into_obj());
    };
    // Add simp spec theorems (equational lemmas registered via `@[spec]`).
    let post = crate::meta::discr_tree_util::values(&DiscrTree::<Obj>::from_obj(
        simp_thms.post().clone().into_obj(),
    ));
    for v in post.iter() {
        let simp_thm = SimpTheorem::from_obj(v.clone());
        let OriginView::Decl { decl_name, .. } = simp_thm.origin().view() else {
            continue;
        };
        let decl_name = decl_name.clone();
        match crate::tactic_do::do_::attr::mk_spec_theorem_from_simp_decl_q(
            m,
            &decl_name,
            simp_thm.priority(),
        ) {
            Ok(Some(new_spec)) => insert(&mut specs, new_spec),
            Ok(None) => {}
            Err(e) => {
                if crate::env::exception::is_interrupt(&e)
                    || crate::env::core_m::is_runtime(e.clone())
                {
                    return Err(e);
                }
                crate::core::rt::trace::trace(m, TRACE_VCGEN_DB.get(), || {
                    m!(
                        "Failed to add simp spec ",
                        decl_name.clone(),
                        ": ",
                        crate::env::exception::to_message_data(e.clone())
                    )
                })?;
            }
        }
    }
    // Add definitions to unfold (registered via `attribute [spec] foo`).
    let to_unfold = PersistentHashSet::<Name>::from_obj(simp_thms.to_unfold().clone());
    let mut names: Vec<Name> = to_unfold.fold(Vec::new(), |mut acc, n| {
        acc.push(n.clone());
        acc
    });
    // `toList`: the set's fold consing each name, so the reverse of the fold order.
    names.reverse();
    for decl_name in names {
        let stored = {
            use slean_rt::containers::phash_map::PersistentHashMapExt as _;
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, LArray<Name>>::from_obj(
                simp_thms.to_unfold_thms().clone(),
            )
            .find(&decl_name)
            .map(|a| a.iter().cloned().collect::<Vec<Name>>())
        };
        let eq_thms: Vec<Name> = match stored {
            Some(eq_thms) => eq_thms,
            None => {
                // No explicit equational theorems stored; generate them via `getEqnsFor?`.
                let Some(eq_thms) = crate::meta::eqns::get_eqns_for_q(m, &decl_name)? else {
                    continue;
                };
                eq_thms
            }
        };
        for eq_thm in eq_thms {
            match crate::tactic_do::do_::attr::mk_spec_theorem_from_simp_decl_q(
                m,
                &eq_thm,
                &Nat::small(1000),
            ) {
                Ok(Some(new_spec)) => insert(&mut specs, new_spec),
                Ok(None) => {}
                Err(e) => {
                    if crate::env::exception::is_interrupt(&e)
                        || crate::env::core_m::is_runtime(e.clone())
                    {
                        return Err(e);
                    }
                    crate::core::rt::trace::trace(m, TRACE_VCGEN_DB.get(), || {
                        m!(
                            "Failed to add unfold spec ",
                            decl_name.clone(),
                            "/",
                            eq_thm.clone(),
                            ": ",
                            crate::env::exception::to_message_data(e.clone())
                        )
                    })?;
                }
            }
        }
    }
    Ok(InternalSpecAttrSpecTheorems::mk(specs, erased.into_obj()))
}

tactic_do_name! {
    TRACE_VCGEN_DB = "Elab.Tactic.Do.vcgen",
}

pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.extendWithSimpSpecs", boxed)]
    pub fn extend_with_simp_specs(
        m: &mut MetaM<'_>,
        database: InternalSpecAttrSpecTheorems,
        simp_thms: &lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
    ) -> MetaResult<InternalSpecAttrSpecTheorems> {
        crate::tactic_do::util::init();
        super::extend_with_simp_specs(m, database, simp_thms)
    }

    #[lean_obj::lean_export(
        "Lean.Meta.Sym.isShared",
        boxed,
        red_arg(x0 borrowed, x2 borrowed, void),
        red_arg_boxed
    )]
    pub fn is_shared(s: &mut SymM<'_>, e: &Expr) -> MetaResult<bool> {
        Ok(super::is_shared(s, e))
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
        database: InternalSpecAttrSpecTheorems,
        e: Expr,
    ) -> MetaResult<
        Prod<
            lean_types::init::prelude::Except<
                LArray<InternalSpecAttrSpecTheorem>,
                InternalSpecAttrSpecTheorem,
            >,
            InternalSpecAttrSpecTheorems,
        >,
    > {
        use lean_types::init::prelude::{Except, ExceptApi as _};
        let (r, database) = super::spec_theorems_find_specs(s, database, &e)?;
        let r = match r {
            Ok(thm) => Except::ok(thm),
            Err(thms) => Except::error(LArray::from_vec(thms)),
        };
        Ok(Prod::new(r, database))
    }

    #[allow(dead_code)]
    fn _unused(_: Nat) {}
}
