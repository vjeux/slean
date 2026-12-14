//! `Lean.Elab.Tactic.*` (minus Grind and the bv_decide core).

pub mod as_aux_lemma;
pub mod basic;
pub mod builtin_tactic;
// spec 036: the bv_decide frontend (on v4.35's SymM BVDecide) and Cbv are held on <= v4.34 and left out there.
slean_version::if_ge_4_35! {
    pub mod bv_decide;
    pub mod cbv;
}
pub mod change;
pub mod config_elabs;
pub mod congr;
pub mod conv;
pub mod decide;
pub mod delta;
pub mod discr_tree_key;
pub mod doc;
pub mod elab_term;
pub mod expose_names;
pub mod ext;
pub mod false_or_by_contra;
pub mod generalize;
pub mod guard;
pub mod induction;
pub mod injection;
pub mod lets;
pub mod library_search;
pub mod location;
pub mod r#match;
pub mod monotonicity;
pub mod norm_cast;
pub mod omega;
pub mod rcases;
pub mod rename_inaccessibles;
pub mod repeat;
pub mod rewrite;
pub mod rfl;
pub mod show;
pub mod show_term;
pub mod simp;
pub mod solve_by_elim;
pub mod split;
pub mod symm;
pub mod unfold;
