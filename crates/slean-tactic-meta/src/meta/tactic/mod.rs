//! `Lean.Meta.Tactic.*` modules of the tactic-meta track.

pub mod aux_lemma;
// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
slean_version::if_ge_4_35! {
    slean_version::if_lt_4_37! {
        pub mod cbv;
    }
}
pub mod ext;
pub mod fun_ind;
pub mod independent_of;
pub mod r#try;
pub mod try_this;
