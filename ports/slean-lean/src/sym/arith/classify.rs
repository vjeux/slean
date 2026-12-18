//! Port of Lean v4.35.0's `src/Lean/Meta/Sym/Arith/Classify.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): classifying a type's algebraic structure (commutative ring,
//! non-commutative ring, commutative semiring through its envelope ring, non-commutative
//! semiring), the results recorded in the arithmetic state.
//!
//! Safe code over lean-types handles; its C entries
//! are generated (by its `#[lean_export]` attributes).

use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::arith::eval_num::eval_nat_q;
use crate::sym::arith::types::{get_arith_state, modify_arith_state};
use crate::sym::sym_m::{report_issue_if_verbose, share_common, with_new_mctx_depth_sym};
use crate::sym::synth_instance::synth_instance_q;
use lean_obj::{LArray, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::arith::types::{
    ClassifyResult, ClassifyResultView, CommRing, CommSemiring, Ring, Semiring,
};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::SymM;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

type Res<T> = Result<T, Exception>;

name! {
    NAT = "Nat",
    IS_CHAR_P = "Lean.Grind.IsCharP",
    NAT_MODULE = "Lean.Grind.NatModule",
    NO_NAT_ZERO_DIVISORS = "Lean.Grind.NoNatZeroDivisors",
    COMM_RING_TO_RING = "Lean.Grind.CommRing.toRing",
    RING_TO_SEMIRING = "Lean.Grind.Ring.toSemiring",
    COMM_RING_TO_COMM_SEMIRING = "Lean.Grind.CommRing.toCommSemiring",
    COMM_RING = "Lean.Grind.CommRing",
    RING = "Lean.Grind.Ring",
    SEMIRING = "Lean.Grind.Semiring",
    COMM_SEMIRING = "Lean.Grind.CommSemiring",
    FIELD = "Lean.Grind.Field",
    OF_SEMIRING_Q = "Lean.Grind.Ring.OfSemiring.Q",
    COMM_SEMIRING_TO_SEMIRING = "Lean.Grind.CommSemiring.toSemiring",
}

/// `mkConst n [u]`.
fn c(n: &Name, u: &Level) -> Expr {
    Expr::r#const(
        n.clone(),
        lean_types::List::cons(u.clone(), lean_types::List::nil()),
    )
}

/// `mkApp f a₁ … aₙ`.
fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `getDecLevel type` (`MetaM`).
fn get_dec_level(s: &mut SymM<'_>, ty: &Expr) -> Res<Level> {
    crate::meta::dec_level::get_dec_level(s.inner_mut(), ty)
}

/// `Sym.synthInstance? type` as a Rust option.
fn synth(s: &mut SymM<'_>, ty: Expr) -> Res<Option<Expr>> {
    Ok(synth_instance_q(s, ty)?.get().cloned())
}

/// A Rust option as a Lean one.
fn lopt<T: Value + Clone>(o: Option<T>) -> LOption<T> {
    LOption::from_option(o)
}

/// `getIsCharInst? u type semiringInst` (private): the `IsCharP` instance of the semiring and
/// its characteristic.
fn get_is_char_inst_q(
    s: &mut SymM<'_>,
    u: &Level,
    ty: &Expr,
    semiring_inst: &Expr,
) -> Res<Option<(Expr, Nat)>> {
    with_new_mctx_depth_sym(s, |s| {
        let n = crate::meta::imports::mk_fresh_expr_mvar(
            s.inner_mut(),
            Some(Expr::r#const(NAT.get().clone(), lean_types::List::nil())),
            MetavarKind::Natural,
            Name::anonymous(),
        )?;
        let char_type = app(c(IS_CHAR_P.get(), u), &[ty, semiring_inst, &n]);
        let Some(char_inst) = synth(s, char_type)? else {
            return Ok(None);
        };
        let n = s.inner_mut().instantiate_mvars(n);
        let Some(n) = eval_nat_q(s, &n)? else {
            return Ok(None);
        };
        Ok(Some((char_inst, n)))
    })
}

/// `getNoZeroDivInst? u type` (private): the `NoNatZeroDivisors` instance of `type`'s
/// `NatModule`.
fn get_no_zero_div_inst_q(s: &mut SymM<'_>, u: &Level, ty: &Expr) -> Res<Option<Expr>> {
    let nat_module_type = app(c(NAT_MODULE.get(), u), &[ty]);
    let Some(nat_module_inst) = synth(s, nat_module_type)? else {
        return Ok(None);
    };
    let no_zero_div_type = app(c(NO_NAT_ZERO_DIVISORS.get(), u), &[ty, &nat_module_inst]);
    synth(s, no_zero_div_type)
}

/// `Ring.mk id type u ringInst semiringInst charInst?` with every function field `none`.
fn ring_mk(
    id: Nat,
    ty: Expr,
    u: Level,
    ring_inst: Expr,
    semiring_inst: Expr,
    char_inst: Option<(Expr, Nat)>,
) -> Ring {
    Ring::mk(
        id,
        ty,
        u,
        ring_inst,
        semiring_inst,
        lopt(char_inst.map(|(e, n)| lean_types::Prod::new(e, n))),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
    )
}

/// `tryCommRing? type` (private): a `CommRing` instance of `type`.
fn try_comm_ring_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let u = get_dec_level(s, ty)?;
    let comm_ring = app(c(COMM_RING.get(), &u), &[ty]);
    let Some(comm_ring_inst) = synth(s, comm_ring)? else {
        return Ok(None);
    };
    let ring_inst = app(c(COMM_RING_TO_RING.get(), &u), &[ty, &comm_ring_inst]);
    let semiring_inst = app(c(RING_TO_SEMIRING.get(), &u), &[ty, &ring_inst]);
    let comm_semiring_inst = app(
        c(COMM_RING_TO_COMM_SEMIRING.get(), &u),
        &[ty, &semiring_inst],
    );
    let char_inst = get_is_char_inst_q(s, &u, ty, &semiring_inst)?;
    let no_zero_div_inst = get_no_zero_div_inst_q(s, &u, ty)?;
    let field_inst = synth(s, app(c(FIELD.get(), &u), &[ty]))?;
    let id = Nat::from_u64(get_arith_state(s)?.rings().len() as u64);
    let ring = CommRing::mk(
        ring_mk(
            id.clone(),
            ty.clone(),
            u,
            ring_inst,
            semiring_inst,
            char_inst,
        ),
        LOption::none(),
        LOption::none(),
        comm_semiring_inst,
        comm_ring_inst,
        lopt(no_zero_div_inst),
        lopt(field_inst),
    );
    modify_arith_state(s, |st| {
        let rings = st.rings().clone().push(ring);
        st.with_rings(rings)
    });
    Ok(Some(id))
}

/// `tryNonCommRing? type` (private): a `Ring` instance of `type`.
fn try_non_comm_ring_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let u = get_dec_level(s, ty)?;
    let ring = app(c(RING.get(), &u), &[ty]);
    let Some(ring_inst) = synth(s, ring)? else {
        return Ok(None);
    };
    let semiring_inst = app(c(RING_TO_SEMIRING.get(), &u), &[ty, &ring_inst]);
    let char_inst = get_is_char_inst_q(s, &u, ty, &semiring_inst)?;
    let id = Nat::from_u64(get_arith_state(s)?.nc_rings().len() as u64);
    let r = ring_mk(
        id.clone(),
        ty.clone(),
        u,
        ring_inst,
        semiring_inst,
        char_inst,
    );
    modify_arith_state(s, |st| {
        let v = st.nc_rings().clone().push(r);
        st.with_nc_rings(v)
    });
    Ok(Some(id))
}

type ClassifyCache = PersistentHashMap<ExprPtr, ClassifyResult>;

/// The cached classification of `type`.
fn cached_classify(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<ClassifyResult>> {
    let st = get_arith_state(s)?;
    Ok(ClassifyCache::cast_ref(st.type_classify())
        .find(&ExprPtr::mk(ty.clone()))
        .cloned())
}

/// The classification of `type` recorded.
fn cache_classify(s: &mut SymM<'_>, ty: &Expr, r: ClassifyResult) {
    modify_arith_state(s, |st| {
        let m =
            ClassifyCache::from_obj(st.type_classify().clone()).insert(ExprPtr::mk(ty.clone()), r);
        st.with_type_classify(m.into_obj())
    });
}

/// `tryCacheAndCommRing? type` (private): `tryCommRing?`, cached.
fn try_cache_and_comm_ring_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    if let Some(r) = cached_classify(s, ty)? {
        return Ok(match r.view() {
            ClassifyResultView::CommRing { id } => Some(id.clone()),
            _ => None,
        });
    }
    let id = try_comm_ring_q(s, ty)?;
    let r = match &id {
        None => ClassifyResult::none(),
        Some(id) => ClassifyResult::comm_ring(id.clone()),
    };
    cache_classify(s, ty, r);
    Ok(id)
}

/// `tryCommSemiring? type` (private): a `CommSemiring` instance of `type`, with its envelope
/// ring.
fn try_comm_semiring_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let u = get_dec_level(s, ty)?;
    let comm_semiring = app(c(COMM_SEMIRING.get(), &u), &[ty]);
    let Some(comm_semiring_inst) = synth(s, comm_semiring)? else {
        return Ok(None);
    };
    let semiring_inst = app(
        c(COMM_SEMIRING_TO_SEMIRING.get(), &u),
        &[ty, &comm_semiring_inst],
    );
    let q0 = app(c(OF_SEMIRING_Q.get(), &u), &[ty, &semiring_inst]);
    let q0 = crate::sym::canon::sym_canon(s, q0)?;
    let q = share_common(s, q0)?;
    // The envelope `Q` type must be classifiable as a CommRing.
    let Some(ring_id) = try_cache_and_comm_ring_q(s, &q)? else {
        let msg = crate::m!(
            "unexpected failure initializing ring",
            crate::core::rt::message::indent_expr(&q)
        );
        report_issue_if_verbose(s, msg)?;
        return Ok(None);
    };
    let id = Nat::from_u64(get_arith_state(s)?.semirings().len() as u64);
    let sr = CommSemiring::mk(
        Semiring::mk(
            id.clone(),
            ty.clone(),
            u,
            semiring_inst,
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        ),
        ring_id.clone(),
        comm_semiring_inst,
        LOption::none(),
        LOption::none(),
    );
    modify_arith_state(s, |st| {
        let v = st.semirings().clone().push(sr);
        st.with_semirings(v)
    });
    // Link the envelope ring back to this semiring.
    let rid = ring_id.to_u64().map_or(usize::MAX, |v| v as usize);
    let sid = id.clone();
    modify_arith_state(s, |st| {
        let mut rings: Vec<CommRing> = st.rings().iter().cloned().collect();
        if let Some(r) = rings.get_mut(rid) {
            *r = r.clone().with_semiring_id_q(LOption::some(sid));
        }
        st.with_rings(LArray::from_vec(rings))
    });
    Ok(Some(id))
}

/// `tryNonCommSemiring? type` (private): a `Semiring` instance of `type`.
fn try_non_comm_semiring_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let u = get_dec_level(s, ty)?;
    let semiring = app(c(SEMIRING.get(), &u), &[ty]);
    let Some(semiring_inst) = synth(s, semiring)? else {
        return Ok(None);
    };
    let id = Nat::from_u64(get_arith_state(s)?.nc_semirings().len() as u64);
    let sr = Semiring::mk(
        id.clone(),
        ty.clone(),
        u,
        semiring_inst,
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
    );
    modify_arith_state(s, |st| {
        let v = st.nc_semirings().clone().push(sr);
        st.with_nc_semirings(v)
    });
    Ok(Some(id))
}

/// `classify? type`: the algebraic structure of `type`, cached (failures as `.none`).
pub fn classify_q(s: &mut SymM<'_>, ty: &Expr) -> Res<ClassifyResult> {
    if let Some(r) = cached_classify(s, ty)? {
        return Ok(r);
    }
    let r = classify_go(s, ty)?;
    cache_classify(s, ty, r.clone());
    Ok(r)
}

/// `classify?.go`: the strongest structure first (CommRing > Ring > CommSemiring > Semiring).
fn classify_go(s: &mut SymM<'_>, ty: &Expr) -> Res<ClassifyResult> {
    Ok(if let Some(id) = try_comm_ring_q(s, ty)? {
        ClassifyResult::comm_ring(id)
    } else if let Some(id) = try_non_comm_ring_q(s, ty)? {
        ClassifyResult::non_comm_ring(id)
    } else if let Some(id) = try_comm_semiring_q(s, ty)? {
        ClassifyResult::comm_semiring(id)
    } else if let Some(id) = try_non_comm_semiring_q(s, ty)? {
        ClassifyResult::non_comm_semiring(id)
    } else {
        ClassifyResult::none()
    })
}

// ----- C entries (the compiled signatures' argument forms)

/// `classify? type`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.classify?", boxed)]
pub fn entry_classify_q(s: &mut SymM<'_>, ty: Expr) -> Res<ClassifyResult> {
    classify_q(s, &ty)
}

/// The private helpers' entries: the all-Rust link needs them from Rust.
pub mod helper_entries {
    use super::*;

    /// `getIsCharInst? u type semiringInst`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Sym.Arith.Classify.0.Lean.Meta.Sym.Arith.getIsCharInst?",
        boxed
    )]
    pub fn get_is_char_inst_q(
        s: &mut SymM<'_>,
        u: Level,
        ty: Expr,
        semiring_inst: Expr,
    ) -> Res<LOption<lean_types::Prod<Expr, Nat>>> {
        Ok(lopt(
            super::get_is_char_inst_q(s, &u, &ty, &semiring_inst)?
                .map(|(e, n)| lean_types::Prod::new(e, n)),
        ))
    }

    /// `getNoZeroDivInst? u type`.
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Classify.0.Lean.Meta.Sym.Arith.getNoZeroDivInst?", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn get_no_zero_div_inst_q(s: &mut SymM<'_>, u: Level, ty: Expr) -> Res<LOption<Expr>> {
        Ok(lopt(super::get_no_zero_div_inst_q(s, &u, &ty)?))
    }

    /// `tryCommRing? type`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Sym.Arith.Classify.0.Lean.Meta.Sym.Arith.tryCommRing?",
        boxed
    )]
    pub fn try_comm_ring_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_comm_ring_q(s, &ty)?))
    }

    /// `tryNonCommRing? type`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Sym.Arith.Classify.0.Lean.Meta.Sym.Arith.tryNonCommRing?",
        boxed
    )]
    pub fn try_non_comm_ring_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_non_comm_ring_q(s, &ty)?))
    }

    /// `tryCacheAndCommRing? type`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Sym.Arith.Classify.0.Lean.Meta.Sym.Arith.tryCacheAndCommRing?",
        boxed
    )]
    pub fn try_cache_and_comm_ring_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_cache_and_comm_ring_q(s, &ty)?))
    }

    /// `tryCommSemiring? type`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Sym.Arith.Classify.0.Lean.Meta.Sym.Arith.tryCommSemiring?",
        boxed
    )]
    pub fn try_comm_semiring_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_comm_semiring_q(s, &ty)?))
    }

    /// `tryNonCommSemiring? type`.
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Classify.0.Lean.Meta.Sym.Arith.tryNonCommSemiring?", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn try_non_comm_semiring_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_non_comm_semiring_q(s, &ty)?))
    }

    /// `classify?.go` (over `classify?`'s `type`).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Sym.Arith.Classify.0.Lean.Meta.Sym.Arith.classify?.go",
        boxed
    )]
    pub fn classify_go(s: &mut SymM<'_>, ty: Expr) -> Res<ClassifyResult> {
        super::classify_go(s, &ty)
    }
}
