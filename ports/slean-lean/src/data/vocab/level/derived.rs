//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_obj::Value as _;
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use lean_types::prelude::*;

lean_types::lean_items! {
/// `Lean.instInhabitedLevel.default`.
#[lean_obj::lean_export("Lean.instInhabitedLevel.default", module = "Lean.Level")]
pub fn lean_inst_inhabited_level_default() -> lean_types::lean::level::Level {
    <lean_types::lean::level::Level as Inhabited>::default_value()
}
/// `Lean.instInhabitedLevel`: its default (a one-field class is its field).
#[lean_obj::lean_export("Lean.instInhabitedLevel", module = "Lean.Level")]
pub fn lean_inst_inhabited_level() -> lean_types::init::prelude::Inhabited<lean_types::lean::level::Level> {
    <lean_types::init::prelude::Inhabited<lean_types::lean::level::Level> as lean_types::init::prelude::InhabitedApi<lean_types::lean::level::Level>>::mk(
        <lean_types::lean::level::Level as Inhabited>::default_value())
}
/// `Lean.instReprLevel.repr`.
#[lean_obj::lean_export("Lean.instReprLevel.repr", boxed)]
pub fn lean_inst_repr_level_repr(x: lean_types::lean::level::Level,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.instReprLevel.repr`.
    pap fn lean_inst_repr_level_closure() -> lean_obj::closure::Closure = "l_Lean_instReprLevel_repr___boxed" / 2;
}
/// `Lean.instReprLevel`: the closure over its one method.
#[lean_obj::lean_export("Lean.instReprLevel", module = "Lean.Level")]
pub fn lean_inst_repr_level() -> lean_types::init::data::repr::Repr<lean_types::lean::level::Level> {
    <lean_types::init::data::repr::Repr<lean_types::lean::level::Level> as lean_types::init::data::repr::ReprApi<lean_types::lean::level::Level>>::mk(
        lean_obj::Value::into_obj(lean_inst_repr_level_closure()))
}
/// `Lean.instReprLevelMVarId.repr`.
#[lean_obj::lean_export("Lean.instReprLevelMVarId.repr", boxed, red_arg(x0))]
pub fn lean_inst_repr_level_mvar_id_repr(x: lean_types::lean::level::LevelMVarId,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    lean_types::derive_hand::level_mvar_id_derived_repr::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.instReprLevelMVarId.repr`.
    pap fn lean_inst_repr_level_mvar_id_closure() -> lean_obj::closure::Closure = "l_Lean_instReprLevelMVarId_repr___boxed" / 2;
}
/// `Lean.instReprLevelMVarId`: the closure over its one method.
#[lean_obj::lean_export("Lean.instReprLevelMVarId", module = "Lean.Level")]
pub fn lean_inst_repr_level_mvar_id() -> lean_types::init::data::repr::Repr<lean_types::lean::level::LevelMVarId> {
    <lean_types::init::data::repr::Repr<lean_types::lean::level::LevelMVarId> as lean_types::init::data::repr::ReprApi<lean_types::lean::level::LevelMVarId>>::mk(
        lean_obj::Value::into_obj(lean_inst_repr_level_mvar_id_closure()))
}
lean_types::lean_elim! {
    /// `Lean.Level.max.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.max.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_max_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Level.param.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.param.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_param_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Level.succ.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.succ.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_succ_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Level.zero.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.zero.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_zero_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Level.mvar.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.mvar.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_mvar_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Level.imax.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.imax.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_imax_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
/// `Lean.Level.Canonical.instOrdName`: `⟨Name.cmp⟩`.
#[lean_obj::lean_export("Lean.Level.Canonical.instOrdName", module = "Lean.Level")]
pub fn lean_level_canonical_inst_ord_name() -> lean_types::init::data::ord::basic::Ord<lean_types::init::prelude::Name> {
    use lean_types::init::data::ord::basic::OrdApi as _;
    let f = lean_obj::closure::Closure::from_fn(2, |args| {
        let a = lean_types::init::prelude::Name::cast_ref(&args[0]);
        let b = lean_types::init::prelude::Name::cast_ref(&args[1]);
        let ord = match slean_rt::containers::name::cmp(a, b) {
            std::cmp::Ordering::Less => 0usize,
            std::cmp::Ordering::Equal => 1usize,
            std::cmp::Ordering::Greater => 2usize,
        };
        lean_obj::Obj::boxed(ord)
    });
    lean_types::init::data::ord::basic::Ord::mk(lean_obj::Value::into_obj(f))
}

/// `Lean.Level.Canonical.instBEqVarNode.beq`.
#[lean_obj::lean_export("Lean.Level.Canonical.instBEqVarNode.beq", boxed)]
pub fn lean_level_canonical_inst_beq_var_node_beq(
    a: &lean_types::lean::level::VarNode,
    b: &lean_types::lean::level::VarNode,
) -> bool {
    BEq::beq(a, b)
}
lean_obj::import! {
    pap fn lean_level_canonical_inst_beq_var_node_closure() -> lean_obj::closure::Closure =
        "l_Lean_Level_Canonical_instBEqVarNode_beq___boxed" / 2;
}
/// `Lean.Level.Canonical.instBEqVarNode`.
#[lean_obj::lean_export("Lean.Level.Canonical.instBEqVarNode", module = "Lean.Level")]
pub fn lean_level_canonical_inst_beq_var_node() -> lean_types::init::prelude::BEq<lean_types::lean::level::VarNode> {
    use lean_types::init::prelude::BEqApi as _;
    lean_types::init::prelude::BEq::mk(lean_obj::Value::into_obj(
        lean_level_canonical_inst_beq_var_node_closure(),
    ))
}

fn cmp_var_node(
    a: &lean_types::lean::level::VarNode,
    b: &lean_types::lean::level::VarNode,
) -> std::cmp::Ordering {
    use lean_types::lean::level::VarNodeApi as _;
    slean_rt::containers::name::cmp(a.var(), b.var()).then_with(|| a.offset().cmp(b.offset()))
}

/// `Lean.Level.Canonical.instOrdVarNode.ord`.
#[lean_obj::lean_export("Lean.Level.Canonical.instOrdVarNode.ord", boxed)]
pub fn lean_level_canonical_inst_ord_var_node_ord(
    a: &lean_types::lean::level::VarNode,
    b: &lean_types::lean::level::VarNode,
) -> u8 {
    match cmp_var_node(a, b) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}
lean_obj::import! {
    pap fn lean_level_canonical_inst_ord_var_node_closure() -> lean_obj::closure::Closure =
        "l_Lean_Level_Canonical_instOrdVarNode_ord___boxed" / 2;
}
/// `Lean.Level.Canonical.instOrdVarNode`.
#[lean_obj::lean_export("Lean.Level.Canonical.instOrdVarNode", module = "Lean.Level")]
pub fn lean_level_canonical_inst_ord_var_node() -> lean_types::init::data::ord::basic::Ord<lean_types::lean::level::VarNode> {
    use lean_types::init::data::ord::basic::OrdApi as _;
    lean_types::init::data::ord::basic::Ord::mk(lean_obj::Value::into_obj(
        lean_level_canonical_inst_ord_var_node_closure(),
    ))
}

/// `Lean.Level.Canonical.instReprVarNode.repr`.
#[lean_obj::lean_export("Lean.Level.Canonical.instReprVarNode.repr", boxed, red_arg(x0))]
pub fn lean_level_canonical_inst_repr_var_node_repr(
    x: lean_types::lean::level::VarNode,
    prec: &lean_obj::Nat,
) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    pap fn lean_level_canonical_inst_repr_var_node_closure() -> lean_obj::closure::Closure =
        "l_Lean_Level_Canonical_instReprVarNode_repr___boxed" / 2;
}
/// `Lean.Level.Canonical.instReprVarNode`.
#[lean_obj::lean_export("Lean.Level.Canonical.instReprVarNode", module = "Lean.Level")]
pub fn lean_level_canonical_inst_repr_var_node() -> lean_types::init::data::repr::Repr<lean_types::lean::level::VarNode> {
    use lean_types::init::data::repr::ReprApi as _;
    lean_types::init::data::repr::Repr::mk(lean_obj::Value::into_obj(
        lean_level_canonical_inst_repr_var_node_closure(),
    ))
}

/// `Lean.Level.Canonical.instInhabitedNode.default`.
#[lean_obj::lean_export("Lean.Level.Canonical.instInhabitedNode.default", module = "Lean.Level")]
pub fn lean_level_canonical_inst_inhabited_node_default() -> lean_types::lean::level::Node {
    <lean_types::lean::level::Node as Inhabited>::default_value()
}
/// `Lean.Level.Canonical.instInhabitedNode`.
#[lean_obj::lean_export("Lean.Level.Canonical.instInhabitedNode", module = "Lean.Level")]
pub fn lean_level_canonical_inst_inhabited_node() -> lean_types::init::prelude::Inhabited<lean_types::lean::level::Node> {
    use lean_types::init::prelude::InhabitedApi as _;
    lean_types::init::prelude::Inhabited::mk(
        <lean_types::lean::level::Node as Inhabited>::default_value(),
    )
}

fn beq_node(a: &lean_types::lean::level::Node, b: &lean_types::lean::level::Node) -> bool {
    use lean_types::lean::level::NodeApi as _;
    if a.r#const() != b.r#const() {
        return false;
    }
    let mut ia = a.var().iter();
    let mut ib = b.var().iter();
    loop {
        match (ia.next(), ib.next()) {
            (Some(x), Some(y)) => {
                if !BEq::beq(x, y) {
                    return false;
                }
            }
            (None, None) => return true,
            _ => return false,
        }
    }
}

/// `Lean.Level.Canonical.instBEqNode`.
#[lean_obj::lean_export("Lean.Level.Canonical.instBEqNode", module = "Lean.Level")]
pub fn lean_level_canonical_inst_beq_node() -> lean_types::init::prelude::BEq<lean_types::lean::level::Node> {
    use lean_types::init::prelude::BEqApi as _;
    let f = lean_obj::closure::Closure::from_fn(2, |args| {
        let a = lean_types::lean::level::Node::cast_ref(&args[0]);
        let b = lean_types::lean::level::Node::cast_ref(&args[1]);
        lean_obj::Obj::boxed(beq_node(a, b) as usize)
    });
    lean_types::init::prelude::BEq::mk(lean_obj::Value::into_obj(f))
}

/// `Lean.Level.Canonical.instOrdNode`.
#[lean_obj::lean_export("Lean.Level.Canonical.instOrdNode", module = "Lean.Level")]
pub fn lean_level_canonical_inst_ord_node() -> lean_types::init::data::ord::basic::Ord<lean_types::lean::level::Node> {
    use lean_types::init::data::ord::basic::OrdApi as _;
    use lean_types::lean::level::NodeApi as _;
    let f = lean_obj::closure::Closure::from_fn(2, |args| {
        let a = lean_types::lean::level::Node::cast_ref(&args[0]);
        let b = lean_types::lean::level::Node::cast_ref(&args[1]);
        let ord = a.r#const().cmp(b.r#const()).then_with(|| {
            let mut ia = a.var().iter();
            let mut ib = b.var().iter();
            loop {
                match (ia.next(), ib.next()) {
                    (Some(x), Some(y)) => {
                        let c = cmp_var_node(x, y);
                        if c != std::cmp::Ordering::Equal {
                            return c;
                        }
                    }
                    (None, None) => return std::cmp::Ordering::Equal,
                    (None, Some(_)) => return std::cmp::Ordering::Less,
                    (Some(_), None) => return std::cmp::Ordering::Greater,
                }
            }
        });
        let code = match ord {
            std::cmp::Ordering::Less => 0usize,
            std::cmp::Ordering::Equal => 1usize,
            std::cmp::Ordering::Greater => 2usize,
        };
        lean_obj::Obj::boxed(code)
    });
    lean_types::init::data::ord::basic::Ord::mk(lean_obj::Value::into_obj(f))
}

/// `Lean.Level.Canonical.instReprNode.repr`.
#[lean_obj::lean_export("Lean.Level.Canonical.instReprNode.repr", boxed, red_arg(x0))]
pub fn lean_level_canonical_inst_repr_node_repr(
    x: lean_types::lean::level::Node,
    prec: &lean_obj::Nat,
) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    pap fn lean_level_canonical_inst_repr_node_closure() -> lean_obj::closure::Closure =
        "l_Lean_Level_Canonical_instReprNode_repr___boxed" / 2;
}
/// `Lean.Level.Canonical.instReprNode`.
#[lean_obj::lean_export("Lean.Level.Canonical.instReprNode", module = "Lean.Level")]
pub fn lean_level_canonical_inst_repr_node() -> lean_types::init::data::repr::Repr<lean_types::lean::level::Node> {
    use lean_types::init::data::repr::ReprApi as _;
    lean_types::init::data::repr::Repr::mk(lean_obj::Value::into_obj(
        lean_level_canonical_inst_repr_node_closure(),
    ))
}

/// `Lean.Level.Canonical.instBEqNormLevel`.
#[lean_obj::lean_export("Lean.Level.Canonical.instBEqNormLevel", module = "Lean.Level")]
pub fn lean_level_canonical_inst_beq_norm_level() -> lean_types::init::prelude::BEq<lean_obj::Obj> {
    use lean_types::init::prelude::BEqApi as _;
    let cmp_list = |a: &lean_obj::Obj, b: &lean_obj::Obj| -> std::cmp::Ordering {
        let la = lean_types::List::<lean_types::init::prelude::Name>::cast_ref(a);
        let lb = lean_types::List::<lean_types::init::prelude::Name>::cast_ref(b);
        let mut ia = la.iter();
        let mut ib = lb.iter();
        loop {
            match (ia.next(), ib.next()) {
                (Some(x), Some(y)) => {
                    let c = slean_rt::containers::name::cmp(x, y);
                    if c != std::cmp::Ordering::Equal {
                        return c;
                    }
                }
                (None, None) => return std::cmp::Ordering::Equal,
                (None, Some(_)) => return std::cmp::Ordering::Less,
                (Some(_), None) => return std::cmp::Ordering::Greater,
            }
        }
    };
    let f = lean_obj::closure::Closure::from_fn(2, move |args| {
        let mut pa = Vec::new();
        slean_rt::containers::tree_map::raw::foldl(&args[0], (), |(), k, v| {
            pa.push((k.clone(), v.clone()));
        });
        let mut pb = Vec::new();
        slean_rt::containers::tree_map::raw::foldl(&args[1], (), |(), k, v| {
            pb.push((k.clone(), v.clone()));
        });
        let eq = pa.len() == pb.len()
            && pa.iter().zip(pb.iter()).all(|((ka, va), (kb, vb))| {
                cmp_list(ka, kb) == std::cmp::Ordering::Equal
                    && beq_node(
                        lean_types::lean::level::Node::cast_ref(va),
                        lean_types::lean::level::Node::cast_ref(vb),
                    )
            });
        lean_obj::Obj::boxed(eq as usize)
    });
    lean_types::init::prelude::BEq::mk(lean_obj::Value::into_obj(f))
}

lean_types::lean_elim! {
    /// `Lean.Level.ctorElim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.ctorElim", erased = [0, 3], boxed, red_arg(x2, x4), types(x1 = "&lean_obj::Nat", x2 = "lean_types::lean::level::Level", x4 = "lean_obj::Obj"))] pub fn lean_level_ctor_elim<A2, A3, A5>(_x_2: &A2, x_3: A3, x_5: A5);
    case x_3 owned, k x_5 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
}
