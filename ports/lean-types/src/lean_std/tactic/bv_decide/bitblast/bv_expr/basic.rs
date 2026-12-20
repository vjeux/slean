//! Lean module `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Std.Tactic.BVDecide.BVBinOp")]
#[derive(LeanHashable)]
#[lean(skip(Elim))]
pub enum BVBinOp {
    And,
    Or,
    Xor,
    Add,
    Mul,
    Udiv,
    Umod,
}

#[lean_obj::lean_enum("Std.Tactic.BVDecide.BVBinPred")]
#[derive(LeanHashable)]
#[lean(skip(Elim))]
pub enum BVBinPred {
    Eq,
    Ult,
}

#[lean_obj::lean_struct("Std.Tactic.BVDecide.BVBit")]
pub struct BVBit {
    var: lean_obj::Nat,
    w: lean_obj::Nat,
    idx: crate::init::prelude::Fin,
}

/// The constructors of [`BVExpr`] (`Std.Tactic.BVDecide.BVExpr`), fields borrowed.
pub enum BVExprView<'a> {
    /// `Std.Tactic.BVDecide.BVExpr.var`
    Var {
        w: &'a lean_obj::Nat,
        idx: &'a lean_obj::Nat,
    },
    /// `Std.Tactic.BVDecide.BVExpr.const`
    Const {
        w: &'a lean_obj::Nat,
        val: &'a crate::init::prelude::BitVec,
    },
    /// `Std.Tactic.BVDecide.BVExpr.extract`
    Extract {
        w: &'a lean_obj::Nat,
        start: &'a lean_obj::Nat,
        len: &'a lean_obj::Nat,
        expr: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    },
    /// `Std.Tactic.BVDecide.BVExpr.bin`
    Bin {
        w: &'a lean_obj::Nat,
        lhs: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        op: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBinOp,
        rhs: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    },
    /// `Std.Tactic.BVDecide.BVExpr.un`
    Un {
        w: &'a lean_obj::Nat,
        op: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVUnOp,
        operand: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    },
    /// `Std.Tactic.BVDecide.BVExpr.append`
    Append {
        l: &'a lean_obj::Nat,
        r: &'a lean_obj::Nat,
        w: &'a lean_obj::Nat,
        lhs: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    },
    /// `Std.Tactic.BVDecide.BVExpr.replicate`
    Replicate {
        w: &'a lean_obj::Nat,
        w_prime: &'a lean_obj::Nat,
        n: &'a lean_obj::Nat,
        expr: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    },
    /// `Std.Tactic.BVDecide.BVExpr.shiftLeft`
    ShiftLeft {
        m: &'a lean_obj::Nat,
        n: &'a lean_obj::Nat,
        lhs: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    },
    /// `Std.Tactic.BVDecide.BVExpr.shiftRight`
    ShiftRight {
        m: &'a lean_obj::Nat,
        n: &'a lean_obj::Nat,
        lhs: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    },
    /// `Std.Tactic.BVDecide.BVExpr.arithShiftRight`
    ArithShiftRight {
        m: &'a lean_obj::Nat,
        n: &'a lean_obj::Nat,
        lhs: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    },
    #[doc(hidden)]
    _Phantom(core::convert::Infallible, core::marker::PhantomData<&'a ()>),
}

impl lean_obj::Kind for kinds::BVExpr {
    type View<'a> = BVExprView<'a>;
    #[allow(unreachable_code)]
    fn view(o: &lean_obj::Obj) -> BVExprView<'_> {
        if let Some(i) = o.unbox() {
            return match i {
                _ => panic!("BVExpr: invalid boxed constructor {i}"),
            };
        }
        let c = o
            .ctor()
            .unwrap_or_else(|| panic!("BVExpr: not a constructor: {o:?}"));
        match c.tag() {
            0 if c.has_shape(2, 8) => BVExprView::Var { w: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(0)), idx: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(1)) },
            1 if c.has_shape(2, 8) => BVExprView::Const { w: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(0)), val: <crate::init::prelude::BitVec as lean_obj::Value>::cast_ref(c.field(1)) },
            2 if c.has_shape(4, 8) => BVExprView::Extract { w: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(0)), start: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(1)), len: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(2)), expr: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(3)) },
            3 if c.has_shape(3, 9) => BVExprView::Bin { w: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(0)), lhs: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(1)), op: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBinOp::from_repr(c.u8(8)), rhs: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(2)) },
            4 if c.has_shape(3, 8) => BVExprView::Un { w: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(0)), op: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVUnOp as lean_obj::Value>::cast_ref(c.field(1)), operand: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(2)) },
            5 if c.has_shape(5, 8) => BVExprView::Append { l: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(0)), r: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(1)), w: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(2)), lhs: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(3)), rhs: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(4)) },
            6 if c.has_shape(4, 8) => BVExprView::Replicate { w: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(0)), w_prime: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(1)), n: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(2)), expr: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(3)) },
            7 if c.has_shape(4, 8) => BVExprView::ShiftLeft { m: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(0)), n: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(1)), lhs: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(2)), rhs: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(3)) },
            8 if c.has_shape(4, 8) => BVExprView::ShiftRight { m: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(0)), n: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(1)), lhs: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(2)), rhs: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(3)) },
            9 if c.has_shape(4, 8) => BVExprView::ArithShiftRight { m: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(0)), n: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(1)), lhs: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(2)), rhs: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr as lean_obj::Value>::cast_ref(c.field(3)) },
            t => panic!("BVExpr: constructor {t} with {} fields", c.num_objs()),
        }
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        match o.unbox() {
            Some(i) => [].contains(&i),
            None => o.ctor().is_some_and(|c| match c.tag() {
                0 => c.has_shape(2, 8),
                1 => c.has_shape(2, 8),
                2 => c.has_shape(4, 8),
                3 => c.has_shape(3, 9),
                4 => c.has_shape(3, 8),
                5 => c.has_shape(5, 8),
                6 => c.has_shape(4, 8),
                7 => c.has_shape(4, 8),
                8 => c.has_shape(4, 8),
                9 => c.has_shape(4, 8),
                _ => false,
            }),
        }
    }
}

/// `Std.Tactic.BVDecide.BVExpr`
pub type BVExpr = lean_obj::Lean<kinds::BVExpr>;

/// Constructors of [`BVExpr`].
pub trait BVExprApi: Sized {
    /// `Std.Tactic.BVDecide.BVExpr.var`
    fn var(w: lean_obj::Nat, idx: lean_obj::Nat) -> Self;
    /// `Std.Tactic.BVDecide.BVExpr.const`
    fn r#const(w: lean_obj::Nat, val: crate::init::prelude::BitVec) -> Self;
    /// `Std.Tactic.BVDecide.BVExpr.extract`
    fn extract(
        w: lean_obj::Nat,
        start: lean_obj::Nat,
        len: lean_obj::Nat,
        expr: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self;
    /// `Std.Tactic.BVDecide.BVExpr.bin`
    fn bin(
        w: lean_obj::Nat,
        lhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        op: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBinOp,
        rhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self;
    /// `Std.Tactic.BVDecide.BVExpr.un`
    fn un(
        w: lean_obj::Nat,
        op: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVUnOp,
        operand: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self;
    /// `Std.Tactic.BVDecide.BVExpr.append`
    fn append(
        l: lean_obj::Nat,
        r: lean_obj::Nat,
        w: lean_obj::Nat,
        lhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self;
    /// `Std.Tactic.BVDecide.BVExpr.replicate`
    fn replicate(
        w: lean_obj::Nat,
        w_prime: lean_obj::Nat,
        n: lean_obj::Nat,
        expr: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self;
    /// `Std.Tactic.BVDecide.BVExpr.shiftLeft`
    fn shift_left(
        m: lean_obj::Nat,
        n: lean_obj::Nat,
        lhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self;
    /// `Std.Tactic.BVDecide.BVExpr.shiftRight`
    fn shift_right(
        m: lean_obj::Nat,
        n: lean_obj::Nat,
        lhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self;
    /// `Std.Tactic.BVDecide.BVExpr.arithShiftRight`
    fn arith_shift_right(
        m: lean_obj::Nat,
        n: lean_obj::Nat,
        lhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self;
    fn hash_code(&self) -> u64;
}

impl BVExprApi for BVExpr {
    fn var(w: lean_obj::Nat, idx: lean_obj::Nat) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVExpr_var___override(
                lean_obj::Value::into_obj(w),
                lean_obj::Value::into_obj(idx),
            ),
        )
    }
    fn r#const(w: lean_obj::Nat, val: crate::init::prelude::BitVec) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVExpr_const___override(
                lean_obj::Value::into_obj(w),
                lean_obj::Value::into_obj(val),
            ),
        )
    }
    fn extract(
        w: lean_obj::Nat,
        start: lean_obj::Nat,
        len: lean_obj::Nat,
        expr: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVExpr_extract___override(
                lean_obj::Value::into_obj(w),
                lean_obj::Value::into_obj(start),
                lean_obj::Value::into_obj(len),
                lean_obj::Value::into_obj(expr),
            ),
        )
    }
    fn bin(
        w: lean_obj::Nat,
        lhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        op: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBinOp,
        rhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVExpr_bin___override(
                lean_obj::Value::into_obj(w),
                lean_obj::Value::into_obj(lhs),
                op as u8,
                lean_obj::Value::into_obj(rhs),
            ),
        )
    }
    fn un(
        w: lean_obj::Nat,
        op: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVUnOp,
        operand: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVExpr_un___override(
                lean_obj::Value::into_obj(w),
                lean_obj::Value::into_obj(op),
                lean_obj::Value::into_obj(operand),
            ),
        )
    }
    fn append(
        l: lean_obj::Nat,
        r: lean_obj::Nat,
        w: lean_obj::Nat,
        lhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVExpr_append___override(
                lean_obj::Value::into_obj(l),
                lean_obj::Value::into_obj(r),
                lean_obj::Value::into_obj(w),
                lean_obj::Value::into_obj(lhs),
                lean_obj::Value::into_obj(rhs),
            ),
        )
    }
    fn replicate(
        w: lean_obj::Nat,
        w_prime: lean_obj::Nat,
        n: lean_obj::Nat,
        expr: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVExpr_replicate___override(
                lean_obj::Value::into_obj(w),
                lean_obj::Value::into_obj(w_prime),
                lean_obj::Value::into_obj(n),
                lean_obj::Value::into_obj(expr),
            ),
        )
    }
    fn shift_left(
        m: lean_obj::Nat,
        n: lean_obj::Nat,
        lhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(
                lean_obj::Value::into_obj(m),
                lean_obj::Value::into_obj(n),
                lean_obj::Value::into_obj(lhs),
                lean_obj::Value::into_obj(rhs),
            ),
        )
    }
    fn shift_right(
        m: lean_obj::Nat,
        n: lean_obj::Nat,
        lhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(
                lean_obj::Value::into_obj(m),
                lean_obj::Value::into_obj(n),
                lean_obj::Value::into_obj(lhs),
                lean_obj::Value::into_obj(rhs),
            ),
        )
    }
    fn arith_shift_right(
        m: lean_obj::Nat,
        n: lean_obj::Nat,
        lhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
        rhs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(
                lean_obj::Value::into_obj(m),
                lean_obj::Value::into_obj(n),
                lean_obj::Value::into_obj(lhs),
                lean_obj::Value::into_obj(rhs),
            ),
        )
    }
    #[inline]
    fn hash_code(&self) -> u64 {
        let c = self.obj().ctor().expect("BVExpr: a constructor");
        c.u64(0)
    }
}

#[lean_obj::lean_struct("Std.Tactic.BVDecide.BVExpr.PackedBitVec")]
#[derive(LeanInhabited)]
#[lean(default = <PackedBitVec as PackedBitVecApi>::mk(lean_obj::Nat::from_u64(0), <crate::init::prelude::BitVec as crate::init::prelude::BitVecApi>::mk(<crate::init::prelude::Fin as crate::init::prelude::FinApi>::mk(lean_obj::Nat::from_u64(0)))))]
pub struct PackedBitVec {
    w: lean_obj::Nat,
    bv: crate::init::prelude::BitVec,
}

/// `Hash`/`Eq` of [`PackedBitVec`] from Lean's derived `Hashable` and `DecidableEq` (the hash is
/// `derive_hand::packed_bit_vec_hash`): the width and the value.
impl lean_obj::HashEq for kinds::PackedBitVec {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive_hand::packed_bit_vec_hash(<PackedBitVec as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        use crate::init::prelude::{BitVecApi as _, FinApi as _};
        let (a, b) = (
            <PackedBitVec as lean_obj::Value>::cast_ref(a),
            <PackedBitVec as lean_obj::Value>::cast_ref(b),
        );
        a.w() == b.w() && a.bv().to_fin().val() == b.bv().to_fin().val()
    }
}

/// The constructors of [`BVLogicalExpr`] (`Std.Tactic.BVDecide.BVLogicalExpr`), fields borrowed.
pub enum BVLogicalExprView<'a> {
    /// `Std.Tactic.BVDecide.BVLogicalExpr.literal`
    Literal {
        a0: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred,
    },
    /// `Std.Tactic.BVDecide.BVLogicalExpr.const`
    Const { a0: bool },
    /// `Std.Tactic.BVDecide.BVLogicalExpr.not`
    Not {
        a0: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
    },
    /// `Std.Tactic.BVDecide.BVLogicalExpr.gate`
    Gate {
        a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::Gate,
        a1: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
        a2: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
    },
    /// `Std.Tactic.BVDecide.BVLogicalExpr.ite`
    Ite {
        a0: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
        a1: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
        a2: &'a crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
    },
    #[doc(hidden)]
    _Phantom(core::convert::Infallible, core::marker::PhantomData<&'a ()>),
}

impl lean_obj::Kind for kinds::BVLogicalExpr {
    type View<'a> = BVLogicalExprView<'a>;
    #[allow(unreachable_code)]
    fn view(o: &lean_obj::Obj) -> BVLogicalExprView<'_> {
        if let Some(i) = o.unbox() {
            return match i {
                _ => panic!("BVLogicalExpr: invalid boxed constructor {i}"),
            };
        }
        let c = o
            .ctor()
            .unwrap_or_else(|| panic!("BVLogicalExpr: not a constructor: {o:?}"));
        match c.tag() {
            0 if c.has_shape(1, 8) => BVLogicalExprView::Literal { a0: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred as lean_obj::Value>::cast_ref(c.field(0)) },
            1 if c.has_shape(0, 9) => BVLogicalExprView::Const { a0: c.u8(8) != 0 },
            2 if c.has_shape(1, 8) => BVLogicalExprView::Not { a0: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as lean_obj::Value>::cast_ref(c.field(0)) },
            3 if c.has_shape(2, 9) => BVLogicalExprView::Gate { a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::Gate::from_repr(c.u8(8)), a1: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as lean_obj::Value>::cast_ref(c.field(0)), a2: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as lean_obj::Value>::cast_ref(c.field(1)) },
            4 if c.has_shape(3, 8) => BVLogicalExprView::Ite { a0: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as lean_obj::Value>::cast_ref(c.field(0)), a1: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as lean_obj::Value>::cast_ref(c.field(1)), a2: <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as lean_obj::Value>::cast_ref(c.field(2)) },
            t => panic!("BVLogicalExpr: constructor {t} with {} fields", c.num_objs()),
        }
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        match o.unbox() {
            Some(i) => [].contains(&i),
            None => o.ctor().is_some_and(|c| match c.tag() {
                0 => c.has_shape(1, 8),
                1 => c.has_shape(0, 9),
                2 => c.has_shape(1, 8),
                3 => c.has_shape(2, 9),
                4 => c.has_shape(3, 8),
                _ => false,
            }),
        }
    }
}

/// `Std.Tactic.BVDecide.BVLogicalExpr`
pub type BVLogicalExpr = lean_obj::Lean<kinds::BVLogicalExpr>;

/// Constructors of [`BVLogicalExpr`].
pub trait BVLogicalExprApi: Sized {
    /// `Std.Tactic.BVDecide.BVLogicalExpr.literal`
    fn literal(a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred) -> Self;
    /// `Std.Tactic.BVDecide.BVLogicalExpr.const`
    fn r#const(a0: bool) -> Self;
    /// `Std.Tactic.BVDecide.BVLogicalExpr.not`
    fn not(a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr)
    -> Self;
    /// `Std.Tactic.BVDecide.BVLogicalExpr.gate`
    fn gate(
        a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::Gate,
        a1: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
        a2: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
    ) -> Self;
    /// `Std.Tactic.BVDecide.BVLogicalExpr.ite`
    fn ite(
        a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
        a1: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
        a2: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
    ) -> Self;
    fn hash_code(&self) -> u64;
}

impl BVLogicalExprApi for BVLogicalExpr {
    fn literal(a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVLogicalExpr_literal___override(
                lean_obj::Value::into_obj(a0),
            ),
        )
    }
    fn r#const(a0: bool) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(a0),
        )
    }
    fn not(
        a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVLogicalExpr_not___override(
                lean_obj::Value::into_obj(a0),
            ),
        )
    }
    fn gate(
        a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::Gate,
        a1: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
        a2: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(
                a0 as u8,
                lean_obj::Value::into_obj(a1),
                lean_obj::Value::into_obj(a2),
            ),
        )
    }
    fn ite(
        a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
        a1: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
        a2: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_glue::overrides::l_Std_Tactic_BVDecide_BVLogicalExpr_ite___override(
                lean_obj::Value::into_obj(a0),
                lean_obj::Value::into_obj(a1),
                lean_obj::Value::into_obj(a2),
            ),
        )
    }
    #[inline]
    fn hash_code(&self) -> u64 {
        let c = self.obj().ctor().expect("BVLogicalExpr: a constructor");
        c.u64(0)
    }
}

#[lean_obj::lean_enum("Std.Tactic.BVDecide.BVPred")]
#[lean(skip(Elim))]
pub enum BVPred {
    Bin {
        w: lean_obj::Nat,
        lhs: BVExpr,
        #[lean(scalar = u8)]
        op: BVBinPred,
        rhs: BVExpr,
    },
    GetLsbD {
        w: lean_obj::Nat,
        expr: BVExpr,
        idx: lean_obj::Nat,
    },
}

#[lean_obj::lean_enum("Std.Tactic.BVDecide.BVUnOp")]
#[derive(LeanHashable, LeanDecidableEq)]
#[lean(skip(Elim))]
pub enum BVUnOp {
    Not,
    RotateLeft { n: lean_obj::Nat },
    RotateRight { n: lean_obj::Nat },
    ArithShiftRightConst { n: lean_obj::Nat },
    Reverse,
    Clz,
    Cpop,
}

#[lean_obj::lean_enum("Std.Tactic.BVDecide.Gate")]
#[derive(LeanHashable)]
#[lean(skip(Hashable), skip(Elim))]
pub enum Gate {
    And,
    Xor,
    Beq,
    Or,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BVBit;
    pub struct BVExpr;
    pub struct PackedBitVec;
    #[derive(lean_obj_macros::Inhabited)]
    #[lean(default = <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExprApi>::r#const(false))]
    #[lean(name = "Std.Tactic.BVDecide.BVLogicalExpr", rust = crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr, inductive)]
    #[lean(ctor = "literal", variant = Literal, mk = <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExprApi>::literal(a0), fields(a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred = _))]
    #[lean(ctor = "const", variant = Const, mk = <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExprApi>::r#const(a0), fields(a0: bool = _))]
    #[lean(ctor = "not", variant = Not, mk = <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExprApi>::not(a0), fields(a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr = _))]
    #[lean(ctor = "gate", variant = Gate, mk = <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExprApi>::gate(a0, a1, a2), fields(a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::Gate = _, a1: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr = _, a2: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr = _))]
    #[lean(ctor = "ite", variant = Ite, mk = <crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr as crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExprApi>::ite(a0, a1, a2), fields(a0: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr = _, a1: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr = _, a2: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr = _))]
    pub struct BVLogicalExpr;
    pub struct BVPred;
    pub struct BVUnOp;
}
