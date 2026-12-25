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
                0 => o.is_exactly(0, 2, 8),
                1 => o.is_exactly(1, 2, 8),
                2 => o.is_exactly(2, 4, 8),
                3 => o.is_exactly(3, 3, 9),
                4 => o.is_exactly(4, 3, 8),
                5 => o.is_exactly(5, 5, 8),
                6 => o.is_exactly(6, 4, 8),
                7 => o.is_exactly(7, 4, 8),
                8 => o.is_exactly(8, 4, 8),
                9 => o.is_exactly(9, 4, 8),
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

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BVBit;
    pub struct BVExpr;
    pub struct PackedBitVec;
    pub struct BVPred;
    pub struct BVUnOp;
}
