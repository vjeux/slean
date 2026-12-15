//! The built-in types the kernel's literals and `Nat` rules stand for (spec 014 FR20).
//!
//! A `Nat` literal has the type `Nat`, and the kernel computes `Nat.succ` and the `Nat`
//! operations on literals natively; a string literal has the type `String` and stands for
//! `String.ofList [Char.ofNat c, …]`. That is sound only when the constants of those names are
//! the built-ins: an export (or a `prelude` file) may declare a `Nat` that is a proposition, or a
//! `Nat.succ` that is a definition, and with the names alone a literal proved `False` (gruszka's
//! adversarial exports, issue #5). So a literal is typed, and a rule fires, only when the
//! constants have the built-ins' shapes; otherwise a literal is rejected, and the names are
//! ordinary constants. The quotient package's names are reserved likewise ([`quot_kind_of`]).

use crate::names::Names;
use slean_term::decl::{ConstantInfo, QuotKind};
use slean_term::*;

/// Which built-ins an environment holds with their shapes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Builtins {
    /// `Nat : Type`, an inductive type without universe parameters, parameters or indices, whose
    /// constructors are `Nat.zero : Nat` and `Nat.succ : Nat → Nat`, in that order: a `Nat`
    /// literal's type, and what the kernel's `Nat` rules read.
    pub nat: bool,
    /// `String : Type`, an inductive type without universe parameters, parameters or indices: a
    /// string literal's type.
    pub string: bool,
    /// Besides `nat` and `string`: `Char : Type` likewise, `String.ofList : List.{0} Char →
    /// String`, `Char.ofNat : Nat → Char`, and `List.nil` and `List.cons` constructors of `List`
    /// (one universe parameter): what a string literal stands for.
    pub string_expand: bool,
    /// The `Nat` operations the kernel computes, by [`NAT_OPS`] position: with `nat`, the
    /// built-in's type (`Nat → Nat → Nat`; `Nat → Nat → Bool` for `beq` and `ble`, with `Bool`
    /// an inductive `Bool : Type` whose constructors are `Bool.false` and `Bool.true`) and no
    /// universe parameters.
    pub nat_ops: u16,
}

/// The `Nat` operations the kernel computes on literals, in the order of `Vk::nat_op` (and
/// `reduce_nat`'s table).
pub fn nat_ops(n: &Names) -> [NameId; 14] {
    [
        n.nat_add,
        n.nat_sub,
        n.nat_mul,
        n.nat_pow,
        n.nat_gcd,
        n.nat_mod,
        n.nat_div,
        n.nat_beq,
        n.nat_ble,
        n.nat_land,
        n.nat_lor,
        n.nat_xor,
        n.nat_shift_left,
        n.nat_shift_right,
    ]
}

impl Builtins {
    /// Whether `Nat` operation `i` ([`nat_ops`] order) is the built-in.
    #[inline]
    pub fn nat_op(&self, i: usize) -> bool {
        self.nat_ops & (1 << i) != 0
    }

    /// The built-ins of an environment, `get` its constants by name (whatever their order).
    pub fn of<T: Terms>(
        st: &T,
        n: &Names,
        get: &dyn Fn(NameId) -> Option<ConstantInfo>,
    ) -> Builtins {
        let is_const = |t: ExprId, c: NameId| matches!(st.expr_view(t), ExprView::Const(x, ls) if x == c && st.levels(ls).is_empty());
        // `A → B`: a `Pi` whose body does not use its variable.
        let is_arrow = |t: ExprId, a: &dyn Fn(ExprId) -> bool, b: &dyn Fn(ExprId) -> bool| {
            matches!(st.expr_view(t), ExprView::Pi(_, d, body, _)
                if st.expr(body).loose_bvar_range() == 0 && a(d) && b(body))
        };
        let is_type = |t: ExprId| {
            matches!(st.expr_view(t), ExprView::Sort(l)
                if matches!(st.level_view(l), LevelView::Succ(z) if z == LevelId::ZERO))
        };
        // An inductive `T : Type` without universe parameters, parameters or indices: its
        // constructors.
        let plain_type = |c: NameId| match get(c) {
            Some(ConstantInfo::Induct(v))
                if v.cval.level_params.is_empty()
                    && v.num_params == 0
                    && v.num_indices == 0
                    && is_type(v.cval.ty) =>
            {
                Some(v.ctors)
            }
            _ => None,
        };
        // A constructor of `induct` without universe parameters whose type satisfies `ty`.
        let ctor = |c: NameId, induct: NameId, ty: &dyn Fn(ExprId) -> bool| {
            matches!(get(c), Some(ConstantInfo::Ctor(v))
                if v.induct == induct && v.cval.level_params.is_empty() && ty(v.cval.ty))
        };
        let nat = n.nat;
        let is_nat = |t: ExprId| is_const(t, nat);
        let nat_ok = plain_type(nat).is_some_and(|cs| cs == [n.nat_zero, n.nat_succ])
            && ctor(n.nat_zero, nat, &is_nat)
            && ctor(n.nat_succ, nat, &|t| is_arrow(t, &is_nat, &is_nat));
        let string_ok = plain_type(n.string).is_some();
        let (string, ch) = (n.string, n.char_);
        let is_list_char = |t: ExprId| {
            matches!(st.expr_view(t), ExprView::App(f, a)
                if is_const(a, ch) && matches!(st.expr_view(f), ExprView::Const(l, ls)
                    if l == n.list && st.levels(ls) == [LevelId::ZERO]))
        };
        let list_ctor = |c: NameId| {
            matches!(get(c), Some(ConstantInfo::Ctor(v))
                if v.induct == n.list && v.cval.level_params.len() == 1)
        };
        let typed = |c: NameId, ty: &dyn Fn(ExprId) -> bool| {
            get(c).is_some_and(|x| x.cval().level_params.is_empty() && ty(x.cval().ty))
        };
        let string_expand = string_ok
            && nat_ok
            && plain_type(ch).is_some()
            && typed(n.string_of_list, &|t| {
                is_arrow(t, &is_list_char, &|t| is_const(t, string))
            })
            && typed(n.char_of_nat, &|t| {
                is_arrow(t, &is_nat, &|t| is_const(t, ch))
            })
            && list_ctor(n.list_nil)
            && list_ctor(n.list_cons);
        let bool_ok = plain_type(n.bool_).is_some_and(|cs| cs == [n.bool_false, n.bool_true]);
        let mut ops = 0u16;
        if nat_ok {
            for (i, op) in nat_ops(n).into_iter().enumerate() {
                let to_bool = op == n.nat_beq || op == n.nat_ble;
                if to_bool && !bool_ok {
                    continue;
                }
                let res = if to_bool { n.bool_ } else { nat };
                if typed(op, &|t| {
                    is_arrow(t, &is_nat, &|u| is_arrow(u, &is_nat, &|r| is_const(r, res)))
                }) {
                    ops |= 1 << i;
                }
            }
        }
        Builtins {
            nat: nat_ok,
            string: string_ok,
            string_expand,
            nat_ops: ops,
        }
    }
}

/// The kind of quotient constant a name of the quotient package is: `Quot`, `Quot.mk`,
/// `Quot.lift` and `Quot.ind` are reserved (spec 014 FR20). Lean's kernel declares the four
/// together (`add_quot`), each name free then, so a constant of one of these names declared as
/// anything else (an axiom, a definition, an inductive type, a quotient constant of another
/// kind) was declared before the package, which then cannot be added, or after it, declared
/// twice; while the kernel's quotient rule reads the names.
pub fn quot_kind_of(n: &Names, name: NameId) -> Option<QuotKind> {
    if name == n.quot {
        Some(QuotKind::Type)
    } else if name == n.quot_mk {
        Some(QuotKind::Ctor)
    } else if name == n.quot_lift {
        Some(QuotKind::Lift)
    } else if name == n.quot_ind {
        Some(QuotKind::Ind)
    } else {
        None
    }
}

/// Rejects declaring constant `name` as anything but the quotient constant of its kind when it
/// is a name of the quotient package ([`quot_kind_of`]); `quot` is the kind the declaration
/// gives it, if it is a quotient constant.
pub fn check_not_quot_name(
    n: &Names,
    st: &impl Terms,
    name: NameId,
    quot: Option<QuotKind>,
) -> crate::tc::R<()> {
    match quot_kind_of(n, name) {
        Some(k) if quot != Some(k) => crate::tc::reject(format!(
            "'{}' is a name of the quotient package and is declared as something else",
            st.name_to_string(name)
        )),
        _ => Ok(()),
    }
}

/// Why a string literal was not expanded: its expansion's constants are not the built-ins.
pub const STRING_EXPANSION: &str = "a string literal stands for `String.ofList [Char.ofNat c, …]` only when `String`, `String.ofList`, `Char`, `Char.ofNat` and `List` are the built-ins";
