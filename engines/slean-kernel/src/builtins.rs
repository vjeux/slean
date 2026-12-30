//! The built-in types the kernel's literals and `Nat` rules stand for (spec 014 FR20).
//!
//! A `Nat` literal has the type `Nat`, and the kernel computes `Nat.succ` and the `Nat`
//! operations on literals natively; a string literal has the type `String` and stands for
//! `String.ofList [Char.ofNat c, …]`. That is sound only when the constants of those names are
//! the built-ins: an export (or a `prelude` file) may declare a `Nat` that is a proposition, or a
//! `Nat.succ` that is a definition, and with the names alone a literal proved `False` (gruszka's
//! adversarial exports, issue #5). So a literal is typed, and a rule fires, only when the
//! constants have the built-ins' shapes; otherwise a literal is rejected, and the names are
//! ordinary constants. The quotient rule reads the kinds of the package's constants, not their names.

use crate::names::Names;
use slean_term::decl::{ConstantInfo, QuotKind};
use slean_term::*;

/// Whether a type's literals stand for what they are in Lean.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Held {
    /// No: the type isn't there, or it has another shape. Such a literal is wrong.
    #[default]
    No,
    /// The type has the shape, but is no Lean release's own that this kernel knows. Perhaps it's a later one's: such a literal isn't decided.
    Unknown,
    /// Yes.
    Leans,
}

/// Which built-ins an environment holds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Builtins {
    /// `Nat : Type`, an inductive type without universe parameters, parameters or indices, whose
    /// constructors are `Nat.zero : Nat` and `Nat.succ : Nat → Nat`, in that order: a `Nat`
    /// literal's type, and what the kernel's `Nat` rules read.
    pub nat: bool,
    /// `String`, for its literals: in an export, Lean's own (`nbe/prelude.rs`, spec 014 FR64); else an inductive `String : Type` without
    /// universe parameters, parameters or indices, as Lean's kernel types literals by `String`'s name.
    pub string_literal: Held,
    /// `Nat`, `String` and `Char` likewise, `String.ofList : List.{0} Char →
    /// String`, `Char.ofNat : Nat → Char`, and `List.nil` and `List.cons` constructors of `List`
    /// (one universe parameter): what a string literal stands for. In an export, `String.ofList` and `Char.ofNat` are Lean's own.
    pub string_expand: bool,
    /// The `Nat` operations the kernel computes, by [`nat_ops`] position: with `nat`, the
    /// built-in's type (`Nat → Nat → Nat`; `Nat → Nat → Bool` for `beq` and `ble`, with `Bool`
    /// an inductive `Bool : Type` whose constructors are `Bool.false` and `Bool.true`) and no
    /// universe parameters.
    pub nat_ops: u16,
}

/// The constants that the kernel asks for though no term need name them: whoever checks a declaration may come to any of these.
pub fn asked_for(n: &Names) -> Vec<NameId> {
    let mut all = vec![
        // a number literal's type, and what the literal is beside a constructor
        n.nat,
        n.nat_zero,
        n.nat_succ,
        // what two numbers' comparison gives
        n.bool_,
        n.bool_false,
        n.bool_true,
        // a string literal's type, and what that is made of
        n.string,
        n.string_of_byte_array,
        n.byte_array,
        n.byte_array_mk,
        n.byte_array_is_valid_utf8,
        n.byte_array_is_valid_utf8_intro,
        // `String.ofList [Char.ofNat c, …]`, which a string literal is taken apart into
        n.string_of_list,
        n.char_,
        n.char_of_nat,
        n.list,
        n.list_nil,
        n.list_cons,
        // in the equations that say whether `Nat.sub` is Lean's
        n.nat_pred,
    ];
    // what it computes on number literals
    all.extend(nat_ops(n));
    all
}

/// The `Nat` operations the kernel computes on literals, in the order of [`nat_ops`] and of `Vk::nat_op` (and `reduce_nat`'s table).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NatOp {
    /// `Nat.add`
    Add,
    /// `Nat.sub`
    Sub,
    /// `Nat.mul`
    Mul,
    /// `Nat.pow`
    Pow,
    /// `Nat.gcd`
    Gcd,
    /// `Nat.mod`
    Mod,
    /// `Nat.div`
    Div,
    /// `Nat.beq`
    Beq,
    /// `Nat.ble`
    Ble,
    /// `Nat.land`
    Land,
    /// `Nat.lor`
    Lor,
    /// `Nat.xor`
    Xor,
    /// `Nat.shiftLeft`
    Shl,
    /// `Nat.shiftRight`
    Shr,
}

/// All of them, each at its place.
pub const NAT_OPS: [NatOp; 14] = {
    use NatOp::*;
    [
        Add, Sub, Mul, Pow, Gcd, Mod, Div, Beq, Ble, Land, Lor, Xor, Shl, Shr,
    ]
};

/// Their names.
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

    /// The built-ins of an environment, `get` its constants by name (whatever their order): by their shapes, as if each that has its shape were
    /// Lean's.
    pub fn of<T: Terms>(
        st: &T,
        n: &Names,
        get: &dyn Fn(NameId) -> Option<ConstantInfo>,
    ) -> Builtins {
        // Annotations (`@&`, the borrowed parameters of `Nat.add` and its kin, are `mdata` in a
        // type Lean's environment holds) are not part of a type's shape.
        let view = |mut t: ExprId| loop {
            match st.expr_view(t) {
                ExprView::MData(_, x) => t = x,
                v => break v,
            }
        };
        let is_const = |t: ExprId, c: NameId| matches!(view(t), ExprView::Const(x, ls) if x == c && st.levels(ls).is_empty());
        // `A → B`: a `Pi` whose body does not use its variable.
        let is_arrow = |t: ExprId, a: &dyn Fn(ExprId) -> bool, b: &dyn Fn(ExprId) -> bool| {
            matches!(view(t), ExprView::Pi(_, d, body, _)
                if st.expr(body).loose_bvar_range() == 0 && a(d) && b(body))
        };
        let is_type = |t: ExprId| {
            matches!(view(t), ExprView::Sort(l)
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
            matches!(view(t), ExprView::App(f, a)
                if is_const(a, ch) && matches!(view(f), ExprView::Const(l, ls)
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
            string_literal: if string_ok { Held::Leans } else { Held::No },
            string_expand,
            nat_ops: ops,
        }
    }
}

/// Whether `String` is the structure `String.ofByteArray (b : ByteArray) (h :
/// ByteArray.IsValidUTF8 b)`, `ByteArray` the structure `ByteArray.mk : Array.{0} UInt8 →
/// ByteArray`, and `ByteArray.IsValidUTF8 : ByteArray → Prop` the inductive predicate whose one
/// constructor is `intro (b) (m : List Char) (hm : b = List.utf8Encode m)` (spec 014 FR64; Lean
/// v4.36.0's `Init/Prelude.lean`): a string literal is that structure's value at its UTF-8 bytes,
/// so a `String` without such a value (no constructor, or one without these fields: the arena's
/// `str-empty-type-lit`, `str-wrong-ctor-lit`) has no literals.
pub(crate) fn string_shape<T: Terms>(
    st: &T,
    n: &Names,
    get: &dyn Fn(NameId) -> Option<ConstantInfo>,
) -> bool {
    let view = |mut t: ExprId| loop {
        match st.expr_view(t) {
            ExprView::MData(_, x) => t = x,
            v => break v,
        }
    };
    let is_const = |t: ExprId, c: NameId| matches!(view(t), ExprView::Const(x, ls) if x == c && st.levels(ls).is_empty());
    let is_bvar = |t: ExprId, i: u32| matches!(view(t), ExprView::BVar(j) if j == i);
    // `f.{us} a`
    let is_app = |t: ExprId, f: NameId, us: &[LevelId], a: &dyn Fn(ExprId) -> bool| {
        matches!(view(t), ExprView::App(g, x)
            if a(x) && matches!(view(g), ExprView::Const(c, ls) if c == f && st.levels(ls) == us))
    };
    let is_arrow = |t: ExprId, a: &dyn Fn(ExprId) -> bool, b: &dyn Fn(ExprId) -> bool| {
        matches!(view(t), ExprView::Pi(_, d, body, _)
            if st.expr(body).loose_bvar_range() == 0 && a(d) && b(body))
    };
    let is_prop = |t: ExprId| matches!(view(t), ExprView::Sort(l) if l == LevelId::ZERO);
    let is_type = |t: ExprId| {
        matches!(view(t), ExprView::Sort(l)
            if matches!(st.level_view(l), LevelView::Succ(z) if z == LevelId::ZERO))
    };
    let one_ctor = |c: NameId, ctor: NameId, params: u32, ty: &dyn Fn(ExprId) -> bool| {
        matches!(get(c), Some(ConstantInfo::Induct(v))
            if v.cval.level_params.is_empty()
                && v.num_params == params
                && v.num_indices == 0
                && v.ctors == [ctor]
                && ty(v.cval.ty))
    };
    let ctor = |c: NameId, induct: NameId, ty: &dyn Fn(ExprId) -> bool| {
        matches!(get(c), Some(ConstantInfo::Ctor(v))
            if v.induct == induct && v.cval.level_params.is_empty() && ty(v.cval.ty))
    };
    let is_byte_array = |t: ExprId| is_const(t, n.byte_array);
    let zero = [LevelId::ZERO];
    let byte_array_ok = one_ctor(n.byte_array, n.byte_array_mk, 0, &is_type)
        && ctor(n.byte_array_mk, n.byte_array, &|t| {
            is_arrow(
                t,
                &|d| is_app(d, n.array, &zero, &|a| is_const(a, n.uint8)),
                &is_byte_array,
            )
        });
    let valid = n.byte_array_is_valid_utf8;
    // `@Eq.{1} ByteArray #1 (List.utf8Encode #0)`
    let is_eq_byte_array = |t: ExprId| {
        matches!(view(t), ExprView::App(g, a) if is_byte_array(a)
            && matches!(view(g), ExprView::Const(c, ls) if c == n.eq
                && matches!(st.levels(ls), [l]
                    if matches!(st.level_view(*l), LevelView::Succ(z) if z == LevelId::ZERO))))
    };
    let is_valid_eq = |t: ExprId| {
        matches!(view(t), ExprView::App(f, rhs)
            if is_app(rhs, n.list_utf8_encode, &[], &|x| is_bvar(x, 0))
                && matches!(view(f), ExprView::App(g, lhs) if is_bvar(lhs, 1) && is_eq_byte_array(g)))
    };
    let valid_ok = one_ctor(valid, n.byte_array_is_valid_utf8_intro, 1, &|t| {
        is_arrow(t, &is_byte_array, &is_prop)
    }) && ctor(n.byte_array_is_valid_utf8_intro, valid, &|t| {
        matches!(view(t), ExprView::Pi(_, b, t1, _) if is_byte_array(b)
            && matches!(view(t1), ExprView::Pi(_, m, t2, _)
                if is_app(m, n.list, &zero, &|c| is_const(c, n.char_))
                && matches!(view(t2), ExprView::Pi(_, hm, r, _)
                    if is_valid_eq(hm) && is_app(r, valid, &[], &|x| is_bvar(x, 2)))))
    });
    byte_array_ok
        && valid_ok
        && one_ctor(n.string, n.string_of_byte_array, 0, &is_type)
        && ctor(n.string_of_byte_array, n.string, &|t| {
            matches!(view(t), ExprView::Pi(_, b, t1, _) if is_byte_array(b)
                && matches!(view(t1), ExprView::Pi(_, h, r, _)
                    if is_app(h, valid, &[], &|x| is_bvar(x, 0))
                        && st.expr(r).loose_bvar_range() == 0
                        && is_const(r, n.string)))
        })
}

/// The kind of quotient constant a name of the quotient package is (`Quot`, `Quot.mk`,
/// `Quot.lift`, `Quot.ind`): an export that holds the package holds them as its constants of
/// these kinds (`build_env`, spec 014 FR20).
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

/// Why a string literal was not expanded: its check may not ([`crate::CheckOptions::no_texts`]).
pub const NO_TEXTS: &str = "a string literal has to be taken apart, and nobody says that `String.ofList` and `Char.ofNat` are declared before that";

/// Why a string literal was not expanded: its expansion's constants are not the built-ins.
pub const STRING_EXPANSION: &str = "a string literal stands for `String.ofList [Char.ofNat c, …]` only when `String`, `String.ofList`, `Char`, `Char.ofNat` and `List` are the built-ins";
