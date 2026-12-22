//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Util.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): numeral and arithmetic-term recognizers, `gcdExt`,
//! `PArray Rat` resizing, the `CollectDecVars` monad's operations and `split`.
//!
//! Safe code over lean-types handles and lean-containers;
//! its C entries are generated (by its `#[lean_export]` attributes).

use crate::name;
use crate::sym::expr_match::safe::{app_of, is_const_of, spine};
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::init::data::rat::basic::Rat;
use lean_types::lean::data::persistent_array::{PersistentArray, PersistentArrayApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_rt::containers::PersistentArrayExt;

name! {
    OF_NAT = "OfNat.ofNat",
    INST_OF_NAT_NAT = "instOfNatNat",
    INST_OF_NAT = "instOfNat",
    NEG_NEG = "Neg.neg",
    INT_INST_NEG_INT = "Int.instNegInt",
    NAT = "Nat",
    INT = "Int",
    HADD = "HAdd.hAdd",
    HSUB = "HSub.hSub",
    HMUL = "HMul.hMul",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    HPOW = "HPow.hPow",
    HSMUL = "HSMul.hSMul",
    NAT_CAST = "NatCast.natCast",
    INT_CAST = "IntCast.intCast",
}

/// `let_expr OfNat.ofNat _ _ inst := e`, then `let_expr c .. := inst` with `n` arguments.
fn of_nat_inst(e: &Expr) -> Option<Expr> {
    let (head, args) = spine(e);
    match app_of(&head, &args, OF_NAT.get(), 3) {
        Some([_, _, inst]) => Some(inst.clone()),
        _ => None,
    }
}

/// `isNatNum e`: `e` is `@OfNat.ofNat _ _ (instOfNatNat _)`.
<<<<<<< branch
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNatNum", boxed)]
pub fn is_nat_num(e: &Expr) -> bool {
||||||| base
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNatNum", boxed)]
pub fn is_nat_num(e: Expr) -> bool {
    nat_num(&e)
}

fn nat_num(e: &Expr) -> bool {
=======
pub fn is_nat_num(e: Expr) -> bool {
    nat_num(&e)
}

fn nat_num(e: &Expr) -> bool {
>>>>>>> main
    let Some(inst) = of_nat_inst(e) else {
        return false;
    };
    let (head, args) = spine(&inst);
    app_of(&head, &args, INST_OF_NAT_NAT.get(), 1).is_some()
}

<<<<<<< branch
/// `isNonnegIntNum e`: `e` is `@OfNat.ofNat _ _ (instOfNat _)`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNonnegIntNum", boxed)]
pub fn is_nonneg_int_num(e: &Expr) -> bool {
||||||| base
/// `isNonnegIntNum e`: `e` is `@OfNat.ofNat _ _ (instOfNat _)`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNonnegIntNum", boxed)]
pub fn is_nonneg_int_num(e: Expr) -> bool {
    nonneg_int_num(&e)
}

fn nonneg_int_num(e: &Expr) -> bool {
=======
fn nonneg_int_num(e: &Expr) -> bool {
>>>>>>> main
    let Some(inst) = of_nat_inst(e) else {
        return false;
    };
    let (head, args) = spine(&inst);
    app_of(&head, &args, INST_OF_NAT.get(), 1).is_some()
}

/// `isIntNum e`: a nonnegative `Int` numeral, or one negated with `Int.instNegInt`.
<<<<<<< branch
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isIntNum", boxed)]
pub fn is_int_num(e: &Expr) -> bool {
||||||| base
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isIntNum", boxed)]
pub fn is_int_num(e: Expr) -> bool {
    int_num(&e)
}

fn int_num(e: &Expr) -> bool {
=======
pub fn is_int_num(e: Expr) -> bool {
    int_num(&e)
}

fn int_num(e: &Expr) -> bool {
>>>>>>> main
    let (head, args) = spine(e);
    match app_of(&head, &args, NEG_NEG.get(), 3) {
        Some([_, inst, a]) => {
            let (h, xs) = spine(inst);
            app_of(&h, &xs, INT_INST_NEG_INT.get(), 0).is_some() && is_nonneg_int_num(a)
        }
        _ => is_nonneg_int_num(e),
    }
}

<<<<<<< branch
/// `isNum e`: `isNatNum e || isIntNum e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNum", boxed)]
pub fn is_num(e: &Expr) -> bool {
    is_nat_num(e) || is_int_num(e)
}

||||||| base
/// `isNum e`: `isNatNum e || isIntNum e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNum", boxed)]
pub fn is_num(e: Expr) -> bool {
    nat_num(&e) || int_num(&e)
}

=======
>>>>>>> main
/// `isNatType e`: `e.isConstOf ``Nat`.
pub fn is_nat_type(e: &Expr) -> bool {
    is_const_of(e, NAT.get())
}

/// `isIntType e`: `e.isConstOf ``Int`.
pub fn is_int_type(e: &Expr) -> bool {
    is_const_of(e, INT.get())
}

<<<<<<< branch
/// `isInstAddNat e`: `e` is `@instHAdd Nat instAddNat`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isInstAddNat", boxed)]
pub fn is_inst_add_nat(e: &Expr) -> bool {
    let (head, args) = spine(e);
    match app_of(&head, &args, INST_HADD.get(), 2) {
        Some([a, b]) => is_nat_type(a) && is_const_of(b, INST_ADD_NAT.get()),
        _ => false,
    }
}

/// `isInstLENat e`: `e.isConstOf ``instLENat`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isInstLENat", boxed)]
pub fn is_inst_le_nat(e: &Expr) -> bool {
    is_const_of(e, INST_LE_NAT.get())
}

/// `isNatAdd? e`: `some (a, b)` when `e` is `@HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNatAdd?", boxed)]
pub fn is_nat_add_q(e: &Expr) -> LOption<Prod<Expr, Expr>> {
    let (head, args) = spine(e);
    match app_of(&head, &args, HADD.get(), 6) {
        Some([_, _, _, i, a, b]) if is_inst_add_nat(i) => {
            LOption::some(Prod::new(a.clone(), b.clone()))
        }
        _ => LOption::none(),
    }
}

/// `isNatAdd e`: `e` is `@HAdd.hAdd _ _ _ (instHAdd Nat instAddNat) _ _`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNatAdd", boxed)]
pub fn is_nat_add(e: &Expr) -> bool {
    let (head, args) = spine(e);
    matches!(app_of(&head, &args, HADD.get(), 6), Some([_, _, _, i, _, _]) if is_inst_add_nat(i))
}

/// `isNatNum? e`: `some k` when `e` is `@OfNat.ofNat Nat _ (instOfNatNat k)` with `k` a literal.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNatNum?", boxed)]
pub fn is_nat_num_q(e: &Expr) -> LOption<Nat> {
    let Some(inst) = of_nat_inst(e) else {
        return LOption::none();
    };
    let (head, args) = spine(&inst);
    let Some([k]) = app_of(&head, &args, INST_OF_NAT_NAT.get(), 1) else {
        return LOption::none();
    };
    match k.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => LOption::some(val.clone()),
            _ => LOption::none(),
        },
        _ => LOption::none(),
    }
}

||||||| base
/// `isInstAddNat e`: `e` is `@instHAdd Nat instAddNat`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isInstAddNat", boxed)]
pub fn is_inst_add_nat(e: Expr) -> bool {
    inst_add_nat(&e)
}

fn inst_add_nat(e: &Expr) -> bool {
    let (head, args) = spine(e);
    match app_of(&head, &args, INST_HADD.get(), 2) {
        Some([a, b]) => is_nat_type(a) && is_const_of(b, INST_ADD_NAT.get()),
        _ => false,
    }
}

/// `isInstLENat e`: `e.isConstOf ``instLENat`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isInstLENat", boxed)]
pub fn is_inst_le_nat(e: &Expr) -> bool {
    is_const_of(e, INST_LE_NAT.get())
}

/// `isNatAdd? e`: `some (a, b)` when `e` is `@HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNatAdd?")]
pub fn is_nat_add_q(e: Expr) -> LOption<Prod<Expr, Expr>> {
    let (head, args) = spine(&e);
    match app_of(&head, &args, HADD.get(), 6) {
        Some([_, _, _, i, a, b]) if inst_add_nat(i) => {
            LOption::some(Prod::new(a.clone(), b.clone()))
        }
        _ => LOption::none(),
    }
}

/// `isNatAdd e`: `e` is `@HAdd.hAdd _ _ _ (instHAdd Nat instAddNat) _ _`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNatAdd", boxed)]
pub fn is_nat_add(e: Expr) -> bool {
    let (head, args) = spine(&e);
    matches!(app_of(&head, &args, HADD.get(), 6), Some([_, _, _, i, _, _]) if inst_add_nat(i))
}

/// `isNatNum? e`: `some k` when `e` is `@OfNat.ofNat Nat _ (instOfNatNat k)` with `k` a literal.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isNatNum?")]
pub fn is_nat_num_q(e: Expr) -> LOption<Nat> {
    let Some(inst) = of_nat_inst(&e) else {
        return LOption::none();
    };
    let (head, args) = spine(&inst);
    let Some([k]) = app_of(&head, &args, INST_OF_NAT_NAT.get(), 1) else {
        return LOption::none();
    };
    match k.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => LOption::some(val.clone()),
            _ => LOption::none(),
        },
        _ => LOption::none(),
    }
}

=======
>>>>>>> main
/// `isArithTerm e`: `e` is an application of an arithmetic operation, a numeral or a cast.
<<<<<<< branch
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isArithTerm", boxed)]
pub fn is_arith_term(e: &Expr) -> bool {
||||||| base
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isArithTerm", boxed)]
pub fn is_arith_term(e: Expr) -> bool {
    arith_term(&e)
}

fn arith_term(e: &Expr) -> bool {
=======
pub fn is_arith_term(e: Expr) -> bool {
    arith_term(&e)
}

fn arith_term(e: &Expr) -> bool {
>>>>>>> main
    let (head, args) = spine(e);
    let six = [
        HADD.get(),
        HSUB.get(),
        HMUL.get(),
        HDIV.get(),
        HMOD.get(),
        HPOW.get(),
        HSMUL.get(),
    ];
    six.into_iter()
        .any(|c| app_of(&head, &args, c, 6).is_some())
        || [NEG_NEG.get(), OF_NAT.get(), NAT_CAST.get(), INT_CAST.get()]
            .into_iter()
            .any(|c| app_of(&head, &args, c, 3).is_some())
}

/// `quoteIfArithTerm e`: `e` as a message, in `「…」` when it is an arithmetic term.
pub fn quote_if_arith_term(e: Expr) -> MessageData {
    if is_arith_term(&e) {
        crate::data::vocab::message_format::aquote(
            crate::data::vocab::message_format::of_expr_port(e),
        )
    } else {
        crate::data::vocab::message_format::of_expr_port(e)
    }
}

/// `gcdExt a b`: `(g, α, β)` with `g = gcd a b ≥ 0` and `g = α * a + β * b`.
pub fn gcd_ext(a: &Int, b: &Int) -> Prod<Int, Prod<Int, Int>> {
    let (g, alpha, beta) = gcd_ext_aux(a, b);
    Prod::new(g, Prod::new(alpha, beta))
}

fn gcd_ext_aux(a: &Int, b: &Int) -> (Int, Int, Int) {
    let zero = Int::from_i64(0);
    if *b == zero {
        let g = Int::of_nat(&a.nat_abs());
        let alpha = if *a == zero { zero.clone() } else { a.ediv(&g) };
        return (g, alpha, zero);
    }
    let (g, alpha, beta) = gcd_ext_aux(b, &a.emod(b));
    let beta2 = alpha.sub(&a.ediv(b).mul(&beta));
    (g, beta, beta2)
}

type RatArray = PersistentArray<Rat>;

/// `shrink a sz`: `a` popped down to `sz` elements.
pub fn shrink(a: Obj, sz: &Nat) -> Obj {
    shrink_to(RatArray::from_obj(a), sz).into_obj()
}

fn shrink_to(mut a: RatArray, sz: &Nat) -> RatArray {
    while PersistentArrayApi::size(&a) > sz {
        a = ::lean_obj::retype(crate::data::data::persistent_array::pop(
            ::lean_obj::retype(a),
        ));
    }
    a
}

/// `resize a sz`: `a` popped, or extended with zeros, to `sz` elements.
pub fn resize(a: Obj, sz: &Nat) -> Obj {
    let mut a = RatArray::from_obj(a);
    if PersistentArrayApi::size(&a) > sz {
        return shrink_to(a, sz).into_obj();
    }
    while PersistentArrayApi::size(&a) < sz {
        a = crate::data::data::persistent_array::push(a, Rat::mk(Int::from_i64(0), Nat::small(1)));
    }
    a.into_obj()
}

/// `isIntModuleVirtualParent parent?`: `parent?` is `getIntModuleVirtualParent`.
pub fn is_int_module_virtual_parent(parent: &LOption<Expr>) -> bool {
    parent
        .get()
        .is_some_and(|p| *p == get_int_module_virtual_parent())
}

/// `split cs getCoeff`: the elements with a zero coefficient, and the others with theirs.
pub fn split(cs: &Obj, get_coeff: Obj) -> Prod<Obj, LArray<Prod<Int, Obj>>> {
    let get_coeff = Closure::from_obj(get_coeff);
    let zero = Int::from_i64(0);
    let cs = PersistentArray::<Obj>::cast_ref(cs);
    let (kept, todo) = cs.foldl(
        (PersistentArray::<Obj>::empty(), Vec::new()),
        |(kept, mut todo), c| {
            let b = Int::from_obj(get_coeff.apply1(c.clone()));
            if b == zero {
                (kept.push(c.clone()), todo)
            } else {
                todo.push(Prod::new(b, c.clone()));
                (kept, todo)
            }
        },
    );
    Prod::new(kept.into_obj(), LArray::from_vec(todo))
}

static INT_MODULE_VIRTUAL_PARENT_EXPR: lean_obj::LeanLazy<Expr> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::Name;
    let s = |p: Name, x: &str| Name::str(p, lean_obj::LString::new(x));
    let private = [
        "_private", "Lean", "Meta", "Tactic", "Grind", "Arith", "Util",
    ]
    .iter()
    .fold(Name::anonymous(), |p, x| s(p, x));
    let n = ["Lean", "Meta", "Grind", "Arith", "____intModuleMarker____"]
        .iter()
        .fold(Name::num(private, Nat::small(0)), |p, x| s(p, x));
    Expr::r#const(n, lean_types::List::nil())
});

/// `getIntModuleVirtualParent`: `mkConst ``____intModuleMarker____` (the private marker), built
/// once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.getIntModuleVirtualParent",
    module = "Lean.Meta.Tactic.Grind.Arith.Util"
)]
pub fn get_int_module_virtual_parent() -> Expr {
    INT_MODULE_VIRTUAL_PARENT_EXPR.get().clone()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    /// `_private.Lean.Meta.Tactic.Grind.Arith.Util.0.Lean.Meta.Grind.Arith.____intModuleMarker____`
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Grind.Arith.Util.0.Lean.Meta.Grind.Arith.____intModuleMarker____",
        module = "Lean.Meta.Tactic.Grind.Arith.Util"
    )]
    pub fn c_l_private_lean_meta_tactic_grind_arith_util_0_lean_meta_grind_arith_intmodulemarker()
    -> u8 {
        1u8
    }
}
