//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Simproc.lean`: `mkSemiringThm`, `normPowRatInt` and
//! `addSimproc`, and grind's other arithmetic simprocs by their names, which the engine has ([`own`]).
//!
//! Safe code over lean-types handles (`Meta.Simp`'s `SimpM`); entries from export!.

use crate::grind::handles::Res;
use crate::meta::expr_match::safe::{app_of, spine};
use crate::simp::builtin_simprocs::own;
use crate::simp::runtime::SimpOps as _;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::simp::types::Step;
use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
use lean_types::monad::{MetaM, MetaSimpM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

names! {
    SEMIRING = "Lean.Grind.Semiring";
}

fn meta<'b, 'a>(m: &'b mut MetaSimpM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut()
}

fn c(n: &Name, us: List<Level>) -> Expr {
    Expr::r#const(n.clone(), us)
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

/// `mkSemiringThm declName α`: `declName α inst` for `α`'s `Grind.Semiring` instance.
pub fn mk_semiring_thm(m: &mut MetaM<'_>, decl_name: Name, alpha: Expr) -> Res<LOption<Expr>> {
    let Some(u) = crate::meta::dec_level::exports::get_dec_level_q(m, alpha.clone())?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let semiring = Expr::app(
        c(SEMIRING.get(), List::from_vec(vec![u.clone()])),
        alpha.clone(),
    );
    let Some(inst) = crate::sym::synth_instance::synth_instance_meta_q(m, semiring)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    Ok(LOption::some(app_n(
        c(&decl_name, List::from_vec(vec![u])),
        &[alpha, inst],
    )))
}

/// `expandPow01 e`: `a ^ 0` and `a ^ 1` in a semiring.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.Arith.expandPow01",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:44",
    keys = "c:HPow.hPow:6 * * * * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.expandPow01", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn expand_pow01(m: &mut MetaSimpM<'_>, e: &Expr) -> Res<Step> {
    own::meta_simproc(m.meta_m(), "Lean.Meta.Grind.Arith.expandPow01", e)
}

/// `expandDiv e`: `a / b` as `a * b⁻¹` in a field.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.Arith.expandDiv",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:68",
    keys = "c:HDiv.hDiv:6 * * * * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.expandDiv", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn expand_div(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    own::meta_simproc(m.meta_m(), "Lean.Meta.Grind.Arith.expandDiv", &e)
}

macro_rules! norm_insts {
    ($($(#[$a:meta])* $name:ident = $decl:literal;)*) => {$(
        /// One of the `normInst` dsimprocs.
        $(#[$a])*
        pub fn $name(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
            own::meta_dsimproc(m.meta_m(), $decl, &e)
        }
    )*};
}

norm_insts! {
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatAddInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:114",
        keys = "c:HAdd.hAdd:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatAddInst", boxed)] norm_nat_add_inst = "Lean.Meta.Grind.Arith.normNatAddInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatMulInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:115",
        keys = "c:HMul.hMul:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatMulInst", boxed)] norm_nat_mul_inst = "Lean.Meta.Grind.Arith.normNatMulInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatSubInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:116",
        keys = "c:HSub.hSub:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatSubInst", boxed)] norm_nat_sub_inst = "Lean.Meta.Grind.Arith.normNatSubInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatDivInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:117",
        keys = "c:HDiv.hDiv:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatDivInst", boxed)] norm_nat_div_inst = "Lean.Meta.Grind.Arith.normNatDivInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatModInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:118",
        keys = "c:HMod.hMod:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatModInst", boxed)] norm_nat_mod_inst = "Lean.Meta.Grind.Arith.normNatModInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatPowInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:119",
        keys = "c:HPow.hPow:6 c:Nat:0 * c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatPowInst", boxed)] norm_nat_pow_inst = "Lean.Meta.Grind.Arith.normNatPowInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntNegInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:137",
        keys = "c:Neg.neg:3 c:Int:0 * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntNegInst", boxed)] norm_int_neg_inst = "Lean.Meta.Grind.Arith.normIntNegInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntAddInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:138",
        keys = "c:HAdd.hAdd:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntAddInst", boxed)] norm_int_add_inst = "Lean.Meta.Grind.Arith.normIntAddInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntMulInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:139",
        keys = "c:HMul.hMul:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntMulInst", boxed)] norm_int_mul_inst = "Lean.Meta.Grind.Arith.normIntMulInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntSubInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:140",
        keys = "c:HSub.hSub:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntSubInst", boxed)] norm_int_sub_inst = "Lean.Meta.Grind.Arith.normIntSubInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntDivInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:141",
        keys = "c:HDiv.hDiv:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntDivInst", boxed)] norm_int_div_inst = "Lean.Meta.Grind.Arith.normIntDivInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntModInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:142",
        keys = "c:HMod.hMod:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntModInst", boxed)] norm_int_mod_inst = "Lean.Meta.Grind.Arith.normIntModInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntPowInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:143",
        keys = "c:HPow.hPow:6 c:Int:0 * c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntPowInst", boxed)] norm_int_pow_inst = "Lean.Meta.Grind.Arith.normIntPowInst";
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatCastInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:144",
        keys = "c:NatCast.natCast:3 c:Int:0 * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatCastInst", boxed)] norm_nat_cast_inst = "Lean.Meta.Grind.Arith.normNatCastInst";
}

/// `normNatOfNatInst e`: a `Nat` numeral in normal form (`instOfNatNat n`).
#[lean_obj::builtin_dsimproc(
    decl = "Lean.Meta.Grind.Arith.normNatOfNatInst",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:130",
    keys = "c:OfNat.ofNat:3 c:Nat:0 * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatOfNatInst", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_nat_of_nat_inst(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
    own::meta_dsimproc(m.meta_m(), "Lean.Meta.Grind.Arith.normNatOfNatInst", &e)
}

/// `normIntOfNatInst e`: an `Int` numeral in normal form (`instOfNat n`).
#[lean_obj::builtin_dsimproc(
    decl = "Lean.Meta.Grind.Arith.normIntOfNatInst",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:155",
    keys = "c:OfNat.ofNat:3 c:Int:0 * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntOfNatInst", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_int_of_nat_inst(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
    own::meta_dsimproc(m.meta_m(), "Lean.Meta.Grind.Arith.normIntOfNatInst", &e)
}

/// `normNatCastNum e`: `↑n` of a `Nat` numeral as a numeral of the semiring.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.Arith.normNatCastNum",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:162",
    keys = "c:NatCast.natCast:3 * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatCastNum", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_nat_cast_num(m: &mut MetaSimpM<'_>, e: &Expr) -> Res<Step> {
    own::meta_simproc(m.meta_m(), "Lean.Meta.Grind.Arith.normNatCastNum", e)
}

/// `normIntCastNum e`: `↑i` of an `Int` numeral as a (negated) numeral of the ring.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.Arith.normIntCastNum",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:173",
    keys = "c:IntCast.intCast:3 * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntCastNum", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_int_cast_num(m: &mut MetaSimpM<'_>, e: &Expr) -> Res<Step> {
    own::meta_simproc(m.meta_m(), "Lean.Meta.Grind.Arith.normIntCastNum", e)
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `addSimproc s`: grind's arithmetic simprocs added (`expandPow01` and `expandDiv` as post,
/// the instance and numeral normalizers as pre), in `Simproc.lean`'s order.
pub fn add_simproc(
    m: &mut lean_types::monad::CoreM<'_>,
    s: lean_types::lean::meta::tactic::simp::types::Simprocs,
) -> crate::grind::handles::Res<lean_types::lean::meta::tactic::simp::types::Simprocs> {
    const SIMPROCS: [(&str, bool); 22] = [
        ("expandPow01", true),
        ("expandDiv", true),
        ("normNatAddInst", false),
        ("normNatMulInst", false),
        ("normNatSubInst", false),
        ("normNatDivInst", false),
        ("normNatModInst", false),
        ("normNatPowInst", false),
        ("normNatOfNatInst", false),
        ("normIntNegInst", false),
        ("normIntAddInst", false),
        ("normIntMulInst", false),
        ("normIntSubInst", false),
        ("normIntDivInst", false),
        ("normIntModInst", false),
        ("normIntPowInst", false),
        ("normNatCastInst", false),
        ("normIntOfNatInst", false),
        ("normNatCastNum", false),
        ("normIntCastNum", false),
        ("normPowRatInt", false),
        ("normFieldInv", false),
    ];
    let base = ["Lean", "Meta", "Grind", "Arith"]
        .iter()
        .fold(lean_types::init::prelude::Name::anonymous(), |p, s| {
            lean_types::init::prelude::Name::str(p, lean_obj::LString::new(s))
        });
    let mut s = s;
    for (n, post) in SIMPROCS.iter() {
        let name = lean_types::init::prelude::Name::str(base.clone(), lean_obj::LString::new(n));
        s = crate::simp::simproc::simprocs_add(m, s, name, *post)?;
    }
    Ok(s)
}

/// `normFieldInv` (simproc): an inverse in a field normalized to its numeral value
/// (`normFieldExpr?`, kernel-checked), unless its argument is already a cast or a numeral.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.Arith.normFieldInv",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:81",
    keys = "c:Inv.inv:3 * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normFieldInv", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_field_inv(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    own::meta_simproc(m.meta_m(), "Lean.Meta.Grind.Arith.normFieldInv", &e)
}

names! {
    NPRI_HPOW = "HPow.hPow";
}

/// `normPowRatInt` (dsimproc): a rational numeral to a nonnegative integer numeral power
/// evaluated (`toExpr (v₁ ^ v₂)`), when `checkExponent` allows the exponent.
#[lean_obj::builtin_dsimproc(
    decl = "Lean.Meta.Grind.Arith.normPowRatInt",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:190",
    keys = "c:HPow.hPow:6 c:Rat:0 c:Int:0 c:Rat:0 * * *",
    sets = "simp seval"
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normPowRatInt", boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_pow_rat_int(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    let cont = || Ok(TransformStep::r#continue(LOption::none()));
    // The monadic `let_expr`: `instantiateMVarsIfMVarApp`.
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(m), &e);
    let (h, args) = spine(&e);
    let Some([_, _, _, _, a, b]) = app_of(&h, &args, NPRI_HPOW.get(), 6) else {
        return cont();
    };
    let (a, b) = (a.clone(), b.clone());
    let Some(v1) = crate::meta::lit_values::exports::get_rat_value_q(meta(m), a)?
        .get()
        .cloned()
    else {
        return cont();
    };
    let Some(v2) = crate::meta::lit_values::exports::get_int_value_q(meta(m), b)?
        .get()
        .cloned()
    else {
        return cont();
    };
    let warning = m.inner().ctx().config().warn_exponents();
    if !crate::env::safe_exponentiation::check_exponent(meta(m).inner_mut(), v2.nat_abs(), warning)?
    {
        return cont();
    }
    if v2 < lean_obj::Int::from_i64(0) {
        // `Rat.zpow_neg` is a normalization rule.
        return cont();
    }
    let p = slean_init::arith::init::data::rat::basic::pow(v1, &v2.nat_abs());
    Ok(TransformStep::done(
        crate::grind::arith::field_norm_num::rat_to_expr(&p),
    ))
}

type NameHashSet = lean_types::lean_std::data::hash_set::basic::HashSet<Name>;

static NOT_FIELD: lean_obj::LeanLazy<NameHashSet> = lean_obj::LeanLazy::new(|| {
    use slean_rt::containers::HashSetExt;
    [
        "Nat", "Int", "BitVec", "UInt8", "UInt16", "UInt32", "Int64", "Int8", "Int16", "Int32",
        "Int64",
    ]
    .iter()
    .fold(<NameHashSet as HashSetExt<Name>>::empty(), |s, x| {
        s.insert(Name::str(Name::anonymous(), lean_obj::LString::new(x)))
    })
});

/// `notField` (private): the `foldl` insert of its names into `{}`, built once.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Simproc.0.Lean.Meta.Grind.Arith.notField",
    module = "Lean.Meta.Tactic.Grind.Arith.Simproc"
)]
pub fn not_field() -> NameHashSet {
    NOT_FIELD.get().clone()
}
