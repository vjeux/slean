//! The hand-written instances of Lean v4.36.0's Simp modules (Copyright Microsoft Corporation and
//! Lean FRO, Apache 2.0), built from their sources as the modules' globals (spec 002 FR16):
//! `Lean/Meta/Tactic/Simp/SimpTheorems.lean`'s `ToFormat SimpTheorem` and `LT Origin`,
//! `Lean/Meta/Tactic/Simp/Simproc.lean`'s `ToFormat SimprocEntry`,
//! `Lean/Meta/Tactic/Simp/Types.lean`'s `AndThen Simproc`/`AndThen DSimproc` and
//! `Lean/Meta/Tactic/Simp/Arith/{Nat,Int}/Basic.lean`'s `ToExpr` instances. Each instance object
//! is built from `import!` paps of exported functions: the Rust ports of
//! the compiled `_lam_N` lambdas its fields close over (`lams`, ported as their own entries), or
//! the named functions it applies, never a Rust closure. Derived instances are lean-derive's.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::lean::to_expr::{ToExpr, ToExprApi};

crate::static_name! {
    N_NAT_LINEAR_EXPR = "Nat.Internal.Linear.Expr";
    N_NAT_LINEAR_EXPR_CNSTR = "Nat.Internal.Linear.ExprCnstr";
    N_INT_LINEAR_POLY = "Int.Internal.Linear.Poly";
    N_INT_LINEAR_EXPR = "Int.Internal.Linear.Expr";
}

/// The paps the instance objects are built from (a SimpM function's `___boxed` form takes its
/// owned arguments).
mod paps {
    lean_obj::import! {
        pub pap fn to_format_simp_theorem() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instToFormatSimpTheorem___lam__0" / 1;
        pub pap fn to_format_simproc_entry() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Simp_instToFormatSimprocEntry___lam__0" / 1;
        pub pap fn beq_simproc_entry() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Simp_instBEqSimprocEntry___lam__0___boxed" / 2;
        pub pap fn and_then_simproc() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Simp_instAndThenSimproc___lam__0___boxed" / 11;
        pub pap fn and_then_dsimproc() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Simp_instAndThenDSimproc___lam__0___boxed" / 11;
        pub pap fn nat_linear_expr_to_expr() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Simp_Arith_Nat_LinearExpr_toExpr" / 1;
        pub pap fn nat_linear_cnstr_to_expr() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Simp_Arith_Nat_LinearCnstr_toExpr" / 1;
        pub pap fn int_of_poly() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_Arith_Int_ofPoly" / 1;
        pub pap fn int_of_linear_expr() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_Arith_Int_ofLinearExpr" / 1;
    }
}

/// `format n` for a name: `ToFormat Name`'s `n.toString` as text.
fn name_format(n: &Name) -> Format {
    Format::text(
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true),
    )
}

/// The lambdas, as entries (`ports.txt`: `<instance>._lam_N`), with their compiled signatures.
pub mod lams {
    use super::*;
    use crate::simp::runtime::SimpM;

    type R = Result<Obj, lean_types::lean::exception::Exception>;

    /// `instToFormatSimpTheorem._lam_0`: `format s.origin.key ++ f!":{s.priority}" ++ perm`, the
    /// last `":perm"` for a permutation theorem.
    #[lean_obj::lean_export("Lean.Meta.instToFormatSimpTheorem._lam_0")]
    pub fn to_format_simp_theorem(s: Obj) -> Obj {
        use lean_types::lean::meta::tactic::simp::simp_theorems::{
            SimpTheorem, SimpTheoremApi as _,
        };
        let s = SimpTheorem::from_obj(s);
        let perm = Format::text(LString::new(if s.perm() { ":perm" } else { "" }));
        let name = name_format(&crate::simp::simp_theorems::origin_key(s.origin()));
        let prio = Format::append(
            Format::append(
                Format::text(LString::new(":")),
                Format::text(slean_init::core_data::init::data::repr::nat_repr_fast(
                    s.priority().clone(),
                )),
            ),
            Format::text(LString::new("")),
        );
        Format::append(Format::append(name, prio), perm).into_obj()
    }

    /// `Simp.instToFormatSimprocEntry._lam_0`: `format e.declName`.
    #[lean_obj::lean_export("Lean.Meta.Simp.instToFormatSimprocEntry._lam_0")]
    pub fn to_format_simproc_entry(e: Obj) -> Obj {
        use lean_types::lean::meta::tactic::simp::types::{
            SimprocEntry, SimprocEntryApi as _, SimprocOLeanEntryApi as _,
        };
        let e = SimprocEntry::from_obj(e);
        name_format(e.to_simproc_o_lean_entry().decl_name()).into_obj()
    }

    /// `Simp.instBEqSimprocEntry._lam_0`: `e₁.declName == e₂.declName`.
    #[lean_obj::lean_export("Lean.Meta.Simp.instBEqSimprocEntry._lam_0", boxed)]
    pub fn beq_simproc_entry(e1: &Obj, e2: &Obj) -> u8 {
        use lean_types::lean::meta::tactic::simp::types::{
            SimprocEntry, SimprocEntryApi as _, SimprocOLeanEntryApi as _,
        };
        let (e1, e2) = (SimprocEntry::cast_ref(e1), SimprocEntry::cast_ref(e2));
        u8::from(
            e1.to_simproc_o_lean_entry().decl_name() == e2.to_simproc_o_lean_entry().decl_name(),
        )
    }

    /// `Simp.instAndThenSimproc._lam_0`: `andThen s₁ (s₂ ()) e`.
    #[lean_obj::lean_export(
        "Lean.Meta.Simp.instAndThenSimproc._lam_0",
        via = "Lean.Meta.Simp.SimpM",
        boxed
    )]
    pub fn and_then_simproc(m: &mut SimpM<'_>, s1: Obj, s2: Obj, e: Obj) -> R {
        let s2 = Closure::from_obj(s2).apply(vec![Obj::boxed(0)]);
        Ok(crate::simp::rewrite::exports::and_then_e(m, s1, s2, Expr::from_obj(e))?.into_obj())
    }

    /// `Simp.instMonadSimpSimpM._lam_0 e` (Simp/Main.lean:290, `MonadSimp SimpM`'s `simp`):
    /// `.rfl` when simp leaves the expression unchanged (`Expr.eqv`), else `.step r.expr (←
    /// r.getProof)`. `MonadSimp.Result.rfl` is the scalar constructor 0, `.step` constructor 1.
    #[lean_obj::lean_export(
        "Lean.Meta.Simp.instMonadSimpSimpM._lam_0",
        via = "Lean.Meta.Simp.SimpM",
        boxed
    )]
    pub fn monad_simp_simp(m: &mut SimpM<'_>, e: Obj) -> R {
        use crate::simp::runtime::SimpOps as _;
        use lean_types::lean::meta::tactic::simp::types::ResultApi as _;
        let e = Expr::from_obj(e);
        let r = crate::simp::types::simp(m, e.clone())?;
        if *r.expr() == e {
            return Ok(Obj::boxed(0));
        }
        let expr = r.expr().clone();
        let proof = crate::simp::types::result_get_proof(m.meta_m(), &r)?;
        Ok(Obj::new_ctor(1, [expr.into_obj(), proof.into_obj()], 0).finish())
    }

    /// `Simp.instAndThenDSimproc._lam_0`: `dandThen s₁ (s₂ ()) e`.
    #[lean_obj::lean_export(
        "Lean.Meta.Simp.instAndThenDSimproc._lam_0",
        via = "Lean.Meta.Simp.SimpM",
        boxed
    )]
    pub fn and_then_dsimproc(m: &mut SimpM<'_>, s1: Obj, s2: Obj, e: Obj) -> R {
        let s2 = Closure::from_obj(s2).apply(vec![Obj::boxed(0)]);
        Ok(crate::simp::rewrite::exports::dand_then_e(m, s1, s2, Expr::from_obj(e))?.into_obj())
    }
}

/// `instance : ToFormat SimpTheorem`.
#[lean_obj::lean_export(
    "Lean.Meta.instToFormatSimpTheorem",
    module = "Lean.Meta.Tactic.Simp.SimpTheorems"
)]
pub fn inst_to_format_simp_theorem() -> Closure {
    paps::to_format_simp_theorem()
}

/// `instance : LT Origin`: its only field is a proposition, so the object is the erased `box 0`.
#[lean_obj::lean_export(
    "Lean.Meta.instLTOrigin",
    module = "Lean.Meta.Tactic.Simp.SimpTheorems"
)]
pub fn inst_lt_origin() -> Obj {
    Obj::boxed(0)
}

/// `instance : ToFormat SimprocEntry`.
#[lean_obj::lean_export(
    "Lean.Meta.Simp.instToFormatSimprocEntry",
    module = "Lean.Meta.Tactic.Simp.Simproc"
)]
pub fn inst_to_format_simproc_entry() -> Closure {
    paps::to_format_simproc_entry()
}

/// `instance : BEq SimprocEntry`: `beq e₁ e₂ := e₁.declName == e₂.declName`.
#[lean_obj::lean_export(
    "Lean.Meta.Simp.instBEqSimprocEntry",
    module = "Lean.Meta.Tactic.Simp.Simproc"
)]
pub fn inst_beq_simproc_entry() -> Closure {
    paps::beq_simproc_entry()
}

/// `instance : AndThen Simproc`: `andThen s₁ s₂ := andThen s₁ (s₂ ())`.
#[lean_obj::lean_export(
    "Lean.Meta.Simp.instAndThenSimproc",
    module = "Lean.Meta.Tactic.Simp.Types"
)]
pub fn inst_and_then_simproc() -> Closure {
    paps::and_then_simproc()
}

/// `instance : AndThen DSimproc`: `andThen s₁ s₂ := dandThen s₁ (s₂ ())`.
#[lean_obj::lean_export(
    "Lean.Meta.Simp.instAndThenDSimproc",
    module = "Lean.Meta.Tactic.Simp.Types"
)]
pub fn inst_and_then_dsimproc() -> Closure {
    paps::and_then_dsimproc()
}

/// A `ToExpr` instance: `toExpr` the named function's closure, `toTypeExpr` the type's constant.
fn to_expr_inst<T: Value>(to_expr: Closure, type_name: &Name) -> ToExpr<T>
where
    ToExpr<T>: ToExprApi<T>,
{
    ToExpr::mk(
        to_expr.into_obj(),
        Expr::r#const(type_name.clone(), lean_types::List::nil()),
    )
}

/// `instance : ToExpr LinearExpr`: `LinearExpr.toExpr`, the type `Nat.Internal.Linear.Expr`.
#[lean_obj::lean_export(
    "Lean.Meta.Simp.Arith.Nat.instToExprLinearExpr",
    module = "Lean.Meta.Tactic.Simp.Arith.Nat.Basic"
)]
pub fn nat_inst_to_expr_linear_expr() -> ToExpr<Obj> {
    to_expr_inst(paps::nat_linear_expr_to_expr(), N_NAT_LINEAR_EXPR.get())
}

/// `instance : ToExpr LinearCnstr`: `LinearCnstr.toExpr`, the type `Nat.Internal.Linear.ExprCnstr`.
#[lean_obj::lean_export(
    "Lean.Meta.Simp.Arith.Nat.instToExprLinearCnstr",
    module = "Lean.Meta.Tactic.Simp.Arith.Nat.Basic"
)]
pub fn nat_inst_to_expr_linear_cnstr() -> ToExpr<Obj> {
    to_expr_inst(
        paps::nat_linear_cnstr_to_expr(),
        N_NAT_LINEAR_EXPR_CNSTR.get(),
    )
}

/// `instance : ToExpr Int.Internal.Linear.Poly`: `ofPoly`.
#[lean_obj::lean_export(
    "Lean.Meta.Simp.Arith.Int.instToExprPoly",
    module = "Lean.Meta.Tactic.Simp.Arith.Int.Basic"
)]
pub fn int_inst_to_expr_poly() -> ToExpr<Obj> {
    to_expr_inst(paps::int_of_poly(), N_INT_LINEAR_POLY.get())
}

/// `instance : ToExpr Int.Internal.Linear.Expr`: `ofLinearExpr`.
#[lean_obj::lean_export(
    "Lean.Meta.Simp.Arith.Int.instToExprExpr",
    module = "Lean.Meta.Tactic.Simp.Arith.Int.Basic"
)]
pub fn int_inst_to_expr_expr() -> ToExpr<Obj> {
    to_expr_inst(paps::int_of_linear_expr(), N_INT_LINEAR_EXPR.get())
}
