//! The compiled lambdas of instances that abi-gen's constants build (`gen_constants`): the methods
//! of `instCoeExprExprStructEq` and `instReprData_1` (src/Lean/Expr.lean) and of
//! `OpenDecl.instToString` (src/Lean/Data/OpenDecl.lean), in Rust (the oracle's all-Rust
//! finish line: their closures named the compiled lambdas).

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat, Obj, Value};

/// `instance : Coe Expr ExprStructEq := ⟨fun e => ⟨e⟩⟩` (src/Lean/Expr.lean): `ExprStructEq` is a
/// one-field structure, so the coercion is the identity.
pub fn inst_coe_expr_expr_struct_eq_lam_0(e: &Obj) -> Obj {
    e.clone()
}

/// `instance : Repr Expr.Data where reprPrec v prec := …` (src/Lean/Expr.lean:184): `Expr.mkData
/// <hash>` with the nonzero range and depth and the set flags, under `Repr.addAppParen`.
pub fn inst_repr_data_1_lam_0(v: u64, prec: &Obj) -> Obj {
    // Expr.Data's layout: the hash in bits 0-31, approxDepth in 32-39, the flags in 40-42 and
    // looseBVarRange in 44-63.
    let mut r = format!("Expr.mkData {}", v as u32);
    let loose = (v >> 44) as u32;
    if loose != 0 {
        r.push_str(&format!(" (looseBVarRange := {loose})"));
    }
    let depth = ((v >> 32) & 255) as u8;
    if depth != 0 {
        r.push_str(&format!(" (approxDepth := {depth})"));
    }
    for (bit, field) in [(40, "hasFVar"), (41, "hasExprMVar"), (42, "hasLevelMVar")] {
        if (v >> bit) & 1 == 1 {
            r.push_str(&format!(" ({field} := true)"));
        }
    }
    let prec = <Nat as Value>::from_obj(prec.clone());
    lean_types::derive::add_app_paren(
        lean_types::derive::text(&r),
        prec.to_u64().unwrap_or(u64::MAX),
    )
    .into_obj()
}

/// `instance : ToString OpenDecl` (src/Lean/Data/OpenDecl.lean:25): `explicit id decl` is
/// `id → decl` and `simple ns ex` is `ns`, with ` hiding [a, b]` when `ex` isn't empty. Its two
/// captured arguments (the `BEq Name` and `ToString Name` instances) are those of `Name`.
pub fn open_decl_inst_to_string_lam_0(_beq: Obj, _to_string: Obj, decl: Obj) -> Obj {
    use lean_types::ListApi as _;
    use lean_types::init::prelude::Name;
    use lean_types::lean::data::open_decl::{OpenDecl, OpenDeclView};
    let s = |n: &Name| lean_calls::init::data::to_string::name::to_string(n.clone(), true);
    let decl = <OpenDecl as Value>::from_obj(decl);
    let out = match decl.view() {
        OpenDeclView::Explicit { id, decl_name } => {
            format!("{} → {}", s(id).as_str(), s(decl_name).as_str())
        }
        OpenDeclView::Simple { ns, except } => {
            let mut out = s(ns).as_str().to_string();
            let names: Vec<String> = except.iter().map(|n| s(&n).as_str().to_string()).collect();
            if !names.is_empty() {
                out.push_str(" hiding [");
                out.push_str(&names.join(", "));
                out.push(']');
            }
            out
        }
        _ => unreachable!("OpenDecl has two constructors"),
    };
    LString::new(&out).into_obj()
}
