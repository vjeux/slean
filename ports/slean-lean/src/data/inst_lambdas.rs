//! The compiled lambdas of instances that closed constants build (modules' `lean_consts`): the methods
//! of `instCoeExprExprStructEq` and `instReprData_1` (src/Lean/Expr.lean) and of
//! `OpenDecl.instToString` (src/Lean/Data/OpenDecl.lean), in Rust (the oracle's all-Rust
//! finish line: their closures named the compiled lambdas).

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat, Obj, Value};
use slean_base::term_data;

/// `instance : Coe Expr ExprStructEq := ⟨fun e => ⟨e⟩⟩` (src/Lean/Expr.lean): `ExprStructEq` is a
/// one-field structure, so the coercion is the identity.
#[lean_obj::lean_export("Lean.instCoeExprExprStructEq._lam_0", boxed)]
pub fn inst_coe_expr_expr_struct_eq_lam_0(e: &Obj) -> Obj {
    e.clone()
}

/// `instance : Repr Expr.Data where reprPrec v prec := …` (src/Lean/Expr.lean:184): `Expr.mkData
/// <hash>` with the nonzero range and depth and the set flags, under `Repr.addAppParen`.
#[lean_obj::lean_export("Lean.instReprData_1._lam_0", boxed)]
pub fn inst_repr_data_1_lam_0(v: u64, prec: &Obj) -> Obj {
    let mut r = format!("Expr.mkData {}", term_data::hash(v));
    let loose = term_data::expr_range(v);
    if loose != 0 {
        r.push_str(&format!(" (looseBVarRange := {loose})"));
    }
    let depth = term_data::expr_depth(v);
    if depth != 0 {
        r.push_str(&format!(" (approxDepth := {depth})"));
    }
    for (set, field) in [
        (term_data::expr_has_fvar(v), "hasFVar"),
        (term_data::expr_has_expr_mvar(v), "hasExprMVar"),
        (term_data::expr_has_level_mvar(v), "hasLevelMVar"),
    ] {
        if set {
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
#[lean_obj::lean_export("Lean.OpenDecl.instToString._lam_0")]
pub fn open_decl_inst_to_string_lam_0(_beq: Obj, _to_string: Obj, decl: Obj) -> Obj {
    use lean_types::ListApi as _;
    use lean_types::init::prelude::Name;
    use lean_types::lean::data::open_decl::{OpenDecl, OpenDeclView};
    let s = |n: &Name| {
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
    };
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

/// `toExpr r` of a `DeclarationRange` (src/Lean/Data/DeclarationRange.lean:34):
/// `DeclarationRange.mk ⟨line, column⟩ charUtf16 ⟨endLine, endColumn⟩ endCharUtf16`, each `Nat` a
/// `mkNatLit`.
fn decl_range_to_expr(r: &Obj) -> lean_types::lean::expr::Expr {
    use crate::data::vocab::expr::{mk_app_n, mk_nat_lit};
    use lean_obj::LArray;
    use lean_types::prelude::*;
    let konst = |parts: &[&str]| {
        crate::data::vocab::expr::mk_const(name_of_parts(parts), lean_types::List::nil())
    };
    let nat = |o: &Obj| mk_nat_lit(<Nat as Value>::from_obj(o.clone()));
    let c = r.ctor().expect("a DeclarationRange");
    let pos = |p: &Obj| {
        let pc = p.ctor().expect("a Position");
        mk_app_n(
            konst(&["Lean", "Position", "mk"]),
            &LArray::from_vec(vec![nat(pc.field(0)), nat(pc.field(1))]),
        )
    };
    mk_app_n(
        konst(&["Lean", "DeclarationRange", "mk"]),
        &LArray::from_vec(vec![
            pos(c.field(0)),
            nat(c.field(1)),
            pos(c.field(2)),
            nat(c.field(3)),
        ]),
    )
}

/// A `Name` of string components.
fn name_of_parts(parts: &[&str]) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::{Name, NameApi as _};
    parts
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

/// `instance : ToExpr DeclarationRange`'s `toExpr` (its `_lam_0`).
#[lean_obj::lean_export("Lean.instToExprDeclarationRange._lam_0", reads = line)]
pub fn inst_to_expr_declaration_range_lam_0(r: Obj) -> Obj {
    decl_range_to_expr(&r).into_obj()
}

/// `instance : ToExpr DeclarationRanges`'s `toExpr` (its `_lam_0`, src/Lean/Data/DeclarationRange.lean:43):
/// `DeclarationRanges.mk (toExpr range) (toExpr selectionRange)`.
#[lean_obj::lean_export("Lean.instToExprDeclarationRanges._lam_0", reads = line)]
pub fn inst_to_expr_declaration_ranges_lam_0(r: Obj) -> Obj {
    use crate::data::vocab::expr::mk_app_n;
    use lean_obj::LArray;
    use lean_types::prelude::*;
    let c = r.ctor().expect("a DeclarationRanges");
    mk_app_n(
        crate::data::vocab::expr::mk_const(
            name_of_parts(&["Lean", "DeclarationRanges", "mk"]),
            lean_types::List::nil(),
        ),
        &LArray::from_vec(vec![
            decl_range_to_expr(c.field(0)),
            decl_range_to_expr(c.field(1)),
        ]),
    )
    .into_obj()
}

/// `Option.fromJson?` specialized in `instFromJsonShowMessageResponse` (Lean/Data/Lsp/Window.lean:
/// `def ShowMessageResponse := Option MessageActionItem deriving FromJson`): `null` is `none`,
/// anything else `MessageActionItem`'s.
#[lean_obj::lean_export(
    "Lean.Option.fromJson?._at_.Lean.Lsp.instFromJsonShowMessageResponse.spec_0"
)]
pub fn show_message_response_from_json(j: Obj) -> Obj {
    type T = lean_types::Option<lean_types::lean::data::lsp::window::MessageActionItem>;
    let j = <lean_types::lean::data::json::basic::Json as Value>::from_obj(j);
    crate::data::derive_rt::except(<T as lean_types::derive::FromJson>::from_json::<
        crate::data::derive_rt::Rt,
    >(&j))
    .into_obj()
}

/// `Option.toJson` specialized in `instToJsonShowMessageResponse`: `none` is `null`.
#[lean_obj::lean_export("Lean.Option.toJson._at_.Lean.Lsp.instToJsonShowMessageResponse.spec_0")]
pub fn show_message_response_to_json(o: Obj) -> Obj {
    type T = lean_types::Option<lean_types::lean::data::lsp::window::MessageActionItem>;
    <T as lean_types::derive::ToJson>::to_json::<crate::data::derive_rt::Rt>(&T::from_obj(o))
        .into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkconst(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkConst";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        pap fn p_l_lean_insttoexprdeclarationrange_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instToExprDeclarationRange___lam__0" / 1;
        pap fn p_l_lean_insttoexprdeclarationranges_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instToExprDeclarationRanges___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToExprDeclarationRange", module = "Lean.Data.DeclarationRange")] pub c_l_lean_insttoexprdeclarationrange "Lean.instToExprDeclarationRange" = {
        let v763_x_1 = boxed(0);
        let v762_x_1 = s("DeclarationRange");
        let v762_x_2 = c_l_lean_insttoexprdeclarationrange_lam_0_closed_0();
        let v763_x_2 = f_l_lean_name_mkstr2(v762_x_2.clone(), v762_x_1.clone());
        let v764_x_1 = f_l_lean_mkconst(v763_x_2.clone(), v763_x_1.clone());
        let v764_x_2 = obj(p_l_lean_insttoexprdeclarationrange_lam_0_0());
        ctor(0, [v764_x_2.clone(), v764_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_insttoexprdeclarationrange_lam_0_closed_0 "Lean.instToExprDeclarationRange._lam_0._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToExprDeclarationRanges", module = "Lean.Data.DeclarationRange")] pub c_l_lean_insttoexprdeclarationranges "Lean.instToExprDeclarationRanges" = {
        let v768_x_1 = boxed(0);
        let v767_x_1 = s("DeclarationRanges");
        let v767_x_2 = c_l_lean_insttoexprdeclarationrange_lam_0_closed_0();
        let v768_x_2 = f_l_lean_name_mkstr2(v767_x_2.clone(), v767_x_1.clone());
        let v769_x_1 = f_l_lean_mkconst(v768_x_2.clone(), v768_x_1.clone());
        let v769_x_2 = obj(p_l_lean_insttoexprdeclarationranges_lam_0_0());
        ctor(0, [v769_x_2.clone(), v769_x_1.clone()], 0).finish()
    } }
}
