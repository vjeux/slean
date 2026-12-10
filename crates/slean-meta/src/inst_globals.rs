//! The hand-written instances of Lean v4.36.0's Meta modules (Copyright Microsoft Corporation and
//! Lean FRO, Apache 2.0), built from their sources as the modules' globals (spec 002 FR16): each
//! is the instance's structure (or, for a one-method class, its method closure) over the Rust
//! port of its methods. Derived instances are lean-derive's (PORTING.md), never built here.
//! Sources: `Lean/Meta/RecursorInfo.lean`, `Lean/Meta/TransparencyMode.lean`,
//! `Lean/Meta/DiscrTree/Basic.lean`, `Lean/Meta/Instances.lean`, `Lean/Meta/UnificationHint.lean`.

#![forbid(unsafe_code)]

use lean_calls::lean as lc;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::meta::discr_tree::types::{Key, KeyView};
use lean_types::lean::to_expr::{ToExpr, ToExprApi as _};
use slean_core::rt::views::*;

slean_core::static_name! {
    N_KEY = "Lean.Meta.DiscrTree.Key";
    N_KEY_CONST = "Lean.Meta.DiscrTree.Key.const";
    N_KEY_FVAR = "Lean.Meta.DiscrTree.Key.fvar";
    N_KEY_LIT = "Lean.Meta.DiscrTree.Key.lit";
    N_KEY_STAR = "Lean.Meta.DiscrTree.Key.star";
    N_KEY_OTHER = "Lean.Meta.DiscrTree.Key.other";
    N_KEY_ARROW = "Lean.Meta.DiscrTree.Key.arrow";
    N_KEY_PROJ = "Lean.Meta.DiscrTree.Key.proj";
    N_FVAR_ID_MK = "Lean.FVarId.mk";
    N_LITERAL_NAT_VAL = "Lean.Literal.natVal";
    N_LITERAL_STR_VAL = "Lean.Literal.strVal";
}

/// A one-argument method as its closure.
fn method1(f: fn(Obj) -> Obj) -> Closure {
    Closure::from_fn(1, move |mut args| f(args.remove(0)))
}

// -------------------------------------------------------------------------------------------------
// RecursorInfo, TransparencyMode

/// `instance : ToString RecursorUnivLevelPos`: `motive` is `"<motive-univ>"`, `majorType idx`
/// is `toString idx`.
pub fn inst_to_string_recursor_univ_level_pos() -> Closure {
    use lean_types::lean::meta::recursor_info::{RecursorUnivLevelPos, RecursorUnivLevelPosView};
    method1(|x| {
        let p = RecursorUnivLevelPos::from_obj(x);
        let s = match p.view() {
            RecursorUnivLevelPosView::Motive => LString::new("<motive-univ>"),
            RecursorUnivLevelPosView::MajorType { idx } => {
                lean_calls::init::data::repr::repr_fast(idx.clone())
            }
            _ => unreachable!(),
        };
        s.into_obj()
    })
}

/// `instance : ToString TransparencyMode := ⟨TransparencyMode.toString⟩`.
pub fn transparency_mode_inst_to_string() -> Closure {
    method1(|x| {
        let m =
            TransparencyMode::from_repr(x.unbox().expect("TransparencyMode: a boxed scalar") as u8);
        crate::small_utils2::exports::transparency_to_string(m).into_obj()
    })
}

// -------------------------------------------------------------------------------------------------
// DiscrTree.Key

/// `instance : LT Key`: its only field is a proposition, so the object is the erased `box 0`.
pub fn inst_lt_key() -> Obj {
    Obj::boxed(0)
}

/// `instance : ToFormat Key := ⟨Key.format⟩`.
pub fn inst_to_format_key() -> Closure {
    method1(|x| lc::meta::discr_tree::basic::key_format(Key::from_obj(x)).into_obj())
}

fn cnst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

/// `toExpr` of `Name` (`Name.toExprAux`).
fn name_to_expr(n: &Name) -> Expr {
    lc::to_expr::name_to_expr_aux(n.clone())
}

/// `toExpr` of `Nat` (`mkNatLit`).
fn nat_to_expr(n: &Nat) -> Expr {
    lc::expr::mk_nat_lit(n.clone())
}

/// `toExpr` of `FVarId`: `mkApp (mkConst ``FVarId.mk) (toExpr fvarId.name)`.
fn fvar_id_to_expr(id: &lean_types::lean::expr::FVarId) -> Expr {
    use lean_types::lean::expr::FVarIdApi as _;
    Expr::app(cnst(N_FVAR_ID_MK.get()), name_to_expr(id.name()))
}

/// `toExpr` of `Literal`: the constructor applied to the literal itself (`.lit l`).
fn literal_to_expr(l: &lean_types::lean::expr::Literal) -> Expr {
    use lean_types::lean::expr::LiteralView;
    let ctor = match l.view() {
        LiteralView::NatVal { .. } => N_LITERAL_NAT_VAL.get(),
        LiteralView::StrVal { .. } => N_LITERAL_STR_VAL.get(),
        _ => unreachable!(),
    };
    Expr::app(cnst(ctor), Expr::lit(l.clone()))
}

/// `toExpr` of `Key` (DiscrTree/Basic.lean's `instance : ToExpr Key`).
pub fn key_to_expr(k: &Key) -> Expr {
    match k.view() {
        KeyView::Const { a0, a1 } => Expr::app(
            Expr::app(cnst(N_KEY_CONST.get()), name_to_expr(a0)),
            nat_to_expr(a1),
        ),
        KeyView::Fvar { a0, a1 } => Expr::app(
            Expr::app(cnst(N_KEY_FVAR.get()), fvar_id_to_expr(a0)),
            nat_to_expr(a1),
        ),
        KeyView::Lit { a0 } => Expr::app(cnst(N_KEY_LIT.get()), literal_to_expr(a0)),
        KeyView::Star => cnst(N_KEY_STAR.get()),
        KeyView::Other => cnst(N_KEY_OTHER.get()),
        KeyView::Arrow => cnst(N_KEY_ARROW.get()),
        KeyView::Proj { a0, a1, a2 } => Expr::app(
            Expr::app(
                Expr::app(cnst(N_KEY_PROJ.get()), name_to_expr(a0)),
                nat_to_expr(a1),
            ),
            nat_to_expr(a2),
        ),
        _ => unreachable!(),
    }
}

/// `instance : ToExpr Key`: `toExpr` as above, `toTypeExpr := mkConst ``Key`.
pub fn inst_to_expr_key() -> ToExpr<Key> {
    let to_expr = method1(|x| key_to_expr(&Key::from_obj(x)).into_obj());
    ToExpr::mk(to_expr.into_obj(), cnst(N_KEY.get()))
}

// -------------------------------------------------------------------------------------------------
// Instances, UnificationHint

/// `format n` for a name: `ToFormat Name`'s `n.toString` as text.
fn name_format(n: &Name) -> Format {
    Format::text(lean_calls::init::data::to_string::name::to_string(
        n.clone(),
        true,
    ))
}

/// `instance : ToFormat InstanceEntry`: the global name, else `"<local>"`.
pub fn inst_to_format_instance_entry() -> Closure {
    use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi as _};
    method1(|x| {
        let e = InstanceEntry::from_obj(x);
        match e.global_name_q().get() {
            Some(n) => name_format(n).into_obj(),
            None => Format::text(LString::new("<local>")).into_obj(),
        }
    })
}

/// `instance : ToFormat UnificationHints`: `format h.discrTree`, the tree's names by
/// `ToFormat Name`.
pub fn inst_to_format_unification_hints() -> Closure {
    method1(|x| {
        let tree: lean_types::lean::meta::discr_tree::types::DiscrTree<Name> = Value::from_obj(x);
        let fmt = Closure::from_fn(1, |mut a| {
            name_format(&Name::from_obj(a.remove(0))).into_obj()
        });
        let inst =
            lean_types::init::data::format::basic::ToFormat::<Name>::from_obj(fmt.into_obj());
        lc::meta::discr_tree::basic::discr_tree_format(inst, tree).into_obj()
    })
}
