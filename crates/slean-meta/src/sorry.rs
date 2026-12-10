//! Port of Lean v4.36.0's `src/Lean/Meta/Sorry.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: the pure readers of labeled `sorry`s (`SorryLabelView.decode?`,
//! `isLabeledSorry?`, `Expr.getSorry?`). The builders (`mkSorry`, `mkLabeledSorry`,
//! `SorryLabelView.encode`) and the `forEachSorryM` traversals stay compiled.

#![forbid(unsafe_code)]

use lean_calls::lean as lc;
use lean_obj::Nat;
use lean_types::lean::data::declaration_range::{
    DeclarationLocation, DeclarationLocationApi as _, DeclarationRange, DeclarationRangeApi as _,
};
use lean_types::lean::data::position::{Position, PositionApi as _};
use lean_types::lean::meta::sorry::{SorryLabelView, SorryLabelViewApi as _};
use slean_core::rt::views::*;

slean_core::static_name! {
    N_SORRY_AX = "sorryAx";
    N_FUNCTION_CONST = "Function.const";
    N_UNIT_UNIT = "Unit.unit";
}

/// `SorryLabelView.decode? name`.
pub fn decode_q(name: &Name) -> Option<SorryLabelView> {
    if !lean_calls::init::prelude::has_macro_scopes(name) {
        return None;
    }
    let erased = lean_calls::init::prelude::erase_macro_scopes(name);
    let NameView::Str { pre, str: s } = erased.view() else {
        return None;
    };
    if s.as_str() != "_sorry" {
        return None;
    }
    // `.num (.num (.num (.num (.num (.num module posLine) posCol) endLine) endCol) charUtf16) endCharUtf16`.
    let mut nums: Vec<Nat> = Vec::with_capacity(6);
    let mut cur = pre.clone();
    for _ in 0..6 {
        let NameView::Num { pre, i } = cur.view() else {
            return None;
        };
        nums.push(i.clone());
        let p = pre.clone();
        cur = p;
    }
    let (end_char, char_utf16, end_col, end_line, pos_col, pos_line) = (
        nums[0].clone(),
        nums[1].clone(),
        nums[2].clone(),
        nums[3].clone(),
        nums[4].clone(),
        nums[5].clone(),
    );
    let range = DeclarationRange::mk(
        Position::mk(pos_line, pos_col),
        char_utf16,
        Position::mk(end_line, end_col),
        end_char,
    );
    Some(SorryLabelView::mk(lean_types::Option::some(
        DeclarationLocation::mk(cur, range),
    )))
}

/// `isLabeledSorry? e`.
pub fn is_labeled_sorry_q(e: &Expr) -> Option<SorryLabelView> {
    if !matches!(e.get_app_fn().view(), ExprView::Const { decl_name, .. } if decl_name == N_SORRY_AX.get())
    {
        return None;
    }
    let args = e.get_app_args();
    if args.len() < 3 {
        return None;
    }
    let arg = &args[2];
    if let Some(tag) = lc::util::recognizers::name_q(arg.clone()).get() {
        return decode_q(tag);
    }
    if !lc::expr::is_app_of_arity(arg, N_FUNCTION_CONST.get(), Nat::small(4)) {
        return None;
    }
    let a = arg.get_app_args();
    if !lc::expr::is_app_of_arity(&a[2], N_UNIT_UNIT.get(), Nat::small(0)) {
        return None;
    }
    let tag = lc::util::recognizers::name_q(a[3].clone()).get().cloned()?;
    decode_q(&tag)
}

/// `e.getSorry?`.
pub fn get_sorry_q(e: &Expr) -> Option<Expr> {
    if !lc::util::sorry::is_sorry(e) {
        return None;
    }
    let n = e.get_app_num_args();
    let k = if is_labeled_sorry_q(e).is_some() {
        n.saturating_sub(3)
    } else {
        n.saturating_sub(2)
    };
    Some(lc::expr::get_bounded_app_fn(Nat::small(k), e))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn decode_q(name: &Name) -> lean_types::Option<SorryLabelView> {
        lean_types::Option::from_option(super::decode_q(name))
    }
    pub fn is_labeled_sorry_q(e: &Expr) -> lean_types::Option<SorryLabelView> {
        lean_types::Option::from_option(super::is_labeled_sorry_q(e))
    }
    pub fn get_sorry_q(e: &Expr) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(super::get_sorry_q(e))
    }
}
