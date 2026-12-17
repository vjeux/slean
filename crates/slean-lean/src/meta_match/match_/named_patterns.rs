//! `Lean.Meta.Match.NamedPatterns` (`Lean/Meta/Match/NamedPatterns.lean`): helper functions
//! around named patterns (`x@h:p`, `namedPattern x p h`).

use crate::meta::basic::MetaM;
use crate::meta::transform::{self, Step};
use crate::meta_match::util::*;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

crate::meta_match_name! {
    NAMED_PATTERN = "namedPattern",
}

/// `mkNamedPattern x h p`.
pub fn mk_named_pattern(m: &mut MetaM<'_>, x: Expr, h: Expr, p: Expr) -> R<Expr> {
    mk_app_m(m, NAMED_PATTERN.get(), &[x, p, h])
}

/// `isNamedPattern e`.
pub fn is_named_pattern(e: &Expr) -> bool {
    let e = consume_mdata(e);
    get_app_num_args(e) == 4 && is_const_of(consume_mdata(get_app_fn(e)), NAMED_PATTERN.get())
}

/// `isNamedPattern? e`.
pub fn is_named_pattern_q(e: &Expr) -> Option<Expr> {
    let e = consume_mdata(e);
    if get_app_num_args(e) == 4 && is_const_of(consume_mdata(get_app_fn(e)), NAMED_PATTERN.get()) {
        Some(e.clone())
    } else {
        None
    }
}

/// `unfoldNamedPattern e`.
pub fn unfold_named_pattern(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    let mut visit = |m: &mut MetaM<'_>, e: &Expr| -> R<Step> {
        if let Some(e) = is_named_pattern_q(e)
            && let Some(e_new) = crate::meta::whnf::unfold_definition_q(m, &e, false)?
        {
            return Ok(Step::Visit(e_new));
        }
        Ok(Step::Continue(None))
    };
    transform::transform(m, e, &mut visit, &mut transform::meta_done, false, false)
}

/// The name `namedPattern`.
pub fn named_pattern_name() -> &'static Name {
    NAMED_PATTERN.get()
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Match.mkNamedPattern", boxed)]
    pub fn mk_named_pattern(m: &mut MetaM<'_>, x: Expr, h: Expr, p: Expr) -> R<Expr> {
        super::mk_named_pattern(m, x, h, p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.isNamedPattern", boxed)]
    pub fn is_named_pattern(e: &Expr) -> bool {
        super::is_named_pattern(e)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.isNamedPattern?", boxed)]
    pub fn is_named_pattern_q(e: &Expr) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(super::is_named_pattern_q(e))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.unfoldNamedPattern", boxed)]
    pub fn unfold_named_pattern(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
        super::unfold_named_pattern(m, &e)
    }
}
