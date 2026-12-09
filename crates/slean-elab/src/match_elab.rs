//! Port of Lean v4.36.0's `src/Lean/Elab/Match.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): `match` elaboration helpers on the safe API. The pattern elaboration, dependent
//! elimination and alternative elaboration stay compiled for now.

use crate::options::name_of;
use crate::term::term_elab_m as tem;
use lean_obj::closure::Closure;
use lean_obj::{LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{CoreM, TermM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};

type Result<T> = core::result::Result<T, Exception>;

static IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));
static TERM_EXPLICIT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicit"]));
static TERM_SYNTHETIC_HOLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "syntheticHole"]));
static H: LeanLazy<Name> = LeanLazy::new(|| name_of(&["h"]));

fn arg(stx: &Syntax, i: u64) -> Syntax {
    lean_calls::init::prelude::get_arg(stx, &Nat::from_u64(i))
}

fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    lean_calls::init::prelude::is_of_kind(stx.clone(), k)
}

/// `mkUserNameFor e`: a fresh user name for a discriminant, after the variable's own name.
pub fn mk_user_name_for(m: &mut TermM<'_>, e: Expr) -> Result<Name> {
    match e.view() {
        ExprView::Fvar { fvar_id } => {
            let n = lean_calls::lean::meta::basic::get_user_name(m.inner_mut(), fvar_id.clone())?;
            lean_calls::lean::core_m::mk_fresh_user_name(m.inner_mut().inner_mut(), n)
        }
        _ => lean_calls::lean::elab::app::mk_fresh_binder_name_at_mk_motive(
            m.inner_mut().inner_mut(),
        ),
    }
}

/// `isAtomicDiscr discr`: an identifier, `@x` or `?x` (aborting on a missing discriminant).
pub fn is_atomic_discr(m: &mut TermM<'_>, discr: Syntax) -> Result<bool> {
    let _ = m;
    if is_of_kind(&discr, IDENT.get()) {
        return Ok(true);
    }
    if (is_of_kind(&discr, TERM_EXPLICIT.get()) || is_of_kind(&discr, TERM_SYNTHETIC_HOLE.get()))
        && is_of_kind(&arg(&discr, 1), IDENT.get())
    {
        return Ok(true);
    }
    if lean_calls::init::prelude::is_missing(&discr) {
        return Err(crate::exception::abort_term_exception());
    }
    Ok(false)
}

/// `elabAtomicDiscr discr`: the term of a discriminant annotation.
pub fn elab_atomic_discr(m: &mut TermM<'_>, discr: &Syntax) -> Result<Expr> {
    tem::elab_term(m, arg(discr, 1), LOption::none(), true, true)
}

/// `mkFreshDiscrIdentFrom stx`: a fresh `h` identifier with `stx`'s source information.
pub fn mk_fresh_discr_ident_from(m: &mut CoreM<'_>, stx: &Syntax) -> Result<Syntax> {
    let n = lean_calls::lean::core_m::mk_fresh_user_name(m, H.get().clone())?;
    Ok(lean_calls::init::meta::defs::mk_ident_from(stx, n, false)
        .raw()
        .clone())
}

/// `elabInaccessible`: `.(e)`.
pub fn elab_inaccessible(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let e = tem::elab_term(m, arg(stx, 1), expected_type_q, true, true)?;
    Ok(lean_calls::lean::expr::mk_inaccessible(e))
}

/// `withPatternElabConfig x`: `x` in pattern mode without error-to-`sorry`.
pub fn with_pattern_elab_config(m: &mut TermM<'_>, x: Obj) -> Result<Obj> {
    let ctx = m
        .ctx()
        .clone()
        .with_err_to_sorry(false)
        .with_in_pattern(true);
    m.with_ctx(&ctx, |m| {
        Closure::cast_ref(&x)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}
