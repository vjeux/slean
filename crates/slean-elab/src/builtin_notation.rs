//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinNotation.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the built-in notation elaborators that need no syntax quotations to build terms
//! (coercion notations, `@&`, `sorry`, `noindex`, `StateRefT`) and the cdot helpers. The others
//! stay compiled for now.

use crate::options::name_of;
use crate::term::term_elab_m::{elab_term, elab_type, try_postpone_if_none_or_mvar};
use lean_calls::lean::elab::term::term_elab_m::{ensure_has_type, term_throw_error};
use lean_calls::lean::message::{indent_expr, string_to_message_data};
use lean_obj::{HashEq, LArray, LString, LeanLazy, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, Syntax, SyntaxView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::monad::TermM;
use lean_types::prelude::*;

type TermResult<T> = Result<T, Exception>;

fn arg(stx: &Syntax, i: u64) -> Syntax {
    lean_calls::init::prelude::get_arg(stx, &Nat::from_u64(i))
}

fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    lean_calls::init::prelude::is_of_kind(stx.clone(), k)
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

fn throw<T>(m: &mut TermM<'_>, msg: MessageData) -> TermResult<T> {
    term_throw_error(m, msg).map(|_| unreachable!("throwError returns no value"))
}

fn text(s: &str) -> MessageData {
    string_to_message_data(LString::new(s))
}

static TERM_PAREN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "paren"]));
static TERM_TYPE_ASCRIPTION: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "typeAscription"]));
static TERM_TUPLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "tuple"]));
static TERM_CDOT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "cdot"]));
static TERM_BORROWED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "borrowed"]));
static TERM_MACRO_DOLLAR_ARG: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "macroDollarArg"]));
static HYGIENE_INFO: LeanLazy<Name> = LeanLazy::new(|| name_of(&["hygieneInfo"]));
static ST_WORLD: LeanLazy<Name> = LeanLazy::new(|| name_of(&["STWorld"]));
static STATE_REF_T: LeanLazy<Name> = LeanLazy::new(|| name_of(&["StateRefT'"]));

/// `elabCoe`: `↑e`, elaborated and coerced to the (known) expected type.
pub fn elab_coe(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let stx = arg(stx, 1);
    try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let e = elab_term(m, stx, LOption::none(), true, true)?;
    if expected_type_q.get().is_none() {
        return throw(
            m,
            text("invalid coercion notation, expected type is not known"),
        );
    }
    ensure_has_type(m, expected_type_q, e, LOption::none(), LOption::none())
}

/// `elabCoeFunNotation`: `⇑e`.
pub fn elab_coe_fun_notation(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    let x = elab_term(m, arg(stx, 1), LOption::none(), true, true)?;
    match lean_calls::lean::meta::coe::coerce_to_function_q(m.inner_mut(), x.clone())?.get() {
        Some(ty) => Ok(ty.clone()),
        None => throw(
            m,
            MessageData::compose(text("cannot coerce to function"), indent_expr(x)),
        ),
    }
}

/// `elabCoeSortNotation`: `↥e`.
pub fn elab_coe_sort_notation(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    let x = elab_term(m, arg(stx, 1), LOption::none(), true, true)?;
    match lean_calls::lean::meta::coe::coerce_to_sort_q(m.inner_mut(), x.clone())?.get() {
        Some(ty) => Ok(ty.clone()),
        None => throw(
            m,
            MessageData::compose(text("cannot coerce to sort"), indent_expr(x)),
        ),
    }
}

/// `elabBorrowed`: `@& e`, `e` marked as borrowed.
pub fn elab_borrowed(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    if !is_of_kind(&stx, TERM_BORROWED.get()) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let e = elab_term(m, arg(&stx, 1), expected_type_q, true, true)?;
    Ok(lean_calls::lean::compiler::borrowed_annotation::mark_borrowed(e))
}

/// `elabSorry`: a (non-synthetic, unique) `sorry` of the expected type.
pub fn elab_sorry(
    m: &mut TermM<'_>,
    _stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let ty = match expected_type_q.get().cloned() {
        Some(t) => t,
        None => lean_calls::lean::meta::basic::mk_fresh_type_m_var(
            m.inner_mut(),
            lean_types::lean::metavar_context::MetavarKind::Natural as u8,
            Name::anonymous(),
        )?,
    };
    lean_calls::lean::meta::sorry::mk_labeled_sorry(m.inner_mut(), ty, false, true)
}

/// `isCDotBinderKind k`: the kinds that delimit a cdot function.
pub fn is_cdot_binder_kind(k: &Name) -> bool {
    name_beq(k, TERM_PAREN.get())
        || name_beq(k, TERM_TYPE_ASCRIPTION.get())
        || name_beq(k, TERM_TUPLE.get())
}

/// `isCDotForInfo s hygieneInfo?`: whether `s` is a cdot with that hygiene info (any cdot when
/// none is given).
pub fn is_cdot_for_info(s: Syntax, hygiene_info_q: &LOption<Name>) -> bool {
    if !is_of_kind(&s, TERM_CDOT.get()) {
        return false;
    }
    let h = arg(&s, 1);
    if !is_of_kind(&h, HYGIENE_INFO.get()) {
        return false;
    }
    match hygiene_info_q.get() {
        Some(info) => {
            let h = lean_types::init::prelude::TSyntax::mk(h);
            name_beq(&lean_calls::init::meta::defs::get_hygiene_info(&h), info)
        }
        None => true,
    }
}

/// `hasCDot s info?`: whether `s` holds a matching cdot, not looking inside cdot binders.
pub fn has_cdot(s: &Syntax, info_q: &LOption<Name>) -> bool {
    match s.view() {
        SyntaxView::Node { kind, args, .. } => {
            if is_cdot_binder_kind(kind) {
                false
            } else if is_cdot_for_info(s.clone(), info_q) {
                true
            } else {
                args.iter().any(|a| has_cdot(a, info_q))
            }
        }
        _ => false,
    }
}

/// `hasCDot`'s entry.
pub fn has_cdot_entry(s: Syntax, info_q: &LOption<Name>) -> bool {
    has_cdot(&s, info_q)
}

/// `elabStateRefT`: `StateRefT σ m`, as `StateRefT' ω σ m` for a world `ω` with `STWorld ω m`.
pub fn elab_state_ref_t(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    use lean_calls::lean::expr::mk_sort;
    let sigma = elab_type(m, arg(stx, 1))?;
    let mut m_stx = arg(stx, 2);
    if name_beq(
        &lean_calls::init::prelude::get_kind(m_stx.clone()),
        TERM_MACRO_DOLLAR_ARG.get(),
    ) {
        m_stx = arg(&m_stx, 1);
    }
    let one = || mk_sort(lean_calls::lean::level::LEVEL_ONE.get().clone());
    let arrow = lean_calls::lean::core_m::mk_arrow(m.inner_mut().inner_mut(), one(), one())?;
    let mon = elab_term(m, m_stx, LOption::some(arrow), true, true)?;
    let omega = lean_calls::lean::meta::basic::mk_fresh_expr_m_var(
        m.inner_mut(),
        LOption::some(one()),
        lean_types::lean::metavar_context::MetavarKind::Natural as u8,
        Name::anonymous(),
    )?;
    let st_world = lean_calls::lean::meta::app_builder::mk_app_m(
        m.inner_mut(),
        ST_WORLD.get().clone(),
        LArray::from_vec(vec![omega.clone(), mon.clone()]),
    )?;
    crate::term::term_elab_m::mk_inst_mvar(m, st_world, LOption::none())?;
    lean_calls::lean::meta::app_builder::mk_app_m(
        m.inner_mut(),
        STATE_REF_T.get().clone(),
        LArray::from_vec(vec![omega, sigma, mon]),
    )
}

/// `elabNoindex`: `no_index e`, `e` annotated for the discrimination trees.
pub fn elab_noindex(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let e = elab_term(m, arg(stx, 1), expected_type_q, true, true)?;
    Ok(lean_calls::lean::meta::discr_tree::basic::mk_noindex_annotation(e))
}

static TERM_HYGIENIC_LPAREN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hygienicLParen"]));

/// `elabTypeAscription`: `(e : type)` (`e` elaborated against `type`) and `(e :)` (`e`
/// elaborated without postponing, then checked against the expected type).
pub fn elab_type_ascription(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_calls::init::prelude::{matches_ident, matches_null};
    let unsupported = || Err(crate::exception::unsupported_syntax_exception());
    if !is_of_kind(&stx, TERM_TYPE_ASCRIPTION.get()) {
        return unsupported();
    }
    let lparen = arg(&stx, 0);
    if !is_of_kind(&lparen, TERM_HYGIENIC_LPAREN.get()) {
        return unsupported();
    }
    let hygiene = arg(&lparen, 1);
    if !is_of_kind(&hygiene, HYGIENE_INFO.get())
        || !matches_ident(&arg(&hygiene, 0), &Name::anonymous())
    {
        return unsupported();
    }
    let e = arg(&stx, 1);
    let ty = arg(&stx, 3);
    if matches_null(ty.clone(), &Nat::from_u64(1)) {
        let ty_stx = arg(&ty, 0);
        let ty = crate::synthetic_m_vars::with_synthesize(m, |m| elab_type(m, ty_stx), 0)?;
        let e = elab_term(m, e, LOption::some(ty.clone()), true, true)?;
        ensure_has_type(m, LOption::some(ty), e, LOption::none(), LOption::none())
    } else if matches_null(ty, &Nat::from_u64(0)) {
        let e = crate::synthetic_m_vars::with_synthesize(
            m,
            |m| elab_term(m, e, LOption::none(), true, true),
            1,
        )?;
        ensure_has_type(m, expected_type_q, e, LOption::none(), LOption::none())
    } else {
        unsupported()
    }
}

/// `isSubstCandidate lhs rhs`: `lhs` is a free variable `rhs` does not depend on.
pub fn is_subst_candidate(
    m: &mut lean_types::monad::MetaM<'_>,
    lhs: &Expr,
    rhs: Expr,
) -> TermResult<bool> {
    use lean_types::lean::expr::ExprView;
    let ExprView::Fvar { fvar_id } = lhs.view() else {
        return Ok(false);
    };
    Ok(
        !lean_calls::lean::elab::builtin_notation::expr_depends_on_at_is_subst_candidate(
            m,
            rhs,
            fvar_id.clone(),
        )?,
    )
}
