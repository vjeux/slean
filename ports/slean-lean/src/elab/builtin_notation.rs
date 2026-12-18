//! Port of Lean v4.35.0's `src/Lean/Elab/BuiltinNotation.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the built-in notation elaborators that need no syntax quotations to build terms
//! (coercion notations, `@&`, `sorry`, `noindex`, `StateRefT`) and the cdot helpers. The others
//! stay compiled for now.

use crate::elab::options::name_of;
use crate::elab::term::term_elab_m::{elab_term, elab_type, try_postpone_if_none_or_mvar};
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
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i))
}

fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

fn throw<T>(m: &mut TermM<'_>, msg: MessageData) -> TermResult<T> {
    crate::elab::term::term_elab_m::throw_error_spec(m, msg)
        .map(|_| unreachable!("throwError returns no value"))
}

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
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
#[lean_obj::builtin_term_elab(
    "coeNotation",
    decl = "Lean.Elab.Term.elabCoe",
    lean_src = "Lean/Elab/BuiltinNotation.lean:19",
    range = "19:33-25:31",
    selection = "19:37-19:44"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabCoe", boxed)]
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
    crate::elab::term::term_elab_m::ensure_has_type(
        m,
        expected_type_q,
        e,
        LOption::none(),
        LOption::none(),
    )
}

/// `elabCoeFunNotation`: `⇑e`.
#[lean_obj::builtin_term_elab(
    "coeFunNotation",
    decl = "Lean.Elab.Term.elabCoeFunNotation",
    lean_src = "Lean/Elab/BuiltinNotation.lean:27",
    range = "27:36-32:56",
    selection = "27:40-27:58"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabCoeFunNotation", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_coe_fun_notation(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    let x = elab_term(m, arg(stx, 1), LOption::none(), true, true)?;
    match crate::meta::coe::exports::coerce_to_function_q(m.inner_mut(), x.clone())?.get() {
        Some(ty) => Ok(ty.clone()),
        None => throw(
            m,
            MessageData::compose(
                text("cannot coerce to function"),
                crate::data::vocab::message_format::indent_expr_port(x),
            ),
        ),
    }
}

/// `elabCoeSortNotation`: `↥e`.
#[lean_obj::builtin_term_elab(
    "coeSortNotation",
    decl = "Lean.Elab.Term.elabCoeSortNotation",
    lean_src = "Lean/Elab/BuiltinNotation.lean:34",
    range = "34:37-39:52",
    selection = "34:41-34:60"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabCoeSortNotation", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_coe_sort_notation(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    let x = elab_term(m, arg(stx, 1), LOption::none(), true, true)?;
    match crate::meta::coe::exports::coerce_to_sort_q(m.inner_mut(), x.clone())?.get() {
        Some(ty) => Ok(ty.clone()),
        None => throw(
            m,
            MessageData::compose(
                text("cannot coerce to sort"),
                crate::data::vocab::message_format::indent_expr_port(x),
            ),
        ),
    }
}

/// `elabBorrowed`: `@& e`, `e` marked as borrowed.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.borrowed",
    decl = "Lean.Elab.Term.elabBorrowed",
    lean_src = "Lean/Elab/BuiltinNotation.lean:79",
    range = "79:30-82:31",
    selection = "79:34-79:46"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabBorrowed", boxed)]
pub fn elab_borrowed(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    if !is_of_kind(&stx, TERM_BORROWED.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let e = elab_term(m, arg(&stx, 1), expected_type_q, true, true)?;
    Ok(crate::compiler_ir::compiler::borrowed_annotation::mark_borrowed(e))
}

/// `elabSorry`: a (non-synthetic, unique) `sorry` of the expected type.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.sorry",
    decl = "Lean.Elab.Term.elabSorry",
    lean_src = "Lean/Elab/BuiltinNotation.lean:207",
    range = "207:29-209:64",
    selection = "207:33-207:42"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabSorry", boxed, red_arg(x1, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_sorry(
    m: &mut TermM<'_>,
    _stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let ty = match expected_type_q.get().cloned() {
        Some(t) => t,
        None => crate::meta::meta_basic::exports::mk_fresh_type_mvar(
            m.inner_mut(),
            lean_types::lean::metavar_context::MetavarKind::Natural,
            Name::anonymous(),
        )?,
    };
    crate::meta::sorry::exports::mk_labeled_sorry(m.inner_mut(), ty, false, true)
}

/// `isCDotBinderKind k`: the kinds that delimit a cdot function.
#[lean_obj::lean_export("Lean.Elab.Term.isCDotBinderKind", boxed)]
pub fn is_cdot_binder_kind(k: &Name) -> bool {
    name_beq(k, TERM_PAREN.get())
        || name_beq(k, TERM_TYPE_ASCRIPTION.get())
        || name_beq(k, TERM_TUPLE.get())
}

/// `isCDotForInfo s hygieneInfo?`: whether `s` is a cdot with that hygiene info (any cdot when
/// none is given).
#[lean_obj::lean_export("Lean.Elab.Term.isCDotForInfo", boxed)]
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
            name_beq(
                &slean_init::core_data::init::meta::defs::tsyntax_get_hygiene_info(&h),
                info,
            )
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
#[lean_obj::lean_export("Lean.Elab.Term.hasCDot", boxed)]
pub fn has_cdot_entry(s: Syntax, info_q: &LOption<Name>) -> bool {
    has_cdot(&s, info_q)
}

/// `elabStateRefT`: `StateRefT σ m`, as `StateRefT' ω σ m` for a world `ω` with `STWorld ω m`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.stateRefT",
    decl = "Lean.Elab.Term.elabStateRefT",
    lean_src = "Lean/Elab/BuiltinNotation.lean:424",
    range = "424:31-433:32",
    selection = "424:35-424:48"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabStateRefT", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_state_ref_t(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    let sigma = elab_type(m, arg(stx, 1))?;
    let mut m_stx = arg(stx, 2);
    if name_beq(
        &slean_init::core_data::init::prelude::syntax_get_kind(m_stx.clone()),
        TERM_MACRO_DOLLAR_ARG.get(),
    ) {
        m_stx = arg(&m_stx, 1);
    }
    let one = || {
        crate::data::vocab::expr::mk_sort(crate::lean_globals::lean::level::LEVEL_ONE.get().clone())
    };
    let arrow = crate::env::core_m_ops::mk_arrow(m.inner_mut().inner_mut(), one(), one())?;
    let mon = elab_term(m, m_stx, LOption::some(arrow), true, true)?;
    let omega = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut(),
        LOption::some(one()),
        lean_types::lean::metavar_context::MetavarKind::Natural,
        Name::anonymous(),
    )?;
    let st_world = crate::meta::app_builder::exports::mk_app_m(
        m.inner_mut(),
        ST_WORLD.get().clone(),
        LArray::from_vec(vec![omega.clone(), mon.clone()]),
    )?;
    crate::elab::term::term_elab_m::mk_inst_mvar(m, st_world, LOption::none())?;
    crate::meta::app_builder::exports::mk_app_m(
        m.inner_mut(),
        STATE_REF_T.get().clone(),
        LArray::from_vec(vec![omega, sigma, mon]),
    )
}

/// `elabNoindex`: `no_index e`, `e` annotated for the discrimination trees.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.noindex",
    decl = "Lean.Elab.Term.elabNoindex",
    lean_src = "Lean/Elab/BuiltinNotation.lean:435",
    range = "435:29-437:40",
    selection = "435:33-435:44"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabNoindex", boxed)]
pub fn elab_noindex(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let e = elab_term(m, arg(stx, 1), expected_type_q, true, true)?;
    Ok(crate::meta::discr_tree::basic::exports::mk_noindex_annotation(e))
}

static TERM_HYGIENIC_LPAREN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hygienicLParen"]));

/// `elabTypeAscription`: `(e : type)` (`e` elaborated against `type`) and `(e :)` (`e`
/// elaborated without postponing, then checked against the expected type).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.typeAscription",
    decl = "Lean.Elab.Term.elabTypeAscription",
    lean_src = "Lean/Elab/BuiltinNotation.lean:315",
    range = "315:36-323:34",
    selection = "315:40-315:58"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabTypeAscription", boxed)]
pub fn elab_type_ascription(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let unsupported = || Err(crate::elab::exception::unsupported_syntax_exception());
    if !is_of_kind(&stx, TERM_TYPE_ASCRIPTION.get()) {
        return unsupported();
    }
    let lparen = arg(&stx, 0);
    if !is_of_kind(&lparen, TERM_HYGIENIC_LPAREN.get()) {
        return unsupported();
    }
    let hygiene = arg(&lparen, 1);
    if !is_of_kind(&hygiene, HYGIENE_INFO.get())
        || !slean_init::core_data::init::prelude::syntax_matches_ident(
            &arg(&hygiene, 0),
            &Name::anonymous(),
        )
    {
        return unsupported();
    }
    let e = arg(&stx, 1);
    let ty = arg(&stx, 3);
    if slean_init::core_data::init::prelude::syntax_matches_null(ty.clone(), &Nat::from_u64(1)) {
        let ty_stx = arg(&ty, 0);
        let ty = crate::elab::synthetic_m_vars::with_synthesize(m, |m| elab_type(m, ty_stx), 0)?;
        let e = elab_term(m, e, LOption::some(ty.clone()), true, true)?;
        crate::elab::term::term_elab_m::ensure_has_type(
            m,
            LOption::some(ty),
            e,
            LOption::none(),
            LOption::none(),
        )
    } else if slean_init::core_data::init::prelude::syntax_matches_null(ty, &Nat::from_u64(0)) {
        let e = crate::elab::synthetic_m_vars::with_synthesize(
            m,
            |m| elab_term(m, e, LOption::none(), true, true),
            1,
        )?;
        crate::elab::term::term_elab_m::ensure_has_type(
            m,
            expected_type_q,
            e,
            LOption::none(),
            LOption::none(),
        )
    } else {
        unsupported()
    }
}

/// `AddErrorMessageContext.add ref msg` of `TermElabM` (Lean/Elab/Term/TermElabM.lean): the
/// reference improved by the macro stack (`getBetterRef`), the message in its context with the
/// macro stack (`addMacroStack`).
pub fn term_add_error_message_context(
    m: &mut TermM<'_>,
    r: Syntax,
    msg: lean_types::lean::message::MessageData,
) -> TermResult<(Syntax, lean_types::lean::message::MessageData)> {
    use crate::core::rt::trace::TraceM as _;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let stack = m.ctx().macro_stack().clone();
    let r = crate::elab::util::get_better_ref(&r, &stack);
    let msg = m.inner_mut().add_message_context(msg)?;
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    Ok((
        r,
        crate::elab::util::add_macro_stack_msg(&opts, msg, &stack),
    ))
}

/// `withLocalDeclD n type k` in `TermElabM`: MetaM's `withLocalDecl` steps (a fresh free
/// variable in the local context, a local instance when `type` is a class) over the term handle.
fn with_local_decl_d_term(
    m: &mut TermM<'_>,
    n: Name,
    ty: Expr,
    k: lean_obj::Obj,
) -> TermResult<lean_obj::Obj> {
    use crate::meta::basic::{LocalDeclExt as _, MetaOps as _};
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    let fvar_id = m.inner_mut().mk_fresh_fvar_id();
    let lctx = crate::meta::imports::local_context_mk_local_decl(
        m.inner().lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        lean_types::lean::expr::BinderInfo::Default,
        0,
    );
    let fvar = Expr::fvar(fvar_id);
    let ctx = crate::core::rt::core_m::copy_of(m.inner().ctx()).with_lctx(lctx);
    let run = |m: &mut TermM<'_>, fvar: &Expr| {
        lean_obj::closure::Closure::cast_ref(&k)
            .call(m, vec![fvar.clone().into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    };
    crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, |m| {
        match m.inner_mut().is_class(ty)? {
            Some(c) => {
                let decl = m.inner_mut().get_fvar_local_decl(&fvar)?;
                if decl.is_implementation_detail() {
                    return run(m, &fvar);
                }
                let insts = m.inner().local_instances().clone().push(
                    lean_types::lean::metavar_context::LocalInstance::mk(c, fvar.clone()),
                );
                let ctx2 =
                    crate::core::rt::core_m::copy_of(m.inner().ctx()).with_local_instances(insts);
                crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx2, |m| run(m, &fvar))
            }
            None => run(m, &fvar),
        }
    })
}

/// `Term.withMacroExpansion before after x`: `withMacroExpansionInfo` around `x` with the
/// expansion on the macro stack.
fn with_macro_expansion_term(
    m: &mut TermM<'_>,
    before: Syntax,
    after: Syntax,
    x: lean_obj::Obj,
) -> TermResult<lean_obj::Obj> {
    use lean_types::lean::elab::info_tree::types::{InfoApi as _, MacroExpansionInfoApi as _};
    use lean_types::lean::meta::basic::ContextApi as _;
    let (b, a) = (before.clone(), after.clone());
    crate::elab::info_tree::main::with_info_context(
        m,
        move |m| crate::elab::term::term_elab_m::with_push_macro_expansion_stack(m, b, a, x),
        move |m| {
            Ok(
                lean_types::lean::elab::info_tree::types::Info::of_macro_expansion_info(
                    lean_types::lean::elab::info_tree::types::MacroExpansionInfo::mk(
                        m.inner().ctx().lctx().clone(),
                        before,
                        after,
                    ),
                ),
            )
        },
    )
}

/// `isSubstCandidate lhs rhs`: `lhs` is a free variable `rhs` does not depend on.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.isSubstCandidate",
    boxed
)]
pub fn is_subst_candidate(
    m: &mut lean_types::monad::MetaM<'_>,
    lhs: &Expr,
    rhs: Expr,
) -> TermResult<bool> {
    use lean_types::lean::expr::ExprView;
    let ExprView::Fvar { fvar_id } = lhs.view() else {
        return Ok(false);
    };
    // `exprDependsOn rhs fvarId`.
    Ok(!crate::meta::expr_def_eq::expr_depends_on(
        m, &rhs, fvar_id,
    )?)
}

// ---------------------------------------------------------------------------------------------
// Anonymous constructor notation `⟨a, b, c⟩`.

/// `elabAnonymousCtor`: `⟨args,*⟩` elaborated as the single constructor of the expected
/// inductive type applied to `args` (missing fields become sorries, extra ones nest to the last
/// field).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.anonymousCtor",
    decl = "Lean.Elab.Term.elabAnonymousCtor",
    lean_src = "Lean/Elab/BuiltinNotation.lean:41",
    range = "41:35-77:31",
    selection = "41:39-41:56"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabAnonymousCtor", boxed)]
pub fn elab_anonymous_ctor(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_types::OptionApi;
    use lean_types::init::prelude::SyntaxApi;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
    };
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::message::MessageDataApi;
    use slean_init::core_data::init::prelude::syntax_get_arg as get_arg;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let cat = |parts: Vec<MessageData>| {
        parts
            .into_iter()
            .reduce(MessageData::compose)
            .expect("nonempty")
    };
    let term_kind = |s: &str| name_of(&["Lean", "Parser", "Term", s]);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &term_kind("anonymousCtor"),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    // `$args,*`: the elements of the separated list.
    let elems: Vec<Syntax> =
        slean_init::core_data::init::prelude::syntax_get_args(&get_arg(&stx, &Nat::from_u64(1)))
            .iter()
            .step_by(2)
            .cloned()
            .collect();
    try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let usage_note = crate::data::vocab::message::message_note(text(
        "This notation can only be used when the expected type is an inductive type with a single constructor",
    ));
    let throw = |m: &mut TermM<'_>, msg: MessageData| -> TermResult<Expr> {
        crate::elab::term::term_elab_m::throw_error_spec(m, msg)?;
        unreachable!("throwError returns no value")
    };
    let unknown =
        "Invalid `⟨...⟩` notation: The expected type of this term could not be determined";
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return throw(m, text(unknown));
    };
    let expected_type = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), expected_type)?;
    let head = crate::data::vocab::expr::get_app_fn(&expected_type);
    if crate::data::vocab::expr::is_mvar(&head) {
        return throw(m, text(unknown));
    }
    let not_inductive = |m: &mut TermM<'_>| -> TermResult<Expr> {
        let msg = cat(vec![
            text("Invalid `⟨...⟩` notation: The expected type"),
            crate::data::vocab::message_inline::inline_expr(
                expected_type.clone(),
                Nat::from_u64(30),
            ),
            text("is not an inductive type"),
        ]);
        throw(m, MessageData::compose(msg, usage_note.clone()))
    };
    let ival = match head.view() {
        ExprView::Const { decl_name, .. } => {
            use lean_types::lean::core_m::StateApi as _;
            let env = m.inner().inner().with_state(|s| s.env().clone());
            match crate::env::environment::find_q(env, decl_name.clone(), false)
                .get()
                .map(|c| c.view())
            {
                Some(ConstantInfoView::InductInfo { val }) => val.clone(),
                _ => return not_inductive(m),
            }
        }
        _ => return not_inductive(m),
    };
    let ctors: Vec<Name> = ival.ctors().iter().cloned().collect();
    if ctors.len() != 1 {
        let what = if ctors.is_empty() {
            "has no constructors"
        } else {
            "has more than one constructor"
        };
        let msg = cat(vec![
            text("Invalid `⟨...⟩` notation: The expected type"),
            crate::data::vocab::message_inline::inline_expr(
                expected_type.clone(),
                Nat::from_u64(30),
            ),
            text(what),
        ]);
        return throw(
            m,
            if ctors.is_empty() {
                msg
            } else {
                MessageData::compose(msg, usage_note)
            },
        );
    }
    let ctor = ctors[0].clone();
    if crate::core::rt::monad_env::is_inaccessible_private_name(m, &ctor)? {
        return throw(
            m,
            cat(vec![
                text("Invalid `⟨...⟩` notation: Constructor for `"),
                crate::data::vocab::message::message_of_name(ival.to_constant_val().name().clone()),
                text("` is marked as private"),
            ]),
        );
    }
    let cinfo = crate::core::rt::monad_env::get_const_info_ctor(m, ctor.clone())?;
    let num_params = cinfo.num_params().to_u64().unwrap_or(u64::MAX) as usize;
    // `forallTelescopeReducing cinfo.type fun xs _ => …`: the explicit binders after the
    // parameters (the continuation only reads local declarations: MetaM's telescope).
    let num_explicit = {
        use crate::meta::basic::MetaOps as _;
        m.inner_mut().forall_telescope_reducing(
            cinfo.to_constant_val().r#type().clone(),
            false,
            false,
            |m, xs, _| {
                let mut n: u64 = 0;
                for x in xs.iter().skip(num_params) {
                    let decl = crate::meta::meta_basic::exports::get_fvar_local_decl(m, x)?;
                    if (crate::data::vocab::local_context::binder_info(&decl) as u8)
                        == lean_types::lean::expr::BinderInfo::Default as u8
                    {
                        n += 1;
                    }
                }
                Ok(Nat::from_u64(n))
            },
        )?
    };
    let num_explicit_fields = num_explicit.to_u64().unwrap_or(u64::MAX) as usize;
    let mut args = elems;
    if args.len() < num_explicit_fields {
        let fields_str = if num_explicit_fields == 1 {
            "fields"
        } else {
            "field"
        };
        let provided_str = match args.len() {
            0 => "none were".to_string(),
            1 => "only 1 was".to_string(),
            k => format!("only {k} were"),
        };
        let err_msg = cat(vec![
            text("Insufficient number of fields for `⟨...⟩` constructor: Constructor `"),
            crate::data::vocab::message::message_of_name(ctor.clone()),
            text("` has "),
            text(&num_explicit_fields.to_string()),
            text(" explicit "),
            text(fields_str),
            text(", but "),
            text(&provided_str),
            text(" provided"),
        ]);
        use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
        if m.ctx().err_to_sorry() {
            crate::core::rt::log::log_error(m, err_msg)?;
        } else {
            return throw(m, err_msg);
        }
        while args.len() < num_explicit_fields {
            let ty = crate::meta::meta_basic::exports::mk_fresh_type_mvar(
                m.inner_mut(),
                lean_types::lean::metavar_context::MetavarKind::from_repr(0),
                <Name as lean_types::init::prelude::NameApi>::anonymous(),
            )?;
            let s = crate::meta::sorry::exports::mk_labeled_sorry(m.inner_mut(), ty, true, false)?;
            args.push(crate::elab::term::term_elab_m::expr_to_syntax(m, s)?);
        }
    }
    use lean_types::lean::core_m::ContextApi as _;
    let r#ref = m.inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
    let null_kind = name_of(&["null"]);
    let mk_app = |args: Vec<Syntax>| -> Syntax {
        let f = Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_c_ident_from(&stx, ctor.clone(), true)
                .into_obj(),
        );
        let arg_node = Syntax::node(info.clone(), null_kind.clone(), LArray::from_vec(args));
        slean_init::core_data::init::prelude::syntax_node2(
            info.clone(),
            term_kind("app"),
            f,
            arg_node,
        )
    };
    let new_stx = if args.len() == num_explicit_fields {
        mk_app(args)
    } else if num_explicit_fields == 0 {
        let n = args.len();
        return throw(
            m,
            cat(vec![
                text("Insufficient number of fields for `⟨...⟩` constructor: Constructor `"),
                crate::data::vocab::message::message_of_name(ctor.clone()),
                text("` does not have explicit fields, but "),
                text(&n.to_string()),
                text(" "),
                text(if n == 1 { "was" } else { "were" }),
                text(" provided"),
            ]),
        );
    } else {
        let extra: Vec<Syntax> = args[num_explicit_fields - 1..].to_vec();
        let seps = slean_init::core_data::init::meta::defs::mk_sep_array(
            &LArray::from_vec(extra),
            Syntax::atom(info.clone(), LString::new(",")),
        );
        let new_last = slean_init::core_data::init::prelude::syntax_node3(
            info.clone(),
            term_kind("anonymousCtor"),
            Syntax::atom(info.clone(), LString::new("⟨")),
            Syntax::node(info.clone(), null_kind.clone(), seps),
            Syntax::atom(info.clone(), LString::new("⟩")),
        );
        let mut new_args: Vec<Syntax> = args[..num_explicit_fields - 1].to_vec();
        new_args.push(new_last);
        mk_app(new_args)
    };
    let (s2, et2) = (new_stx.clone(), expected_type_q.clone());
    let k = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
        0,
        move |m, _args| {
            elab_term(m, s2.clone(), et2.clone(), true, true)
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
        },
    );
    let r = with_macro_expansion_term(m, stx.clone(), new_stx, k.into_obj())?;
    Ok(Expr::from_obj(r))
}

/// `withLocalIdentFor stx e k`: `k` on `stx` when `e` is a local; otherwise `k` on a fresh local
/// `h` standing for `e` (abstracted and applied to `e`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.withLocalIdentFor",
    boxed
)]
pub fn with_local_ident_for(
    m: &mut TermM<'_>,
    stx: lean_types::init::prelude::TSyntax,
    e: Expr,
    k: lean_obj::Obj,
) -> TermResult<Expr> {
    let stx = Syntax::from_obj(stx.into_obj());
    if crate::data::vocab::expr::is_fvar(&e) {
        let r = lean_obj::closure::Closure::cast_ref(&k)
            .call(m, vec![stx.into_obj()])
            .map_err(Exception::from_obj)?;
        return Ok(Expr::from_obj(r));
    }
    let id =
        crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut().inner_mut(), name_of(&["h"]))?;
    let (stx2, id2) = (stx.clone(), id.clone());
    let body = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let x = Expr::from_obj(args[0].clone());
            (|| -> TermResult<Expr> {
                let ident = slean_init::core_data::init::meta::defs::mk_ident_from(
                    &stx2,
                    id2.clone(),
                    false,
                );
                let r = lean_obj::closure::Closure::cast_ref(&k)
                    .call(m, vec![ident.into_obj()])
                    .map_err(Exception::from_obj)?;
                crate::meta::binding::exports::mk_lambda_fvars(
                    m.inner_mut(),
                    &LArray::from_vec(vec![x]),
                    Expr::from_obj(r),
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )
            })()
            .map(Value::into_obj)
            .map_err(|e| e.into_obj())
        },
    );
    let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
    let aux = with_local_decl_d_term(m, id, ty, body.into_obj())?;
    Ok(Expr::app(Expr::from_obj(aux), e))
}

/// `elabPanic`: `panic! msg` as `panicWithPos` (or `panicWithPosWithDecl` inside a declaration)
/// with the module, position and declaration.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.panic",
    decl = "Lean.Elab.Term.elabPanic",
    lean_src = "Lean/Elab/BuiltinNotation.lean:180",
    range = "180:44-189:31",
    selection = "180:48-180:57"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabPanic", boxed)]
pub fn elab_panic(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi};
    use lean_types::lean::core_m::{ContextApi as _, StateApi as _};
    use lean_types::lean::data::position::PositionApi;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Term", "panic"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let arg = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(1));
    // `getRefPosition`: the file map's position of the reference's start (0 without one).
    let pos = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        let ctx = m.inner().inner().ctx();
        let r#ref = ctx.r#ref().clone();
        let p = slean_init::core_data::init::prelude::syntax_get_pos_q(&r#ref, false)
            .get()
            .cloned()
            .unwrap_or_else(|| lean_types::init::prelude::PosRaw::mk(Nat::from_u64(0)));
        crate::data::data::position::to_position(ctx.to_cold().file_map().clone(), &p)
    };
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let decl_name = crate::elab::term::term_elab_m::get_decl_name_q(m)?;
    let r#ref = m.inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
    let none = SourceInfo::none();
    let tsx = |t: lean_types::init::prelude::TSyntax| Syntax::from_obj(t.into_obj());
    let main = tsx(slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
        slean_init::core_data::init::data::to_string::name::name_to_string(
            crate::env::environment::main_module(&env),
            true,
        ),
        none.clone(),
    ));
    let line = tsx(slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
        LString::new(&pos.line().to_string()),
        none.clone(),
    ));
    let col = tsx(slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
        LString::new(&pos.column().to_string()),
        none.clone(),
    ));
    let app = name_of(&["Lean", "Parser", "Term", "app"]);
    let null = name_of(&["null"]);
    let new_stx = match decl_name.get().cloned() {
        None => {
            let f = crate::elab::term::term_elab_m::quoted_ident(
                m,
                info.clone(),
                &["panicWithPos"],
                true,
            );
            slean_init::core_data::init::prelude::syntax_node2(
                info.clone(),
                app,
                f,
                slean_init::core_data::init::prelude::syntax_node4(
                    info.clone(),
                    null,
                    main,
                    line,
                    col,
                    arg,
                ),
            )
        }
        Some(d) => {
            let f = crate::elab::term::term_elab_m::quoted_ident(
                m,
                info.clone(),
                &["panicWithPosWithDecl"],
                true,
            );
            let d = tsx(slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
                slean_init::core_data::init::data::to_string::name::name_to_string(d, true),
                none.clone(),
            ));
            slean_init::core_data::init::prelude::syntax_node2(
                info.clone(),
                app,
                f,
                slean_init::core_data::init::prelude::syntax_node5(
                    info.clone(),
                    null,
                    main,
                    d,
                    line,
                    col,
                    arg,
                ),
            )
        }
    };
    let (s2, et2) = (new_stx.clone(), expected_type_q);
    let k = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
        0,
        move |m, _args| {
            elab_term(m, s2.clone(), et2.clone(), true, true)
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
        },
    );
    let r = with_macro_expansion_term(m, stx, new_stx, k.into_obj())?;
    Ok(Expr::from_obj(r))
}

/// `elabShow`: `show type from val` as `have this : type := val; this` (after elaborating `type`
/// against the expected type), so the result has `type` structurally.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.show",
    decl = "Lean.Elab.Term.elabShow",
    lean_src = "Lean/Elab/BuiltinNotation.lean:89",
    range = "89:43-122:31",
    selection = "89:47-89:55"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabShow", boxed)]
pub fn elab_show(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_types::OptionApi;
    use lean_types::init::prelude::SyntaxApi;
    use lean_types::lean::core_m::ContextApi as _;
    let term_kind = |s: &str| name_of(&["Lean", "Parser", "Term", s]);
    let n = |i: u64| Nat::from_u64(i);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &term_kind("show")) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let from = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(2));
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        from.clone(),
        &term_kind("fromTerm"),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let type_stx = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(1));
    let val = slean_init::core_data::init::prelude::syntax_get_arg(&from, &n(1));
    let et = expected_type_q.clone();
    let k = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
        0,
        move |m, _args| {
            (|| -> TermResult<Expr> {
                let ty = elab_type(m, type_stx.clone())?;
                if let Some(e) = et.get().cloned() {
                    crate::meta::meta_basic::exports::is_expr_def_eq(m.inner_mut(), e, ty.clone())?;
                }
                Ok(ty)
            })()
            .map(Value::into_obj)
            .map_err(|e| e.into_obj())
        },
    );
    let ty = Expr::from_obj(crate::elab::synthetic_m_vars::with_synthesize_imp(
        m,
        k.into_obj(),
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::Yes,
    )?);
    let this_id = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident_from(&stx, name_of(&["this"]), false)
            .into_obj(),
    );
    let type_new = crate::elab::term::term_elab_m::expr_to_syntax(m, ty)?;
    let r#ref = m.inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
    let null = name_of(&["null"]);
    let atom = |s: &str| Syntax::atom(info.clone(), LString::new(s));
    let empty = Syntax::node(info.clone(), null.clone(), LArray::new());
    let let_config = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        term_kind("letConfig"),
        empty.clone(),
    );
    let let_id = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        term_kind("letId"),
        this_id.clone(),
    );
    let type_spec = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        term_kind("typeSpec"),
        atom(":"),
        type_new,
    );
    let opt_type =
        slean_init::core_data::init::prelude::syntax_node1(info.clone(), null, type_spec);
    let let_id_decl = slean_init::core_data::init::prelude::syntax_node5(
        info.clone(),
        term_kind("letIdDecl"),
        let_id,
        empty,
        opt_type,
        atom(":="),
        val,
    );
    let let_decl = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        term_kind("letDecl"),
        let_id_decl,
    );
    let val_new = slean_init::core_data::init::prelude::syntax_node5(
        info.clone(),
        term_kind("have"),
        atom("have"),
        let_config,
        let_decl,
        atom(";"),
        this_id,
    );
    elab_term(m, val_new, expected_type_q, true, true)
}

/// `elabDebugAssert`: `debug_assert! cond; body` as `assert! cond; body` when the
/// `debugAssertions` option is set, `body` otherwise.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.debugAssert",
    decl = "Lean.Elab.Term.elabDebugAssert",
    lean_src = "Lean/Elab/BuiltinNotation.lean:228"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabDebugAssert", boxed)]
pub fn elab_debug_assert(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let exp = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let stx = Syntax::from_obj(args[0].clone());
            (|| -> TermResult<Syntax> {
                use lean_types::init::prelude::SyntaxApi;
                use lean_types::lean::core_m::ContextApi as _;
                let term_kind = |s: &str| name_of(&["Lean", "Parser", "Term", s]);
                if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                    stx.clone(),
                    &term_kind("debugAssert"),
                ) {
                    return Err(crate::elab::exception::unsupported_syntax_exception());
                }
                let body =
                    slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(3));
                let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
                if !crate::elab::options::get_bool_option(
                    &opts,
                    &name_of(&["debugAssertions"]),
                    false,
                ) {
                    return Ok(body);
                }
                let r#ref = m.inner().inner().ctx().r#ref().clone();
                let info =
                    slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
                let cond =
                    slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(1));
                Ok(slean_init::core_data::init::prelude::syntax_node4(
                    info.clone(),
                    term_kind("assert"),
                    Syntax::atom(info.clone(), LString::new("assert!")),
                    cond,
                    Syntax::atom(info, LString::new(";")),
                    body,
                ))
            })()
            .map(Value::into_obj)
            .map_err(|e| e.into_obj())
        },
    );
    crate::elab::term::term_elab_m::adapt_expander(m, exp.into_obj(), stx, expected_type_q)
}

/// `elabUnsafe`: `unsafe e`: `e` moved into an auxiliary unsafe definition, called through an
/// opaque safe constant implemented by it.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.unsafe",
    decl = "Lean.Elab.Term.elabUnsafe",
    lean_src = "Lean/Elab/BuiltinNotation.lean:440",
    range = "440:0-460:31",
    selection = "440:4-440:14"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabUnsafe", boxed)]
pub fn elab_unsafe(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::OptionApi;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantVal, ConstantValApi, Declaration, DeclarationApi,
        DefinitionValApi as _, OpaqueVal, OpaqueValApi,
    };
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::expr::ExprView;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Term", "unsafe"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let t = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(1));
    let t = crate::elab::synthetic_m_vars::elab_term_and_synthesize(m, t, expected_type_q)?;
    let mvars = crate::meta::collect_mvars::exports::get_mvars(m.inner_mut(), t.clone())?;
    if crate::elab::term::term_elab_m::log_unassigned_using_error_infos(m, &mvars, LOption::none())?
    {
        return Err(crate::elab::exception::abort_term_exception());
    }
    let aux = crate::elab::term::term_elab_m::mk_aux_name(m, name_of(&["unsafe"]))?;
    let t = crate::meta::closure::exports::mk_aux_definition_for(
        m.inner_mut(),
        aux,
        t,
        false,
        false,
        true,
    )?;
    let panic_at = |_m: &mut TermM<'_>, line: u64, col: u64| -> TermResult<Expr> {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &LString::new("Lean.Elab.BuiltinNotation"),
            &LString::new("Lean.Elab.Term.elabUnsafe"),
            Nat::from_u64(line),
            Nat::from_u64(col),
            &LString::new("unreachable code has been reached"),
        );
        crate::core::rt::monad_env::panic_throw_default(msg)
    };
    let head = crate::data::vocab::expr::get_app_fn(&t);
    let (unsafe_fn, unsafe_lvls) = match head.view() {
        ExprView::Const { decl_name, us } => (decl_name.clone(), us.clone()),
        _ => return panic_at(m, 563, 54),
    };
    let info = crate::core::rt::monad_env::get_const_info_with(
        m,
        unsafe_fn.clone(),
        &mut term_add_error_message_context,
    )?;
    let unsafe_defn = match info.view() {
        ConstantInfoView::DefnInfo { val } => val.clone(),
        _ => return panic_at(m, 564, 55),
    };
    let impl_name = crate::elab::term::term_elab_m::mk_aux_name(m, name_of(&["unsafe_impl"]))?;
    let decl_name_q = m.ctx().decl_name_q().clone();
    if let Some(d) = decl_name_q.get() {
        let env = m.inner().inner().env();
        if crate::compiler_ir::compiler::meta_attr::is_marked_meta(env, d.clone()) {
            let (f1, f2) = (unsafe_fn.clone(), impl_name.clone());
            crate::elab::port_util::meta_modify_env(m.inner_mut(), |env| {
                crate::compiler_ir::compiler::meta_attr::mark_meta(env, f1)
            });
            crate::elab::port_util::meta_modify_env(m.inner_mut(), |env| {
                crate::compiler_ir::compiler::meta_attr::mark_meta(env, f2)
            });
        }
    }
    // `InlineAttributeKind.alwaysInline` is constructor 4.
    crate::meta::basic_misc::exports::set_inline_attribute(
        m.inner_mut(),
        unsafe_fn.clone(),
        lean_types::lean::compiler::inline_attrs::InlineAttributeKind::from_repr(4),
    )?;
    crate::env::core_m_ops::compile_decls(
        m.inner_mut().inner_mut(),
        LArray::from_vec(vec![unsafe_fn.clone()]),
        true,
    )?;
    let cval = unsafe_defn.to_constant_val();
    let value =
        crate::meta::app_builder::exports::mk_of_nonempty(m.inner_mut(), cval.r#type().clone())?;
    let opaque = OpaqueVal::mk(
        ConstantVal::mk(
            impl_name.clone(),
            cval.level_params().clone(),
            cval.r#type().clone(),
        ),
        value,
        false,
        lean_types::List::from_vec(vec![impl_name.clone()]),
    );
    crate::env::add_decl::add_decl(
        m.inner_mut().inner_mut(),
        Declaration::opaque_decl(opaque),
        false,
    )?;
    // `setImplementedBy implName unsafeFn`: `Compiler.setImplementedBy` on the environment, set
    // (MetaM's `setEnv`: the caches reset) or its error thrown.
    {
        use lean_types::init::prelude::ExceptView;
        let env = crate::core::rt::core_m::CoreOps::env(m.inner().inner());
        let r = crate::compiler_ir::compiler::implemented_by_attr::set_implemented_by(
            env,
            impl_name.clone(),
            unsafe_fn,
        );
        match r.view() {
            ExceptView::Ok { a0 } => {
                let env = a0.clone();
                crate::meta::imports::meta_modify_env(m.inner_mut(), |_| env);
            }
            ExceptView::Error { a0 } => {
                return crate::core::rt::monad_env::throw_error(
                    m,
                    crate::core::rt::message::of_text_string(a0.clone()),
                );
            }
            ExceptView::_Phantom(n, ..) => match n {},
        }
    }
    let args = crate::data::vocab::expr::get_app_args(t);
    Ok(crate::data::vocab::expr::mk_app_n(
        Expr::r#const(impl_name, unsafe_lvls),
        &args,
    ))
}

/// `elabSubst.mkMotive lhs typeWithLooseBVar` (with `α` the equality's type):
/// `fun (x : α) (h : lhs = x) => typeWithLooseBVar[x]`.
fn elab_subst_mk_motive(
    m: &mut TermM<'_>,
    alpha: &Expr,
    lhs: Expr,
    type_with_loose_bvar: Expr,
) -> TermResult<Expr> {
    let x_name =
        crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut().inner_mut(), name_of(&["x"]))?;
    let k = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let x = Expr::from_obj(args[0].clone());
            (|| -> TermResult<Expr> {
                let h_name = crate::env::core_m_ops::mk_fresh_user_name(
                    m.inner_mut().inner_mut(),
                    name_of(&["h"]),
                )?;
                let eq = crate::meta::app_builder::exports::mk_eq(
                    m.inner_mut(),
                    lhs.clone(),
                    x.clone(),
                )?;
                let (x2, t2) = (x.clone(), type_with_loose_bvar.clone());
                let k2 = lean_obj::closure::Closure::from_monadic_fn_local::<
                    lean_types::monad::TermFamily,
                >(1, move |m, args| {
                    let h = Expr::from_obj(args[0].clone());
                    let body = slean_leanobj::instantiate::instantiate1(&t2, &x2);
                    crate::meta::binding::exports::mk_lambda_fvars(
                        m.inner_mut(),
                        &LArray::from_vec(vec![x2.clone(), h]),
                        body,
                        false,
                        true,
                        false,
                        true,
                        lean_types::lean::expr::BinderInfo::from_repr(1),
                    )
                    .map(Value::into_obj)
                    .map_err(|e| e.into_obj())
                });
                let r = with_local_decl_d_term(m, h_name, eq, k2.into_obj())?;
                Ok(Expr::from_obj(r))
            })()
            .map(Value::into_obj)
            .map_err(|e| e.into_obj())
        },
    );
    let r = with_local_decl_d_term(m, x_name, alpha.clone(), k.into_obj())?;
    Ok(Expr::from_obj(r))
}

/// The `by subst $heqStx; exact $hStx` syntax of `elabSubst`.
fn elab_subst_by_subst(m: &TermM<'_>, heq_stx: Syntax, h_stx: Syntax) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    use lean_types::lean::core_m::ContextApi as _;
    let r#ref = m.inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
    let tactic = |s: &str| name_of(&["Lean", "Parser", "Tactic", s]);
    let atom = |s: &str| Syntax::atom(info.clone(), LString::new(s));
    let null = name_of(&["null"]);
    let subst = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        tactic("subst"),
        atom("subst"),
        slean_init::core_data::init::prelude::syntax_node1(info.clone(), null.clone(), heq_stx),
    );
    let exact = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        tactic("exact"),
        atom("exact"),
        h_stx,
    );
    let seq = slean_init::core_data::init::prelude::syntax_node3(
        info.clone(),
        null,
        subst,
        atom(";"),
        exact,
    );
    let seq1 = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        tactic("tacticSeq1Indented"),
        seq,
    );
    let tseq =
        slean_init::core_data::init::prelude::syntax_node1(info.clone(), tactic("tacticSeq"), seq1);
    let by = atom("by");
    slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        name_of(&["Lean", "Parser", "Term", "byTactic"]),
        by,
        tseq,
    )
}

/// `elabSubst`: `heq ▸ h`: `h` rewritten with the equality `heq` (`Eq.rec` with a computed
/// motive, falling back to `by subst heq; exact h`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.subst",
    decl = "Lean.Elab.Term.elabSubst",
    lean_src = "Lean/Elab/BuiltinNotation.lean:344",
    range = "344:27-422:31",
    selection = "344:31-344:40"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabSubst", boxed)]
pub fn elab_subst(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_types::init::meta_types::{Occurrences, OccurrencesApi};
    use lean_types::lean::elab::synthetic_m_vars::PostponeBehavior;
    use lean_types::{OptionApi, ProdApi};
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let cat = |parts: Vec<MessageData>| {
        parts
            .into_iter()
            .reduce(MessageData::compose)
            .expect("nonempty")
    };
    let throw = |m: &mut TermM<'_>, msg: MessageData| -> TermResult<Expr> {
        crate::elab::term::term_elab_m::throw_error_spec(m, msg)?;
        unreachable!("throwError returns no value")
    };
    let expected_type_q =
        crate::elab::term::term_elab_m::try_postpone_if_has_mvars_q(m, expected_type_q)?;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Term", "subst"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    // `($heqStx ▸ $hStx)`: the `sepBy1` after `▸` holds exactly one term.
    let rest = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(2));
    if !slean_init::core_data::init::prelude::syntax_matches_null(rest.clone(), &Nat::from_u64(1)) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let heq_stx = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(0));
    let h_stx = slean_init::core_data::init::prelude::syntax_get_arg(&rest, &Nat::from_u64(0));
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(m, PostponeBehavior::Yes, false)?;
    let hs = heq_stx.clone();
    let elab_heq = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
        0,
        move |m, _args| {
            elab_term(m, hs.clone(), LOption::none(), true, true)
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
        },
    );
    let mut heq = Expr::from_obj(crate::elab::synthetic_m_vars::with_synthesize_imp(
        m,
        elab_heq.into_obj(),
        PostponeBehavior::No,
    )?);
    let heq_type = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), heq.clone())?;
    let heq_type = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, heq_type)?;
    let Some(eq) = crate::meta::match_util::exports::match_eq_q(m.inner_mut(), heq_type.clone())?
        .get()
        .cloned()
    else {
        let hint = crate::elab::identifier_suggestion::hint_auto_implicit_failure(
            m,
            &heq,
            LString::new("an equality"),
        )?;
        return throw(
            m,
            cat(vec![
                text("invalid `▸` notation, argument"),
                crate::data::vocab::message_format::indent_expr_port(heq),
                text("\nhas type"),
                crate::data::vocab::message_format::indent_expr_port(heq_type),
                text("\nequality expected"),
                hint,
            ]),
        );
    };
    let alpha = eq.fst().clone();
    let mut lhs = eq.snd().fst().clone();
    let mut rhs = eq.snd().snd().clone();
    let all = || Occurrences::all();
    let has_loose = |e: &Expr| crate::data::vocab::expr::has_loose_bvars(e);
    let Some(expected_type) = expected_type_q.get().cloned() else {
        let h = elab_term(m, h_stx, LOption::none(), true, true)?;
        let h_type = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), h.clone())?;
        let mut h_type_abst = crate::meta::kabstract::exports::kabstract(
            m.inner_mut(),
            h_type.clone(),
            lhs.clone(),
            all(),
        )?;
        if !has_loose(&h_type_abst) {
            h_type_abst = crate::meta::kabstract::exports::kabstract(
                m.inner_mut(),
                h_type.clone(),
                rhs.clone(),
                all(),
            )?;
            if !has_loose(&h_type_abst) {
                return throw(
                    m,
                    cat(vec![
                        text("invalid `▸` notation, the equality"),
                        crate::data::vocab::message_format::indent_expr_port(heq),
                        text("\nhas type "),
                        crate::data::vocab::message_format::indent_expr_port(heq_type),
                        text("\nbut neither side of the equality is mentioned in the type"),
                        crate::data::vocab::message_format::indent_expr_port(h_type),
                    ]),
                );
            }
            heq = crate::meta::app_builder::exports::mk_eq_symm(m.inner_mut(), heq)?;
            std::mem::swap(&mut lhs, &mut rhs);
        }
        let motive = elab_subst_mk_motive(m, &alpha, lhs, h_type_abst)?;
        if !crate::meta::check::exports::is_type_correct(m.inner_mut(), motive.clone())? {
            return throw(
                m,
                text("invalid `▸` notation, failed to compute motive for the substitution"),
            );
        }
        return crate::meta::app_builder::exports::mk_eq_rec(m.inner_mut(), motive, h, heq);
    };
    let mut expected_abst = crate::meta::kabstract::exports::kabstract(
        m.inner_mut(),
        expected_type.clone(),
        rhs.clone(),
        all(),
    )?;
    if !has_loose(&expected_abst) {
        expected_abst = crate::meta::kabstract::exports::kabstract(
            m.inner_mut(),
            expected_type.clone(),
            lhs.clone(),
            all(),
        )?;
        if !has_loose(&expected_abst) {
            return throw(
                m,
                cat(vec![
                    text("invalid `▸` notation, expected result type of cast is "),
                    crate::data::vocab::message_format::indent_expr_port(expected_type),
                    text("\nhowever, the equality "),
                    crate::data::vocab::message_format::indent_expr_port(heq),
                    text("\nof type "),
                    crate::data::vocab::message_format::indent_expr_port(heq_type),
                    text(
                        "\ndoes not contain the expected result type on either the left or the right hand side",
                    ),
                ]),
            );
        }
        heq = crate::meta::app_builder::exports::mk_eq_symm(m.inner_mut(), heq)?;
        std::mem::swap(&mut lhs, &mut rhs);
    }
    let h_expected_type = slean_leanobj::instantiate::instantiate1(&expected_abst, &lhs);
    let (hs2, het, lhs2, rhs2, heq2, alpha2) = (
        h_stx.clone(),
        h_expected_type.clone(),
        lhs.clone(),
        rhs.clone(),
        heq.clone(),
        alpha.clone(),
    );
    let (h, bad_motive) = crate::elab::term::term_elab_m::with_ref(
        m,
        &h_stx.clone(),
        move |m| -> TermResult<(Expr, Option<Expr>)> {
            let h = elab_term(m, hs2.clone(), LOption::some(het.clone()), true, true)?;
            match crate::elab::term::term_elab_m::ensure_has_type(
                m,
                LOption::some(het.clone()),
                h.clone(),
                LOption::none(),
                LOption::none(),
            ) {
                Ok(h2) => Ok((h2, None)),
                Err(ex)
                    if crate::env::exception::is_interrupt(&ex)
                        || crate::env::core_m::is_runtime(ex.clone()) =>
                {
                    Err(ex)
                }
                Err(ex) => {
                    let h_type =
                        crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), h.clone())?;
                    let h_type_abst = crate::meta::kabstract::exports::kabstract(
                        m.inner_mut(),
                        h_type,
                        rhs2.clone(),
                        all(),
                    )?;
                    if !has_loose(&h_type_abst) {
                        return Err(ex);
                    }
                    let h_type_new = slean_leanobj::instantiate::instantiate1(&h_type_abst, &lhs2);
                    if !crate::meta::meta_basic::exports::is_expr_def_eq(
                        m.inner_mut(),
                        het.clone(),
                        h_type_new,
                    )? {
                        return Err(ex);
                    }
                    let motive = elab_subst_mk_motive(m, &alpha2, rhs2.clone(), h_type_abst)?;
                    if !crate::meta::check::exports::is_type_correct(m.inner_mut(), motive.clone())?
                    {
                        Ok((h, Some(motive)))
                    } else {
                        let symm = crate::meta::app_builder::exports::mk_eq_symm(
                            m.inner_mut(),
                            heq2.clone(),
                        )?;
                        Ok((
                            crate::meta::app_builder::exports::mk_eq_rec(
                                m.inner_mut(),
                                motive,
                                h,
                                symm,
                            )?,
                            None,
                        ))
                    }
                }
            }
        },
    )?;
    let motive = elab_subst_mk_motive(m, &alpha, lhs.clone(), expected_abst)?;
    // `if badMotive?.isSome || !(← isTypeCorrect motive)`: the `do` notation lifts
    // `isTypeCorrect` out of the `||`, so it runs (and consumes its fresh names) either way.
    let type_correct = crate::meta::check::exports::is_type_correct(m.inner_mut(), motive.clone())?;
    if bad_motive.is_none() && type_correct {
        return crate::meta::app_builder::exports::mk_eq_rec(m.inner_mut(), motive, h, heq);
    }
    let candidate = is_subst_candidate(m.inner_mut(), &lhs, rhs.clone())?
        || is_subst_candidate(m.inner_mut(), &rhs, lhs.clone())?;
    if !candidate {
        return throw(
            m,
            text("invalid `▸` notation, failed to compute motive for the substitution"),
        );
    }
    let (stx2, hs3, et2) = (stx.clone(), h_stx.clone(), expected_type.clone());
    let k = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let heq_stx_new = Syntax::from_obj(args[0].clone());
            (|| -> TermResult<Expr> {
                let h = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, h.clone())?;
                let elab_new = |m: &mut TermM<'_>, h_stx: Syntax| -> TermResult<Expr> {
                    let stx_new = elab_subst_by_subst(m, heq_stx_new.clone(), h_stx);
                    let (s2, e2) = (stx_new.clone(), et2.clone());
                    let k = lean_obj::closure::Closure::from_monadic_fn_local::<
                        lean_types::monad::TermFamily,
                    >(0, move |m, _args| {
                        elab_term(m, s2.clone(), LOption::some(e2.clone()), true, true)
                            .map(Value::into_obj)
                            .map_err(|e| e.into_obj())
                    });
                    let r = with_macro_expansion_term(m, stx2.clone(), stx_new, k.into_obj())?;
                    Ok(Expr::from_obj(r))
                };
                if crate::data::vocab::expr::has_mvar(&h) {
                    elab_new(m, hs3.clone())
                } else {
                    let (heq_new, s3, e3) = (heq_stx_new.clone(), stx2.clone(), et2.clone());
                    let k2 = lean_obj::closure::Closure::from_monadic_fn_local::<
                        lean_types::monad::TermFamily,
                    >(1, move |m, args| {
                        let h_stx_new = Syntax::from_obj(args[0].clone());
                        (|| -> TermResult<Expr> {
                            let stx_new = elab_subst_by_subst(m, heq_new.clone(), h_stx_new);
                            let (s4, e4) = (stx_new.clone(), e3.clone());
                            let k = lean_obj::closure::Closure::from_monadic_fn_local::<
                                lean_types::monad::TermFamily,
                            >(0, move |m, _args| {
                                elab_term(m, s4.clone(), LOption::some(e4.clone()), true, true)
                                    .map(Value::into_obj)
                                    .map_err(|e| e.into_obj())
                            });
                            let r =
                                with_macro_expansion_term(m, s3.clone(), stx_new, k.into_obj())?;
                            Ok(Expr::from_obj(r))
                        })()
                        .map(Value::into_obj)
                        .map_err(|e| e.into_obj())
                    });
                    with_local_ident_for(
                        m,
                        lean_types::init::prelude::TSyntax::from_obj(hs3.clone().into_obj()),
                        h,
                        k2.into_obj(),
                    )
                }
            })()
            .map(Value::into_obj)
            .map_err(|e| e.into_obj())
        },
    );
    with_local_ident_for(
        m,
        lean_types::init::prelude::TSyntax::from_obj(heq_stx.into_obj()),
        heq,
        k.into_obj(),
    )
}

/// `elabTParserMacroAux prec lhsPrec e` (private in Lean): `Lean.Parser.trailingNode <kind> prec
/// lhsPrec e` with the current declaration's name as the node kind.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.elabTParserMacroAux",
    boxed
)]
pub fn elab_t_parser_macro_aux(
    m: &mut TermM<'_>,
    prec: lean_types::init::prelude::TSyntax,
    lhs_prec: lean_types::init::prelude::TSyntax,
    e: lean_types::init::prelude::TSyntax,
) -> TermResult<Syntax> {
    use lean_types::lean::core_m::ContextApi as _;
    let Some(decl_name) = crate::elab::term::term_elab_m::get_decl_name_q(m)?
        .get()
        .cloned()
    else {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "invalid `trailing_parser` macro, it must be used in definitions",
        ));
        crate::elab::term::term_elab_m::throw_error_spec(m, msg)?;
        unreachable!("throwError returns no value")
    };
    use lean_types::init::meta::defs::QuoteApi as _;
    let quote = slean_init::lean_globals::init::meta::defs::INST_QUOTE_NAME_MK_STR1
        .get()
        .quote()
        .clone();
    let kind =
        Syntax::from_obj(lean_obj::closure::Closure::cast_ref(&quote).apply1(decl_name.into_obj()));
    let r#ref = m.inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
    let f = crate::elab::term::term_elab_m::quoted_ident(
        m,
        info.clone(),
        &["Lean", "Parser", "trailingNode"],
        true,
    );
    let args = slean_init::core_data::init::prelude::syntax_node4(
        info.clone(),
        name_of(&["null"]),
        kind,
        Syntax::from_obj(prec.into_obj()),
        Syntax::from_obj(lhs_prec.into_obj()),
        Syntax::from_obj(e.into_obj()),
    );
    Ok(slean_init::core_data::init::prelude::syntax_node2(
        info,
        name_of(&["Lean", "Parser", "Term", "app"]),
        f,
        args,
    ))
}

/// `elabTrailingParserMacro`: `trailing_parser:prec:lhsPrec e`, expanded with
/// `elabTParserMacroAux` (precedences default to `maxPrec` and `0`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.trailing_parser",
    decl = "Lean.Elab.Term.elabTrailingParserMacro",
    lean_src = "Lean/Elab/BuiltinNotation.lean:174",
    range = "174:39-178:31",
    selection = "174:43-174:66"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabTrailingParserMacro", boxed)]
pub fn elab_trailing_parser_macro(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let exp = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        |m, args| {
            let stx = Syntax::from_obj(args[0].clone());
            (|| -> TermResult<Syntax> {
                let tsyn = |s: Syntax| lean_types::init::prelude::TSyntax::from_obj(s.into_obj());
                if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                    stx.clone(),
                    &name_of(&["Lean", "Parser", "Term", "trailing_parser"]),
                ) {
                    return Err(crate::elab::exception::unsupported_syntax_exception());
                }
                let opt = |i: u64| -> TermResult<Option<Syntax>> {
                    let a = slean_init::core_data::init::prelude::syntax_get_arg(
                        &stx,
                        &Nat::from_u64(i),
                    );
                    if slean_init::core_data::init::meta::defs::syntax_is_none(&a) {
                        Ok(None)
                    } else if slean_init::core_data::init::prelude::syntax_matches_null(
                        a.clone(),
                        &Nat::from_u64(2),
                    ) {
                        Ok(Some(slean_init::core_data::init::prelude::syntax_get_arg(
                            &a,
                            &Nat::from_u64(1),
                        )))
                    } else {
                        Err(crate::elab::exception::unsupported_syntax_exception())
                    }
                };
                let prec_q = opt(1)?;
                let lhs_prec_q = opt(2)?;
                let e =
                    slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(3));
                let num = |s: &str| {
                    use lean_types::init::prelude::{SourceInfo, SourceInfoApi};
                    Syntax::from_obj(
                        slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
                            LString::new(s),
                            SourceInfo::none(),
                        )
                        .into_obj(),
                    )
                };
                let prec = prec_q.unwrap_or_else(|| num("1024"));
                let lhs_prec = lhs_prec_q.unwrap_or_else(|| num("0"));
                elab_t_parser_macro_aux(m, tsyn(prec), tsyn(lhs_prec), tsyn(e))
            })()
            .map(Value::into_obj)
            .map_err(|e| e.into_obj())
        },
    );
    crate::elab::term::term_elab_m::adapt_expander(m, exp.into_obj(), stx, expected_type_q)
}

// Macros of Lean.Elab.BuiltinNotation, as `MacroM` entries (crate::elab::macro_m): each builds the
// syntax its quotation denotes. Quotations here see the namespaces `Lean.Elab.Term` and
// `Lean.Meta` (`namespace Lean.Elab.Term` / `open Meta`).
const QUOT_NAMESPACES: &[&[&str]] = &[&["Lean", "Elab", "Term"], &["Lean", "Meta"]];

fn term_kind(k: &str) -> Name {
    crate::elab::quot::name(&["Lean", "Parser", "Term", k])
}

/// `(($h:hygieneInfo $e ...` matched: the paren-like node's hygiene info (its `hygienicLParen`'s
/// second argument), or `None` when `stx[0]` is not a hygienic `(`.
fn hygienic_lparen_info(stx: &Syntax) -> Option<Name> {
    use crate::elab::quot::{arg, is_of_kind, name};
    let lp = arg(stx, 0);
    if !is_of_kind(&lp, &term_kind("hygienicLParen")) {
        return None;
    }
    let h = arg(&lp, 1);
    if !is_of_kind(&h, &name(&["hygieneInfo"])) {
        return None;
    }
    Some(
        slean_init::core_data::init::meta::defs::tsyntax_get_hygiene_info(
            &lean_types::init::prelude::TSyntax::from_obj(h.into_obj()),
        ),
    )
}

/// `expandParen`: `($e)` is `e` with its `·` expanded (`expandCDot?`).
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.paren",
    decl = "Lean.Elab.Term.expandParen",
    lean_src = "Lean/Elab/BuiltinNotation.lean:297",
    range = "297:40-299:37",
    selection = "297:44-297:55"
)]
#[lean_obj::lean_export("Lean.Elab.Term.expandParen", boxed)]
pub fn expand_paren(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::macro_m::{MResult, MacroM};
    use crate::elab::quot::{arg, is_of_kind};
    let mut m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        if !is_of_kind(&stx, &term_kind("paren")) {
            return m.throw_unsupported();
        }
        let Some(hyg) = hygienic_lparen_info(&stx) else {
            return m.throw_unsupported();
        };
        let e = arg(&stx, 1);
        let te = lean_types::init::prelude::TSyntax::from_obj(e.clone().into_obj());
        let expanded = m.call(|c, s| {
            crate::elab::builtin_notation::expand_cdot_q(te, &LOption::some(hyg), c, s)
        })?;
        Ok(expanded
            .get()
            .map(|t| Syntax::from_obj(t.clone().into_obj()))
            .unwrap_or(e))
    })();
    m.finish(r)
}

/// `expandTypeAscription`: `($e : $type)` with `·` in `e` is `(fun x => e[x/·] : type)`.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.typeAscription",
    decl = "Lean.Elab.Term.expandTypeAscription",
    lean_src = "Lean/Elab/BuiltinNotation.lean:308",
    range = "308:49-313:31",
    selection = "308:53-308:73"
)]
#[lean_obj::lean_export("Lean.Elab.Term.expandTypeAscription", boxed)]
pub fn expand_type_ascription(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::macro_m::{MResult, MacroM};
    use crate::elab::quot::{arg, get_optional, is_of_kind, name};
    let mut m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        if !is_of_kind(&stx, &term_kind("typeAscription")) {
            return m.throw_unsupported();
        }
        let Some(hyg) = hygienic_lparen_info(&stx) else {
            return m.throw_unsupported();
        };
        let e = arg(&stx, 1);
        let ty = get_optional(&arg(&stx, 3));
        let te = lean_types::init::prelude::TSyntax::from_obj(e.into_obj());
        let expanded = m.call(|c, s| {
            crate::elab::builtin_notation::expand_cdot_q(te, &LOption::some(hyg), c, s)
        })?;
        let Some(e) = expanded
            .get()
            .map(|t| Syntax::from_obj(t.clone().into_obj()))
        else {
            return m.throw_unsupported();
        };
        let q = m.quot();
        let lp = q.node(
            term_kind("hygienicLParen"),
            vec![
                q.atom("("),
                q.node(
                    name(&["hygieneInfo"]),
                    vec![q.hygiene_ident(QUOT_NAMESPACES)],
                ),
            ],
        );
        Ok(q.node(
            term_kind("typeAscription"),
            vec![
                lp,
                e,
                q.atom(":"),
                q.null(ty.into_iter().collect()),
                q.atom(")"),
            ],
        ))
    })();
    m.finish(r)
}

/// `expandShow`: `show t by tac` is `show t from by tac`.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.show",
    decl = "Lean.Elab.Term.expandShow",
    lean_src = "Lean/Elab/BuiltinNotation.lean:84",
    range = "84:39-87:54",
    selection = "84:43-84:53"
)]
#[lean_obj::lean_export("Lean.Elab.Term.expandShow", boxed)]
pub fn expand_show(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::macro_m::{MResult, MacroM};
    use crate::elab::quot::{arg, is_of_kind};
    let m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        if !is_of_kind(&stx, &term_kind("show")) {
            return m.throw_unsupported();
        }
        let rhs = arg(&stx, 2);
        if !is_of_kind(&rhs, &term_kind("byTactic'")) {
            return m.throw_unsupported();
        }
        let ty = arg(&stx, 1);
        let (b, tac) = (arg(&rhs, 0), arg(&rhs, 1));
        let q = m.quot();
        // `by%$b`: the `by` atom carries `b`'s position.
        let by = Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(&b, true),
            LString::new("by"),
        );
        let by_tac = q.node(term_kind("byTactic"), vec![by, tac]);
        let from = q.node(term_kind("fromTerm"), vec![q.atom("from"), by_tac]);
        Ok(q.node(term_kind("show"), vec![q.atom("show"), ty, from]))
    })();
    m.finish(r)
}

/// `expandCDot? stx hygieneInfo?`: `stx` with its `·`s (those of `hygieneInfo?`) turned into
/// the binders of a `fun`, or `none` when it has none.
#[lean_obj::lean_export("Lean.Elab.Term.expandCDot?", boxed)]
pub fn expand_cdot_q(
    stx: lean_types::init::prelude::TSyntax,
    hygiene_info_q: &LOption<Name>,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    LOption<lean_types::init::prelude::TSyntax>,
> {
    use crate::elab::macro_m::{MResult, MacroM};
    let stx = Syntax::from_obj(stx.into_obj());
    let mut m = MacroM::new(ctx, st);
    let r: MResult<LOption<lean_types::init::prelude::TSyntax>> = (|| {
        if !has_cdot(&stx, hygiene_info_q) {
            return Ok(LOption::none());
        }
        m.with_fresh_macro_scope(|m| {
            let mut binders: Vec<Syntax> = Vec::new();
            let mut new_stx = expand_cdot_go(m, hygiene_info_q, &stx, &mut binders)?;
            if binders.len() == 1 {
                // `x` reads better than `x1` for a single binder.
                let x1 = binders[0].clone();
                let x = expand_cdot_mk_var_from(m, &x1, "x");
                binders[0] = x.clone();
                new_stx = syntax_replace(&new_stx, &|s| {
                    slean_init::core_data::init::meta::defs::syntax_struct_eq(s, &x1)
                        .then(|| x.clone())
                });
            }
            let q = m.quot();
            let basic = q.node(
                term_kind("basicFun"),
                vec![q.null(binders), q.null(vec![]), q.atom("=>"), new_stx],
            );
            let fun = q.node(term_kind("fun"), vec![q.atom("fun"), basic]);
            Ok(LOption::some(lean_types::init::prelude::TSyntax::from_obj(
                fun.into_obj(),
            )))
        })
    })();
    m.finish(r)
}

/// `expandCDot?.mkVarFrom ref s`: the hygienic identifier `s` at `ref` (canonical).
fn expand_cdot_mk_var_from(m: &crate::elab::macro_m::MacroM, r#ref: &Syntax, s: &str) -> Syntax {
    let n = slean_init::core_data::init::prelude::add_macro_scope(
        m.main_module(),
        crate::elab::quot::name(&[s]),
        m.curr_macro_scope(),
    );
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident_from(r#ref, n, true).into_obj(),
    )
}

/// `expandCDot?.go stx`: `stx` with each `·` replaced by a new identifier pushed onto `binders`
/// (alternatives of a choice node must agree on their number).
fn expand_cdot_go(
    m: &mut crate::elab::macro_m::MacroM,
    hygiene_info_q: &LOption<Name>,
    stx: &Syntax,
    binders: &mut Vec<Syntax>,
) -> crate::elab::macro_m::MResult<Syntax> {
    let SyntaxView::Node { kind, args, .. } = stx.view() else {
        return Ok(stx.clone());
    };
    if is_cdot_for_info(stx.clone(), hygiene_info_q) {
        let id = expand_cdot_mk_var_from(m, stx, &format!("x{}", binders.len() + 1));
        binders.push(id.clone());
        return Ok(id);
    }
    if is_cdot_binder_kind(kind) {
        return Ok(stx.clone());
    }
    let new_args: Vec<Syntax> = if name_beq(kind, &crate::elab::quot::name(&["choice"])) {
        if args.is_empty() {
            return Ok(stx.clone());
        }
        let mut results = Vec::new();
        for a in args.iter() {
            let mut s = binders.clone();
            let r = expand_cdot_go(m, hygiene_info_q, a, &mut s)?;
            results.push((r, s));
        }
        let size = results[0].1.len();
        if !results.iter().all(|(_, s)| s.len() == size) {
            return m.throw_error_at(
                stx,
                "Ambiguous notation in cdot function has different numbers of '·' arguments in each alternative.",
            );
        }
        *binders = results[0].1.clone();
        results.into_iter().map(|(r, _)| r).collect()
    } else {
        let mut out = Vec::with_capacity(args.len());
        for a in args.iter() {
            out.push(expand_cdot_go(m, hygiene_info_q, a, binders)?);
        }
        out
    };
    Ok(Syntax::node(
        slean_init::core_data::init::prelude::source_info_from_ref(stx, true),
        kind.clone(),
        LArray::from_vec(new_args),
    ))
}

/// `Syntax.replace fn stx` (`replaceM` in `Id`): the outermost subterms `fn` maps replaced.
fn syntax_replace(stx: &Syntax, f: &dyn Fn(&Syntax) -> Option<Syntax>) -> Syntax {
    if let Some(r) = f(stx) {
        return r;
    }
    match stx.view() {
        SyntaxView::Node { info, kind, args } => Syntax::node(
            info.clone(),
            kind.clone(),
            LArray::from_vec(args.iter().map(|a| syntax_replace(a, f)).collect()),
        ),
        _ => stx.clone(),
    }
}

/// `(C.mk $elem $acc)` quoted, for `C.mk` written `raw` (a declaration and a namespace).
fn quoted_mk_app(
    q: &crate::elab::quot::Quot,
    raw: &str,
    parts: &[&str],
    elem: Syntax,
    acc: Syntax,
) -> Syntax {
    use lean_types::init::prelude::{Preresolved, PreresolvedApi as _};
    let n = crate::elab::quot::name(parts);
    let f = q.ident_pre(
        raw,
        n.clone(),
        vec![
            Preresolved::decl(n.clone(), lean_types::List::nil()),
            Preresolved::namespace(n),
        ],
    );
    q.node(term_kind("app"), vec![f, q.null(vec![elem, acc])])
}

/// The `loop i acc` of `mkPairs`/`mkPPairs`/`mkMPairs`: `C.mk elems[0] (… (C.mk elems[i-1] acc))`.
fn mk_pairs_loop(
    elems: &LArray<lean_types::init::prelude::TSyntax>,
    i: Nat,
    acc: lean_types::init::prelude::TSyntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
    raw: &str,
    parts: &[&str],
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::TSyntax,
> {
    let m = crate::elab::macro_m::MacroM::new(ctx, st);
    let q = m.quot();
    let mut i = i.to_u64().unwrap_or(u64::MAX) as usize;
    let mut acc = Syntax::from_obj(acc.into_obj());
    while i > 0 {
        i -= 1;
        let elem = elems
            .iter()
            .nth(i)
            .map(|t| Syntax::from_obj(t.clone().into_obj()))
            .unwrap_or_else(Syntax::missing);
        acc = quoted_mk_app(&q, raw, parts, elem, acc);
    }
    m.finish(Ok(lean_types::init::prelude::TSyntax::from_obj(
        acc.into_obj(),
    )))
}

fn mk_pairs_with(
    elems: &LArray<lean_types::init::prelude::TSyntax>,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
    raw: &str,
    parts: &[&str],
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::TSyntax,
> {
    let n = elems.len().saturating_sub(1);
    let back = elems.iter().nth(n).cloned().unwrap_or_else(|| {
        lean_types::init::prelude::TSyntax::from_obj(Syntax::missing().into_obj())
    });
    mk_pairs_loop(elems, Nat::from_u64(n as u64), back, ctx, st, raw, parts)
}

/// `mkPairs elems`: `Prod.mk elems[0] (Prod.mk elems[1] … elems[n-1])`.
#[lean_obj::lean_export("Lean.Elab.Term.mkPairs", boxed)]
pub fn mk_pairs(
    elems: &LArray<lean_types::init::prelude::TSyntax>,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::TSyntax,
> {
    mk_pairs_with(elems, ctx, st, "Prod.mk", &["Prod", "mk"])
}

/// `mkPPairs elems`: as `mkPairs` with `PProd.mk`.
#[lean_obj::lean_export("Lean.Elab.Term.mkPPairs", boxed)]
pub fn mk_p_pairs(
    elems: &LArray<lean_types::init::prelude::TSyntax>,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::TSyntax,
> {
    mk_pairs_with(elems, ctx, st, "PProd.mk", &["PProd", "mk"])
}

/// `mkMPairs elems`: as `mkPairs` with `MProd.mk`.
#[lean_obj::lean_export("Lean.Elab.Term.mkMPairs", boxed)]
pub fn mk_m_pairs(
    elems: &LArray<lean_types::init::prelude::TSyntax>,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::TSyntax,
> {
    mk_pairs_with(elems, ctx, st, "MProd.mk", &["MProd", "mk"])
}

/// `mkPairs.loop i acc` (private in Lean).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.mkPairs.loop",
    boxed
)]
pub fn mk_pairs_loop_entry(
    elems: &LArray<lean_types::init::prelude::TSyntax>,
    i: Nat,
    acc: lean_types::init::prelude::TSyntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::TSyntax,
> {
    mk_pairs_loop(elems, i, acc, ctx, st, "Prod.mk", &["Prod", "mk"])
}

/// `mkPPairs.loop i acc` (private in Lean).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.mkPPairs.loop",
    boxed
)]
pub fn mk_p_pairs_loop_entry(
    elems: &LArray<lean_types::init::prelude::TSyntax>,
    i: Nat,
    acc: lean_types::init::prelude::TSyntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::TSyntax,
> {
    mk_pairs_loop(elems, i, acc, ctx, st, "PProd.mk", &["PProd", "mk"])
}

/// `mkMPairs.loop i acc` (private in Lean).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.mkMPairs.loop",
    boxed
)]
pub fn mk_m_pairs_loop_entry(
    elems: &LArray<lean_types::init::prelude::TSyntax>,
    i: Nat,
    acc: lean_types::init::prelude::TSyntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::TSyntax,
> {
    mk_pairs_loop(elems, i, acc, ctx, st, "MProd.mk", &["MProd", "mk"])
}

/// `expandTuple`: `()` is `Unit.unit`; `(e, es,*)` is `Prod.mk e (…)` with its `·` expanded.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.tuple",
    decl = "Lean.Elab.Term.expandTuple",
    lean_src = "Lean/Elab/BuiltinNotation.lean:301",
    range = "301:40-306:31",
    selection = "301:44-301:55"
)]
#[lean_obj::lean_export("Lean.Elab.Term.expandTuple", boxed)]
pub fn expand_tuple(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::macro_m::{MResult, MacroM};
    use crate::elab::quot::{arg, args, is_of_kind, matches_ident, matches_null, name};
    let mut m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        if !is_of_kind(&stx, &term_kind("tuple")) {
            return m.throw_unsupported();
        }
        let lp = arg(&stx, 0);
        if !is_of_kind(&lp, &term_kind("hygienicLParen")) {
            return m.throw_unsupported();
        }
        let h = arg(&lp, 1);
        if !is_of_kind(&h, &name(&["hygieneInfo"])) {
            return m.throw_unsupported();
        }
        let body = arg(&stx, 1);
        // `(())`: its hygiene identifier is the quotation's own (anonymous) one.
        if matches_ident(
            &arg(&h, 0),
            &<Name as lean_types::init::prelude::NameApi>::anonymous(),
        ) && matches_null(&body, 0)
        {
            return Ok(m.quot().global("Unit.unit", name(&["Unit", "unit"])));
        }
        if !matches_null(&body, 3) {
            return m.throw_unsupported();
        }
        let mut elems = vec![lean_types::init::prelude::TSyntax::from_obj(
            arg(&body, 0).into_obj(),
        )];
        elems.extend(
            args(&arg(&body, 2))
                .into_iter()
                .step_by(2)
                .map(|s| lean_types::init::prelude::TSyntax::from_obj(s.into_obj())),
        );
        let elems = LArray::from_vec(elems);
        let pairs = m.call(|c, s| mk_pairs(&elems, c, s))?;
        let hyg = slean_init::core_data::init::meta::defs::tsyntax_get_hygiene_info(
            &lean_types::init::prelude::TSyntax::from_obj(h.into_obj()),
        );
        let p2 = pairs.clone();
        let expanded = m.call(|c, s| expand_cdot_q(p2, &LOption::some(hyg), c, s))?;
        Ok(Syntax::from_obj(
            expanded.get().cloned().unwrap_or(pairs).into_obj(),
        ))
    })();
    m.finish(r)
}

/// `expandUnreachable._redArg`: `panic! "unreachable code has been reached"`.
fn expand_unreachable_red_arg(
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    let m = crate::elab::macro_m::MacroM::new(ctx, st);
    let q = m.quot();
    let msg = q.node(
        crate::elab::quot::name(&["str"]),
        vec![q.atom("\"unreachable code has been reached\"")],
    );
    let r = q.node(term_kind("panic"), vec![q.atom("panic!"), msg]);
    m.finish(Ok(r))
}

/// `expandUnreachable`: `unreachable!` is `panic! "unreachable code has been reached"`.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.unreachable",
    decl = "Lean.Elab.Term.expandUnreachable",
    lean_src = "Lean/Elab/BuiltinNotation.lean:191",
    range = "191:47-192:47",
    selection = "191:51-191:68"
)]
#[lean_obj::lean_export("Lean.Elab.Term.expandUnreachable", boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn expand_unreachable(
    _stx: &Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    expand_unreachable_red_arg(ctx, st)
}

/// `expandDbgTrace`: `dbg_trace e; body` is `dbgTrace (toString e) fun _ => body` (`s! e` for an
/// interpolated string).
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.dbgTrace",
    decl = "Lean.Elab.Term.expandDbgTrace",
    lean_src = "Lean/Elab/BuiltinNotation.lean:202",
    range = "202:44-205:70",
    selection = "202:48-202:62"
)]
#[lean_obj::lean_export("Lean.Elab.Term.expandDbgTrace", boxed)]
pub fn expand_dbg_trace(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::macro_m::{MResult, MacroM};
    use crate::elab::quot::{arg, is_of_kind, name};
    use lean_types::init::prelude::{Preresolved, PreresolvedApi as _};
    let m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        if !is_of_kind(&stx, &term_kind("dbgTrace")) {
            return m.throw_unsupported();
        }
        let a = arg(&stx, 1);
        let body = arg(&stx, 3);
        let q = m.quot();
        let shown = if is_of_kind(&a, &name(&["interpolatedStrKind"])) {
            q.node(name(&["termS!_"]), vec![q.atom("s!"), a])
        } else {
            let to_string = q.ident_pre(
                "toString",
                name(&["toString"]),
                vec![Preresolved::decl(
                    name(&["ToString", "toString"]),
                    lean_types::List::nil(),
                )],
            );
            q.node(term_kind("app"), vec![to_string, q.null(vec![a])])
        };
        let shown = q.paren(QUOT_NAMESPACES, shown);
        let hole = q.node(term_kind("hole"), vec![q.atom("_")]);
        let basic = q.node(
            term_kind("basicFun"),
            vec![q.null(vec![hole]), q.null(vec![]), q.atom("=>"), body],
        );
        let fun = q.node(term_kind("fun"), vec![q.atom("fun"), basic]);
        let dbg = q.global("dbgTrace", name(&["dbgTrace"]));
        Ok(q.node(term_kind("app"), vec![dbg, q.null(vec![shown, fun])]))
    })();
    m.finish(r)
}

/// `expandAssert`: `assert! c; body` is `if c then body else panic! ("assertion violation: " ++
/// "<c reprinted>")` (without the code when `c` cannot be reprinted).
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.assert",
    decl = "Lean.Elab.Term.expandAssert",
    lean_src = "Lean/Elab/BuiltinNotation.lean:194",
    range = "194:42-200:31",
    selection = "194:46-194:58"
)]
#[lean_obj::lean_export("Lean.Elab.Term.expandAssert", boxed)]
pub fn expand_assert(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::macro_m::{MResult, MacroM};
    use crate::elab::quot::{arg, is_of_kind, name};
    let m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        if !is_of_kind(&stx, &term_kind("assert")) {
            return m.throw_unsupported();
        }
        let cond = arg(&stx, 1);
        let body = arg(&stx, 3);
        let q = m.quot();
        let str_node = |s: &str| q.node(name(&["str"]), vec![q.atom(s)]);
        let msg = match crate::data::vocab::syntax::reprint(cond.clone()).get() {
            Some(code) => {
                use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _};
                let lit = Syntax::from_obj(
                    slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
                        code.clone(),
                        SourceInfo::none(),
                    )
                    .into_obj(),
                );
                q.node(
                    name(&["term_++_"]),
                    vec![str_node("\"assertion violation: \""), q.atom("++"), lit],
                )
            }
            None => str_node("\"assertion violation\""),
        };
        let panic = q.node(
            term_kind("panic"),
            vec![q.atom("panic!"), q.paren(QUOT_NAMESPACES, msg)],
        );
        Ok(q.node(
            name(&["termIfThenElse"]),
            vec![
                q.atom("if"),
                cond,
                q.atom("then"),
                body,
                q.atom("else"),
                panic,
            ],
        ))
    })();
    m.finish(r)
}

/// `expandSuffices`: `suffices h : t from e; b` (or `by tac`) is `have h : t := b; e` (the
/// `by` block keeping its position as a `byTactic`).
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.suffices",
    decl = "Lean.Elab.Term.expandSuffices",
    lean_src = "Lean/Elab/BuiltinNotation.lean:137",
    range = "137:43-144:95",
    selection = "137:47-137:61"
)]
#[lean_obj::lean_export("Lean.Elab.Term.expandSuffices", boxed)]
pub fn expand_suffices(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::macro_m::{MResult, MacroM};
    use crate::elab::quot::{arg, is_of_kind, name};
    let m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        if !is_of_kind(&stx, &term_kind("suffices")) {
            return m.throw_unsupported();
        }
        let decl = arg(&stx, 1);
        if !is_of_kind(&decl, &term_kind("sufficesDecl")) {
            return m.throw_unsupported();
        }
        let tk = arg(&stx, 0);
        let (binder, ty, rhs) = (arg(&decl, 0), arg(&decl, 1), arg(&decl, 2));
        let q = m.quot();
        let let_id_arg = if is_of_kind(&binder, &name(&["group"])) {
            let bi = arg(&binder, 0);
            if is_of_kind(&bi, &name(&["ident"])) {
                bi
            } else if is_of_kind(&bi, &term_kind("hole")) {
                // `_%$x`: the `_` keeps `x`'s position.
                let us = Syntax::atom(
                    slean_init::core_data::init::prelude::source_info_from_ref(&arg(&bi, 0), true),
                    LString::new("_"),
                );
                q.node(term_kind("hole"), vec![us])
            } else {
                return m.throw_unsupported();
            }
        } else if is_of_kind(&binder, &name(&["hygieneInfo"])) {
            binder
        } else {
            return m.throw_unsupported();
        };
        let last = if is_of_kind(&rhs, &term_kind("fromTerm")) {
            arg(&rhs, 1)
        } else if is_of_kind(&rhs, &term_kind("byTactic'")) {
            slean_init::core_data::init::prelude::syntax_set_kind(rhs, term_kind("byTactic"))
        } else {
            return m.throw_unsupported();
        };
        let body = arg(&stx, 3);
        let have_tk = Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(&tk, true),
            LString::new("have"),
        );
        let let_config = q.node(term_kind("letConfig"), vec![q.null(vec![])]);
        let let_id = q.node(term_kind("letId"), vec![let_id_arg]);
        let type_spec = q.node(term_kind("typeSpec"), vec![q.atom(":"), ty]);
        let let_id_decl = q.node(
            term_kind("letIdDecl"),
            vec![
                let_id,
                q.null(vec![]),
                q.null(vec![type_spec]),
                q.atom(":="),
                body,
            ],
        );
        let let_decl = q.node(term_kind("letDecl"), vec![let_id_decl]);
        Ok(q.node(
            term_kind("have"),
            vec![have_tk, let_config, let_decl, q.atom(";"), last],
        ))
    })();
    m.finish(r)
}

type MacroResultOf<T> = lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    T,
>;

fn tsyntax(s: Syntax) -> lean_types::init::prelude::TSyntax {
    lean_types::init::prelude::TSyntax::from_obj(s.into_obj())
}

/// `expandCDot?.go stx` (MacroM entry; the binders threaded as `StateT` state).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.expandCDot?.go",
    boxed
)]
pub fn expand_cdot_q_go(
    info_q: &LOption<Name>,
    stx: Syntax,
    binders: LArray<lean_types::init::prelude::TSyntax>,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> MacroResultOf<lean_types::Prod<Syntax, LArray<lean_types::init::prelude::TSyntax>>> {
    use lean_types::ProdApi as _;
    let mut mm = crate::elab::macro_m::MacroM::new(ctx, st);
    let mut bs: Vec<Syntax> = binders
        .iter()
        .map(|b| Syntax::from_obj(b.clone().into_obj()))
        .collect();
    let r = expand_cdot_go(&mut mm, info_q, &stx, &mut bs)
        .map(|s| lean_types::Prod::new(s, LArray::from_vec(bs.into_iter().map(tsyntax).collect())));
    mm.finish(r)
}

/// `expandCDot?.mkVarFrom ref s` (MacroM entry).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.expandCDot?.mkVarFrom",
    boxed
)]
pub fn expand_cdot_q_mk_var_from(
    r#ref: &Syntax,
    s: LString,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> MacroResultOf<lean_types::init::prelude::TSyntax> {
    let mm = crate::elab::macro_m::MacroM::new(ctx, st);
    let id = expand_cdot_mk_var_from(&mm, r#ref, s.as_str());
    mm.finish(Ok(tsyntax(id)))
}

/// A quoted identifier for the global `n` written `raw`, preresolved as both the declaration and
/// the namespace (as a quotation records a constant that is also a namespace, e.g. `Prod.mk`).
fn quoted_global_ns(q: &crate::elab::quot::Quot, raw: &str, n: Name) -> Syntax {
    use lean_types::init::prelude::{Preresolved, PreresolvedApi};
    let val = slean_init::core_data::init::meta::defs::string_to_name(LString::new(raw));
    q.ident_pre(
        raw,
        val,
        vec![
            Preresolved::decl(n.clone(), lean_types::List::nil()),
            Preresolved::namespace(n),
        ],
    )
}

/// `TermElabM Expr`, the type `elabRunElab` evaluates its `do` block at.
fn term_elab_m_expr_type() -> Expr {
    let c = |p: &[&str]| crate::data::vocab::expr::mk_const(name_of(p), lean_types::List::nil());
    crate::data::vocab::expr::mk_app(
        c(&["Lean", "Elab", "Term", "TermElabM"]),
        c(&["Lean", "Expr"]),
    )
}

/// `Option Expr → TermElabM Expr` (the binder named `x`).
fn option_expr_to_term_elab_m_expr_type() -> Expr {
    let c = |p: &[&str]| crate::data::vocab::expr::mk_const(name_of(p), lean_types::List::nil());
    let option_expr = crate::data::vocab::expr::mk_app(c(&["Option"]), c(&["Lean", "Expr"]));
    crate::data::vocab::expr::mk_forall(
        name_of(&["x"]),
        lean_types::lean::expr::BinderInfo::Default,
        option_expr,
        term_elab_m_expr_type(),
    )
}

/// `elabRunElab`'s `unsafe evalTerm (Option Expr → TermElabM Expr) … e` (the term-level `unsafe`;
/// `evalTerm`'s default `.safe` safety).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.elabRunElab.unsafe_3",
    boxed
)]
pub fn elab_run_elab_unsafe_3(
    m: &mut TermM<'_>,
    e: lean_types::init::prelude::TSyntax,
) -> TermResult<lean_obj::Obj> {
    crate::elab::eval::entry_eval_term(
        m,
        option_expr_to_term_elab_m_expr_type(),
        Syntax::from_obj(e.into_obj()),
        lean_types::lean::declaration::DefinitionSafety::Safe,
    )
}

/// `elabRunElab`'s `unsafe evalTerm (TermElabM Expr) … (do cmds)` (`.safe` safety, as above).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.elabRunElab.unsafe_6",
    boxed
)]
pub fn elab_run_elab_unsafe_6(
    m: &mut TermM<'_>,
    e: lean_types::init::prelude::TSyntax,
) -> TermResult<lean_obj::Obj> {
    crate::elab::eval::entry_eval_term(
        m,
        term_elab_m_expr_type(),
        Syntax::from_obj(e.into_obj()),
        lean_types::lean::declaration::DefinitionSafety::Safe,
    )
}

/// The single-term `doSeq` of `doSeqIndent [[doSeqItem [doExpr [e], []]]]`: `e`.
fn single_do_expr(s: &Syntax) -> Option<Syntax> {
    let term = |k: &str| name_of(&["Lean", "Parser", "Term", k]);
    let mn = |s: &Syntax, n: u64| {
        slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::from_u64(n))
    };
    if !is_of_kind(s, &term("doSeqIndent")) {
        return None;
    }
    let items = arg(s, 0);
    if !mn(&items, 1) {
        return None;
    }
    let item = arg(&items, 0);
    if !is_of_kind(&item, &term("doSeqItem")) {
        return None;
    }
    let dexpr = arg(&item, 0);
    if !is_of_kind(&dexpr, &term("doExpr")) {
        return None;
    }
    Some((dexpr, arg(&item, 1)))
        .filter(|(_, semi)| mn(semi, 0))
        .map(|(d, _)| arg(&d, 0))
}

/// Elaborator for `by_elab`.
#[lean_obj::builtin_term_elab(
    "Lean.byElab",
    decl = "Lean.Elab.Term.elabRunElab",
    lean_src = "Lean/Elab/BuiltinNotation.lean:463",
    doc,
    doc_end = " ",
    range = "463:28-476:31",
    selection = "463:32-463:43"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabRunElab", boxed)]
pub fn elab_run_elab(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_types::lean::core_m::ContextApi as _;
    if !is_of_kind(&stx, &name_of(&["Lean", "byElab"])) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let cmds = arg(&stx, 1);
    let term = |k: &str| name_of(&["Lean", "Parser", "Term", k]);
    // `if let `(doSeq| $e:term) := cmds then if e matches `(doSeq| fun $[$_args]* => $_) …`
    // (as compiled: `e` itself is matched against the `doSeq` pattern).
    if let Some(e) = single_do_expr(&cmds) {
        let is_fun = single_do_expr(&e).is_some_and(|f| {
            is_of_kind(&f, &term("fun")) && {
                let b = arg(&f, 1);
                is_of_kind(&b, &term("basicFun"))
                    && slean_init::core_data::init::prelude::syntax_matches_null(
                        arg(&b, 1),
                        &Nat::small(0),
                    )
            }
        });
        if is_fun {
            let tac = elab_run_elab_unsafe_3(
                m,
                lean_types::init::prelude::TSyntax::from_obj(e.into_obj()),
            )?;
            return lean_obj::closure::Closure::cast_ref(&tac)
                .call(m, vec![expected_type_q.into_obj()])
                .map(Expr::from_obj)
                .map_err(Exception::from_obj);
        }
    }
    // `(do $cmds)`.
    let r#ref = m.inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
    let do_stx = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        term("do"),
        Syntax::atom(info, LString::new("do")),
        cmds,
    );
    let tac = elab_run_elab_unsafe_6(
        m,
        lean_types::init::prelude::TSyntax::from_obj(do_stx.into_obj()),
    )?;
    lean_obj::closure::Closure::cast_ref(&tac)
        .call(m, Vec::new())
        .map(Expr::from_obj)
        .map_err(Exception::from_obj)
}

/// `elabCDotFunctionAlias?.expandCDotArg? stx`: the cdot function of `(e)` (with the
/// parenthesis' hygiene information) or of `stx` itself.
fn expand_cdot_arg_q_m(
    mm: &mut crate::elab::macro_m::MacroM,
    stx: Syntax,
) -> crate::elab::macro_m::MResult<Option<Syntax>> {
    let (e, info) = match hygienic_lparen_info(&stx) {
        Some(info) if is_of_kind(&stx, &name_of(&["Lean", "Parser", "Term", "paren"])) => {
            (arg(&stx, 1), LOption::some(info))
        }
        _ => (stx, LOption::none()),
    };
    let r: LOption<lean_types::init::prelude::TSyntax> =
        mm.call(|ctx, st| expand_cdot_q(tsyntax(e), &info, ctx, st))?;
    Ok(r.get().map(|s| Syntax::from_obj(s.clone().into_obj())))
}

/// `elabCDotFunctionAlias?.expandCDotArg? stx` (MacroM entry).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.elabCDotFunctionAlias?.expandCDotArg?",
    boxed
)]
pub fn elab_cdot_function_alias_q_expand_cdot_arg_q(
    stx: lean_types::init::prelude::TSyntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> MacroResultOf<LOption<lean_types::init::prelude::TSyntax>> {
    let mut mm = crate::elab::macro_m::MacroM::new(ctx, st);
    let r = expand_cdot_arg_q_m(&mut mm, Syntax::from_obj(stx.into_obj()))
        .map(|o| LOption::from_option(o.map(tsyntax)));
    mm.finish(r)
}

/// The default `p` of `expandMacros` at `elabCDotFunctionAlias?`: every kind but `byTactic`.
#[lean_obj::lean_export("Lean.Elab.Term.elabCDotFunctionAlias?._lam_0", boxed)]
pub fn elab_cdot_function_alias_q_lam_0(k: &lean_obj::Obj) -> u8 {
    let k = Name::from_obj(k.clone());
    !name_beq(&k, &name_of(&["Lean", "Parser", "Term", "byTactic"])) as u8
}

mod cdot_imports {
    lean_obj::import! {
        /// `expandCDotArg? stx`, as a `MacroM` closure.
        pub pap fn expand_cdot_arg_q_pap(stx: lean_types::init::prelude::TSyntax) -> lean_obj::closure::Closure =
            "l___private_Lean_Elab_BuiltinNotation_0__Lean_Elab_Term_elabCDotFunctionAlias_x3f_expandCDotArg_x3f___boxed" / 3;
        /// `expandMacros stx p`, as a `MacroM` closure.
        pub pap fn expand_macros_pap(stx: lean_types::init::prelude::Syntax, p: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_expandMacros" / 4;
        /// `fun k => k != ``byTactic`, `expandMacros`' default predicate as this module compiles it.
        pub pap fn lam_0_pap() -> lean_obj::closure::Closure =
            "l_Lean_Elab_Term_elabCDotFunctionAlias_x3f___lam__0___boxed" / 1;
    }

    /// `liftMacroM x` at `TermElabM` (`elabCDotFunctionAlias?`'s specialization).
    pub fn lift_macro_m(
        m: &mut lean_types::monad::TermM<'_>,
        x: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::elab::util::lift_macro_m(m, &x)
    }
}

/// `elabCDotFunctionAlias? stx`: the constant a cdot function such as `(· + ·)` or `(f · ·)`
/// abbreviates (its binders, as a permutation, exactly the arguments), `none` otherwise or when
/// the head does not resolve.
#[lean_obj::lean_export("Lean.Elab.Term.elabCDotFunctionAlias?", boxed)]
pub fn elab_cdot_function_alias_q(
    m: &mut TermM<'_>,
    stx: lean_types::init::prelude::TSyntax,
) -> TermResult<LOption<Expr>> {
    let term = |k: &str| name_of(&["Lean", "Parser", "Term", k]);
    let r = cdot_imports::lift_macro_m(m, cdot_imports::expand_cdot_arg_q_pap(stx).into_obj())?;
    let Some(stx) = LOption::<Syntax>::from_obj(r).get().cloned() else {
        return Ok(LOption::none());
    };
    let p = cdot_imports::lam_0_pap();
    let stx = Syntax::from_obj(cdot_imports::lift_macro_m(
        m,
        cdot_imports::expand_macros_pap(stx, p.into_obj()).into_obj(),
    )?);
    // `fun $binders* => body`.
    if !is_of_kind(&stx, &term("fun")) {
        return Ok(LOption::none());
    }
    let b = arg(&stx, 1);
    if !is_of_kind(&b, &term("basicFun"))
        || !slean_init::core_data::init::prelude::syntax_matches_null(arg(&b, 1), &Nat::small(0))
    {
        return Ok(LOption::none());
    }
    let binders: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&arg(&b, 0))
        .iter()
        .cloned()
        .collect();
    let body = arg(&b, 3);
    let eqv = |xs: &[Syntax], ys: &[Syntax]| {
        xs.len() == ys.len()
            && xs
                .iter()
                .zip(ys)
                .all(|(x, y)| slean_init::core_data::init::meta::defs::syntax_struct_eq(x, y))
    };
    let f = if is_of_kind(&body, &term("app")) {
        // `$f $args*`: the binders a permutation of the arguments.
        let args: Vec<Syntax> =
            slean_init::core_data::init::prelude::syntax_get_args(&arg(&body, 1))
                .iter()
                .cloned()
                .collect();
        if !is_perm(&binders, &args) {
            return Ok(LOption::none());
        }
        arg(&body, 0)
    } else if [
        "binop",
        "binop_lazy",
        "leftact",
        "rightact",
        "binrel",
        "binrel_no_prop",
    ]
    .iter()
    .any(|k| is_of_kind(&body, &term(k)))
    {
        let (a, b2) = (arg(&body, 2), arg(&body, 3));
        if !(eqv(&binders, &[a.clone(), b2.clone()]) || eqv(&binders, &[b2, a])) {
            return Ok(LOption::none());
        }
        arg(&body, 1)
    } else if is_of_kind(&body, &term("unop")) {
        if !eqv(&binders, &[arg(&body, 2)]) {
            return Ok(LOption::none());
        }
        arg(&body, 1)
    } else {
        return Ok(LOption::none());
    };
    // `try Term.resolveId? f catch _ => return none`.
    match crate::elab::term::term_elab_m::resolve_id_q(m, f, LString::new("term"), false) {
        Ok(r) => Ok(r),
        Err(ex)
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone()) =>
        {
            Err(ex)
        }
        Err(_) => Ok(LOption::none()),
    }
}

/// `List.isPerm` on syntax (`BEq Syntax` is `structEq`): `ys` a reordering of `xs`.
fn is_perm(xs: &[Syntax], ys: &[Syntax]) -> bool {
    // `isPerm (a :: l₁) l₂ = l₂.contains a && l₁.isPerm (l₂.erase a)`, `isPerm [] l₂ = l₂.isEmpty`.
    let mut rest: Vec<Syntax> = ys.to_vec();
    for x in xs {
        match rest
            .iter()
            .position(|y| slean_init::core_data::init::meta::defs::syntax_struct_eq(y, x))
        {
            Some(i) => {
                rest.remove(i);
            }
            None => return false,
        }
    }
    rest.is_empty()
}

/// A quoted global `Lean.Parser.<raw>` written `raw` in an `open Lean.Parser` quotation:
/// preresolved as the declaration and the namespace.
fn parser_global(q: &crate::elab::quot::Quot, raw: &str) -> Syntax {
    quoted_global_ns(q, raw, name_of(&["Lean", "Parser", raw]))
}

/// The namespaces open at `elabParserMacroAux`'s quotations.
const PARSER_MACRO_OPEN_NAMESPACES: &[&[&str]] = &[
    &["Lean", "Elab", "Term"],
    &["Lean", "Parser"],
    &["Lean", "Meta"],
];

/// `elabParserMacroAux prec e withAnonymousAntiquot` (private in Lean): `leading_parser`'s
/// expansion `withAntiquot (mkAntiquot "s" kind b) (leadingNode kind prec e)` with the current
/// declaration's name as the kind (`s` its last component), wrapped in `withCache kind` when the
/// local context has only auxiliary declarations (an unparameterized parser).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.elabParserMacroAux",
    boxed
)]
pub fn elab_parser_macro_aux(
    m: &mut TermM<'_>,
    prec: lean_types::init::prelude::TSyntax,
    e: lean_types::init::prelude::TSyntax,
    with_anonymous_antiquot: bool,
) -> TermResult<Syntax> {
    use lean_types::init::prelude::NameView;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::local_context::LocalContextApi as _;
    let Some(decl_name) = crate::elab::term::term_elab_m::get_decl_name_q(m)?
        .get()
        .cloned()
    else {
        return throw(
            m,
            text("invalid `leading_parser` macro, it must be used in definitions"),
        );
    };
    let view = slean_init::core_data::init::prelude::extract_macro_scopes(decl_name.clone());
    let s = match lean_types::init::prelude::MacroScopesViewApi::name(&view).view() {
        NameView::Str { str, .. } => str.clone(),
        _ => {
            return throw(
                m,
                text("invalid `leading_parser` macro, unexpected declaration name"),
            );
        }
    };
    let kind = crate::elab::quot::quote_name(&decl_name);
    let core_ctx = m.inner().inner().ctx().clone();
    let cold = core_ctx.to_cold().clone();
    let q = crate::elab::quot::Quot::new(
        core_ctx.r#ref(),
        cold.quot_context().clone(),
        cold.curr_macro_scope().clone(),
    );
    let term = |k: &str| name_of(&["Lean", "Parser", "Term", k]);
    let app = |f: Syntax, args: Vec<Syntax>| q.node(term("app"), vec![f, q.null(args)]);
    let bool_ident = |b: bool| {
        let n = if b {
            name_of(&["Bool", "true"])
        } else {
            name_of(&["Bool", "false"])
        };
        Syntax::from_obj(slean_init::core_data::init::meta::defs::mk_c_ident(n).into_obj())
    };
    // ``(withAntiquot (mkAntiquot $(quote s) $kind $(quote withAnonymousAntiquot)) (leadingNode $kind $prec $e))
    let str_lit = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
            s,
            <lean_types::init::prelude::SourceInfo as lean_types::init::prelude::SourceInfoApi>::none(),
        )
        .into_obj(),
    );
    let mk_antiquot = app(
        parser_global(&q, "mkAntiquot"),
        vec![str_lit, kind.clone(), bool_ident(with_anonymous_antiquot)],
    );
    let leading_node = app(
        parser_global(&q, "leadingNode"),
        vec![
            kind.clone(),
            Syntax::from_obj(prec.into_obj()),
            Syntax::from_obj(e.into_obj()),
        ],
    );
    let p = app(
        parser_global(&q, "withAntiquot"),
        vec![
            q.paren(PARSER_MACRO_OPEN_NAMESPACES, mk_antiquot),
            q.paren(PARSER_MACRO_OPEN_NAMESPACES, leading_node),
        ],
    );
    // Cache only unparameterized parsers: `(← getLCtx).all (·.isAuxDecl)`.
    let lctx = {
        use lean_types::lean::meta::basic::ContextApi as _;
        m.inner().ctx().lctx().clone()
    };
    let decls = crate::data::data::persistent_array::to_array(lctx.decls());
    let all_aux =
        decls.iter().all(
            |d| match LOption::<lean_types::lean::local_context::LocalDecl>::from_obj(
                d.clone().into_obj(),
            )
            .get()
            {
                Some(d) => crate::data::vocab::local_context::is_aux_decl(d),
                None => true,
            },
        );
    if all_aux {
        let q2 = crate::elab::quot::Quot::new(
            core_ctx.r#ref(),
            cold.quot_context().clone(),
            cold.curr_macro_scope().clone(),
        );
        return Ok(q2.node(
            term("app"),
            vec![parser_global(&q2, "withCache"), q2.null(vec![kind, p])],
        ));
    }
    Ok(p)
}

/// `elabLeadingParserMacro`'s expander: `leading_parser:prec (withAnonymousAntiquot := b) e` to
/// `elabParserMacroAux` (`prec` defaulting to `maxPrec`, `b` to `true`).
pub fn elab_leading_parser_macro_lam_0(m: &mut TermM<'_>, stx: Syntax) -> TermResult<Syntax> {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi};
    let term = |k: &str| name_of(&["Lean", "Parser", "Term", k]);
    let unsupported = || Err(crate::elab::exception::unsupported_syntax_exception());
    if !is_of_kind(&stx, &term("leading_parser")) {
        return unsupported();
    }
    let prec_q = {
        let a = arg(&stx, 1);
        if slean_init::core_data::init::meta::defs::syntax_is_none(&a) {
            None
        } else if slean_init::core_data::init::prelude::syntax_matches_null(
            a.clone(),
            &Nat::small(2),
        ) {
            Some(arg(&a, 1))
        } else {
            return unsupported();
        }
    };
    let anon_q = {
        let a = arg(&stx, 2);
        if slean_init::core_data::init::meta::defs::syntax_is_none(&a) {
            None
        } else if slean_init::core_data::init::prelude::syntax_matches_null(
            a.clone(),
            &Nat::small(1),
        ) {
            let w = arg(&a, 0);
            if !is_of_kind(&w, &term("withAnonymousAntiquot")) {
                return unsupported();
            }
            Some(arg(&w, 3))
        } else {
            return unsupported();
        }
    };
    let e = arg(&stx, 3);
    let prec = prec_q.unwrap_or_else(|| {
        Syntax::from_obj(
            slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
                LString::new("1024"),
                SourceInfo::none(),
            )
            .into_obj(),
        )
    });
    let with_anon = anon_q.is_none_or(|a| is_of_kind(&a, &term("trueVal")));
    elab_parser_macro_aux(m, tsyntax(prec), tsyntax(e), with_anon)
}

/// `elabLeadingParserMacro._lam_0 stx` (the expander as compiled, untyped).
#[lean_obj::lean_export(
    "Lean.Elab.Term.elabLeadingParserMacro._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn elab_leading_parser_macro_lam_0_entry(
    m: &mut TermM<'_>,
    stx: lean_obj::Obj,
) -> TermResult<lean_obj::Obj> {
    elab_leading_parser_macro_lam_0(m, Syntax::from_obj(stx)).map(Value::into_obj)
}

/// `elabLeadingParserMacro` (`@[builtin_term_elab leading_parser]`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.leading_parser",
    decl = "Lean.Elab.Term.elabLeadingParserMacro",
    lean_src = "Lean/Elab/BuiltinNotation.lean:162",
    range = "162:38-166:33",
    selection = "162:42-162:64"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabLeadingParserMacro", boxed)]
pub fn elab_leading_parser_macro(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let exp = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        |m, args| {
            let stx = Syntax::from_obj(args[0].clone());
            elab_leading_parser_macro_lam_0(m, stx)
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
        },
    );
    crate::elab::term::term_elab_m::adapt_expander(m, exp.into_obj(), stx, expected_type_q)
}
