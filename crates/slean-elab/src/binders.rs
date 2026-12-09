//! Port of Lean v4.36.0's `src/Lean/Elab/Binders.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): binder helpers and the arrow/`∀` elaborators. Binder elaboration itself (CPS over local
//! declarations), the `fun`/`let` elaborators and the quotation-built macros stay compiled for now.

use crate::options::name_of;
use crate::term::term_elab_m::{
    elab_type, register_custom_error_if_mvar, register_level_mvar_error_expr_info,
};
use lean_calls::init::prelude::get_arg;
use lean_calls::lean::message::{of_name, string_to_message_data};
use lean_obj::closure::Closure;
use lean_obj::{HashEq, LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, Syntax, TSyntax, TSyntaxApi};
use lean_types::lean::elab::binders::{
    BinderView, BinderViewApi, LetConfig, LetConfigApi, LetIdDeclView, LetIdDeclViewApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::monad::{TermFamily, TermM};
use lean_types::prelude::*;

type TermResult<T> = Result<T, Exception>;

fn arg(stx: &Syntax, i: u64) -> Syntax {
    get_arg(stx, &Nat::from_u64(i))
}

fn text(s: &str) -> MessageData {
    string_to_message_data(LString::new(s))
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

fn kind_is(stx: &Syntax, k: &Name) -> bool {
    lean_calls::init::prelude::is_of_kind(stx.clone(), k)
}

/// `throwErrorAt ref msg` in `TermElabM`.
fn throw_at<T>(m: &mut TermM<'_>, r: &Syntax, msg: MessageData) -> TermResult<T> {
    crate::term::term_elab_m::with_ref(m, r, |m| {
        lean_calls::lean::elab::term::term_elab_m::term_throw_error(m, msg)
            .map(|_| unreachable!("throwError returns no value"))
    })
}

static TERM_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static IDENT_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));
static TERM_ARROW: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "arrow"]));
static TERM_FORALL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "forall"]));
static INFER_BINDER_TYPE_FAILED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["lean", "inferBinderTypeFailed"]));
static LET_OPT_NONDEP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letOptNondep"]));
static LET_OPT_USED_ONLY: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letOptUsedOnly"]));
static LET_OPT_ZETA: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letOptZeta"]));
static LET_OPT_POSTPONE_VALUE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letOptPostponeValue"]));
static LET_OPT_GENERALIZE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letOptGeneralize"]));
static THIS: LeanLazy<Name> = LeanLazy::new(|| name_of(&["this"]));

/// `expandBinderType ref stx`: the binder's type, or a hole at `ref` when it has none.
pub fn expand_binder_type(r: &Syntax, stx: &Syntax) -> Syntax {
    if lean_calls::init::prelude::get_num_args(stx) == Nat::from_u64(0) {
        lean_calls::init::meta::defs::mk_hole(r, false)
            .raw()
            .clone()
    } else {
        arg(stx, 1)
    }
}

/// `getBinderIds ids`: the binder identifiers (identifiers or `_`).
pub fn get_binder_ids(m: &mut TermM<'_>, ids: &Syntax) -> TermResult<LArray<Syntax>> {
    let args = lean_calls::init::prelude::get_args(ids);
    let mut out = Vec::new();
    for id in args.iter() {
        let k = lean_calls::init::prelude::get_kind(id.clone());
        if name_beq(&k, IDENT_KIND.get()) || name_beq(&k, TERM_HOLE.get()) {
            out.push(id.clone());
        } else {
            return throw_at(m, id, text("identifier or `_` expected"));
        }
    }
    Ok(LArray::from_vec(out))
}

/// `addLocalVarInfo stx fvar`: the binder's term info.
pub fn add_local_var_info(m: &mut TermM<'_>, stx: Syntax, fvar: Expr) -> TermResult<()> {
    crate::term::term_elab_m::add_term_info_prime(
        m,
        stx,
        fvar,
        LOption::none(),
        LOption::none(),
        Name::anonymous(),
        true,
        false,
    )
}

/// `ensureAtomicBinderName binderView`.
pub fn ensure_atomic_binder_name(m: &mut TermM<'_>, binder_view: &BinderView) -> TermResult<()> {
    let id = binder_view.id();
    let n = lean_calls::init::prelude::erase_macro_scopes(&lean_calls::init::prelude::get_id(id));
    if !lean_calls::lean::data::name::is_atomic(&n) {
        let msg = MessageData::compose(
            MessageData::compose(text("invalid binder name `"), of_name(n)),
            text("`, it must be atomic"),
        );
        return throw_at(m, id, msg);
    }
    Ok(())
}

/// `registerFailedToInferBinderTypeInfo type view`: the error infos for an unsolved binder type
/// and its universe levels.
pub fn register_failed_to_infer_binder_type_info(
    m: &mut TermM<'_>,
    r#type: Expr,
    view: BinderView,
) -> TermResult<()> {
    let id = lean_calls::init::prelude::get_id(view.id());
    let msg = if lean_calls::init::prelude::has_macro_scopes(&id) {
        text("binder type")
    } else {
        MessageData::compose(
            MessageData::compose(text("type of binder `"), of_name(id)),
            text("`"),
        )
    };
    let failed = lean_calls::lean::message::tag_with_error_name(
        MessageData::compose(text("Failed to infer "), msg.clone()),
        INFER_BINDER_TYPE_FAILED.get().clone(),
    );
    register_custom_error_if_mvar(m, &r#type, view.r#ref().clone(), failed)?;
    register_level_mvar_error_expr_info(
        m,
        r#type,
        view.r#ref().clone(),
        LOption::some(MessageData::compose(
            text("Failed to infer universe levels in "),
            msg,
        )),
    )
}

/// `elabArrow`: `α → β`, both sides elaborated independently.
pub fn elab_arrow(
    m: &mut TermM<'_>,
    stx: Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    if !kind_is(&stx, TERM_ARROW.get()) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let dom = elab_type(m, arg(&stx, 0))?;
    let rng = elab_type(m, arg(&stx, 2))?;
    let n = lean_calls::init::prelude::lean_add_macro_scope(
        name_of(&["_internal"]),
        name_of(&["a"]),
        Nat::from_u64(0),
    );
    Ok(lean_calls::lean::expr::mk_forall(
        n,
        lean_types::lean::expr::BinderInfo::Default as u8,
        dom,
        rng,
    ))
}

/// The continuation `fun xs => do mkForallFVars xs (← elabType term)` for `elabBinders`.
fn forall_over(term: Syntax) -> Closure {
    Closure::from_monadic_fn::<TermFamily>(1, move |m, args| {
        let xs = LArray::<Expr>::cast_ref(&args[0]).clone();
        (|| -> TermResult<Obj> {
            let e = elab_type(m, term.clone())?;
            let r = lean_calls::lean::meta::basic::mk_forall_f_vars(
                m.inner_mut(),
                &xs,
                e,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Implicit as u8,
            )?;
            Ok(r.into_obj())
        })()
        .map_err(|e| e.into_obj())
    })
}

/// `elabForall`: `∀ binders, term`.
pub fn elab_forall(
    m: &mut TermM<'_>,
    stx: Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    if !kind_is(&stx, TERM_FORALL.get())
        || !lean_calls::init::prelude::matches_null(arg(&stx, 2), &Nat::from_u64(0))
    {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let binders = lean_calls::init::prelude::get_args(&arg(&stx, 1));
    let term = arg(&stx, 4);
    lean_calls::lean::elab::binders::elab_binders::<Expr>(m, binders, forall_over(term).into_obj())
}

/// `elabDepArrow`: `(x : α) → β`.
pub fn elab_dep_arrow(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    let binder = arg(stx, 0);
    let term = arg(stx, 2);
    lean_calls::lean::elab::binders::elab_binders::<Expr>(
        m,
        LArray::from_vec(vec![binder]),
        forall_over(term).into_obj(),
    )
}

/// `LetConfig.setFrom config key val`: the option `key` names set to `val`.
pub fn let_config_set_from(config: LetConfig, key: Syntax, val: bool) -> LetConfig {
    let key = &key;
    if kind_is(key, LET_OPT_NONDEP.get()) {
        config.with_nondep(val)
    } else if kind_is(key, LET_OPT_USED_ONLY.get()) {
        config.with_used_only(val)
    } else if kind_is(key, LET_OPT_ZETA.get()) {
        config.with_zeta(val)
    } else if kind_is(key, LET_OPT_POSTPONE_VALUE.get()) {
        config.with_postpone_value(val)
    } else if kind_is(key, LET_OPT_GENERALIZE.get()) {
        config.with_generalize(val)
    } else {
        config
    }
}

/// `mkLetIdDeclView letIdDecl`: the parts of `letId binders* optType := value`.
pub fn mk_let_id_decl_view(let_id_decl: &Syntax) -> LetIdDeclView {
    let let_id = arg(let_id_decl, 0);
    let first = arg(&let_id, 0);
    let id = if kind_is(&first, lean_calls::init::prelude::HYGIENE_INFO_KIND.get()) {
        lean_calls::init::meta::defs::hygiene_info_mk_ident(
            &TSyntax::mk(first),
            THIS.get().clone(),
            true,
        )
        .raw()
        .clone()
    } else {
        first
    };
    let binders = lean_calls::init::prelude::get_args(&arg(let_id_decl, 1));
    let opt_type = arg(let_id_decl, 2);
    let r#type = crate::binders_util::expand_opt_type(&id, &opt_type);
    let value = arg(let_id_decl, 4);
    LetIdDeclView::mk(id, binders, r#type, value)
}
