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

static TERM_EXPLICIT_BINDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicitBinder"]));
static TERM_IMPLICIT_BINDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "implicitBinder"]));
static TERM_STRICT_IMPLICIT_BINDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "strictImplicitBinder"]));
static TERM_INST_BINDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "instBinder"]));
static INST: LeanLazy<Name> = LeanLazy::new(|| name_of(&["inst"]));

/// `expandBinderIdent stx`: `_` becomes a fresh identifier.
pub fn expand_binder_ident(m: &mut TermM<'_>, stx: Syntax) -> TermResult<Syntax> {
    if kind_is(&stx, TERM_HOLE.get()) {
        lean_calls::lean::elab::binders::mk_fresh_ident_at_expand_binder_ident(m, &stx, true)
    } else {
        Ok(stx)
    }
}

/// `expandOptIdent stx`: the instance binder's name, or a fresh `inst`.
pub fn expand_opt_ident(m: &mut TermM<'_>, stx: &Syntax) -> TermResult<Syntax> {
    use lean_types::lean::core_m::StateApi as _;
    if !lean_calls::init::meta::defs::is_none(stx) {
        return Ok(arg(stx, 0));
    }
    // `withFreshMacroScope <| MonadQuotation.addMacroScope `inst`.
    let core = m.inner_mut().inner_mut();
    let fresh = core.with_state(|s| s.next_macro_scope().clone());
    let next = fresh.add(&Nat::from_u64(1));
    core.state().update(|s| s.with_next_macro_scope(next));
    let main_module = core.with_state(|s| lean_calls::lean::environment::main_module(s.env()));
    let id =
        lean_calls::init::prelude::lean_add_macro_scope(main_module, INST.get().clone(), fresh);
    Ok(lean_calls::init::meta::defs::mk_ident_from(stx, id, false)
        .raw()
        .clone())
}

/// `toBinderViews stx`: the binder views of an identifier, `_`, or an explicit, implicit, strict
/// implicit or instance binder.
pub fn to_binder_views(m: &mut TermM<'_>, stx: Syntax) -> TermResult<LArray<BinderView>> {
    use lean_types::lean::expr::BinderInfo;
    let k = lean_calls::init::prelude::get_kind(stx.clone());
    let hole = lean_calls::init::meta::defs::mk_hole(&stx, false)
        .raw()
        .clone();
    if lean_calls::init::prelude::is_ident(&stx) || name_beq(&k, TERM_HOLE.get()) {
        let id = expand_binder_ident(m, stx.clone())?;
        return Ok(LArray::from_vec(vec![BinderView::mk(
            stx,
            id,
            hole,
            BinderInfo::Default,
        )]));
    }
    let views = |m: &mut TermM<'_>,
                 bi: BinderInfo,
                 with_modifier: bool|
     -> TermResult<LArray<BinderView>> {
        let ids = get_binder_ids(m, &arg(&stx, 1))?;
        let r#type = arg(&stx, 2);
        let opt_modifier = arg(&stx, 3);
        let mut out = Vec::new();
        for id in ids.iter() {
            let ident = expand_binder_ident(m, id.clone())?;
            let t = expand_binder_type(id, &r#type);
            let t = if with_modifier {
                lean_calls::lean::elab::binders::expand_binder_modifier(m, t, &opt_modifier)?
            } else {
                t
            };
            out.push(BinderView::mk(id.clone(), ident, t, bi));
        }
        Ok(LArray::from_vec(out))
    };
    if name_beq(&k, TERM_EXPLICIT_BINDER.get()) {
        views(m, BinderInfo::Default, true)
    } else if name_beq(&k, TERM_IMPLICIT_BINDER.get()) {
        views(m, BinderInfo::Implicit, false)
    } else if name_beq(&k, TERM_STRICT_IMPLICIT_BINDER.get()) {
        views(m, BinderInfo::StrictImplicit, false)
    } else if name_beq(&k, TERM_INST_BINDER.get()) {
        let id = expand_opt_ident(m, &arg(&stx, 1))?;
        let r#type = arg(&stx, 2);
        Ok(LArray::from_vec(vec![BinderView::mk(
            id.clone(),
            id,
            r#type,
            BinderInfo::InstImplicit,
        )]))
    } else {
        Err(crate::exception::unsupported_syntax_exception())
    }
}

/// `checkLocalInstanceParameters type`: each parameter of a local instance's type is an instance
/// or has forward dependencies.
pub fn check_local_instance_parameters(m: &mut TermM<'_>, r#type: Expr) -> TermResult<()> {
    use lean_types::lean::expr::{BinderInfo, ExprView};
    let w = lean_calls::lean::meta::basic::whnf(m.inner_mut(), r#type)?;
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = w.view()
    else {
        return Ok(());
    };
    if binder_info != BinderInfo::InstImplicit
        && !lean_calls::lean::expr::has_loose_b_var(body, &Nat::from_u64(0))
    {
        let msg = MessageData::compose(
            MessageData::compose(
                text("invalid parametric local instance, parameter with type"),
                lean_calls::lean::message::indent_expr(binder_type.clone()),
            ),
            text(
                "\ndoes not have forward dependencies, type class resolution cannot use this kind of local instance because it will not be able to infer a value for this parameter.",
            ),
        );
        return lean_calls::lean::elab::term::term_elab_m::term_throw_error(m, msg)
            .map(|_| unreachable!("throwError returns no value"));
    }
    let b = body.clone();
    let k = Closure::from_monadic_fn::<TermFamily>(1, move |m, args| {
        let x = Expr::cast_ref(&args[0]);
        let t = lean_calls::lean::expr::instantiate1(&b, x);
        check_local_instance_parameters(m, t)
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::binders::with_local_decl_at_check_local_instance_parameters(
        m,
        binder_name.clone(),
        binder_info as u8,
        binder_type.clone(),
        k.into_obj(),
        0,
    )?;
    Ok(())
}

/// `elabBinderViews.loop binderViews k i fvars`: binder `i` on elaborated and added to the local
/// context, then the rest, then `k`.
pub fn elab_binder_views_loop(
    m: &mut TermM<'_>,
    binder_views: LArray<BinderView>,
    k: Obj,
    i: Nat,
    fvars: LArray<lean_types::Prod<Syntax, Expr>>,
) -> TermResult<Obj> {
    use lean_types::ProdApi;
    let Some(binder_view) = i
        .to_u64()
        .and_then(|j| binder_views.get(j as usize))
        .cloned()
    else {
        return lean_obj::closure::Closure::cast_ref(&k)
            .call(m, vec![fvars.into_obj()])
            .map_err(Exception::from_obj);
    };
    ensure_atomic_binder_name(m, &binder_view)?;
    let r#type = elab_type(m, binder_view.r#type().clone())?;
    register_failed_to_infer_binder_type_info(m, r#type.clone(), binder_view.clone())?;
    if binder_view.bi() == lean_types::lean::expr::BinderInfo::InstImplicit {
        let core = m.inner().inner();
        let opts = lean_calls::lean::core_m::checked_options(core.ctx());
        let decl = lean_calls::lean::elab::binders::CHECK_BINDER_ANNOTATIONS.get();
        use lean_types::lean::data::options::OptionApi as _;
        if crate::options::get_bool_option(&opts, decl.name(), decl.def_value().get()) {
            if lean_calls::lean::meta::basic::is_class_q(m.inner_mut(), r#type.clone())?
                .get()
                .is_none()
            {
                let msg = MessageData::compose(
                    MessageData::compose(
                        text("invalid binder annotation, type is not a class instance"),
                        lean_calls::lean::message::indent_expr(r#type.clone()),
                    ),
                    lean_calls::lean::message::note(text(
                        "Use the command `set_option checkBinderAnnotations false` to disable the check",
                    )),
                );
                return throw_at(m, binder_view.r#type(), msg);
            }
            let t = r#type.clone();
            crate::term::term_elab_m::with_ref(m, binder_view.r#type(), move |m| {
                check_local_instance_parameters(m, t)
            })?;
        }
    }
    let id = lean_calls::init::prelude::get_id(binder_view.id());
    let kind = lean_calls::lean::local_context::of_binder_name(&id);
    let (bv, views2, k2, i2, fvars2) = (binder_view.clone(), binder_views, k, i, fvars);
    let cont = Closure::from_monadic_fn::<TermFamily>(1, move |m, args| {
        let fvar = Expr::cast_ref(&args[0]).clone();
        (|| -> TermResult<Obj> {
            add_local_var_info(m, bv.r#ref().clone(), fvar.clone())?;
            let fvars = fvars2
                .clone()
                .push(lean_types::Prod::new(bv.id().clone(), fvar));
            elab_binder_views_loop(
                m,
                views2.clone(),
                k2.clone(),
                i2.add(&Nat::from_u64(1)),
                fvars,
            )
        })()
        .map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::binders::with_local_decl_at_check_local_instance_parameters(
        m,
        id,
        binder_view.bi() as u8,
        r#type,
        cont.into_obj(),
        kind,
    )
}

/// `elabBinderViews binderViews fvars k`.
pub fn elab_binder_views(
    m: &mut TermM<'_>,
    binder_views: LArray<BinderView>,
    fvars: LArray<lean_types::Prod<Syntax, Expr>>,
    k: Obj,
) -> TermResult<Obj> {
    elab_binder_views_loop(m, binder_views, k, Nat::from_u64(0), fvars)
}

/// `elabBindersAux.loop binders k i fvars`: binder syntax `i` on, then `k`.
pub fn elab_binders_aux_loop(
    m: &mut TermM<'_>,
    binders: LArray<Syntax>,
    k: Obj,
    i: &Nat,
    fvars: LArray<lean_types::Prod<Syntax, Expr>>,
) -> TermResult<Obj> {
    let Some(b) = i.to_u64().and_then(|j| binders.get(j as usize)).cloned() else {
        return lean_obj::closure::Closure::cast_ref(&k)
            .call(m, vec![fvars.into_obj()])
            .map_err(Exception::from_obj);
    };
    let binder_views = to_binder_views(m, b)?;
    let (binders2, k2, i2) = (binders, k, i.add(&Nat::from_u64(1)));
    let rest = Closure::from_monadic_fn::<TermFamily>(1, move |m, args| {
        let fvars = LArray::<lean_types::Prod<Syntax, Expr>>::cast_ref(&args[0]).clone();
        elab_binders_aux_loop(m, binders2.clone(), k2.clone(), &i2, fvars).map_err(|e| e.into_obj())
    });
    elab_binder_views(m, binder_views, fvars, rest.into_obj())
}

/// `elabBindersAux binders k`.
pub fn elab_binders_aux(m: &mut TermM<'_>, binders: LArray<Syntax>, k: Obj) -> TermResult<Obj> {
    elab_binders_aux_loop(m, binders, k, &Nat::from_u64(0), LArray::new())
}

/// `elabBindersEx binders k`: the binders elaborated into the local context for `k` (with their
/// syntax), then the postponed universe constraints tried (`universeConstraintsCheckpoint`).
pub fn elab_binders_ex(m: &mut TermM<'_>, binders: LArray<Syntax>, k: Obj) -> TermResult<Obj> {
    let a = if binders.len() == 0 {
        lean_obj::closure::Closure::cast_ref(&k)
            .call(
                m,
                vec![LArray::<lean_types::Prod<Syntax, Expr>>::new().into_obj()],
            )
            .map_err(Exception::from_obj)?
    } else {
        elab_binders_aux(m, binders, k)?
    };
    lean_calls::lean::meta::basic::process_postponed(m.inner_mut(), true, true)?;
    Ok(a)
}

/// `elabBinders binders k`: as `elabBindersEx`, `k` getting the free variables only.
pub fn elab_binders(m: &mut TermM<'_>, binders: LArray<Syntax>, k: Obj) -> TermResult<Obj> {
    let k2 = Closure::from_monadic_fn::<TermFamily>(1, move |m, args| {
        use lean_types::ProdApi;
        let fvars = LArray::<lean_types::Prod<Syntax, Expr>>::cast_ref(&args[0]);
        let xs: LArray<Expr> = LArray::from_vec(fvars.iter().map(|p| p.snd().clone()).collect());
        lean_obj::closure::Closure::cast_ref(&k).call(m, vec![xs.into_obj()])
    });
    elab_binders_ex(m, binders, k2.into_obj())
}

/// `elabBinder binder x`: `elabBinders #[binder]`, `x` getting the one free variable.
pub fn elab_binder(m: &mut TermM<'_>, binder: Syntax, x: Obj) -> TermResult<Obj> {
    let k = Closure::from_monadic_fn::<TermFamily>(1, move |m, args| {
        let fvars = LArray::<Expr>::cast_ref(&args[0]);
        let fvar = fvars
            .get(0)
            .cloned()
            .expect("elabBinder: one binder gives one free variable");
        lean_obj::closure::Closure::cast_ref(&x).call(m, vec![fvar.into_obj()])
    });
    elab_binders(m, LArray::from_vec(vec![binder]), k.into_obj())
}

// `FunBinders`: the binders of `fun`, elaborated into an explicit local context.

use lean_types::lean::elab::binders::{State as FunBindersState, StateApi as FunBindersStateApi};

/// `withLCtx lctx localInsts x` in `TermElabM`.
fn with_lctx<T>(
    m: &mut TermM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    local_insts: LArray<lean_types::lean::metavar_context::LocalInstance>,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let ctx = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(m.inner().ctx().clone(), lctx),
        local_insts,
    );
    crate::term::term_elab_m::with_meta_ctx(m, &ctx, x)
}

/// `FunBinders.propagateExpectedType fvar fvarType s`: the expected type moved past the binder
/// (its domain unified with the binder's type) when it is a function type.
pub fn fun_binders_propagate_expected_type(
    m: &mut TermM<'_>,
    fvar: &Expr,
    fvar_type: Expr,
    s: FunBindersState,
) -> TermResult<FunBindersState> {
    use lean_types::lean::expr::ExprView;
    let Some(expected_type) = s.expected_type_q().get().cloned() else {
        return Ok(s);
    };
    let expected_type = lean_calls::lean::meta::basic::whnf_forall(m.inner_mut(), expected_type)?;
    match expected_type.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let d = lean_calls::lean::expr::cleanup_annotations(binder_type.clone());
            lean_calls::lean::meta::basic::is_expr_def_eq(m.inner_mut(), fvar_type, d)?;
            let b = lean_calls::lean::expr::instantiate1(body, fvar);
            Ok(s.with_expected_type_q(LOption::some(b)))
        }
        _ => Ok(s.with_expected_type_q(LOption::none())),
    }
}

/// `FunBinders.elabFunBinderViews binderViews i s`: binder views `i` on elaborated into `s`'s
/// local context (each step inside the previous one's `withRef`/`withLCtx`, as Lean nests them).
pub fn fun_binders_elab_fun_binder_views(
    m: &mut TermM<'_>,
    binder_views: LArray<BinderView>,
    i: Nat,
    s: FunBindersState,
) -> TermResult<FunBindersState> {
    use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi};
    let Some(binder_view) = i
        .to_u64()
        .and_then(|j| binder_views.get(j as usize))
        .cloned()
    else {
        return Ok(s);
    };
    ensure_atomic_binder_name(m, &binder_view)?;
    let (lctx0, insts0) = (s.lctx().clone(), s.local_insts().clone());
    let type_ref = binder_view.r#type().clone();
    crate::term::term_elab_m::with_ref(m, &type_ref, move |m| {
        with_lctx(m, lctx0, insts0, move |m| {
            let r#type = elab_type(m, binder_view.r#type().clone())?;
            register_failed_to_infer_binder_type_info(m, r#type.clone(), binder_view.clone())?;
            let fvar_id =
                lean_calls::lean::elab::binders::mk_fresh_fvar_id_at_elab_fun_binder_views(m)?;
            let fvar = lean_calls::lean::expr::mk_f_var(fvar_id.clone());
            let fvars = s.fvars().clone().push(fvar.clone());
            let s = s.with_fvars(fvars);
            let id = lean_calls::init::prelude::get_id(binder_view.id());
            let kind = lean_calls::lean::local_context::of_binder_name(&id);
            let lctx = lean_calls::lean::local_context::mk_local_decl(
                s.lctx().clone(),
                fvar_id.clone(),
                id,
                r#type.clone(),
                binder_view.bi() as u8,
                kind,
            );
            crate::term::term_elab_m::add_term_info_prime(
                m,
                binder_view.r#ref().clone(),
                fvar.clone(),
                LOption::none(),
                LOption::some(lctx.clone()),
                Name::anonymous(),
                true,
                false,
            )?;
            let ty2 = r#type.clone();
            let s = crate::term::term_elab_m::with_ref(m, binder_view.id(), |m| {
                fun_binders_propagate_expected_type(m, &fvar, ty2, s)
            })?;
            let s = s.with_lctx(lctx);
            let class_q = lean_calls::lean::meta::basic::is_class_q(m.inner_mut(), r#type)?;
            let next = i.add(&Nat::from_u64(1));
            match class_q.get() {
                Some(class_name) if kind == 0 => {
                    let insts = s.local_insts().clone().push(LocalInstance::mk(
                        class_name.clone(),
                        lean_calls::lean::expr::mk_f_var(fvar_id),
                    ));
                    fun_binders_elab_fun_binder_views(
                        m,
                        binder_views,
                        next,
                        s.with_local_insts(insts),
                    )
                }
                _ => fun_binders_elab_fun_binder_views(m, binder_views, next, s),
            }
        })
    })
}

/// `FunBinders.elabFunBindersAux binders i s`: binder syntax `i` on elaborated into `s`.
pub fn fun_binders_elab_fun_binders_aux(
    m: &mut TermM<'_>,
    binders: &LArray<Syntax>,
    i: Nat,
    s: FunBindersState,
) -> TermResult<FunBindersState> {
    let mut s = s;
    let mut i = i;
    while let Some(b) = i.to_u64().and_then(|j| binders.get(j as usize)).cloned() {
        let binder_views = to_binder_views(m, b)?;
        s = fun_binders_elab_fun_binder_views(m, binder_views, Nat::from_u64(0), s)?;
        i = i.add(&Nat::from_u64(1));
    }
    Ok(s)
}

/// `elabFunBinders binders expectedType? x`: `x` run on the binders' free variables (in their
/// local context) and the expected type moved past them.
pub fn elab_fun_binders(
    m: &mut TermM<'_>,
    binders: &LArray<Syntax>,
    expected_type_q: LOption<Expr>,
    x: Obj,
) -> TermResult<Obj> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    if binders.len() == 0 {
        return lean_obj::closure::Closure::cast_ref(&x)
            .call(
                m,
                vec![LArray::<Expr>::new().into_obj(), expected_type_q.into_obj()],
            )
            .map_err(Exception::from_obj);
    }
    let (lctx, local_insts) = {
        let c = m.inner().ctx();
        (c.lctx().clone(), c.local_instances().clone())
    };
    let s0 = FunBindersState::mk(LArray::new(), lctx, local_insts, expected_type_q);
    let s = fun_binders_elab_fun_binders_aux(m, binders, Nat::from_u64(0), s0)?;
    let (lctx, insts, fvars, et) = (
        s.lctx().clone(),
        s.local_insts().clone(),
        s.fvars().clone(),
        s.expected_type_q().clone(),
    );
    with_lctx(m, lctx, insts, move |m| {
        lean_obj::closure::Closure::cast_ref(&x)
            .call(m, vec![fvars.into_obj(), et.into_obj()])
            .map_err(Exception::from_obj)
    })
}
