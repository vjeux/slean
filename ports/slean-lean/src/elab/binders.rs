//! Port of Lean v4.36.0's `src/Lean/Elab/Binders.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): binder helpers and the arrow/`∀` elaborators. Binder elaboration itself (CPS over local
//! declarations), the `fun`/`let` elaborators and the quotation-built macros stay compiled for now.

use crate::elab::options::name_of;
use crate::elab::port_util::text;
use crate::elab::term::term_elab_m::{elab_type, register_custom_error_if_mvar};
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
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i))
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

fn kind_is(stx: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
}

/// `throwErrorAt ref msg` in `TermElabM`.
fn throw_at<T>(m: &mut TermM<'_>, r: &Syntax, msg: MessageData) -> TermResult<T> {
    crate::elab::term::term_elab_m::with_ref(m, r, |m| {
        crate::elab::term::term_elab_m::throw_error_spec(m, msg)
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
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.expandBinderType", boxed)]
pub fn expand_binder_type(r: &Syntax, stx: &Syntax) -> Syntax {
    if slean_init::core_data::init::prelude::syntax_get_num_args(stx) == Nat::from_u64(0) {
        slean_init::core_data::init::meta::defs::mk_hole(r, false)
            .raw()
            .clone()
    } else {
        arg(stx, 1)
    }
}

/// `getBinderIds ids`: the binder identifiers (identifiers or `_`).
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.getBinderIds", boxed)]
pub fn get_binder_ids(m: &mut TermM<'_>, ids: &Syntax) -> TermResult<LArray<Syntax>> {
    let args = slean_init::core_data::init::prelude::syntax_get_args(ids);
    let mut out = Vec::new();
    for id in args.iter() {
        let k = slean_init::core_data::init::prelude::syntax_get_kind(id.clone());
        if name_beq(&k, IDENT_KIND.get()) || name_beq(&k, TERM_HOLE.get()) {
            out.push(id.clone());
        } else {
            return throw_at(m, id, text("identifier or `_` expected"));
        }
    }
    Ok(LArray::from_vec(out))
}

/// `addLocalVarInfo stx fvar`: the binder's term info.
#[lean_obj::lean_export("Lean.Elab.Term.addLocalVarInfo", boxed)]
pub fn add_local_var_info(m: &mut TermM<'_>, stx: Syntax, fvar: Expr) -> TermResult<()> {
    crate::elab::term::term_elab_m::add_term_info_prime(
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Binders.0.Lean.Elab.Term.ensureAtomicBinderName",
    boxed
)]
pub fn ensure_atomic_binder_name(m: &mut TermM<'_>, binder_view: &BinderView) -> TermResult<()> {
    let id = binder_view.id();
    let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &slean_init::core_data::init::prelude::syntax_get_id(id),
    );
    if !crate::data::data::name::is_atomic(&n) {
        let msg = MessageData::compose(
            MessageData::compose(
                text("invalid binder name `"),
                crate::data::vocab::message::message_of_name(n),
            ),
            text("`, it must be atomic"),
        );
        return throw_at(m, id, msg);
    }
    Ok(())
}

/// `registerFailedToInferBinderTypeInfo type view`: the error infos for an unsolved binder type
/// and its universe levels.
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.registerFailedToInferBinderTypeInfo", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn register_failed_to_infer_binder_type_info(
    m: &mut TermM<'_>,
    r#type: Expr,
    view: BinderView,
) -> TermResult<()> {
    let id = slean_init::core_data::init::prelude::syntax_get_id(view.id());
    let lctx = m.inner().ctx().lctx().clone();
    register_binder_type_infos(m, r#type, &id, view.r#ref().clone(), lctx)
}

/// `registerFailedToInferBinderTypeInfo` for the binder `id` at `ref` in the local context
/// `lctx` (the native elaborator's binders register theirs on commit, spec 027 FR28).
pub(crate) fn register_binder_type_infos(
    m: &mut TermM<'_>,
    r#type: Expr,
    id: &Name,
    r#ref: Syntax,
    lctx: lean_types::lean::local_context::LocalContext,
) -> TermResult<()> {
    use lean_types::lean::elab::term::term_elab_m::{
        LevelMVarErrorInfo, LevelMVarErrorInfoApi as _,
    };
    let msg = if slean_init::core_data::init::prelude::name_has_macro_scopes(id) {
        text("binder type")
    } else {
        MessageData::compose(
            MessageData::compose(
                text("type of binder `"),
                crate::data::vocab::message::message_of_name(id.clone()),
            ),
            text("`"),
        )
    };
    let failed = crate::data::vocab::message::tag_with_error_name(
        MessageData::compose(text("Failed to infer "), msg.clone()),
        INFER_BINDER_TYPE_FAILED.get().clone(),
    );
    register_custom_error_if_mvar(m, &r#type, r#ref.clone(), failed)?;
    let levels = MessageData::compose(text("Failed to infer universe levels in "), msg);
    let info = LevelMVarErrorInfo::mk(lctx, r#type, r#ref, LOption::some(levels));
    crate::elab::term::term_elab_m::register_level_mvar_error_info(m, info)
}

/// `elabLetDeclAux`'s error contexts for the declaration type `type` at `type_stx`
/// (`registerCustomErrorIfMVar`, `registerLevelMVarErrorExprInfo`), in the local context `lctx`.
pub(crate) fn register_let_type_infos(
    m: &mut TermM<'_>,
    r#type: Expr,
    type_stx: Syntax,
    nondep: bool,
    lctx: lean_types::lean::local_context::LocalContext,
) -> TermResult<()> {
    use lean_types::lean::elab::term::term_elab_m::{
        LevelMVarErrorInfo, LevelMVarErrorInfoApi as _,
    };
    let let_msg = if nondep { "have" } else { "let" };
    let failed = text(&format!("failed to infer `{let_msg}` declaration type"));
    register_custom_error_if_mvar(m, &r#type, type_stx.clone(), failed)?;
    let levels = text(&format!(
        "failed to infer universe levels in `{let_msg}` declaration type"
    ));
    let info = LevelMVarErrorInfo::mk(lctx, r#type, type_stx, LOption::some(levels));
    crate::elab::term::term_elab_m::register_level_mvar_error_info(m, info)
}

/// `elabArrow`: `α → β`, both sides elaborated independently.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.arrow",
    decl = "Lean.Elab.Term.elabArrow",
    lean_src = "Lean/Elab/Binders.lean:285",
    range = "285:27-292:50",
    selection = "285:31-285:40"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabArrow", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_arrow(
    m: &mut TermM<'_>,
    stx: Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    if !kind_is(&stx, TERM_ARROW.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let dom = elab_type(m, arg(&stx, 0))?;
    let rng = elab_type(m, arg(&stx, 2))?;
    let n = slean_init::core_data::init::prelude::add_macro_scope(
        name_of(&["_internal"]),
        name_of(&["a"]),
        Nat::from_u64(0),
    );
    Ok(crate::data::vocab::expr::mk_forall(
        n,
        lean_types::lean::expr::BinderInfo::Default,
        dom,
        rng,
    ))
}

/// The continuation `fun xs => do mkForallFVars xs (← elabType term)` for `elabBinders`.
fn forall_over(term: Syntax) -> Closure {
    Closure::from_monadic_fn_local::<TermFamily>(1, move |m, args| {
        let xs = LArray::<Expr>::cast_ref(&args[0]).clone();
        (|| -> TermResult<Obj> {
            let e = elab_type(m, term.clone())?;
            let r = crate::meta::binding::exports::mk_forall_fvars(
                m.inner_mut(),
                &xs,
                e,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )?;
            Ok(r.into_obj())
        })()
        .map_err(|e| e.into_obj())
    })
}

/// `elabForall`: `∀ binders, term`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.forall",
    decl = "Lean.Elab.Term.elabForall",
    lean_src = "Lean/Elab/Binders.lean:270",
    range = "270:30-276:31",
    selection = "270:34-270:44"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabForall", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_forall(
    m: &mut TermM<'_>,
    stx: Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    if !kind_is(&stx, TERM_FORALL.get())
        || !slean_init::core_data::init::prelude::syntax_matches_null(
            arg(&stx, 2),
            &Nat::from_u64(0),
        )
    {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let binders = slean_init::core_data::init::prelude::syntax_get_args(&arg(&stx, 1));
    let term = arg(&stx, 4);
    ::lean_obj::retype_result(crate::elab::binders::elab_binders(
        m,
        binders,
        forall_over(term).into_obj(),
    ))
}

/// The dependent arrow. `(x : α) → β` is equivalent to `∀ x : α, β`, but we usually
/// reserve the latter for propositions. Also written as `Π x : α, β` (the "Pi-type")
/// in the literature.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.depArrow",
    decl = "Lean.Elab.Term.elabDepArrow",
    lean_src = "Lean/Elab/Binders.lean:298",
    doc,
    range = "298:30-303:38",
    selection = "298:34-298:46"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabDepArrow", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_dep_arrow(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermResult<Expr> {
    let binder = arg(stx, 0);
    let term = arg(stx, 2);
    ::lean_obj::retype_result(crate::elab::binders::elab_binders(
        m,
        LArray::from_vec(vec![binder]),
        forall_over(term).into_obj(),
    ))
}

/// `LetConfig.setFrom config key val`: the option `key` names set to `val`.
#[lean_obj::lean_export("Lean.Elab.Term.LetConfig.setFrom", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Term.mkLetIdDeclView", boxed)]
pub fn mk_let_id_decl_view(let_id_decl: &Syntax) -> LetIdDeclView {
    let let_id = arg(let_id_decl, 0);
    let first = arg(&let_id, 0);
    let id = if kind_is(
        &first,
        slean_init::lean_globals::init::prelude::HYGIENE_INFO_KIND.get(),
    ) {
        slean_init::core_data::init::meta::defs::hygiene_info_mk_ident(
            &TSyntax::mk(first),
            THIS.get().clone(),
            true,
        )
        .raw()
        .clone()
    } else {
        first
    };
    let binders = slean_init::core_data::init::prelude::syntax_get_args(&arg(let_id_decl, 1));
    let opt_type = arg(let_id_decl, 2);
    let r#type = crate::elab::binders_util::expand_opt_type(&id, &opt_type);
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
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.expandBinderIdent", boxed)]
pub fn expand_binder_ident(m: &mut TermM<'_>, stx: Syntax) -> TermResult<Syntax> {
    if kind_is(&stx, TERM_HOLE.get()) {
        crate::elab::binders::mk_fresh_ident_typed(m, &stx, true)
    } else {
        Ok(stx)
    }
}

/// `expandOptIdent stx`: the instance binder's name, or a fresh `inst`.
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.expandOptIdent", boxed, red_arg(x0 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn expand_opt_ident(m: &mut TermM<'_>, stx: &Syntax) -> TermResult<Syntax> {
    use lean_types::lean::core_m::StateApi as _;
    if !slean_init::core_data::init::meta::defs::syntax_is_none(stx) {
        return Ok(arg(stx, 0));
    }
    // `withFreshMacroScope <| MonadQuotation.addMacroScope `inst`.
    let core = m.inner_mut().inner_mut();
    let fresh = core.with_state(|s| s.next_macro_scope().clone());
    let next = fresh.add(&Nat::from_u64(1));
    core.state().update(|s| s.with_next_macro_scope(next));
    // `getMainModule` is the core context's `quotContext` (not the environment's main module).
    let main_module = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        core.ctx().to_cold().quot_context().clone()
    };
    let id = slean_init::core_data::init::prelude::add_macro_scope(
        main_module,
        INST.get().clone(),
        fresh,
    );
    Ok(
        slean_init::core_data::init::meta::defs::mk_ident_from(stx, id, false)
            .raw()
            .clone(),
    )
}

/// `toBinderViews stx`: the binder views of an identifier, `_`, or an explicit, implicit, strict
/// implicit or instance binder.
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.toBinderViews", boxed)]
pub fn to_binder_views(m: &mut TermM<'_>, stx: Syntax) -> TermResult<LArray<BinderView>> {
    use lean_types::lean::expr::BinderInfo;
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let hole = slean_init::core_data::init::meta::defs::mk_hole(&stx, false)
        .raw()
        .clone();
    if slean_init::core_data::init::prelude::syntax_is_ident(&stx) || name_beq(&k, TERM_HOLE.get())
    {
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
                crate::elab::binders::expand_binder_modifier(m, t, &opt_modifier)?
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
        Err(crate::elab::exception::unsupported_syntax_exception())
    }
}

/// `checkLocalInstanceParameters type`: each parameter of a local instance's type is an instance
/// or has forward dependencies.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Binders.0.Lean.Elab.Term.checkLocalInstanceParameters",
    boxed
)]
pub fn check_local_instance_parameters(m: &mut TermM<'_>, r#type: Expr) -> TermResult<()> {
    use lean_types::lean::expr::{BinderInfo, ExprView};
    let w = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), r#type)?;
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
        && !slean_leanobj::loose_bvars::has_loose_bvar_at(body, &Nat::from_u64(0))
    {
        let msg = MessageData::compose(
            MessageData::compose(
                text("invalid parametric local instance, parameter with type"),
                crate::data::vocab::message_format::indent_expr_port(binder_type.clone()),
            ),
            text(
                "\ndoes not have forward dependencies, type class resolution cannot use this kind of local instance because it will not be able to infer a value for this parameter.",
            ),
        );
        return crate::elab::term::term_elab_m::throw_error_spec(m, msg)
            .map(|_| unreachable!("throwError returns no value"));
    }
    let b = body.clone();
    let k = Closure::from_monadic_fn_local::<TermFamily>(1, move |m, args| {
        let x = Expr::cast_ref(&args[0]);
        let t = slean_leanobj::instantiate::instantiate1(&b, x);
        check_local_instance_parameters(m, t)
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
    });
    crate::elab::binders::with_local_decl_spec(
        m,
        ::lean_obj::retype(binder_name.clone()),
        binder_info as u8,
        ::lean_obj::retype(binder_type.clone()),
        k.into_obj(),
        0,
    )?;
    Ok(())
}

/// `elabBinderViews.loop binderViews k i fvars`: binder `i` on elaborated and added to the local
/// context, then the rest, then `k`.
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.elabBinderViews.loop", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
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
        let opts = crate::env::core_m_ops::checked_options(core.ctx());
        let decl = crate::lean_globals::lean::elab::binders::CHECK_BINDER_ANNOTATIONS.get();
        use lean_types::lean::data::options::OptionApi as _;
        if crate::elab::options::get_bool_option(&opts, decl.name(), decl.def_value().get()) {
            if crate::meta::basic_misc::exports::is_class_q(m.inner_mut(), r#type.clone())?
                .get()
                .is_none()
            {
                let msg = MessageData::compose(
                    MessageData::compose(
                        text("invalid binder annotation, type is not a class instance"),
                        crate::data::vocab::message_format::indent_expr_port(r#type.clone()),
                    ),
                    crate::data::vocab::message::message_note(text(
                        "Use the command `set_option checkBinderAnnotations false` to disable the check",
                    )),
                );
                return throw_at(m, binder_view.r#type(), msg);
            }
            let t = r#type.clone();
            crate::elab::term::term_elab_m::with_ref(m, binder_view.r#type(), move |m| {
                check_local_instance_parameters(m, t)
            })?;
        }
    }
    let id = slean_init::core_data::init::prelude::syntax_get_id(binder_view.id());
    let kind = crate::core::rt::compat::local_decl_kind_of_binder_name(&id);
    let (bv, views2, k2, i2, fvars2) = (binder_view.clone(), binder_views, k, i, fvars);
    let cont = Closure::from_monadic_fn_local::<TermFamily>(1, move |m, args| {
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
    crate::elab::binders::with_local_decl_spec(
        m,
        ::lean_obj::retype(id),
        binder_view.bi() as u8,
        ::lean_obj::retype(r#type),
        cont.into_obj(),
        kind,
    )
}

/// `elabBinderViews binderViews fvars k`.
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.elabBinderViews", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn elab_binder_views(
    m: &mut TermM<'_>,
    binder_views: LArray<BinderView>,
    fvars: LArray<lean_types::Prod<Syntax, Expr>>,
    k: Obj,
) -> TermResult<Obj> {
    elab_binder_views_loop(m, binder_views, k, Nat::from_u64(0), fvars)
}

/// `elabBindersAux.loop binders k i fvars`: binder syntax `i` on, then `k`.
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.elabBindersAux.loop", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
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
    let rest = Closure::from_monadic_fn_local::<TermFamily>(1, move |m, args| {
        let fvars = LArray::<lean_types::Prod<Syntax, Expr>>::cast_ref(&args[0]).clone();
        elab_binders_aux_loop(m, binders2.clone(), k2.clone(), &i2, fvars).map_err(|e| e.into_obj())
    });
    elab_binder_views(m, binder_views, fvars, rest.into_obj())
}

/// `elabBindersAux binders k`.
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.elabBindersAux", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn elab_binders_aux(m: &mut TermM<'_>, binders: LArray<Syntax>, k: Obj) -> TermResult<Obj> {
    elab_binders_aux_loop(m, binders, k, &Nat::from_u64(0), LArray::new())
}

/// `elabBindersEx binders k`: the binders elaborated into the local context for `k` (with their
/// syntax), then the postponed universe constraints tried (`universeConstraintsCheckpoint`).
#[lean_obj::lean_export("Lean.Elab.Term.elabBindersEx", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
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
    crate::meta::meta_basic::exports::process_postponed(m.inner_mut(), true, true)?;
    Ok(a)
}

/// `elabBinders binders k`: as `elabBindersEx`, `k` getting the free variables only.
#[lean_obj::lean_export("Lean.Elab.Term.elabBinders", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn elab_binders(m: &mut TermM<'_>, binders: LArray<Syntax>, k: Obj) -> TermResult<Obj> {
    let k2 = Closure::from_monadic_fn_local::<TermFamily>(1, move |m, args| {
        use lean_types::ProdApi;
        let fvars = LArray::<lean_types::Prod<Syntax, Expr>>::cast_ref(&args[0]);
        let xs: LArray<Expr> = LArray::from_vec(fvars.iter().map(|p| p.snd().clone()).collect());
        lean_obj::closure::Closure::cast_ref(&k).call(m, vec![xs.into_obj()])
    });
    elab_binders_ex(m, binders, k2.into_obj())
}

/// `elabBinder binder x`: `elabBinders #[binder]`, `x` getting the one free variable.
#[lean_obj::lean_export("Lean.Elab.Term.elabBinder", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn elab_binder(m: &mut TermM<'_>, binder: Syntax, x: Obj) -> TermResult<Obj> {
    let k = Closure::from_monadic_fn_local::<TermFamily>(1, move |m, args| {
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
    crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, x)
}

/// `FunBinders.propagateExpectedType fvar fvarType s`: the expected type moved past the binder
/// (its domain unified with the binder's type) when it is a function type.
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.FunBinders.propagateExpectedType", boxed, red_arg(x0 borrowed, x1, x2, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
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
    let expected_type =
        crate::meta::meta_basic::exports::whnf_forall(m.inner_mut(), expected_type)?;
    match expected_type.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let d = crate::data::vocab::expr2::cleanup_annotations(binder_type.clone());
            crate::meta::meta_basic::exports::is_expr_def_eq(m.inner_mut(), fvar_type, d)?;
            let b = slean_leanobj::instantiate::instantiate1(body, fvar);
            Ok(s.with_expected_type_q(LOption::some(b)))
        }
        _ => Ok(s.with_expected_type_q(LOption::none())),
    }
}

/// `FunBinders.elabFunBinderViews binderViews i s`: binder views `i` on elaborated into `s`'s
/// local context (each step inside the previous one's `withRef`/`withLCtx`, as Lean nests them).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Binders.0.Lean.Elab.Term.FunBinders.elabFunBinderViews",
    boxed
)]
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
    crate::elab::term::term_elab_m::with_ref(m, &type_ref, move |m| {
        with_lctx(m, lctx0, insts0, move |m| {
            let r#type = elab_type(m, binder_view.r#type().clone())?;
            register_failed_to_infer_binder_type_info(m, r#type.clone(), binder_view.clone())?;
            let fvar_id = crate::elab::binders::mk_fresh_fvar_id_typed(m)?;
            let fvar = crate::data::vocab::expr::mk_fvar(fvar_id.clone());
            let s = s.update_fvars(|fvars| fvars.push(fvar.clone()));
            let id = slean_init::core_data::init::prelude::syntax_get_id(binder_view.id());
            let kind = crate::core::rt::compat::local_decl_kind_of_binder_name(&id);
            let lctx = crate::data::vocab::local_context::mk_local_decl(
                s.lctx().clone(),
                ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(fvar_id.clone())),
                id,
                r#type.clone(),
                lean_types::lean::expr::BinderInfo::from_repr(binder_view.bi() as u8),
                lean_types::lean::local_context::LocalDeclKind::from_repr(kind),
            );
            crate::elab::term::term_elab_m::add_term_info_prime(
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
            let s = crate::elab::term::term_elab_m::with_ref(m, binder_view.id(), |m| {
                fun_binders_propagate_expected_type(m, &fvar, ty2, s)
            })?;
            let s = s.with_lctx(lctx);
            let class_q = crate::meta::basic_misc::exports::is_class_q(m.inner_mut(), r#type)?;
            let next = i.add(&Nat::from_u64(1));
            match class_q.get() {
                Some(class_name) if kind == 0 => {
                    let s = s.update_local_insts(|insts| {
                        insts.push(LocalInstance::mk(
                            class_name.clone(),
                            crate::data::vocab::expr::mk_fvar(::lean_obj::Value::from_obj(
                                ::lean_obj::Value::into_obj(fvar_id),
                            )),
                        ))
                    });
                    fun_binders_elab_fun_binder_views(m, binder_views, next, s)
                }
                _ => fun_binders_elab_fun_binder_views(m, binder_views, next, s),
            }
        })
    })
}

/// `FunBinders.elabFunBindersAux binders i s`: binder syntax `i` on elaborated into `s`.
#[lean_obj::lean_export("Lean.Elab.Term.FunBinders.elabFunBindersAux", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Term.elabFunBinders", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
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

static ELAB_LET_DECL: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "let", "decl"]));

/// `withLCtx' lctx x` in `TermElabM`: `x` with the local context replaced (local instances kept).
fn with_lctx_prime<T>(
    m: &mut TermM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let ctx = MetaContextApi::with_lctx(m.inner().ctx().clone(), lctx);
    crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, x)
}

fn fvar_id_of_expr(e: &Expr) -> lean_types::lean::expr::FVarId {
    match e.view() {
        lean_types::lean::expr::ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => panic!("fvarId!: not a free variable"),
    }
}

/// `elabLetDeclAux id binders typeStx valStx body expectedType? config`: `let`/`have` with its
/// binders, type and value (in the order `config` asks for), then the body in its scope.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.Term.elabLetDeclAux", boxed)]
pub fn elab_let_decl_aux(
    m: &mut TermM<'_>,
    id: Syntax,
    binders: LArray<Syntax>,
    type_stx: Syntax,
    val_stx: Syntax,
    body: Syntax,
    expected_type_q: LOption<Expr>,
    config: LetConfig,
) -> TermResult<Expr> {
    use lean_types::ProdApi;
    if config.generalize() {
        if config.postpone_value() {
            return crate::elab::term::term_elab_m::throw_error_spec(
                m,
                text("`+postponeValue` and `+generalize` are incompatible"),
            )
            .map(|_| unreachable!("throwError returns no value"));
        }
        crate::elab::term::term_elab_m::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    }
    let (nondep, postpone_value) = (config.nondep(), config.postpone_value());
    let (type_stx2, val_stx2) = (type_stx.clone(), val_stx.clone());
    let k = Closure::from_monadic_fn_local::<TermFamily>(1, move |m, args| {
        let xs = LArray::<lean_types::Prod<Syntax, Expr>>::cast_ref(&args[0]).clone();
        let (type_stx, val_stx) = (type_stx2.clone(), val_stx2.clone());
        (|| -> TermResult<Obj> {
            let binders: LArray<Syntax> =
                LArray::from_vec(xs.iter().map(|p| p.fst().clone()).collect());
            let fvars: LArray<Expr> =
                LArray::from_vec(xs.iter().map(|p| p.snd().clone()).collect());
            let ts = type_stx.clone();
            let r#type = crate::elab::synthetic_m_vars::with_synthesize(
                m,
                move |m| elab_type(m, ts),
                lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::Partial as u8,
            )?;
            let lctx = m.inner().ctx().lctx().clone();
            register_let_type_infos(m, r#type.clone(), type_stx.clone(), nondep, lctx)?;
            let (r#type, val) = if postpone_value {
                let t = crate::meta::binding::exports::mk_forall_fvars(
                    m.inner_mut(),
                    &fvars,
                    r#type,
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )?;
                let v = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
                    m.inner_mut(),
                    LOption::some(t.clone()),
                    lean_types::lean::metavar_context::MetavarKind::Natural,
                    Name::anonymous(),
                )?;
                (t, v)
            } else {
                let mut lctx = m.inner().ctx().lctx().clone();
                for fvar in fvars.iter() {
                    let f = Closure::from_fn(1, |args| {
                        let decl =
                            lean_types::lean::local_context::LocalDecl::cast_ref(&args[0]).clone();
                        let t = crate::data::vocab::expr2::cleanup_annotations(
                            crate::data::vocab::local_context::ty(&decl),
                        );
                        crate::data::vocab::local_context::set_type(decl, t).into_obj()
                    });
                    lctx = crate::data::vocab::local_context::odb_entries::modify_local_decl(
                        lctx,
                        fvar_id_of_expr(fvar),
                        f.into_obj(),
                    );
                }
                let (t2, fv2, vs) = (r#type.clone(), fvars.clone(), val_stx.clone());
                let val = with_lctx_prime(m, lctx, move |m| {
                    let val = crate::elab::term::term_elab_m::elab_term_ensuring_type(
                        m,
                        vs,
                        LOption::some(t2),
                        true,
                        true,
                        LOption::none(),
                    )?;
                    crate::meta::binding::exports::mk_lambda_fvars(
                        m.inner_mut(),
                        &fv2,
                        val,
                        false,
                        false,
                        false,
                        true,
                        lean_types::lean::expr::BinderInfo::from_repr(1),
                    )
                })?;
                let t = crate::meta::binding::exports::mk_forall_fvars(
                    m.inner_mut(),
                    &fvars,
                    r#type,
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )?;
                (t, val)
            };
            Ok(lean_types::Prod::new(r#type, lean_types::Prod::new(val, binders)).into_obj())
        })()
        .map_err(|e| e.into_obj())
    });
    let r = elab_binders_ex(m, binders, k.into_obj())?;
    let r = lean_types::Prod::<Expr, lean_types::Prod<Expr, LArray<Syntax>>>::from_obj(r);
    let (r#type, val, binders) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    let id_name = slean_init::core_data::init::prelude::syntax_get_id(&id);
    let kind = crate::core::rt::compat::local_decl_kind_of_binder_name(&id_name);
    let (n1, t1, v1) = (id_name.clone(), r#type.clone(), val.clone());
    crate::core::rt::trace::trace(m, ELAB_LET_DECL.get(), move || {
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        crate::data::vocab::message::message_of_name(n1),
                        text(" : "),
                    ),
                    crate::data::vocab::message_format::of_expr_port(t1),
                ),
                text(" := "),
            ),
            crate::data::vocab::message_format::of_expr_port(v1),
        )
    })?;
    let (id2, val2, config2, body2, et2) = (
        id.clone(),
        val.clone(),
        config.clone(),
        body.clone(),
        expected_type_q.clone(),
    );
    let cont = Closure::from_monadic_fn_local::<TermFamily>(1, move |m, args| {
        let x = Expr::cast_ref(&args[0]).clone();
        let_decl_body(m, &id2, &val2, &config2, &body2, &et2, x)
            .map(|e| e.into_obj())
            .map_err(|e| e.into_obj())
    });
    let result = Expr::from_obj(crate::elab::binders::with_let_decl_typed(
        m,
        id_name,
        r#type.clone(),
        val.clone(),
        cont.into_obj(),
        nondep,
        kind,
    )?);
    if postpone_value {
        let (binders2, val_stx3, val3) = (binders.clone(), val_stx.clone(), val.clone());
        let k = move |m: &mut TermM<'_>, xs: LArray<Expr>, ty: Expr| -> TermResult<()> {
            {
                for (b, x) in binders2.iter().zip(xs.iter()) {
                    add_local_var_info(m, b.clone(), x.clone())?;
                }
                let v = crate::elab::term::term_elab_m::elab_term_ensuring_type(
                    m,
                    val_stx3.clone(),
                    LOption::some(ty),
                    true,
                    true,
                    LOption::none(),
                )?;
                let v = crate::meta::binding::exports::mk_lambda_fvars(
                    m.inner_mut(),
                    &xs,
                    v,
                    false,
                    false,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )?;
                if !crate::meta::meta_basic::exports::is_expr_def_eq(
                    m.inner_mut(),
                    val3.clone(),
                    v,
                )? {
                    return crate::elab::term::term_elab_m::throw_error_spec(
                        m,
                        text("unexpected error when elaborating 'let'"),
                    )
                    .map(|_| ());
                }
                Ok(())
            }
        };
        // `forallBoundedTelescope type binders.size k (cleanupAnnotations := true)`.
        term_forall_bounded_telescope(m, r#type, Some(binders.len()), true, false, k)?;
    }
    Ok(result)
}

/// `elabLetDeclAux`'s `elabBody`: the body, its expected type generalized over the value with
/// `+generalize`.
fn let_elab_body(
    m: &mut TermM<'_>,
    val: &Expr,
    config: &LetConfig,
    body: &Syntax,
    expected_type_q: &LOption<Expr>,
    x: &Expr,
) -> TermResult<Expr> {
    let mut expected_type_q = expected_type_q.clone();
    if config.generalize() {
        let no_type =
            || text("failed to elaborate with `+generalize`, expected type is not available");
        let Some(expected_type) = expected_type_q.get().cloned() else {
            return crate::elab::term::term_elab_m::throw_error_spec(m, no_type())
                .map(|_| unreachable!("throwError returns no value"));
        };
        let expected_type =
            crate::elab::term::term_elab_m::instantiate_mvars_spec(m, expected_type)?;
        if matches!(
            crate::data::vocab::expr::get_app_fn(&expected_type).view(),
            lean_types::lean::expr::ExprView::Mvar { .. }
        ) {
            return crate::elab::term::term_elab_m::throw_error_spec(m, no_type())
                .map(|_| unreachable!("throwError returns no value"));
        }
        let v = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, val.clone())?;
        use lean_types::init::meta_types::{Occurrences, OccurrencesApi};
        let motive_body = crate::meta::kabstract::exports::kabstract(
            m.inner_mut(),
            expected_type,
            v,
            Occurrences::all(),
        )?;
        let motive = slean_leanobj::instantiate::instantiate1(&motive_body, x);
        if config.nondep()
            && !crate::meta::check::exports::is_type_correct(m.inner_mut(), motive.clone())?
        {
            let msg = MessageData::compose(
                text(
                    "failed to elaborate with `+generalize`, generalized expected type is not type correct:",
                ),
                crate::data::vocab::message::indent_d(
                    crate::data::vocab::message_format::of_expr_port(motive),
                ),
            );
            return crate::elab::term::term_elab_m::throw_error_spec(m, msg)
                .map(|_| unreachable!("throwError returns no value"));
        }
        expected_type_q = LOption::some(motive);
    }
    let e = crate::elab::term::term_elab_m::elab_term_ensuring_type(
        m,
        body.clone(),
        expected_type_q,
        true,
        true,
        LOption::none(),
    )?;
    ::lean_obj::retype_result(crate::elab::term::term_elab_m::instantiate_mvars_spec(m, e))
}

/// The body of `elabLetDeclAux`'s `withLetDecl`: the body elaborated (with the `eq?` hypothesis
/// when asked), then the `let`/`have` built, or the value inlined with `+zeta`.
fn let_decl_body(
    m: &mut TermM<'_>,
    id: &Syntax,
    val: &Expr,
    config: &LetConfig,
    body: &Syntax,
    expected_type_q: &LOption<Expr>,
    x: Expr,
) -> TermResult<Expr> {
    add_local_var_info(m, id.clone(), x.clone())?;
    let Some(h) = config.eq_q().get().cloned() else {
        let body = let_elab_body(m, val, config, body, expected_type_q, &x)?;
        return if config.zeta() {
            let a = crate::meta::binding::exports::abstract_m(
                m.inner_mut(),
                body,
                &LArray::from_vec(vec![x]),
            )?;
            Ok(slean_leanobj::instantiate::instantiate1(&a, val))
        } else {
            crate::meta::binding::exports::mk_let_fvars(
                m.inner_mut(),
                &LArray::from_vec(vec![x]),
                body,
                config.used_only(),
                false,
                lean_types::lean::expr::BinderInfo::from_repr(1),
            )
        };
    };
    let h_ty = crate::meta::app_builder::exports::mk_eq(m.inner_mut(), x.clone(), val.clone())?;
    let refl = crate::meta::app_builder::exports::mk_eq_refl(m.inner_mut(), x.clone())?;
    let h_name = slean_init::core_data::init::meta::defs::tsyntax_get_id(&h);
    let (val2, config2, body2, et2) = (
        val.clone(),
        config.clone(),
        body.clone(),
        expected_type_q.clone(),
    );
    let cont = Closure::from_monadic_fn_local::<TermFamily>(1, move |m, args| {
        let h_fvar = Expr::cast_ref(&args[0]).clone();
        (|| -> TermResult<Obj> {
            add_local_var_info(m, h.raw().clone(), h_fvar.clone())?;
            let body = let_elab_body(m, &val2, &config2, &body2, &et2, &x)?;
            let xs = LArray::from_vec(vec![x.clone(), h_fvar]);
            let r = if config2.zeta() {
                let a = crate::meta::binding::exports::abstract_m(m.inner_mut(), body, &xs)?;
                let refl_val =
                    crate::meta::app_builder::exports::mk_eq_refl(m.inner_mut(), val2.clone())?;
                slean_leanobj::instantiate::instantiate_rev(
                    &a,
                    &LArray::from_vec(vec![val2.clone(), refl_val]),
                )
            } else if config2.nondep() {
                let f = crate::meta::binding::exports::mk_lambda_fvars(
                    m.inner_mut(),
                    &xs,
                    body,
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )?;
                let refl_val =
                    crate::meta::app_builder::exports::mk_eq_refl(m.inner_mut(), val2.clone())?;
                Expr::app(Expr::app(f, val2.clone()), refl_val)
            } else {
                crate::meta::binding::exports::mk_let_fvars(
                    m.inner_mut(),
                    &xs,
                    body,
                    config2.used_only(),
                    false,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )?
            };
            Ok(r.into_obj())
        })()
        .map_err(|e| e.into_obj())
    });
    Ok(Expr::from_obj(crate::elab::binders::with_let_decl_typed(
        m,
        h_name,
        h_ty,
        refl,
        cont.into_obj(),
        true,
        0,
    )?))
}

/// `elabLetDecl`: `let` (the default configuration).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.let",
    decl = "Lean.Elab.Term.elabLetDecl",
    lean_src = "Lean/Elab/Binders.lean:773",
    range = "773:27-774:129",
    selection = "773:31-773:42"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabLetDecl", boxed)]
pub fn elab_let_decl(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_types::lean::elab::binders::{LetConfig, LetConfigApi};
    let config = LetConfig::mk(false, false, false, false, false, LOption::none());
    crate::elab::binders::elab_let_decl_core(m, stx, expected_type_q, config)
}

/// `elabHaveDecl`: `have`, a nondependent `let`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.have",
    decl = "Lean.Elab.Term.elabHaveDecl",
    lean_src = "Lean/Elab/Binders.lean:942"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabHaveDecl", boxed)]
pub fn elab_have_decl(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_types::lean::elab::binders::{LetConfig, LetConfigApi};
    let config = LetConfig::mk(true, false, false, false, false, LOption::none());
    crate::elab::binders::elab_let_decl_core(m, stx, expected_type_q, config)
}

/// `elabLetFunDecl`: the deprecated `let_fun`, a `have` (with a deprecation lint).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.let_fun",
    decl = "Lean.Elab.Term.elabLetFunDecl",
    lean_src = "Lean/Elab/Binders.lean:776",
    range = "776:31-777:130",
    selection = "776:35-776:49"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabLetFunDecl", boxed)]
pub fn elab_let_fun_decl(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_types::lean::elab::binders::{LetConfig, LetConfigApi};
    let kw =
        slean_init::core_data::init::prelude::syntax_get_arg(&stx, &lean_obj::Nat::from_u64(0));
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let msg = crate::data::vocab::message::message_of_format(Format::text(LString::new(
        "`let_fun` has been deprecated in favor of `have`",
    )));
    let opt = crate::lean_globals::lean::linter::deprecated::DEPRECATED
        .get()
        .clone();
    crate::elab::term::term_elab_m::with_ref(m, &stx.clone(), move |m| {
        crate::core::rt::log::log_lint_if(m, &opt, &kw, msg)
    })?;
    let config = LetConfig::mk(true, false, false, false, false, LOption::none());
    crate::elab::binders::elab_let_decl_core(m, stx, expected_type_q, config)
}

/// `elabLetDeclCore stx expectedType? config` with the configuration flags
/// `(nondep, usedOnly, zeta, postponeValue)`.
fn elab_let_decl_core_with(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
    flags: (bool, bool, bool, bool),
) -> TermResult<Expr> {
    use lean_types::lean::elab::binders::{LetConfig, LetConfigApi};
    let (nondep, used_only, zeta, postpone_value) = flags;
    let config = LetConfig::mk(
        nondep,
        used_only,
        zeta,
        postpone_value,
        false,
        LOption::none(),
    );
    crate::elab::binders::elab_let_decl_core(m, stx, expected_type_q, config)
}

/// `elabLetDelayedDecl`: `let_delayed`, whose value is elaborated after the body.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.let_delayed",
    decl = "Lean.Elab.Term.elabLetDelayedDecl",
    lean_src = "Lean/Elab/Binders.lean:779",
    range = "779:35-780:128",
    selection = "779:39-779:57"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabLetDelayedDecl", boxed)]
pub fn elab_let_delayed_decl(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    elab_let_decl_core_with(m, stx, expected_type_q, (false, false, false, true))
}

/// `elabLetTmpDecl`: `let_tmp`, kept only when used.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.let_tmp",
    decl = "Lean.Elab.Term.elabLetTmpDecl",
    lean_src = "Lean/Elab/Binders.lean:782",
    range = "782:31-783:128",
    selection = "782:35-782:49"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabLetTmpDecl", boxed)]
pub fn elab_let_tmp_decl(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    elab_let_decl_core_with(m, stx, expected_type_q, (false, true, false, false))
}

/// `elabLetIDecl`: `letI`, inlined into the body.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.letI",
    decl = "Lean.Elab.Term.elabLetIDecl",
    lean_src = "Lean/Elab/Binders.lean:957"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabLetIDecl", boxed)]
pub fn elab_let_i_decl(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    elab_let_decl_core_with(m, stx, expected_type_q, (false, false, true, false))
}

/// `elabHaveIDecl`: `haveI`, a nondependent `letI`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.haveI",
    decl = "Lean.Elab.Term.elabHaveIDecl",
    lean_src = "Lean/Elab/Binders.lean:960"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabHaveIDecl", boxed)]
pub fn elab_have_i_decl(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    elab_let_decl_core_with(m, stx, expected_type_q, (true, false, true, false))
}

/// `mkLetConfig letConfig initConfig`: the `let` configuration from its `+opt`, `-opt` and
/// `(eq := h)` items.
#[lean_obj::lean_export("Lean.Elab.Term.mkLetConfig", boxed)]
pub fn mk_let_config(
    m: &mut TermM<'_>,
    let_config: Syntax,
    init_config: lean_types::lean::elab::binders::LetConfig,
) -> TermResult<lean_types::lean::elab::binders::LetConfig> {
    use lean_types::lean::elab::binders::LetConfigApi;
    use slean_init::core_data::init::prelude::syntax_get_arg as get_arg;
    let kind = |s: &str| crate::elab::options::name_of(&["Lean", "Parser", "Term", s]);
    let n = |i: u64| Nat::from_u64(i);
    let mut config = init_config;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        let_config.clone(),
        &kind("letConfig"),
    ) {
        return Ok(config);
    }
    for item in
        slean_init::core_data::init::prelude::syntax_get_args(&get_arg(&let_config, &n(0))).iter()
    {
        let pos = slean_init::core_data::init::prelude::syntax_is_of_kind(
            item.clone(),
            &kind("letPosOpt"),
        );
        if pos
            || slean_init::core_data::init::prelude::syntax_is_of_kind(
                item.clone(),
                &kind("letNegOpt"),
            )
        {
            let opt = slean_init::core_data::init::prelude::syntax_get_arg(item, &n(1));
            if slean_init::core_data::init::prelude::syntax_is_of_kind(
                opt.clone(),
                &kind("letOpts"),
            ) {
                config = crate::elab::binders::let_config_set_from(
                    config,
                    slean_init::core_data::init::prelude::syntax_get_arg(&opt, &n(0)),
                    pos,
                );
            }
        } else if slean_init::core_data::init::prelude::syntax_is_of_kind(
            item.clone(),
            &kind("letOptEq"),
        ) {
            let b = slean_init::core_data::init::prelude::syntax_get_arg(item, &n(3));
            let id = if slean_init::core_data::init::prelude::syntax_is_of_kind(
                b.clone(),
                &crate::elab::options::name_of(&["ident"]),
            ) {
                lean_types::init::prelude::TSyntax::from_obj(b.into_obj())
            } else {
                let h = crate::meta::meta_tactic::intro::exports::mk_fresh_binder_name_for_tactic(
                    m.inner_mut(),
                    crate::elab::options::name_of(&["h"]),
                )?;
                slean_init::core_data::init::meta::defs::mk_ident_from(&b, h, true)
            };
            config = config.with_eq_q(LOption::some(id));
        }
    }
    Ok(config)
}

/// `checkMatchAltPatternCounts matchAlts numDiscrs expectedType` (private in Lean): errors for
/// match alternatives with more patterns than the expected type has arrows, or with inconsistent
/// pattern counts.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Binders.0.Lean.Elab.Term.checkMatchAltPatternCounts",
    boxed
)]
pub fn check_match_alt_pattern_counts(
    m: &mut lean_types::monad::MetaM<'_>,
    match_alts: &lean_types::init::prelude::Syntax,
    num_discrs: lean_obj::Nat,
    expected_type: lean_types::lean::expr::Expr,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::match_alt_view::MatchAltViewApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let text = |s: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
    };
    let sep_pats = |pats: &lean_obj::LArray<lean_types::init::prelude::Syntax>| {
        crate::data::vocab::message::message_join_sep(
            lean_types::List::from_vec(
                pats.iter()
                    .map(|p| crate::data::vocab::message_format::of_syntax(p.clone()))
                    .collect(),
            ),
            text(", "),
        )
    };
    let num_patterns = |n: u64| {
        text(&format!(
            "{n} {}",
            if n == 1 { "pattern" } else { "patterns" }
        ))
    };
    let nat = |n: u64| text(&n.to_string());
    let cat = |parts: Vec<MessageData>| {
        parts
            .into_iter()
            .reduce(MessageData::compose)
            .expect("nonempty")
    };
    // `forallTelescopeReducing expectedType fun xs e => …` (no `whnf` of the type, no annotation
    // cleanup).
    let max_discrs_q: lean_types::Option<lean_obj::Nat> = {
        use crate::meta::basic::MetaOps as _;
        m.forall_telescope_reducing(expected_type.clone(), false, false, |_m, xs, e| {
            Ok(
                if crate::data::vocab::expr::is_mvar(&crate::data::vocab::expr::get_app_fn(&e)) {
                    lean_types::Option::none()
                } else {
                    lean_types::Option::some(lean_obj::Nat::from_u64(xs.len() as u64))
                },
            )
        })?
    };
    let kinds = lean_types::List::from_vec(vec![crate::elab::options::name_of(&["term"])]);
    let alts = slean_init::core_data::init::prelude::syntax_get_args(
        &slean_init::core_data::init::prelude::syntax_get_arg(
            match_alts,
            &lean_obj::Nat::from_u64(0),
        ),
    );
    let views: Vec<_> = alts
        .iter()
        .filter_map(|a| {
            crate::elab::match_elab::get_match_alt(&kinds, a.clone())
                .get()
                .cloned()
        })
        .collect();
    let Some(first) = views.first() else {
        return Ok(());
    };
    let n_discrs = num_discrs.to_u64().unwrap_or(u64::MAX);
    if let Some(max) = max_discrs_q.get().and_then(|n| n.to_u64()) {
        if n_discrs > max {
            let msg = if max == 0 {
                cat(vec![
                    text("Cannot define a value of type"),
                    crate::data::vocab::message_format::indent_expr_port(expected_type),
                    text("\nby pattern matching because it is not a function type"),
                ])
            } else {
                cat(vec![
                    text("Too many patterns in match alternative: At most "),
                    num_patterns(max),
                    text(" expected in a definition of type "),
                    crate::data::vocab::message_format::indent_expr_port(expected_type),
                    text("\nbut found "),
                    nat(n_discrs),
                    text(":"),
                    crate::data::vocab::message::indent_d(sep_pats(first.patterns())),
                ])
            };
            return core_meta_throw_error_at(m, first.lhs(), msg);
        }
    }
    for view in &views {
        let num_pats = view.patterns().len() as u64;
        if num_pats != n_discrs {
            let msg = cat(vec![
                text(
                    "Inconsistent number of patterns in match alternatives: This alternative contains ",
                ),
                num_patterns(num_pats),
                text(":"),
                crate::data::vocab::message::indent_d(sep_pats(view.patterns())),
                text("\nbut a preceding alternative contains "),
                nat(n_discrs),
                text(":"),
                crate::data::vocab::message::indent_d(sep_pats(first.patterns())),
            ]);
            return core_meta_throw_error_at(m, view.lhs(), msg);
        }
    }
    Ok(())
}

/// `expandWhereDecls whereDecls body`: `body where decls` is `let rec decls,*; body` (just
/// `body` without declarations).
#[lean_obj::lean_export("Lean.Elab.Term.expandWhereDecls", boxed)]
pub fn expand_where_decls(
    where_decls: Syntax,
    body: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::macro_m::{MResult, MacroM};
    use crate::elab::quot::{arg, args, is_none, is_of_kind, matches_null, name};
    let term = |k: &str| name(&["Lean", "Parser", "Term", k]);
    let m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        if !is_of_kind(&where_decls, &term("whereDecls")) {
            return m.throw_unsupported();
        }
        // `$[$_:whereFinally]?`
        let fin = arg(&where_decls, 2);
        let finally_ok = is_none(&fin)
            || (matches_null(&fin, 1) && is_of_kind(&arg(&fin, 0), &term("whereFinally")));
        let decls_stx = arg(&where_decls, 1);
        if matches_null(&decls_stx, 0) && finally_ok {
            return Ok(body);
        }
        let decls: Vec<Syntax> = args(&decls_stx).into_iter().step_by(2).collect();
        if !decls.iter().all(|d| is_of_kind(d, &term("letRecDecl"))) || !finally_ok {
            return m.throw_unsupported();
        }
        let q = m.quot();
        // `Syntax.SepArray.ofElems ","`: separators without source information.
        let mut sep = Vec::with_capacity(decls.len() * 2);
        for (i, d) in decls.into_iter().enumerate() {
            if i > 0 {
                use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _};
                sep.push(Syntax::atom(SourceInfo::none(), LString::new(",")));
            }
            sep.push(d);
        }
        let let_rec = q.node(name(&["group"]), vec![q.atom("let"), q.atom("rec")]);
        let decls = q.node(term("letRecDecls"), vec![q.null(sep)]);
        Ok(q.node(term("letrec"), vec![let_rec, decls, q.atom(";"), body]))
    })();
    m.finish(r)
}

/// `expandWhereDeclsOpt whereDeclsOpt body`: `expandWhereDecls` of the optional `where`.
#[lean_obj::lean_export("Lean.Elab.Term.expandWhereDeclsOpt", boxed)]
pub fn expand_where_decls_opt(
    where_decls_opt: &Syntax,
    body: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use lean_types::init::prelude::ResultApi as _;
    if crate::elab::quot::is_none(where_decls_opt) {
        return lean_types::init::prelude::Result::ok(body, st);
    }
    expand_where_decls(crate::elab::quot::arg(where_decls_opt, 0), body, ctx, st)
}

fn mt_term_kind(k: &str) -> Name {
    crate::elab::quot::name(&["Lean", "Parser", "Term", k])
}

fn mt_tactic_kind(k: &str) -> Name {
    crate::elab::quot::name(&["Lean", "Parser", "Tactic", k])
}

/// `xs` with the atom `sep` (no source information) between consecutive elements
/// (`mkSepArray xs (mkAtom sep)`).
fn sep_array(xs: Vec<Syntax>, sep: &str) -> Vec<Syntax> {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _};
    let mut out = Vec::with_capacity(xs.len() * 2);
    for (i, x) in xs.into_iter().enumerate() {
        if i > 0 {
            out.push(Syntax::atom(SourceInfo::none(), LString::new(sep)));
        }
        out.push(x);
    }
    out
}

/// `expandMatchAltsIntoMatchAux matchAlts isTactic useExplicit n discrs xs` on the Rust side:
/// `n` more `fun x =>` (or `intro x;`) binders, then `match @x₁, … with matchAlts`.
fn match_alts_into_match_aux(
    m: &mut crate::elab::macro_m::MacroM,
    match_alts: &Syntax,
    is_tactic: bool,
    use_explicit: bool,
    n: u64,
    discrs: Vec<Syntax>,
    xs: Vec<Syntax>,
) -> crate::elab::macro_m::MResult<Syntax> {
    if n == 0 {
        let q = m.quot();
        let discrs: Vec<Syntax> = discrs
            .into_iter()
            .map(|d| q.node(mt_term_kind("matchDiscr"), vec![q.null(vec![]), d]))
            .collect();
        let kind = if is_tactic {
            mt_tactic_kind("match")
        } else {
            mt_term_kind("match")
        };
        let stx = q.node(
            kind,
            vec![
                q.atom("match"),
                q.null(vec![]),
                q.null(vec![]),
                q.null(sep_array(discrs, ",")),
                q.atom("with"),
                match_alts.clone(),
            ],
        );
        if is_tactic {
            return Ok(stx);
        }
        let xs = LArray::from_vec(
            xs.into_iter()
                .map(|x| TSyntax::from_obj(x.into_obj()))
                .collect(),
        );
        return m.call(|c, s| crate::elab::binders_util::clear_in_match(stx, &xs, c, s));
    }
    m.with_fresh_macro_scope(|m| {
        let q = m.quot();
        // Not an implementation detail: `contradiction` (used by `match`) must find it.
        let x = q.ident("x");
        let d = q.node(mt_term_kind("explicit"), vec![q.atom("@"), x.clone()]);
        let (mut discrs, mut xs) = (discrs, xs);
        discrs.push(d);
        xs.push(x.clone());
        let body =
            match_alts_into_match_aux(m, match_alts, is_tactic, use_explicit, n - 1, discrs, xs)?;
        let q = m.quot();
        if is_tactic {
            let intro = q.node(
                mt_tactic_kind("intro"),
                vec![q.atom("intro"), q.null(vec![x])],
            );
            return Ok(q.node(
                mt_tactic_kind("seq1"),
                vec![q.null(vec![intro, q.atom(";"), body])],
            ));
        }
        let basic = q.node(
            mt_term_kind("basicFun"),
            vec![q.null(vec![x]), q.null(vec![]), q.atom("=>"), body],
        );
        let fun = q.node(mt_term_kind("fun"), vec![q.atom("fun"), basic]);
        if use_explicit {
            Ok(q.node(mt_term_kind("explicit"), vec![q.atom("@"), fun]))
        } else {
            Ok(fun)
        }
    })
}

/// `expandMatchAltsIntoMatchAux matchAlts isTactic useExplicit n discrs xs` (private in Lean).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Binders.0.Lean.Elab.Term.expandMatchAltsIntoMatchAux",
    boxed
)]
pub fn expand_match_alts_into_match_aux(
    match_alts: Syntax,
    is_tactic: bool,
    use_explicit: bool,
    n: &Nat,
    discrs: LArray<Syntax>,
    xs: LArray<TSyntax>,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    let mut m = crate::elab::macro_m::MacroM::new(ctx, st);
    let n = n.to_u64().unwrap_or(u64::MAX);
    let discrs = discrs.iter().cloned().collect();
    let xs = xs
        .iter()
        .map(|x| Syntax::from_obj(x.clone().into_obj()))
        .collect();
    let r = match_alts_into_match_aux(&mut m, &match_alts, is_tactic, use_explicit, n, discrs, xs);
    m.finish(r)
}

/// `expandMatchAltsIntoMatch ref matchAlts useExplicit`: `fun x₁ … xₙ => match @x₁, … with
/// matchAlts` at `ref`.
#[lean_obj::lean_export("Lean.Elab.Term.expandMatchAltsIntoMatch", boxed)]
pub fn expand_match_alts_into_match(
    r#ref: &Syntax,
    match_alts: Syntax,
    use_explicit: bool,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    let mut m = crate::elab::macro_m::MacroM::new(ctx, st);
    let n = crate::elab::binders_util::get_match_alts_num_patterns(&match_alts)
        .to_u64()
        .unwrap_or(u64::MAX);
    let r = m.with_ref(r#ref, |m| {
        match_alts_into_match_aux(
            m,
            &match_alts,
            false,
            use_explicit,
            n,
            Vec::new(),
            Vec::new(),
        )
    });
    m.finish(r)
}

/// `expandMatchAltsIntoMatchTactic ref matchAlts`: `intro x₁; … match @x₁, … with matchAlts`.
#[lean_obj::lean_export("Lean.Elab.Term.expandMatchAltsIntoMatchTactic", boxed)]
pub fn expand_match_alts_into_match_tactic(
    r#ref: &Syntax,
    match_alts: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    let mut m = crate::elab::macro_m::MacroM::new(ctx, st);
    let n = crate::elab::binders_util::get_match_alts_num_patterns(&match_alts)
        .to_u64()
        .unwrap_or(u64::MAX);
    let r = m.with_ref(r#ref, |m| {
        match_alts_into_match_aux(m, &match_alts, true, false, n, Vec::new(), Vec::new())
    });
    m.finish(r)
}

/// `expandMatchAltsWhereDecls matchAltsWhereDecls expectedType`: `fun x₁ … xₙ => match @x₁, …
/// with alts` (its `where` declarations as `let rec`), after checking the pattern counts.
#[lean_obj::lean_export("Lean.Elab.Term.expandMatchAltsWhereDecls", boxed)]
pub fn expand_match_alts_where_decls(
    m: &mut TermM<'_>,
    match_alts_where_decls: &Syntax,
    expected_type: Expr,
) -> TermResult<Syntax> {
    let match_alts = crate::elab::quot::arg(match_alts_where_decls, 0);
    // `matchAltsWhereDecls[1]` holds the termination hints, collected elsewhere.
    let where_decls_opt = crate::elab::quot::arg(match_alts_where_decls, 2);
    let n = crate::elab::binders_util::get_match_alts_num_patterns(&match_alts);
    expand_match_alts_where_decls_loop(
        m,
        expected_type,
        match_alts,
        where_decls_opt,
        &n,
        LArray::new(),
    )
}

/// `expandMatchAltsWhereDecls.loop i discrs` (private in Lean).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Binders.0.Lean.Elab.Term.expandMatchAltsWhereDecls.loop",
    boxed
)]
pub fn expand_match_alts_where_decls_loop(
    m: &mut TermM<'_>,
    expected_type: Expr,
    match_alts: Syntax,
    where_decls_opt: Syntax,
    i: &Nat,
    discrs: LArray<Syntax>,
) -> TermResult<Syntax> {
    if i.to_u64() == Some(0) {
        check_match_alt_pattern_counts(
            m.inner_mut(),
            &match_alts,
            Nat::from_u64(discrs.len() as u64),
            expected_type,
        )?;
        let q = crate::elab::syntax::term_quot(m);
        let ds: Vec<Syntax> = discrs
            .iter()
            .map(|d| {
                let e = q.node(mt_term_kind("explicit"), vec![q.atom("@"), d.clone()]);
                q.node(mt_term_kind("matchDiscr"), vec![q.null(vec![]), e])
            })
            .collect();
        let match_stx = q.node(
            mt_term_kind("match"),
            vec![
                q.atom("match"),
                q.null(vec![]),
                q.null(vec![]),
                q.null(sep_array(ds, ",")),
                q.atom("with"),
                match_alts,
            ],
        );
        let xs: LArray<TSyntax> = LArray::from_vec(
            discrs
                .iter()
                .map(|d| TSyntax::from_obj(d.clone().into_obj()))
                .collect(),
        );
        // `liftMacroM do let matchStx ← clearInMatch matchStx discrs; expandWhereDeclsOpt …`
        let act = Closure::from_fn_local(2, move |a| {
            use lean_types::init::prelude::{Context, ResultApi as _, ResultView, State};
            let (ctx, st) = (
                Context::from_obj(a[0].clone()),
                State::from_obj(a[1].clone()),
            );
            let r = crate::elab::binders_util::clear_in_match(match_stx.clone(), &xs, &ctx, st);
            match r.view() {
                ResultView::Ok { a0, a1 } => {
                    if crate::elab::quot::is_none(&where_decls_opt) {
                        lean_types::init::prelude::Result::<
                            lean_types::init::prelude::Exception,
                            State,
                            Syntax,
                        >::ok(a0.clone(), a1.clone())
                        .into_obj()
                    } else {
                        expand_where_decls_opt(&where_decls_opt, a0.clone(), &ctx, a1.clone())
                            .into_obj()
                    }
                }
                _ => r.into_obj(),
            }
        });
        let r = crate::elab::util::lift_macro_m(m, &act.into_obj())?;
        return Ok(Syntax::from_obj(r));
    }
    let n = Nat::from_u64(i.to_u64().unwrap_or(u64::MAX) - 1);
    crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, |m| {
        let q = crate::elab::syntax::term_quot(m);
        let mut ds: Vec<Syntax> = discrs.iter().cloned().collect();
        ds.push(q.ident("x"));
        let body = expand_match_alts_where_decls_loop(
            m,
            expected_type,
            match_alts,
            where_decls_opt,
            &n,
            LArray::from_vec(ds),
        )?;
        let q = crate::elab::syntax::term_quot(m);
        let basic = q.node(
            mt_term_kind("basicFun"),
            vec![
                q.null(vec![q.ident("x")]),
                q.null(vec![]),
                q.atom("=>"),
                body,
            ],
        );
        let fun = q.node(mt_term_kind("fun"), vec![q.atom("fun"), basic]);
        Ok(q.node(mt_term_kind("explicit"), vec![q.atom("@"), fun]))
    })
}

/// `expandSimpleBinderWithType type binder`: `(binder : type)` for an identifier or `_`.
#[lean_obj::lean_export("Lean.Elab.Term.expandSimpleBinderWithType", boxed)]
pub fn expand_simple_binder_with_type(
    ty: TSyntax,
    binder: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    let m = crate::elab::macro_m::MacroM::new(ctx, st);
    let r = simple_binder_with_type(&m, Syntax::from_obj(ty.into_obj()), binder);
    m.finish(r)
}

fn simple_binder_with_type(
    m: &crate::elab::macro_m::MacroM,
    ty: Syntax,
    binder: Syntax,
) -> crate::elab::macro_m::MResult<Syntax> {
    if !(crate::elab::quot::is_of_kind(&binder, &mt_term_kind("hole"))
        || slean_init::core_data::init::prelude::syntax_is_ident(&binder))
    {
        return m.throw_error_at(&ty, "unexpected type ascription");
    }
    let q = m.quot();
    Ok(q.node(
        mt_term_kind("explicitBinder"),
        vec![
            q.atom("("),
            q.null(vec![binder]),
            q.null(vec![q.atom(":"), ty]),
            q.null(vec![]),
            q.atom(")"),
        ],
    ))
}

/// `expandForall`: `forall xs : ty, b` is `forall (x₁ : ty) … , b`.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.forall",
    decl = "Lean.Elab.Term.expandForall",
    lean_src = "Lean/Elab/Binders.lean:264",
    range = "264:41-268:31",
    selection = "264:45-264:57"
)]
#[lean_obj::lean_export("Lean.Elab.Term.expandForall", boxed)]
pub fn expand_forall(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::quot::{arg, args, is_of_kind, matches_null};
    let m = crate::elab::macro_m::MacroM::new(ctx, st);
    let r: crate::elab::macro_m::MResult<Syntax> = (|| {
        if !is_of_kind(&stx, &mt_term_kind("forall")) {
            return m.throw_unsupported();
        }
        let ty_opt = arg(&stx, 2);
        if !matches_null(&ty_opt, 1) {
            return m.throw_unsupported();
        }
        let spec = arg(&ty_opt, 0);
        if !is_of_kind(&spec, &mt_term_kind("typeSpec")) {
            return m.throw_unsupported();
        }
        let ty = arg(&spec, 1);
        let mut binders = Vec::new();
        for b in args(&arg(&stx, 1)) {
            binders.push(simple_binder_with_type(&m, ty.clone(), b)?);
        }
        let q = m.quot();
        Ok(q.node(
            mt_term_kind("forall"),
            vec![
                q.atom("forall"),
                q.null(binders),
                q.null(vec![]),
                q.atom(","),
                arg(&stx, 4),
            ],
        ))
    })();
    m.finish(r)
}

/// `expandExplicitFun`: `@fun | alts` is `expandMatchAltsIntoMatch` with explicit binders.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.explicit",
    decl = "Lean.Elab.Term.expandExplicitFun",
    lean_src = "Lean/Elab/Binders.lean:609",
    range = "609:46-612:31",
    selection = "609:50-609:67"
)]
#[lean_obj::lean_export("Lean.Elab.Term.expandExplicitFun", boxed)]
pub fn expand_explicit_fun(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::quot::{arg, is_of_kind};
    use lean_types::init::prelude::ResultApi as _;
    let f = arg(&stx, 1);
    let alts = arg(&f, 1);
    if !is_of_kind(&stx, &mt_term_kind("explicit"))
        || !is_of_kind(&f, &mt_term_kind("fun"))
        || !is_of_kind(&alts, &mt_term_kind("matchAlts"))
    {
        use lean_types::init::prelude::{Exception as MacroException, ExceptionApi as _};
        return lean_types::init::prelude::Result::error(MacroException::unsupported_syntax(), st);
    }
    expand_match_alts_into_match(&f, alts, true, ctx, st)
}

/// `expandLetEqnsDecl letDecl useExplicit`: `let f : t | alts` as a `letIdDecl` whose value is
/// `expandMatchAltsIntoMatch` of the alternatives.
#[lean_obj::lean_export("Lean.Elab.Term.expandLetEqnsDecl", boxed)]
pub fn expand_let_eqns_decl(
    let_decl: &Syntax,
    use_explicit: bool,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::quot::arg;
    let mut m = crate::elab::macro_m::MacroM::new(ctx, st);
    let alts = arg(let_decl, 3);
    let r: crate::elab::macro_m::MResult<Syntax> = (|| {
        let val =
            m.call(|c, s| expand_match_alts_into_match(let_decl, alts, use_explicit, c, s))?;
        let assign = Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(let_decl, false),
            LString::new(" := "),
        );
        Ok(Syntax::node(
            lean_types::init::prelude::SourceInfo::none(),
            mt_term_kind("letIdDecl"),
            LArray::from_vec(vec![
                arg(let_decl, 0),
                arg(let_decl, 1),
                arg(let_decl, 2),
                assign,
                val,
            ]),
        ))
    })();
    m.finish(r)
}

/// `expandFun`: `fun xs : ty => b` gets typed simple binders; `fun` with pattern binders is
/// `expandFunBinders`'s `match`; `fun | alts` is `expandMatchAltsIntoMatch`.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.fun",
    decl = "Lean.Elab.Term.expandFun",
    lean_src = "Lean/Elab/Binders.lean:596",
    range = "596:41-607:31",
    selection = "596:45-596:54"
)]
#[lean_obj::lean_export("Lean.Elab.Term.expandFun", boxed)]
pub fn expand_fun(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use crate::elab::quot::{arg, args, is_of_kind, matches_null};
    use lean_types::init::prelude::ResultApi as _;
    if !is_of_kind(&stx, &mt_term_kind("fun")) {
        use lean_types::init::prelude::{Exception as MacroException, ExceptionApi as _};
        return lean_types::init::prelude::Result::error(MacroException::unsupported_syntax(), st);
    }
    let f = arg(&stx, 1);
    if !is_of_kind(&f, &mt_term_kind("basicFun")) {
        if !is_of_kind(&f, &mt_term_kind("matchAlts")) {
            use lean_types::init::prelude::{Exception as MacroException, ExceptionApi as _};
            return lean_types::init::prelude::Result::error(
                MacroException::unsupported_syntax(),
                st,
            );
        }
        return expand_match_alts_into_match(&stx, f, false, ctx, st);
    }
    let mut m = crate::elab::macro_m::MacroM::new(ctx, st);
    let r: crate::elab::macro_m::MResult<Syntax> = (|| {
        let binders = args(&arg(&f, 0));
        let opt_ty = arg(&f, 1);
        let body = arg(&f, 3);
        let fun_of = |m: &crate::elab::macro_m::MacroM, binders: Vec<Syntax>, body: Syntax| {
            let q = m.quot();
            let basic = q.node(
                mt_term_kind("basicFun"),
                vec![q.null(binders), q.null(vec![]), q.atom("=>"), body],
            );
            q.node(mt_term_kind("fun"), vec![q.atom("fun"), basic])
        };
        if matches_null(&opt_ty, 1) {
            let spec = arg(&opt_ty, 0);
            if !is_of_kind(&spec, &mt_term_kind("typeSpec")) {
                return m.throw_unsupported();
            }
            let ty = arg(&spec, 1);
            let mut bs = Vec::with_capacity(binders.len());
            for b in binders {
                bs.push(simple_binder_with_type(&m, ty.clone(), b)?);
            }
            return Ok(fun_of(&m, bs, body));
        }
        if !matches_null(&opt_ty, 0) {
            return m.throw_unsupported();
        }
        let binders = LArray::from_vec(binders);
        let r = m.call(|c, s| crate::elab::binders::expand_fun_binders(&binders, body, c, s))?;
        use lean_types::ProdApi as _;
        let (bs, rest) = (r.fst().clone(), r.snd().clone());
        let (new_body, expanded) = (rest.fst().clone(), rest.snd().clone());
        if !lean_types::BoxedApi::get(&expanded) {
            return m.throw_unsupported();
        }
        Ok(fun_of(&m, bs.iter().cloned().collect(), new_body))
    })();
    m.finish(r)
}

/// `mkFreshIdent ref` in `MacroM`: the identifier `x` in a fresh macro scope, at `ref`.
fn macro_fresh_ident(m: &mut crate::elab::macro_m::MacroM, r#ref: &Syntax) -> Syntax {
    let n = m
        .with_fresh_macro_scope(|m| {
            Ok(slean_init::core_data::init::prelude::add_macro_scope(
                m.main_module(),
                crate::elab::quot::name(&["x"]),
                m.curr_macro_scope(),
            ))
        })
        .expect("addMacroScope does not fail");
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident_from(r#ref, n, false).into_obj(),
    )
}

type FunBinders = (Vec<Syntax>, Syntax, bool);

/// `expandFunBinders.loop body i newBinders`: binders from `i` on made simple, patterns turning
/// into `match`es around the body.
fn fun_binders_loop(
    m: &mut crate::elab::macro_m::MacroM,
    binders: &[Syntax],
    body: Syntax,
    i: usize,
    mut new_binders: Vec<Syntax>,
) -> crate::elab::macro_m::MResult<FunBinders> {
    use crate::elab::quot::{arg, get_optional, name};
    let Some(binder) = binders.get(i).cloned() else {
        return Ok((new_binders, body, false));
    };
    let hole_of = |b: &Syntax| {
        TSyntax::from_obj(slean_init::core_data::init::meta::defs::mk_hole(b, false).into_obj())
    };
    let ts = |s: Syntax| TSyntax::from_obj(s.into_obj());
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(binder.clone());
    let is = |parts: &[&str]| name_beq(&kind, &name(parts));
    if is(&["Lean", "Parser", "Term", "implicitBinder"])
        || is(&["Lean", "Parser", "Term", "strictImplicitBinder"])
        || is(&["Lean", "Parser", "Term", "instBinder"])
        || is(&["Lean", "Parser", "Term", "explicitBinder"])
        || is(&["Lean", "Parser", "Term", "hole"])
        || is(&["ident"])
    {
        new_binders.push(binder);
        return fun_binders_loop(m, binders, body, i + 1, new_binders);
    }
    let ids_of = |m: &mut crate::elab::macro_m::MacroM,
                  term: Syntax|
     -> crate::elab::macro_m::MResult<Option<Vec<Syntax>>> {
        let r = m.call(|c, s| get_fun_binder_ids_q(term, c, s))?;
        Ok(r.get().map(|a| a.iter().cloned().collect()))
    };
    if is(&["Lean", "Parser", "Term", "paren"]) {
        if let Some(ids) = ids_of(m, arg(&binder, 1))? {
            // Binders only if no identifier names a global (as a pattern it might be a constant).
            let mut all_local = true;
            for id in &ids {
                let n = slean_init::core_data::init::prelude::syntax_get_id(id);
                let rs = m.call(|c, s| {
                    slean_init::core_data::init::prelude::macro_resolve_global_name(n, c, s)
                })?;
                if rs.iter().next().is_some() {
                    all_local = false;
                    break;
                }
            }
            if all_local {
                new_binders.extend(ids.into_iter().map(|id| {
                    crate::elab::term::term_elab_m::mk_explicit_binder(ts(id), hole_of(&binder))
                }));
                return fun_binders_loop(m, binders, body, i + 1, new_binders);
            }
        }
    } else if is(&["Lean", "Parser", "Term", "typeAscription"]) {
        let ty = get_optional(&arg(&binder, 3))
            .map(ts)
            .unwrap_or_else(|| hole_of(&binder));
        if let Some(ids) = ids_of(m, arg(&binder, 1))? {
            new_binders.extend(
                ids.into_iter().map(|id| {
                    crate::elab::term::term_elab_m::mk_explicit_binder(ts(id), ty.clone())
                }),
            );
            return fun_binders_loop(m, binders, body, i + 1, new_binders);
        }
    }
    // `processAsPattern`
    let major = macro_fresh_ident(m, &binder);
    new_binders.push(crate::elab::term::term_elab_m::mk_explicit_binder(
        ts(major.clone()),
        hole_of(&binder),
    ));
    let (bs, new_body, _) = fun_binders_loop(m, binders, body, i + 1, new_binders)?;
    let q = m.quot();
    let discr = q.node(mt_term_kind("matchDiscr"), vec![q.null(vec![]), major]);
    let alt = q.node(
        mt_term_kind("matchAlt"),
        vec![
            q.atom("|"),
            q.null(vec![q.null(vec![binder])]),
            q.atom("=>"),
            new_body,
        ],
    );
    let alts = q.node(mt_term_kind("matchAlts"), vec![q.null(vec![alt])]);
    let new_body = q.node(
        mt_term_kind("match"),
        vec![
            q.atom("match"),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![discr]),
            q.atom("with"),
            alts,
        ],
    );
    Ok((bs, new_body, true))
}

fn fun_binders_result(
    r: FunBinders,
) -> lean_types::Prod<LArray<Syntax>, lean_types::Prod<Syntax, lean_types::Boxed<bool>>> {
    use lean_types::{BoxedApi as _, ProdApi as _};
    lean_types::Prod::new(
        LArray::from_vec(r.0),
        lean_types::Prod::new(r.1, lean_types::Boxed::new(r.2)),
    )
}

/// `expandFunBinders binders body`: simple binders for `binders` (patterns as `match`es in the
/// body), and whether a pattern was found.
#[lean_obj::lean_export("Lean.Elab.Term.expandFunBinders", boxed)]
pub fn expand_fun_binders(
    binders: &LArray<Syntax>,
    body: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::Prod<LArray<Syntax>, lean_types::Prod<Syntax, lean_types::Boxed<bool>>>,
> {
    let mut m = crate::elab::macro_m::MacroM::new(ctx, st);
    let bs: Vec<Syntax> = binders.iter().cloned().collect();
    let r = fun_binders_loop(&mut m, &bs, body, 0, Vec::new()).map(fun_binders_result);
    m.finish(r)
}

/// `expandFunBinders.loop body i newBinders` (private in Lean).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Binders.0.Lean.Elab.Term.expandFunBinders.loop",
    boxed
)]
pub fn expand_fun_binders_loop(
    binders: &LArray<Syntax>,
    body: Syntax,
    i: Nat,
    new_binders: LArray<Syntax>,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::Prod<LArray<Syntax>, lean_types::Prod<Syntax, lean_types::Boxed<bool>>>,
> {
    let mut m = crate::elab::macro_m::MacroM::new(ctx, st);
    let bs: Vec<Syntax> = binders.iter().cloned().collect();
    let i = i.to_u64().unwrap_or(u64::MAX) as usize;
    let r = fun_binders_loop(&mut m, &bs, body, i, new_binders.iter().cloned().collect())
        .map(fun_binders_result);
    m.finish(r)
}

/// `getFunBinderIds? stx` (private in Lean): the identifiers and holes of `x y z` (or of a
/// single `x`) when every element is one, read as binders.
#[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.getFunBinderIds?", boxed)]
pub fn get_fun_binder_ids_q(
    stx: Syntax,
    _ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    LOption<LArray<Syntax>>,
> {
    use crate::elab::quot::{arg, args, is_of_kind};
    use lean_types::init::prelude::ResultApi as _;
    let convert = |s: Syntax| -> Option<Syntax> {
        (is_of_kind(&s, &mt_term_kind("hole"))
            || slean_init::core_data::init::prelude::syntax_is_ident(&s))
        .then_some(s)
    };
    let ids: Option<Vec<Syntax>> = if is_of_kind(&stx, &mt_term_kind("app")) {
        std::iter::once(arg(&stx, 0))
            .chain(args(&arg(&stx, 1)))
            .map(convert)
            .collect()
    } else {
        convert(stx).map(|s| vec![s])
    };
    let r = match ids {
        Some(v) => LOption::some(LArray::from_vec(v)),
        None => LOption::none(),
    };
    lean_types::init::prelude::Result::ok(r, st)
}

/// `expandBinderModifier type optBinderModifier` (private in Lean): `optParam type v` for `:=
/// v`, `autoParam type tac` for `:= by tac` (the tactic declared as syntax), `type` without one.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Binders.0.Lean.Elab.Term.expandBinderModifier",
    boxed
)]
pub fn expand_binder_modifier(
    m: &mut TermM<'_>,
    ty: Syntax,
    opt_binder_modifier: &Syntax,
) -> TermResult<Syntax> {
    use crate::elab::quot::{arg, is_none};
    use lean_types::init::prelude::{Preresolved, PreresolvedApi as _};
    if is_none(opt_binder_modifier) {
        return Ok(ty);
    }
    let modifier = arg(opt_binder_modifier, 0);
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(modifier.clone());
    let app = |q: &crate::elab::quot::Quot, f: &str, a: Syntax| {
        let n = crate::elab::quot::name(&[f]);
        let fid = q.ident_pre(
            f,
            n.clone(),
            vec![Preresolved::decl(n, lean_types::List::nil())],
        );
        q.node(mt_term_kind("app"), vec![fid, q.null(vec![ty.clone(), a])])
    };
    if name_beq(&kind, &mt_term_kind("binderDefault")) {
        let q = crate::elab::syntax::term_quot(m);
        return Ok(app(&q, "optParam", arg(&modifier, 1)));
    }
    if name_beq(&kind, &mt_term_kind("binderTactic")) {
        let tac = arg(&modifier, 2);
        let name = crate::elab::binders::declare_tactic_syntax(m, tac.clone(), LOption::none())?;
        let id = Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_ident_from(&tac, name, false).into_obj(),
        );
        let q = crate::elab::syntax::term_quot(m);
        return Ok(app(&q, "autoParam", id));
    }
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `elabFun`: `fun binders => body` elaborated with `elabFunBinders` (its binders normalized by
/// `expandFunBinders`), the body against the remaining expected type.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.fun",
    decl = "Lean.Elab.Term.elabFun",
    lean_src = "Lean/Elab/Binders.lean:626",
    range = "626:35-639:31",
    selection = "626:39-626:46"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabFun", boxed)]
pub fn elab_fun(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use crate::elab::quot::{arg, args, is_of_kind, matches_null};
    let f = arg(&stx, 1);
    if !is_of_kind(&stx, &mt_term_kind("fun"))
        || !is_of_kind(&f, &mt_term_kind("basicFun"))
        || !matches_null(&arg(&f, 1), 0)
    {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let binders = LArray::from_vec(args(&arg(&f, 0)));
    let body = arg(&f, 3);
    // `liftMacroM <| expandFunBinders binders body`
    let act = Closure::from_fn_local(2, move |a| {
        use lean_types::init::prelude::{Context, State};
        expand_fun_binders(
            &binders,
            body.clone(),
            &Context::from_obj(a[0].clone()),
            State::from_obj(a[1].clone()),
        )
        .into_obj()
    });
    let r = crate::elab::util::lift_macro_m(m, &act.into_obj())?;
    use lean_types::ProdApi as _;
    let r = lean_types::Prod::<LArray<Syntax>, lean_types::Prod<Syntax, lean_types::Boxed<bool>>>::from_obj(r);
    let (binders, body) = (r.fst().clone(), r.snd().fst().clone());
    let k = Closure::from_monadic_fn_local::<TermFamily>(2, move |m, a| {
        let xs = LArray::<Expr>::from_obj(a[0].clone());
        let expected_type_q = LOption::<Expr>::from_obj(a[1].clone());
        (|| -> TermResult<Expr> {
            let e = crate::elab::term::term_elab_m::elab_term_ensuring_type(
                m,
                body.clone(),
                expected_type_q,
                true,
                true,
                LOption::none(),
            )?;
            // `BinderInfo.implicit` = 1 for metavariables.
            crate::meta::binding::exports::mk_lambda_fvars(
                m.inner_mut(),
                &xs,
                e,
                false,
                true,
                false,
                true,
                lean_types::lean::expr::BinderInfo::from_repr(1),
            )
        })()
        .map(Value::into_obj)
        .map_err(|e| e.into_obj())
    });
    let r = elab_fun_binders(m, &binders, expected_type_q, k.into_obj())?;
    Ok(Expr::from_obj(r))
}

/// `failedToInferBinderTypeErrorName`: `lean.inferBinderTypeFailed`.
#[lean_obj::lean_export(
    "Lean.Elab.Term.failedToInferBinderTypeErrorName",
    module = "Lean.Elab.Binders"
)]
pub fn failed_to_infer_binder_type_error_name() -> Name {
    crate::elab::quot::name(&["lean", "inferBinderTypeFailed"])
}

/// The namespaces open at Binders' quotations (their `hygieneInfo`).
const BINDERS_QUOT_NAMESPACES: &[&[&str]] = &[
    &["Lean", "Parser", "Term"],
    &["Lean", "TSyntax", "Compat"],
    &["Lean", "Elab", "Term"],
    &["Lean", "Meta"],
];

/// `elabLetDeclCore stx expectedType? initConfig`: `let`/`have` (identifier, pattern or
/// equations declaration) elaborated under its configuration.
#[lean_obj::lean_export("Lean.Elab.Term.elabLetDeclCore", boxed)]
pub fn elab_let_decl_core(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
    init_config: lean_types::lean::elab::binders::LetConfig,
) -> TermResult<Expr> {
    use crate::elab::quot::{arg, is_none, is_of_kind, set_arg};
    use lean_types::lean::elab::binders::{LetConfigApi as _, LetIdDeclViewApi as _};
    let (config, decl_idx) = if is_of_kind(&arg(&stx, 1), &mt_term_kind("letConfig")) {
        (mk_let_config(m, arg(&stx, 1), init_config)?, 2)
    } else {
        (init_config, 1)
    };
    let let_decl = arg(&arg(&stx, decl_idx), 0);
    let body = arg(&stx, decl_idx + 2);
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(let_decl.clone());
    let fresh_ident = |m: &mut TermM<'_>, r: &Syntax| -> TermResult<Syntax> {
        let id = crate::elab::binders::mk_fresh_ident_typed(m, r, true)?;
        Ok(Syntax::from_obj(id.into_obj()))
    };
    let elab_new = |m: &mut TermM<'_>, stx_new: Syntax| -> TermResult<Expr> {
        let (s2, et) = (stx_new.clone(), expected_type_q.clone());
        term_with_macro_expansion(m, stx.clone(), stx_new, move |m| {
            crate::elab::term::term_elab_m::elab_term(m, s2, et, true, true)
        })
    };
    if name_beq(&kind, &mt_term_kind("letIdDecl")) {
        let view = mk_let_id_decl_view(&let_decl);
        let id = view.id().clone();
        let id = if slean_init::core_data::init::prelude::syntax_is_ident(&id) {
            id
        } else {
            fresh_ident(m, &id)?
        };
        return elab_let_decl_aux(
            m,
            id,
            view.binders().clone(),
            view.r#type().clone(),
            view.value().clone(),
            body,
            expected_type_q,
            config,
        );
    }
    if name_beq(&kind, &mt_term_kind("letPatDecl")) {
        let (pat, opt_type, val) = (arg(&let_decl, 0), arg(&let_decl, 2), arg(&let_decl, 4));
        if is_of_kind(&pat, &mt_term_kind("hole")) {
            // `let _ := …` is a `letIdDecl`.
            let id = fresh_ident(m, &pat)?;
            let ty = crate::elab::binders_util::expand_opt_type(&id, &opt_type);
            return elab_let_decl_aux(m, id, LArray::new(), ty, val, body, expected_type_q, config);
        }
        let throw = |m: &mut TermM<'_>, s: &str| -> TermResult<Expr> {
            crate::elab::term::term_elab_m::throw_error_spec(
                m,
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(s)),
            )?;
            unreachable!("throwError returns no value")
        };
        if config.postpone_value() {
            return throw(m, "`+deferValue` with patterns is not allowed");
        }
        if config.used_only() {
            return throw(m, "`+usedOnly` with patterns is not allowed");
        }
        if config.zeta() {
            return throw(m, "`+zeta` with patterns is not allowed");
        }
        let q = crate::elab::syntax::term_quot(m);
        let val = if is_none(&opt_type) {
            val
        } else {
            let ty = arg(&arg(&opt_type, 0), 1);
            let lp = q.node(
                mt_term_kind("hygienicLParen"),
                vec![
                    q.atom("("),
                    q.node(
                        crate::elab::quot::name(&["hygieneInfo"]),
                        vec![q.hygiene_ident(BINDERS_QUOT_NAMESPACES)],
                    ),
                ],
            );
            q.node(
                mt_term_kind("typeAscription"),
                vec![lp, val, q.atom(":"), q.null(vec![ty]), q.atom(")")],
            )
        };
        let discr = match config.eq_q().get() {
            Some(h) => q.node(
                mt_term_kind("matchDiscr"),
                vec![
                    q.null(vec![Syntax::from_obj(h.clone().into_obj()), q.atom(":")]),
                    val,
                ],
            ),
            None => q.node(mt_term_kind("matchDiscr"), vec![q.null(vec![]), val]),
        };
        let alt = q.node(
            mt_term_kind("matchAlt"),
            vec![
                q.atom("|"),
                q.null(vec![q.null(vec![pat])]),
                q.atom("=>"),
                body,
            ],
        );
        let stx_new = q.node(
            mt_term_kind("match"),
            vec![
                q.atom("match"),
                q.null(vec![]),
                q.null(vec![]),
                q.null(vec![discr]),
                q.atom("with"),
                q.node(mt_term_kind("matchAlts"), vec![q.null(vec![alt])]),
            ],
        );
        return elab_new(m, stx_new);
    }
    if name_beq(&kind, &mt_term_kind("letEqnsDecl")) {
        let ld = let_decl.clone();
        let act = Closure::from_fn_local(2, move |a| {
            use lean_types::init::prelude::{Context, State};
            expand_let_eqns_decl(
                &ld,
                true,
                &Context::from_obj(a[0].clone()),
                State::from_obj(a[1].clone()),
            )
            .into_obj()
        });
        let new_id_decl = Syntax::from_obj(crate::elab::util::lift_macro_m(m, &act.into_obj())?);
        let decl_new = set_arg(arg(&stx, decl_idx), 0, new_id_decl);
        let stx_new = set_arg(stx.clone(), decl_idx, decl_new);
        return elab_new(m, stx_new);
    }
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `precheckArrow`: both sides of `dom → rng` prechecked.
#[lean_obj::builtin_quot_precheck(
    "Lean.Parser.Term.arrow",
    decl = "Lean.Elab.Term.precheckArrow",
    lean_src = "Lean/Elab/Binders.lean:287"
)]
#[lean_obj::lean_export("Lean.Elab.Term.precheckArrow", boxed)]
pub fn precheck_arrow(
    m: &mut lean_types::monad::PrecheckM<'_>,
    stx: Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use crate::elab::quot::{arg, is_of_kind};
    if !is_of_kind(&stx, &mt_term_kind("arrow")) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    crate::elab::quotation::precheck::entries::precheck(m, arg(&stx, 0))?;
    crate::elab::quotation::precheck::entries::precheck(m, arg(&stx, 2))?;
    Ok(())
}

/// `precheckFun`: `fun binders => body` prechecked with each binder's type under the earlier
/// binders and the body under all of them (binders normalized by `expandFunBinders`).
#[lean_obj::builtin_quot_precheck(
    "Lean.Parser.Term.fun",
    decl = "Lean.Elab.Term.precheckFun",
    lean_src = "Lean/Elab/Binders.lean:667"
)]
#[lean_obj::lean_export("Lean.Elab.Term.precheckFun", boxed)]
pub fn precheck_fun(
    m: &mut lean_types::monad::PrecheckM<'_>,
    stx: Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use crate::elab::quot::{arg, args, is_none, is_of_kind, matches_null};
    let unsupported = || Err(crate::elab::exception::unsupported_syntax_exception());
    let f = arg(&stx, 1);
    if !is_of_kind(&stx, &mt_term_kind("fun")) || !is_of_kind(&f, &mt_term_kind("basicFun")) {
        return unsupported();
    }
    // `$[: $ty?]?`: `optType` is `optional typeSpec` (the type is not prechecked).
    let opt_type = arg(&f, 1);
    if !is_none(&opt_type)
        && !(matches_null(&opt_type, 1)
            && is_of_kind(&arg(&opt_type, 0), &mt_term_kind("typeSpec")))
    {
        return unsupported();
    }
    let binders = LArray::from_vec(args(&arg(&f, 0)));
    let body = arg(&f, 3);
    let act = Closure::from_fn_local(2, move |a| {
        use lean_types::init::prelude::{Context, State};
        expand_fun_binders(
            &binders,
            body.clone(),
            &Context::from_obj(a[0].clone()),
            State::from_obj(a[1].clone()),
        )
        .into_obj()
    });
    let r = crate::elab::util::lift_macro_m(m, &act.into_obj())?;
    use lean_types::ProdApi as _;
    let r = lean_types::Prod::<LArray<Syntax>, lean_types::Prod<Syntax, lean_types::Boxed<bool>>>::from_obj(r);
    let (binders, body) = (r.fst().clone(), r.snd().fst().clone());
    // `for b in binders do for v in ← toBinderViews b do withNewLocals ids (precheck v.type); ids
    // := ids.push v.id.getId`.
    let mut ids = LArray::<Name>::new();
    for b in binders.iter() {
        let views = to_binder_views(m.inner_mut(), b.clone())?;
        for v in views.iter() {
            let ty = v.r#type().clone();
            let k = Closure::from_monadic_fn_local::<lean_types::monad::PrecheckFamily>(
                0,
                move |m, _| {
                    crate::elab::quotation::precheck::entries::precheck(m, ty.clone())
                        .map(|()| lean_obj::Obj::boxed(0))
                        .map_err(|e| e.into_obj())
                },
            );
            crate::elab::quotation::precheck::entry_with_new_locals(m, &ids, k.into_obj())?;
            ids = ids.push(slean_init::core_data::init::prelude::syntax_get_id(v.id()));
        }
    }
    let k = Closure::from_monadic_fn_local::<lean_types::monad::PrecheckFamily>(0, move |m, _| {
        crate::elab::quotation::precheck::entries::precheck(m, body.clone())
            .map(|()| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj())
    });
    crate::elab::quotation::precheck::entry_with_new_locals(m, &ids, k.into_obj())?;
    Ok(())
}

/// The constants `quoteAutoTactic` builds its `Syntax` expression from.
static QAT_CONSTS: lean_obj::LeanLazy<LArray<Expr>> = lean_obj::LeanLazy::new(|| {
    use lean_types::lean::level::{Level, LevelApi as _};
    let c = |n: &[&str], us: Vec<Level>| {
        crate::data::vocab::expr::mk_const(
            crate::elab::quot::name(n),
            lean_types::List::from_vec(us),
        )
    };
    let z = || vec![Level::zero()];
    let syntax = c(&["Lean", "Syntax"], vec![]);
    let preresolved = c(&["Lean", "Syntax", "Preresolved"], vec![]);
    LArray::from_vec(vec![
        c(&["Lean", "Syntax", "ident"], vec![]),
        c(&["Lean", "SourceInfo", "none"], vec![]),
        c(&["String", "toRawSubstring"], vec![]),
        crate::data::vocab::expr::mk_app(c(&["Array", "empty"], z()), syntax.clone()),
        c(&["Array", "push"], z()),
        c(&["Lean", "Syntax", "node"], vec![]),
        c(&["Lean", "mkAtom"], vec![]),
        crate::data::vocab::expr::mk_app(c(&["List", "nil"], z()), preresolved.clone()),
        crate::data::vocab::expr::mk_app(c(&["List", "cons"], z()), preresolved),
    ])
});

/// `quoteAutoTactic stx`: the expression of the `Syntax` value `stx` (an auto-param tactic); no
/// antiquotations, no missing syntax.
#[lean_obj::lean_export("Lean.Elab.Term.quoteAutoTactic", boxed)]
pub fn quote_auto_tactic(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: Syntax,
) -> core::result::Result<Expr, lean_types::lean::exception::Exception> {
    use lean_types::init::prelude::SyntaxView;
    let k: Vec<Expr> = QAT_CONSTS.get().iter().cloned().collect();
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    match stx.view() {
        SyntaxView::Ident {
            val, preresolved, ..
        } => {
            let s = slean_init::core_data::init::data::to_string::name::name_to_string(
                val.clone(),
                true,
            );
            // `toExpr preresolved` (`instToExprList`: `List.toExprAux` over `instToExprPreresolved`).
            let pre = crate::data::vocab::to_expr::to_expr_entries::list_to_expr_aux(
                ::lean_obj::retype(
                    crate::lean_globals::lean::to_expr::INST_TO_EXPR_PRERESOLVED
                        .get()
                        .clone(),
                ),
                &k[7],
                k[8].clone(),
                ::lean_obj::retype(preresolved.clone()),
            );
            Ok(crate::data::vocab::expr::mk_app4(
                k[0].clone(),
                k[1].clone(),
                crate::data::vocab::expr::mk_app(
                    k[2].clone(),
                    crate::data::vocab::expr::mk_str_lit(s),
                ),
                crate::data::vocab::to_expr::name_to_expr_aux(val.clone()),
                pre,
            ))
        }
        SyntaxView::Node { kind, args, .. } => {
            if crate::data::vocab::syntax::is_antiquot(&stx) {
                return core_meta_throw_error_at(
                    m,
                    &stx,
                    text("invalid auto tactic, antiquotation is not allowed"),
                );
            }
            let quoted = quote_auto_tactic_args(m, kind, args, k[3].clone(), &k[4])?;
            Ok(crate::data::vocab::expr::mk_app3(
                k[5].clone(),
                k[1].clone(),
                crate::data::vocab::to_expr::name_to_expr_aux(kind.clone()),
                quoted,
            ))
        }
        SyntaxView::Atom { val, .. } => Ok(crate::data::vocab::expr::mk_app(
            k[6].clone(),
            crate::data::vocab::expr::mk_str_lit(val.clone()),
        )),
        _ => core_meta_throw_error(m, text("invalid auto tactic, tactic is missing")),
    }
}

/// `declareTacticSyntax tactic name?`: a meta definition (named `name?`, else a fresh `_auto`
/// name) whose value is `tactic` as a `Syntax` expression, added and compiled.
#[lean_obj::lean_export("Lean.Elab.Term.declareTacticSyntax", boxed)]
pub fn declare_tactic_syntax(
    m: &mut TermM<'_>,
    tactic: Syntax,
    name_q: LOption<Name>,
) -> TermResult<Name> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionSafety,
        DefinitionVal, DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _,
    };
    crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, move |m| {
        let name = match name_q.get().cloned() {
            Some(n) => n,
            None => term_mk_aux_decl_name(m, crate::elab::quot::name(&["_auto"])),
        };
        let ty = crate::data::vocab::expr::mk_const(
            crate::elab::quot::name(&["Lean", "Syntax"]),
            lean_types::List::nil(),
        );
        let value = quote_auto_tactic(m.inner_mut().inner_mut(), tactic)?;
        let cls = crate::elab::quot::name(&["Elab", "autoParam"]);
        if crate::core::rt::trace::is_tracing_enabled_for(m.inner().inner(), &cls) {
            crate::core::rt::trace::add_trace(
                m,
                &cls,
                crate::data::vocab::message_format::of_expr_port(value.clone()),
            )?;
        }
        let decl = Declaration::defn_decl(DefinitionVal::mk(
            ConstantVal::mk(name.clone(), lean_types::List::nil(), ty),
            value,
            ReducibilityHints::opaque(),
            DefinitionSafety::Safe,
            lean_types::List::from_vec(vec![name.clone()]),
        ));
        crate::env::add_decl::add_decl(m.inner_mut().inner_mut(), decl.clone(), false)?;
        let n2 = name.clone();
        crate::elab::port_util::meta_modify_env(m.inner_mut(), move |env| {
            crate::compiler_ir::compiler::meta_attr::mark_meta(env, n2)
        });
        crate::env::core_m_ops::compile_decl(m.inner_mut().inner_mut(), decl, true)?;
        Ok(name)
    })
}

// ---------------------------------------------------------------------------------------------
// This module's call-site specializations that Rust calls, ported as the
// symbols themselves (every caller then reaches Rust), with the `TermElabM` helpers behind them.

/// `withLocalDecl n bi type k kind` at `TermElabM` (`map1MetaM` over `withLocalDeclImp`): `k`
/// runs inside `MetaM`'s scope on the same term context and state cell.
pub(crate) fn term_with_local_decl<T>(
    m: &mut TermM<'_>,
    n: Name,
    bi: lean_types::lean::expr::BinderInfo,
    ty: Expr,
    kind: u8,
    k: impl FnOnce(&mut TermM<'_>, Expr) -> TermResult<T>,
) -> TermResult<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = m.ctx().clone();
    let r = m.state_ref();
    crate::meta::scoped::with_local_decl_imp(m.inner_mut(), n, bi, ty, kind, |mm, x| {
        lean_obj::monad::Layer::with_state_ref(&ctx, &r, mm.reborrow(), |t| k(t, x))
    })
}

/// `withLetDecl n type val k nondep kind` at `TermElabM` (`map1MetaM` over `withLetDeclImp`).
pub(crate) fn term_with_let_decl<T>(
    m: &mut TermM<'_>,
    n: Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
    kind: u8,
    k: impl FnOnce(&mut TermM<'_>, Expr) -> TermResult<T>,
) -> TermResult<T> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::monad::MonadHandle as _;
    let ctx = m.ctx().clone();
    let r = m.state_ref();
    m.inner_mut()
        .with_let_decl(n, ty, val, nondep, kind, |mm, x| {
            lean_obj::monad::Layer::with_state_ref(&ctx, &r, mm.reborrow(), |t| k(t, x))
        })
}

/// `mkFreshBinderName` at `TermElabM` (`CoreM`'s quotation instance): `x` with a fresh macro
/// scope of the core state's counter, under the quotation context.
pub(crate) fn term_mk_fresh_binder_name(m: &mut TermM<'_>) -> Name {
    crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, |m| {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        let cold = m.inner().inner().ctx().to_cold().clone();
        slean_init::core_data::init::prelude::add_macro_scope(
            cold.quot_context().clone(),
            slean_init::core_data::init::prelude::name_mk_simple(LString::new("x")),
            cold.curr_macro_scope().clone(),
        )
    })
}

/// `mkFreshIdent ref canonical` at `TermElabM`: an identifier for a fresh binder name, its source
/// information from `ref`.
pub(crate) fn term_mk_fresh_ident(m: &mut TermM<'_>, r: &Syntax, canonical: bool) -> TSyntax {
    let n = term_mk_fresh_binder_name(m);
    slean_init::core_data::init::meta::defs::mk_ident_from(r, n, canonical)
}

/// [`mk_fresh_ident_spec`] with typed views (spec 016: Rust callers call it directly).
pub fn mk_fresh_ident_typed(
    m: &mut TermM<'_>,
    r: &lean_types::init::prelude::Syntax,
    canonical: bool,
) -> TermResult<lean_types::init::prelude::Syntax> {
    mk_fresh_ident_spec(m, lean_obj::Value::as_obj(r), u8::from(canonical))
        .map(lean_obj::Value::from_obj)
}

/// [`mk_fresh_fvar_id_spec`] with typed views (spec 016).
pub fn mk_fresh_fvar_id_typed(m: &mut TermM<'_>) -> TermResult<lean_types::lean::expr::FVarId> {
    mk_fresh_fvar_id_spec(m).map(lean_obj::Value::from_obj)
}

/// [`with_let_decl_spec`] with typed views (spec 016).
pub fn with_let_decl_typed(
    m: &mut TermM<'_>,
    name: lean_types::init::prelude::Name,
    ty: lean_types::lean::expr::Expr,
    val: lean_types::lean::expr::Expr,
    k: Obj,
    nondep: bool,
    kind: u8,
) -> TermResult<Obj> {
    with_let_decl_spec(
        m,
        lean_obj::Value::into_obj(name),
        lean_obj::Value::into_obj(ty),
        lean_obj::Value::into_obj(val),
        k,
        u8::from(nondep),
        kind,
    )
}

/// `mkFreshIdent` specialized at `expandBinderIdent` (`TermElabM`): [`term_mk_fresh_ident`].
#[lean_obj::lean_export(
    "Lean.Elab.Term.mkFreshIdent._at_._private.Lean.Elab.Binders.0.Lean.Elab.Term.expandBinderIdent.spec_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn mk_fresh_ident_spec(m: &mut TermM<'_>, r: &Obj, canonical: u8) -> TermResult<Obj> {
    Ok(term_mk_fresh_ident(m, Syntax::cast_ref(r), canonical != 0).into_obj())
}

/// `mkFreshFVarId` specialized at `FunBinders.elabFunBinderViews` (`TermElabM`): `CoreM`'s name
/// generator.
#[lean_obj::lean_export(
    "Lean.mkFreshFVarId._at_._private.Lean.Elab.Binders.0.Lean.Elab.Term.FunBinders.elabFunBinderViews.spec_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn mk_fresh_fvar_id_spec(m: &mut TermM<'_>) -> TermResult<Obj> {
    use crate::meta::basic::MetaOps as _;
    Ok(m.inner_mut().mk_fresh_fvar_id().into_obj())
}

/// `withLocalDecl` specialized at `checkLocalInstanceParameters` (`TermElabM`, its `_redArg`):
/// [`term_with_local_decl`] with `k` a compiled continuation.
#[lean_obj::lean_export(
    "Lean.Meta.withLocalDecl._at_._private.Lean.Elab.Binders.0.Lean.Elab.Term.checkLocalInstanceParameters.spec_0._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn with_local_decl_spec(
    m: &mut TermM<'_>,
    name: Obj,
    bi: u8,
    ty: Obj,
    k: Obj,
    kind: u8,
) -> TermResult<Obj> {
    term_with_local_decl(
        m,
        Name::from_obj(name),
        lean_types::lean::expr::BinderInfo::from_repr(bi),
        Expr::from_obj(ty),
        kind,
        |t, x| {
            Closure::from_obj(k)
                .call(t, vec![x.into_obj()])
                .map_err(Exception::from_obj)
        },
    )
}

/// `withLetDecl` specialized at `elabLetDeclAux` (`TermElabM`, its `_redArg`):
/// [`term_with_let_decl`] with `k` a compiled continuation.
#[lean_obj::lean_export(
    "Lean.Meta.withLetDecl._at_.Lean.Elab.Term.elabLetDeclAux.spec_4._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn with_let_decl_spec(
    m: &mut TermM<'_>,
    name: Obj,
    ty: Obj,
    val: Obj,
    k: Obj,
    nondep: u8,
    kind: u8,
) -> TermResult<Obj> {
    term_with_let_decl(
        m,
        Name::from_obj(name),
        Expr::from_obj(ty),
        Expr::from_obj(val),
        nondep != 0,
        kind,
        |t, x| {
            Closure::from_obj(k)
                .call(t, vec![x.into_obj()])
                .map_err(Exception::from_obj)
        },
    )
}

/// `throwErrorAt ref msg` at `CoreM` or `MetaM` (their `AddErrorMessageContext`: the message
/// context only, partial or full): `ref` when it has a position, else the current reference.
fn core_meta_throw_error_at<'a, H: crate::core::rt::trace::TraceM<'a>, T>(
    h: &mut H,
    r: &Syntax,
    msg: MessageData,
) -> TermResult<T> {
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    let current = h.trace_core().ctx().r#ref().clone();
    let r = slean_init::core_data::init::prelude::replace_ref(r, &current);
    let msg = h.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `throwError msg` at `CoreM` or `MetaM`.
fn core_meta_throw_error<'a, H: crate::core::rt::trace::TraceM<'a>, T>(
    h: &mut H,
    msg: MessageData,
) -> TermResult<T> {
    use lean_types::lean::core_m::ContextApi as _;
    let current = h.trace_core().ctx().r#ref().clone();
    core_meta_throw_error_at(h, &current, msg)
}

/// `quoteAutoTactic`'s loop over a node's arguments: each quoted and pushed (`Array.push`) onto
/// the array expression, an antiquotation splice in a `null` node refused.
fn quote_auto_tactic_args(
    m: &mut lean_types::monad::CoreM<'_>,
    kind: &Name,
    args: &LArray<Syntax>,
    init: Expr,
    push: &Expr,
) -> TermResult<Expr> {
    let ty = crate::data::vocab::expr::mk_const(
        crate::elab::quot::name(&["Lean", "Syntax"]),
        lean_types::List::nil(),
    );
    let null_kind = slean_init::lean_globals::init::prelude::NULL_KIND.get();
    let mut acc = init;
    for arg in args.iter() {
        if name_beq(kind, null_kind)
            && (crate::data::vocab::syntax::is_antiquot_suffix_splice(arg)
                || crate::data::vocab::syntax::is_antiquot_splice(arg))
        {
            return core_meta_throw_error_at(
                m,
                arg,
                text("invalid auto tactic, antiquotation is not allowed"),
            );
        }
        let quoted = quote_auto_tactic(m, arg.clone())?;
        acc = crate::data::vocab::expr::mk_app3(push.clone(), ty.clone(), acc, quoted);
    }
    Ok(acc)
}

/// `mkAuxDeclName kind` at `TermElabM` (`CoreM`'s declaration name generator): a name unique in
/// the environment, the generator advanced.
pub(crate) fn term_mk_aux_decl_name(m: &mut TermM<'_>, kind: Name) -> Name {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().inner().env().clone();
    let ngen = m.inner().inner().with_state(|s| s.aux_decl_n_gen().clone());
    let p = crate::env::core_m_ops::mk_unique_name(env, ngen, kind);
    let (n, ngen) = (p.fst().clone(), p.snd().clone());
    m.inner_mut()
        .inner_mut()
        .state()
        .update(|s| s.with_aux_decl_n_gen(ngen));
    n
}

/// `forallBoundedTelescope type maxFVars? k cleanupAnnotations whnfType` at `TermElabM`
/// (`map2MetaM` over `forallBoundedTelescopeImp`): `k` runs inside `MetaM`'s telescope on the same
/// term context and state cell.
pub(crate) fn term_forall_bounded_telescope<T>(
    m: &mut TermM<'_>,
    ty: Expr,
    max_fvars: Option<usize>,
    cleanup: bool,
    whnf_type: bool,
    k: impl FnOnce(&mut TermM<'_>, LArray<Expr>, Expr) -> TermResult<T>,
) -> TermResult<T> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::monad::MonadHandle as _;
    let ctx = m.ctx().clone();
    let r = m.state_ref();
    m.inner_mut()
        .forall_telescope_reducing_aux(ty, max_fvars, cleanup, whnf_type, |mm, xs, b| {
            let xs = LArray::from_vec(xs.to_vec());
            lean_obj::monad::Layer::with_state_ref(&ctx, &r, mm.reborrow(), |t| k(t, xs, b))
        })
}

/// `withMacroExpansion beforeStx afterStx x` at `TermElabM`: `x` with the expansion pushed on the
/// macro stack (`withPushMacroExpansionStack`), under a macro expansion info node
/// (`withMacroExpansionInfo`, the local context `x` ran in).
pub(crate) fn term_with_macro_expansion<T>(
    m: &mut TermM<'_>,
    before: Syntax,
    after: Syntax,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    use lean_types::lean::elab::info_tree::types::{
        Info, InfoApi as _, MacroExpansionInfo, MacroExpansionInfoApi as _,
    };
    use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi as _};
    use lean_types::lean::meta::basic::ContextApi as _;
    let lctx = m.inner().ctx().lctx().clone();
    let (b2, a2) = (before.clone(), after.clone());
    crate::elab::info_tree::main::with_info_context(
        m,
        move |m| {
            let c = m.ctx().clone();
            let stack =
                lean_types::List::cons(MacroStackElem::mk(before, after), c.macro_stack().clone());
            let c = c.with_macro_stack(stack);
            m.with_ctx(&c, |m| x(m))
        },
        move |_| {
            Ok(Info::of_macro_expansion_info(MacroExpansionInfo::mk(
                lctx, b2, a2,
            )))
        },
    )
}

/// `PrecheckM`'s `liftMacroM` context: `ReaderT Precheck.Context TermElabM` lifts every
/// instance `liftMacroM` reads from `TermElabM`, so each read forwards to that layer.
impl crate::elab::util::MacroLiftM for lean_types::monad::PrecheckM<'_> {
    fn macro_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        self.inner_mut().macro_env()
    }
    fn macro_options(&mut self) -> lean_types::lean::data::options::Options {
        self.inner_mut().macro_options()
    }
    fn macro_curr_namespace(&mut self) -> Name {
        self.inner_mut().macro_curr_namespace()
    }
    fn macro_open_decls(
        &mut self,
    ) -> lean_types::List<lean_types::lean::data::open_decl::OpenDecl> {
        self.inner_mut().macro_open_decls()
    }
    fn macro_ref(&mut self) -> Syntax {
        self.inner_mut().macro_ref()
    }
    fn macro_curr_macro_scope(&mut self) -> lean_obj::Nat {
        self.inner_mut().macro_curr_macro_scope()
    }
    fn macro_quot_context(&mut self) -> Name {
        self.inner_mut().macro_quot_context()
    }
    fn macro_rec_depth(&mut self) -> lean_obj::Nat {
        self.inner_mut().macro_rec_depth()
    }
    fn macro_max_rec_depth(&mut self) -> lean_obj::Nat {
        self.inner_mut().macro_max_rec_depth()
    }
    fn next_macro_scope(&mut self) -> lean_obj::Nat {
        self.inner_mut().next_macro_scope()
    }
    fn set_next_macro_scope(&mut self, n: lean_obj::Nat) {
        self.inner_mut().set_next_macro_scope(n)
    }
    fn macro_error_at(
        &mut self,
        r: Syntax,
        msg: lean_types::lean::message::MessageData,
    ) -> lean_types::lean::exception::Exception {
        self.inner_mut().macro_error_at(r, msg)
    }
    fn macro_record_extra_mod_use(
        &mut self,
        decl_name: Name,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        self.inner_mut().macro_record_extra_mod_use(decl_name)
    }
    fn macro_trace(
        &mut self,
        cls: Name,
        msg: lean_types::lean::message::MessageData,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        self.inner_mut().macro_trace(cls, msg)
    }
}

/// [`elab_binders_ex`] at the result's view, for Rust callers holding typed views (spec 016
/// FR54: Rust callers call it directly; the export keeps the `Obj` signature).
pub fn elab_binders_ex_as<T: Value>(
    m: &mut TermM<'_>,
    binders: LArray<Syntax>,
    k: Obj,
) -> TermResult<T> {
    elab_binders_ex(m, binders, k).map(T::from_obj)
}
