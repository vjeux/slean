//! Port of Lean v4.37.0's `src/Lean/Elab/MutualDef.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the header checks of mutual definitions and their helpers. Header and body elaboration,
//! the closure computation and `elabMutualDef` stay compiled for now.

use crate::elab::def_view::{def_kind_is_example, def_kind_is_theorem};
use crate::elab::options::name_of;
use lean_obj::closure::Closure;
use lean_obj::{HashEq, LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::decl_modifiers::{Modifiers, ModifiersApi};
use lean_types::lean::elab::def_view::{DefKind, DefView, DefViewApi, DefViewElabHeaderDataApi};
use lean_types::lean::elab::mutual_def::{DefViewElabHeader, DefViewElabHeaderApi};
use lean_types::lean::exception::{Exception, ExceptionApi, ExceptionView};
use lean_types::lean::expr::Expr;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

type Result<T> = core::result::Result<T, Exception>;

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn throw_error<T>(m: &mut TermM<'_>, msg: &str) -> Result<T> {
    crate::elab::term::term_elab_m::throw_error_spec(m, text(msg))
        .map(|_| unreachable!("throwError returns no value"))
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

static INFER_DEF_TYPE_FAILED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["lean", "inferDefTypeFailed"]));
static OF_NAT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["OfNat"]));
static OF_NAT_OF_NAT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["OfNat", "ofNat"]));
static NAT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Nat"]));

/// `checkModifiers m₁ m₂`: mutual definitions agree on `unsafe`, `noncomputable` and `partial`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.checkModifiers", boxed)]
pub fn check_modifiers(m: &mut TermM<'_>, m1: &Modifiers, m2: &Modifiers) -> Result<()> {
    use crate::elab::decl_modifiers::{modifiers_is_noncomputable, modifiers_is_partial};
    if m1.is_unsafe() != m2.is_unsafe() {
        return throw_error(m, "cannot mix unsafe and safe definitions");
    }
    if modifiers_is_noncomputable(m1) != modifiers_is_noncomputable(m2) {
        return throw_error(m, "cannot mix computable and non-computable definitions");
    }
    if modifiers_is_partial(m1) != modifiers_is_partial(m2) {
        return throw_error(m, "cannot mix partial and non-partial definitions");
    }
    Ok(())
}

/// `checkKinds k₁ k₂`: mutual definitions are all examples, all theorems, or neither.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.checkKinds", boxed, repr(x0 = u8, x1 = u8))]
pub fn check_kinds(m: &mut TermM<'_>, k1: DefKind, k2: DefKind) -> Result<()> {
    if def_kind_is_example(k1) != def_kind_is_example(k2) {
        return throw_error(m, "cannot mix examples and definitions");
    }
    if def_kind_is_theorem(k1) != def_kind_is_theorem(k2) {
        return throw_error(m, "cannot mix theorems and definitions");
    }
    Ok(())
}

fn list_name_beq(a: &List<Name>, b: &List<Name>) -> bool {
    let (va, vb): (Vec<&Name>, Vec<&Name>) = (a.iter().collect(), b.iter().collect());
    va.len() == vb.len() && va.iter().zip(vb.iter()).all(|(x, y)| name_beq(x, y))
}

/// `check prevHeaders newHeader`: the new header's modifiers are valid and agree with the first
/// header's.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.check", boxed)]
pub fn check(
    m: &mut TermM<'_>,
    prev_headers: &LArray<DefViewElabHeader>,
    new_header: &DefViewElabHeader,
) -> Result<()> {
    use crate::elab::decl_modifiers::{
        modifiers_is_meta, modifiers_is_noncomputable, modifiers_is_partial,
    };
    let view = new_header.to_def_view();
    let (kind, mods) = (view.kind(), view.modifiers());
    let thm = def_kind_is_theorem(kind);
    if thm && mods.is_unsafe() {
        return throw_error(m, "'unsafe' theorems are not allowed");
    }
    if thm && modifiers_is_partial(mods) {
        return throw_error(
            m,
            "'partial' theorems are not allowed, 'partial' is a code generation directive",
        );
    }
    if thm && modifiers_is_meta(mods) {
        return throw_error(
            m,
            "'meta' theorems are not allowed, 'meta' is a code generation directive",
        );
    }
    if thm && modifiers_is_noncomputable(mods) {
        return throw_error(
            m,
            "'theorem' subsumes 'noncomputable', code is not generated for theorems",
        );
    }
    if modifiers_is_noncomputable(mods) && modifiers_is_partial(mods) {
        return throw_error(m, "'noncomputable partial' is not allowed");
    }
    if modifiers_is_partial(mods) && mods.is_unsafe() {
        return throw_error(m, "'unsafe' subsumes 'partial'");
    }
    let Some(first) = prev_headers.get(0) else {
        return Ok(());
    };
    let r = (|| -> Result<()> {
        if !list_name_beq(
            new_header.to_def_view_elab_header_data().level_names(),
            first.to_def_view_elab_header_data().level_names(),
        ) {
            return throw_error(m, "universe parameters mismatch");
        }
        check_modifiers(m, mods, first.to_def_view().modifiers())?;
        check_kinds(m, kind, first.to_def_view().kind())
    })();
    lean_obj::except::try_catch(
        m,
        |_| r,
        |_, ex| match ex.view() {
            ExceptionView::Error { r#ref, msg } => Err(Exception::error(
                r#ref.clone(),
                MessageData::compose(
                    text("invalid mutually recursive definitions, "),
                    msg.clone(),
                ),
            )),
            _ => Err(ex),
        },
    )
}

/// `registerFailedToInferDefTypeInfo type view`: the error to report if the declaration's type
/// stays a metavariable.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.registerFailedToInferDefTypeInfo", boxed, red_arg(x0 borrowed, x1, x3 borrowed, void), red_arg_boxed)]
pub fn register_failed_to_infer_def_type_info(
    m: &mut TermM<'_>,
    r#type: &Expr,
    view: DefView,
) -> Result<()> {
    let r#ref = match view.type_q().get() {
        Some(t) => t.clone(),
        None => match view.kind() {
            DefKind::Example => slean_init::core_data::init::prelude::syntax_get_arg(
                view.r#ref(),
                &Nat::from_u64(0),
            ),
            DefKind::Instance => slean_init::core_data::init::prelude::syntax_get_arg(
                view.r#ref(),
                &Nat::from_u64(1),
            ),
            _ => view.decl_id().clone(),
        },
    };
    let decl = || crate::data::vocab::message_format::of_syntax(view.decl_id().clone());
    let quoted =
        |pre: &str| MessageData::compose(MessageData::compose(text(pre), decl()), text("`"));
    let msg = match view.kind() {
        DefKind::Example => text("example"),
        DefKind::Instance => {
            let original = matches!(
                slean_init::core_data::init::prelude::syntax_get_head_info(view.decl_id()).view(),
                lean_types::init::prelude::SourceInfoView::Original { .. }
            );
            if original {
                quoted("instance `")
            } else {
                text("instance")
            }
        }
        DefKind::Theorem => quoted("theorem `"),
        _ => quoted("definition `"),
    };
    let msg = crate::data::vocab::message::tag_with_error_name(
        MessageData::compose(text("Failed to infer type of "), msg),
        INFER_DEF_TYPE_FAILED.get().clone(),
    );
    crate::elab::term::term_elab_m::register_custom_error_if_mvar(m, r#type, r#ref, msg)
}

/// `isMultiConstant? views` / `isExampleParams? views`: the binder names of a single `kind`
/// declaration whose binders are all identifiers.
fn single_with_ident_binders(views: &LArray<DefView>, kind: DefKind) -> LOption<List<Name>> {
    if views.len() != 1 {
        return LOption::none();
    }
    let v = views.get(0).expect("one view");
    let args = slean_init::core_data::init::prelude::syntax_get_args(v.binders());
    if v.kind() == kind
        && args.len() > 0
        && args
            .iter()
            .all(slean_init::core_data::init::prelude::syntax_is_ident)
    {
        LOption::some(List::from_vec(
            args.iter()
                .map(slean_init::core_data::init::prelude::syntax_get_id)
                .collect(),
        ))
    } else {
        LOption::none()
    }
}

/// `isMultiConstant? views`: `opaque a b c : T` read as three binders.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.isMultiConstant?",
    boxed
)]
pub fn is_multi_constant_q(views: &LArray<DefView>) -> LOption<List<Name>> {
    single_with_ident_binders(views, DefKind::Opaque)
}

/// `isExampleParams? views`: `example a b c : T := v` read as three binders.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.isExampleParams?",
    boxed
)]
pub fn is_example_params_q(views: &LArray<DefView>) -> LOption<List<Name>> {
    single_with_ident_binders(views, DefKind::Example)
}

/// `cleanupOfNat type`: `OfNat T (OfNat.ofNat Nat n ..)` becomes `OfNat T n` (for instance types).
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.cleanupOfNat", boxed)]
pub fn cleanup_of_nat(m: &mut MetaM<'_>, r#type: Expr) -> Result<Expr> {
    use crate::meta::transform::Step;
    let mut pre = |m: &mut MetaM<'_>, e: &Expr| -> Result<Step> {
        let e = e.clone();
        {
            let cont = || Step::Continue(None);
            if !crate::data::vocab::expr::is_app_of_arity(&e, OF_NAT.get(), Nat::from_u64(2)) {
                return Ok(cont());
            }
            let arg = crate::meta::basic_misc::exports::instantiate_mvars_profiling(
                m,
                crate::data::vocab::expr::app_arg_bang(&e),
            )?;
            if !crate::data::vocab::expr::is_app_of_arity(
                &arg,
                OF_NAT_OF_NAT.get(),
                Nat::from_u64(3),
            ) {
                return Ok(cont());
            }
            let arg_args = crate::data::vocab::expr::get_app_args(arg);
            let a0 = arg_args
                .get(0)
                .cloned()
                .expect("OfNat.ofNat has three arguments");
            if !crate::data::vocab::expr::is_const_of(&a0, NAT.get()) {
                return Ok(cont());
            }
            let a1 = arg_args
                .get(1)
                .cloned()
                .expect("OfNat.ofNat has three arguments");
            let e_new =
                crate::data::vocab::expr::mk_app(crate::data::vocab::expr::app_fn_bang(&e), a1);
            Ok(Step::Done(e_new))
        }
    };
    let mut post = crate::meta::transform::meta_done;
    crate::meta::transform::transform(m, &r#type, &mut pre, &mut post, false, false)
}

/// `isExample views`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.isExample", boxed)]
pub fn is_example(views: &LArray<DefView>) -> bool {
    views.iter().any(|v| def_kind_is_example(v.kind()))
}

/// `isTheorem views`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.isTheorem", boxed)]
pub fn is_theorem(views: &LArray<DefView>) -> bool {
    views.iter().any(|v| def_kind_is_theorem(v.kind()))
}

/// `getAllUserLevelNames headers`: the first header's universe names (they all agree).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.getAllUserLevelNames",
    boxed
)]
pub fn get_all_user_level_names(headers: &LArray<DefViewElabHeader>) -> List<Name> {
    match headers.get(0) {
        Some(h) => h.to_def_view_elab_header_data().level_names().clone(),
        None => List::nil(),
    }
}

static SORRY_AX: LeanLazy<Name> = LeanLazy::new(|| name_of(&["sorryAx"]));

/// `useProofAsSorry k`: a theorem's proof is replaced by `sorry` under `debug.proofAsSorry` (when
/// `sorryAx` exists).
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.useProofAsSorry", boxed, repr(x0 = u8))]
pub fn use_proof_as_sorry(m: &mut lean_types::monad::CoreM<'_>, k: DefKind) -> Result<bool> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::data::options::OptionApi as _;
    if def_kind_is_theorem(k) {
        let opts = crate::env::core_m_ops::checked_options(m.ctx());
        let decl = crate::lean_globals::lean::elab::mutual_def::PROOF_AS_SORRY.get();
        if crate::elab::options::get_bool_option(&opts, decl.name(), decl.def_value().get()) {
            let env = m.with_state(|s| s.env().clone());
            if crate::env::environment::contains(env, SORRY_AX.get().clone(), false) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

use lean_types::lean::elab::term::term_elab_m::{LetRecToLift, LetRecToLiftApi};

fn header_type(h: &DefViewElabHeader) -> Expr {
    h.to_def_view_elab_header_data().r#type().clone()
}

/// `withFunLocalDecls.loop headers k i fvars`: an auxiliary declaration for each recursive header
/// from `i` on, then `k`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.withFunLocalDecls.loop", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn with_fun_local_decls_loop(
    m: &mut TermM<'_>,
    headers: LArray<DefViewElabHeader>,
    k: Obj,
    i: Nat,
    fvars: LArray<Expr>,
) -> Result<Obj> {
    let (mut i, fvars) = (i, fvars);
    loop {
        let Some(header) = i.to_u64().and_then(|j| headers.get(j as usize)).cloned() else {
            return Closure::cast_ref(&k)
                .call(m, vec![fvars.into_obj()])
                .map_err(Exception::from_obj);
        };
        if crate::elab::decl_modifiers::modifiers_is_nonrec(header.to_def_view().modifiers()) {
            i = i.add(&Nat::from_u64(1));
            continue;
        }
        let data = header.to_def_view_elab_header_data();
        let (headers2, k2, next, fvars2) = (
            headers.clone(),
            k.clone(),
            i.add(&Nat::from_u64(1)),
            fvars.clone(),
        );
        // `withAuxDecl shortDeclName type declName fun fvar => loop (i+1) (fvars.push fvar)`: the
        // continuation under the Meta context slean-meta's `withAuxDeclImp` gives its own
        let (cap, _scope_cap) = crate::elab::scoped::scoped_monadic_fn::<
            lean_types::monad::MetaFamily,
        >(1, |mm, args| {
            let x = args
                .into_iter()
                .next()
                .expect("the auxiliary declaration's variable");
            Ok(lean_types::Prod::new(mm.ctx().clone(), Expr::from_obj(x)).into_obj())
        });
        let p = lean_types::Prod::<lean_types::lean::meta::basic::Context, Expr>::from_obj(
            crate::meta::scoped::exports::with_aux_decl_imp(
                m.inner_mut(),
                data.short_decl_name().clone(),
                data.r#type().clone(),
                data.decl_name().clone(),
                cap.into_obj(),
            )?,
        );
        let (ctx, fvar) = (p.fst().clone(), p.snd().clone());
        return crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, |m| {
            with_fun_local_decls_loop(m, headers2, k2, next, fvars2.push(fvar))
        });
    }
}

/// `withFunLocalDecls headers k`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.withFunLocalDecls", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_fun_local_decls(
    m: &mut TermM<'_>,
    headers: LArray<DefViewElabHeader>,
    k: Obj,
) -> Result<Obj> {
    with_fun_local_decls_loop(m, headers, k, Nat::from_u64(0), LArray::new())
}

/// `instantiateMVarsAtHeader header`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.instantiateMVarsAtHeader", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn instantiate_mvars_at_header(
    m: &mut TermM<'_>,
    header: DefViewElabHeader,
) -> Result<DefViewElabHeader> {
    let t = crate::meta::basic_misc::exports::instantiate_mvars_profiling(
        m.inner_mut(),
        header_type(&header),
    )?;
    let data = header.to_def_view_elab_header_data().clone().with_type(t);
    Ok(header.with_to_def_view_elab_header_data(data))
}

/// `instantiateMVarsAtLetRecToLift toLift`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.instantiateMVarsAtLetRecToLift", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn instantiate_mvars_at_let_rec_to_lift(
    m: &mut TermM<'_>,
    to_lift: LetRecToLift,
) -> Result<LetRecToLift> {
    let t = crate::meta::basic_misc::exports::instantiate_mvars_profiling(
        m.inner_mut(),
        to_lift.r#type().clone(),
    )?;
    let v = crate::meta::basic_misc::exports::instantiate_mvars_profiling(
        m.inner_mut(),
        to_lift.val().clone(),
    )?;
    Ok(to_lift.with_type(t).with_val(v))
}

fn fvar_id_beq(a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId) -> bool {
    use lean_types::lean::expr::FVarIdApi;
    name_beq(a.name(), b.name())
}

/// `typeHasRecFun type funFVars letRecsToLift`: a function being defined that occurs in `type`
/// (the first one `Expr.find?` meets).
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.typeHasRecFun", boxed)]
pub fn type_has_rec_fun(
    r#type: &Expr,
    fun_fvars: LArray<Expr>,
    let_recs_to_lift: List<LetRecToLift>,
) -> LOption<lean_types::lean::expr::FVarId> {
    use lean_types::lean::expr::ExprView;
    let (p, _scope_p) = crate::elab::scoped::scoped_fn(1, move |args| {
        let e = Expr::cast_ref(&args[0]);
        let hit = match e.view() {
            ExprView::Fvar { fvar_id } => {
                fun_fvars
                    .iter()
                    .any(|f| slean_leanobj::expr_eq::expr_eqv(f, e))
                    || let_recs_to_lift
                        .iter()
                        .any(|t| fvar_id_beq(t.fvar_id(), fvar_id))
            }
            _ => false,
        };
        Obj::boxed(hit as usize)
    });
    match slean_leanobj::for_each::find_expr(::lean_obj::retype_ref(p.as_obj()), r#type)
        .get()
        .map(|e| e.view())
    {
        Some(ExprView::Fvar { fvar_id }) => LOption::some(fvar_id.clone()),
        _ => LOption::none(),
    }
}

/// `getFunName fvarId letRecsToLift`: the user name of the function `fvarId` stands for.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.getFunName", boxed)]
pub fn get_fun_name(
    m: &mut TermM<'_>,
    fvar_id: &lean_types::lean::expr::FVarId,
    let_recs_to_lift: &List<LetRecToLift>,
) -> Result<Name> {
    let fvar_id = fvar_id.clone();
    if let Some(decl) =
        crate::meta::meta_basic::exports::fvar_id_find_decl_q(m.inner_mut(), fvar_id.clone())?.get()
    {
        return Ok(crate::data::vocab::local_context::user_name(decl));
    }
    match let_recs_to_lift
        .iter()
        .find(|t| fvar_id_beq(t.fvar_id(), &fvar_id))
    {
        Some(t) => Ok(t.short_decl_name().clone()),
        None => throw_error(m, "unknown function"),
    }
}

/// `checkLetRecsToLiftTypes funVars letRecsToLift`: no `let rec` type mentions a function being
/// defined.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.checkLetRecsToLiftTypes",
    boxed
)]
pub fn check_let_recs_to_lift_types(
    m: &mut TermM<'_>,
    fun_vars: LArray<Expr>,
    let_recs_to_lift: List<LetRecToLift>,
) -> Result<()> {
    for to_lift in let_recs_to_lift.iter() {
        if let Some(fvar_id) =
            type_has_rec_fun(to_lift.r#type(), fun_vars.clone(), let_recs_to_lift.clone())
                .get()
                .cloned()
        {
            let fn_name = get_fun_name(m, &fvar_id, &let_recs_to_lift)?;
            let msg = MessageData::compose(
                MessageData::compose(
                    text("invalid type in `let rec`, it uses `"),
                    crate::data::vocab::message::message_of_name(fn_name),
                ),
                text("` which is being defined simultaneously"),
            );
            let r = to_lift.r#ref().clone();
            return crate::elab::term::term_elab_m::with_ref(m, &r, |m| {
                crate::elab::term::term_elab_m::throw_error_spec(m, msg)
                    .map(|_| unreachable!("throwError returns no value"))
            });
        }
    }
    Ok(())
}

/// `removeUnusedVars vars headers values toLift`: the section variables the headers, values and
/// `let rec`s use (transitively through types), and the local context without the others.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.removeUnusedVars", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x3, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn remove_unused_vars(
    m: &mut TermM<'_>,
    vars: &LArray<Expr>,
    headers: &LArray<DefViewElabHeader>,
    values: &LArray<Expr>,
    to_lift: List<LetRecToLift>,
) -> Result<
    lean_types::Prod<
        lean_types::lean::local_context::LocalContext,
        lean_types::Prod<LArray<lean_types::lean::metavar_context::LocalInstance>, LArray<Expr>>,
    >,
> {
    // `collectUsed`: `Expr.collectFVars` instantiates metavariables first.
    let mut used = crate::meta::imports::collect_fvars_state_default();
    let collect = |m: &mut TermM<'_>,
                   used: &mut lean_types::lean::util::collect_f_vars::State,
                   e: Expr|
     -> Result<()> {
        let e = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
            m, e,
        )?);
        *used = crate::data::util::collect_fvars::collect_fvars(used.clone(), e);
        Ok(())
    };
    for h in headers.iter() {
        collect(m, &mut used, header_type(h))?;
    }
    for v in values.iter() {
        collect(m, &mut used, v.clone())?;
    }
    for t in to_lift.iter() {
        collect(m, &mut used, t.r#type().clone())?;
        collect(m, &mut used, t.val().clone())?;
    }
    crate::meta::collect_fvars::exports::remove_unused(m.inner_mut(), vars, used)
}

/// `withUsed vars headers values toLift k`: `k` on the used section variables, in the local
/// context without the unused ones.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.withUsed", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn with_used(
    m: &mut TermM<'_>,
    vars: &LArray<Expr>,
    headers: &LArray<DefViewElabHeader>,
    values: &LArray<Expr>,
    to_lift: List<LetRecToLift>,
    k: Obj,
) -> Result<Obj> {
    use lean_types::ProdApi;
    let r = remove_unused_vars(m, vars, headers, values, to_lift)?;
    let (lctx, insts, vars) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let ctx = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(m.inner().ctx().clone(), lctx),
        insts,
    );
    crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, move |m| {
        Closure::cast_ref(&k)
            .call(m, vec![vars.into_obj()])
            .map_err(Exception::from_obj)
    })
}

/// `MutualClosure.getKindForLetRecs mainHeaders`: theorems' `let rec`s are theorems.
#[lean_obj::lean_export("Lean.Elab.Term.MutualClosure.getKindForLetRecs", boxed, ret_repr = u8)]
pub fn get_kind_for_let_recs(main_headers: &LArray<DefViewElabHeader>) -> DefKind {
    if main_headers
        .iter()
        .any(|h| def_kind_is_theorem(h.to_def_view().kind()))
    {
        DefKind::Theorem
    } else {
        DefKind::Def
    }
}

// ---------------------------------------------------------------------------------------------
// `MutualClosure`: the definitions' pre-definitions.

/// `MutualClosure.getModifiersForLetRecs mainHeaders`: the `let rec`s' modifiers: noncomputable,
/// meta, partial or unsafe when any main definition is.
#[lean_obj::lean_export("Lean.Elab.Term.MutualClosure.getModifiersForLetRecs", boxed)]
pub fn get_modifiers_for_let_recs(main_headers: &LArray<DefViewElabHeader>) -> Modifiers {
    use lean_types::lean::elab::decl_modifiers::{ComputeKind, RecKind, Visibility};
    let mods: Vec<Modifiers> = main_headers
        .iter()
        .map(|h| h.to_def_view().modifiers().clone())
        .collect();
    let compute_kind = if mods
        .iter()
        .any(|m| m.compute_kind() == ComputeKind::Noncomputable)
    {
        ComputeKind::Noncomputable
    } else if mods.iter().any(|m| m.compute_kind() == ComputeKind::Meta) {
        ComputeKind::Meta
    } else {
        ComputeKind::Regular
    };
    let rec_kind = if mods.iter().any(|m| m.rec_kind() == RecKind::Partial) {
        RecKind::Partial
    } else {
        RecKind::Default
    };
    let is_unsafe = mods.iter().any(|m| m.is_unsafe());
    Modifiers::mk(
        lean_types::init::prelude::TSyntax::from_obj(
            lean_types::init::prelude::Syntax::missing().into_obj(),
        ),
        LOption::none(),
        Visibility::Regular,
        false,
        compute_kind,
        rec_kind,
        is_unsafe,
        LArray::new(),
    )
}

/// `MutualClosure.pushMain preDefs sectionVars mainHeaders mainVals`: a pre-definition per main
/// definition, abstracted over the section variables (a theorem's type checked to be a
/// proposition).
#[lean_obj::lean_export("Lean.Elab.Term.MutualClosure.pushMain", boxed)]
pub fn push_main(
    m: &mut TermM<'_>,
    pre_defs: LArray<lean_types::lean::elab::pre_definition::basic::PreDefinition>,
    section_vars: &LArray<Expr>,
    main_headers: &LArray<DefViewElabHeader>,
    main_vals: &LArray<Expr>,
) -> Result<LArray<lean_types::lean::elab::pre_definition::basic::PreDefinition>> {
    use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
    let mut pre_defs = pre_defs;
    for (i, header) in main_headers.iter().enumerate() {
        let view = header.to_def_view();
        let data = header.to_def_view_elab_header_data();
        let termination =
            crate::elab::mutual_def::decl_val_to_termination_hint(m, view.value().clone())?;
        let main_val = main_vals
            .get(i)
            .cloned()
            .expect("pushMain: a value per header");
        let termination =
            crate::elab::pre_definition::termination_hint::termination_hints_remember_extra_params(
                data.num_params(),
                termination,
                &main_val,
            );
        let value = crate::meta::binding::exports::mk_lambda_fvars(
            m.inner_mut(),
            section_vars,
            main_val,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )?;
        let ty = crate::meta::binding::exports::mk_forall_fvars(
            m.inner_mut(),
            section_vars,
            data.r#type().clone(),
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )?;
        if def_kind_is_theorem(view.kind())
            && !crate::meta::infer_type::exports::is_prop(m.inner_mut(), ty.clone())?
        {
            let parts = [
                text("type of theorem `"),
                crate::data::vocab::message::message_of_name(data.decl_name().clone()),
                text("` is not a proposition"),
                crate::data::vocab::message_format::indent_expr_port(ty),
            ];
            crate::elab::log::term_throw_error_at::<lean_obj::Obj>(
                m,
                view.r#ref(),
                parts
                    .into_iter()
                    .reduce(MessageData::compose)
                    .expect("nonempty"),
            )?;
            unreachable!("throwErrorAt returns no value");
        }
        pre_defs = pre_defs.push(PreDefinition::mk(
            crate::elab::declaration_range::get_declaration_selection_ref(view.r#ref().clone()),
            view.kind(),
            List::from_vec(vec![]),
            view.modifiers().clone(),
            data.decl_name().clone(),
            view.binders().clone(),
            Nat::from_u64(section_vars.len() as u64),
            ty,
            value,
            termination,
        ));
    }
    Ok(pre_defs)
}

/// `checkAllDeclNamesDistinct preDefs`: an error (logged at the first occurrence, thrown at the
/// second) for two declarations of a `mutual` block with the same user-facing name.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.checkAllDeclNamesDistinct",
    boxed
)]
pub fn check_all_decl_names_distinct(
    m: &mut TermM<'_>,
    pre_defs: &LArray<lean_types::lean::elab::pre_definition::basic::PreDefinition>,
) -> Result<()> {
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    // `Std.HashMap Name Syntax`: only lookups and (overwriting) inserts, by name equality.
    let mut names: Vec<(Name, lean_types::init::prelude::Syntax)> = Vec::new();
    for pre_def in pre_defs.iter() {
        let user_name =
            crate::core::private_name::private_to_user_name(pre_def.decl_name().clone());
        if let Some((_, dup_stx)) = names
            .iter()
            .find(|(n, _)| lean_types::externs::init::prelude::name_beq(n, &user_name))
        {
            let msg = MessageData::compose(
                MessageData::compose(
                    text("`mutual` block contains two declarations of the same name `"),
                    crate::data::vocab::message::message_of_name(user_name.clone()),
                ),
                text("`"),
            );
            let dup_stx = dup_stx.clone();
            crate::core::rt::log::log_error_at(m, &dup_stx, msg.clone())?;
            crate::elab::log::term_throw_error_at::<lean_obj::Obj>(m, pre_def.r#ref(), msg)?;
            unreachable!("throwErrorAt returns no value");
        }
        match names
            .iter_mut()
            .find(|(n, _)| lean_types::externs::init::prelude::name_beq(n, &user_name))
        {
            Some(entry) => entry.1 = pre_def.r#ref().clone(),
            None => names.push((user_name, pre_def.r#ref().clone())),
        }
    }
    Ok(())
}

/// `List.toOxford` on `MessageData` (`HasOxfordStrings MessageData`: `""`, `" and "`, `", "`,
/// `", and "`; `++` associates to the left).
fn to_oxford_messages(xs: &[MessageData]) -> MessageData {
    use crate::elab::port_util::coerced_text;
    let cat = MessageData::compose;
    match xs {
        [] => coerced_text(""),
        [a] => a.clone(),
        [a, b] => cat(cat(a.clone(), coerced_text(" and ")), b.clone()),
        [a, b, c] => cat(
            cat(
                cat(cat(a.clone(), coerced_text(", ")), b.clone()),
                coerced_text(", and "),
            ),
            c.clone(),
        ),
        [a, rest @ ..] => cat(cat(a.clone(), coerced_text(", ")), to_oxford_messages(rest)),
    }
}

/// `getPendingMVarErrorMessage.interpretedAsParameters ids`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.getPendingMVarErrorMessage.interpretedAsParameters"
)]
pub fn interpreted_as_parameters(ids: List<Name>) -> MessageData {
    let ids: Vec<Name> = ids.iter().cloned().collect();
    let ids_str = to_oxford_messages(
        &ids.iter()
            .map(|n| {
                crate::m!(
                    "`",
                    crate::data::vocab::message::message_of_name(n.clone()),
                    "`"
                )
            })
            .collect::<Vec<_>>(),
    );
    let params_str = to_oxford_messages(
        &ids.iter()
            .map(|n| {
                crate::m!(
                    "`(",
                    crate::data::vocab::message::message_of_name(n.clone()),
                    " : _)`"
                )
            })
            .collect::<Vec<_>>(),
    );
    let one = ids.len() == 1;
    crate::m!(
        "The identifier",
        text(if one { "" } else { "s" }),
        " ",
        ids_str,
        " ",
        text(if one { "is" } else { "are" }),
        " being interpreted as ",
        text(if one { "a parameter" } else { "parameters" }),
        " ",
        params_str,
        "."
    )
}

/// `getPendingMVarErrorMessage views`: the note explaining why the header's metavariables could
/// not be resolved from the body.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.getPendingMVarErrorMessage",
    boxed
)]
pub fn get_pending_m_var_error_message(views: &LArray<DefView>) -> MessageData {
    use crate::elab::port_util::coerced_text;
    if let Some(ids) = is_multi_constant_q(views).get().cloned() {
        return crate::data::vocab::message::message_note(crate::m!(
            "Multiple constants cannot be declared in a single declaration. ",
            interpreted_as_parameters(ids)
        ));
    }
    if views.iter().all(|v| def_kind_is_theorem(v.kind())) {
        return crate::data::vocab::message::message_note(coerced_text(
            "All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be",
        ));
    }
    if let Some(ids) = is_example_params_q(views).get().cloned() {
        return crate::data::vocab::message::message_note(crate::m!(
            "Examples do not have names. ",
            interpreted_as_parameters(ids)
        ));
    }
    crate::data::vocab::message::message_note(coerced_text(
        "Because this declaration's type has been explicitly provided, all parameter types and holes (e.g., `_`) in its header are resolved before its body is processed; information from the declaration body cannot be used to infer what these values should be",
    ))
}

/// `mkWhereFinallyView stx` in `TermElabM`: the `finally` tactic block of a `where` section
/// (`.missing` when there is none).
fn mk_where_finally_view(
    m: &mut TermM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> Result<lean_types::lean::elab::where_finally::WhereFinallyView> {
    use crate::elab::port_util::arg;
    use lean_types::init::prelude::Syntax;
    use lean_types::lean::elab::where_finally::{WhereFinallyView, WhereFinallyViewApi};
    let where_finally = arg(&arg(&stx, 2), 0);
    if slean_init::core_data::init::prelude::syntax_is_missing(&where_finally) {
        return Ok(WhereFinallyView::mk(
            stx,
            lean_types::init::prelude::TSyntax::from_obj(Syntax::missing().into_obj()),
        ));
    }
    if !slean_init::core_data::init::prelude::syntax_is_missing(&arg(&arg(&where_finally, 2), 0)) {
        return crate::elab::port_util::throw_error_at(
            m,
            &stx,
            text(
                "`where ... finally` does not currently support any named sub-sections `| sectionName => ...`",
            ),
        );
    }
    let tactic = lean_types::init::prelude::TSyntax::from_obj(arg(&where_finally, 1).into_obj());
    Ok(WhereFinallyView::mk(where_finally, tactic))
}

/// `declValToTerm declVal expectedType`: the body term of a declaration value (`where` and
/// pattern-matching forms expanded).
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.declValToTerm", boxed)]
pub fn decl_val_to_term(
    m: &mut TermM<'_>,
    decl_val: lean_types::init::prelude::Syntax,
    expected_type: Expr,
) -> Result<lean_types::init::prelude::Syntax> {
    use crate::elab::port_util::{arg, is_of_kind};
    use lean_types::init::prelude::Syntax;
    let cmd = |k: &str| name_of(&["Lean", "Parser", "Command", k]);
    let dv = decl_val.clone();
    crate::elab::term::term_elab_m::with_ref(m, &decl_val, move |m| {
        let lift = |m: &mut TermM<'_>,
                    f: Box<
            dyn Fn(&lean_types::init::prelude::Context, lean_types::init::prelude::State) -> Obj,
        >|
         -> Result<Syntax> {
            let (action, _scope_action) = crate::elab::scoped::scoped_fn(2, move |args| {
                let mut it = args.into_iter();
                let ctx =
                    lean_types::init::prelude::Context::from_obj(it.next().expect("macro context"));
                let st =
                    lean_types::init::prelude::State::from_obj(it.next().expect("macro state"));
                f(&ctx, st)
            });
            Ok(Syntax::from_obj(crate::elab::util::lift_macro_m(
                m,
                &action.into_obj(),
            )?))
        };
        if is_of_kind(&dv, &cmd("declValSimple")) {
            let (w, b) = (arg(&dv, 3), arg(&dv, 1));
            return lift(
                m,
                Box::new(move |ctx, st| {
                    crate::elab::binders::expand_where_decls_opt(&w, b.clone(), ctx, st).into_obj()
                }),
            );
        }
        if is_of_kind(&dv, &cmd("declValEqns")) {
            return crate::elab::binders::expand_match_alts_where_decls(
                m,
                &arg(&dv, 0),
                expected_type.clone(),
            );
        }
        if is_of_kind(&dv, &cmd("whereStructInst")) {
            let d = dv.clone();
            return lift(
                m,
                Box::new(move |ctx, st| expand_where_struct_inst(d.clone(), ctx, st).into_obj()),
            );
        }
        if slean_init::core_data::init::prelude::syntax_is_missing(&dv) {
            return crate::elab::port_util::throw_error_at(
                m,
                &dv,
                text("declaration body is missing"),
            );
        }
        crate::elab::port_util::throw_error_at(m, &dv, text("unexpected declaration body"))
    })
}

/// `declValToTerminationHint declVal`: the termination hints of a declaration value.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.declValToTerminationHint",
    boxed
)]
pub fn decl_val_to_termination_hint(
    m: &mut TermM<'_>,
    decl_val: lean_types::init::prelude::Syntax,
) -> Result<lean_types::lean::elab::pre_definition::termination_hint::TerminationHints> {
    use crate::elab::port_util::{arg, is_of_kind};
    let cmd = |k: &str| name_of(&["Lean", "Parser", "Command", k]);
    let stx = if is_of_kind(&decl_val, &cmd("declValSimple")) {
        arg(&decl_val, 2)
    } else if is_of_kind(&decl_val, &cmd("declValEqns")) {
        arg(&arg(&decl_val, 0), 1)
    } else {
        // `TerminationHints.none`

        return Ok(crate::elab::pre_definition::termination_hint::termination_hints_none());
    };
    crate::elab::pre_definition::termination_hint::elab_termination_hints_t(m, stx)
}

/// `declValToWhereFinally declVal`: the `where ... finally` view of a declaration value.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.declValToWhereFinally",
    boxed
)]
pub fn decl_val_to_where_finally(
    m: &mut TermM<'_>,
    decl_val: lean_types::init::prelude::Syntax,
) -> Result<lean_types::lean::elab::where_finally::WhereFinallyView> {
    use crate::elab::port_util::{arg, is_of_kind};
    let cmd = |k: &str| name_of(&["Lean", "Parser", "Command", k]);
    let dv = decl_val.clone();
    crate::elab::term::term_elab_m::with_ref(m, &decl_val, move |m| {
        if is_of_kind(&dv, &cmd("declValSimple")) {
            mk_where_finally_view(m, arg(&arg(&dv, 3), 0))
        } else if is_of_kind(&dv, &cmd("declValEqns")) {
            mk_where_finally_view(m, arg(&arg(&arg(&dv, 0), 2), 0))
        } else if is_of_kind(&dv, &cmd("whereStructInst")) {
            mk_where_finally_view(m, arg(&arg(&dv, 2), 0))
        } else {
            Ok(crate::elab::where_finally::none())
        }
    })
}

/// `levelMVarToParamHeaders views headers`: the universe metavariables of theorem (and `Prop`)
/// headers turned into universe parameters, then every header type instantiated.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.levelMVarToParamHeaders",
    boxed
)]
pub fn level_m_var_to_param_headers(
    m: &mut TermM<'_>,
    views: &LArray<DefView>,
    headers: LArray<DefViewElabHeader>,
) -> Result<LArray<DefViewElabHeader>> {
    let mut new_headers: Vec<DefViewElabHeader> = Vec::new();
    for (view, header) in views.iter().zip(headers.iter()) {
        let relevant = def_kind_is_theorem(view.kind())
            || crate::meta::infer_type::exports::is_prop(m.inner_mut(), header_type(header))?;
        if relevant {
            let data = header.to_def_view_elab_header_data().clone();
            let names = data.level_names().clone();
            let h = header.clone();
            let updated = crate::elab::term::term_elab_m::with_level_names_r(m, names, move |m| {
                let t = crate::elab::term::term_elab_m::level_mvar_to_param(
                    m,
                    header_type(&h),
                    Closure::from_fn(1, |_| lean_obj::Obj::boxed(0)).into_obj(),
                )?;
                let level_names = crate::elab::term::term_elab_m::get_level_names(m)?;
                let data = h
                    .to_def_view_elab_header_data()
                    .clone()
                    .with_type(t)
                    .with_level_names(level_names);
                Ok(h.clone().with_to_def_view_elab_header_data(data))
            })?;
            new_headers.push(updated);
        } else {
            new_headers.push(header.clone());
        }
    }
    let mut out = Vec::with_capacity(new_headers.len());
    for h in new_headers {
        out.push(instantiate_mvars_at_header(m, h)?);
    }
    Ok(LArray::from_vec(out))
}

/// `withHeaderSecVars vars sc headers k check`: `k` with only the section variables the headers
/// use, the `include`d ones, what they depend on, and the instance-implicit ones over those (not
/// `omit`ted); with `check`, an `omit`ted variable that is used is an error.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.withHeaderSecVars", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn with_header_sec_vars(
    m: &mut TermM<'_>,
    vars: &LArray<Expr>,
    sc: &lean_types::lean::elab::command::scope::Scope,
    headers: &LArray<DefViewElabHeader>,
    k: Obj,
    check: bool,
) -> Result<Obj> {
    use lean_types::lean::elab::command::scope::ScopeApi;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    use lean_types::lean::expr::FVarIdApi;
    use lean_types::lean::util::collect_f_vars::{
        State as CollectState, StateApi as CollectStateApi,
    };
    use slean_rt::containers::tree_map::TreeMapExt;
    let section_fvars =
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Expr>::from_obj(
            m.ctx().section_f_vars().clone(),
        );
    // `revSectionFVars : Std.HashMap FVarId Name` (only looked up)
    let rev: Vec<(Name, Name)> = section_fvars.foldl(Vec::new(), |mut acc, uid, var| {
        let id = crate::data::vocab::expr::fvar_id_bang(var);
        acc.push((id.name().clone(), uid.clone()));
        acc
    });
    let lookup = |fvar_id: &lean_types::lean::expr::FVarId| -> Option<Name> {
        rev.iter()
            .rev()
            .find(|(id, _)| name_beq(id, fvar_id.name()))
            .map(|(_, uid)| uid.clone())
    };
    let contains = |l: &List<Name>, n: &Name| l.iter().any(|x| name_beq(x, n));
    let collect = |m: &mut TermM<'_>, st: CollectState, e: Expr| -> Result<CollectState> {
        let e = ::lean_obj::retype(crate::elab::app::instantiate_mvars_meta_spec(
            m.inner_mut(),
            e,
        )?);
        Ok(crate::data::util::collect_fvars::collect_fvars(st, e))
    };
    // `collectUsed revSectionFVars`
    let mut st = crate::meta::imports::collect_fvars_state_default();
    for h in headers.iter() {
        st = collect(m, st, header_type(h))?;
    }
    for var in vars.iter() {
        let id = crate::data::vocab::expr::fvar_id_bang(var);
        if let Some(uid) = lookup(&id) {
            if contains(sc.included_vars(), &uid) {
                st = crate::data::util::collect_fvars::state_add(st, id);
            }
        }
    }
    st = crate::meta::collect_fvars::exports::add_dependencies(m.inner_mut(), st)?;
    if check {
        let ids: Vec<lean_types::lean::expr::FVarId> = st.fvar_ids().iter().cloned().collect();
        for id in ids {
            if let Some(uid) = lookup(&id) {
                if contains(sc.omitted_vars(), &uid) {
                    let msg = crate::m!(
                        "cannot omit referenced section variable `",
                        crate::data::vocab::expr::mk_fvar(id),
                        "`"
                    );
                    return crate::elab::port_util::throw_error(m, msg);
                }
            }
        }
    }
    for var in vars.iter() {
        let id = crate::data::vocab::expr::fvar_id_bang(var);
        let ldecl = crate::meta::meta_basic::exports::fvar_id_get_decl(m.inner_mut(), id.clone())?;
        if let Some(uid) = lookup(&id) {
            if contains(sc.omitted_vars(), &uid) {
                continue;
            }
        }
        // `getFVars ldecl.type` (hoisted out of the condition, as the compiled code evaluates it)
        let ty = crate::data::vocab::local_context::ty(&ldecl);
        let used = collect(m, crate::meta::imports::collect_fvars_state_default(), ty)?;
        let bi = crate::data::vocab::local_context::binder_info(&ldecl);
        if bi == lean_types::lean::expr::BinderInfo::InstImplicit {
            let all = used
                .fvar_ids()
                .iter()
                .all(|x| st.fvar_ids().iter().any(|y| name_beq(x.name(), y.name())));
            if all {
                st = crate::data::util::collect_fvars::state_add(
                    st,
                    crate::data::vocab::local_context::fvar_id(&ldecl),
                );
            }
        }
    }
    let r = crate::meta::collect_fvars::exports::remove_unused(m.inner_mut(), vars, st)?;
    use lean_types::ProdApi;
    let (lctx, insts, vars) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let ctx = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(m.inner().ctx().clone(), lctx),
        insts,
    );
    crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, move |m| {
        Closure::from_obj(k.clone())
            .call(m, vec![vars.into_obj()])
            .map_err(Exception::from_obj)
    })
}

static ELAB_DEFINITION_VALUE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Elab", "definition", "value"]));

/// Marks `used[i]` for each `ids[i]` that occurs in `e` (`e.containsFVar ids[i]`), walking each
/// subterm with free variables once: `seen` holds the addresses of the nodes walked so far,
/// shared by the calls of one check (their terms stay alive during it). Stops when every
/// variable is marked.
fn mark_occurring_fvars(
    e: &Expr,
    ids: &[lean_types::lean::expr::FVarId],
    used: &mut [bool],
    seen: &mut slean_leanobj::fx::FxHashSet<usize>,
) {
    use lean_types::lean::expr::ExprView;
    let mut todo: Vec<Expr> = vec![e.clone()];
    while let Some(e) = todo.pop() {
        if !used.contains(&false) {
            return;
        }
        if !e.has_fvar() {
            continue;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => {
                for (id, u) in ids.iter().zip(used.iter_mut()) {
                    if !*u && id == fvar_id {
                        *u = true;
                    }
                }
            }
            view => {
                if !seen.insert(e.as_obj().addr()) {
                    continue;
                }
                match view {
                    ExprView::App { r#fn, arg } => {
                        todo.push(arg.clone());
                        todo.push(r#fn.clone());
                    }
                    ExprView::ForallE {
                        binder_type, body, ..
                    }
                    | ExprView::Lam {
                        binder_type, body, ..
                    } => {
                        todo.push(body.clone());
                        todo.push(binder_type.clone());
                    }
                    ExprView::LetE {
                        r#type,
                        value,
                        body,
                        ..
                    } => {
                        todo.push(body.clone());
                        todo.push(value.clone());
                        todo.push(r#type.clone());
                    }
                    ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                        todo.push(expr.clone())
                    }
                    _ => {}
                }
            }
        }
    }
}

/// `elabFunValues headers vars sc`: the bodies of the headers (reused from the previous version's
/// snapshot when possible), each with its body snapshot resolved.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.elabFunValues", boxed)]
pub fn elab_fun_values(
    m: &mut TermM<'_>,
    headers: LArray<DefViewElabHeader>,
    vars: LArray<Expr>,
    sc: lean_types::lean::elab::command::scope::Scope,
) -> Result<LArray<Expr>> {
    let (headers, vars, sc) = (&headers, &vars, &sc);
    use lean_types::lean::elab::def_view::BodyProcessedSnapshotApi;
    use lean_types::lean::elab::term::term_elab_m::TermSavedState;
    use lean_types::lean::language::basic::{SnapshotBundleApi, SyntaxGuardedApi};
    use lean_types::{Prod, ProdApi};
    let mut out: Vec<Expr> = Vec::with_capacity(headers.len());
    for header in headers.iter() {
        let header = header.clone();
        let mut reusable: LOption<Prod<Expr, TermSavedState>> = LOption::none();
        if let Some(snap) = header.body_snap_q().get() {
            if let Some(old) = snap.old_q().get() {
                let task = old.val().clone();
                match crate::elab::language::basic::get_as(task.clone()).get() {
                    Some(o) => {
                        lean_types::externs::init::system::promise::resolve(
                            LOption::some(o.clone()),
                            snap.new(),
                        );
                        reusable = LOption::some(Prod::new(o.value().clone(), o.state().clone()));
                    }
                    None => {
                        let inst = crate::elab::language::basic::entry_inst_to_snapshot_tree_option(
                            ::lean_obj::retype(crate::lean_globals::lean::elab::def_view::INST_TO_SNAPSHOT_TREE_BODY_PROCESSED_SNAPSHOT.get().clone()),
                        );
                        crate::elab::language::basic::entry_cancel_rec_full(
                            ::lean_obj::retype(inst),
                            ::lean_obj::retype(task),
                        );
                    }
                }
            }
        }
        let reusable = reusable.get().map(|p| (p.fst().clone(), p.snd().clone()));
        let (val, state) = crate::elab::term::term_elab_m::with_restore_or_save_full(
            m,
            reusable,
            header.tac_snap_q().clone(),
            |m| elab_fun_value_body(m, &header, vars, sc),
        )?;
        if let Some(snap) = header.body_snap_q().get() {
            use lean_types::lean::language::basic::{Snapshot, SnapshotApi};
            use lean_types::lean::util::trace::{TraceState, TraceStateApi};
            let log = crate::env::core_m_ops::get_and_empty_message_log(m.inner_mut().inner_mut())?;
            let diagnostics = crate::elab::language::basic::of_message_log(log);
            let more_snaps =
                crate::env::core_m_ops::get_and_empty_snapshot_tasks(m.inner_mut().inner_mut())?;
            // `desc := decl_name%.toString`
            let desc = slean_init::core_data::init::data::to_string::name::name_to_string(
                crate::core::private_name::mk_private_name_core(
                    name_of(&["Lean", "Elab", "MutualDef"]),
                    name_of(&["Lean", "Elab", "Term", "elabFunValues"]),
                ),
                true,
            );
            let snapshot = Snapshot::mk(
                desc,
                diagnostics,
                LOption::none(),
                TraceState::mk(
                    0,
                    slean_rt::containers::persistent_array::PersistentArrayExt::empty(),
                ),
                false,
            );
            let body = lean_types::lean::elab::def_view::BodyProcessedSnapshot::mk(
                snapshot,
                state,
                val.clone(),
                more_snaps,
            );
            lean_types::externs::init::system::promise::resolve(LOption::some(body), snap.new());
        }
        out.push(val);
    }
    Ok(LArray::from_vec(out))
}

/// The body `elabFunValues` elaborates for one header (inside `withRestoreOrSaveFull`).
fn elab_fun_value_body(
    m: &mut TermM<'_>,
    header: &DefViewElabHeader,
    vars: &LArray<Expr>,
    sc: &lean_types::lean::elab::command::scope::Scope,
) -> Result<Expr> {
    let view = header.to_def_view().clone();
    let data = header.to_def_view_elab_header_data().clone();
    let value_stx = view.value().clone();
    let (h, vars, sc) = (header.clone(), vars.clone(), sc.clone());
    crate::elab::port_util::with_reuse_context(m, &value_stx, move |m| {
        let decl_name = data.decl_name().clone();
        let dn = decl_name.clone();
        crate::core::rt::trace::with_trace_node(
            m,
            ELAB_DEFINITION_VALUE.get(),
            crate::core::rt::trace::default_trace_result,
            move |_m, _r| Ok(crate::data::vocab::message::message_of_name(dn.clone())),
            move |m| {
                let attrs = view.modifiers().attrs().clone();
                crate::elab::port_util::with_deprecation_context_from_attrs(m, &attrs, move |m| {
                    let (h2, vars2, sc2) = (h.clone(), vars.clone(), sc.clone());
                    crate::elab::port_util::with_decl_name(m, decl_name.clone(), move |m| {
                        let (h3, vars3, sc3) = (h2.clone(), vars2.clone(), sc2.clone());
                        let names = h3.to_def_view_elab_header_data().level_names().clone();
                        crate::elab::term::term_elab_m::with_level_names_r(m, names, move |m| {
                            elab_fun_value_core(m, &h3, &vars3, &sc3)
                        })
                    })
                })
            },
            true,
            "",
        )
    })
}

/// `elabFunValues`'s body inside the header's declaration name and level names.
fn elab_fun_value_core(
    m: &mut TermM<'_>,
    header: &DefViewElabHeader,
    vars: &LArray<Expr>,
    sc: &lean_types::lean::elab::command::scope::Scope,
) -> Result<Expr> {
    use lean_types::lean::data::options::OptionApi;
    let view = header.to_def_view().clone();
    let data = header.to_def_view_elab_header_data().clone();
    let val_stx = decl_val_to_term(m, view.value().clone(), data.r#type().clone())?;
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let old_sec = crate::lean_globals::lean::elab::mutual_def::OLD_SECTION_VARS
        .get()
        .clone();
    let old_section_vars =
        crate::elab::options::get_bool_option(&opts, old_sec.name(), old_sec.def_value().get());
    let (h, sc2) = (header.clone(), sc.clone());
    let k = move |m: &mut TermM<'_>, vars: LArray<Expr>| -> Result<Expr> {
        elab_fun_value_in_vars(m, &h, vars, &sc2, val_stx.clone())
    };
    if def_kind_is_theorem(view.kind()) && !old_section_vars {
        let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
            1,
            move |m, args| {
                let vars =
                    LArray::<Expr>::from_obj(args.into_iter().next().expect("the variables"));
                k(m, vars).map(Value::into_obj).map_err(|e| e.into_obj())
            },
        );
        let r = with_header_sec_vars(
            m,
            vars,
            sc,
            &LArray::from_vec(vec![header.clone()]),
            k.into_obj(),
            true,
        )?;
        Ok(Expr::from_obj(r))
    } else {
        k(m, LArray::new())
    }
}

/// `elabFunValues`'s body over the section variables `vars` it keeps.
fn elab_fun_value_in_vars(
    m: &mut TermM<'_>,
    header: &DefViewElabHeader,
    vars: LArray<Expr>,
    sc: &lean_types::lean::elab::command::scope::Scope,
    val_stx: lean_types::init::prelude::Syntax,
) -> Result<Expr> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let data = header.to_def_view_elab_header_data().clone();
    // `withLCtx' ((← getLCtx).modifyLocalDecls fun decl => decl.setType decl.type.cleanupAnnotations)`
    let (clean, _scope_clean) = crate::elab::scoped::scoped_fn(1, |args| {
        let d = lean_types::lean::local_context::LocalDecl::from_obj(
            args.into_iter().next().expect("a declaration"),
        );
        let t = crate::data::vocab::expr2::cleanup_annotations(
            crate::data::vocab::local_context::ty(&d),
        );
        crate::data::vocab::local_context::set_type(d, t).into_obj()
    });
    let lctx = crate::data::vocab::local_context::modify_local_decls_entry(
        m.inner().ctx().lctx().clone(),
        clean.into_obj(),
    );
    let ctx = MetaContextApi::with_lctx(m.inner().ctx().clone(), lctx);
    let (h, sc) = (header.clone(), sc.clone());
    crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, move |m| {
        let num_params = data.num_params().to_u64().unwrap_or(0) as usize;
        let (tctx, xs, ty) = crate::elab::port_util::forall_bounded_telescope_ctx(
            m.inner_mut(),
            data.r#type().clone(),
            Some(num_params),
            true,
            false,
        )?;
        crate::elab::term::term_elab_m::with_meta_ctx(m, &tctx, move |m| {
            elab_fun_value_telescope(m, &h, &vars, &sc, val_stx, xs, ty)
        })
    })
}

/// The elaboration of a definition body `val_stx` against `ty` (`elabTermEnsuringType`, the
/// postponed metavariables synthesized, instantiated), in its body info context.
fn elab_fun_value_body_term(
    m: &mut TermM<'_>,
    header: &DefViewElabHeader,
    val_stx: &lean_types::init::prelude::Syntax,
    ty: &Expr,
) -> Result<Expr> {
    let ctx = m.ctx().clone().with_tac_snap_q(header.tac_snap_q().clone());
    let (vs1, vs2, vs3, ty2) = (
        val_stx.clone(),
        val_stx.clone(),
        val_stx.clone(),
        ty.clone(),
    );
    m.with_ctx(&ctx, move |m| {
        let (x, _scope_x) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
            0,
            move |m, _| {
                (|| -> Result<Expr> {
                    let v = crate::elab::term::term_elab_m::elab_term_ensuring_type(
                        m,
                        vs1.clone(),
                        LOption::some(ty2.clone()),
                        true,
                        true,
                        LOption::none(),
                    )?;
                    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(
                        m, false,
                    )?;
                    crate::meta::basic_misc::exports::instantiate_mvars_profiling(m.inner_mut(), v)
                })()
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
            },
        );
        let (mk_info, _scope_mk_info) = crate::elab::scoped::scoped_monadic_fn::<
            lean_types::monad::TermFamily,
        >(1, move |_m, args| {
            let e = Expr::from_obj(args.into_iter().next().expect("the value"));
            let info = crate::elab::term::term_elab_m::mk_body_info(vs2.clone(), LOption::some(e));
            Ok(
                <lean_types::init::core::Sum<
                    lean_types::lean::elab::info_tree::types::Info,
                    Obj,
                > as lean_types::init::core::SumApi<_, _>>::inl(info)
                .into_obj(),
            )
        });
        let (mk_info_on_error, _scope_mk_info_on_error) = crate::elab::scoped::scoped_monadic_fn::<
            lean_types::monad::TermFamily,
        >(0, move |_m, _| {
            Ok(
                crate::elab::term::term_elab_m::mk_body_info(vs3.clone(), LOption::none())
                    .into_obj(),
            )
        });
        crate::elab::term::term_elab_m::with_info_context_prime(
            m,
            val_stx.clone(),
            x.into_obj(),
            mk_info.into_obj(),
            mk_info_on_error.into_obj(),
        )
    })
}

/// `elabFunValues`'s body inside the header's parameters.
fn elab_fun_value_telescope(
    m: &mut TermM<'_>,
    header: &DefViewElabHeader,
    vars: &LArray<Expr>,
    sc: &lean_types::lean::elab::command::scope::Scope,
    val_stx: lean_types::init::prelude::Syntax,
    xs: LArray<Expr>,
    ty: Expr,
) -> Result<Expr> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::elab::command::scope::ScopeApi;
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    let view = header.to_def_view().clone();
    let data = header.to_def_view_elab_header_data().clone();
    let num_params = data.num_params().to_u64().unwrap_or(0) as usize;
    let binder_ids: Vec<lean_types::init::prelude::Syntax> =
        data.binder_ids().iter().cloned().collect();
    for (i, id) in binder_ids.iter().enumerate() {
        let x = xs
            .get(num_params - binder_ids.len() + i)
            .cloned()
            .unwrap_or_else(|| {
                use lean_types::init::prelude::InhabitedApi;
                crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                    .get()
                    .default()
                    .clone()
            });
        crate::elab::binders::add_local_var_info(m, id.clone(), x)?;
    }
    let val = if use_proof_as_sorry(m.inner_mut().inner_mut(), view.kind())? {
        crate::meta::sorry::exports::mk_sorry(m.inner_mut(), ty.clone(), false)?
    } else {
        // spec 017 FR48 (opt-in, `SLEAN_PROOF_CACHE`): a theorem's proof from the
        // proof-term cache when the kernel accepts it, else elaborated (and stored).
        let probe = if def_kind_is_theorem(view.kind()) {
            crate::elab::proof_cache::probe(
                m,
                data.decl_name(),
                data.level_names(),
                vars,
                &xs,
                data.r#type(),
                &ty,
                &val_stx,
                view.r#ref(),
            )?
        } else {
            None
        };
        if let Some((v, children)) = probe.as_ref().map(|p| p.hit(m)).transpose()?.flatten() {
            // No tactic of the body runs: its incremental tactic snapshot is the dummy a body
            // without tactics gets (`mkTacTask`), not a promise left to its holder (in the language
            // server, a deferred body keeps the header alive, and the reporter would wait for it).
            if let Some(bundle) = header.tac_snap_q().get() {
                use lean_types::lean::language::basic::SnapshotBundleApi as _;
                let dflt = crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_PARSED_SNAPSHOT_DEFAULT
                    .get()
                    .clone();
                lean_types::externs::init::system::promise::resolve(dflt, bundle.new());
            }
            // The body's info node with its value (the unused-variables linter reads the value's
            // free variables from it) and, as children, the references its elaboration left
            // (what `.ilean` reads).
            {
                use lean_types::lean::elab::info_tree::types::{InfoTree, InfoTreeApi as _};
                crate::elab::info_tree::main::push_info_tree(
                    m,
                    InfoTree::node(
                        crate::elab::term::term_elab_m::mk_body_info(
                            val_stx.clone(),
                            LOption::some(v.clone()),
                        ),
                        children,
                    ),
                );
            }
            v
        } else {
            // A process that only reads the cache elaborates a miss as without it.
            if let Some(p) = probe
                .as_ref()
                .filter(|_| !crate::elab::proof_cache::read_only())
            {
                let marks = p.marks(m);
                let (v, realized) = crate::meta::realize::recording_realized(|| {
                    elab_fun_value_body_term(m, header, &val_stx, &ty)
                });
                let v = v?;
                p.store(m, &v, marks, &realized);
                v
            } else {
                elab_fun_value_body_term(m, header, &val_stx, &ty)?
            }
        }
    };
    let val = crate::meta::binding::exports::mk_lambda_fvars(
        m.inner_mut(),
        &xs,
        val,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::from_repr(1),
    )?;
    let env = m.inner().inner().env();
    let decl_name = data.decl_name().clone();
    if view.type_q().get().is_none()
        && crate::env::environment::header(&env).is_module()
        && !env.is_exporting()
        && !crate::core::private_name::is_private_name(&decl_name)
        && view.kind() != DefKind::Example
    {
        let ty2 = ty.clone();
        crate::elab::term::term_elab_m::with_ref(m, view.decl_id(), move |m| {
            let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<
                lean_types::monad::TermFamily,
            >(0, move |m, _| {
                (|| -> Result<()> {
                    let t =
                        crate::elab::app::instantiate_mvars_meta_spec(m.inner_mut(), ty2.clone())?;
                    crate::meta::check::exports::check(
                        m.inner_mut(),
                        t,
                        lean_types::init::meta_types::TransparencyMode::from_repr(0),
                    )?;
                    Ok(())
                })()
                .map(|_| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
            });
            with_exporting_term(m, true, |m| run_term_action(m, k.into_obj())).map(|_| ())
        })?;
    }
    // `getLinterOptions` (slean-core's port, at `MetaM`)
    let linter_opts = crate::core::rt::log::get_linter_options(m.inner_mut());
    let unused_opt = crate::lean_globals::lean::elab::mutual_def::UNUSED_SECTION_VARS
        .get()
        .clone();
    // With no section variables (every non-theorem, and theorems that include none), the check
    // below reports nothing, so its two `hasSorry` walks over the header's type and the whole
    // value (pure) are skipped (spec 023 FR10).
    if !vars.is_empty()
        && crate::elab::linter::entries::get_linter_value(&unused_opt, &linter_opts)
        && !crate::data::util::sorry::has_sorry(data.r#type())
        && !crate::data::util::sorry::has_sorry(&val)
    {
        // A variable is used when its name is in `includedVars`, or it occurs in the header's
        // type, in the value or in a variable's type (Lean's `containsFVar` per variable on each).
        // As in Lean master (lean4#17021), one walk over the header's type and the variables'
        // types finds them all, and the value (usually much larger) is walked only for those
        // still unused: `containsFVar` walks a term as a tree, exponential in the sharing depth
        // of `letI`/`haveI` chains (lean4#16928). Same variables, same messages.
        let ids: Vec<lean_types::lean::expr::FVarId> = vars
            .iter()
            .map(crate::data::vocab::expr::fvar_id_bang)
            .collect();
        let mut decls = Vec::with_capacity(ids.len());
        for id in &ids {
            decls.push(crate::meta::meta_basic::exports::fvar_id_get_decl(
                m.inner_mut(),
                id.clone(),
            )?);
        }
        let mut used: Vec<bool> = decls
            .iter()
            .map(|d| {
                let user_name = crate::data::vocab::local_context::user_name(d);
                sc.included_vars().iter().any(|n| name_beq(n, &user_name))
            })
            .collect();
        let types: Vec<Expr> = decls
            .iter()
            .map(crate::data::vocab::local_context::ty)
            .collect();
        let mut seen = slean_leanobj::fx::FxHashSet::default();
        mark_occurring_fvars(data.r#type(), &ids, &mut used, &mut seen);
        for t in &types {
            mark_occurring_fvars(t, &ids, &mut used, &mut seen);
        }
        if used.contains(&false) {
            mark_occurring_fvars(&val, &ids, &mut used, &mut seen);
        }
        let mut unused: Vec<MessageData> = Vec::new();
        for ((var, var_decl), used) in vars.iter().zip(&decls).zip(&used) {
            if *used {
                continue;
            }
            let user_name = crate::data::vocab::local_context::user_name(var_decl);
            let bi = crate::data::vocab::local_context::binder_info(var_decl);
            if slean_init::core_data::init::prelude::name_has_macro_scopes(&user_name)
                && bi == lean_types::lean::expr::BinderInfo::InstImplicit
            {
                unused.push(crate::m!(
                    "[",
                    crate::data::vocab::local_context::ty(var_decl),
                    "]"
                ));
            } else {
                unused.push(crate::m!(var.clone()));
            }
        }
        if !unused.is_empty() {
            let list = List::from_vec(unused);
            let msg = crate::m!(
                "automatically included section variable(s) unused in theorem `",
                crate::data::vocab::message::message_of_name(decl_name.clone()),
                "`:\n  ",
                crate::data::vocab::message::message_join_sep(
                    list.clone(),
                    crate::elab::port_util::coerced_text("\n  ")
                ),
                "\nconsider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:\n  omit ",
                crate::data::vocab::message::message_join_sep(
                    list,
                    crate::elab::port_util::coerced_text(" ")
                ),
                " in theorem ..."
            );
            // `logLint` (slean-core's port, at `MetaM`)
            {
                use lean_types::lean::data::options::OptionApi as _;
                crate::core::rt::log::log_lint(
                    m.inner_mut(),
                    unused_opt.name(),
                    view.r#ref(),
                    msg,
                )?;
            }
        }
    }
    let _ = m.inner_mut().inner_mut().env();
    Ok(val)
}

static ELAB_DEFINITION_HEADER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Elab", "definition", "header"]));
static ELAB_DEFINITION: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "definition"]));

/// `elabHeaders.getBodyTerm? stx`: the body term of a simple declaration value without `where`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.elabHeaders.getBodyTerm?")]
pub fn get_body_term_q(
    stx: lean_types::init::prelude::Syntax,
) -> LOption<lean_types::init::prelude::Syntax> {
    use crate::elab::port_util::{arg, is_of_kind};
    if !is_of_kind(
        &stx,
        &name_of(&["Lean", "Parser", "Command", "declValSimple"]),
    ) {
        return LOption::none();
    }
    let body = arg(&stx, 1);
    let where_decls_opt = arg(&stx, 3);
    if !crate::elab::port_util::is_none(&where_decls_opt) {
        return LOption::none();
    }
    LOption::some(body)
}

/// `promise.resultD dflt` (`promise.result?.map (sync := true) (·.getD dflt)`).
pub(crate) fn promise_result_d<T: Value>(
    promise: &lean_types::init::system::promise::Promise<T>,
    dflt: T,
) -> lean_types::Task<T> {
    // the map runs on the task's thread: the default is shared
    let dflt = lean_obj::Shared::new(dflt);
    let f = Closure::from_fn(2, move |args| {
        let r = LOption::<T>::from_obj(args.into_iter().next().expect("the promise result"));
        let v = match r.get() {
            Some(v) => v.clone(),
            None => dflt.get().clone(),
        };
        // a `BaseIO` closure returns its value directly (no `EST.Out`: `BaseIO` cannot fail)
        v.into_obj()
    });
    let t = lean_types::externs::init::system::promise::result_q(promise);
    lean_types::externs::init::system::io::base_io_map_task::<LOption<T>, T>(
        f.into_obj(),
        t,
        Nat::from_u64(0),
        true,
    )
}

/// `elabHeaders.mkTacTask body tacPromise`: a snapshot task over the tactic promise when the body
/// is a `by` block (incremental tactics); otherwise the promise resolved to a dummy.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.elabHeaders.mkTacTask", boxed, red_arg(x0, x1 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn mk_tac_task(
    m: &mut TermM<'_>,
    body: lean_types::init::prelude::Syntax,
    tac_promise: &lean_types::init::system::promise::Promise<
        lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
    >,
) -> Result<
    lean_types::Prod<
        LOption<lean_types::init::prelude::Syntax>,
        LOption<
            lean_types::lean::language::basic::SnapshotTask<
                lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
            >,
        >,
    >,
> {
    use crate::elab::port_util::{arg, is_of_kind};
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    use lean_types::lean::language::basic::{SnapshotTask, SnapshotTaskApi};
    use lean_types::{Prod, ProdApi};
    let term = |k: &str| name_of(&["Lean", "Parser", "Term", k]);
    let tactic = |k: &str| name_of(&["Lean", "Parser", "Tactic", k]);
    if let Some(e) = get_body_term_q(body).get().cloned() {
        if is_of_kind(&e, &term("byTactic")) {
            let seq = arg(&e, 1);
            if is_of_kind(&seq, &tactic("tacticSeq")) {
                let seq1 = arg(&seq, 0);
                if is_of_kind(&seq1, &tactic("tacticSeq1Indented")) {
                    use lean_types::lean::core_m::ColdApi;
                    let cancel_tk = m.inner().inner().ctx().to_cold().cancel_tk_q().clone();
                    // `TSepArray.getElems`: the elements, without the separators
                    let tacs =
                        slean_init::core_data::init::prelude::syntax_get_args(&arg(&seq1, 0));
                    let elems: Vec<lean_types::init::prelude::Syntax> =
                        tacs.iter().step_by(2).cloned().collect();
                    let node =
                        slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(elems));
                    let stx_q = LOption::some(node);
                    let range = crate::elab::language::basic::default_reporting_range(&stx_q);
                    let dflt = crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_PARSED_SNAPSHOT_DEFAULT
                        .get()
                        .clone();
                    let task = promise_result_d(tac_promise, dflt);
                    let snap = SnapshotTask::mk(stx_q, range, cancel_tk, task);
                    return Ok(Prod::new(LOption::some(e), LOption::some(snap)));
                }
            }
        }
    }
    let dflt =
        crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_PARSED_SNAPSHOT_DEFAULT
            .get()
            .clone();
    lean_types::externs::init::system::promise::resolve(dflt, tac_promise);
    Ok(Prod::new(LOption::none(), LOption::none()))
}

/// `elabHeaders views expandedDeclIds bodyPromises tacPromises`: the elaborated headers (reused
/// from the previous version's snapshots when possible), each with its header snapshot resolved
/// and the promises of its body and tactic snapshots attached.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.elabHeaders", boxed)]
pub fn elab_headers(
    m: &mut TermM<'_>,
    views: LArray<DefView>,
    expanded_decl_ids: LArray<lean_types::lean::elab::decl_modifiers::ExpandDeclIdResult>,
    body_promises: LArray<
        lean_types::init::system::promise::Promise<
            LOption<lean_types::lean::elab::def_view::BodyProcessedSnapshot>,
        >,
    >,
    tac_promises: LArray<
        lean_types::init::system::promise::Promise<
            lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
        >,
    >,
) -> Result<LArray<DefViewElabHeader>> {
    use lean_types::lean::elab::decl_modifiers::ExpandDeclIdResultApi;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    // `withAutoBoundImplicitForbiddenPred (fun n => expandedDeclIds.any (·.shortName == n))`
    let short_names: Vec<Name> = expanded_decl_ids
        .iter()
        .map(|e| e.short_name().clone())
        .collect();
    let prev = m.ctx().auto_bound_implicit_forbidden().clone();
    // kept in the context (async body tasks may capture it): its Lean values are captures (spec 003
    // FR13)
    let captures = vec![LArray::from_vec(short_names).into_obj(), prev];
    let pred = Closure::from_fn_with(captures, 1, |caps, args| {
        let (short_names, prev) = (LArray::<Name>::cast_ref(&caps[0]), &caps[1]);
        let n = Name::from_obj(args.into_iter().next().expect("a name"));
        let r = short_names.iter().any(|s| name_beq(s, &n))
            || Closure::cast_ref(prev)
                .apply1(n.into_obj())
                .unbox()
                .unwrap_or(0)
                != 0;
        lean_obj::Obj::boxed(r as usize)
    });
    let ctx = m
        .ctx()
        .clone()
        .with_auto_bound_implicit_forbidden(pred.into_obj());
    let (views, expanded, bodies, tacs) = (
        views.clone(),
        expanded_decl_ids.clone(),
        body_promises.clone(),
        tac_promises.clone(),
    );
    m.with_ctx(&ctx, move |m| {
        elab_headers_core(m, &views, &expanded, &bodies, &tacs)
    })
}

fn elab_headers_core(
    m: &mut TermM<'_>,
    views: &LArray<DefView>,
    expanded_decl_ids: &LArray<lean_types::lean::elab::decl_modifiers::ExpandDeclIdResult>,
    body_promises: &LArray<
        lean_types::init::system::promise::Promise<
            LOption<lean_types::lean::elab::def_view::BodyProcessedSnapshot>,
        >,
    >,
    tac_promises: &LArray<
        lean_types::init::system::promise::Promise<
            lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
        >,
    >,
) -> Result<LArray<DefViewElabHeader>> {
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    use lean_types::lean::elab::decl_modifiers::ExpandDeclIdResultApi;
    use lean_types::lean::elab::def_view::{
        BodyProcessedSnapshot, HeaderProcessedSnapshot, HeaderProcessedSnapshotApi,
    };
    use lean_types::lean::elab::term::term_elab_m::TermSavedState;
    use lean_types::lean::language::basic::{
        Snapshot, SnapshotApi, SnapshotBundle, SnapshotBundleApi, SnapshotTask, SnapshotTaskApi,
        SyntaxGuarded, SyntaxGuardedApi,
    };
    use lean_types::lean::util::trace::{TraceState, TraceStateApi};
    use lean_types::{Prod, ProdApi};
    let mut headers: Vec<DefViewElabHeader> = Vec::new();
    let mut reuse_body = views.iter().all(|v| {
        v.header_snap_q()
            .get()
            .map_or(false, |s| s.old_q().get().is_some())
    });
    let n = views
        .len()
        .min(expanded_decl_ids.len())
        .min(tac_promises.len())
        .min(body_promises.len());
    for i in 0..n {
        let view = views.get(i).cloned().expect("a view");
        let ed = expanded_decl_ids
            .get(i)
            .cloned()
            .expect("an expanded declaration id");
        let tac_promise = tac_promises.get(i).cloned().expect("a tactic promise");
        let body_promise = body_promises.get(i).cloned().expect("a body promise");
        let (short_decl_name, decl_name, level_names) = (
            ed.short_name().clone(),
            ed.decl_name().clone(),
            ed.level_names().clone(),
        );
        let mut reusable: LOption<Prod<DefViewElabHeader, TermSavedState>> = LOption::none();
        let mut old_body_snap: LOption<
            SyntaxGuarded<SnapshotTask<LOption<BodyProcessedSnapshot>>>,
        > = LOption::none();
        let mut old_tac_snap: LOption<
            SyntaxGuarded<
                SnapshotTask<lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot>,
            >,
        > = LOption::none();
        if let Some(snap) = view.header_snap_q().get() {
            let old: Option<HeaderProcessedSnapshot> = snap.old_q().get().and_then(|o| {
                crate::elab::language::basic::get_as(o.val().clone())
                    .get()
                    .cloned()
            });
            if let Some(old) = old {
                let reuse_tac = reuse_body;
                let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
                reuse_body = reuse_body
                    && crate::data::vocab::syntax::eq_with_info_and_trace_reuse(
                        &opts,
                        view.value().clone(),
                        old.body_stx().clone(),
                    );
                old_body_snap = if reuse_body {
                    LOption::some(SyntaxGuarded::mk(
                        lean_types::init::prelude::Syntax::missing(),
                        old.body_snap().clone(),
                    ))
                } else {
                    LOption::none()
                };
                if old_body_snap.get().is_none() {
                    let inst = crate::elab::language::basic::entry_inst_to_snapshot_tree_option(
                        ::lean_obj::retype(crate::lean_globals::lean::elab::def_view::INST_TO_SNAPSHOT_TREE_BODY_PROCESSED_SNAPSHOT.get().clone()),
                    );
                    crate::elab::language::basic::entry_cancel_rec_full(
                        ::lean_obj::retype(inst),
                        ::lean_obj::retype(old.body_snap().clone()),
                    );
                }
                old_tac_snap = if reuse_tac {
                    match (old.tac_stx_q().get(), old.tac_snap_q().get()) {
                        (Some(s), Some(t)) => {
                            LOption::some(SyntaxGuarded::mk(s.clone(), t.clone()))
                        }
                        _ => LOption::none(),
                    }
                } else {
                    LOption::none()
                };
                let new_header = DefViewElabHeader::mk(
                    view.clone(),
                    old.view_().clone(),
                    LOption::none(),
                    LOption::none(),
                );
                reusable = LOption::some(Prod::new(new_header, old.state().clone()));
            } else {
                reuse_body = false;
            }
        }
        let prev_headers = LArray::from_vec(headers.clone());
        let (v2, dn2, sdn2, ln2, views2) = (
            view.clone(),
            decl_name.clone(),
            short_decl_name.clone(),
            level_names.clone(),
            views.clone(),
        );
        let dn = decl_name.clone();
        let r = crate::core::rt::trace::with_trace_node(
            m,
            ELAB_DEFINITION_HEADER.get(),
            crate::core::rt::trace::default_trace_result,
            move |_m, _r| Ok(crate::data::vocab::message::message_of_name(dn.clone())),
            move |m| {
                let reusable = reusable.get().map(|p| (p.fst().clone(), p.snd().clone()));
                let (a, s) = crate::elab::term::term_elab_m::with_restore_or_save_full(
                    m,
                    reusable,
                    LOption::none(),
                    |m| elab_header_act(m, &v2, &dn2, &sdn2, &ln2, &views2, &prev_headers),
                )?;
                Ok(Prod::new(a, s))
            },
            true,
            "",
        )?;
        let (mut new_header, new_state) = (r.fst().clone(), r.snd().clone());
        if let Some(snap) = view.header_snap_q().get() {
            let tt = mk_tac_task(m, view.value().clone(), &tac_promise)?;
            let (tac_stx_q, new_tac_task_q) = (tt.fst().clone(), tt.snd().clone());
            let cancel_tk = m.inner().inner().ctx().to_cold().cancel_tk_q().clone();
            let range = if new_tac_task_q.get().is_some() {
                match slean_init::core_data::init::prelude::syntax_get_pos_q(view.r#ref(), false)
                    .get()
                {
                    Some(pos) => LOption::some(
                        <lean_types::lean::syntax::Range as lean_types::lean::syntax::RangeApi>::mk(
                            pos.clone(),
                            pos.clone(),
                        ),
                    ),
                    None => LOption::none(),
                }
            } else {
                let body = get_body_term_q(view.value().clone())
                    .get()
                    .cloned()
                    .unwrap_or_else(|| view.value().clone());
                crate::data::vocab::syntax::get_range_q(&body, false)
            };
            let body_snap = SnapshotTask::mk(
                LOption::some(view.value().clone()),
                crate::elab::language::basic::of_option_inheriting(range),
                if new_tac_task_q.get().is_none() {
                    cancel_tk
                } else {
                    LOption::none()
                },
                promise_result_d(&body_promise, LOption::none()),
            );
            let log = crate::env::core_m_ops::get_and_empty_message_log(m.inner_mut().inner_mut())?;
            let diagnostics = crate::elab::language::basic::of_message_log(log);
            let more_snaps =
                crate::env::core_m_ops::get_and_empty_snapshot_tasks(m.inner_mut().inner_mut())?;
            // `desc := decl_name%.toString`
            let desc = slean_init::core_data::init::data::to_string::name::name_to_string(
                crate::core::private_name::mk_private_name_core(
                    name_of(&["Lean", "Elab", "MutualDef"]),
                    name_of(&["Lean", "Elab", "Term", "elabHeaders"]),
                ),
                true,
            );
            let snapshot = Snapshot::mk(
                desc,
                diagnostics,
                LOption::none(),
                TraceState::mk(
                    0,
                    slean_rt::containers::persistent_array::PersistentArrayExt::empty(),
                ),
                false,
            );
            let hps = HeaderProcessedSnapshot::mk(
                snapshot,
                new_header.to_def_view_elab_header_data().clone(),
                new_state,
                tac_stx_q,
                new_tac_task_q.clone(),
                view.value().clone(),
                body_snap,
                more_snaps,
            );
            lean_types::externs::init::system::promise::resolve(LOption::some(hps), snap.new());
            let tac_snap = if new_tac_task_q.get().is_some() {
                LOption::some(SnapshotBundle::mk(old_tac_snap, tac_promise))
            } else {
                LOption::none()
            };
            new_header = new_header
                .with_tac_snap_q(tac_snap)
                .with_body_snap_q(LOption::some(SnapshotBundle::mk(
                    old_body_snap,
                    body_promise,
                )));
        }
        headers.push(new_header);
    }
    Ok(LArray::from_vec(headers))
}

/// The header elaboration `elabHeaders` runs (inside `withRestoreOrSaveFull`).
fn elab_header_act(
    m: &mut TermM<'_>,
    view: &DefView,
    decl_name: &Name,
    short_decl_name: &Name,
    level_names: &List<Name>,
    views: &LArray<DefView>,
    prev_headers: &LArray<DefViewElabHeader>,
) -> Result<DefViewElabHeader> {
    let header_ref = view.header_ref().clone();
    let (view, decl_name, short_decl_name, level_names, views, prev_headers) = (
        view.clone(),
        decl_name.clone(),
        short_decl_name.clone(),
        level_names.clone(),
        views.clone(),
        prev_headers.clone(),
    );
    ::lean_obj::retype_result(crate::elab::port_util::with_reuse_context(
        m,
        &header_ref,
        move |m| {
            let attrs = view.modifiers().attrs().clone();
            let attrs2 = attrs.clone();
            crate::elab::port_util::with_deprecation_context_from_attrs(m, &attrs2, move |m| {
                // `AttributeApplicationTime.beforeElaboration`
                crate::elab::term::term_elab_m::apply_attributes_at(
                    m,
                    decl_name.clone(),
                    attrs.clone(),
                    lean_types::lean::attributes::AttributeApplicationTime::from_repr(2),
                )?;
                let dn = decl_name.clone();
                crate::elab::port_util::with_decl_name(m, decl_name.clone(), move |m| {
                    let (view, dn, sdn, ln, views, prev) = (
                        view.clone(),
                        dn.clone(),
                        short_decl_name.clone(),
                        level_names.clone(),
                        views.clone(),
                        prev_headers.clone(),
                    );
                    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<
                        lean_types::monad::TermFamily,
                    >(0, move |m, _| {
                        let (view, dn, sdn, ln, views, prev) = (
                            view.clone(),
                            dn.clone(),
                            sdn.clone(),
                            ln.clone(),
                            views.clone(),
                            prev.clone(),
                        );
                        crate::elab::term::term_elab_m::with_level_names_r(
                            m,
                            ln.clone(),
                            move |m| {
                                let binders = slean_init::core_data::init::prelude::syntax_get_args(
                                    view.binders(),
                                );
                                let (view2, dn2, sdn2, views2, prev2) = (
                                    view.clone(),
                                    dn.clone(),
                                    sdn.clone(),
                                    views.clone(),
                                    prev.clone(),
                                );
                                let (k, _scope_k) =
                                    crate::elab::scoped::scoped_monadic_fn::<
                                        lean_types::monad::TermFamily,
                                    >(1, move |m, args| {
                                        let xs = LArray::<
                                            lean_types::Prod<
                                                lean_types::init::prelude::Syntax,
                                                Expr,
                                            >,
                                        >::from_obj(
                                            args.into_iter().next().expect("the binders")
                                        );
                                        elab_header_in_binders(
                                            m, &view2, &dn2, &sdn2, &views2, &prev2, xs,
                                        )
                                        .map(Value::into_obj)
                                        .map_err(|e| e.into_obj())
                                    });
                                crate::elab::binders::elab_binders_ex(m, binders, k.into_obj())
                            },
                        )
                        .map(Value::into_obj)
                        .map_err(|e| e.into_obj())
                    });
                    crate::elab::term::term_elab_m::with_auto_bound_implicit_as::<DefViewElabHeader>(
                        m,
                        k.into_obj(),
                    )
                })
            })
        },
    ))
}

/// `elabHeaders`'s body inside the header's binders.
fn elab_header_in_binders(
    m: &mut TermM<'_>,
    view: &DefView,
    decl_name: &Name,
    short_decl_name: &Name,
    views: &LArray<DefView>,
    prev_headers: &LArray<DefViewElabHeader>,
    xs: LArray<lean_types::Prod<lean_types::init::prelude::Syntax, Expr>>,
) -> Result<DefViewElabHeader> {
    use lean_types::ProdApi;
    use lean_types::lean::elab::def_view::{DefViewElabHeaderData, DefViewElabHeaderDataApi};
    let ref_for_elab_fun_type = view.value().clone();
    let mut ty = match view.type_q().get() {
        Some(type_stx) => {
            let ty = crate::elab::term::term_elab_m::elab_type(m, type_stx.clone())?;
            register_failed_to_infer_def_type_info(m, &ty, view.clone())?;
            ty
        }
        None => {
            let hole =
                slean_init::core_data::init::meta::defs::mk_hole(&ref_for_elab_fun_type, false);
            let ty = crate::elab::term::term_elab_m::elab_type(
                m,
                lean_types::init::prelude::Syntax::from_obj(hole.into_obj()),
            )?;
            let t2 = ty.clone();
            crate::core::rt::trace::trace(m, ELAB_DEFINITION.get(), move || {
                let id = crate::data::vocab::expr::mvar_id_bang(&t2);
                crate::m!(">> type: ", t2, "\n", MessageData::of_goal(id))
            })?;
            register_failed_to_infer_def_type_info(m, &ty, view.clone())?;
            ty
        }
    };
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
    if crate::elab::def_view::def_view_is_instance(view) {
        ty = cleanup_of_nat(m.inner_mut(), ty)?;
    }
    let binder_ids: Vec<lean_types::init::prelude::Syntax> =
        xs.iter().map(|p| p.fst().clone()).collect();
    let fvars: LArray<Expr> = LArray::from_vec(xs.iter().map(|p| p.snd().clone()).collect());
    let tail = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(view.decl_id(), true);
    let fvars = crate::elab::term::term_elab_m::add_auto_bound_implicits(m, &fvars, tail)?;
    ty = crate::meta::for_each_expr::exports::mk_forall_fvars_prime(
        m.inner_mut(),
        fvars.clone(),
        ty,
    )?;
    ty = crate::meta::basic_misc::exports::instantiate_mvars_profiling(m.inner_mut(), ty)?;
    let level_names = crate::elab::term::term_elab_m::get_level_names(m)?;
    if view.type_q().get().is_some() {
        let pending = crate::meta::collect_mvars::exports::get_mvars(m.inner_mut(), ty.clone())?;
        let _ = crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
            m,
            &pending,
            LOption::some(get_pending_m_var_error_message(views)),
        )?;
    }
    let data = DefViewElabHeaderData::mk(
        short_decl_name.clone(),
        decl_name.clone(),
        level_names,
        LArray::from_vec(binder_ids),
        Nat::from_u64(fvars.len() as u64),
        ty,
    );
    let new_header = DefViewElabHeader::mk(view.clone(), data, LOption::none(), LOption::none());
    check(m, prev_headers, &new_header)?;
    Ok(new_header)
}

/// `expandWhereStructInst` (a `Macro`): `where x := a; y := b ... (where decls)?` becomes the
/// structure instance `{ x := a, y := b }` spanning the `where` token to the end of the fields'
/// trailing whitespace, with the `where` declarations expanded around it.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.expandWhereStructInst",
    boxed
)]
pub fn expand_where_struct_inst(
    where_stx: lean_types::init::prelude::Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::Syntax,
> {
    use crate::elab::port_util::{arg, is_of_kind};
    use lean_types::init::prelude::{
        ContextApi as MacroContextApi, Exception as MacroException,
        ExceptionApi as MacroExceptionApi, PosRaw, PosRawApi, Result as EResult,
        ResultApi as EResultApi, SourceInfo, SourceInfoApi, SourceInfoView, SubstringRawApi,
        Syntax,
    };
    type Out = EResult<MacroException, lean_types::init::prelude::State, Syntax>;
    // `Macro.throwUnsupported`
    let unsupported = |st: lean_types::init::prelude::State| -> Out {
        <Out as EResultApi<_, _, _>>::error(MacroException::unsupported_syntax(), st)
    };
    let cmd = |k: &str| name_of(&["Lean", "Parser", "Command", k]);
    let term = |k: &str| name_of(&["Lean", "Parser", "Term", k]);
    if !is_of_kind(&where_stx, &cmd("whereStructInst")) {
        return unsupported(st);
    }
    let fields_stx = arg(&where_stx, 1);
    if !is_of_kind(&fields_stx, &term("structInstFields")) {
        return unsupported(st);
    }
    // `$[$structInstFields];*`: every other argument
    let fields: Vec<Syntax> =
        slean_init::core_data::init::prelude::syntax_get_args(&arg(&fields_stx, 0))
            .iter()
            .step_by(2)
            .cloned()
            .collect();
    let wd = arg(&where_stx, 2);
    let where_decls_q = if crate::elab::port_util::is_none(&wd) {
        None
    } else if slean_init::core_data::init::prelude::syntax_matches_null(
        wd.clone(),
        &Nat::from_u64(1),
    ) {
        let d = arg(&wd, 0);
        if !is_of_kind(&d, &term("whereDecls")) {
            return unsupported(st);
        }
        Some(d)
    } else {
        return unsupported(st);
    };
    let where_tk = arg(&where_stx, 0);
    let start_info =
        match slean_init::core_data::init::prelude::syntax_get_pos_q(&where_tk, false).get() {
            Some(pos) => {
                let end = PosRaw::mk(Nat::from_u64(pos.byte_idx().to_u64().unwrap_or(0) + 1));
                SourceInfo::synthetic(pos.clone(), end, true)
            }
            None => SourceInfo::none(),
        };
    let tail =
        match slean_init::core_data::init::meta::defs::syntax_get_tail_info_q(&fields_stx).get() {
            Some(i) => Some(i.clone()),
            None => slean_init::core_data::init::meta::defs::syntax_get_tail_info_q(&where_tk)
                .get()
                .cloned(),
        };
    let end_info = match tail.as_ref().map(|i| i.view()) {
        Some(SourceInfoView::Original { trailing, .. }) => {
            let token_pos = lean_types::externs::init::data::string::basic::raw_prev(
                trailing.str(),
                trailing.stop_pos(),
            );
            SourceInfo::synthetic(token_pos, trailing.stop_pos().clone(), true)
        }
        _ => SourceInfo::none(),
    };
    // `(structInst| { $structInstFields,* })`
    let info = slean_init::core_data::init::prelude::source_info_from_ref(ctx.r#ref(), false);
    let null_kind = name_of(&["null"]);
    let node = |k: &lean_types::init::prelude::Name, args: Vec<Syntax>| {
        Syntax::node(info.clone(), k.clone(), LArray::from_vec(args))
    };
    let null0 = node(&null_kind, vec![]);
    let sep = slean_init::core_data::init::meta::defs::sep_array_of_elems(
        LString::new(","),
        &LArray::from_vec(fields),
    );
    let sep_elems: Vec<Syntax> = LArray::<Syntax>::from_obj(sep.into_obj())
        .iter()
        .cloned()
        .collect();
    let fields_node = node(&null_kind, sep_elems);
    let body = node(
        &term("structInst"),
        vec![
            Syntax::atom(info.clone(), LString::new("{")),
            null0.clone(),
            node(&term("structInstFields"), vec![fields_node]),
            node(&term("optEllipsis"), vec![null0.clone()]),
            null0,
            Syntax::atom(info.clone(), LString::new("}")),
        ],
    );
    let body_info = match (
        slean_init::core_data::init::prelude::source_info_get_pos_q(&start_info, false).get(),
        slean_init::core_data::init::prelude::source_info_get_tail_pos_q(&end_info, false).get(),
    ) {
        (Some(s), Some(e)) => SourceInfo::synthetic(s.clone(), e.clone(), true),
        _ => SourceInfo::none(),
    };
    let body = slean_init::core_data::init::meta::defs::syntax_set_info(body_info, body);
    match where_decls_q {
        Some(d) => crate::elab::binders::expand_where_decls(d, body, ctx, st),
        None => <Out as EResultApi<_, _, _>>::ok(body, st),
    }
}

/// `ExprWithHoles.getHoles e`: the synthetic opaque metavariables of `e` (no delayed assignments,
/// no `let rec` placeholders), in creation order.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.ExprWithHoles.getHoles",
    boxed
)]
pub fn expr_with_holes_get_holes(
    m: &mut TermM<'_>,
    e: lean_types::lean::elab::mutual_def::ExprWithHoles,
) -> Result<LArray<lean_types::lean::expr::MVarId>> {
    use lean_types::lean::elab::mutual_def::ExprWithHolesApi;
    let r = e.r#ref().clone();
    crate::elab::term::term_elab_m::with_ref(m, &r, move |m| {
        let goals = crate::meta::collect_mvars::exports::get_mvars_no_delayed(
            m.inner_mut(),
            e.expr().clone(),
        )?;
        let mut kept = Vec::new();
        for g in goals.iter() {
            // `MetavarKind.syntheticOpaque`
            if crate::meta::meta_basic::exports::mvar_id_get_kind(m.inner_mut(), g.clone())? == 2 {
                kept.push(g.clone());
            }
        }
        let mut kept2 = Vec::new();
        for g in kept {
            if !crate::elab::term::term_elab_m::is_let_rec_aux_mvar(m, g.clone())? {
                kept2.push(g);
            }
        }
        let mut indexed = Vec::with_capacity(kept2.len());
        for g in kept2 {
            let decl =
                crate::meta::meta_basic::exports::mvar_id_get_decl(m.inner_mut(), g.clone())?;
            use lean_types::lean::metavar_context::MetavarDeclApi;
            indexed.push((decl.index().clone(), g));
        }
        // `insertionSort (·.fst < ·.fst)`: stable
        indexed.sort_by(|a, b| a.0.cmp(&b.0));
        Ok(LArray::from_vec(
            indexed.into_iter().map(|(_, g)| g).collect(),
        ))
    })
}

// `mixHash` (`lean_uint64_mix_hash`): the workspace's one copy.
use slean_base::hash::mix_hash;

/// `Command.elabMutualDef ds`: the definitions of a `mutual` block (or a single definition):
/// their modifiers and views, the header snapshots of the incremental elaborator (reused from the
/// previous version when every header up to this one is unchanged), then `Term.elabMutualDef` and
/// the "goals accomplished" task in `runTermElabM`.
#[lean_obj::lean_export("Lean.Elab.Command.elabMutualDef", boxed)]
pub fn command_elab_mutual_def(
    m: &mut lean_types::monad::CommandM<'_>,
    ds: LArray<lean_types::init::prelude::Syntax>,
) -> Result<()> {
    use crate::elab::port_util::{arg, is_of_kind};
    use lean_types::init::prelude::Syntax;
    use lean_types::lean::elab::command::ContextApi as CommandContextApi;
    use lean_types::lean::elab::decl_modifiers::ModifiersApi;
    use lean_types::lean::elab::def_view::{
        DefParsed, DefParsedApi, DefsParsedSnapshot, DefsParsedSnapshotApi, HeaderProcessedSnapshot,
    };
    use lean_types::lean::language::basic::{
        Snapshot, SnapshotApi, SnapshotBundle, SnapshotBundleApi, SnapshotTask, SnapshotTaskApi,
        SyntaxGuarded, SyntaxGuardedApi,
    };
    use lean_types::lean::util::trace::{TraceState, TraceStateApi};
    let opts = {
        use lean_types::lean::elab::command::scope::ScopeApi;
        crate::elab::command::get_scope(m)?.opts().clone()
    };
    let header_promises: Vec<
        lean_types::init::system::promise::Promise<LOption<HeaderProcessedSnapshot>>,
    > = ds
        .iter()
        .map(|_| lean_types::externs::init::system::promise::new())
        .collect();
    let snap_q = m.ctx().snap_q().clone();
    let defs_parsed_type_name = {
        use lean_types::init::dynamic::TypeNameApi;
        lean_types::init::dynamic::TypeName::<DefsParsedSnapshot>::mk(
            name_of(&["Lean", "Elab", "DefsParsedSnapshot"]).into_obj(),
        )
    };
    let mut views: Vec<DefView> = Vec::new();
    let mut defs: Vec<DefParsed> = Vec::new();
    let mut reused_all_headers = true;
    for (i, header_promise) in header_promises.iter().enumerate().take(ds.len()) {
        let d = ds.get(i).cloned().expect("a definition");
        let is_example = is_of_kind(
            &arg(&d, 1),
            &name_of(&["Lean", "Parser", "Command", "example"]),
        );
        let modifiers = crate::elab::decl_modifiers::elab_modifiers_cmd(
            m,
            lean_types::init::prelude::TSyntax::from_obj(arg(&d, 0).into_obj()),
            is_example,
        )?;
        if ds.len() > 1 && crate::elab::decl_modifiers::modifiers_is_nonrec(&modifiers) {
            crate::elab::syntax::throw_error_at_cmd::<()>(
                m,
                &d,
                text("invalid use of 'nonrec' modifier in 'mutual' block"),
            )?;
        }
        let env = m.with_state(|s| {
            use lean_types::lean::elab::command::StateApi;
            s.env().clone()
        });
        let is_exporting = crate::elab::decl_modifiers::visibility_is_inferred_public(
            &env,
            modifiers.visibility(),
        );
        let (mods, d1) = (modifiers.clone(), arg(&d, 1));
        let mut view = with_exporting_cmd(m, is_exporting, |m| {
            crate::elab::def_view::mk_def_view(m, mods.clone(), d1.clone())
        })?;
        // `view.value matches `(declVal| := rfl)`
        if view.kind() != DefKind::Example {
            let value = view.value().clone();
            let matches_rfl = is_of_kind(
                &value,
                &name_of(&["Lean", "Parser", "Command", "declValSimple"]),
            ) && slean_init::core_data::init::prelude::syntax_matches_ident(
                &arg(&value, 1),
                &name_of(&["rfl"]),
            ) && {
                let suffix = arg(&value, 2);
                is_of_kind(
                    &suffix,
                    &name_of(&["Lean", "Parser", "Termination", "suffix"]),
                ) && slean_init::core_data::init::prelude::syntax_matches_null(
                    arg(&suffix, 0),
                    &Nat::from_u64(0),
                ) && slean_init::core_data::init::prelude::syntax_matches_null(
                    arg(&suffix, 1),
                    &Nat::from_u64(0),
                )
            } && slean_init::core_data::init::prelude::syntax_matches_null(
                arg(&value, 3),
                &Nat::from_u64(0),
            );
            if matches_rfl {
                view = crate::elab::def_view::def_view_mark_def_eq(view);
            }
        }
        let full_header_ref =
            slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
                arg(&d, 0),
                view.header_ref().clone(),
            ]));
        if let Some(snap) = snap_q.get() {
            // `old?`: the previous version's header snapshot when this and all previous headers are unchanged
            let old_q: LOption<SyntaxGuarded<SnapshotTask<LOption<HeaderProcessedSnapshot>>>> =
                (|| {
                    if !reused_all_headers {
                        return None;
                    }
                    let old = snap.old_q().get()?;
                    let typed = crate::elab::language::basic::entry_to_typed_q_as(
                        &defs_parsed_type_name,
                        &crate::elab::language::basic::get_as(old.val().clone()),
                    );
                    let old = typed.get()?.clone();
                    let old_parsed = old.defs().get(i)?.clone();
                    if !crate::data::vocab::syntax::eq_with_info_and_trace_reuse(
                        &opts,
                        full_header_ref.clone(),
                        old_parsed.full_header_ref().clone(),
                    ) {
                        return None;
                    }
                    Some(SyntaxGuarded::mk(
                        Syntax::missing(),
                        old_parsed.header_processed_snap().clone(),
                    ))
                })()
                .map_or(LOption::none(), LOption::some);
            let had_old = old_q.get().is_some();
            view = view.with_header_snap_q(LOption::some(SnapshotBundle::mk(
                old_q,
                header_promise.clone(),
            )));
            if let Some(old) = snap.old_q().get() {
                if !had_old {
                    let inst =
                        crate::lean_globals::lean::language::basic::INST_TO_SNAPSHOT_TREE_DYNAMIC_SNAPSHOT
                            .get()
                            .clone();
                    crate::elab::language::basic::entry_cancel_rec_full(
                        ::lean_obj::retype(inst),
                        ::lean_obj::retype(old.val().clone()),
                    );
                }
            }
            let cancel_tk = m.ctx().cancel_tk_q().clone();
            let stx_q = LOption::some(d.clone());
            let range = crate::elab::language::basic::default_reporting_range(&stx_q);
            let task = promise_result_d(header_promise, LOption::none());
            defs.push(DefParsed::mk(
                full_header_ref,
                SnapshotTask::mk(stx_q, range, cancel_tk, task),
            ));
            reused_all_headers = reused_all_headers && had_old;
        }
        views.push(view);
    }
    // `{ defs, diagnostics := .empty : DefsParsedSnapshot }` (`desc := decl_name%.toString`)
    let snapshot = Snapshot::mk(
        slean_init::core_data::init::data::to_string::name::name_to_string(
            name_of(&["Lean", "Elab", "Command", "elabMutualDef"]),
            true,
        ),
        crate::elab::language::basic::diagnostics_empty(),
        LOption::none(),
        TraceState::mk(
            0,
            slean_rt::containers::persistent_array::PersistentArrayExt::empty(),
        ),
        false,
    );
    let mut post_body_promise_q: LOption<
        lean_types::init::system::promise::Promise<lean_types::lean::language::basic::SnapshotTree>,
    > = LOption::none();
    let dflt_tree =
        crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_TREE_DEFAULT
            .get()
            .clone();
    let mut post_body_snap = lean_types::lean::language::basic::SnapshotTask::mk(
        LOption::none(),
        lean_types::lean::language::basic::ReportingRange::inherit(),
        LOption::none(),
        lean_obj::LTask::pure(dflt_tree.clone()),
    );
    if let Some(snap) = snap_q.get() {
        // Lean v4.38 (`MutualDef.lean`): the new version redoes all work after the body even if
        // it reuses the body itself, so cancel the previous version's `postBodySnap` immediately.
        if let Some(old) = snap.old_q().get() {
            let typed = crate::elab::language::basic::entry_to_typed_q_as(
                &defs_parsed_type_name,
                &crate::elab::language::basic::get_as(old.val().clone()),
            );
            if let Some(old_defs) = typed.get() {
                let id_inst = Closure::from_fn(1, |args| args[0].clone()).into_obj();
                crate::elab::language::basic::cancel_rec(
                    id_inst,
                    ::lean_obj::retype(old_defs.post_body_snap().clone()),
                );
            }
        }
        let post_body_promise: lean_types::init::system::promise::Promise<
            lean_types::lean::language::basic::SnapshotTree,
        > = lean_types::externs::init::system::promise::new();
        let range_opt = ds.get(0).and_then(|d0| {
            use lean_types::lean::syntax::{Range, RangeApi as _};
            crate::data::vocab::syntax::get_range_q(&arg(d0, 1), false)
                .get()
                .map(|r| Range::mk(r.start().clone(), r.start().clone()))
        });
        let reporting_range =
            crate::elab::language::basic::of_option_inheriting(LOption::from_option(range_opt));
        let task = promise_result_d(&post_body_promise, dflt_tree);
        post_body_snap = lean_types::lean::language::basic::SnapshotTask::mk(
            LOption::none(),
            reporting_range,
            LOption::none(),
            task,
        );
        post_body_promise_q = LOption::some(post_body_promise);
    }
    let defs_parsed_snap = DefsParsedSnapshot::mk(snapshot, LArray::from_vec(defs), post_body_snap);
    if let Some(snap) = snap_q.get() {
        // `.ofTyped defsParsedSnap` (the generic declaration on the snapshot's `TypeName` and
        // `ToSnapshotTree`)
        let dynamic = crate::elab::language::basic::dynamic_snapshot_of_typed(
            lean_types::init::dynamic::TypeName::from_obj(defs_parsed_type_name.clone().into_obj()),
            ::lean_obj::retype(crate::lean_globals::lean::elab::def_view::INST_TO_SNAPSHOT_TREE_DEFS_PARSED_SNAPSHOT
                .get()
                .clone()),
            ::lean_obj::retype(defs_parsed_snap.clone()),
        );
        lean_types::externs::init::system::promise::resolve(dynamic, snap.new());
    }
    let sc = crate::elab::command::get_scope(m)?;
    // `hash (views.map (·.declId[0].getId))`: `Array`'s `Hashable` folds `mixHash` from 7
    let h = views.iter().fold(7u64, |h, v| {
        let id = slean_init::core_data::init::prelude::syntax_get_id(&arg(v.decl_id(), 0));
        mix_hash(h, crate::data::data::name::hash_ex(id))
    });
    let views = LArray::from_vec(views);
    let (elab, _scope_elab) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let vars =
                LArray::<Expr>::from_obj(args.into_iter().next().expect("the section variables"));
            (|| -> Result<()> {
                term_elab_mutual_def(
                    m,
                    vars,
                    sc.clone(),
                    views.clone(),
                    post_body_promise_q.clone(),
                )?;
                log_goals_accomplished_snapshot_task(m, views.clone(), defs_parsed_snap.clone())?;
                Ok(())
            })()
            .map(|_| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj())
        },
    );
    let (run, _scope_run) = crate::elab::scoped::scoped_monadic_fn::<
        lean_types::monad::CommandFamily,
    >(0, move |m, _| {
        crate::elab::command::run_term_elab_m(m, elab.clone().into_obj()).map_err(|e| e.into_obj())
    });
    crate::elab::command::with_init_quot_context(
        m,
        LOption::some(lean_types::Boxed::new(h)),
        run.into_obj(),
    )?;
    Ok(())
}

/// `logGoalsAccomplishedSnapshotTask views defsParsedSnap`: in the server, a snapshot task that
/// waits for the whole snapshot tree of the block and then logs a silent "Goals accomplished!" for
/// its theorems and `Prop`-typed examples when nothing in it is an error or contains `sorry`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.logGoalsAccomplishedSnapshotTask",
    boxed
)]
pub fn log_goals_accomplished_snapshot_task(
    m: &mut TermM<'_>,
    views: LArray<DefView>,
    defs_parsed_snap: lean_types::lean::elab::def_view::DefsParsedSnapshot,
) -> Result<()> {
    use lean_types::lean::data::options::OptionApi;
    use lean_types::lean::elab::def_view::{
        DefParsedApi, DefsParsedSnapshotApi, HeaderProcessedSnapshotApi,
    };
    use lean_types::lean::language::basic::{
        DiagnosticsApi, ReportingRange, ReportingRangeApi, Snapshot, SnapshotApi, SnapshotTask,
        SnapshotTaskApi, SnapshotTree, SnapshotTreeApi,
    };
    use lean_types::lean::message::BaseMessageApi;
    use lean_types::lean::util::trace::{TraceState, TraceStateApi};
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let in_server = crate::lean_globals::lean::core_m::IN_SERVER.get().clone();
    if !crate::elab::options::get_bool_option(&opts, in_server.name(), in_server.def_value().get())
    {
        return Ok(());
    }
    let views: Vec<(lean_types::init::prelude::Syntax, DefKind)> = views
        .iter()
        .map(|v| (v.r#ref().clone(), v.kind()))
        .collect();
    let current_log = crate::env::core_m_ops::get_message_log(m.inner_mut().inner_mut())?;
    let tree_of = crate::elab::language::basic::to_snapshot_tree(
        ::lean_obj::retype(
            crate::lean_globals::lean::elab::def_view::INST_TO_SNAPSHOT_TREE_DEFS_PARSED_SNAPSHOT
                .get()
                .clone(),
        ),
        ::lean_obj::retype(defs_parsed_snap.clone()),
    );
    let mut snaps: Vec<SnapshotTask<SnapshotTree>> = vec![SnapshotTask::<SnapshotTree>::from_obj(
        crate::elab::language::basic::finished(LOption::none(), tree_of.into_obj()).into_obj(),
    )];
    let core_tasks = m.inner().inner().with_state(|s| {
        use lean_types::lean::core_m::StateApi;
        s.snapshot_tasks().clone()
    });
    snaps.extend(core_tasks.iter().cloned());
    // `{ diagnostics := .empty }` (`desc := decl_name%.toString`)
    let element = Snapshot::mk(
        slean_init::core_data::init::data::to_string::name::name_to_string(
            crate::core::private_name::mk_private_name_core(
                name_of(&["Lean", "Elab", "MutualDef"]),
                name_of(&["Lean", "Elab", "Term", "logGoalsAccomplishedSnapshotTask"]),
            ),
            true,
        ),
        crate::elab::language::basic::diagnostics_empty(),
        LOption::none(),
        TraceState::mk(
            0,
            slean_rt::containers::persistent_array::PersistentArrayExt::empty(),
        ),
        false,
    );
    let tree = SnapshotTree::mk(element, LArray::from_vec(snaps));
    // `act` runs on another thread (wrapAsyncAsSnapshot): what it captures is shared
    let (tree_sh, dps_sh, log_sh) = (
        lean_obj::Shared::new(tree.clone()),
        lean_obj::Shared::new(defs_parsed_snap.clone()),
        lean_obj::Shared::new(current_log),
    );
    let refs_sh = lean_obj::Shared::new(LArray::from_vec(
        views.iter().map(|(r, _)| r.clone()).collect::<Vec<_>>(),
    ));
    let kinds: Vec<DefKind> = views.iter().map(|(_, k)| *k).collect();
    let act = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, move |m, _| {
        let (tree2, dps, current_log, refs) = (
            tree_sh.get().clone(),
            dps_sh.get().clone(),
            log_sh.get().clone(),
            refs_sh.get().clone(),
        );
        (|| -> Result<()> {
            let mut logs: Vec<lean_types::lean::message::MessageLog> =
                crate::elab::language::basic::get_all(tree2.clone())
                    .iter()
                    .map(|s| s.diagnostics().msg_log().clone())
                    .collect();
            logs.push(current_log.clone());
            let has_sorry_tag = name_of(&["hasSorry"]);
            let has_error_or_sorry = logs.iter().any(|log| {
                {
                    use slean_rt::containers::persistent_array::PersistentArrayExt;
                    crate::data::vocab::message::reported_plus_unreported(log.clone()).foldl(
                        Vec::new(),
                        |mut v, x| {
                            v.push(x.clone());
                            v
                        },
                    )
                }
                .iter()
                .any(|msg| {
                    msg.severity() == lean_types::lean::message::MessageSeverity::Error || {
                        let tag = has_sorry_tag.clone();
                        let (p, _scope_p) = crate::elab::scoped::scoped_fn(1, move |args| {
                            let n = Name::from_obj(args.into_iter().next().expect("a tag"));
                            lean_obj::Obj::boxed(name_beq(&n, &tag) as usize)
                        });
                        crate::data::vocab::message::has_tag(p.into_obj(), msg.data().clone())
                    }
                })
            });
            if has_error_or_sorry {
                return Ok(());
            }
            for (d, (r, kind)) in dps.defs().iter().zip(refs.iter().zip(kinds.iter())) {
                let log_goals_accomplished = |m: &mut TermM<'_>| -> Result<()> {
                    let msg = MessageData::tagged(
                        name_of(&["goalsAccomplished"]),
                        crate::m!("Goals accomplished!"),
                    );
                    // `severity := .information`, `isSilent := true`
                    crate::core::rt::log::log_at(
                        m,
                        r,
                        msg,
                        lean_types::lean::message::MessageSeverity::Information,
                        true,
                    )?;
                    Ok(())
                };
                match kind {
                    DefKind::Theorem => log_goals_accomplished(m)?,
                    DefKind::Example => {
                        let processed =
                            crate::elab::language::basic::get_as(d.header_processed_snap().clone());
                        let Some(processed) = processed.get() else {
                            continue;
                        };
                        let ty = processed.view_().r#type().clone();
                        if !crate::meta::infer_type::exports::is_prop(m.inner_mut(), ty)? {
                            continue;
                        }
                        log_goals_accomplished(m)?;
                    }
                    _ => continue,
                }
            }
            Ok(())
        })()
        .map(|_| lean_obj::Obj::boxed(0))
        .map_err(|e| e.into_obj())
    });
    let f = crate::elab::term::term_elab_m::wrap_async_as_snapshot(
        m,
        act.into_obj(),
        LOption::none(),
        slean_init::core_data::init::data::to_string::name::name_to_string(
            crate::core::private_name::mk_private_name_core(
                name_of(&["Lean", "Elab", "MutualDef"]),
                name_of(&["Lean", "Elab", "Term", "logGoalsAccomplishedSnapshotTask"]),
            ),
            true,
        ),
    )?;
    let wait = crate::elab::language::basic::wait_all(tree);
    let task = lean_types::externs::init::system::io::base_io_map_task::<lean_obj::Obj, SnapshotTree>(
        f,
        wait,
        Nat::from_u64(0),
        false,
    );
    crate::env::core_m_ops::log_snapshot_task(
        m.inner_mut().inner_mut(),
        SnapshotTask::mk(
            LOption::none(),
            ReportingRange::skip(),
            LOption::none(),
            task,
        ),
    )?;
    Ok(())
}

/// `Term.elabMutualDef vars sc views postBodySnap?`: the definitions of a mutual block (examples
/// without changing the environment, with their diagnostics reported).
#[lean_obj::lean_export("Lean.Elab.Term.elabMutualDef", boxed)]
pub fn term_elab_mutual_def(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    sc: lean_types::lean::elab::command::scope::Scope,
    views: LArray<DefView>,
    post_body_snap_q: LOption<
        lean_types::init::system::promise::Promise<lean_types::lean::language::basic::SnapshotTree>,
    >,
) -> Result<()> {
    {
        if !is_example(&views) {
            return elab_mutual_def_go(m, vars, sc, views, post_body_snap_q);
        }
        // `withoutModifyingEnv do withSaveInfoContext do try go finally reportDiag`
        use crate::core::rt::CoreOps;
        let saved_env = m.inner().inner().env();
        let env = crate::env::environment::unlock_async(saved_env.clone());
        // `withEnv env x`: `setEnv env`, then `x`, then `setEnv saved` (also when `x` fails), each a
        // `MetaM` `modifyEnv` that resets Meta's caches as well as Core's
        crate::meta::imports::meta_modify_env(m.inner_mut(), |_| env);
        let r = crate::elab::info_tree::main::with_save_info_context_term(m, |m| {
            let r = elab_mutual_def_go(m, vars, sc, views, post_body_snap_q);
            let d = crate::meta::diagnostics::exports::report_diag(m.inner_mut());
            match (r, d) {
                (_, Err(e)) => Err(e),
                (Err(e), Ok(_)) => Err(e),
                (Ok(()), Ok(_)) => Ok(()),
            }
        });
        crate::meta::imports::meta_modify_env(m.inner_mut(), |_| saved_env);
        r
    }
}

/// `elabMutualDef.go`: declaration names, headers (with the instance reducibility default),
/// then the bodies (asynchronously for a single theorem when `Elab.async` is set), the
/// class-typed definition warning and the declaration ranges.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.elabMutualDef.go",
    boxed
)]
pub fn elab_mutual_def_go(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    sc: lean_types::lean::elab::command::scope::Scope,
    views: LArray<DefView>,
    post_body_snap_q: LOption<
        lean_types::init::system::promise::Promise<lean_types::lean::language::basic::SnapshotTree>,
    >,
) -> Result<()> {
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    use lean_types::lean::elab::decl_modifiers::{
        ComputeKind, ExpandDeclIdResultApi, ModifiersApi,
    };
    let body_promises: Vec<
        lean_types::init::system::promise::Promise<
            LOption<lean_types::lean::elab::def_view::BodyProcessedSnapshot>,
        >,
    > = views
        .iter()
        .map(|_| lean_types::externs::init::system::promise::new())
        .collect();
    let tac_promises: Vec<
        lean_types::init::system::promise::Promise<
            lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
        >,
    > = views
        .iter()
        .map(|_| lean_types::externs::init::system::promise::new())
        .collect();
    let mut expanded = Vec::with_capacity(views.len());
    for view in views.iter() {
        let v = view.clone();
        let r = crate::elab::term::term_elab_m::with_ref(m, view.header_ref(), move |m| {
            let ns = m.inner().inner().ctx().to_cold().curr_namespace().clone();
            let level_names = crate::elab::term::term_elab_m::get_level_names(m)?;
            // `Term.expandDeclId`: also rejects a name of a section variable
            crate::elab::term::elab_term::expand_decl_id(
                m,
                ns,
                level_names,
                v.decl_id(),
                v.modifiers(),
            )
        })?;
        expanded.push(r);
    }
    for (view, decl_id) in views.iter().zip(expanded.iter()) {
        let name = decl_id.decl_name().clone();
        match view.modifiers().compute_kind() {
            ComputeKind::Meta => {
                crate::elab::port_util::meta_modify_env(m.inner_mut(), move |env| {
                    crate::compiler_ir::compiler::meta_attr::mark_meta(env, name)
                })
            }
            ComputeKind::Noncomputable => {
                crate::elab::port_util::meta_modify_env(m.inner_mut(), move |env| {
                    crate::compiler_ir::compiler::noncomputable_attr::add_noncomputable(env, name)
                })
            }
            _ => {}
        }
    }
    let is_exporting = views.iter().any(|v| {
        v.kind() != DefKind::Example
            || crate::elab::decl_modifiers::modifiers_is_public(v.modifiers())
    }) && expanded
        .iter()
        .any(|e| !crate::core::private_name::is_private_name(e.decl_name()));
    let expanded = LArray::from_vec(expanded);
    let body_promises = LArray::from_vec(body_promises);
    let tac_promises = LArray::from_vec(tac_promises);
    // `withExporting (isExporting := ...) do withSaveInfoContext do ...`
    with_exporting_term(m, is_exporting, |m| {
        crate::elab::info_tree::main::with_save_info_context_term(m, |m| {
            elab_mutual_def_go_body(
                m,
                &vars,
                &sc,
                &views,
                &expanded,
                body_promises,
                tac_promises,
                post_body_snap_q,
            )
        })
    })?;
    Ok(())
}

/// `elabMutualDef.go`'s body inside `withExporting` and `withSaveInfoContext`.
#[allow(clippy::too_many_arguments)]
fn elab_mutual_def_go_body(
    m: &mut TermM<'_>,
    vars: &LArray<Expr>,
    sc: &lean_types::lean::elab::command::scope::Scope,
    views: &LArray<DefView>,
    expanded: &LArray<lean_types::lean::elab::decl_modifiers::ExpandDeclIdResult>,
    body_promises: LArray<
        lean_types::init::system::promise::Promise<
            LOption<lean_types::lean::elab::def_view::BodyProcessedSnapshot>,
        >,
    >,
    tac_promises: LArray<
        lean_types::init::system::promise::Promise<
            lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
        >,
    >,
    post_body_snap_q: LOption<
        lean_types::init::system::promise::Promise<lean_types::lean::language::basic::SnapshotTree>,
    >,
) -> Result<()> {
    use lean_types::lean::data::options::OptionApi;
    use lean_types::lean::elab::attributes::AttributeApi;
    use lean_types::lean::elab::decl_modifiers::{ExpandDeclIdResultApi, ModifiersApi};
    use lean_types::lean::elab::def_view::DefViewElabHeaderDataApi;
    let headers = elab_headers(
        m,
        views.clone(),
        expanded.clone(),
        body_promises,
        tac_promises,
    )?;
    let headers = level_m_var_to_param_headers(m, views, headers)?;
    // `for header in headers do pushInfoLeaf (.ofCustomInfo { stx := header.value, value := .mk
    // ({ header with isProof := ← isProp header.type } : DeclValueInfo) })`
    for header in headers.iter() {
        use lean_types::init::dynamic::TypeNameApi as _;
        use lean_types::lean::elab::def_view::DefViewApi as _;
        use lean_types::lean::elab::info_tree::types::{
            CustomInfo, CustomInfoApi as _, Info, InfoApi as _,
        };
        use lean_types::lean::elab::term::term_elab_m::{DeclValueInfo, DeclValueInfoApi as _};
        let is_proof =
            crate::meta::infer_type::exports::is_prop(m.inner_mut(), header_type(header))?;
        let view = header.to_def_view();
        let info = DeclValueInfo::mk(
            header.to_def_view_elab_header_data().decl_name().clone(),
            view.header_ref().clone(),
            is_proof,
        );
        let type_name = lean_types::init::dynamic::TypeName::<lean_obj::Obj>::mk(
            name_of(&["Lean", "Elab", "Term", "DeclValueInfo"]).into_obj(),
        );
        let value = slean_init::system::init::dynamic::mk_impl(type_name, info.into_obj());
        crate::elab::info_tree::main::push_info_leaf(
            m,
            Info::of_custom_info(CustomInfo::mk(view.value().clone(), value)),
        );
    }
    // data instances default to `[instance_reducible]`
    let reducibility_attrs = [
        name_of(&["reducible"]),
        name_of(&["instance_reducible"]),
        name_of(&["implicit_reducible"]),
        name_of(&["irreducible"]),
    ];
    for header in headers.iter() {
        let view = header.to_def_view();
        let has_attr = view
            .modifiers()
            .attrs()
            .iter()
            .any(|a| reducibility_attrs.iter().any(|n| name_beq(a.name(), n)));
        if !has_attr && view.kind() == DefKind::Instance {
            if !crate::meta::infer_type::exports::is_prop(m.inner_mut(), header_type(header))? {
                // `ReducibilityStatus.instanceReducible`
                // `setReducibilityStatus`: `modifyEnv fun env => setReducibilityStatusCore env declName s
                // .global .anonymous`
                let n = header.to_def_view_elab_header_data().decl_name().clone();
                crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
                    crate::env::reducibility_attrs::set_reducibility_status_core(
                        env,
                        n,
                        lean_types::lean::reducibility_attrs::ReducibilityStatus::from_repr(lean_types::lean::reducibility_attrs::ReducibilityStatus::InstanceReducible
                            as u8),
                        lean_types::lean::attributes::AttributeKind::Global,
                        Name::anonymous(),
                    )
                });
            }
        }
    }
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let opt_bool = |o: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>| {
        crate::elab::options::get_bool_option(&opts, o.name(), o.def_value().get())
    };
    let mut num_pre_body_tasks: usize = 0;
    if views.len() == 1 && expanded.len() == 1 {
        let view = views.get(0).cloned().expect("a view");
        let decl_id = expanded.get(0).cloned().expect("a declaration id");
        let header0 = headers.get(0).cloned().unwrap_or_else(|| {
            crate::lean_globals::lean::elab::mutual_def::DEFAULT
                .get()
                .clone()
        });
        if opt_bool(crate::lean_globals::lean::core_m::R_ASYNC.get())
            && def_kind_is_theorem(view.kind())
            && !opt_bool(crate::lean_globals::lean::elab::mutual_def::OLD_SECTION_VARS.get())
            && !crate::data::vocab::expr::has_mvar(&header_type(&header0))
        {
            num_pre_body_tasks = crate::elab::mutual_def::elab_mutual_def_elab_async(
                m,
                vars.clone(),
                sc.clone(),
                views.clone(),
                post_body_snap_q.clone(),
                header0,
                view,
                decl_id,
            )?
            .to_small()
            .unwrap_or(0);
        } else {
            elab_mutual_def_elab_sync(m, vars.clone(), sc.clone(), views.clone(), headers.clone())?;
        }
    } else {
        elab_mutual_def_elab_sync(m, vars.clone(), sc.clone(), views.clone(), headers.clone())?;
    }
    // class-typed `def`s without a reducibility attribute
    for header in headers.iter() {
        let view = header.to_def_view();
        if view.kind() != DefKind::Def {
            continue;
        }
        let ty = header_type(header);
        // `(← isClass? header.type)` is evaluated before the option is read
        let is_class = crate::meta::basic_misc::exports::is_class_q(m.inner_mut(), ty.clone())?
            .get()
            .is_some();
        if !opt_bool(crate::lean_globals::lean::elab::mutual_def::CLASS_DEF_REDUCIBILITY.get())
            || !is_class
        {
            continue;
        }
        let head = crate::data::vocab::expr::const_name_q(&crate::data::vocab::expr::get_app_fn(
            &crate::data::vocab::expr::get_forall_body(&ty),
        ));
        let excluded = match head.get() {
            Some(n) => [
                name_of(&["Decidable"]),
                name_of(&["DecidableEq"]),
                name_of(&["Setoid"]),
            ]
            .iter()
            .any(|x| name_beq(x, n)),
            None => false,
        };
        if excluded {
            continue;
        }
        let decl_name = header.to_def_view_elab_header_data().decl_name().clone();
        let status = {
            use crate::core::rt::core_m::CoreOps;
            crate::env::reducibility_attrs::get_reducibility_status_core_ex(
                m.inner().inner().env(),
                decl_name.clone(),
            )
        };
        if status == lean_types::lean::reducibility_attrs::ReducibilityStatus::Semireducible {
            let msg = crate::m!(
                "Definition `",
                crate::data::vocab::message::message_of_name(decl_name),
                "` of class type is semireducible. Most type class instances should be instance-reducible, so consider marking this\ndefinition with `@[instance_reducible]`. If it is intentionally semireducible, this warning can be disabled with `set_option warn.classDefReducibility false`."
            );
            crate::core::rt::log::log_warning(m, msg)?;
        }
    }
    for (view, decl_id) in views.iter().zip(expanded.iter()) {
        crate::meta::declaration_range::add_declaration_ranges_for_builtin_meta(
            m.inner_mut(),
            decl_id.decl_name().clone(),
            lean_types::init::prelude::TSyntax::from_obj(lean_obj::Value::into_obj(
                view.modifiers().stx().clone(),
            )),
            view.r#ref().clone(),
        )?;
    }
    if let Some(post_body_snap) = post_body_snap_q.get() {
        use lean_types::lean::core_m::StateApi as CoreStateApi;
        use lean_types::lean::language::basic::{
            Snapshot, SnapshotApi, SnapshotTree, SnapshotTreeApi,
        };
        use lean_types::lean::util::trace::{TraceState, TraceStateApi};
        let tasks = m.inner().inner().with_state(|s| s.snapshot_tasks().clone());
        let pre: Vec<_> = tasks.iter().take(num_pre_body_tasks).cloned().collect();
        let post: Vec<_> = tasks.iter().skip(num_pre_body_tasks).cloned().collect();
        m.inner_mut()
            .inner_mut()
            .state()
            .update(|s| s.with_snapshot_tasks(LArray::from_vec(pre)));
        let empty_snap = Snapshot::mk(
            slean_init::core_data::init::data::to_string::name::name_to_string(
                name_of(&[
                    "_private",
                    "Lean",
                    "Elab",
                    "MutualDef",
                    "0",
                    "Lean",
                    "Elab",
                    "Term",
                    "elabMutualDef",
                    "go",
                ]),
                true,
            ),
            crate::elab::language::basic::diagnostics_empty(),
            LOption::none(),
            TraceState::mk(
                0,
                slean_rt::containers::persistent_array::PersistentArrayExt::empty(),
            ),
            false,
        );
        lean_types::externs::init::system::promise::resolve(
            SnapshotTree::mk(empty_snap, LArray::from_vec(post)),
            post_body_snap,
        );
    }
    Ok(())
}

/// `elabMutualDef.elabSync headers`: the bodies, then the deriving clauses.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.elabMutualDef.elabSync",
    boxed
)]
pub fn elab_mutual_def_elab_sync(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    sc: lean_types::lean::elab::command::scope::Scope,
    views: LArray<DefView>,
    headers: LArray<DefViewElabHeader>,
) -> Result<()> {
    elab_mutual_def_finish_elab(m, vars, sc, views.clone(), headers.clone())?;
    elab_mutual_def_process_deriving(m, views, &headers)?;
    Ok(())
}

/// `elabMutualDef.processDeriving headers`: the `deriving` clauses of the definitions, each in
/// the local context of the definition's body (its leading lambdas).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.elabMutualDef.processDeriving",
    boxed
)]
pub fn elab_mutual_def_process_deriving(
    m: &mut TermM<'_>,
    views: LArray<DefView>,
    headers: &LArray<DefViewElabHeader>,
) -> Result<()> {
    for (header, view) in headers.iter().zip(views.iter()) {
        let Some(class_stxs) = view.deriving_q().get().cloned() else {
            continue;
        };
        for class_stx in class_stxs.iter() {
            let dview =
                crate::tactic::elab::deriving::basic::exports::deriving_class_view_of_syntax(
                    m.inner_mut().inner_mut(),
                    lean_types::init::prelude::TSyntax::from_obj(class_stx.clone().into_obj()),
                )?;
            let decl_name = {
                use lean_types::lean::elab::def_view::DefViewElabHeaderDataApi;
                header.to_def_view_elab_header_data().decl_name().clone()
            };
            // `withRef classStx <| withLogging <| withLCtx {} {} do ...`
            let cs = class_stx.clone();
            crate::elab::term::term_elab_m::with_ref(m, &cs, |m| -> Result<()> {
                let r = (|| -> Result<()> {
                    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
                    let ctx = MetaContextApi::with_local_instances(
                        MetaContextApi::with_lctx(
                            m.inner().ctx().clone(),
                            crate::lean_globals::lean::local_context::EMPTY
                                .get()
                                .clone(),
                        ),
                        LArray::new(),
                    );
                    crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, |m| -> Result<()> {
                        let info = crate::meta::imports::without_exporting(m.inner_mut(), |mm| {
                            crate::core::rt::monad_env::get_const_info(mm, decl_name.clone())
                        })?;
                        let value = crate::data::vocab::declaration::value_bang(&info, false);
                        let (tctx, xs, _) = crate::elab::port_util::lambda_telescope_ctx(
                            m.inner_mut(),
                            value,
                            false,
                        )?;
                        crate::elab::term::term_elab_m::with_meta_ctx(m, &tctx, |m| -> Result<()> {
                            let levels: Vec<lean_types::lean::level::Level> =
                                crate::data::vocab::declaration::level_params(&info)
                                    .iter()
                                    .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
                                    .collect();
                            let decl = crate::data::vocab::expr::mk_app_n(
                                crate::data::vocab::expr::mk_const(
                                    decl_name.clone(),
                                    List::from_vec(levels),
                                ),
                                &xs,
                            );
                            crate::tactic::elab::deriving::basic::exports::process_def_deriving(
                                m,
                                dview.clone(),
                                decl,
                                false,
                                LOption::none(),
                            )?;
                            Ok(())
                        })
                    })
                })();
                // `withLogging`: `try .. catch ex => logException ex`.
                lean_obj::except::try_catch(
                    m,
                    |_| r,
                    |m, ex| crate::core::rt::log::log_exception(m, &ex),
                )
            })?;
        }
    }
    Ok(())
}

static ELAB_DEFINITION_TRACE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "definition"]));

/// `elabMutualDef.finishElab headers`: the bodies (with the `[expose]` handling and its
/// warnings), the `where ... finally` holes, the closures of the functions and their `let rec`s,
/// and the pre-definitions added.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.elabMutualDef.finishElab",
    boxed
)]
pub fn elab_mutual_def_finish_elab(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    sc: lean_types::lean::elab::command::scope::Scope,
    views: LArray<DefView>,
    headers: LArray<DefViewElabHeader>,
) -> Result<()> {
    let hs = headers.clone();
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let fun_fvars =
                LArray::<Expr>::from_obj(args.into_iter().next().expect("the function variables"));
            finish_elab_in_funs(m, &vars, &sc, &views, hs.clone(), fun_fvars)
                .map(|_| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    with_fun_local_decls(m, headers, k.into_obj())?;
    Ok(())
}

fn finish_elab_in_funs(
    m: &mut TermM<'_>,
    vars: &LArray<Expr>,
    sc: &lean_types::lean::elab::command::scope::Scope,
    views: &LArray<DefView>,
    headers: LArray<DefViewElabHeader>,
    fun_fvars: LArray<Expr>,
) -> Result<()> {
    use crate::core::rt::CoreOps;
    use crate::elab::port_util::{arg, is_of_kind};
    use lean_types::lean::data::options::OptionApi;
    use lean_types::lean::elab::attributes::AttributeApi;
    use lean_types::lean::elab::command::scope::ScopeApi;
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    let env = m.inner().inner().env();
    // `sc.attrs.any (· matches `(attrInstance| expose))`
    let in_expose_section = sc.attrs().iter().any(|a| {
        let a = lean_types::init::prelude::Syntax::from_obj(a.clone().into_obj());
        is_of_kind(&a, &name_of(&["Lean", "Parser", "Term", "attrInstance"]))
            && is_of_kind(
                &arg(&a, 0),
                &name_of(&["Lean", "Parser", "Term", "attrKind"]),
            )
            && slean_init::core_data::init::prelude::syntax_matches_null(
                arg(&arg(&a, 0), 0),
                &Nat::from_u64(0),
            )
            && is_of_kind(&arg(&a, 1), &name_of(&["Lean", "Parser", "Attr", "simple"]))
            && slean_init::core_data::init::prelude::syntax_matches_ident(
                &arg(&arg(&a, 1), 0),
                &name_of(&["expose"]),
            )
            && slean_init::core_data::init::prelude::syntax_matches_null(
                arg(&arg(&a, 1), 1),
                &Nat::from_u64(0),
            )
    });
    let mut would_be_exposed: Vec<bool> = Vec::with_capacity(headers.len());
    for header in headers.iter() {
        let view = header.to_def_view();
        let exposed = match view.kind() {
            DefKind::Abbrev => true,
            DefKind::Instance
                if !crate::meta::infer_type::exports::is_prop(
                    m.inner_mut(),
                    header_type(header),
                )? =>
            {
                true
            }
            DefKind::Def
                if (!crate::elab::decl_modifiers::modifiers_is_meta(view.modifiers())
                    || sc.is_meta())
                    && in_expose_section =>
            {
                true
            }
            _ => false,
        };
        would_be_exposed.push(exposed);
    }
    let expose = name_of(&["expose"]);
    let no_expose = name_of(&["no_expose"]);
    let has_attr = |h: &DefViewElabHeader, n: &Name| {
        h.to_def_view()
            .modifiers()
            .attrs()
            .iter()
            .any(|a| name_beq(a.name(), n))
    };
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let opt_bool = |o: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>| {
        crate::elab::options::get_bool_option(&opts, o.name(), o.def_value().get())
    };
    let warn_expose_on_private =
        opt_bool(crate::lean_globals::lean::elab::mutual_def::EXPOSE_ON_PRIVATE.get());
    let warn_redundant_expose =
        opt_bool(crate::lean_globals::lean::elab::mutual_def::REDUNDANT_EXPOSE.get());
    let is_module = crate::env::environment::header(&env).is_module();
    let is_exporting = env.is_exporting();
    let warn_at =
        |m: &mut TermM<'_>, stx: &lean_types::init::prelude::Syntax, s: &str| -> Result<()> {
            crate::core::rt::log::log_at(
                m,
                stx,
                crate::m!(s),
                lean_types::lean::message::MessageSeverity::Warning,
                false,
            )?;
            Ok(())
        };
    for (header, &exposed) in headers.iter().zip(would_be_exposed.iter()) {
        for attr in header.to_def_view().modifiers().attrs().iter() {
            // skip macro-generated attributes
            if !matches!(
                slean_init::core_data::init::prelude::syntax_get_head_info(attr.stx()).view(),
                lean_types::init::prelude::SourceInfoView::Original { .. }
            ) {
                continue;
            }
            if name_beq(attr.name(), &expose) {
                if warn_expose_on_private && is_module && !is_exporting {
                    warn_at(
                        m,
                        attr.stx(),
                        "Redundant `[expose]` attribute, it is meaningful on public definitions only",
                    )?;
                }
                if warn_redundant_expose {
                    if !is_module {
                        warn_at(
                            m,
                            attr.stx(),
                            "`@[expose]` has no effect outside a `module` file",
                        )?;
                    } else if is_exporting && exposed {
                        warn_at(
                            m,
                            attr.stx(),
                            "`@[expose]` has no effect; this declaration would be exposed by default",
                        )?;
                    }
                }
            } else if name_beq(attr.name(), &no_expose) && warn_redundant_expose {
                if !is_module {
                    warn_at(
                        m,
                        attr.stx(),
                        "`@[no_expose]` has no effect outside a `module` file",
                    )?;
                } else if is_exporting && !exposed && !has_attr(header, &expose) {
                    warn_at(
                        m,
                        attr.stx(),
                        "`@[no_expose]` has no effect; this declaration would not be exposed by default",
                    )?;
                }
            }
        }
    }
    // `withoutExporting (when := ...)`
    let when = headers
        .iter()
        .zip(would_be_exposed.iter())
        .all(|(h, &exposed)| {
            if has_attr(h, &no_expose) {
                return true;
            }
            !(exposed || has_attr(h, &expose))
        });
    let any_theorem = headers
        .iter()
        .any(|h| def_kind_is_theorem(h.to_def_view().kind()));
    // `withoutExporting (when := ...) do withOptions ... do withSaveInfoContext do ...`
    let body = |m: &mut TermM<'_>| -> Result<()> {
        crate::elab::port_util::with_options_t(
            m,
            move |opts| {
                if any_theorem {
                    let o = crate::lean_globals::lean::resolve_name::PRIVATE_IN_PUBLIC
                        .get()
                        .clone();
                    crate::data::data::options::set_bool(opts, o.name().clone(), false)
                } else {
                    opts
                }
            },
            |m| {
                crate::elab::info_tree::main::with_save_info_context_term(m, |m| {
                    finish_elab_core(m, vars, sc, views, headers.clone(), fun_fvars.clone())
                })
            },
        )
    };
    if when {
        with_exporting_term(m, false, body)
    } else {
        body(m)
    }
}

/// `finishElab`'s body inside `withSaveInfoContext`.
fn finish_elab_core(
    m: &mut TermM<'_>,
    vars: &LArray<Expr>,
    sc: &lean_types::lean::elab::command::scope::Scope,
    views: &LArray<DefView>,
    headers: LArray<DefViewElabHeader>,
    fun_fvars: LArray<Expr>,
) -> Result<()> {
    use lean_types::lean::data::options::OptionApi;
    use lean_types::lean::elab::attributes::AttributeApi;
    use lean_types::lean::elab::decl_modifiers::ModifiersApi;
    use lean_types::lean::elab::def_view::{DefViewApi as _, DefViewElabHeaderDataApi};
    use lean_types::lean::elab::mutual_def::{ExprWithHoles, ExprWithHolesApi};
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    let expose = name_of(&["expose"]);
    let no_expose = name_of(&["no_expose"]);
    let headers: Vec<DefViewElabHeader> = headers
        .iter()
        .map(|h| {
            let view = h.to_def_view().clone();
            let mods = view.modifiers().clone();
            let attrs: Vec<lean_types::lean::elab::attributes::Attribute> = mods
                .attrs()
                .iter()
                .filter(|a| !(name_beq(a.name(), &expose) || name_beq(a.name(), &no_expose)))
                .cloned()
                .collect();
            let view = view.with_modifiers(mods.with_attrs(LArray::from_vec(attrs)));
            h.clone().with_to_def_view(view)
        })
        .collect();
    let headers = LArray::from_vec(headers);
    let values: LArray<Expr> = {
        let attempt = (|| -> Result<LArray<Expr>> {
            let values = elab_fun_values(m, headers.clone(), vars.clone(), sc.clone())?;
            crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
            let mut out = Vec::with_capacity(values.len());
            for v in values.iter() {
                out.push(
                    crate::meta::basic_misc::exports::instantiate_mvars_profiling(
                        m.inner_mut(),
                        v.clone(),
                    )?,
                );
            }
            Ok(LArray::from_vec(out))
        })();
        match attempt {
            Ok(v) => v,
            Err(ex) => {
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone())
                {
                    return Err(ex);
                }
                crate::core::rt::log::log_exception(m, &ex)?;
                let mut out = Vec::with_capacity(headers.len());
                for h in headers.iter() {
                    let ty = header_type(h);
                    let id = h.to_def_view().decl_id().clone();
                    out.push(crate::elab::term::term_elab_m::with_ref(
                        m,
                        &id,
                        move |m| {
                            crate::meta::sorry::exports::mk_labeled_sorry(
                                m.inner_mut(),
                                ty,
                                true,
                                true,
                            )
                        },
                    )?);
                }
                LArray::from_vec(out)
            }
        }
    };
    let mut hs = Vec::with_capacity(headers.len());
    for h in headers.iter() {
        hs.push(instantiate_mvars_at_header(m, h.clone())?);
    }
    let headers = LArray::from_vec(hs);
    let let_recs = crate::elab::term::term_elab_m::get_let_recs_to_lift(m)?;
    let mut lr = Vec::new();
    for t in let_recs.iter() {
        lr.push(instantiate_mvars_at_let_rec_to_lift(m, t.clone())?);
    }
    let let_recs_to_lift = List::from_vec(lr.clone());
    check_let_recs_to_lift_types(m, fun_fvars.clone(), let_recs_to_lift.clone())?;
    // the `let rec`s' holes grouped by parent (`Std.HashMap`, only looked up)
    let mut exprs_with_holes: Vec<(Name, Vec<ExprWithHoles>)> = Vec::new();
    for l in lr.iter() {
        if let Some(parent) = l.parent_name_q().get() {
            let ewh = ExprWithHoles::mk(l.r#ref().clone(), l.val().clone());
            match exprs_with_holes
                .iter_mut()
                .find(|(n, _)| name_beq(n, parent))
            {
                Some(e) => e.1.push(ewh),
                None => exprs_with_holes.push((parent.clone(), vec![ewh])),
            }
        }
    }
    for (header, value) in headers.iter().zip(values.iter()) {
        let view = header.to_def_view();
        let where_finally = decl_val_to_where_finally(m, view.value().clone())?;
        let decl_name = header.to_def_view_elab_header_data().decl_name().clone();
        let mut ewhs = exprs_with_holes
            .iter()
            .find(|(n, _)| name_beq(n, &decl_name))
            .map(|(_, v)| v.clone())
            .unwrap_or_default();
        ewhs.push(ExprWithHoles::mk(view.r#ref().clone(), value.clone()));
        crate::elab::mutual_def::fill_holes_from_where_finally(
            m,
            decl_name,
            LArray::from_vec(ewhs),
            where_finally,
            view.modifiers().attrs().clone(),
        )?;
    }
    let doc_ctx = lean_types::Prod::new(
        m.inner().ctx().lctx().clone(),
        m.inner().ctx().local_instances().clone(),
    );
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let old_sec = crate::lean_globals::lean::elab::mutual_def::OLD_SECTION_VARS
        .get()
        .clone();
    let all_theorems = headers
        .iter()
        .all(|h| def_kind_is_theorem(h.to_def_view().kind()));
    let (headers2, values2, lr2, ff2, doc2) = (
        headers.clone(),
        values.clone(),
        let_recs_to_lift.clone(),
        fun_fvars.clone(),
        doc_ctx.clone(),
    );
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let vars =
                LArray::<Expr>::from_obj(args.into_iter().next().expect("the section variables"));
            (|| -> Result<()> {
                let pre_defs = crate::elab::mutual_closure::main(
                    m,
                    &vars,
                    headers2.clone(),
                    ff2.clone(),
                    values2.clone(),
                    lr2.clone(),
                )?;
                check_all_decl_names_distinct(m, &pre_defs)?;
                for p in pre_defs.iter() {
                    let p = p.clone();
                    crate::core::rt::trace::trace(m, ELAB_DEFINITION_TRACE.get(), move || {
                        crate::m!(
                            crate::data::vocab::message::message_of_name(p.decl_name().clone()),
                            " : ",
                            p.r#type().clone(),
                            " :=\n",
                            p.value().clone()
                        )
                    })?;
                }
                let all_user_level_names = get_all_user_level_names(&headers2);
                let pds = pre_defs.clone();
                let pre_defs = crate::elab::term::term_elab_m::with_level_names_r(
                    m,
                    all_user_level_names.clone(),
                    move |m| {
                        crate::elab::pre_definition::basic::level_mvar_to_param_types_pre_decls(
                            m, pds,
                        )
                    },
                )?;
                let pre_defs = crate::elab::pre_definition::basic::instantiate_mvars_at_pre_decls(
                    m, pre_defs,
                )?;
                let pre_defs = crate::elab::pre_definition::basic::share_common_pre_defs(
                    m.inner_mut().inner_mut(),
                    pre_defs,
                )?;
                let scope_level_names = crate::elab::term::term_elab_m::get_level_names(m)?;
                let pre_defs = crate::elab::pre_definition::basic::fix_level_params(
                    m,
                    pre_defs,
                    scope_level_names,
                    all_user_level_names,
                )?;
                for p in pre_defs.iter() {
                    let p = p.clone();
                    crate::core::rt::trace::trace(m, ELAB_DEFINITION_TRACE.get(), move || {
                        crate::m!(
                            "after eraseAuxDiscr, ",
                            crate::data::vocab::message::message_of_name(p.decl_name().clone()),
                            " : ",
                            p.r#type().clone(),
                            " :=\n",
                            p.value().clone()
                        )
                    })?;
                }
                crate::elab::pre_definition::main::add_pre_definitions(m, doc2.clone(), pre_defs)?;
                Ok(())
            })()
            .map(|_| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj())
        },
    );
    if all_theorems
        && !crate::elab::options::get_bool_option(&opts, old_sec.name(), old_sec.def_value().get())
    {
        // `check := false`: no repeated checks
        with_header_sec_vars(m, vars, sc, &headers, k.into_obj(), false)?;
    } else {
        with_used(m, vars, &headers, &values, let_recs_to_lift, k.into_obj())?;
    }
    for (view, fun_fvar) in views.iter().zip(fun_fvars.iter()) {
        crate::elab::binders::add_local_var_info(m, view.decl_id().clone(), fun_fvar.clone())?;
    }
    Ok(())
}

/// `fillHolesFromWhereFinally name es whereFinally attrs`: the `where ... finally` tactic block
/// run on the holes of the definition and its `let rec`s (out of the exporting context when
/// every hole is a proof, the proofs then abstracted).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.fillHolesFromWhereFinally",
    boxed
)]
pub fn fill_holes_from_where_finally(
    m: &mut TermM<'_>,
    name: Name,
    es: LArray<lean_types::lean::elab::mutual_def::ExprWithHoles>,
    where_finally: lean_types::lean::elab::where_finally::WhereFinallyView,
    attrs: LArray<lean_types::lean::elab::attributes::Attribute>,
) -> Result<()> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::environment::LeanEnvironmentApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    if crate::elab::where_finally::is_none(&where_finally) {
        return Ok(());
    }
    let mut goals: Vec<lean_types::lean::expr::MVarId> = Vec::new();
    for e in es.iter() {
        goals.extend(expr_with_holes_get_holes(m, e.clone())?.iter().cloned());
    }
    // out of the exporting context when entering proofs only (as `Term.runTactic`)
    let was_exporting = m.inner().inner().env().is_exporting();
    let mut is_no_longer_exporting = was_exporting;
    if was_exporting {
        for g in goals.iter() {
            // `g.withContext do isProp (← g.getType)` (at the `MetaM` under `TermElabM`)
            let is_prop = {
                use crate::meta::basic::MetaOps;
                m.inner_mut().with_mvar_context(g, |mm| {
                    let ty = crate::meta::tactic_util::exports::get_type(mm, g.clone())?;
                    crate::meta::infer_type::exports::is_prop(mm, ty)
                })?
            };
            if !is_prop {
                is_no_longer_exporting = false;
                break;
            }
        }
    }
    let mut goals2 = goals.clone();
    if is_no_longer_exporting {
        goals2 = Vec::with_capacity(goals.len());
        for g in goals.iter() {
            let decl =
                crate::meta::meta_basic::exports::mvar_id_get_decl(m.inner_mut(), g.clone())?;
            let e = crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
                m.inner_mut(),
                decl.lctx().clone(),
                decl.local_instances().clone(),
                decl.r#type().clone(),
                lean_types::lean::metavar_context::MetavarKind::from_repr(decl.kind() as u8),
                decl.user_name().clone(),
                Nat::from_u64(0),
            )?;
            goals2.push(crate::data::vocab::expr::mvar_id_bang(&e));
        }
    }
    let (goals, goals2) = (LArray::from_vec(goals), LArray::from_vec(goals2));
    let (body, _scope_body) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            // `Lean.Elab.Term.TermElabM.run'`: a fresh term context and state
            let (name, wf, attrs, goals, goals2) = (
                name.clone(),
                where_finally.clone(),
                attrs.clone(),
                goals.clone(),
                goals2.clone(),
            );
            let (inner, _scope_inner) = crate::elab::scoped::scoped_monadic_fn::<
                lean_types::monad::TermFamily,
            >(0, move |m, _| {
                fill_holes_run(
                    m,
                    &name,
                    &wf,
                    &attrs,
                    &goals,
                    &goals2,
                    was_exporting,
                    is_no_longer_exporting,
                )
                .map(|_| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
            });
            let st =
                crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
                    .get()
                    .clone();
            crate::elab::term::term_elab_m::term_elab_m_run_prime(
                m.inner_mut(),
                inner.into_obj(),
                crate::elab::port_util::default_term_context(),
                st,
            )
            .map_err(|e| e.into_obj())
        });
    with_exporting_term(m, was_exporting && !is_no_longer_exporting, |m| {
        run_term_action(m, body.into_obj())
    })?;
    Ok(())
}

/// `fillHolesFromWhereFinally`'s body inside `TermElabM.run'`.
#[allow(clippy::too_many_arguments)]
fn fill_holes_run(
    m: &mut TermM<'_>,
    name: &Name,
    where_finally: &lean_types::lean::elab::where_finally::WhereFinallyView,
    attrs: &LArray<lean_types::lean::elab::attributes::Attribute>,
    goals: &LArray<lean_types::lean::expr::MVarId>,
    goals2: &LArray<lean_types::lean::expr::MVarId>,
    was_exporting: bool,
    is_no_longer_exporting: bool,
) -> Result<()> {
    use lean_types::lean::elab::where_finally::WhereFinallyViewApi;
    let (name, wf, goals, goals2) = (
        name.clone(),
        where_finally.clone(),
        goals.clone(),
        goals2.clone(),
    );
    crate::elab::port_util::with_deprecation_context_from_attrs(m, attrs, move |m| {
        crate::elab::port_util::with_decl_name(m, name.clone(), move |m| {
            let r = wf.r#ref().clone();
            let (wf, goals, goals2) = (wf.clone(), goals.clone(), goals2.clone());
            crate::elab::term::term_elab_m::with_ref(m, &r, move |m| {
                if goals.len() == 0 {
                    return Ok(lean_obj::Obj::boxed(0));
                }
                // make info from `runTactic` available
                for g in goals2.iter() {
                    let t = <lean_types::lean::elab::info_tree::types::InfoTree as lean_types::lean::elab::info_tree::types::InfoTreeApi>::hole(g.clone());
                    crate::elab::info_tree::main::push_info_tree(m, t);
                }
                // assign goals
                let (gl, wf2) = (goals2.clone(), wf.clone());
                let (tac, _scope_tac) = crate::elab::scoped::scoped_monadic_fn::<
                    lean_types::monad::TacticFamily,
                >(0, move |t, _| {
                    (|| -> Result<()> {
                        crate::tactic::elab::tactic::basic::exports::set_goals(
                            t,
                            List::from_vec(gl.iter().cloned().collect()),
                        )?;
                        let stx = wf2.tactic().raw().clone();
                        let (x, _scope_x) = crate::elab::scoped::scoped_monadic_fn::<
                            lean_types::monad::TacticFamily,
                        >(0, move |t, _| {
                            crate::tactic::elab::tactic::basic::exports::eval_tactic_export(
                                t,
                                stx.clone(),
                            )
                            .map(|()| lean_obj::Obj::boxed(0))
                            .map_err(|e| e.into_obj())
                        });
                        crate::tactic::elab::tactic::basic::exports::with_tactic_info_context(
                            t,
                            wf2.r#ref().clone(),
                            x.into_obj(),
                        )?;
                        Ok(())
                    })()
                    .map(|_| lean_obj::Obj::boxed(0))
                    .map_err(|e| e.into_obj())
                });
                let first = goals2.get(0).cloned().expect("a goal");
                let remaining = crate::tactic::elab::tactic::basic::exports::tactic_run(
                    m,
                    first,
                    tac.into_obj(),
                )?;
                // complain if any goals remain
                if remaining.iter().next().is_some() {
                    crate::tactic::elab::tactic::basic::exports::report_unsolved_goals(
                        m.inner_mut(),
                        remaining,
                    )?;
                }
                if is_no_longer_exporting {
                    for (mvar_id, mvar_id2) in goals.iter().zip(goals2.iter()) {
                        let mut e = {
                            use crate::meta::basic::MetaOps;
                            m.inner_mut()
                                .instantiate_mvars(crate::data::vocab::expr::mk_mvar(
                                    mvar_id2.clone(),
                                ))
                        };
                        if !crate::data::vocab::expr::is_fvar(&e) {
                            // `mvarId2.withContext <| withExporting (isExporting := wasExporting) <|
                            // abstractProof e (postprocessType := pure)`
                            let e2 = e.clone();
                            e = crate::elab::term::term_elab_m::with_mvar_context(
                                m,
                                mvar_id2,
                                |m| {
                                    with_exporting_term(m, was_exporting, |m| {
                                        crate::meta::abstract_nested_proofs::abstract_proof(
                                            m.inner_mut(),
                                            &e2,
                                            true,
                                            &mut |_m, ty| Ok(ty),
                                        )
                                    })
                                },
                            )?;
                        }
                        crate::meta::imports::mvar_id_assign(m.inner_mut(), mvar_id.clone(), e)?;
                    }
                }
                Ok(lean_obj::Obj::boxed(0))
            })
        })
    })?;
    Ok(())
}

/// `elabMutualDef.elabAsync header view declId`: a single theorem elaborated asynchronously. Its
/// signature is committed now; the body, kernel checking and deriving run in a snapshot task,
/// their info trees landing in a hole of the main info tree.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.elabMutualDef.elabAsync",
    boxed
)]
pub fn elab_mutual_def_elab_async(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    sc: lean_types::lean::elab::command::scope::Scope,
    views: LArray<DefView>,
    post_body_snap_q: LOption<
        lean_types::init::system::promise::Promise<lean_types::lean::language::basic::SnapshotTree>,
    >,
    header: DefViewElabHeader,
    view: DefView,
    decl_id: lean_types::lean::elab::decl_modifiers::ExpandDeclIdResult,
) -> Result<Nat> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::data::options::OptionApi;
    use lean_types::lean::elab::decl_modifiers::{ExpandDeclIdResultApi, ModifiersApi};
    use lean_types::lean::elab::def_view::DefViewElabHeaderDataApi;
    use lean_types::lean::elab::info_tree::types::{InfoStateApi, InfoTree, InfoTreeApi};
    use lean_types::lean::environment::{
        AddConstAsyncResultApi, ConstantKind, EnvironmentHeaderApi, LeanEnvironmentApi,
    };
    // `assert! view.kind.isTheorem`: the caller only goes async for theorems
    let decl_name = decl_id.decl_name().clone();
    let is_private = crate::core::private_name::is_private_name(&decl_name);
    let mut env = m.inner().inner().env();
    if crate::env::environment::header(&env).is_module() && !is_private {
        env = crate::env::add_decl::record_original_const_kind(
            env,
            decl_name.clone(),
            ConstantKind::Thm,
        );
    }

    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let private_in_public = {
        let o = crate::lean_globals::lean::resolve_name::PRIVATE_IN_PUBLIC.get();
        crate::elab::options::get_bool_option(&opts, o.name(), o.def_value().get())
    };
    let exported_kind = if !is_private || private_in_public {
        LOption::some(lean_types::Boxed::new(ConstantKind::Axiom))
    } else {
        LOption::none()
    };
    let async_res = crate::env::environment::add_const_async(
        env,
        decl_name.clone(),
        ConstantKind::Thm,
        exported_kind,
        true,
        true,
    )
    .map_err(|e| crate::elab::port_util::io_err_t(m, e))?;
    let main_env = async_res.main_env().clone();
    crate::elab::port_util::meta_modify_env(m.inner_mut(), move |_| main_env);
    // the signature
    let (h, ar) = (header.clone(), async_res.clone());
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let vars =
                LArray::<Expr>::from_obj(args.into_iter().next().expect("the section variables"));
            elab_async_commit_signature(m, &vars, &h, &ar)
                .map(|_| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    with_header_sec_vars(
        m,
        &vars,
        &sc,
        &LArray::from_vec(vec![header.clone()]),
        k.into_obj(),
        true,
    )?;
    // attributes are applied on the main thread (below); the old ones still silence deprecations
    let old_attrs = header.to_def_view().modifiers().attrs().clone();
    let hview = header.to_def_view().clone();
    let hmods = hview.modifiers().clone().with_attrs(LArray::new());
    let header = header.clone().with_to_def_view(hview.with_modifiers(hmods));
    // a hole for the proof's info trees in the main info tree
    let info_hole = {
        use crate::meta::basic::MetaOps;
        lean_types::lean::expr::MVarId::mk(m.inner_mut().mk_fresh_id())
    };
    let info_promise: lean_types::init::system::promise::Promise<InfoTree> =
        lean_types::externs::init::system::promise::new();
    let dflt_tree =
        crate::lean_globals::lean::elab::info_tree::types::INST_INHABITED_INFO_TREE_DEFAULT
            .get()
            .clone();
    let lazy = promise_result_d(&info_promise, dflt_tree);
    let hole = info_hole.clone();
    m.inner_mut().inner_mut().state().update(move |s| {
        use lean_types::lean::core_m::StateApi as CoreStateApi;
        let is = s.info_state().clone();
        let trees = slean_rt::containers::persistent_array::PersistentArrayExt::push(
            is.trees().clone(),
            InfoTree::hole(hole.clone()),
        );
        // `lazyAssignment.insert hole lazy` (lean-containers' PersistentHashMap)
        let la = {
            use slean_rt::containers::PersistentHashMapExt as _;
            is.lazy_assignment()
                .clone()
                .insert(hole, lean_obj::Value::from_obj(lazy.into_obj()))
        };
        s.with_info_state(is.with_trees(trees).with_lazy_assignment(la))
    });
    // the body's thread, then the kernel's
    let cancel_tk = slean_init::system::init::system::cancel_token::new();
    let desc = lean_obj::LString::new(&format!(
        "elaborating proof of {}",
        slean_init::core_data::init::data::to_string::name::name_to_string(decl_name.clone(), true)
            .as_str()
    ));
    let has_post_body = post_body_snap_q.get().is_some();
    let async_post_body_promise: lean_types::init::system::promise::Promise<
        lean_types::lean::language::basic::SnapshotTree,
    > = lean_types::externs::init::system::promise::new();
    // the body runs on another thread: what it captures is shared
    let (h2, ar2, vars2, sc2, views2, ip, apbp) = (
        lean_obj::Shared::new(header.clone()),
        lean_obj::Shared::new(async_res.clone()),
        lean_obj::Shared::new(vars.clone()),
        lean_obj::Shared::new(sc.clone()),
        lean_obj::Shared::new(views.clone()),
        lean_obj::Shared::new(info_promise.clone()),
        lean_obj::Shared::new(async_post_body_promise.clone()),
    );
    let body = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, move |m, _| {
        let (h, ar, vars, sc, views, ip, apbp) = (
            h2.get().clone(),
            ar2.get().clone(),
            vars2.get().clone(),
            sc2.get().clone(),
            views2.get().clone(),
            ip.get().clone(),
            apbp.get().clone(),
        );
        let (act, _scope_act) = crate::elab::scoped::scoped_monadic_fn::<
            lean_types::monad::TermFamily,
        >(0, move |m, _| {
            elab_async_body(
                m,
                &h,
                &ar,
                &vars,
                &sc,
                &views,
                &ip,
                if has_post_body { Some(&apbp) } else { None },
            )
            .map(|_| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj())
        });
        let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
        profileit_term(m, "elaboration", &opts, Name::anonymous(), act.into_obj())
            .map_err(|e| e.into_obj())
    });
    let ct = cancel_tk.clone();
    let hdn = header.to_def_view_elab_header_data().decl_name().clone();
    let act =
        crate::elab::port_util::with_deprecation_context_from_attrs(m, &old_attrs, move |m| {
            crate::elab::port_util::with_decl_name(m, hdn.clone(), move |m| {
                crate::elab::term::term_elab_m::wrap_async_as_snapshot(
                    m,
                    body.clone().into_obj(),
                    LOption::some(ct.clone()),
                    desc.clone(),
                )
            })
        })?;
    use lean_types::lean::language::basic::{ReportingRange, SnapshotTask, SnapshotTaskApi};
    let unit_act =
        lean_obj::closure::Closure::from_obj(act.into_obj()).apply1(lean_obj::Obj::boxed(0));
    let task = lean_types::externs::init::system::io::base_io_as_task::<
        lean_types::lean::language::basic::SnapshotTree,
    >(unit_act.into_obj(), Nat::from_u64(0));
    crate::env::core_m_ops::log_snapshot_task(
        m.inner_mut().inner_mut(),
        SnapshotTask::mk(
            LOption::none(),
            crate::elab::language::basic::default_reporting_range(&LOption::none()),
            LOption::some(cancel_tk),
            task,
        ),
    )?;
    // excluded from `postBodySnap` as it also elaborates the body, which a new version may reuse
    let num_pre_body_tasks = {
        use lean_types::lean::core_m::StateApi as CoreStateApi;
        m.inner().inner().with_state(|s| s.snapshot_tasks().len())
    };
    if has_post_body {
        let dflt_tree =
            crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_TREE_DEFAULT
                .get()
                .clone();
        crate::env::core_m_ops::log_snapshot_task(
            m.inner_mut().inner_mut(),
            SnapshotTask::mk(
                LOption::none(),
                ReportingRange::skip(),
                LOption::none(),
                promise_result_d(&async_post_body_promise, dflt_tree),
            ),
        )?;
    }
    // kernel checking's progress
    let checked = m.inner().inner().env().checked().clone();
    // runs on the kernel task's thread: no capture (spec 003 FR13)
    let f = Closure::from_fn(2, |_| {
        crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_TREE_DEFAULT
            .get()
            .clone()
            .into_obj()
    });
    let ktask = lean_types::externs::init::system::io::base_io_map_task::<
        lean_types::lean::environment::KernelEnvironment,
        lean_types::lean::language::basic::SnapshotTree,
    >(f.into_obj(), checked, Nat::from_u64(0), false);
    crate::env::core_m_ops::log_snapshot_task(
        m.inner_mut().inner_mut(),
        SnapshotTask::mk(
            LOption::none(),
            crate::elab::language::basic::default_reporting_range(&LOption::none()),
            LOption::none(),
            ktask,
        ),
    )?;
    let attrs = view.modifiers().attrs().clone();
    let dn = decl_id.decl_name().clone();
    let at = attrs.clone();
    crate::elab::port_util::with_deprecation_context_from_attrs(m, &attrs, move |m| {
        // `AttributeApplicationTime.afterTypeChecking`, then `.afterCompilation`
        crate::elab::term::term_elab_m::apply_attributes_at(
            m,
            dn.clone(),
            at.clone(),
            lean_types::lean::attributes::AttributeApplicationTime::from_repr(0),
        )?;
        crate::elab::term::term_elab_m::apply_attributes_at(
            m,
            dn.clone(),
            at.clone(),
            lean_types::lean::attributes::AttributeApplicationTime::from_repr(1),
        )
    })?;
    Ok(Nat::from_u64(num_pre_body_tasks as u64))
}

/// `elabAsync`'s signature: the theorem's type over the section variables it uses, its level
/// parameters, committed to the asynchronous constant.
fn elab_async_commit_signature(
    m: &mut TermM<'_>,
    vars: &LArray<Expr>,
    header: &DefViewElabHeader,
    async_res: &lean_types::lean::environment::AddConstAsyncResult,
) -> Result<()> {
    use lean_types::lean::data::options::OptionApi;
    use lean_types::lean::elab::def_view::DefViewElabHeaderDataApi;
    let ty = crate::meta::binding::exports::mk_forall_fvars(
        m.inner_mut(),
        vars,
        header_type(header),
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::from_repr(1),
    )?;
    let headers = LArray::from_vec(vec![header.clone()]);
    let all_user_level_names = get_all_user_level_names(&headers);
    let ty = crate::elab::term::term_elab_m::with_level_names_r(
        m,
        all_user_level_names.clone(),
        move |m| {
            // `except := fun _ => false`
            let (except, _scope_except) =
                crate::elab::scoped::scoped_fn(1, |_| lean_obj::Obj::boxed(0));
            crate::elab::term::term_elab_m::level_mvar_to_param(m, ty, except.into_obj())
        },
    )?;
    let ty = {
        use crate::meta::basic::MetaOps;
        m.inner_mut().instantiate_mvars(ty)
    };
    let s = crate::data::util::collect_level_params::collect_level_params(
        {
            use lean_types::init::prelude::InhabitedApi;
            crate::lean_globals::lean::util::collect_level_params::INST_INHABITED_STATE
                .get()
                .default()
                .clone()
        },
        ty.clone(),
    );
    let scope_level_names = crate::elab::term::term_elab_m::get_level_names(m)?;
    let level_params = {
        use lean_types::lean::util::collect_level_params::StateApi as _;
        crate::elab::decl_util::sort_decl_level_params(
            &scope_level_names,
            all_user_level_names,
            s.params(),
        )
    };
    let level_params = match level_params.view() {
        lean_types::init::prelude::ExceptView::Ok { a0: v } => v.clone(),
        lean_types::init::prelude::ExceptView::Error { a0: msg } => {
            // `IO.ofExcept`: `IO.userError msg`, lifted
            let e = slean_init::system::init::system::io_error::user_error(msg.clone());
            return Err(crate::elab::port_util::io_err_t(m, e));
        }
    };
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let let_to_have = {
        let o = crate::lean_globals::lean::elab::pre_definition::basic::LET_TO_HAVE.get();
        crate::elab::options::get_bool_option(&opts, o.name(), o.def_value().get())
    };
    let ty = if let_to_have {
        let id = header.to_def_view().decl_id().clone();
        crate::elab::term::term_elab_m::with_ref(m, &id, move |m| {
            crate::meta::let_to_have::exports::let_to_have(m.inner_mut(), ty)
        })?
    } else {
        ty
    };
    let sig = <lean_types::lean::declaration::ConstantVal as lean_types::lean::declaration::ConstantValApi>::mk(
        header.to_def_view_elab_header_data().decl_name().clone(),
        level_params,
        ty,
    );
    crate::env::environment::commit_signature(async_res.clone(), sig)
        .map_err(|e| crate::elab::port_util::io_err_t(m, e))?;
    Ok(())
}

/// `elabAsync`'s body thread: the proof, its info trees into the main tree's hole, then the
/// constant, deriving and the kernel's environment committed.
#[allow(clippy::too_many_arguments)]
fn elab_async_body(
    m: &mut TermM<'_>,
    header: &DefViewElabHeader,
    async_res: &lean_types::lean::environment::AddConstAsyncResult,
    vars: &LArray<Expr>,
    sc: &lean_types::lean::elab::command::scope::Scope,
    views: &LArray<DefView>,
    info_promise: &lean_types::init::system::promise::Promise<
        lean_types::lean::elab::info_tree::types::InfoTree,
    >,
    async_post_body_promise: Option<
        &lean_types::init::system::promise::Promise<
            lean_types::lean::language::basic::SnapshotTree,
        >,
    >,
) -> Result<()> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::elab::info_tree::types::{
        CustomInfo, CustomInfoApi, Info, InfoApi, InfoStateApi, InfoTree, InfoTreeApi,
        PartialContextInfo, PartialContextInfoApi,
    };
    use lean_types::lean::environment::AddConstAsyncResultApi;
    let async_env = async_res.async_env().clone();
    crate::elab::port_util::meta_modify_env(m.inner_mut(), move |_| async_env);
    let headers = LArray::from_vec(vec![header.clone()]);
    // spec 017 FR48 in the language server: the body's elaboration as it starts, run again when a
    // request needs the info trees of a body served from the cache.
    let deferred = deferred_finish_elab(m, header, vars, sc, views, &headers);
    let hits_before = crate::elab::proof_cache::hits();
    // `try finishElab #[header] finally ...`
    let r =
        elab_mutual_def_finish_elab(m, vars.clone(), sc.clone(), views.clone(), headers.clone());
    let fin = (|| -> Result<()> {
        crate::meta::diagnostics::exports::report_diag(m.inner_mut())?;
        // must introduce a node to fill the hole with several info trees
        let tn = crate::lean_globals::lean::elab::mutual_def::INST_TYPE_NAME_ASYNC_BODY_INFO
            .get()
            .clone();
        let dynamic = match deferred {
            Some(run) if crate::elab::proof_cache::hits() > hits_before => {
                crate::elab::proof_cache::deferred_body(run)
            }
            _ => lean_types::Prod::new(tn.into_obj(), lean_obj::Obj::boxed(0)).into_obj(),
        };
        let info = Info::of_custom_info(CustomInfo::mk(
            header.to_def_view().value().clone(),
            dynamic,
        ));
        let ctx = crate::elab::info_tree::main::command_context_info_save_meta(m.inner());
        let trees = {
            use lean_types::lean::core_m::StateApi as CoreStateApi;
            m.inner().inner().get_state().info_state().trees().clone()
        };
        let t = InfoTree::context(
            PartialContextInfo::command_ctx(ctx),
            InfoTree::node(info, trees),
        );
        lean_types::externs::init::system::promise::resolve(t, info_promise);
        Ok(())
    })();
    fin?;
    r?;
    let env = m.inner().inner().env();
    crate::env::environment::commit_const(async_res.clone(), env, LOption::none(), LOption::none())
        .map_err(|e| crate::elab::port_util::io_err_t(m, e))?;
    elab_mutual_def_process_deriving(m, views.clone(), &headers)?;
    let env = m.inner().inner().env();
    crate::env::environment::commit_check_env(async_res.clone(), env)
        .map_err(|e| crate::elab::port_util::io_err_t(m, e))?;
    if let Some(apbp) = async_post_body_promise {
        use lean_types::lean::core_m::StateApi as CoreStateApi;
        use lean_types::lean::language::basic::{
            Snapshot, SnapshotApi, SnapshotTree, SnapshotTreeApi,
        };
        use lean_types::lean::util::trace::{TraceState, TraceStateApi};
        let tasks = m.inner().inner().with_state(|s| s.snapshot_tasks().clone());
        m.inner_mut()
            .inner_mut()
            .state()
            .update(|s| s.with_snapshot_tasks(LArray::new()));
        let empty_snap = Snapshot::mk(
            slean_init::core_data::init::data::to_string::name::name_to_string(
                name_of(&[
                    "_private",
                    "Lean",
                    "Elab",
                    "MutualDef",
                    "0",
                    "Lean",
                    "Elab",
                    "Term",
                    "elabMutualDef",
                    "elabAsync",
                ]),
                true,
            ),
            crate::elab::language::basic::diagnostics_empty(),
            LOption::none(),
            TraceState::mk(
                0,
                slean_rt::containers::persistent_array::PersistentArrayExt::empty(),
            ),
            false,
        );
        lean_types::externs::init::system::promise::resolve(
            SnapshotTree::mk(empty_snap, tasks),
            apbp,
        );
    }
    Ok(())
}

use lean_types::lean::elab::info_tree::types::InfoTree as DeferredTree;

/// spec 017 FR48 in the language server (a process that only reads the cache, `Elab.inServer`):
/// `finishElab #[header]` as it would run now, kept to run later without hits from the states of
/// now (the core, meta and term contexts and states, as `Term.wrapAsyncAsSnapshot` captures them,
/// without forking the name generators: nothing of this run reaches the declaration), giving the
/// body's info tree as [`elab_async_body`] makes it; `None` elsewhere.
fn deferred_finish_elab(
    m: &mut TermM<'_>,
    header: &DefViewElabHeader,
    vars: &LArray<Expr>,
    sc: &lean_types::lean::elab::command::scope::Scope,
    views: &LArray<DefView>,
    headers: &LArray<DefViewElabHeader>,
) -> Option<Box<crate::elab::proof_cache::DeferredRun>> {
    use lean_obj::Shared;
    if !crate::elab::proof_cache::read_only() || crate::elab::proof_cache::dir().is_none() {
        return None;
    }
    let opts = {
        use crate::core::rt::CoreOps as _;
        m.inner_mut().inner_mut().options().clone()
    };
    if !crate::data::data::options::get_bool(&opts, &name_of(&["Elab", "inServer"]), false) {
        return None;
    }
    // the elaboration runs on a request's thread: what it captures is shared
    let core_ctx = Shared::new(m.inner().inner().ctx().clone());
    let core_st = Shared::new(m.inner().inner().get_state());
    let meta_ctx = Shared::new(m.inner().ctx().clone());
    let meta_st = Shared::new(m.inner().with_state(|s| s.clone()));
    let term_ctx = Shared::new(m.ctx().clone());
    let term_st = Shared::new(m.with_state(|s| s.clone()));
    // The headers without their snapshot promises: the run reports nothing, and holding them
    // would keep them from resolving to their defaults.
    let headers: LArray<DefViewElabHeader> = LArray::from_vec(
        headers
            .iter()
            .map(|h| {
                h.clone()
                    .with_tac_snap_q(LOption::none())
                    .with_body_snap_q(LOption::none())
            })
            .collect(),
    );
    let parts = Shared::new(lean_types::Prod::new(
        lean_types::Prod::new(vars.clone(), sc.clone()),
        lean_types::Prod::new(views.clone(), headers),
    ));
    let value = Shared::new(header.to_def_view().value().clone());
    Some(Box::new(move || {
        let out: std::sync::Arc<std::sync::Mutex<Option<Shared<DeferredTree>>>> =
            std::sync::Arc::new(std::sync::Mutex::new(None));
        let (o2, meta_ctx, meta_st, term_ctx, term_st, parts, value) = (
            out.clone(),
            meta_ctx.clone(),
            meta_st.clone(),
            term_ctx.clone(),
            term_st.clone(),
            parts.clone(),
            value.clone(),
        );
        let body = Shared::new(Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
            0,
            move |m, _| deferred_run(m, parts.get(), value.get(), &o2),
        ));
        let act = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(0, move |core, _| {
            use lean_obj::monad::{Layer, MonadHandle as _};
            let (meta_ctx, term_ctx) = (meta_ctx.get().clone(), term_ctx.get().clone());
            let (r, _) = Layer::run(&meta_ctx, meta_st.get().clone(), core.reborrow(), |meta| {
                let (r, _) =
                    Layer::run(&term_ctx, term_st.get().clone(), meta.reborrow(), |term| {
                        body.get().call(term, vec![])
                    });
                r
            });
            r
        });
        let _ = crate::elab::info_tree::main::run_core_m_imports::core_m_to_io(
            act.into_obj(),
            core_ctx.get().clone().into_obj(),
            core_st.get().clone().into_obj(),
        );
        out.lock().unwrap_or_else(|e| e.into_inner()).take()
    }))
}

/// The deferred elaboration itself ([`deferred_finish_elab`]): `finishElab` without hits, its info
/// trees wrapped as [`elab_async_body`] wraps them, into `out`.
fn deferred_run(
    m: &mut TermM<'_>,
    parts: &lean_types::Prod<
        lean_types::Prod<LArray<Expr>, lean_types::lean::elab::command::scope::Scope>,
        lean_types::Prod<LArray<DefView>, LArray<DefViewElabHeader>>,
    >,
    value: &lean_types::init::prelude::Syntax,
    out: &std::sync::Mutex<Option<lean_obj::Shared<DeferredTree>>>,
) -> core::result::Result<lean_obj::Obj, lean_obj::Obj> {
    use lean_types::ProdApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CustomInfo, CustomInfoApi, Info, InfoApi, InfoStateApi, InfoTreeApi as _,
        PartialContextInfo, PartialContextInfoApi,
    };
    let (vars, sc) = (parts.fst().fst().clone(), parts.fst().snd().clone());
    let (views, headers) = (parts.snd().fst().clone(), parts.snd().snd().clone());
    let r = crate::elab::proof_cache::without_hits(|| {
        elab_mutual_def_finish_elab(m, vars, sc, views, headers)
    });
    let tn = crate::lean_globals::lean::elab::mutual_def::INST_TYPE_NAME_ASYNC_BODY_INFO
        .get()
        .clone();
    let info = Info::of_custom_info(CustomInfo::mk(
        value.clone(),
        lean_types::Prod::new(tn.into_obj(), lean_obj::Obj::boxed(0)).into_obj(),
    ));
    let ctx = crate::elab::info_tree::main::command_context_info_save_meta(m.inner());
    let trees = {
        use lean_types::lean::core_m::StateApi as CoreStateApi;
        m.inner().inner().get_state().info_state().trees().clone()
    };
    *out.lock().unwrap_or_else(|e| e.into_inner()) =
        Some(lean_obj::Shared::new(DeferredTree::context(
            PartialContextInfo::command_ctx(ctx),
            DeferredTree::node(info, trees),
        )));
    r.map(|_| lean_obj::Obj::boxed(0)).map_err(|e| e.into_obj())
}

/// `failedToInferDefTypeErrorName := `lean.inferDefTypeFailed`.
#[lean_obj::lean_export(
    "Lean.Elab.Term.failedToInferDefTypeErrorName",
    module = "Lean.Elab.MutualDef"
)]
pub fn failed_to_infer_def_type_error_name() -> Name {
    name_of(&["lean", "inferDefTypeFailed"])
}

/// `withExporting (isExporting := e) x` at `TermElabM` (Lean source: src/Lean/Environment.lean):
/// a no-op outside modules or when the flag already has that value (no `modifyEnv`, which resets
/// `MetaM`'s caches); else the flag set for `x` and restored after it, also when `x` fails.
pub fn with_exporting_term<T>(
    m: &mut TermM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut TermM<'_>) -> Result<T>,
) -> Result<T> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let env = m.inner().inner().env();
    let (is_module, old) = (
        crate::env::environment::header(&env).is_module(),
        env.is_exporting(),
    );
    if !is_module || old == is_exporting {
        return x(m);
    }
    crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, is_exporting)
    });
    let r = x(m);
    crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, old)
    });
    r
}

/// `withExporting (isExporting := e) x` at `CommandElabM` (whose `modifyEnv` only replaces the
/// state's environment).
pub fn with_exporting_cmd<T>(
    m: &mut lean_types::monad::CommandM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut lean_types::monad::CommandM<'_>) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let env = m.with_state(|s| s.env().clone());
    let (is_module, old) = (
        crate::env::environment::header(&env).is_module(),
        env.is_exporting(),
    );
    if !is_module || old == is_exporting {
        return x(m);
    }
    let set = |m: &mut lean_types::monad::CommandM<'_>, flag: bool| {
        m.state().update(|s| {
            let env = crate::env::environment::set_exporting(s.env().clone(), flag);
            s.with_env(env)
        })
    };
    set(m, is_exporting);
    let r = x(m);
    set(m, old);
    r
}

/// A `TermElabM` action (a Lean closure) run.
fn run_term_action(m: &mut TermM<'_>, x: Obj) -> Result<Obj> {
    Closure::from_obj(x)
        .call(m, vec![])
        .map_err(Exception::from_obj)
}

/// `profileitM Exception category opts act decl` at `TermElabM` (Lean source:
/// src/Lean/Util/Profile.lean): `act` timed under `category` by `profileitIOUnsafe` when the
/// profiler is on, else run directly (`lean_profileit` only applies the action then; as
/// slean-meta's `profileit_meta` at `MetaM`).
fn profileit_term(
    m: &mut TermM<'_>,
    category: &str,
    opts: &lean_types::lean::data::options::Options,
    decl: Name,
    act: Obj,
) -> Result<Obj> {
    if !crate::meta::imports::get_profiler(opts) {
        return run_term_action(m, act);
    }
    // the action applied to the handle's context arguments: an `EIO Exception α`
    let n = <TermM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn_with(vec![act], n + 1, |caps, mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(Closure::cast_ref(&caps[0]).clone().apply(args)))
    });
    let eio = bind
        .call(m, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
        &lean_obj::LString::new(category),
        opts,
        eio,
        decl,
    ))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.instTypeNameAsyncBodyInfo", module = "Lean.Elab.MutualDef")] pub c_l_lean_elab_term_insttypenameasyncbodyinfo "Lean.Elab.Term.instTypeNameAsyncBodyInfo" = {
        let v562_x_1 = s("AsyncBodyInfo");
        let v562_x_2 = s("Term");
        let v562_x_3 = s("Elab");
        let v562_x_4 = s("Lean");
        f_l_lean_name_mkstr4(v562_x_4.clone(), v562_x_3.clone(), v562_x_2.clone(), v562_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.instImpl._@.Lean.Elab.MutualDef.1607188609._hygCtx._hyg.7", module = "Lean.Elab.MutualDef")] pub c_lean_elab_term_instimpl_lean_elab_mutualdef_1607188609_hygctx_hyg_7 "Lean.Elab.Term.instImpl._@.Lean.Elab.MutualDef.1607188609._hygCtx._hyg.7" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Elab.Term.AsyncBodyInfo")) } }
}
