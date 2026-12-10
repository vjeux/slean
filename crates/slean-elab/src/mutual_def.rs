//! Port of Lean v4.36.0's `src/Lean/Elab/MutualDef.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the header checks of mutual definitions and their helpers. Header and body elaboration,
//! the closure computation and `elabMutualDef` stay compiled for now.

use crate::def_view::{def_kind_is_example, def_kind_is_theorem};
use crate::options::name_of;
use lean_calls::lean::message::string_to_message_data;
use lean_obj::closure::Closure;
use lean_obj::{HashEq, LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::decl_modifiers::{Modifiers, ModifiersApi};
use lean_types::lean::elab::def_view::{DefKind, DefView, DefViewApi, DefViewElabHeaderDataApi};
use lean_types::lean::elab::mutual_def::{DefViewElabHeader, DefViewElabHeaderApi};
use lean_types::lean::exception::{Exception, ExceptionApi, ExceptionView};
use lean_types::lean::expr::Expr;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::{MetaFamily, MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

type Result<T> = core::result::Result<T, Exception>;

fn text(s: &str) -> MessageData {
    string_to_message_data(LString::new(s))
}

fn throw_error<T>(m: &mut TermM<'_>, msg: &str) -> Result<T> {
    lean_calls::lean::elab::term::term_elab_m::term_throw_error(m, text(msg))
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
pub fn check_modifiers(m: &mut TermM<'_>, m1: &Modifiers, m2: &Modifiers) -> Result<()> {
    use crate::decl_modifiers::{modifiers_is_noncomputable, modifiers_is_partial};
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
pub fn check(
    m: &mut TermM<'_>,
    prev_headers: &LArray<DefViewElabHeader>,
    new_header: &DefViewElabHeader,
) -> Result<()> {
    use crate::decl_modifiers::{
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
    match r {
        Ok(()) => Ok(()),
        Err(ex) => match ex.view() {
            ExceptionView::Error { r#ref, msg } => Err(Exception::error(
                r#ref.clone(),
                MessageData::compose(
                    text("invalid mutually recursive definitions, "),
                    msg.clone(),
                ),
            )),
            _ => Err(ex),
        },
    }
}

/// `registerFailedToInferDefTypeInfo type view`: the error to report if the declaration's type
/// stays a metavariable.
pub fn register_failed_to_infer_def_type_info(
    m: &mut TermM<'_>,
    r#type: &Expr,
    view: DefView,
) -> Result<()> {
    use lean_calls::init::prelude::get_arg;
    let r#ref = match view.type_q().get() {
        Some(t) => t.clone(),
        None => match view.kind() {
            DefKind::Example => get_arg(view.r#ref(), &Nat::from_u64(0)),
            DefKind::Instance => get_arg(view.r#ref(), &Nat::from_u64(1)),
            _ => view.decl_id().clone(),
        },
    };
    let decl = || lean_calls::lean::message::of_syntax(view.decl_id().clone());
    let quoted =
        |pre: &str| MessageData::compose(MessageData::compose(text(pre), decl()), text("`"));
    let msg = match view.kind() {
        DefKind::Example => text("example"),
        DefKind::Instance => {
            let original = matches!(
                lean_calls::init::prelude::get_head_info(view.decl_id()).view(),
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
    let msg = lean_calls::lean::message::tag_with_error_name(
        MessageData::compose(text("Failed to infer type of "), msg),
        INFER_DEF_TYPE_FAILED.get().clone(),
    );
    crate::term::term_elab_m::register_custom_error_if_mvar(m, r#type, r#ref, msg)
}

/// `isMultiConstant? views` / `isExampleParams? views`: the binder names of a single `kind`
/// declaration whose binders are all identifiers.
fn single_with_ident_binders(views: &LArray<DefView>, kind: DefKind) -> LOption<List<Name>> {
    if views.len() != 1 {
        return LOption::none();
    }
    let v = views.get(0).expect("one view");
    let args = lean_calls::init::prelude::get_args(v.binders());
    if v.kind() == kind && args.len() > 0 && args.iter().all(lean_calls::init::prelude::is_ident) {
        LOption::some(List::from_vec(
            args.iter().map(lean_calls::init::prelude::get_id).collect(),
        ))
    } else {
        LOption::none()
    }
}

/// `isMultiConstant? views`: `opaque a b c : T` read as three binders.
pub fn is_multi_constant_q(views: &LArray<DefView>) -> LOption<List<Name>> {
    single_with_ident_binders(views, DefKind::Opaque)
}

/// `isExampleParams? views`: `example a b c : T := v` read as three binders.
pub fn is_example_params_q(views: &LArray<DefView>) -> LOption<List<Name>> {
    single_with_ident_binders(views, DefKind::Example)
}

/// `cleanupOfNat type`: `OfNat T (OfNat.ofNat Nat n ..)` becomes `OfNat T n` (for instance types).
pub fn cleanup_of_nat(m: &mut MetaM<'_>, r#type: Expr) -> Result<Expr> {
    use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
    let pre = Closure::from_monadic_fn::<MetaFamily>(1, |m, args| {
        let e = Expr::cast_ref(&args[0]).clone();
        (|| -> Result<Obj> {
            use lean_calls::lean::expr::{
                app_arg_bang, app_fn_bang, get_app_args, is_app_of_arity, is_const_of,
            };
            let cont = || TransformStep::r#continue(LOption::none()).into_obj();
            if !is_app_of_arity(&e, OF_NAT.get(), Nat::from_u64(2)) {
                return Ok(cont());
            }
            let arg =
                lean_calls::lean::meta::basic::instantiate_m_vars_profiling(m, app_arg_bang(&e))?;
            if !is_app_of_arity(&arg, OF_NAT_OF_NAT.get(), Nat::from_u64(3)) {
                return Ok(cont());
            }
            let arg_args = get_app_args(arg);
            let a0 = arg_args
                .get(0)
                .cloned()
                .expect("OfNat.ofNat has three arguments");
            if !is_const_of(&a0, NAT.get()) {
                return Ok(cont());
            }
            let a1 = arg_args
                .get(1)
                .cloned()
                .expect("OfNat.ofNat has three arguments");
            let e_new = lean_calls::lean::expr::mk_app(app_fn_bang(&e), a1);
            Ok(TransformStep::done(e_new).into_obj())
        })()
        .map_err(|e| e.into_obj())
    });
    let post = Closure::from_monadic_fn::<MetaFamily>(1, |_m, args| {
        Ok(TransformStep::done(Expr::cast_ref(&args[0]).clone()).into_obj())
    });
    lean_calls::lean::elab::mutual_def::transform_at_cleanup_of_nat(
        m,
        r#type,
        pre.into_obj(),
        post.into_obj(),
        false,
        false,
    )
}

/// `isExample views`.
pub fn is_example(views: &LArray<DefView>) -> bool {
    views.iter().any(|v| def_kind_is_example(v.kind()))
}

/// `isTheorem views`.
pub fn is_theorem(views: &LArray<DefView>) -> bool {
    views.iter().any(|v| def_kind_is_theorem(v.kind()))
}

/// `getAllUserLevelNames headers`: the first header's universe names (they all agree).
pub fn get_all_user_level_names(headers: &LArray<DefViewElabHeader>) -> List<Name> {
    match headers.get(0) {
        Some(h) => h.to_def_view_elab_header_data().level_names().clone(),
        None => List::nil(),
    }
}

static SORRY_AX: LeanLazy<Name> = LeanLazy::new(|| name_of(&["sorryAx"]));

/// `useProofAsSorry k`: a theorem's proof is replaced by `sorry` under `debug.proofAsSorry` (when
/// `sorryAx` exists).
pub fn use_proof_as_sorry(m: &mut lean_types::monad::CoreM<'_>, k: DefKind) -> Result<bool> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::data::options::OptionApi as _;
    if def_kind_is_theorem(k) {
        let opts = lean_calls::lean::core_m::checked_options(m.ctx());
        let decl = lean_calls::lean::elab::mutual_def::PROOF_AS_SORRY.get();
        if crate::options::get_bool_option(&opts, decl.name(), decl.def_value().get()) {
            let env = m.with_state(|s| s.env().clone());
            if lean_calls::lean::environment::contains(env, SORRY_AX.get().clone(), false) {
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
        if crate::decl_modifiers::modifiers_is_nonrec(header.to_def_view().modifiers()) {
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
        let cont = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, move |m, args| {
            let fvar = Expr::cast_ref(&args[0]).clone();
            with_fun_local_decls_loop(
                m,
                headers2.clone(),
                k2.clone(),
                next.clone(),
                fvars2.clone().push(fvar),
            )
            .map_err(|e| e.into_obj())
        });
        return lean_calls::lean::elab::mutual_def::with_aux_decl_at_with_fun_local_decls(
            m,
            data.short_decl_name().clone(),
            data.r#type().clone(),
            data.decl_name().clone(),
            cont.into_obj(),
        );
    }
}

/// `withFunLocalDecls headers k`.
pub fn with_fun_local_decls(
    m: &mut TermM<'_>,
    headers: LArray<DefViewElabHeader>,
    k: Obj,
) -> Result<Obj> {
    with_fun_local_decls_loop(m, headers, k, Nat::from_u64(0), LArray::new())
}

/// `instantiateMVarsAtHeader header`.
pub fn instantiate_mvars_at_header(
    m: &mut TermM<'_>,
    header: DefViewElabHeader,
) -> Result<DefViewElabHeader> {
    let t = lean_calls::lean::meta::basic::instantiate_m_vars_profiling(
        m.inner_mut(),
        header_type(&header),
    )?;
    let data = header.to_def_view_elab_header_data().clone().with_type(t);
    Ok(header.with_to_def_view_elab_header_data(data))
}

/// `instantiateMVarsAtLetRecToLift toLift`.
pub fn instantiate_mvars_at_let_rec_to_lift(
    m: &mut TermM<'_>,
    to_lift: LetRecToLift,
) -> Result<LetRecToLift> {
    let t = lean_calls::lean::meta::basic::instantiate_m_vars_profiling(
        m.inner_mut(),
        to_lift.r#type().clone(),
    )?;
    let v = lean_calls::lean::meta::basic::instantiate_m_vars_profiling(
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
pub fn type_has_rec_fun(
    r#type: &Expr,
    fun_fvars: LArray<Expr>,
    let_recs_to_lift: List<LetRecToLift>,
) -> LOption<lean_types::lean::expr::FVarId> {
    use lean_types::lean::expr::ExprView;
    let p = Closure::from_fn(1, move |args| {
        let e = Expr::cast_ref(&args[0]);
        let hit = match e.view() {
            ExprView::Fvar { fvar_id } => {
                fun_fvars.iter().any(|f| lean_calls::lean::expr::eqv(f, e))
                    || let_recs_to_lift
                        .iter()
                        .any(|t| fvar_id_beq(t.fvar_id(), fvar_id))
            }
            _ => false,
        };
        Obj::boxed(hit as usize)
    });
    match lean_calls::lean::util::find_expr::find_impl_q(p.as_obj(), r#type)
        .get()
        .map(|e| e.view())
    {
        Some(ExprView::Fvar { fvar_id }) => LOption::some(fvar_id.clone()),
        _ => LOption::none(),
    }
}

/// `getFunName fvarId letRecsToLift`: the user name of the function `fvarId` stands for.
pub fn get_fun_name(
    m: &mut TermM<'_>,
    fvar_id: lean_types::lean::expr::FVarId,
    let_recs_to_lift: &List<LetRecToLift>,
) -> Result<Name> {
    if let Some(decl) =
        lean_calls::lean::meta::basic::f_var_id_find_decl_q(m.inner_mut(), fvar_id.clone())?.get()
    {
        return Ok(lean_calls::lean::local_context::user_name(decl));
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
            let fn_name = get_fun_name(m, fvar_id, &let_recs_to_lift)?;
            let msg = MessageData::compose(
                MessageData::compose(
                    text("invalid type in `let rec`, it uses `"),
                    lean_calls::lean::message::of_name(fn_name),
                ),
                text("` which is being defined simultaneously"),
            );
            let r = to_lift.r#ref().clone();
            return crate::term::term_elab_m::with_ref(m, &r, |m| {
                lean_calls::lean::elab::term::term_elab_m::term_throw_error(m, msg)
                    .map(|_| unreachable!("throwError returns no value"))
            });
        }
    }
    Ok(())
}

/// `removeUnusedVars vars headers values toLift`: the section variables the headers, values and
/// `let rec`s use (transitively through types), and the local context without the others.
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
    let mut used = lean_calls::lean::util::collect_f_vars::DEFAULT
        .get()
        .clone();
    let collect = |m: &mut TermM<'_>,
                   used: &mut lean_types::lean::util::collect_f_vars::State,
                   e: Expr|
     -> Result<()> {
        let e = lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m, e)?;
        *used = lean_calls::lean::util::collect_f_vars::collect_f_vars(used.clone(), e);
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
    lean_calls::lean::meta::collect_f_vars::remove_unused(m.inner_mut(), vars, used)
}

/// `withUsed vars headers values toLift k`: `k` on the used section variables, in the local
/// context without the unused ones.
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
    crate::term::term_elab_m::with_meta_ctx(m, &ctx, move |m| {
        Closure::cast_ref(&k)
            .call(m, vec![vars.into_obj()])
            .map_err(Exception::from_obj)
    })
}

/// `MutualClosure.getKindForLetRecs mainHeaders`: theorems' `let rec`s are theorems.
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
        let termination = lean_calls::lean::elab::mutual_def::decl_val_to_termination_hint(
            m,
            view.value().clone(),
        )?;
        let main_val = main_vals
            .get(i)
            .cloned()
            .expect("pushMain: a value per header");
        let termination =
            crate::pre_definition::termination_hint::termination_hints_remember_extra_params(
                data.num_params(),
                termination,
                &main_val,
            );
        let value = lean_calls::lean::meta::basic::mk_lambda_f_vars(
            m.inner_mut(),
            section_vars,
            main_val,
            false,
            true,
            false,
            true,
            1,
        )?;
        let ty = lean_calls::lean::meta::basic::mk_forall_f_vars(
            m.inner_mut(),
            section_vars,
            data.r#type().clone(),
            false,
            true,
            true,
            1,
        )?;
        if def_kind_is_theorem(view.kind())
            && !lean_calls::lean::meta::infer_type::is_prop(m.inner_mut(), ty.clone())?
        {
            let parts = [
                text("type of theorem `"),
                lean_calls::lean::message::of_name(data.decl_name().clone()),
                text("` is not a proposition"),
                lean_calls::lean::message::indent_expr(ty),
            ];
            lean_calls::lean::elab::struct_inst::throw_error_at_is_modify_op_q(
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
            crate::declaration_range::get_declaration_selection_ref(view.r#ref().clone()),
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
pub fn check_all_decl_names_distinct(
    m: &mut TermM<'_>,
    pre_defs: &LArray<lean_types::lean::elab::pre_definition::basic::PreDefinition>,
) -> Result<()> {
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    // `Std.HashMap Name Syntax`: only lookups and (overwriting) inserts, by name equality.
    let mut names: Vec<(Name, lean_types::init::prelude::Syntax)> = Vec::new();
    for pre_def in pre_defs.iter() {
        let user_name =
            lean_calls::lean::private_name::private_to_user_name(pre_def.decl_name().clone());
        if let Some((_, dup_stx)) = names
            .iter()
            .find(|(n, _)| lean_calls::init::prelude::name_beq(n, &user_name))
        {
            let msg = MessageData::compose(
                MessageData::compose(
                    text("`mutual` block contains two declarations of the same name `"),
                    lean_calls::lean::message::of_name(user_name.clone()),
                ),
                text("`"),
            );
            let dup_stx = dup_stx.clone();
            lean_calls::lean::elab::mutual_def::log_error_at_check_all_decl_names_distinct(
                m,
                &dup_stx,
                msg.clone(),
            )?;
            lean_calls::lean::elab::struct_inst::throw_error_at_is_modify_op_q(
                m,
                pre_def.r#ref(),
                msg,
            )?;
            unreachable!("throwErrorAt returns no value");
        }
        match names
            .iter_mut()
            .find(|(n, _)| lean_calls::init::prelude::name_beq(n, &user_name))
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
    use crate::port_util::coerced_text;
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
pub fn interpreted_as_parameters(ids: List<Name>) -> MessageData {
    let ids: Vec<Name> = ids.iter().cloned().collect();
    let ids_str = to_oxford_messages(
        &ids.iter()
            .map(|n| slean_core::m!("`", lean_calls::lean::message::of_name(n.clone()), "`"))
            .collect::<Vec<_>>(),
    );
    let params_str = to_oxford_messages(
        &ids.iter()
            .map(|n| {
                slean_core::m!(
                    "`(",
                    lean_calls::lean::message::of_name(n.clone()),
                    " : _)`"
                )
            })
            .collect::<Vec<_>>(),
    );
    let one = ids.len() == 1;
    slean_core::m!(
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
pub fn get_pending_m_var_error_message(views: &LArray<DefView>) -> MessageData {
    use crate::port_util::coerced_text;
    if let Some(ids) = is_multi_constant_q(views).get().cloned() {
        return lean_calls::lean::message::note(slean_core::m!(
            "Multiple constants cannot be declared in a single declaration. ",
            interpreted_as_parameters(ids)
        ));
    }
    if views.iter().all(|v| def_kind_is_theorem(v.kind())) {
        return lean_calls::lean::message::note(coerced_text(
            "All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be",
        ));
    }
    if let Some(ids) = is_example_params_q(views).get().cloned() {
        return lean_calls::lean::message::note(slean_core::m!(
            "Examples do not have names. ",
            interpreted_as_parameters(ids)
        ));
    }
    lean_calls::lean::message::note(coerced_text(
        "Because this declaration's type has been explicitly provided, all parameter types and holes (e.g., `_`) in its header are resolved before its body is processed; information from the declaration body cannot be used to infer what these values should be",
    ))
}

/// `mkWhereFinallyView stx` in `TermElabM`: the `finally` tactic block of a `where` section
/// (`.missing` when there is none).
fn mk_where_finally_view(
    m: &mut TermM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> Result<lean_types::lean::elab::where_finally::WhereFinallyView> {
    use crate::port_util::arg;
    use lean_types::init::prelude::Syntax;
    use lean_types::lean::elab::where_finally::{WhereFinallyView, WhereFinallyViewApi};
    let where_finally = arg(&arg(&stx, 2), 0);
    if lean_calls::init::prelude::is_missing(&where_finally) {
        return Ok(WhereFinallyView::mk(
            stx,
            lean_types::init::prelude::TSyntax::from_obj(Syntax::missing().into_obj()),
        ));
    }
    if !lean_calls::init::prelude::is_missing(&arg(&arg(&where_finally, 2), 0)) {
        return crate::port_util::throw_error_at(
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
pub fn decl_val_to_term(
    m: &mut TermM<'_>,
    decl_val: lean_types::init::prelude::Syntax,
    expected_type: Expr,
) -> Result<lean_types::init::prelude::Syntax> {
    use crate::port_util::{arg, is_of_kind};
    use lean_types::init::prelude::Syntax;
    let cmd = |k: &str| name_of(&["Lean", "Parser", "Command", k]);
    let dv = decl_val.clone();
    crate::term::term_elab_m::with_ref(m, &decl_val, move |m| {
        let lift = |m: &mut TermM<'_>,
                    f: Box<
            dyn Fn(&lean_types::init::prelude::Context, lean_types::init::prelude::State) -> Obj,
        >|
         -> Result<Syntax> {
            let action = Closure::from_fn(2, move |args| {
                let mut it = args.into_iter();
                let ctx =
                    lean_types::init::prelude::Context::from_obj(it.next().expect("macro context"));
                let st =
                    lean_types::init::prelude::State::from_obj(it.next().expect("macro state"));
                f(&ctx, st)
            });
            Ok(Syntax::from_obj(
                lean_calls::lean::elab::r#match::lift_macro_m_at_elab_match_aux(
                    m,
                    action.into_obj(),
                )?,
            ))
        };
        if is_of_kind(&dv, &cmd("declValSimple")) {
            let (w, b) = (arg(&dv, 3), arg(&dv, 1));
            return lift(
                m,
                Box::new(move |ctx, st| {
                    lean_calls::lean::elab::binders::expand_where_decls_opt(&w, b.clone(), ctx, st)
                        .into_obj()
                }),
            );
        }
        if is_of_kind(&dv, &cmd("declValEqns")) {
            return lean_calls::lean::elab::binders::expand_match_alts_where_decls(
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
        if lean_calls::init::prelude::is_missing(&dv) {
            return crate::port_util::throw_error_at(m, &dv, text("declaration body is missing"));
        }
        crate::port_util::throw_error_at(m, &dv, text("unexpected declaration body"))
    })
}

/// `declValToTerminationHint declVal`: the termination hints of a declaration value.
pub fn decl_val_to_termination_hint(
    m: &mut TermM<'_>,
    decl_val: lean_types::init::prelude::Syntax,
) -> Result<lean_types::lean::elab::pre_definition::termination_hint::TerminationHints> {
    use crate::port_util::{arg, is_of_kind};
    let cmd = |k: &str| name_of(&["Lean", "Parser", "Command", k]);
    let stx = if is_of_kind(&decl_val, &cmd("declValSimple")) {
        arg(&decl_val, 2)
    } else if is_of_kind(&decl_val, &cmd("declValEqns")) {
        arg(&arg(&decl_val, 0), 1)
    } else {
        // `TerminationHints.none`
        use lean_types::lean::elab::pre_definition::termination_hint::{
            TerminationHints, TerminationHintsApi,
        };
        return Ok(TerminationHints::mk(
            lean_types::init::prelude::Syntax::missing(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            Nat::from_u64(0),
            true,
        ));
    };
    lean_calls::lean::elab::let_rec::elab_termination_hints_at_mk_let_rec_decl_view(
        m,
        lean_types::init::prelude::TSyntax::from_obj(stx.into_obj()),
    )
}

/// `declValToWhereFinally declVal`: the `where ... finally` view of a declaration value.
pub fn decl_val_to_where_finally(
    m: &mut TermM<'_>,
    decl_val: lean_types::init::prelude::Syntax,
) -> Result<lean_types::lean::elab::where_finally::WhereFinallyView> {
    use crate::port_util::{arg, is_of_kind};
    let cmd = |k: &str| name_of(&["Lean", "Parser", "Command", k]);
    let dv = decl_val.clone();
    crate::term::term_elab_m::with_ref(m, &decl_val, move |m| {
        if is_of_kind(&dv, &cmd("declValSimple")) {
            mk_where_finally_view(m, arg(&arg(&dv, 3), 0))
        } else if is_of_kind(&dv, &cmd("declValEqns")) {
            mk_where_finally_view(m, arg(&arg(&arg(&dv, 0), 2), 0))
        } else if is_of_kind(&dv, &cmd("whereStructInst")) {
            mk_where_finally_view(m, arg(&arg(&dv, 2), 0))
        } else {
            Ok(crate::where_finally::none())
        }
    })
}

/// `levelMVarToParamHeaders views headers`: the universe metavariables of theorem (and `Prop`)
/// headers turned into universe parameters, then every header type instantiated.
pub fn level_m_var_to_param_headers(
    m: &mut TermM<'_>,
    views: &LArray<DefView>,
    headers: LArray<DefViewElabHeader>,
) -> Result<LArray<DefViewElabHeader>> {
    let mut new_headers: Vec<DefViewElabHeader> = Vec::new();
    for (view, header) in views.iter().zip(headers.iter()) {
        let relevant = def_kind_is_theorem(view.kind())
            || lean_calls::lean::meta::infer_type::is_prop(m.inner_mut(), header_type(header))?;
        if relevant {
            let data = header.to_def_view_elab_header_data().clone();
            let names = data.level_names().clone();
            let h = header.clone();
            let updated = crate::term::term_elab_m::with_level_names_r(m, names, move |m| {
                let t = lean_calls::lean::elab::term::term_elab_m::level_m_var_to_param(
                    m,
                    header_type(&h),
                    Closure::from_fn(1, |_| lean_obj::Obj::boxed(0)).into_obj(),
                )?;
                let level_names = crate::term::term_elab_m::get_level_names(m)?;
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
pub fn with_header_sec_vars(
    m: &mut TermM<'_>,
    vars: &LArray<Expr>,
    sc: &lean_types::lean::elab::command::scope::Scope,
    headers: &LArray<DefViewElabHeader>,
    k: Obj,
    check: bool,
) -> Result<Obj> {
    use lean_containers::tree_map::TreeMapExt;
    use lean_types::lean::elab::command::scope::ScopeApi;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    use lean_types::lean::expr::FVarIdApi;
    use lean_types::lean::util::collect_f_vars::{
        State as CollectState, StateApi as CollectStateApi,
    };
    let section_fvars =
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Expr>::from_obj(
            m.ctx().section_f_vars().clone(),
        );
    // `revSectionFVars : Std.HashMap FVarId Name` (only looked up)
    let rev: Vec<(Name, Name)> = section_fvars.foldl(Vec::new(), |mut acc, uid, var| {
        let id = lean_calls::lean::expr::fvar_id_bang(var);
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
        let e = lean_calls::lean::elab::app::instantiate_mvars_at_mk_motive(m.inner_mut(), e)?;
        Ok(lean_calls::lean::util::collect_f_vars::collect_f_vars(
            st, e,
        ))
    };
    // `collectUsed revSectionFVars`
    let mut st = lean_calls::lean::util::collect_f_vars::DEFAULT
        .get()
        .clone();
    for h in headers.iter() {
        st = collect(m, st, header_type(h))?;
    }
    for var in vars.iter() {
        let id = lean_calls::lean::expr::fvar_id_bang(var);
        if let Some(uid) = lookup(&id) {
            if contains(sc.included_vars(), &uid) {
                st = lean_calls::lean::util::collect_f_vars::add(st, id);
            }
        }
    }
    st = lean_calls::lean::meta::collect_f_vars::add_dependencies(m.inner_mut(), st)?;
    if check {
        let ids: Vec<lean_types::lean::expr::FVarId> = st.fvar_ids().iter().cloned().collect();
        for id in ids {
            if let Some(uid) = lookup(&id) {
                if contains(sc.omitted_vars(), &uid) {
                    let msg = slean_core::m!(
                        "cannot omit referenced section variable `",
                        lean_calls::lean::expr::mk_f_var(id),
                        "`"
                    );
                    return crate::port_util::throw_error(m, msg);
                }
            }
        }
    }
    for var in vars.iter() {
        let id = lean_calls::lean::expr::fvar_id_bang(var);
        let ldecl = lean_calls::lean::meta::basic::f_var_id_get_decl(m.inner_mut(), id.clone())?;
        if let Some(uid) = lookup(&id) {
            if contains(sc.omitted_vars(), &uid) {
                continue;
            }
        }
        let bi = lean_calls::lean::local_context::binder_info(&ldecl);
        if bi == lean_types::lean::expr::BinderInfo::InstImplicit as u8 {
            // `getFVars ldecl.type`
            let ty = lean_calls::lean::local_context::r_type(&ldecl);
            let used = collect(
                m,
                lean_calls::lean::util::collect_f_vars::DEFAULT
                    .get()
                    .clone(),
                ty,
            )?;
            let all = used
                .fvar_ids()
                .iter()
                .all(|x| st.fvar_ids().iter().any(|y| name_beq(x.name(), y.name())));
            if all {
                st = lean_calls::lean::util::collect_f_vars::add(
                    st,
                    lean_calls::lean::local_context::fvar_id(&ldecl),
                );
            }
        }
    }
    let r = lean_calls::lean::meta::collect_f_vars::remove_unused(m.inner_mut(), vars, st)?;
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
    crate::term::term_elab_m::with_meta_ctx(m, &ctx, move |m| {
        Closure::from_obj(k.clone())
            .call(m, vec![vars.into_obj()])
            .map_err(Exception::from_obj)
    })
}

static ELAB_DEFINITION_VALUE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Elab", "definition", "value"]));

/// `elabFunValues headers vars sc`: the bodies of the headers (reused from the previous version's
/// snapshot when possible), each with its body snapshot resolved.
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
                match lean_calls::lean::language::basic::get(task.clone()).get() {
                    Some(o) => {
                        lean_calls::init::system::promise::resolve(
                            LOption::some(o.clone()),
                            snap.new(),
                        );
                        reusable = LOption::some(Prod::new(o.value().clone(), o.state().clone()));
                    }
                    None => {
                        let inst = lean_calls::lean::language::basic::inst_to_snapshot_tree_option(
                            lean_calls::lean::elab::def_view::INST_TO_SNAPSHOT_TREE_BODY_PROCESSED_SNAPSHOT.get().clone(),
                        );
                        lean_calls::lean::language::basic::cancel_rec(inst, task);
                    }
                }
            }
        }
        let (h, vars, sc) = (header.clone(), vars.clone(), sc.clone());
        let act = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            elab_fun_value_body(m, &h, &vars, &sc)
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
        });
        let r = lean_calls::lean::elab::term::term_elab_m::with_restore_or_save_full::<Expr>(
            m,
            reusable,
            header.tac_snap_q().clone(),
            act.into_obj(),
        )?;
        let (val, state) = (r.fst().clone(), r.snd().clone());
        if let Some(snap) = header.body_snap_q().get() {
            use lean_types::lean::language::basic::{Snapshot, SnapshotApi};
            use lean_types::lean::util::trace::{TraceState, TraceStateApi};
            let log =
                lean_calls::lean::core_m::get_and_empty_message_log(m.inner_mut().inner_mut())?;
            let diagnostics = lean_calls::lean::language::basic::of_message_log(log);
            let more_snaps =
                lean_calls::lean::core_m::get_and_empty_snapshot_tasks(m.inner_mut().inner_mut())?;
            // `desc := decl_name%.toString`
            let desc = lean_calls::init::data::to_string::name::to_string(
                lean_calls::lean::private_name::mk_private_name_core(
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
                    lean_containers::persistent_array::PersistentArrayExt::empty(),
                ),
                false,
            );
            let body = lean_types::lean::elab::def_view::BodyProcessedSnapshot::mk(
                snapshot,
                state,
                val.clone(),
                more_snaps,
            );
            lean_calls::init::system::promise::resolve(LOption::some(body), snap.new());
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
    crate::port_util::with_reuse_context(m, &value_stx, move |m| {
        let decl_name = data.decl_name().clone();
        let dn = decl_name.clone();
        slean_core::rt::trace::with_trace_node(
            m,
            ELAB_DEFINITION_VALUE.get(),
            slean_core::rt::trace::default_trace_result,
            move |_m, _r| Ok(lean_calls::lean::message::of_name(dn.clone())),
            move |m| {
                let attrs = view.modifiers().attrs().clone();
                crate::port_util::with_deprecation_context_from_attrs(m, &attrs, move |m| {
                    let (h2, vars2, sc2) = (h.clone(), vars.clone(), sc.clone());
                    crate::port_util::with_decl_name(m, decl_name.clone(), move |m| {
                        let (h3, vars3, sc3) = (h2.clone(), vars2.clone(), sc2.clone());
                        let names = h3.to_def_view_elab_header_data().level_names().clone();
                        crate::term::term_elab_m::with_level_names_r(m, names, move |m| {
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
    let opts = lean_calls::lean::core_m::checked_options(m.inner().inner().ctx());
    let old_sec = lean_calls::lean::elab::mutual_def::OLD_SECTION_VARS
        .get()
        .clone();
    let old_section_vars =
        crate::options::get_bool_option(&opts, old_sec.name(), old_sec.def_value().get());
    let (h, sc2) = (header.clone(), sc.clone());
    let k = move |m: &mut TermM<'_>, vars: LArray<Expr>| -> Result<Expr> {
        elab_fun_value_in_vars(m, &h, vars, &sc2, val_stx.clone())
    };
    if def_kind_is_theorem(view.kind()) && !old_section_vars {
        let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, move |m, args| {
            let vars = LArray::<Expr>::from_obj(args.into_iter().next().expect("the variables"));
            k(m, vars).map(Value::into_obj).map_err(|e| e.into_obj())
        });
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
    let clean = Closure::from_fn(1, |args| {
        let d = lean_types::lean::local_context::LocalDecl::from_obj(
            args.into_iter().next().expect("a declaration"),
        );
        let t = lean_calls::lean::expr::cleanup_annotations(
            lean_calls::lean::local_context::r_type(&d),
        );
        lean_calls::lean::local_context::local_decl_set_type(d, t).into_obj()
    });
    let lctx = lean_calls::lean::local_context::modify_local_decls(
        m.inner().ctx().lctx().clone(),
        clean.into_obj(),
    );
    let ctx = MetaContextApi::with_lctx(m.inner().ctx().clone(), lctx);
    let (h, sc) = (header.clone(), sc.clone());
    crate::term::term_elab_m::with_meta_ctx(m, &ctx, move |m| {
        let num_params = data.num_params().to_u64().unwrap_or(0) as usize;
        let (tctx, xs, ty) = crate::port_util::forall_bounded_telescope_ctx(
            m.inner_mut(),
            data.r#type().clone(),
            Some(num_params),
            true,
            false,
        )?;
        crate::term::term_elab_m::with_meta_ctx(m, &tctx, move |m| {
            elab_fun_value_telescope(m, &h, &vars, &sc, val_stx, xs, ty)
        })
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
    use lean_types::lean::elab::command::scope::ScopeApi;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    use slean_core::rt::CoreOps;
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
                lean_calls::lean::expr::INST_INHABITED_EXPR
                    .get()
                    .default()
                    .clone()
            });
        crate::binders::add_local_var_info(m, id.clone(), x)?;
    }
    let val = if use_proof_as_sorry(m.inner_mut().inner_mut(), view.kind())? {
        lean_calls::lean::meta::sorry::mk_sorry(m.inner_mut(), ty.clone(), false)?
    } else {
        let ctx = m.ctx().clone().with_tac_snap_q(header.tac_snap_q().clone());
        let (vs1, vs2, vs3, ty2) = (
            val_stx.clone(),
            val_stx.clone(),
            val_stx.clone(),
            ty.clone(),
        );
        m.with_ctx(&ctx, move |m| {
            let x = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
                (|| -> Result<Expr> {
                    let v = crate::term::term_elab_m::elab_term_ensuring_type(
                        m,
                        vs1.clone(),
                        LOption::some(ty2.clone()),
                        true,
                        true,
                        LOption::none(),
                    )?;
                    lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars_no_postponing(m, false)?;
                    lean_calls::lean::meta::basic::instantiate_m_vars_profiling(m.inner_mut(), v)
                })()
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
            });
            let mk_info = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, move |_m, args| {
                let e = Expr::from_obj(args.into_iter().next().expect("the value"));
                let info = lean_calls::lean::elab::term::term_elab_m::mk_body_info(vs2.clone(), LOption::some(e));
                Ok(<lean_types::init::core::Sum<lean_types::lean::elab::info_tree::types::Info, Obj> as lean_types::init::core::SumApi<_, _>>::inl(info).into_obj())
            });
            let mk_info_on_error = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |_m, _| {
                Ok(lean_calls::lean::elab::term::term_elab_m::mk_body_info(vs3.clone(), LOption::none()).into_obj())
            });
            lean_calls::lean::elab::term::term_elab_m::with_info_context_prime(
                m,
                val_stx.clone(),
                x.into_obj(),
                mk_info.into_obj(),
                mk_info_on_error.into_obj(),
            )
        })?
    };
    let val = lean_calls::lean::meta::basic::mk_lambda_f_vars(
        m.inner_mut(),
        &xs,
        val,
        false,
        true,
        false,
        true,
        1,
    )?;
    let env = m.inner().inner().env();
    let decl_name = data.decl_name().clone();
    if view.type_q().get().is_none()
        && lean_calls::lean::environment::header(&env).is_module()
        && !env.is_exporting()
        && !lean_calls::lean::private_name::is_private_name(&decl_name)
        && view.kind() != DefKind::Example
    {
        let ty2 = ty.clone();
        crate::term::term_elab_m::with_ref(m, view.decl_id(), move |m| {
            let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
                (|| -> Result<()> {
                    let t = lean_calls::lean::elab::app::instantiate_mvars_at_mk_motive(
                        m.inner_mut(),
                        ty2.clone(),
                    )?;
                    lean_calls::lean::meta::check::meta_check(m.inner_mut(), t, 0)?;
                    Ok(())
                })()
                .map(|_| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
            });
            lean_calls::lean::elab::inductive::with_exporting_at_inductive_syntax_to_view(
                m,
                k.into_obj(),
                true,
            )
            .map(|_| ())
        })?;
    }
    let linter_opts = lean_calls::lean::elab::mutual_def::get_linter_options_at_elab_fun_values(m)?;
    let unused_opt = lean_calls::lean::elab::mutual_def::UNUSED_SECTION_VARS
        .get()
        .clone();
    if lean_calls::lean::linter::init::get_linter_value(&unused_opt, &linter_opts)
        && !lean_calls::lean::util::sorry::expr_has_sorry(data.r#type())
        && !lean_calls::lean::util::sorry::expr_has_sorry(&val)
    {
        let mut unused: Vec<MessageData> = Vec::new();
        for var in vars.iter() {
            let id = lean_calls::lean::expr::fvar_id_bang(var);
            let var_decl =
                lean_calls::lean::meta::basic::f_var_id_get_decl(m.inner_mut(), id.clone())?;
            let user_name = lean_calls::lean::local_context::user_name(&var_decl);
            let mut used = sc.included_vars().iter().any(|n| name_beq(n, &user_name))
                || lean_calls::lean::expr::contains_f_var(data.r#type(), &id)
                || lean_calls::lean::expr::contains_f_var(&val, &id);
            if !used {
                for v in vars.iter() {
                    let vid = lean_calls::lean::expr::fvar_id_bang(v);
                    let vt = lean_calls::lean::local_context::r_type(
                        &lean_calls::lean::meta::basic::f_var_id_get_decl(m.inner_mut(), vid)?,
                    );
                    if lean_calls::lean::expr::contains_f_var(&vt, &id) {
                        used = true;
                        break;
                    }
                }
            }
            if used {
                continue;
            }
            let bi = lean_calls::lean::local_context::binder_info(&var_decl);
            if lean_calls::init::prelude::has_macro_scopes(&user_name)
                && bi == lean_types::lean::expr::BinderInfo::InstImplicit as u8
            {
                unused.push(slean_core::m!(
                    "[",
                    lean_calls::lean::local_context::r_type(&var_decl),
                    "]"
                ));
            } else {
                unused.push(slean_core::m!(var.clone()));
            }
        }
        if !unused.is_empty() {
            let list = List::from_vec(unused);
            let msg = slean_core::m!(
                "automatically included section variable(s) unused in theorem `",
                lean_calls::lean::message::of_name(decl_name.clone()),
                "`:\n  ",
                lean_calls::lean::message::join_sep(
                    list.clone(),
                    crate::port_util::coerced_text("\n  ")
                ),
                "\nconsider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:\n  omit ",
                lean_calls::lean::message::join_sep(list, crate::port_util::coerced_text(" ")),
                " in theorem ..."
            );
            lean_calls::lean::elab::mutual_def::log_lint_at_elab_fun_values(
                m,
                unused_opt,
                view.r#ref().clone(),
                msg,
            )?;
        }
    }
    let _ = m.inner_mut().inner_mut().env();
    Ok(val)
}

static ELAB_DEFINITION_HEADER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Elab", "definition", "header"]));
static ELAB_DEFINITION: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "definition"]));

/// `elabHeaders.getBodyTerm? stx`: the body term of a simple declaration value without `where`.
pub fn get_body_term_q(
    stx: lean_types::init::prelude::Syntax,
) -> LOption<lean_types::init::prelude::Syntax> {
    use crate::port_util::{arg, is_of_kind};
    if !is_of_kind(
        &stx,
        &name_of(&["Lean", "Parser", "Command", "declValSimple"]),
    ) {
        return LOption::none();
    }
    let body = arg(&stx, 1);
    let where_decls_opt = arg(&stx, 3);
    if !crate::port_util::is_none(&where_decls_opt) {
        return LOption::none();
    }
    LOption::some(body)
}

/// `promise.resultD dflt` (`promise.result?.map (sync := true) (·.getD dflt)`).
fn promise_result_d<T: Value>(
    promise: &lean_types::init::system::promise::Promise<T>,
    dflt: T,
) -> lean_types::Task<T> {
    let f = Closure::from_fn(2, move |args| {
        let r = LOption::<T>::from_obj(args.into_iter().next().expect("the promise result"));
        let v = match r.get() {
            Some(v) => v.clone(),
            None => dflt.clone(),
        };
        // a `BaseIO` closure returns its value directly (no `EST.Out`: `BaseIO` cannot fail)
        v.into_obj()
    });
    let t = lean_calls::init::system::promise::result_q(promise);
    lean_calls::init::system::io::base_io_map_task::<LOption<T>, T>(
        f.into_obj(),
        t,
        Nat::from_u64(0),
        true,
    )
}

/// `elabHeaders.mkTacTask body tacPromise`: a snapshot task over the tactic promise when the body
/// is a `by` block (incremental tactics); otherwise the promise resolved to a dummy.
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
    use crate::port_util::{arg, is_of_kind};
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
                    let tacs = lean_calls::init::prelude::get_args(&arg(&seq1, 0));
                    let elems: Vec<lean_types::init::prelude::Syntax> =
                        tacs.iter().step_by(2).cloned().collect();
                    let node = lean_calls::init::prelude::mk_null_node(LArray::from_vec(elems));
                    let stx_q = LOption::some(node);
                    let range = lean_calls::lean::language::basic::default_reporting_range(&stx_q);
                    let dflt = lean_calls::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_PARSED_SNAPSHOT_DEFAULT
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
        lean_calls::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_PARSED_SNAPSHOT_DEFAULT
            .get()
            .clone();
    lean_calls::init::system::promise::resolve(dflt, tac_promise);
    Ok(Prod::new(LOption::none(), LOption::none()))
}

/// `elabHeaders views expandedDeclIds bodyPromises tacPromises`: the elaborated headers (reused
/// from the previous version's snapshots when possible), each with its header snapshot resolved
/// and the promises of its body and tactic snapshots attached.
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
    let pred = Closure::from_fn(1, move |args| {
        let n = Name::from_obj(args.into_iter().next().expect("a name"));
        let r = short_names.iter().any(|s| name_beq(s, &n))
            || Closure::cast_ref(&prev)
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
                lean_calls::lean::language::basic::get(o.val().clone())
                    .get()
                    .cloned()
            });
            if let Some(old) = old {
                let reuse_tac = reuse_body;
                let opts = lean_calls::lean::core_m::checked_options(m.inner().inner().ctx());
                reuse_body = reuse_body
                    && lean_calls::lean::syntax::eq_with_info_and_trace_reuse(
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
                    let inst = lean_calls::lean::language::basic::inst_to_snapshot_tree_option(
                        lean_calls::lean::elab::def_view::INST_TO_SNAPSHOT_TREE_BODY_PROCESSED_SNAPSHOT.get().clone(),
                    );
                    lean_calls::lean::language::basic::cancel_rec(inst, old.body_snap().clone());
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
        let act = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            elab_header_act(m, &v2, &dn2, &sdn2, &ln2, &views2, &prev_headers)
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
        });
        let dn = decl_name.clone();
        let r = slean_core::rt::trace::with_trace_node(
            m,
            ELAB_DEFINITION_HEADER.get(),
            slean_core::rt::trace::default_trace_result,
            move |_m, _r| Ok(lean_calls::lean::message::of_name(dn.clone())),
            move |m| {
                lean_calls::lean::elab::term::term_elab_m::with_restore_or_save_full::<
                    DefViewElabHeader,
                >(m, reusable, LOption::none(), act.into_obj())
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
                match lean_calls::init::prelude::syntax_get_pos_q(view.r#ref(), false).get() {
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
                lean_calls::lean::syntax::syntax_get_range_q(&body, false)
            };
            let body_snap = SnapshotTask::mk(
                LOption::some(view.value().clone()),
                lean_calls::lean::language::basic::of_option_inheriting(range),
                if new_tac_task_q.get().is_none() {
                    cancel_tk
                } else {
                    LOption::none()
                },
                promise_result_d(&body_promise, LOption::none()),
            );
            let log =
                lean_calls::lean::core_m::get_and_empty_message_log(m.inner_mut().inner_mut())?;
            let diagnostics = lean_calls::lean::language::basic::of_message_log(log);
            let more_snaps =
                lean_calls::lean::core_m::get_and_empty_snapshot_tasks(m.inner_mut().inner_mut())?;
            // `desc := decl_name%.toString`
            let desc = lean_calls::init::data::to_string::name::to_string(
                lean_calls::lean::private_name::mk_private_name_core(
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
                    lean_containers::persistent_array::PersistentArrayExt::empty(),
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
            lean_calls::init::system::promise::resolve(LOption::some(hps), snap.new());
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
    crate::port_util::with_reuse_context(m, &header_ref, move |m| {
        let attrs = view.modifiers().attrs().clone();
        let attrs2 = attrs.clone();
        crate::port_util::with_deprecation_context_from_attrs(m, &attrs2, move |m| {
            // `AttributeApplicationTime.beforeElaboration`
            lean_calls::lean::elab::term::term_elab_m::apply_attributes_at(
                m,
                decl_name.clone(),
                attrs.clone(),
                2,
            )?;
            let dn = decl_name.clone();
            crate::port_util::with_decl_name(m, decl_name.clone(), move |m| {
                let (view, dn, sdn, ln, views, prev) = (
                    view.clone(),
                    dn.clone(),
                    short_decl_name.clone(),
                    level_names.clone(),
                    views.clone(),
                    prev_headers.clone(),
                );
                let k =
                    Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
                        let (view, dn, sdn, ln, views, prev) = (
                            view.clone(),
                            dn.clone(),
                            sdn.clone(),
                            ln.clone(),
                            views.clone(),
                            prev.clone(),
                        );
                        crate::term::term_elab_m::with_level_names_r(m, ln.clone(), move |m| {
                            let binders = lean_calls::init::prelude::get_args(view.binders());
                            let (view2, dn2, sdn2, views2, prev2) = (
                                view.clone(),
                                dn.clone(),
                                sdn.clone(),
                                views.clone(),
                                prev.clone(),
                            );
                            let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
                                1,
                                move |m, args| {
                                    let xs = LArray::<
                                        lean_types::Prod<lean_types::init::prelude::Syntax, Expr>,
                                    >::from_obj(
                                        args.into_iter().next().expect("the binders")
                                    );
                                    elab_header_in_binders(
                                        m, &view2, &dn2, &sdn2, &views2, &prev2, xs,
                                    )
                                    .map(Value::into_obj)
                                    .map_err(|e| e.into_obj())
                                },
                            );
                            lean_calls::lean::elab::binders::elab_binders_ex::<DefViewElabHeader>(
                                m,
                                binders,
                                k.into_obj(),
                            )
                        })
                        .map(Value::into_obj)
                        .map_err(|e| e.into_obj())
                    });
                lean_calls::lean::elab::term::term_elab_m::with_auto_bound_implicit::<
                    DefViewElabHeader,
                >(m, k.into_obj())
            })
        })
    })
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
            let ty = crate::term::term_elab_m::elab_type(m, type_stx.clone())?;
            register_failed_to_infer_def_type_info(m, &ty, view.clone())?;
            ty
        }
        None => {
            let hole = lean_calls::init::meta::defs::mk_hole(&ref_for_elab_fun_type, false);
            let ty = crate::term::term_elab_m::elab_type(
                m,
                lean_types::init::prelude::Syntax::from_obj(hole.into_obj()),
            )?;
            let t2 = ty.clone();
            slean_core::rt::trace::trace(m, ELAB_DEFINITION.get(), move || {
                let id = lean_calls::lean::expr::mvar_id_bang(&t2);
                slean_core::m!(">> type: ", t2, "\n", MessageData::of_goal(id))
            })?;
            register_failed_to_infer_def_type_info(m, &ty, view.clone())?;
            ty
        }
    };
    lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars_no_postponing(m, false)?;
    if crate::def_view::def_view_is_instance(view) {
        ty = cleanup_of_nat(m.inner_mut(), ty)?;
    }
    let binder_ids: Vec<lean_types::init::prelude::Syntax> =
        xs.iter().map(|p| p.fst().clone()).collect();
    let fvars: LArray<Expr> = LArray::from_vec(xs.iter().map(|p| p.snd().clone()).collect());
    let tail = lean_calls::init::prelude::syntax_get_tail_pos_q(view.decl_id(), true);
    let fvars =
        lean_calls::lean::elab::term::term_elab_m::add_auto_bound_implicits(m, &fvars, tail)?;
    ty = lean_calls::lean::meta::for_each_expr::mk_forall_f_vars_prime(
        m.inner_mut(),
        fvars.clone(),
        ty,
    )?;
    ty = lean_calls::lean::meta::basic::instantiate_m_vars_profiling(m.inner_mut(), ty)?;
    let level_names = crate::term::term_elab_m::get_level_names(m)?;
    if view.type_q().get().is_some() {
        let pending =
            lean_calls::lean::meta::collect_m_vars::get_m_vars(m.inner_mut(), ty.clone())?;
        let _ = lean_calls::lean::elab::term::term_elab_m::log_unassigned_using_error_infos(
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
pub fn expand_where_struct_inst(
    where_stx: lean_types::init::prelude::Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::Syntax,
> {
    use crate::port_util::{arg, is_of_kind};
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
    let fields: Vec<Syntax> = lean_calls::init::prelude::get_args(&arg(&fields_stx, 0))
        .iter()
        .step_by(2)
        .cloned()
        .collect();
    let wd = arg(&where_stx, 2);
    let where_decls_q = if crate::port_util::is_none(&wd) {
        None
    } else if lean_calls::init::prelude::matches_null(wd.clone(), &Nat::from_u64(1)) {
        let d = arg(&wd, 0);
        if !is_of_kind(&d, &term("whereDecls")) {
            return unsupported(st);
        }
        Some(d)
    } else {
        return unsupported(st);
    };
    let where_tk = arg(&where_stx, 0);
    let start_info = match lean_calls::init::prelude::syntax_get_pos_q(&where_tk, false).get() {
        Some(pos) => {
            let end = PosRaw::mk(Nat::from_u64(pos.byte_idx().to_u64().unwrap_or(0) + 1));
            SourceInfo::synthetic(pos.clone(), end, true)
        }
        None => SourceInfo::none(),
    };
    let tail = match lean_calls::init::meta::defs::get_tail_info_q(&fields_stx).get() {
        Some(i) => Some(i.clone()),
        None => lean_calls::init::meta::defs::get_tail_info_q(&where_tk)
            .get()
            .cloned(),
    };
    let end_info = match tail.as_ref().map(|i| i.view()) {
        Some(SourceInfoView::Original { trailing, .. }) => {
            let token_pos = lean_calls::init::data::string::basic::raw_prev(
                trailing.str(),
                trailing.stop_pos(),
            );
            SourceInfo::synthetic(token_pos, trailing.stop_pos().clone(), true)
        }
        _ => SourceInfo::none(),
    };
    // `(structInst| { $structInstFields,* })`
    let info = lean_calls::init::prelude::from_ref(ctx.r#ref(), false);
    let null_kind = name_of(&["null"]);
    let node = |k: &lean_types::init::prelude::Name, args: Vec<Syntax>| {
        Syntax::node(info.clone(), k.clone(), LArray::from_vec(args))
    };
    let null0 = node(&null_kind, vec![]);
    let sep = lean_calls::init::meta::defs::sep_array_of_elems(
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
        lean_calls::init::prelude::source_info_get_pos_q(&start_info, false).get(),
        lean_calls::init::prelude::source_info_get_tail_pos_q(&end_info, false).get(),
    ) {
        (Some(s), Some(e)) => SourceInfo::synthetic(s.clone(), e.clone(), true),
        _ => SourceInfo::none(),
    };
    let body = lean_calls::init::meta::defs::set_info(body_info, body);
    match where_decls_q {
        Some(d) => lean_calls::lean::elab::binders::expand_where_decls(d, body, ctx, st),
        None => <Out as EResultApi<_, _, _>>::ok(body, st),
    }
}

/// `ExprWithHoles.getHoles e`: the synthetic opaque metavariables of `e` (no delayed assignments,
/// no `let rec` placeholders), in creation order.
pub fn expr_with_holes_get_holes(
    m: &mut TermM<'_>,
    e: lean_types::lean::elab::mutual_def::ExprWithHoles,
) -> Result<LArray<lean_types::lean::expr::MVarId>> {
    use lean_types::lean::elab::mutual_def::ExprWithHolesApi;
    let r = e.r#ref().clone();
    crate::term::term_elab_m::with_ref(m, &r, move |m| {
        let goals = lean_calls::lean::meta::collect_m_vars::get_m_vars_no_delayed(
            m.inner_mut(),
            e.expr().clone(),
        )?;
        let mut kept = Vec::new();
        for g in goals.iter() {
            // `MetavarKind.syntheticOpaque`
            if lean_calls::lean::meta::basic::get_kind(m.inner_mut(), g.clone())? == 2 {
                kept.push(g.clone());
            }
        }
        let mut kept2 = Vec::new();
        for g in kept {
            if !lean_calls::lean::elab::term::term_elab_m::is_let_rec_aux_m_var(m, g.clone())? {
                kept2.push(g);
            }
        }
        let mut indexed = Vec::with_capacity(kept2.len());
        for g in kept2 {
            let decl = lean_calls::lean::meta::basic::m_var_id_get_decl(m.inner_mut(), g.clone())?;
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
