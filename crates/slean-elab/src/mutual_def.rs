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

/// `MutualClosure.pickMaxFVar? lctx fvarIds`: the free variable declared last.
pub fn pick_max_fvar_q(
    lctx: lean_types::lean::local_context::LocalContext,
    fvar_ids: &LArray<lean_types::lean::expr::FVarId>,
) -> LOption<lean_types::lean::expr::FVarId> {
    let index = |f: &lean_types::lean::expr::FVarId| {
        lean_calls::lean::local_context::index(&lean_calls::lean::local_context::get_bang(
            lctx.clone(),
            f.clone(),
        ))
    };
    let mut it = fvar_ids.iter();
    let Some(first) = it.next() else {
        return LOption::none();
    };
    let mut best = first.clone();
    let mut best_idx = index(&best);
    for f in it {
        let i = index(f);
        if best_idx < i {
            best = f.clone();
            best_idx = i;
        }
    }
    LOption::some(best)
}

/// `MutualClosure.preprocess e`: `e` instantiated and type checked (which also records the
/// dependent `let`s).
pub fn preprocess(m: &mut TermM<'_>, e: Expr) -> Result<Expr> {
    let e = lean_calls::lean::meta::basic::instantiate_m_vars_profiling(m.inner_mut(), e)?;
    lean_calls::lean::meta::check::meta_check(m.inner_mut(), e.clone(), 0)?;
    Ok(e)
}

/// `TerminationHints.none`.
fn termination_hints_none()
-> lean_types::lean::elab::pre_definition::termination_hint::TerminationHints {
    use lean_types::lean::elab::pre_definition::termination_hint::{
        TerminationHints, TerminationHintsApi,
    };
    TerminationHints::mk(
        lean_types::init::prelude::Syntax::missing(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        Nat::from_u64(0),
        true,
    )
}

static DECL_VAL_SIMPLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "declValSimple"]));
static DECL_VAL_EQNS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "declValEqns"]));
static WHERE_STRUCT_INST: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "whereStructInst"]));

/// `declValToTerminationHint declVal`: the termination hints of a definition body.
pub fn decl_val_to_termination_hint(
    m: &mut TermM<'_>,
    decl_val: lean_types::init::prelude::Syntax,
) -> Result<lean_types::lean::elab::pre_definition::termination_hint::TerminationHints> {
    use lean_calls::init::prelude::{get_arg, is_of_kind};
    let n = |i: u64| Nat::from_u64(i);
    let hints = if is_of_kind(decl_val.clone(), DECL_VAL_SIMPLE.get()) {
        get_arg(&decl_val, &n(2))
    } else if is_of_kind(decl_val.clone(), DECL_VAL_EQNS.get()) {
        get_arg(&get_arg(&decl_val, &n(0)), &n(1))
    } else {
        return Ok(termination_hints_none());
    };
    lean_calls::lean::elab::mutual_def::elab_termination_hints_at_decl_val_to_termination_hint(
        m, hints,
    )
}

/// `declValToWhereFinally declVal`: the `where ... finally` section of a definition body.
pub fn decl_val_to_where_finally(
    m: &mut TermM<'_>,
    decl_val: lean_types::init::prelude::Syntax,
) -> Result<lean_types::lean::elab::where_finally::WhereFinallyView> {
    use lean_calls::init::prelude::{get_arg, is_of_kind};
    let n = |i: u64| Nat::from_u64(i);
    let dv = decl_val.clone();
    crate::term::term_elab_m::with_ref(m, &dv, move |m| {
        let stx = if is_of_kind(decl_val.clone(), DECL_VAL_SIMPLE.get()) {
            get_arg(&get_arg(&decl_val, &n(3)), &n(0))
        } else if is_of_kind(decl_val.clone(), DECL_VAL_EQNS.get()) {
            get_arg(&get_arg(&get_arg(&decl_val, &n(0)), &n(2)), &n(0))
        } else if is_of_kind(decl_val.clone(), WHERE_STRUCT_INST.get()) {
            get_arg(&get_arg(&decl_val, &n(2)), &n(0))
        } else {
            return Ok(crate::where_finally::none());
        };
        lean_calls::lean::elab::mutual_def::mk_where_finally_view_at_decl_val_to_where_finally(
            m, stx,
        )
    })
}

/// `ExprWithHoles.getHoles e`: the unassigned synthetic-opaque metavariables of `e` (excluding the
/// `let rec` auxiliaries), in creation order.
pub fn expr_with_holes_get_holes(
    m: &mut TermM<'_>,
    e: lean_types::lean::elab::mutual_def::ExprWithHoles,
) -> Result<LArray<lean_types::lean::expr::MVarId>> {
    use lean_types::lean::elab::mutual_def::ExprWithHolesApi;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let r = e.r#ref().clone();
    crate::term::term_elab_m::with_ref(m, &r, move |m| {
        let goals = lean_calls::lean::meta::collect_m_vars::get_m_vars_no_delayed(
            m.inner_mut(),
            e.expr().clone(),
        )?;
        let mut kept: Vec<(Nat, lean_types::lean::expr::MVarId)> = Vec::new();
        for g in goals.iter() {
            // `MetavarKind.syntheticOpaque` is constructor 2.
            if lean_calls::lean::meta::basic::get_kind(m.inner_mut(), g.clone())? != 2 {
                continue;
            }
            if crate::term::term_elab_m::is_let_rec_aux_mvar(m, g.clone())? {
                continue;
            }
            let idx = crate::term::term_elab_m::get_mvar_decl(m, g.clone())?
                .index()
                .clone();
            kept.push((idx, g.clone()));
        }
        kept.sort_by(|a, b| a.0.cmp(&b.0));
        Ok(LArray::from_vec(kept.into_iter().map(|(_, g)| g).collect()))
    })
}

/// The order of `FVarIdMap` (`Name.quickCmp` on the variables' names).
fn fvar_id_cmp(a: &Obj, b: &Obj) -> std::cmp::Ordering {
    lean_containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
}

/// `MutualClosure.insertReplacementForMainFns r sectionVars mainHeaders mainFVars`: each main
/// function's variable replaced by its constant applied to the section variables.
pub fn insert_replacement_for_main_fns(
    r: Obj,
    section_vars: &LArray<Expr>,
    main_headers: &LArray<DefViewElabHeader>,
    main_fvars: &LArray<Expr>,
) -> Obj {
    let mut r = r;
    for (i, fv) in main_fvars.iter().enumerate() {
        let decl_name = main_headers
            .get(i)
            .map(|h| h.to_def_view_elab_header_data().decl_name().clone())
            .unwrap_or_else(|| {
                lean_calls::lean::elab::def_view::INST_INHABITED_DEF_VIEW_ELAB_HEADER_DATA_DEFAULT
                    .get()
                    .decl_name()
                    .clone()
            });
        let c =
            lean_calls::lean::expr::mk_app_n(Expr::r#const(decl_name, List::nil()), section_vars);
        r = lean_calls::lean::expr::f_var_id_map_insert(
            r,
            lean_calls::lean::expr::fvar_id_bang(fv),
            c,
        );
    }
    r
}

/// `MutualClosure.insertReplacementForLetRecs r letRecClosures`: each `let rec` variable replaced
/// by its closed term.
pub fn insert_replacement_for_let_recs(
    r: Obj,
    let_rec_closures: List<lean_types::lean::elab::mutual_def::LetRecClosure>,
) -> Obj {
    use lean_types::lean::elab::mutual_def::LetRecClosureApi as _;
    use lean_types::lean::elab::term::term_elab_m::LetRecToLiftApi as _;
    let mut r = r;
    for c in let_rec_closures.iter() {
        r = lean_calls::lean::expr::f_var_id_map_insert(
            r,
            c.to_lift().fvar_id().clone(),
            c.closed().clone(),
        );
    }
    r
}

/// `MutualClosure.isApplicable r e`: whether `e` mentions a replaced variable.
pub fn is_applicable(r: Obj, e: &Expr) -> bool {
    use lean_types::lean::expr::ExprView;
    let p = lean_obj::closure::Closure::from_fn(1, move |args| {
        let e = Expr::cast_ref(&args[0]);
        // `FindStep`: found = 0, visit = 1, done = 2.
        let step: usize = if !lean_calls::lean::expr::has_f_var_ex(e.clone()) {
            2
        } else {
            match e.view() {
                ExprView::Fvar { fvar_id } => {
                    if crate::term::term_elab_m::tree_get(&r, fvar_id.as_obj(), fvar_id_cmp)
                        .is_some()
                    {
                        0
                    } else {
                        2
                    }
                }
                _ => 1,
            }
        };
        Obj::boxed(step)
    });
    lean_calls::lean::util::find_expr::find_ext_impl_q(&p.into_obj(), e)
        .get()
        .is_some()
}

/// `MutualClosure.Replacement.apply r e`: `e` with the replaced variables substituted.
pub fn replacement_apply(r: Obj, e: &Expr) -> Expr {
    use lean_types::lean::expr::ExprView;
    // `Std.DTreeMap.Internal.Impl`: `inner size k v l r` (tag 0) or `leaf`.
    let size_is_one = r
        .ctor()
        .filter(|c| c.tag() == 0)
        .map(|c| Nat::cast_ref(c.field(0)) == &Nat::from_u64(1))
        .unwrap_or(false);
    if size_is_one && !is_applicable(r.clone(), e) {
        return e.clone();
    }
    let f = lean_obj::closure::Closure::from_fn(1, move |args| {
        let e = Expr::cast_ref(&args[0]);
        let res = match e.view() {
            ExprView::Fvar { fvar_id } => {
                crate::term::term_elab_m::tree_get(&r, fvar_id.as_obj(), fvar_id_cmp)
                    .map(|c| Expr::cast_ref(c).clone())
            }
            _ => None,
        };
        LOption::from_option(res).into_obj()
    });
    lean_calls::lean::util::replace_expr::replace_impl(&f.into_obj(), e)
}

/// `MutualClosure.pushLetRecs preDefs letRecClosures kind modifiers`: a definition for each lifted
/// `let rec` (a proof becomes a theorem; a non-proof inside a theorem becomes a definition).
pub fn push_let_recs(
    m: &mut MetaM<'_>,
    pre_defs: LArray<lean_types::lean::elab::pre_definition::basic::PreDefinition>,
    let_rec_closures: List<lean_types::lean::elab::mutual_def::LetRecClosure>,
    kind: lean_types::lean::elab::def_view::DefKind,
    modifiers: &lean_types::lean::elab::decl_modifiers::Modifiers,
) -> core::result::Result<
    LArray<lean_types::lean::elab::pre_definition::basic::PreDefinition>,
    Exception,
> {
    use lean_types::lean::elab::decl_modifiers::ModifiersApi as _;
    use lean_types::lean::elab::def_view::DefKind;
    use lean_types::lean::elab::mutual_def::LetRecClosureApi as _;
    use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
    use lean_types::lean::elab::term::term_elab_m::LetRecToLiftApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    let mut pre_defs = pre_defs;
    for c in let_rec_closures.iter() {
        let to_lift = c.to_lift().clone();
        let ty = lean_calls::lean::meta::closure::closure_mk_forall(
            c.local_decls().clone(),
            to_lift.r#type(),
        );
        let value = lean_calls::lean::meta::closure::closure_mk_lambda(
            c.local_decls().clone(),
            to_lift.val(),
        );
        let type_is_prop = |m: &mut MetaM<'_>| -> core::result::Result<bool, Exception> {
            let ctx = m
                .ctx()
                .clone()
                .with_lctx(to_lift.lctx().clone())
                .with_local_instances(to_lift.local_instances().clone());
            m.with_ctx(&ctx, |m| {
                let t = lean_calls::lean::meta::basic::infer_type(m, to_lift.r#type().clone())?;
                Ok(lean_calls::lean::expr::is_prop(&t))
            })
        };
        let kind2 = match kind {
            DefKind::Def | DefKind::Instance | DefKind::Opaque | DefKind::Abbrev => {
                if type_is_prop(m)? {
                    DefKind::Theorem
                } else {
                    kind
                }
            }
            DefKind::Theorem => {
                if type_is_prop(m)? {
                    DefKind::Theorem
                } else {
                    DefKind::Def
                }
            }
            _ => kind,
        };
        if matches!(
            modifiers.compute_kind(),
            lean_types::lean::elab::decl_modifiers::ComputeKind::Meta
        ) {
            use lean_types::lean::core_m::StateApi as _;
            let n = to_lift.decl_name().clone();
            m.inner_mut().state().update(|s| {
                let env = lean_calls::lean::compiler::meta_attr::mark_meta(s.env().clone(), n);
                s.with_env(env)
            });
        }
        let mods = modifiers
            .clone()
            .with_attrs(to_lift.attrs().clone())
            .with_doc_string_q(to_lift.doc_string_q().clone());
        pre_defs = pre_defs.push(PreDefinition::mk(
            c.r#ref().clone(),
            kind2,
            List::from_vec(vec![]),
            mods,
            to_lift.decl_name().clone(),
            to_lift.binders().clone(),
            Nat::from_u64(0),
            ty,
            value,
            to_lift.termination().clone(),
        ));
    }
    Ok(pre_defs)
}
