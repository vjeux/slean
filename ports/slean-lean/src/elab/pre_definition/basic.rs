//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Basic.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the predefinition helpers (attribute filtering, metavariable
//! instantiation, level parameters, `let`-to-`have`, recursive-call checks, `RecApp` erasure).
//! Adding and compiling declarations (`addAsAxiom`, `addNonRec`, `addAndCompile*`),
//! `fixLevelParams`, `checkCodomainsLevel` and `shareCommonPreDefs` stay compiled for now.

use crate::elab::options::{get_bool_option, name_of};
use lean_obj::{HashEq, LArray, LString, LeanLazy, Obj, Value};
use lean_types::init::prelude::{InhabitedApi, Name};
use lean_types::lean::elab::decl_modifiers::ModifiersApi;
use lean_types::lean::elab::def_view::DefKind;
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::util::collect_level_params::StateApi as _;
use lean_types::monad::{CoreFamily, CoreM, MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List, OptionApi};

type Result<T> = core::result::Result<T, Exception>;

static CLEANUP_LET_TO_HAVE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["cleanup", "letToHave"]));

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `PreDefinition.filterAttrs preDef p`.
#[lean_obj::lean_export("Lean.Elab.PreDefinition.filterAttrs")]
pub fn pre_definition_filter_attrs(pre_def: PreDefinition, p: Obj) -> PreDefinition {
    let modifiers =
        crate::elab::decl_modifiers::modifiers_filter_attrs(pre_def.modifiers().clone(), p);
    pre_def.with_modifiers(modifiers)
}

/// `instantiateMVarsAtPreDecls preDefs`: the types and values with their metavariables
/// instantiated.
#[lean_obj::lean_export("Lean.Elab.instantiateMVarsAtPreDecls", boxed)]
pub fn instantiate_mvars_at_pre_decls(
    m: &mut TermM<'_>,
    pre_defs: LArray<PreDefinition>,
) -> Result<LArray<PreDefinition>> {
    let mut out = Vec::with_capacity(pre_defs.len());
    for pre_def in pre_defs.iter() {
        let r#type = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
            m,
            pre_def.r#type().clone(),
        )?);
        let value = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
            m,
            pre_def.value().clone(),
        )?);
        out.push(pre_def.clone().with_type(r#type).with_value(value));
    }
    Ok(LArray::from_vec(out))
}

/// `levelMVarToParamTypesPreDecls preDefs`: the types' universe metavariables made parameters.
#[lean_obj::lean_export("Lean.Elab.levelMVarToParamTypesPreDecls", boxed)]
pub fn level_mvar_to_param_types_pre_decls(
    m: &mut TermM<'_>,
    pre_defs: LArray<PreDefinition>,
) -> Result<LArray<PreDefinition>> {
    let mut out = Vec::with_capacity(pre_defs.len());
    for pre_def in pre_defs.iter() {
        let (never, _scope_never) = crate::elab::scoped::scoped_fn(1, |_| Obj::boxed(0));
        let r#type = crate::elab::term::term_elab_m::level_mvar_to_param(
            m,
            pre_def.r#type().clone(),
            never.into_obj(),
        )?;
        out.push(pre_def.clone().with_type(r#type));
    }
    Ok(LArray::from_vec(out))
}

/// `getLevelParamsPreDecls preDefs scopeLevelNames allUserLevelNames`: the level parameters of the
/// types and values, sorted; an error for an unused explicit universe.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Basic.0.Lean.Elab.getLevelParamsPreDecls",
    boxed
)]
pub fn get_level_params_pre_decls(
    m: &mut TermM<'_>,
    pre_defs: &LArray<PreDefinition>,
    scope_level_names: &List<Name>,
    all_user_level_names: List<Name>,
) -> Result<List<Name>> {
    let mut s = crate::lean_globals::lean::util::collect_level_params::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    for pre_def in pre_defs.iter() {
        s = crate::data::util::collect_level_params::collect_level_params(
            s,
            pre_def.r#type().clone(),
        );
        s = crate::data::util::collect_level_params::collect_level_params(
            s,
            pre_def.value().clone(),
        );
    }
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::init::prelude::ExceptView;
    let r = crate::elab::decl_util::sort_decl_level_params(
        scope_level_names,
        all_user_level_names,
        s.params(),
    );
    match r.view() {
        ExceptView::Error { a0: msg } => {
            let msg = crate::data::vocab::message::message_of_format(Format::text(msg.clone()));
            crate::elab::term::term_elab_m::throw_error_spec(m, msg)
                .map(|_| unreachable!("throwError returns no value"))
        }
        ExceptView::Ok { a0: level_params } => Ok(level_params.clone()),
        _ => unreachable!("Except has two constructors"),
    }
}

/// `applyAttributesOf preDefs applicationTime`.
#[lean_obj::lean_export("Lean.Elab.applyAttributesOf", boxed, repr(x1 = u8))]
pub fn apply_attributes_of(
    m: &mut TermM<'_>,
    pre_defs: &LArray<PreDefinition>,
    application_time: lean_types::lean::attributes::AttributeApplicationTime,
) -> Result<()> {
    for pre_def in pre_defs.iter() {
        crate::elab::term::term_elab_m::apply_attributes_at(
            m,
            pre_def.decl_name().clone(),
            pre_def.modifiers().attrs().clone(),
            application_time,
        )?;
    }
    Ok(())
}

fn let_to_have_enabled(m: &MetaM<'_>) -> bool {
    let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    get_bool_option(&opts, CLEANUP_LET_TO_HAVE.get(), true)
}

/// `letToHaveValue preDef`: `Meta.letToHave` on the value of a definition, instance or
/// abbreviation that is neither unsafe nor a proof.
#[lean_obj::lean_export("Lean.Elab.letToHaveValue", boxed)]
pub fn let_to_have_value(m: &mut MetaM<'_>, pre_def: PreDefinition) -> Result<PreDefinition> {
    let r = pre_def.r#ref().clone();
    crate::elab::util::meta_with_ref(m, &r, |m| {
        if !let_to_have_enabled(m)
            || pre_def.modifiers().is_unsafe()
            || matches!(
                pre_def.kind(),
                DefKind::Theorem | DefKind::Example | DefKind::Opaque
            )
        {
            return Ok(pre_def);
        }
        if crate::meta::infer_type::exports::is_prop(m, pre_def.r#type().clone())? {
            return Ok(pre_def);
        }
        let value = crate::meta::let_to_have::exports::let_to_have(m, pre_def.value().clone())?;
        Ok(pre_def.with_value(value))
    })
}

/// `letToHaveType preDef`: `Meta.letToHave` on the type (but an example's).
#[lean_obj::lean_export("Lean.Elab.letToHaveType", boxed)]
pub fn let_to_have_type(m: &mut MetaM<'_>, pre_def: PreDefinition) -> Result<PreDefinition> {
    let r = pre_def.r#ref().clone();
    crate::elab::util::meta_with_ref(m, &r, |m| {
        if !let_to_have_enabled(m) || pre_def.kind() == DefKind::Example {
            return Ok(pre_def);
        }
        let r#type = crate::meta::let_to_have::exports::let_to_have(m, pre_def.r#type().clone())?;
        Ok(pre_def.with_type(r#type))
    })
}

/// `shouldGenCodeFor preDef`: neither a theorem nor noncomputable.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Basic.0.Lean.Elab.shouldGenCodeFor",
    boxed
)]
pub fn should_gen_code_for(pre_def: &PreDefinition) -> bool {
    pre_def.kind() != DefKind::Theorem
        && !crate::elab::decl_modifiers::modifiers_is_noncomputable(pre_def.modifiers())
}

fn is_rec_fn_const(e: &Expr, rec_fn_names: &LArray<Name>) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => rec_fn_names.iter().any(|n| name_beq(n, decl_name)),
        _ => false,
    }
}

/// `containsRecFn recFnNames e`: whether `e` mentions a recursive function.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Basic.0.Lean.Elab.containsRecFn",
    boxed
)]
pub fn contains_rec_fn(rec_fn_names: LArray<Name>, e: &Expr) -> bool {
    crate::elab::port_util::expr_find(e, |e| is_rec_fn_const(e, &rec_fn_names)).is_some()
}

/// `ensureNoRecFn recFnNames e`: an error at the first application of a recursive function.
#[lean_obj::lean_export("Lean.Elab.ensureNoRecFn", boxed)]
pub fn ensure_no_rec_fn(m: &mut MetaM<'_>, rec_fn_names: LArray<Name>, e: Expr) -> Result<()> {
    if !contains_rec_fn(rec_fn_names.clone(), &e) {
        return Ok(());
    }
    // `forEachExpr e fun e => …` (`forEachExpr'`, every visit continuing)
    crate::meta::for_each_expr::for_each_expr_prime(m, &e, &mut |m, e| {
        if is_rec_fn_const(&crate::data::vocab::expr::get_app_fn(e), &rec_fn_names) {
            let msg = lean_types::lean::message::MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "unexpected occurrence of recursive application",
                )),
                crate::data::vocab::message_format::indent_expr_port(e.clone()),
            );
            return crate::core::rt::monad_env::throw_error(m, msg);
        }
        Ok(true)
    })
}

/// `eraseRecAppSyntaxExpr e`: the `RecApp` annotations with syntax removed.
#[lean_obj::lean_export("Lean.Elab.eraseRecAppSyntaxExpr", boxed)]
pub fn erase_rec_app_syntax_expr(m: &mut CoreM<'_>, e: Expr) -> Result<Expr> {
    // a value whose summary saw no `mdata` has no annotation (spec 023 FR9)
    let no_mdata =
        crate::data::util::fold_consts::summary_if_known(&e).is_some_and(|s| !s.has_mdata);
    if no_mdata
        || crate::elab::port_util::expr_find(&e, crate::elab::rec_app_syntax::has_rec_app_syntax)
            .is_none()
    {
        return Ok(e);
    }
    // `Core.transform e (post := fun e => return .done (if hasRecAppSyntax e then e.mdataExpr! else e))`
    let mut pre = crate::meta::transform::core_continue;
    let mut post = |_m: &mut CoreM<'_>, e: &Expr| {
        let e = if crate::elab::rec_app_syntax::has_rec_app_syntax(e) {
            crate::data::vocab::expr::mdata_expr_bang(e)
        } else {
            e.clone()
        };
        Ok(crate::meta::transform::Step::Done(e))
    };
    crate::meta::transform::core_transform(m, &e, &mut pre, &mut post)
}

/// `eraseRecAppSyntax preDef`.
#[lean_obj::lean_export("Lean.Elab.eraseRecAppSyntax", boxed)]
pub fn erase_rec_app_syntax(m: &mut CoreM<'_>, pre_def: PreDefinition) -> Result<PreDefinition> {
    let value = erase_rec_app_syntax_expr(m, pre_def.value().clone())?;
    Ok(pre_def.with_value(value))
}

// ------------------------------------------------------------------ adding the declarations

use crate::core::rt::CoreOps;
use crate::core::rt::trace::TraceM;
use lean_obj::Nat;
use lean_types::Prod;
use lean_types::init::prelude::Syntax;
use lean_types::lean::attributes::AttributeApplicationTime;
use lean_types::lean::declaration::{
    AxiomVal, AxiomValApi, ConstantVal, ConstantValApi, Declaration, DeclarationApi,
    DefinitionSafety, DefinitionVal, DefinitionValApi, OpaqueVal, OpaqueValApi, ReducibilityHints,
    ReducibilityHintsApi, TheoremVal, TheoremValApi,
};
use lean_types::lean::elab::decl_modifiers::ComputeKind;
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::metavar_context::LocalInstance;

/// `LocalContext × LocalInstances`: where a definition's docstring elaborates.
pub type DocCtx = Prod<LocalContext, LArray<LocalInstance>>;

/// `withRef ref x` in `MetaM`.
pub(crate) fn with_ref_meta<R>(
    m: &mut MetaM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), |m| f(m))
}

/// `withDeclNameForAuxNaming name x` in `MetaM`: the auxiliary declaration names prefixed by
/// `name` (the counter reset when the prefix changes).
pub(crate) fn with_decl_name_for_aux_naming_meta<T>(
    m: &mut MetaM<'_>,
    name: Name,
    x: impl FnOnce(&mut MetaM<'_>) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::core_m::{DeclNameGenerator, DeclNameGeneratorApi, StateApi as _};
    let ngen = m.inner().with_state(|s| s.aux_decl_n_gen().clone());
    if name_beq(ngen.name_prefix(), &name) {
        return x(m);
    }
    let fresh = DeclNameGenerator::mk(name, Nat::from_u64(1), List::nil());
    m.inner_mut()
        .state()
        .update(|s| s.with_aux_decl_n_gen(fresh));
    let r = x(m);
    m.inner_mut()
        .state()
        .update(|s| s.with_aux_decl_n_gen(ngen));
    r
}

pub(crate) fn constant_val(pre_def: &PreDefinition) -> ConstantVal {
    ConstantVal::mk(
        pre_def.decl_name().clone(),
        pre_def.level_params().clone(),
        pre_def.r#type().clone(),
    )
}

fn is_unsafe(pre_def: &PreDefinition) -> bool {
    use lean_types::lean::elab::decl_modifiers::ModifiersApi as _;
    pre_def.modifiers().is_unsafe()
}

/// `addAsAxiom preDef`: the predefinition added (temporarily) as an axiom (`preDef` owned from v4.37, spec 036 FR4).
#[lean_obj::lean_export("Lean.Elab.addAsAxiom", boxed, red_arg(x0 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed, types(x0 = "&lean_types::lean::elab::pre_definition::basic::PreDefinition"))]
pub fn add_as_axiom(
    m: &mut MetaM<'_>,
    pre_def: impl std::borrow::Borrow<PreDefinition>,
) -> Result<()> {
    let pre_def = pre_def.borrow();
    with_ref_meta(m, pre_def.r#ref(), |m| {
        let decl = Declaration::axiom_decl(AxiomVal::mk(constant_val(pre_def), is_unsafe(pre_def)));
        crate::env::add_decl::add_decl(m.inner_mut(), decl, false)?;
        Ok(())
    })
}

/// `abstractNestedProofs preDef cache`: the value's nested proofs abstracted into auxiliary
/// lemmas named after the definition (not for theorems and examples).
#[lean_obj::lean_export("Lean.Elab.abstractNestedProofs", boxed)]
pub fn abstract_nested_proofs(
    m: &mut MetaM<'_>,
    pre_def: PreDefinition,
    cache: bool,
) -> Result<PreDefinition> {
    let r = pre_def.r#ref().clone();
    with_ref_meta(m, &r, |m| {
        let kind = pre_def.kind();
        if crate::elab::def_view::def_kind_is_theorem(kind)
            || crate::elab::def_view::def_kind_is_example(kind)
        {
            return Ok(pre_def);
        }
        let value = pre_def.value().clone();
        let v = with_decl_name_for_aux_naming_meta(m, pre_def.decl_name().clone(), |m| {
            meta_abstract_nested_proofs(m, value, cache)
        })?;
        Ok(pre_def.with_value(v))
    })
}

/// `compileDecl decl`: code for `decl`, its errors logged unless in a `noncomputable section`
/// (`meta` declarations always).
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Basic.0.Lean.Elab.compileDecl", boxed, red_arg(x0, x1 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn compile_decl(m: &mut TermM<'_>, decl: Declaration) -> Result<()> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let log_errors = !m.ctx().is_noncomputable_section() || {
        let env = m.inner().inner().env().clone();
        crate::data::vocab::declaration::get_top_level_names(decl.clone())
            .iter()
            .any(|n| {
                crate::compiler_ir::compiler::meta_attr::is_marked_meta(env.clone(), n.clone())
            })
    };
    crate::env::core_m_ops::compile_decl(m.inner_mut().inner_mut(), decl, log_errors)?;
    Ok(())
}

/// `addPreDefDocs docCtx preDef`: the docstring, elaborated in the definition's context.
#[lean_obj::lean_export("Lean.Elab.addPreDefDocs", boxed)]
pub fn add_pre_def_docs(m: &mut TermM<'_>, doc_ctx: DocCtx, pre_def: PreDefinition) -> Result<()> {
    use lean_types::lean::elab::decl_modifiers::ModifiersApi as _;
    let Some(doc) = pre_def.modifiers().doc_string_q().get().cloned() else {
        return Ok(());
    };
    let ctx = m
        .inner()
        .ctx()
        .clone()
        .with_lctx(doc_ctx.fst().clone())
        .with_local_instances(doc_ctx.snd().clone());
    crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, |m| {
        crate::doc::doc_string::add::add_doc_string(
            m,
            pre_def.decl_name().clone(),
            pre_def.binders().clone(),
            doc,
        )?;
        Ok(())
    })
}

/// `addPreDefInfo preDef`: the constant's term info at its name (saved with the new environment).
#[lean_obj::lean_export("Lean.Elab.addPreDefInfo", boxed)]
pub fn add_pre_def_info(m: &mut TermM<'_>, pre_def: PreDefinition) -> Result<()> {
    with_save_info_context_t(m, move |m| {
        let c = crate::elab::info_tree::main::mk_const_with_level_params(
            m.inner_mut().inner_mut(),
            pre_def.decl_name(),
        )?;
        crate::elab::term::term_elab_m::add_term_info_prime(
            m,
            pre_def.r#ref().clone(),
            c,
            lean_types::Option::none(),
            lean_types::Option::none(),
            Name::anonymous(),
            true,
            false,
        )?;
        Ok(())
    })
}

/// `reportTheoremDiag d`: with diagnostics on, a theorem whose proof is over
/// `diagnostics.threshold.proofSize` objects reported with its constant occurrences.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Basic.0.Lean.Elab.reportTheoremDiag",
    boxed
)]
pub fn report_theorem_diag(m: &mut TermM<'_>, d: TheoremVal) -> Result<()> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::message::{MessageData, MessageDataApi, TraceData, TraceDataApi};
    if !crate::env::core_m_ops::is_diagnostics_enabled(m.inner_mut().inner_mut())? {
        return Ok(());
    }
    let proof_size = num_objs(d.value().clone()).map_err(|e| io_err(m, e))?;
    let opts = m.inner().inner().options().clone();
    let threshold = |o: &lean_types::lean::data::options::Option<Nat>| {
        use lean_types::lean::data::kv_map::DataValueView;
        use lean_types::lean::data::options::OptionApi as _;
        match crate::data::data::options::generic::options_find(&opts, o.name())
            .get()
            .map(|v| v.view())
        {
            Some(DataValueView::OfNat { v }) => v.clone(),
            _ => o.def_value().clone(),
        }
    };
    if proof_size
        <= threshold(crate::lean_globals::lean::elab::pre_definition::basic::PROOF_SIZE.get())
    {
        return Ok(());
    }
    let trace = |cls: &str, msg: MessageData, children: Vec<MessageData>| {
        MessageData::trace(
            TraceData::mk(
                name_of(&[cls]),
                lean_types::Option::none(),
                0.0,
                0.0,
                true,
                LString::new(""),
            ),
            msg,
            LArray::from_vec(children),
        )
    };
    let size_msg = trace("size", text(&proof_size.to_string()), vec![]);
    let occs = num_apps(
        d.value().clone(),
        &threshold(crate::lean_globals::lean::core_m::THRESHOLD.get()),
    )
    .map_err(|e| io_err(m, e))?;
    let mut children = vec![size_msg];
    for p in occs.iter() {
        let msg = msg_cat(&[
            crate::data::vocab::message_format::of_const_name_port(p.fst().clone(), false),
            text(" ↦ "),
            text(&p.snd().to_string()),
        ]);
        children.push(trace("occs", msg, vec![]));
    }
    let msg = trace(
        "theorem",
        crate::data::vocab::message::message_of_name(d.to_constant_val().name().clone()),
        children,
    );
    crate::elab::log::log_info(m, msg)?;
    Ok(())
}

/// `Format.text s` as a message (`m!"{s}"` of a string literal).
/// An `m!` literal chunk: `stringToMessageData s`.
fn text(s: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn io_err(m: &TermM<'_>, e: lean_types::init::system::io_error::Error) -> Exception {
    crate::elab::port_util::io_err_t(m, e)
}

lean_obj::import! {
    /// `Lean.Expr.numObjs e`.
    fn num_objs(e: Expr) -> core::result::Result<Nat, lean_types::init::system::io_error::Error> = "l_Lean_Expr_numObjs";
    /// `Lean.Expr.numApps e threshold`.
    fn num_apps(e: Expr, threshold: &Nat) -> core::result::Result<LArray<Prod<Name, Nat>>, lean_types::init::system::io_error::Error> = "l_Lean_Expr_numApps";
}

/// `addNonRecAux docCtx preDef compile all ..`: the predefinition as a non-recursive declaration
/// (a definition, theorem, opaque or abbreviation), its attributes, compute kind, code, docs and
/// term info.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Basic.0.Lean.Elab.addNonRecAux",
    boxed
)]
pub fn add_non_rec_aux(
    m: &mut TermM<'_>,
    doc_ctx: DocCtx,
    pre_def: PreDefinition,
    compile: bool,
    all: List<Name>,
    apply_attr_after_compilation: bool,
    cache_proofs: bool,
    cleanup_value: bool,
    is_recursive: bool,
    abstract_proofs: bool,
) -> Result<()> {
    let r = pre_def.r#ref().clone();
    crate::elab::term::term_elab_m::with_ref(m, &r, |m| {
        let pre_def = if abstract_proofs {
            abstract_nested_proofs(m.inner_mut(), pre_def, cache_proofs)?
        } else {
            pre_def
        };
        let pre_def = let_to_have_type(m.inner_mut(), pre_def)?;
        let pre_def = if cleanup_value {
            let_to_have_value(m.inner_mut(), pre_def)?
        } else {
            pre_def
        };
        let safety = if is_unsafe(&pre_def) {
            DefinitionSafety::Unsafe
        } else {
            DefinitionSafety::Safe
        };
        let mk_def_decl = |m: &mut TermM<'_>| {
            let env = m.inner().inner().env().clone();
            let h = crate::env::environment::get_max_height(env, pre_def.value().clone());
            Declaration::defn_decl(DefinitionVal::mk(
                constant_val(&pre_def),
                pre_def.value().clone(),
                ReducibilityHints::regular(h.wrapping_add(1)),
                safety,
                all.clone(),
            ))
        };
        let mk_thm_decl = |m: &mut TermM<'_>| -> Result<Declaration> {
            let d = TheoremVal::mk(constant_val(&pre_def), pre_def.value().clone(), all.clone());
            report_theorem_diag(m, d.clone())?;
            Ok(Declaration::thm_decl(d))
        };
        let decl = match pre_def.kind() {
            DefKind::Theorem => mk_thm_decl(m)?,
            DefKind::Opaque => Declaration::opaque_decl(OpaqueVal::mk(
                constant_val(&pre_def),
                pre_def.value().clone(),
                is_unsafe(&pre_def),
                all.clone(),
            )),
            DefKind::Abbrev => Declaration::defn_decl(DefinitionVal::mk(
                constant_val(&pre_def),
                pre_def.value().clone(),
                ReducibilityHints::r#abbrev(),
                safety,
                all.clone(),
            )),
            DefKind::Def | DefKind::Example => mk_def_decl(m),
            DefKind::Instance => {
                if crate::meta::infer_type::exports::is_prop(
                    m.inner_mut(),
                    pre_def.r#type().clone(),
                )? {
                    mk_thm_decl(m)?
                } else {
                    mk_def_decl(m)
                }
            }
        };
        crate::env::add_decl::add_decl(m.inner_mut().inner_mut(), decl.clone(), false)?;
        if is_recursive {
            crate::meta::completion_name::exports::mark_as_recursive(
                m.inner_mut().inner_mut(),
                pre_def.decl_name().clone(),
            )?;
        }
        let one = LArray::from_vec(vec![pre_def.clone()]);
        apply_attributes_of(m, &one, AttributeApplicationTime::AfterTypeChecking)?;
        {
            use lean_types::lean::elab::decl_modifiers::ModifiersApi as _;
            let n = pre_def.decl_name().clone();
            match pre_def.modifiers().compute_kind() {
                ComputeKind::Meta => {
                    let env = m.inner().inner().env().clone();
                    if !crate::compiler_ir::compiler::meta_attr::is_marked_meta(
                        env.clone(),
                        n.clone(),
                    ) {
                        let env = crate::compiler_ir::compiler::meta_attr::mark_meta(env, n);
                        crate::elab::port_util::meta_modify_env(m.inner_mut(), |_| env);
                    }
                }
                ComputeKind::Noncomputable => {
                    let env = m.inner().inner().env().clone();
                    let local = lean_types::lean::environment::AsyncMode::local();
                    if !crate::compiler_ir::compiler::noncomputable_attr::is_noncomputable(
                        env.clone(),
                        n.clone(),
                        &local,
                    ) {
                        let env =
                            crate::compiler_ir::compiler::noncomputable_attr::add_noncomputable(
                                env, n,
                            );
                        crate::elab::port_util::meta_modify_env(m.inner_mut(), |_| env);
                    }
                }
                ComputeKind::Regular => {}
            }
        }
        if compile && should_gen_code_for(&pre_def) {
            compile_decl(m, decl)?;
        }
        if apply_attr_after_compilation {
            crate::meta::eqns::exports::save_eqn_affecting_options(
                m.inner_mut(),
                pre_def.decl_name().clone(),
            )?;
            crate::env::core_m_ops::core_enable_realizations_for_const(
                m.inner_mut().inner_mut(),
                pre_def.decl_name().clone(),
            )?;
        }
        add_pre_def_docs(m, doc_ctx, pre_def.clone())?;
        if apply_attr_after_compilation {
            apply_attributes_of(m, &one, AttributeApplicationTime::AfterCompilation)?;
        }
        add_pre_def_info(m, pre_def)
    })
}

/// `addAndCompileNonRec docCtx preDef all cleanupValue isRecursive`.
#[lean_obj::lean_export("Lean.Elab.addAndCompileNonRec", boxed)]
pub fn add_and_compile_non_rec(
    m: &mut TermM<'_>,
    doc_ctx: DocCtx,
    pre_def: PreDefinition,
    all: List<Name>,
    cleanup_value: bool,
    is_recursive: bool,
) -> Result<()> {
    add_non_rec_aux(
        m,
        doc_ctx,
        pre_def,
        true,
        all,
        true,
        true,
        cleanup_value,
        is_recursive,
        true,
    )
}

/// `addNonRec docCtx preDef ..`: the predefinition added without code.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.addNonRec", boxed)]
pub fn add_non_rec(
    m: &mut TermM<'_>,
    doc_ctx: DocCtx,
    pre_def: PreDefinition,
    apply_attr_after_compilation: bool,
    all: List<Name>,
    cache_proofs: bool,
    cleanup_value: bool,
    is_recursive: bool,
    abstract_proofs: bool,
) -> Result<()> {
    add_non_rec_aux(
        m,
        doc_ctx,
        pre_def,
        false,
        all,
        apply_attr_after_compilation,
        cache_proofs,
        cleanup_value,
        is_recursive,
        abstract_proofs,
    )
}

/// `addAndCompileUnsafe docCtx preDefs safety`: the predefinitions as one mutual block of opaque
/// definitions (`unsafe` or `partial` implementations), compiled.
#[lean_obj::lean_export("Lean.Elab.addAndCompileUnsafe", boxed, repr(x2 = u8))]
pub fn add_and_compile_unsafe(
    m: &mut TermM<'_>,
    doc_ctx: DocCtx,
    pre_defs: LArray<PreDefinition>,
    safety: DefinitionSafety,
) -> Result<()> {
    let mut v = Vec::with_capacity(pre_defs.len());
    for d in pre_defs.iter() {
        v.push(erase_rec_app_syntax(m.inner_mut().inner_mut(), d.clone())?);
    }
    let pre_defs = LArray::from_vec(v);
    let first = get_pre_def(&pre_defs, 0);
    crate::elab::term::term_elab_m::with_ref(m, first.r#ref(), |m| {
        let all = List::from_vec(pre_defs.iter().map(|p| p.decl_name().clone()).collect());
        let vals: Vec<DefinitionVal> = pre_defs
            .iter()
            .map(|p| {
                DefinitionVal::mk(
                    constant_val(p),
                    p.value().clone(),
                    ReducibilityHints::opaque(),
                    safety,
                    all.clone(),
                )
            })
            .collect();
        let decl = Declaration::mutual_defn_decl(List::from_vec(vals));
        crate::env::add_decl::add_decl(m.inner_mut().inner_mut(), decl.clone(), false)?;
        apply_attributes_of(m, &pre_defs, AttributeApplicationTime::AfterTypeChecking)?;
        compile_decl(m, decl)?;
        for p in pre_defs.iter() {
            add_pre_def_docs(m, doc_ctx.clone(), p.clone())?;
        }
        apply_attributes_of(m, &pre_defs, AttributeApplicationTime::AfterCompilation)?;
        for p in pre_defs.iter() {
            add_pre_def_info(m, p.clone())?;
        }
        Ok(())
    })
}

/// `preDefs[i]!`.
pub(crate) fn get_pre_def(pre_defs: &LArray<PreDefinition>, i: usize) -> PreDefinition {
    match pre_defs.get(i) {
        Some(p) => p.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(
                crate::lean_globals::lean::elab::pre_definition::basic::DEFAULT
                    .get()
                    .clone(),
            ),
            LString::new("Error: index out of bounds"),
        ),
    }
}

/// `addAndCompilePartialRec docCtx preDefs`: the `partial` functions' `_unsafe_rec`
/// implementations (recursive calls redirected to them), compiled, without info trees.
#[lean_obj::lean_export("Lean.Elab.addAndCompilePartialRec", boxed)]
pub fn add_and_compile_partial_rec(
    m: &mut TermM<'_>,
    doc_ctx: DocCtx,
    pre_defs: LArray<PreDefinition>,
) -> Result<()> {
    if !pre_defs.iter().all(should_gen_code_for) {
        return Ok(());
    }
    let names: Vec<Name> = pre_defs.iter().map(|p| p.decl_name().clone()).collect();
    let names_sh = lean_obj::Shared::new(LArray::from_vec(names));
    let (replace_fn, _scope_replace_fn) = crate::elab::scoped::scoped_fn(1, move |args| {
        let e = Expr::cast_ref(&args[0]);
        let r = match e.view() {
            ExprView::Const { decl_name, us } => {
                if names_sh.get().iter().any(|n| name_beq(n, decl_name)) {
                    lean_types::Option::some(Expr::r#const(
                        mk_unsafe_rec_name(decl_name.clone()),
                        us.clone(),
                    ))
                } else {
                    lean_types::Option::none()
                }
            }
            _ => lean_types::Option::none(),
        };
        r.into_obj()
    });
    let default_mods =
        crate::lean_globals::lean::elab::decl_modifiers::INST_INHABITED_MODIFIERS_DEFAULT
            .get()
            .clone();
    let defs: Vec<PreDefinition> = pre_defs
        .iter()
        .map(|p| {
            let value =
                crate::data::util::replace_expr::expr_replace(replace_fn.as_obj(), p.value());
            p.clone()
                .with_decl_name(mk_unsafe_rec_name(p.decl_name().clone()))
                .with_value(value)
                .with_modifiers(default_mods.clone())
        })
        .collect();
    crate::elab::info_tree::main::with_enable_info_tree(m, false, |m| {
        add_and_compile_unsafe(
            m,
            doc_ctx,
            LArray::from_vec(defs),
            DefinitionSafety::Partial,
        )
    })
}

/// `Compiler.mkUnsafeRecName declName`.
fn mk_unsafe_rec_name(n: Name) -> Name {
    Name::str(n, LString::new("_unsafe_rec"))
}

/// `checkCodomainsLevel preDefs`: the mutual functions' result types live in one universe.
#[lean_obj::lean_export("Lean.Elab.checkCodomainsLevel", boxed)]
pub fn check_codomains_level(m: &mut MetaM<'_>, pre_defs: LArray<PreDefinition>) -> Result<()> {
    if pre_defs.len() == 1 {
        return Ok(());
    }
    let mut arities = Vec::with_capacity(pre_defs.len());
    for p in pre_defs.iter() {
        // `lambdaTelescope preDef.value fun xs _ => return xs.size` (its free variables take fresh ids)
        arities.push(
            crate::elab::port_util::lambda_telescope_ctx(m, p.value().clone(), false)?
                .1
                .len(),
        );
    }
    let first = get_pre_def(&pre_defs, 0);
    let arity0 = arities.first().copied().unwrap_or(0);
    forall_bounded_telescope_meta(m, first.r#type().clone(), Some(arity0), |m, _, type0| {
        let u0 = crate::meta::infer_type::exports::get_level(m, type0.clone())?;
        for i in 1..pre_defs.len() {
            let pi = get_pre_def(&pre_defs, i);
            let ai = arities.get(i).copied().unwrap_or(0);
            let (u0, type0, first) = (u0.clone(), type0.clone(), first.clone());
            forall_bounded_telescope_meta(
                m,
                pi.r#type().clone(),
                Some(ai),
                move |m, _, type_i| {
                    let ui = crate::meta::infer_type::exports::get_level(m, type_i.clone())?;
                    if crate::meta::meta_basic::exports::is_level_def_eq(m, u0, ui)? {
                        return Ok(());
                    }
                    with_pp_sanitize_names_off(m, |m| {
                        let t0 =
                            crate::meta::infer_type::exports::infer_type_imp(m, type0.clone())?;
                        let ti =
                            crate::meta::infer_type::exports::infer_type_imp(m, type_i.clone())?;
                        let msg = msg_cat(&[
                            text(
                                "invalid mutual definition, result types must be in the same universe ",
                            ),
                            text("level, resulting type "),
                            msg_cat(&[
                                text("for `"),
                                crate::data::vocab::message::message_of_name(
                                    first.decl_name().clone(),
                                ),
                                text("` is"),
                                crate::data::vocab::message_format::indent_expr_port(type0.clone()),
                                text(" : "),
                                crate::data::vocab::message_format::of_expr_port(t0),
                                text("\n"),
                            ]),
                            msg_cat(&[
                                text("and for `"),
                                crate::data::vocab::message::message_of_name(
                                    pi.decl_name().clone(),
                                ),
                                text("` is"),
                                crate::data::vocab::message_format::indent_expr_port(type_i),
                                text(" : "),
                                crate::data::vocab::message_format::of_expr_port(ti),
                            ]),
                        ]);
                        throw_error_meta(m, msg)
                    })
                },
            )?;
        }
        Ok(())
    })
}

lean_obj::import! {
    /// `Lean.Meta.abstractNestedProofs e cache`.
    fn meta_abstract_nested_proofs(m: &mut MetaM<'_>, e: Expr, cache: bool) -> Result<Expr> = "l_Lean_Meta_abstractNestedProofs"(e, cache, m..4);
}

/// `withSaveInfoContext x` in `TermElabM`.
fn with_save_info_context_t(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> Result<()> + 'static,
) -> Result<()> {
    let x = std::cell::RefCell::new(Some(x));
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            let x = x
                .borrow_mut()
                .take()
                .expect("withSaveInfoContext runs its action once");
            x(m).map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
        });
    crate::elab::log::term_with_save_info_context(m, k.into_obj())?;
    Ok(())
}

/// The messages composed (`m!"{a}{b}.."`).
fn msg_cat(
    parts: &[lean_types::lean::message::MessageData],
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let mut it = parts.iter().cloned();
    let first = it.next().unwrap_or_else(|| text(""));
    it.fold(first, MessageData::compose)
}

/// `throwError msg` in `MetaM`.
fn throw_error_meta<T>(
    m: &mut MetaM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Result<T> {
    use lean_types::lean::exception::ExceptionApi;
    let r = m.inner().ref_();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `forallBoundedTelescope type maxFVars? k` in `MetaM`.
fn forall_bounded_telescope_meta<T>(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_fvars: Option<usize>,
    k: impl FnOnce(&mut MetaM<'_>, LArray<Expr>, Expr) -> Result<T>,
) -> Result<T> {
    let (ctx, xs, body) =
        crate::elab::port_util::forall_bounded_telescope_ctx(m, ty, max_fvars, false, false)?;
    m.with_ctx(&ctx, |m| k(m, xs, body))
}

/// `withOptions (pp.sanitizeNames.set · false) x` in `MetaM`.
fn with_pp_sanitize_names_off<T>(m: &mut MetaM<'_>, x: impl FnOnce(&mut MetaM<'_>) -> T) -> T {
    let f = |o: lean_types::lean::data::options::Options| {
        crate::data::data::options::set_bool(o, name_of(&["pp", "sanitizeNames"]), false)
    };
    let ctx = m
        .inner_mut()
        .with_options_unrestricted(f, |core| core.ctx().clone());
    m.with_inner(|core| core.rebind(&ctx), x)
}

/// `profileitM Exception category opts x decl` in `TermElabM`.
pub(crate) fn profileit_t<T: Value>(
    m: &mut TermM<'_>,
    category: &str,
    decl: Name,
    x: impl Fn(&mut TermM<'_>) -> Result<T> + 'static,
) -> Result<T> {
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let (action, _scope_action) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            x(m).map(|v| lean_types::Option::some(v).into_obj())
                .map_err(|e| e.into_obj())
        });
    let n = <TermM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let (bind, _scope_bind) = crate::elab::scoped::scoped_fn(n + 1, move |mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(action.apply(args)))
    });
    let eio = bind
        .call(m, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r: Result<lean_types::Option<T>> = ::lean_obj::retype_result(
        crate::data::util::profile::profileit_io_unsafe(&LString::new(category), &opts, eio, decl),
    );
    r.map(|o| o.get().cloned().expect("the action's value"))
}

/// `profileitM Exception category opts x decl` in `CoreM`.
fn profileit_c<T: Value>(
    m: &mut CoreM<'_>,
    category: &str,
    decl: Name,
    x: impl Fn(&mut CoreM<'_>) -> Result<T> + 'static,
) -> Result<T> {
    let opts = crate::env::core_m_ops::checked_options(m.ctx());
    let (action, _scope_action) =
        crate::elab::scoped::scoped_monadic_fn::<CoreFamily>(0, move |m, _| {
            x(m).map(|v| lean_types::Option::some(v).into_obj())
                .map_err(|e| e.into_obj())
        });
    let n = <CoreM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let (bind, _scope_bind) = crate::elab::scoped::scoped_fn(n + 1, move |mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(action.apply(args)))
    });
    let eio = bind
        .call(m, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r: Result<lean_types::Option<T>> = ::lean_obj::retype_result(
        crate::data::util::profile::profileit_io_unsafe(&LString::new(category), &opts, eio, decl),
    );
    r.map(|o| o.get().cloned().expect("the action's value"))
}

/// `fixLevelParams preDefs scopeLevelNames allUserLevelNames`: the level parameters the
/// predefinitions use, set on each, and the recursive references instantiated with them.
#[lean_obj::lean_export("Lean.Elab.fixLevelParams", boxed)]
pub fn fix_level_params(
    m: &mut TermM<'_>,
    pre_defs: LArray<PreDefinition>,
    scope_level_names: List<Name>,
    all_user_level_names: List<Name>,
) -> Result<LArray<PreDefinition>> {
    profileit_t(
        m,
        "fix level params",
        name_of(&["Lean", "Elab", "fixLevelParams"]),
        move |m| {
            let (pre_defs, scope, all) = (
                pre_defs.clone(),
                scope_level_names.clone(),
                all_user_level_names.clone(),
            );
            crate::core::rt::trace::with_trace_node(
                m,
                &name_of(&["Elab", "def", "fixLevelParams"]),
                crate::core::rt::trace::default_trace_result,
                |_, _| Ok(text("fix level params")),
                move |m| {
                    let level_params = get_level_params_pre_decls(m, &pre_defs, &scope, all)?;
                    let us: List<lean_types::lean::level::Level> = List::from_vec(
                        level_params
                            .iter()
                            .map(|n| lean_types::lean::level::Level::param(n.clone()))
                            .collect(),
                    );
                    let names: Vec<Name> = pre_defs.iter().map(|p| p.decl_name().clone()).collect();
                    let names = lean_obj::Shared::new(LArray::from_vec(names));
                    let us_sh = lean_obj::Shared::new(us);
                    let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, move |args| {
                        let e = Expr::cast_ref(&args[0]);
                        let r = match e.view() {
                            ExprView::Const { decl_name, .. }
                                if names.get().iter().any(|n| name_beq(n, decl_name)) =>
                            {
                                lean_types::Option::some(Expr::r#const(
                                    decl_name.clone(),
                                    us_sh.get().clone(),
                                ))
                            }
                            _ => lean_types::Option::none(),
                        };
                        r.into_obj()
                    });
                    let out: Vec<PreDefinition> = pre_defs
                        .iter()
                        .map(|p| {
                            let ty = crate::data::util::replace_expr::expr_replace(
                                f.as_obj(),
                                p.r#type(),
                            );
                            let v = crate::data::util::replace_expr::expr_replace(
                                f.as_obj(),
                                p.value(),
                            );
                            p.clone()
                                .with_type(ty)
                                .with_value(v)
                                .with_level_params(level_params.clone())
                        })
                        .collect();
                    Ok(LArray::from_vec(out))
                },
                true,
                "",
            )
        },
    )
}

/// `shareCommonPreDefs preDefs`: the types and values maximally shared, together.
#[lean_obj::lean_export("Lean.Elab.shareCommonPreDefs", boxed)]
pub fn share_common_pre_defs(
    m: &mut CoreM<'_>,
    pre_defs: LArray<PreDefinition>,
) -> Result<LArray<PreDefinition>> {
    profileit_c(
        m,
        "share common exprs",
        name_of(&["Lean", "Elab", "shareCommonPreDefs"]),
        move |m| {
            let pre_defs = pre_defs.clone();
            crate::core::rt::trace::with_trace_node(
                m,
                &name_of(&["Elab", "def", "maxSharing"]),
                crate::core::rt::trace::default_trace_result,
                |_, _| Ok(text("share common exprs")),
                move |_m| {
                    let mut es: Vec<Expr> = Vec::with_capacity(2 * pre_defs.len());
                    for p in pre_defs.iter() {
                        es.push(p.r#type().clone());
                        es.push(p.value().clone());
                    }
                    let es = share_common_prime(&LArray::from_vec(es));
                    let default_expr = || {
                        crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                            .get()
                            .default()
                            .clone()
                    };
                    let mut out = Vec::with_capacity(pre_defs.len());
                    for (i, p) in pre_defs.iter().enumerate() {
                        let ty = es.get(2 * i).cloned().unwrap_or_else(default_expr);
                        let v = es.get(2 * i + 1).cloned().unwrap_or_else(default_expr);
                        out.push(p.clone().with_type(ty).with_value(v));
                    }
                    Ok(LArray::from_vec(out))
                },
                true,
                "",
            )
        },
    )
}

lean_obj::import! {
    /// `ShareCommon.shareCommon' es`.
    fn share_common_prime(es: &LArray<Expr>) -> LArray<Expr> = "lean_sharecommon_quick";
}
