//! Port of `Lean.Compiler.LCNF.Passes` (`src/Lean/Compiler/LCNF/Passes.lean`): the `init`,
//! `trace` and save passes, Lean's builtin pass manager, and the pass manager the `cpass`
//! installers build (`runImportedDecls`, `getPassManager`, `addPass`). The extension and the
//! attribute's registration are startup code (`builtin_initialize`), not ported here.

use crate::compiler::lcnf::pass_manager::run_from_decl;
use crate::core::rt::core_m::CoreOps;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::prelude::NameApi as _;
use lean_types::lean::compiler::lcnf::basic::{Decl, Purity};
use lean_types::lean::compiler::lcnf::compiler_m::Phase;
use lean_types::lean::compiler::lcnf::pass_manager::{Pass, PassApi, PassManager, PassManagerApi};
use lean_types::lean::compiler::lcnf::simp::config::{Config, ConfigApi};
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{CompilerM, CoreM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

lean_obj::global! {
    pub static PULL_INSTANCES: Obj = "l_Lean_Compiler_LCNF_pullInstances";
    pub static PULL_FUN_DECLS: Obj = "l_Lean_Compiler_LCNF_pullFunDecls";
    pub static EAGER_LAMBDA_LIFTING: Obj = "l_Lean_Compiler_LCNF_eagerLambdaLifting";
    pub static CHECK_TEMPLATE_VISIBILITY: Obj = "l_Lean_Compiler_LCNF_checkTemplateVisibility";
    pub static SPECIALIZE: Obj = "l_Lean_Compiler_LCNF_specialize";
    pub static TO_MONO: Obj = "l_Lean_Compiler_LCNF_toMono";
    pub static STRUCT_PROJ_CASES: Obj = "l_Lean_Compiler_LCNF_structProjCases";
    pub static REDUCE_ARITY: Obj = "l_Lean_Compiler_LCNF_reduceArity";
    pub static COMMON_JOIN_POINT_ARGS: Obj = "l_Lean_Compiler_LCNF_commonJoinPointArgs";
    pub static LAMBDA_LIFTING: Obj = "l_Lean_Compiler_LCNF_lambdaLifting";
    pub static ELIM_DEAD_BRANCHES: Obj = "l_Lean_Compiler_LCNF_elimDeadBranches";
    pub static EXTRACT_CLOSED: Obj = "l_Lean_Compiler_LCNF_extractClosed";
    pub static TO_IMPURE: Obj = "l_Lean_Compiler_LCNF_toImpure";
    pub static INSERT_RESET_REUSE: Obj = "l_Lean_Compiler_LCNF_insertResetReuse";
    pub static SIMP_CASE: Obj = "l_Lean_Compiler_LCNF_simpCase";
    pub static INFER_BORROW: Obj = "l_Lean_Compiler_LCNF_inferBorrow";
    pub static EXPLICIT_BOXING: Obj = "l_Lean_Compiler_LCNF_explicitBoxing";
    pub static EXPLICIT_RC: Obj = "l_Lean_Compiler_LCNF_explicitRc";
    pub static EXPAND_RESET_REUSE: Obj = "l_Lean_Compiler_LCNF_expandResetReuse";
    pub static COALESCE_RC: Obj = "l_Lean_Compiler_LCNF_coalesceRC";
    pub static DETECT_SIMPLE_GROUND: Obj = "l_Lean_Compiler_LCNF_detectSimpleGround";
    pub static TOPOSORT_PASS: Obj = "l_Lean_Compiler_LCNF_toposortPass";
    /// `passManagerExt` (registered by this module's startup code).
    pub static PASS_MANAGER_EXT: Obj = "l_Lean_Compiler_LCNF_passManagerExt";
    /// `instInhabitedPassManager`'s default.
    pub static PASS_MANAGER_DEFAULT: Obj = "l_Lean_Compiler_LCNF_instInhabitedPassManager_default";
}

lean_obj::import! {
    /// `cse (phase) (shouldElimFunDecls) (occurrence)`.
    fn cse_pass(phase: u8, should_elim_fun_decls: u8, occurrence: Obj) -> Obj = "l_Lean_Compiler_LCNF_cse";
    /// `simp (config) (occurrence) (phase)`.
    fn simp_pass(config: Obj, occurrence: Obj, phase: u8) -> Obj = "l_Lean_Compiler_LCNF_simp";
    /// `floatLetIn (phase) (occurrence)`.
    fn float_let_in_pass(phase: u8, occurrence: Obj) -> Obj = "l_Lean_Compiler_LCNF_floatLetIn";
    /// `findJoinPoints (occurrence)`.
    fn find_join_points_pass(occurrence: Obj) -> Obj = "l_Lean_Compiler_LCNF_findJoinPoints";
    /// `reduceJpArity (phase)`.
    fn reduce_jp_arity_pass(phase: u8) -> Obj = "l_Lean_Compiler_LCNF_reduceJpArity";
    /// `inferVisibility (phase)`.
    fn infer_visibility_pass(phase: u8) -> Obj = "l_Lean_Compiler_LCNF_inferVisibility";
    /// `extendJoinPointContext (occurrence) (phase)`.
    fn extend_join_point_context_pass(occurrence: Obj, phase: u8) -> Obj = "l_Lean_Compiler_LCNF_extendJoinPointContext___redArg";
    /// `pushProj (occurrence)`.
    fn push_proj_pass(occurrence: Obj) -> Obj = "l_Lean_Compiler_LCNF_pushProj";
    /// `elimDeadVars (phase) (occurrence)`.
    fn elim_dead_vars_pass(phase: u8, occurrence: Obj) -> Obj = "l_Lean_Compiler_LCNF_elimDeadVars";
    /// `Pass.init`'s `run` (its lambda; its first argument is unused).
    pap fn init_run_pap(x: Obj) -> Closure = "l_Lean_Compiler_LCNF_Pass_init___lam__0___boxed" / 7;
    /// `Pass.trace`'s `run` (`pure`, its lambda).
    pap fn trace_run_pap() -> Closure = "l_Lean_Compiler_LCNF_Pass_trace___lam__0___boxed" / 6;
    /// `Pass.saveBase`'s `run` (its lambda).
    pap fn save_base_run_pap() -> Closure = "l_Lean_Compiler_LCNF_Pass_saveBase___lam__0___boxed" / 6;
    /// `Pass.saveMono`'s `run` (its lambda).
    pap fn save_mono_run_pap() -> Closure = "l_Lean_Compiler_LCNF_Pass_saveMono___lam__0___boxed" / 6;
    /// `Pass.saveImpure`'s `run` (its lambda).
    pap fn save_impure_run_pap() -> Closure = "l_Lean_Compiler_LCNF_Pass_saveImpure___lam__0___boxed" / 6;
}

const BASE: u8 = Phase::Base as u8;
const MONO: u8 = Phase::Mono as u8;
const IMPURE: u8 = Phase::Impure as u8;

fn name1(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

fn nat(n: u64) -> Obj {
    Nat::from_u64(n).into_obj()
}

/// A pass whose phase and output phase are `phase`, run by `run`.
fn pass(name: &str, phase: Phase, should_always_run_check: bool, run: Obj) -> Pass {
    Pass::mk(
        Nat::from_u64(0),
        phase,
        phase,
        should_always_run_check,
        name1(name),
        run,
    )
}

/// `Pass.init`: saves each declaration as a base-phase declaration (`Decl.saveBase`) and keeps it.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Pass.init", module = "Lean.Compiler.LCNF.Passes")]
pub fn pass_init() -> Pass {
    pass(
        "init",
        Phase::Base,
        true,
        init_run_pap(Obj::boxed(0)).into_obj(),
    )
}

/// `Pass.init`'s `run decls`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Pass.init._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn pass_init_run(m: &mut CompilerM<'_>, _x: &Obj, decls: Obj) -> Res<Obj> {
    let decls = LArray::<Decl>::from_obj(decls);
    for d in decls.iter() {
        crate::compiler::lcnf::phase_ext::decl_save_base(m.inner_mut(), d.clone())?;
    }
    Ok(decls.into_obj())
}

/// `Pass.trace phase`: a pass doing nothing, after which `trace.Compiler` shows the declarations.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Pass.trace", boxed, repr(x0 = u8))]
pub fn pass_trace(phase: Phase) -> Pass {
    pass("trace", phase, false, trace_run_pap().into_obj())
}

/// `Pass.trace`'s `run` (`pure`).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Pass.trace._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn pass_trace_run(_m: &mut CompilerM<'_>, decls: Obj) -> Res<Obj> {
    Ok(decls)
}

/// `Pass.saveBase`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Pass.saveBase",
    module = "Lean.Compiler.LCNF.Passes"
)]
pub fn pass_save_base() -> Pass {
    pass(
        "saveBase",
        Phase::Base,
        true,
        save_base_run_pap().into_obj(),
    )
}

/// `Pass.saveMono`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Pass.saveMono",
    module = "Lean.Compiler.LCNF.Passes"
)]
pub fn pass_save_mono() -> Pass {
    pass(
        "saveMono",
        Phase::Mono,
        true,
        save_mono_run_pap().into_obj(),
    )
}

/// `Pass.saveImpure`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Pass.saveImpure",
    module = "Lean.Compiler.LCNF.Passes"
)]
pub fn pass_save_impure() -> Pass {
    pass(
        "saveImpure",
        Phase::Impure,
        true,
        save_impure_run_pap().into_obj(),
    )
}

/// The save passes' `run decls`: each declaration's normalized copy (`normalizeFVarIds`) saved.
/// The base and mono passes keep the declarations; the impure pass records each as final
/// (`recordFinalImpureDecl`) and returns the normalized ones (its `decl` is rebound).
fn save_all(
    m: &mut CompilerM<'_>,
    pu: Purity,
    decls: LArray<Decl>,
    save: fn(&mut CoreM<'_>, Decl) -> crate::core::rt::core_m::CoreResult<Obj>,
    impure: bool,
) -> Res<LArray<Decl>> {
    let mut out = Vec::with_capacity(decls.len());
    for d in decls.iter() {
        let n =
            crate::compiler::lcnf::internalize::normalize_fvar_ids(m.inner_mut(), pu, d.clone())?;
        save(m.inner_mut(), n.clone())?;
        if impure {
            let name = n.to_signature().name().clone();
            m.inner_mut().modify_env(|env| {
                crate::compiler::lcnf::phase_ext::record_final_impure_decl(env, name)
            });
            out.push(n);
        } else {
            out.push(d.clone());
        }
    }
    Ok(LArray::from_vec(out))
}

/// `Pass.saveBase`'s `run`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Pass.saveBase._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn pass_save_base_run(m: &mut CompilerM<'_>, decls: Obj) -> Res<Obj> {
    save_all(
        m,
        Purity::Pure,
        LArray::from_obj(decls),
        crate::compiler::lcnf::phase_ext::decl_save_base,
        false,
    )
    .map(Value::into_obj)
}

/// `Pass.saveMono`'s `run`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Pass.saveMono._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn pass_save_mono_run(m: &mut CompilerM<'_>, decls: Obj) -> Res<Obj> {
    save_all(
        m,
        Purity::Pure,
        LArray::from_obj(decls),
        crate::compiler::lcnf::phase_ext::decl_save_mono,
        false,
    )
    .map(Value::into_obj)
}

/// `Pass.saveImpure`'s `run`: also records each declaration as final (`recordFinalImpureDecl`).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Pass.saveImpure._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn pass_save_impure_run(m: &mut CompilerM<'_>, decls: Obj) -> Res<Obj> {
    save_all(
        m,
        Purity::Impure,
        LArray::from_obj(decls),
        crate::compiler::lcnf::phase_ext::decl_save_impure,
        true,
    )
    .map(Value::into_obj)
}

fn passes(v: Vec<Obj>) -> LArray<Pass> {
    LArray::from_vec(v.into_iter().map(Pass::from_obj).collect())
}

/// `builtinPassManager`: the base, mono, mono-without-lambda and impure passes, in Lean's order.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.builtinPassManager",
    module = "Lean.Compiler.LCNF.Passes"
)]
pub fn builtin_pass_manager() -> PassManager {
    macro_rules! g {
        ($s:ident) => {
            $s.get().clone()
        };
    }
    let cfg = Config::mk(false, false, false, true).into_obj();
    let cfg_impl = Config::mk(true, true, true, true).into_obj();
    let base = passes(vec![
        pass_init().into_obj(),
        g!(PULL_INSTANCES),
        cse_pass(BASE, 0, nat(0)),
        simp_pass(cfg.clone(), nat(0), BASE),
        float_let_in_pass(BASE, nat(0)),
        find_join_points_pass(nat(0)),
        g!(PULL_FUN_DECLS),
        reduce_jp_arity_pass(BASE),
        simp_pass(cfg_impl, nat(1), BASE),
        g!(EAGER_LAMBDA_LIFTING),
        g!(CHECK_TEMPLATE_VISIBILITY),
        g!(SPECIALIZE),
        find_join_points_pass(nat(1)),
        simp_pass(cfg.clone(), nat(2), BASE),
        cse_pass(BASE, 0, nat(1)),
        pass_save_base().into_obj(),
        infer_visibility_pass(BASE),
        g!(TO_MONO),
    ]);
    let mono = passes(vec![
        simp_pass(cfg.clone(), nat(3), MONO),
        reduce_jp_arity_pass(MONO),
        g!(STRUCT_PROJ_CASES),
        extend_join_point_context_pass(nat(0), MONO),
        float_let_in_pass(MONO, nat(1)),
        g!(REDUCE_ARITY),
        g!(COMMON_JOIN_POINT_ARGS),
        simp_pass(cfg.clone(), nat(4), MONO),
        float_let_in_pass(MONO, nat(2)),
        g!(LAMBDA_LIFTING),
    ]);
    let mono_no_lambda = passes(vec![
        extend_join_point_context_pass(nat(1), MONO),
        simp_pass(cfg, nat(5), MONO),
        g!(ELIM_DEAD_BRANCHES),
        cse_pass(MONO, 0, nat(2)),
        pass_save_mono().into_obj(),
        infer_visibility_pass(MONO),
        g!(EXTRACT_CLOSED),
        g!(TO_IMPURE),
    ]);
    let impure = passes(vec![
        push_proj_pass(nat(0)),
        g!(INSERT_RESET_REUSE),
        elim_dead_vars_pass(IMPURE, nat(0)),
        g!(SIMP_CASE),
        g!(INFER_BORROW),
        g!(EXPLICIT_BOXING),
        g!(EXPLICIT_RC),
        g!(EXPAND_RESET_REUSE),
        g!(COALESCE_RC),
        push_proj_pass(nat(1)),
        g!(DETECT_SIMPLE_GROUND),
        infer_visibility_pass(IMPURE),
        g!(TOPOSORT_PASS),
        pass_save_impure().into_obj(),
    ]);
    PassManager::mk(base, mono, mono_no_lambda, impure)
}

/// `runImportedDecls importedDeclNames`: the builtin pass manager with every imported installer
/// run on it, module by module.
#[lean_obj::lean_export("Lean.Compiler.LCNF.runImportedDecls", boxed)]
pub fn run_imported_decls(m: &mut CoreM<'_>, imported: &LArray<LArray<Name>>) -> Res<PassManager> {
    let mut pm = PassManager::from_obj(BUILTIN_PASS_MANAGER_VALUE.get().clone());
    for names in imported.iter() {
        for n in names.iter() {
            pm = run_from_decl(m, pm, n.clone())?;
        }
    }
    Ok(pm)
}

lean_obj::global! {
    /// `builtinPassManager` (this module's constant).
    pub static BUILTIN_PASS_MANAGER_VALUE: Obj = "l_Lean_Compiler_LCNF_builtinPassManager";
}

/// Whether `pass` is one of `builtinPassManager`'s own passes (the same object): this crate's code,
/// which reads the local context through `lctx_store`. Once an installer has run
/// ([`installers_applied`]), any other pass may be compiled or interpreted Lean, run under
/// `lctx_store::suspend` (spec 023 FR73).
pub fn is_builtin_pass(pass: &lean_types::lean::compiler::lcnf::pass_manager::Pass) -> bool {
    use lean_types::lean::compiler::lcnf::pass_manager::PassManagerApi as _;
    static BUILTIN: std::sync::OnceLock<rustc_hash::FxHashSet<usize>> = std::sync::OnceLock::new();
    BUILTIN
        .get_or_init(|| {
            let pm = PassManager::from_obj(BUILTIN_PASS_MANAGER_VALUE.get().clone());
            [
                pm.base_passes(),
                pm.mono_passes(),
                pm.mono_passes_no_lambda(),
                pm.impure_passes(),
            ]
            .into_iter()
            .flat_map(|ps| ps.iter().map(|p| p.obj().addr()).collect::<Vec<_>>())
            .collect()
        })
        .contains(&pass.obj().addr())
}

/// `passManagerExt` as its type.
fn ext() -> lean_types::lean::environment::PersistentEnvExtension<Name, Obj, Obj> {
    lean_types::lean::environment::PersistentEnvExtension::<Name, Obj, Obj>::from_obj(
        PASS_MANAGER_EXT.get().clone(),
    )
}

/// `passManagerExt`'s state: this module's installers and the pass manager.
fn pass_manager_state(m: &CoreM<'_>) -> Obj {
    let ext = ext();
    let inst = lean_types::Prod::new(Obj::boxed(0), PASS_MANAGER_DEFAULT.get().clone());
    let async_mode = ext.to_env_extension().async_mode().clone();
    crate::env::typed::persistent_ext_get_state(
        lean_types::init::prelude::Inhabited::from_obj(inst.into_obj()),
        &ext,
        m.env(),
        &async_mode,
        Name::anonymous(),
        false,
    )
}

/// `getPassManager`: the pass manager in `passManagerExt`'s state.
#[lean_obj::lean_export("Lean.Compiler.LCNF.getPassManager", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_pass_manager(m: &mut CoreM<'_>) -> Res<PassManager> {
    let s = pass_manager_state(m);
    Ok(PassManager::from_obj(
        s.ctor().expect("a pair").field(1).clone(),
    ))
}

/// Whether an installer has run on the environment's pass manager: one this module added (the
/// names in `passManagerExt`'s state) or one an imported module did (its entries). Without one,
/// every pass is `builtinPassManager`'s, this crate's code (an image's copy of it, whose objects are
/// not the builtin ones, included): spec 023 FR73.
pub fn installers_applied(m: &CoreM<'_>) -> bool {
    let s = pass_manager_state(m);
    if s.ctor().expect("a pair").field(0).unbox() != Some(0) {
        return true;
    }
    let ext = ext();
    let Some(idx) = ext
        .to_env_extension()
        .idx()
        .to_u64()
        .and_then(|i| usize::try_from(i).ok())
    else {
        return false;
    };
    let Some(st) = m.env().base().private().extensions().get(idx).cloned() else {
        return false;
    };
    let st = crate::env::lazy_import::force(idx, st);
    lean_types::lean::environment::PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&st)
        .imported_entries()
        .iter()
        .any(|es| !es.is_empty())
}

/// `addPass declName`: the pass installer `declName` run on the current pass manager, the result
/// recorded in `passManagerExt`; an error when `declName` is not a `PassInstaller`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.addPass", boxed)]
pub fn add_pass(m: &mut CoreM<'_>, decl_name: Name) -> Res<()> {
    let info = get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let installer = Name::str(
        Name::str(
            Name::str(
                Name::str(Name::anonymous(), LString::new("Lean")),
                LString::new("Compiler"),
            ),
            LString::new("LCNF"),
        ),
        LString::new("PassInstaller"),
    );
    let is_installer = matches!(ty.view(), ExprView::Const { decl_name: n, .. } if n == &installer);
    if !is_installer {
        let expected = Expr::r#const(installer, lean_types::List::from_vec(Vec::new()));
        throw_attr_decl_not_of_expected_type(m, name1("cpass"), decl_name, ty, expected)?;
        return Ok(());
    }
    let current = get_pass_manager(m)?;
    let pm = run_from_decl(m, current, decl_name.clone())?;
    let ext = ext();
    let async_mode = ext.to_env_extension().async_mode().clone();
    let entry = lean_types::Prod::new(decl_name, pm);
    m.modify_env(|env| {
        crate::env::environment::add_entry(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext)),
            env,
            entry.into_obj(),
            &async_mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        )
    });
    Ok(())
}

// ----- Lean/MonadEnv.lean and Lean/Exception.lean at `CoreM` (the compiled specializations'
// bodies, so the ports reach none of them).

/// `getConstInfo c` in `CoreM`: the environment's declaration, or `throwUnknownConstant c`.
fn get_const_info(m: &mut CoreM<'_>, c: Name) -> Result<ConstantInfo, Exception> {
    let env = m.env().clone();
    match crate::env::environment::find_q(env, c.clone(), false)
        .get()
        .cloned()
    {
        Some(info) => Ok(info),
        None => throw_unknown_constant(m, &c),
    }
}

/// `throwError msg` in `CoreM`: an error at the current reference, the message in its context.
fn throw_error_core<T>(
    m: &mut CoreM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Result<T, Exception> {
    use crate::core::rt::trace::TraceM;
    use lean_types::lean::core_m::ContextApi as _;
    let r = m.trace_core().ctx().r#ref().clone();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `mkUnknownIdentifierMessageCore msg declHint`: a note when `declHint` exists but is not
/// accessible here (private, or imported privately).
fn mk_unknown_identifier_message_core(
    m: &mut CoreM<'_>,
    msg: lean_types::lean::message::MessageData,
    decl_hint: &Name,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    use lean_types::lean::message::MessageData;
    let env = m.env().clone();
    if matches!(
        decl_hint.view(),
        lean_types::init::prelude::NameView::Anonymous
    ) || !env.is_exporting()
    {
        return msg;
    }
    let private_env = crate::env::environment::set_exporting(env.clone(), false);
    if !crate::env::environment::contains(private_env.clone(), decl_hint.clone(), true) {
        return msg;
    }
    let c = MessageData::with_context(
        lean_types::lean::message::MessageDataContext::mk(
            private_env,
            crate::core::rt::imports::metavar_context_default(),
            crate::lean_globals::lean::local_context::EMPTY
                .get()
                .clone(),
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
        ),
        crate::data::vocab::message_format::of_const_name_port(decl_hint.clone(), false),
    );
    let note = match crate::env::environment::get_module_idx_for_q(&env, decl_hint).get() {
        None => crate::m!(
            "A private declaration `",
            c,
            "` (from the current module) exists but would need to be public to access here."
        ),
        Some(idx) => {
            let header = crate::env::environment::header(&env);
            let i = idx.to_u64().unwrap_or(u64::MAX) as usize;
            let module = lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
                .get(i)
                .cloned()
                .unwrap_or_else(lean_types::init::prelude::Name::anonymous);
            let mod_exported =
                lean_types::lean::environment::EnvironmentHeaderApi::modules(&header)
                    .get(i)
                    .is_some_and(|im| {
                        use lean_types::lean::environment::EffectiveImportApi as _;
                        use lean_types::lean::setup::ImportApi as _;
                        im.to_import().is_exported()
                    });
            if crate::core::private_name::is_private_name(decl_hint) {
                crate::m!(
                    "A private declaration `",
                    c,
                    "` (from `",
                    crate::data::vocab::message::message_of_name(module),
                    "`) exists but would need to be public to access here."
                )
            } else if mod_exported {
                let m1 = crate::data::vocab::message::message_of_name(module.clone());
                let m2 = crate::data::vocab::message::message_of_name(module);
                crate::m!(
                    "A declaration `",
                    c,
                    "` exists in the private scope of `",
                    m1,
                    "`, which is accessible here through `import all`, but `",
                    m2,
                    "` does not export it, so it cannot be accessed in a public scope."
                )
            } else {
                crate::m!(
                    "A public declaration `",
                    c,
                    "` exists but is imported privately; consider adding `public import ",
                    crate::data::vocab::message::message_of_name(module),
                    "`."
                )
            }
        }
    };
    MessageData::compose(msg, crate::data::vocab::message::message_note(note))
}

/// `throwUnknownConstant c`: `throwUnknownConstantAt (← getRef) c`, an unknown-identifier error
/// (`throwUnknownIdentifierAt (declHint := c)`; its reference is the current one).
fn throw_unknown_constant<T>(m: &mut CoreM<'_>, c: &Name) -> Result<T, Exception> {
    let msg = crate::m!(
        "Unknown constant `",
        crate::data::vocab::message_format::of_const_name_port(c.clone(), false),
        "`"
    );
    let msg = mk_unknown_identifier_message_core(m, msg, c);
    let msg = lean_types::lean::message::MessageData::tagged(
        crate::lean_globals::lean::exception::UNKNOWN_IDENTIFIER_MESSAGE_TAG
            .get()
            .clone(),
        msg,
    );
    throw_error_core(m, msg)
}

/// `throwAttrDeclNotOfExpectedType attrName declName givenType expectedType`
/// (`src/Lean/Attributes.lean`).
fn throw_attr_decl_not_of_expected_type(
    m: &mut CoreM<'_>,
    attr: Name,
    decl: Name,
    given: Expr,
    expected: Expr,
) -> Result<Obj, Exception> {
    let msg = crate::m!(
        "Cannot add attribute `[",
        crate::data::vocab::message::message_of_name(attr.clone()),
        "]`: Declaration `",
        crate::data::vocab::message_format::of_const_name_port(decl, false),
        "` has type",
        crate::data::vocab::message_format::indent_expr_port(given),
        "\nbut `[",
        crate::data::vocab::message::message_of_name(attr),
        "]` can only be added to declarations of type",
        crate::data::vocab::message_format::indent_expr_port(expected)
    );
    throw_error_core(m, msg)
}
