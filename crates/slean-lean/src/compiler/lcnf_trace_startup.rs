//! Startup code of the LCNF passes' trace classes: each module's `builtin_initialize
//! registerTraceClass …` block as its `initFn` (`ref := decl_name%`, the `initFn`'s own name), in
//! the source's order. Ported by kernel for compiler-ir's startup work (Lean v4.36.0's
//! `src/Lean/Compiler/LCNF/*.lean`).

use lean_obj::Obj;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;

crate::static_name! {
    COMPILER_COMMON_JOIN_POINT_ARGS = "Compiler.commonJoinPointArgs";
    COMPILER_CSE = "Compiler.cse";
    COMPILER_EAGER_LAMBDA_LIFTING = "Compiler.eagerLambdaLifting";
    COMPILER_ELIM_DEAD_BRANCHES = "Compiler.elimDeadBranches";
    COMPILER_ELIM_DEAD_VARS = "Compiler.elimDeadVars";
    COMPILER_EXTEND_JOIN_POINT_CONTEXT = "Compiler.extendJoinPointContext";
    COMPILER_EXTRACT_CLOSED = "Compiler.extractClosed";
    COMPILER_FIND_JOIN_POINTS = "Compiler.findJoinPoints";
    COMPILER_FLOAT_LET_IN = "Compiler.floatLetIn";
    COMPILER_INFER_VISIBILITY = "Compiler.inferVisibility";
    COMPILER_INIT = "Compiler.init";
    COMPILER_JP = "Compiler.jp";
    COMPILER_LAMBDA_LIFTING = "Compiler.lambdaLifting";
    COMPILER_PROBE = "Compiler.probe";
    COMPILER_PULL_FUN_DECLS = "Compiler.pullFunDecls";
    COMPILER_PULL_INSTANCES = "Compiler.pullInstances";
    COMPILER_PUSH_PROJ = "Compiler.pushProj";
    COMPILER_REDUCE_ARITY = "Compiler.reduceArity";
    COMPILER_REDUCE_JP_ARITY = "Compiler.reduceJpArity";
    COMPILER_RESULT = "Compiler.result";
    COMPILER_SAVE_BASE = "Compiler.saveBase";
    COMPILER_SAVE_IMPURE = "Compiler.saveImpure";
    COMPILER_SAVE_MONO = "Compiler.saveMono";
    COMPILER_SIMP = "Compiler.simp";
    COMPILER_SIMP_CASE = "Compiler.simpCase";
    COMPILER_SIMP_INLINE = "Compiler.simp.inline";
    COMPILER_SIMP_JP_CASES = "Compiler.simp.jpCases";
    COMPILER_SIMP_STAT = "Compiler.simp.stat";
    COMPILER_SIMP_STEP = "Compiler.simp.step";
    COMPILER_SIMP_STEP_NEW = "Compiler.simp.step.new";
    COMPILER_SPECIALIZE_INFO = "Compiler.specialize.info";
    COMPILER_SPLIT_SCC = "Compiler.splitSCC";
    COMPILER_STRUCT_PROJ_CASES = "Compiler.structProjCases";
    COMPILER_TEST = "Compiler.test";
    COMPILER_TO_MONO = "Compiler.toMono";
    COMPILER_TRACE = "Compiler.trace";
}

/// The name of an LCNF module's `initFn` (`_private.<module>.0.<ns>.initFn._@.<module>.<ctx>._hygCtx._hyg.2`).
fn init_fn_name(module: &[&str], ns: &[&str], ctx: u64) -> Name {
    crate::core::rt::names::hygienic_private_name(module, ns, ctx, 2)
}

/// `builtin_initialize registerTraceClass `Compiler.cse (inherited := true)` (`src/Lean/Compiler/LCNF/CSE.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.CSE.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.CSE.527537415._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_cse() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "CSE"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        527537415,
    );
    crate::data::util::trace::register_trace_class(COMPILER_CSE.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.elimDeadVars (inherited := true)` (`src/Lean/Compiler/LCNF/ElimDead.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ElimDead.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ElimDead.792928910._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_elim_dead() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "ElimDead"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        792928910,
    );
    crate::data::util::trace::register_trace_class(COMPILER_ELIM_DEAD_VARS.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.extractClosed (inherited := true)` (`src/Lean/Compiler/LCNF/ExtractClosed.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ExtractClosed.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ExtractClosed.998081055._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_extract_closed() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "ExtractClosed"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        998081055,
    );
    crate::data::util::trace::register_trace_class(COMPILER_EXTRACT_CLOSED.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.floatLetIn (inherited := true)` (`src/Lean/Compiler/LCNF/FloatLetIn.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.FloatLetIn.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.FloatLetIn.3411573818._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_float_let_in() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "FloatLetIn"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        3411573818,
    );
    crate::data::util::trace::register_trace_class(COMPILER_FLOAT_LET_IN.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.findJoinPoints (inherited := true)` (`src/Lean/Compiler/LCNF/JoinPoints.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.JoinPoints.885915134._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_find_join_points() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "JoinPoints"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        885915134,
    );
    crate::data::util::trace::register_trace_class(COMPILER_FIND_JOIN_POINTS.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.extendJoinPointContext (inherited := true)` (`src/Lean/Compiler/LCNF/JoinPoints.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.JoinPoints.1293217372._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_extend_join_point_context() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "JoinPoints"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        1293217372,
    );
    crate::data::util::trace::register_trace_class(
        COMPILER_EXTEND_JOIN_POINT_CONTEXT.get().clone(),
        true,
        r,
    )
}

/// `builtin_initialize registerTraceClass `Compiler.commonJoinPointArgs (inherited := true)` (`src/Lean/Compiler/LCNF/JoinPoints.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.JoinPoints.3948291228._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_common_join_point_args() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "JoinPoints"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        3948291228,
    );
    crate::data::util::trace::register_trace_class(
        COMPILER_COMMON_JOIN_POINT_ARGS.get().clone(),
        true,
        r,
    )
}

/// `builtin_initialize registerTraceClass `Compiler.eagerLambdaLifting (inherited := true); registerTraceClass `Compiler.lambdaLifting (inherited := true)` (`src/Lean/Compiler/LCNF/LambdaLifting.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.LambdaLifting.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.LambdaLifting.4205464346._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_lambda_lifting() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "LambdaLifting"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        4205464346,
    );
    crate::data::util::trace::register_trace_class(
        COMPILER_EAGER_LAMBDA_LIFTING.get().clone(),
        true,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(COMPILER_LAMBDA_LIFTING.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.probe (inherited := true)` (`src/Lean/Compiler/LCNF/Probing.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.initFn._@.Lean.Compiler.LCNF.Probing.4008565020._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_probe() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "Probing"],
        &["Lean", "Compiler", "LCNF", "Probe", "initFn"],
        4008565020,
    );
    crate::data::util::trace::register_trace_class(COMPILER_PROBE.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.pullFunDecls (inherited := true)` (`src/Lean/Compiler/LCNF/PullFunDecls.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PullFunDecls.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.PullFunDecls.1553090079._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_pull_fun_decls() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "PullFunDecls"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        1553090079,
    );
    crate::data::util::trace::register_trace_class(COMPILER_PULL_FUN_DECLS.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.pullInstances (inherited := true)` (`src/Lean/Compiler/LCNF/PullLetDecls.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PullLetDecls.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.PullLetDecls.3825914912._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_pull_let_decls() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "PullLetDecls"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        3825914912,
    );
    crate::data::util::trace::register_trace_class(COMPILER_PULL_INSTANCES.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.pushProj (inherited := true)` (`src/Lean/Compiler/LCNF/PushProj.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PushProj.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.PushProj.1777867010._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_push_proj() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "PushProj"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        1777867010,
    );
    crate::data::util::trace::register_trace_class(COMPILER_PUSH_PROJ.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.reduceArity (inherited := true)` (`src/Lean/Compiler/LCNF/ReduceArity.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ReduceArity.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ReduceArity.2803462840._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_reduce_arity() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "ReduceArity"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        2803462840,
    );
    crate::data::util::trace::register_trace_class(COMPILER_REDUCE_ARITY.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.reduceJpArity (inherited := true)` (`src/Lean/Compiler/LCNF/ReduceJpArity.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ReduceJpArity.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ReduceJpArity.563472653._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_reduce_jp_arity() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "ReduceJpArity"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        563472653,
    );
    crate::data::util::trace::register_trace_class(COMPILER_REDUCE_JP_ARITY.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.simp (inherited := true); registerTraceClass `Compiler.simp.stat; registerTraceClass `Compiler.simp.step; registerTraceClass `Compiler.simp.step.new` (`src/Lean/Compiler/LCNF/Simp.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.Simp.1672504145._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_simp() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "Simp"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        1672504145,
    );
    crate::data::util::trace::register_trace_class(COMPILER_SIMP.get().clone(), true, r.clone())?;
    crate::data::util::trace::register_trace_class(
        COMPILER_SIMP_STAT.get().clone(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        COMPILER_SIMP_STEP.get().clone(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(COMPILER_SIMP_STEP_NEW.get().clone(), false, r)
}

/// `builtin_initialize registerTraceClass `Compiler.simpCase (inherited := true)` (`src/Lean/Compiler/LCNF/SimpCase.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SimpCase.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.SimpCase.1808010913._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_simp_case() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "SimpCase"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        1808010913,
    );
    crate::data::util::trace::register_trace_class(COMPILER_SIMP_CASE.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.simp.inline` (`src/Lean/Compiler/LCNF/Simp/InlineCandidate.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.InlineCandidate.0.Lean.Compiler.LCNF.Simp.initFn._@.Lean.Compiler.LCNF.Simp.InlineCandidate.1449551352._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_simp_inline() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "Simp", "InlineCandidate"],
        &["Lean", "Compiler", "LCNF", "Simp", "initFn"],
        1449551352,
    );
    crate::data::util::trace::register_trace_class(COMPILER_SIMP_INLINE.get().clone(), false, r)
}

/// `builtin_initialize registerTraceClass `Compiler.simp.jpCases` (`src/Lean/Compiler/LCNF/Simp/JpCases.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.JpCases.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.Simp.JpCases.862626027._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_simp_jp_cases() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "Simp", "JpCases"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        862626027,
    );
    crate::data::util::trace::register_trace_class(COMPILER_SIMP_JP_CASES.get().clone(), false, r)
}

/// `builtin_initialize registerTraceClass `Compiler.splitSCC (inherited := true)` (`src/Lean/Compiler/LCNF/SplitSCC.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SplitSCC.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.SplitSCC.1807176231._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_split_scc() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "SplitSCC"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        1807176231,
    );
    crate::data::util::trace::register_trace_class(COMPILER_SPLIT_SCC.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.structProjCases (inherited := true)` (`src/Lean/Compiler/LCNF/StructProjCases.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.StructProjCases.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.StructProjCases.268537386._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_struct_proj_cases() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "StructProjCases"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        268537386,
    );
    crate::data::util::trace::register_trace_class(
        COMPILER_STRUCT_PROJ_CASES.get().clone(),
        true,
        r,
    )
}

/// `builtin_initialize registerTraceClass `Compiler.toMono (inherited := true)` (`src/Lean/Compiler/LCNF/ToMono.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToMono.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ToMono.1770774466._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_to_mono() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "ToMono"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        1770774466,
    );
    crate::data::util::trace::register_trace_class(COMPILER_TO_MONO.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.inferVisibility` (`src/Lean/Compiler/LCNF/Visibility.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Visibility.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.Visibility.3356661454._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_infer_visibility() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "Visibility"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        3356661454,
    );
    crate::data::util::trace::register_trace_class(
        COMPILER_INFER_VISIBILITY.get().clone(),
        false,
        r,
    )
}

/// `builtin_initialize registerTraceClass `Compiler.elimDeadBranches (inherited := true)` (`src/Lean/Compiler/LCNF/ElimDeadBranches.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ElimDeadBranches.3955956072._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_elim_dead_branches() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "ElimDeadBranches"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        3955956072,
    );
    crate::data::util::trace::register_trace_class(
        COMPILER_ELIM_DEAD_BRANCHES.get().clone(),
        true,
        r,
    )
}

/// `builtin_initialize registerTraceClass `Compiler.init (inherited := true); registerTraceClass `Compiler.test (inherited := true); registerTraceClass `Compiler.result (inherited := true); registerTraceClass `Compiler.jp` (`src/Lean/Compiler/LCNF/Main.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Main.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.Main.400919853._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_main() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "Main"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        400919853,
    );
    crate::data::util::trace::register_trace_class(COMPILER_INIT.get().clone(), true, r.clone())?;
    crate::data::util::trace::register_trace_class(COMPILER_TEST.get().clone(), true, r.clone())?;
    crate::data::util::trace::register_trace_class(COMPILER_RESULT.get().clone(), true, r.clone())?;
    crate::data::util::trace::register_trace_class(COMPILER_JP.get().clone(), false, r)
}

/// `builtin_initialize registerTraceClass `Compiler.saveBase (inherited := true); registerTraceClass `Compiler.saveMono (inherited := true); registerTraceClass `Compiler.saveImpure (inherited := true); registerTraceClass `Compiler.trace (inherited := true)` (`src/Lean/Compiler/LCNF/Passes.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Passes.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.Passes.1750802602._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_passes() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "Passes"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        1750802602,
    );
    crate::data::util::trace::register_trace_class(
        COMPILER_SAVE_BASE.get().clone(),
        true,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        COMPILER_SAVE_MONO.get().clone(),
        true,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        COMPILER_SAVE_IMPURE.get().clone(),
        true,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(COMPILER_TRACE.get().clone(), true, r)
}

/// `builtin_initialize registerTraceClass `Compiler.specialize.info` (`src/Lean/Compiler/LCNF/SpecInfo.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SpecInfo.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.SpecInfo.513551779._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_spec_info() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Compiler", "LCNF", "SpecInfo"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        513551779,
    );
    crate::data::util::trace::register_trace_class(COMPILER_SPECIALIZE_INFO.get().clone(), false, r)
}
