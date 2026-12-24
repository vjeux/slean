//! Port of part of `Lean.Compiler.LCNF.Main` (`src/Lean/Compiler/LCNF/Main.lean`, Lean v4.35.0,
//! Copyright Lean FRO, Apache 2.0) on lean-obj's safe API: which declarations get code
//! (`shouldGenerateCode`) and the `main` type check (`isValidMainType`).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::names::name;
use lean_obj::{LString, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use slean_base::names::NameLit;

type Res<T> = Result<T, Exception>;

lean_obj::import! {
    fn is_extern(env: LeanEnvironment, n: Name) -> bool = "l_Lean_isExtern";
}

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(core: &mut CoreM<'_>, f: impl FnOnce(&mut MetaM<'_>) -> Res<T>) -> Res<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `shouldGenerateCode declName`.
pub fn should_generate_code(m: &mut CoreM<'_>, decl_name: &Name) -> Res<bool> {
    // `isCompIrrelevant |>.run'`.
    let irrelevant = run_meta(m, |mm| {
        let info = crate::compiler::lcnf::types::get_const_info(mm, decl_name.clone())?;
        let ty = crate::data::vocab::declaration::ci_type(&info);
        if crate::meta::infer_type::exports::is_prop(mm, ty.clone())? {
            return Ok(true);
        }
        crate::meta::infer_type::exports::is_type_former_type(mm, ty)
    })?;
    if irrelevant {
        return Ok(false);
    }
    let env = m.env().clone();
    if is_extern(env.clone(), decl_name.clone()) {
        return Ok(true);
    }
    let kenv = env.checked().get();
    let Some(info) =
        crate::env::environment::kernel_find(kenv, decl_name, slean_record::ConstPart::Body)
            .cloned()
    else {
        return Ok(false);
    };
    if !crate::data::vocab::declaration::has_value(&info, true) {
        return Ok(false);
    }
    if crate::compiler_ir::compiler::inline_attrs::has_macro_inline_attribute(
        env.clone(),
        decl_name.clone(),
    ) {
        return Ok(false);
    }
    if crate::compiler_ir::compiler::implemented_by_attr::get_implemented_by_q(
        env.clone(),
        decl_name.clone(),
    )
    .get()
    .is_some()
    {
        return Ok(false);
    }
    if crate::meta_match::match_::matcher_info::exports::is_matcher_core(
        env.clone(),
        decl_name.clone(),
    ) {
        return Ok(false);
    }
    if crate::meta_match::match_::matcher_info::env_entries::is_matcher_like_core(
        env.clone(),
        decl_name.clone(),
    ) {
        return Ok(false);
    }
    if crate::core::aux_recursor::is_cases_on_like(env, decl_name.clone()) {
        return Ok(false);
    }
    Ok(true)
}

/// `isValidMainType type`: `(List String →)? IO (UInt32 | Unit | PUnit)`.
pub fn is_valid_main_type(ty: &Expr) -> bool {
    let is_valid_result_name =
        |n: &Name| *n == name(&["UInt32"]) || *n == name(&["Unit"]) || *n == name(&["PUnit"]);
    let io_result = |e: &Expr| -> bool {
        if let ExprView::App { r#fn, arg } = e.view() {
            if let (ExprView::Const { decl_name: io, .. }, ExprView::Const { decl_name: res, .. }) =
                (r#fn.view(), arg.view())
            {
                return *io == name(&["IO"]) && is_valid_result_name(res);
            }
        }
        false
    };
    match ty.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let ExprView::App { r#fn, arg } = binder_type.view() else {
                return false;
            };
            let (
                ExprView::Const {
                    decl_name: list, ..
                },
                ExprView::Const {
                    decl_name: string, ..
                },
            ) = (r#fn.view(), arg.view())
            else {
                return false;
            };
            *list == name(&["List"]) && *string == name(&["String"]) && io_result(body)
        }
        ExprView::App { .. } => io_result(ty),
        _ => false,
    }
}

/// `Decl.size`: its code's size, `0` for an extern.
fn decl_size(
    pu: lean_types::lean::compiler::lcnf::basic::Purity,
    decl: &lean_types::lean::compiler::lcnf::basic::Decl,
) -> usize {
    use lean_types::lean::compiler::lcnf::basic::{DeclApi as _, DeclValueView};
    match decl.value().view() {
        DeclValueView::Code { code } => {
            let n = crate::compiler::lcnf::basic::code_size(pu, code);
            n.to_u64().map_or(usize::MAX, |n| n as usize)
        }
        _ => 0,
    }
}

/// `checkpoint stepName decls shouldCheck` (src/Lean/Compiler/LCNF/Main.lean): for each
/// declaration, its `Compiler.stat` trace, then under `pp.motives.pi false` its `Compiler ++
/// stepName` trace (normalized unless `compiler.traceUnnormalized`) and its check.
pub fn checkpoint(
    m: &mut lean_types::monad::CompilerM<'_>,
    pu: lean_types::lean::compiler::lcnf::basic::Purity,
    step_name: Name,
    decls: &lean_obj::LArray<lean_types::lean::compiler::lcnf::basic::Decl>,
    should_check: bool,
) -> Res<()> {
    use crate::compiler::lcnf::compiler_m::CompilerTrace;
    use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
    use lean_types::lean::compiler::lcnf::basic::DeclApi as _;
    let stat = name(&["Compiler", "stat"]);
    let motives = name(&["pp", "motives", "pi"]);
    for decl in decls.iter() {
        if is_tracing_enabled_for(m.inner(), &stat) {
            let msg = crate::m!(
                decl.to_signature().name().clone(),
                " : ",
                decl_size(pu, decl)
            );
            add_trace(&mut CompilerTrace(m), &stat, msg)?;
        }
        crate::compiler::lcnf::types::with_options_compiler(
            m,
            |opts| crate::data::data::options::set_bool(opts, motives.clone(), false),
            |m: &mut lean_types::monad::CompilerM<'_>| -> Res<()> {
                let cls = slean_init::core_data::init::prelude::name_append(
                    name(&["Compiler"]),
                    step_name.clone(),
                );
                if is_tracing_enabled_for(m.inner(), &cls) {
                    let unnormalized = crate::data::data::options::get(
                        m.inner().options(),
                        crate::lean_globals::lean::compiler::options::COMPILER_TRACE_UNNORMALIZED
                            .get(),
                    );
                    let body = if unnormalized {
                        crate::compiler::lcnf::pretty_printer::pp_decl(m, pu, decl)?
                    } else {
                        let phase = crate::compiler::lcnf::compiler_m_ports::get_phase(m);
                        crate::compiler::lcnf::pretty_printer::pp_decl_prime(
                            m.inner_mut(),
                            pu,
                            decl.clone(),
                            phase,
                        )?
                    };
                    let msg = crate::m!(
                        "size: ",
                        decl_size(pu, decl),
                        "\n",
                        crate::core::rt::message::of_format(body)
                    );
                    add_trace(&mut CompilerTrace(m), &cls, msg)?;
                }
                if should_check {
                    crate::compiler::lcnf::check::decl_check(m, pu, decl)?;
                }
                Ok(())
            },
        )?;
    }
    Ok(())
}

/// Port entries of src/Lean/Compiler/LCNF/Main.lean's driver.
pub mod driver_entries {
    use super::*;

    /// `PassManager.run`.
    pub fn pass_manager_run(
        m: &mut lean_types::monad::CompilerM<'_>,
        decl_names: &lean_obj::LArray<Name>,
        base_opts: lean_types::lean::data::options::Options,
    ) -> Res<()> {
        super::pass_manager_run(m, decl_names, base_opts)
    }

    /// `main`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.main", boxed)]
    pub fn main(
        m: &mut CoreM<'_>,
        decl_names: lean_obj::LArray<Name>,
        base_opts: lean_types::lean::data::options::Options,
    ) -> Res<()> {
        super::main(m, decl_names, base_opts)
    }

    /// `resumeCompilation`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.resumeCompilation", boxed)]
    pub fn resume_compilation(
        m: &mut CoreM<'_>,
        decl_name: Name,
        base_opts: lean_types::lean::data::options::Options,
    ) -> Res<()> {
        super::resume_compilation(m, decl_name, base_opts)
    }
}

lean_obj::import! {
    /// `resumeCompilation._lam_1` (`fun s => declNames.foldl (·.erase) s`) over its exported
    /// entry, `declNames` fixed.
    pap fn resume_erase_closure(decl_names: lean_obj::LArray<Name>) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_resumeCompilation___lam__1___boxed" / 2;
    fn st_ref_get_c(r: &lean_obj::Obj) -> lean_obj::Obj = "lean_st_ref_get";
}

/// `resumeCompilation declName baseOpts` (src/Lean/Compiler/LCNF/Main.lean): a postponed group
/// containing `declName` taken out of `postponedCompileDeclsExt` and compiled under its recorded
/// options (`baseOpts` winning, `compiler.postponeCompile` off), its error prefixed with
/// ``Failed to compile `declName` ``.
pub fn resume_compilation(
    m: &mut CoreM<'_>,
    decl_name: Name,
    base_opts: lean_types::lean::data::options::Options,
) -> Res<()> {
    use crate::core::rt::trace::TraceM as _;
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::main::{
        PostponedCompileDecls, PostponedCompileDeclsApi as _,
    };
    use lean_types::lean::exception::ExceptionView;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::name::quick_cmp;
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let ext = crate::lean_globals::lean::compiler::lcnf::main::POSTPONED_COMPILE_DECLS_EXT.get();
    // `getState` with its defaults: the extension's async mode, no async declaration.
    let mode = {
        let to_env_ext = ext
            .ctor()
            .expect("SimplePersistentEnvExtension")
            .field(0)
            .clone();
        let mode = to_env_ext.ctor().expect("EnvExtension").field(2).clone();
        lean_types::lean::environment::AsyncMode::from_obj(mode)
    };
    let st: Obj = crate::env::env_extension::simple_get_state(
        lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(1)),
        ext,
        m.env(),
        &mode,
        Name::anonymous(),
    );
    let map = TreeMap::<Name, PostponedCompileDecls>::from_obj(st);
    let Some(decls) = map.get(quick_cmp, &decl_name).cloned() else {
        return Ok(());
    };
    let decl_names = decls.decl_names().clone();
    // `baseOpts.mergeBy (fun _ base _ => base) decls.options`
    let keep_base = lean_obj::closure::Closure::from_fn_with(vec![], 3, |_, mut a| a[1].take());
    let opts = crate::data::data::options::merge_by(
        keep_base.into_obj(),
        base_opts.clone(),
        decls.options().clone(),
    );
    let opts =
        crate::data::data::options::set_bool(opts, name(&["compiler", "postponeCompile"]), false);
    let erase = resume_erase_closure(decl_names.clone());
    let ext2 = ext.clone();
    m.modify_env(move |env| {
        crate::env::env_extension::simple_modify_state(ext2, env, erase.into_obj())
    });
    // `withOptions (fun _ => opts) <| Core.prependError m!"Failed to compile `{declName}`" do
    // (← compileDeclsRef.get) decls.declNames baseOpts`
    m.with_options_unrestricted(
        move |_| opts,
        move |m| {
            let f = lean_obj::closure::Closure::from_obj(st_ref_get_c(
                crate::lean_globals::lean::core_m::COMPILE_DECLS_REF.get(),
            ));
            // `prependError`'s `catch` (`Core.tryCatch`): a limit's exception passes as it is.
            lean_obj::except::try_catch(
                m,
                |m| {
                    f.into_call(m, vec![decl_names.into_obj(), base_opts.into_obj()])
                        .map(|_| ())
                        .map_err(Exception::from_obj)
                },
                |m, e| {
                    let ExceptionView::Error { r#ref, msg } = e.view() else {
                        return Err(e);
                    };
                    let prefix = crate::m!("Failed to compile `", decl_name, "`");
                    let msg = crate::m!(prefix, crate::core::rt::message::indent_d(msg.clone()));
                    let msg = m.add_message_context(msg)?;
                    Err(Exception::error(r#ref.clone(), msg))
                },
            )
        },
    )
}

/// `CompilerM.run x {} phase` (src/Lean/Compiler/LCNF/CompilerM.lean): `x` under
/// `{ phase, config := toConfigOptions (← getOptions) }`, from the state `{}` (an empty `LCtx`,
/// `nextIdx := 1`), its final state dropped.
pub fn compiler_m_run<T>(
    core: &mut CoreM<'_>,
    phase: lean_types::lean::compiler::lcnf::compiler_m::Phase,
    x: impl FnOnce(&mut lean_types::monad::CompilerM<'_>) -> Res<T>,
) -> Res<T> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::compiler::lcnf::compiler_m::{
        Context, ContextApi as _, State, StateApi as _,
    };
    use lean_types::lean::compiler::lcnf::l_ctx::{LCtx, LCtxApi as _};
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use slean_rt::containers::hash_map::HashMapExt as _;
    let config = crate::compiler::lcnf::config_options::to_config_options(core.options());
    let ctx = Context::mk(phase, config);
    let lctx = LCtx::mk(
        HashMap::empty(),
        HashMap::empty(),
        HashMap::empty(),
        HashMap::empty(),
        HashMap::empty(),
        HashMap::empty(),
    );
    let st = State::mk(lctx, lean_obj::Nat::small(1));
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        crate::compiler::lcnf::lctx_store::run(&mut m3, x)
    });
    r
}

/// `main declNames baseOpts` (src/Lean/Compiler/LCNF/Main.lean): `PassManager.run` in
/// `CompilerM`, under a `Compiler` trace node `compiling: {declNames}`.
///
/// spec 001 DEC-9: under a name generator of its own, the same for every compilation (`_lcnf`
/// from 1), the caller's restored afterwards. Lean compiles with the elaborator's generator, which
/// is deterministic in Lean; slean's elaborator draws a number of names from it that differs from
/// stock's and, with asynchronous elaboration, from run to run (the child generator a compilation
/// inherits, `_uniq.<N>`, follows everything drawn before it). The passes that order free
/// variables by their names' hash (`FVarIdSet`: a join point's extended context, a
/// specialization's parameters) made a module's compiled code, its `.c` and the code `.olean`
/// files keep, change from one run to the next (Mathlib.Tactic.Linter.DirectoryDependency: two
/// outputs in alternation; `cargo xtask sessions-shuffled`: 243 differing artifacts in Aesop, Qq,
/// LeanSearchClient). No free variable outlives the compilation: what it saves is renumbered
/// (`normalizeFVarIds`, spec 001 DEC-9), and what it reads from other declarations is internalized
/// with fresh ids.
///
/// spec 023 FR71: Ten groups of Lean's own library start from another number ([`library_start`]).
pub fn main(
    m: &mut CoreM<'_>,
    decl_names: lean_obj::LArray<Name>,
    base_opts: lean_types::lean::data::options::Options,
) -> Res<()> {
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi};
    use lean_types::lean::core_m::StateApi;
    let saved = m.with_state(|s| s.ngen().clone());
    let own = NameGenerator::mk(
        crate::compiler::closed!(
            Name,
            Name::str(Name::anonymous(), lean_obj::LString::new("_lcnf"))
        ),
        lean_obj::Nat::from_u64(library_start(&decl_names).unwrap_or(1)),
    );
    m.state().update(|s| s.with_ngen(own));
    let r = main_core(m, decl_names, base_opts);
    m.state().update(|s| s.with_ngen(saved));
    r
}

/// spec 023 FR71: where [`main`]'s name generator starts for the declarations `decl_names` of Lean's own
/// library: the least number that gives each of their compiled functions stock Lean's name, parameters
/// and calls. The passes order some variables by their names' hash (a join point's extended context,
/// whose order a lifted function's parameters take; which of two equal functions is kept), and stock
/// Lean names them from the elaborator's generator. Code compiled by stock Lean calls the library's
/// functions with the parameters in its order: a lifted one's too, inlined with its caller under a
/// raised `compiler.small`. `xtask oracle library` compares every function of the library with
/// stock Lean's.
fn library_start(decl_names: &lean_obj::LArray<Name>) -> Option<u64> {
    use crate::data::data::options::private_name;
    use crate::sync::OnceLock;
    type Start = (lean_obj::Shared<Name>, u64);
    static STARTS: OnceLock<[Start; 10]> = OnceLock::new();
    let starts = STARTS.get_or_init(|| {
        let public = |n: NameLit| crate::data::names::of(n);
        [
            (public(name!("Lean.Elab.Command.elabAttr")), 2),
            (public(name!("Lean.Elab.Tactic.NormCast.derive")), 3),
            (public(name!("Lean.Meta.MatcherApp.addArg")), 19),
            (public(name!("Lean.Meta.splitSparseCasesOn")), 2),
            (public(name!("Lean.Meta.Simp.postDefault")), 2),
            (public(name!("Lean.Firefox.Profile.serve")), 73),
            (
                private_name(
                    name!("Lean.Meta.WrapInstance"),
                    name!("Lean.Meta.wrapInstance.go._unsafe_rec"),
                ),
                2,
            ),
            (
                private_name(
                    name!("Lean.Server.FileWorker.RequestHandling"),
                    name!(
                        "Lean.Server.FileWorker.handleDocumentSymbol.toDocumentSymbols._unsafe_rec"
                    ),
                ),
                2,
            ),
            (
                private_name(
                    name!("Std.Http.Server.Connection"),
                    name!("Std.Http.Server.Connection.buildPollSources"),
                ),
                152,
            ),
            (
                private_name(
                    name!("Std.Http.Test.Helpers"),
                    name!("Std.Http.Internal.Test.sendRaw"),
                ),
                33,
            ),
        ]
        .map(|(n, start)| (lean_obj::Shared::new(n), start))
    });
    decl_names
        .iter()
        .find_map(|d| starts.iter().find(|(n, _)| n.get() == d))
        .map(|(_, start)| *start)
}

/// [`main`]'s body, under the compilation's own name generator.
fn main_core(
    m: &mut CoreM<'_>,
    decl_names: lean_obj::LArray<Name>,
    base_opts: lean_types::lean::data::options::Options,
) -> Res<()> {
    let cls = name(&["Compiler"]);
    let names = decl_names.clone();
    crate::core::rt::trace::with_trace_node(
        m,
        &cls,
        crate::core::rt::trace::default_trace_result,
        move |_, _| {
            use crate::core::rt::message::ToMessageData as _;
            let msgs: Vec<_> = names.iter().map(|n| n.to_message_data()).collect();
            Ok(crate::m!(
                "compiling: ",
                crate::core::rt::message::of_list(lean_types::List::from_vec(msgs))
            ))
        },
        move |m| {
            compiler_m_run(
                m,
                lean_types::lean::compiler::lcnf::compiler_m::Phase::Base,
                |cm| {
                    // the exported `PassManager.run` (this crate's port once switched on)
                    crate::compiler::lcnf::main_decls::driver_entries::pass_manager_run(
                        cm,
                        &decl_names,
                        base_opts,
                    )
                    .map(drop)
                },
            )
        },
        true,
        "",
    )
}

// ----- `PassManager.run` (src/Lean/Compiler/LCNF/Main.lean) -----

lean_obj::import! {
    fn ir_to_ir(m: &mut CoreM<'_>, decls: &lean_obj::LArray<lean_types::lean::compiler::lcnf::basic::Decl>) -> Result<lean_obj::Obj, Exception> =
        "l_Lean_IR_toIR"(decls, m..2);
    fn ir_compile(m: &mut CoreM<'_>, decls: lean_obj::Obj) -> Result<lean_obj::Obj, Exception> =
        "l_Lean_IR_compile"(decls, m..2);
}

type CompilerM<'a> = lean_types::monad::CompilerM<'a>;
type Purity = lean_types::lean::compiler::lcnf::basic::Purity;
type Phase = lean_types::lean::compiler::lcnf::compiler_m::Phase;
type Decl = lean_types::lean::compiler::lcnf::basic::Decl;

fn phase_str(p: Phase) -> &'static str {
    match p as u8 {
        0 => "base",
        1 => "mono",
        _ => "impure",
    }
}

fn purity_str(p: Purity) -> &'static str {
    if p as u8 == 0 { "pure" } else { "impure" }
}

/// `Purity.withAssertPurity is should`'s check: a mismatch is a compiler bug, reported as Lean's
/// `panic!` reports it.
fn assert_purity(is: Purity, should: Purity) {
    if is as u8 != should as u8 {
        let msg = format!(
            "PANIC at Lean.Compiler.LCNF.Purity.withAssertPurity Lean.Compiler.LCNF.Basic:61:4: Purity should be {} but is {}, this is a bug",
            purity_str(should),
            purity_str(is)
        );
        let unit = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0));
        let _: Obj = lean_types::externs::init::prelude::panic_core(&unit, LString::new(&msg));
    }
}

/// `withPhase phase x`: `x` with the context's phase replaced.
fn with_phase<R>(
    m: &mut CompilerM<'_>,
    phase: Phase,
    x: impl FnOnce(&mut CompilerM<'_>) -> R,
) -> R {
    use lean_types::lean::compiler::lcnf::compiler_m::ContextApi as _;
    let ctx = m.ctx().clone().with_phase(phase);
    m.with_ctx(&ctx, x)
}

/// `withAtLeastMaxRecDepth max x` from `CompilerM`: CoreM's `maxRecDepth` raised to `max`. From
/// v4.37 (src/Lean/CoreM.lean) a `maxRecDepth` of 0 (no limit) stays 0; up to v4.36 it became `max`
/// too (`Nat.max max ctx.maxRecDepth`).
fn with_at_least_max_rec_depth<R>(
    m: &mut CompilerM<'_>,
    max: usize,
    x: impl FnOnce(&mut CompilerM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ctx = m.inner().ctx().clone();
    let cur = ctx
        .to_cold()
        .max_rec_depth()
        .to_u64()
        .map_or(usize::MAX, |n| n as usize);
    let cold = ctx
        .to_cold()
        .clone()
        .with_max_rec_depth(lean_obj::Nat::from_u64(max.max(cur) as u64));
    let ctx = ctx.with_to_cold(cold);
    let mut m2 = m.map_inner(|core| core.reborrow_with_ctx(&ctx));
    x(&mut m2)
}

thread_local! {
    /// The actions of this thread's `profileit_compiler` calls in progress, innermost last (as
    /// slean-meta's `profileit_meta`): the closure `profileitIOUnsafe` applies takes its action
    /// from here, so it captures no Lean value (spec 003 FR13).
    static PROFILE_ACTIONS_COMPILER: std::cell::RefCell<
        Vec<Box<dyn FnOnce(&mut CompilerM<'_>) -> Result<Obj, Obj>>>,
    > = const { std::cell::RefCell::new(Vec::new()) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { actions: stack(PROFILE_ACTIONS_COMPILER) }
}

/// `profileitM Exception category (← getOptions) x` in `CompilerM`: `x` timed under `category`
/// when the profiler is on; with it off, `lean_profileit` only applies the action, so `x` runs
/// directly.
fn profileit_compiler<T: lean_obj::Value>(
    m: &mut CompilerM<'_>,
    category: &str,
    x: impl FnOnce(&mut CompilerM<'_>) -> Res<T> + 'static,
) -> Res<T> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::monad::CompilerFamily;
    let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    if !crate::data::util::profile::get_profiler(opts.clone()) {
        return x(m);
    }
    let depth = PROFILE_ACTIONS_COMPILER.with(|s| {
        let mut s = s.borrow_mut();
        s.push(Box::new(move |m| match x(m) {
            Ok(v) => Ok(lean_types::Option::some(v).into_obj()),
            Err(e) => Err(e.into_obj()),
        }));
        s.len()
    });
    let action = Closure::from_monadic_fn::<CompilerFamily>(0, |m, _| {
        let f = PROFILE_ACTIONS_COMPILER
            .with(|s| s.borrow_mut().pop())
            .expect("profileit_compiler: the action of this thread's profileitIOUnsafe call");
        f(m)
    });
    // The action applied to the handle's context arguments: an `EIO Exception (Option T)`.
    let n = <CompilerM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn_with(vec![action.into_obj()], n + 1, |caps, mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(Closure::from_obj(caps[0].take()).into_apply(args)))
    });
    let eio = bind
        .call(m, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r: Res<lean_types::Option<T>> =
        ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
            &LString::new(category),
            &opts,
            eio,
            Name::anonymous(),
        ));
    PROFILE_ACTIONS_COMPILER.with(|s| s.borrow_mut().truncate(depth - 1));
    r.map(|o| o.get().cloned().expect("the action's value"))
}

/// `PassManager.run.runPassManagerPart inPhase outPhase profilerName passes decls
/// isCheckEnabled`: each pass under a `Compiler` trace node, in its phase, then its checkpoint
/// in its output phase.
fn run_pass_manager_part(
    m: &mut CompilerM<'_>,
    in_phase: Purity,
    out_phase: Purity,
    profiler_name: &str,
    passes: lean_obj::LArray<lean_types::lean::compiler::lcnf::pass_manager::Pass>,
    decls: lean_obj::LArray<Decl>,
    declared: &[Name],
    is_check_enabled: bool,
    installed: bool,
) -> Res<lean_obj::LArray<Decl>> {
    let given: Vec<Name> = decls.iter().map(decl_name).collect();
    let declared = declared.to_vec();
    profileit_compiler(m, profiler_name, move |m| {
        use crate::core::rt::core_m::CoreOps as _;
        use lean_obj::Value as _;
        use lean_types::lean::compiler::lcnf::pass_manager::PassApi as _;
        let to_purity = crate::compiler::lcnf::compiler_m_ports::phase_to_purity;
        let mut pu = in_phase;
        let mut state = decls;
        for pass in passes.iter() {
            m.inner_mut().check_system("LCNF compiler")?;
            let cls = name(&["Compiler"]);
            let phase = pass.phase();
            let pass_name = pass.name().clone();
            let run = pass.run().clone();
            let builtin = !installed || crate::compiler::lcnf::passes::is_builtin_pass(&pass);
            let input = state.clone();
            let pu_in = pu;
            let ds = crate::core::rt::trace::with_trace_node(
                &mut crate::compiler::lcnf::compiler_m::CompilerTrace(m),
                &cls,
                crate::core::rt::trace::default_trace_result,
                move |_, _| {
                    Ok(crate::m!(
                        "compiler phase: ",
                        phase_str(phase),
                        ", pass: ",
                        pass_name
                    ))
                },
                move |t| {
                    with_phase(t.0, phase, |m| {
                        assert_purity(pu_in, to_purity(phase));
                        let call = |m: &mut CompilerM<'_>| {
                            lean_obj::closure::Closure::from_obj(run)
                                .into_call(m, vec![input.into_obj()])
                                .map_err(Exception::from_obj)
                        };
                        let r = if builtin {
                            call(m)?
                        } else {
                            crate::compiler::lcnf::lctx_store::suspend(m, call)?
                        };
                        Ok(lean_obj::LArray::<Decl>::from_obj(r))
                    })
                },
                true,
                "",
            )?;
            pu = to_purity(pass.phase_out());
            state = ds;
            // (before a pass keeps them for the functions that are compiled later)
            refuse_second_functions(m, &declared, &given, &state)?;
            let check = is_check_enabled || pass.should_always_run_check();
            let step = pass.name().clone();
            let st = state.clone();
            with_phase(m, pass.phase_out(), |m| checkpoint(m, pu, step, &st, check))?;
        }
        assert_purity(pu, out_phase);
        Ok(state)
    })
}

fn decl_name(d: &Decl) -> Name {
    use lean_types::lean::compiler::lcnf::basic::{DeclApi as _, SignatureApi as _};
    d.to_signature().name().clone()
}

/// spec 015 FR92 (DIFFERENCES.md): an error where one of `decls`, which a pass has made of those of the names `given` while
/// the functions `declared` are compiled, has the name of a function that is declared.
fn refuse_second_functions(
    m: &mut CompilerM<'_>,
    declared: &[Name],
    given: &[Name],
    decls: &lean_obj::LArray<Decl>,
) -> Res<()> {
    use crate::compiler_ir::compiler::two_of_a_name::{made_after, made_for};
    use crate::core::rt::core_m::CoreOps as _;
    for (i, d) in decls.iter().enumerate() {
        let n = decl_name(d);
        if made_for(&n).is_none() {
            continue;
        }
        let is_second = || decls.iter().take(i).any(|d| decl_name(d) == n);
        if !given.contains(&n) || is_second() {
            let has_code = declared.contains(&n) || was_compiled(m, &n)? != Some(false);
            if let Some(why) = (m.inner_mut()).with_env_ref(|env| made_after(env, &n, has_code)) {
                return refuse(m, &why);
            }
        }
    }
    Ok(())
}

/// Whether the file has compiled a declaration `n`, which has the name of a function that the compiler makes: the code of the
/// first phase is kept then. `None` for a name that the compiler gives in that phase itself, where that doesn't tell.
fn was_compiled(m: &mut CompilerM<'_>, n: &Name) -> Res<Option<bool>> {
    let kept = crate::compiler::lcnf::phase_ext::get_local_decl_at(m, n, Phase::Base)?;
    let kept = kept.get().is_some();
    let in_that_phase = crate::compiler_ir::compiler::two_of_a_name::is_made_first(n);
    Ok((!kept || !in_that_phase).then_some(kept))
}

fn refuse<T>(m: &mut CompilerM<'_>, why: &str) -> Res<T> {
    crate::compiler::lcnf::compiler_m::throw_error(m, crate::core::rt::message::of_str(why))
}

/// The constants and functions that `let` values of `code` reference, in `Code.forM`'s pre-order.
fn let_const_names(code: &lean_types::lean::compiler::lcnf::basic::Code, out: &mut Vec<Name>) {
    use lean_types::lean::compiler::lcnf::basic::{
        CasesApi as _, CodeView, FunDeclApi as _, LetDeclApi as _, LetValueView,
    };
    let mut c = code.clone();
    loop {
        let next = match c.view() {
            CodeView::Let { decl, k } => {
                if let LetValueView::Const {
                    decl_name: name, ..
                }
                | LetValueView::Fap { r#fn: name, .. }
                | LetValueView::Pap { r#fn: name, .. } = decl.value().view()
                {
                    out.push(name.clone());
                }
                k.clone()
            }
            CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                let_const_names(decl.value(), out);
                k.clone()
            }
            CodeView::Cases { cases } => {
                for alt in cases.alts().iter() {
                    let_const_names(crate::compiler::lcnf::basic::alt_code(alt), out);
                }
                return;
            }
            CodeView::Oset { k, .. }
            | CodeView::Uset { k, .. }
            | CodeView::Sset { k, .. }
            | CodeView::SetTag { k, .. }
            | CodeView::Inc { k, .. }
            | CodeView::Dec { k, .. }
            | CodeView::Del { k, .. } => k.clone(),
            _ => return,
        };
        c = next;
    }
}

/// `PassManager.run declNames baseOpts` (src/Lean/Compiler/LCNF/Main.lean), at a recursion
/// depth of at least 8192: inductives compiled apart; `implemented_by` targets compiled first
/// (and made public when they implement a public declaration); the declarations that get code
/// checked, converted and possibly postponed; their postponed dependencies compiled; then the
/// base, mono, per-SCC mono and impure passes and the IR.
pub fn pass_manager_run(
    m: &mut CompilerM<'_>,
    decl_names: &lean_obj::LArray<Name>,
    base_opts: lean_types::lean::data::options::Options,
) -> Res<()> {
    with_at_least_max_rec_depth(m, 8192, |m| run_body(m, decl_names, base_opts))
}

fn run_body(
    m: &mut CompilerM<'_>,
    decl_names: &lean_obj::LArray<Name>,
    base_opts: lean_types::lean::data::options::Options,
) -> Res<()> {
    use crate::compiler::lcnf::compiler_m::CompilerTrace;
    use crate::compiler_ir::compiler::two_of_a_name;
    use crate::core::rt::core_m::CoreOps as _;
    use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::basic::{DeclApi as _, DeclValueView, SignatureApi as _};
    use lean_types::lean::compiler::lcnf::main::{
        PostponedCompileDecls, PostponedCompileDeclsApi as _,
    };
    use lean_types::lean::compiler::lcnf::pass_manager::PassManagerApi as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let pe = || {
        let ext = crate::lean_globals::lean::compiler::lcnf::main::POSTPONED_COMPILE_DECLS_EXT
            .get()
            .clone();
        lean_types::lean::environment::PersistentEnvExtension::<Obj, PostponedCompileDecls, Obj>::from_obj(ext)
    };
    let add_postponed = |m: &mut CompilerM<'_>, names: lean_obj::LArray<Name>| {
        let entry = PostponedCompileDecls::mk(names, m.inner().options().clone());
        let ext = pe();
        let mode = ext.to_env_extension().async_mode().clone();
        m.inner_mut().modify_env(move |env| {
            crate::core::rt::compat::persistent_ext_add_entry(
                ext,
                env,
                entry,
                &mode,
                Name::anonymous(),
            )
        });
    };
    let postpone_compile = |m: &CompilerM<'_>| {
        crate::data::data::options::get(
            m.inner().options(),
            crate::lean_globals::lean::compiler::options::POSTPONE_COMPILE.get(),
        )
    };
    let is_module = |m: &CompilerM<'_>| {
        use lean_types::lean::environment::EnvironmentHeaderApi as _;
        crate::env::environment::header(&m.inner().env()).is_module()
    };
    // `if (← declNames.anyM isInductive) then compileInductives declNames; return`
    for n in decl_names.iter() {
        if crate::env::monad_env::is_inductive_core(m.inner().env(), n.clone()) {
            crate::compiler::lcnf::impure::to_impure_type::compile_inductives(
                m.inner_mut(),
                decl_names,
            )?;
            return Ok(());
        }
    }
    for decl_name in decl_names.iter() {
        let Some(fn_name) =
            crate::compiler_ir::compiler::implemented_by_attr::get_implemented_by_q(
                m.inner().env(),
                decl_name.clone(),
            )
            .get()
            .cloned()
        else {
            continue;
        };
        if is_module(m) && postpone_compile(m) {
            add_postponed(m, lean_obj::LArray::from_vec(vec![decl_name.clone()]));
            continue;
        }
        resume_compilation(m.inner_mut(), fn_name.clone(), base_opts.clone())?;
        if crate::compiler_ir::compiler::lcnf::public_decls_ext::entries::is_decl_public(
            m.inner().env(),
            &fn_name,
        ) {
            continue;
        }
        let at = |m: &mut CompilerM<'_>, phase: Phase| {
            crate::compiler::lcnf::phase_ext::get_local_decl_at(m, &fn_name, phase)
                .map(|o| o.get().cloned())
        };
        if let Some(decl) = at(m, Phase::Base)? {
            let cls = name(&["Compiler", "inferVisibility"]);
            if is_tracing_enabled_for(m.inner(), &cls) {
                let msg = crate::m!(
                    "Marking ",
                    fn_name.clone(),
                    " as opaque because it implements ",
                    decl_name.clone()
                );
                add_trace(&mut CompilerTrace(m), &cls, msg)?;
            }
            crate::compiler::lcnf::visibility::mark_decl_public_rec(
                m,
                Purity::Pure,
                Phase::Base as u8,
                &decl,
            )?;
            if let Some(decl) = at(m, Phase::Mono)? {
                crate::compiler::lcnf::visibility::mark_decl_public_rec(
                    m,
                    Purity::Pure,
                    Phase::Mono as u8,
                    &decl,
                )?;
                if let Some(decl) = at(m, Phase::Impure)? {
                    crate::compiler::lcnf::visibility::mark_decl_public_rec(
                        m,
                        Purity::Impure,
                        Phase::Impure as u8,
                        &decl,
                    )?;
                }
            }
        }
    }
    // `declNames.filterM (shouldGenerateCode ·)`
    let mut names = Vec::new();
    for n in decl_names.iter() {
        if should_generate_code(m.inner_mut(), n)? {
            names.push(n.clone());
        }
    }
    if names.is_empty() {
        return Ok(());
    }
    let main_name = name(&["main"]);
    for n in &names {
        if *n == main_name {
            if let Some(info) = crate::compiler::lcnf::to_decl::get_decl_info_q(m.inner(), n) {
                if !is_valid_main_type(&crate::data::vocab::declaration::ci_type(&info)) {
                    return crate::compiler::lcnf::compiler_m::throw_error(
                        m,
                        "`main` function must have type `(List String →)? IO (UInt32 | Unit | PUnit)`",
                    );
                }
            }
        }
    }
    let mut decls = Vec::with_capacity(names.len());
    for n in &names {
        decls.push(crate::compiler::lcnf::to_decl::to_decl(m, n.clone())?);
    }
    // spec 015 FR92 (DIFFERENCES.md)
    let declared: Vec<Name> = decls.iter().map(decl_name).collect();
    for n in &declared {
        if two_of_a_name::made_for(n).is_none() {
            continue;
        }
        let compiled = was_compiled(m, n)? == Some(true);
        let is_second = |env: &_| two_of_a_name::declared_after(env, n, compiled);
        if let Some(why) = m.inner_mut().with_env_ref(is_second) {
            return refuse(m, &why);
        }
    }
    for decl in &decls {
        crate::compiler::lcnf::visibility::check_meta(m, Purity::Pure, decl)?;
    }
    if is_module(m) && postpone_compile(m) {
        let names: Vec<Name> = decls
            .iter()
            .map(|d| d.to_signature().name().clone())
            .collect();
        add_postponed(m, lean_obj::LArray::from_vec(names.clone()));
        let env = m.inner().env();
        if names.iter().any(|n| {
            crate::compiler_ir::compiler::meta_attr::is_marked_meta(env.clone(), n.clone())
        }) {
            // `postponedCompileDeclsExt.modifyState · fun s => decls.foldl (·.erase ·.name) s`
            let f = lean_obj::closure::Closure::from_fn_with(
                vec![lean_obj::LArray::from_vec(names).into_obj()],
                1,
                |caps, mut a| {
                    use slean_rt::containers::tree_map::TreeMapExt as _;
                    let names = lean_obj::LArray::<Name>::cast_ref(&caps[0]);
                    let s =
                        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::from_obj(
                            a[0].take(),
                        );
                    names
                        .iter()
                        .fold(s, |s, n| s.erase(slean_rt::containers::name::quick_cmp, n))
                        .into_obj()
                },
            );
            let ext = pe().into_obj();
            m.inner_mut().modify_env(move |env| {
                crate::env::env_extension::simple_modify_state(ext, env, f.into_obj())
            });
        } else {
            let cls = name(&["Compiler"]);
            if is_tracing_enabled_for(m.inner(), &cls) {
                use crate::core::rt::message::ToMessageData as _;
                let msgs: Vec<_> = names.iter().map(|n| n.to_message_data()).collect();
                let msg = crate::m!(
                    "postponing compilation of ",
                    crate::core::rt::message::of_list(lean_types::List::from_vec(msgs))
                );
                add_trace(&mut CompilerTrace(m), &cls, msg)?;
            }
            return Ok(());
        }
    }
    // Compile any postponed dependencies first.
    for decl in &decls {
        if let DeclValueView::Code { code } = decl.value().view() {
            let mut cs = Vec::new();
            let_const_names(code, &mut cs);
            for c in cs {
                let c = crate::compiler_ir::compiler::implemented_by_attr::get_implemented_by_q(
                    m.inner().env(),
                    c.clone(),
                )
                .get()
                .cloned()
                .unwrap_or(c);
                resume_compilation(m.inner_mut(), c, base_opts.clone())?;
            }
        }
    }
    let decls = crate::compiler::lcnf::basic::mark_rec_decls(
        Purity::Pure,
        lean_obj::LArray::from_vec(decls),
    );
    let manager = crate::compiler::lcnf::passes::get_pass_manager(m.inner_mut())?;
    let installed = crate::compiler::lcnf::passes::installers_applied(m.inner());
    let check = crate::data::data::options::get(
        m.inner().options(),
        crate::lean_globals::lean::compiler::options::COMPILER_CHECK.get(),
    );
    let decls = run_pass_manager_part(
        m,
        Purity::Pure,
        Purity::Pure,
        "compilation (LCNF base)",
        manager.base_passes().clone(),
        decls,
        &declared,
        check,
        installed,
    )?;
    let decls = run_pass_manager_part(
        m,
        Purity::Pure,
        Purity::Pure,
        "compilation (LCNF mono)",
        manager.mono_passes().clone(),
        decls,
        &declared,
        check,
        installed,
    )?;
    let split = name(&["Compiler", "splitSCC"]);
    let sccs = crate::core::rt::trace::with_trace_node(
        &mut CompilerTrace(m),
        &split,
        crate::core::rt::trace::default_trace_result,
        |_, _| Ok(crate::m!("Splitting up SCC")),
        |t| {
            let ds: Vec<Decl> = decls.iter().cloned().collect();
            crate::compiler::lcnf::split_scc::split_scc(t.0, &ds)
        },
        true,
        "",
    )?;
    for scc in sccs {
        let decls = run_pass_manager_part(
            m,
            Purity::Pure,
            Purity::Impure,
            "compilation (LCNF mono)",
            manager.mono_passes_no_lambda().clone(),
            lean_obj::LArray::from_vec(scc),
            &declared,
            check,
            installed,
        )?;
        let impure = manager.impure_passes().clone();
        with_phase(m, Phase::Impure, |m| -> Res<()> {
            let decls = run_pass_manager_part(
                m,
                Purity::Impure,
                Purity::Impure,
                "compilation (LCNF impure)",
                impure,
                decls,
                &declared,
                check,
                installed,
            )?;
            // spec 015 FR92 (DIFFERENCES.md): code that names one of two imported functions of a name is not made
            for decl in decls.iter() {
                let mut named = Vec::new();
                if let DeclValueView::Code { code } = decl.value().view() {
                    let_const_names(code, &mut named);
                }
                for f in &named {
                    let is_two = |env: &_| two_of_a_name::imported(env, f);
                    if let Some(two) = m.inner_mut().with_env_ref(is_two) {
                        return refuse(m, &two.to_string());
                    }
                }
            }
            let result = name(&["Compiler", "result"]);
            if is_tracing_enabled_for(m.inner(), &result) {
                for decl in decls.iter() {
                    let decl = crate::compiler::lcnf::internalize::normalize_fvar_ids(
                        m.inner_mut(),
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(
                            Purity::Impure as u8,
                        ),
                        decl.clone(),
                    )?;
                    let phase = crate::compiler::lcnf::compiler_m_ports::get_phase(m);
                    let body = crate::compiler::lcnf::pretty_printer::pp_decl_prime(
                        m.inner_mut(),
                        Purity::Impure,
                        decl.clone(),
                        phase,
                    )?;
                    let msg = crate::m!(
                        "size: ",
                        decl_size(Purity::Impure, &decl),
                        "\n",
                        crate::core::rt::message::of_format(body)
                    );
                    add_trace(&mut CompilerTrace(m), &result, msg)?;
                }
            }
            profileit_compiler(m, "compilation (IR)", move |m| {
                let ir = ir_to_ir(m.inner_mut(), &decls)?;
                ir_compile(m.inner_mut(), ir)?;
                Ok(Obj::boxed(0))
            })
            .map(drop)
        })?;
    }
    Ok(())
}

/// `resumeCompilation._lam_1` (src/Lean/Compiler/LCNF/Main.lean): `fun s => declNames.foldl
/// (·.erase) s` over `postponedCompileDeclsExt`'s `NameMap` state.
#[lean_obj::lean_export("Lean.Compiler.LCNF.resumeCompilation._lam_1", boxed)]
pub fn resume_compilation_lam_1(decl_names: &lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use slean_rt::containers::TreeMapExt as _;
    let names = lean_obj::LArray::<Name>::cast_ref(decl_names);
    let map =
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, lean_obj::Obj>::from_obj(s);
    names
        .iter()
        .fold(map, |m, n| {
            m.erase(slean_rt::containers::name::quick_cmp, n)
        })
        .into_obj()
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "main_decls/derived.rs"]
pub mod derived;
