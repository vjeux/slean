//! Port of part of `Lean.Compiler.LCNF.Main` (`src/Lean/Compiler/LCNF/Main.lean`, Copyright Lean
//! FRO, Apache 2.0) on lean-obj's safe API: which declarations get code (`shouldGenerateCode`) and
//! the `main` type check (`isValidMainType`).

use lean_containers::smap::SMapExt;
use lean_obj::{LString, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;

type Res<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    fn is_extern(env: LeanEnvironment, n: Name) -> bool = "l_Lean_isExtern";
}

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(core: &mut CoreM<'_>, f: impl FnOnce(&mut MetaM<'_>) -> Res<T>) -> Res<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = lean_calls::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = lean_calls::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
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
        let info = crate::lcnf::types::get_const_info(mm, decl_name.clone())?;
        let ty = lean_calls::lean::declaration::r_type(&info);
        if lean_calls::lean::meta::infer_type::is_prop(mm, ty.clone())? {
            return Ok(true);
        }
        lean_calls::lean::meta::infer_type::is_type_former_type(mm, ty)
    })?;
    if irrelevant {
        return Ok(false);
    }
    let env = m.env().clone();
    if is_extern(env.clone(), decl_name.clone()) {
        return Ok(true);
    }
    let constants = lean_calls::lean::environment::constants(env.clone());
    let Some(info) = constants.find(decl_name).cloned() else {
        return Ok(false);
    };
    if !lean_calls::lean::declaration::has_value(&info, true) {
        return Ok(false);
    }
    if lean_calls::lean::compiler::inline_attrs::has_macro_inline_attribute(
        env.clone(),
        decl_name.clone(),
    ) {
        return Ok(false);
    }
    if lean_calls::lean::compiler::implemented_by_attr::get_implemented_by_q(
        env.clone(),
        decl_name.clone(),
    )
    .get()
    .is_some()
    {
        return Ok(false);
    }
    if lean_calls::lean::meta::r#match::matcher_info::is_matcher_core(
        env.clone(),
        decl_name.clone(),
    ) {
        return Ok(false);
    }
    if lean_calls::lean::meta::r#match::matcher_info::is_matcher_like_core(
        env.clone(),
        decl_name.clone(),
    ) {
        return Ok(false);
    }
    if lean_calls::lean::aux_recursor::is_cases_on_like(env, decl_name.clone()) {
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

/// Port entries of `Lean.Compiler.LCNF.Main`.
pub mod entries {
    use super::*;

    /// `shouldGenerateCode`.
    pub fn should_generate_code(m: &mut CoreM<'_>, decl_name: Name) -> Res<bool> {
        super::should_generate_code(m, &decl_name)
    }
    /// `isValidMainType`.
    pub fn is_valid_main_type(ty: &Expr) -> bool {
        super::is_valid_main_type(ty)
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
            let n = crate::lcnf::basic::code_size(pu, code);
            n.to_u64().map_or(usize::MAX, |n| n as usize)
        }
        _ => 0,
    }
}

/// `checkpoint stepName decls shouldCheck` (src/Lean/Compiler/LCNF/Main.lean): each
/// declaration's `Compiler.stat` trace, its `Compiler ++ stepName` trace (normalized unless
/// `compiler.traceUnnormalized`), and its check, under `pp.motives.pi false` when tracing or
/// checking.
pub fn checkpoint(
    m: &mut lean_types::monad::CompilerM<'_>,
    pu: lean_types::lean::compiler::lcnf::basic::Purity,
    step_name: Name,
    decls: &lean_obj::LArray<lean_types::lean::compiler::lcnf::basic::Decl>,
    should_check: bool,
) -> Res<()> {
    use crate::lcnf::compiler_m::CompilerTrace;
    use lean_types::lean::compiler::lcnf::basic::DeclApi as _;
    use slean_core::rt::trace::{add_trace, is_tracing_enabled_for};
    let cls = lean_calls::init::prelude::name_append(name(&["Compiler"]), step_name);
    let should_trace = is_tracing_enabled_for(m.inner(), &cls);
    let go = |m: &mut lean_types::monad::CompilerM<'_>| -> Res<()> {
        let stat = name(&["Compiler", "stat"]);
        for decl in decls.iter() {
            if is_tracing_enabled_for(m.inner(), &stat) {
                let msg = slean_core::m!(
                    decl.to_signature().name().clone(),
                    " : ",
                    decl_size(pu, decl)
                );
                add_trace(&mut CompilerTrace(m), &stat, msg)?;
            }
            if should_trace {
                let unnormalized = slean_core::rt::options::get_bool(
                    m.inner().options(),
                    &name(&["compiler", "traceUnnormalized"]),
                    false,
                );
                let body = if unnormalized {
                    crate::lcnf::pretty_printer::pp_decl(m, pu, decl)?
                } else {
                    let phase = crate::lcnf::compiler_m_ports::get_phase(m);
                    lean_calls::lean::compiler::lcnf::pretty_printer::pp_decl_prime(
                        m.inner_mut(),
                        pu as u8,
                        decl.clone(),
                        phase as u8,
                    )?
                };
                let msg = slean_core::m!(
                    "size: ",
                    decl_size(pu, decl),
                    "\n",
                    slean_core::rt::message::of_format(body)
                );
                add_trace(&mut CompilerTrace(m), &cls, msg)?;
            }
            if should_check {
                crate::lcnf::check::decl_check(m, pu, decl)?;
            }
        }
        Ok(())
    };
    if should_trace || should_check {
        let motives = name(&["pp", "motives", "pi"]);
        crate::lcnf::types::with_options_compiler(
            m,
            |opts| lean_calls::lean::data::options::set_bool(opts, motives.clone(), false),
            go,
        )
    } else {
        go(m)
    }
}

/// Port entries of src/Lean/Compiler/LCNF/Main.lean's driver.
pub mod driver_entries {
    use super::*;

    /// `main`.
    pub fn main(
        m: &mut CoreM<'_>,
        decl_names: lean_obj::LArray<Name>,
        base_opts: lean_types::lean::data::options::Options,
    ) -> Res<()> {
        super::main(m, decl_names, base_opts)
    }

    /// `resumeCompilation`.
    pub fn resume_compilation(
        m: &mut CoreM<'_>,
        decl_name: Name,
        base_opts: lean_types::lean::data::options::Options,
    ) -> Res<()> {
        super::resume_compilation(m, decl_name, base_opts)
    }

    /// `checkpoint`.
    pub fn checkpoint(
        m: &mut lean_types::monad::CompilerM<'_>,
        pu: lean_types::lean::compiler::lcnf::basic::Purity,
        step_name: Name,
        decls: &lean_obj::LArray<lean_types::lean::compiler::lcnf::basic::Decl>,
        should_check: bool,
    ) -> Res<()> {
        super::checkpoint(m, pu, step_name, decls, should_check)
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
    use lean_containers::name::quick_cmp;
    use lean_containers::tree_map::TreeMapExt as _;
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::main::{
        PostponedCompileDecls, PostponedCompileDeclsApi as _,
    };
    use lean_types::lean::exception::ExceptionView;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_core::rt::trace::TraceM as _;
    let ext = lean_calls::lean::compiler::lcnf::main::POSTPONED_COMPILE_DECLS_EXT.get();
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
    let st: Obj = lean_calls::lean::env_extension::get_state(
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
    let keep_base = lean_obj::closure::Closure::from_fn_with(vec![], 3, |_, a| a[1].clone());
    let opts = lean_calls::lean::data::options::merge_by(
        keep_base.into_obj(),
        base_opts.clone(),
        decls.options().clone(),
    );
    let opts = lean_calls::lean::data::options::set_bool(
        opts,
        name(&["compiler", "postponeCompile"]),
        false,
    );
    let erase = resume_erase_closure(decl_names.clone());
    let ext2 = ext.clone();
    m.modify_env(move |env| {
        lean_calls::lean::env_extension::modify_state(ext2, env, erase.into_obj())
    });
    // `withOptions (fun _ => opts) <| Core.prependError m!"Failed to compile `{declName}`" do
    // (← compileDeclsRef.get) decls.declNames baseOpts`
    m.with_options_unrestricted(
        move |_| opts,
        move |m| {
            let f = lean_obj::closure::Closure::from_obj(st_ref_get_c(
                lean_calls::lean::core_m::COMPILE_DECLS_REF.get(),
            ));
            match f.call(m, vec![decl_names.into_obj(), base_opts.into_obj()]) {
                Ok(_) => Ok(()),
                Err(e) => {
                    let e = Exception::from_obj(e);
                    if let ExceptionView::Error { r#ref, msg } = e.view() {
                        let prefix = slean_core::m!("Failed to compile `", decl_name, "`");
                        let msg =
                            slean_core::m!(prefix, slean_core::rt::message::indent_d(msg.clone()));
                        let msg = m.add_message_context(msg)?;
                        return Err(Exception::error(r#ref.clone(), msg));
                    }
                    Err(e)
                }
            }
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
    use lean_containers::hash_map::HashMapExt as _;
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::compiler::lcnf::compiler_m::{
        Context, ContextApi as _, State, StateApi as _,
    };
    use lean_types::lean::compiler::lcnf::l_ctx::{LCtx, LCtxApi as _};
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    let config = crate::lcnf::public_decls_ext::to_config_options(core.options());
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
        x(&mut m3)
    });
    r
}

/// `main declNames baseOpts` (src/Lean/Compiler/LCNF/Main.lean): `PassManager.run` in
/// `CompilerM`, under a `Compiler` trace node `compiling: {declNames}`.
pub fn main(
    m: &mut CoreM<'_>,
    decl_names: lean_obj::LArray<Name>,
    base_opts: lean_types::lean::data::options::Options,
) -> Res<()> {
    let cls = name(&["Compiler"]);
    let names = decl_names.clone();
    slean_core::rt::trace::with_trace_node(
        m,
        &cls,
        slean_core::rt::trace::default_trace_result,
        move |_, _| {
            use slean_core::rt::message::ToMessageData as _;
            let msgs: Vec<_> = names.iter().map(|n| n.to_message_data()).collect();
            Ok(slean_core::m!(
                "compiling: ",
                slean_core::rt::message::of_list(lean_types::List::from_vec(msgs))
            ))
        },
        move |m| {
            compiler_m_run(
                m,
                lean_types::lean::compiler::lcnf::compiler_m::Phase::Base,
                |cm| {
                    lean_calls::lean::compiler::lcnf::main::run(cm, &decl_names, base_opts)
                        .map(drop)
                },
            )
        },
        true,
        "",
    )
}
