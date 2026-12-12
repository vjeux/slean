//! The `CoreM` and `MetaM` dictionaries that generic Lean declarations take (`Monad`, `MonadEnv`,
//! `MonadError`, `MonadOptions`), built once (spec 002 FR16) from the monads' instances, so that a
//! port calls the generic declaration (ported or compiled) instead of a call-site specialization
//! that the all-Rust binary does not have (oracle's aux tracking, Dec 11). Added by elab-decl.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::exception::{Exception, MonadError, MonadErrorApi as _};
use lean_types::monad::{CoreM, MetaM};

/// `CoreM`'s `MonadError` (a class abbreviation): its `MonadExceptOf Exception`, `MonadRef` and
/// `AddErrorMessageContext` (from `AddMessageContext` and `Monad`) instances.
static CORE_MONAD_ERROR: lean_obj::LeanLazy<MonadError<Obj>> = lean_obj::LeanLazy::new(|| {
    use lean_calls::lean::core_m as c;
    MonadError::mk(
        c::INST_MONAD_EXCEPT_OF_EXCEPTION_CORE_M.get().clone(),
        c::INST_MONAD_REF_CORE_M.get().clone(),
        lean_calls::lean::exception::inst_add_error_message_context_of_add_message_context_of_monad::<
            Obj,
        >(
            c::INST_ADD_MESSAGE_CONTEXT_CORE_M.get().clone(),
            c::INST_MONAD_CORE_M.get().clone(),
        ),
    )
});

/// `MetaM`'s `MonadError`: `CoreM`'s exceptions and reference lifted through `MetaM`'s `StateRefT`
/// and `ReaderT` layers, `MetaM`'s message context.
static META_MONAD_ERROR: lean_obj::LeanLazy<MonadError<Obj>> = lean_obj::LeanLazy::new(|| {
    use lean_calls::init::control::state_ref as st;
    use lean_calls::init::prelude as p;
    use lean_calls::lean::core_m as c;
    let except = p::inst_monad_except_of::<Obj>(st::inst_monad_except_of::<Obj>(
        c::INST_MONAD_EXCEPT_OF_EXCEPTION_CORE_M.get().clone(),
    ));
    let core_ref = c::INST_MONAD_REF_CORE_M.get().clone();
    let st_ref = p::inst_monad_ref_of_monad_lift_of_monad_functor::<Obj, Obj>(
        st::inst_monad_lift(),
        st::inst_monad_functor(),
        core_ref,
    );
    let meta_ref = p::inst_monad_ref_of_monad_lift_of_monad_functor::<Obj, Obj>(
        p::inst_monad_lift(),
        p::inst_monad_functor(),
        st_ref,
    );
    MonadError::mk(
        except,
        meta_ref,
        lean_calls::lean::exception::inst_add_error_message_context_of_add_message_context_of_monad::<
            Obj,
        >(
            lean_calls::lean::meta::basic::INST_ADD_MESSAGE_CONTEXT_META_M
                .get()
                .clone(),
            lean_calls::lean::meta::basic::INST_MONAD_META_M
                .get()
                .clone(),
        ),
    )
});

/// `CoreM`'s `MonadError`.
pub fn core_monad_error() -> MonadError<Obj> {
    CORE_MONAD_ERROR.get().clone()
}

/// `MetaM`'s `MonadError`.
pub fn meta_monad_error() -> MonadError<Obj> {
    META_MONAD_ERROR.get().clone()
}

/// A `CoreM` action run.
pub fn run_core(m: &mut CoreM<'_>, action: Obj) -> Result<Obj, Exception> {
    Closure::cast_ref(&action)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// A `MetaM` action run.
pub fn run_meta(m: &mut MetaM<'_>, action: Obj) -> Result<Obj, Exception> {
    Closure::cast_ref(&action)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// `MonadLiftT m m` (`instMonadLiftT`, the reflexive lift), for generic declarations instantiated
/// at the monad they lift from (`MonadLiftT MetaM MetaM`, `MonadLiftT CoreM CoreM`).
pub fn lift_t_refl() -> lean_types::init::prelude::MonadLiftT<Obj, Obj> {
    lean_calls::init::prelude::inst_monad_lift_t::<Obj>()
}

/// `MonadControlT m m` from the monad's `Pure` (`instMonadControlTOfPure`).
fn control_t_refl(
    monad: &lean_types::init::prelude::Monad<Obj>,
) -> lean_types::init::control::basic::MonadControlT<Obj, Obj> {
    use lean_types::init::prelude::{ApplicativeApi as _, MonadApi as _};
    lean_calls::init::control::basic::inst_monad_control_t_of_pure::<Obj>(
        monad.to_applicative().to_pure().clone(),
    )
}

/// `MonadControlT MetaM MetaM`.
pub fn meta_control_t_refl() -> lean_types::init::control::basic::MonadControlT<Obj, Obj> {
    control_t_refl(lean_calls::lean::meta::basic::INST_MONAD_META_M.get())
}

/// `MonadControlT CoreM CoreM`.
pub fn core_control_t_refl() -> lean_types::init::control::basic::MonadControlT<Obj, Obj> {
    control_t_refl(lean_calls::lean::core_m::INST_MONAD_CORE_M.get())
}

/// `MetaM`'s instance of a class from `CoreM`'s, lifted through `MetaM`'s `StateRefT` and
/// `ReaderT` layers with the class's `...OfMonadLift` instance (`lift`).
fn meta_lifted<I: Value>(
    core: I,
    lift: impl Fn(lean_types::init::prelude::MonadLift<Obj>, I) -> I,
) -> I {
    let st = lift(
        lean_calls::init::control::state_ref::inst_monad_lift(),
        core,
    );
    lift(lean_calls::init::prelude::inst_monad_lift(), st)
}

/// `MetaM`'s `MonadResolveName` (`CoreM`'s, lifted).
pub fn meta_monad_resolve_name() -> lean_types::lean::resolve_name::MonadResolveName<Obj> {
    meta_lifted(
        lean_calls::lean::core_m::INST_MONAD_RESOLVE_NAME_CORE_M
            .get()
            .clone(),
        |l, i| {
            lean_calls::lean::resolve_name::inst_monad_resolve_name_of_monad_lift::<Obj, Obj>(l, i)
        },
    )
}

/// `MetaM`'s `MonadOptions` (`CoreM`'s, lifted).
pub fn meta_monad_options() -> lean_types::lean::data::options::MonadOptions<Obj> {
    meta_lifted(
        lean_calls::lean::core_m::INST_MONAD_OPTIONS_CORE_M
            .get()
            .clone(),
        |l, i| lean_calls::lean::data::options::inst_monad_options_of_monad_lift::<Obj, Obj>(l, i),
    )
}

/// `MetaM`'s `MonadLog` (`CoreM`'s, lifted).
pub fn meta_monad_log() -> lean_types::lean::log::MonadLog<Obj> {
    meta_lifted(
        lean_calls::lean::core_m::INST_MONAD_LOG_CORE_M
            .get()
            .clone(),
        |l, i| lean_calls::lean::log::inst_monad_log_of_monad_lift::<Obj, Obj>(l, i),
    )
}

/// `resolveGlobalName id enableLog` at `MetaM` (the generic declaration on `MetaM`'s
/// dictionaries; Lean source: src/Lean/ResolveName.lean).
pub fn resolve_global_name_meta(
    m: &mut MetaM<'_>,
    id: lean_types::init::prelude::Name,
    enable_log: bool,
) -> Result<
    lean_types::List<
        lean_types::Prod<lean_types::init::prelude::Name, lean_types::List<lean_obj::LString>>,
    >,
    Exception,
> {
    let action = lean_calls::lean::resolve_name::lean_resolve_global_name::<Obj>(
        lean_calls::lean::meta::basic::INST_MONAD_META_M
            .get()
            .clone(),
        meta_monad_resolve_name(),
        lean_calls::lean::meta::basic::INST_MONAD_ENV_META_M
            .get()
            .clone(),
        meta_monad_options(),
        meta_monad_log(),
        lean_calls::lean::meta::basic::INST_ADD_MESSAGE_CONTEXT_META_M
            .get()
            .clone(),
        id,
        enable_log,
    );
    run_meta(m, action).map(Value::from_obj)
}

/// `unresolveNameGlobalAvoidingLocals n₀ fullNames` at `MetaM` (the generic declaration on
/// `MetaM`'s dictionaries; Lean source: src/Lean/ResolveName.lean).
pub fn unresolve_name_global_avoiding_locals_meta(
    m: &mut MetaM<'_>,
    n: lean_types::init::prelude::Name,
    full_names: bool,
) -> Result<lean_types::init::prelude::Name, Exception> {
    let action = lean_calls::lean::resolve_name::unresolve_name_global_avoiding_locals::<Obj>(
        lean_calls::lean::meta::basic::INST_MONAD_META_M
            .get()
            .clone(),
        meta_monad_resolve_name(),
        lean_calls::lean::meta::basic::INST_MONAD_ENV_META_M
            .get()
            .clone(),
        meta_monad_options(),
        meta_monad_log(),
        lean_calls::lean::meta::basic::INST_ADD_MESSAGE_CONTEXT_META_M
            .get()
            .clone(),
        // `MonadLCtx` is its one field.
        lean_types::lean::local_context::MonadLCtx::from_obj(
            crate::inst_globals::inst_monad_lctx_meta_m().into_obj(),
        ),
        n,
        full_names,
    );
    run_meta(m, action).map(Value::from_obj)
}

/// `unresolveNameGlobalAvoidingLocals? n₀ fullNames` at `MetaM` (the generic declaration on
/// `MetaM`'s dictionaries; Lean source: src/Lean/ResolveName.lean).
pub fn unresolve_name_global_avoiding_locals_q_meta(
    m: &mut MetaM<'_>,
    n: lean_types::init::prelude::Name,
    full_names: bool,
) -> Result<lean_types::Option<lean_types::init::prelude::Name>, Exception> {
    let action = lean_calls::lean::resolve_name::unresolve_name_global_avoiding_locals_q::<Obj>(
        lean_calls::lean::meta::basic::INST_MONAD_META_M
            .get()
            .clone(),
        meta_monad_resolve_name(),
        lean_calls::lean::meta::basic::INST_MONAD_ENV_META_M
            .get()
            .clone(),
        meta_monad_options(),
        meta_monad_log(),
        lean_calls::lean::meta::basic::INST_ADD_MESSAGE_CONTEXT_META_M
            .get()
            .clone(),
        // `MonadLCtx` is its one field.
        lean_types::lean::local_context::MonadLCtx::from_obj(
            crate::inst_globals::inst_monad_lctx_meta_m().into_obj(),
        ),
        n,
        full_names,
    );
    run_meta(m, action).map(Value::from_obj)
}

/// `instantiateMVarDeclMVars mvarId` at `MetaM` (the generic declaration on `MetaM`'s
/// dictionaries; Lean source: src/Lean/MetavarContext.lean).
pub fn instantiate_mvar_decl_mvars_meta(
    m: &mut MetaM<'_>,
    mvar_id: lean_types::lean::expr::MVarId,
) -> Result<(), Exception> {
    let action = lean_calls::lean::metavar_context::instantiate_m_var_decl_m_vars::<Obj>(
        lean_calls::lean::meta::basic::INST_MONAD_META_M
            .get()
            .clone(),
        crate::inst_globals::inst_monad_mctx_meta_m(),
        mvar_id,
    );
    run_meta(m, action).map(drop)
}

/// `resolveGlobalConst stx` at `MetaM` (the generic declaration on `MetaM`'s dictionaries; Lean
/// source: src/Lean/ResolveName.lean).
pub fn resolve_global_const_meta(
    m: &mut MetaM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> Result<lean_types::List<lean_types::init::prelude::Name>, Exception> {
    let action = lean_calls::lean::resolve_name::resolve_global_const::<Obj>(
        lean_calls::lean::meta::basic::INST_MONAD_META_M
            .get()
            .clone(),
        meta_monad_resolve_name(),
        lean_calls::lean::meta::basic::INST_MONAD_ENV_META_M
            .get()
            .clone(),
        meta_monad_options(),
        meta_monad_log(),
        lean_calls::lean::meta::basic::INST_ADD_MESSAGE_CONTEXT_META_M
            .get()
            .clone(),
        meta_monad_error(),
        stx,
    );
    run_meta(m, action).map(Value::from_obj)
}

/// `MetaM`'s `MonadFileMap` (its lifted `MonadLog`'s parent instance).
pub fn meta_monad_file_map() -> lean_types::lean::data::position::MonadFileMap<Obj> {
    use lean_types::lean::log::MonadLogApi as _;
    meta_monad_log().to_monad_file_map().clone()
}

/// `addDeclarationRangesFromSyntax declName rangeStx selectionRangeStx` at `MetaM` (the generic
/// declaration on `MetaM`'s dictionaries; Lean source: src/Lean/Elab/DeclarationRange.lean).
pub fn add_declaration_ranges_from_syntax_meta(
    m: &mut MetaM<'_>,
    decl_name: lean_types::init::prelude::Name,
    range_stx: &lean_types::init::prelude::Syntax,
    selection_range_stx: lean_types::init::prelude::Syntax,
) -> Result<(), Exception> {
    add_declaration_ranges_from_syntax(m, decl_name, range_stx, &selection_range_stx);
    Ok(())
}

/// `addDeclarationRangesForBuiltin declName modsStx declStx` at `MetaM` (the generic declaration
/// on `MetaM`'s dictionaries).
pub fn add_declaration_ranges_for_builtin_meta(
    m: &mut MetaM<'_>,
    decl_name: lean_types::init::prelude::Name,
    mods_stx: lean_types::init::prelude::TSyntax,
    decl_stx: lean_types::init::prelude::Syntax,
) -> Result<(), Exception> {
    add_declaration_ranges_for_builtin(
        m,
        decl_name,
        lean_types::init::prelude::Syntax::from_obj(mods_stx.into_obj()),
        decl_stx,
    );
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Declaration ranges (Lean/Elab/DeclarationRange.lean's `getDeclarationRange?`,
// `addDeclarationRangesFromSyntax`, `addDeclarationRangesForBuiltin`; Lean/DeclarationRange.lean's
// `addDeclarationRanges`) over each monad's `MonadEnv` and `MonadFileMap`.

/// The environment and file map the declaration-range declarations read and write.
pub trait DeclRangeM {
    /// `getEnv`.
    fn decl_range_env(&mut self) -> lean_types::lean::environment::LeanEnvironment;
    /// `modifyEnv fun _ => env` (each monad's: MetaM's also clears its caches).
    fn decl_range_set_env(&mut self, env: lean_types::lean::environment::LeanEnvironment);
    /// `getFileMap`.
    fn decl_range_file_map(&mut self) -> lean_types::lean::data::position::FileMap;
}

impl DeclRangeM for CoreM<'_> {
    fn decl_range_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        use lean_types::lean::core_m::StateApi as _;
        self.with_state(|s| s.env().clone())
    }
    fn decl_range_set_env(&mut self, env: lean_types::lean::environment::LeanEnvironment) {
        slean_core::rt::core_m::CoreOps::modify_env(self, |_| env);
    }
    fn decl_range_file_map(&mut self) -> lean_types::lean::data::position::FileMap {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.ctx().to_cold().file_map().clone()
    }
}

impl DeclRangeM for MetaM<'_> {
    fn decl_range_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        self.inner_mut().decl_range_env()
    }
    fn decl_range_set_env(&mut self, env: lean_types::lean::environment::LeanEnvironment) {
        crate::imports::meta_modify_env(self, |_| env);
    }
    fn decl_range_file_map(&mut self) -> lean_types::lean::data::position::FileMap {
        self.inner_mut().decl_range_file_map()
    }
}

/// `getDeclarationRange? stx`: the range of `stx` in the file, if it has one.
pub fn get_declaration_range_q<M: DeclRangeM>(
    m: &mut M,
    stx: &lean_types::init::prelude::Syntax,
) -> lean_types::Option<lean_types::lean::data::declaration_range::DeclarationRange> {
    use lean_types::OptionApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let Some(range) = lean_calls::lean::syntax::syntax_get_range_q(stx, false)
        .get()
        .cloned()
    else {
        return lean_types::Option::none();
    };
    let file_map = m.decl_range_file_map();
    lean_types::Option::some(lean_calls::lean::data::lsp::utf16::of_string_positions(
        file_map,
        range.start(),
        range.stop(),
    ))
}

/// `addDeclarationRanges declName declRanges`: the first ranges recorded for a name stay.
pub fn add_declaration_ranges<M: DeclRangeM>(
    m: &mut M,
    decl_name: lean_types::init::prelude::Name,
    ranges: lean_types::lean::data::declaration_range::DeclarationRanges,
) {
    use lean_types::init::prelude::NameApi as _;
    use lean_types::lean::environment::AsyncModeApi as _;
    if lean_calls::init::prelude::name_beq(
        &decl_name,
        &lean_types::init::prelude::Name::anonymous(),
    ) {
        return;
    }
    let env = m.decl_range_env();
    let ext = lean_calls::lean::declaration_range::DECL_RANGE_EXT.get();
    let default = lean_types::init::prelude::Inhabited::from_obj(
        lean_calls::lean::data::declaration_range::INST_INHABITED_DECLARATION_RANGES_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    if lean_calls::lean::env_extension::contains(
        default,
        ext,
        env.clone(),
        decl_name.clone(),
        &lean_types::lean::environment::AsyncMode::local(),
    ) {
        return;
    }
    let env = lean_calls::lean::env_extension::insert(ext.clone(), env, decl_name, ranges, false);
    m.decl_range_set_env(env);
}

/// `addDeclarationRangesFromSyntax declName rangeStx selectionRangeStx`: nothing when `rangeStx`
/// has no range (partial syntax); the selection range defaults to the range.
pub fn add_declaration_ranges_from_syntax<M: DeclRangeM>(
    m: &mut M,
    decl_name: lean_types::init::prelude::Name,
    range_stx: &lean_types::init::prelude::Syntax,
    selection_range_stx: &lean_types::init::prelude::Syntax,
) {
    use lean_types::OptionApi as _;
    use lean_types::lean::data::declaration_range::{DeclarationRanges, DeclarationRangesApi as _};
    let Some(range) = get_declaration_range_q(m, range_stx).get().cloned() else {
        return;
    };
    let selection = get_declaration_range_q(m, selection_range_stx)
        .get()
        .cloned()
        .unwrap_or_else(|| range.clone());
    add_declaration_ranges(m, decl_name, DeclarationRanges::mk(range, selection));
}

/// `addDeclarationRangesForBuiltin declName modsStx declStx`: nothing for `example`; the
/// modifiers and the declaration's range, its name's (or keyword's) as the selection range
/// (`getDeclarationSelectionRef`).
pub fn add_declaration_ranges_for_builtin<M: DeclRangeM>(
    m: &mut M,
    decl_name: lean_types::init::prelude::Name,
    mods_stx: lean_types::init::prelude::Syntax,
    decl_stx: lean_types::init::prelude::Syntax,
) {
    let example = lean_calls::init::prelude::mk_str4(
        lean_obj::LString::new("Lean"),
        lean_obj::LString::new("Parser"),
        lean_obj::LString::new("Command"),
        lean_obj::LString::new("example"),
    );
    if lean_calls::init::prelude::name_beq(
        &lean_calls::init::prelude::get_kind(decl_stx.clone()),
        &example,
    ) {
        return;
    }
    let stx = lean_calls::init::prelude::mk_null_node(lean_obj::LArray::from_vec(vec![
        mods_stx,
        decl_stx.clone(),
    ]));
    let sel = lean_calls::lean::elab::declaration_range::get_declaration_selection_ref(decl_stx);
    add_declaration_ranges_from_syntax(m, decl_name, &stx, &sel);
}
