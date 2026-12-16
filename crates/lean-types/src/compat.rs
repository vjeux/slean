//! Thin compile-time version adapters for core Lean/Lake representation changes across
//! `v4.33`–`v4.37` (spec 036 FR4).
//!
//! Each helper encapsulates a layout break in one place so porting crates stay free of scattered
//! `#[cfg]` blocks and pay zero runtime overhead on hot paths.

use crate::init::prelude::{Name, NameApi as _};
use crate::lean::core_m::{Cold as CoreCold, Context as CoreContext, ContextApi as _};
use crate::lean::data::options::{MonadOptions, MonadOptionsApi as _};
use crate::lean::environment::{EnvironmentHeader, EnvironmentHeaderApi as _};
use lean_obj::{LArray, Obj};

/// `OptionFlags.diag` bit (`Lean/CoreM.lean`, >= v4.36).
pub const OPTION_FLAG_DIAG: u16 = 0x200;

/// `header.moduleNames[idx]!` (`EnvironmentHeader.moduleNames` was a computed `def` over
/// `header.modules` in <= v4.35 and became a struct field in v4.36; spec 036 FR4).
#[inline]
pub fn env_header_module_name(header: &EnvironmentHeader, idx: usize) -> Name {
    slean_version::if_else_ge_4_36!({
        {
            header
                .module_names()
                .get(idx)
                .cloned()
                .unwrap_or_else(Name::anonymous)
        }
    } else {
        {
            use crate::lean::environment::EffectiveImportApi as _;
            use crate::lean::setup::ImportApi as _;
            header
                .modules()
                .get(idx)
                .map(|m| m.to_import().module().clone())
                .unwrap_or_else(Name::anonymous)
        }
    })
}

/// `header.moduleNames` as an `Array Name` (spec 036 FR4).
#[inline]
pub fn env_header_module_names(header: &EnvironmentHeader) -> LArray<Name> {
    slean_version::if_else_ge_4_36!({
        header.module_names().clone()
    } else {
        {
            use crate::lean::environment::EffectiveImportApi as _;
            use crate::lean::setup::ImportApi as _;
            let mut out = LArray::with_capacity(header.modules().len());
            for m in header.modules().iter() {
                out = out.push(m.to_import().module().clone());
            }
            out
        }
    })
}

/// `ctx.diag` (<= v4.35) or `(ctx.optionFlags &&& OptionFlags.diag) != 0` (>= v4.36)
/// (spec 036 FR4).
#[inline]
pub fn core_ctx_is_diag(ctx: &CoreContext) -> bool {
    slean_version::if_else_ge_4_36!({
        ctx.option_flags() & OPTION_FLAG_DIAG != 0
    } else {
        ctx.diag()
    })
}

/// Update `Core.Context`'s cold subobject and diagnostics flag/option-flags in one call
/// Construct `Lean.Core.Cold` (>= v4.35) or a flat `Lean.Core.Context` carrying the cold fields
/// (<= v4.34, before `Core.Cold` was split out; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn core_cold_mk(
    file_name: lean_obj::LString,
    file_map: crate::lean::data::position::FileMap,
    options: crate::lean::data::options::Options,
    max_rec_depth: lean_obj::Nat,
    curr_namespace: Name,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
    init_heartbeats: lean_obj::Nat,
    max_heartbeats: lean_obj::Nat,
    quot_context: Name,
    curr_macro_scope: lean_obj::Nat,
    cancel_tk_q: crate::Option<crate::init::system::cancel_token::CancelToken>,
    inherited_trace_options: crate::lean_std::data::hash_set::basic::HashSet<Name>,
) -> CoreCold {
    slean_version::if_else_ge_4_35!({
        {
            use crate::lean::core_m::ColdApi as _;
            CoreCold::mk(
                file_name,
                file_map,
                options,
                max_rec_depth,
                curr_namespace,
                open_decls,
                init_heartbeats,
                max_heartbeats,
                quot_context,
                curr_macro_scope,
                cancel_tk_q,
                inherited_trace_options,
            )
        }
    } else {
        {
            use crate::init::prelude::{Syntax, SyntaxApi as _};
            CoreContext::mk(
                file_name,
                file_map,
                options,
                lean_obj::Nat::small(0),
                max_rec_depth,
                Syntax::missing(),
                curr_namespace,
                open_decls,
                init_heartbeats,
                max_heartbeats,
                quot_context,
                curr_macro_scope,
                false,
                cancel_tk_q,
                false,
                inherited_trace_options,
            )
        }
    })
}

/// Update `Core.Context`'s cold part and diagnostics/options flags (v4.33–v4.37; spec 036 FR4).
#[inline]
pub fn core_ctx_with_cold_and_diag(
    ctx: CoreContext,
    cold: CoreCold,
    diag: bool,
    option_flags: u16,
) -> CoreContext {
    let _ = (diag, option_flags);
    slean_version::if_else_ge_4_36!({
        ctx.with_to_cold(cold).with_option_flags(option_flags)
    } else {
        ctx.with_to_cold(cold).with_diag(diag)
    })
}

/// Construct `Lean.MonadOptions` (unboxed 1-field `getOptions` in <= v4.35, boxed 2-field
/// `(getOptions, getOptionsUnrestricted)` in >= v4.36; spec 036 FR4).
#[inline]
pub fn monad_options_mk(get_options: Obj, get_options_unrestricted: Obj) -> MonadOptions<Obj> {
    let _ = &get_options_unrestricted;
    slean_version::if_else_ge_4_36!({
        MonadOptions::mk(get_options, get_options_unrestricted)
    } else {
        MonadOptions::mk(get_options)
    })
}

/// `inst.getOptionsUnrestricted` (>= v4.36) or `inst.getOptions` (<= v4.35) (spec 036 FR4).
#[inline]
pub fn monad_options_get_unrestricted(inst: &MonadOptions<Obj>) -> &Obj {
    slean_version::if_else_ge_4_36!({
        inst.get_options_unrestricted()
    } else {
        inst.get_options()
    })
}

/// Construct `Lean.SimplePersistentEnvExtensionDescr` (drops `log_writes` in <= v4.35; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn simple_persistent_env_ext_descr_mk<T0: lean_obj::Value, T1: lean_obj::Value>(
    name: Name,
    add_entry_fn: Obj,
    add_imported_fn: Obj,
    to_array_fn: Obj,
    export_entries_fn_ex_q: crate::Option<Obj>,
    async_mode: crate::lean::environment::AsyncMode,
    replay_q: crate::Option<Obj>,
    log_writes: bool,
) -> crate::lean::env_extension::SimplePersistentEnvExtensionDescr<T0, T1> {
    use crate::lean::env_extension::{
        SimplePersistentEnvExtensionDescr, SimplePersistentEnvExtensionDescrApi as _,
    };
    let _ = log_writes;
    slean_version::if_else_ge_4_36!({
        SimplePersistentEnvExtensionDescr::mk(
            name,
            add_entry_fn,
            add_imported_fn,
            to_array_fn,
            export_entries_fn_ex_q,
            async_mode,
            replay_q,
            log_writes,
        )
    } else {
        SimplePersistentEnvExtensionDescr::mk(
            name,
            add_entry_fn,
            add_imported_fn,
            to_array_fn,
            export_entries_fn_ex_q,
            async_mode,
            replay_q,
        )
    })
}

/// Construct `Lean.PersistentEnvExtensionDescrCore` (drops `track_gen` and `log_writes` in <= v4.35;
/// spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn persistent_env_ext_descr_core_mk<
    T0: lean_obj::Value,
    T1: lean_obj::Value,
    T2: lean_obj::Value,
>(
    name: Name,
    mk_initial: Obj,
    add_imported_fn: Obj,
    add_entry_fn: Obj,
    export_entries_fn_ex: Obj,
    stats_fn: Obj,
    async_mode: crate::lean::environment::AsyncMode,
    replay_q: crate::Option<Obj>,
    track_gen: bool,
    log_writes: bool,
) -> crate::lean::environment::PersistentEnvExtensionDescrCore<T0, T1, T2> {
    use crate::lean::environment::{
        PersistentEnvExtensionDescrCore, PersistentEnvExtensionDescrCoreApi as _,
    };
    let _ = (track_gen, log_writes);
    slean_version::if_else_ge_4_36!({
        PersistentEnvExtensionDescrCore::mk(
            name,
            mk_initial,
            add_imported_fn,
            add_entry_fn,
            export_entries_fn_ex,
            stats_fn,
            async_mode,
            replay_q,
            track_gen,
            log_writes,
        )
    } else {
        PersistentEnvExtensionDescrCore::mk(
            name,
            mk_initial,
            add_imported_fn,
            add_entry_fn,
            export_entries_fn_ex,
            stats_fn,
            async_mode,
            replay_q,
        )
    })
}

/// Construct `Lean.ScopedEnvExtension.State` (drops `scope_changed` and `scope_changed_decls` in
/// <= v4.35; spec 036 FR4).
#[inline]
pub fn scoped_state_mk<T0: lean_obj::Value>(
    state: T0,
    active_scopes: crate::lean_std::data::tree_set::basic::TreeSet<Name>,
    delimits_local: bool,
    scope_changed: bool,
    scope_changed_decls: LArray<Name>,
) -> crate::lean::scoped_env_extension::State<T0> {
    use crate::lean::scoped_env_extension::{State, StateApi as _};
    let _ = (scope_changed, &scope_changed_decls);
    slean_version::if_else_ge_4_36!({
        State::mk(
            state,
            active_scopes,
            delimits_local,
            scope_changed,
            scope_changed_decls,
        )
    } else {
        State::mk(state, active_scopes, delimits_local)
    })
}

/// Construct `Lean.SimpleScopedEnvExtension.Descr` (drops `track_gen`, `log_writes`, `entry_decl_q`
/// in <= v4.35; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn simple_scoped_env_ext_descr_mk<T0: lean_obj::Value, T1: lean_obj::Value>(
    name: Name,
    add_entry: Obj,
    initial: T1,
    finalize_import: Obj,
    export_entry_q: Obj,
    track_gen: bool,
    log_writes: bool,
    entry_decl_q: crate::Option<Obj>,
) -> crate::lean::scoped_env_extension::SimpleScopedEnvExtensionDescr<T0, T1> {
    use crate::lean::scoped_env_extension::{
        SimpleScopedEnvExtensionDescr, SimpleScopedEnvExtensionDescrApi as _,
    };
    let _ = (track_gen, log_writes, &entry_decl_q);
    slean_version::if_else_ge_4_37!({
        {
            let add_imported_entry = add_entry.clone();
            let import_globals = simple_add_imported_globals(
                lean_obj::Value::into_obj(initial.clone()),
                add_imported_entry.clone(),
            );
            SimpleScopedEnvExtensionDescr::mk(
                name,
                add_entry,
                add_imported_entry,
                initial,
                finalize_import,
                export_entry_q,
                track_gen,
                log_writes,
                entry_decl_q,
                import_globals,
            )
        }
    } else {
        slean_version::if_else_ge_4_36!({
            SimpleScopedEnvExtensionDescr::mk(
                name,
                add_entry,
                initial,
                finalize_import,
                export_entry_q,
                track_gen,
                log_writes,
                entry_decl_q,
            )
        } else {
            SimpleScopedEnvExtensionDescr::mk(name, add_entry, initial, finalize_import, export_entry_q)
        })
    })
}

/// v4.37's default `SimpleScopedEnvExtension.Descr.importGlobals`, `addImportedGlobals (pure
/// initial) (fun _ a => pure a) addImportedEntry` (src/Lean/ScopedEnvExtension.lean): the
/// `ImportM σ` closure `fun as ctx w => …` that starts from `initial` and adds each imported
/// module's global entries in module order with `addImportedEntry`.
#[allow(dead_code)]
fn simple_add_imported_globals(initial: Obj, add_imported_entry: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_obj::closure::{Closure, est_out};
    Closure::from_fn_with(vec![initial, add_imported_entry], 3, |c, a| {
        let add = Closure::cast_ref(&c[1]);
        let mut s = c[0].clone();
        for m in LArray::<Obj>::cast_ref(&a[0]).iter() {
            for e in LArray::<Obj>::cast_ref(m).iter() {
                let ec = e.ctor().expect("a ScopedEnvExtension.Entry");
                // `Entry.global a` is constructor 0, `Entry.scoped ns a` 1.
                if ec.tag() == 0 {
                    s = add.apply2(s, ec.field(0).clone());
                }
            }
        }
        est_out(Ok(s))
    })
    .into_obj()
}

/// v4.37's default `ScopedEnvExtension.Descr.importGlobals`, `addImportedGlobals mkInitial
/// ofOLeanEntry addImportedEntry` (src/Lean/ScopedEnvExtension.lean), built as compiled Lean builds
/// it: the compiled `addImportedGlobals` applied to its three erased types and those three fields.
/// A closure over compiled code is what a compacted region (an `--incr-save` snapshot, an import
/// image) can hold, where a Rust closure's boxed state is an external object it refuses: the
/// descriptor lives in the environment's extensions, which every snapshot reaches.
#[allow(dead_code)]
fn add_imported_globals(mk_initial: Obj, of_o_lean_entry: Obj, add_imported_entry: Obj) -> Obj {
    slean_version::if_else_ge_4_37!({
        lean_obj::Value::into_obj(add_imported_globals_pap(
            Obj::boxed(0),
            Obj::boxed(0),
            Obj::boxed(0),
            mk_initial,
            of_o_lean_entry,
            add_imported_entry,
        ))
    } else {
        {
            let _ = (mk_initial, of_o_lean_entry, add_imported_entry);
            unreachable!("a v4.37 descriptor field")
        }
    })
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        pap fn add_imported_globals_pap(
            sigma: Obj,
            alpha: Obj,
            beta: Obj,
            mk_initial: Obj,
            of_o_lean_entry: Obj,
            add_imported_entry: Obj,
        ) -> lean_obj::closure::Closure = "l_Lean_ScopedEnvExtension_addImportedGlobals___boxed" / 9;
            }
}

/// Construct `Lean.Environment` (drops v4.36 dep-recording fields in <= v4.35; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn lean_env_mk(
    base: crate::lean::environment::VisibilityMap<crate::lean::environment::KernelEnvironment>,
    server_base_exts: LArray<Obj>,
    checked: crate::Task<crate::lean::environment::KernelEnvironment>,
    async_consts_map: crate::lean::environment::VisibilityMap<
        crate::lean::environment::AsyncConsts,
    >,
    async_ctx_q: crate::Option<crate::lean::environment::AsyncContext>,
    import_realization_ctx_q: crate::Option<crate::lean::environment::RealizationContext>,
    local_realization_ctx_map: Obj,
    all_realizations: crate::Task<Obj>,
    is_exporting: bool,
    is_recording_deps: bool,
    synth_cache_raw_q: crate::Option<crate::init::core::NonScalar>,
    decl_change_log: Obj,
    recording_const_gen: lean_obj::Nat,
    const_added_gens: Obj,
    const_gen: lean_obj::Nat,
) -> crate::lean::environment::LeanEnvironment {
    use crate::lean::environment::{LeanEnvironment, LeanEnvironmentApi as _};
    let _ = (
        is_recording_deps,
        &synth_cache_raw_q,
        &decl_change_log,
        &recording_const_gen,
        &const_added_gens,
        &const_gen,
    );
    slean_version::if_else_ge_4_36!({
        LeanEnvironment::mk(
            base,
            server_base_exts,
            checked,
            async_consts_map,
            async_ctx_q,
            import_realization_ctx_q,
            local_realization_ctx_map,
            all_realizations,
            is_exporting,
            is_recording_deps,
            synth_cache_raw_q,
            lean_obj::Value::from_obj(decl_change_log),
            recording_const_gen,
            const_added_gens,
            const_gen,
        )
    } else {
        LeanEnvironment::mk(
            base,
            server_base_exts,
            checked,
            async_consts_map,
            async_ctx_q,
            import_realization_ctx_q,
            local_realization_ctx_map,
            all_realizations,
            is_exporting,
        )
    })
}

/// Construct `Lean.ScopedEnvExtension.Descr` (drops `track_gen`, `log_writes`, `entry_decl_q` in
/// <= v4.35; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn scoped_env_ext_descr_mk<T0: lean_obj::Value, T1: lean_obj::Value, T2: lean_obj::Value>(
    name: Name,
    mk_initial: Obj,
    of_o_lean_entry: Obj,
    to_o_lean_entry: Obj,
    add_entry: Obj,
    finalize_import: Obj,
    export_entry_q: Obj,
    track_gen: bool,
    log_writes: bool,
    entry_decl_q: crate::Option<Obj>,
) -> crate::lean::scoped_env_extension::ScopedEnvExtensionDescr<T0, T1, T2> {
    use crate::lean::scoped_env_extension::{
        ScopedEnvExtensionDescr, ScopedEnvExtensionDescrApi as _,
    };
    let _ = (track_gen, log_writes, &entry_decl_q);
    slean_version::if_else_ge_4_37!({
        {
            let add_imported_entry = add_entry.clone();
            let import_globals = add_imported_globals(
                mk_initial.clone(),
                of_o_lean_entry.clone(),
                add_imported_entry.clone(),
            );
            ScopedEnvExtensionDescr::mk(
                name,
                mk_initial,
                of_o_lean_entry,
                to_o_lean_entry,
                add_entry,
                add_imported_entry,
                finalize_import,
                export_entry_q,
                track_gen,
                log_writes,
                entry_decl_q,
                import_globals,
            )
        }
    } else {
        slean_version::if_else_ge_4_36!({
            ScopedEnvExtensionDescr::mk(
                name,
                mk_initial,
                of_o_lean_entry,
                to_o_lean_entry,
                add_entry,
                finalize_import,
                export_entry_q,
                track_gen,
                log_writes,
                entry_decl_q,
            )
        } else {
            ScopedEnvExtensionDescr::mk(
                name,
                mk_initial,
                of_o_lean_entry,
                to_o_lean_entry,
                add_entry,
                finalize_import,
                export_entry_q,
            )
        })
    })
}

/// Construct `Lean.EnvExtension` (drops `name`, `gen_idx_q`, `log_writes` in <= v4.35; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn env_ext_mk<T0: lean_obj::Value>(
    idx: lean_obj::Nat,
    mk_initial: Obj,
    async_mode: crate::lean::environment::AsyncMode,
    replay_q: crate::Option<Obj>,
    name: Name,
    gen_idx_q: crate::Option<lean_obj::Nat>,
    log_writes: bool,
) -> crate::lean::environment::EnvExtension<T0> {
    use crate::lean::environment::{EnvExtension, EnvExtensionApi as _};
    let _ = (&name, &gen_idx_q, log_writes);
    slean_version::if_else_ge_4_36!({
        EnvExtension::mk(idx, mk_initial, async_mode, replay_q, name, gen_idx_q, log_writes)
    } else {
        EnvExtension::mk(idx, mk_initial, async_mode, replay_q)
    })
}

/// Construct `Lean.EnvironmentHeader` (drops `module_names` in <= v4.35; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn env_header_mk(
    trust_level: u32,
    main_module: Name,
    is_module: bool,
    imports: LArray<crate::lean::setup::Import>,
    regions: LArray<crate::lean::compacted_region::CompactedRegion>,
    modules: LArray<crate::lean::environment::EffectiveImport>,
    module_names: LArray<Name>,
    module_name2_idx: crate::lean_std::data::hash_map::basic::HashMap<Name, lean_obj::Nat>,
    import_all_modules: LArray<crate::lean::environment::EffectiveImport>,
    module_data: LArray<crate::lean::environment::ModuleData>,
) -> EnvironmentHeader {
    let _ = &module_names;
    slean_version::if_else_ge_4_36!({
        EnvironmentHeader::mk(
            trust_level,
            main_module,
            is_module,
            imports,
            regions,
            modules,
            module_names,
            module_name2_idx,
            import_all_modules,
            module_data,
        )
    } else {
        EnvironmentHeader::mk(
            trust_level,
            main_module,
            is_module,
            imports,
            regions,
            modules,
            module_name2_idx,
            import_all_modules,
            module_data,
        )
    })
}

slean_version::if_else_ge_4_37!({
    /// `Kernel.Environment.constants`: v4.37's `ConstMap` (the imported constants merged from the
    /// modules' prefix trees, then the current module's).
    pub type KernelConstants = crate::lean::const_map::ConstMap;
    /// v4.37's `Kernel.Environment.importedExtraConsts : ImportedConsts Unit`, which replaced
    /// `const2ModIdx`.
    pub type KernelConstModIdx = crate::lean::const_trie::ImportedConsts<Obj>;
} else {
    /// `Kernel.Environment.constants`: `SMap Name ConstantInfo` up to v4.36.
    pub type KernelConstants =
        crate::lean::data::s_map::SMap<Name, crate::lean::declaration::ConstantInfo>;
    /// `Kernel.Environment.const2ModIdx : Std.HashMap Name ModuleIdx` up to v4.36.
    pub type KernelConstModIdx =
        crate::lean_std::data::hash_map::basic::HashMap<Name, lean_obj::Nat>;
});

/// `ModuleParserState.mk pos recovering`, its leading-whitespace field the version's: v4.37's
/// `leadingStartPos? : Option String.Pos.Raw` (where the first token's leading whitespace
/// starts, `none` once associated or discarded); up to v4.36 `hasLeading : Bool`, which is
/// `leadingStartPos?.isSome` with the start always 0 (spec 036 FR4).
#[inline]
pub fn module_parser_state_mk(
    pos: crate::init::prelude::PosRaw,
    recovering: bool,
    leading_start: std::option::Option<crate::init::prelude::PosRaw>,
) -> crate::lean::parser::module::ModuleParserState {
    use crate::lean::parser::module::{ModuleParserState, ModuleParserStateApi as _};
    slean_version::if_else_ge_4_37!({
        ModuleParserState::mk(
            pos,
            recovering,
            <crate::Option<_> as crate::containers::OptionApi<_>>::from_option(leading_start),
        )
    } else {
        ModuleParserState::mk(pos, recovering, leading_start.is_some())
    })
}

/// The leading-whitespace start of a `ModuleParserState`: v4.37's `leadingStartPos?`; up to
/// v4.36 `some 0` when `hasLeading` (spec 036 FR4).
#[inline]
pub fn module_parser_state_leading_start(
    s: &crate::lean::parser::module::ModuleParserState,
) -> std::option::Option<crate::init::prelude::PosRaw> {
    use crate::lean::parser::module::ModuleParserStateApi as _;
    slean_version::if_else_ge_4_37!({
        crate::containers::OptionApi::get(s.leading_start_pos_q()).cloned()
    } else {
        s.has_leading().then(|| {
            use crate::init::prelude::PosRawApi as _;
            crate::init::prelude::PosRaw::mk(lean_obj::Nat::small(0))
        })
    })
}

slean_version::if_ge_4_36! {
/// `{ options, base, extGens, baseTrackedGen, baseChangeLogPos, baseConstGen : RecordedDeps }`:
/// v4.37's `localInstClasses` and `instClassChanges` at their defaults `#[]` (spec 036 FR4).
#[inline]
pub fn recorded_deps_mk(
    options: LArray<Name>,
    base: crate::lean::data::options::Options,
    ext_gens: LArray<crate::Prod<lean_obj::Nat, lean_obj::Nat>>,
    base_tracked_gen: lean_obj::Nat,
    base_change_log_pos: lean_obj::Nat,
    base_const_gen: lean_obj::Nat,
) -> crate::lean::core_m::RecordedDeps {
    use crate::lean::core_m::{RecordedDeps, RecordedDepsApi as _};
    slean_version::if_else_ge_4_37!({
        RecordedDeps::mk(
            options,
            base,
            ext_gens,
            base_tracked_gen,
            base_change_log_pos,
            base_const_gen,
            LArray::new(),
            LArray::new(),
        )
    } else {
        RecordedDeps::mk(
            options,
            base,
            ext_gens,
            base_tracked_gen,
            base_change_log_pos,
            base_const_gen,
        )
    })
}
}

/// Construct `Lean.ModuleData` from the fields every version has; v4.37's prefix trees
/// (`constTrie?`, `extraConstTrie?`) are left at their default `none`, which
/// `saveModuleDataParts`/`ModuleData.setupTries` fill in (spec 036 FR4).
#[inline]
pub fn module_data_mk(
    is_module: bool,
    imports: LArray<crate::lean::setup::Import>,
    const_names: LArray<Name>,
    constants: LArray<crate::lean::declaration::ConstantInfo>,
    extra_const_names: LArray<Name>,
    entries: LArray<crate::Prod<Name, LArray<Obj>>>,
) -> crate::lean::environment::ModuleData {
    use crate::lean::environment::{ModuleData, ModuleDataApi as _};
    slean_version::if_else_ge_4_37!({
        ModuleData::mk(
            is_module,
            imports,
            const_names,
            constants,
            extra_const_names,
            entries,
            <crate::Option<_> as crate::containers::OptionApi<_>>::none(),
            <crate::Option<_> as crate::containers::OptionApi<_>>::none(),
        )
    } else {
        ModuleData::mk(
            is_module,
            imports,
            const_names,
            constants,
            extra_const_names,
            entries,
        )
    })
}

/// Construct `Lean.Kernel.Environment` (no `ext_gens`/`tracked_gen` in <= v4.35; v4.37's
/// `ConstMap` constants and `importedExtraConsts` for `const2ModIdx`; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn kernel_env_mk(
    constants: KernelConstants,
    quot_init: bool,
    diagnostics: crate::lean::environment::Diagnostics,
    const2_mod_idx: KernelConstModIdx,
    extensions: LArray<Obj>,
    ir_base_exts: LArray<Obj>,
    ext_gens: LArray<lean_obj::Nat>,
    tracked_gen: lean_obj::Nat,
    header: EnvironmentHeader,
) -> crate::lean::environment::KernelEnvironment {
    use crate::lean::environment::{KernelEnvironment, KernelEnvironmentApi as _};
    let _ = (&ext_gens, &tracked_gen);
    slean_version::if_else_ge_4_36!({
        KernelEnvironment::mk(
            constants,
            quot_init,
            diagnostics,
            const2_mod_idx,
            extensions,
            ir_base_exts,
            ext_gens,
            tracked_gen,
            header,
        )
    } else {
        KernelEnvironment::mk(
            constants,
            quot_init,
            diagnostics,
            const2_mod_idx,
            extensions,
            ir_base_exts,
            header,
        )
    })
}

/// `ext.logWrites` (>= v4.36) or `false` (<= v4.35) (spec 036 FR4).
#[inline]
pub fn env_ext_log_writes<T0: lean_obj::Value>(
    ext: &crate::lean::environment::EnvExtension<T0>,
) -> bool {
    let _ = ext;
    slean_version::if_else_ge_4_36!({
        {
            use crate::lean::environment::EnvExtensionApi as _;
            ext.log_writes()
        }
    } else {
        false
    })
}

/// `ext.name` (>= v4.36) or `Name.anonymous` (<= v4.35) (spec 036 FR4).
#[inline]
pub fn env_ext_name<T0: lean_obj::Value>(ext: &crate::lean::environment::EnvExtension<T0>) -> Name {
    let _ = ext;
    slean_version::if_else_ge_4_36!({
        {
            use crate::lean::environment::EnvExtensionApi as _;
            ext.name().clone()
        }
    } else {
        Name::anonymous()
    })
}

/// `ctx.isRecordingDeps` (>= v4.36) or `false` (<= v4.35) (spec 036 FR4).
#[inline]
pub fn core_ctx_is_recording_deps(ctx: &CoreContext) -> bool {
    let _ = ctx;
    slean_version::if_else_ge_4_36!({
        ctx.is_recording_deps()
    } else {
        false
    })
}

/// Version-neutral `Lean.EnvExtension.WriteLog`: real `WriteLog` on >= v4.36, zero-sized `()` on
/// <= v4.35 (spec 036 FR4).
pub type CompatWriteLog =
    slean_version::if_else_ge_4_36!({ crate::lean::environment::WriteLog } else { () });

/// `WriteLog.missing` (>= v4.36) or `()` (<= v4.35) (spec 036 FR4).
#[inline]
pub fn write_log_missing() -> CompatWriteLog {
    slean_version::if_else_ge_4_36!({
        {
            use crate::lean::environment::{WriteLog, WriteLogApi as _};
            WriteLog::missing()
        }
    } else {
        ()
    })
}

/// `WriteLog.decl declName` (>= v4.36) or `()` (<= v4.35) (spec 036 FR4).
#[inline]
pub fn write_log_decl(decl_name: Name) -> CompatWriteLog {
    let _ = &decl_name;
    slean_version::if_else_ge_4_36!({
        {
            use crate::lean::environment::{WriteLog, WriteLogApi as _};
            WriteLog::decl(decl_name)
        }
    } else {
        ()
    })
}

/// `WriteLog.unlogged` (>= v4.36) or `()` (<= v4.35) (spec 036 FR4).
#[inline]
pub fn write_log_unlogged() -> CompatWriteLog {
    slean_version::if_else_ge_4_36!({
        {
            use crate::lean::environment::{WriteLog, WriteLogApi as _};
            WriteLog::unlogged()
        }
    } else {
        ()
    })
}

/// Construct `Lean.Core.Context` (`option_flags` + `is_recording_deps` on >= v4.36, `diag` on
/// <= v4.35; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn core_ctx_mk(
    to_cold: CoreCold,
    curr_rec_depth: lean_obj::Nat,
    r#ref: crate::init::prelude::Syntax,
    option_flags: u16,
    suppress_elab_errors: bool,
    is_recording_deps: bool,
) -> CoreContext {
    let _ = is_recording_deps;
    slean_version::if_else_ge_4_37!({
        // `checkDeprecated := .all`, the field's default; a context derived from a command's or a
        // saved term context takes theirs (`core_ctx_with_check_deprecated`).
        CoreContext::mk(
            to_cold,
            curr_rec_depth,
            r#ref,
            option_flags,
            suppress_elab_errors,
            crate::lean::core_m::DeprecationCheck::All,
            is_recording_deps,
        )
    } else {
        slean_version::if_else_ge_4_36!({
            CoreContext::mk(
                to_cold,
                curr_rec_depth,
                r#ref,
                option_flags,
                suppress_elab_errors,
                is_recording_deps,
            )
        } else {
            slean_version::if_else_ge_4_35!({
                CoreContext::mk(
                    to_cold,
                    curr_rec_depth,
                    r#ref,
                    option_flags & OPTION_FLAG_DIAG != 0,
                    suppress_elab_errors,
                )
            } else {
                to_cold
                    .with_curr_rec_depth(curr_rec_depth)
                    .with_ref(r#ref)
                    .with_diag(option_flags & OPTION_FLAG_DIAG != 0)
                    .with_suppress_elab_errors(suppress_elab_errors)
            })
        })
    })
}

slean_version::if_ge_4_37! {
    /// `{ ctx with checkDeprecated := v }` (v4.37's `Core.Context.checkDeprecated`, a
    /// `DeprecationCheck`: which uses of deprecated constants and syntax are reported).
    #[inline]
    pub fn core_ctx_with_check_deprecated(
        ctx: CoreContext,
        v: crate::lean::core_m::DeprecationCheck,
    ) -> CoreContext {
        ctx.with_check_deprecated(v)
    }
}

/// Update `Core.Context` options flags (>= v4.36) or `diag` bool (<= v4.35) (spec 036 FR4).
#[inline]
pub fn core_ctx_with_option_flags(ctx: CoreContext, option_flags: u16) -> CoreContext {
    slean_version::if_else_ge_4_36!({
        ctx.with_option_flags(option_flags)
    } else {
        ctx.with_diag(option_flags & OPTION_FLAG_DIAG != 0)
    })
}

slean_version::if_else_ge_4_37!({
    /// Version-neutral view of `Lean.Meta.DiscrTree.Trie`: `chain` and `node`, plus v4.37's
    /// `lazy` (a node shared by several imported modules' tries, merged on first access) and
    /// `suffix` (the path of `v` through `keys[i:]`) (spec 036 FR4).
    pub enum CompatTrieView<'a, T0> {
        Chain {
            key: &'a crate::lean::meta::discr_tree::types::Key,
            child: &'a crate::lean::meta::discr_tree::types::Trie<T0>,
        },
        Node {
            vs: &'a LArray<T0>,
            children: &'a LArray<
                crate::Prod<
                    crate::lean::meta::discr_tree::types::Key,
                    crate::lean::meta::discr_tree::types::Trie<T0>,
                >,
            >,
        },
        Lazy {
            t: &'a crate::Thunk<crate::lean::meta::discr_tree::types::Trie<T0>>,
        },
        Suffix {
            keys: &'a LArray<crate::lean::meta::discr_tree::types::Key>,
            i: &'a lean_obj::Nat,
            v: &'a T0,
        },
    }
} else {
    /// Version-neutral view of `Lean.Meta.DiscrTree.Trie` (`node` only in <= v4.35; `chain` +
    /// `node` in v4.36; spec 036 FR4).
    pub enum CompatTrieView<'a, T0> {
        Chain {
            key: &'a crate::lean::meta::discr_tree::types::Key,
            child: &'a crate::lean::meta::discr_tree::types::Trie<T0>,
        },
        Node {
            vs: &'a LArray<T0>,
            children: &'a LArray<
                crate::Prod<
                    crate::lean::meta::discr_tree::types::Key,
                    crate::lean::meta::discr_tree::types::Trie<T0>,
                >,
            >,
        },
    }
});

/// View a `DiscrTree.Trie` across `<= v4.35` (1-ctor struct `node`) and `>= v4.36` (`chain` | `node`)
/// (spec 036 FR4).
#[inline]
pub fn discr_trie_view<T0: lean_obj::Value>(
    t: &crate::lean::meta::discr_tree::types::Trie<T0>,
) -> CompatTrieView<'_, T0> {
    slean_version::if_else_ge_4_37!({
        {
            use crate::lean::meta::discr_tree::types::TrieView;
            match t.view() {
                TrieView::Chain { key, child } => CompatTrieView::Chain { key, child },
                TrieView::Node { vs, children } => CompatTrieView::Node { vs, children },
                TrieView::Lazy { t } => CompatTrieView::Lazy { t },
                TrieView::Suffix { keys, i, v } => CompatTrieView::Suffix { keys, i, v },
                TrieView::_Phantom(..) => unreachable!(),
            }
        }
    } else {
        slean_version::if_else_ge_4_36!({
            {
                use crate::lean::meta::discr_tree::types::TrieView;
                match t.view() {
                    TrieView::Chain { key, child } => CompatTrieView::Chain { key, child },
                    TrieView::Node { vs, children } => CompatTrieView::Node { vs, children },
                    TrieView::_Phantom(..) => unreachable!(),
                }
            }
        } else {
            {
                use crate::lean::meta::discr_tree::types::TrieApi as _;
                CompatTrieView::Node {
                    vs: t.vs(),
                    children: t.children(),
                }
            }
        })
    })
}

/// Construct `DiscrTree.Trie.node vs children` across `<= v4.35` (tag 0 `mk`) and `>= v4.36`
/// (tag 1 `node`) (spec 036 FR4).
#[inline]
pub fn discr_trie_node<T0: lean_obj::Value>(
    vs: LArray<T0>,
    children: LArray<
        crate::Prod<
            crate::lean::meta::discr_tree::types::Key,
            crate::lean::meta::discr_tree::types::Trie<T0>,
        >,
    >,
) -> crate::lean::meta::discr_tree::types::Trie<T0> {
    use crate::lean::meta::discr_tree::types::{Trie, TrieApi as _};
    slean_version::if_else_ge_4_36!({
        Trie::node(vs, children)
    } else {
        Trie::mk(vs, children)
    })
}

/// Construct `DiscrTree.Trie.chain key child` (>= v4.36) or a 1-child `Trie.node` (<= v4.35)
/// (spec 036 FR4).
#[inline]
pub fn discr_trie_chain<T0: lean_obj::Value>(
    key: crate::lean::meta::discr_tree::types::Key,
    child: crate::lean::meta::discr_tree::types::Trie<T0>,
) -> crate::lean::meta::discr_tree::types::Trie<T0> {
    use crate::lean::meta::discr_tree::types::{Trie, TrieApi as _};
    slean_version::if_else_ge_4_36!({
        Trie::chain(key, child)
    } else {
        {
            use crate::ProdApi as _;
            Trie::mk(LArray::new(), LArray::from_vec(vec![crate::Prod::new(key, child)]))
        }
    })
}

/// Construct `Lean.IR.DeclInfo` (unboxed 1-field `sorry_dep_q` in <= v4.35, boxed 3-field
/// `(sorry_dep_q, max_jp, max_var)` in >= v4.36; spec 036 FR4).
#[inline]
pub fn ir_decl_info_mk(
    sorry_dep_q: crate::Option<Name>,
    max_jp: lean_obj::Nat,
    max_var: lean_obj::Nat,
) -> crate::lean::compiler::ir::basic::DeclInfo {
    #[allow(unused_imports)]
    use crate::lean::compiler::ir::basic::{DeclInfo, DeclInfoApi as _};
    let _ = (&max_jp, &max_var);
    slean_version::if_else_ge_4_36!({
        DeclInfo::mk(sorry_dep_q, max_jp, max_var)
    } else {
        DeclInfo::mk(sorry_dep_q)
    })
}

/// `{ info with sorryDep? := v }` across `<= v4.35` (unboxed 1-field) and `>= v4.36` (3-field)
/// (spec 036 FR4).
#[inline]
pub fn ir_decl_info_with_sorry_dep_q(
    info: crate::lean::compiler::ir::basic::DeclInfo,
    sorry_dep_q: crate::Option<Name>,
) -> crate::lean::compiler::ir::basic::DeclInfo {
    #[allow(unused_imports)]
    use crate::lean::compiler::ir::basic::{DeclInfo, DeclInfoApi as _};
    let _ = &info;
    slean_version::if_else_ge_4_36!({
        info.with_sorry_dep_q(sorry_dep_q)
    } else {
        crate::lean::compiler::ir::basic::DeclInfo::mk(sorry_dep_q)
    })
}

/// Construct `Lean.Core.State` (drops `recorded_deps` in <= v4.35; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn core_state_mk(
    env: crate::lean::environment::LeanEnvironment,
    next_macro_scope: lean_obj::Nat,
    ngen: crate::init::meta_types::NameGenerator,
    aux_decl_n_gen: crate::lean::core_m::DeclNameGenerator,
    trace_state: crate::lean::util::trace::TraceState,
    cache: crate::lean::core_m::Cache,
    recorded_deps: Obj,
    messages: crate::lean::message::MessageLog,
    info_state: crate::lean::elab::info_tree::types::InfoState,
    snapshot_tasks: LArray<
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotTree>,
    >,
) -> crate::lean::core_m::State {
    use crate::lean::core_m::{State, StateApi as _};
    let _ = &recorded_deps;
    slean_version::if_else_ge_4_36!({
        State::mk(
            env,
            next_macro_scope,
            ngen,
            aux_decl_n_gen,
            trace_state,
            cache,
            lean_obj::Value::from_obj(recorded_deps),
            messages,
            info_state,
            snapshot_tasks,
        )
    } else {
        State::mk(
            env,
            next_macro_scope,
            ngen,
            aux_decl_n_gen,
            trace_state,
            cache,
            messages,
            info_state,
            snapshot_tasks,
        )
    })
}

/// `{ … : Lean.Meta.Config }` from the fields every version has; v4.37's `stringLitToCtor` at its
/// declared default `true` (Lean/Meta/Basic.lean's `structure Config`, spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn meta_config_mk(
    fo_approx: bool,
    ctx_approx: bool,
    quasi_pattern_approx: bool,
    const_approx: bool,
    is_def_eq_stuck_ex: bool,
    unification_hints: bool,
    proof_irrelevance: bool,
    assign_synthetic_opaque: bool,
    offset_cnstrs: bool,
    transparency: crate::init::meta_types::TransparencyMode,
    eta_struct: crate::init::meta_types::EtaStructMode,
    univ_approx: bool,
    iota: bool,
    beta: bool,
    proj: crate::lean::meta::basic::ProjReductionKind,
    zeta: bool,
    zeta_delta: bool,
    zeta_unused: bool,
    zeta_have: bool,
    can_unfold_predicate_config: bool,
) -> crate::lean::meta::basic::Config {
    use crate::lean::meta::basic::{Config, ConfigApi as _};
    slean_version::if_else_ge_4_37!({
        Config::mk(
            fo_approx,
            ctx_approx,
            quasi_pattern_approx,
            const_approx,
            is_def_eq_stuck_ex,
            unification_hints,
            proof_irrelevance,
            assign_synthetic_opaque,
            offset_cnstrs,
            transparency,
            eta_struct,
            univ_approx,
            iota,
            beta,
            proj,
            zeta,
            zeta_delta,
            zeta_unused,
            zeta_have,
            can_unfold_predicate_config,
            true,
        )
    } else {
        slean_version::if_else_ge_4_34!({
            Config::mk(
                fo_approx,
                ctx_approx,
                quasi_pattern_approx,
                const_approx,
                is_def_eq_stuck_ex,
                unification_hints,
                proof_irrelevance,
                assign_synthetic_opaque,
                offset_cnstrs,
                transparency,
                eta_struct,
                univ_approx,
                iota,
                beta,
                proj,
                zeta,
                zeta_delta,
                zeta_unused,
                zeta_have,
                can_unfold_predicate_config,
            )
        } else {
            {
                let _ = can_unfold_predicate_config;
                Config::mk(
                    fo_approx,
                    ctx_approx,
                    quasi_pattern_approx,
                    const_approx,
                    is_def_eq_stuck_ex,
                    unification_hints,
                    proof_irrelevance,
                    assign_synthetic_opaque,
                    offset_cnstrs,
                    transparency,
                    eta_struct,
                    univ_approx,
                    iota,
                    beta,
                    proj,
                    zeta,
                    zeta_delta,
                    zeta_unused,
                    zeta_have,
                )
            }
        })
    })
}

/// `{ … : Lean.Elab.Term.Context }` from v4.36's fields; v4.37 dropped `checkDeprecated`
/// (Lean/Elab/Term/TermElabM.lean's `structure Context`, spec 036 FR4), so it is ignored there.
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn term_context_mk(
    decl_name_q: crate::Option<Name>,
    macro_stack: crate::List<crate::lean::elab::util::MacroStackElem>,
    may_postpone: bool,
    err_to_sorry: bool,
    auto_bound_implicit_context: crate::Option<
        crate::lean::elab::auto_bound::AutoBoundImplicitContext,
    >,
    auto_bound_implicit_forbidden: Obj,
    section_vars: Obj,
    section_f_vars: Obj,
    implicit_lambda: bool,
    heed_elab_as_elim: bool,
    is_noncomputable_section: bool,
    is_meta_section: bool,
    ignore_tc_failures: bool,
    in_pattern: bool,
    tac_snap_q: crate::Option<
        crate::lean::language::basic::SnapshotBundle<
            crate::lean::elab::term::term_elab_m::TacticParsedSnapshot,
        >,
    >,
    save_rec_app_syntax: bool,
    holes_as_synthetic_opaque: bool,
    check_deprecated: bool,
    fixed_term_elabs: LArray<Obj>,
) -> crate::lean::elab::term::term_elab_m::Context {
    use crate::lean::elab::term::term_elab_m::{Context, ContextApi as _};
    slean_version::if_else_ge_4_37!({{
        let _ = check_deprecated;
        Context::mk(
            decl_name_q,
            macro_stack,
            may_postpone,
            err_to_sorry,
            auto_bound_implicit_context,
            auto_bound_implicit_forbidden,
            section_vars,
            section_f_vars,
            implicit_lambda,
            heed_elab_as_elim,
            is_noncomputable_section,
            is_meta_section,
            ignore_tc_failures,
            in_pattern,
            tac_snap_q,
            save_rec_app_syntax,
            holes_as_synthetic_opaque,
            fixed_term_elabs,
        )
    }} else {
        Context::mk(
            decl_name_q,
            macro_stack,
            may_postpone,
            err_to_sorry,
            auto_bound_implicit_context,
            auto_bound_implicit_forbidden,
            section_vars,
            section_f_vars,
            implicit_lambda,
            heed_elab_as_elim,
            is_noncomputable_section,
            is_meta_section,
            ignore_tc_failures,
            in_pattern,
            tac_snap_q,
            save_rec_app_syntax,
            holes_as_synthetic_opaque,
            check_deprecated,
            fixed_term_elabs,
        )
    })
}

/// `t.force` (Lean/Meta/DiscrTree/Basic.lean in v4.37): the `chain` or `node` `t` stands for, a
/// `lazy` node's merged trie or a `suffix` with its first key unfolded, so a traversal written for
/// `chain` and `node` reads v4.37's tries as Lean's accessors (`asNode`, `nodeValues`, …) do. Up to
/// v4.36 every trie is a `chain` or a `node`, and `t` itself is returned (spec 036 FR4).
#[inline]
pub fn discr_trie_force<T0: lean_obj::Value>(
    t: &crate::lean::meta::discr_tree::types::Trie<T0>,
) -> std::borrow::Cow<'_, crate::lean::meta::discr_tree::types::Trie<T0>> {
    slean_version::if_else_ge_4_37!({
        match discr_trie_view(t) {
            CompatTrieView::Chain { .. } | CompatTrieView::Node { .. } => {
                std::borrow::Cow::Borrowed(t)
            }
            _ => std::borrow::Cow::Owned(discr_trie_force_slow(t)),
        }
    } else {
        std::borrow::Cow::Borrowed(t)
    })
}

slean_version::if_ge_4_37! {
/// `Trie.unfoldSuffix ks i v` (private, Lean/Meta/DiscrTree/Basic.lean in v4.37): `chain ks[i]
/// (suffix ks (i + 1) v)`, or `node #[v] #[]` past the last key.
fn discr_trie_unfold_suffix<T0: lean_obj::Value>(
    ks: &LArray<crate::lean::meta::discr_tree::types::Key>,
    i: &lean_obj::Nat,
    v: &T0,
) -> crate::lean::meta::discr_tree::types::Trie<T0> {
    use crate::lean::meta::discr_tree::types::{Trie, TrieApi as _};
    let v = || -> T0 { lean_obj::Value::from_obj(lean_obj::Value::as_obj(v).clone()) };
    match i.to_small().and_then(|i| Some((i, ks.get(i)?))) {
        Some((i, k)) => Trie::chain(
            k.clone(),
            Trie::suffix(ks.clone(), lean_obj::Nat::small(i + 1), v()),
        ),
        None => Trie::node(LArray::from_vec(vec![v()]), LArray::new()),
    }
}

/// `Trie.forceSlow t` (private, `@[noinline]`, Lean/Meta/DiscrTree/Basic.lean in v4.37) on a `lazy`
/// or `suffix` node.
#[inline(never)]
fn discr_trie_force_slow<T0: lean_obj::Value>(
    t: &crate::lean::meta::discr_tree::types::Trie<T0>,
) -> crate::lean::meta::discr_tree::types::Trie<T0> {
    use crate::lean::meta::discr_tree::types::Trie;
    match discr_trie_view(t) {
        CompatTrieView::Lazy { t: thunk } => {
            let thunk: lean_obj::LThunk<Trie<T0>> =
                lean_obj::Value::from_obj(lean_obj::Value::as_obj(thunk).clone());
            let t = thunk.get();
            match discr_trie_view(t) {
                CompatTrieView::Suffix { keys, i, v } => discr_trie_unfold_suffix(keys, i, v),
                // Merging never yields a `lazy` node (`DiscrTree.ofModuleRoots`), where Lean panics.
                CompatTrieView::Lazy { .. } => {
                    unreachable!("merged discrimination tree node is lazy")
                }
                _ => t.clone(),
            }
        }
        CompatTrieView::Suffix { keys, i, v } => discr_trie_unfold_suffix(keys, i, v),
        _ => t.clone(),
    }
}
}

/// `{ … : Lean.Elab.Term.State }` from the fields every version has; v4.37's `stuckTCMVars` at its
/// default `{}` (the empty `MVarIdMap`, a `leaf`, as `syntheticMVars`'s is) (spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn term_state_mk(
    level_names: crate::List<Name>,
    synthetic_m_vars: Obj,
    pending_m_vars: crate::List<crate::lean::expr::MVarId>,
    mvar_error_infos: crate::List<crate::lean::elab::term::term_elab_m::MVarErrorInfo>,
    level_m_var_error_infos: crate::List<crate::lean::elab::term::term_elab_m::LevelMVarErrorInfo>,
    mvar_arg_names: Obj,
    let_recs_to_lift: crate::List<crate::lean::elab::term::term_elab_m::LetRecToLift>,
) -> crate::lean::elab::term::term_elab_m::TermState {
    use crate::lean::elab::term::term_elab_m::{TermState, TermStateApi as _};
    slean_version::if_else_ge_4_37!({
        TermState::mk(
            level_names,
            synthetic_m_vars,
            pending_m_vars,
            mvar_error_infos,
            level_m_var_error_infos,
            mvar_arg_names,
            let_recs_to_lift,
            Obj::boxed(1),
        )
    } else {
        TermState::mk(
            level_names,
            synthetic_m_vars,
            pending_m_vars,
            mvar_error_infos,
            level_m_var_error_infos,
            mvar_arg_names,
            let_recs_to_lift,
        )
    })
}

/// `{ … : Lean.Elab.Command.Context }` from the fields every version has; v4.37's
/// `checkDeprecated` at its default `.all` (spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn command_context_mk(
    file_name: lean_obj::LString,
    file_map: crate::lean::data::position::FileMap,
    curr_rec_depth: lean_obj::Nat,
    cmd_pos: crate::init::prelude::PosRaw,
    macro_stack: crate::List<crate::lean::elab::util::MacroStackElem>,
    quot_context_q: crate::Option<Name>,
    curr_macro_scope: lean_obj::Nat,
    r#ref: crate::init::prelude::Syntax,
    snap_q: crate::Option<
        crate::lean::language::basic::SnapshotBundle<crate::lean::language::basic::DynamicSnapshot>,
    >,
    cancel_tk_q: crate::Option<crate::init::system::cancel_token::CancelToken>,
    suppress_elab_errors: bool,
) -> crate::lean::elab::command::Context {
    use crate::lean::elab::command::{Context, ContextApi as _};
    slean_version::if_else_ge_4_37!({
        Context::mk(
            file_name,
            file_map,
            curr_rec_depth,
            cmd_pos,
            macro_stack,
            quot_context_q,
            curr_macro_scope,
            r#ref,
            snap_q,
            cancel_tk_q,
            suppress_elab_errors,
            crate::lean::core_m::DeprecationCheck::All,
        )
    } else {
        Context::mk(
            file_name,
            file_map,
            curr_rec_depth,
            cmd_pos,
            macro_stack,
            quot_context_q,
            curr_macro_scope,
            r#ref,
            snap_q,
            cancel_tk_q,
            suppress_elab_errors,
        )
    })
}

/// `{ kind, name, stx : Lean.Elab.Attribute }`; v4.37's `declAttrsStx?` at its default `none`
/// (spec 036 FR4).
#[inline]
pub fn attribute_mk(
    kind: crate::lean::attributes::AttributeKind,
    name: Name,
    stx: crate::init::prelude::Syntax,
) -> crate::lean::elab::attributes::Attribute {
    use crate::lean::elab::attributes::{Attribute, AttributeApi as _};
    slean_version::if_else_ge_4_37!({{
        use crate::OptionApi as _;
        Attribute::mk(kind, name, stx, crate::Option::none())
    }} else {
        Attribute::mk(kind, name, stx)
    })
}
