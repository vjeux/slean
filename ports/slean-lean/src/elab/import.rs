//! Port of Lean v4.37.0's `src/Lean/Elab/Import.lean` (Copyright Microsoft Corporation, Apache
//! 2.0), with slean's lean-patches 0040 (import images), in safe Rust over lean-types (SAFETY.md
//! tier 3): the header's imports, the deprecated-import and module-name portability checks, and
//! header processing. `importModulesWithImage` (the patch's import through heap images, with
//! plugins, `withImporting`, `profileitIO` and the modules' initializers) and the extern
//! `importImageNativeInits` stay compiled; `processHeaderCore` calls the former.

use crate::data::data::name_map::basic::name_map_find_q_as as name_map_find_q;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{Inhabited, Name, NameView, PosRaw, Syntax, TSyntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::message::{BaseMessage, MessageData, MessageLog, MessageSeverity};
use lean_types::lean::parser::types::InputContext;
use lean_types::lean::setup::{Import, ModuleHeader, Plugin};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption, Prod};
use slean_init::core_data::init::prelude::syntax_get_arg as get_arg;
use slean_rt::string as rstr;

lean_obj::import! {
    /// `importImageLoad imports opts trustLevel flags moduleNames regions` (src/Lean/Environment.lean,
    /// slean's lean-patches 0040): the environment slean-image's heap image cache saved for an
    /// identical import, if any.
    fn import_image_load(imports: &LArray<Import>, opts: &Options, trust_level: u32, flags: u32, module_names: &LArray<Name>, module_flags: &lean_obj::LByteArray, regions: &LArray<lean_types::lean::compacted_region::CompactedRegion>) -> core::result::Result<LOption<LeanEnvironment>, IoError> = "slean_import_image_load";
    /// `importImageSave imports opts trustLevel flags moduleNames regions env`: offers `env` to the
    /// image cache under the same key.
    fn import_image_save(imports: &LArray<Import>, opts: &Options, trust_level: u32, flags: u32, module_names: &LArray<Name>, module_flags: &lean_obj::LByteArray, regions: &LArray<lean_types::lean::compacted_region::CompactedRegion>, env: &LeanEnvironment) -> core::result::Result<bool, IoError> = "slean_import_image_save";
    /// `importImageNativeInits` (private): whether shared libraries holding compiled modules were
    /// loaded, so that a hit runs every module's native initializer.
    fn import_image_native_inits() -> core::result::Result<bool, IoError> = "slean_import_image_native_inits";
    /// spec 011 FR19: starts recording what the modules' initializers change (on a miss, right before
    /// they run), for the image the import saves.
    fn import_image_init_begin() -> bool = "slean_import_image_init_begin";
    /// spec 011 FR19: stops the recording and keeps what the initializers changed for the image saved
    /// next, when an image can hold it.
    fn import_image_init_end() -> bool = "slean_import_image_init_end";
    /// spec 011 FR19: [`import_image_init_end`], the environment the import made (the image's root)
    /// left as it is rather than walked for objects older than the recording.
    fn import_image_init_end_skipping(env: &LeanEnvironment) -> bool = "slean_import_image_init_end_skipping";
    /// spec 011 FR19: on a hit, restores what the image's initializers changed: false when the image
    /// holds no such state or it cannot be restored (the importer then runs the initializers).
    fn import_image_init_restore() -> bool = "slean_import_image_init_restore";
    /// spec 011 FR19: after a restore, the `[init]` declarations whose values the image left out (they
    /// held an external object), in their original order: the importer runs each again.
    fn import_image_init_take_rerun() -> LArray<Obj> = "slean_import_image_init_take_rerun";
    /// spec 011 FR31: after a miss, the image the import extends (its key and module count): the
    /// best base the miss found, when no save follows it.
    fn import_image_extend_base() -> LOption<Prod<LString, Nat>> = "slean_import_image_extend_base";
    /// spec 011 FR31: the base image `key`, the import of the importer's first modules (their names
    /// and regions, as its key named them), its references into `all_regions` (the importer's)
    /// checked; none when it does not hold.
    fn import_image_load_base(key: &LString, opts: &Options, trust_level: u32, flags: u32, module_names: &LArray<Name>, regions: &LArray<lean_types::lean::compacted_region::CompactedRegion>, all_regions: &LArray<lean_types::lean::compacted_region::CompactedRegion>) -> core::result::Result<LOption<LeanEnvironment>, IoError> = "slean_import_image_load_base";
    /// spec 011 FR31: after an import extended the base image `base_key` (its first `base_modules`
    /// modules), writes its manifest for a run without the walk: its regions and the walk's shape
    /// of the import (`shape`, [`import_shape_bytes`]).
    fn import_image_note_extend(base_key: &LString, base_modules: u32, module_names: &LArray<Name>, regions: &LArray<lean_types::lean::compacted_region::CompactedRegion>, shape: &lean_obj::LByteArray) -> u8 = "slean_import_image_note_extend";
    /// spec 011 FR31: right after [`import_image_fast`] missed, the base environment, its module
    /// count, the shape and the regions of the import its extended import's manifest records, every
    /// region mapped as its walk mapped it; none when the manifest does not hold (nothing mapped).
    fn import_image_fast_extend() -> core::result::Result<LOption<Prod<LeanEnvironment, Prod<Nat, Prod<lean_obj::LByteArray, LArray<lean_types::lean::compacted_region::CompactedRegion>>>>>, IoError> = "slean_import_image_fast_extend";
    /// spec 011 FR32: whether the last miss's save will write an image (the import then finalizes cold).
    fn import_image_will_save() -> u8 = "slean_import_image_will_save";
    /// spec 011 FR26: the environment of an import image found before the walk, through the manifest its
    /// save wrote under the import's pre-key (the imports, options, trust level, flags, the search
    /// path `search` and Lake's artifacts `arts`), when it still holds; none otherwise (nothing mapped).
    fn import_image_fast(imports: &LArray<Import>, opts: &Options, trust_level: u32, flags: u32, search: &LArray<LString>, arts: &Obj) -> core::result::Result<LOption<LeanEnvironment>, IoError> = "slean_import_image_fast";
}

/// spec 011 FR19: the declaration name an image's state keeps as an array of its components
/// (strings, and small natural numbers boxed: slean-image's `init_state::name_obj`), as a Lean
/// `Name`; none for anything else.
fn name_of_comps(comps: &Obj) -> Option<Name> {
    let mut n = Name::anonymous();
    for c in LArray::<Obj>::cast_ref(comps).iter() {
        n = match c.unbox() {
            Some(i) => slean_init::core_data::init::prelude::name_mk_num(n, Nat::small(i)),
            None if c.tag() == Some(slean_rt::lean::LeanString as u8) => {
                slean_init::core_data::init::prelude::name_mk_str(n, LString::cast_ref(c).clone())
            }
            None => return None,
        };
    }
    Some(n)
}

/// `ImportState.imageKey s` (src/Lean/Environment.lean, lean-patches 0040): the import closure's
/// module names and its modules' regions (data parts, then IR parts), the image cache's key.
fn image_key(
    s: &lean_types::lean::environment::ImportState,
) -> (
    LArray<Name>,
    LArray<lean_types::lean::compacted_region::CompactedRegion>,
) {
    use lean_types::lean::environment::ImportStateApi as _;
    image_key_of(s, s.module_names().len())
}

/// [`image_key`] of the import of `s`'s first `n` modules (spec 011 FR31: a base's key).
fn image_key_of(
    s: &lean_types::lean::environment::ImportState,
    n: usize,
) -> (
    LArray<Name>,
    LArray<lean_types::lean::compacted_region::CompactedRegion>,
) {
    use lean_types::ProdApi as _;
    use lean_types::lean::environment::{ImportStateApi as _, ImportedModuleApi as _};
    let names: Vec<Name> = s.module_names().iter().take(n).cloned().collect();
    let modules: Vec<_> = names
        .iter()
        .filter_map(|n| {
            use slean_rt::containers::HashMapExt as _;
            s.module_name_map().get(n).cloned()
        })
        .collect();
    let mut regions = Vec::new();
    for m in &modules {
        regions.extend(m.parts().iter().map(|p| p.snd().clone()));
    }
    for m in &modules {
        regions.extend(m.ir_parts().iter().map(|p| p.snd().clone()));
    }
    (LArray::from_vec(names), LArray::from_vec(regions))
}

/// spec 011, spec 031 FR61: `importModules (loadExts := true)` of a persistent environment
/// (`leakEnv`, Lake's private `OLeanLevel`, no plugins and no artifacts) through slean's heap image
/// cache: slean-lake's configuration imports (`Lake.importModulesUsingCache`), whose environment
/// its cache keeps until the process exits. Initializer execution must be on.
pub fn import_modules_persistent(
    imports: LArray<Import>,
    opts: Options,
    trust_level: u32,
) -> Result<LeanEnvironment, IoError> {
    import_modules_with_image(
        imports,
        opts,
        trust_level,
        LArray::new(),
        true,
        2,
        empty_tree::<Obj>(),
        false,
    )
}

/// [`import_modules_with_image_core`], its environment then given to the import hook
/// ([`set_import_hook`]), once.
#[allow(clippy::too_many_arguments)]
pub(crate) fn import_modules_with_image(
    imports: LArray<Import>,
    opts: Options,
    trust_level: u32,
    plugins: LArray<Plugin>,
    leak_env: bool,
    level: u8,
    arts: Obj,
    load_codegen_ir: bool,
) -> Result<LeanEnvironment, IoError> {
    let env = import_modules_with_image_core(
        imports,
        opts,
        trust_level,
        plugins,
        leak_env,
        level,
        arts,
        load_codegen_ir,
    )?;
    let hook = IMPORT_HOOK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .take();
    if let Some(hook) = hook {
        hook(&env);
    }
    Ok(env)
}

/// What a process does with the environment of its next import: a worker forked from the language
/// server's zygote checks that its header's modules hold every module whose initializers ran in its
/// process (spec 011 FR32's covering rule, spec 042 FR2).
pub type ImportHook = Box<dyn FnOnce(&LeanEnvironment) + Send>;

static IMPORT_HOOK: std::sync::Mutex<Option<ImportHook>> = std::sync::Mutex::new(None);

/// spec 011 FR32: `hook` gets the environment of the next import this process makes through the
/// environment loader, once.
pub fn set_import_hook(hook: ImportHook) {
    *IMPORT_HOOK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner) = Some(hook);
}

/// `importModulesWithImage imports opts trustLevel plugins leakEnv level arts` (private, from
/// lean-patches 0040; the level is `OLeanLevel`'s index): `importModules (loadExts := true)`, the
/// environment mapped back from slean's heap image cache when an identical import was saved
/// earlier and offered to it otherwise. Only persistent environments (`leakEnv`, with initializer
/// execution on) are cached; on a hit the imported modules' initializers still run. Every such
/// import comes here, `importModules`' included (spec 011 FR32).
#[allow(clippy::too_many_arguments)]
fn import_modules_with_image_core(
    imports: LArray<Import>,
    opts: Options,
    trust_level: u32,
    plugins: LArray<Plugin>,
    leak_env: bool,
    level: u8,
    arts: Obj,
    load_codegen_ir: bool,
) -> Result<LeanEnvironment, IoError> {
    let kept = leak_env && crate::data::util::importing_flag::is_initializer_execution_enabled();
    if let Some(probe) = IMPORT_PROBE.get() {
        probe(kept.then(|| {
            pack_import_args(
                &imports,
                &opts,
                trust_level,
                &plugins,
                leak_env,
                level,
                &arts,
            )
        }));
    }
    if !kept {
        return crate::env::module_data::import_modules_export(
            imports,
            opts,
            trust_level,
            plugins,
            leak_env,
            true,
            lean_types::lean::environment::OLeanLevel::from_repr(level),
            arts,
            load_codegen_ir,
        );
    }
    let profiler = {
        let n = Name::str(Name::anonymous(), LString::new("profiler"));
        crate::data::data::options::get_bool(&opts, &n, false)
    };
    let prof_opts = opts.clone();
    // spec 011 FR32 Tier 1 (and spec 042 FR2): an import this process made already, unless a file
    // changed since; every import it makes is kept for the later ones
    let key = import_key(
        &imports,
        &opts,
        trust_level,
        &plugins,
        leak_env,
        level | if load_codegen_ir { 0x80 } else { 0 },
        &arts,
        &crate::data::util::path::search_path_dirs(),
    );
    if let Some(env) = frozen_get(key) {
        slean_base::logln!("env-loader", "kept {}", modules_of(&env));
        return Ok(env);
    }
    let body = move || -> Result<LeanEnvironment, IoError> {
        for imp in imports.iter() {
            if matches!(
                imp.module().view(),
                lean_types::init::prelude::NameView::Anonymous
            ) {
                return Err(slean_init::system::init::system::io_error::user_error(
                    LString::new("import failed, trying to import module with anonymous name"),
                ));
            }
        }
        let hook_args = PRELOAD_HOOK.get().map(|_| {
            pack_import_args(
                &imports,
                &opts,
                trust_level,
                &plugins,
                leak_env,
                level,
                &arts,
            )
        });
        // `withImporting x`: `try importingRef.set true; x finally importingRef.set false;
        // runInitializersRef.set false`
        let flag =
            |g: &Obj| lean_obj::monad::LeanRef::<Obj>::new(g.clone()).expect("an IO.Ref Bool");
        let importing = flag(crate::lean_globals::lean::importing_flag::IMPORTING_REF.get());
        let run_init = flag(crate::lean_globals::lean::importing_flag::RUN_INITIALIZERS_REF.get());
        importing.set(Obj::boxed(1));
        let r = (|| {
            use lean_types::lean::setup::PluginApi as _;
            for p in plugins.iter() {
                crate::env::load_dynlib::load_plugin(p.path().clone(), p.init_fn_q().clone())?;
            }
            // the import level; `leakEnv`, `loadExts`, and `loadCodegenIR` are set
            let flags = 0x300 | level as u32 | if load_codegen_ir { 0x400 } else { 0 };
            // What a hit does after the image is loaded, found before the walk or after it (spec
            // 011 FR31: and after a base image is loaded): the modules' initializers.
            let hit_inits = |env: &LeanEnvironment| -> Result<(), IoError> {
                let native = import_image_native_inits()?;
                // spec 011 FR19: the image keeps what the initializers changed (builtin references,
                // `[init]` values), restored instead of running them, unless compiled modules'
                // native initializers must run. The builtin tables' parked entries go in first
                // (spec 017 FR24), as they did before the saving run recorded.
                crate::env::keyed_decls_attribute::flush_all_pending();
                // Not with plugins or `--load-dynlib` libraries loaded: they may register extensions or
                // attributes before the import, so that the builtin tables are not the saving run's.
                // Nor once a module's initializers ran in this process (spec 011 FR32): the state
                // replaces the cells' values, which hold what those modules registered.
                let restored = !native
                    && !crate::env::load_dynlib::any_loaded()
                    && !crate::env::environment::module_inits_ran()
                    && {
                        // The restore sets the interpreter's globals and the restored closures call into
                        // it: bound to the runtime first, which no initializer run has done.
                        crate::compiler_ir::compiler::init_attr::ensure_interpreter_ready();
                        import_image_init_restore()
                    };
                if !restored {
                    let mods = if native {
                        use lean_types::lean::environment::EnvironmentHeaderApi as _;
                        let n = crate::env::environment::header(env).modules().len();
                        LArray::from_vec((0..n).map(Nat::small).collect())
                    } else {
                        crate::compiler_ir::compiler::init_attr::get_regular_init_attr_mod_idxs(env)
                    };
                    crate::compiler_ir::compiler::init_attr::run_init_attrs_for_modules(
                        env.clone(),
                        &mods,
                        &opts,
                    )?;
                } else {
                    // The `[init]` values the image left out (they held an external object, as
                    // `Std.Mutex.new`'s does), run again in their order.
                    for comps in import_image_init_take_rerun().iter() {
                        let Some(decl) = name_of_comps(comps) else {
                            continue;
                        };
                        crate::compiler_ir::compiler::init_attr::run_init_decl(env, &opts, &decl)
                            .map_err(|e| {
                            slean_init::system::init::system::io_error::user_error(LString::new(&e))
                        })?;
                    }
                }
                Ok(())
            };
            let on_hit = |env: LeanEnvironment| -> Result<LeanEnvironment, IoError> {
                hit_inits(&env)?;
                if let (Some(hook), Some(args)) = (PRELOAD_HOOK.get(), hook_args.clone()) {
                    hook(args);
                }
                Ok(env)
            };
            // spec 011 FR26: an image found before the walk, through the manifest its save wrote
            let search = LArray::from_vec(
                crate::data::util::path::search_path_dirs()
                    .iter()
                    .map(|d| LString::new(d))
                    .collect(),
            );
            if let Some(env) =
                import_image_fast(&imports, &opts, trust_level, flags, &search, &arts)?
                    .get()
                    .cloned()
            {
                slean_base::logln!("env-loader", "image {}", modules_of(&env));
                return on_hit(env);
            }
            // spec 011 FR31: an extended import without the walk: its regions and base image mapped
            // as its extended import's manifest says, the import's state rebuilt from them
            if let Some(fx) = import_image_fast_extend()?.get().cloned() {
                use lean_types::ProdApi as _;
                let (base_env, rest) = (fx.fst().clone(), fx.snd().clone());
                let (shape, regions) = (rest.snd().fst().clone(), rest.snd().snd().clone());
                if let Some(s) = import_state_of(shape.as_slice(), &regions) {
                    let level_ = lean_types::lean::environment::OLeanLevel::from_repr(level);
                    // decided before the base's initializers run: a base it declines leaves none
                    // of their effects in the process (`plan_extend`), and the import walks
                    let plan = crate::env::module_data::plan_extend(
                        &base_env,
                        &s,
                        level != 2,
                        false,
                        load_codegen_ir,
                    )?;
                    if let Some(plan) = plan {
                        hit_inits(&base_env)?;
                        crate::env::keyed_decls_attribute::flush_all_pending();
                        let env = crate::env::module_data::extend_planned(
                            plan,
                            imports.clone(),
                            opts.clone(),
                            trust_level,
                            true,
                            true,
                            level_,
                            level != 2,
                        )?;
                        crate::env::keyed_decls_attribute::flush_all_pending();
                        slean_base::logln!(
                            "env-loader",
                            "extend {} {} manifest",
                            modules_of(&base_env),
                            s.module_names().len()
                        );
                        std::mem::forget(s);
                        if let (Some(hook), Some(args)) = (PRELOAD_HOOK.get(), hook_args.clone()) {
                            hook(args);
                        }
                        return Ok(env);
                    }
                    std::mem::forget(s);
                }
            }

            // `importModulesCore (globalLevel := level) imports arts |>.run` from `{}`
            let st = lean_types::externs::init::system::st::prim_mk_ref::<Obj, _>(
                lean_types::lean::environment::ImportState::mk(
                    slean_rt::containers::HashMapExt::empty(),
                    LArray::new(),
                ),
            );
            crate::env::module_data::import_modules_core_export(
                &imports,
                lean_types::lean::environment::OLeanLevel::from_repr(level),
                arts,
                level < 2,
                false,
                load_codegen_ir,
                &st,
            )?;
            let s = lean_types::externs::init::system::st::r_ref_get_(&st);
            let (module_names, regions) = image_key(&s);
            let module_flags = module_flags_of(&s, level != 2);
            if let Some(env) = import_image_load(
                &imports,
                &opts,
                trust_level,
                flags,
                &module_names,
                &module_flags,
                &regions,
            )?
            .get()
            .cloned()
            {
                // spec 017 FR27: the import state is leaked with the environment (`leakEnv`): freeing
                // it would read the root of every module part, mapped from its file, and each first read
                // of a file page makes the 64 KiB around it resident (olean/db, a small interface fix).
                std::mem::forget(s);
                std::mem::forget(st);
                slean_base::logln!("env-loader", "image {}", module_names.len());
                return on_hit(env);
            }
            // why the import is finalized cold, if it is (`SLEAN_LOG=env-loader`)
            let mut why: Vec<&str> = Vec::new();
            // spec 011 FR32 Tier 1: an import this process made of the import's first modules (the
            // same regions: unchanged files are read once per process), extended with the others,
            // when no save of the import's image follows (FR29)
            let kept = if import_image_will_save() == 0 {
                in_memory_base(&s)
            } else {
                why.push("its image is saved");
                None
            };
            if kept.is_none() && why.is_empty() {
                why.push("no kept import of its first modules");
            }
            if let Some((base_env, n)) = kept {
                crate::env::keyed_decls_attribute::flush_all_pending();
                let extended = crate::env::module_data::extend_import(
                    &base_env,
                    &s,
                    imports.clone(),
                    opts.clone(),
                    trust_level,
                    true,
                    true,
                    lean_types::lean::environment::OLeanLevel::from_repr(level),
                    level != 2,
                    false,
                    load_codegen_ir,
                )?;
                crate::env::keyed_decls_attribute::flush_all_pending();
                if extended.is_none() {
                    why.push("the kept import declined");
                }
                if let Some(env) = extended {
                    // the key's sighting (FR12)
                    import_image_save(
                        &imports,
                        &opts,
                        trust_level,
                        flags,
                        &module_names,
                        &module_flags,
                        &regions,
                        &env,
                    )?;
                    slean_base::logln!("env-loader", "extend {n} {} memory", module_names.len());
                    std::mem::forget(s);
                    std::mem::forget(st);
                    if let (Some(hook), Some(args)) = (PRELOAD_HOOK.get(), hook_args.clone()) {
                        hook(args);
                    }
                    return Ok(env);
                }
            }
            // spec 011 FR31: the image of the import's first modules the miss found (its best
            // base, when no save follows: FR29), extended with the other modules
            let disk_base = import_image_extend_base().get().cloned();
            if disk_base.is_none() {
                why.push("no saved base");
            }
            if let Some(base) = disk_base {
                use lean_types::ProdApi as _;
                let (key, n) = (base.fst().clone(), base.snd().to_small().unwrap_or(0));
                let (base_names, base_regions) = image_key_of(&s, n);
                let loaded = import_image_load_base(
                    &key,
                    &opts,
                    trust_level,
                    flags,
                    &base_names,
                    &base_regions,
                    &regions,
                )?;
                if loaded.get().is_none() {
                    why.push("the saved base did not load");
                }
                if let Some(base_env) = loaded.get().cloned() {
                    // decided before the base's initializers run: a base it declines leaves none
                    // of their effects in the process (`plan_extend`)
                    let plan = crate::env::module_data::plan_extend(
                        &base_env,
                        &s,
                        level != 2,
                        false,
                        load_codegen_ir,
                    )?;
                    if plan.is_none() {
                        why.push("the saved base declined");
                    }
                    if let Some(plan) = plan {
                        // its modules' initializers' state restored, or they run (as a hit's),
                        // then the other modules' run in the extension's finalization
                        hit_inits(&base_env)?;
                        crate::env::keyed_decls_attribute::flush_all_pending();
                        let env = crate::env::module_data::extend_planned(
                            plan,
                            imports.clone(),
                            opts.clone(),
                            trust_level,
                            true,
                            true,
                            lean_types::lean::environment::OLeanLevel::from_repr(level),
                            level != 2,
                        )?;
                        crate::env::keyed_decls_attribute::flush_all_pending();
                        // the key's sighting (FR12: its marker, so that its recurrence saves its
                        // own image), then the manifest of a run without the walk
                        import_image_save(
                            &imports,
                            &opts,
                            trust_level,
                            flags,
                            &module_names,
                            &module_flags,
                            &regions,
                            &env,
                        )?;
                        let shape = lean_obj::LByteArray::from_slice(&import_shape_bytes(&s));
                        import_image_note_extend(&key, n as u32, &module_names, &regions, &shape);
                        slean_base::logln!("env-loader", "extend {n} {} image", module_names.len());

                        std::mem::forget(s);
                        std::mem::forget(st);
                        if let (Some(hook), Some(args)) = (PRELOAD_HOOK.get(), hook_args.clone()) {
                            hook(args);
                        }
                        return Ok(env);
                    }
                }
            }
            // spec 011 FR19: what the modules' initializers change (they run in `finalize_import`) is
            // recorded for the image saved below; the builtin tables' parked entries (spec 017 FR24)
            // go in before and after, so that the window's table writes go through their references.
            slean_base::logln!(
                "env-loader",
                "cold {} {}",
                module_names.len(),
                why.join("; ")
            );
            let recording = !crate::env::load_dynlib::any_loaded() && import_image_init_begin();
            crate::env::keyed_decls_attribute::flush_all_pending();
            let env = crate::env::module_data::finalize_import_with(
                &s,
                imports.clone(),
                opts.clone(),
                trust_level,
                true,
                true,
                lean_types::lean::environment::OLeanLevel::from_repr(level),
                level != 2,
                false,
                load_codegen_ir,
            );
            crate::env::keyed_decls_attribute::flush_all_pending();
            if recording {
                // The environment the image keeps as its root is left as it is: the state's values
                // reach it (the stub closures hold it), and walking it for older objects would visit
                // every one of its objects (runtime's skip).
                match &env {
                    Ok(e) => {
                        import_image_init_end_skipping(e);
                    }
                    Err(_) => {
                        import_image_init_end();
                    }
                }
            }
            let env = env?;
            import_image_save(
                &imports,
                &opts,
                trust_level,
                flags,
                &module_names,
                &module_flags,
                &regions,
                &env,
            )?;
            std::mem::forget(s);
            std::mem::forget(st);
            if let (Some(hook), Some(args)) = (PRELOAD_HOOK.get(), hook_args.clone()) {
                hook(args);
            }
            Ok(env)
        })();
        importing.set(Obj::boxed(0));
        run_init.set(Obj::boxed(0));
        r
    };
    let keep = |r: Result<LeanEnvironment, IoError>| {
        if let Ok(env) = &r {
            frozen_put(key, env);
        }
        r
    };
    if !profiler {
        return keep(body());
    }
    // `profileitIO "import" opts`: the body as an `IO` action timed under "import".
    // The closure `profileitIOUnsafe` applies (on this thread, before it returns) takes the body
    // from a thread-local slot, so it captures no Lean value.
    IMPORT_BODY.with(|b| *b.borrow_mut() = Some(Box::new(body)));
    let act = lean_obj::closure::Closure::from_fn(1, |_| {
        let f = IMPORT_BODY
            .with(|b| b.borrow_mut().take())
            .expect("the import body, run once");
        lean_obj::closure::est_out(f().map(Value::into_obj).map_err(Value::into_obj))
    });
    let r = crate::data::util::profile::profileit_io_unsafe_as::<IoError, LeanEnvironment>(
        &LString::new("import"),
        &prof_opts,
        act.into_obj(),
        Name::anonymous(),
    );
    IMPORT_BODY.with(|b| b.borrow_mut().take());
    keep(r)
}

/// spec 011 FR31: the walk's shape of the import `s`, for its extended import's manifest: the
/// number of modules, then for each module in order its name's components (`1`, a string's length
/// and bytes; `2`, a number), its import's flags (`importAll`, `isExported`, `isMeta`, `hasData`,
/// `needsIRTrans`), its IR phases, and its data parts' and IR parts' counts, little-endian.
fn import_shape_bytes(s: &lean_types::lean::environment::ImportState) -> Vec<u8> {
    use lean_types::lean::environment::{
        EffectiveImportApi as _, ImportStateApi as _, ImportedModuleApi as _,
    };
    use lean_types::lean::setup::ImportApi as _;
    use slean_rt::containers::HashMapExt as _;
    let mut out = Vec::new();
    out.extend_from_slice(&(s.module_names().len() as u32).to_le_bytes());
    for n in s.module_names().iter() {
        let Some(m) = s.module_name_map().get(n) else {
            return Vec::new();
        };
        let mut comps = Vec::new();
        let mut c = n.clone();
        loop {
            match c.view() {
                NameView::Str { pre, str } => {
                    comps.push(Err(str.as_str().as_bytes().to_vec()));
                    c = pre.clone();
                }
                NameView::Num { pre, i } => {
                    comps.push(Ok(i.to_u64().unwrap_or(u64::MAX)));
                    c = pre.clone();
                }
                NameView::Anonymous => break,
            }
        }
        out.extend_from_slice(&(comps.len() as u32).to_le_bytes());
        for comp in comps.iter().rev() {
            // not a Lean exception: a string component (`Err`) or a numeric one.
            match comp {
                Err(bytes) => {
                    out.push(1);
                    out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
                    out.extend_from_slice(bytes);
                }
                Ok(i) => {
                    out.push(2);
                    out.extend_from_slice(&i.to_le_bytes());
                }
            }
        }
        let e = m.to_effective_import();
        let i = e.to_import();
        let flags = u8::from(i.import_all())
            | u8::from(i.is_exported()) << 1
            | u8::from(i.is_meta()) << 2
            | u8::from(e.has_data()) << 3
            | u8::from(m.needs_ir_trans()) << 4;
        out.push(flags);
        out.push(e.ir_phases() as u8);
        out.extend_from_slice(&(m.parts().len() as u32).to_le_bytes());
        out.extend_from_slice(&(m.ir_parts().len() as u32).to_le_bytes());
    }
    out
}

/// spec 011 FR31: how the import `s` imports each of its modules, in its order, a byte each (`import
/// all`, `public`, `meta`, its data imported, its IR phases, the importer a `module`): their image
/// keys' module sets tell bases of the same modules imported otherwise apart (FR29), so that such
/// a base is not loaded to be declined.
fn module_flags_of(
    s: &lean_types::lean::environment::ImportState,
    is_module: bool,
) -> lean_obj::LByteArray {
    use lean_types::lean::environment::{
        EffectiveImportApi as _, ImportStateApi as _, ImportedModuleApi as _,
    };
    use lean_types::lean::setup::ImportApi as _;
    use slean_rt::containers::HashMapExt as _;
    let bytes: Vec<u8> = s
        .module_names()
        .iter()
        .map(|n| match s.module_name_map().get(n) {
            Some(m) => {
                let e = m.to_effective_import();
                let i = e.to_import();
                u8::from(i.import_all())
                    | u8::from(i.is_exported()) << 1
                    | u8::from(i.is_meta()) << 2
                    | u8::from(e.has_data()) << 3
                    | (e.ir_phases() as u8 & 3) << 4
                    | u8::from(is_module) << 6
            }
            None => u8::MAX,
        })
        .collect();
    lean_obj::LByteArray::from_slice(&bytes)
}

/// spec 011 FR31: the import state [`import_shape_bytes`] gave `shape` of, its modules' parts the
/// regions `regions` (data parts, then IR parts, in its order, each a part's region with its root
/// the part's data); `None` when they do not match.
fn import_state_of(
    shape: &[u8],
    regions: &LArray<lean_types::lean::compacted_region::CompactedRegion>,
) -> Option<lean_types::lean::environment::ImportState> {
    use lean_types::lean::compacted_region::CompactedRegionApi as _;
    use lean_types::lean::environment::{
        EffectiveImport, EffectiveImportApi as _, ImportState, ImportStateApi as _, ImportedModule,
        ImportedModuleApi as _, ModuleData,
    };
    use lean_types::lean::setup::{IRPhases, ImportApi as _};
    use slean_rt::containers::HashMapExt as _;
    let mut b = shape;
    let mut take = |n: usize| -> Option<&[u8]> {
        let (h, t) = b.split_at_checked(n)?;
        b = t;
        Some(h)
    };
    let u32_of = |x: &[u8]| u32::from_le_bytes(x.try_into().unwrap_or_default());
    let count = u32_of(take(4)?) as usize;
    // each module's name, flags, phases and part counts
    let mut mods = Vec::with_capacity(count);
    let (mut data_parts, mut ir_parts) = (0usize, 0usize);
    for _ in 0..count {
        let comps = u32_of(take(4)?);
        let mut name = Name::anonymous();
        for _ in 0..comps {
            name = match take(1)?[0] {
                1 => {
                    let len = u32_of(take(4)?) as usize;
                    let s = std::str::from_utf8(take(len)?).ok()?;
                    Name::str(name, LString::new(s))
                }
                2 => {
                    let i = u64::from_le_bytes(take(8)?.try_into().ok()?);
                    slean_init::core_data::init::prelude::name_mk_num(name, Nat::from_u64(i))
                }
                _ => return None,
            };
        }
        let flags = take(1)?[0];
        let phases = match take(1)?[0] {
            0 => IRPhases::Runtime,
            1 => IRPhases::Comptime,
            2 => IRPhases::All,
            _ => return None,
        };
        let (dp, ip) = (u32_of(take(4)?) as usize, u32_of(take(4)?) as usize);
        data_parts += dp;
        ir_parts += ip;
        mods.push((name, flags, phases, dp, ip));
    }
    if !b.is_empty() || data_parts + ir_parts != regions.len() {
        return None;
    }
    let part = |r: &lean_types::lean::compacted_region::CompactedRegion| {
        Prod::new(ModuleData::from_obj(r.root().clone().into_obj()), r.clone())
    };
    let (mut d, mut i) = (0usize, data_parts);
    let mut map =
        lean_types::lean_std::data::hash_map::basic::HashMap::<Name, ImportedModule>::empty();
    let mut names = Vec::with_capacity(count);
    for (name, flags, phases, dp, ip) in mods {
        let parts: Vec<_> = (d..d + dp)
            .filter_map(|k| regions.get(k))
            .map(part)
            .collect();
        let irs: Vec<_> = (i..i + ip)
            .filter_map(|k| regions.get(k))
            .map(part)
            .collect();
        d += dp;
        i += ip;
        let import = lean_types::lean::setup::Import::mk(
            name.clone(),
            flags & 1 != 0,
            flags & 2 != 0,
            flags & 4 != 0,
        );
        let m = ImportedModule::mk(
            EffectiveImport::mk(import, phases, flags & 8 != 0),
            LArray::from_vec(parts),
            LArray::from_vec(irs),
            flags & 16 != 0,
        );
        map = map.insert(name.clone(), m);
        names.push(name);
    }
    Some(ImportState::mk(map, LArray::from_vec(names)))
}

type ImportBody = Box<dyn FnOnce() -> Result<LeanEnvironment, IoError>>;

thread_local! {
    /// The body of this thread's `importModulesWithImage` under the profiler.
    static IMPORT_BODY: std::cell::RefCell<Option<ImportBody>> = const { std::cell::RefCell::new(None) };
}

fn nat(n: usize) -> Nat {
    Nat::small(n)
}

/// `` `Lean.Parser.Module.<k> ``
fn module_kind(k: &str) -> Name {
    let n = Name::str(Name::anonymous(), LString::new("Lean"));
    let n = Name::str(n, LString::new("Parser"));
    let n = Name::str(n, LString::new("Module"));
    Name::str(n, LString::new(k))
}

static HEADER: LeanLazy<Name> = LeanLazy::new(|| module_kind("header"));
static MODULE_TK: LeanLazy<Name> = LeanLazy::new(|| module_kind("moduleTk"));
static PRELUDE: LeanLazy<Name> = LeanLazy::new(|| module_kind("prelude"));
static IMPORT: LeanLazy<Name> = LeanLazy::new(|| module_kind("import"));
static PUBLIC: LeanLazy<Name> = LeanLazy::new(|| module_kind("public"));
static META: LeanLazy<Name> = LeanLazy::new(|| module_kind("meta"));
static ALL: LeanLazy<Name> = LeanLazy::new(|| module_kind("all"));
static INIT: LeanLazy<Name> = LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("Init")));
static DEPRECATED_MODULE_EXT: LeanLazy<Name> = LeanLazy::new(|| {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Lean")),
        LString::new("deprecatedModuleExt"),
    )
});

/// `NameSet.empty` and the empty `NameMap` (`{}`): `Std.DTreeMap.Internal.Impl.leaf`.
fn empty_tree<T: Value>() -> T {
    T::from_obj(Obj::boxed(1))
}

/// `msg : MessageData` for a string `msg` (`ofFormat (format msg)`).
fn string_message(s: LString) -> MessageData {
    crate::data::vocab::message::message_of_format(Format::text(s))
}

/// The message `{ fileName, pos, severity, data }` with the other fields' defaults.
fn message(
    file_name: LString,
    pos: lean_types::lean::data::position::Position,
    severity: MessageSeverity,
    data: MessageData,
) -> BaseMessage<MessageData> {
    BaseMessage::mk(
        file_name,
        pos,
        LOption::none(),
        false,
        severity,
        false,
        LString::new(""),
        data,
    )
}

/// `stx.getTrailing?.any (·.toString.contains "deprecated_module: ignore")`
fn trailing_ignores_deprecation(stx: &Syntax) -> bool {
    match slean_init::core_data::init::meta::defs::syntax_get_trailing_q(stx).get() {
        Some(t) => {
            let s = rstr::utf8_extract(t.str(), t.start_pos().byte_idx(), t.stop_pos().byte_idx());
            s.as_str().contains("deprecated_module: ignore")
        }
        None => false,
    }
}

/// `$[k%$tk]?` at argument `i` of `stx`: `Some(None)` when absent, `Some(Some(tk))` for a node of
/// kind `kind`, `None` when the syntax does not match.
fn optional_atom(stx: &Syntax, i: usize, kind: &Name) -> Option<Option<Syntax>> {
    let a = slean_init::core_data::init::prelude::syntax_get_arg(stx, &nat(i));
    if slean_init::core_data::init::meta::defs::syntax_is_none(&a) {
        return Some(None);
    }
    if !slean_init::core_data::init::prelude::syntax_matches_null(a.clone(), &nat(1)) {
        return None;
    }
    let t = slean_init::core_data::init::prelude::syntax_get_arg(&a, &nat(0));
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(t.clone(), kind) {
        return None;
    }
    Some(Some(slean_init::core_data::init::prelude::syntax_get_arg(
        &t,
        &nat(0),
    )))
}

/// The parts of `` `(Parser.Module.header| $[module%$moduleTk]? $[prelude%$preludeTk]?
/// $importsStx*) ``: the two optional atoms and the imports.
fn match_header(stx: &Syntax) -> Option<(Option<Syntax>, Option<Syntax>, LArray<Syntax>)> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), HEADER.get()) {
        return None;
    }
    let module_tk = optional_atom(stx, 0, MODULE_TK.get())?;
    let prelude_tk = optional_atom(stx, 1, PRELUDE.get())?;
    let imports = slean_init::core_data::init::prelude::syntax_get_args(&get_arg(stx, &nat(2)));
    Some((module_tk, prelude_tk, imports))
}

/// The parts of `` `(Parser.Module.import| $[public%$publicTk]? $[meta%$metaTk]? import
/// $[all%$allTk]? $n) ``: the three optional atoms and the module identifier.
type ImportParts = (Option<Syntax>, Option<Syntax>, Option<Syntax>, Syntax);

fn match_import(stx: &Syntax) -> Option<ImportParts> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), IMPORT.get()) {
        return None;
    }
    let public_tk = optional_atom(stx, 0, PUBLIC.get())?;
    let meta_tk = optional_atom(stx, 1, META.get())?;
    let all_tk = optional_atom(stx, 3, ALL.get())?;
    if !slean_init::core_data::init::prelude::syntax_matches_null(
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &nat(5)),
        &nat(0),
    ) {
        return None;
    }
    Some((
        public_tk,
        meta_tk,
        all_tk,
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &nat(4)),
    ))
}

/// `unreachable!` in `HeaderSyntax.imports`, at Lean's line and column, with the default `d`.
fn unreachable<T: Value>(line: u64, col: u64, d: T) -> T {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Elab.Import"),
        &LString::new("Lean.Elab.HeaderSyntax.imports"),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new("unreachable code has been reached"),
    );
    lean_types::externs::init::prelude::panic_core(&Inhabited::mk(d), msg)
}

/// `HeaderSyntax.startPos header := header.raw.getPos?.getD 0`
#[lean_obj::lean_export("Lean.Elab.HeaderSyntax.startPos", boxed)]
pub fn header_start_pos(header: &TSyntax) -> PosRaw {
    match slean_init::core_data::init::prelude::syntax_get_pos_q(header.raw(), false).get() {
        Some(p) => p.clone(),
        None => PosRaw::mk(nat(0)),
    }
}

/// `HeaderSyntax.isModule header := !header.raw[0].isNone`
#[lean_obj::lean_export("Lean.Elab.HeaderSyntax.isModule", boxed)]
pub fn header_is_module(header: &TSyntax) -> bool {
    !slean_init::core_data::init::meta::defs::syntax_is_none(
        &slean_init::core_data::init::prelude::syntax_get_arg(header.raw(), &nat(0)),
    )
}

/// `HeaderSyntax.imports stx includeInit`: `Init` (also as `meta`) unless `prelude` or not
/// `includeInit`, then the imports, exported when `public` or outside the module system.
#[lean_obj::lean_export("Lean.Elab.HeaderSyntax.imports", boxed)]
pub fn header_imports(stx: TSyntax, include_init: bool) -> LArray<Import> {
    let Some((module_tk, prelude_tk, imports_stx)) = match_header(stx.raw()) else {
        return unreachable(41, 9, LArray::new());
    };
    let mut imports = if prelude_tk.is_none() && include_init {
        LArray::new()
            .push(Import::mk(INIT.get().clone(), false, true, false))
            .push(Import::mk(INIT.get().clone(), false, true, true))
    } else {
        LArray::new()
    };
    for imp in imports_stx.iter() {
        let i = match match_import(imp) {
            Some((public_tk, meta_tk, all_tk, n)) => Import::mk(
                slean_init::core_data::init::meta::defs::tsyntax_get_id(TSyntax::cast_ref(
                    n.as_obj(),
                )),
                all_tk.is_some(),
                public_tk.is_some() || module_tk.is_none(),
                meta_tk.is_some(),
            ),
            None => unreachable(40, 13, default_import()),
        };
        imports = imports.push(i);
    }
    imports
}

/// `instance : Inhabited Import` (derived): the structure's defaults (`isExported := true`).
fn default_import() -> Import {
    Import::mk(Name::anonymous(), false, true, false)
}

/// `HeaderSyntax.toModuleHeader stx := { isModule := stx.isModule, imports := stx.imports }`
#[lean_obj::lean_export("Lean.Elab.HeaderSyntax.toModuleHeader")]
pub fn header_to_module_header(stx: TSyntax) -> ModuleHeader {
    let is_module = header_is_module(&stx);
    ModuleHeader::mk(header_imports(stx, true), is_module)
}

/// `headerToImports := @HeaderSyntax.imports`
#[lean_obj::lean_export("Lean.Elab.headerToImports", boxed)]
pub fn header_to_imports(stx: TSyntax, include_init: bool) -> LArray<Import> {
    header_imports(stx, include_init)
}

type NameSet = TreeSet<Name>;

/// `checkDeprecatedImports env imports opts inputCtx startPos messages headerStx?
/// origHeaderStx?`: a warning for each import of a deprecated module, unless the linter is off,
/// the `module` keyword says `-- deprecated_module: ignore` (all) or the import does (that one).
#[allow(clippy::too_many_arguments)]
/// `<= v4.34` borrowed `start_pos` trampoline for `checkDeprecatedImports` (spec 036 FR4).
#[allow(dead_code, clippy::too_many_arguments)]
pub fn check_deprecated_imports_v434(
    env: &LeanEnvironment,
    imports: &LArray<Import>,
    opts: Options,
    input_ctx: InputContext,
    start_pos: &PosRaw,
    messages: MessageLog,
    header_stx: LOption<TSyntax>,
    orig_header_stx: LOption<TSyntax>,
) -> MessageLog {
    check_deprecated_imports(
        env,
        imports,
        opts,
        input_ctx,
        start_pos.clone(),
        messages,
        header_stx,
        orig_header_stx,
    )
}

#[lean_obj::lean_export("Lean.Elab.checkDeprecatedImports", boxed)]
pub fn check_deprecated_imports(
    env: &LeanEnvironment,
    imports: &LArray<Import>,
    opts: Options,
    input_ctx: InputContext,
    start_pos: PosRaw,
    messages: MessageLog,
    header_stx: LOption<TSyntax>,
    orig_header_stx: LOption<TSyntax>,
) -> MessageLog {
    let mut opts = opts;
    let mut ignore: NameSet = empty_tree();
    // `NameMap String.Pos.Raw`
    let mut positions: Obj = empty_tree();
    let header = orig_header_stx.get().or(header_stx.get()).cloned();
    if let Some((module_tk, _, imports_stx)) = header.as_ref().and_then(|h| match_header(h.raw())) {
        if module_tk.as_ref().is_some_and(trailing_ignores_deprecation) {
            opts = crate::data::data::options::set_bool(
                opts,
                crate::lean_globals::lean::deprecated_module::MODULE
                    .get()
                    .name()
                    .clone(),
                false,
            );
        }
        for imp in imports_stx.iter() {
            let Some((_, _, _, n)) = match_import(imp) else {
                continue;
            };
            let n = TSyntax::cast_ref(n.as_obj());
            if trailing_ignores_deprecation(imp) {
                ignore = crate::data::data::name_map::basic::name_set_insert(
                    ignore,
                    slean_init::core_data::init::meta::defs::tsyntax_get_id(n),
                );
            }
            if let Some(pos) =
                slean_init::core_data::init::prelude::syntax_get_pos_q(imp, false).get()
            {
                positions = crate::data::data::name_map::basic::name_map_insert(
                    positions,
                    slean_init::core_data::init::meta::defs::tsyntax_get_id(n),
                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(pos.clone())),
                )
                .into_obj();
            }
        }
    }
    let linter = crate::lean_globals::lean::deprecated_module::MODULE.get();
    if !crate::data::data::options::get_bool(&opts, linter.name(), linter.def_value().view()) {
        return messages;
    }
    let mut messages = messages;
    for imp in imports.iter() {
        let module = imp.module();
        if crate::data::data::name_map::basic::name_set_contains(&ignore, module) {
            continue;
        }
        let Some(idx) = crate::env::environment::get_module_idx_q(env, module)
            .get()
            .cloned()
        else {
            continue;
        };
        let Some(entry) = crate::env::deprecated_module::get_deprecated_module_by_idx_q(env, &idx)
            .get()
            .cloned()
        else {
            continue;
        };
        let pos = match name_map_find_q::<PosRaw>(&positions, module).get() {
            Some(p) => p.clone(),
            None => start_pos.clone(),
        };
        let pos = crate::data::data::position::to_position(input_ctx.file_map().clone(), &pos);
        let warning = crate::env::deprecated_module::format_deprecated_module_warning(
            env,
            &idx,
            module.clone(),
            entry,
        );
        let data =
            MessageData::tagged(DEPRECATED_MODULE_EXT.get().clone(), string_message(warning));
        let msg = message(
            input_ctx.file_name().clone(),
            pos,
            MessageSeverity::Warning,
            data,
        );
        messages = crate::data::vocab::message::add(msg, messages);
    }
    messages
}

/// `osForbiddenChars` (private in Lean)
const OS_FORBIDDEN_CHARS: [char; 7] = ['<', '>', '"', '|', '?', '*', '!'];

/// `osForbiddenNames` (private in Lean)
const OS_FORBIDDEN_NAMES: [&str; 28] = [
    "CON", "PRN", "AUX", "NUL", "COM1", "COM2", "COM3", "COM4", "COM5", "COM6", "COM7", "COM8",
    "COM9", "COM¹", "COM²", "COM³", "LPT1", "LPT2", "LPT3", "LPT4", "LPT5", "LPT6", "LPT7", "LPT8",
    "LPT9", "LPT¹", "LPT²", "LPT³",
];

/// `osForbiddenChars : Array Char` (private in Lean)
#[lean_obj::lean_export(
    "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars",
    module = "Lean.Elab.Import"
)]
pub fn os_forbidden_chars() -> LArray<Boxed<u32>> {
    LArray::from_vec(
        OS_FORBIDDEN_CHARS
            .iter()
            .map(|c| Boxed::new(*c as u32))
            .collect(),
    )
}

/// `osForbiddenNames : Array String` (private in Lean)
#[lean_obj::lean_export(
    "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenNames",
    module = "Lean.Elab.Import"
)]
pub fn os_forbidden_names() -> LArray<LString> {
    LArray::from_vec(OS_FORBIDDEN_NAMES.iter().map(|s| LString::new(s)).collect())
}

/// `checkComponentPortability comp` (private in Lean): why a module name component is not a
/// portable file name, if it is not.
#[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.checkComponentPortability")]
pub fn check_component_portability(comp: LString) -> LOption<LString> {
    let s = comp.as_str();
    // `comp.toUpper`: `Char.toUpper` changes ASCII letters only.
    let upper = s.to_ascii_uppercase();
    if OS_FORBIDDEN_NAMES.contains(&upper.as_str()) {
        return LOption::some(LString::new(&format!(
            "'{s}' is a reserved file name on some operating systems"
        )));
    }
    match OS_FORBIDDEN_CHARS.iter().find(|c| s.contains(**c)) {
        Some(c) => LOption::some(LString::new(&format!(
            "contains character '{c}' which is forbidden on some operating systems"
        ))),
        None => LOption::none(),
    }
}

/// `checkModuleNamePortability.go` (private in Lean): an error for each component of `name`, from
/// the last, that is not portable.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Import.0.Lean.Elab.checkModuleNamePortability.go",
    boxed
)]
pub fn check_module_name_portability_go(
    main_module: Name,
    input_ctx: InputContext,
    start_pos: &PosRaw,
    name: Name,
    messages: MessageLog,
) -> MessageLog {
    let (mut name, mut messages) = (name, messages);
    loop {
        let parent = match name.view() {
            NameView::Anonymous => return messages,
            NameView::Str { pre, str } => {
                if let Some(reason) = check_component_portability(str.clone()).get() {
                    let text = format!(
                        "module name '{}' is not portable: {}",
                        slean_init::core_data::init::data::to_string::name::name_to_string(
                            main_module.clone(),
                            true
                        )
                        .as_str(),
                        reason.as_str()
                    );
                    let msg = message(
                        input_ctx.file_name().clone(),
                        crate::data::data::position::to_position(
                            input_ctx.file_map().clone(),
                            start_pos,
                        ),
                        MessageSeverity::Error,
                        string_message(LString::new(&text)),
                    );
                    messages = crate::data::vocab::message::add(msg, messages);
                }
                pre.clone()
            }
            NameView::Num { pre, .. } => pre.clone(),
            _ => unreachable!("a name is anonymous, a string or a number"),
        };
        name = parent;
    }
}

/// `checkModuleNamePortability mainModule inputCtx startPos messages`
#[lean_obj::lean_export("Lean.Elab.checkModuleNamePortability", boxed)]
pub fn check_module_name_portability(
    main_module: Name,
    input_ctx: InputContext,
    start_pos: &PosRaw,
    messages: MessageLog,
) -> MessageLog {
    check_module_name_portability_go(
        main_module.clone(),
        input_ctx,
        start_pos,
        main_module,
        messages,
    )
}

/// `processHeaderCore startPos imports isModule opts messages inputCtx trustLevel plugins leakEnv
/// mainModule package? arts headerStx? origHeaderStx?`: the imported environment (an empty one,
/// with an error, when importing fails) and the header's messages.
/// `<= v4.34` borrowed `start_pos` trampoline for `processHeaderCore` (spec 036 FR4).
#[allow(dead_code, clippy::too_many_arguments)]
pub fn process_header_core_v434(
    start_pos: &PosRaw,
    imports: LArray<Import>,
    is_module: bool,
    opts: Options,
    messages: MessageLog,
    input_ctx: InputContext,
    trust_level: u32,
    plugins: LArray<Plugin>,
    leak_env: bool,
    main_module: Name,
    package: LOption<LString>,
    arts: Obj,
    header_stx: LOption<TSyntax>,
    orig_header_stx: LOption<TSyntax>,
) -> Result<Prod<LeanEnvironment, MessageLog>, IoError> {
    process_header_core(
        start_pos.clone(),
        imports,
        is_module,
        opts,
        messages,
        input_ctx,
        trust_level,
        plugins,
        leak_env,
        main_module,
        package,
        arts,
        header_stx,
        orig_header_stx,
    )
}

#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.processHeaderCore", io, boxed)]
pub fn process_header_core(
    start_pos: PosRaw,
    imports: LArray<Import>,
    is_module: bool,
    opts: Options,
    messages: MessageLog,
    input_ctx: InputContext,
    trust_level: u32,
    plugins: LArray<Plugin>,
    leak_env: bool,
    main_module: Name,
    package: LOption<LString>,
    arts: Obj,
    header_stx: LOption<TSyntax>,
    orig_header_stx: LOption<TSyntax>,
) -> Result<Prod<LeanEnvironment, MessageLog>, IoError> {
    // `OLeanLevel`: `.exported`, `.server`, `.private`
    let level = if is_module {
        let in_server = crate::lean_globals::lean::core_m::IN_SERVER.get();
        if crate::data::data::options::get_bool(
            &opts,
            in_server.name(),
            in_server.def_value().view(),
        ) {
            1
        } else {
            0
        }
    } else {
        2
    };
    // Lean v4.38 (`Lean/Elab/Import.lean`): a file that does not postpone its codegen to `leanir`
    // needs imported LCNF signatures from `.ir.sig` of imports that do postpone; server loads full IR.
    let postpone_compile = crate::lean_globals::lean::compiler::options::POSTPONE_COMPILE.get();
    let load_codegen_ir = !crate::data::data::options::get_bool(
        &opts,
        postpone_compile.name(),
        postpone_compile.def_value().view(),
    ) && level != 1;
    let imported = import_modules_with_image(
        imports.clone(),
        opts.clone(),
        trust_level,
        plugins,
        leak_env,
        level,
        arts,
        load_codegen_ir,
    );
    let (env, messages) = match imported {
        Ok(env) => (env, messages),
        Err(e) => {
            let env = crate::env::environment::mk_empty_environment(0)?;
            let pos =
                crate::data::data::position::to_position(input_ctx.file_map().clone(), &start_pos);
            let msg = message(
                input_ctx.file_name().clone(),
                pos,
                MessageSeverity::Error,
                string_message(slean_init::system::init::system::io_error::to_string(e)),
            );
            (env, crate::data::vocab::message::add(msg, messages))
        }
    };
    let env = crate::compiler_ir::compiler::mod_pkg_ext::environment_set_module_package(
        package,
        crate::env::environment::set_main_module(env, main_module.clone()),
    );
    let messages = check_deprecated_imports(
        &env,
        &imports,
        opts,
        input_ctx.clone(),
        start_pos.clone(),
        messages,
        header_stx,
        orig_header_stx,
    );
    let messages = check_module_name_portability(main_module, input_ctx, &start_pos, messages);
    Ok(Prod::new(env, messages))
}

/// `processHeader header opts messages inputCtx trustLevel plugins leakEnv mainModule`
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.processHeader", io, boxed)]
pub fn process_header(
    header: TSyntax,
    opts: Options,
    messages: MessageLog,
    input_ctx: InputContext,
    trust_level: u32,
    plugins: LArray<Plugin>,
    leak_env: bool,
    main_module: Name,
) -> Result<Prod<LeanEnvironment, MessageLog>, IoError> {
    let start_pos = header_start_pos(&header);
    let imports = header_imports(header.clone(), true);
    let is_module = header_is_module(&header);
    process_header_core(
        start_pos,
        imports,
        is_module,
        opts,
        messages,
        input_ctx,
        trust_level,
        plugins,
        leak_env,
        main_module,
        LOption::none(),
        empty_tree(),
        LOption::some(header),
        LOption::none(),
    )
}

/// `parseImports input fileName?`: the header's imports, the position after it and the parser's
/// messages.
#[lean_obj::lean_export("Lean.Elab.parseImports", io, boxed)]
pub fn parse_imports(
    input: LString,
    file_name: LOption<LString>,
) -> Result<
    Prod<LArray<Import>, Prod<lean_types::lean::data::position::Position, MessageLog>>,
    IoError,
> {
    let file_name = match file_name.get() {
        Some(f) => f.clone(),
        None => LString::new("<input>"),
    };
    let end_pos = PosRaw::mk(Nat::from_u64(input.as_bytes().len() as u64));
    let input_ctx = crate::parser::safe::extension::ext_entries3::mk_input_context(
        input, file_name, true, end_pos,
    );
    // v4.37's `parseHeader` takes a start position (`0` by default).
    let r = crate::parser::safe::module::parse_header(input_ctx.clone(), PosRaw::mk(Nat::small(0)))
        .map(
            lean_obj::retype::<
                _,
                lean_types::Prod<
                    lean_types::init::prelude::TSyntax,
                    lean_types::Prod<
                        lean_types::lean::parser::module::ModuleParserState,
                        lean_types::lean::message::MessageLog,
                    >,
                >,
            >,
        )?;
    let (header, rest) = (r.fst(), r.snd());
    let (parser_state, messages) = (rest.fst(), rest.snd());
    let imports = header_imports(header.clone(), true);
    let pos =
        crate::data::data::position::to_position(input_ctx.file_map().clone(), parser_state.pos());
    Ok(Prod::new(imports, Prod::new(pos, messages.clone())))
}

/// `printImports input fileName?`: each import's .olean file, one per line (`lean --deps`). An
/// import held natively, with no `.olean` on disk, is named by the file holding it (spec 017
/// FR44, [`crate::env::native_slean::deps_file`]).
#[lean_obj::lean_export("Lean.Elab.printImports", io, boxed, types(ret = "()"))]
pub fn print_imports(input: LString, file_name: LOption<LString>) -> Result<Obj, IoError> {
    let deps = parse_imports(input, file_name)?;
    for dep in deps.fst().iter() {
        let fname = crate::data::util::path::find_olean(dep.module().clone())?;
        let fname = crate::env::native_slean::deps_file(dep.module(), &fname);
        crate::elab::parse_imports_fast::println(fname.to_string().clone())?;
    }
    Ok(Obj::boxed(0))
}

/// `printImportSrcs input fileName?`: each import's source file, one per line.
#[lean_obj::lean_export("Lean.Elab.printImportSrcs", io, boxed, types(ret = "()"))]
pub fn print_import_srcs(input: LString, file_name: LOption<LString>) -> Result<Obj, IoError> {
    let sp = crate::data::util::path::get_src_search_path()?;
    let deps = parse_imports(input, file_name)?;
    for dep in deps.fst().iter() {
        let fname = crate::data::util::path::find_lean(sp.clone(), dep.module().clone())?;
        crate::elab::parse_imports_fast::println(fname.to_string().clone())?;
    }
    Ok(Obj::boxed(0))
}

// ---------------------------------------------------------------------------------------------
// spec 042 FR2: imports a language server's worker zygote made and froze.

/// An import the worker zygote froze: its arguments' key, the environment, and its modules'
/// files with their modification times then (a file changed since makes it stale).
struct Frozen {
    key: u64,
    env: lean_obj::Shared<LeanEnvironment>,
    files: Vec<(Box<[u8]>, Option<slean_olean::archive::FileId>)>,
}

/// The zygote's frozen imports, newest last; inherited by the workers it forks.
static FROZEN: std::sync::Mutex<Vec<Frozen>> = std::sync::Mutex::new(Vec::new());

/// How many imports a process keeps (the oldest goes first; spec 011 FR32 Tier 1).
const FROZEN_MAX: usize = 8;

/// What a forked worker does with an import it made itself: asks the zygote to make it too.
type PreloadHook = Box<dyn Fn(Obj) + Send + Sync>;

static PRELOAD_HOOK: std::sync::OnceLock<PreloadHook> = std::sync::OnceLock::new();

/// spec 042 FR2: `hook` gets the arguments of every import this process makes itself, as one
/// object for [`preload_import`] (a forked worker sends them to its zygote).
pub fn set_preload_hook(hook: PreloadHook) {
    let _ = PRELOAD_HOOK.set(hook);
}

/// What a `lean --lake-worker` run's probe does with its first import (spec 031 FR66): gets its
/// arguments (`None` for an import [`preload_import`] cannot make: one not kept, without `leakEnv`
/// or initializers' execution) before the import is made, and ends the process.
type ImportProbe = Box<dyn Fn(Option<Obj>) + Send + Sync>;

static IMPORT_PROBE: std::sync::OnceLock<ImportProbe> = std::sync::OnceLock::new();

/// spec 031 FR66: `probe` gets the arguments of the first import this process makes, before it is
/// made, and ends the process: the lake worker learns a run's import from a probe of it, makes the
/// import itself, then forks the run, which takes it frozen.
pub fn set_import_probe(probe: ImportProbe) {
    let _ = IMPORT_PROBE.set(probe);
}

/// `importModulesWithImage`'s arguments as one object, [`preload_import`]'s.
fn pack_import_args(
    imports: &LArray<Import>,
    opts: &Options,
    trust_level: u32,
    plugins: &LArray<Plugin>,
    leak_env: bool,
    level: u8,
    arts: &Obj,
) -> Obj {
    Obj::new_ctor(
        0,
        [
            imports.clone().into_obj(),
            opts.clone().into_obj(),
            Nat::small(trust_level as usize).into_obj(),
            plugins.clone().into_obj(),
            Obj::boxed(leak_env as usize),
            Obj::boxed(level as usize),
            arts.clone(),
        ],
        0,
    )
    .finish()
}

/// A key of an import's arguments: equal arguments give equal keys (a hash of their values).
pub fn import_key(
    imports: &LArray<Import>,
    opts: &Options,
    trust_level: u32,
    plugins: &LArray<Plugin>,
    leak_env: bool,
    level: u8,
    arts: &Obj,
    search_path: &[String],
) -> u64 {
    use std::hash::Hasher as _;
    let mut h = std::collections::hash_map::DefaultHasher::new();
    for o in [imports.as_obj(), opts.as_obj(), plugins.as_obj(), arts] {
        hash_value(o, &mut h, 0);
    }
    h.write_u32(trust_level);
    h.write_u8(leak_env as u8);
    h.write_u8(level);
    // The modules are looked up on the search path: another one is another import.
    for d in search_path {
        h.write(d.as_bytes());
    }
    h.finish()
}

/// Hashes `o`'s value: scalars, constructors (their tag, fields and scalar bytes), strings,
/// arrays and big numbers by what they hold; anything else (closures, references) by identity, so
/// that two imports with them never look equal.
fn hash_value(o: &Obj, h: &mut impl std::hash::Hasher, depth: usize) {
    if let Some(n) = o.unbox() {
        h.write_u8(0);
        h.write_usize(n);
        return;
    }
    if depth > 64 {
        h.write_usize(o.addr());
        return;
    }
    if let Some(c) = o.ctor() {
        h.write_u8(1);
        h.write_u8(c.tag());
        h.write_usize(c.num_objs());
        for i in 0..c.num_objs() {
            hash_value(c.field(i), h, depth + 1);
        }
        for off in 0..c.scalar_size() {
            h.write_u8(c.u8(off));
        }
    } else if o.is_string() {
        h.write_u8(2);
        h.write(LString::cast_ref(o).as_str().as_bytes());
    } else if o.is_array() {
        h.write_u8(3);
        let a = LArray::<Obj>::cast_ref(o);
        h.write_usize(a.len());
        for x in a.iter() {
            hash_value(x, h, depth + 1);
        }
    } else if o.tag() == Some(250) {
        // A big natural number.
        h.write_u8(4);
        h.write(Nat::cast_ref(o).to_string().as_bytes());
    } else {
        h.write_u8(5);
        h.write_usize(o.addr());
    }
}

/// The region files of `env`, each with the identity it had when this process read it.
fn module_files(env: &LeanEnvironment) -> Vec<(Box<[u8]>, Option<slean_olean::archive::FileId>)> {
    use lean_types::lean::compacted_region::CompactedRegionApi as _;
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    // the identity each region's file had when this process read it (no `stat`: a one-shot
    // process pays nothing for keeping its import)
    let ids = slean_olean::archive::read_identities()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    crate::env::environment::header(env)
        .regions()
        .iter()
        .map(|r| {
            let p: Box<[u8]> = r.file_path().to_string().as_str().as_bytes().into();
            // A part built from a pack's rows (spec 017 FR54) has a region named after the pack,
            // which no region read recorded: the pack's identity now, just after it was read.
            let id = ids
                .get(&p)
                .copied()
                .or_else(|| slean_olean::archive::FileId::of_path(&p));
            (p, id)
        })
        .collect()
}

/// The frozen import of these arguments, unless a module's file changed since (then dropped):
/// with a fresh map of realized constants, the one mutable part an import makes.
pub fn frozen_get(key: u64) -> Option<LeanEnvironment> {
    let mut frozen = FROZEN.lock().unwrap_or_else(|e| e.into_inner());
    let k = frozen.iter().position(|f| f.key == key)?;
    // every region's file is the one the import read (a changed file is another)
    let fresh = frozen[k]
        .files
        .iter()
        .all(|(p, id)| id.is_some() && slean_olean::archive::FileId::of_path(p) == *id);
    if !fresh {
        frozen.remove(k);
        return None;
    }
    Some(fresh_realizations(frozen[k].env.get().clone()))
}

/// The number of modules `env` imports (`SLEAN_LOG=env-loader`'s lines).
fn modules_of(env: &LeanEnvironment) -> usize {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    crate::env::environment::header(env).module_names().len()
}

/// spec 011 FR32 Tier 1: keeps the import `env` this process made (`key`, its arguments'), for the
/// later imports of the process: the same arguments (while no module's file changed) and the imports
/// of more modules after its own ([`in_memory_base`]). Its objects are persistent (`leakEnv`): kept
/// or not, they are never freed.
fn frozen_put(key: u64, env: &LeanEnvironment) {
    {
        let frozen = FROZEN.lock().unwrap_or_else(|e| e.into_inner());
        if frozen.iter().any(|f| f.key == key) {
            return;
        }
    }
    let files = module_files(env);
    let mut frozen = FROZEN.lock().unwrap_or_else(|e| e.into_inner());
    frozen.retain(|f| f.key != key);
    if frozen.len() >= FROZEN_MAX {
        frozen.remove(0);
    }
    frozen.push(Frozen {
        key,
        env: lean_obj::Shared::new(env.clone()),
        files,
    });
}

/// spec 011 FR32 Tier 1: the environment of an import this process made whose modules are the first
/// of the import `s`, in its order, read from the same regions (an unchanged file is read once per
/// process, slean-olean-abi's shared regions): the one with the most modules, and their number.
fn in_memory_base(
    s: &lean_types::lean::environment::ImportState,
) -> Option<(LeanEnvironment, usize)> {
    use lean_types::lean::compacted_region::CompactedRegionApi as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, ImportStateApi as _};
    let names = s.module_names();
    let frozen = FROZEN.lock().unwrap_or_else(|e| e.into_inner());
    let mut best: Option<(LeanEnvironment, usize)> = None;
    for f in frozen.iter() {
        let b = f.env.get();
        let header = crate::env::environment::header(b);
        let bnames = header.module_names();
        let nb = bnames.len();
        if nb == 0 || nb > names.len() || best.as_ref().is_some_and(|(_, n)| *n >= nb) {
            continue;
        }
        if !bnames
            .iter()
            .zip(names.iter())
            .all(|(a, n)| lean_types::externs::init::prelude::name_beq(a, n))
        {
            continue;
        }
        let (_, regions) = image_key_of(s, nb);
        let bregions = header.regions();
        let same = regions.len() == bregions.len()
            && regions
                .iter()
                .zip(bregions.iter())
                .all(|(x, y)| x.root().as_obj().ptr_eq(y.root().as_obj()));
        if same {
            best = Some((b.clone(), nb));
        }
    }
    best
}

/// `env` as a new import leaves it: its import realization context with a new, empty map of
/// realized constants (`finalizeImport` makes one per import; Lean/Environment.lean).
pub fn fresh_realizations(env: LeanEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::{
        LeanEnvironmentApi as _, RealizationContext, RealizationContextApi as _,
    };
    let Some(ctx) = env.import_realization_ctx_q().get().cloned() else {
        return env;
    };
    let map = lean_types::externs::init::system::st::prim_mk_ref::<Obj, _>(
        <lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj> as slean_rt::containers::TreeMapExt<
            Name,
            Obj,
        >>::empty(),
    );
    let ctx = RealizationContext::mk(ctx.env().clone(), ctx.opts().clone(), map.into_obj());
    env.with_import_realization_ctx_q(LOption::some(ctx))
}

/// spec 042 FR2: in the worker zygote, the import [`set_preload_hook`]'s `args` describe, made as
/// the worker made it, the environment frozen (spec 010 FR26), and kept (the oldest of more than three dropped) for the workers forked afterwards,
/// which take it instead of importing. `false` when it was kept already.
pub fn preload_import(args: Obj) -> Result<bool, IoError> {
    let c = args.ctor().expect("preload_import's arguments");
    let imports = LArray::<Import>::from_obj(c.field(0).clone());
    let opts = Options::from_obj(c.field(1).clone());
    let trust_level = c.field(2).unbox().unwrap_or(0) as u32;
    let plugins = LArray::<Plugin>::from_obj(c.field(3).clone());
    let leak_env = c.field(4).unbox() == Some(1);
    let level = c.field(5).unbox().unwrap_or(2) as u8;
    let arts = c.field(6).clone();
    let key = import_key(
        &imports,
        &opts,
        trust_level,
        &plugins,
        leak_env,
        level,
        &arts,
        &crate::data::util::path::search_path_dirs(),
    );
    if frozen_get(key).is_some() {
        return Ok(false);
    }
    // spec 011 FR32: the zygote keeps one line of imports, each holding the modules of every one
    // before it: an import whose modules lack one whose initializers ran here is not made (the
    // workers forked afterwards would see what those initializers did; a worker importing it runs
    // fresh), so that the workers whose imports cover the zygote's still share its imports.
    let closure = import_closure(&imports, level, &arts)?;
    if crate::compiler_ir::compiler::init_attr::foreign_inits(&|m| closure.contains(m)).is_some() {
        return Ok(false);
    }
    let env = import_modules_with_image(
        imports,
        opts,
        trust_level,
        plugins,
        leak_env,
        level,
        arts,
        false,
    )?;
    // Its lazily imported states stay lazy: each worker computes the ones it reads (computing all
    // of Mathlib's here would hold gigabytes no worker reads). Kept by the import (Tier 1).
    env.as_obj().freeze_persistent();
    Ok(true)
}

/// The modules an import of `imports` at `level` (with the artifacts `arts`) holds, by their names
/// (`A.B`): `importModulesCore`'s walk of their files, without the import's initializers.
fn import_closure(
    imports: &LArray<Import>,
    level: u8,
    arts: &Obj,
) -> Result<std::collections::HashSet<String>, IoError> {
    use lean_types::lean::environment::ImportStateApi as _;
    let st = lean_types::externs::init::system::st::prim_mk_ref::<Obj, _>(
        lean_types::lean::environment::ImportState::mk(
            slean_rt::containers::HashMapExt::empty(),
            LArray::new(),
        ),
    );
    crate::env::module_data::import_modules_core(
        imports,
        lean_types::lean::environment::OLeanLevel::from_repr(level),
        arts.clone(),
        level < 2,
        false,
        &st,
    )?;
    let s = lean_types::externs::init::system::st::r_ref_get_(&st);
    let names = s
        .module_names()
        .iter()
        .map(|n| {
            slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), false)
                .as_str()
                .to_string()
        })
        .collect();
    // The files' regions stay mapped for the import that follows, as the loader keeps its walk's.
    std::mem::forget(s);
    std::mem::forget(st);
    Ok(names)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_1", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_1 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_1" = {
        let x_1 = 33u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_2", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_2 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_2" = {
        let x_1 = 42u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_3", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_3 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_3" = {
        let x_1 = 63u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_4", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_4 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_4" = {
        let x_1 = 124u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_5", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_5 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_5" = {
        let x_1 = 34u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_6", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_6 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_6" = {
        let x_1 = 62u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_7", module = "Lean.Elab.Import")] pub c_l_private_lean_elab_import_0_lean_elab_osforbiddenchars_closed_0_boxed_const_7 "_private.Lean.Elab.Import.0.Lean.Elab.osForbiddenChars._closed_0._boxed_const_7" = {
        let x_1 = 60u32;
        boxed(x_1 as usize)
    } }
}
