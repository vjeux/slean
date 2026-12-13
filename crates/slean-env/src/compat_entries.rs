//! Version-adapter C-ABI entry-point trampolines for `slean-env` (spec 036 FR4).
//!
//! Referenced by `ports-compat.txt` on `<= v4.35` where Lean's C-ABI signatures omit v4.36's
//! `logWrites` / `trackGen` / `genRecorded` / `WriteLog` parameters. All Rust callers inside
//! slean keep calling the uniform functions in `environment`, `env_extension`, `attributes`,
//! and `scoped_env_extension`.

slean_version::if_lt_4_36! {
    use lean_obj::{LString, Obj};
    use lean_types::init::prelude::{Inhabited, Name, NameApi as _};
    use lean_types::init::system::io_error::Error as IoError;
    use lean_types::lean::attributes::{AttributeApplicationTime, TagAttribute};
    use lean_types::lean::declaration::Declaration;
    use lean_types::lean::env_extension::{MapDeclarationExtension, MapDeclarationExtensionApi as _};
    use lean_types::lean::environment::{
        AsyncMode, EnvExtension, EnvExtensionApi as _, KernelEnvironment, LeanEnvironment,
        PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
    use lean_types::{List, Option as LOption, Prod};

    type ParamExt = PersistentEnvExtension<Prod<Name, Obj>, Prod<Name, Obj>, Prod<List<Name>, Obj>>;

    #[inline]
    pub fn register_tag_attribute(
        name: Name,
        descr: LString,
        validate: Obj,
        r#ref: Name,
        application_time: AttributeApplicationTime,
        async_mode: AsyncMode,
    ) -> Result<TagAttribute, IoError> {
        crate::attributes::register_tag_attribute(
            name,
            descr,
            validate,
            r#ref,
            application_time,
            async_mode,
            false,
        )
    }

    #[inline]
    pub fn register_parametric_attribute_ext(
        r#ref: Name,
        preserve_order: bool,
        filter_export: Obj,
    ) -> Result<ParamExt, IoError> {
        crate::attributes::register_parametric_attribute_ext(
            r#ref,
            preserve_order,
            filter_export,
            false,
        )
    }

    #[inline]
    pub fn map_insert(
        ext: MapDeclarationExtension<Obj>,
        environment: LeanEnvironment,
        decl: Name,
        val: Obj,
    ) -> LeanEnvironment {
        crate::env_extension::map_insert(ext, environment, decl, val, false)
    }

    #[inline]
    pub fn univ_out_params_add_v434(
        m: &mut lean_types::monad::CoreM<'_>,
        decl: Obj,
        stx: &Obj,
    ) -> Result<Obj, lean_types::lean::exception::Exception> {
        use lean_obj::Value as _;
        crate::olean_db_startup::univ_out_params_add(
            m,
            Name::anonymous().into_obj(),
            Obj::boxed(0),
            slean_core::rt::names::name(&["univ_out_params"]).into_obj(),
            decl,
            stx,
            0,
        )
    }

    #[inline]
    pub fn map_contains(
        inst: Inhabited<Obj>,
        ext: &MapDeclarationExtension<Obj>,
        environment: LeanEnvironment,
        decl: Name,
    ) -> bool {
        let mode = ext
            .to_persistent_env_extension()
            .to_env_extension()
            .async_mode()
            .clone();
        crate::env_extension::map_contains(inst, ext, environment, decl, &mode)
    }

    #[inline]
    pub fn mk_tag_declaration_extension(
        name: Name,
        async_mode: AsyncMode,
    ) -> Result<Obj, IoError> {
        crate::env_extension::mk_tag_declaration_extension(name, async_mode, false)
            .map(lean_obj::Value::into_obj)
    }

    #[inline]
    pub fn mk_map_declaration_extension(
        name: Name,
        async_mode: AsyncMode,
        export_entries_fn: Obj,
    ) -> Result<MapDeclarationExtension<Obj>, IoError> {
        crate::env_extension::mk_map_declaration_extension(name, async_mode, false, export_entries_fn)
    }

    #[inline]
    pub fn get_state_unsafe(
        inst: &Inhabited<Obj>,
        ext: &EnvExtension<Obj>,
        env: LeanEnvironment,
        async_mode: &AsyncMode,
        async_decl: Name,
    ) -> Obj {
        crate::environment::get_state_unsafe(inst, ext, env, async_mode, async_decl, false)
    }

    #[inline]
    pub fn add_entry(
        ext: PersistentEnvExtension<Obj, Obj, Obj>,
        env: LeanEnvironment,
        b: Obj,
        async_mode: &AsyncMode,
        async_decl: Name,
    ) -> LeanEnvironment {
        crate::environment::add_entry(
            ext,
            env,
            b,
            async_mode,
            async_decl,
            lean_types::compat::write_log_missing(),
        )
    }

    #[inline]
    pub fn persistent_get_state(
        inst: Inhabited<Obj>,
        ext: &PersistentEnvExtension<Obj, Obj, Obj>,
        env: LeanEnvironment,
        async_mode: &AsyncMode,
        async_decl: Name,
    ) -> Obj {
        crate::environment::persistent_get_state(inst, ext, env, async_mode, async_decl, false)
    }

    #[inline]
    pub fn env_ext_modify_state(
        ext: EnvExtension<Obj>,
        env: LeanEnvironment,
        f: Obj,
        async_mode: &AsyncMode,
        async_decl: Name,
    ) -> LeanEnvironment {
        crate::environment::env_ext_modify_state(
            ext,
            env,
            f,
            async_mode,
            async_decl,
            false,
            lean_types::compat::write_log_missing(),
        )
    }

    #[inline]
    pub fn env_ext_set_state(
        ext: EnvExtension<Obj>,
        env: LeanEnvironment,
        s: Obj,
        async_mode: &AsyncMode,
    ) -> LeanEnvironment {
        crate::environment::env_ext_set_state(
            ext,
            env,
            s,
            async_mode,
            lean_types::compat::write_log_missing(),
        )
    }

    #[inline]
    pub fn persistent_modify_state(
        ext: PersistentEnvExtension<Obj, Obj, Obj>,
        env: LeanEnvironment,
        f: Obj,
        async_mode: &AsyncMode,
        async_decl: Name,
    ) -> LeanEnvironment {
        crate::environment::persistent_modify_state(
            ext,
            env,
            f,
            async_mode,
            async_decl,
            false,
            lean_types::compat::write_log_missing(),
        )
    }

    #[inline]
    pub fn persistent_set_state(
        ext: PersistentEnvExtension<Obj, Obj, Obj>,
        env: LeanEnvironment,
        s: Obj,
    ) -> LeanEnvironment {
        crate::environment::persistent_set_state(
            ext,
            env,
            s,
            lean_types::compat::write_log_missing(),
        )
    }

    #[inline]
    pub fn register_env_extension(
        mk_initial: Obj,
        replay_q: LOption<Obj>,
        async_mode: AsyncMode,
    ) -> Result<EnvExtension<Obj>, IoError> {
        crate::environment::register_env_extension(
            mk_initial,
            replay_q,
            async_mode,
            Name::anonymous(),
            false,
            false,
        )
    }

    #[inline]
    pub fn update_base_after_kernel_add(
        env: LeanEnvironment,
        kenv: KernelEnvironment,
        _decl: Declaration,
    ) -> LeanEnvironment {
        crate::environment::update_base_after_kernel_add(env, kenv)
    }

    #[inline]
    pub fn scoped_get_state(
        inst: &Inhabited<Obj>,
        ext: &ScopedEnvExtension<Obj, Obj, Obj>,
        env: LeanEnvironment,
        mode: &AsyncMode,
    ) -> Obj {
        crate::scoped_env_extension::get_state(inst, ext, env, mode, false)
    }
}
