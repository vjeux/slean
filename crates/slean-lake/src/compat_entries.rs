//! Multi-version C-ABI compatibility entry trampolines for `slean-lake` (spec 036 FR2, FR4).

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use lean_obj::{LArray, LString, Obj};
    use lean_types::init::system::io_error::Error as IoError;
    use lean_types::init::system::file_path::FilePath;
    use lean_types::init::system::io::SystemTime;
    use lean_types::init::system::st::Ref;
    use lean_types::lean::setup::{ModuleArtifacts, ModuleHeader, ModuleSetup};
    use lean_types::lean_std::data::d_tree_map::basic::DTreeMap;
    use lean_types::prelude::*;
    use lean_types::{List, Option as LOption};

    type Store = Ref<Obj, DTreeMap<Obj, Obj>>;

    #[allow(clippy::too_many_arguments)]
    pub fn compile_lean_module(
        lean_file: FilePath,
        rel_lean_file: FilePath,
        setup: ModuleSetup,
        setup_file: FilePath,
        arts: ModuleArtifacts,
        lean_args: LArray<LString>,
        lean_path: List<FilePath>,
        _root_dir: FilePath,
        lean: FilePath,
        log: Obj,
    ) -> Obj {
        crate::build::actions::compile_lean_module(
            lean_file,
            rel_lean_file,
            setup,
            setup_file,
            arts,
            lean_args,
            lean_path,
            lean,
            log,
        )
    }

    pub fn check_artifacts_exist(m: Obj, is_module: bool) -> bool {
        crate::build::module_misc::check_artifacts_exist(m, is_module, false)
    }

    pub fn check_exists(m: Obj, is_module: bool) -> bool {
        crate::build::module_misc::check_exists(m, is_module, false)
    }

    pub fn get_m_time(m: Obj, is_module: bool) -> Result<SystemTime, IoError> {
        crate::build::module_misc::get_m_time(m, is_module, false)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn module_cache_output_artifacts(
        m: Obj,
        is_module: bool,
        use_local: bool,
        fetch: &Obj,
        pkg: &LOption<Obj>,
        stack: &Obj,
        store: &Store,
        ctx: &Obj,
        state: Obj,
    ) -> Obj {
        crate::build::module_imports::module_cache_output_artifacts(
            m, is_module, use_local, false, fetch, pkg, stack, store, ctx, state,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn module_compute_artifacts(
        m: Obj,
        is_module: bool,
        fetch: &Obj,
        pkg: &LOption<Obj>,
        stack: &Obj,
        store: &Store,
        ctx: &Obj,
        log: Obj,
    ) -> Obj {
        crate::build::module_imports::module_compute_artifacts(
            m, is_module, false, fetch, pkg, stack, store, ctx, log,
        )
    }

    pub fn setup_file(
        load_config: Obj,
        lean_file: FilePath,
        header_q: LOption<ModuleHeader>,
        build_config: Obj,
    ) -> u32 {
        crate::cli::serve::setup_file(load_config, lean_file, header_q, build_config, LOption::none())
    }
}
