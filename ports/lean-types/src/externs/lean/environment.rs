lean_obj::import! {
    /// `Lean.Kernel.Environment.addDeclCore`
    #[slot]
    pub fn environment_add_decl_core_(env0: lean_types::lean::environment::KernelEnvironment, max_heartbeats1: usize, max_rec_depth2: usize, decl3: &lean_types::lean::declaration::Declaration, cancel_tk_q4: &lean_types::Option<lean_types::init::system::cancel_token::CancelToken>) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, lean_types::lean::environment::KernelEnvironment> = "lean_add_decl";
    /// `Lean.Environment.toKernelEnv`
    #[slot]
    pub fn to_kernel_env(env0: &lean_types::lean::environment::LeanEnvironment) -> lean_types::lean::environment::KernelEnvironment = "lean_elab_environment_to_kernel_env";
    /// `Lean.Kernel.Environment.find?`
    #[slot]
    pub fn environment_find_q(env0: &lean_types::lean::environment::KernelEnvironment, n1: &lean_types::init::prelude::Name) -> lean_types::Option<lean_types::lean::declaration::ConstantInfo> = "lean_environment_find";
    /// `Lean.Kernel.check`
    #[slot]
    pub fn check(env0: lean_types::lean::environment::LeanEnvironment, lctx1: lean_types::lean::local_context::LocalContext, a2: lean_types::lean::expr::Expr) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, lean_types::lean::expr::Expr> = "lean_kernel_check";
    /// `_private.Lean.Environment.0.Lean.Environment.addDeclWithoutChecking`
    #[slot]
    pub fn environment_add_decl_without_checking(env0: lean_types::lean::environment::LeanEnvironment, decl1: &lean_types::lean::declaration::Declaration) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, lean_types::lean::environment::LeanEnvironment> = "lean_elab_add_decl_without_checking";
    /// `_private.Lean.Environment.0.Lean.Environment.evalCheckMeta`
    #[slot]
    pub fn eval_check_meta(env0: &lean_types::lean::environment::LeanEnvironment, const_name1: &lean_types::init::prelude::Name) -> lean_types::init::prelude::Except<lean_obj::LString, lean_obj::Obj> = "lean_eval_check_meta";
    /// `_private.Lean.Environment.0.Lean.exportIREntries`
    #[slot]
    pub fn export_ir_entries(env0: lean_types::lean::environment::LeanEnvironment) -> lean_obj::LArray<lean_types::Prod<lean_types::init::prelude::Name, lean_obj::LArray<lean_obj::Obj>>> = "lean_ir_export_entries";
    /// `_private.Lean.Environment.0.Lean.runInitAttrs`
    #[slot]
    pub fn run_init_attrs(env0: lean_types::lean::environment::LeanEnvironment, opts1: lean_types::lean::data::options::Options) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_run_init_attrs";
    /// `_private.Lean.Environment.0.Lean.Environment.evalConstCore`
    #[slot]
    pub fn eval_const_core<T0: lean_obj::Value>(env1: &lean_types::lean::environment::LeanEnvironment, opts2: &lean_types::lean::data::options::Options, const_name3: &lean_types::init::prelude::Name) -> lean_types::init::prelude::Except<lean_obj::LString, T0> = "lean_eval_const";
    /// `_private.Lean.Environment.0.Lean.Environment.addDeclCheck`
    #[slot]
    pub fn add_decl_check(env0: lean_types::lean::environment::LeanEnvironment, max_heartbeats1: usize, max_rec_depth2: usize, decl3: &lean_types::lean::declaration::Declaration, cancel_tk_q4: &lean_types::Option<lean_types::init::system::cancel_token::CancelToken>) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, lean_types::lean::environment::LeanEnvironment> = "lean_elab_add_decl";
    /// `Lean.Kernel.Environment.addDeclWithoutChecking`
    #[slot]
    pub fn environment_add_decl_without_checking_(env0: lean_types::lean::environment::KernelEnvironment, decl1: &lean_types::lean::declaration::Declaration) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, lean_types::lean::environment::KernelEnvironment> = "lean_add_decl_without_checking";
    /// `_private.Lean.Environment.0.Lean.getIRExtraConstNames`
    #[slot]
    pub fn get_ir_extra_const_names(env0: lean_types::lean::environment::LeanEnvironment, level1: u8, include_decls2: bool) -> lean_obj::LArray<lean_types::init::prelude::Name> = "lean_get_ir_extra_const_names";
}
