lean_obj::import! {
    /// `Lean.Kernel.Environment.addDeclCore`
    #[slot]
    pub fn environment_add_decl_core_(env0: lean_types::lean::environment::KernelEnvironment, max_heartbeats1: usize, max_rec_depth2: usize, decl3: &lean_types::lean::declaration::Declaration, cancel_tk_q4: &lean_types::Option<lean_types::init::system::cancel_token::CancelToken>) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, lean_types::lean::environment::KernelEnvironment> = "lean_add_decl";
    /// `Lean.Kernel.check`
    #[slot]
    pub fn check(env0: lean_types::lean::environment::LeanEnvironment, lctx1: lean_types::lean::local_context::LocalContext, a2: lean_types::lean::expr::Expr) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, lean_types::lean::expr::Expr> = "lean_kernel_check";
    /// `_private.Lean.Environment.0.Lean.Environment.addDeclWithoutChecking`
    #[slot]
    pub fn environment_add_decl_without_checking(env0: lean_types::lean::environment::LeanEnvironment, decl1: &lean_types::lean::declaration::Declaration) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, lean_types::lean::environment::LeanEnvironment> = "lean_elab_add_decl_without_checking";
    /// `_private.Lean.Environment.0.Lean.Environment.evalConstCore`
    #[slot]
    pub fn eval_const_core<T0: lean_obj::Value>(env1: &lean_types::lean::environment::LeanEnvironment, opts2: &lean_types::lean::data::options::Options, const_name3: &lean_types::init::prelude::Name) -> lean_types::init::prelude::Except<lean_obj::LString, T0> = "lean_eval_const";
    /// `_private.Lean.Environment.0.Lean.Environment.addDeclCheck`
    #[slot]
    pub fn add_decl_check(env0: lean_types::lean::environment::LeanEnvironment, max_heartbeats1: usize, max_rec_depth2: usize, decl3: &lean_types::lean::declaration::Declaration, cancel_tk_q4: &lean_types::Option<lean_types::init::system::cancel_token::CancelToken>) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, lean_types::lean::environment::LeanEnvironment> = "lean_elab_add_decl";
    /// `Lean.Kernel.Environment.addDeclWithoutChecking`
    #[slot]
    pub fn environment_add_decl_without_checking_(env0: lean_types::lean::environment::KernelEnvironment, decl1: &lean_types::lean::declaration::Declaration) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, lean_types::lean::environment::KernelEnvironment> = "lean_add_decl_without_checking";
}
