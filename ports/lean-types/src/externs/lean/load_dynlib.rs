lean_obj::import! {
    /// `Lean.Dynlib.get?`
    #[slot]
    pub fn get_q(dynlib0: &lean_obj::Obj, sym1: &lean_obj::LString) -> lean_types::Option<lean_obj::Obj> = "lean_dynlib_get";
    /// `Lean.Dynlib.Symbol.runAsInit`
    #[slot]
    pub fn run_as_init(dynlib0: &lean_obj::Obj, sym1: &lean_obj::Obj) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_dynlib_symbol_run_as_init";
    /// `Lean.Dynlib.load`
    #[slot]
    pub fn load(path0: &lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_dynlib_load";
}
