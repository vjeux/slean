lean_obj::import! {
    /// `IO.Promise.new`
    pub fn new<T0: lean_obj::Value>() -> lean_types::init::system::promise::Promise<T0> = "lean_io_promise_new";
    /// `IO.Promise.resolve`
    pub fn resolve<T0: lean_obj::Value>(value1: T0, promise2: &lean_types::init::system::promise::Promise<T0>) -> lean_obj::Obj = "lean_io_promise_resolve";
    /// `IO.Promise.result?`
    pub fn result_q<T0: lean_obj::Value>(promise1: &lean_types::init::system::promise::Promise<T0>) -> lean_types::Task<lean_types::Option<T0>> = "lean_io_promise_result_opt";
}
