use lean_obj::Value;

lean_obj::import! {
    /// `IO.Promise.new`
    pub fn new<T0: Value>() -> lean_types::init::system::promise::Promise<T0> = "lean_io_promise_new";
    /// `IO.Promise.result?`
    pub fn result_q<T0: Value>(promise1: &lean_types::init::system::promise::Promise<T0>) -> lean_types::Task<lean_types::Option<T0>> = "lean_io_promise_result_opt";
}

/// `IO.Promise.resolve`, as slean's own code does it: nobody is told (spec 043 FR19), as somebody is where Lean code calls the
/// runtime's.
pub fn resolve<T0: Value>(value: T0, promise: &lean_types::init::system::promise::Promise<T0>) {
    lean_obj::containers::resolve_promise(promise.as_obj(), value.into_obj())
}
