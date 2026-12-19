lean_obj::import! {
    /// `Std.BaseMutex.lock`
    pub fn lock(mutex0: &lean_obj::Obj) -> lean_obj::Obj = "lean_io_basemutex_lock";
    /// `Std.BaseMutex.new`
    pub fn base_mutex_new() -> lean_obj::Obj = "lean_io_basemutex_new";
    /// `Std.BaseMutex.unlock`
    pub fn unlock(mutex0: &lean_obj::Obj) -> lean_obj::Obj = "lean_io_basemutex_unlock";
}
