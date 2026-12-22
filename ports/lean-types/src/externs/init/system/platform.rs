lean_obj::import! {
    /// `System.Platform.Internal.getHardwareConcurrency`
    pub fn get_hardware_concurrency(a0: lean_obj::Obj) -> u32 = "lean_internal_get_hardware_concurrency";
    /// `System.Platform.getIsWindows`
    pub fn get_is_windows(a0: lean_obj::Obj) -> bool = "lean_system_platform_windows";
    /// `System.Platform.getIsEmscripten`
    pub fn get_is_emscripten(a0: lean_obj::Obj) -> bool = "lean_system_platform_emscripten";
    /// `System.Platform.getIsLinux`
    pub fn get_is_linux(a0: lean_obj::Obj) -> bool = "lean_system_platform_linux";
    /// `System.Platform.getIsOSX`
    pub fn get_is_osx(a0: lean_obj::Obj) -> bool = "lean_system_platform_osx";
}
