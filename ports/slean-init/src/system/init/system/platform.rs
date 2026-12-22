//! `Init.System.Platform` (src/Init/System/Platform.lean): the platform flags, computed once at
//! initialization from the runtime's answers (`getIsWindows ()` and the like are `@[extern]`s, the
//! runtime's `cfg!`s).

/// `System.Platform.isWindows` (a constant): `getIsWindows ()`.
#[lean_obj::lean_export("System.Platform.isWindows", module = "Init.System.Platform")]
pub fn is_windows() -> u8 {
    lean_types::externs::init::system::platform::get_is_windows(lean_obj::Obj::boxed(0)) as u8
}

/// `System.Platform.isOSX` (a constant): `getIsOSX ()`.
#[lean_obj::lean_export("System.Platform.isOSX", module = "Init.System.Platform")]
pub fn is_osx() -> u8 {
    lean_types::externs::init::system::platform::get_is_osx(lean_obj::Obj::boxed(0)) as u8
}

/// `System.Platform.isLinux` (a constant): `getIsLinux ()` (spec 036 FR2: `getIsLinux` was added in
/// v4.34; on v4.33 report the target OS directly).
#[lean_obj::lean_export("System.Platform.isLinux", module = "Init.System.Platform")]
pub fn is_linux() -> u8 {
    lean_types::externs::init::system::platform::get_is_linux(lean_obj::Obj::boxed(0)) as u8
}

/// `System.Platform.isEmscripten` (a constant): `getIsEmscripten ()`.
#[lean_obj::lean_export("System.Platform.isEmscripten", module = "Init.System.Platform")]
pub fn is_emscripten() -> u8 {
    lean_types::externs::init::system::platform::get_is_emscripten(lean_obj::Obj::boxed(0)) as u8
}

/// `System.Platform.target` (a constant): `getTarget ()`, the target triple the runtime was built
/// for. `getTarget`'s C function is a `static inline` of lean.h (`LEAN_PLATFORM_TARGET`), so the
/// constant reads the runtime's copy of that string.
#[lean_obj::lean_export("System.Platform.target", module = "Init.System.Platform")]
pub fn target() -> lean_obj::LString {
    lean_obj::LString::new(slean_rt::lean::LEAN_PLATFORM_TARGET)
}
