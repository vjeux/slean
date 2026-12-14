//! `Init.System.Platform` (src/Init/System/Platform.lean): the platform flags, computed once at
//! initialization from the runtime's answers (`getIsWindows ()` and the like are `@[extern]`s, the
//! runtime's `cfg!`s).

/// `System.Platform.isWindows` (a constant): `getIsWindows ()`.
pub fn is_windows() -> u8 {
    lean_calls::init::system::platform::get_is_windows(lean_obj::Obj::boxed(0)) as u8
}

/// `System.Platform.isOSX` (a constant): `getIsOSX ()`.
pub fn is_osx() -> u8 {
    lean_calls::init::system::platform::get_is_osx(lean_obj::Obj::boxed(0)) as u8
}

/// `System.Platform.isLinux` (a constant): `getIsLinux ()`.
pub fn is_linux() -> u8 {
    lean_calls::init::system::platform::get_is_linux(lean_obj::Obj::boxed(0)) as u8
}

/// `System.Platform.isEmscripten` (a constant): `getIsEmscripten ()`.
pub fn is_emscripten() -> u8 {
    lean_calls::init::system::platform::get_is_emscripten(lean_obj::Obj::boxed(0)) as u8
}
