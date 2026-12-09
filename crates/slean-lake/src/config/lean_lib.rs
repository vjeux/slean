//! Port of Lake's `Lake.Config.LeanLib` (`src/lake/Lake/Config/LeanLib.lean`): a library's name
//! for linking and whether it is a plugin. The rest (paths, facets, options) is the original's or
//! inlined at its uses. Lake code is not under a heartbeat budget.
//!
//! A `LeanLib` holds its package (field 0), name (1) and `LeanLibConfig` (2: `roots` 2,
//! `libName` 4, and the `libPrefixOnWindows` byte); a `PackageConfig` holds the `bootstrap`
//! (byte 0) and `libPrefixOnWindows` (byte 4) flags after its objects; a `Package` its
//! `origName` (field 3).

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn byte(o: &Obj, off: usize) -> bool {
    o.ctor().expect("a structure").u8(off) != 0
}

/// `Package.id?`: nothing for a bootstrap package, else its original name unescaped.
pub(crate) fn pkg_id(pkg: &Obj) -> LOption<LString> {
    if byte(field(pkg, 6), 0) {
        LOption::none()
    } else {
        let orig = Name::cast_ref(field(pkg, 3)).clone();
        LOption::some(lean_calls::init::data::to_string::name::to_string(
            orig, false,
        ))
    }
}

fn stem(name: &Name, pkg: &Obj) -> LString {
    lean_calls::lean::compiler::name_mangling::mk_module_initialization_stem(
        name.clone(),
        &pkg_id(pkg),
    )
}

fn lib_name_of(lib: &Obj) -> LString {
    let (pkg, cfg) = (field(lib, 0), field(lib, 2));
    let configured = LString::cast_ref(field(cfg, 4));
    let name = if configured.as_str().is_empty() {
        stem(Name::cast_ref(field(lib, 1)), pkg)
    } else {
        configured.clone()
    };
    // `libPrefixOnWindows && System.Platform.isWindows`.
    if cfg!(windows) && (byte(cfg, 0) || byte(field(pkg, 6), 4)) {
        LString::new(&format!("lib{}", name.as_str()))
    } else {
        name
    }
}

/// `Lake.LeanLib.libName`: the configured name, else the root's initialization stem.
pub fn lib_name(lib: Obj) -> LString {
    lib_name_of(&lib)
}

/// `Lake.LeanLib.isPlugin`: one root whose initialization stem is the library's name.
pub fn is_plugin(lib: Obj) -> bool {
    let lib = &lib;
    let roots = LArray::<Obj>::cast_ref(field(field(lib, 2), 2));
    match roots.iter().collect::<Vec<_>>().as_slice() {
        [root] => {
            lib_name_of(lib).as_bytes() == stem(Name::cast_ref(root), field(lib, 0)).as_bytes()
        }
        _ => false,
    }
}
