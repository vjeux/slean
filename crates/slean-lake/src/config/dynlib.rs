//! Port of Lake's `Lake.Config.Dynlib` (`src/lake/Lake/Config/Dynlib.lean`): a dynamic library's
//! directory. The instances are the original's. Lake code is not under a heartbeat budget.
//!
//! A `Dynlib` holds its `path`, `name`, `deps` and `runtimeOnlyDeps`, then the byte `plugin`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::system::file_path::{FilePath, FilePathApi};

/// `Lake.Dynlib.dir? self`: the parent of the library's path (`FilePath.parent`).
#[lean_obj::lean_export("Lake.Dynlib.dir?")]
pub fn dir_q(lib: Obj) -> LOption<FilePath> {
    let path = FilePath::cast_ref(lib.ctor().expect("a Dynlib").field(0));
    LOption::from_option(
        crate::config::module::parent(path.to_string().as_str())
            .map(|d| FilePath::mk(LString::new(&d))),
    )
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn path_string_pap() -> lean_obj::closure::Closure = "l_Lake_Dynlib_instToString___lam__0___boxed" / 1;
    pap fn to_json_pap() -> lean_obj::closure::Closure = "l_Lake_Dynlib_instToJson___lam__0___boxed" / 1;
    pap fn repr_dynlib_pap() -> lean_obj::closure::Closure = "l_Lake_instReprDynlib_repr___boxed" / 2;
}

/// `Lake.Dynlib.instToString`: `⟨(·.path.toString)⟩`; also `Lake.Dynlib.instCoeFilePath`'s
/// `⟨(·.path)⟩` (a path is its string: the same closure).
#[lean_obj::lean_export("Lake.Dynlib.instCoeFilePath", module = "Lake.Config.Dynlib")]
#[lean_obj::lean_export("Lake.Dynlib.instToString", module = "Lake.Config.Dynlib")]
pub fn dynlib_inst_to_string() -> Obj {
    path_string_pap().into_obj()
}

/// `Lake.Dynlib.instToJson`: `⟨(·.path.toString)⟩`.
#[lean_obj::lean_export("Lake.Dynlib.instToJson", module = "Lake.Config.Dynlib")]
pub fn dynlib_inst_to_json() -> Obj {
    to_json_pap().into_obj()
}

/// `Lake.instReprDynlib` (derived).
pub fn inst_repr_dynlib() -> Obj {
    repr_dynlib_pap().into_obj()
}

/// `Lake.instInhabitedDynlib.default` and `Lake.instInhabitedDynlib`: the derived
/// `{ path := "", name := "" }` (no dependencies, not a plugin).
pub fn inst_inhabited_dynlib() -> Obj {
    let empty_array = || lean_obj::LArray::<Obj>::new().into_obj();
    Obj::new_ctor(
        0,
        [
            LString::new("").into_obj(),
            LString::new("").into_obj(),
            empty_array(),
            empty_array(),
        ],
        1,
    )
    .u8(0, 0)
    .finish()
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `Lake.Dynlib.instToJson._lam_0`: `toJson lib.path.toString`.
#[lean_obj::lean_export("Lake.Dynlib.instToJson._lam_0", boxed)]
pub fn dynlib_inst_to_json_lam_0(lib: &Obj) -> Obj {
    Obj::new_ctor(3, [lib.ctor().expect("a Dynlib").field(0).clone()], 0).finish()
}

/// `Lake.Dynlib.instToString._lam_0`: `lib.path.toString` (also `Coe Dynlib FilePath`).
#[lean_obj::lean_export("Lake.Dynlib.instToString._lam_0", boxed)]
pub fn dynlib_inst_to_string_lam_0(lib: &Obj) -> Obj {
    lib.ctor().expect("a Dynlib").field(0).clone()
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "dynlib/derived.rs"]
pub mod derived;
