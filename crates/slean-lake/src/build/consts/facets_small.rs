//! The facet configurations of `Lake/Build/Executable.lean`, `ExternLib.lean` and
//! `InputFile.lean` (spec 002 FR16), and their kinds' initial facet maps. A facet configuration
//! is `[kind, fetchFn, outKind, format]` with the bytes `[buildable, memoize]`
//! (`Lake/Config/FacetConfig.lean`); `mkFacetJobConfig build` makes `fetchFn` the closure of
//! `build` and `format` the closure of `formatQuery` at the output's type. Names and data kinds
//! are the globals their modules define, read once those modules are initialized.

use lean_obj::closure::Closure;
use lean_obj::{LeanLazy, Obj, Value};

lean_obj::global! {
    /// `Lake.LeanExe.keyword`.
    pub static LEAN_EXE_KEYWORD: Obj = "l_Lake_LeanExe_keyword";
    /// `Lake.ExternLib.keyword`.
    pub static EXTERN_LIB_KEYWORD: Obj = "l_Lake_ExternLib_keyword";
    /// `Lake.InputFile.keyword`.
    pub static INPUT_FILE_KEYWORD: Obj = "l_Lake_InputFile_keyword";
    /// `Lake.InputDir.keyword`.
    pub static INPUT_DIR_KEYWORD: Obj = "l_Lake_InputDir_keyword";
    /// `Lake.instDataKindFilePath`.
    pub static DATA_KIND_FILE_PATH: Obj = "l_Lake_instDataKindFilePath";
    /// `Lake.instDataKindDynlib`.
    pub static DATA_KIND_DYNLIB: Obj = "l_Lake_instDataKindDynlib";
    /// `Lake.LeanExe.exeFacet`.
    pub static LEAN_EXE_EXE_FACET: Obj = "l_Lake_LeanExe_exeFacet";
    /// `Lake.LeanExe.defaultFacet`.
    pub static LEAN_EXE_DEFAULT_FACET: Obj = "l_Lake_LeanExe_defaultFacet";
    /// `Lake.ExternLib.staticFacet`.
    pub static EXTERN_LIB_STATIC_FACET: Obj = "l_Lake_ExternLib_staticFacet";
    /// `Lake.ExternLib.sharedFacet`.
    pub static EXTERN_LIB_SHARED_FACET: Obj = "l_Lake_ExternLib_sharedFacet";
    /// `Lake.ExternLib.dynlibFacet`.
    pub static EXTERN_LIB_DYNLIB_FACET: Obj = "l_Lake_ExternLib_dynlibFacet";
    /// `Lake.ExternLib.defaultFacet`.
    pub static EXTERN_LIB_DEFAULT_FACET: Obj = "l_Lake_ExternLib_defaultFacet";
    /// `Lake.InputFile.defaultFacet`.
    pub static INPUT_FILE_DEFAULT_FACET: Obj = "l_Lake_InputFile_defaultFacet";
    /// `Lake.InputDir.defaultFacet`.
    pub static INPUT_DIR_DEFAULT_FACET: Obj = "l_Lake_InputDir_defaultFacet";
}

lean_obj::import! {
    /// `LeanExe.recBuildExe`.
    pap fn rec_build_exe_pap() -> Closure = "l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___boxed" / 8;
    /// `LeanExe.recBuildDefault`.
    pap fn lean_exe_rec_build_default_pap() -> Closure = "l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildDefault___boxed" / 8;
    /// `formatQuery` at `FilePath` (the executable's).
    pap fn format_exe_pap() -> Closure = "l_Lake_formatQuery___at___00Lake_LeanExe_exeFacetConfig_spec__0___boxed" / 2;
    /// `ExternLib.recBuildStatic`.
    pap fn rec_build_static_pap() -> Closure = "l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___boxed" / 8;
    /// `ExternLib.recBuildShared`.
    pap fn rec_build_shared_pap() -> Closure = "l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___boxed" / 8;
    /// `ExternLib.recComputeDynlib`.
    pap fn rec_compute_dynlib_pap() -> Closure = "l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___boxed" / 8;
    /// `ExternLib.recBuildDefault`.
    pap fn extern_lib_rec_build_default_pap() -> Closure = "l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildDefault___boxed" / 8;
    /// `formatQuery` at `FilePath` (the extern library's).
    pap fn format_static_pap() -> Closure = "l_Lake_formatQuery___at___00Lake_ExternLib_staticFacetConfig_spec__0___boxed" / 2;
    /// `formatQuery` at `Dynlib`.
    pap fn format_dynlib_pap() -> Closure = "l_Lake_formatQuery___at___00Lake_ExternLib_dynlibFacetConfig_spec__0___boxed" / 2;
    /// `InputFile.recFetch`.
    pap fn input_file_rec_fetch_pap() -> Closure = "l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch___boxed" / 8;
    /// `InputDir.recFetch`.
    pap fn input_dir_rec_fetch_pap() -> Closure = "l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___boxed" / 8;
    /// `formatQuery` at `FilePath` (the input file's).
    pap fn format_input_file_pap() -> Closure = "l_Lake_formatQuery___at___00Lake_InputFile_defaultFacetConfig_spec__0___boxed" / 2;
    /// `formatQuery` at `Array FilePath`.
    pap fn format_input_dir_pap() -> Closure = "l_Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0___boxed" / 2;
    /// `DNameMap.insert` (the executable's facet map).
    fn insert_exe(k: Obj, v: Obj, t: Obj) -> Obj = "l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanExe_initFacetConfigs_spec__0___redArg";
    /// `DNameMap.insert` (the extern library's facet map).
    fn insert_extern_lib(k: Obj, v: Obj, t: Obj) -> Obj = "l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0___redArg";
    /// `DNameMap.insert` (the input file's and input directory's facet maps).
    fn insert_input(k: Obj, v: Obj, t: Obj) -> Obj = "l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_InputFile_initFacetConfigs_spec__0___redArg";
}

/// A facet configuration.
pub(crate) fn facet_config(
    kind: Obj,
    fetch: Obj,
    out_kind: Obj,
    format: Obj,
    buildable: bool,
    memoize: bool,
) -> Obj {
    Obj::new_ctor(0, [kind, fetch, out_kind, format], 2)
        .u8(0, u8::from(buildable))
        .u8(1, u8::from(memoize))
        .finish()
}

/// The empty `DNameMap` (a leaf).
fn empty_map() -> Obj {
    Obj::boxed(1)
}

fn g(x: &'static lean_obj::ffi::Global<Obj>) -> Obj {
    x.get().clone()
}

static EXE: LeanLazy<Obj> = LeanLazy::new(|| {
    facet_config(
        g(&LEAN_EXE_KEYWORD),
        rec_build_exe_pap().into_obj(),
        g(&DATA_KIND_FILE_PATH),
        format_exe_pap().into_obj(),
        true,
        true,
    )
});
static EXE_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| {
    facet_config(
        g(&LEAN_EXE_KEYWORD),
        lean_exe_rec_build_default_pap().into_obj(),
        g(&DATA_KIND_FILE_PATH),
        format_exe_pap().into_obj(),
        true,
        false,
    )
});

/// `Lake.LeanExe.exeFacetConfig`: `mkFacetJobConfig recBuildExe`.
pub fn lean_exe_exe_facet_config() -> Obj {
    EXE.get().clone()
}

/// `Lake.LeanExe.defaultFacetConfig`: `mkFacetJobConfig recBuildDefault (memoize := false)`.
pub fn lean_exe_default_facet_config() -> Obj {
    EXE_DEFAULT.get().clone()
}

/// `Lake.LeanExe.initFacetConfigs`: the default and `exe` facets.
pub fn lean_exe_init_facet_configs() -> Obj {
    let m = insert_exe(
        g(&LEAN_EXE_DEFAULT_FACET),
        EXE_DEFAULT.get().clone(),
        empty_map(),
    );
    insert_exe(g(&LEAN_EXE_EXE_FACET), EXE.get().clone(), m)
}

static STATIC: LeanLazy<Obj> = LeanLazy::new(|| {
    facet_config(
        g(&EXTERN_LIB_KEYWORD),
        rec_build_static_pap().into_obj(),
        g(&DATA_KIND_FILE_PATH),
        format_static_pap().into_obj(),
        true,
        true,
    )
});
static SHARED: LeanLazy<Obj> = LeanLazy::new(|| {
    facet_config(
        g(&EXTERN_LIB_KEYWORD),
        rec_build_shared_pap().into_obj(),
        g(&DATA_KIND_FILE_PATH),
        format_static_pap().into_obj(),
        true,
        true,
    )
});
static DYNLIB: LeanLazy<Obj> = LeanLazy::new(|| {
    facet_config(
        g(&EXTERN_LIB_KEYWORD),
        rec_compute_dynlib_pap().into_obj(),
        g(&DATA_KIND_DYNLIB),
        format_dynlib_pap().into_obj(),
        true,
        true,
    )
});
static EXTERN_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| {
    facet_config(
        g(&EXTERN_LIB_KEYWORD),
        extern_lib_rec_build_default_pap().into_obj(),
        g(&DATA_KIND_FILE_PATH),
        format_static_pap().into_obj(),
        true,
        false,
    )
});

/// `Lake.ExternLib.staticFacetConfig`: `mkFacetJobConfig recBuildStatic`.
pub fn extern_lib_static_facet_config() -> Obj {
    STATIC.get().clone()
}

/// `Lake.ExternLib.sharedFacetConfig`: `mkFacetJobConfig recBuildShared`.
pub fn extern_lib_shared_facet_config() -> Obj {
    SHARED.get().clone()
}

/// `Lake.ExternLib.dynlibFacetConfig`: `mkFacetJobConfig recComputeDynlib`.
pub fn extern_lib_dynlib_facet_config() -> Obj {
    DYNLIB.get().clone()
}

/// `Lake.ExternLib.defaultFacetConfig`: `mkFacetJobConfig recBuildDefault (memoize := false)`.
pub fn extern_lib_default_facet_config() -> Obj {
    EXTERN_DEFAULT.get().clone()
}

/// `Lake.ExternLib.initFacetConfigs`: the default, `static`, `shared` and `dynlib` facets.
pub fn extern_lib_init_facet_configs() -> Obj {
    let m = insert_extern_lib(
        g(&EXTERN_LIB_DEFAULT_FACET),
        EXTERN_DEFAULT.get().clone(),
        empty_map(),
    );
    let m = insert_extern_lib(g(&EXTERN_LIB_STATIC_FACET), STATIC.get().clone(), m);
    let m = insert_extern_lib(g(&EXTERN_LIB_SHARED_FACET), SHARED.get().clone(), m);
    insert_extern_lib(g(&EXTERN_LIB_DYNLIB_FACET), DYNLIB.get().clone(), m)
}

static INPUT_FILE: LeanLazy<Obj> = LeanLazy::new(|| {
    facet_config(
        g(&INPUT_FILE_KEYWORD),
        input_file_rec_fetch_pap().into_obj(),
        g(&DATA_KIND_FILE_PATH),
        format_input_file_pap().into_obj(),
        true,
        true,
    )
});
static INPUT_DIR: LeanLazy<Obj> = LeanLazy::new(|| {
    facet_config(
        g(&INPUT_DIR_KEYWORD),
        input_dir_rec_fetch_pap().into_obj(),
        Obj::boxed(0),
        format_input_dir_pap().into_obj(),
        true,
        true,
    )
});

/// `Lake.InputFile.defaultFacetConfig`: `mkFacetJobConfig recFetch`.
pub fn input_file_default_facet_config() -> Obj {
    INPUT_FILE.get().clone()
}

/// `Lake.InputFile.initFacetConfigs`: the default facet.
pub fn input_file_init_facet_configs() -> Obj {
    insert_input(
        g(&INPUT_FILE_DEFAULT_FACET),
        INPUT_FILE.get().clone(),
        empty_map(),
    )
}

/// `Lake.InputDir.defaultFacetConfig`: `mkFacetJobConfig recFetch` (an opaque output kind).
pub fn input_dir_default_facet_config() -> Obj {
    INPUT_DIR.get().clone()
}

/// `Lake.InputDir.initFacetConfigs`: the default facet.
pub fn input_dir_init_facet_configs() -> Obj {
    insert_input(
        g(&INPUT_DIR_DEFAULT_FACET),
        INPUT_DIR.get().clone(),
        empty_map(),
    )
}
