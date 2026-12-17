//! The constants of `Lake/Build/Trace.lean`: its instances (`Coe`, `MixTrace`, `NilTrace`,
//! `Hashable`, `ToJson`/`FromJson`, `ToString`, `BEq`/`Ord`/`Repr`/`Min`/`Max` of `MTime`, the
//! `CheckExists`/`ComputeHash`/`GetMTime` instances of file paths), built in Rust (spec 002
//! FR16) instead of copied from the compiled module. An instance of a one-method class is its
//! method: a closure of the method's function (its `pap` with no argument, the closure compiled
//! Lean builds); an instance of a `Prop`-valued class (`LT`, `LE`) is erased.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Obj, Value};

use crate::build::trace;

lean_obj::import! {
    /// `BuildTrace.mix`.
    pap fn build_trace_mix_pap() -> Closure = "l_Lake_BuildTrace_mix" / 2;
    /// `Hash.fromJson?`.
    pap fn hash_from_json_pap() -> Closure = "l_Lake_Hash_fromJson_x3f" / 1;
    /// `Hash.mix`.
    pap fn hash_mix_pap() -> Closure = "l_Lake_Hash_mix___boxed" / 2;
    /// `Hash.toJson`.
    pap fn hash_to_json_pap() -> Closure = "l_Lake_Hash_toJson___boxed" / 1;
    /// `Hash.toString`.
    pap fn hash_to_string_pap() -> Closure = "l_Lake_Hash_toString___boxed" / 1;
    /// `SystemTime`'s `BEq` (`instBEqSystemTime.beq`).
    pap fn system_time_beq_pap() -> Closure = "l_IO_FS_instBEqSystemTime_beq___boxed" / 2;
    /// `SystemTime`'s `Ord` (`instOrdSystemTime.ord`).
    pap fn system_time_ord_pap() -> Closure = "l_IO_FS_instOrdSystemTime_ord___boxed" / 2;
    /// `compare` on `SystemTime` (`Ordering`: lt 0, eq 1, gt 2).
    fn system_time_ord(a: &Obj, b: &Obj) -> u8 = "l_IO_FS_instOrdSystemTime_ord";
    /// `SystemTime`'s `Repr` (the precedence is unused).
    fn system_time_repr(t: &Obj) -> Obj = "l_IO_FS_instReprSystemTime_repr___redArg";
    /// `FilePath.pathExists` (`BaseIO`).
    pap fn path_exists_pap() -> Closure = "l_System_FilePath_pathExists___boxed" / 2;
    /// `computeBinFileHash` (`IO`).
    pap fn compute_bin_file_hash_pap() -> Closure = "l_Lake_computeBinFileHash___boxed" / 2;
    /// `computeTextFileHash` (`IO`).
    pap fn compute_text_file_hash_pap() -> Closure = "l_Lake_computeTextFileHash___boxed" / 2;
    /// `getFileMTime` (`IO`).
    pap fn get_file_mtime_pap() -> Closure = "l_Lake_getFileMTime___boxed" / 2;
    /// `BuildTrace`'s derived `Repr`.
    pap fn build_trace_repr_pap() -> Closure = "l_Lake_instReprBuildTrace_repr___boxed" / 2;
    /// `Hash`'s derived `Repr`.
    pap fn hash_repr_pap() -> Closure = "l_Lake_instReprHash_repr___boxed" / 2;
}

/// `Lake.BuildTrace.instCoeHash`: `⟨ofHash⟩` (caption `<hash>`).
#[lean_obj::lean_export("Lake.BuildTrace.instCoeHash", module = "Lake.Build.Trace")]
pub fn build_trace_inst_coe_hash() -> Obj {
    coe_hash_lam_0_pap().into_obj()
}

/// `Lake.BuildTrace.instCoeMTime`: `⟨ofMTime⟩` (caption `<mtime>`, no inputs, `Hash.nil`).
#[lean_obj::lean_export("Lake.BuildTrace.instCoeMTime", module = "Lake.Build.Trace")]
pub fn build_trace_inst_coe_mtime() -> Obj {
    coe_mtime_lam_0_pap().into_obj()
}

/// `Lake.BuildTrace.instMixTrace`: `⟨mix⟩`.
#[lean_obj::lean_export("Lake.BuildTrace.instMixTrace", module = "Lake.Build.Trace")]
pub fn build_trace_inst_mix_trace() -> Obj {
    build_trace_mix_pap().into_obj()
}

/// `Lake.BuildTrace.instNilTrace`: `⟨nil⟩` (caption `<nil>`).
#[lean_obj::lean_export("Lake.BuildTrace.instNilTrace", module = "Lake.Build.Trace")]
pub fn build_trace_inst_nil_trace() -> Obj {
    trace::build_trace_nil(LString::new("<nil>"))
}

/// `Lake.Hash.instFromJson`: `⟨Hash.fromJson?⟩`.
#[lean_obj::lean_export("Lake.Hash.instFromJson", module = "Lake.Build.Trace")]
pub fn hash_inst_from_json() -> Obj {
    hash_from_json_pap().into_obj()
}

/// `Lake.Hash.instHashable`: `⟨Hash.val⟩`, the hash itself.
#[lean_obj::lean_export("Lake.Hash.instHashable", module = "Lake.Build.Trace")]
pub fn hash_inst_hashable() -> Obj {
    hashable_lam_0_pap().into_obj()
}

/// `Lake.Hash.instMixTrace`: `⟨mix⟩`.
#[lean_obj::lean_export("Lake.Hash.instMixTrace", module = "Lake.Build.Trace")]
pub fn hash_inst_mix_trace() -> Obj {
    hash_mix_pap().into_obj()
}

/// `Lake.Hash.instToJson`: `⟨Hash.toJson⟩`.
#[lean_obj::lean_export("Lake.Hash.instToJson", module = "Lake.Build.Trace")]
pub fn hash_inst_to_json() -> Obj {
    hash_to_json_pap().into_obj()
}

/// `Lake.Hash.instToString`: `⟨Hash.toString⟩`.
#[lean_obj::lean_export("Lake.Hash.instToString", module = "Lake.Build.Trace")]
pub fn hash_inst_to_string() -> Obj {
    hash_to_string_pap().into_obj()
}

/// `Lake.MTime.instBEq`: `SystemTime`'s.
#[lean_obj::lean_export("Lake.MTime.instBEq", module = "Lake.Build.Trace")]
pub fn mtime_inst_beq() -> Obj {
    system_time_beq_pap().into_obj()
}

/// `Lake.MTime.instOrd`: `SystemTime`'s.
#[lean_obj::lean_export("Lake.MTime.instOrd", module = "Lake.Build.Trace")]
pub fn mtime_inst_ord() -> Obj {
    system_time_ord_pap().into_obj()
}

/// `Lake.MTime.instRepr`: `SystemTime`'s.
#[lean_obj::lean_export("Lake.MTime.instRepr", module = "Lake.Build.Trace")]
pub fn mtime_inst_repr() -> Obj {
    mtime_repr_aux_1_pap().into_obj()
}

/// `Lake.MTime.instLT` / `instLE` (`ltOfOrd` / `leOfOrd`): erased.
#[lean_obj::lean_export("Lake.MTime.instLT", module = "Lake.Build.Trace")]
pub fn mtime_inst_lt() -> Obj {
    Obj::boxed(0)
}

/// `Lake.MTime.instMin` (`minOfLe`): the second when the first is greater, else the first.
#[lean_obj::lean_export("Lake.MTime.instMin", module = "Lake.Build.Trace")]
pub fn mtime_inst_min() -> Obj {
    mtime_min_lam_0_pap().into_obj()
}

static MTIME_MAX: LeanLazy<Obj> = LeanLazy::new(|| mtime_max_lam_0_pap().into_obj());

/// `Lake.MTime.instMax` (`maxOfLe`): the first when it is greater, else the second; also
/// `MTime.instMixTrace` (`⟨max⟩`), the same closure.
#[lean_obj::lean_export("Lake.MTime.instMax", module = "Lake.Build.Trace")]
pub fn mtime_inst_max() -> Obj {
    MTIME_MAX.get().clone()
}

/// `Lake.instCheckExistsFilePath`: `⟨FilePath.pathExists⟩`.
#[lean_obj::lean_export("Lake.instCheckExistsFilePath", module = "Lake.Build.Trace")]
pub fn inst_check_exists_file_path() -> Obj {
    path_exists_pap().into_obj()
}

static TEXT_FILE_PATH: LeanLazy<Obj> = LeanLazy::new(|| text_file_path_lam_0_pap().into_obj());

/// `Lake.instCoeTextFilePathFilePath` (`(·.path)`) and `instToStringTextFilePath`
/// (`(·.path.toString)`): the path itself, one closure.
#[lean_obj::lean_export("Lake.instCoeTextFilePathFilePath", module = "Lake.Build.Trace")]
pub fn text_file_path_path() -> Obj {
    TEXT_FILE_PATH.get().clone()
}

/// `Lake.instComputeHashFilePathIO`: `⟨computeBinFileHash⟩`.
#[lean_obj::lean_export("Lake.instComputeHashFilePathIO", module = "Lake.Build.Trace")]
pub fn inst_compute_hash_file_path_io() -> Obj {
    compute_bin_file_hash_pap().into_obj()
}

/// `Lake.instComputeHashTextFilePathIO`: `⟨computeTextFileHash⟩`.
#[lean_obj::lean_export("Lake.instComputeHashTextFilePathIO", module = "Lake.Build.Trace")]
pub fn inst_compute_hash_text_file_path_io() -> Obj {
    compute_text_file_hash_pap().into_obj()
}

/// `Lake.instGetMTimeFilePath` (`⟨getFileMTime⟩`) and `instGetMTimeTextFilePath`
/// (`(getFileMTime ·.path)`).
#[lean_obj::lean_export("Lake.instGetMTimeFilePath", module = "Lake.Build.Trace")]
pub fn inst_get_mtime_file_path() -> Obj {
    get_file_mtime_pap().into_obj()
}

/// `Lake.instReprBuildTrace`.
pub fn inst_repr_build_trace() -> Obj {
    build_trace_repr_pap().into_obj()
}

/// `Lake.instReprHash`.
pub fn inst_repr_hash() -> Obj {
    hash_repr_pap().into_obj()
}

// One function per constant: each `global` port names its own function.

/// `Lake.MTime.instLE`: erased.
#[lean_obj::lean_export("Lake.MTime.instLE", module = "Lake.Build.Trace")]
pub fn mtime_inst_le() -> Obj {
    Obj::boxed(0)
}

/// `Lake.MTime.instMixTrace`: `⟨max⟩`, `MTime.instMax`'s closure.
#[lean_obj::lean_export("Lake.MTime.instMixTrace", module = "Lake.Build.Trace")]
pub fn mtime_inst_mix_trace() -> Obj {
    MTIME_MAX.get().clone()
}

static MTIME_ZERO: LeanLazy<Obj> = LeanLazy::new(trace::mtime_zero);

/// `Lake.MTime.instNilTrace`: `⟨0⟩`, `MTime.instOfNat`'s zero.
#[lean_obj::lean_export("Lake.MTime.instNilTrace", module = "Lake.Build.Trace")]
pub fn mtime_inst_nil_trace() -> Obj {
    MTIME_ZERO.get().clone()
}

/// `Lake.MTime.instOfNat`: `⟨⟨0, 0⟩⟩`.
#[lean_obj::lean_export("Lake.MTime.instOfNat", module = "Lake.Build.Trace")]
pub fn mtime_inst_of_nat() -> Obj {
    MTIME_ZERO.get().clone()
}

/// `Lake.instToStringTextFilePath`: `(·.path.toString)`, `instCoeTextFilePathFilePath`'s closure.
#[lean_obj::lean_export("Lake.instToStringTextFilePath", module = "Lake.Build.Trace")]
pub fn inst_to_string_text_file_path() -> Obj {
    TEXT_FILE_PATH.get().clone()
}

/// `Lake.instGetMTimeTextFilePath`: `(getFileMTime ·.path)`.
#[lean_obj::lean_export("Lake.instGetMTimeTextFilePath", module = "Lake.Build.Trace")]
pub fn inst_get_mtime_text_file_path() -> Obj {
    get_file_mtime_pap().into_obj()
}

// ----- The instances' lambdas, ported and exported: each instance above that closes over a
// compiled lambda is the `pap` of the lambda's symbol (spec 002 FR16: a
// `Closure::from_fn` cannot be compacted).

/// `Lake.BuildTrace.instCoeHash._lam_0`: `ofHash` with the caption `<hash>`.
#[lean_obj::lean_export("Lake.BuildTrace.instCoeHash._lam_0", boxed)]
pub fn coe_hash_lam_0(hash: u64) -> Obj {
    trace::of_hash(hash, LString::new("<hash>"))
}

/// `Lake.BuildTrace.instCoeMTime._lam_0`: `ofMTime` with the caption `<mtime>`.
#[lean_obj::lean_export("Lake.BuildTrace.instCoeMTime._lam_0")]
pub fn coe_mtime_lam_0(mtime: Obj) -> Obj {
    trace::trace(
        LString::new("<mtime>"),
        LArray::<Obj>::new().into_obj(),
        trace::NIL,
        mtime,
    )
}

/// `Lake.Hash.instHashable._lam_0`: `Hash.val`.
#[lean_obj::lean_export("Lake.Hash.instHashable._lam_0", boxed)]
pub fn hashable_lam_0(hash: u64) -> u64 {
    hash
}

/// `Lake.MTime.instRepr._aux_1`: `SystemTime`'s `Repr` (the precedence is unused).
#[lean_obj::lean_export("Lake.MTime.instRepr._aux_1", boxed, red_arg(x0 borrowed), red_arg_boxed, types(x0 = "&lean_types::init::system::io::SystemTime"))]
pub fn mtime_repr_aux_1(
    t: &impl Value,
    _prec: &lean_obj::Nat,
) -> lean_types::init::data::format::basic::Format {
    Value::from_obj(system_time_repr(t.as_obj()))
}

/// `Lake.MTime.instMin._lam_0` (`minOfLe`).
#[lean_obj::lean_export(
    "Lake.MTime.instMin._lam_0",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn mtime_min_lam_0(x: &impl Value, y: &impl Value) -> Obj {
    let (x, y) = (x.as_obj(), y.as_obj());
    if system_time_ord(x, y) == 2 {
        y.clone()
    } else {
        x.clone()
    }
}

/// `Lake.MTime.instMax._lam_0` (`maxOfLe`).
#[lean_obj::lean_export(
    "Lake.MTime.instMax._lam_0",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn mtime_max_lam_0(x: &impl Value, y: &impl Value) -> Obj {
    let (x, y) = (x.as_obj(), y.as_obj());
    if system_time_ord(x, y) == 2 {
        x.clone()
    } else {
        y.clone()
    }
}

/// `Lake.instCoeTextFilePathFilePath._lam_0`: `(·.path)`, the path itself.
#[lean_obj::lean_export(
    "Lake.instCoeTextFilePathFilePath._lam_0",
    boxed,
    types(x0 = "&lean_obj::Obj")
)]
pub fn text_file_path_lam_0(p: &impl Value) -> Obj {
    p.as_obj().clone()
}

lean_obj::import! {
    pap fn coe_hash_lam_0_pap() -> Closure = "l_Lake_BuildTrace_instCoeHash___lam__0___boxed" / 1;
    pap fn coe_mtime_lam_0_pap() -> Closure = "l_Lake_BuildTrace_instCoeMTime___lam__0" / 1;
    pap fn hashable_lam_0_pap() -> Closure = "l_Lake_Hash_instHashable___lam__0___boxed" / 1;
    pap fn mtime_repr_aux_1_pap() -> Closure = "l_Lake_MTime_instRepr___aux__1___boxed" / 2;
    pap fn mtime_min_lam_0_pap() -> Closure = "l_Lake_MTime_instMin___lam__0___boxed" / 2;
    pap fn mtime_max_lam_0_pap() -> Closure = "l_Lake_MTime_instMax___lam__0___boxed" / 2;
    pap fn text_file_path_lam_0_pap() -> Closure = "l_Lake_instCoeTextFilePathFilePath___lam__0___boxed" / 1;
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    /// `Lake.Hash.instNilTrace`
    #[lean_obj::lean_export("Lake.Hash.instNilTrace", module = "Lake.Build.Trace")]
    pub fn c_l_lake_hash_instniltrace() -> u64 {
        1723u64
    }
    /// `Lake.Hash.nil`
    #[lean_obj::lean_export("Lake.Hash.nil", module = "Lake.Build.Trace")]
    pub fn c_l_lake_hash_nil() -> u64 {
        1723u64
    }
}
