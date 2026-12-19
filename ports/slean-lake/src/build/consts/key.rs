//! The constants of `Lake/Build/Key.lean` (spec 002 FR16): `BuildKey`'s and `PartialBuildKey`'s
//! `ToString`, `Inhabited`, `Repr`, `Hashable` and `Coe` instances.

use lean_obj::closure::Closure;
use lean_obj::{LeanLazy, Obj, Value};

lean_obj::import! {
    /// `BuildKey.toString`.
    pap fn build_key_to_string_pap() -> Closure = "l_Lake_BuildKey_toString" / 1;
    /// `PartialBuildKey.mk`.
    pap fn partial_build_key_mk_pap() -> Closure = "l_Lake_PartialBuildKey_mk___boxed" / 1;
    /// `PartialBuildKey.toString`.
    pap fn partial_build_key_to_string_pap() -> Closure = "l_Lake_PartialBuildKey_toString" / 1;
    /// `BuildKey`'s derived `Hashable`.
    pap fn build_key_hash_pap() -> Closure = "l_Lake_instHashableBuildKey_hash___boxed" / 1;
    /// `BuildKey`'s derived `Repr`.
    pap fn build_key_repr_pap() -> Closure = "l_Lake_instReprBuildKey_repr___boxed" / 2;
}

/// `Lake.BuildKey.instToString`: `⟨BuildKey.toString⟩`.
#[lean_obj::lean_export("Lake.BuildKey.instToString", module = "Lake.Build.Key")]
pub fn build_key_inst_to_string() -> Obj {
    build_key_to_string_pap().into_obj()
}

/// `Lake.PartialBuildKey.instCoeBuildKey`: `⟨PartialBuildKey.mk⟩`.
#[lean_obj::lean_export("Lake.PartialBuildKey.instCoeBuildKey", module = "Lake.Build.Key")]
pub fn partial_build_key_inst_coe_build_key() -> Obj {
    partial_build_key_mk_pap().into_obj()
}

/// `Lake.PartialBuildKey.instInhabited`: `⟨mk <| .package .anonymous⟩`.
#[lean_obj::lean_export("Lake.PartialBuildKey.instInhabited", module = "Lake.Build.Key")]
pub fn partial_build_key_inst_inhabited() -> Obj {
    Obj::new_ctor(1, [Obj::boxed(0)], 0).finish()
}

/// `Lake.PartialBuildKey.instRepr`: `BuildKey`'s `Repr`.
#[lean_obj::lean_export("Lake.PartialBuildKey.instRepr", module = "Lake.Build.Key")]
pub fn partial_build_key_inst_repr() -> Obj {
    build_key_repr_pap().into_obj()
}

/// `Lake.PartialBuildKey.instToString`: `⟨PartialBuildKey.toString⟩`.
#[lean_obj::lean_export("Lake.PartialBuildKey.instToString", module = "Lake.Build.Key")]
pub fn partial_build_key_inst_to_string() -> Obj {
    partial_build_key_to_string_pap().into_obj()
}

/// `Lake.instHashableBuildKey`.
pub fn inst_hashable_build_key() -> Obj {
    build_key_hash_pap().into_obj()
}

static BUILD_KEY_DEFAULT: LeanLazy<Obj> =
    LeanLazy::new(|| Obj::new_ctor(0, [Obj::boxed(0)], 0).finish());

/// `Lake.instInhabitedBuildKey.default` (derived): `.module .anonymous`.
pub fn inst_inhabited_build_key_default() -> Obj {
    BUILD_KEY_DEFAULT.get().clone()
}

/// `Lake.instInhabitedBuildKey`: `⟨default⟩`, the same key.
pub fn inst_inhabited_build_key() -> Obj {
    BUILD_KEY_DEFAULT.get().clone()
}

/// `Lake.instReprBuildKey`.
pub fn inst_repr_build_key() -> Obj {
    build_key_repr_pap().into_obj()
}
