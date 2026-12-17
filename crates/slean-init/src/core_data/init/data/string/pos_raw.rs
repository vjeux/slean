//! Init/Data/String/PosRaw.lean (Lean 4, Apache 2.0): the exported `String.Pos.Raw` subtraction
//! and minimum (spec 002 FR29).

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{PosRaw, PosRawApi};

/// `String.Pos.Internal.subImpl p q` (`lean_string_pos_sub`): the truncated difference.
#[lean_obj::lean_export("String.Pos.Internal.subImpl", symbol = "lean_string_pos_sub")]
pub fn string_pos_sub_impl(p: PosRaw, q: PosRaw) -> PosRaw {
    PosRaw::mk(p.byte_idx().sub(q.byte_idx()))
}

/// `String.Pos.Raw.Internal.minImpl p q` (`lean_string_pos_min`).
#[lean_obj::lean_export("String.Pos.Raw.Internal.minImpl", symbol = "lean_string_pos_min")]
pub fn string_pos_min_impl(p: PosRaw, q: PosRaw) -> PosRaw {
    if p.byte_idx() <= q.byte_idx() { p } else { q }
}

// ---- The compiled lambdas of the `String.Pos.Raw` arithmetic instances
// (Init/Data/String/PosRaw.lean), untyped as compiled lambdas are: a raw position is its byte
// index (a `Nat`). ----

/// `Char.utf8Size c`: 1 to 4 bytes by the code point's range.
fn utf8_size(c: u32) -> Nat {
    Nat::small(match c {
        0..=127 => 1,
        128..=2047 => 2,
        2048..=65535 => 3,
        _ => 4,
    })
}

/// `s.utf8ByteSize` of a string.
fn byte_size(s: &Obj) -> Nat {
    Nat::small(LString::cast_ref(s).as_bytes().len())
}

/// `String.instHAddCharRaw`'s `c + p` (`_lam_0`): `⟨c.utf8Size + p.byteIdx⟩`.
#[lean_obj::lean_export("String.instHAddCharRaw._lam_0", boxed)]
pub fn inst_hadd_char_raw_lam(c: u32, p: &Obj) -> Obj {
    utf8_size(c).add(Nat::cast_ref(p)).into_obj()
}

/// `String.instHAddRawChar`'s `p + c` (`_lam_0`): `⟨p.byteIdx + c.utf8Size⟩`.
#[lean_obj::lean_export("String.instHAddRawChar._lam_0", boxed)]
pub fn inst_hadd_raw_char_lam(p: &Obj, c: u32) -> Obj {
    Nat::cast_ref(p).add(&utf8_size(c)).into_obj()
}

/// `String.instHSubRawChar`'s `p - c` (`_lam_0`): `⟨p.byteIdx - c.utf8Size⟩`.
#[lean_obj::lean_export("String.instHSubRawChar._lam_0", boxed)]
pub fn inst_hsub_raw_char_lam(p: &Obj, c: u32) -> Obj {
    Nat::cast_ref(p).sub(&utf8_size(c)).into_obj()
}

/// `String.instHAddRaw`'s `s + p` (`_lam_0`): `⟨s.utf8ByteSize + p.byteIdx⟩`.
#[lean_obj::lean_export("String.instHAddRaw._lam_0", boxed)]
pub fn inst_hadd_string_raw_lam(s: &Obj, p: &Obj) -> Obj {
    byte_size(s).add(Nat::cast_ref(p)).into_obj()
}

/// `String.instHAddRaw_1`'s `p + s` (`_lam_0`): `⟨p.byteIdx + s.utf8ByteSize⟩`.
#[lean_obj::lean_export("String.instHAddRaw_1._lam_0", boxed)]
pub fn inst_hadd_raw_string_lam(p: &Obj, s: &Obj) -> Obj {
    Nat::cast_ref(p).add(&byte_size(s)).into_obj()
}

/// `String.instHSubRaw`'s `p - s` (`_lam_0`): `⟨p.byteIdx - s.utf8ByteSize⟩`.
#[lean_obj::lean_export("String.instHSubRaw._lam_0", boxed)]
pub fn inst_hsub_raw_string_lam(p: &Obj, s: &Obj) -> Obj {
    Nat::cast_ref(p).sub(&byte_size(s)).into_obj()
}

/// `String.instDecidableLeRaw p q`: `p.byteIdx ≤ q.byteIdx`.
#[lean_obj::lean_export("String.instDecidableLeRaw", boxed)]
pub fn inst_decidable_le_raw(
    p: &lean_types::init::prelude::PosRaw,
    q: &lean_types::init::prelude::PosRaw,
) -> bool {
    use lean_obj::Value as _;
    lean_obj::Nat::cast_ref(p.as_obj()) <= lean_obj::Nat::cast_ref(q.as_obj())
}

/// `String.instDecidableLtRaw p q`: `p.byteIdx < q.byteIdx`.
#[lean_obj::lean_export("String.instDecidableLtRaw", boxed)]
pub fn inst_decidable_lt_raw(
    p: &lean_types::init::prelude::PosRaw,
    q: &lean_types::init::prelude::PosRaw,
) -> bool {
    use lean_obj::Value as _;
    lean_obj::Nat::cast_ref(p.as_obj()) < lean_obj::Nat::cast_ref(q.as_obj())
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_string_insthaddcharraw_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_instHAddCharRaw___lam__0___boxed" / 2;
        pap fn p_l_string_insthaddraw_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_instHAddRaw__1___lam__0___boxed" / 2;
        pap fn p_l_string_insthaddraw_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_instHAddRaw___lam__0___boxed" / 2;
        pap fn p_l_string_insthaddrawchar_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_instHAddRawChar___lam__0___boxed" / 2;
        pap fn p_l_string_insthsubraw_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_instHSubRaw___lam__0___boxed" / 2;
        pap fn p_l_string_insthsubrawchar_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_instHSubRawChar___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instHAddCharRaw", module = "Init.Data.String.PosRaw")] pub c_l_string_insthaddcharraw "String.instHAddCharRaw" = { obj(p_l_string_insthaddcharraw_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instHAddRaw", module = "Init.Data.String.PosRaw")] pub c_l_string_insthaddraw "String.instHAddRaw" = { obj(p_l_string_insthaddraw_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instHAddRaw_1", module = "Init.Data.String.PosRaw")] pub c_l_string_insthaddraw_1 "String.instHAddRaw_1" = { obj(p_l_string_insthaddraw_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instHAddRawChar", module = "Init.Data.String.PosRaw")] pub c_l_string_insthaddrawchar "String.instHAddRawChar" = { obj(p_l_string_insthaddrawchar_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instHSubRaw", module = "Init.Data.String.PosRaw")] pub c_l_string_insthsubraw "String.instHSubRaw" = { obj(p_l_string_insthsubraw_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instHSubRawChar", module = "Init.Data.String.PosRaw")] pub c_l_string_insthsubrawchar "String.instHSubRawChar" = { obj(p_l_string_insthsubrawchar_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instLERaw", module = "Init.Data.String.PosRaw")] pub c_l_string_instleraw "String.instLERaw" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instLTRaw", module = "Init.Data.String.PosRaw")] pub c_l_string_instltraw "String.instLTRaw" = { boxed(0) } }
}
