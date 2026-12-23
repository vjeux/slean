//! Init/Data/String/Defs.lean (Lean 4, Apache 2.0): `String.toSlice`, `String.intercalate`
//! (spec 002 FR29).

use lean_obj::{LString, Nat, Value};
use lean_types::init::data::string::defs::{Slice, SliceApi, StringPos};
use lean_types::{List, ListApi};

/// `String.toSlice s`: the slice of the whole string, `0` to its UTF-8 size.
#[lean_obj::lean_export("String.toSlice")]
pub fn string_to_slice(s: LString) -> Slice {
    let end = Nat::small(s.as_bytes().len());
    Slice::mk(
        s,
        StringPos::from_obj(Nat::small(0).into_obj()),
        StringPos::from_obj(end.into_obj()),
    )
}

/// `String.Internal.pushnImpl s c n` (`lean_string_pushn`): `c` pushed `n` times.
#[lean_obj::lean_export("String.Internal.pushnImpl", symbol = "lean_string_pushn", boxed)]
pub fn string_pushn_impl(s: LString, c: u32, n: Nat) -> LString {
    let Some(c) = char::from_u32(c) else {
        // (a number that is no character, spec 010 FR84: `push`, as often)
        let mut n = n.to_small().unwrap_or(usize::MAX);
        let mut s = s;
        while n > 0 {
            s = slean_rt::string::push(s, c);
            n -= 1;
        }
        return s;
    };
    let mut t = String::new();
    push_n(&mut t, c, &n);
    s.append(&t)
}

/// `n` times `c` at the end of `s`. More than memory holds ends the process as in Lean, out of
/// memory.
pub fn push_n(s: &mut String, c: char, n: &Nat) {
    let room = (isize::MAX as usize - s.len()) / c.len_utf8();
    match n.to_small().filter(|n| *n <= room) {
        Some(n) => s.extend(std::iter::repeat_n(c, n)),
        None => slean_rt::object::lean_internal_panic_out_of_memory(),
    }
}

/// `String.Internal.isEmptyImpl s` (`lean_string_isempty`).
#[lean_obj::lean_export("String.Internal.isEmptyImpl", symbol = "lean_string_isempty", boxed)]
pub fn string_is_empty_impl(s: LString) -> bool {
    s.as_bytes().is_empty()
}

// ---- The compiled lambdas of the `String.Pos.Raw`/`Slice` arithmetic instances
// (Init/Data/String/Defs.lean), untyped as compiled lambdas are: a raw position is its byte index
// (a `Nat`), a slice's size is `endExclusive - startInclusive`. ----

/// A slice's `utf8ByteSize`.
fn slice_size(s: &lean_obj::Obj) -> Nat {
    let s = Slice::cast_ref(s);
    let start = Nat::cast_ref(s.start_inclusive().as_obj());
    let end = Nat::cast_ref(s.end_exclusive().as_obj());
    end.sub(start)
}

/// `String.instHAddRawSlice`'s `p + s` (`_lam_0`): `⟨p.byteIdx + s.utf8ByteSize⟩`.
#[lean_obj::lean_export("String.instHAddRawSlice._lam_0", boxed)]
pub fn inst_hadd_raw_slice_lam(p: &lean_obj::Obj, s: &lean_obj::Obj) -> lean_obj::Obj {
    Nat::cast_ref(p).add(&slice_size(s)).into_obj()
}

/// `String.instHAddSliceRaw`'s `s + p` (`_lam_0`): `⟨s.utf8ByteSize + p.byteIdx⟩`.
#[lean_obj::lean_export("String.instHAddSliceRaw._lam_0", boxed)]
pub fn inst_hadd_slice_raw_lam(s: &lean_obj::Obj, p: &lean_obj::Obj) -> lean_obj::Obj {
    slice_size(s).add(Nat::cast_ref(p)).into_obj()
}

/// `String.instHSubRawSlice`'s `p - s` (`_lam_0`): `⟨p.byteIdx - s.utf8ByteSize⟩`.
#[lean_obj::lean_export("String.instHSubRawSlice._lam_0", boxed)]
pub fn inst_hsub_raw_slice_lam(p: &lean_obj::Obj, s: &lean_obj::Obj) -> lean_obj::Obj {
    Nat::cast_ref(p).sub(&slice_size(s)).into_obj()
}

/// `String.Internal.intercalateImpl s l` (`lean_string_intercalate`, `String.intercalate`): the
/// strings of `l` with `s` between each two of them (`""` for no strings).
#[lean_obj::lean_export("String.Internal.intercalateImpl", symbol = "lean_string_intercalate")]
pub fn string_intercalate_impl(s: LString, l: List<LString>) -> LString {
    let l: Vec<&LString> = l.iter().collect();
    let bytes: usize = l
        .iter()
        .map(|a| a.as_bytes().len() + s.as_bytes().len())
        .sum();
    let mut out = LString::with_capacity(bytes);
    for (i, a) in l.into_iter().enumerate() {
        if i > 0 {
            out = out.append_string(&s);
        }
        out = out.append_string(a);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: `String.intercalate`'s documented examples (`lean_string_intercalate`,
    /// which `String.Internal.intercalate` calls): the separator goes between each two strings,
    /// empty ones included, and no strings give `""`.
    #[test]
    fn intercalate_joins_with_the_separator() {
        let list = |xs: &[&str]| {
            xs.iter().rev().fold(lean_types::List::nil(), |acc, x| {
                lean_types::List::cons(LString::new(x), acc)
            })
        };
        let join = |s: &str, xs: &[&str]| string_intercalate_impl(LString::new(s), list(xs));
        assert_eq!(
            join(", ", &["red", "green", "blue"]).as_str(),
            "red, green, blue"
        );
        assert_eq!(join(" and ", &["tea", "coffee"]).as_str(), "tea and coffee");
        assert_eq!(join(" | ", &["M", "", "N"]).as_str(), "M |  | N");
        assert_eq!(join(", ", &["one"]).as_str(), "one");
        assert_eq!(join(", ", &[]).as_str(), "");
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj, s};
    lean_obj::import! {
        pap fn p_l_string_append_boxed_0() -> lean_obj::closure::Closure = "l_String_append___boxed" / 2;
        pap fn p_l_string_insthaddrawslice_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_instHAddRawSlice___lam__0___boxed" / 2;
        pap fn p_l_string_insthaddsliceraw_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_instHAddSliceRaw___lam__0___boxed" / 2;
        pap fn p_l_string_insthsubrawslice_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_instHSubRawSlice___lam__0___boxed" / 2;
        pap fn p_l_string_toslice_0() -> lean_obj::closure::Closure = "l_String_toSlice" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAppendString", module = "Init.Data.String.Defs")] pub c_l_instappendstring "instAppendString" = { obj(p_l_string_append_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instCoeSlice", module = "Init.Data.String.Defs")] pub c_l_string_instcoeslice "String.instCoeSlice" = { obj(p_l_string_toslice_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instHAddRawSlice", module = "Init.Data.String.Defs")] pub c_l_string_insthaddrawslice "String.instHAddRawSlice" = { obj(p_l_string_insthaddrawslice_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instHAddSliceRaw", module = "Init.Data.String.Defs")] pub c_l_string_insthaddsliceraw "String.instHAddSliceRaw" = { obj(p_l_string_insthaddsliceraw_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instHSubRawSlice", module = "Init.Data.String.Defs")] pub c_l_string_insthsubrawslice "String.instHSubRawSlice" = { obj(p_l_string_insthsubrawslice_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instInhabitedSlice", module = "Init.Data.String.Defs")] pub c_l_string_instinhabitedslice "String.instInhabitedSlice" = {
        let v8005_x_1 = nat(0);
        let v8005_x_2 = s("");
        ctor(0, [v8005_x_2.clone(), v8005_x_1.clone(), v8005_x_1.clone()], 0).finish()
    } }
}
