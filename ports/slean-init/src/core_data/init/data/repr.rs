//! Init/Data/Repr.lean (Lean 4, Apache 2.0): character and string literals (`Char.quote`,
//! `String.quote`), natural numbers' decimal and superscript strings (spec 002 FR29).

use crate::core_data::init::data::format::basic::paren;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::data::repr::{Repr, ReprApi};
use lean_types::{BoxedApi as _, ListApi as _};

/// `Nat.digitChar n`: `0`-`9`, `a`-`f`, else `*`.
fn digit_char(n: u32) -> char {
    char::from_digit(n, 16).unwrap_or('*')
}

/// `Char.quoteCore c inString`: `c` escaped as in a character (or, with `inString`, string)
/// literal.
fn quote_core(c: char, in_string: bool, out: &mut String) {
    match c {
        '\n' => out.push_str("\\n"),
        '\t' => out.push_str("\\t"),
        '\\' => out.push_str("\\\\"),
        '"' => out.push_str("\\\""),
        '\'' if !in_string => out.push_str("\\'"),
        _ if (c as u32) <= 31 || c == '\x7f' => {
            let n = c as u32;
            out.push_str("\\x");
            out.push(digit_char(n / 16));
            out.push(digit_char(n % 16));
        }
        _ => out.push(c),
    }
}

/// `Char.quote c`: `c` as a character literal.
#[lean_obj::lean_export("Char.quote", boxed)]
pub fn char_quote(c: char) -> LString {
    let mut s = String::from("'");
    quote_core(c, false, &mut s);
    s.push('\'');
    LString::new(&s)
}

/// `String.quote s`: `s` as a string literal.
#[lean_obj::lean_export("String.quote")]
pub fn string_quote(s: LString) -> LString {
    let mut out = String::from("\"");
    for c in s.as_str().chars() {
        quote_core(c, true, &mut out);
    }
    out.push('"');
    LString::new(&out)
}

/// `Nat.reprFast n`: the decimal digits of `n`.
pub fn nat_repr_fast(n: impl std::borrow::Borrow<Nat>) -> LString {
    LString::new(&n.borrow().to_string())
}

#[lean_obj::lean_export("Nat.reprFast", boxed)]
pub fn nat_repr_fast_export(n: &Nat) -> LString {
    LString::new(&n.to_string())
}

/// `Nat.toSuperscriptString n`: the decimal digits of `n` as Unicode superscripts.
#[lean_obj::lean_export("Nat.toSuperscriptString")]
pub fn nat_to_superscript_string(n: Nat) -> LString {
    const SUPER: [char; 10] = ['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'];
    let s: String = n
        .to_string()
        .chars()
        .map(|d| SUPER[d.to_digit(10).unwrap_or(0) as usize])
        .collect();
    LString::new(&s)
}

/// `Nat.toSubscriptString n`: the decimal digits of `n` as Unicode subscripts.
#[lean_obj::lean_export("Nat.toSubscriptString")]
pub fn nat_to_subscript_string(n: Nat) -> LString {
    const SUB: [char; 10] = ['₀', '₁', '₂', '₃', '₄', '₅', '₆', '₇', '₈', '₉'];
    let s: String = n
        .to_string()
        .chars()
        .map(|d| SUB[d.to_digit(10).unwrap_or(0) as usize])
        .collect();
    LString::new(&s)
}

// ----- Repr instances -----

/// `max_prec`.
const MAX_PREC: u64 = 1024;

/// `Repr.addAppParen f prec`: `f` in parentheses at application precedence.
#[lean_obj::lean_export("Repr.addAppParen", boxed)]
pub fn repr_add_app_paren(f: Format, prec: &Nat) -> Format {
    if prec.to_u64().is_none_or(|p| p >= MAX_PREC) {
        paren(f)
    } else {
        f
    }
}

/// `reprPrec a prec` with the instance `inst`.
fn repr_prec_with(inst: &Obj, a: Obj, prec: u64) -> Format {
    let inst = Repr::<Obj>::cast_ref(inst);
    Format::from_obj(Closure::cast_ref(inst.repr_prec()).apply2(a, Nat::from_u64(prec).into_obj()))
}

/// `repr a`: `reprPrec a 0`.
#[lean_obj::lean_export("repr", erased = [0], red_arg(x1, x2))]
pub fn repr(inst: Repr<Obj>, a: Obj) -> Format {
    repr_prec_with(inst.as_obj(), a, 0)
}

// ----- Compiled lambdas of Init.Data.Repr's instances (untyped, as compiled lambdas are) -----

/// `Format.text s` as an object.
fn text(s: LString) -> lean_obj::Obj {
    Format::text(s).into_obj()
}

/// `instReprChar`'s `reprPrec c _` (`_lam_0`): `Char.quote c`.
#[lean_obj::lean_export("instReprChar._lam_0", boxed)]
pub fn inst_repr_char_lam(c: u32, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(char_quote(char::from_u32(c).unwrap_or('\u{0}')))
}

/// `instReprEmpty`'s `reprPrec` (`_lam_0`): unreachable, `Empty` having no values.
#[lean_obj::lean_export("instReprEmpty._lam_0", boxed)]
pub fn inst_repr_empty_lam(_x: u8, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    unreachable!("instReprEmpty: unreachable code has been reached")
}

/// `instReprPUnit`'s `reprPrec` (`_lam_0`): `PUnit.unit`.
#[lean_obj::lean_export("instReprPUnit._lam_0", boxed)]
pub fn inst_repr_punit_lam(_x: lean_obj::Obj, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(LString::new("PUnit.unit"))
}

/// `instReprUnit`'s `reprPrec` (`_lam_0`): `()`.
#[lean_obj::lean_export("instReprUnit._lam_0", boxed)]
pub fn inst_repr_unit_lam(_x: lean_obj::Obj, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(LString::new("()"))
}

/// `instReprRaw` (`String.Pos.Raw`)'s `reprPrec p _` (`_lam_0`): `{ byteIdx := n }`.
#[lean_obj::lean_export("instReprRaw._lam_0", boxed)]
pub fn inst_repr_pos_raw_lam(n: &lean_obj::Obj, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    let f = Format::append(
        Format::append(
            Format::text(LString::new("{ byteIdx := ")),
            Format::text(nat_repr_fast(Nat::cast_ref(n))),
        ),
        Format::text(LString::new(" }")),
    );
    f.into_obj()
}

/// `instReprRaw_1` (`Substring.Raw`)'s `reprPrec s _` (`_lam_0`): `"<s>".toRawSubstring`.
#[lean_obj::lean_export("instReprRaw_1._lam_0", boxed)]
pub fn inst_repr_substring_raw_lam(ss: lean_obj::Obj, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::init::prelude::{PosRawApi, SubstringRaw, SubstringRawApi};
    let ss = SubstringRaw::from_obj(ss);
    let bytes = ss.str().as_bytes();
    let b = ss
        .start_pos()
        .byte_idx()
        .to_small()
        .unwrap_or(0)
        .min(bytes.len());
    let e = ss
        .stop_pos()
        .byte_idx()
        .to_small()
        .unwrap_or(0)
        .clamp(b, bytes.len());
    let s = LString::new(&String::from_utf8_lossy(&bytes[b..e]));
    let q = string_quote(s);
    text(LString::new(&format!("{}.toRawSubstring", q.as_str())))
}

/// `instReprString`'s `reprPrec s _` (`_lam_0`): `String.quote s`.
#[lean_obj::lean_export("instReprString._lam_0", boxed)]
pub fn inst_repr_string_lam(s: lean_obj::Obj, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(string_quote(LString::from_obj(s)))
}

/// `instReprUInt8`'s `reprPrec` (`_lam_0`): the decimal digits.
#[lean_obj::lean_export("instReprUInt8._lam_0", boxed)]
pub fn inst_repr_uint8_lam(x: u8, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(nat_repr_fast(&Nat::from_u64(x as u64)))
}

/// `instReprUInt16`'s `reprPrec` (`_lam_0`).
#[lean_obj::lean_export("instReprUInt16._lam_0", boxed)]
pub fn inst_repr_uint16_lam(x: u16, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(nat_repr_fast(&Nat::from_u64(x as u64)))
}

/// `instReprUInt32`'s `reprPrec` (`_lam_0`).
#[lean_obj::lean_export("instReprUInt32._lam_0", boxed)]
pub fn inst_repr_uint32_lam(x: u32, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(nat_repr_fast(&Nat::from_u64(x as u64)))
}

/// `instReprUInt64`'s `reprPrec` (`_lam_0`).
#[lean_obj::lean_export("instReprUInt64._lam_0", boxed)]
pub fn inst_repr_uint64_lam(x: u64, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(nat_repr_fast(&Nat::from_u64(x)))
}

/// `instReprUSize`'s `reprPrec` (`_lam_0`).
#[lean_obj::lean_export("instReprUSize._lam_0", boxed)]
pub fn inst_repr_usize_lam(x: usize, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(nat_repr_fast(&Nat::from_u64(x as u64)))
}

/// `Char.quoteCore c inString`: `c` escaped as in a character literal (in a string literal with
/// `inString`, where `'` stays).
#[lean_obj::lean_export("Char.quoteCore", boxed)]
pub fn char_quote_core(c: char, in_string: bool) -> LString {
    let mut out = String::new();
    quote_core(c, in_string, &mut out);
    LString::new(&out)
}

/// `Nat.superDigitChar n`: the superscript digit of `n < 10`, else `*`.
#[lean_obj::lean_export("Nat.superDigitChar", boxed)]
pub fn nat_super_digit_char(n: &Nat) -> char {
    const DIGITS: [char; 10] = ['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'];
    n.to_u64()
        .and_then(|d| DIGITS.get(d as usize).copied())
        .unwrap_or('*')
}

/// `Nat.toSuperDigitsAux n ds`: `n`'s superscript digits before `ds`.
#[lean_obj::lean_export("Nat.toSuperDigitsAux")]
pub fn nat_to_super_digits_aux(
    n: Nat,
    ds: lean_types::List<lean_types::Boxed<u32>>,
) -> lean_types::List<lean_types::Boxed<u32>> {
    let mut acc = ds;
    let mut n = n;
    let ten = Nat::small(10);
    loop {
        let d = nat_super_digit_char(&n.modulo(&ten));
        acc = lean_types::List::cons(lean_types::Boxed::new(d as u32), acc);
        n = n.div(&ten);
        if n.is_zero() {
            return acc;
        }
    }
}

/// `reprStr a`: `reprPrec a 0` rendered at the default width.
#[lean_obj::lean_export("reprStr", erased = [0], red_arg(x1, x2))]
pub fn repr_str(inst: Repr<Obj>, a: Obj) -> LString {
    let f = repr_prec_with(inst.as_obj(), a, 0);
    let w = crate::core_data::init::data::format::basic::def_width();
    crate::core_data::init::data::format::basic::pretty(f, &w, Nat::small(0), Nat::small(0))
}

// ---- spec 002 FR28: Repr functions slean's Rust calls ----

/// `Bool.repr b prec`: `"true"` or `"false"`.
#[lean_obj::lean_export("Bool.repr", boxed, red_arg(x0), red_arg_boxed)]
pub fn bool_repr(b: bool, _prec: &Nat) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    Format::text(LString::new(if b { "true" } else { "false" }))
}

/// `repr a` (`reprPrec a 0`) with a `Repr` instance (its one field, `reprPrec`).
fn repr_with(inst: &lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(inst).apply2(a, Nat::small(0).into_obj())
}

lean_obj::import! {
    pap fn p_prod_repr_boxed() -> lean_obj::closure::Closure = "l_Prod_repr___boxed" / 6;
}

/// `instReprTupleOfRepr : [Repr α] → ReprTuple α`: `reprTuple a xs := repr a :: xs`.
#[lean_obj::lean_export("instReprTupleOfRepr", erased = [0], red_arg(x1))]
pub fn inst_repr_tuple_of_repr(
    inst: lean_types::init::data::repr::Repr<lean_obj::Obj>,
) -> lean_types::init::data::repr::ReprTuple<lean_obj::Obj> {
    let f = lean_obj::closure::Closure::from_fn_with(vec![inst.into_obj()], 2, |c, mut a| {
        let xs = a.pop().expect("xs");
        let x = a.pop().expect("a");
        lean_obj::Obj::new_ctor(1, [repr_with(&c[0], x), xs], 0).finish()
    });
    lean_types::init::data::repr::ReprTuple::from_obj(f.into_obj())
}

/// `Prod.repr (a, b) prec`: `Format.bracket "(" (Format.joinSep (reprTuple b [repr a]).reverse
/// ("," ++ Format.line)) ")"`.
#[lean_obj::lean_export("Prod.repr", erased = [0, 1], boxed, red_arg(x2, x3, x4))]
pub fn prod_repr(
    repr_a: lean_types::init::data::repr::Repr<lean_obj::Obj>,
    tuple_b: lean_types::init::data::repr::ReprTuple<lean_obj::Obj>,
    p: lean_types::Prod<lean_obj::Obj, lean_obj::Obj>,
    _prec: &Nat,
) -> lean_types::init::data::format::basic::Format {
    use crate::core_data::init::data::format::basic::bracket;
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::{List, ListApi as _, ProdApi as _};
    let first = repr_with(repr_a.as_obj(), p.fst().clone());
    let init = lean_obj::Obj::new_ctor(1, [first, lean_obj::Obj::boxed(0)], 0).finish();
    let parts =
        lean_obj::closure::Closure::cast_ref(tuple_b.as_obj()).apply2(p.snd().clone(), init);
    let parts: Vec<Format> = List::<Format>::from_obj(parts).iter().cloned().collect();
    let sep = Format::append(Format::text(LString::new(",")), Format::line());
    let mut it = parts.into_iter().rev();
    let body = match it.next() {
        None => Format::nil(),
        Some(first) => it.fold(first, |acc, f| {
            Format::append(Format::append(acc, sep.clone()), f)
        }),
    };
    bracket(LString::new("("), body, LString::new(")"))
}

/// `instReprProdOfReprTuple : [Repr α] [ReprTuple β] → Repr (α × β)`: `⟨Prod.repr⟩`, the partial
/// application compiled code builds.
#[lean_obj::lean_export("instReprProdOfReprTuple", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_repr_prod_of_repr_tuple(
    repr_a: lean_types::init::data::repr::Repr<lean_obj::Obj>,
    tuple_b: lean_types::init::data::repr::ReprTuple<lean_obj::Obj>,
) -> lean_types::init::data::repr::Repr<lean_types::Prod<lean_obj::Obj, lean_obj::Obj>> {
    let e = || lean_obj::Obj::boxed(0);
    let f = p_prod_repr_boxed().apply(vec![e(), e(), repr_a.into_obj(), tuple_b.into_obj()]);
    lean_types::init::data::repr::Repr::from_obj(f)
}

/// `instReprNat`'s `reprPrec n _` (`_lam_0`): `Format.text (Nat.repr n)`.
#[lean_obj::lean_export("instReprNat._lam_0", boxed)]
pub fn inst_repr_nat_lam(n: &Obj, _prec: &Obj) -> Obj {
    Format::text(nat_repr_fast(Nat::cast_ref(n))).into_obj()
}

/// `List.mapTR.loop` specialized to `Nat.reprArray`'s `(·.toUSize.repr)` (`spec_0`):
/// `acc.reverse ++ as.map (·.toUSize.repr)`, a number's decimal digits modulo `2^64`.
#[lean_obj::lean_export("List.mapTR.loop._at_._private.Init.Data.Repr.0.Nat.reprArray.spec_0")]
pub fn list_map_tr_loop_usize_repr_spec(xs: Obj, acc: Obj) -> Obj {
    use lean_types::List;
    let usize_repr = |n: &Obj| {
        let n = Nat::cast_ref(n);
        let v = n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]));
        LString::new(&v.to_string()).into_obj()
    };
    let mut out: Vec<Obj> = List::<Obj>::cast_ref(&acc).iter().cloned().collect();
    out.reverse();
    out.extend(List::<Obj>::cast_ref(&xs).iter().map(usize_repr));
    List::from_vec(out).into_obj()
}

/// `instReprTupleOfRepr`'s `reprTuple a xs` (`_redArg._lam_0`): `repr a :: xs`.
#[lean_obj::lean_export("instReprTupleOfRepr._redArg._lam_0")]
pub fn inst_repr_tuple_of_repr_lam(inst: Obj, a: Obj, xs: Obj) -> Obj {
    let r = Closure::cast_ref(&inst).apply2(a, Nat::small(0).into_obj());
    Obj::new_ctor(1, [r, xs], 0).finish()
}

/// `List.repr l` (`_redArg`, the precedence unused): `"[]"`, or `Format.bracket "[" (joinSep
/// (l.map repr) ("," ++ line)) "]"`.
#[lean_obj::lean_export("List.repr._redArg")]
pub fn list_repr_red_arg(inst: Obj, l: Obj) -> Obj {
    use crate::core_data::init::data::format::basic::bracket;
    let l = lean_types::List::<Obj>::cast_ref(&l);
    let f = Closure::cast_ref(&inst);
    let mut it = l
        .iter()
        .map(|a| Format::from_obj(f.apply2(a.clone(), Nat::small(0).into_obj())));
    let Some(first) = it.next() else {
        return Format::text(LString::new("[]")).into_obj();
    };
    let sep = Format::append(Format::text(LString::new(",")), Format::line());
    let body = it.fold(first, |acc, x| {
        Format::append(Format::append(acc, sep.clone()), x)
    });
    bracket(LString::new("["), body, LString::new("]")).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, nat, obj};
    lean_obj::import! {
        fn f_l_list_maptr_loop_at_00_private_init_data_repr_0_nat_reprarray_spec_0(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_List_mapTR_loop___at___00__private_Init_Data_Repr_0__Nat_reprArray_spec__0";
        fn f_l_list_range(a0: lean_obj::Obj) -> lean_obj::Obj = "l_List_range";
        fn f_lean_array_mk(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_array_mk";
        pap fn p_l_bool_repr_boxed_0() -> lean_obj::closure::Closure = "l_Bool_repr___boxed" / 2;
        pap fn p_l_instreprchar_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprChar___lam__0___boxed" / 2;
        pap fn p_l_instreprempty_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprEmpty___lam__0___boxed" / 2;
        pap fn p_l_instreprnat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprNat___lam__0___boxed" / 2;
        pap fn p_l_instreprpunit_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprPUnit___lam__0___boxed" / 2;
        pap fn p_l_instreprraw_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprRaw__1___lam__0___boxed" / 2;
        pap fn p_l_instreprraw_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprRaw___lam__0___boxed" / 2;
        pap fn p_l_instreprstring_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprString___lam__0___boxed" / 2;
        pap fn p_l_instrepruint16_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprUInt16___lam__0___boxed" / 2;
        pap fn p_l_instrepruint32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprUInt32___lam__0___boxed" / 2;
        pap fn p_l_instrepruint64_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprUInt64___lam__0___boxed" / 2;
        pap fn p_l_instrepruint8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprUInt8___lam__0___boxed" / 2;
        pap fn p_l_instreprunit_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprUnit___lam__0___boxed" / 2;
        pap fn p_l_instreprusize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprUSize___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomBool", module = "Init.Data.Repr")] pub c_l_instrepratombool "instReprAtomBool" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomChar", module = "Init.Data.Repr")] pub c_l_instrepratomchar "instReprAtomChar" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomInt", module = "Init.Data.Repr")] pub c_l_instrepratomint "instReprAtomInt" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomNat", module = "Init.Data.Repr")] pub c_l_instrepratomnat "instReprAtomNat" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomString", module = "Init.Data.Repr")] pub c_l_instrepratomstring "instReprAtomString" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomUInt16", module = "Init.Data.Repr")] pub c_l_instrepratomuint16 "instReprAtomUInt16" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomUInt32", module = "Init.Data.Repr")] pub c_l_instrepratomuint32 "instReprAtomUInt32" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomUInt64", module = "Init.Data.Repr")] pub c_l_instrepratomuint64 "instReprAtomUInt64" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomUInt8", module = "Init.Data.Repr")] pub c_l_instrepratomuint8 "instReprAtomUInt8" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomUSize", module = "Init.Data.Repr")] pub c_l_instrepratomusize "instReprAtomUSize" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprBool", module = "Init.Data.Repr")] pub c_l_instreprbool "instReprBool" = { obj(p_l_bool_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprChar", module = "Init.Data.Repr")] pub c_l_instreprchar "instReprChar" = { obj(p_l_instreprchar_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprEmpty", module = "Init.Data.Repr")] pub c_l_instreprempty "instReprEmpty" = { obj(p_l_instreprempty_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprNat", module = "Init.Data.Repr")] pub c_l_instreprnat "instReprNat" = { obj(p_l_instreprnat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprPUnit", module = "Init.Data.Repr")] pub c_l_instreprpunit "instReprPUnit" = { obj(p_l_instreprpunit_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprRaw", module = "Init.Data.Repr")] pub c_l_instreprraw "instReprRaw" = { obj(p_l_instreprraw_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprRaw_1", module = "Init.Data.Repr")] pub c_l_instreprraw_1 "instReprRaw_1" = { obj(p_l_instreprraw_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprString", module = "Init.Data.Repr")] pub c_l_instreprstring "instReprString" = { obj(p_l_instreprstring_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprUInt16", module = "Init.Data.Repr")] pub c_l_instrepruint16 "instReprUInt16" = { obj(p_l_instrepruint16_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprUInt32", module = "Init.Data.Repr")] pub c_l_instrepruint32 "instReprUInt32" = { obj(p_l_instrepruint32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprUInt64", module = "Init.Data.Repr")] pub c_l_instrepruint64 "instReprUInt64" = { obj(p_l_instrepruint64_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprUInt8", module = "Init.Data.Repr")] pub c_l_instrepruint8 "instReprUInt8" = { obj(p_l_instrepruint8_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprUnit", module = "Init.Data.Repr")] pub c_l_instreprunit "instReprUnit" = { obj(p_l_instreprunit_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprUSize", module = "Init.Data.Repr")] pub c_l_instreprusize "instReprUSize" = { obj(p_l_instreprusize_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Repr.0.Nat.reprArray", module = "Init.Data.Repr")] pub c_l_private_init_data_repr_0_nat_reprarray "_private.Init.Data.Repr.0.Nat.reprArray" = {
        let v5441_x_1 = boxed(0);
        let v5440_x_1 = nat(128);
        let v5441_x_2 = f_l_list_range(v5440_x_1.clone());
        let v5442_x_1 = f_l_list_maptr_loop_at_00_private_init_data_repr_0_nat_reprarray_spec_0(v5441_x_2.clone(), v5441_x_1.clone());
        f_lean_array_mk(v5442_x_1.clone())
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "repr/derived.rs"]
pub mod derived;
