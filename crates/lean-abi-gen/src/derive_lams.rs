//! The lambdas of derived `Inhabited` defaults with function fields (spec 002 FR17).
//!
//! lean-derive's kernel-term translation (derive_default.rs) has no closures: such a default
//! (`TagAttribute`'s, whose extension's `addImportedFn` is `fun _ => throw default`) is left out
//! and named in its crate's `derived-left-out.txt`, from which spec 016 FR46 generates its closed
//! term, closures over the compiled lambdas `<default>._lam_N` included. This module writes each
//! such lambda as a Rust function from its IR, when its body is straight-line: constructors,
//! literals, boxed scalars, constants and parameters, returned.
//!
//! A closed term (`…._closed_N`) the body reads is built here too, once (a `LeanLazy` static
//! from its own straight-line IR): compiled code's closed terms of a ported declaration are
//! globals nothing defines once their module is Rust's. Other constants are read from their
//! globals, which their modules' initializers define.

use slean_ir::name::Name;
use slean_ir::types::{Alt, Arg, Decl, Expr, FnBody, Instr, IrType, LitVal, Terminal};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;

/// The Rust type of a value of IR type `ty`, `None` for a type a lambda's function can't have.
fn rust_ty(ty: &IrType) -> Option<&'static str> {
    Some(match ty {
        IrType::Object | IrType::TObject | IrType::Tagged => "lean_obj::Obj",
        IrType::UInt8 => "u8",
        IrType::UInt16 => "u16",
        IrType::UInt32 => "u32",
        IrType::UInt64 => "u64",
        IrType::USize => "usize",
        IrType::Float => "f64",
        IrType::Float32 => "f32",
        _ => return None,
    })
}

fn is_obj(ty: &IrType) -> bool {
    matches!(ty, IrType::Object | IrType::TObject | IrType::Tagged)
}

/// How a variable of a body is held: an owned object, a borrowed parameter, or a scalar.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Held {
    Owned,
    Borrowed,
    Scalar,
    /// An object local of the body around a join point, which the join point's closure reads by
    /// reference.
    Captured,
}

/// The static a closed constant's C symbol is read through.
pub fn global_ident(sym: &str) -> String {
    format!("G_{}", sym.to_ascii_uppercase())
}

/// The static a closed term built here is held in.
fn closed_ident(sym: &str) -> String {
    format!("K_{}", sym.to_ascii_uppercase())
}

/// Whether `c` is a closed term compiled code extracted (`f._closed_N`, `f._lam_0._closed_N`).
fn is_closed(c: &Name) -> bool {
    c.to_string()
        .rsplit('.')
        .next()
        .is_some_and(|l| l.starts_with("_closed_"))
}

/// The Rust form of a call of a runtime primitive the compiler emits through `lean.h` (an
/// extern with no symbol to import), when `c` is one; borrowed object arguments by reference.
pub(crate) fn prim(
    c: &str,
    args: &[Arg],
    held: &HashMap<u32, Held>,
) -> Option<Result<String, String>> {
    let r = |a: &Arg| -> Result<String, String> {
        match a {
            Arg::Var(y) => match held.get(y) {
                Some(Held::Owned | Held::Borrowed | Held::Captured) => Ok(format!(
                    "std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_{y})"
                )),
                Some(Held::Scalar) => Ok(format!("x_{y}")),
                None => Err(format!("{c}: x_{y} not in scope")),
            },
            Arg::Erased => Err(format!("{c}: an erased argument")),
        }
    };
    let cast = |t: &str, a: &Arg| r(a).map(|v| format!("<{t} as lean_obj::Value>::cast_ref({v})"));
    let nat = "lean_obj::Nat";
    let string = "lean_obj::LString";
    let array = "lean_obj::LArray<lean_obj::Obj>";
    let cmp = |op: &str| -> Result<String, String> {
        Ok(format!(
            "u8::from({} {op} {})",
            cast(nat, &args[0])?,
            cast(nat, &args[1])?
        ))
    };
    Some(match (c, args) {
        ("Nat.ble" | "Nat.decLe", [_, _]) => cmp("<="),
        ("Nat.blt" | "Nat.decLt", [_, _]) => cmp("<"),
        ("Nat.beq" | "Nat.decEq", [_, _]) => cmp("=="),
        ("String.decEq", [a, b]) => (|| {
            Ok(format!(
                "u8::from({}.as_str() == {}.as_str())",
                cast(string, a)?,
                cast(string, b)?
            ))
        })(),
        (
            "UInt8.decEq" | "UInt16.decEq" | "UInt32.decEq" | "UInt64.decEq" | "USize.decEq"
            | "Bool.decEq",
            [a, b],
        ) => (|| Ok(format!("u8::from({} == {})", r(a)?, r(b)?)))(),
        ("mixHash", [a, b]) => (|| {
            Ok(format!(
                "lean_types::hash_eq::mix_hash({}, {})",
                r(a)?,
                r(b)?
            ))
        })(),
        ("UInt64.toNat", [a]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::Nat::from_u64({}))",
                r(a)?
            ))
        })(),
        ("Array.size", [_, a]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::Nat::from_u64({}.len() as u64))",
                cast(array, a)?
            ))
        })(),
        ("Array.usize", [_, a]) => (|| Ok(format!("{}.len()", cast(array, a)?)))(),
        ("String.Internal.length", [a]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::Nat::from_u64({}.as_str().chars().count() as u64))",
                cast(string, a)?
            ))
        })(),
        ("Lean.Name.beq", [a, b]) => (|| {
            let name = "lean_types::init::prelude::Name";
            Ok(format!(
                "u8::from(lean_types::derive::BEq::beq({}, {}))",
                cast(name, a)?,
                cast(name, b)?
            ))
        })(),
        ("String.append", [a, b]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::LString::new(&[{}.as_str(), {}.as_str()].concat()))",
                cast(string, a)?,
                cast(string, b)?
            ))
        })(),
        // `instance : BEq Expr := ⟨Expr.eqv⟩`'s extern, through lean-types' base.
        ("Lean.Expr.eqv", [a, b]) => (|| {
            let expr = "lean_types::lean::expr::Expr";
            Ok(format!(
                "u8::from(lean_types::derive::BEq::beq({}, {}))",
                cast(expr, a)?,
                cast(expr, b)?
            ))
        })(),
        ("Int.decLt" | "Int.decLe", [a, b]) => (|| {
            let int = "lean_obj::Int";
            let op = if c == "Int.decLt" { "<" } else { "<=" };
            Ok(format!(
                "u8::from({} {op} {})",
                cast(int, a)?,
                cast(int, b)?
            ))
        })(),
        ("Int.decEq", [a, b]) => (|| {
            let int = "lean_obj::Int";
            Ok(format!("u8::from({} == {})", cast(int, a)?, cast(int, b)?))
        })(),
        // `n % 2^64` (`lean_uint64_of_nat`, `lean_usize_of_nat` on a 64-bit target).
        ("UInt64.ofNat" | "USize.ofNat", [a]) => (|| {
            let ty = if c == "UInt64.ofNat" { "u64" } else { "usize" };
            Ok(format!(
                "{}.land(&lean_obj::Nat::from_u64(u64::MAX)).to_u64().expect(\"masked\") as {ty}",
                cast(nat, a)?
            ))
        })(),
        ("ptrAddrUnsafe", [_, a]) => (|| Ok(format!("{}.addr()", r(a)?)))(),
        ("String.decidableLT" | "String.decLt", [a, b]) => (|| {
            Ok(format!(
                "u8::from({}.as_str() < {}.as_str())",
                cast(string, a)?,
                cast(string, b)?
            ))
        })(),
        ("String.compare", [a, b]) => (|| {
            Ok(format!(
                "match {}.as_str().cmp({}.as_str()) {{ std::cmp::Ordering::Less => 0u8, std::cmp::Ordering::Equal => 1, std::cmp::Ordering::Greater => 2 }}",
                cast(string, a)?,
                cast(string, b)?
            ))
        })(),
        // `a[i]!`: the element, or the `Inhabited` instance's default (the instance itself)
        // past the end, where Lean's panic returns it too.
        ("Array.get!Internal" | "Array.get!InternalBorrowed", [_, inst, a, i]) => (|| {
            Ok(format!(
                "{}.to_u64().and_then(|i| {}.get(i as usize)).cloned().unwrap_or_else(|| {}.clone())",
                cast(nat, i)?,
                cast(array, a)?,
                r(inst)?
            ))
        })(),
        ("USize.toNat", [a]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::Nat::from_u64({} as u64))",
                r(a)?
            ))
        })(),
        ("Nat.sub", [a, b]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj({}.sub({}))",
                cast(nat, a)?,
                cast(nat, b)?
            ))
        })(),
        ("Float.beq", [a, b]) => (|| Ok(format!("u8::from({} == {})", r(a)?, r(b)?)))(),
        // Unboxed comparisons and wrapping arithmetic.
        (
            "USize.decLt" | "UInt64.decLt" | "UInt32.decLt" | "UInt16.decLt" | "UInt8.decLt",
            [a, b],
        ) => (|| Ok(format!("u8::from({} < {})", r(a)?, r(b)?)))(),
        (
            "USize.decLe" | "UInt64.decLe" | "UInt32.decLe" | "UInt16.decLe" | "UInt8.decLe",
            [a, b],
        ) => (|| Ok(format!("u8::from({} <= {})", r(a)?, r(b)?)))(),
        ("USize.add" | "UInt64.add", [a, b]) => {
            (|| Ok(format!("{}.wrapping_add({})", r(a)?, r(b)?)))()
        }
        ("USize.sub" | "UInt64.sub", [a, b]) => {
            (|| Ok(format!("{}.wrapping_sub({})", r(a)?, r(b)?)))()
        }
        ("Nat.add" | "Nat.mul", [a, b]) => (|| {
            let op = if c == "Nat.add" { "add" } else { "mul" };
            Ok(format!(
                "lean_obj::Value::into_obj({}.{op}({}))",
                cast(nat, a)?,
                cast(nat, b)?
            ))
        })(),
        ("String.utf8ByteSize", [s]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::Nat::from_u64({}.as_str().len() as u64))",
                cast(string, s)?
            ))
        })(),
        ("Lean.Level.beq", [a, b]) => (|| {
            let level = "lean_types::lean::level::Level";
            Ok(format!(
                "u8::from(lean_types::derive::BEq::beq({}, {}))",
                cast(level, a)?,
                cast(level, b)?
            ))
        })(),
        // `lean_array_to_list`, `lean_list_to_array`.
        ("Array.toList", [_, a]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(<lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec({}.iter().cloned().collect()))",
                cast(array, a)?
            ))
        })(),
        ("Array.mk", [_, l]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(lean_types::ListApi::iter({}).cloned().collect()))",
                cast("lean_types::List<lean_obj::Obj>", l)?
            ))
        })(),
        // In-bounds reads (the bound is the erased proof argument).
        ("Array.getInternal" | "Array.getInternalBorrowed", [_, a, i, _]) => (|| {
            Ok(format!(
                "{}.to_u64().and_then(|i| {}.get(i as usize)).expect(\"an index in bounds\").clone()",
                cast(nat, i)?,
                cast(array, a)?
            ))
        })(),
        ("Array.uget" | "Array.ugetBorrowed", [_, a, i, _]) => (|| {
            Ok(format!(
                "{}.get({}).expect(\"an index in bounds\").clone()",
                cast(array, a)?,
                r(i)?
            ))
        })(),
        ("Array.uset", [_, a, i, v, _]) => (|| {
            Ok(format!(
                "{{ let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(lean_obj::Obj::clone({})); arr.make_mut().set({}, lean_obj::Obj::clone({})); lean_obj::Value::into_obj(arr) }}",
                r(a)?,
                r(i)?,
                r(v)?
            ))
        })(),
        ("String.hash", [s]) => (|| {
            Ok(format!(
                "lean_types::derive::Hashable::hash({})",
                cast(string, s)?
            ))
        })(),
        // `a.set! i v`: the array updated, or itself past the end (where Lean's panic returns it).
        ("Array.set!", [_, a, i, v]) => (|| {
            Ok(format!(
                "{{ let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(lean_obj::Obj::clone({})); match {}.to_u64() {{ Some(k) if (k as usize) < arr.len() => arr.make_mut().set(k as usize, lean_obj::Obj::clone({})), _ => {{}} }} lean_obj::Value::into_obj(arr) }}",
                r(a)?,
                cast(nat, i)?,
                r(v)?
            ))
        })(),
        // `lean_obj_tag_nat`: a boxed scalar's value or the constructor's tag.
        ("getObjTagNat", [_, a]) => (|| {
            let v = r(a)?;
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::Nat::from_u64({{ let o: &lean_obj::Obj = {v}; o.unbox().unwrap_or_else(|| usize::from(o.tag().expect(\"an object\"))) }} as u64))"
            ))
        })(),
        _ => return None,
    })
}

/// spec 016 FR53: the lean.h `static inline` primitives [`prim`] lacks that the downstream
/// generator's targets call, written as calls of lean-obj's `lean_h` (each with lean.h's
/// semantics and a unit test there); borrowed object arguments by reference.
pub(crate) fn prim_more(
    c: &str,
    args: &[Arg],
    held: &HashMap<u32, Held>,
) -> Option<Result<String, String>> {
    let r = |a: &Arg| -> Result<String, String> {
        match a {
            Arg::Var(y) => match held.get(y) {
                Some(Held::Owned | Held::Borrowed | Held::Captured) => Ok(format!(
                    "std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_{y})"
                )),
                Some(Held::Scalar) => Ok(format!("x_{y}")),
                None => Err(format!("{c}: x_{y} not in scope")),
            },
            Arg::Erased => Err(format!("{c}: an erased argument")),
        }
    };
    let cast = |t: &str, a: &Arg| r(a).map(|v| format!("<{t} as lean_obj::Value>::cast_ref({v})"));
    let call2 = |f: &str, a: &Arg, b: &Arg| -> Result<String, String> {
        Ok(format!("lean_obj::lean_h::{f}({}, {})", r(a)?, r(b)?))
    };
    Some(match (c, args) {
        ("UInt64.toUSize", [a]) => r(a).map(|a| format!("lean_obj::lean_h::uint64_to_usize({a})")),
        ("UInt64.shiftRight", [a, b]) => call2("uint64_shift_right", a, b),
        ("USize.decLt", [a, b]) => call2("usize_dec_lt", a, b),
        ("USize.decLe", [a, b]) => call2("usize_dec_le", a, b),
        ("USize.land", [a, b]) => call2("usize_land", a, b),
        ("USize.shiftRight", [a, b]) => call2("usize_shift_right", a, b),
        ("UInt64.xor", [a, b]) => call2("uint64_xor", a, b),
        // The runtime's addition: a sum past the small range becomes a big `Nat`.
        ("Nat.add", [a, b]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::lean_h::nat_add({}, {}))",
                cast("lean_obj::Nat", a)?,
                cast("lean_obj::Nat", b)?
            ))
        })(),
        ("Nat.mul", [a, b]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::lean_h::nat_mul({}, {}))",
                cast("lean_obj::Nat", a)?,
                cast("lean_obj::Nat", b)?
            ))
        })(),
        ("Nat.div", [a, b]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::lean_h::nat_div({}, {}))",
                cast("lean_obj::Nat", a)?,
                cast("lean_obj::Nat", b)?
            ))
        })(),
        ("Nat.mod", [a, b]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::lean_h::nat_mod({}, {}))",
                cast("lean_obj::Nat", a)?,
                cast("lean_obj::Nat", b)?
            ))
        })(),
        ("Nat.shiftRight", [a, b]) => (|| {
            Ok(format!(
                "lean_obj::Value::into_obj(lean_obj::lean_h::nat_shiftr({}, {}))",
                cast("lean_obj::Nat", a)?,
                cast("lean_obj::Nat", b)?
            ))
        })(),
        ("Int.ofNat", [a]) => cast("lean_obj::Nat", a)
            .map(|a| format!("lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int({a}))")),
        ("String.utf8ByteSize", [s]) => cast("lean_obj::LString", s).map(|s| {
            format!("lean_obj::Value::into_obj(lean_obj::lean_h::string_utf8_byte_size({s}))")
        }),
        ("Array.uget" | "Array.ugetBorrowed", [_, a, i, _]) => (|| {
            Ok(format!(
                "lean_obj::lean_h::array_uget({}, {})",
                cast("lean_obj::LArray<lean_obj::Obj>", a)?,
                r(i)?
            ))
        })(),
        // The array and the value owned (a shared array is copied, as lean.h does).
        ("Array.set", [_, a, i, v, _]) => (|| {
            Ok(format!(
                "lean_obj::lean_h::array_fset({}.clone(), {}, {}.clone())",
                r(a)?,
                cast("lean_obj::Nat", i)?,
                r(v)?
            ))
        })(),
        ("Array.uset", [_, a, i, v, _]) => (|| {
            Ok(format!(
                "lean_obj::lean_h::array_uset({}.clone(), {}, {}.clone())",
                r(a)?,
                r(i)?,
                r(v)?
            ))
        })(),
        ("Array.propagateMark", [_, _, xs, ys]) => (|| {
            Ok(format!(
                "lean_obj::lean_h::array_propagate_mark({}, {}.clone())",
                r(xs)?,
                r(ys)?
            ))
        })(),
        ("Array.swap", [_, a, i, j, _, _]) => (|| {
            Ok(format!(
                "lean_obj::lean_h::array_fswap({}.clone(), {}, {})",
                r(a)?,
                cast("lean_obj::Nat", i)?,
                cast("lean_obj::Nat", j)?
            ))
        })(),
        ("Array.set!", [_, a, i, v]) => (|| {
            Ok(format!(
                "lean_obj::lean_h::array_set({}.clone(), {}, {}.clone())",
                r(a)?,
                cast("lean_obj::Nat", i)?,
                r(v)?
            ))
        })(),
        ("Array.getInternal" | "Array.getInternalBorrowed", [_, a, i, _]) => (|| {
            Ok(format!(
                "lean_obj::lean_h::array_fget({}, {})",
                cast("lean_obj::LArray<lean_obj::Obj>", a)?,
                cast("lean_obj::Nat", i)?
            ))
        })(),
        // `String.decodeChar s i h` (`lean_string_utf8_get_fast`, the proof erased).
        ("String.decodeChar", [s, i, _]) => (|| {
            Ok(format!(
                "lean_obj::lean_h::string_utf8_get_fast({}, {})",
                cast("lean_obj::LString", s)?,
                cast("lean_obj::Nat", i)?
            ))
        })(),
        // `ST.Prim.Ref.take r` (`lean_st_ref_take`; the types and the world erased).
        ("ST.Prim.Ref.take", [_, _, x, _]) => {
            r(x).map(|v| format!("lean_obj::lean_h::st_ref_take({v})"))
        }
        // `String.Pos.Raw.extract s b e` (`lean_string_utf8_extract`, every argument borrowed).
        ("String.Pos.Raw.extract", [s, b, e]) => (|| {
            Ok(format!(
                "lean_obj::lean_h::string_utf8_extract({}, {}, {})",
                r(s)?,
                r(b)?,
                r(e)?
            ))
        })(),
        // `panicCore msg` (`lean_panic_fn_borrowed`: the `Inhabited` instance borrowed, the
        // message owned).
        ("panicCore", [_, inst, msg]) => (|| {
            Ok(format!(
                "lean_obj::lean_h::panic_fn_borrowed({}, <lean_obj::LString as lean_obj::Value>::from_obj({}.clone()))",
                r(inst)?,
                r(msg)?
            ))
        })(),
        // `String.Pos.next s p h` (`lean_string_utf8_next_fast`, the proof erased): the next
        // position, boxed.
        ("String.Pos.next", [s, i, _]) => (|| {
            Ok(format!(
                "lean_obj::lean_h::string_utf8_next_fast({}, {})",
                cast("lean_obj::LString", s)?,
                cast("lean_obj::Nat", i)?
            ))
        })(),
        _ => return None,
    })
}

/// The constructors a body allocates (`ctor`, `reuse`; its alternatives and join points
/// included), by tag: their object field counts and scalar bytes.
fn ctor_shapes(body: &FnBody) -> HashMap<u32, BTreeSet<(usize, usize)>> {
    fn walk(b: &FnBody, out: &mut HashMap<u32, BTreeSet<(usize, usize)>>) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::Ctor(info, _) | Expr::Reuse(_, info, _, _)) => {
                    out.entry(info.cidx).or_default().insert((
                        info.size as usize,
                        8 * info.usize as usize + info.ssize as usize,
                    ));
                }
                Instr::Jdecl(_, _, jb) => walk(jb, out),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                walk(a.body(), out);
            }
        }
    }
    let mut out = HashMap::new();
    walk(body, &mut out);
    out
}

/// Whether the body (its `case` alternatives included) updates `x` in place (`set`, `setTag`,
/// `sset`, `uset`). A join point's body updates its own copy of a value it captured, so it does
/// not count.
fn updates(body: &FnBody, x: u32) -> bool {
    body.instrs.iter().any(|i| match i {
        Instr::Set(y, ..) | Instr::SetTag(y, _) | Instr::SSet(y, ..) | Instr::USet(y, ..) => {
            *y == x
        }
        _ => false,
    }) || matches!(&body.term, Terminal::Case { alts, .. } if alts.iter().any(|a| updates(a.body(), x)))
}

/// `s` with each variable `x_N` (a whole word) renamed `<pre>N`.
fn rename_vars(s: &str, pre: &str) -> String {
    let b = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < b.len() {
        let word_start = i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_');
        if word_start
            && b[i] == b'x'
            && b.get(i + 1) == Some(&b'_')
            && b.get(i + 2).is_some_and(u8::is_ascii_digit)
        {
            out.push_str(pre);
            i += 2;
            continue;
        }
        out.push(b[i] as char);
        i += 1;
    }
    out
}

/// Whether the variable `v` is read by a statement other than the `skip`th, or by `ret`.
/// Calls `f` on each `x_<digits>` identifier of `text` that [`uses`] counts: not right after a letter, a
/// digit or `_`, with all of its digits.
fn for_each_x_token<'a>(text: &'a str, mut f: impl FnMut(&'a str)) {
    let b = text.as_bytes();
    let mut i = 0;
    while i + 1 < b.len() {
        if b[i] == b'x'
            && b[i + 1] == b'_'
            && (i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_'))
        {
            let mut j = i + 2;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            if j > i + 2 {
                f(&text[i..j]);
            }
            i = j;
        } else {
            i += 1;
        }
    }
}

/// Whether `v` is an `x_<digits>` identifier (the locals and parameters `body` writes).
fn is_x_token(v: &str) -> bool {
    v.strip_prefix("x_")
        .is_some_and(|d| !d.is_empty() && d.bytes().all(|c| c.is_ascii_digit()))
}

/// How often each `x_<digits>` identifier occurs in `lines` and `ret` ([`for_each_x_token`]): one scan
/// answering [`uses`] for every local of a body (a scan of the whole body per local was quadratic
/// in long inlined bodies: most of `abi-gen --safe`'s time after the tables' copies, Dec 16).
fn x_token_counts<'a>(lines: &'a [String], ret: &'a str) -> HashMap<&'a str, usize> {
    let mut counts: HashMap<&str, usize> = HashMap::new();
    for l in lines.iter().map(String::as_str).chain(std::iter::once(ret)) {
        for_each_x_token(l, |t| *counts.entry(t).or_default() += 1);
    }
    counts
}

/// [`uses`] for an `x_<digits>` `v` from its counts: whether it occurs outside line `skip`.
fn uses_counted(counts: &HashMap<&str, usize>, lines: &[String], v: &str, skip: usize) -> bool {
    let own = lines.get(skip).map_or(0, |l| {
        let mut n = 0;
        for_each_x_token(l, |t| n += usize::from(t == v));
        n
    });
    counts.get(v).copied().unwrap_or(0) > own
}

fn uses(lines: &[String], ret: &str, v: &str, skip: usize) -> bool {
    lines
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != skip)
        .map(|(_, l)| l.as_str())
        .chain(std::iter::once(ret))
        .any(|l| {
            l.match_indices(v).any(|(i, _)| {
                !l[i + v.len()..].starts_with(|c: char| c.is_ascii_digit())
                    && !l[..i].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
            })
        })
}

/// spec 016 FR63: a regular eliminator (`T.ctorElim`, `T.<ctor>.elim`), whose IR (its own
/// `_redArg` inlined) is one `case` on a parameter, the major premise, every alternative of which
/// returns the continuation parameter `k` or applies `k` to object fields of the matched
/// constructor: written as one `lean_types::lean_elim!` invocation for the Rust function `f`, the
/// same function `Lams::lambda_fn` writes from the IR (same signature, same `match` on the tag).
/// None for any other shape (a scalar field, a scalar parameter, a call), which `lambda_fn`
/// translates. With the source, the `_redArg` the eliminator calls (the translation inlines it and
/// records it called, so that it keeps its own entry).
pub fn elim_macro(
    decl: &Decl,
    f: &str,
    lookup: &dyn Fn(&Name) -> Option<Decl>,
) -> Option<(String, Option<Name>)> {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        ..
    } = decl
    else {
        return None;
    };
    if !is_obj(ty) {
        return None;
    }
    // The case and how its variables map to the declaration's parameters: the body itself, or
    // its `_redArg` (`let r := f._redArg args; ret r`) with the arguments in place of that
    // declaration's parameters.
    let mut map: HashMap<u32, u32> = params.iter().map(|p| (p.x, p.x)).collect();
    let mut case_body = body.clone();
    let mut red_arg = None;
    if body.instrs.len() == 1
        && let Instr::Vdecl(r, _, Expr::Fap(callee, args)) = &body.instrs[0]
        && matches!(&body.term, Terminal::Ret(Arg::Var(v)) if v == r)
    {
        let Decl::Fdecl {
            params: rparams,
            body: rbody,
            ..
        } = lookup(callee)?
        else {
            return None;
        };
        if rparams.len() != args.len() {
            return None;
        }
        red_arg = Some(callee.clone());
        map.clear();
        for (p, a) in rparams.iter().zip(args) {
            if let Arg::Var(v) = a {
                map.insert(p.x, *v);
            }
        }
        case_body = rbody;
    }
    let skip_rc = |i: &&Instr| !matches!(i, Instr::Inc { .. } | Instr::Dec { .. });
    if case_body.instrs.iter().filter(skip_rc).count() != 0 {
        return None;
    }
    let Terminal::Case { x, x_ty, alts, .. } = &case_body.term else {
        return None;
    };
    if !is_obj(x_ty) {
        return None;
    }
    let major = *map.get(x)?;
    let mut k: Option<u32> = None;
    let mut same_k = |v: u32| -> bool {
        match map.get(&v) {
            Some(&p) if k.is_none_or(|q| q == p) && p != major => {
                k = Some(p);
                true
            }
            _ => false,
        }
    };
    let mut arms: Vec<String> = Vec::new();
    let mut default = false;
    for alt in alts {
        let pat = match alt {
            Alt::Ctor(info, _) => info.cidx.to_string(),
            Alt::Default(_) => {
                default = true;
                "_".to_string()
            }
        };
        let b = alt.body();
        let instrs: Vec<&Instr> = b.instrs.iter().filter(skip_rc).collect();
        let arm = match (&instrs[..], &b.term) {
            ([], Terminal::Ret(Arg::Var(v))) if same_k(*v) => "k".to_string(),
            (_, Terminal::Ret(Arg::Var(r))) if !instrs.is_empty() => {
                let (last, decls) = instrs.split_last()?;
                let Instr::Vdecl(r2, _, Expr::Ap(kv, args)) = last else {
                    return None;
                };
                if r2 != r || !same_k(*kv) {
                    return None;
                }
                // The matched constructor's object field count, the base of its scalar reads
                // (known in a constructor's alternative; the default one reads objects only).
                let size = match alt {
                    Alt::Ctor(info, _) => Some(info.size),
                    Alt::Default(_) => None,
                };
                // Each variable declared above the application: an object field, a scalar read
                // (`[s acc off]`, `[b ty acc off]`, `[u i]` once boxed), as the translation reads
                // it.
                let mut objs: HashMap<u32, u32> = HashMap::new();
                let mut scalars: HashMap<u32, (&'static str, u32, IrType)> = HashMap::new();
                let mut usizes: HashMap<u32, u32> = HashMap::new();
                let mut boxed: HashMap<u32, String> = HashMap::new();
                for i in decls {
                    let Instr::Vdecl(v, t, e) = i else {
                        return None;
                    };
                    match e {
                        Expr::Proj(idx, y) if y == x && is_obj(t) => {
                            objs.insert(*v, *idx);
                        }
                        Expr::SProj(n, off, y) if y == x => {
                            let acc = match t {
                                IrType::UInt8 => "u8",
                                IrType::UInt16 => "u16",
                                IrType::UInt32 => "u32",
                                IrType::UInt64 => "u64",
                                IrType::Float => "f64",
                                _ => return None,
                            };
                            scalars.insert(*v, (acc, 8 * (n.checked_sub(size?)?) + off, t.clone()));
                        }
                        Expr::UProj(i, y) if y == x => {
                            usizes.insert(*v, i.checked_sub(size?)?);
                        }
                        Expr::Box(_, w) if is_obj(t) => {
                            let item = if let Some((acc, off, ty)) = scalars.get(w) {
                                match ty {
                                    IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                                        format!("[s {acc} {off}]")
                                    }
                                    IrType::UInt64 => format!("[b u64 {acc} {off}]"),
                                    IrType::Float => format!("[b f64 {acc} {off}]"),
                                    _ => return None,
                                }
                            } else {
                                format!("[u {}]", usizes.get(w)?)
                            };
                            boxed.insert(*v, item);
                        }
                        _ => return None,
                    }
                }
                let items: Vec<(Option<u32>, String)> = args
                    .iter()
                    .map(|a| match a {
                        Arg::Var(v) => match (objs.get(v), boxed.get(v)) {
                            (Some(i), _) => Some((Some(*i), format!("[o {i}]"))),
                            (None, Some(s)) => Some((None, s.clone())),
                            _ => None,
                        },
                        Arg::Erased => None,
                    })
                    .collect::<Option<_>>()?;
                if items.iter().all(|(i, _)| i.is_some()) {
                    let idx: Vec<String> = items
                        .iter()
                        .filter_map(|(i, _)| i.map(|i| i.to_string()))
                        .collect();
                    format!("({})", idx.join(", "))
                } else {
                    let its: Vec<&str> = items.iter().map(|(_, s)| s.as_str()).collect();
                    format!("({})", its.join(" "))
                }
            }
            _ => return None,
        };
        arms.push(format!("{pat} => {arm}"));
    }
    let k = k?;
    if !default {
        arms.push("_ => unreachable".to_string());
    }
    // The signature `lambda_fn` writes for a typed function: an object parameter generic (a
    // borrowed one by reference), one the body never reads `_x_N`; no scalar parameter.
    let mut generics = Vec::new();
    let mut sig = Vec::new();
    let (mut major_held, mut k_held) = ("owned", "owned");
    for p in params {
        if matches!(p.ty, IrType::Void | IrType::Erased) {
            continue;
        }
        if !is_obj(&p.ty) {
            return None;
        }
        let g = format!("A{}", p.x);
        let used = p.x == major || p.x == k;
        let r = if p.borrow { format!("&{g}") } else { g.clone() };
        let held = if p.borrow { "borrowed" } else { "owned" };
        if p.x == major {
            major_held = held;
        }
        if p.x == k {
            k_held = held;
        }
        generics.push(g);
        sig.push(format!("{}x_{}: {r}", if used { "" } else { "_" }, p.x));
    }
    Some((
        format!(
            "lean_types::lean_elim! {{\n    /// `{name}`: an eliminator (its IR's `case`).\n    pub fn {f}<{}>({});\n    case x_{major} {major_held}, k x_{k} {k_held};\n    {}\n}}\n",
            generics.join(", "),
            sig.join(", "),
            arms.join(", ")
        ),
        red_arg,
    ))
}

/// The lambdas of one crate: their functions, the globals they read and the closed terms they
/// build. `lookup` gives a declaration's IR by name (a closed term may be another module's).
pub struct Lams<'a> {
    lookup: &'a dyn Fn(&Name) -> Option<Decl>,
    /// Whether a name is an environment constant (its module's initializer sets its global); a
    /// nullary declaration that is not (`f._closed_N`, `f._redArg`) is built here.
    is_constant: &'a dyn Fn(&Name) -> bool,
    /// The closures built over compiled functions: their `lean_obj::import!` `pap` lines.
    pub paps: BTreeMap<String, String>,
    /// A type's constructors' tags and object field counts (from their layouts): a `case`'s
    /// default alternative left with one constructor reads that one's fields.
    ctor_sizes: Option<&'a dyn Fn(&Name) -> Option<Vec<(u32, u32)>>>,
    /// How deep calls are inlined now (a bound: straight-line bodies only call further down).
    depth: u32,
    /// The join points in scope: their parameters' types.
    jps: HashMap<u32, Vec<IrType>>,
    /// The constructors the body being translated allocates, by tag: their object field counts
    /// and scalar bytes (a reused cell's `setTag` names the constructor by tag only).
    shapes: HashMap<u32, BTreeSet<(usize, usize)>>,
    /// Whether the next typed function's `u8` result is a `Bool`/`Decidable` (a `bool` to the
    /// typed glue).
    pub bool_ret: bool,
    /// The compiler-made functions (no environment record: specializations, `_redArg` and lambda
    /// forms) the last written function calls through their symbols or closes over: the
    /// all-Rust link needs a provider for each.
    pub called_now: BTreeSet<Name>,
    /// The compiler-made functions each closed term's body calls (a later function reading the
    /// built term calls them too).
    static_callees: HashMap<String, BTreeSet<Name>>,
    /// The C symbols read through `lean_obj::global!` statics.
    pub globals: BTreeSet<String>,
    /// The closed terms built here: C symbol -> their `LeanLazy` static.
    pub statics: BTreeMap<String, String>,
    /// The insertions into `globals`, `statics` and `paps` since the last top-level translation, for
    /// rolling a failed one back (instead of copying the three tables before each attempt: a
    /// crate's tables grew with the crates merged into slean-lean, and copying them per lambda and
    /// per inline attempt took nine of `abi-gen --safe`'s ten minutes, Dec 16).
    undo: Vec<Undo>,
}

/// An insertion into one of [`Lams`]' tables and what it replaced.
enum Undo {
    Global(String),
    Static(String, Option<String>),
    Pap(String, Option<String>),
}

impl<'a> Lams<'a> {
    pub fn new(
        lookup: &'a dyn Fn(&Name) -> Option<Decl>,
        is_constant: &'a dyn Fn(&Name) -> bool,
    ) -> Self {
        Lams {
            lookup,
            is_constant,
            paps: BTreeMap::new(),
            ctor_sizes: None,
            depth: 0,
            jps: HashMap::new(),
            shapes: HashMap::new(),
            bool_ret: false,
            called_now: BTreeSet::new(),
            static_callees: HashMap::new(),
            globals: BTreeSet::new(),
            statics: BTreeMap::new(),
            undo: Vec::new(),
        }
    }

    /// Records a closed term's static.
    fn insert_static(&mut self, sym: String, s: String) {
        let prev = self.statics.insert(sym.clone(), s);
        self.undo.push(Undo::Static(sym, prev));
    }

    /// Records a closure line.
    fn insert_pap(&mut self, ident: String, line: String) {
        let prev = self.paps.insert(ident.clone(), line);
        self.undo.push(Undo::Pap(ident, prev));
    }

    /// Records a global read.
    fn insert_global(&mut self, sym: String) {
        if self.globals.insert(sym.clone()) {
            self.undo.push(Undo::Global(sym));
        }
    }

    /// The point a failed translation rolls back to ([`Self::rollback`]).
    fn checkpoint(&self) -> usize {
        self.undo.len()
    }

    /// Undoes the insertions since `point`: the tables are as they were then.
    fn rollback(&mut self, point: usize) {
        while self.undo.len() > point {
            match self.undo.pop() {
                Some(Undo::Global(sym)) => {
                    self.globals.remove(&sym);
                }
                Some(Undo::Static(sym, prev)) => match prev {
                    Some(s) => {
                        self.statics.insert(sym, s);
                    }
                    None => {
                        self.statics.remove(&sym);
                    }
                },
                Some(Undo::Pap(ident, prev)) => match prev {
                    Some(l) => {
                        self.paps.insert(ident, l);
                    }
                    None => {
                        self.paps.remove(&ident);
                    }
                },
                None => break,
            }
        }
    }

    /// The Rust function `f` for `decl`, a lambda's IR declaration, or why its body (or a closed
    /// term it reads) is not one this module writes; on failure nothing is recorded.
    pub fn lambda_fn(&mut self, decl: &Decl, f: &str, typed: bool) -> Result<String, String> {
        self.called_now.clear();
        let point = self.checkpoint();
        // A function past this size stays compiled (rustc's checks grow faster than the code).
        let r = self
            .lambda_fn_inner(decl, f, typed)
            .and_then(|src| match src.len() {
                n if n > 200_000 => Err(format!("{f}: {n} bytes of Rust")),
                _ => Ok(src),
            });
        self.settle(point, r.is_err());
        r
    }

    /// After a top-level translation: a failed one's insertions undone, and the log emptied when no
    /// attempt encloses it.
    fn settle(&mut self, point: usize, failed: bool) {
        if failed {
            self.rollback(point);
        }
        if point == 0 {
            self.undo.clear();
        }
    }

    /// The Rust function `f` for the nullary declaration `c` (a derived instance object: a
    /// closure over its method's compiled symbol, or a structure of them), its value built once
    /// from its IR; on failure nothing is recorded.
    pub fn constant_fn(&mut self, c: &Name, f: &str) -> Result<String, String> {
        self.called_now.clear();
        let point = self.checkpoint();
        self.shapes.clear();
        self.jps.clear();
        let r = self.closed(c).map(|v| {
            format!("/// `{c}`, from its IR.\npub fn {f}() -> lean_obj::Obj {{\n    {v}\n}}\n")
        });
        self.settle(point, r.is_err());
        r
    }

    /// Reads a `case`'s default alternative through the constructors' tags and object field
    /// counts per type.
    pub fn with_ctor_sizes(mut self, f: &'a dyn Fn(&Name) -> Option<Vec<(u32, u32)>>) -> Self {
        self.ctor_sizes = Some(f);
        self
    }

    /// [`Self::lambda_fn`]'s work. A `typed` function is an environment constant's (an instance
    /// of a parametric type, its default): the glue gives it typed views, so its object
    /// parameters are generic over `lean_obj::Value` (its result is an object, which the glue
    /// converts).
    fn lambda_fn_inner(&mut self, decl: &Decl, f: &str, typed: bool) -> Result<String, String> {
        let Decl::Fdecl {
            name,
            params,
            ty,
            body,
            ..
        } = decl
        else {
            return Err("not a function declaration".into());
        };
        let ret_ty = rust_ty(ty)
            .ok_or_else(|| format!("{name}: returns a {ty:?}"))?
            .to_string();
        self.shapes = ctor_shapes(body);
        self.jps.clear();
        let mut held: HashMap<u32, Held> = HashMap::new();
        // The parameters a Rust function takes: the world token and erased arguments have none.
        let mut ps = Vec::new();
        for p in params {
            if matches!(p.ty, IrType::Void | IrType::Erased) {
                continue;
            }
            let t = rust_ty(&p.ty).ok_or_else(|| format!("{name}: a {:?} parameter", p.ty))?;
            let h = match (is_obj(&p.ty), p.borrow) {
                (true, true) => Held::Borrowed,
                (true, false) => Held::Owned,
                (false, _) => Held::Scalar,
            };
            held.insert(p.x, h);
            ps.push((p.x, t, h));
        }
        let tys = params.iter().map(|p| (p.x, p.ty.clone())).collect();
        let (mut lines, ret) = self.body(name, body, held, tys, HashMap::new())?;
        // A parameter the body never reads is `_x_N` (a closure ignores most of its own), with
        // no view. A `typed` function's parameters are generic: an object any view (read as an
        // object), a scalar any `BoxedScalar` (an enumeration's or a number's, read as its bits).
        let mut sig = Vec::new();
        let mut generics = Vec::new();
        let counts = x_token_counts(&lines, &ret);
        let mut views = Vec::new();
        for (x, t, h) in ps {
            let v = format!("x_{x}");
            let used = uses_counted(&counts, &lines, &v, usize::MAX);
            // An owned parameter the body updates in place (`set`, `setTag`) is mutable.
            let m = if h == Held::Owned && updates(body, x) {
                "mut "
            } else {
                ""
            };
            let name = if used {
                format!("{}{v}", if typed { "" } else { m })
            } else {
                format!("_{v}")
            };
            let rust = if typed {
                let g = format!("A{x}");
                match (h, used) {
                    (Held::Scalar, true) => {
                        generics.push(format!("{g}: lean_types::BoxedScalar"));
                        let bits = format!("lean_types::BoxedScalar::to_bits({v})");
                        views.push(match t {
                            "f64" => format!("let {v}: f64 = f64::from_bits({bits});"),
                            "f32" => format!("let {v}: f32 = f32::from_bits({bits} as u32);"),
                            _ => format!("let {v}: {t} = {bits} as {t};"),
                        });
                    }
                    (Held::Scalar, false) => generics.push(g.clone()),
                    (_, used) => {
                        generics.push(format!("{g}: lean_obj::Value"));
                        if used {
                            views.push(if h == Held::Borrowed {
                                format!("let {v}: &lean_obj::Obj = lean_obj::Value::as_obj({v});")
                            } else {
                                format!(
                                    "let {m}{v}: lean_obj::Obj = lean_obj::Value::into_obj({v});"
                                )
                            });
                        }
                    }
                }
                g
            } else {
                t.to_string()
            };
            let rust = if h == Held::Borrowed {
                format!("&{rust}")
            } else {
                rust
            };
            sig.push(format!("{name}: {rust}"));
        }
        lines.splice(0..0, views);
        let mut src = String::new();
        let what = if typed {
            "a derived instance of a parametric type"
        } else {
            "a derived default's closure"
        };
        let _ = writeln!(src, "/// `{name}`: {what} (its IR, straight-line).");
        let generics = if generics.is_empty() {
            String::new()
        } else {
            format!("<{}>", generics.join(", "))
        };
        // A `Bool` or `Decidable` result is a `bool` to typed glue (a `u8` in the IR).
        let (ret_ty, ret) = if typed && self.bool_ret && ret_ty == "u8" {
            ("bool".to_string(), format!("({ret}) != 0"))
        } else {
            (ret_ty, ret)
        };
        let _ = writeln!(
            src,
            "pub fn {f}{generics}({}) -> {ret_ty} {{",
            sig.join(", ")
        );
        for l in &lines {
            let _ = writeln!(src, "    {l}");
        }
        let _ = writeln!(src, "    {ret}\n}}");
        Ok(src)
    }

    /// The Rust expression of the nullary declaration `c` (a closed term, a `_redArg` of
    /// erased arguments only): a `LeanLazy` static built from its IR.
    fn closed(&mut self, c: &Name) -> Result<String, String> {
        let sym = c.mangle("l_");
        let k = closed_ident(&sym);
        if let Some(cs) = self
            .statics
            .contains_key(&sym)
            .then(|| self.static_callees.get(&sym))
        {
            // Built for an earlier function: its callees are this one's too.
            self.called_now.extend(cs.into_iter().flatten().cloned());
        } else {
            // The term's own callees, kept apart; the function's so far are restored on every
            // path (a constant that is not closed fails here and its caller reads it otherwise).
            let before = std::mem::take(&mut self.called_now);
            let built = self.closed_static(c, &k);
            let mine = std::mem::replace(&mut self.called_now, before);
            let s = built?;
            self.called_now.extend(mine.iter().cloned());
            self.insert_static(sym.clone(), s);
            self.static_callees.insert(sym, mine);
        }
        Ok(format!("{k}.get().clone()"))
    }

    /// [`Self::closed`]'s static: the closed term `c` built once from its IR.
    fn closed_static(&mut self, c: &Name, k: &str) -> Result<String, String> {
        let d = (self.lookup)(c).ok_or_else(|| format!("{c}: no IR"))?;
        let Decl::Fdecl {
            params, ty, body, ..
        } = &d
        else {
            return Err(format!("{c}: not a definition"));
        };
        if params.iter().any(|p| p.ty != IrType::Erased) || !is_obj(ty) {
            return Err(format!("{c}: not an object constant"));
        }
        // Erased arguments only (`f._redArg ◾`): the value is closed all the same.
        let held = params.iter().map(|p| (p.x, Held::Owned)).collect();
        let tys = params.iter().map(|p| (p.x, p.ty.clone())).collect();
        let (mut lines, ret) = self.body(c, body, held, tys, HashMap::new())?;
        let erased: Vec<String> = params
            .iter()
            .map(|p| format!("x_{}", p.x))
            .filter(|v| uses(&lines, &ret, v, usize::MAX))
            .map(|v| format!("let {v}: lean_obj::Obj = lean_obj::Obj::boxed(0);"))
            .collect();
        lines.splice(0..0, erased);
        let mut s = String::new();
        let _ = writeln!(s, "/// `{c}`, a closed term the lambdas read, built once.");
        let _ = writeln!(
            s,
            "static {k}: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {{"
        );
        for l in &lines {
            let _ = writeln!(s, "    {l}");
        }
        let _ = writeln!(s, "    {ret}\n}});");
        Ok(s)
    }

    /// The call `c args` of a compiled function by its C symbol, imported with its IR signature
    /// (a borrowed parameter by reference, an erased one `box(0)`).
    fn call_by_symbol(
        &mut self,
        c: &Name,
        args: &[Arg],
        held: &HashMap<u32, Held>,
    ) -> Result<String, String> {
        let d = (self.lookup)(c).ok_or_else(|| format!("{c}: no IR"))?;
        let Decl::Fdecl {
            params, ty: rty, ..
        } = &d
        else {
            return Err(format!("{c}: an extern"));
        };
        if !(self.is_constant)(c) || crate::calls::constants::compiler_made(&c.mangle("l_")) {
            self.called_now.insert(c.clone());
        }
        if params.len() != args.len() {
            return Err(format!("{c}: applied to {} arguments", args.len()));
        }
        let ret = rust_ty(rty).ok_or_else(|| format!("{c}: returns {rty:?}"))?;
        let sym = c.mangle("l_");
        let words: Vec<String> = sym
            .to_ascii_lowercase()
            .split('_')
            .filter(|w| !w.is_empty())
            .map(str::to_string)
            .collect();
        let ident = format!("call_{}", words.join("_"));
        let mut ps = Vec::new();
        let mut vs = Vec::new();
        for (i, (p, a)) in params.iter().zip(args).enumerate() {
            let (pt, v) = match (&p.ty, a) {
                // The world token: compiled code does not pass it (an IO function's C signature
                // has no parameter for it); its `EST.Out` result is an object like any other.
                (IrType::Void, _) => continue,
                (IrType::Erased, _) | (_, Arg::Erased) => (
                    "lean_obj::Obj".to_string(),
                    "lean_obj::Obj::boxed(0)".to_string(),
                ),
                (t, Arg::Var(y)) if is_obj(t) => match (p.borrow, held.get(y)) {
                    (true, Some(Held::Borrowed)) => {
                        ("&lean_obj::Obj".to_string(), format!("x_{y}"))
                    }
                    (true, Some(Held::Owned | Held::Captured)) => {
                        ("&lean_obj::Obj".to_string(), format!("&x_{y}"))
                    }
                    (false, Some(Held::Owned | Held::Borrowed | Held::Captured)) => {
                        ("lean_obj::Obj".to_string(), format!("x_{y}.clone()"))
                    }
                    _ => return Err(format!("{c}: argument x_{y}")),
                },
                (t, Arg::Var(y)) => match (rust_ty(t), held.get(y)) {
                    (Some(r), Some(Held::Scalar)) => (r.to_string(), format!("x_{y}")),
                    _ => return Err(format!("{c}: argument x_{y}")),
                },
            };
            ps.push(format!("a{i}: {pt}"));
            vs.push(v);
        }
        self.insert_pap(
            ident.clone(),
            format!("    fn {ident}({}) -> {ret} = {sym:?};\n", ps.join(", ")),
        );
        Ok(format!("{ident}({})", vs.join(", ")))
    }

    /// The Rust expression of the call `c args` of an auxiliary declaration: its straight-line
    /// body in a block, its parameters bound to the arguments.
    fn inline(
        &mut self,
        c: &Name,
        args: &[Arg],
        caller: &HashMap<u32, Held>,
    ) -> Result<String, String> {
        let d = (self.lookup)(c).ok_or_else(|| format!("{c}: no IR"))?;
        let Decl::Fdecl { params, body, .. } = &d else {
            return Err(format!("{c}: not a definition"));
        };
        if params.len() != args.len() || self.depth > 8 {
            return Err(format!("{c}: a call not inlined"));
        }
        let mut held = HashMap::new();
        let mut binds = Vec::new();
        for (p, a) in params.iter().zip(args) {
            let t = rust_ty(&p.ty).unwrap_or("lean_obj::Obj");
            let v = match a {
                Arg::Erased => "lean_obj::Obj::boxed(0)".to_string(),
                Arg::Var(x) => match caller.get(x) {
                    Some(Held::Owned | Held::Borrowed | Held::Captured) if is_obj(&p.ty) => {
                        format!("x_{x}.clone()")
                    }
                    Some(Held::Scalar) if !is_obj(&p.ty) => format!("x_{x}"),
                    _ => return Err(format!("{c}: argument x_{x}")),
                },
            };
            let h = if is_obj(&p.ty) || matches!(p.ty, IrType::Erased) {
                Held::Owned
            } else {
                Held::Scalar
            };
            held.insert(p.x, h);
            binds.push((format!("x_{}", p.x), t, v));
        }
        self.depth += 1;
        let tys = params.iter().map(|p| (p.x, p.ty.clone())).collect();
        // The callee's join points and constructors are its own.
        let jps = std::mem::take(&mut self.jps);
        let shapes = std::mem::replace(&mut self.shapes, ctor_shapes(body));
        let r = self.body(c, body, held, tys, HashMap::new());
        self.jps = jps;
        self.shapes = shapes;
        self.depth -= 1;
        let (lines, ret) = r?;
        // A large body (a loop, a specialization) is called through its symbol instead:
        // inlining it at every call site multiplies the code.
        if lines.iter().map(String::len).sum::<usize>() + ret.len() > 4000 {
            return Err(format!("{c}: too large to inline"));
        }
        // The callee's variables renamed apart from the caller's (`i<depth>_N`), so that no
        // caller variable reads as used through a callee's of the same number.
        let pre = format!("i{}_", self.depth + 1);
        let lines: Vec<String> = lines.iter().map(|l| rename_vars(l, &pre)).collect();
        let ret = rename_vars(&ret, &pre);
        let used: Vec<_> = binds
            .into_iter()
            .map(|(v, t, e)| (rename_vars(&v, &pre), t, e))
            .filter(|(v, _, _)| uses(&lines, &ret, v, usize::MAX))
            .collect();
        let bind = if used.is_empty() {
            String::new()
        } else {
            let vs: Vec<&str> = used.iter().map(|(v, _, _)| v.as_str()).collect();
            let ts: Vec<&str> = used.iter().map(|(_, t, _)| *t).collect();
            let es: Vec<&str> = used.iter().map(|(_, _, e)| e.as_str()).collect();
            // A tuple, so that every argument is read before a parameter shadows it.
            format!(
                "let ({},): ({},) = ({},); ",
                vs.join(", "),
                ts.join(", "),
                es.join(", ")
            )
        };
        Ok(format!("{{ {bind}{} {ret} }}", lines.join(" ")))
    }

    /// A straight-line body, or one ending in a `case` on a constructor's tag (an eliminator's):
    /// its statements and its result expression. `tys` are the variables' IR types; `sizes` the
    /// object field counts of the variables a `case` alternative matched (for `sproj`/`uproj`).
    fn body(
        &mut self,
        name: &Name,
        body: &FnBody,
        mut held: HashMap<u32, Held>,
        mut tys: HashMap<u32, IrType>,
        sizes: HashMap<u32, u32>,
    ) -> Result<(Vec<String>, String), String> {
        // The object fields of each constructor the body allocates (`sset`'s offsets count them).
        let mut ctor_objs: HashMap<u32, u32> = HashMap::new();
        let mut lines = Vec::new();
        let obj = |x: u32, held: &HashMap<u32, Held>| -> Result<String, String> {
            match held.get(&x) {
                Some(Held::Owned | Held::Borrowed | Held::Captured) => Ok(format!("x_{x}.clone()")),
                Some(Held::Scalar) => Err(format!("x_{x}: a scalar where an object goes")),
                None => Err(format!("x_{x}: not in scope")),
            }
        };
        let arg = |a: &Arg, held: &HashMap<u32, Held>| match a {
            Arg::Var(x) => obj(*x, held),
            Arg::Erased => Ok("lean_obj::Obj::boxed(0)".to_string()),
        };
        for i in &body.instrs {
            // An update of a value a join point captured: its own copy from here on (`make_mut`
            // then copies the shared cell, the value the same).
            if let Instr::Set(x, ..)
            | Instr::SetTag(x, _)
            | Instr::SSet(x, ..)
            | Instr::USet(x, ..) = i
            {
                if held.get(x) == Some(&Held::Captured) {
                    lines.push(format!("let mut x_{x} = x_{x}.clone();"));
                    held.insert(*x, Held::Owned);
                }
            }
            match i {
                Instr::Vdecl(x, ty, e) => {
                    let t = rust_ty(ty).ok_or_else(|| format!("{name}: a {ty:?} variable"))?;
                    let v = match e {
                        Expr::Ctor(info, _) if !info.is_ref() => {
                            format!("lean_obj::Obj::boxed({})", info.cidx)
                        }
                        // `isShared x` (the reset/reuse expansion's test): whether `x` has other
                        // references, so that an update in place happens only to an exclusive
                        // object.
                        Expr::IsShared(y) => {
                            let v = obj(*y, &held)?;
                            format!(
                                "u8::from(!{}.is_exclusive())",
                                v.trim_end_matches(".clone()")
                            )
                        }
                        // `reset x`: the token `reuse` builds in place of `x` when unshared;
                        // here `reuse` always builds anew, which is the same value.
                        Expr::Reset(_, _) => "lean_obj::Obj::boxed(0)".to_string(),
                        // `ST.Prim.Ref.get r` (`lean_st_ref_get`, the world erased): the cell's
                        // value.
                        Expr::Fap(c, args)
                            if c.to_string() == "ST.Prim.Ref.get"
                                && args.iter().filter(|a| matches!(a, Arg::Var(_))).count()
                                    == 1 =>
                        {
                            let Some(Arg::Var(r)) = args.iter().find(|a| matches!(a, Arg::Var(_)))
                            else {
                                unreachable!("one variable argument")
                            };
                            self.insert_pap(
                                "st_ref_get".to_string(),
                                "    fn st_ref_get(a0: &lean_obj::Obj) -> lean_obj::Obj = \"lean_st_ref_get\";\n"
                                    .to_string(),
                            );
                            let v = obj(*r, &held)?;
                            format!("st_ref_get(&{})", v.trim_end_matches(".clone()"))
                        }
                        Expr::Ctor(info, args) | Expr::Reuse(_, info, _, args) => {
                            if args.len() != info.size as usize {
                                return Err(format!(
                                    "{name}: {} built from other fields",
                                    info.name
                                ));
                            }
                            let fs: Vec<String> = args
                                .iter()
                                .map(|a| arg(a, &held))
                                .collect::<Result<_, _>>()?;
                            ctor_objs.insert(*x, info.size);
                            format!(
                                "lean_obj::Obj::new_ctor({}, [{}], {}).finish()",
                                info.cidx,
                                fs.join(", "),
                                8 * info.usize + info.ssize
                            )
                        }
                        Expr::Lit(LitVal::Num(n), _) => {
                            let n = n
                                .to_u64()
                                .ok_or_else(|| format!("{name}: a big number literal"))?;
                            match ty {
                                IrType::Tagged => format!("lean_obj::Obj::boxed({n})"),
                                IrType::Object | IrType::TObject => format!(
                                    "lean_obj::Value::into_obj(lean_obj::Nat::from_u64({n}))"
                                ),
                                _ => format!("{n}{t}"),
                            }
                        }
                        Expr::Lit(LitVal::Str(s), _) => {
                            format!("lean_obj::Value::into_obj(lean_obj::LString::new({s:?}))")
                        }
                        // A closed term or another nullary auxiliary declaration, built here;
                        // an environment constant is a global its module's initializer sets (an
                        // instance, a default).
                        Expr::Fap(c, args) if args.is_empty() => {
                            if is_closed(c) || !(self.is_constant)(c) {
                                self.closed(c)?
                            } else {
                                let sym = c.mangle("l_");
                                let v = format!("{}.get().clone()", global_ident(&sym));
                                self.insert_global(sym);
                                v
                            }
                        }
                        // A closure over a compiled function (its boxed version when it has
                        // one, as compiled code allocates it), over the arguments given.
                        Expr::Pap(c, args) => {
                            let d = (self.lookup)(c).ok_or_else(|| format!("{c}: no IR"))?;
                            let Decl::Fdecl { params, ty, .. } = &d else {
                                return Err(format!("{c}: not a definition"));
                            };
                            if !(self.is_constant)(c)
                                || crate::calls::constants::compiler_made(&c.mangle("l_"))
                            {
                                self.called_now.insert(c.clone());
                            }
                            let sym = c.mangle("l_");
                            // `requiresBoxedVersion` (LCNF/ExplicitBoxing.lean): a scalar result,
                            // a scalar, borrowed or `void` parameter, or more than
                            // `closureMaxArgs` of them; an erased parameter is boxed already.
                            let boxed = params.len() > 16
                                || (!params.is_empty()
                                    && (ty.is_scalar()
                                        || params.iter().any(|p| {
                                            p.ty.is_scalar() || p.borrow || p.ty == IrType::Void
                                        })));
                            let target = if boxed { format!("{sym}___boxed") } else { sym };
                            // Snake case: one underscore between words.
                            let words: Vec<String> = target
                                .to_ascii_lowercase()
                                .split('_')
                                .filter(|w| !w.is_empty())
                                .map(str::to_string)
                                .collect();
                            let ident = format!("pap_{}_{}", words.join("_"), args.len());
                            let ps: Vec<String> = (0..args.len())
                                .map(|i| format!("a{i}: lean_obj::Obj"))
                                .collect();
                            self.insert_pap(
                                ident.clone(),
                                format!(
                                    "    pap fn {ident}({}) -> lean_obj::closure::Closure = {target:?} / {};\n",
                                    ps.join(", "),
                                    params.len()
                                ),
                            );
                            let vs: Vec<String> = args
                                .iter()
                                .map(|a| arg(a, &held))
                                .collect::<Result<_, _>>()?;
                            format!("lean_obj::Value::into_obj({ident}({}))", vs.join(", "))
                        }
                        // A runtime primitive the compiler calls through `lean.h` (no symbol
                        // to import): its Rust form.
                        Expr::Fap(c, args) if prim(&c.to_string(), args, &held).is_some() => {
                            prim(&c.to_string(), args, &held).expect("a primitive")?
                        }
                        // One of lean.h's primitives or runtime entries the generator's table
                        // writes as `lean_obj::lean_h` calls.
                        Expr::Fap(c, args) if prim_more(&c.to_string(), args, &held).is_some() => {
                            prim_more(&c.to_string(), args, &held).expect("a primitive")?
                        }
                        // A call of another declaration's compiled function (not an extern):
                        // its C symbol, imported with its IR signature (a borrowed parameter
                        // by reference, an erased one `box(0)`).
                        Expr::Fap(c, args)
                            if (self.is_constant)(c)
                                && !args.is_empty()
                                && !matches!(
                                    c.to_string().as_str(),
                                    "Array.mkEmpty"
                                        | "Array.emptyWithCapacity"
                                        | "Array.replicate"
                                        | "Array.push"
                                        | "Task.pure"
                                        | "Int.ofNat"
                                ) =>
                        {
                            self.call_by_symbol(c, args, &held)?
                        }
                        // A call of an auxiliary declaration (`default._redArg inst`), not an
                        // environment constant: closed when its arguments are all erased, else
                        // its straight-line body inline over the arguments, else (a recursive
                        // one, a body with control flow) its compiled function by symbol.
                        Expr::Fap(c, args) if !(self.is_constant)(c) => {
                            let closed = if args.iter().all(|a| matches!(a, Arg::Erased)) {
                                self.closed(c).ok()
                            } else {
                                None
                            };
                            match closed {
                                Some(v) => v,
                                None => {
                                    // A failed inline leaves none of the statics it built.
                                    let point = self.checkpoint();
                                    let called = self.called_now.clone();
                                    match self.inline(c, args, &held) {
                                        Ok(v) => v,
                                        Err(_) => {
                                            self.rollback(point);
                                            self.called_now = called;
                                            self.call_by_symbol(c, args, &held)?
                                        }
                                    }
                                }
                            }
                        }
                        // A few runtime externs (`Array.replicate`, `Array.push`, `Task.pure`).
                        Expr::Fap(c, args)
                            if matches!(
                                c.to_string().as_str(),
                                "Array.replicate" | "Array.push" | "Task.pure" | "Int.ofNat"
                            ) =>
                        {
                            let vs: Vec<String> = args
                                .iter()
                                .map(|a| arg(a, &held))
                                .collect::<Result<_, _>>()?;
                            match (c.to_string().as_str(), &vs[..]) {
                                ("Array.replicate", [_, n, v]) => format!(
                                    "lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::replicate(<lean_obj::Nat as lean_obj::Value>::cast_ref(&{n}).to_u64().expect(\"a small size\") as usize, {v}))"
                                ),
                                ("Array.push", [_, a, v]) => format!(
                                    "lean_obj::Value::into_obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj({a}).push({v}))"
                                ),
                                ("Task.pure", [_, v]) => format!(
                                    "lean_obj::Value::into_obj(lean_obj::LTask::<lean_obj::Obj>::pure({v}))"
                                ),
                                ("Int.ofNat", [n]) => format!(
                                    "lean_obj::Value::into_obj(lean_obj::Int::of_nat(<lean_obj::Nat as lean_obj::Value>::cast_ref(&{n})))"
                                ),
                                _ => {
                                    return Err(format!(
                                        "{name}: {c} applied to {} arguments",
                                        vs.len()
                                    ));
                                }
                            }
                        }
                        // `#[]` of any capacity (`Array.mkEmpty ◾ 0`).
                        Expr::Fap(c, args)
                            if matches!(
                                c.to_string().as_str(),
                                "Array.mkEmpty" | "Array.emptyWithCapacity"
                            ) && args.len() == 2 =>
                        {
                            "lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new())"
                                .to_string()
                        }
                        Expr::Box(_, y) if held.get(y) == Some(&Held::Scalar) => {
                            match tys.get(y) {
                                // A `UInt64`, `USize` or `Float` boxes in a constructor object.
                                Some(st @ (IrType::UInt64 | IrType::USize | IrType::Float)) => {
                                    let r = rust_ty(st).unwrap_or("u64");
                                    format!(
                                        "lean_obj::Value::into_obj(<lean_types::Boxed<{r}> as lean_types::BoxedApi<{r}>>::new(x_{y}))"
                                    )
                                }
                                _ => format!("lean_obj::Obj::boxed(x_{y} as usize)"),
                            }
                        }
                        Expr::Unbox(y) if is_obj(tys.get(y).unwrap_or(&IrType::Object)) => {
                            format!(
                                "<lean_types::Boxed<{t}> as lean_types::BoxedApi<{t}>>::get(<lean_types::Boxed<{t}> as lean_obj::Value>::cast_ref(&{}))",
                                obj(*y, &held)?
                            )
                        }
                        // A field of the constructor a `case` alternative matched.
                        Expr::Proj(i, y) => format!(
                            "{}.ctor().expect(\"a constructor\").field({i}).clone()",
                            obj(*y, &held)?.trim_end_matches(".clone()")
                        ),
                        // A scalar field of the constructor a `case` alternative matched: its
                        // offset past that constructor's object fields, read off the object at
                        // run time in a default alternative covering constructors of several
                        // layouts (`n` counts the object and `usize` fields before it).
                        Expr::UProj(i, y) => match sizes.get(y) {
                            Some(s) => {
                                format!("x_{y}.ctor().expect(\"a constructor\").usize({})", i - s)
                            }
                            None => format!(
                                "{{ let c = x_{y}.ctor().expect(\"a constructor\"); c.usize({i} - c.num_objs()) }}"
                            ),
                        },
                        Expr::SProj(n, off, y) => {
                            let read = match ty {
                                IrType::UInt8 => "u8",
                                IrType::UInt16 => "u16",
                                IrType::UInt32 => "u32",
                                IrType::UInt64 => "u64",
                                IrType::Float => "f64",
                                IrType::Float32 => "f32",
                                _ => return Err(format!("{name}: sproj of a {ty:?}")),
                            };
                            match sizes.get(y) {
                                Some(s) => format!(
                                    "x_{y}.ctor().expect(\"a constructor\").{read}({})",
                                    8 * (n - s) + off
                                ),
                                None => format!(
                                    "{{ let c = x_{y}.ctor().expect(\"a constructor\"); c.{read}(8 * ({n} - c.num_objs()) + {off}) }}"
                                ),
                            }
                        }
                        // A closure applied (`lean_apply_n`), its arguments owned.
                        Expr::Ap(f, args) => {
                            let vs: Vec<String> = args
                                .iter()
                                .map(|a| arg(a, &held))
                                .collect::<Result<_, _>>()?;
                            format!(
                                "<lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&{}).apply(vec![{}])",
                                obj(*f, &held)?,
                                vs.join(", ")
                            )
                        }
                        e => return Err(format!("{name}: {e:?}")),
                    };
                    let h = if is_obj(ty) {
                        Held::Owned
                    } else {
                        Held::Scalar
                    };
                    held.insert(*x, h);
                    tys.insert(*x, ty.clone());
                    let m = if updates(body, *x) { "mut " } else { "" };
                    lines.push(format!("let {m}x_{x}: {t} = {v};"));
                }
                Instr::SSet(x, n, off, y, ty) => {
                    let set = match ty {
                        IrType::UInt8 => "set_u8",
                        IrType::UInt16 => "set_u16",
                        IrType::UInt32 => "set_u32",
                        IrType::UInt64 => "set_u64",
                        IrType::Float => "set_f64",
                        IrType::Float32 => "set_f32",
                        _ => return Err(format!("{name}: sset of a {ty:?}")),
                    };
                    match ctor_objs.get(x) {
                        Some(objs) => {
                            let at = 8 * (n - objs) + off;
                            lines.push(format!(
                                "x_{x}.make_mut().expect(\"a new constructor\").{set}({at}, x_{y});"
                            ));
                        }
                        // A reused cell: its scalar area starts past its own object fields.
                        None if held.get(x) == Some(&Held::Owned) => {
                            lines.push(format!(
                                "{{ let objs = x_{x}.ctor().expect(\"a constructor\").num_objs(); x_{x}.make_mut().expect(\"a constructor\").{set}(8 * ({n} - objs) + {off}, x_{y}); }}"
                            ));
                        }
                        None => return Err(format!("{name}: sset on a value not built here")),
                    }
                }
                // `set x[i] := y` and `setTag x t` (the reset/reuse expansion's update of an
                // exclusive object; `make_mut` copies a shared one).
                Instr::Set(x, i, a) if held.get(x) == Some(&Held::Owned) => {
                    lines.push(format!(
                        "x_{x}.make_mut().expect(\"a constructor\").set({i}, {});",
                        arg(a, &held)?
                    ));
                }
                Instr::SetTag(x, t) if held.get(x) == Some(&Held::Owned) => {
                    // The constructor the cell is reused for: the one of tag `t` the expansion
                    // allocates when the cell is shared (its layout, which `set_tag` checks
                    // against the cell's).
                    let shapes: Vec<&(usize, usize)> = self
                        .shapes
                        .get(t)
                        .map(|s| s.iter().collect())
                        .unwrap_or_default();
                    match shapes[..] {
                        [] => {
                            return Err(format!("{name}: setTag {t} of no constructor shape"));
                        }
                        [(objs, scalars)] => lines.push(format!(
                            "x_{x}.make_mut().expect(\"a constructor\").set_tag({t}, {objs}, {scalars});"
                        )),
                        // Constructors of several types share the tag: the cell's own layout,
                        // which must be one of theirs.
                        _ => {
                            let cands: Vec<String> =
                                shapes.iter().map(|(o, s)| format!("({o}, {s})")).collect();
                            lines.push(format!(
                                "{{ let c = x_{x}.ctor().expect(\"a constructor\"); let shape = (c.num_objs(), c.scalar_size()); assert!([{}].contains(&shape), \"a reused cell of another layout\"); x_{x}.make_mut().expect(\"a constructor\").set_tag({t}, shape.0, shape.1); }}",
                                cands.join(", ")
                            ));
                        }
                    }
                }
                Instr::Set(x, ..) | Instr::SetTag(x, _) => {
                    return Err(format!("{name}: an update of x_{x}, not owned here"));
                }
                // `del x`: the object freed without its fields (they moved); Rust's drop.
                Instr::Del(_) => {}
                // `jdecl j ps := b`: a closure over the body's locals (read by reference),
                // applied by `jmp j`.
                Instr::Jdecl(j, ps, jb) => {
                    let mut h: HashMap<u32, Held> = held
                        .iter()
                        .map(|(k, v)| {
                            (
                                *k,
                                if *v == Held::Owned {
                                    Held::Captured
                                } else {
                                    *v
                                },
                            )
                        })
                        .collect();
                    let mut t = tys.clone();
                    let mut sig = Vec::new();
                    for p in ps {
                        let rt = rust_ty(&p.ty)
                            .ok_or_else(|| format!("{name}: a {:?} join point parameter", p.ty))?;
                        h.insert(
                            p.x,
                            if is_obj(&p.ty) {
                                Held::Owned
                            } else {
                                Held::Scalar
                            },
                        );
                        t.insert(p.x, p.ty.clone());
                        sig.push((p.x, rt));
                    }
                    let (ls, r) = self.body(name, jb, h, t, sizes.clone())?;
                    let sig: Vec<String> = sig
                        .into_iter()
                        .map(|(x, rt)| {
                            let v = format!("x_{x}");
                            let m = if updates(jb, x) { "mut " } else { "" };
                            if uses(&ls, &r, &v, usize::MAX) {
                                format!("{m}{v}: {rt}")
                            } else {
                                format!("_{v}: {rt}")
                            }
                        })
                        .collect();
                    lines.push(format!(
                        "let jp_{j} = |{}| {{ {} {r} }};",
                        sig.join(", "),
                        ls.join(" ")
                    ));
                    self.jps
                        .insert(*j, ps.iter().map(|p| p.ty.clone()).collect());
                }
                // `uset x[i] := y`: `usize` field `i - size` of a constructor built here.
                Instr::USet(x, i, y) => {
                    let objs = *ctor_objs
                        .get(x)
                        .ok_or_else(|| format!("{name}: uset on a value not built here"))?;
                    lines.push(format!(
                        "x_{x}.make_mut().expect(\"a new constructor\").set_usize({}, x_{y});",
                        i - objs
                    ));
                }
                // Reference counts are Rust's: every use above clones.
                Instr::Inc { .. } | Instr::Dec { .. } => {}
            }
        }
        let ret = match &body.term {
            Terminal::Ret(Arg::Var(x)) => match held.get(x) {
                Some(Held::Owned) | Some(Held::Scalar) => format!("x_{x}"),
                Some(Held::Borrowed | Held::Captured) => format!("x_{x}.clone()"),
                None => return Err(format!("{name}: returns x_{x}, not in scope")),
            },
            Terminal::Ret(Arg::Erased) => "lean_obj::Obj::boxed(0)".into(),
            // A `case` on a constructor's tag (`lean_obj_tag`: an enumeration's boxed value, or
            // the object's tag): each alternative's body, the matched variable's field count
            // known in it.
            Terminal::Case { x, x_ty, alts, .. } => {
                let tag = if is_obj(x_ty) {
                    let v = obj(*x, &held)?;
                    let v = v.trim_end_matches(".clone()");
                    format!(
                        "{v}.unbox().unwrap_or_else(|| usize::from({v}.tag().expect(\"an object\")))"
                    )
                } else if held.get(x) == Some(&Held::Scalar) {
                    format!("x_{x} as usize")
                } else {
                    return Err(format!("{name}: a case on x_{x}"));
                };
                let mut arms = Vec::new();
                let mut default = false;
                for alt in alts {
                    let (pat, alt_sizes) = match alt {
                        Alt::Ctor(info, _) => {
                            let mut s = sizes.clone();
                            s.insert(*x, info.size);
                            (info.cidx.to_string(), s)
                        }
                        Alt::Default(_) => {
                            default = true;
                            // The one constructor the listed ones leave (the compiler makes
                            // the last alternative the default).
                            let listed: Vec<u32> = alts
                                .iter()
                                .filter_map(|a| match a {
                                    Alt::Ctor(i, _) => Some(i.cidx),
                                    Alt::Default(_) => None,
                                })
                                .collect();
                            let mut s = sizes.clone();
                            // The type, from a listed constructor's name (`tid` is `obj`).
                            let ty = alts.iter().find_map(|a| match a {
                                Alt::Ctor(i, _) => Some(i.name.prefix()),
                                Alt::Default(_) => None,
                            });
                            if let Some(all) = ty.and_then(|t| self.ctor_sizes.and_then(|f| f(&t)))
                            {
                                let left: Vec<&(u32, u32)> =
                                    all.iter().filter(|(c, _)| !listed.contains(c)).collect();
                                // Every constructor it covers has the same object fields
                                // (the scalar ones the projections read).
                                if let Some((_, n)) = left.first()
                                    && left.iter().all(|(_, m)| m == n)
                                {
                                    s.insert(*x, *n);
                                }
                            }
                            ("_".to_string(), s)
                        }
                    };
                    let (ls, r) =
                        self.body(name, alt.body(), held.clone(), tys.clone(), alt_sizes)?;
                    arms.push(format!("{pat} => {{ {} {r} }}", ls.join(" ")));
                }
                if !default {
                    arms.push("_ => unreachable!(\"a constructor the case lists\")".to_string());
                }
                format!("match {tag} {{ {} }}", arms.join(" "))
            }
            Terminal::Unreachable => "unreachable!(\"unreachable code\")".to_string(),
            // A jump to a join point declared above: its closure applied, an object argument a
            // new reference, a scalar one by value.
            Terminal::Jmp(j, args) => {
                let ps = self
                    .jps
                    .get(j)
                    .cloned()
                    .ok_or_else(|| format!("{name}: a jump to an undeclared join point"))?;
                let mut vs = Vec::new();
                for (p, a) in ps.iter().zip(args) {
                    vs.push(match (a, is_obj(p)) {
                        (Arg::Erased, _) => "lean_obj::Obj::boxed(0)".to_string(),
                        (Arg::Var(y), true) => obj(*y, &held)?,
                        (Arg::Var(y), false) if held.get(y) == Some(&Held::Scalar) => {
                            format!("x_{y}")
                        }
                        (Arg::Var(y), false) => return Err(format!("{name}: jump argument x_{y}")),
                    });
                }
                format!("jp_{j}({})", vs.join(", "))
            }
        };
        // A local nothing reads (`#[]`'s capacity) is `_x_N`.
        let counts = x_token_counts(&lines, &ret);
        let lines = lines
            .iter()
            .enumerate()
            .map(|(i, l)| {
                let decl = l
                    .strip_prefix("let ")
                    .map(|r| r.strip_prefix("mut ").unwrap_or(r));
                match decl.and_then(|r| r.split([':', ' ']).next()) {
                    Some(v)
                        if !(if is_x_token(v) {
                            uses_counted(&counts, &lines, v, i)
                        } else {
                            uses(&lines, &ret, v, i)
                        }) =>
                    {
                        l.replacen(v, &format!("_{v}"), 1)
                    }
                    _ => l.clone(),
                }
            })
            .collect();
        Ok((lines, ret))
    }

    /// `statics_block` restricted to what `code` (the crate's written functions) reads, directly
    /// or through another kept item: an entry the callee guard dropped leaves its closed terms,
    /// imports and constant reads unread, and an unread static is a warning (an unread import a
    /// stale symbol).
    pub fn statics_block_for(&self, code: &str) -> String {
        fn idents(s: &str, into: &mut std::collections::HashSet<String>) {
            for t in s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                if !t.is_empty() && !into.contains(t) {
                    into.insert(t.to_string());
                }
            }
        }
        fn fn_ident(t: &str) -> String {
            t.split_once("fn ")
                .map(|(_, r)| {
                    r.chars()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                        .collect()
                })
                .unwrap_or_default()
        }
        let mut seen = std::collections::HashSet::new();
        idents(code, &mut seen);
        let statics: Vec<(String, &String)> = self
            .statics
            .iter()
            .map(|(sym, t)| (closed_ident(sym), t))
            .collect();
        let paps: Vec<(String, &String)> = self.paps.values().map(|t| (fn_ident(t), t)).collect();
        let mut keep_s = vec![false; statics.len()];
        let mut keep_p = vec![false; paps.len()];
        loop {
            let mut changed = false;
            for (i, (id, t)) in statics.iter().enumerate() {
                if !keep_s[i] && seen.contains(id) {
                    keep_s[i] = true;
                    idents(t, &mut seen);
                    changed = true;
                }
            }
            for (i, (id, t)) in paps.iter().enumerate() {
                if !keep_p[i] && seen.contains(id) {
                    keep_p[i] = true;
                    idents(t, &mut seen);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut s: String = statics
            .iter()
            .zip(&keep_s)
            .filter(|(_, k)| **k)
            .map(|((_, t), _)| t.as_str())
            .collect();
        if keep_p.iter().any(|k| *k) {
            s.push_str("lean_obj::import! {\n");
            for ((_, t), _) in paps.iter().zip(&keep_p).filter(|(_, k)| **k) {
                s.push_str(t);
            }
            s.push_str("}\n");
        }
        let globals: Vec<&String> = self
            .globals
            .iter()
            .filter(|sym| seen.contains(&global_ident(sym)))
            .collect();
        if !globals.is_empty() {
            s.push_str("lean_obj::global! {\n");
            for sym in globals {
                let _ = writeln!(
                    s,
                    "    /// The constant `{sym}`.\n    pub static {}: lean_obj::Obj = {sym:?};",
                    global_ident(sym)
                );
            }
            s.push_str("}\n");
        }
        s
    }

    /// The statics of the crate's lambdas: the closed terms built here and the
    /// `lean_obj::global!` reads of the other constants.
    pub fn statics_block(&self) -> String {
        let mut s: String = self.statics.values().cloned().collect();
        if !self.paps.is_empty() {
            s.push_str("lean_obj::import! {\n");
            for p in self.paps.values() {
                s.push_str(p);
            }
            s.push_str("}\n");
        }
        if !self.globals.is_empty() {
            s.push_str("lean_obj::global! {\n");
            for sym in &self.globals {
                let _ = writeln!(
                    s,
                    "    /// The constant `{sym}`.\n    pub static {}: lean_obj::Obj = {sym:?};",
                    global_ident(sym)
                );
            }
            s.push_str("}\n");
        }
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_ir::types::{Alt, CtorInfo, DeclInfo, FnBody, LitObj, Param};

    fn fdecl(name: &str, params: Vec<Param>, instrs: Vec<Instr>, term: Terminal) -> Decl {
        Decl::Fdecl {
            name: Name::from_dotted(name),
            params,
            ty: IrType::Object,
            body: FnBody { instrs, term },
            info: DeclInfo::default(),
        }
    }

    fn decl(params: Vec<Param>, instrs: Vec<Instr>, term: Terminal) -> Decl {
        fdecl("Lean.instInhabitedX.default._lam_0", params, instrs, term)
    }

    fn p(x: u32, borrow: bool, ty: IrType) -> Param {
        Param { x, borrow, ty }
    }

    fn ctor(name: &str, cidx: u32, size: u32, ssize: u32) -> CtorInfo {
        CtorInfo {
            name: Name::from_dotted(name),
            cidx,
            size,
            usize: 0,
            ssize,
        }
    }

    /// spec 002 FR17, spec 004 DEC-7: the counted reads answer exactly what `uses` answers for every
    /// `x_<digits>` local (positive control: a read on another line counts, one inside a longer
    /// identifier or number does not), and a rolled-back translation leaves the tables as they
    /// were.
    #[test]
    fn counted_reads_and_rollback_match_the_copies_they_replace() {
        let lines: Vec<String> = [
            "let x_1 = f(x_2);",
            "let x_10 = x_1.clone();",
            "let y_x_3 = 1; let x_3a = x_4_y;",
            "let x_5 = 0;",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        let ret = "g(x_10, x_6)";
        let counts = super::x_token_counts(&lines, ret);
        for v in ["x_1", "x_2", "x_3", "x_4", "x_5", "x_6", "x_10", "x_7"] {
            for skip in [0, 1, 2, 3, usize::MAX] {
                assert_eq!(
                    super::uses_counted(&counts, &lines, v, skip),
                    super::uses(&lines, ret, v, skip),
                    "{v} skipping {skip}"
                );
            }
        }
        assert!(
            super::is_x_token("x_12") && !super::is_x_token("x_") && !super::is_x_token("jp_1")
        );
        let lookup = |_: &Name| -> Option<Decl> { None };
        let constant = |_: &Name| false;
        let mut l = super::Lams::new(&lookup, &constant);
        l.insert_static("a".into(), "1".into());
        let point = l.checkpoint();
        l.insert_static("a".into(), "2".into());
        l.insert_static("b".into(), "3".into());
        l.insert_pap("p".into(), "q".into());
        l.insert_global("g".into());
        l.rollback(point);
        assert_eq!(l.statics.get("a").map(String::as_str), Some("1"));
        assert!(!l.statics.contains_key("b") && l.paps.is_empty() && l.globals.is_empty());
    }

    /// spec 002 FR17: a derived default's closure `fun _ _ => throw default` in `EIO` is its IR:
    /// `EST.Out.error` of its closed `IO.userError`, which is built here from its own IR (a
    /// string literal under a constructor), not read from a global no module defines; the world
    /// parameter is dropped, the unread ones are `_x_N`.
    #[test]
    fn closure_returning_an_error_of_a_closed_term() {
        let closed1 = fdecl(
            "Lean.instInhabitedX.default._lam_0._closed_1",
            vec![],
            vec![
                Instr::Vdecl(
                    1,
                    IrType::Object,
                    Expr::Fap(
                        Name::from_dotted("Lean.instInhabitedX.default._lam_0._closed_0"),
                        vec![],
                    ),
                ),
                Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Ctor(ctor("IO.Error.userError", 18, 1, 0), vec![Arg::Var(1)]),
                ),
            ],
            Terminal::Ret(Arg::Var(2)),
        );
        let closed0 = fdecl(
            "Lean.instInhabitedX.default._lam_0._closed_0",
            vec![],
            vec![Instr::Vdecl(
                1,
                IrType::Object,
                Expr::Lit(LitVal::Str("oops".into()), LitObj(0)),
            )],
            Terminal::Ret(Arg::Var(1)),
        );
        let lookup = move |n: &Name| {
            [closed0.clone(), closed1.clone()]
                .into_iter()
                .find(|d| matches!(d, Decl::Fdecl { name, .. } if name == n))
        };
        let constant = |_: &Name| true;
        let mut lams = Lams::new(&lookup, &constant);
        let d = decl(
            vec![
                p(1, true, IrType::Object),
                p(2, true, IrType::Object),
                p(3, false, IrType::Void),
            ],
            vec![
                Instr::Vdecl(
                    4,
                    IrType::TObject,
                    Expr::Fap(
                        Name::from_dotted("Lean.instInhabitedX.default._lam_0._closed_1"),
                        vec![],
                    ),
                ),
                Instr::Inc {
                    x: 4,
                    n: 1,
                    check: true,
                    persistent: false,
                },
                Instr::Vdecl(
                    5,
                    IrType::Object,
                    Expr::Ctor(ctor("EST.Out.error", 1, 1, 0), vec![Arg::Var(4)]),
                ),
            ],
            Terminal::Ret(Arg::Var(5)),
        );
        let src = lams.lambda_fn(&d, "x_lam_0", false).expect("straight-line");
        assert!(src.contains(
            "pub fn x_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj) -> lean_obj::Obj {"
        ));
        assert!(src.contains(
            "let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDX_DEFAULT___LAM__0___CLOSED__1.get().clone();"
        ));
        assert!(src.contains(
            "let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();"
        ));
        assert!(lams.globals.is_empty());
        let statics = lams.statics_block();
        assert!(statics.contains("static K_L_LEAN_INSTINHABITEDX_DEFAULT___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj>"));
        assert!(statics.contains("lean_obj::LString::new(\"oops\")"));
        assert!(statics.contains("lean_obj::Obj::new_ctor(18, [x_1.clone()], 0).finish()"));
    }

    /// spec 002 FR17: a structure with a scalar field (`Simp.Result`'s `cache := true`) is built,
    /// then its scalar set at the IR's offset past the object fields; a borrowed parameter that
    /// is returned is cloned; a constant that is no closed term is read from its global.
    #[test]
    fn closure_building_a_structure_with_a_scalar() {
        let lookup = |_: &Name| None;
        let constant = |_: &Name| true;
        let mut lams = Lams::new(&lookup, &constant);
        let d = decl(
            vec![p(1, false, IrType::Object)],
            vec![
                Instr::Vdecl(
                    2,
                    IrType::UInt8,
                    Expr::Lit(LitVal::Num(slean_ir::types::Nat::Small(1)), LitObj(0)),
                ),
                Instr::Vdecl(
                    3,
                    IrType::Object,
                    Expr::Ctor(
                        ctor("Lean.Meta.Simp.Result.mk", 0, 2, 1),
                        vec![Arg::Var(1), Arg::Erased],
                    ),
                ),
                Instr::SSet(3, 2, 0, 2, IrType::UInt8),
                Instr::Vdecl(
                    4,
                    IrType::Object,
                    Expr::Fap(
                        Name::from_dotted("Lean.instInhabitedMessageData.default"),
                        vec![],
                    ),
                ),
            ],
            Terminal::Ret(Arg::Var(3)),
        );
        let src = lams.lambda_fn(&d, "f", false).expect("straight-line");
        assert!(src.contains("let x_2: u8 = 1u8;"));
        assert!(src.contains("let mut x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), lean_obj::Obj::boxed(0)], 1).finish();"));
        assert!(src.contains("x_3.make_mut().expect(\"a new constructor\").set_u8(0, x_2);"));
        assert_eq!(
            lams.globals.iter().cloned().collect::<Vec<_>>(),
            ["l_Lean_instInhabitedMessageData_default"]
        );
        let identity = decl(
            vec![p(1, true, IrType::TObject), p(2, true, IrType::TObject)],
            vec![],
            Terminal::Ret(Arg::Var(1)),
        );
        let src = lams
            .lambda_fn(&identity, "g", false)
            .expect("straight-line");
        assert!(src.contains("    x_1.clone()\n}"));
    }

    /// spec 002 FR17: a `pap` names the boxed version only where Lean's `requiresBoxedVersion`
    /// does (a scalar, borrowed or `void` parameter): over a function of erased and object
    /// parameters (`Array.toJson`'s `α` and instance) it is the function itself, whose module
    /// may provide no boxed version once swapped.
    #[test]
    fn pap_of_a_function_with_an_erased_parameter_is_not_boxed() {
        let f = Decl::Fdecl {
            name: Name::from_dotted("Lean.f"),
            params: vec![p(1, false, IrType::Erased), p(2, false, IrType::Object)],
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![],
                term: Terminal::Ret(Arg::Var(2)),
            },
            info: DeclInfo::default(),
        };
        let lookup = move |n: &Name| (n == &Name::from_dotted("Lean.f")).then(|| f.clone());
        let constant = |_: &Name| true;
        let mut lams = Lams::new(&lookup, &constant);
        let g = decl(
            vec![p(1, false, IrType::Object)],
            vec![Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Pap(Name::from_dotted("Lean.f"), vec![Arg::Erased]),
            )],
            Terminal::Ret(Arg::Var(2)),
        );
        lams.lambda_fn(&g, "g", false).expect("a closure");
        let paps: String = lams.paps.values().cloned().collect();
        assert!(paps.contains("= \"l_Lean_f\" / 2"), "{paps}");
    }

    /// spec 002 FR17: a derived instance of a parametric type (`instInhabitedEnvExtension (σ)`)
    /// is its IR: its erased parameter has no Rust parameter, its result is generic for the
    /// glue's typed view, and the closed term it reads (over `default._redArg`, a nullary
    /// auxiliary declaration, not a constant) is built here, closures over compiled lambdas
    /// included (`pap` of the boxed version a world-token lambda has).
    #[test]
    fn parametric_instance_with_a_closure_field() {
        let lam = Decl::Fdecl {
            name: Name::from_dotted("Lean.instX.default._redArg._lam_0"),
            params: vec![p(1, false, IrType::Void)],
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![],
                term: Terminal::Ret(Arg::Erased),
            },
            info: DeclInfo::default(),
        };
        let red = fdecl(
            "Lean.instX.default._redArg",
            vec![],
            vec![
                Instr::Vdecl(
                    1,
                    IrType::Object,
                    Expr::Pap(
                        Name::from_dotted("Lean.instX.default._redArg._lam_0"),
                        vec![],
                    ),
                ),
                Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Ctor(ctor("Lean.X.mk", 0, 1, 0), vec![Arg::Var(1)]),
                ),
            ],
            Terminal::Ret(Arg::Var(2)),
        );
        let closed = fdecl(
            "Lean.instX.default._closed_0",
            vec![],
            vec![Instr::Vdecl(
                1,
                IrType::Object,
                Expr::Fap(Name::from_dotted("Lean.instX.default._redArg"), vec![]),
            )],
            Terminal::Ret(Arg::Var(1)),
        );
        let lookup = move |n: &Name| {
            [lam.clone(), red.clone(), closed.clone()]
                .into_iter()
                .find(|d| matches!(d, Decl::Fdecl { name, .. } if name == n))
        };
        let constant = |n: &Name| !n.to_string().contains("_redArg");
        let mut lams = Lams::new(&lookup, &constant);
        let inst = fdecl(
            "Lean.instX",
            vec![p(1, false, IrType::Erased)],
            vec![Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Fap(Name::from_dotted("Lean.instX.default._closed_0"), vec![]),
            )],
            Terminal::Ret(Arg::Var(2)),
        );
        let src = lams
            .lambda_fn(&inst, "inst_x", true)
            .expect("straight-line");
        assert!(src.contains("pub fn inst_x() -> lean_obj::Obj {"));
        let statics = lams.statics_block();
        assert!(statics.contains("static K_L_LEAN_INSTX_DEFAULT___REDARG:"));
        assert!(statics.contains("K_L_LEAN_INSTX_DEFAULT___REDARG.get().clone()"));
        assert!(statics.contains(
            "pap fn pap_l_lean_instx_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = \"l_Lean_instX_default___redArg___lam__0___boxed\" / 1;"
        ));
        assert!(lams.globals.is_empty());
    }

    /// The compiler's eliminator `T.ctorElim` (a `case` on the tag applying `k` to the matched
    /// constructor's fields, `k` itself for a nullary one) is its IR: its `_redArg` inlined
    /// over the arguments, a scalar field read at the IR's offset past the object fields and
    /// boxed, and an erased parameter dropped.
    /// spec 016 FR63: an eliminator whose `case` applies the continuation to object fields of the
    /// matched constructor (or returns it) is one `lean_elim!` invocation with the signature the
    /// translation writes; one reading a scalar field is translated.
    #[test]
    fn regular_eliminator_is_a_macro() {
        let red = fdecl(
            "Lean.T.ctorElim._redArg",
            vec![p(1, false, IrType::Object), p(2, false, IrType::Object)],
            vec![],
            Terminal::Case {
                tid: Name::from_dotted("Lean.T"),
                x: 1,
                x_ty: IrType::Object,
                alts: vec![
                    Alt::Ctor(
                        ctor("Lean.T.a", 0, 2, 0),
                        FnBody {
                            instrs: vec![
                                Instr::Vdecl(3, IrType::Object, Expr::Proj(0, 1)),
                                Instr::Vdecl(4, IrType::Object, Expr::Proj(1, 1)),
                                Instr::Vdecl(
                                    5,
                                    IrType::Object,
                                    Expr::Ap(2, vec![Arg::Var(4), Arg::Var(3)]),
                                ),
                            ],
                            term: Terminal::Ret(Arg::Var(5)),
                        },
                    ),
                    Alt::Default(FnBody {
                        instrs: vec![],
                        term: Terminal::Ret(Arg::Var(2)),
                    }),
                ],
            },
        );
        let lookup = move |n: &Name| {
            [red.clone()]
                .into_iter()
                .find(|d| matches!(d, Decl::Fdecl { name, .. } if name == n))
        };
        let elim = fdecl(
            "Lean.T.ctorElim",
            vec![
                p(1, false, IrType::Erased),
                p(2, true, IrType::Object),
                p(3, false, IrType::Object),
                p(4, false, IrType::Object),
            ],
            vec![Instr::Vdecl(
                5,
                IrType::Object,
                Expr::Fap(
                    Name::from_dotted("Lean.T.ctorElim._redArg"),
                    vec![Arg::Var(3), Arg::Var(4)],
                ),
            )],
            Terminal::Ret(Arg::Var(5)),
        );
        let (src, red) = elim_macro(&elim, "t_ctor_elim", &lookup).expect("a regular eliminator");
        assert_eq!(red, Some(Name::from_dotted("Lean.T.ctorElim._redArg")));
        assert!(
            src.contains("pub fn t_ctor_elim<A2, A3, A4>(_x_2: &A2, x_3: A3, x_4: A4);"),
            "{src}"
        );
        assert!(src.contains("case x_3 owned, k x_4 owned;"), "{src}");
        assert!(src.contains("0 => (1, 0), _ => k"), "{src}");
    }

    #[test]
    fn eliminator_cases_on_the_tag() {
        let red = fdecl(
            "Lean.T.ctorElim._redArg",
            vec![p(1, false, IrType::Object), p(2, false, IrType::Object)],
            vec![],
            Terminal::Case {
                tid: Name::from_dotted("Lean.T"),
                x: 1,
                x_ty: IrType::Object,
                alts: vec![
                    Alt::Ctor(
                        ctor("Lean.T.a", 0, 1, 1),
                        FnBody {
                            instrs: vec![
                                Instr::Vdecl(3, IrType::Object, Expr::Proj(0, 1)),
                                Instr::Vdecl(4, IrType::UInt8, Expr::SProj(1, 0, 1)),
                                Instr::Vdecl(5, IrType::Object, Expr::Box(IrType::UInt8, 4)),
                                Instr::Vdecl(
                                    6,
                                    IrType::Object,
                                    Expr::Ap(2, vec![Arg::Var(3), Arg::Var(5)]),
                                ),
                            ],
                            term: Terminal::Ret(Arg::Var(6)),
                        },
                    ),
                    Alt::Default(FnBody {
                        instrs: vec![],
                        term: Terminal::Ret(Arg::Var(2)),
                    }),
                ],
            },
        );
        let lookup = move |n: &Name| {
            [red.clone()]
                .into_iter()
                .find(|d| matches!(d, Decl::Fdecl { name, .. } if name == n))
        };
        let constant = |n: &Name| !n.to_string().contains("_redArg");
        let mut lams = Lams::new(&lookup, &constant);
        let elim = fdecl(
            "Lean.T.ctorElim",
            vec![
                p(1, false, IrType::Erased),
                p(2, false, IrType::Object),
                p(3, false, IrType::Object),
                p(4, false, IrType::Object),
            ],
            vec![Instr::Vdecl(
                5,
                IrType::Object,
                Expr::Fap(
                    Name::from_dotted("Lean.T.ctorElim._redArg"),
                    vec![Arg::Var(3), Arg::Var(4)],
                ),
            )],
            Terminal::Ret(Arg::Var(5)),
        );
        // spec 016 FR63: a scalar field read and boxed, as the translation reads it.
        let (m, _) = elim_macro(&elim, "t_ctor_elim", &lookup).expect("an eliminator");
        assert!(m.contains("0 => ([o 0] [s u8 0]), _ => k"), "{m}");
        let src = lams
            .lambda_fn(&elim, "t_ctor_elim", true)
            .expect("translated");
        assert!(src.contains("pub fn t_ctor_elim<A2: lean_obj::Value, A3: lean_obj::Value, A4: lean_obj::Value>(_x_2: A2, x_3: A3, x_4: A4) -> lean_obj::Obj {"), "{src}");
        assert!(
            src.contains(
                "match i1_1.unbox().unwrap_or_else(|| usize::from(i1_1.tag().expect(\"an object\")))"
            ),
            "{src}"
        );
        assert!(
            src.contains("i1_1.ctor().expect(\"a constructor\").field(0).clone()"),
            "{src}"
        );
        assert!(
            src.contains("i1_1.ctor().expect(\"a constructor\").u8(0)"),
            "{src}"
        );
        assert!(src.contains("lean_obj::Obj::boxed(i1_4 as usize)"), "{src}");
        assert!(
            src.contains(".apply(vec![i1_3.clone(), i1_5.clone()])"),
            "{src}"
        );
        assert!(src.contains("_ => {  i1_2 }"), "{src}");
    }

    /// A call of another declaration's compiled function is its C symbol imported with the
    /// IR signature: a borrowed parameter by reference, an owned one a new reference, an
    /// erased one `box(0)`.
    #[test]
    fn closure_calling_a_compiled_function() {
        let g = fdecl(
            "Lean.g",
            vec![
                p(1, true, IrType::Object),
                p(2, false, IrType::Object),
                p(3, false, IrType::Erased),
            ],
            vec![],
            Terminal::Ret(Arg::Var(2)),
        );
        let lookup = move |n: &Name| {
            [g.clone()]
                .into_iter()
                .find(|d| matches!(d, Decl::Fdecl { name, .. } if name == n))
        };
        let constant = |_: &Name| true;
        let mut lams = Lams::new(&lookup, &constant);
        let lam = fdecl(
            "Lean.instInhabitedT.default._lam_0",
            vec![p(1, false, IrType::Object), p(2, true, IrType::Object)],
            vec![Instr::Vdecl(
                3,
                IrType::Object,
                Expr::Fap(
                    Name::from_dotted("Lean.g"),
                    vec![Arg::Var(1), Arg::Var(2), Arg::Erased],
                ),
            )],
            Terminal::Ret(Arg::Var(3)),
        );
        let src = lams.lambda_fn(&lam, "lam_0", false).expect("translated");
        assert!(
            src.contains("call_l_lean_g(&x_1, x_2.clone(), lean_obj::Obj::boxed(0))"),
            "{src}"
        );
        assert_eq!(
            lams.paps.get("call_l_lean_g").map(String::as_str),
            Some(
                "    fn call_l_lean_g(a0: &lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = \"l_Lean_g\";\n"
            )
        );
    }

    /// The reset/reuse expansion is its IR: `isShared` tests the object, a join point is a
    /// closure applied by `jmp`, and the exclusive branch updates the object in place (`set`,
    /// `setTag` through `make_mut`, a copy when shared) while the other builds anew.
    #[test]
    fn join_points_and_the_reuse_expansion() {
        let lookup = |_: &Name| None;
        let constant = |_: &Name| false;
        let mut lams = Lams::new(&lookup, &constant);
        let d = fdecl(
            "Lean.instInhabitedT.default._lam_0",
            vec![p(1, false, IrType::Object), p(2, false, IrType::Object)],
            vec![
                Instr::Vdecl(3, IrType::UInt8, Expr::IsShared(1)),
                Instr::Jdecl(
                    1,
                    vec![p(4, false, IrType::Object)],
                    FnBody {
                        instrs: vec![],
                        term: Terminal::Ret(Arg::Var(4)),
                    },
                ),
            ],
            Terminal::Case {
                tid: Name::from_dotted("obj"),
                x: 3,
                x_ty: IrType::UInt8,
                alts: vec![
                    Alt::Ctor(
                        ctor("Bool.false", 0, 0, 0),
                        FnBody {
                            instrs: vec![Instr::SetTag(1, 1), Instr::Set(1, 0, Arg::Var(2))],
                            term: Terminal::Jmp(1, vec![Arg::Var(1)]),
                        },
                    ),
                    Alt::Default(FnBody {
                        instrs: vec![Instr::Vdecl(
                            5,
                            IrType::Object,
                            Expr::Ctor(ctor("Except.ok", 1, 1, 0), vec![Arg::Var(2)]),
                        )],
                        term: Terminal::Jmp(1, vec![Arg::Var(5)]),
                    }),
                ],
            },
        );
        let src = lams.lambda_fn(&d, "lam_0", false).expect("translated");
        assert!(
            src.contains("pub fn lam_0(mut x_1: lean_obj::Obj, x_2: lean_obj::Obj)"),
            "{src}"
        );
        assert!(
            src.contains("let x_3: u8 = u8::from(!x_1.is_exclusive());"),
            "{src}"
        );
        assert!(
            src.contains("let jp_1 = |x_4: lean_obj::Obj| {  x_4 };"),
            "{src}"
        );
        assert!(
            src.contains("x_1.make_mut().expect(\"a constructor\").set_tag(1, 1, 0);"),
            "{src}"
        );
        assert!(
            src.contains("x_1.make_mut().expect(\"a constructor\").set(0, x_2.clone());"),
            "{src}"
        );
        assert!(src.contains("jp_1(x_1.clone())"), "{src}");
        assert!(src.contains("jp_1(x_5.clone())"), "{src}");
    }

    /// spec 002 FR17: a body calling a function with no IR, or reading a closed term with none, is
    /// refused (its lambda stays compiled) and records nothing.
    #[test]
    fn closure_with_a_call_is_refused() {
        let lookup = |_: &Name| None;
        let constant = |_: &Name| true;
        let mut lams = Lams::new(&lookup, &constant);
        let d = decl(
            vec![p(1, false, IrType::Object)],
            vec![Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Fap(Name::from_dotted("Lean.f"), vec![Arg::Var(1)]),
            )],
            Terminal::Ret(Arg::Var(2)),
        );
        assert!(lams.lambda_fn(&d, "f", false).is_err());
        let d = decl(
            vec![],
            vec![
                Instr::Vdecl(
                    1,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("Lean.g"), vec![]),
                ),
                Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("Lean.f._closed_0"), vec![]),
                ),
            ],
            Terminal::Ret(Arg::Var(2)),
        );
        assert!(lams.lambda_fn(&d, "h", false).is_err());
        assert!(lams.globals.is_empty() && lams.statics.is_empty());
    }

    /// spec 016 FR53: the runtime entries and `lean.h` primitives with no IR a derived body
    /// calls are the generator's `lean_obj::lean_h` calls: `String.decodeChar`
    /// (`lean_string_utf8_get_fast`), `ST.Prim.Ref.take` (types and world erased),
    /// `String.Pos.Raw.extract` (all borrowed) and `panicCore` (the instance borrowed, the
    /// message owned).
    #[test]
    fn closure_calling_runtime_primitives() {
        let lookup = |_: &Name| None;
        let constant = |_: &Name| true;
        let mut lams = Lams::new(&lookup, &constant);
        let fap = |f: &str, args: Vec<Arg>| Expr::Fap(Name::from_dotted(f), args);
        let mk = ctor("Prod.mk", 0, 2, 0);
        let lam = fdecl(
            "Lean.instInhabitedT.default._lam_0",
            vec![
                p(1, true, IrType::Object),
                p(2, true, IrType::TObject),
                p(3, true, IrType::TObject),
                p(4, true, IrType::Object),
                p(5, false, IrType::Object),
            ],
            vec![
                Instr::Vdecl(
                    6,
                    IrType::UInt32,
                    fap(
                        "String.decodeChar",
                        vec![Arg::Var(1), Arg::Var(2), Arg::Erased],
                    ),
                ),
                Instr::Vdecl(
                    7,
                    IrType::TObject,
                    fap(
                        "ST.Prim.Ref.take",
                        vec![Arg::Erased, Arg::Erased, Arg::Var(3), Arg::Erased],
                    ),
                ),
                Instr::Vdecl(
                    8,
                    IrType::Object,
                    fap(
                        "String.Pos.Raw.extract",
                        vec![Arg::Var(1), Arg::Var(2), Arg::Var(2)],
                    ),
                ),
                Instr::Vdecl(
                    9,
                    IrType::TObject,
                    fap("panicCore", vec![Arg::Erased, Arg::Var(4), Arg::Var(5)]),
                ),
                Instr::Vdecl(10, IrType::Object, Expr::Box(IrType::UInt32, 6)),
                Instr::Vdecl(
                    11,
                    IrType::Object,
                    Expr::Ctor(mk.clone(), vec![Arg::Var(10), Arg::Var(7)]),
                ),
                Instr::Vdecl(
                    12,
                    IrType::Object,
                    Expr::Ctor(mk, vec![Arg::Var(8), Arg::Var(9)]),
                ),
                Instr::Vdecl(
                    13,
                    IrType::Object,
                    Expr::Ctor(ctor("Prod.mk", 0, 2, 0), vec![Arg::Var(11), Arg::Var(12)]),
                ),
            ],
            Terminal::Ret(Arg::Var(13)),
        );
        let src = lams.lambda_fn(&lam, "lam_0", false).expect("translated");
        for call in [
            "lean_obj::lean_h::string_utf8_get_fast(<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1)), <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)))",
            "lean_obj::lean_h::st_ref_take(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3))",
            "lean_obj::lean_h::string_utf8_extract(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1), std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2), std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2))",
            "lean_obj::lean_h::panic_fn_borrowed(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4), <lean_obj::LString as lean_obj::Value>::from_obj(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5).clone()))",
        ] {
            assert!(src.contains(call), "{call}\nnot in\n{src}");
        }
        assert!(lams.paps.is_empty(), "nothing imported: {:?}", lams.paps);
    }

    /// spec 002 FR17: the compiler-made functions a written function calls are all recorded
    /// (the callee guard drops an entry whose callee has no provider), also when a nullary
    /// auxiliary declaration it reads turns out not to be a closed term and is read another
    /// way: `g._redArg`, called by symbol before `h ◾` (a scalar, so no closed term), stays in
    /// `called_now`.
    #[test]
    fn a_failed_closed_term_keeps_the_callees_recorded_before_it() {
        // Recursive, so never inlined: called by its symbol.
        let g = fdecl(
            "Lean.g._redArg",
            vec![p(1, false, IrType::Object)],
            vec![Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Fap(Name::from_dotted("Lean.g._redArg"), vec![Arg::Var(1)]),
            )],
            Terminal::Ret(Arg::Var(2)),
        );
        let h = Decl::Fdecl {
            name: Name::from_dotted("Lean.h"),
            params: vec![p(1, false, IrType::Erased)],
            ty: IrType::UInt8,
            body: FnBody {
                instrs: vec![Instr::Vdecl(
                    2,
                    IrType::UInt8,
                    Expr::Lit(LitVal::Num(slean_ir::types::Nat::Small(0)), LitObj(0)),
                )],
                term: Terminal::Ret(Arg::Var(2)),
            },
            info: DeclInfo::default(),
        };
        let lookup = move |n: &Name| {
            [g.clone(), h.clone()]
                .into_iter()
                .find(|d| matches!(d, Decl::Fdecl { name, .. } if name == n))
        };
        let constant = |_: &Name| false;
        let mut lams = Lams::new(&lookup, &constant);
        let f = fdecl(
            "Lean.instBEqT.beq._lam_0",
            vec![p(1, false, IrType::Object)],
            vec![
                Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("Lean.g._redArg"), vec![Arg::Var(1)]),
                ),
                Instr::Vdecl(
                    3,
                    IrType::UInt8,
                    Expr::Fap(Name::from_dotted("Lean.h"), vec![Arg::Erased]),
                ),
            ],
            Terminal::Ret(Arg::Var(2)),
        );
        let src = lams.lambda_fn(&f, "f", false).expect("translated");
        assert!(
            src.contains("call_l_lean_g___redarg") || src.contains("call_l_lean_g_redarg"),
            "{src}"
        );
        assert!(
            lams.called_now
                .contains(&Name::from_dotted("Lean.g._redArg")),
            "{:?}",
            lams.called_now
        );
    }

    /// spec 002 FR17: a body calling an IO function (a `void` world parameter, an `EST.Out`
    /// result) imports it without the world token, as its C signature has none, and reads its
    /// result through the IR's own `case` and projection: `EST.Out.ok v` (tag 0) gives `v`,
    /// `EST.Out.error e` (tag 1) is returned as is.
    #[test]
    fn closure_calling_an_io_function() {
        let io = fdecl(
            "Lean.ioF",
            vec![
                p(1, true, IrType::Object),
                p(2, false, IrType::Object),
                p(3, false, IrType::Void),
            ],
            vec![],
            Terminal::Ret(Arg::Var(2)),
        );
        let lookup = move |n: &Name| {
            [io.clone()]
                .into_iter()
                .find(|d| matches!(d, Decl::Fdecl { name, .. } if name == n))
        };
        let constant = |_: &Name| true;
        let mut lams = Lams::new(&lookup, &constant);
        let ok = ctor("EST.Out.ok", 0, 1, 0);
        let lam = fdecl(
            "Lean.instInhabitedT.default._lam_0",
            vec![
                p(1, true, IrType::Object),
                p(2, false, IrType::Object),
                p(3, false, IrType::Void),
            ],
            vec![Instr::Vdecl(
                4,
                IrType::Object,
                Expr::Fap(
                    Name::from_dotted("Lean.ioF"),
                    vec![Arg::Var(1), Arg::Var(2), Arg::Erased],
                ),
            )],
            Terminal::Case {
                tid: Name::from_dotted("EST.Out"),
                x: 4,
                x_ty: IrType::Object,
                alts: vec![
                    Alt::Ctor(
                        ok.clone(),
                        FnBody {
                            instrs: vec![
                                Instr::Vdecl(5, IrType::Object, Expr::Proj(0, 4)),
                                Instr::Vdecl(6, IrType::Object, Expr::Ctor(ok, vec![Arg::Var(5)])),
                            ],
                            term: Terminal::Ret(Arg::Var(6)),
                        },
                    ),
                    Alt::Default(FnBody {
                        instrs: vec![],
                        term: Terminal::Ret(Arg::Var(4)),
                    }),
                ],
            },
        );
        let src = lams.lambda_fn(&lam, "lam_0", false).expect("translated");
        assert!(
            src.contains("pub fn lam_0(x_1: &lean_obj::Obj, x_2: lean_obj::Obj) -> lean_obj::Obj"),
            "{src}"
        );
        assert!(src.contains("call_l_lean_iof(x_1, x_2.clone())"), "{src}");
        assert_eq!(
            lams.paps.get("call_l_lean_iof").map(String::as_str),
            Some(
                "    fn call_l_lean_iof(a0: &lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = \"l_Lean_ioF\";\n"
            )
        );
    }

    /// spec 016 FR53: `String.Pos.next` (`lean_string_utf8_next_fast`, the proof erased) and
    /// `Array.propagateMark` (the types erased, the first array borrowed, the second owned) are
    /// the generator's `lean_obj::lean_h` calls.
    #[test]
    fn closure_calling_pos_next_and_propagate_mark() {
        let lookup = |_: &Name| None;
        let constant = |_: &Name| true;
        let mut lams = Lams::new(&lookup, &constant);
        let fap = |f: &str, args: Vec<Arg>| Expr::Fap(Name::from_dotted(f), args);
        let lam = fdecl(
            "Lean.instInhabitedU.default._lam_0",
            vec![
                p(1, true, IrType::Object),
                p(2, true, IrType::TObject),
                p(3, true, IrType::Object),
                p(4, false, IrType::Object),
            ],
            vec![
                Instr::Vdecl(
                    5,
                    IrType::Tagged,
                    fap(
                        "String.Pos.next",
                        vec![Arg::Var(1), Arg::Var(2), Arg::Erased],
                    ),
                ),
                Instr::Vdecl(
                    6,
                    IrType::Object,
                    fap(
                        "Array.propagateMark",
                        vec![Arg::Erased, Arg::Erased, Arg::Var(3), Arg::Var(4)],
                    ),
                ),
                Instr::Vdecl(
                    7,
                    IrType::Object,
                    Expr::Ctor(ctor("Prod.mk", 0, 2, 0), vec![Arg::Var(5), Arg::Var(6)]),
                ),
            ],
            Terminal::Ret(Arg::Var(7)),
        );
        let src = lams.lambda_fn(&lam, "lam_0", false).expect("translated");
        for call in [
            "lean_obj::lean_h::string_utf8_next_fast(<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1)), <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)))",
            "lean_obj::lean_h::array_propagate_mark(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3), std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4).clone())",
        ] {
            assert!(src.contains(call), "{call}\nnot in\n{src}");
        }
        assert!(lams.paps.is_empty(), "nothing imported: {:?}", lams.paps);
    }
}
