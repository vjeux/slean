//! spec 015 FR121: the C functions of Lean's runtime that the interpreter calls with the values that its slots have.
//!
//! The interpreter enters native code through a function's boxed version, which takes an object for each argument. `UInt64.add` in a frame is
//! two words there, and three new objects on the way through `l_UInt64_add___boxed`; of `Array.ugetBorrowed` even the array is counted up and
//! down for it. Most of what an interpreted loop calls is such a small function. (Lean 4.37.0's own interpreter works 34 of them out by itself:
//! `g_prims` in `src/library/ir_interpreter.cpp`.)
//!
//! What is called here is the runtime's own function, one text for both crates (`lean_inline.rs`) or a call into the runtime. Whether a
//! declaration is the C function that it names, [`crate::native`] says, as for compiled code.

use crate::abi::{self, Obj};
use crate::c_fn::{ArrayOp, CFn, NatOp, StringOp, Word, WordOp};
use crate::code::{Ty, ty};
use crate::types::{ExternEntry, IrType, Param};

/// A C function on slot values: an object is its address, a number its bits.
#[derive(Clone, Copy, Debug)]
enum Called {
    F1(unsafe fn(u64) -> u64),
    F2(unsafe fn(u64, u64) -> u64),
    F3(unsafe fn(u64, u64, u64) -> u64),
}

/// The call that an extern of a C function is ([`of`]).
#[derive(Clone, Copy, Debug)]
pub struct OnValues {
    called: Called,
    /// Which parameters of the declaration the C function has, in its order: `lean_array_uget` none for the elements' type.
    places: [u8; 3],
}

impl OnValues {
    /// The result, as a slot has it, of a call whose `i`th argument, by the declaration, is `arg(i)`.
    ///
    /// # Safety
    /// The arguments are values of the declaration's types that the C function may be given: live objects, borrowed or owned as the declaration
    /// says, an index in bounds where it doesn't look.
    #[inline(always)]
    pub unsafe fn call(&self, arg: impl Fn(usize) -> u64) -> u64 {
        let [a, b, c] = self.places.map(usize::from);
        // SAFETY: the caller's; the places are parameters of the C function's types ([`of`]).
        unsafe {
            match self.called {
                Called::F1(f) => f(arg(a)),
                Called::F2(f) => f(arg(a), arg(b)),
                Called::F3(f) => f(arg(a), arg(b), arg(c)),
            }
        }
    }
}

/// How an extern of these parameters, this result and these entries is called on slot values, if it is the C function that it names; `None`
/// where the interpreter calls that by its boxed version. (The C function's types have to be the declaration's: anybody may name one.)
pub fn of(params: &[Param], result: &IrType, ext: &[ExternEntry]) -> Option<OnValues> {
    let Some(ExternEntry::Standard(_, symbol)) = crate::jit::c_extern_entry(ext) else {
        return None;
    };
    let (called, types, gives) = function(CFn::of(symbol)?)?;
    let mut places = [0; 3];
    let mut has = 0;
    for (i, p) in params.iter().enumerate() {
        // (as Lean's C backend calls an extern: `emitSimpleExternalCall`)
        if matches!(p.ty, IrType::Erased | IrType::Void) {
            continue;
        }
        if types.get(has) != Some(&ty(&p.ty).ok()?) {
            return None;
        }
        places[has] = u8::try_from(i).ok()?;
        has += 1;
    }
    (has == types.len() && gives == ty(result).ok()?).then_some(OnValues { called, places })
}

/// A type that a parameter or a result has in Rust, as a slot has its values.
trait Slot {
    const TY: Ty;
    fn of(v: u64) -> Self;
    fn to(self) -> u64;
}

macro_rules! slots {
    ($($t:ty: $ty:ident)*) => {$(
        impl Slot for $t {
            const TY: Ty = Ty::$ty;
            #[inline(always)]
            fn of(v: u64) -> $t {
                v as $t
            }
            #[inline(always)]
            fn to(self) -> u64 {
                self as u64
            }
        }
    )*};
}
slots! { u8: U8  u64: U64  usize: USize  Obj: Obj }

/// The function `f` of `abi` on slot values, with its types.
macro_rules! on {
    ($n:ident $f:ident($($a:ident: $t:ty),*) -> $r:ty) => {{
        /// # Safety
        /// The function's own contract.
        unsafe fn call($($a: u64),*) -> u64 {
            // SAFETY: the caller's. (On numbers alone there's none.)
            #[allow(unused_unsafe)]
            let r: $r = unsafe { abi::$f($(<$t>::of($a)),*) };
            r.to()
        }
        const TYPES: &[Ty] = &[$(<$t>::TY),*];
        (Called::$n(call), TYPES, <$r>::TY)
    }};
}

/// The C function `f` on slot values, with the types of its parameters and of its result.
fn function(f: CFn) -> Option<(Called, &'static [Ty], Ty)> {
    Some(match f {
        CFn::Word(Word::U64, op) => match op {
            WordOp::Add => on!(F2 lean_uint64_add(a: u64, b: u64) -> u64),
            WordOp::Sub => on!(F2 lean_uint64_sub(a: u64, b: u64) -> u64),
            WordOp::Mul => on!(F2 lean_uint64_mul(a: u64, b: u64) -> u64),
            WordOp::Div => on!(F2 lean_uint64_div(a: u64, b: u64) -> u64),
            WordOp::Mod => on!(F2 lean_uint64_mod(a: u64, b: u64) -> u64),
            WordOp::Land => on!(F2 lean_uint64_land(a: u64, b: u64) -> u64),
            WordOp::Lor => on!(F2 lean_uint64_lor(a: u64, b: u64) -> u64),
            WordOp::Xor => on!(F2 lean_uint64_xor(a: u64, b: u64) -> u64),
            WordOp::Shl => on!(F2 lean_uint64_shift_left(a: u64, b: u64) -> u64),
            WordOp::Shr => on!(F2 lean_uint64_shift_right(a: u64, b: u64) -> u64),
            WordOp::DecEq => on!(F2 lean_uint64_dec_eq(a: u64, b: u64) -> u8),
            WordOp::DecLt => on!(F2 lean_uint64_dec_lt(a: u64, b: u64) -> u8),
            WordOp::DecLe => on!(F2 lean_uint64_dec_le(a: u64, b: u64) -> u8),
            _ => return None,
        },
        CFn::Word(Word::Usize, op) => match op {
            WordOp::Add => on!(F2 lean_usize_add(a: usize, b: usize) -> usize),
            WordOp::Sub => on!(F2 lean_usize_sub(a: usize, b: usize) -> usize),
            WordOp::Mul => on!(F2 lean_usize_mul(a: usize, b: usize) -> usize),
            WordOp::Div => on!(F2 lean_usize_div(a: usize, b: usize) -> usize),
            WordOp::Mod => on!(F2 lean_usize_mod(a: usize, b: usize) -> usize),
            WordOp::Land => on!(F2 lean_usize_land(a: usize, b: usize) -> usize),
            WordOp::Lor => on!(F2 lean_usize_lor(a: usize, b: usize) -> usize),
            WordOp::Xor => on!(F2 lean_usize_xor(a: usize, b: usize) -> usize),
            WordOp::Shl => on!(F2 lean_usize_shift_left(a: usize, b: usize) -> usize),
            WordOp::Shr => on!(F2 lean_usize_shift_right(a: usize, b: usize) -> usize),
            WordOp::DecEq => on!(F2 lean_usize_dec_eq(a: usize, b: usize) -> u8),
            WordOp::DecLt => on!(F2 lean_usize_dec_lt(a: usize, b: usize) -> u8),
            WordOp::DecLe => on!(F2 lean_usize_dec_le(a: usize, b: usize) -> u8),
            WordOp::OfNat => on!(F1 lean_usize_of_nat(a: Obj) -> usize),
            WordOp::ToNat => on!(F1 lean_usize_to_nat(a: usize) -> Obj),
            _ => return None,
        },
        CFn::Convert(Word::U64, Word::Usize) => on!(F1 lean_uint64_to_usize(a: u64) -> usize),
        CFn::Convert(Word::Usize, Word::U64) => on!(F1 lean_usize_to_uint64(a: usize) -> u64),
        CFn::Nat(op) => match op {
            NatOp::Add => on!(F2 lean_nat_add(a: Obj, b: Obj) -> Obj),
            NatOp::Sub => on!(F2 lean_nat_sub(a: Obj, b: Obj) -> Obj),
            NatOp::Mul => on!(F2 lean_nat_mul(a: Obj, b: Obj) -> Obj),
            NatOp::DecEq => on!(F2 lean_nat_dec_eq(a: Obj, b: Obj) -> u8),
            NatOp::DecLt => on!(F2 lean_nat_dec_lt(a: Obj, b: Obj) -> u8),
            NatOp::DecLe => on!(F2 lean_nat_dec_le(a: Obj, b: Obj) -> u8),
            _ => return None,
        },
        CFn::Array(op) => match op {
            ArrayOp::GetSize => on!(F1 lean_array_get_size(a: Obj) -> Obj),
            ArrayOp::Size => on!(F1 lean_array_size(a: Obj) -> usize),
            ArrayOp::FGet => on!(F2 lean_array_fget(a: Obj, i: Obj) -> Obj),
            ArrayOp::UGet => on!(F2 lean_array_uget(a: Obj, i: usize) -> Obj),
            ArrayOp::Get => on!(F3 lean_array_get(d: Obj, a: Obj, i: Obj) -> Obj),
            ArrayOp::FGetBorrowed => on!(F2 lean_array_fget_borrowed(a: Obj, i: Obj) -> Obj),
            ArrayOp::UGetBorrowed => on!(F2 lean_array_uget_borrowed(a: Obj, i: usize) -> Obj),
            ArrayOp::GetBorrowed => on!(F3 lean_array_get_borrowed(d: Obj, a: Obj, i: Obj) -> Obj),
            ArrayOp::FSet => on!(F3 lean_array_fset(a: Obj, i: Obj, v: Obj) -> Obj),
            ArrayOp::USet => on!(F3 lean_array_uset(a: Obj, i: usize, v: Obj) -> Obj),
            ArrayOp::Set => on!(F3 lean_array_set(a: Obj, i: Obj, v: Obj) -> Obj),
            ArrayOp::Push => on!(F2 lean_array_push(a: Obj, v: Obj) -> Obj),
            _ => return None,
        },
        CFn::String(op) => match op {
            StringOp::DecEq => on!(F2 lean_string_dec_eq(s: Obj, t: Obj) -> u8),
            StringOp::Utf8ByteSize => on!(F1 lean_string_utf8_byte_size(s: Obj) -> Obj),
            _ => return None,
        },
        _ => return None,
    })
}
