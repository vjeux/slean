//! Inline code for `extern` functions that `lean.h` defines as static inline functions (Lean
//! v4.36.0's `src/include/lean/lean.h`): the fixed-width integers, the floating-point numbers,
//! `Nat` with its small-number fast paths, array access, and the strings' accessors and ASCII
//! fast paths, which compiled code runs in its inner loops. Every other extern is called through
//! its C symbol or its boxed wrapper.

use cranelift_codegen::ir::{
    self, InstBuilder,
    condcodes::{FloatCC, IntCC},
    types,
};

use super::{NOTRAP, Translator};
use crate::facts::{MAX_SMALL, Range};

/// The fixed-width integer families (`lean_uint8_add`, ...): prefix and Cranelift type.
const UINTS: &[(&str, ir::Type)] = &[
    ("lean_uint8_", types::I8),
    ("lean_uint16_", types::I16),
    ("lean_uint32_", types::I32),
    ("lean_uint64_", types::I64),
    ("lean_usize_", types::I64),
];

/// Whether the C function `name` has an inline lowering.
pub(super) fn has_inline(name: &str) -> bool {
    uint_op(name).is_some()
        || float_op(name).is_some()
        || NAT_AND_ARRAY.contains(&name)
        || INTS.contains(&name)
        || STRINGS.contains(&name)
}

/// spec 015 FR27: `lean.h`'s small-integer fast paths.
const INTS: &[&str] = &[
    "lean_int_add",
    "lean_int_sub",
    "lean_int_mul",
    "lean_int_neg",
    "lean_int_dec_eq",
    "lean_int_dec_lt",
    "lean_int_dec_le",
];

/// spec 015 FR51: the strings' accessors and ASCII fast paths `lean.h` defines inline
/// (`lean_string_object`: the byte size with its terminator at 8, the length in characters at 24,
/// the bytes from 32).
const STRINGS: &[&str] = &[
    "lean_string_length",
    "lean_string_utf8_byte_size",
    "lean_string_get_byte_fast",
    "lean_string_uget_byte_fast",
    "lean_string_utf8_get_fast",
    "lean_string_utf8_next_fast",
    "lean_string_utf8_at_end",
    "lean_string_dec_eq",
];

/// The floating-point families' prefixes (`lean_float_add`, `lean_float32_add`, ...); an
/// operation's type is its operands'.
const FLOATS: &[&str] = &["lean_float32_", "lean_float_"];

/// An operation of a floating-point family, as `lean.h` defines it: IEEE arithmetic, and C's
/// comparisons, false when either operand is a NaN.
#[derive(Clone, Copy)]
enum FOp {
    Add,
    Sub,
    Mul,
    Div,
    Negate,
    Beq,
    DecLe,
    DecLt,
}

/// spec 015 FR50: the floating-point operation the C function `name` is.
fn float_op(name: &str) -> Option<FOp> {
    let rest = FLOATS.iter().find_map(|p| name.strip_prefix(p))?;
    Some(match rest {
        "add" => FOp::Add,
        "sub" => FOp::Sub,
        "mul" => FOp::Mul,
        "div" => FOp::Div,
        "negate" => FOp::Negate,
        "beq" => FOp::Beq,
        "decLe" => FOp::DecLe,
        "decLt" => FOp::DecLt,
        _ => return None,
    })
}

const NAT_AND_ARRAY: &[&str] = &[
    "lean_nat_add",
    "lean_nat_sub",
    "lean_nat_mul",
    "lean_nat_div",
    "lean_nat_mod",
    "lean_nat_dec_eq",
    "lean_nat_dec_lt",
    "lean_nat_dec_le",
    "lean_array_get_size",
    "lean_array_size",
    "lean_array_uget",
    "lean_array_fget",
    "lean_array_get",
    "lean_array_uget_borrowed",
    "lean_array_fget_borrowed",
    "lean_array_get_borrowed",
    "lean_array_uset",
    "lean_array_fset",
    "lean_array_set",
    "lean_array_uswap",
    "lean_array_fswap",
    "lean_array_swap",
    "lean_byte_array_size",
    "lean_byte_array_uget",
    "lean_byte_array_fget",
    "lean_byte_array_get",
    "lean_byte_array_push",
];

/// An operation of a fixed-width integer family.
#[derive(Clone, Copy)]
enum UOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Land,
    Lor,
    Xor,
    Shl,
    Shr,
    Complement,
    Neg,
    DecEq,
    DecLt,
    DecLe,
    /// `lean_uint32_to_uint8`, ...: to the type of the family at this index of [`UINTS`].
    To(usize),
    ToNat,
    OfNat,
}

fn uint_op(name: &str) -> Option<(ir::Type, UOp)> {
    let (ty, rest) = UINTS
        .iter()
        .find_map(|(p, t)| name.strip_prefix(p).map(|r| (*t, r)))?;
    let op = match rest {
        "add" => UOp::Add,
        "sub" => UOp::Sub,
        "mul" => UOp::Mul,
        "div" => UOp::Div,
        "mod" => UOp::Mod,
        "land" => UOp::Land,
        "lor" => UOp::Lor,
        "xor" => UOp::Xor,
        "shift_left" => UOp::Shl,
        "shift_right" => UOp::Shr,
        "complement" => UOp::Complement,
        "neg" => UOp::Neg,
        "dec_eq" => UOp::DecEq,
        "dec_lt" => UOp::DecLt,
        "dec_le" => UOp::DecLe,
        "to_nat" => UOp::ToNat,
        "of_nat" => UOp::OfNat,
        _ => {
            let target = rest.strip_prefix("to_")?;
            let i = UINTS.iter().position(|(p, _)| {
                p.strip_prefix("lean_").and_then(|p| p.strip_suffix('_')) == Some(target)
            })?;
            UOp::To(i)
        }
    };
    Some((ty, op))
}

/// spec 015 FR27: a small-integer operation of two operands compiled inline.
#[derive(Clone, Copy)]
enum IntOp {
    Add,
    Sub,
    Mul,
}

/// `a[i]!`'s default value: a value, or a variable bound to a constant computed once (spec 015
/// FR48), read only when the index is out of bounds.
pub(super) enum ArrayDefault {
    Value(ir::Value),
    Var(crate::types::VarId),
}

/// spec 047 FR3: what is known of a natural number argument of an inline primitive: its range,
/// and its value when the IR defines it as a literal.
#[derive(Clone, Copy, Debug)]
pub(super) struct Known {
    pub range: Range,
    pub literal: Option<u128>,
}

impl Known {
    const ANY: Known = Known {
        range: Range::ANY,
        literal: None,
    };

    /// A small number, so a scalar: its tag test can go.
    fn scalar(&self) -> bool {
        self.range.small()
    }
}

/// A comparison of two numbers that `lean.h` defines inline.
#[derive(Clone, Copy)]
pub(super) struct ComparisonKind {
    cc: IntCC,
    /// The runtime's function for numbers that are not both small.
    slow: &'static str,
    /// Of integers, whose small ones a word holds with their sign.
    signed: bool,
}

/// The comparison that the C function `name` makes, if it is one.
pub(super) fn comparison_of(name: &str) -> Option<ComparisonKind> {
    let (cc, slow, signed) = match name {
        "lean_nat_dec_eq" => (IntCC::Equal, "lean_nat_big_eq", false),
        "lean_nat_dec_lt" => (IntCC::UnsignedLessThan, "lean_nat_big_lt", false),
        "lean_nat_dec_le" => (IntCC::UnsignedLessThanOrEqual, "lean_nat_big_le", false),
        "lean_int_dec_eq" => (IntCC::Equal, "lean_int_big_eq", true),
        "lean_int_dec_lt" => (IntCC::SignedLessThan, "lean_int_big_lt", true),
        "lean_int_dec_le" => (IntCC::SignedLessThanOrEqual, "lean_int_big_le", true),
        _ => return None,
    };
    Some(ComparisonKind { cc, slow, signed })
}

/// Two numbers to compare, and what is known of each.
pub(super) struct Comparison {
    pub kind: ComparisonKind,
    pub args: [ir::Value; 2],
    pub known: [Known; 2],
}

impl Translator<'_, '_> {
    /// A value whose lowest bit says whether comparing the words of `c`'s numbers compares the numbers,
    /// or `None` where it is known to.
    ///
    /// Two numbers are equal when their words are, if either is small: the runtime says of a small and a
    /// big one that they differ, whatever they hold (`lean_nat_big_eq`, `lean_int_big_eq`), and their
    /// words do, one odd and one an address. An order takes both small.
    fn compares_words(&mut self, c: &Comparison) -> Option<ir::Value> {
        let [a, b] = c.args;
        // (ranges are of natural numbers only)
        let known = |i: usize| !c.kind.signed && c.known[i].scalar();
        let small = [0, 1].map(|i| known(i) || self.boxed_here(c.args[i]));
        match (small, c.kind.cc == IntCC::Equal) {
            ([true, true], _) | ([true, _] | [_, true], true) => None,
            ([false, _], true) | ([false, true], false) => Some(a),
            ([true, false], false) => Some(b),
            ([false, false], false) => Some(self.b.ins().band(a, b)),
        }
    }

    /// The outcome of the comparison `c` where the words tell it ([`Self::compares_words`]). Small integers
    /// (spec 015 FR27) are ordered by their values, not their words.
    fn compare_words(&mut self, c: &Comparison) -> ir::Value {
        let [a, b] = c.args;
        let of = |v: ir::Value, t: &mut Self| match c.kind.signed && c.kind.cc != IntCC::Equal {
            true => t.int_unbox(v),
            false => v,
        };
        // spec 047 FR16: two numbers this code boxed compare as the numbers themselves (no box made for
        // the comparison: an array's size was boxed only to be compared).
        let (x, y) = match (self.facts.unboxed.get(&a), self.facts.unboxed.get(&b)) {
            (Some(&x), Some(&y)) if !c.kind.signed => (x, y),
            _ => (of(a, self), of(b, self)),
        };
        self.b.ins().icmp(c.kind.cc, x, y)
    }

    /// The outcome of the comparison `c`.
    fn compare(&mut self, c: &Comparison) -> ir::Value {
        let Some(small) = self.compares_words(c) else {
            return self.compare_words(c);
        };
        let [words, slow, join] = [(); 3].map(|()| self.b.create_block());
        let outcome = self.b.append_block_param(join, types::I8);
        self.b.set_cold_block(slow);
        let small = self.b.ins().band_imm_u(small, 1);
        self.b.ins().brif(small, words, &[], slow, &[]);
        self.b.switch_to_block(words);
        let v = self.compare_words(c);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(slow);
        let v = self.call_c(c.kind.slow, &c.args, &[types::I64; 2], types::I8);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        outcome
    }

    /// spec 046 FR16: goes on at `yes` where the comparison `c` holds, else at `no`: each way of making
    /// it branches itself.
    pub(super) fn branch(&mut self, c: &Comparison, yes: ir::Block, no: ir::Block) {
        if let Some(small) = self.compares_words(c) {
            let [words, slow] = [(); 2].map(|()| self.b.create_block());
            self.b.set_cold_block(slow);
            let small = self.b.ins().band_imm_u(small, 1);
            self.b.ins().brif(small, words, &[], slow, &[]);
            self.b.switch_to_block(slow);
            let v = self.call_c(c.kind.slow, &c.args, &[types::I64; 2], types::I8);
            self.b.ins().brif(v, yes, &[], no, &[]);
            self.b.switch_to_block(words);
        }
        let v = self.compare_words(c);
        self.b.ins().brif(v, yes, &[], no, &[]);
    }

    /// The value of the `extern` C function `name` applied to `args` (its C arguments: no erased
    /// or `void` ones, what is known of each in `known`), or `None` when it has no inline
    /// lowering.
    pub(super) fn inline_extern(
        &mut self,
        name: &str,
        args: &[ir::Value],
        known: &[Known],
    ) -> Option<ir::Value> {
        if let Some((ty, op)) = uint_op(name) {
            return Some(self.uint(ty, op, args));
        }
        if let Some(op) = float_op(name) {
            return Some(self.float(op, args));
        }
        let k = |i: usize| known.get(i).copied().unwrap_or(Known::ANY);
        if let Some(kind) = comparison_of(name) {
            let (args, known) = ([args[0], args[1]], [k(0), k(1)]);
            return Some(self.compare(&Comparison { kind, args, known }));
        }
        Some(match name {
            "lean_nat_add" => self.nat_add(args[0], args[1], k(0), k(1)),
            "lean_nat_sub" => self.nat_sub(args[0], args[1], k(0), k(1)),
            "lean_nat_mul" => self.nat_mul(args[0], args[1], k(0), k(1)),
            "lean_nat_div" => self.nat_div_mod(args[0], args[1], true, k(0), k(1)),
            "lean_nat_mod" => self.nat_div_mod(args[0], args[1], false, k(0), k(1)),
            "lean_int_add" => self.int_arith(args[0], args[1], IntOp::Add),
            "lean_int_sub" => self.int_arith(args[0], args[1], IntOp::Sub),
            "lean_int_mul" => self.int_arith(args[0], args[1], IntOp::Mul),
            "lean_int_neg" => self.int_neg(args[0]),
            "lean_array_get_size" => {
                let n = self.b.ins().load(types::I64, NOTRAP, args[0], 8);
                self.box_usize_small(n)
            }
            "lean_array_size" => self.b.ins().load(types::I64, NOTRAP, args[0], 8),
            "lean_array_uget" => self.array_elem(args[0], args[1], true),
            "lean_array_uget_borrowed" => self.array_elem(args[0], args[1], false),
            "lean_array_fget" => {
                let i = self.unbox_small(args[1]);
                self.array_elem(args[0], i, true)
            }
            "lean_array_fget_borrowed" => {
                let i = self.unbox_small(args[1]);
                self.array_elem(args[0], i, false)
            }
            "lean_array_get" => self.array_get(
                ArrayDefault::Value(args[0]),
                args[1],
                args[2],
                true,
                k(2).scalar(),
            ),
            // `lean.h`'s byte arrays (`lean_sarray_object`: the size at 8, the bytes from 24).
            "lean_byte_array_size" => {
                let n = self.b.ins().load(types::I64, NOTRAP, args[0], 8);
                let n = self.b.ins().ishl_imm_u(n, 1);
                self.b.ins().bor_imm_u(n, 1)
            }
            "lean_byte_array_uget" => self.byte_elem(args[0], args[1]),
            "lean_byte_array_fget" => {
                let idx = self.unbox_small(args[1]);
                self.byte_elem(args[0], idx)
            }
            "lean_byte_array_get" if k(1).scalar() => self.byte_array_get_small(args[0], args[1]),
            "lean_byte_array_get" => self.byte_array_get(args[0], args[1]),
            "lean_byte_array_push" => self.byte_array_push(args[0], args[1]),
            "lean_string_length" => {
                let n = self.b.ins().load(types::I64, NOTRAP, args[0], 24);
                self.box_usize_small(n)
            }
            "lean_string_utf8_byte_size" => {
                let size = self.b.ins().load(types::I64, NOTRAP, args[0], 8);
                let n = self.b.ins().iadd_imm_s(size, -1);
                self.box_usize_small(n)
            }
            "lean_string_get_byte_fast" => {
                let i = self.unbox_small(args[1]);
                self.string_byte(args[0], i, types::I8)
            }
            "lean_string_uget_byte_fast" => self.string_byte(args[0], args[1], types::I8),
            "lean_string_utf8_get_fast" => self.string_utf8_get_fast(args[0], args[1]),
            "lean_string_utf8_next_fast" => self.string_utf8_next_fast(args[0], args[1]),
            "lean_string_utf8_at_end" => self.string_at_end(args[0], args[1]),
            "lean_string_dec_eq" => self.string_dec_eq(args[0], args[1]),
            "lean_array_get_borrowed" => self.array_get(
                ArrayDefault::Value(args[0]),
                args[1],
                args[2],
                false,
                k(2).scalar(),
            ),
            "lean_array_uset" => self.array_uset(args[0], args[1], args[2]),
            "lean_array_fset" => {
                let i = self.unbox_small(args[1]);
                self.array_uset(args[0], i, args[2])
            }
            "lean_array_set" => self.array_set(args[0], args[1], args[2], k(1).scalar()),
            "lean_array_uswap" => self.array_uswap(args[0], args[1], args[2]),
            "lean_array_fswap" => {
                let i = self.unbox_small(args[1]);
                let j = self.unbox_small(args[2]);
                self.array_uswap(args[0], i, j)
            }
            "lean_array_swap" => {
                self.array_swap(args[0], args[1], args[2], k(1).scalar() && k(2).scalar())
            }
            _ => return None,
        })
    }

    fn uint(&mut self, ty: ir::Type, op: UOp, a: &[ir::Value]) -> ir::Value {
        match op {
            UOp::Add => self.b.ins().iadd(a[0], a[1]),
            UOp::Sub => self.b.ins().isub(a[0], a[1]),
            UOp::Mul => self.b.ins().imul(a[0], a[1]),
            UOp::Div | UOp::Mod => {
                // `a2 == 0 ? 0 : a1/a2` and `a2 == 0 ? a1 : a1%a2`, without trapping.
                let zero = self.b.ins().icmp_imm_s(IntCC::Equal, a[1], 0);
                let one = self.b.ins().iconst(ty, 1);
                let d = self.b.ins().select(zero, one, a[1]);
                if matches!(op, UOp::Div) {
                    let q = self.b.ins().udiv(a[0], d);
                    let z = self.b.ins().iconst(ty, 0);
                    self.b.ins().select(zero, z, q)
                } else {
                    let r = self.b.ins().urem(a[0], d);
                    self.b.ins().select(zero, a[0], r)
                }
            }
            UOp::Land => self.b.ins().band(a[0], a[1]),
            UOp::Lor => self.b.ins().bor(a[0], a[1]),
            UOp::Xor => self.b.ins().bxor(a[0], a[1]),
            // The shift amount modulo the width, as Cranelift's shifts do.
            UOp::Shl => self.b.ins().ishl(a[0], a[1]),
            UOp::Shr => self.b.ins().ushr(a[0], a[1]),
            UOp::Complement => self.b.ins().bnot(a[0]),
            UOp::Neg => self.b.ins().ineg(a[0]),
            UOp::DecEq => self.b.ins().icmp(IntCC::Equal, a[0], a[1]),
            UOp::DecLt => self.b.ins().icmp(IntCC::UnsignedLessThan, a[0], a[1]),
            UOp::DecLe => self
                .b
                .ins()
                .icmp(IntCC::UnsignedLessThanOrEqual, a[0], a[1]),
            UOp::To(i) => {
                let to = UINTS[i].1;
                match to.bits().cmp(&ty.bits()) {
                    std::cmp::Ordering::Less => self.b.ins().ireduce(to, a[0]),
                    std::cmp::Ordering::Greater => self.b.ins().uextend(to, a[0]),
                    std::cmp::Ordering::Equal => a[0],
                }
            }
            UOp::ToNat => {
                let w = if ty == types::I64 {
                    a[0]
                } else {
                    self.b.ins().uextend(types::I64, a[0])
                };
                if ty == types::I64 {
                    self.usize_to_nat(w)
                } else {
                    self.box_usize_small(w)
                }
            }
            UOp::OfNat => {
                // `lean_is_scalar(a) ? (uintN_t)lean_unbox(a) : lean_uintN_of_big_nat(a)`.
                let slow_name = match ty.bits() {
                    8 => "lean_uint8_of_big_nat",
                    16 => "lean_uint16_of_big_nat",
                    32 => "lean_uint32_of_big_nat",
                    _ => "lean_uint64_of_big_nat",
                };
                let scalar = self.b.ins().band_imm_u(a[0], 1);
                let fast = self.b.create_block();
                let slow = self.b.create_block();
                let join = self.b.create_block();
                let r = self.b.append_block_param(join, ty);
                self.b.set_cold_block(slow);
                self.b.ins().brif(scalar, fast, &[], slow, &[]);
                self.b.switch_to_block(fast);
                let u = self.unbox_small(a[0]);
                let v = if ty == types::I64 {
                    u
                } else {
                    self.b.ins().ireduce(ty, u)
                };
                self.b.ins().jump(join, &[v.into()]);
                self.b.switch_to_block(slow);
                let v = self.call_c(slow_name, &[a[0]], &[types::I64], ty);
                self.b.ins().jump(join, &[v.into()]);
                self.b.switch_to_block(join);
                r
            }
        }
    }

    /// `lean_box(n)` for `n <= LEAN_MAX_SMALL_NAT`.
    fn box_usize_small(&mut self, n: ir::Value) -> ir::Value {
        let s = self.b.ins().ishl_imm_u(n, 1);
        let v = self.b.ins().bor_imm_u(s, 1);
        self.facts.unboxed.insert(v, n);
        v
    }

    /// Whether this code boxed `v` from a number ([`Self::box_usize_small`]): a scalar.
    fn boxed_here(&self, v: ir::Value) -> bool {
        self.facts.unboxed.contains_key(&v)
    }

    /// The number the boxed small `Nat` `v` holds: the value this code boxed it from (spec 015
    /// FR49), else `v >> 1`.
    pub(super) fn unbox_small(&mut self, v: ir::Value) -> ir::Value {
        match self.facts.unboxed.get(&v) {
            Some(&n) => n,
            None => self.b.ins().ushr_imm_u(v, 1),
        }
    }

    /// spec 015 FR50: a floating-point operation (`lean_float_add`, ...) on `args`, inline as
    /// `lean.h` defines it.
    fn float(&mut self, op: FOp, args: &[ir::Value]) -> ir::Value {
        let ins = self.b.ins();
        match op {
            FOp::Add => ins.fadd(args[0], args[1]),
            FOp::Sub => ins.fsub(args[0], args[1]),
            FOp::Mul => ins.fmul(args[0], args[1]),
            FOp::Div => ins.fdiv(args[0], args[1]),
            FOp::Negate => ins.fneg(args[0]),
            FOp::Beq => ins.fcmp(FloatCC::Equal, args[0], args[1]),
            FOp::DecLe => ins.fcmp(FloatCC::LessThanOrEqual, args[0], args[1]),
            FOp::DecLt => ins.fcmp(FloatCC::LessThan, args[0], args[1]),
        }
    }

    /// Byte `i` (a raw index) of string `s`, as a value of type `ty` (zero extended).
    fn string_byte(&mut self, s: ir::Value, i: ir::Value, ty: ir::Type) -> ir::Value {
        let p = self.b.ins().iadd(s, i);
        if ty == types::I8 {
            self.b.ins().load(types::I8, NOTRAP, p, 32)
        } else {
            self.b.ins().uload8(ty, NOTRAP, p, 32)
        }
    }

    /// `lean_string_utf8_get_fast`: the character at byte `i` (a boxed `Nat`) of `s`, an ASCII
    /// byte inline, any other through `lean_string_utf8_get_fast_cold`.
    fn string_utf8_get_fast(&mut self, s: ir::Value, i: ir::Value) -> ir::Value {
        let idx = self.unbox_small(i);
        let c = self.string_byte(s, idx, types::I32);
        let high = self.b.ins().band_imm_u(c, 0x80);
        let cold = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I32);
        self.b.set_cold_block(cold);
        self.b.ins().brif(high, cold, &[], join, &[c.into()]);
        self.b.switch_to_block(cold);
        let str = self.b.ins().iadd_imm_s(s, 32);
        let size = self.b.ins().load(types::I64, NOTRAP, s, 8);
        let v = self.call_c(
            "lean_string_utf8_get_fast_cold",
            &[str, idx, size, c],
            &[types::I64, types::I64, types::I64, types::I32],
            types::I32,
        );
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_string_utf8_next_fast`: the position after the character at byte `i` (a boxed
    /// `Nat`) of `s`: `i + 1` after an ASCII byte (the box plus 2), else
    /// `lean_string_utf8_next_fast_cold`.
    fn string_utf8_next_fast(&mut self, s: ir::Value, i: ir::Value) -> ir::Value {
        let idx = self.unbox_small(i);
        let c = self.string_byte(s, idx, types::I32);
        let high = self.b.ins().band_imm_u(c, 0x80);
        let next = self.b.ins().iadd_imm_s(i, 2);
        let cold = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(cold);
        self.b.ins().brif(high, cold, &[], join, &[next.into()]);
        self.b.switch_to_block(cold);
        let v = self.call_c(
            "lean_string_utf8_next_fast_cold",
            &[idx, c],
            &[types::I64, types::I32],
            types::I64,
        );
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_string_dec_eq`: the same object, or strings of the same byte size whose bytes
    /// `lean_string_eq_cold` compares.
    fn string_dec_eq(&mut self, a: ir::Value, b: ir::Value) -> ir::Value {
        let same = self.b.ins().icmp(IntCC::Equal, a, b);
        let sizes = self.b.create_block();
        let cold = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I8);
        let one = self.b.ins().iconst(types::I8, 1);
        self.b.ins().brif(same, join, &[one.into()], sizes, &[]);
        self.b.switch_to_block(sizes);
        let sa = self.b.ins().load(types::I64, NOTRAP, a, 8);
        let sb = self.b.ins().load(types::I64, NOTRAP, b, 8);
        let eq = self.b.ins().icmp(IntCC::Equal, sa, sb);
        let zero = self.b.ins().iconst(types::I8, 0);
        self.b.ins().brif(eq, cold, &[], join, &[zero.into()]);
        self.b.switch_to_block(cold);
        let v = self.call_c(
            "lean_string_eq_cold",
            &[a, b],
            &[types::I64, types::I64],
            types::I8,
        );
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_usize_to_nat`.
    fn usize_to_nat(&mut self, n: ir::Value) -> ir::Value {
        // spec 047 FR15: a number known small (`h &&& 31`) is boxed without the test.
        if self.top_bit_clear(n) {
            return self.box_usize_small(n);
        }
        // `n <= LEAN_MAX_SMALL_NAT` (`i64::MAX`): its top bit is clear.
        let small = self
            .b
            .ins()
            .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, n, 0);
        let fast = self.b.create_block();
        let slow = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(slow);
        self.b.ins().brif(small, fast, &[], slow, &[]);
        self.b.switch_to_block(fast);
        let v = self.box_usize_small(n);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(slow);
        let v = self.call_c("lean_big_usize_to_nat", &[n], &[types::I64], types::I64);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// Calls the C function `name` of the running process.
    fn call_c(
        &mut self,
        name: &str,
        args: &[ir::Value],
        params: &[ir::Type],
        ret: ir::Type,
    ) -> ir::Value {
        let f = self.c_func(name, params, ret);
        let c = self.b.ins().call(f, args);
        self.b.inst_results(c)[0]
    }

    /// Emits `if both scalar { fast } else { name(a, b) }` and returns the result, of type `ty`.
    fn nat_binop(
        &mut self,
        a: ir::Value,
        b: ir::Value,
        ty: ir::Type,
        slow_name: &str,
        fast: impl FnOnce(&mut Self, ir::Value, ir::Value) -> ir::Value,
    ) -> ir::Value {
        self.nat_binop_known(a, b, false, ty, slow_name, fast)
    }

    /// [`Self::nat_binop`], only `fast` when both operands are known scalars: by the IR's facts
    /// (spec 047 FR3), or boxed by this code from their numbers (spec 047 FR16: `USize.toNat`'s
    /// result, an array's size).
    fn nat_binop_known(
        &mut self,
        a: ir::Value,
        b: ir::Value,
        scalars: bool,
        ty: ir::Type,
        slow_name: &str,
        fast: impl FnOnce(&mut Self, ir::Value, ir::Value) -> ir::Value,
    ) -> ir::Value {
        if scalars || self.boxed_here(a) && self.boxed_here(b) {
            return fast(self, a, b);
        }
        let both = self.b.ins().band(a, b);
        let scalar = self.b.ins().band_imm_u(both, 1);
        let fast_blk = self.b.create_block();
        let slow = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, ty);
        self.b.set_cold_block(slow);
        self.b.ins().brif(scalar, fast_blk, &[], slow, &[]);
        self.b.switch_to_block(fast_blk);
        let v = fast(self, a, b);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(slow);
        let v = self.call_c(slow_name, &[a, b], &[types::I64, types::I64], ty);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_nat_add`. Two small numbers add on their boxed forms: `(a - 1) + b` is `lean_box(x +
    /// y)`, and it carries out of 64 bits exactly when `x + y` is past `LEAN_MAX_SMALL_NAT`, where
    /// `lean_usize_to_nat` makes a big number of it (`lean_big_usize_to_nat`).
    ///
    /// The common case, both small and no carry, is one branch; the rest is cold. spec 047
    /// FR3/FR4: two known scalars whose sum is known small add with neither test.
    fn nat_add(&mut self, a: ir::Value, b: ir::Value, ka: Known, kb: Known) -> ir::Value {
        if ka.scalar()
            && kb.scalar()
            && ka
                .range
                .hi
                .zip(kb.range.hi)
                .is_some_and(|(a, b)| a.saturating_add(b) <= MAX_SMALL)
        {
            let s = self.b.ins().iadd(a, b);
            let s = self.b.ins().iadd_imm_s(s, -1);
            return self.b.ins().bor_imm_u(s, 1);
        }
        // spec 047 FR14: the tag test, then the carry branched on as the `add` sets it (a carry
        // combined with the tag test into one condition is materialized: `setb`, `movzx`, `cmp`).
        let both = self.b.ins().band(a, b);
        let scalar = self.b.ins().band_imm_u(both, 1);
        let add = self.b.create_block();
        let small = self.b.create_block();
        let big = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(small);
        self.b.set_cold_block(big);
        self.b.ins().brif(scalar, add, &[], big, &[]);
        self.b.switch_to_block(add);
        let a1 = self.b.ins().iadd_imm_s(a, -1);
        let (sum, carry) = self.b.ins().uadd_overflow(a1, b);
        self.b.ins().brif(carry, small, &[], join, &[sum.into()]);
        self.b.switch_to_block(small);
        let x = self.unbox_small(a);
        let y = self.unbox_small(b);
        let n = self.b.ins().iadd(x, y);
        let v = self.call_c("lean_big_usize_to_nat", &[n], &[types::I64], types::I64);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(big);
        let v = self.call_c(
            "lean_nat_big_add",
            &[a, b],
            &[types::I64, types::I64],
            types::I64,
        );
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// spec 047 FR3/FR4: a known scalar at least a known scalar subtracts without the test of a
    /// negative difference.
    fn nat_sub(&mut self, a: ir::Value, b: ir::Value, ka: Known, kb: Known) -> ir::Value {
        let scalars = ka.scalar() && kb.scalar();
        if scalars && kb.range.hi.is_some_and(|bh| ka.range.lo >= bh) {
            let d = self.b.ins().isub(a, b);
            let d = self.b.ins().iadd_imm_s(d, 1);
            return self.b.ins().bor_imm_u(d, 1);
        }
        self.nat_binop_known(a, b, scalars, types::I64, "lean_nat_big_sub", |t, a, b| {
            // Boxing preserves order; `box(x - y) == a - b + 1`.
            let ge = t.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, a, b);
            let d = t.b.ins().isub(a, b);
            let r = t.b.ins().iadd_imm_s(d, 1);
            // A scalar whatever the operands are (spec 047 FR4).
            let r = if scalars {
                t.b.ins().bor_imm_u(r, 1)
            } else {
                r
            };
            // spec 015 FR66: the boxed 0 the value a `cmov` replaces, an immediate moved into its
            // register (as the alternative read, a constant was read from the constant pool).
            let zero = t.b.ins().iconst(types::I64, 1);
            t.b.ins().select(ge, r, zero)
        })
    }

    /// spec 047 FR3/FR4: two known scalars whose product is known small multiply without the
    /// overflow test.
    fn nat_mul(&mut self, a: ir::Value, b: ir::Value, ka: Known, kb: Known) -> ir::Value {
        let scalars = ka.scalar() && kb.scalar();
        if scalars
            && ka
                .range
                .hi
                .zip(kb.range.hi)
                .is_some_and(|(a, b)| a.saturating_mul(b) <= MAX_SMALL)
        {
            let x = self.unbox_small(a);
            let y = self.unbox_small(b);
            let r = self.b.ins().imul(x, y);
            return self.box_usize_small(r);
        }
        // spec 047 FR13: by a literal k of at least 2 the product is small exactly when the other
        // factor is at most `MAX_SMALL / k`: one compare, no high half of the product.
        let lit = |k: &Known| k.literal.filter(|&n| (2..=u32::MAX as u128).contains(&n));
        let by_literal = match (lit(&kb), lit(&ka)) {
            (Some(k), _) => Some((a, b, ka, k)),
            (None, Some(k)) => Some((b, a, kb, k)),
            _ => None,
        };
        if let Some((x, lit_box, kx, k)) = by_literal {
            return self.nat_binop_known(
                x,
                lit_box,
                kx.scalar(),
                types::I64,
                "lean_nat_big_mul",
                |t, x, _| {
                    let xu = t.unbox_small(x);
                    let over = t.b.ins().icmp_imm_u(
                        IntCC::UnsignedGreaterThan,
                        xu,
                        (MAX_SMALL / k) as i64,
                    );
                    let ok_blk = t.b.create_block();
                    let over_blk = t.b.create_block();
                    let join = t.b.create_block();
                    let res = t.b.append_block_param(join, types::I64);
                    t.b.set_cold_block(over_blk);
                    t.b.ins().brif(over, over_blk, &[], ok_blk, &[]);
                    t.b.switch_to_block(ok_blk);
                    let r = t.b.ins().imul_imm_u(xu, k as i64);
                    let v = t.box_usize_small(r);
                    t.b.ins().jump(join, &[v.into()]);
                    t.b.switch_to_block(over_blk);
                    let kv = t.b.ins().iconst(types::I64, k as i64);
                    let v = t.call_c(
                        "lean_nat_overflow_mul",
                        &[xu, kv],
                        &[types::I64, types::I64],
                        types::I64,
                    );
                    t.b.ins().jump(join, &[v.into()]);
                    t.b.switch_to_block(join);
                    res
                },
            );
        }
        self.nat_binop_known(a, b, scalars, types::I64, "lean_nat_big_mul", |t, a, b| {
            let x = t.unbox_small(a);
            let y = t.unbox_small(b);
            let r = t.b.ins().imul(x, y);
            let hi = t.b.ins().umulhi(x, y);
            // Small when the high half is zero and the product fits in 63 bits.
            let top = t.b.ins().ushr_imm_u(r, 63);
            let over = t.b.ins().bor(hi, top);
            let ok_blk = t.b.create_block();
            let over_blk = t.b.create_block();
            let join = t.b.create_block();
            let res = t.b.append_block_param(join, types::I64);
            t.b.set_cold_block(over_blk);
            t.b.ins().brif(over, over_blk, &[], ok_blk, &[]);
            t.b.switch_to_block(ok_blk);
            let v = t.box_usize_small(r);
            t.b.ins().jump(join, &[v.into()]);
            t.b.switch_to_block(over_blk);
            let v = t.call_c(
                "lean_nat_overflow_mul",
                &[x, y],
                &[types::I64, types::I64],
                types::I64,
            );
            t.b.ins().jump(join, &[v.into()]);
            t.b.switch_to_block(join);
            res
        })
    }

    /// spec 047 FR3/FR5: by a nonzero literal divisor, no zero test (a power of two: a shift or a
    /// mask); any other divisor keeps the branch-free test.
    fn nat_div_mod(
        &mut self,
        a: ir::Value,
        b: ir::Value,
        div: bool,
        ka: Known,
        kb: Known,
    ) -> ir::Value {
        let slow = if div {
            "lean_nat_big_div"
        } else {
            "lean_nat_big_mod"
        };
        let scalars = ka.scalar() && kb.scalar();
        if scalars && let Some(d) = kb.literal.filter(|d| *d >= 1) {
            if d.is_power_of_two() {
                let k = d.trailing_zeros() as i64;
                return if div {
                    // `box(x >> k) == ((a >> (k + 1)) << 1) | 1`.
                    let q = self.b.ins().ushr_imm_u(a, k + 1);
                    self.box_usize_small(q)
                } else {
                    // `box(x & (d - 1)) == (a & (2 * (d - 1) + 1)) | 1`.
                    let mask = ((d - 1) << 1) | 1;
                    let r = self.b.ins().band_imm_u(a, mask as i64);
                    self.b.ins().bor_imm_u(r, 1)
                };
            }
            let x = self.unbox_small(a);
            let y = self.unbox_small(b);
            let r = if div {
                self.b.ins().udiv(x, y)
            } else {
                self.b.ins().urem(x, y)
            };
            return self.box_usize_small(r);
        }
        self.nat_binop_known(a, b, scalars, types::I64, slow, |t, a, b| {
            let x = t.unbox_small(a);
            let y = t.unbox_small(b);
            let zero = t.b.ins().icmp_imm_s(IntCC::Equal, y, 0);
            let one = t.b.ins().iconst(types::I64, 1);
            let d = t.b.ins().select(zero, one, y);
            if div {
                let q = t.b.ins().udiv(x, d);
                let bq = t.box_usize_small(q);
                let z = t.b.ins().iconst(types::I64, 1);
                t.b.ins().select(zero, z, bq)
            } else {
                let r = t.b.ins().urem(x, d);
                let br = t.box_usize_small(r);
                let r = t.b.ins().select(zero, a, br);
                // `x % 0 = x`: a scalar whatever `x` is (spec 047 FR4).
                if scalars {
                    t.b.ins().bor_imm_u(r, 1)
                } else {
                    r
                }
            }
        })
    }

    /// `lean_scalar_to_int64`: a small `Int`'s value (32 bits on 64-bit platforms, as in `lean.h`).
    fn int_unbox(&mut self, a: ir::Value) -> ir::Value {
        let x = self.unbox_small(a);
        let x = self.b.ins().ireduce(types::I32, x);
        self.b.ins().sextend(types::I64, x)
    }

    /// spec 015 FR67: `lean_string_utf8_at_end(s, i)`, `!lean_is_scalar(i) || lean_unbox(i) >=
    /// lean_string_size(s) - 1`, as one comparison of words, which a `case` on it branches on: a
    /// position `2k + 1` (boxed) is at the end exactly when it is at least `2 * size - 1` (the size
    /// counts the terminator, so it is at least 1, and an object's size is far below `2^62`), and a
    /// big position (an even word) with its top bit set is above any such bound. Two conditions
    /// or-ed together were each materialized (`sete`, `setae`, `or`, `test`).
    fn string_at_end(&mut self, s: ir::Value, i: ir::Value) -> ir::Value {
        let even = self.b.ins().bnot(i);
        let top = self.b.ins().ishl_imm_u(even, 63);
        let word = self.b.ins().bor(i, top);
        let size = self.b.ins().load(types::I64, NOTRAP, s, 8);
        let twice = self.b.ins().iadd(size, size);
        let bound = self.b.ins().iadd_imm_s(twice, -1);
        self.b
            .ins()
            .icmp(IntCC::UnsignedGreaterThanOrEqual, word, bound)
    }

    /// spec 015 FR27: `lean_int_add` / `lean_int_sub` / `lean_int_mul` as `lean.h` inlines them:
    /// two small integers give a small result when it fits `LEAN_MIN_SMALL_INT..=LEAN_MAX_SMALL_INT`
    /// (`lean_int64_to_int`), else a big one; any big operand takes `lean_int_big_*`. The values
    /// are 32-bit, so their product fits 64 bits as their sum does.
    fn int_arith(&mut self, a: ir::Value, b: ir::Value, op: IntOp) -> ir::Value {
        let slow = match op {
            IntOp::Add => "lean_int_big_add",
            IntOp::Sub => "lean_int_big_sub",
            IntOp::Mul => "lean_int_big_mul",
        };
        self.nat_binop(a, b, types::I64, slow, |t, a, b| {
            let x = t.int_unbox(a);
            let y = t.int_unbox(b);
            let v = match op {
                IntOp::Add => t.b.ins().iadd(x, y),
                IntOp::Sub => t.b.ins().isub(x, y),
                IntOp::Mul => t.b.ins().imul(x, y),
            };
            t.int64_to_int(v)
        })
    }

    /// spec 015 FR27: `lean_int_neg` as `lean.h` inlines it: a small integer's negation
    /// (`lean_int64_to_int`), a big one's `lean_int_big_neg`.
    fn int_neg(&mut self, a: ir::Value) -> ir::Value {
        let scalar = self.b.ins().band_imm_u(a, 1);
        let fast = self.b.create_block();
        let slow = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(slow);
        self.b.ins().brif(scalar, fast, &[], slow, &[]);
        self.b.switch_to_block(fast);
        let x = self.int_unbox(a);
        let v = self.b.ins().ineg(x);
        let v = self.int64_to_int(v);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(slow);
        let v = self.call_c("lean_int_big_neg", &[a], &[types::I64], types::I64);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_int64_to_int`: `v` small (`LEAN_MIN_SMALL_INT..=LEAN_MAX_SMALL_INT`) boxed, else a big
    /// integer (cold).
    fn int64_to_int(&mut self, v: ir::Value) -> ir::Value {
        let lo = self
            .b
            .ins()
            .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, v, i32::MIN as i64);
        let hi = self
            .b
            .ins()
            .icmp_imm_s(IntCC::SignedLessThanOrEqual, v, i32::MAX as i64);
        let small = self.b.ins().band(lo, hi);
        let fast = self.b.create_block();
        let big = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(big);
        self.b.ins().brif(small, fast, &[], big, &[]);
        self.b.switch_to_block(fast);
        // `lean_box((unsigned)((int)n))`: the number's 32 bits zero extended, the only box
        // of a small integer (C compares two such boxes as words, `lean_int_eq`).
        let w = self.b.ins().ireduce(types::I32, v);
        let z = self.b.ins().uextend(types::I64, w);
        let s = self.b.ins().ishl_imm_u(z, 1);
        let boxed = self.b.ins().bor_imm_u(s, 1);
        self.b.ins().jump(join, &[boxed.into()]);
        self.b.switch_to_block(big);
        let o = self.call_c("lean_big_int64_to_int", &[v], &[types::I64], types::I64);
        self.b.ins().jump(join, &[o.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// Element `i` of array `a`, with a new reference when `owned`.
    fn array_elem(&mut self, a: ir::Value, i: ir::Value, owned: bool) -> ir::Value {
        let off = self.b.ins().ishl_imm_u(i, 3);
        let p = self.b.ins().iadd(a, off);
        let v = self.b.ins().load(types::I64, NOTRAP, p, 24);
        if owned {
            self.inc(v, 1, true);
        }
        v
    }

    /// `lean_array_get` / `lean_array_get_borrowed`; `small`: the index is known small (spec 047
    /// FR3: no tag test). `def` is read in the out-of-bounds path alone (spec 015 FR48).
    pub(super) fn array_get(
        &mut self,
        def: ArrayDefault,
        a: ir::Value,
        i: ir::Value,
        owned: bool,
        small: bool,
    ) -> ir::Value {
        let check = self.b.create_block();
        let ok = self.b.create_block();
        let panic = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(panic);
        if small {
            self.b.ins().jump(check, &[]);
        } else {
            let scalar = self.b.ins().band_imm_u(i, 1);
            self.b.ins().brif(scalar, check, &[], panic, &[]);
        }
        self.b.switch_to_block(check);
        let idx = self.unbox_small(i);
        let size = self.b.ins().load(types::I64, NOTRAP, a, 8);
        let inb = self.b.ins().icmp(IntCC::UnsignedLessThan, idx, size);
        self.b.ins().brif(inb, ok, &[], panic, &[]);
        self.b.switch_to_block(ok);
        let v = self.array_elem(a, idx, owned);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(panic);
        let v = self.cold_code(|t| {
            let def = match def {
                ArrayDefault::Value(v) => v,
                ArrayDefault::Var(x) => t.get(x),
            };
            t.inc(def, 1, true);
            t.call_c("lean_array_get_panic", &[def], &[types::I64], types::I64)
        });
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// Byte `idx` of byte array `a` (`lean_byte_array_uget`).
    fn byte_elem(&mut self, a: ir::Value, idx: ir::Value) -> ir::Value {
        let p = self.b.ins().iadd(a, idx);
        self.b.ins().load(types::I8, NOTRAP, p, 24)
    }

    /// `lean_byte_array_get`: byte `i` (a boxed `Nat`) of byte array `a`, 0 when `i` is not a small
    /// number below its size.
    fn byte_array_get(&mut self, a: ir::Value, i: ir::Value) -> ir::Value {
        // One branch: a small index (its low bit set) below the size.
        let scalar = self.b.ins().band_imm_u(i, 1);
        let idx = self.unbox_small(i);
        let size = self.b.ins().load(types::I64, NOTRAP, a, 8);
        let below = self.b.ins().icmp(IntCC::UnsignedLessThan, idx, size);
        let below = self.b.ins().uextend(types::I64, below);
        let inb = self.b.ins().band(scalar, below);
        let ok = self.b.create_block();
        let out = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I8);
        self.b.set_cold_block(out);
        self.b.ins().brif(inb, ok, &[], out, &[]);
        self.b.switch_to_block(ok);
        let v = self.byte_elem(a, idx);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(out);
        let zero = self.b.ins().iconst(types::I8, 0);
        self.b.ins().jump(join, &[zero.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// spec 015 FR46: `lean_byte_array_get` at an index known to be a small number: the bounds
    /// check alone.
    pub(super) fn byte_array_get_small(&mut self, a: ir::Value, i: ir::Value) -> ir::Value {
        let idx = self.unbox_small(i);
        let size = self.b.ins().load(types::I64, NOTRAP, a, 8);
        let inb = self.b.ins().icmp(IntCC::UnsignedLessThan, idx, size);
        let ok = self.b.create_block();
        let out = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I8);
        self.b.set_cold_block(out);
        self.b.ins().brif(inb, ok, &[], out, &[]);
        self.b.switch_to_block(ok);
        let v = self.byte_elem(a, idx);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(out);
        let zero = self.b.ins().iconst(types::I8, 0);
        self.b.ins().jump(join, &[zero.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// spec 015 FR53: `lean_byte_array_push`: an exclusive byte array with room takes the byte in
    /// place (`m_data[m_size++] = b`, the capacity at 16); any other goes through the runtime's
    /// function, which copies or grows it.
    fn byte_array_push(&mut self, a: ir::Value, byte: ir::Value) -> ir::Value {
        let excl = self.is_exclusive(a);
        let size = self.b.ins().load(types::I64, NOTRAP, a, 8);
        let cap = self.b.ins().load(types::I64, NOTRAP, a, 16);
        let room = self.b.ins().icmp(IntCC::UnsignedLessThan, size, cap);
        let fast = self.b.ins().band(excl, room);
        let in_place = self.b.create_block();
        let slow = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(slow);
        self.b.ins().brif(fast, in_place, &[], slow, &[]);
        self.b.switch_to_block(in_place);
        let p = self.b.ins().iadd(a, size);
        self.b.ins().store(NOTRAP, byte, p, 24);
        let grown = self.b.ins().iadd_imm_u(size, 1);
        self.b.ins().store(NOTRAP, grown, a, 8);
        self.b.ins().jump(join, &[a.into()]);
        self.b.switch_to_block(slow);
        let v = self.call_c(
            "lean_byte_array_push",
            &[a, byte],
            &[types::I64, types::I8],
            types::I64,
        );
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_ensure_exclusive_array`.
    fn ensure_exclusive_array(&mut self, a: ir::Value) -> ir::Value {
        let excl = self.is_exclusive(a);
        let copy = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(copy);
        self.b.ins().brif(excl, join, &[a.into()], copy, &[]);
        self.b.switch_to_block(copy);
        let f = self.b.ins().iconst(types::I8, 0);
        let v = self.call_c(
            "lean_copy_expand_array_nonlinear",
            &[a, f],
            &[types::I64, types::I8],
            types::I64,
        );
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_array_uset`, the new element stored before the old one is released (spec 015 FR45).
    fn array_uset(&mut self, a: ir::Value, i: ir::Value, v: ir::Value) -> ir::Value {
        let r = self.ensure_exclusive_array(a);
        let off = self.b.ins().ishl_imm_u(i, 3);
        let p = self.b.ins().iadd(r, off);
        let old = self.b.ins().load(types::I64, NOTRAP, p, 24);
        self.b.ins().store(NOTRAP, v, p, 24);
        self.dec(old, true);
        r
    }

    /// `lean_array_set`.
    /// `small`: the index is known small (spec 047 FR3, as [`Self::array_get`]).
    fn array_set(&mut self, a: ir::Value, i: ir::Value, v: ir::Value, small: bool) -> ir::Value {
        let check = self.b.create_block();
        let ok = self.b.create_block();
        let panic = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(panic);
        if small {
            self.b.ins().jump(check, &[]);
        } else {
            let scalar = self.b.ins().band_imm_u(i, 1);
            self.b.ins().brif(scalar, check, &[], panic, &[]);
        }
        self.b.switch_to_block(check);
        let idx = self.unbox_small(i);
        let size = self.b.ins().load(types::I64, NOTRAP, a, 8);
        let inb = self.b.ins().icmp(IntCC::UnsignedLessThan, idx, size);
        self.b.ins().brif(inb, ok, &[], panic, &[]);
        self.b.switch_to_block(ok);
        let res = self.array_uset(a, idx, v);
        self.b.ins().jump(join, &[res.into()]);
        self.b.switch_to_block(panic);
        let res = self.call_c(
            "lean_array_set_panic",
            &[a, v],
            &[types::I64, types::I64],
            types::I64,
        );
        self.b.ins().jump(join, &[res.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_array_uswap`.
    fn array_uswap(&mut self, a: ir::Value, i: ir::Value, j: ir::Value) -> ir::Value {
        let r = self.ensure_exclusive_array(a);
        let oi = self.b.ins().ishl_imm_u(i, 3);
        let oj = self.b.ins().ishl_imm_u(j, 3);
        let pi = self.b.ins().iadd(r, oi);
        let pj = self.b.ins().iadd(r, oj);
        let vi = self.b.ins().load(types::I64, NOTRAP, pi, 24);
        let vj = self.b.ins().load(types::I64, NOTRAP, pj, 24);
        self.b.ins().store(NOTRAP, vj, pi, 24);
        self.b.ins().store(NOTRAP, vi, pj, 24);
        r
    }

    /// `lean_array_swap`.
    /// `small`: both indices are known small (spec 047 FR3, as [`Self::array_get`]).
    fn array_swap(&mut self, a: ir::Value, i: ir::Value, j: ir::Value, small: bool) -> ir::Value {
        let check = self.b.create_block();
        let ok = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        if small {
            self.b.ins().jump(check, &[]);
        } else {
            let both = self.b.ins().band(i, j);
            let scalar = self.b.ins().band_imm_u(both, 1);
            self.b.ins().brif(scalar, check, &[], join, &[a.into()]);
        }
        self.b.switch_to_block(check);
        let ui = self.unbox_small(i);
        let uj = self.unbox_small(j);
        let size = self.b.ins().load(types::I64, NOTRAP, a, 8);
        let ini = self.b.ins().icmp(IntCC::UnsignedLessThan, ui, size);
        let inj = self.b.ins().icmp(IntCC::UnsignedLessThan, uj, size);
        let inb = self.b.ins().band(ini, inj);
        self.b.ins().brif(inb, ok, &[], join, &[a.into()]);
        self.b.switch_to_block(ok);
        let res = self.array_uswap(a, ui, uj);
        self.b.ins().jump(join, &[res.into()]);
        self.b.switch_to_block(join);
        r
    }
}
