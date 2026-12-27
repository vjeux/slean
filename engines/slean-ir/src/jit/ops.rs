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

use super::divisor::Divisor;
use super::{NOTRAP, Translator};
use crate::abi::LEAN_MAX_SMALL_NAT;
use crate::c_fn::{
    ArrayOp, CFn, Float, FloatOp, IntOp, MathOp, NatOp, ScalarsOp, StringOp, Word, WordOp,
};

/// The machine code that runs in place of a C function, as `lean.h` defines that.
pub(super) enum Code {
    Word(Word, WordOp),
    Convert(Word, Word),
    Float(Float, FloatOp),
    OfFloat(Word),
    ToFloat(Word, Float),
    ToOther(Float),
    Scalars(ir::Type, ScalarsOp),
    /// `Land`, `Lor` and `Xor` of two natural numbers.
    NatBits(NatOp),
    /// The two kinds of quotients and remainders of two integers.
    IntDivision(IntOp),
    Other(fn(&mut Translator<'_, '_>, &Args) -> ir::Value),
}

/// A C function's arguments (no erased or `void` ones), with what is known of each.
pub(super) struct Args<'a> {
    pub values: &'a [ir::Value],
    pub known: &'a [Known],
    /// Whether nothing else holds the array that it changes, so that nobody asks for its count (spec 048 FR18, [`super::Jit::once`]).
    pub once: bool,
}

impl std::ops::Index<usize> for Args<'_> {
    type Output = ir::Value;
    fn index(&self, i: usize) -> &ir::Value {
        &self.values[i]
    }
}

impl Args<'_> {
    fn known(&self, i: usize) -> Known {
        self.known.get(i).copied().unwrap_or_default()
    }

    /// Which of a function's first two arguments are known to be small numbers.
    fn small(&self) -> [bool; 2] {
        [self.known(0).small, self.known(1).small]
    }
}

pub(super) fn word(w: Word) -> ir::Type {
    match w {
        Word::U8 | Word::I8 => types::I8,
        Word::U16 | Word::I16 => types::I16,
        Word::U32 | Word::I32 => types::I32,
        Word::U64 | Word::Usize | Word::I64 | Word::Isize => types::I64,
    }
}

pub(super) fn float(f: Float) -> ir::Type {
    match f {
        Float::F64 => types::F64,
        Float::F32 => types::F32,
    }
}

/// The bits of what's no number: Lean has one such value (`Float.nan`).
fn the_none(f: Float) -> u64 {
    match f {
        Float::F64 => 0x7ff8_0000_0000_0000,
        Float::F32 => 0x7fc0_0000,
    }
}

/// Whether slean has machine code for `f`, which then needs no C function to call.
pub(crate) fn has_machine_code(f: CFn) -> bool {
    code(f).is_some()
}

/// spec 046 FR16: whether the machine code for `f` leaves 0 or 1 and nothing else: what one comparison's instruction gives, or the
/// runtime's own function where the operands aren't small (as `Facts::bools` says).
pub(crate) fn gives_a_bit(f: CFn) -> bool {
    match f {
        CFn::Word(_, op) => matches!(op, WordOp::DecEq | WordOp::DecLt | WordOp::DecLe),
        CFn::Float(_, op) => matches!(op, FloatOp::Beq | FloatOp::DecLt | FloatOp::DecLe),
        CFn::Nat(op) => matches!(op, NatOp::DecEq | NatOp::DecLt | NatOp::DecLe),
        CFn::Int(op) => match op {
            IntOp::DecEq | IntOp::DecLt | IntOp::DecLe | IntOp::DecNonneg => true,
            IntOp::Add | IntOp::Sub | IntOp::Mul | IntOp::Neg | IntOp::NegSuccOfNat => false,
            IntOp::ToNat => false,
            IntOp::Div | IntOp::Mod | IntOp::EDiv | IntOp::EMod => false,
        },
        CFn::String(op) => op == StringOp::DecEq,
        // (`OfBool` hands its operand on, which is for that one to say)
        CFn::Convert(..) | CFn::OfBool(_) | CFn::MixHash => false,
        CFn::OfFloat(..) | CFn::ToFloat(..) | CFn::ToOther(_) => false,
        CFn::Math(..) | CFn::Array(_) | CFn::Scalars(_) => false,
    }
}

/// The comparison `op` of two natural numbers: of their boxes, where both are small, and the C function for the rest.
pub(super) fn nat_comparison(op: NatOp) -> (IntCC, &'static str) {
    match op {
        NatOp::DecEq => (IntCC::Equal, "lean_nat_big_eq"),
        NatOp::DecLt => (IntCC::UnsignedLessThan, "lean_nat_big_lt"),
        NatOp::DecLe => (IntCC::UnsignedLessThanOrEqual, "lean_nat_big_le"),
        _ => unreachable!("no comparison"),
    }
}

/// Which arguments of `f` its machine code tests to be small numbers, for its fast path.
pub(super) fn tested(f: CFn) -> &'static [usize] {
    match f {
        CFn::Nat(NatOp::Pred | NatOp::Abs) => &[0],
        // (it takes its number: nothing behind counts that)
        CFn::Nat(NatOp::ToInt) => &[],
        CFn::Nat(_) if has_machine_code(f) => &[0, 1],
        CFn::Int(IntOp::Add | IntOp::Sub | IntOp::Mul) => &[0, 1],
        CFn::Int(IntOp::Div | IntOp::Mod | IntOp::EDiv | IntOp::EMod) => &[0, 1],
        CFn::Int(IntOp::Neg | IntOp::DecNonneg | IntOp::ToNat) => &[0],
        CFn::Int(IntOp::DecEq | IntOp::DecLt | IntOp::DecLe) => &[0, 1],
        CFn::Array(ArrayOp::Get | ArrayOp::GetBorrowed) => &[2],
        CFn::Array(ArrayOp::Set) => &[1],
        CFn::Scalars(ScalarsOp::BytesGet | ScalarsOp::BytesSet) => &[1],
        CFn::Scalars(ScalarsOp::FloatsGet | ScalarsOp::FloatsSet) => &[1],
        CFn::Array(ArrayOp::Swap) => &[1, 2],
        _ => &[],
    }
}

/// The machine code for `f`, if there is any.
pub(super) fn code(f: CFn) -> Option<Code> {
    Some(Code::Other(match f {
        CFn::Word(w, op) => return Some(Code::Word(w, op)),
        CFn::Convert(from, to) => return Some(Code::Convert(from, to)),
        // (a `Bool` is 0 or 1 in a byte)
        CFn::OfBool(w) => return Some(Code::Convert(Word::U8, w)),
        CFn::MixHash => |t, a| t.mix_hash(a[0], a[1]),
        CFn::Float(f, op) => return Some(Code::Float(f, op)),
        CFn::OfFloat(_, w) => return Some(Code::OfFloat(w)),
        CFn::ToFloat(w, f) => return Some(Code::ToFloat(w, f)),
        CFn::ToOther(f) => return Some(Code::ToOther(f)),
        CFn::Math(_, MathOp::Abs) => |t, a| t.b.ins().fabs(a[0]),
        CFn::Math(_, MathOp::Sqrt) => |t, a| t.square_root(a[0]),
        CFn::Nat(op) => match op {
            NatOp::Add => |t, a| t.nat_add(a[0], a[1], a.small()),
            NatOp::Sub => |t, a| t.nat_sub(a[0], a[1], a.known(0), a.known(1)),
            NatOp::Mul => |t, a| t.nat_mul(a[0], a[1], a.known(0), a.known(1)),
            NatOp::Div => |t, a| t.nat_div_mod(a[0], a[1], true, a.known(0), a.known(1)),
            NatOp::Mod => |t, a| t.nat_div_mod(a[0], a[1], false, a.known(0), a.known(1)),
            NatOp::DecEq => |t, a| t.nat_cmp(NatOp::DecEq, a[0], a[1], a.small()),
            NatOp::DecLt => |t, a| t.nat_cmp(NatOp::DecLt, a[0], a[1], a.small()),
            NatOp::DecLe => |t, a| t.nat_cmp(NatOp::DecLe, a[0], a[1], a.small()),
            NatOp::Land | NatOp::Lor | NatOp::Xor => return Some(Code::NatBits(op)),
            NatOp::Shr => |t, a| t.nat_shr(a[0], a[1], a.known(0), a.known(1)),
            NatOp::Pred => |t, a| t.nat_pred(a[0], a.known(0)),
            NatOp::Abs => |t, a| t.nat_abs(a[0]),
            // (`lean.h` has only the runtime's functions of these)
            NatOp::Pow | NatOp::Gcd | NatOp::Shl | NatOp::Log2 => return None,
            NatOp::ToInt => |t, a| t.nat_to_int(a[0]),
        },
        // spec 015 FR27: `lean.h`'s small-integer fast paths.
        CFn::Int(op) => match op {
            IntOp::Add => |t, a| t.int_arith(a[0], a[1], IntArith::Add),
            IntOp::Sub => |t, a| t.int_arith(a[0], a[1], IntArith::Sub),
            IntOp::Mul => |t, a| t.int_arith(a[0], a[1], IntArith::Mul),
            IntOp::Neg => |t, a| t.int_neg(a[0]),
            // (the box of a small integer is its only one, so that C compares the words)
            IntOp::DecEq => |t, a| {
                t.nat_binop(a[0], a[1], types::I8, "lean_int_big_eq", |t, a, b| {
                    t.b.ins().icmp(IntCC::Equal, a, b)
                })
            },
            IntOp::DecLt => |t, a| {
                let lt = IntCC::SignedLessThan;
                t.int_cmp(a[0], a[1], lt, "lean_int_big_lt")
            },
            IntOp::DecLe => |t, a| {
                let le = IntCC::SignedLessThanOrEqual;
                t.int_cmp(a[0], a[1], le, "lean_int_big_le")
            },
            IntOp::Div | IntOp::Mod | IntOp::EDiv | IntOp::EMod => {
                return Some(Code::IntDivision(op));
            }
            IntOp::DecNonneg => |t, a| t.int_nonneg(a[0]),
            IntOp::ToNat => |t, a| t.int_to_nat(a[0]),
            // (three functions one after another, for a number below 0 that's written down)
            IntOp::NegSuccOfNat => return None,
        },
        CFn::Array(op) => match op {
            ArrayOp::GetSize => |t, a| {
                let n = t.b.ins().load(types::I64, NOTRAP, a[0], 8);
                t.box_usize_small(n)
            },
            ArrayOp::Size => |t, a| t.b.ins().load(types::I64, NOTRAP, a[0], 8),
            ArrayOp::UGet => |t, a| t.array_elem(a[0], a[1], true),
            ArrayOp::UGetBorrowed => |t, a| t.array_elem(a[0], a[1], false),
            ArrayOp::FGet => |t, a| {
                let i = t.unbox_small(a[1]);
                t.array_elem(a[0], i, true)
            },
            ArrayOp::FGetBorrowed => |t, a| {
                let i = t.unbox_small(a[1]);
                t.array_elem(a[0], i, false)
            },
            ArrayOp::Get => |t, a| t.array_get(a[0], a[1], a[2], true, a.known(2).small),
            ArrayOp::GetBorrowed => |t, a| t.array_get(a[0], a[1], a[2], false, a.known(2).small),
            ArrayOp::USet => |t, a| t.array_uset(a[0], a[1], a[2], a.once),
            ArrayOp::FSet => |t, a| {
                let i = t.unbox_small(a[1]);
                t.array_uset(a[0], i, a[2], a.once)
            },
            ArrayOp::Set => |t, a| t.array_set(a[0], a[1], a[2], a.known(1).small, a.once),
            ArrayOp::USwap => |t, a| t.array_uswap(a[0], a[1], a[2], a.once),
            ArrayOp::FSwap => |t, a| {
                let (i, j) = (t.unbox_small(a[1]), t.unbox_small(a[2]));
                t.array_uswap(a[0], i, j, a.once)
            },
            ArrayOp::Swap => |t, a| {
                let small = a.known(1).small && a.known(2).small;
                t.array_swap(a[0], [a[1], a[2]], small, a.once)
            },
            ArrayOp::Push | ArrayOp::Pop | ArrayOp::Empty => return None,
        },
        CFn::Scalars(op) => match op {
            ScalarsOp::Size
            | ScalarsOp::BytesSize
            | ScalarsOp::BytesFGet
            | ScalarsOp::BytesUGet
            | ScalarsOp::BytesGet
            | ScalarsOp::BytesFSet
            | ScalarsOp::BytesUSet
            | ScalarsOp::BytesSet
            | ScalarsOp::BytesPush => return Some(Code::Scalars(types::I8, op)),
            ScalarsOp::FloatsSize
            | ScalarsOp::FloatsFGet
            | ScalarsOp::FloatsUGet
            | ScalarsOp::FloatsGet
            | ScalarsOp::FloatsFSet
            | ScalarsOp::FloatsUSet
            | ScalarsOp::FloatsSet
            | ScalarsOp::FloatsPush => return Some(Code::Scalars(types::F64, op)),
            ScalarsOp::BytesEmpty | ScalarsOp::FloatsEmpty => return None,
        },
        // spec 015 FR51: the strings' accessors and ASCII fast paths (`lean_string_object`: the byte size with its
        // terminator at 8, the length in characters at 24, the bytes from 32).
        CFn::String(op) => match op {
            StringOp::Length => |t, a| {
                let n = t.b.ins().load(types::I64, NOTRAP, a[0], 24);
                t.box_usize_small(n)
            },
            StringOp::Utf8ByteSize => |t, a| {
                let size = t.b.ins().load(types::I64, NOTRAP, a[0], 8);
                let n = t.b.ins().iadd_imm_s(size, -1);
                t.box_usize_small(n)
            },
            StringOp::GetByte => |t, a| {
                let i = t.unbox_small(a[1]);
                t.string_byte(a[0], i, types::I8)
            },
            StringOp::UGetByte => |t, a| t.string_byte(a[0], a[1], types::I8),
            StringOp::GetFast => |t, a| t.string_utf8_get_fast(a[0], a[1]),
            StringOp::NextFast => |t, a| t.string_utf8_next_fast(a[0], a[1]),
            StringOp::AtEnd => |t, a| t.string_at_end(a[0], a[1]),
            StringOp::DecEq => |t, a| t.string_dec_eq(a[0], a[1]),
            StringOp::Push
            | StringOp::Append
            | StringOp::DecLt
            | StringOp::Hash
            | StringOp::Get
            | StringOp::Next
            | StringOp::Prev
            | StringOp::Set
            | StringOp::Extract
            | StringOp::ExtractFast => return None,
        },
    }))
}

/// spec 015 FR27: a small-integer operation of two operands compiled inline.
#[derive(Clone, Copy)]
enum IntArith {
    Add,
    Sub,
    Mul,
}

/// spec 047 FR3: what is known of a natural number argument of an inline primitive.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Known {
    /// Whether it is a small number, so a scalar: its tag test can go.
    pub small: bool,
    /// Its value when the IR defines it as a literal (which is small).
    pub literal: Option<u64>,
}

impl Translator<'_, '_> {
    /// The value of the C function that `code` stands for, applied to `args`.
    pub(super) fn run(&mut self, code: Code, args: &Args) -> ir::Value {
        match code {
            Code::Word(w, op) => self.word_op(w, op, args.values),
            Code::Convert(from, to) => self.convert(from, to, args[0]),
            Code::Float(f, op) => self.float(f, op, args.values),
            Code::OfFloat(w) if w.is_signed() => self.b.ins().fcvt_to_sint_sat(word(w), args[0]),
            Code::OfFloat(w) => self.b.ins().fcvt_to_uint_sat(word(w), args[0]),
            Code::ToFloat(w, f) if w.is_signed() => self.b.ins().fcvt_from_sint(float(f), args[0]),
            Code::ToFloat(_, f) => self.b.ins().fcvt_from_uint(float(f), args[0]),
            Code::ToOther(Float::F64) => self.b.ins().fdemote(types::F32, args[0]),
            Code::ToOther(Float::F32) => self.b.ins().fpromote(types::F64, args[0]),
            Code::Scalars(ty, op) => self.scalar_array(ty, op, args),
            Code::NatBits(op) => self.nat_bits(op, args[0], args[1], args.small()),
            Code::IntDivision(op) => self.int_divide(op, args[0], args[1]),
            Code::Other(code) => code(self, args),
        }
    }

    /// `lean_uint32_to_uint8`, `lean_int8_to_int32`, ...: what a signed number says goes on into a wider one.
    fn convert(&mut self, from: Word, to: Word, a: ir::Value) -> ir::Value {
        let (signed, from, to) = (from.is_signed(), word(from), word(to));
        match to.bits().cmp(&from.bits()) {
            std::cmp::Ordering::Less => self.b.ins().ireduce(to, a),
            std::cmp::Ordering::Greater if signed => self.b.ins().sextend(to, a),
            std::cmp::Ordering::Greater => self.b.ins().uextend(to, a),
            std::cmp::Ordering::Equal => a,
        }
    }

    /// `lean_uint64_mix_hash`.
    fn mix_hash(&mut self, h: ir::Value, k: ir::Value) -> ir::Value {
        let m = self
            .b
            .ins()
            .iconst(types::I64, 0xc6a4_a793_5bd1_e995_u64 as i64);
        let k = self.b.ins().imul(k, m);
        let high = self.b.ins().ushr_imm_u(k, 47);
        let k = self.b.ins().bxor(k, high);
        let k = self.b.ins().bxor(k, m);
        let h = self.b.ins().bxor(h, k);
        self.b.ins().imul(h, m)
    }

    /// The machine's quotient of two words, or what it leaves; it raises where it has none. spec 015 FR123: where neither of two words of
    /// 64 bits has more than 32 of them, and so none is below 0, x86-64's CPUs divide them as words of 32 bits, which takes many of them a
    /// third of the time or less.
    fn divide_words(
        &mut self,
        signed: bool,
        quotient: bool,
        a: ir::Value,
        b: ir::Value,
    ) -> ir::Value {
        let machine = |t: &mut Self, signed, a, b| match (signed, quotient) {
            (true, true) => t.b.ins().sdiv(a, b),
            (true, false) => t.b.ins().srem(a, b),
            (false, true) => t.b.ins().udiv(a, b),
            (false, false) => t.b.ins().urem(a, b),
        };
        if self.b.func.dfg.value_type(a) != types::I64 || !self.jit.short_apart {
            return machine(self, signed, a, b);
        }
        let either = self.b.ins().bor(a, b);
        let long = self.b.ins().ushr_imm_u(either, 32);
        let [whole, short, join] = [(); 3].map(|()| self.b.create_block());
        let r = self.b.append_block_param(join, types::I64);
        self.b.ins().brif(long, whole, &[], short, &[]);
        self.b.switch_to_block(short);
        let [x, y] = [a, b].map(|v| self.b.ins().ireduce(types::I32, v));
        let v = machine(self, false, x, y);
        let v = self.b.ins().uextend(types::I64, v);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(whole);
        let v = machine(self, signed, a, b);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_uint8_div`, `lean_int8_mod`, ...: rounded towards 0. By 0 it is 0, or the number itself, and the least number by -1 is itself, or 0:
    /// there the machine's division raises.
    fn divide(&mut self, w: Word, op: WordOp, a: ir::Value, b: ir::Value) -> ir::Value {
        let (ty, signed, div) = (word(w), w.is_signed(), matches!(op, WordOp::Div));
        if self.is_literal(b) {
            // Every choice on it is made as the code is compiled, and it divides by a product.
            let zero = self.b.ins().icmp_imm_s(IntCC::Equal, b, 0);
            let minus = signed.then(|| self.b.ins().icmp_imm_s(IntCC::Equal, b, -1));
            let raises = minus.map_or(zero, |minus| self.b.ins().bor(zero, minus));
            let one = self.b.ins().iconst(ty, 1);
            let d = self.b.ins().select(raises, one, b);
            let v = match (signed, div) {
                (true, true) => self.b.ins().sdiv(a, d),
                (true, false) => self.b.ins().srem(a, d),
                (false, true) => self.b.ins().udiv(a, d),
                (false, false) => self.b.ins().urem(a, d),
            };
            if !div {
                // (by 1, in place of -1, nothing is left either)
                return self.b.ins().select(zero, a, v);
            }
            let v = minus.map_or(v, |minus| {
                let n = self.b.ins().ineg(a);
                self.b.ins().select(minus, n, v)
            });
            let none = self.b.ins().iconst(ty, 0);
            return self.b.ins().select(zero, none, v);
        }
        let [divides, special, join] = [(); 3].map(|()| self.b.create_block());
        let r = self.b.append_block_param(join, ty);
        self.b.set_cold_block(special);
        let is_special = if signed {
            let next = self.b.ins().iadd_imm_s(b, 1);
            let within = IntCC::UnsignedLessThanOrEqual;
            self.b.ins().icmp_imm_u(within, next, 1)
        } else {
            self.b.ins().icmp_imm_s(IntCC::Equal, b, 0)
        };
        self.b.ins().brif(is_special, special, &[], divides, &[]);
        self.b.switch_to_block(divides);
        let v = self.divide_words(signed, div, a, b);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(special);
        let v = match (signed, div) {
            (false, true) => b,
            (false, false) => a,
            // (`b` is 0 or -1)
            (true, true) => self.b.ins().imul(a, b),
            (true, false) => {
                let keeps = self.b.ins().bnot(b);
                self.b.ins().band(a, keeps)
            }
        };
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    fn is_literal(&self, v: ir::Value) -> bool {
        let dfg = &self.b.func.dfg;
        let of = dfg.value_def(dfg.resolve_aliases(v)).inst();
        of.is_some_and(|i| dfg.insts[i].opcode() == ir::Opcode::Iconst)
    }

    fn word_op(&mut self, w: Word, op: WordOp, a: &[ir::Value]) -> ir::Value {
        let ty = word(w);
        match op {
            WordOp::Shr if w.is_signed() => self.b.ins().sshr(a[0], a[1]),
            WordOp::DecLt if w.is_signed() => self.b.ins().icmp(IntCC::SignedLessThan, a[0], a[1]),
            WordOp::DecLe if w.is_signed() => {
                let le = IntCC::SignedLessThanOrEqual;
                self.b.ins().icmp(le, a[0], a[1])
            }
            WordOp::Abs => {
                let below = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, a[0], 0);
                let n = self.b.ins().ineg(a[0]);
                self.b.ins().select(below, n, a[0])
            }
            WordOp::ToInt if ty == types::I64 => self.int64_to_int(a[0]),
            // (one of 32 bits or less is always small)
            WordOp::ToInt => {
                let n = self.convert(w, Word::I32, a[0]);
                let bits = self.b.ins().uextend(types::I64, n);
                self.box_usize_small(bits)
            }
            WordOp::Add => self.b.ins().iadd(a[0], a[1]),
            WordOp::Sub => self.b.ins().isub(a[0], a[1]),
            WordOp::Mul => self.b.ins().imul(a[0], a[1]),
            WordOp::Div | WordOp::Mod => self.divide(w, op, a[0], a[1]),
            WordOp::Land => self.b.ins().band(a[0], a[1]),
            WordOp::Lor => self.b.ins().bor(a[0], a[1]),
            WordOp::Xor => self.b.ins().bxor(a[0], a[1]),
            // The shift amount modulo the width, as Cranelift's shifts do.
            WordOp::Shl => self.b.ins().ishl(a[0], a[1]),
            WordOp::Shr => self.b.ins().ushr(a[0], a[1]),
            WordOp::Complement => self.b.ins().bnot(a[0]),
            WordOp::Neg => self.b.ins().ineg(a[0]),
            WordOp::DecEq => self.b.ins().icmp(IntCC::Equal, a[0], a[1]),
            WordOp::DecLt => self.b.ins().icmp(IntCC::UnsignedLessThan, a[0], a[1]),
            WordOp::DecLe => self
                .b
                .ins()
                .icmp(IntCC::UnsignedLessThanOrEqual, a[0], a[1]),
            // The place of the highest bit, which is 0's where there is none.
            WordOp::Log2 => {
                let n = self.b.ins().bor_imm_u(a[0], 1);
                let above = self.b.ins().clz(n);
                let top = self.b.ins().iconst(ty, i64::from(ty.bits() - 1));
                self.b.ins().isub(top, above)
            }
            WordOp::ToNat => {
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
            WordOp::OfNat | WordOp::OfInt => {
                // `lean_is_scalar(a) ? (uintN_t)lean_unbox(a) : lean_uintN_of_big_nat(a)`. (The last two differ for a
                // number below zero, which `unsafe` code can make: `USize`'s is the word without the sign.)
                let slow_name = match w {
                    Word::U8 => "lean_uint8_of_big_nat",
                    Word::U16 => "lean_uint16_of_big_nat",
                    Word::U32 => "lean_uint32_of_big_nat",
                    Word::U64 => "lean_uint64_of_big_nat",
                    Word::Usize => "lean_usize_of_big_nat",
                    // (of a big natural number, too)
                    Word::I8 => "lean_int8_of_big_int",
                    Word::I16 => "lean_int16_of_big_int",
                    Word::I32 => "lean_int32_of_big_int",
                    Word::I64 => "lean_int64_of_big_int",
                    Word::Isize => "lean_isize_of_big_int",
                };
                let scalar = self.b.ins().band_imm_u(a[0], 1);
                let fast = self.b.create_block();
                let slow = self.b.create_block();
                let join = self.b.create_block();
                let r = self.b.append_block_param(join, ty);
                self.b.set_cold_block(slow);
                self.b.ins().brif(scalar, fast, &[], slow, &[]);
                self.b.switch_to_block(fast);
                let u = match op {
                    WordOp::OfInt => self.int_unbox(a[0]),
                    _ => self.unbox_small(a[0]),
                };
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
    pub(super) fn box_usize_small(&mut self, n: ir::Value) -> ir::Value {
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
    fn float(&mut self, f: Float, op: FloatOp, args: &[ir::Value]) -> ir::Value {
        let ins = self.b.ins();
        match op {
            FloatOp::Add => ins.fadd(args[0], args[1]),
            FloatOp::Sub => ins.fsub(args[0], args[1]),
            FloatOp::Mul => ins.fmul(args[0], args[1]),
            FloatOp::Div => ins.fdiv(args[0], args[1]),
            FloatOp::Negate => ins.fneg(args[0]),
            FloatOp::Beq => ins.fcmp(FloatCC::Equal, args[0], args[1]),
            FloatOp::DecLe => ins.fcmp(FloatCC::LessThanOrEqual, args[0], args[1]),
            FloatOp::DecLt => ins.fcmp(FloatCC::LessThan, args[0], args[1]),
            FloatOp::Minimum => ins.fmin(args[0], args[1]),
            FloatOp::Maximum => ins.fmax(args[0], args[1]),
            FloatOp::MinimumNumber => {
                let of_both = ins.fmin(args[0], args[1]);
                self.of_the_numbers(args, of_both)
            }
            FloatOp::MaximumNumber => {
                let of_both = ins.fmax(args[0], args[1]);
                self.of_the_numbers(args, of_both)
            }
            FloatOp::ToBits => {
                let word = float(f).as_int();
                let bits = ins.bitcast(word, ir::MemFlagsData::new(), args[0]);
                let none = self.b.ins().iconst(word, the_none(f) as i64);
                self.unless_none(args[0], bits, none)
            }
            FloatOp::OfBits => {
                let x = ins.bitcast(float(f), ir::MemFlagsData::new(), args[0]);
                let none = match f {
                    Float::F64 => self.b.ins().f64const(f64::from_bits(the_none(f))),
                    Float::F32 => self.b.ins().f32const(f32::from_bits(the_none(f) as u32)),
                };
                self.unless_none(x, x, none)
            }
        }
    }

    /// `is`, or `else_` where `x` is no number.
    fn unless_none(&mut self, x: ir::Value, is: ir::Value, else_: ir::Value) -> ir::Value {
        let none = self.b.ins().fcmp(FloatCC::Unordered, x, x);
        self.b.ins().select(none, else_, is)
    }

    /// `of_both`, or the other one of the two `args` where one is no number.
    fn of_the_numbers(&mut self, args: &[ir::Value], of_both: ir::Value) -> ir::Value {
        let r = self.unless_none(args[1], of_both, args[0]);
        self.unless_none(args[0], r, args[1])
    }

    /// spec 015 FR80: `sqrt x`, in place where `x` isn't below 0 and is a number, else the C function's, as stock
    /// Lean's C compiler writes it (the C library's sets `errno` there; a package's own can say anything).
    fn square_root(&mut self, x: ir::Value) -> ir::Value {
        let ty = self.b.func.dfg.value_type(x);
        let (zero, name) = match ty {
            types::F32 => (self.b.ins().f32const(0.0), "sqrtf"),
            _ => (self.b.ins().f64const(0.0), "sqrt"),
        };
        let has_root = self.b.ins().fcmp(FloatCC::GreaterThanOrEqual, x, zero);
        let here = self.b.create_block();
        let cold = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, ty);
        self.b.set_cold_block(cold);
        self.b.ins().brif(has_root, here, &[], cold, &[]);
        self.b.switch_to_block(here);
        let v = self.b.ins().sqrt(x);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(cold);
        let v = self.call_c(name, &[x], &[ty], ty);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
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
        self.facts.bools.insert(r);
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
    pub(super) fn call_c(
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
        self.nat_binop_known(a, b, [false; 2], ty, slow_name, fast)
    }

    /// Whether `words` are all scalars, by the tags of those that aren't known to be: by what is known of the number
    /// (spec 047 FR3, the word's `bool`), or since this code boxed it (spec 047 FR16: `USize.toNat`'s result, an
    /// array's size). `None`: each is known to be one.
    pub(super) fn scalars(&mut self, words: &[(ir::Value, bool)]) -> Option<ir::Value> {
        let mut tested: Vec<ir::Value> = Vec::new();
        for &(v, known) in words {
            if !known && !self.boxed_here(v) && !tested.contains(&v) {
                tested.push(v);
            }
        }
        let all = (tested.into_iter()).reduce(|a, b| self.b.ins().band(a, b))?;
        Some(self.b.ins().band_imm_u(all, 1))
    }

    /// [`Self::nat_binop`] without the test of an operand that is known to be a scalar (`small`, [`Self::scalars`]),
    /// and only `fast` where both are.
    pub(super) fn nat_binop_known(
        &mut self,
        a: ir::Value,
        b: ir::Value,
        small: [bool; 2],
        ty: ir::Type,
        slow_name: &str,
        fast: impl FnOnce(&mut Self, ir::Value, ir::Value) -> ir::Value,
    ) -> ir::Value {
        let slow = |t: &mut Self| t.call_c(slow_name, &[a, b], &[types::I64, types::I64], ty);
        self.where_small(&[(a, small[0]), (b, small[1])], ty, |t| fast(t, a, b), slow)
    }

    /// Emits `if words are all scalars { fast } else { otherwise }` ([`Self::scalars`]) and returns the result, of type `ty`.
    pub(super) fn where_small(
        &mut self,
        words: &[(ir::Value, bool)],
        ty: ir::Type,
        fast: impl FnOnce(&mut Self) -> ir::Value,
        otherwise: impl FnOnce(&mut Self) -> ir::Value,
    ) -> ir::Value {
        let counts = std::mem::take(&mut self.slow_counts);
        let Some(scalar) = self.scalars(words) else {
            return fast(self);
        };
        let fast_blk = self.b.create_block();
        let slow = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, ty);
        self.b.set_cold_block(slow);
        self.b.ins().brif(scalar, fast_blk, &[], slow, &[]);
        self.b.switch_to_block(fast_blk);
        let v = fast(self);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(slow);
        let v = otherwise(self);
        self.cold_code(|t| t.count_all(&counts));
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        if ty == types::I8 {
            self.facts.bools.insert(r);
        }
        r
    }

    /// `lean_nat_add`. Two small numbers add on their boxed forms: `(a - 1) + b` is `lean_box(x +
    /// y)`, and it carries out of 64 bits exactly when `x + y` is past `LEAN_MAX_SMALL_NAT`, where
    /// `lean_usize_to_nat` makes a big number of it (`lean_big_usize_to_nat`).
    ///
    /// The common case, both small and no carry, is one branch; the rest is cold. (Of a literal and a number
    /// known small with room for it: [`Translator::small_sum`].)
    fn nat_add(&mut self, a: ir::Value, b: ir::Value, known: [bool; 2]) -> ir::Value {
        // spec 047 FR14: the tag test, then the carry branched on as the `add` sets it (a carry
        // combined with the tag test into one condition is materialized: `setb`, `movzx`, `cmp`).
        let add = self.b.create_block();
        let small = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(small);
        let counts = std::mem::take(&mut self.slow_counts);
        if let Some(scalar) = self.scalars(&[(a, known[0]), (b, known[1])]) {
            let big = self.b.create_block();
            self.b.set_cold_block(big);
            self.b.ins().brif(scalar, add, &[], big, &[]);
            self.b.switch_to_block(big);
            let two = [types::I64; 2];
            let v = self.call_c("lean_nat_big_add", &[a, b], &two, types::I64);
            self.cold_code(|t| t.count_all(&counts));
            self.b.ins().jump(join, &[v.into()]);
        } else {
            self.b.ins().jump(add, &[]);
        }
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
        self.b.switch_to_block(join);
        r
    }

    /// `lean_nat_sub`: `x - y`, and 0 where `y` is larger.
    fn nat_sub(&mut self, a: ir::Value, b: ir::Value, ka: Known, kb: Known) -> ir::Value {
        let small = [ka.small, kb.small];
        self.nat_binop_known(a, b, small, types::I64, "lean_nat_big_sub", |t, a, b| {
            if t.jit.by_borrow {
                // `a` less the even word below `b` is the difference's box, and its borrow says where it's below 0: one
                // instruction for both.
                let b = t.b.ins().iadd_imm_s(b, -1);
                let (d, below) = t.b.ins().usub_overflow(a, b);
                let zero = t.b.ins().iconst(types::I64, 1);
                return t.b.ins().select(below, zero, d);
            }
            // Boxing preserves order; `box(x - y) == a - b + 1`.
            let ge = t.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, a, b);
            let d = t.b.ins().isub(a, b);
            let r = t.b.ins().iadd_imm_s(d, 1);
            let zero = t.b.ins().iconst(types::I64, 1);
            t.b.ins().select(ge, r, zero)
        })
    }

    /// `lean_nat_land`, `lean_nat_lor`, `lean_nat_lxor`: of the boxes, whose tags the first two leave where they are.
    fn nat_bits(&mut self, op: NatOp, a: ir::Value, b: ir::Value, small: [bool; 2]) -> ir::Value {
        let slow = match op {
            NatOp::Land => "lean_nat_big_land",
            NatOp::Lor => "lean_nat_big_lor",
            NatOp::Xor => "lean_nat_big_xor",
            _ => unreachable!("no operation on bits"),
        };
        self.nat_binop_known(a, b, small, types::I64, slow, |t, a, b| match op {
            NatOp::Land => t.b.ins().band(a, b),
            NatOp::Lor => t.b.ins().bor(a, b),
            _ => {
                let r = t.b.ins().bxor(a, b);
                t.b.ins().bor_imm_u(r, 1)
            }
        })
    }

    /// `lean_nat_shiftr`: `x >> k`, and 0 for `k` of 64 and more.
    fn nat_shr(&mut self, a: ir::Value, b: ir::Value, ka: Known, kb: Known) -> ir::Value {
        let small = [ka.small, kb.small];
        // The number's box moved by `k` has `x >> k` where a box has its number: only the tag is put back.
        self.nat_binop_known(a, b, small, types::I64, "lean_nat_big_shiftr", |t, a, b| {
            if let Some(k) = kb.literal.filter(|k| *k < 64) {
                let r = t.b.ins().ushr_imm_u(a, k as i64);
                return t.b.ins().bor_imm_u(r, 1);
            }
            let k = t.unbox_small(b);
            let r = t.b.ins().ushr(a, k);
            let r = t.b.ins().bor_imm_u(r, 1);
            let zero = t.b.ins().iconst(types::I64, 1);
            let within = t.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, k, 64);
            t.b.ins().select(within, r, zero)
        })
    }

    /// `lean_nat_pred`: `lean_nat_sub(n, lean_box(1))`.
    fn nat_pred(&mut self, a: ir::Value, ka: Known) -> ir::Value {
        let one = self.b.ins().iconst(types::I64, 3);
        let known = Known {
            small: true,
            literal: Some(1),
        };
        self.nat_sub(a, one, ka, known)
    }

    /// `lean_nat_abs`: a small integer without its sign is a small number. Of another one as `lean.h` has it: negated where it's below 0,
    /// and counted once more where it isn't, for the runtime's `lean_big_int_to_nat` takes the object that it's given.
    fn nat_abs(&mut self, a: ir::Value) -> ir::Value {
        let small = |t: &mut Self| {
            let x = t.int_word(a);
            let n = t.b.ins().iabs(x);
            let n = t.b.ins().uextend(types::I64, n);
            t.box_usize_small(n)
        };
        self.where_small(&[(a, false)], types::I64, small, |t| {
            let two = [types::I64; 2];
            let zero = t.b.ins().iconst(types::I64, 1);
            let below = t.call_c("lean_int_big_lt", &[a, zero], &two, types::I8);
            let [negate, keep, object, join] = std::array::from_fn(|_| t.b.create_block());
            let i = t.b.append_block_param(object, types::I64);
            let r = t.b.append_block_param(join, types::I64);
            for b in [negate, keep, object, join] {
                t.b.set_cold_block(b);
            }
            t.b.ins().brif(below, negate, &[], keep, &[]);
            t.b.switch_to_block(negate);
            let v = t.call_c("lean_int_big_neg", &[a], &two[1..], types::I64);
            let small = t.b.ins().band_imm_u(v, 1);
            t.b.ins()
                .brif(small, join, &[v.into()], object, &[v.into()]);
            t.b.switch_to_block(keep);
            t.cold_code(|t| t.inc(a, 1, false));
            t.b.ins().jump(object, &[a.into()]);
            t.b.switch_to_block(object);
            let n = t.call_c("lean_big_int_to_nat", &[i], &two[1..], types::I64);
            t.b.ins().jump(join, &[n.into()]);
            t.b.switch_to_block(join);
            r
        })
    }

    /// `lean_nat_to_int`, which takes its number: that is the integer, but where it's small and more than a small integer can be.
    fn nat_to_int(&mut self, a: ir::Value) -> ir::Value {
        // (one comparison for nearly all; an object may lie anywhere, and is given back as well)
        let most = self
            .b
            .ins()
            .iconst(types::I64, (i64::from(i32::MAX) << 1) | 1);
        let fits = self.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, a, most);
        let other = self.b.create_block();
        let large = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(other);
        self.b.set_cold_block(large);
        self.b.ins().brif(fits, join, &[a.into()], other, &[]);
        self.b.switch_to_block(other);
        let scalar = self.b.ins().band_imm_u(a, 1);
        self.b.ins().brif(scalar, large, &[], join, &[a.into()]);
        self.b.switch_to_block(large);
        let n = self.unbox_small(a);
        let v = self.call_c("lean_big_size_t_to_int", &[n], &[types::I64], types::I64);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_int_dec_nonneg`.
    fn int_nonneg(&mut self, a: ir::Value) -> ir::Value {
        self.where_small(
            &[(a, false)],
            types::I8,
            |t| {
                let x = t.int_word(a);
                let not_below = IntCC::SignedGreaterThanOrEqual;
                t.b.ins().icmp_imm_s(not_below, x, 0)
            },
            |t| t.call_c("lean_int_big_nonneg", &[a], &[types::I64], types::I8),
        )
    }

    /// `Int.toNat`, which only looks at its number: that is the natural number where it's small and not below 0, and 0 where it's below.
    fn int_to_nat(&mut self, a: ir::Value) -> ir::Value {
        let small = |t: &mut Self| {
            let x = t.int_word(a);
            let below = t.b.ins().icmp_imm_s(IntCC::SignedLessThan, x, 0);
            let zero = t.b.ins().iconst(types::I64, 1);
            t.b.ins().select(below, zero, a)
        };
        self.where_small(&[(a, false)], types::I64, small, |t| {
            let two = [types::I64; 2];
            let zero = t.b.ins().iconst(types::I64, 1);
            let below = t.call_c("lean_int_big_lt", &[a, zero], &two, types::I8);
            let [keep, join] = std::array::from_fn(|_| t.b.create_block());
            let r = t.b.append_block_param(join, types::I64);
            for b in [keep, join] {
                t.b.set_cold_block(b);
            }
            t.b.ins().brif(below, join, &[zero.into()], keep, &[]);
            t.b.switch_to_block(keep);
            t.cold_code(|t| t.inc(a, 1, false));
            let n = t.call_c("lean_big_int_to_nat", &[a], &two[1..], types::I64);
            t.b.ins().jump(join, &[n.into()]);
            t.b.switch_to_block(join);
            r
        })
    }

    /// The 32 bits of the small integer `v`.
    fn int_word(&mut self, v: ir::Value) -> ir::Value {
        let v = self.unbox_small(v);
        self.b.ins().ireduce(types::I32, v)
    }

    /// The quotient or remainder `op` of two integers: the one that rounds to 0 (`lean_int_div`, `lean_int_mod`), or the one whose remainder
    /// isn't below 0 (`lean_int_ediv`, `lean_int_emod`). By 0 a quotient is 0, and a remainder the dividend.
    ///
    /// Two small ones take one division of 32-bit words without a sign, by `|y|`. What rounds to 0 divides `|x|`, and the sign goes on
    /// afterwards. The other kind divides `x`, or `-1 - x` where `x` is below 0: with the quotient `q` and the remainder `r` of that,
    /// `x` is `|y|` times `-1 - q`, and `|y| - 1 - r` more. `-1 - n` is `n` with its bits turned round, as `sign`, all ones, does it.
    fn int_divide(&mut self, op: IntOp, a: ir::Value, b: ir::Value) -> ir::Value {
        let (slow, quotient) = match op {
            IntOp::Div => ("lean_int_big_div", true),
            IntOp::Mod => ("lean_int_big_mod", false),
            IntOp::EDiv => ("lean_int_big_ediv", true),
            IntOp::EMod => ("lean_int_big_emod", false),
            _ => unreachable!("no division"),
        };
        let to_zero = matches!(op, IntOp::Div | IntOp::Mod);
        self.nat_binop(a, b, types::I64, slow, |t, a, b| {
            let (x, y) = (t.int_word(a), t.int_word(b));
            let by_zero = match quotient {
                true => t.b.ins().iconst(types::I64, 1),
                false => a,
            };
            let divide = t.b.create_block();
            let join = t.b.create_block();
            let r = t.b.append_block_param(join, types::I64);
            t.b.ins().brif(y, divide, &[], join, &[by_zero.into()]);
            t.b.switch_to_block(divide);
            let d = t.b.ins().iabs(y);
            let sign = t.b.ins().sshr_imm_u(x, 31);
            let n = match to_zero {
                true => t.b.ins().iabs(x),
                false => t.b.ins().bxor(x, sign),
            };
            let v = if quotient {
                let q = t.b.ins().udiv(n, d);
                // (2^31, of the least one by -1, is none that's small)
                let (q, signs) = match to_zero {
                    true => (t.b.ins().uextend(types::I64, q), t.b.ins().bxor(x, y)),
                    false => {
                        let q = t.b.ins().bxor(q, sign);
                        (t.b.ins().sextend(types::I64, q), y)
                    }
                };
                let minus = t.b.ins().ineg(q);
                let below = t.b.ins().icmp_imm_s(IntCC::SignedLessThan, signs, 0);
                let q = t.b.ins().select(below, minus, q);
                t.int64_to_int(q)
            } else {
                let left = t.b.ins().urem(n, d);
                let left = t.b.ins().bxor(left, sign);
                let left = match to_zero {
                    true => t.b.ins().isub(left, sign),
                    false => {
                        let more = t.b.ins().band(d, sign);
                        t.b.ins().iadd(left, more)
                    }
                };
                let left = t.b.ins().uextend(types::I64, left);
                t.box_usize_small(left)
            };
            t.b.ins().jump(join, &[v.into()]);
            t.b.switch_to_block(join);
            r
        })
    }

    /// `lean_nat_mul`.
    fn nat_mul(&mut self, a: ir::Value, b: ir::Value, ka: Known, kb: Known) -> ir::Value {
        // spec 047 FR13: by a literal k of at least 2 the product is small exactly when the other
        // factor is at most `LEAN_MAX_SMALL_NAT / k`: one compare, no high half of the product.
        let lit = |k: &Known| k.literal.filter(|&n| (2..=u32::MAX as u64).contains(&n));
        let by_literal = match (lit(&kb), lit(&ka)) {
            (Some(k), _) => Some((a, b, ka, k)),
            (None, Some(k)) => Some((b, a, kb, k)),
            _ => None,
        };
        if let Some((x, lit_box, kx, k)) = by_literal {
            return self.nat_binop_known(
                x,
                lit_box,
                [kx.small, true],
                types::I64,
                "lean_nat_big_mul",
                |t, x, _| {
                    let xu = t.unbox_small(x);
                    let over = t.b.ins().icmp_imm_u(
                        IntCC::UnsignedGreaterThan,
                        xu,
                        (LEAN_MAX_SMALL_NAT as u64 / k) as i64,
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
        let small = [ka.small, kb.small];
        self.nat_binop_known(a, b, small, types::I64, "lean_nat_big_mul", |t, a, b| {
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

    /// `lean_nat_div`, `lean_nat_mod`. spec 047 FR3/FR5: by a nonzero literal divisor, no zero test (a power of
    /// two: a shift or a mask; another one: a multiplication, spec 015 FR118); for any other divisor 0 is asked first, in
    /// a branch.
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
        let small = [ka.small, kb.small];
        if let Some(by) = kb.literal.and_then(Divisor::of) {
            return self.nat_by_literal(a, b, ka.small, slow, div, by);
        }
        self.nat_binop_known(a, b, small, types::I64, slow, |t, a, b| {
            let x = t.unbox_small(a);
            let y = t.unbox_small(b);
            // (`x / 0 = 0`, `x % 0 = x`)
            let by_zero = match div {
                true => t.b.ins().iconst(types::I64, 1),
                false => a,
            };
            let [divides, zero, join] = [(); 3].map(|()| t.b.create_block());
            let r = t.b.append_block_param(join, types::I64);
            t.b.set_cold_block(zero);
            t.b.ins().brif(y, divides, &[], zero, &[]);
            t.b.switch_to_block(divides);
            let v = t.divide_words(false, div, x, y);
            let v = t.box_usize_small(v);
            t.b.ins().jump(join, &[v.into()]);
            t.b.switch_to_block(zero);
            t.b.ins().jump(join, &[by_zero.into()]);
            t.b.switch_to_block(join);
            r
        })
    }

    /// `lean_scalar_to_int64`: a small `Int`'s value (32 bits on 64-bit platforms, as in `lean.h`).
    fn int_unbox(&mut self, a: ir::Value) -> ir::Value {
        let x = self.int_word(a);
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
    fn int_arith(&mut self, a: ir::Value, b: ir::Value, op: IntArith) -> ir::Value {
        let slow = match op {
            IntArith::Add => "lean_int_big_add",
            IntArith::Sub => "lean_int_big_sub",
            IntArith::Mul => "lean_int_big_mul",
        };
        self.nat_binop(a, b, types::I64, slow, |t, a, b| {
            let (x, y) = (t.int_word(a), t.int_word(b));
            t.small_int(op, x, y)
        })
    }

    /// `x op y`, of two numbers of 32 bits, as an integer: the operation's own overflow says whether that's a small one.
    fn small_int(&mut self, op: IntArith, x: ir::Value, y: ir::Value) -> ir::Value {
        let ins = self.b.ins();
        let (v, over) = match op {
            IntArith::Add => ins.sadd_overflow(x, y),
            IntArith::Sub => ins.ssub_overflow(x, y),
            IntArith::Mul => ins.smul_overflow(x, y),
        };
        let small = self.b.create_block();
        let large = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(large);
        self.b.ins().brif(over, large, &[], small, &[]);
        self.b.switch_to_block(small);
        // `lean_box((unsigned)((int)n))`: the number's 32 bits zero extended, the only box
        // of a small integer (C compares two such boxes as words, `lean_int_eq`).
        let v = self.b.ins().uextend(types::I64, v);
        let v = self.box_usize_small(v);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(large);
        let [x, y] = [x, y].map(|v| self.b.ins().sextend(types::I64, v));
        let v = match op {
            IntArith::Add => self.b.ins().iadd(x, y),
            IntArith::Sub => self.b.ins().isub(x, y),
            IntArith::Mul => self.b.ins().imul(x, y),
        };
        let v = self.call_c("lean_big_int64_to_int", &[v], &[types::I64], types::I64);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// spec 015 FR27: `lean_int_neg`: 0 less a small integer, or a big one's `lean_int_big_neg`.
    fn int_neg(&mut self, a: ir::Value) -> ir::Value {
        self.where_small(
            &[(a, false)],
            types::I64,
            |t| {
                let x = t.int_word(a);
                let zero = t.b.ins().iconst(types::I32, 0);
                t.small_int(IntArith::Sub, zero, x)
            },
            |t| t.call_c("lean_int_big_neg", &[a], &[types::I64], types::I64),
        )
    }

    /// `lean_int64_to_int`: `v` small (`LEAN_MIN_SMALL_INT..=LEAN_MAX_SMALL_INT`) boxed, else a big
    /// integer (cold).
    fn int64_to_int(&mut self, v: ir::Value) -> ir::Value {
        // (it's small if its low 32 bits say all of it)
        let w = self.b.ins().ireduce(types::I32, v);
        let of_w = self.b.ins().sextend(types::I64, w);
        let small = self.b.ins().icmp(IntCC::Equal, of_w, v);
        let fast = self.b.create_block();
        let big = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(big);
        self.b.ins().brif(small, fast, &[], big, &[]);
        self.b.switch_to_block(fast);
        // `lean_box((unsigned)((int)n))`: the number's 32 bits zero extended, the only box
        // of a small integer (C compares two such boxes as words, `lean_int_eq`).
        let z = self.b.ins().uextend(types::I64, w);
        let boxed = self.box_usize_small(z);
        self.b.ins().jump(join, &[boxed.into()]);
        self.b.switch_to_block(big);
        let o = self.call_c("lean_big_int64_to_int", &[v], &[types::I64], types::I64);
        self.b.ins().jump(join, &[o.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// spec 015 FR27: `lean_int_dec_lt` / `_le` on two small integers compare their values.
    fn int_cmp(&mut self, a: ir::Value, b: ir::Value, cc: IntCC, slow: &str) -> ir::Value {
        self.nat_binop(a, b, types::I8, slow, |t, a, b| {
            let (x, y) = (t.int_word(a), t.int_word(b));
            t.b.ins().icmp(cc, x, y)
        })
    }

    /// `op`, a comparison, of two natural numbers, those of them known small (`small`) not tested.
    pub(super) fn nat_cmp(
        &mut self,
        op: NatOp,
        a: ir::Value,
        b: ir::Value,
        small: [bool; 2],
    ) -> ir::Value {
        let (cc, slow) = nat_comparison(op);
        self.nat_binop_known(a, b, small, types::I8, slow, |t, a, b| {
            t.cmp_small(cc, a, b)
        })
    }

    /// `cc` of two boxed small numbers, which compare like the numbers. spec 047 FR16: two that this code boxed compare
    /// as the numbers themselves (no box made for the comparison: an array's size was boxed only to be compared).
    pub(super) fn cmp_small(&mut self, cc: IntCC, a: ir::Value, b: ir::Value) -> ir::Value {
        let unboxed = &self.facts.unboxed;
        let (a, b) = match (unboxed.get(&a), unboxed.get(&b)) {
            (Some(&x), Some(&y)) => (x, y),
            _ => (a, b),
        };
        self.b.ins().icmp(cc, a, b)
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
    /// FR3: no tag test).
    fn array_get(
        &mut self,
        def: ir::Value,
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
        let counts = std::mem::take(&mut self.slow_counts);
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
            t.inc(def, 1, true);
            let v = t.call_c("lean_array_get_panic", &[def], &[types::I64], types::I64);
            t.count_all(&counts);
            v
        });
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean.h`'s functions of arrays of bytes and of floating-point numbers (`lean_sarray_object`: the size at 8, the capacity at 16,
    /// the elements, of type `ty`, from 24).
    fn scalar_array(&mut self, ty: ir::Type, op: ScalarsOp, args: &Args) -> ir::Value {
        use ScalarsOp as S;
        let a = args[0];
        let (small, once) = (args.known(1).small, args.once);
        match op {
            S::Size => self.b.ins().load(types::I64, NOTRAP, a, 8),
            S::BytesSize | S::FloatsSize => {
                let n = self.b.ins().load(types::I64, NOTRAP, a, 8);
                self.box_usize_small(n)
            }
            S::BytesUGet | S::FloatsUGet => {
                let p = self.scalar_at(ty, a, args[1]);
                self.b.ins().load(ty, NOTRAP, p, 24)
            }
            S::BytesFGet | S::FloatsFGet => {
                let i = self.unbox_small(args[1]);
                let p = self.scalar_at(ty, a, i);
                self.b.ins().load(ty, NOTRAP, p, 24)
            }
            S::BytesGet | S::FloatsGet => self.scalars_get(ty, a, args[1], small),
            S::BytesUSet | S::FloatsUSet => self.scalars_uset(a, args[1], args[2], once),
            S::BytesFSet | S::FloatsFSet => {
                let i = self.unbox_small(args[1]);
                self.scalars_uset(a, i, args[2], once)
            }
            S::BytesSet | S::FloatsSet => self.scalars_set(a, args[1], args[2], small, once),
            S::BytesPush => self.scalars_push("lean_byte_array_push", a, args[1], once),
            S::FloatsPush => self.scalars_push("lean_float_array_push", a, args[1], once),
            S::BytesEmpty | S::FloatsEmpty => unreachable!("a call"),
        }
    }

    /// 24 bytes before the element `i` of the scalar array `a`.
    fn scalar_at(&mut self, ty: ir::Type, a: ir::Value, i: ir::Value) -> ir::Value {
        let at = match ty.bytes() {
            1 => i,
            n => self.b.ins().ishl_imm_u(i, i64::from(n.trailing_zeros())),
        };
        self.b.ins().iadd(a, at)
    }

    /// Whether `i`, a `Nat`, is below the size of the scalar array `a`, and `i` as a word if it is. `small`: it's known to be a small number
    /// (spec 015 FR46).
    fn is_in_scalars(&mut self, a: ir::Value, i: ir::Value, small: bool) -> (ir::Value, ir::Value) {
        let at = self.unbox_small(i);
        let size = self.b.ins().load(types::I64, NOTRAP, a, 8);
        let below = self.b.ins().icmp(IntCC::UnsignedLessThan, at, size);
        if small {
            return (below, at);
        }
        // (one branch: a number that's an object is no index of any array)
        let scalar = self.b.ins().band_imm_u(i, 1);
        let below = self.b.ins().uextend(types::I64, below);
        (self.b.ins().band(scalar, below), at)
    }

    /// `lean_byte_array_get`, `lean_float_array_get`: 0 where `i` is no index.
    fn scalars_get(&mut self, ty: ir::Type, a: ir::Value, i: ir::Value, small: bool) -> ir::Value {
        let (is_in, at) = self.is_in_scalars(a, i, small);
        let ok = self.b.create_block();
        let out = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, ty);
        self.b.set_cold_block(out);
        self.b.ins().brif(is_in, ok, &[], out, &[]);
        self.b.switch_to_block(ok);
        let p = self.scalar_at(ty, a, at);
        let v = self.b.ins().load(ty, NOTRAP, p, 24);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(out);
        let zero = match ty {
            types::F64 => self.b.ins().f64const(0.0),
            _ => self.b.ins().iconst(ty, 0),
        };
        self.b.ins().jump(join, &[zero.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_byte_array_uset`, `lean_float_array_uset`: in place where nobody else holds `a`, else in a copy.
    /// `once`: nothing else holds `a` ([`Args::once`]), as in the functions below.
    fn scalars_uset(&mut self, a: ir::Value, i: ir::Value, v: ir::Value, once: bool) -> ir::Value {
        let ty = self.b.func.dfg.value_type(v);
        let r = match once {
            true => a,
            false => self.ensure_exclusive_scalars(ty, a),
        };
        let p = self.scalar_at(ty, r, i);
        self.b.ins().store(NOTRAP, v, p, 24);
        r
    }

    /// `lean_sarray_ensure_exclusive`, for an array of `ty`s.
    fn ensure_exclusive_scalars(&mut self, ty: ir::Type, a: ir::Value) -> ir::Value {
        let excl = self.is_exclusive(a);
        let copy = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(copy);
        self.b.ins().brif(excl, join, &[a.into()], copy, &[]);
        self.b.switch_to_block(copy);
        // (stock Lean's runtime has no other names for it before v4.35.0)
        let copies = match ty {
            types::F64 => "lean_copy_float_array",
            _ => "lean_copy_byte_array",
        };
        let own = self.call_c(copies, &[a], &[types::I64], types::I64);
        self.b.ins().jump(join, &[own.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_byte_array_set`, `lean_float_array_set`: `a` itself where `i` is no index.
    fn scalars_set(
        &mut self,
        a: ir::Value,
        i: ir::Value,
        v: ir::Value,
        small: bool,
        once: bool,
    ) -> ir::Value {
        let (is_in, at) = self.is_in_scalars(a, i, small);
        let ok = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.ins().brif(is_in, ok, &[], join, &[a.into()]);
        self.b.switch_to_block(ok);
        let own = self.scalars_uset(a, at, v, once);
        self.b.ins().jump(join, &[own.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// spec 015 FR53: `lean_byte_array_push`, `lean_float_array_push`: one that nobody else holds and that has room takes the element in
    /// place (`m_data[m_size++] = v`); any other goes through the runtime's function `by`, which copies or grows it.
    fn scalars_push(
        &mut self,
        by: &'static str,
        a: ir::Value,
        v: ir::Value,
        once: bool,
    ) -> ir::Value {
        let ty = self.b.func.dfg.value_type(v);
        let excl = (!once).then(|| self.is_exclusive(a));
        let size = self.b.ins().load(types::I64, NOTRAP, a, 8);
        let cap = self.b.ins().load(types::I64, NOTRAP, a, 16);
        let room = self.b.ins().icmp(IntCC::UnsignedLessThan, size, cap);
        let fast = match excl {
            None => room,
            Some(excl) => self.b.ins().band(excl, room),
        };
        let in_place = self.b.create_block();
        let slow = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(slow);
        self.b.ins().brif(fast, in_place, &[], slow, &[]);
        self.b.switch_to_block(in_place);
        let p = self.scalar_at(ty, a, size);
        self.b.ins().store(NOTRAP, v, p, 24);
        let grown = self.b.ins().iadd_imm_u(size, 1);
        self.b.ins().store(NOTRAP, grown, a, 8);
        self.b.ins().jump(join, &[a.into()]);
        self.b.switch_to_block(slow);
        let own = self.call_c(by, &[a, v], &[types::I64, ty], types::I64);
        self.b.ins().jump(join, &[own.into()]);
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
    fn array_uset(&mut self, a: ir::Value, i: ir::Value, v: ir::Value, once: bool) -> ir::Value {
        let r = match once {
            true => a,
            false => self.ensure_exclusive_array(a),
        };
        let off = self.b.ins().ishl_imm_u(i, 3);
        let p = self.b.ins().iadd(r, off);
        let old = self.b.ins().load(types::I64, NOTRAP, p, 24);
        self.b.ins().store(NOTRAP, v, p, 24);
        self.dec(old, true);
        r
    }

    /// `lean_array_set`.
    /// `small`: the index is known small (spec 047 FR3, as [`Self::array_get`]).
    fn array_set(
        &mut self,
        a: ir::Value,
        i: ir::Value,
        v: ir::Value,
        small: bool,
        once: bool,
    ) -> ir::Value {
        let check = self.b.create_block();
        let ok = self.b.create_block();
        let panic = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(panic);
        let counts = std::mem::take(&mut self.slow_counts);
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
        let res = self.array_uset(a, idx, v, once);
        self.b.ins().jump(join, &[res.into()]);
        self.b.switch_to_block(panic);
        let res = self.call_c(
            "lean_array_set_panic",
            &[a, v],
            &[types::I64, types::I64],
            types::I64,
        );
        self.cold_code(|t| t.count_all(&counts));
        self.b.ins().jump(join, &[res.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_array_uswap`.
    fn array_uswap(&mut self, a: ir::Value, i: ir::Value, j: ir::Value, once: bool) -> ir::Value {
        let r = match once {
            true => a,
            false => self.ensure_exclusive_array(a),
        };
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
    fn array_swap(
        &mut self,
        a: ir::Value,
        [i, j]: [ir::Value; 2],
        small: bool,
        once: bool,
    ) -> ir::Value {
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
        let res = self.array_uswap(a, ui, uj, once);
        self.b.ins().jump(join, &[res.into()]);
        self.b.switch_to_block(join);
        r
    }
}
