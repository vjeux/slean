//! spec 015 FR110, FR114, FR116: the instructions that run in place of `lean.h`'s functions on words, floating-point numbers and arrays,
//! written out in Lean as the code generator gives them to Cranelift. `proofs/MachineCode.lean` has them between two lines, and proves of each that it gives what Lean's definition does.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use cranelift_codegen::ir::{self, AbiParam, InstBuilder as _, InstructionData as I, Opcode as O};
use cranelift_module::Linkage;

use super::divisor::Divisor;
use super::leaves::Leaves;
use super::ops::{self, Args, Known};
use super::{Jit, aot, test_env};
use crate::abi::{self, Runtime::*};
use crate::c_fn::{ArrayOp, CFn, Counts, FloatOp, IntOp, MathOp, NatOp, ScalarsOp, Word, WordOp};
use crate::name::Name;

/// The arguments and the result of `f` in C, where they are numbers. An object is one, too: its address, and so is a natural number or an
/// integer, or a small one with its tag.
fn signature(f: CFn) -> Option<(Vec<ir::Type>, ir::Type)> {
    use ir::types::{F64, I8, I64};
    let ty = ops::word;
    Some(match f {
        CFn::Word(w, op) => match op {
            WordOp::Add | WordOp::Sub | WordOp::Mul | WordOp::Div | WordOp::Mod => {
                (vec![ty(w); 2], ty(w))
            }
            WordOp::Land | WordOp::Lor | WordOp::Xor | WordOp::Shl | WordOp::Shr => {
                (vec![ty(w); 2], ty(w))
            }
            WordOp::Complement | WordOp::Neg | WordOp::Abs | WordOp::Log2 => (vec![ty(w)], ty(w)),
            WordOp::DecEq | WordOp::DecLt | WordOp::DecLe => (vec![ty(w); 2], I8),
            WordOp::OfNat | WordOp::OfInt => (vec![I64], ty(w)),
            WordOp::ToNat | WordOp::ToInt => (vec![ty(w)], I64),
        },
        CFn::Convert(from, to) => (vec![ty(from)], ty(to)),
        CFn::OfBool(w) => (vec![I8], ty(w)),
        CFn::MixHash => (vec![I64; 2], I64),
        CFn::Nat(op) => match op {
            NatOp::Add | NatOp::Sub | NatOp::Mul | NatOp::Div | NatOp::Mod => (vec![I64; 2], I64),
            NatOp::Land | NatOp::Lor | NatOp::Xor | NatOp::Shr => (vec![I64; 2], I64),
            NatOp::DecEq | NatOp::DecLt | NatOp::DecLe => (vec![I64; 2], I8),
            NatOp::Pred | NatOp::Abs | NatOp::ToInt => (vec![I64], I64),
            // (calls)
            NatOp::Pow | NatOp::Gcd | NatOp::Shl | NatOp::Log2 => return None,
        },
        CFn::Int(op) => match op {
            IntOp::Add | IntOp::Sub | IntOp::Mul => (vec![I64; 2], I64),
            IntOp::Div | IntOp::Mod | IntOp::EDiv | IntOp::EMod => (vec![I64; 2], I64),
            IntOp::Neg | IntOp::ToNat => (vec![I64], I64),
            IntOp::DecEq | IntOp::DecLt | IntOp::DecLe => (vec![I64; 2], I8),
            IntOp::DecNonneg => (vec![I64], I8),
            // (calls)
            IntOp::NegSuccOfNat => return None,
        },
        CFn::Float(f, op) => {
            let x = ops::float(f);
            match op {
                FloatOp::Add | FloatOp::Sub | FloatOp::Mul | FloatOp::Div => (vec![x; 2], x),
                FloatOp::Minimum | FloatOp::Maximum => (vec![x; 2], x),
                FloatOp::MinimumNumber | FloatOp::MaximumNumber => (vec![x; 2], x),
                FloatOp::Negate => (vec![x], x),
                FloatOp::Beq | FloatOp::DecLt | FloatOp::DecLe => (vec![x; 2], I8),
                FloatOp::ToBits => (vec![x], x.as_int()),
                FloatOp::OfBits => (vec![x.as_int()], x),
            }
        }
        CFn::OfFloat(f, w) => (vec![ops::float(f)], ty(w)),
        CFn::ToFloat(w, f) => (vec![ty(w)], ops::float(f)),
        CFn::ToOther(f) => (vec![ops::float(f)], ops::float(f.other())),
        CFn::Scalars(op) => match op {
            ScalarsOp::Size | ScalarsOp::BytesSize | ScalarsOp::FloatsSize => (vec![I64], I64),
            ScalarsOp::BytesFGet | ScalarsOp::BytesUGet | ScalarsOp::BytesGet => (vec![I64; 2], I8),
            ScalarsOp::FloatsFGet | ScalarsOp::FloatsUGet | ScalarsOp::FloatsGet => {
                (vec![I64; 2], F64)
            }
            ScalarsOp::BytesFSet | ScalarsOp::BytesUSet | ScalarsOp::BytesSet => {
                (vec![I64, I64, I8], I64)
            }
            ScalarsOp::FloatsFSet | ScalarsOp::FloatsUSet | ScalarsOp::FloatsSet => {
                (vec![I64, I64, F64], I64)
            }
            ScalarsOp::BytesPush => (vec![I64, I8], I64),
            ScalarsOp::FloatsPush => (vec![I64, F64], I64),
            // (calls)
            ScalarsOp::BytesEmpty | ScalarsOp::FloatsEmpty => return None,
        },
        CFn::Array(op) => match op {
            ArrayOp::FSet | ArrayOp::USet | ArrayOp::Set => (vec![I64; 3], I64),
            ArrayOp::FSwap | ArrayOp::USwap | ArrayOp::Swap => (vec![I64; 3], I64),
            // (calls, and what only reads an array)
            _ => return None,
        },
        CFn::Math(..) | CFn::String(_) => return None,
    })
}

/// The literal that a second operand is ([`function`]), one that no code has by itself.
const LITERAL: i64 = 0x5a;

/// The numbers that the generator computes from literals ([`Leaves`], [`Divisor`]), by their names in Lean: any ones here, that no code has
/// by itself.
const COMPUTED: [(i64, &str); 11] = [
    (0x5b, "rest"),
    (0x5c, "inverse"),
    (0x5d, "twos"),
    (0x5e, "times"),
    (0x5f, "shift"),
    (COUNT, "count"),
    (POWER + 1, "more"),
    ((2 << POWER) - 1, "mask"),
    (FACTOR, "factor"),
    (i64::MAX / FACTOR, "most"),
    (2 * TERM, "twice"),
];

/// The literals here that a number is shifted by and multiplied by, and the one that says which power of two it's divided by.
const COUNT: i64 = 0x2b;
const FACTOR: i64 = 0x2d;
const TERM: i64 = 0x33;
const POWER: i64 = 0x29;

/// What kind of literal the last operand, its box, is known to be.
#[derive(Clone, Copy, PartialEq)]
enum Literal {
    /// How far the first one is shifted, less than 64.
    Count,
    /// What it's multiplied by: 2 at least, and one of 32 bits.
    Factor,
    /// The same, but it's the first one that is the literal; and the last one that's small, where one more is.
    FirstFactor,
    /// What's added to it, a small number that has room for it.
    Term,
    /// The first one is divided by it: a power of two, or not.
    Power,
    Other,
}

/// What the code around a remainder has told of it: whether it leaves a literal is asked, of a number that's known small or not.
#[derive(Clone, Copy, PartialEq)]
enum Remainder {
    OfWord,
    OfNat,
    OfSmall,
}

/// What the code around an operation has told of its operand, where that makes a difference to the instructions.
#[derive(Clone, Copy, PartialEq)]
enum Told {
    Nothing,
    /// The last one is a literal, and no parameter.
    Literal,
    /// Its top bit is clear, as it's a mask of the parameter.
    Masked,
    /// It's the box of a number, the parameter, made in this function. (Of two that are compared, both are.)
    Boxed,
    /// Each is a small number.
    Small,
    /// The first one is, or the last.
    FirstSmall,
    LastSmall,
    /// The last one is the first.
    Twice,
    /// The second one, an array's index, is a small number.
    AtSmall,
    /// It's the box of a number, the parameter, made in this function.
    AtBoxed,
    /// The last one is a literal; and whether the first one is a small number.
    By(Literal, bool),
    /// Only a comparison with a literal reads the remainder, and that's what the function gives.
    Leaves(Remainder),
    /// Nothing else holds the array that it changes, and this of its index.
    Once(At),
}

/// What is told of an array's index.
#[derive(Clone, Copy, PartialEq)]
enum At {
    Nothing,
    Small,
    Boxed,
}

impl Told {
    /// What can be told of `f`'s operand.
    fn of(f: CFn) -> &'static [Told] {
        match f {
            CFn::Word(w, WordOp::Mod) if !w.is_signed() => &[
                Told::Nothing,
                Told::Literal,
                Told::Leaves(Remainder::OfWord),
            ],
            CFn::Word(_, WordOp::Div | WordOp::Mod) => &[Told::Nothing, Told::Literal],
            CFn::Word(Word::U64 | Word::Usize, WordOp::ToNat) => &[Told::Nothing, Told::Masked],
            CFn::Word(_, WordOp::OfNat | WordOp::OfInt) => &[Told::Nothing, Told::Boxed],
            CFn::Nat(NatOp::Mod) => &[
                Told::Nothing,
                Told::Small,
                Told::FirstSmall,
                Told::LastSmall,
                Told::Twice,
                Told::By(Literal::Power, false),
                Told::By(Literal::Power, true),
                Told::By(Literal::Other, false),
                Told::By(Literal::Other, true),
                Told::Leaves(Remainder::OfNat),
                Told::Leaves(Remainder::OfSmall),
            ],
            CFn::Nat(NatOp::Div) => &[
                Told::Nothing,
                Told::Small,
                Told::FirstSmall,
                Told::LastSmall,
                Told::Twice,
                Told::By(Literal::Power, false),
                Told::By(Literal::Power, true),
                Told::By(Literal::Other, false),
                Told::By(Literal::Other, true),
            ],
            CFn::Nat(NatOp::Shr) => &[
                Told::Nothing,
                Told::Small,
                Told::FirstSmall,
                Told::LastSmall,
                Told::Twice,
                Told::By(Literal::Count, false),
                Told::By(Literal::Count, true),
            ],
            CFn::Nat(NatOp::Mul) => &[
                Told::Nothing,
                Told::Small,
                Told::FirstSmall,
                Told::LastSmall,
                Told::Twice,
                Told::By(Literal::Factor, false),
                Told::By(Literal::Factor, true),
                Told::By(Literal::FirstFactor, false),
                Told::By(Literal::FirstFactor, true),
            ],
            CFn::Nat(NatOp::Add) => &[
                Told::Nothing,
                Told::Small,
                Told::FirstSmall,
                Told::LastSmall,
                Told::Twice,
                Told::By(Literal::Term, true),
            ],
            CFn::Nat(NatOp::DecEq | NatOp::DecLt | NatOp::DecLe) => &[
                Told::Nothing,
                Told::Small,
                Told::FirstSmall,
                Told::LastSmall,
                Told::Twice,
                Told::Boxed,
            ],
            CFn::Nat(NatOp::Pred) => &[Told::Nothing, Told::Small],
            CFn::Nat(NatOp::Abs | NatOp::ToInt) => &[Told::Nothing],
            CFn::Nat(_) => &[
                Told::Nothing,
                Told::Small,
                Told::FirstSmall,
                Told::LastSmall,
                Told::Twice,
            ],
            CFn::Scalars(op) => match op {
                ScalarsOp::BytesGet | ScalarsOp::FloatsGet => {
                    &[Told::Nothing, Told::AtSmall, Told::AtBoxed]
                }
                ScalarsOp::BytesSet | ScalarsOp::FloatsSet => &[
                    Told::Nothing,
                    Told::AtSmall,
                    Told::AtBoxed,
                    Told::Once(At::Nothing),
                    Told::Once(At::Small),
                    Told::Once(At::Boxed),
                ],
                ScalarsOp::BytesFGet | ScalarsOp::FloatsFGet => &[Told::Nothing, Told::AtBoxed],
                ScalarsOp::BytesFSet | ScalarsOp::FloatsFSet => &[
                    Told::Nothing,
                    Told::AtBoxed,
                    Told::Once(At::Nothing),
                    Told::Once(At::Boxed),
                ],
                ScalarsOp::BytesUSet
                | ScalarsOp::FloatsUSet
                | ScalarsOp::BytesPush
                | ScalarsOp::FloatsPush => &[Told::Nothing, Told::Once(At::Nothing)],
                _ => &[Told::Nothing],
            },
            CFn::Array(op) => match op {
                ArrayOp::Set => &[
                    Told::Nothing,
                    Told::AtSmall,
                    Told::AtBoxed,
                    Told::Once(At::Nothing),
                    Told::Once(At::Small),
                    Told::Once(At::Boxed),
                ],
                ArrayOp::FSet => &[
                    Told::Nothing,
                    Told::AtBoxed,
                    Told::Once(At::Nothing),
                    Told::Once(At::Boxed),
                ],
                ArrayOp::Swap => &[
                    Told::Nothing,
                    Told::AtSmall,
                    Told::Once(At::Nothing),
                    Told::Once(At::Small),
                ],
                _ => &[Told::Nothing, Told::Once(At::Nothing)],
            },
            _ => &[Told::Nothing],
        }
    }

    /// The namespace of the definitions in Lean.
    fn name(self) -> &'static str {
        match self {
            Told::Nothing => "",
            Told::Literal => "byLiteral.",
            Told::Masked => "ofMasked.",
            Told::Boxed => "ofBoxed.",
            Told::Small => "ofSmall.",
            Told::FirstSmall => "ofFirstSmall.",
            Told::LastSmall => "ofLastSmall.",
            Told::Twice => "ofItself.",
            Told::AtSmall => "atSmall.",
            Told::AtBoxed => "atBoxed.",
            Told::By(Literal::Count | Literal::Factor, false) => "byLiteral.",
            Told::By(Literal::Count | Literal::Factor, true) => "ofSmall.byLiteral.",
            Told::By(Literal::FirstFactor, false) => "byFirst.",
            Told::By(Literal::FirstFactor, true) => "ofSmall.byFirst.",
            Told::By(Literal::Term, _) => "inRoom.",
            Told::By(Literal::Power, false) => "byPower.",
            Told::By(Literal::Power, true) => "ofSmall.byPower.",
            Told::By(Literal::Other, false) => "byOther.",
            Told::By(Literal::Other, true) => "ofSmall.byOther.",
            Told::Once(At::Nothing) => "heldOnce.",
            Told::Once(At::Small) => "atSmall.heldOnce.",
            Told::Once(At::Boxed) => "atBoxed.heldOnce.",
            Told::Leaves(Remainder::OfSmall) => "ofSmall.leaves.",
            Told::Leaves(_) => "leaves.",
        }
    }
}

/// The definition of `f` in Lean, where this is `told`, for the machine that `jit` compiles for.
fn lean_name(jit: &Jit, f: CFn, told: Told) -> String {
    let of = match (jit.by_borrow, jit.short_apart) {
        (true, true) => "",
        (false, _) => "noBorrow.",
        (_, false) => "whole.",
    };
    format!("{of}{}{}", told.name(), f.symbol())
}

/// The Cranelift function of `f` and nothing else, where this is `told`.
fn function(
    jit: &mut Jit,
    f: CFn,
    (params, result): &(Vec<ir::Type>, ir::Type),
    told: Told,
) -> ir::Function {
    let mut sig = jit.m().make_signature();
    sig.params.extend(params.iter().map(|t| AbiParam::new(*t)));
    sig.returns.push(AbiParam::new(*result));
    let name = Name::from_dotted(&format!("written.{}", lean_name(jit, f, told)));
    let id = jit
        .m()
        .declare_function(&name.to_string(), Linkage::Local, &sig)
        .unwrap();
    let code = ops::code(f).unwrap_or_else(|| panic!("no instructions for {}", f.symbol()));
    let mut made = None;
    let ty = *params.last().expect("an operand");
    aot::define_with(jit, id, sig, &name, |t, values| {
        let mut values = values.to_vec();
        let first = values[0];
        if matches!(told, Told::AtBoxed | Told::Once(At::Boxed)) {
            values[1] = t.box_usize_small(values[1]);
        }
        if told == Told::Boxed && values.len() == 2 {
            values[0] = t.box_usize_small(values[0]);
        }
        let last = values.last_mut().expect("an operand");
        match told {
            Told::Nothing | Told::Small | Told::FirstSmall | Told::LastSmall => {}
            Told::AtSmall | Told::AtBoxed | Told::Leaves(_) | Told::Once(_) => {}
            Told::By(..) => {}
            Told::Twice => *last = first,
            Told::Literal => *last = t.b.ins().iconst(ty, LITERAL),
            Told::Masked => *last = t.b.ins().band_imm_u(*last, i64::MAX),
            Told::Boxed => *last = t.box_usize_small(*last),
        }
        let values = values.as_slice();
        let known = |k: usize| Known {
            small: match told {
                Told::Small => true,
                Told::FirstSmall => k == 0,
                Told::LastSmall => k + 1 == values.len(),
                Told::AtSmall | Told::Once(At::Small) => k > 0,
                Told::By(Literal::FirstFactor, small) => small || k == 0,
                Told::By(_, small) => small || k > 0,
                _ => false,
            },
            literal: match told {
                Told::By(Literal::Count, _) if k > 0 => Some(COUNT as u64),
                Told::By(Literal::Factor, _) if k > 0 => Some(FACTOR as u64),
                Told::By(Literal::FirstFactor, _) if k == 0 => Some(FACTOR as u64),
                _ => None,
            },
        };
        let known: Vec<Known> = (0..values.len()).map(known).collect();
        let r = match told {
            Told::Leaves(of) => {
                let [rest, inverse, twos, most, ..] = COMPUTED.map(|(n, _)| n as u64);
                let numbers = Leaves {
                    ty,
                    rest,
                    inverse,
                    twos,
                    most,
                };
                match of {
                    Remainder::OfWord => t.leaves(values[0], numbers),
                    of => t.nat_leaves(values[0], values[1], of == Remainder::OfSmall, numbers),
                }
            }
            Told::By(by @ (Literal::Power | Literal::Other), small) => {
                let by = match by {
                    Literal::Power => Divisor::Power(POWER as u32),
                    _ => Divisor::Other {
                        times: COMPUTED[3].0 as u64,
                        shift: COMPUTED[4].0 as u32,
                    },
                };
                let (slow, div) = match f {
                    CFn::Nat(NatOp::Div) => (lean_nat_big_div, true),
                    _ => (lean_nat_big_mod, false),
                };
                t.nat_by_literal(values[0], values[1], small, slow, div, by)
            }
            Told::By(Literal::Term, _) => t.sum_in_room(values[0], TERM as u64),
            _ => t.run(
                code,
                &Args {
                    values,
                    known: &known,
                    once: matches!(told, Told::Once(_)),
                },
            ),
        };
        t.b.ins().return_(&[r]);
        made = Some(t.b.func.clone());
        Ok(())
    })
    .unwrap();
    made.expect("it was compiled")
}

/// `f` as a definition of Lean's, each instruction a line and called as Cranelift calls it.
struct Lean<'a> {
    f: &'a ir::Function,
    out: String,
    /// The runtime's functions that it calls, and of each what it takes and gives, if anything.
    calls: BTreeMap<String, (Vec<ir::Type>, Option<ir::Type>)>,
    /// What this function calls, by the generator's numbers.
    names: &'a dyn Fn(ir::FuncRef) -> String,
    /// Whether it changes memory, `m`: it returns that as well, and the function that it calls does too.
    changes: bool,
    /// The values that an instruction reads.
    read: BTreeSet<ir::Value>,
    /// The numbers of [`COMPUTED`] that it has.
    computed: BTreeSet<&'static str>,
}

/// The name of `n`, if it's one of [`COMPUTED`].
fn computed(n: i64) -> Option<&'static str> {
    let of = COMPUTED.iter().find(|(k, _)| *k == n);
    of.map(|(_, name)| *name)
}

impl Lean<'_> {
    fn v(&self, v: ir::Value) -> String {
        self.f.dfg.resolve_aliases(v).to_string()
    }

    fn all(&self, vs: &[ir::Value]) -> String {
        vs.iter().map(|v| format!(" {}", self.v(*v))).collect()
    }

    fn ty(&self, v: ir::Value) -> ir::Type {
        self.f.dfg.value_type(v)
    }

    /// Where `to` goes, its parameters given, after `n` spaces.
    fn go(&mut self, to: ir::BlockCall, n: usize) {
        let pad = " ".repeat(n);
        let lists = &self.f.dfg.value_lists;
        let given: Vec<_> = to.args(lists).collect();
        let to = to.block(lists);
        for (p, a) in self.f.dfg.block_params(to).iter().zip(given) {
            let a = a.as_value().expect("a value");
            let _ = writeln!(self.out, "{pad}let {p} := {}", self.v(a));
        }
        self.block(to, n);
    }

    /// The instructions from the beginning of `b` to a `return`, after `n` spaces. (Where two ways meet, what's behind is written twice.)
    fn block(&mut self, b: ir::Block, n: usize) {
        let pad = " ".repeat(n);
        for i in self.f.layout.block_insts(b) {
            let data = &self.f.dfg.insts[i];
            let (op, of) = (data.opcode(), self.f.dfg.inst_args(i));
            let args = self.all(of);
            let results = self.f.dfg.inst_results(i);
            // (an instruction on floating-point numbers has their type in its name; which bits it gives for what's no number, the
            // processor chooses)
            let floats = of.iter().map(|v| self.ty(*v)).find(|t| t.is_float());
            let on = floats.map_or(op.to_string(), |t| format!("{op}_{t}"));
            let line = match (data, results) {
                (I::UnaryImm { imm, .. }, [r]) if imm.bits() == LITERAL => {
                    format!("let {r} := literal")
                }
                (I::UnaryImm { imm, .. }, [r]) if computed(imm.bits()).is_some() => {
                    let name = computed(imm.bits()).expect("one of these");
                    self.computed.insert(name);
                    format!("let {r} := {name}")
                }
                (I::UnaryImm { imm, .. }, [r]) => {
                    let w = self.ty(*r).bits();
                    let mask = u64::MAX >> (64 - w);
                    format!("let {r} := iconst {w} 0x{:x}", imm.bits() as u64 & mask)
                }
                (I::UnaryIeee64 { imm, .. }, [r]) => {
                    format!("let {r} := f64const 0x{:x}", imm.bits())
                }
                (I::UnaryIeee32 { imm, .. }, [r]) => {
                    format!("let {r} := f32const 0x{:x}", imm.bits())
                }
                (I::IntCompare { cond, .. }, [r]) => {
                    let cond = cond.to_static_str();
                    format!("let {r} := icmp_{cond}{args}")
                }
                (I::FloatCompare { cond, .. }, [r]) => {
                    let ty = floats.expect("two of them");
                    format!("let {r} := fcmp_{cond}_{ty}{args}")
                }
                (I::Load { offset, .. }, [r]) if op == O::Load => {
                    let (w, at) = (self.ty(*r).bits(), i32::from(*offset));
                    format!("let {r} := load {w} m{args} {at}")
                }
                // (what was there before goes to nobody)
                (I::AtomicRmw { op: how, .. }, [r]) if !self.read.contains(r) => {
                    format!("let m := atomic_rmw_{how} m{args}")
                }
                (I::Store { offset, .. }, []) if op == O::Store => {
                    format!("let m := store m{args} {}", i32::from(*offset))
                }
                (I::LoadNoOffset { .. }, [r]) if op == O::Bitcast => {
                    format!("let {r} := bitcast{args}")
                }
                (I::Unary { .. }, [r]) if matches!(op, O::Uextend | O::Sextend | O::Ireduce) => {
                    format!("let {r} := {op} {}{args}", self.ty(*r).bits())
                }
                (I::Unary { .. }, [r]) if matches!(op, O::FcvtToUintSat | O::FcvtToSintSat) => {
                    format!("let {r} := {on} {}{args}", self.ty(*r).bits())
                }
                (I::Unary { .. }, [r]) if matches!(op, O::FcvtFromUint | O::FcvtFromSint) => {
                    format!("let {r} := {op}_{}{args}", self.ty(*r))
                }
                (I::Binary { .. }, [r, flag]) => {
                    format!("let {r} := ({op}{args}).1\n{pad}let {flag} := ({op}{args}).2")
                }
                (I::Binary { .. }, [r]) if matches!(op, O::Sdiv | O::Srem | O::Udiv | O::Urem) => {
                    format!("let {r} ← {op}{args}")
                }
                (I::Unary { .. }, [r]) if op == O::Fneg => format!("let {r} := {on}{args}"),
                (I::Unary { .. } | I::Binary { .. }, [r]) if floats.is_some() => {
                    format!("let {r} := {on} cpu{args}")
                }
                (I::Unary { .. } | I::Binary { .. } | I::Ternary { .. }, [r]) => {
                    format!("let {r} := {op}{args}")
                }
                (I::Call { func_ref, .. }, gives) => {
                    let name = (self.names)(*func_ref);
                    let takes = of.iter().map(|a| self.ty(*a)).collect();
                    let line = match (gives, self.changes) {
                        ([r], true) => {
                            format!(
                                "let {r} := ({name} m{args}).2\n{pad}let m := ({name} m{args}).1"
                            )
                        }
                        ([r], false) => format!("let {r} := {name}{args}"),
                        ([], true) => format!("let m := {name} m{args}"),
                        _ => panic!("no words for a call of {name}"),
                    };
                    let gives = gives.first().map(|r| self.ty(*r));
                    self.calls.insert(name, (takes, gives));
                    line
                }
                (I::MultiAry { .. }, []) if op == O::Return => match self.changes {
                    true => format!("return (m,{args})"),
                    false => format!("return{args}"),
                },
                (I::Jump { destination, .. }, []) => {
                    self.go(*destination, n);
                    return;
                }
                (I::Brif { arg, blocks, .. }, []) => {
                    let _ = writeln!(self.out, "{pad}if {} != 0 then", self.v(*arg));
                    self.go(blocks[0], n + 2);
                    let _ = writeln!(self.out, "{pad}else");
                    self.go(blocks[1], n + 2);
                    return;
                }
                _ => panic!("no words for {}", self.f.dfg.display_inst(i)),
            };
            // (Lean asks for this name where nobody reads the value)
            let line = match results {
                [r] if !self.read.contains(r) => {
                    line.replacen(&format!("let {r} "), &format!("let _{r} "), 1)
                }
                _ => line,
            };
            let _ = writeln!(self.out, "{pad}{line}");
        }
    }
}

/// `f` in Lean, where this is `told`.
fn definition(jit: &mut Jit, f: CFn, sig: &(Vec<ir::Type>, ir::Type), told: Told) -> String {
    let made = function(jit, f, sig, told);
    let entry = made.layout.entry_block().expect("a block");
    let names = |func: ir::FuncRef| {
        let ir::ExternalName::User(name) = made.dfg.ext_funcs[func].name else {
            panic!("a call of no function");
        };
        let id = made.params.user_named_funcs()[name].index;
        let declared = jit.m_ref().declarations();
        let of = declared.get_function_decl(cranelift_module::FuncId::from_u32(id));
        of.name.clone().expect("a C function's name")
    };
    // (what an array's function calls makes another array, and what a number's does counts one)
    let changes = made.layout.blocks().any(|b| {
        let mut all = made.layout.block_insts(b);
        all.any(|i| made.dfg.insts[i].opcode() == O::Store)
    });
    let all = made.layout.blocks();
    let all = all.flat_map(|b| made.layout.block_insts(b));
    let read = all.flat_map(|i| made.dfg.inst_values(i));
    let read = read.map(|v| made.dfg.resolve_aliases(v)).collect();
    let mut lean = Lean {
        f: &made,
        read,
        computed: BTreeSet::new(),
        out: String::new(),
        calls: BTreeMap::new(),
        names: &names,
        changes,
    };
    let params = made.dfg.block_params(entry).iter().zip(&sig.0);
    let last = params.len() - 1;
    let read = |v: &ir::Value| lean.read.contains(v);
    let mut params: String = params
        .enumerate()
        .map(|(k, (v, t))| match told {
            Told::Literal if k == last => format!(" (literal : BitVec {})", t.bits()),
            // (the last one, where it's the first one again, or a literal that only the runtime would have to know)
            _ if !read(v) => String::new(),
            _ => format!(" ({v} : BitVec {})", t.bits()),
        })
        .collect();
    lean.block(entry, 2);
    let has = |name: &&str| lean.computed.contains(name);
    let names: Vec<&str> = COMPUTED.iter().map(|c| c.1).filter(has).collect();
    if !names.is_empty() {
        let (names, bits) = (names.join(" "), sig.0[0].bits());
        let _ = write!(params, " ({names} : BitVec {bits})");
    }
    let (body, gives) = (lean.out, format!("BitVec {}", sig.1.bits()));
    let gives = match changes {
        true => format!("Mem × {gives}"),
        false => gives,
    };
    let calls = lean.calls.iter().map(|(name, (takes, gives))| {
        let takes = takes.iter().map(|t| format!("BitVec {} → ", t.bits()));
        let from = changes.then(|| "Mem → ".to_string()).into_iter();
        let takes: String = from.chain(takes).collect();
        let gives = gives.map(|t| format!("BitVec {}", t.bits()));
        let gives: Vec<String> = changes
            .then(|| "Mem".into())
            .into_iter()
            .chain(gives)
            .collect();
        format!(" ({name} : {takes}{})", gives.join(" × "))
    });
    let calls: String = calls.collect();
    let cpu = if body.contains(" cpu ") {
        " (cpu : Cpu)"
    } else {
        ""
    };
    let m = if body.contains(" m ") {
        " (m : Mem)"
    } else {
        ""
    };
    let name = lean_name(jit, f, told);
    format!("def {name}{calls}{cpu}{m}{params} : Option ({gives}) := do\n{body}\n")
}

/// Every function on words, on floating-point numbers and on arrays of either that has instructions, and each that changes an `Array`, in
/// Lean.
fn written() -> String {
    let stock = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    abi::load_toolchain(&slean_base::toolchain::Toolchain::at(&stock)).expect("its runtime");
    let env = std::sync::Arc::new(test_env::Decls::new(Default::default()));
    let mut jit = Jit::new(env.clone(), env).unwrap();
    let mut out = String::new();
    for f in CFn::all() {
        let Some(sig) = signature(f) else { continue };
        // (whatever machine this is: the instructions for each)
        let machines: &[[bool; 2]] = match f {
            CFn::Nat(NatOp::Sub | NatOp::Pred) => &[[true, true], [false, true]],
            CFn::Nat(NatOp::Div | NatOp::Mod) => &[[true, true], [true, false]],
            CFn::Word(w, WordOp::Div | WordOp::Mod) if ops::word(w) == ir::types::I64 => {
                &[[true, true], [true, false]]
            }
            _ => &[[true, true]],
        };
        for &[by_borrow, short_apart] in machines {
            (jit.by_borrow, jit.short_apart) = (by_borrow, short_apart);
            // (by a literal nothing is divided)
            let literal = |t: &&Told| matches!(t, Told::Literal | Told::By(..) | Told::Leaves(_));
            for told in Told::of(f).iter().filter(|t| short_apart || !literal(t)) {
                let (takes, gives) = sig.clone();
                // (a comparison's answer)
                let gives = match told {
                    Told::Leaves(_) => ir::types::I8,
                    _ => gives,
                };
                out.push_str(&definition(&mut jit, f, &(takes, gives), *told));
            }
        }
    }
    out
}

/// spec 015 FR117: what has instructions is in the file, but for what only reads an array or a string, and for two on floating-point
/// numbers (Lean's own model of the square root is another algorithm, spec 015 FR114).
#[test]
fn what_has_instructions_is_proved_or_named_here() {
    let named = |f: CFn| match f {
        CFn::Math(_, MathOp::Abs | MathOp::Sqrt) => true,
        CFn::Array(_) => f.reads().is_some() || matches!(f.counts(), Counts::Lends(_)),
        CFn::String(_) => f.counts() != Counts::Something,
        _ => false,
    };
    let has = |f: CFn| ops::has_machine_code(f);
    for f in CFn::all().filter(|f| has(*f)) {
        assert_ne!(signature(f).is_some(), named(f), "{}", f.symbol());
    }
}

const BEGINS: &str = "/-! ## The instructions, as slean's code generator writes them -/\n";
const ENDS: &str = "/-! ## The proofs -/\n";

/// spec 015 FR110: what `proofs/MachineCode.lean` proves something about is what the code generator emits.
#[test]
fn the_proved_instructions_are_the_generators() {
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../../proofs/MachineCode.lean");
    let text = std::fs::read_to_string(file).unwrap();
    let (before, rest) = text.split_once(BEGINS).expect("where they begin");
    let (has, after) = rest.split_once(ENDS).expect("where they end");
    let writes = format!("\n{}", written());
    if has != writes {
        let new = std::env::temp_dir().join("MachineCode.lean");
        std::fs::write(&new, format!("{before}{BEGINS}{writes}{ENDS}{after}")).unwrap();
        let first = has.lines().zip(writes.lines()).find(|(a, b)| a != b);
        panic!(
            "the file has other instructions ({first:?}); with these it is {}",
            new.display()
        );
    }
}
