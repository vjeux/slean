//! spec 015 FR100: each C function of slean's table ([`slean_ir::c_fn`]) as stock Lean's C and as slean's machine code, on
//! the same values, at the edges of what they are. After each call the counts of all that was given are looked at: they
//! say whether the machine code counts as the C does, and whether the table does.
//!
//! What slean's own runtime makes of these functions isn't here, where the runtime is stock Lean's: `ir-fuzz`'s last
//! family runs all three.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::CString;

use slean_base::toolchain::Toolchain;
use slean_ir::abi::{self, Obj, lean_box};
use slean_ir::c_fn::{
    ArrayOp, CFn, Counts, Float, FloatOp, IntOp, MathOp, NatOp, ScalarsOp, StringOp, Word, WordOp,
};
use slean_ir::code::intern;
use slean_ir::fileenv::FileEnv;
use slean_ir::interp::Env;
use slean_ir::jit::{JitEnv, compile_extern_boxed, has_c_function};
use slean_ir::name::Name;
use slean_ir::on_values::OnValues;
use slean_ir::types::{Callable, Decl, IrType, Param};

/// What a function is given.
#[derive(Clone, PartialEq, Debug)]
enum Value {
    Nat(String),
    Int(String),
    Word(Word, u64),
    Float(f64),
    Float32(f32),
    /// An object that no function looks into.
    Leaf,
    /// So many of them, and room for so many more.
    Array(usize, usize),
    Bytes(usize, usize),
    Floats(usize, usize),
    Str(&'static str),
}

/// Numbers around which a small number, a word or a limb ends.
fn numbers() -> Vec<String> {
    let edge = |k: u32| (1u128 << k) - 1..=(1u128 << k) + 1;
    let small = [0, 1, 2, 3, 7, 10, 255, 256];
    let edges = [6, 31, 32, 62, 63, 64, 127].into_iter().flat_map(edge);
    let past = "1606938044258990275541962092341162602522202993782792835301381";
    let within = small.into_iter().chain(edges).map(|n| n.to_string());
    within.chain([past.to_string()]).collect()
}

fn nats() -> Vec<Value> {
    numbers().into_iter().map(Value::Nat).collect()
}

fn ints() -> Vec<Value> {
    let below = |n: &String| (n != "0").then(|| Value::Int(format!("-{n}")));
    let all = numbers();
    let negative: Vec<_> = all.iter().filter_map(below).collect();
    all.into_iter().map(Value::Int).chain(negative).collect()
}

fn words(w: Word) -> Vec<Value> {
    let bits: u64 = match w {
        Word::U8 | Word::I8 => 8,
        Word::U16 | Word::I16 => 16,
        Word::U32 | Word::I32 => 32,
        Word::U64 | Word::Usize | Word::I64 | Word::Isize => 64,
    };
    let (top, half) = (u64::MAX >> (64 - bits), 1 << (bits - 1));
    let edges = [
        0,
        1,
        2,
        7,
        bits - 1,
        bits,
        bits + 1,
        half - 1,
        half,
        top - 1,
        top,
    ];
    // (where a word of 64 bits is divided as one of 32)
    let middle = [u64::from(u32::MAX), 1 << 32, (1 << 32) + 1];
    let middle = middle.into_iter().filter(|_| bits == 64);
    let all = edges.into_iter().chain(middle);
    all.map(|n| Value::Word(w, n)).collect()
}

fn floats(f: Float) -> Vec<Value> {
    let edges = [
        0.0,
        -0.0,
        1.0,
        -1.5,
        0.1,
        1e30,
        1e308,
        5e-324,
        1e-40,
        16777217.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
    ];
    let of = |x: f64| match f {
        Float::F64 => Value::Float(x),
        Float::F32 => Value::Float32(x as f32),
    };
    edges.map(of).to_vec()
}

/// All patterns that no number has are one value: a few of them, with the sign and without it, quiet and signaling.
fn no_numbers(f: Float) -> Vec<Value> {
    match f {
        Float::F64 => [
            0x7ff0_0000_0000_0001,
            0x7ff8_0000_0000_0001,
            0x7fff_ffff_ffff_ffff,
            0xfff0_0000_0000_0001,
            0xfff8_0000_0000_0000,
        ]
        .map(|bits| Value::Float(f64::from_bits(bits)))
        .to_vec(),
        Float::F32 => [
            0x7f80_0001,
            0x7fc0_0001,
            0x7fff_ffff,
            0xff80_0001,
            0xffc0_0000,
        ]
        .map(|bits| Value::Float32(f32::from_bits(bits)))
        .to_vec(),
    }
}

/// Numbers around which a word of any width ends, with a fraction and without one, and the next ones of the format; and others that a
/// conversion rounds: half-way between two of the narrower format, below its normal numbers, past its last one.
fn around_words(f: Float) -> Vec<Value> {
    let ends = [7, 8, 15, 16, 31, 32, 63, 64].map(|k| 2f64.powi(k));
    let of_64 = |x: f64| {
        let bits = x.to_bits();
        [x - 1.0, x - 0.5, x + 0.5, x + 1.0, x]
            .into_iter()
            .chain([f64::from_bits(bits - 1), f64::from_bits(bits + 1)])
    };
    let rounded = [
        0.3,
        0.5,
        0.99999999,
        2.5,
        16777219.0,
        1.0 + f64::EPSILON,
        // (half-way between two `f32`s, and by one bit more or less)
        1.0 + 2f64.powi(-24),
        1.0 + 2f64.powi(-24) + f64::EPSILON,
        1.0 + 3.0 * 2f64.powi(-24),
        2f64.powi(-149) * 1.5,
        2f64.powi(-150),
        2f64.powi(-151),
        f64::from(f32::MAX),
        f64::from(f32::MAX) * (1.0 + 2f64.powi(-25)),
        f64::from(f32::MIN_POSITIVE) * 0.75,
        f64::MAX,
        f64::MIN_POSITIVE,
    ];
    let all = ends.into_iter().flat_map(of_64).chain(rounded);
    let mut all: Vec<f64> = all.flat_map(|x| [x, -x]).collect();
    if f == Float::F32 {
        let next = |x: f32| {
            [
                f32::from_bits(x.to_bits() - 1),
                f32::from_bits(x.to_bits() + 1),
            ]
        };
        let more = ends.into_iter().flat_map(|x| next(x as f32));
        all.extend(more.flat_map(|x| [f64::from(x), -f64::from(x)]));
    }
    let of = |x: f64| match f {
        Float::F64 => Value::Float(x),
        Float::F32 => Value::Float32(x as f32),
    };
    all.into_iter().map(of).collect()
}

/// Words that a floating-point number has no room for, half-way between two of them and beside it.
fn rounded_words(w: Word) -> Vec<Value> {
    let half_way = [24, 53].into_iter().flat_map(|digits: u32| {
        [0u64, 1].into_iter().flat_map(move |last| {
            let of = 1u64 << digits | last << 1 | 1;
            [of - 1, of, of + 1]
        })
    });
    let shifted = half_way
        .clone()
        .flat_map(|n| [n << 4, (n << 4) + 1, n << 7]);
    let all: Vec<u64> = half_way
        .chain(shifted)
        .chain([u64::MAX << 10, u64::MAX << 39])
        .collect();
    let negative = all.iter().map(|n| n.wrapping_neg());
    let bits: u32 = match w {
        Word::U8 | Word::I8 => 8,
        Word::U16 | Word::I16 => 16,
        Word::U32 | Word::I32 => 32,
        Word::U64 | Word::Usize | Word::I64 | Word::Isize => 64,
    };
    let of = |n: u64| Value::Word(w, n & u64::MAX >> (64 - bits));
    all.iter().copied().chain(negative).map(of).collect()
}

const STRINGS: [&str; 5] = ["", "a", "héé∈😀z", "abcdefghijkl", "\u{0}é"];

/// The arguments that `f` is called with, but for those that are erased.
fn arguments(f: CFn) -> Vec<Vec<Value>> {
    let one = |of: Vec<Value>| -> Vec<Vec<Value>> { of.into_iter().map(|x| vec![x]).collect() };
    let two = |of: Vec<Value>, and: Vec<Value>| -> Vec<Vec<Value>> {
        let each = |x: &Value| {
            and.iter()
                .map(|y| vec![x.clone(), y.clone()])
                .collect::<Vec<_>>()
        };
        of.iter().flat_map(each).collect()
    };
    let nat = |n: usize| Value::Nat(n.to_string());
    let below = |n: usize| (0..n).map(nat).collect::<Vec<_>>();
    let usize = |n: usize| Value::Word(Word::Usize, n as u64);
    // (each of a size, exactly and with room)
    let sizes = [(0, 0), (0, 2), (1, 0), (3, 0), (3, 1), (10, 0)];
    let on = |array: &dyn Fn(usize, usize) -> Value, rest: &dyn Fn(usize) -> Vec<Vec<Value>>| {
        let of = |(n, room): (usize, usize)| {
            let of = rest(n).into_iter();
            of.map(|r| [vec![array(n, room)], r].concat())
                .collect::<Vec<_>>()
        };
        sizes.into_iter().flat_map(of).collect::<Vec<_>>()
    };
    let in_array = |rest: &dyn Fn(usize) -> Vec<Vec<Value>>| on(&Value::Array, rest);
    let in_bytes = |rest: &dyn Fn(usize) -> Vec<Vec<Value>>| on(&Value::Bytes, rest);
    let in_floats = |rest: &dyn Fn(usize) -> Vec<Vec<Value>>| on(&Value::Floats, rest);
    let some_floats = || {
        let of = [2.5, -0.0, f64::NAN, f64::NEG_INFINITY].map(Value::Float);
        [of.to_vec(), no_numbers(Float::F64)].concat()
    };
    let byte = || Value::Word(Word::U8, 0xe5);
    let in_string = |rest: &dyn Fn(&str) -> Vec<Vec<Value>>| -> Vec<Vec<Value>> {
        let of = |s: &'static str| {
            let of = rest(s).into_iter();
            of.map(move |r| [vec![Value::Str(s)], r].concat())
        };
        STRINGS.into_iter().flat_map(of).collect()
    };
    let begins = |s: &str| -> Vec<Vec<Value>> {
        let of = s.char_indices();
        of.map(|(i, _)| vec![nat(i)]).collect()
    };
    let chars =
        || ['z', 'é', '∈', '😀', '\0'].map(|c| Value::Word(Word::U32, u64::from(u32::from(c))));
    match f {
        CFn::Word(w, op) => match op {
            WordOp::Complement
            | WordOp::Neg
            | WordOp::Abs
            | WordOp::Log2
            | WordOp::ToNat
            | WordOp::ToInt => one(words(w)),
            WordOp::OfNat => one(nats()),
            WordOp::OfInt => one(ints()),
            WordOp::Add
            | WordOp::Sub
            | WordOp::Mul
            | WordOp::Div
            | WordOp::Mod
            | WordOp::Land
            | WordOp::Lor
            | WordOp::Xor
            | WordOp::Shl
            | WordOp::Shr
            | WordOp::DecEq
            | WordOp::DecLt
            | WordOp::DecLe => two(words(w), words(w)),
        },
        CFn::Convert(from, _) => one(words(from)),
        CFn::OfBool(_) => one([0, 1].map(|b| Value::Word(Word::U8, b)).to_vec()),
        CFn::MixHash => two(words(Word::U64), words(Word::U64)),
        CFn::Float(f, FloatOp::Negate | FloatOp::ToBits)
        | CFn::Math(f, MathOp::Abs | MathOp::Sqrt) => one([floats(f), no_numbers(f)].concat()),
        CFn::Float(f, FloatOp::OfBits) => {
            let of = |x: Value| match x {
                Value::Float(x) => Value::Word(Word::U64, x.to_bits()),
                Value::Float32(x) => Value::Word(Word::U32, x.to_bits().into()),
                _ => unreachable!("a floating-point number"),
            };
            let all = [floats(f), no_numbers(f), around_words(f)].concat();
            one(all.into_iter().map(of).collect())
        }
        CFn::Float(f, _) => {
            let all = [floats(f), no_numbers(f)].concat();
            two(all.clone(), all)
        }
        CFn::OfFloat(f, _) | CFn::ToOther(f) => {
            one([floats(f), no_numbers(f), around_words(f)].concat())
        }
        CFn::ToFloat(w, _) => one([words(w), rounded_words(w)].concat()),
        CFn::Nat(op) => match op {
            NatOp::Log2 | NatOp::Pred | NatOp::ToInt => one(nats()),
            NatOp::Abs => one(ints()),
            // (what has 2^63 digits has no room)
            NatOp::Pow | NatOp::Shl => two(nats(), [0, 1, 2, 63, 64, 130].map(nat).to_vec()),
            NatOp::Add
            | NatOp::Sub
            | NatOp::Mul
            | NatOp::Div
            | NatOp::Mod
            | NatOp::Gcd
            | NatOp::Land
            | NatOp::Lor
            | NatOp::Xor
            | NatOp::Shr
            | NatOp::DecEq
            | NatOp::DecLt
            | NatOp::DecLe => two(nats(), nats()),
        },
        CFn::Int(op) => match op {
            IntOp::Neg | IntOp::DecNonneg | IntOp::ToNat => one(ints()),
            IntOp::NegSuccOfNat => one(nats()),
            IntOp::Add
            | IntOp::Sub
            | IntOp::Mul
            | IntOp::Div
            | IntOp::Mod
            | IntOp::EDiv
            | IntOp::EMod
            | IntOp::DecEq
            | IntOp::DecLt
            | IntOp::DecLe => two(ints(), ints()),
        },
        CFn::Array(op) => match op {
            ArrayOp::GetSize | ArrayOp::Size | ArrayOp::Pop => in_array(&|_| vec![vec![]]),
            ArrayOp::FGet | ArrayOp::FGetBorrowed => in_array(&|n| one(below(n))),
            ArrayOp::UGet | ArrayOp::UGetBorrowed => {
                in_array(&|n| (0..n).map(|i| vec![usize(i)]).collect())
            }
            ArrayOp::Get | ArrayOp::GetBorrowed => {
                let mut all = in_array(&|_| one(nats()));
                all.iter_mut().for_each(|a| a.insert(0, Value::Leaf));
                all
            }
            ArrayOp::FSet => in_array(&|n| two(below(n), vec![Value::Leaf])),
            ArrayOp::USet => in_array(&|n| (0..n).map(|i| vec![usize(i), Value::Leaf]).collect()),
            ArrayOp::Set => in_array(&|_| two(nats(), vec![Value::Leaf])),
            ArrayOp::FSwap => in_array(&|n| two(below(n), below(n))),
            ArrayOp::USwap => {
                let at = |n: usize| (0..n).map(usize).collect::<Vec<_>>();
                in_array(&|n| two(at(n), at(n)))
            }
            ArrayOp::Swap => in_array(&|_| two(nats(), nats())),
            ArrayOp::Push => in_array(&|_| vec![vec![Value::Leaf]]),
            ArrayOp::Empty => one([0, 1, 100].map(nat).to_vec()),
        },
        CFn::Scalars(op) => match op {
            ScalarsOp::Size | ScalarsOp::BytesSize => in_bytes(&|_| vec![vec![]]),
            ScalarsOp::FloatsSize => in_floats(&|_| vec![vec![]]),
            ScalarsOp::FloatsFGet => in_floats(&|n| one(below(n))),
            ScalarsOp::FloatsUGet => in_floats(&|n| (0..n).map(|i| vec![usize(i)]).collect()),
            ScalarsOp::FloatsGet => in_floats(&|_| one(nats())),
            ScalarsOp::FloatsFSet => in_floats(&|n| two(below(n), some_floats())),
            ScalarsOp::FloatsUSet => {
                in_floats(&|n| two((0..n).map(usize).collect(), some_floats()))
            }
            ScalarsOp::FloatsSet => in_floats(&|_| two(nats(), some_floats())),
            ScalarsOp::FloatsPush => in_floats(&|_| one(some_floats())),
            ScalarsOp::FloatsEmpty => one([0, 1, 100].map(nat).to_vec()),
            ScalarsOp::BytesFGet => in_bytes(&|n| one(below(n))),
            ScalarsOp::BytesUGet => in_bytes(&|n| (0..n).map(|i| vec![usize(i)]).collect()),
            ScalarsOp::BytesGet => in_bytes(&|_| one(nats())),
            ScalarsOp::BytesFSet => in_bytes(&|n| two(below(n), vec![byte()])),
            ScalarsOp::BytesUSet => in_bytes(&|n| (0..n).map(|i| vec![usize(i), byte()]).collect()),
            ScalarsOp::BytesSet => in_bytes(&|_| two(nats(), vec![byte()])),
            ScalarsOp::BytesPush => in_bytes(&|_| vec![vec![byte()]]),
            ScalarsOp::BytesEmpty => one([0, 1, 100].map(nat).to_vec()),
        },
        CFn::String(op) => match op {
            StringOp::Length | StringOp::Hash | StringOp::Utf8ByteSize => {
                in_string(&|_| vec![vec![]])
            }
            StringOp::Append | StringOp::DecEq | StringOp::DecLt => {
                in_string(&|_| one(STRINGS.map(Value::Str).to_vec()))
            }
            StringOp::Push => in_string(&|_| one(chars().to_vec())),
            StringOp::GetByte => in_string(&|s| one(below(s.len()))),
            StringOp::UGetByte => in_string(&|s| (0..s.len()).map(|i| vec![usize(i)]).collect()),
            StringOp::GetFast | StringOp::NextFast => in_string(&begins),
            StringOp::AtEnd | StringOp::Get | StringOp::Next | StringOp::Prev => {
                in_string(&|_| one(nats()))
            }
            StringOp::Set => in_string(&|_| two(nats(), chars().to_vec())),
            StringOp::Extract => in_string(&|_| two(nats(), nats())),
            StringOp::ExtractFast => in_string(&|s| {
                let at: Vec<_> = begins(s)
                    .concat()
                    .into_iter()
                    .chain([nat(s.len())])
                    .collect();
                two(at.clone(), at)
            }),
        },
    }
}

/// An object that a call was given, or one inside: what it is called, and how often it was held.
struct Given {
    name: String,
    at: Obj,
    held: i32,
}

fn held(o: Obj) -> i32 {
    // SAFETY: an object that the test itself holds.
    unsafe { (*o).m_rc }
}

/// The object `o`, held `n` times, among what is given.
fn give(all: &mut Vec<Given>, name: String, o: Obj, n: i32) -> Obj {
    if !abi::lean_is_scalar(o) {
        // SAFETY: a new object that nobody else has.
        unsafe { (*o).m_rc = n };
        all.push(Given {
            name,
            at: o,
            held: n,
        });
    }
    o
}

/// An object of a constructor without fields of objects.
fn leaf() -> Obj {
    // SAFETY: a new object, its bytes written before anything reads them.
    unsafe {
        let o = abi::lean_alloc_ctor(5, 0, 8);
        (o as *mut u64).add(1).write(7);
        o
    }
}

/// An array of `n` scalars of `size` bytes with room for `room` more, filled by `fill`.
fn scalars(n: usize, room: usize, size: u8, fill: impl Fn(*mut u8, usize)) -> Obj {
    // SAFETY: a new object with room for a header of three words and its elements; `lean_sarray_object`.
    unsafe {
        let o = abi::lean_alloc_object(24 + (n + room) * usize::from(size));
        (*o).m_rc = 1;
        (*o).m_tag = abi::LeanScalarArray;
        (*o).m_other = size;
        (*o).m_cs_sz = 0;
        (o as *mut usize).add(1).write(n);
        (o as *mut usize).add(2).write(n + room);
        (0..n).for_each(|i| fill((o as *mut u8).add(24), i));
        o
    }
}

/// `v` as an object, held `n` times.
fn made(all: &mut Vec<Given>, name: String, v: &Value, n: i32) -> Obj {
    let digits = |s: &str| CString::new(s).unwrap();
    // SAFETY: the runtime is loaded; each function is given what `lean.h` says it takes.
    let o = unsafe {
        match v {
            Value::Nat(s) => abi::lean_cstr_to_nat(digits(s).as_ptr()),
            Value::Int(s) => {
                let of = abi::lookup_symbol("lean_cstr_to_int");
                assert!(!of.is_null());
                let of: extern "C" fn(*const std::ffi::c_char) -> Obj = std::mem::transmute(of);
                of(digits(s).as_ptr())
            }
            Value::Word(Word::U64 | Word::Usize | Word::I64 | Word::Isize, w) => {
                abi::lean_box_uint64(*w)
            }
            Value::Word(_, w) => lean_box(*w as usize),
            Value::Float(x) => abi::lean_box_float(*x),
            Value::Float32(x) => abi::lean_box_float32(*x),
            Value::Leaf => leaf(),
            Value::Array(size, room) => {
                let o = abi::lean_alloc_array(*size, size + room);
                for i in 0..*size {
                    let x = give(all, format!("{name}[{i}]"), leaf(), 2);
                    abi::lean_array_cptr(o).add(i).write(x);
                }
                o
            }
            Value::Bytes(size, room) => {
                scalars(*size, *room, 1, |p, i| p.add(i).write(200 + i as u8))
            }
            Value::Floats(size, room) => scalars(*size, *room, 8, |p, i| {
                (p as *mut f64).add(i).write(i as f64 - 1.5)
            }),
            Value::Str(s) => abi::mk_string(s),
        }
    };
    give(all, name, o, n)
}

/// What `o`, of type `ty`, is, in words: what was given by its name.
fn said(o: Obj, ty: &IrType, given: &[Given], whole: bool) -> String {
    if let Some(g) = given.iter().find(|g| g.at == o).filter(|_| !whole) {
        return g.name.clone();
    }
    let float = |x: f64, bits: u64| match x.is_nan() {
        true => "NaN".to_string(),
        false => format!("{x} ({bits:x})"),
    };
    // SAFETY: a live object, read as its type or its tag says it is.
    unsafe {
        match ty {
            IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => abi::lean_unbox(o).to_string(),
            IrType::UInt64 | IrType::USize => abi::lean_unbox_uint64(o).to_string(),
            IrType::Float => {
                let x = abi::lean_unbox_float(o);
                float(x, x.to_bits())
            }
            IrType::Float32 => {
                let x = abi::lean_unbox_float32(o);
                float(x.into(), x.to_bits().into())
            }
            _ if abi::lean_is_scalar(o) => format!("small {}", abi::lean_unbox(o)),
            _ => match abi::lean_ptr_tag(o) {
                abi::LeanMPZ => {
                    let negative = (o as *const i32).add(3).read() < 0;
                    format!(
                        "big {}{:x?}",
                        if negative { "-" } else { "" },
                        abi::mpz_limbs(o)
                    )
                }
                abi::LeanString => {
                    format!("{:?}", String::from_utf8_lossy(abi::lean_string_bytes(o)))
                }
                abi::LeanArray => {
                    let of = (0..abi::lean_array_size(o)).map(|i| *abi::lean_array_cptr(o).add(i));
                    let of = of.map(|x| said(x, &IrType::TObject, given, false));
                    format!("[{}]", of.collect::<Vec<_>>().join(", "))
                }
                abi::LeanScalarArray => {
                    let (n, size) = ((o as *const usize).add(1).read(), (*o).m_other);
                    let bytes =
                        std::slice::from_raw_parts((o as *const u8).add(24), n * usize::from(size));
                    format!("{size}: {bytes:?}")
                }
                tag => format!("an object of tag {tag}"),
            },
        }
    }
}

/// What a call did.
#[derive(PartialEq, Debug)]
struct Did {
    result: String,
    /// Whether the result is an object of its own, which nobody else holds and which holds nothing.
    alone: bool,
    /// Whether the result, if it is an object, is held once.
    once: bool,
    /// Whether what it was given to change was changed where it was. (Of `String.set` it isn't said: that frees its
    /// string before it makes the new one, which may lie where the old one did.)
    in_place: bool,
    /// By how much each thing given, or inside it, is held more often than before.
    held: Vec<(String, i32)>,
}

/// How a declaration is called.
#[derive(Clone, Copy)]
enum By<'a> {
    /// Its boxed version, at this address.
    Boxed(usize),
    /// The function on slot values that the interpreter calls, with what a boxed version does around it.
    Values(&'a OnValues),
}

/// Calls the function `on`, of the declaration `d`, on the objects `args` as `d`'s boxed version does: with each number out of its box, what
/// `d` only borrows and the boxes let go of, and the result in a box if it's a number.
unsafe fn call_on_values(on: &OnValues, d: &Decl, args: &[Obj]) -> Obj {
    let params = d.params();
    // SAFETY: the caller gives objects of the parameters' types, of which `d` gets those it owns.
    unsafe {
        let r = on.call(|i| match params[i].ty {
            IrType::UInt64 | IrType::USize => abi::lean_unbox_uint64(args[i]),
            IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => abi::lean_unbox(args[i]) as u64,
            _ => args[i] as u64,
        });
        for (o, p) in args.iter().zip(params) {
            if p.borrow || p.ty.is_scalar() {
                abi::lean_dec(*o);
            }
        }
        match d.result_type() {
            IrType::UInt64 | IrType::USize => abi::lean_box_uint64(r),
            IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => lean_box(r as usize),
            _ => r as Obj,
        }
    }
}

/// Calls `d`, which is `f`, on `values`. With `alone`, what it owns is held by nobody else.
fn call(f: CFn, by: By<'_>, d: &Decl, values: &[Value], alone: bool) -> Did {
    let (params, result) = (d.params(), d.result_type());
    let mut given = Vec::new();
    let mut values = values.iter();
    let mut args = Vec::new();
    let mut own = None;
    for (k, q) in params.iter().enumerate() {
        if matches!(q.ty, IrType::Erased | IrType::Void) {
            args.push(lean_box(0));
            continue;
        }
        let v = values.next().expect("a value for each parameter");
        let changed = matches!(
            v,
            Value::Array(..) | Value::Bytes(..) | Value::Floats(..) | Value::Str(_)
        );
        if alone && changed && !q.borrow && own.is_none() {
            let mut inside = Vec::new();
            let o = made(&mut inside, format!("x_{k}"), v, 1);
            // (it may be gone afterwards: only what's in it is looked at)
            given.extend(inside.into_iter().filter(|g| g.at != o));
            own = Some(o);
            args.push(o);
        } else {
            args.push(made(&mut given, format!("x_{k}"), v, 3));
        }
    }
    assert!(values.next().is_none(), "a parameter for each value");
    let whole = |given: &[Given]| -> Vec<String> {
        let of = given.iter();
        of.map(|g| said(g.at, &IrType::TObject, given, true))
            .collect()
    };
    let before = whole(&given);
    // SAFETY: the function's boxed version, which takes this many objects, and gives one; or the function that it calls.
    let r: Obj = unsafe {
        use std::mem::transmute;
        let p = match by {
            By::Boxed(p) => p,
            By::Values(_) => 0,
        };
        match args[..] {
            _ if let By::Values(on) = by => call_on_values(on, d, &args),
            [a] => transmute::<usize, extern "C" fn(Obj) -> Obj>(p)(a),
            [a, b] => transmute::<usize, extern "C" fn(Obj, Obj) -> Obj>(p)(a, b),
            [a, b, c] => transmute::<usize, extern "C" fn(Obj, Obj, Obj) -> Obj>(p)(a, b, c),
            [a, b, c, d] => {
                transmute::<usize, extern "C" fn(Obj, Obj, Obj, Obj) -> Obj>(p)(a, b, c, d)
            }
            [a, b, c, d, e] => {
                transmute::<usize, extern "C" fn(Obj, Obj, Obj, Obj, Obj) -> Obj>(p)(a, b, c, d, e)
            }
            [a, b, c, d, e, f] => transmute::<
                usize,
                extern "C" fn(Obj, Obj, Obj, Obj, Obj, Obj) -> Obj,
            >(p)(a, b, c, d, e, f),
            _ => panic!("{} parameters", args.len()),
        }
    };
    assert_eq!(
        whole(&given),
        before,
        "what others hold as well was changed"
    );
    let scalar = abi::lean_is_scalar(r);
    // SAFETY: a live object's tag.
    let holds_nothing = || result.is_scalar() || unsafe { abi::lean_ptr_tag(r) } == abi::LeanMPZ;
    Did {
        result: said(r, result, &given, false),
        alone: scalar || held(r) == 1 && holds_nothing(),
        once: scalar || held(r) == 1,
        in_place: own == Some(r) && f != CFn::String(StringOp::Set),
        held: given
            .iter()
            .map(|g| (g.name.clone(), held(g.at) - g.held))
            .collect(),
    }
}

/// What the table says of `f` and stock Lean's C did otherwise, `did`, where it did. `alone`: what it was given to change was held by
/// nobody else.
fn differs(f: CFn, params: &[Param], did: &Did, alone: bool) -> Option<String> {
    // The boxed version releases what the function only borrows, and the box of a number.
    let released = |k: usize| -i32::from(params[k].borrow || params[k].ty.is_scalar());
    let of = |k: usize| format!("x_{k}");
    let given = |name: &str| (0..params.len()).find(|k| of(*k) == name);
    let (right, counted) = match f.counts() {
        // (a number may be one that it was given, held once more)
        Counts::Nothing { .. } => (did.alone || given(&did.result).is_some(), true),
        // (what stands for an element that isn't there is held once more too, by nobody)
        Counts::Lends(e) => {
            let element = did.result.starts_with(&format!("{}[", of(e.array)));
            let default = e.default.is_some_and(|d| did.result == of(d));
            (element || default, default)
        }
        // (what else it did to counts isn't said)
        Counts::Changes { always } => {
            let once = did.once || !(always || alone);
            return (!once).then(|| "what it gives is held more than once".into());
        }
        Counts::Makes => {
            return (!did.once).then(|| "what it gives is held more than once".into());
        }
        Counts::Something => {
            let objects = (0..params.len()).filter(|k| params[*k].ty.is_obj());
            let read = f.reads().and_then(|n| objects.map(of).nth(n))?;
            let (_, more) = did.held.iter().find(|(name, _)| *name == read)?;
            let kept = did.result != read && Some(*more) == given(&read).map(released);
            return (!kept).then(|| format!("{read}, which it reads, is held {more:+}"));
        }
    };
    if !right {
        return Some(format!("it gives {}", did.result));
    }
    let wrong = did.held.iter().find(|(name, more)| {
        let returned = i32::from(counted && *name == did.result);
        *more != given(name).map_or(0, released) + returned
    });
    wrong.map(|(name, more)| format!("{name} is held {more:+}, and it gives {}", did.result))
}

/// spec 015 FR100, FR122: every declaration of Lean's library that names a C function of the table, or is one of it, called through the
/// boxed version that stock Lean compiled of it, and through the one that slean compiles of the same IR: they give the same,
/// and count the same; and what stock's does is what the table says. spec 015 FR121: so does the function on values that the interpreter
/// calls, where it has one. spec 048 FR18: what the table says to be held once is.
#[test]
fn the_machine_code_and_the_table_do_as_stock_leans_c() {
    let stock = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    abi::load_toolchain(&Toolchain::at(&stock)).expect("load libleanshared");
    // SAFETY: the runtime is loaded; initialized once.
    unsafe {
        abi::lean_initialize_runtime_module();
        // (an index that is too large has one)
        abi::lean_set_panic_messages(false);
    }
    let init = [Name::from_dotted("Init")];
    let env = FileEnv::open_modules(&init, &[stock.join("lib/lean")]).expect("Init");
    let env = env.into_env();
    let mut named = BTreeMap::new();
    let modules = env.module_infos().expect("Init's modules");
    for n in modules.into_iter().flat_map(|m| m.decls) {
        let d = env.body(&n).expect("a declaration");
        let f = match d.ext() {
            Some(_) => d.names_in_c().and_then(CFn::of),
            // (that the library's function is known where it's called, too)
            None => {
                CFn::of_library(&n).and_then(|_| env.signature(&n).expect("a signature").in_lean())
            }
        };
        if let Some(f) = f {
            named.insert(n.to_string(), (n, f, d));
        }
    }
    let called: BTreeSet<_> = named.values().map(|(_, f, _)| f.symbol()).collect();
    let never: Vec<_> = CFn::all()
        .filter(|f| !called.contains(&f.symbol()))
        .collect();
    // (`String.extract` names the other function in this version; from v4.34 on it names `utf8_extract_fast`)
    let mut none = vec![
        CFn::Array(ArrayOp::USwap),
        CFn::String(StringOp::ExtractFast),
    ];
    // (Lean's library has these from v4.36.0 on)
    for op in [
        FloatOp::Minimum,
        FloatOp::Maximum,
        FloatOp::MinimumNumber,
        FloatOp::MaximumNumber,
    ] {
        none.extend([Float::F64, Float::F32].map(|f| CFn::Float(f, op)));
    }
    let [never, none] =
        [never, none].map(|all| all.iter().map(|f| f.symbol()).collect::<BTreeSet<_>>());
    assert_eq!(never, none, "named by no declaration");
    let mut wrong = Vec::new();
    let mut calls = 0;
    let mut on_values = BTreeSet::new();
    // The functions that gave something held more than once.
    let mut gave = BTreeSet::new();
    for (n, f, d) in named.values() {
        let symbol = slean_base::symbol::boxed(&n.mangle("l_"));
        let of_stock = abi::lookup_symbol(&symbol) as usize;
        assert!(of_stock != 0, "{symbol}");
        // What is neither machine code nor one of the runtime's functions is in slean's own runtime, which isn't here.
        let code = env.code(intern(n)).expect("its code");
        let of_slean = compile_extern_boxed(env.clone(), &code);
        assert_eq!(of_slean.is_some(), has_c_function(&f.symbol()), "{n}");
        if code.on_values.is_some() {
            on_values.insert(n.to_string());
        }
        for values in arguments(*f) {
            for alone in [false, true] {
                calls += 1;
                let run = |by: By<'_>| call(*f, by, d, &values, alone);
                let stocks = run(By::Boxed(of_stock));
                let says = differs(*f, d.params(), &stocks, alone);
                let says = says.map(|w| format!("the table: {w}"));
                if !stocks.once {
                    gave.insert(f.symbol());
                }
                let does = |who: &str, by: Option<By<'_>>| {
                    let did = by.map(&run).filter(|did| *did != stocks)?;
                    Some(format!("{who}: {did:?}, and stock Lean's C {stocks:?}"))
                };
                let compiled = does("compiled code", of_slean.map(By::Boxed));
                // (spec 015 FR121)
                let interpreted = does("the interpreter", code.on_values.as_ref().map(By::Values));
                for why in [says, compiled, interpreted].into_iter().flatten() {
                    wrong.push(format!(
                        "{n} ({}) {values:?}, alone: {alone}: {why}",
                        f.symbol()
                    ));
                }
            }
        }
    }
    // One call for each function.
    let count = wrong.len();
    wrong.dedup_by_key(|w| w.split(' ').next().map(str::to_string));
    assert!(wrong.is_empty(), "{count} of {calls} calls: {wrong:#?}");
    assert!(calls > 50_000, "{calls} calls");
    // spec 015 FR121: what the interpreter of stock Lean 4.37.0 calls on values (`g_prims` in `src/library/ir_interpreter.cpp`), slean's does.
    let both = "add sub mul div mod land lor xor shiftLeft shiftRight decEq decLt decLe";
    for (of, functions) in [
        ("USize", format!("{both} ofNat toNat toUInt64")),
        ("UInt64", format!("{both} toUSize")),
        ("Array", "uget ugetBorrowed uset usize".to_string()),
    ] {
        for f in functions.split(' ') {
            let f = format!("{of}.{f}");
            assert!(on_values.contains(&f), "{f} is called by its boxed version");
        }
    }
    // Where the table doesn't say that what a function gives is always held once, it isn't. (stock Lean's `push` always copies
    // what it doesn't change, slean's not: `what_the_table_says_to_be_held_once_is_by_sleans_runtime`, slean-ir-capi)
    for (_, f, _) in named.values() {
        if let Counts::Changes { always } = f.counts() {
            let not_always = !always && *f != CFn::Array(ArrayOp::Push);
            assert_eq!(gave.contains(&f.symbol()), not_always, "{}", f.symbol());
        }
    }
    // spec 048 FR22: a length is told for what those functions take over and change that Lean declares beside it (`Array.size` for `Array.push`, `String.length` not).
    let beside = |n: &Name| n.to_string().split('.').next().map(str::to_string);
    let given = |d: &Decl| {
        let objects = |p: &&Param| matches!(p.ty, IrType::Object | IrType::TObject);
        d.params()
            .iter()
            .filter(objects)
            .cloned()
            .collect::<Vec<_>>()
    };
    let mut pairs = 0;
    for (n, f, d) in named.values() {
        let changes = matches!(f.counts(), Counts::Changes { .. });
        let taken = given(d).first().is_some_and(|p| !p.borrow);
        assert!(!changes || f.takes_a_length(), "{n}");
        assert!(taken || !f.takes_a_length(), "{n}");
        for (m, l, of) in named.values().filter(|(_, l, _)| l.tells_length()) {
            assert!(matches!(&given(of)[..], [p] if p.borrow), "{m}");
            // (one of them has two names, `ByteArray.usize` and `FloatArray.usize`)
            let mut its = named.values().filter(|(_, k, _)| k == l);
            let there = its.any(|(m, ..)| beside(m) == beside(n));
            let tells = l.tells_length_for(*f);
            assert_eq!(tells, f.takes_a_length() && there, "{m}, {n}");
            pairs += usize::from(tells);
        }
    }
    assert!(pairs > 30, "{pairs} pairs");
}
