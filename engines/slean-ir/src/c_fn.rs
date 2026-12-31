//! spec 015 FR100: what slean knows of the C functions of Lean's runtime, each thing said once.
//!
//! A declaration names such a function (`@[extern "lean_nat_add"] Nat.add`). Compiled code calls it or runs machine
//! code in its place (`jit/ops.rs`), and what a pass may do around the call depends on what the function does. All of
//! that is a `match` over [`CFn`], here or in the module that needs it, without a wildcard: whoever adds a function says
//! all of it. Its C types are not here: they are `lean.h`'s (`c_types.rs`).
//!
//! A function that is not in the table may do anything.

use slean_base::names;
use slean_base::sync::OnceLock;

use crate::name::Name;

/// A function of the runtime that runs none of Lean's code, but for what freeing an object runs (an external object's
/// finalizer, what waits for a promise that is dropped), and sees and changes only what it gets to from its arguments:
/// no task, reference, promise or thunk, no closure, no clock, and no file but standard error, where the reads and
/// writes of an array say that an index is out of bounds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CFn {
    /// `lean_uint8_add`, `lean_int8_add`: on numbers of a fixed width ([`Word::has`]).
    Word(Word, WordOp),
    /// `lean_uint8_to_uint16`, `lean_int8_to_int16`.
    Convert(Word, Word),
    /// `lean_bool_to_uint8`.
    OfBool(Word),
    /// `lean_uint64_mix_hash`.
    MixHash,
    /// `lean_float_add`, `lean_float32_add`.
    Float(Float, FloatOp),
    /// `lean_float_to_uint8`, `lean_float32_to_int64`.
    OfFloat(Float, Word),
    /// `lean_uint8_to_float`, `lean_int64_to_float32`.
    ToFloat(Word, Float),
    /// `lean_float_to_float32`, `lean_float32_to_float`: from this one to the other.
    ToOther(Float),
    /// `fabs`, `fabsf`: of the C library's, those that stock Lean's C compiler computes in place, whatever a module of
    /// the program exports under their names (spec 015 FR80).
    Math(Float, MathOp),
    Nat(NatOp),
    Int(IntOp),
    Array(ArrayOp),
    /// Arrays of bytes, and of floating-point numbers.
    Scalars(ScalarsOp),
    String(StringOp),
}

/// An enumeration of names: each variant's, and all of them.
macro_rules! named {
    ($(#[$about:meta])* $ty:ident { $($(#[$doc:meta])* $variant:ident $name:literal,)* }) => {
        $(#[$about])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        pub enum $ty { $($(#[$doc])* $variant,)* }

        impl $ty {
            const ALL: &'static [$ty] = &[$($ty::$variant,)*];

            const fn name(self) -> &'static str {
                match self { $($ty::$variant => $name,)* }
            }
        }
    };
}

named! {
    /// A signed number is held as the word that has its bits.
    Word {
        U8 "uint8",
        U16 "uint16",
        U32 "uint32",
        U64 "uint64",
        Usize "usize",
        I8 "int8",
        I16 "int16",
        I32 "int32",
        I64 "int64",
        Isize "isize",
    }
}

impl Word {
    pub const fn is_signed(self) -> bool {
        match self {
            Word::U8 | Word::U16 | Word::U32 | Word::U64 | Word::Usize => false,
            Word::I8 | Word::I16 | Word::I32 | Word::I64 | Word::Isize => true,
        }
    }

    /// Whether `lean.h` has `op` for it.
    pub const fn has(self, op: WordOp) -> bool {
        match op {
            WordOp::Log2 | WordOp::ToNat => !self.is_signed(),
            WordOp::Abs | WordOp::OfInt | WordOp::ToInt => self.is_signed(),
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
            | WordOp::Complement
            | WordOp::Neg
            | WordOp::DecEq
            | WordOp::DecLt
            | WordOp::DecLe
            | WordOp::OfNat => true,
        }
    }
}

named! { Float { F64 "float", F32 "float32", } }

impl Float {
    pub const fn other(self) -> Float {
        match self {
            Float::F64 => Float::F32,
            Float::F32 => Float::F64,
        }
    }
}

named! {
    WordOp {
        Add "add",
        Sub "sub",
        Mul "mul",
        Div "div",
        Mod "mod",
        Land "land",
        Lor "lor",
        Xor "xor",
        Shl "shift_left",
        Shr "shift_right",
        Complement "complement",
        Neg "neg",
        Abs "abs",
        Log2 "log2",
        DecEq "dec_eq",
        DecLt "dec_lt",
        DecLe "dec_le",
        OfNat "of_nat",
        ToNat "to_nat",
        OfInt "of_int",
        ToInt "to_int",
    }
}

named! {
    /// IEEE arithmetic, and C's comparisons, false when either operand is a NaN.
    FloatOp {
        Add "add",
        Sub "sub",
        Mul "mul",
        Div "div",
        Negate "negate",
        Beq "beq",
        DecLt "decLt",
        DecLe "decLe",
        /// IEEE's `minimum` and `maximum`: no number where either operand is none, and -0 below 0.
        Minimum "minimum",
        Maximum "maximum",
        /// IEEE's `minimumNumber` and `maximumNumber`: of an operand that's no number, the other one.
        MinimumNumber "minimum_number",
        MaximumNumber "maximum_number",
        /// Every value that's no number has the same bits.
        ToBits "to_bits",
        OfBits "of_bits",
    }
}

named! {
    MathOp {
        Abs "fabs",
        Sqrt "sqrt",
    }
}

named! {
    NatOp {
        Add "nat_add",
        Sub "nat_sub",
        Mul "nat_mul",
        Div "nat_div",
        Mod "nat_mod",
        Pow "nat_pow",
        Gcd "nat_gcd",
        Land "nat_land",
        Lor "nat_lor",
        Xor "nat_lxor",
        Shl "nat_shiftl",
        Shr "nat_shiftr",
        Log2 "nat_log2",
        Pred "nat_pred",
        DecEq "nat_dec_eq",
        DecLt "nat_dec_lt",
        DecLe "nat_dec_le",
        ToInt "nat_to_int",
        /// Of an `Int`.
        Abs "nat_abs",
    }
}

named! {
    IntOp {
        Add "int_add",
        Sub "int_sub",
        Mul "int_mul",
        Div "int_div",
        Mod "int_mod",
        EDiv "int_ediv",
        EMod "int_emod",
        Neg "int_neg",
        NegSuccOfNat "int_neg_succ_of_nat",
        DecEq "int_dec_eq",
        DecLt "int_dec_lt",
        DecLe "int_dec_le",
        DecNonneg "int_dec_nonneg",
        /// `Int.toNat`, which Lean's library has in Lean ([`CFn::of_library`]).
        ToNat "Int_toNat",
    }
}

named! {
    /// `u` for an index that is a `USize`, `f` for one that is a `Nat` in bounds.
    ArrayOp {
        GetSize "array_get_size",
        Size "array_size",
        FGet "array_fget",
        UGet "array_uget",
        Get "array_get",
        FGetBorrowed "array_fget_borrowed",
        UGetBorrowed "array_uget_borrowed",
        GetBorrowed "array_get_borrowed",
        FSet "array_fset",
        USet "array_uset",
        Set "array_set",
        FSwap "array_fswap",
        USwap "array_uswap",
        Swap "array_swap",
        Push "array_push",
        Pop "array_pop",
        Empty "mk_empty_array_with_capacity",
    }
}

named! {
    ScalarsOp {
        Size "sarray_size",
        BytesSize "byte_array_size",
        BytesFGet "byte_array_fget",
        BytesUGet "byte_array_uget",
        BytesGet "byte_array_get",
        BytesFSet "byte_array_fset",
        BytesUSet "byte_array_uset",
        BytesSet "byte_array_set",
        BytesPush "byte_array_push",
        BytesEmpty "mk_empty_byte_array",
        FloatsSize "float_array_size",
        FloatsFGet "float_array_fget",
        FloatsUGet "float_array_uget",
        FloatsGet "float_array_get",
        FloatsFSet "float_array_fset",
        FloatsUSet "float_array_uset",
        FloatsSet "float_array_set",
        FloatsPush "float_array_push",
        FloatsEmpty "mk_empty_float_array",
    }
}

named! {
    StringOp {
        Push "string_push",
        Append "string_append",
        Length "string_length",
        DecEq "string_dec_eq",
        DecLt "string_dec_lt",
        Hash "string_hash",
        GetByte "string_get_byte_fast",
        UGetByte "string_uget_byte_fast",
        Utf8ByteSize "string_utf8_byte_size",
        AtEnd "string_utf8_at_end",
        Get "string_utf8_get",
        GetFast "string_utf8_get_fast",
        Next "string_utf8_next",
        NextFast "string_utf8_next_fast",
        Prev "string_utf8_prev",
        Set "string_utf8_set",
        Extract "string_utf8_extract",
        /// (an extern of `Init`'s that the runtime has and `lean.h` does not)
        ExtractFast "string_utf8_extract_fast",
    }
}

/// What a call of a function leaves behind besides its result.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Counts {
    /// It takes every object borrowed and looks at no count, and its result holds no object, whether it is a number the C
    /// code has in a register or one that may be an object itself (`Nat`, `Int`): one of its own, or the very number that
    /// was given, held once more (`lean_nat_mod` and `lean_int_mod` by 0, `lean_nat_abs`). No count of any other object has
    /// changed.
    Nothing { result_is_an_object: bool },
    /// It returns an element of an array, which the array still counts and nobody else does.
    Lends(Element),
    /// It takes an array, the first object that it is given, and returns it changed: that very one if nothing else holds it, a copy
    /// otherwise. So it asks for its count first, which it needs not where the array is known to be held once (spec 048 FR18), and
    /// what it returns then is held once, too.
    Changes {
        /// Whether that is held once, with a count of 1, however the array was held. (Not where an index out of bounds changes
        /// nothing: it returns what it was given. Nor from `lean_array_push`: slean's own leaves an array of several threads
        /// that has one holder where it is, spec 010 FR53, with a count of -1.)
        always: bool,
    },
    /// It returns a new object, which nothing else holds.
    Makes,
    /// It counts, frees, stores or makes objects.
    Something,
}

/// The arguments that a read of an array is given: the array, and what it returns for an element that is not there, if
/// it does (`lean.h` counts that once more, for nobody).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Element {
    pub array: usize,
    pub default: Option<usize>,
}

impl CFn {
    /// The function that has the symbol `symbol`.
    ///
    /// What a declaration names is this function only where the runtime's is linked, so that a pass asks
    /// [`crate::types::Signature::c_fn`].
    pub fn of(symbol: &str) -> Option<CFn> {
        static BY_SYMBOL: OnceLock<crate::code::FxMap<String, CFn>> = OnceLock::new();
        let by_symbol = BY_SYMBOL.get_or_init(|| CFn::all().map(|f| (f.symbol(), f)).collect());
        by_symbol.get(symbol).copied()
    }

    /// The functions of Lean's library that Lean defines in Lean and compiled code has instructions for all the same (spec 015 FR122).
    pub const IN_LEAN: [(&str, CFn); 1] = [("Int.toNat", CFn::Int(IntOp::ToNat))];

    /// The function `f` of Lean's library, if it's one of [`CFn::IN_LEAN`]. Whether the name means the library's function where it's called,
    /// [`crate::types::Signature::c_fn`] asks.
    pub fn of_library(f: &Name) -> Option<CFn> {
        static BY_NAME: OnceLock<crate::code::FxMap<names::Name, CFn>> = OnceLock::new();
        let by_name = || {
            let named = CFn::IN_LEAN.map(|(f, c)| ((*Name::from_dotted(f)).clone(), c));
            named.into_iter().collect()
        };
        // (without what a name in the library's own code says of whose it is)
        BY_NAME.get_or_init(by_name).get(&**f).copied()
    }

    /// Its name in C.
    pub fn symbol(self) -> String {
        match self {
            // (`lean_int64_to_int` is another function there)
            CFn::Word(Word::I64, WordOp::ToInt) => "lean_int64_to_int_sint".to_string(),
            CFn::Word(w, op) => format!("lean_{}_{}", w.name(), op.name()),
            CFn::OfBool(w) => format!("lean_bool_to_{}", w.name()),
            CFn::MixHash => "lean_uint64_mix_hash".to_string(),
            CFn::Convert(from, to) => format!("lean_{}_to_{}", from.name(), to.name()),
            CFn::Float(f, op) => format!("lean_{}_{}", f.name(), op.name()),
            CFn::OfFloat(f, w) => format!("lean_{}_to_{}", f.name(), w.name()),
            CFn::ToFloat(w, f) => format!("lean_{}_to_{}", w.name(), f.name()),
            CFn::ToOther(f) => format!("lean_{}_to_{}", f.name(), f.other().name()),
            CFn::Math(Float::F64, op) => op.name().to_string(),
            CFn::Math(Float::F32, op) => format!("{}f", op.name()),
            CFn::Nat(op) => format!("lean_{}", op.name()),
            CFn::Int(op @ IntOp::ToNat) => format!("l_{}", op.name()),
            CFn::Int(op) => format!("lean_{}", op.name()),
            CFn::Array(op) => format!("lean_{}", op.name()),
            CFn::Scalars(op) => format!("lean_{}", op.name()),
            CFn::String(op) => format!("lean_{}", op.name()),
        }
    }

    /// Every one.
    pub fn all() -> impl Iterator<Item = CFn> {
        fn each<T: Copy>(ops: &'static [T], f: impl Fn(T) -> CFn) -> impl Iterator<Item = CFn> {
            ops.iter().map(move |op| f(*op))
        }
        let words = Word::ALL.iter().flat_map(|w| {
            let ops = WordOp::ALL.iter().filter(move |op| w.has(**op));
            let other = move |to: &&Word| *to != w && to.is_signed() == w.is_signed();
            let conversions = Word::ALL.iter().filter(other);
            (ops.map(|op| CFn::Word(*w, *op)))
                .chain(conversions.map(|to| CFn::Convert(*w, *to)))
                .chain([CFn::OfBool(*w)])
                .chain(each(Float::ALL, |f| CFn::OfFloat(f, *w)))
                .chain(each(Float::ALL, |f| CFn::ToFloat(*w, f)))
        });
        let floats = Float::ALL.iter().flat_map(|f| {
            each(FloatOp::ALL, |op| CFn::Float(*f, op))
                .chain(each(MathOp::ALL, |op| CFn::Math(*f, op)))
                .chain([CFn::ToOther(*f)])
        });
        words
            .chain([CFn::MixHash])
            .chain(floats)
            .chain(each(NatOp::ALL, CFn::Nat))
            .chain(each(IntOp::ALL, CFn::Int))
            .chain(each(ArrayOp::ALL, CFn::Array))
            .chain(each(ScalarsOp::ALL, CFn::Scalars))
            .chain(each(StringOp::ALL, CFn::String))
    }

    /// The array that it only reads, as its place among the objects that it is given: it never counts it, never asks whether
    /// anything else holds it, and keeps it nowhere, so that the array is after the call what it was, its count too. (An element
    /// that it returns it counts, and that is another object. What it returns without counting it, [`Counts::Lends`] says.)
    pub fn reads(self) -> Option<usize> {
        match self {
            CFn::Array(op) => match op {
                ArrayOp::GetSize | ArrayOp::Size | ArrayOp::FGet | ArrayOp::UGet => Some(0),
                // (before the array it is given what stands for an element that is not there)
                ArrayOp::Get => Some(1),
                ArrayOp::FGetBorrowed
                | ArrayOp::UGetBorrowed
                | ArrayOp::GetBorrowed
                | ArrayOp::FSet
                | ArrayOp::USet
                | ArrayOp::Set
                | ArrayOp::FSwap
                | ArrayOp::USwap
                | ArrayOp::Swap
                | ArrayOp::Push
                | ArrayOp::Pop
                | ArrayOp::Empty => None,
            },
            CFn::Scalars(op) => match op {
                ScalarsOp::Size
                | ScalarsOp::BytesSize
                | ScalarsOp::BytesFGet
                | ScalarsOp::BytesUGet
                | ScalarsOp::BytesGet
                | ScalarsOp::FloatsSize
                | ScalarsOp::FloatsFGet
                | ScalarsOp::FloatsUGet
                | ScalarsOp::FloatsGet => Some(0),
                ScalarsOp::BytesFSet
                | ScalarsOp::BytesUSet
                | ScalarsOp::BytesSet
                | ScalarsOp::BytesPush
                | ScalarsOp::BytesEmpty
                | ScalarsOp::FloatsFSet
                | ScalarsOp::FloatsUSet
                | ScalarsOp::FloatsSet
                | ScalarsOp::FloatsPush
                | ScalarsOp::FloatsEmpty => None,
            },
            CFn::Word(..) | CFn::Convert(..) | CFn::OfBool(_) | CFn::MixHash => None,
            CFn::Float(..) | CFn::Math(..) => None,
            CFn::OfFloat(..) | CFn::ToFloat(..) | CFn::ToOther(_) => None,
            CFn::Nat(_) | CFn::Int(_) | CFn::String(_) => None,
        }
    }

    /// Whether it takes numbers alone and gives one, so that nothing in the heap makes a difference to it.
    pub fn on_numbers(self) -> bool {
        match self {
            CFn::Word(_, WordOp::OfNat | WordOp::ToNat | WordOp::OfInt | WordOp::ToInt) => false,
            CFn::Word(..) | CFn::Convert(..) | CFn::OfBool(_) | CFn::MixHash => true,
            CFn::Float(..) | CFn::Math(..) => true,
            CFn::OfFloat(..) | CFn::ToFloat(..) | CFn::ToOther(_) => true,
            CFn::Nat(_) | CFn::Int(_) | CFn::Array(_) | CFn::Scalars(_) | CFn::String(_) => false,
        }
    }

    /// What a call of it does to reference counts.
    pub fn counts(self) -> Counts {
        let scalar = Counts::Nothing {
            result_is_an_object: false,
        };
        let number = Counts::Nothing {
            result_is_an_object: true,
        };
        let lends = |array, default| Counts::Lends(Element { array, default });
        let changes = |always| Counts::Changes { always };
        match self {
            CFn::Word(_, op) => match op {
                WordOp::ToNat | WordOp::ToInt => number,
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
                | WordOp::Complement
                | WordOp::Neg
                | WordOp::Abs
                | WordOp::Log2
                | WordOp::DecEq
                | WordOp::DecLt
                | WordOp::DecLe
                | WordOp::OfNat
                | WordOp::OfInt => scalar,
            },
            CFn::Convert(..) | CFn::OfBool(_) | CFn::MixHash => scalar,
            CFn::Float(..) | CFn::Math(..) => scalar,
            CFn::OfFloat(..) | CFn::ToFloat(..) | CFn::ToOther(_) => scalar,
            CFn::Nat(op) => match op {
                NatOp::DecEq | NatOp::DecLt | NatOp::DecLe => scalar,
                NatOp::Add
                | NatOp::Sub
                | NatOp::Mul
                | NatOp::Div
                | NatOp::Mod
                | NatOp::Pow
                | NatOp::Gcd
                | NatOp::Land
                | NatOp::Lor
                | NatOp::Xor
                | NatOp::Shl
                | NatOp::Shr
                | NatOp::Log2
                | NatOp::Pred
                | NatOp::Abs => number,
                // (takes its argument)
                NatOp::ToInt => Counts::Something,
            },
            CFn::Int(op) => match op {
                IntOp::DecEq | IntOp::DecLt | IntOp::DecLe | IntOp::DecNonneg => scalar,
                IntOp::Add
                | IntOp::Sub
                | IntOp::Mul
                | IntOp::Div
                | IntOp::Mod
                | IntOp::EDiv
                | IntOp::EMod
                | IntOp::Neg
                | IntOp::ToNat => number,
                // (takes its argument)
                IntOp::NegSuccOfNat => Counts::Something,
            },
            CFn::Array(op) => match op {
                ArrayOp::GetSize => number,
                ArrayOp::Size => scalar,
                ArrayOp::FGetBorrowed | ArrayOp::UGetBorrowed => lends(1, None),
                ArrayOp::GetBorrowed => lends(2, Some(1)),
                ArrayOp::FGet | ArrayOp::UGet | ArrayOp::Get => Counts::Something,
                ArrayOp::FSet | ArrayOp::USet | ArrayOp::FSwap | ArrayOp::USwap | ArrayOp::Pop => {
                    changes(true)
                }
                ArrayOp::Set | ArrayOp::Swap | ArrayOp::Push => changes(false),
                ArrayOp::Empty => Counts::Makes,
            },
            CFn::Scalars(op) => match op {
                ScalarsOp::BytesSize | ScalarsOp::FloatsSize => number,
                ScalarsOp::Size
                | ScalarsOp::BytesFGet
                | ScalarsOp::BytesUGet
                | ScalarsOp::BytesGet
                | ScalarsOp::FloatsFGet
                | ScalarsOp::FloatsUGet
                | ScalarsOp::FloatsGet => scalar,
                ScalarsOp::BytesFSet
                | ScalarsOp::BytesUSet
                | ScalarsOp::BytesPush
                | ScalarsOp::FloatsFSet
                | ScalarsOp::FloatsUSet
                | ScalarsOp::FloatsPush => changes(true),
                ScalarsOp::BytesSet | ScalarsOp::FloatsSet => changes(false),
                ScalarsOp::BytesEmpty | ScalarsOp::FloatsEmpty => Counts::Makes,
            },
            CFn::String(op) => match op {
                StringOp::DecEq
                | StringOp::DecLt
                | StringOp::Hash
                | StringOp::GetByte
                | StringOp::UGetByte
                | StringOp::AtEnd
                | StringOp::Get
                | StringOp::GetFast => scalar,
                StringOp::Length
                | StringOp::Utf8ByteSize
                | StringOp::Next
                | StringOp::NextFast
                | StringOp::Prev => number,
                // (`extract` may return its string)
                StringOp::Push
                | StringOp::Append
                | StringOp::Set
                | StringOp::Extract
                | StringOp::ExtractFast => Counts::Something,
            },
        }
    }
}

/// What has a length that a C function tells, and what a function takes and gives back changed.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Long {
    Array,
    Bytes,
    Floats,
    String,
}

impl CFn {
    /// Whether it says how long its last argument is, of these.
    fn length_of(self) -> &'static [Long] {
        match self {
            CFn::Array(ArrayOp::GetSize | ArrayOp::Size) => &[Long::Array],
            CFn::Scalars(ScalarsOp::BytesSize) => &[Long::Bytes],
            CFn::Scalars(ScalarsOp::FloatsSize) => &[Long::Floats],
            CFn::Scalars(ScalarsOp::Size) => &[Long::Bytes, Long::Floats],
            CFn::String(StringOp::Length | StringOp::Utf8ByteSize) => &[Long::String],
            _ => &[],
        }
    }

    /// Which of them it takes, as the first object that it's given, to change it.
    fn changes(self) -> Option<Long> {
        match self {
            CFn::Array(
                ArrayOp::FSet
                | ArrayOp::USet
                | ArrayOp::Set
                | ArrayOp::FSwap
                | ArrayOp::USwap
                | ArrayOp::Swap
                | ArrayOp::Push
                | ArrayOp::Pop,
            ) => Some(Long::Array),
            CFn::Scalars(
                ScalarsOp::BytesFSet
                | ScalarsOp::BytesUSet
                | ScalarsOp::BytesSet
                | ScalarsOp::BytesPush,
            ) => Some(Long::Bytes),
            CFn::Scalars(
                ScalarsOp::FloatsFSet
                | ScalarsOp::FloatsUSet
                | ScalarsOp::FloatsSet
                | ScalarsOp::FloatsPush,
            ) => Some(Long::Floats),
            CFn::String(StringOp::Push | StringOp::Append | StringOp::Set) => Some(Long::String),
            _ => None,
        }
    }

    /// Whether it says how long an array, a string or the like is.
    pub fn tells_length(self) -> bool {
        !self.length_of().is_empty()
    }

    /// Whether it takes such a thing, as the first object that it's given.
    pub fn takes_a_length(self) -> bool {
        self.changes().is_some()
    }

    /// Whether `f` takes such a thing as this says the length of, as the first object that it's given.
    pub fn tells_length_for(self, f: CFn) -> bool {
        f.changes().is_some_and(|k| self.length_of().contains(&k))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR100: each function of the table is Lean's: `lean.h` has it under that name, but for one and the library's own
    /// ([`CFn::of_library`]), and with the result that the table says ([`Counts`]); no two have one name, and what is no name of theirs
    /// has no entry.
    #[test]
    fn the_functions_of_the_table_are_the_headers() {
        let mut seen = std::collections::BTreeSet::new();
        for f in CFn::all() {
            let symbol = f.symbol();
            assert_eq!(CFn::of(&symbol), Some(f), "{symbol}");
            assert!(seen.insert(symbol.clone()), "{symbol} twice");
            let Some(c) = crate::c_types::in_header(&symbol) else {
                let elsewhere = matches!(f, CFn::Math(..) | CFn::String(StringOp::ExtractFast))
                    || f == CFn::Int(IntOp::ToNat);
                // (C has these four since v4.36.0)
                let newer = matches!(
                    f,
                    CFn::Float(
                        _,
                        FloatOp::Minimum
                            | FloatOp::Maximum
                            | FloatOp::MinimumNumber
                            | FloatOp::MaximumNumber
                    )
                );
                assert!(elsewhere || newer, "{symbol} is not in lean.h");
                continue;
            };
            let result = c.ty.split('(').next().unwrap_or_default();
            let object = match f.counts() {
                Counts::Nothing {
                    result_is_an_object,
                } => result_is_an_object,
                Counts::Lends(_) | Counts::Changes { .. } | Counts::Makes | Counts::Something => {
                    true
                }
            };
            assert_eq!(result == "lean_object*", object, "{symbol}: {}", c.ty);
        }
        for other in [
            "lean_st_ref_get",
            "lean_st_ref_set",
            "lean_st_ref_ptr_eq",
            "lean_task_spawn",
            "lean_task_get",
            "lean_io_promise_new",
            "lean_thunk_get",
            "lean_apply_1",
            "lean_io_mono_ms_now",
            "lean_io_initializing",
            "lean_is_exclusive",
            "lean_ptr_addr",
            "lean_dbg_trace_if_shared",
            "lean_runtime_mark_persistent",
            "lean_panic_fn",
            "lean_uint8_to_uint8",
            "lean_nat_add_too",
            "nat_add",
            "my_function",
        ] {
            assert_eq!(CFn::of(other), None, "{other}");
        }
    }
}
