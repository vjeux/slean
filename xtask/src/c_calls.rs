//! spec 015 FR100: programs that call every C function that slean-ir knows ([`slean_ir::c_fn::CFn`]), each on values at
//! its edges: `ir-fuzz`'s last family. Stock runs the function from `lean.h`, slean's interpreter the runtime's in Rust,
//! and compiled code the machine code in its place (`jit/ops.rs`), so all three are compared.

use slean_ir::c_fn::{
    ArrayOp, CFn, FloatOp, IntOp, MathOp, NatOp, ScalarsOp, StringOp, Word, WordOp,
};

/// What an argument is taken from: a list in the program.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Of {
    Nats,
    Ints,
    Words(Word),
    Floats(slean_ir::c_fn::Float),
    /// Those around which a word ends, and those that the other format has no room for.
    ToConvert(slean_ir::c_fn::Float),
    /// Words, and those that a floating-point number has no room for.
    Rounded(Word),
    Arrays,
    Bytes,
    FloatArrays,
    /// Elements for these.
    FloatElems,
    Strings,
    /// Positions in strings.
    Places,
    /// Positions in arrays, as a `Nat` and as a `USize`.
    At,
    UAt,
    /// Elements for arrays and for arrays of bytes.
    Elems,
    ByteElems,
    Chars,
    Bools,
}

impl Of {
    /// Its type, and the list.
    fn list(self) -> (String, String) {
        let list = |ty: &str, list: &str| (ty.to_string(), list.to_string());
        match self {
            Of::Nats => list("Nat", "nats"),
            Of::Ints => list("Int", "ints"),
            Of::Words(w) => {
                let (t, bits) = word(w);
                (t.into(), format!("((words {bits}).map {t}.ofNat)"))
            }
            Of::Floats(f) => (float(f).into(), format!("(floats.map {})", to_float(f))),
            Of::ToConvert(f) => (
                float(f).into(),
                format!("(aroundWords.map {})", to_float(f)),
            ),
            Of::Rounded(w) => {
                let (t, _) = word(w);
                (
                    t.into(),
                    format!("((words {} ++ rounded).map {t}.ofNat)", word(w).1),
                )
            }
            Of::Arrays => list("Array Nat", "arrays"),
            Of::Bytes => list("ByteArray", "bytes"),
            Of::FloatArrays => list("FloatArray", "floatArrays"),
            Of::FloatElems => list("Float", "#[-0.0, 2.5, 0 / 0]"),
            Of::Strings => list("String", "strings"),
            Of::Places => list("String.Pos.Raw", "places"),
            Of::At => list("Nat", "at'"),
            Of::UAt => list("USize", "(at'.map Nat.toUSize)"),
            Of::Elems => list("Nat", "#[0, 2 ^ 63 - 1, 2 ^ 63]"),
            Of::ByteElems => list("UInt8", "#[0, 255]"),
            Of::Bools => list("Bool", "#[false, true]"),
            Of::Chars => list("Char", "#['a', 'é', '∈', '😀', '\\x00']"),
        }
    }

    /// Whether an object is taken from it that a function may change where nobody else holds it.
    fn is_changed(self) -> bool {
        matches!(self, Of::Arrays | Of::Bytes | Of::FloatArrays | Of::Strings)
    }
}

/// Lean's name of a type of numbers of fixed width, and its width.
fn word(w: Word) -> (&'static str, &'static str) {
    match w {
        Word::U8 => ("UInt8", "8"),
        Word::U16 => ("UInt16", "16"),
        Word::U32 => ("UInt32", "32"),
        Word::U64 => ("UInt64", "64"),
        Word::Usize => ("USize", "System.Platform.numBits"),
        Word::I8 => ("Int8", "8"),
        Word::I16 => ("Int16", "16"),
        Word::I32 => ("Int32", "32"),
        Word::I64 => ("Int64", "64"),
        Word::Isize => ("ISize", "System.Platform.numBits"),
    }
}

fn float(f: slean_ir::c_fn::Float) -> &'static str {
    match f {
        slean_ir::c_fn::Float::F64 => "Float",
        slean_ir::c_fn::Float::F32 => "Float32",
    }
}

fn to_float(f: slean_ir::c_fn::Float) -> &'static str {
    match f {
        slean_ir::c_fn::Float::F64 => "id",
        slean_ir::c_fn::Float::F32 => "Float.toFloat32",
    }
}

/// How a program calls `f`: a term over `x`, `y` and `z` that has a `ToString`, and what these are. `None` for a
/// function that no declaration of Lean's names.
fn call(f: CFn) -> Option<(String, Vec<Of>)> {
    use Of::{
        Arrays, At, Bools, ByteElems, Bytes, Chars, Elems, FloatArrays, FloatElems, Floats, Ints,
        Nats, Places, Rounded, Strings, ToConvert, UAt, Words,
    };
    // (a proof of being in bounds is asked for where C does not look)
    let at = |a: &str, i: &str, then: &str| {
        format!("(if h : {i} < {a}.size then some ({then}) else none)")
    };
    let inside =
        |then: &str| format!("(if h : ¬ y.atEnd x ∧ y.isValid x then some ({then}) else none)");
    let is = |s: &str| s.to_string();
    Some(match f {
        CFn::Word(w, op) => {
            let (t, _) = word(w);
            let (two, one) = (vec![Words(w), Words(w)], vec![Words(w)]);
            match op {
                WordOp::Add => (format!("{t}.add x y"), two),
                WordOp::Sub => (format!("{t}.sub x y"), two),
                WordOp::Mul => (format!("{t}.mul x y"), two),
                WordOp::Div => (format!("{t}.div x y"), two),
                WordOp::Mod => (format!("{t}.mod x y"), two),
                WordOp::Land => (format!("{t}.land x y"), two),
                WordOp::Lor => (format!("{t}.lor x y"), two),
                WordOp::Xor => (format!("{t}.xor x y"), two),
                WordOp::Shl => (format!("{t}.shiftLeft x y"), two),
                WordOp::Shr => (format!("{t}.shiftRight x y"), two),
                WordOp::Complement => (format!("{t}.complement x"), one),
                WordOp::Neg => (format!("{t}.neg x"), one),
                WordOp::Abs => (format!("{t}.abs x"), one),
                WordOp::Log2 => (format!("{t}.log2 x"), one),
                WordOp::DecEq => (format!("@decide _ ({t}.decEq x y)"), two),
                WordOp::DecLt => (format!("@decide _ ({t}.decLt x y)"), two),
                WordOp::DecLe => (format!("@decide _ ({t}.decLe x y)"), two),
                WordOp::OfNat => (format!("{t}.ofNat x"), vec![Nats]),
                WordOp::ToNat => (format!("{t}.toNat x"), one),
                WordOp::OfInt => (format!("{t}.ofInt x"), vec![Ints]),
                WordOp::ToInt => (format!("{t}.toInt x"), one),
            }
        }
        CFn::Convert(from, to) => (
            format!("{}.to{} x", word(from).0, word(to).0),
            vec![Words(from)],
        ),
        CFn::OfBool(w) => (format!("Bool.to{} x", word(w).0), vec![Bools]),
        CFn::MixHash => (is("mixHash x y"), vec![Words(Word::U64); 2]),
        CFn::Float(f, op) => {
            let t = float(f);
            let (two, one) = (vec![Floats(f), Floats(f)], vec![Floats(f)]);
            // (all that is no number is one)
            let bits = |x: String| format!("(fun r => if r.isNaN then 0 else r.toBits) ({x})");
            match op {
                FloatOp::Add => (bits(format!("{t}.add x y")), two),
                FloatOp::Sub => (bits(format!("{t}.sub x y")), two),
                FloatOp::Mul => (bits(format!("{t}.mul x y")), two),
                FloatOp::Div => (bits(format!("{t}.div x y")), two),
                FloatOp::Negate => (bits(format!("{t}.neg x")), one),
                FloatOp::Beq => (format!("{t}.beq x y"), two),
                FloatOp::DecLt => (format!("@decide _ ({t}.decLt x y)"), two),
                FloatOp::DecLe => (format!("@decide _ ({t}.decLe x y)"), two),
                // (Lean's library has these from v4.36.0 on)
                FloatOp::Minimum
                | FloatOp::Maximum
                | FloatOp::MinimumNumber
                | FloatOp::MaximumNumber => return None,
                FloatOp::ToBits => (format!("{t}.toBits x"), one),
                FloatOp::OfBits => {
                    let bits = match f {
                        slean_ir::c_fn::Float::F64 => Word::U64,
                        slean_ir::c_fn::Float::F32 => Word::U32,
                    };
                    (format!("({t}.ofBits x).toBits"), vec![Rounded(bits)])
                }
            }
        }
        CFn::OfFloat(f, w) => (
            format!("{}.to{} x", float(f), word(w).0),
            vec![ToConvert(f)],
        ),
        CFn::ToFloat(w, f) => (
            format!("({}.to{} x).toBits", word(w).0, float(f)),
            vec![Rounded(w)],
        ),
        CFn::ToOther(f) => (
            format!("({}.to{} x).toBits", float(f), float(f.other())),
            vec![ToConvert(f)],
        ),
        CFn::Math(f, op) => {
            let t = float(f);
            let of = |g: &str| format!("(fun r => if r.isNaN then 0 else r.toBits) ({t}.{g} x)");
            match op {
                MathOp::Abs => (of("abs"), vec![Floats(f)]),
                MathOp::Sqrt => (of("sqrt"), vec![Floats(f)]),
            }
        }
        CFn::Nat(op) => {
            let two = vec![Nats, Nats];
            match op {
                NatOp::Add => (is("Nat.add x y"), two),
                NatOp::Sub => (is("Nat.sub x y"), two),
                NatOp::Mul => (is("Nat.mul x y"), two),
                NatOp::Div => (is("Nat.div x y"), two),
                NatOp::Mod => (is("Nat.mod x y"), two),
                NatOp::Pow => (is("Nat.pow x (y % 70)"), two),
                NatOp::Gcd => (is("Nat.gcd x y"), two),
                NatOp::Land => (is("Nat.land x y"), two),
                NatOp::Lor => (is("Nat.lor x y"), two),
                NatOp::Xor => (is("Nat.xor x y"), two),
                NatOp::Shl => (is("Nat.shiftLeft x (y % 300)"), two),
                NatOp::Shr => (is("Nat.shiftRight x y"), two),
                NatOp::Log2 => (is("Nat.log2 x"), vec![Nats]),
                NatOp::Pred => (is("Nat.pred x"), vec![Nats]),
                NatOp::DecEq => (is("@decide _ (Nat.decEq x y)"), two),
                NatOp::DecLt => (is("@decide _ (Nat.decLt x y)"), two),
                NatOp::DecLe => (is("@decide _ (Nat.decLe x y)"), two),
                NatOp::ToInt => (is("Int.ofNat x"), vec![Nats]),
                NatOp::Abs => (is("Int.natAbs x"), vec![Ints]),
            }
        }
        CFn::Int(op) => {
            let two = vec![Ints, Ints];
            match op {
                IntOp::Add => (is("Int.add x y"), two),
                IntOp::Sub => (is("Int.sub x y"), two),
                IntOp::Mul => (is("Int.mul x y"), two),
                IntOp::Div => (is("Int.tdiv x y"), two),
                IntOp::Mod => (is("Int.tmod x y"), two),
                IntOp::EDiv => (is("Int.ediv x y"), two),
                IntOp::EMod => (is("Int.emod x y"), two),
                IntOp::Neg => (is("Int.neg x"), vec![Ints]),
                IntOp::NegSuccOfNat => (is("Int.negSucc x"), vec![Nats]),
                IntOp::DecEq => (is("@decide _ (Int.decEq x y)"), two),
                IntOp::DecLt => (is("@decide _ (Int.decLt x y)"), two),
                IntOp::DecLe => (is("@decide _ (Int.decLe x y)"), two),
                IntOp::DecNonneg => (is("@decide _ (Int.decNonneg x)"), vec![Ints]),
                IntOp::ToNat => (is("Int.toNat x"), vec![Ints]),
            }
        }
        CFn::Array(op) => {
            let (read, uread) = (vec![Arrays, At], vec![Arrays, UAt]);
            let set = vec![Arrays, At, Elems];
            let swap = vec![Arrays, At, At];
            match op {
                ArrayOp::GetSize => (is("Array.size x"), vec![Arrays]),
                ArrayOp::Size => (is("Array.usize x"), vec![Arrays]),
                ArrayOp::FGet => (at("x", "y", "Array.getInternal x y h"), read),
                ArrayOp::UGet => (at("x", "y.toNat", "Array.uget x y h"), uread),
                ArrayOp::Get => (is("Array.get!Internal x y"), read),
                // (the compiler's, where an element is only looked at)
                ArrayOp::FGetBorrowed => (
                    at("(rows x)", "y", "(Array.getInternal (rows x) y h).size"),
                    read,
                ),
                ArrayOp::UGetBorrowed => (
                    at("(rows x)", "y.toNat", "(Array.uget (rows x) y h).size"),
                    uread,
                ),
                ArrayOp::GetBorrowed => (is("(Array.get!Internal (rows x) y).size"), read),
                ArrayOp::FSet => (at("x", "y", "Array.set x y z h"), set),
                ArrayOp::USet => (
                    at("x", "y.toNat", "Array.uset x y z h"),
                    vec![Arrays, UAt, Elems],
                ),
                ArrayOp::Set => (is("Array.set! x y z"), set),
                ArrayOp::FSwap => (
                    is(
                        "(if h : y < x.size ∧ z < x.size then some (Array.swap x y z h.1 h.2) else none)",
                    ),
                    swap,
                ),
                ArrayOp::USwap => return None,
                ArrayOp::Swap => (is("Array.swapIfInBounds x y z"), swap),
                ArrayOp::Push => (is("Array.push x y"), vec![Arrays, Elems]),
                ArrayOp::Pop => (is("Array.pop x"), vec![Arrays]),
                ArrayOp::Empty => (
                    is("(Array.emptyWithCapacity (x % 100) : Array Nat).push y"),
                    vec![Nats, Elems],
                ),
            }
        }
        CFn::Scalars(op) => {
            let (read, set) = (vec![Bytes, At], vec![Bytes, At, ByteElems]);
            match op {
                ScalarsOp::Size => (is("ByteArray.usize x"), vec![Bytes]),
                ScalarsOp::BytesSize => (is("ByteArray.size x"), vec![Bytes]),
                ScalarsOp::BytesFGet => (at("x", "y", "ByteArray.get x y h"), read),
                ScalarsOp::BytesUGet => {
                    (at("x", "y.toNat", "ByteArray.uget x y h"), vec![Bytes, UAt])
                }
                ScalarsOp::BytesGet => (is("ByteArray.get! x y"), read),
                ScalarsOp::BytesFSet => (at("x", "y", "ByteArray.set x y z h"), set),
                ScalarsOp::BytesUSet => (
                    at("x", "y.toNat", "ByteArray.uset x y z h"),
                    vec![Bytes, UAt, ByteElems],
                ),
                ScalarsOp::BytesSet => (is("ByteArray.set! x y z"), set),
                ScalarsOp::BytesPush => (is("ByteArray.push x y"), vec![Bytes, ByteElems]),
                ScalarsOp::BytesEmpty => (
                    is("(ByteArray.emptyWithCapacity (x % 100)).push y"),
                    vec![Nats, ByteElems],
                ),
                ScalarsOp::FloatsSize => (is("FloatArray.size x"), vec![FloatArrays]),
                ScalarsOp::FloatsFGet => {
                    (at("x", "y", "FloatArray.get x y h"), vec![FloatArrays, At])
                }
                ScalarsOp::FloatsUGet => (
                    at("x", "y.toNat", "FloatArray.uget x y h"),
                    vec![FloatArrays, UAt],
                ),
                ScalarsOp::FloatsGet => (is("FloatArray.get! x y"), vec![FloatArrays, At]),
                ScalarsOp::FloatsFSet => (
                    at("x", "y", "FloatArray.set x y z h"),
                    vec![FloatArrays, At, FloatElems],
                ),
                ScalarsOp::FloatsUSet => (
                    at("x", "y.toNat", "FloatArray.uset x y z h"),
                    vec![FloatArrays, UAt, FloatElems],
                ),
                ScalarsOp::FloatsSet => (
                    is("FloatArray.set! x y z"),
                    vec![FloatArrays, At, FloatElems],
                ),
                ScalarsOp::FloatsPush => (is("FloatArray.push x y"), vec![FloatArrays, FloatElems]),
                ScalarsOp::FloatsEmpty => (
                    is("(FloatArray.emptyWithCapacity (x % 100)).push y"),
                    vec![Nats, FloatElems],
                ),
            }
        }
        CFn::String(op) => {
            let (two, place) = (vec![Strings, Strings], vec![Strings, Places]);
            match op {
                StringOp::Push => (is("String.push x y"), vec![Strings, Chars]),
                StringOp::Append => (is("String.append x y"), two),
                StringOp::Length => (is("String.length x"), vec![Strings]),
                StringOp::DecEq => (is("@decide _ (String.decEq x y)"), two),
                StringOp::DecLt => (is("@decide _ (String.decidableLT x y)"), two),
                StringOp::Hash => (is("String.hash x"), vec![Strings]),
                StringOp::GetByte => (
                    is(
                        "(if h : y < x.utf8ByteSize then some (String.Internal.getUTF8Byte x y h) else none)",
                    ),
                    vec![Strings, At],
                ),
                StringOp::UGetByte => (
                    is(
                        "(if h : y.toNat < x.utf8ByteSize then some (String.Internal.ugetUTF8Byte x y h) else none)",
                    ),
                    vec![Strings, UAt],
                ),
                StringOp::Utf8ByteSize => (is("String.utf8ByteSize x"), vec![Strings]),
                StringOp::AtEnd => (is("String.Pos.Raw.atEnd x y"), place),
                StringOp::Get => (is("String.Pos.Raw.get x y"), place),
                StringOp::GetFast => (inside("String.Pos.Raw.get' x y h.1"), place),
                StringOp::Next => (is("String.Pos.Raw.next x y"), place),
                StringOp::NextFast => (inside("String.Pos.Raw.next' x y h.1"), place),
                StringOp::Prev => (is("String.Pos.Raw.prev x y"), place),
                StringOp::Set => (is("String.Pos.Raw.set x y z"), vec![Strings, Places, Chars]),
                // (A place that is a big number is left out: Lean v4.33.1's C gives the borrowed string back as its own there,
                // `return s;` in `lean_string_utf8_extract`, and `lean` ends with a segmentation fault some calls later.)
                StringOp::Extract => (
                    is(
                        "(if y.byteIdx < 2 ^ 63 ∧ z.byteIdx < 2 ^ 63 then some (String.Pos.Raw.extract x y z) else none)",
                    ),
                    vec![Strings, Places, Places],
                ),
                // (Lean's library names it from v4.34.0 on.)
                StringOp::ExtractFast => return None,
            }
        }
    })
}

/// How many functions a program calls.
const EACH: usize = 10;

/// Program `idx`: the calls of [`EACH`] functions of the table, by turns, each as it is, with numbers known to be small,
/// with the last one a literal, and with an object that nobody else holds.
pub fn program(idx: usize) -> String {
    let calls: Vec<_> = CFn::all().filter_map(|f| Some((f, call(f)?))).collect();
    let turns = calls.len().div_ceil(EACH);
    of_calls(calls.iter().skip(idx % turns * EACH).take(EACH))
}

/// The program that calls each of `of` so.
fn of_calls<'a>(of: impl Iterator<Item = &'a (CFn, (String, Vec<Of>))>) -> String {
    let mut defs = String::new();
    let mut runs = String::new();
    for (n, (f, (term, args))) in of.enumerate() {
        let vars = ["x", "y", "z"];
        let args: Vec<_> = vars.iter().zip(args).collect();
        let mut lets = vec![String::new()];
        let nats: String = (args
            .iter()
            .filter(|(_, of)| matches!(of, Of::Nats | Of::At)))
        .map(|(x, _)| format!("  let {x} := {x} % 4\n"))
        .collect();
        if !nats.is_empty() {
            lets.push(nats);
        }
        if let Some((x, Of::Nats | Of::At)) = args.last() {
            lets.push(format!("  let {x} := 3\n"));
        }
        if let Some((x, _)) = args.iter().find(|(_, of)| of.is_changed()) {
            lets.push(format!("  let {x} := fresh {x}\n"));
        }
        let (params, lists): (Vec<_>, Vec<_>) = args
            .iter()
            .map(|(x, of)| {
                let (ty, list) = of.list();
                (format!("({x} : {ty})"), list)
            })
            .unzip();
        for (way, lets) in lets.iter().enumerate() {
            defs.push_str(&format!(
                "@[noinline] def f{n}_{way} {} : String :=\n{lets}  toString ({term})\n",
                params.join(" ")
            ));
            runs.push_str(&format!(
                "  run{} \"{} {way}\" {} f{n}_{way}\n",
                lists.len(),
                f.symbol(),
                lists.join(" ")
            ));
        }
    }
    format!("{LISTS}{defs}\ndef main : IO Unit := do\n{runs}")
}

/// What the programs have in common: the lists, and what goes through them.
const LISTS: &str = r#"set_option linter.unusedVariables false

@[noinline] def nats : Array Nat := #[0, 1, 2, 3, 7, 31, 32, 33, 63, 64, 65, 255, 256, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1,
  2 ^ 32, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 128 - 1, 2 ^ 200 + 5]
@[noinline] def ints : Array Int :=
  #[0, 1, 2, 7, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 31 + 1, 2 ^ 32, 2 ^ 62, 2 ^ 63, 2 ^ 64, 2 ^ 200 + 5].flatMap fun n => #[n, -n]
@[noinline] def words (w : Nat) : Array Nat :=
  #[0, 1, 2, 7, w - 1, w, w + 1, 2 ^ (w - 1) - 1, 2 ^ (w - 1), 2 ^ w - 2, 2 ^ w - 1]
@[noinline] def floats : Array Float :=
  #[0, -0.0, 1, -1.5, 0.1, 1e30, -1e30, 1e308, 5e-324, 1e-40, 1 / 0, -1 / 0, 0 / 0, 16777217]
@[noinline] def aroundWords : Array Float :=
  let ends := #[7, 8, 15, 16, 31, 32, 63, 64].map fun k : Nat => (2 ^ k : Nat).toFloat
  let around := ends.flatMap fun x => #[x - 1, x - 0.5, x, x + 0.5, x + 1, Float.ofBits (x.toBits - 1), Float.ofBits (x.toBits + 1)]
  let rounded : Array Float := #[0.3, 0.5, 0.99999999, 2.5, 16777219, 1 + 2 ^ (-24 : Float), 1 + 3 * 2 ^ (-24 : Float), 2 ^ (-150 : Float),
    1.5 * 2 ^ (-149 : Float), 2 ^ (-1074 : Float), 2 ^ (128 : Float), 1e308]
  floats ++ (around ++ rounded).flatMap fun x => #[x, -x]
/-- Numbers that a floating-point number has no room for, half-way between two of them and beside it, and bits that are no number. -/
@[noinline] def rounded : Array Nat :=
  let halfWay := #[2 ^ 24 + 1, 2 ^ 24 + 3, 2 ^ 53 + 1, 2 ^ 53 + 3].flatMap fun n => #[n - 1, n, n + 1, n * 128, n * 128 + 1]
  halfWay ++ halfWay.map (2 ^ 64 - ·) ++ #[0x7ff0000000000001, 0xfff8000000000001, 0x7f800001, 0xffc00001, 0x7ff0000000000000, 0xff800000]
@[noinline] def arrays : Array (Array Nat) := #[#[], #[5], #[1, 2 ^ 70, 3], (Array.range 10).map (· * 2 ^ 61)]
@[noinline] def bytes : Array ByteArray := #[⟨#[]⟩, ⟨#[7]⟩, ⟨#[1, 128, 255]⟩, ⟨(Array.range 40).map Nat.toUInt8⟩]
@[noinline] def floatArrays : Array FloatArray := #[⟨#[]⟩, ⟨#[1]⟩, ⟨floats⟩]
@[noinline] def strings : Array String :=
  #["", "a", "abc", "abd", "é", "aé∈😀b", "\x00", "a\x00b", "0123456789abcdef0123456789abcdef"]
@[noinline] def places : Array String.Pos.Raw := ((List.range 14).toArray ++ #[32, 33, 2 ^ 63 - 1, 2 ^ 64]).map (⟨·⟩)
@[noinline] def at' : Array Nat := #[0, 1, 2, 3, 9, 10, 39, 40, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64]

/-- Arrays that hold `x`, and longer ones. -/
@[noinline] def rows (x : Array Nat) : Array (Array Nat) := x.map fun n => x.push n

class Fresh (α : Type) where
  /-- An equal object that nobody else holds. -/
  fresh : α → α
instance : Fresh (Array Nat) := ⟨fun a => a.map (· + 0)⟩
instance : Fresh ByteArray := ⟨fun a => ⟨a.data.map (· + 0)⟩⟩
instance : Fresh FloatArray := ⟨fun a => ⟨a.data.map (- -·)⟩⟩
instance : Fresh String := ⟨fun s => String.ofList s.toList⟩
@[noinline] def fresh {α : Type} [Fresh α] (a : α) : α := Fresh.fresh a

instance : ToString String.Pos.Raw := ⟨fun p => toString p.byteIdx⟩
instance : ToString ByteArray := ⟨fun a => toString a.data⟩
instance : ToString FloatArray := ⟨fun a => toString (a.data.map Float.toBits)⟩

def run1 {α : Type} (what : String) (xs : Array α) (f : α → String) : IO Unit := do
  IO.println s!"{what}: {xs.map f}"
def run2 {α β : Type} (what : String) (xs : Array α) (ys : Array β) (f : α → β → String) : IO Unit := do
  for i in [0:xs.size] do
    let some x := xs[i]? | continue
    IO.println s!"{what} {i}: {ys.map (f x)}"
def run3 {α β γ : Type} (what : String) (xs : Array α) (ys : Array β) (zs : Array γ) (f : α → β → γ → String) :
    IO Unit := do
  for i in [0:xs.size] do
    let some x := xs[i]? | continue
    IO.println s!"{what} {i}: {hash (ys.map fun y => zs.map (f x y))}"

"#;

#[cfg(test)]
mod tests {
    use super::*;
    use slean_ir::Name;
    use slean_ir::c_fn::Counts;
    use slean_ir::library::ModuleAt;
    use slean_ir::types::{Callable as _, Decl, IrType};
    use std::collections::{BTreeMap, BTreeSet};
    use std::path::Path;

    /// The externs of stock Lean's module `module`.
    fn externs(stock: &Path, module: &str) -> Vec<Decl> {
        let path = stock.join("lib/lean").join(module.replace('.', "/"));
        let there = |ends: &[&str]| -> Vec<_> {
            let files = ends.iter().map(|end| path.with_extension(end));
            files.filter(|f| f.is_file()).collect()
        };
        let data = there(&["olean", "olean.server", "olean.private"]);
        let m = ModuleAt::by_files(Name::from_dotted(module), (data, there(&["ir.sig", "ir"])));
        m.unwrap().externs_and_exports().unwrap().0
    }

    /// Which of the objects that the C function `symbol` is given it only borrows, as `header` (`lean.h`) says; none where
    /// that doesn't declare it.
    fn borrows(header: &str, symbol: &str) -> Option<Vec<bool>> {
        let given = header.lines().find_map(|l| {
            let (before, after) = l.split_once(&format!("{symbol}("))?;
            let declared = ["static inline", "LEAN_EXPORT"]
                .iter()
                .any(|s| l.starts_with(s));
            (declared && before.ends_with([' ', '*'])).then_some(after)
        })?;
        let objects = given
            .split(')')
            .next()?
            .split(',')
            .filter(|p| p.contains("lean_obj"));
        Some(
            objects
                .map(|p| p.trim().starts_with("b_lean_obj_arg"))
                .collect(),
        )
    }

    /// spec 015 FR100: a function that the table says to change no count borrows whatever it is given, as `lean.h` says. (A
    /// declaration may say otherwise: `String.getUtf8Byte` takes a string that nobody frees, in stock Lean neither.) spec 048 FR18: one
    /// that changes an array takes it over, first of all that it is given; one that makes one borrows what it is given, and so does
    /// one that only reads an array.
    #[test]
    fn the_table_counts_as_the_header_does() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let header = std::fs::read_to_string(stock.join("include/lean/lean.h")).unwrap();
        for f in CFn::all() {
            let Some(borrows) = borrows(&header, &f.symbol()) else {
                let elsewhere = matches!(f, CFn::Math(..) | CFn::String(StringOp::ExtractFast));
                let in_lean = CFn::IN_LEAN.iter().any(|(_, g)| *g == f);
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
                assert!(elsewhere || newer || in_lean, "{f:?} is not in lean.h");
                continue;
            };
            match f.counts() {
                Counts::Something => {}
                Counts::Changes { .. } => assert_eq!(borrows.first(), Some(&false), "{f:?}"),
                Counts::Nothing { .. } | Counts::Lends(_) | Counts::Makes => assert!(
                    borrows.iter().all(|b| *b),
                    "{f:?} takes an object: {borrows:?}"
                ),
            }
            if let Some(array) = f.reads() {
                assert_eq!(borrows.get(array), Some(&true), "{f:?}");
            }
        }
    }

    /// Functions that `lean.h` defines, which stock Lean's C compiler writes where they're called, and that slean's compiled code calls:
    /// why, and which. (Of every version of Lean that slean is made for.)
    const CALLED: &[(&str, &[&str])] = &[
        (
            "it makes an object, or waits for one: the call is the least of it",
            &[
                "lean_mk_empty_array_with_capacity",
                "lean_mk_empty_byte_array",
                "lean_mk_empty_float_array",
                "lean_mk_thunk",
                "lean_task_bind",
                "lean_task_get_own",
                "lean_task_map",
                "lean_task_spawn",
                "lean_thunk_get_own",
                "lean_thunk_pure",
            ],
        ),
        (
            "it's nothing but a call of the runtime's in C, too",
            &[
                "lean_byte_array_dec_lt",
                "lean_sarray_dec_eq",
                "lean_string_dec_lt",
            ],
        ),
        (
            "a constant, which nobody asks for again and again",
            &[
                "lean_get_max_ctor_fields",
                "lean_get_max_ctor_num_objs",
                "lean_get_max_ctor_scalars_size",
                "lean_get_max_ctor_tag",
                "lean_get_usize_size",
                "lean_internal_is_stage0",
                "lean_manual_get_root",
                "lean_system_platform_target",
                "lean_version_get_is_release",
                "lean_version_get_major",
                "lean_version_get_minor",
                "lean_version_get_patch",
                "lean_version_get_special_desc",
            ],
        ),
        (
            "once for an array or a string as a whole, which is made of another one",
            &[
                "lean_array_mark_linear",
                "lean_array_propagate_mark",
                "lean_sarray_mark_linear",
                "lean_sarray_propagate_mark",
                "lean_string_mark_linear",
                "lean_string_propagate_mark",
            ],
        ),
        (
            "still to be done: a few instructions in C, and the call is most of what it takes",
            &[
                "lean_array_pop",
                "lean_expr_data",
                "lean_int_div_exact",
                "lean_int_neg_succ_of_nat",
                "lean_is_exclusive_obj",
                "lean_is_scalar",
                "lean_nat_div_exact",
                "lean_nat_hash",
                "lean_nat_shiftl",
                "lean_obj_tag_nat",
                "lean_ptr_addr",
                "lean_runtime_hold",
                "lean_strict_and",
                "lean_strict_or",
                "lean_uint16_of_nat_mk",
                "lean_uint32_mix_hash",
                "lean_uint32_of_nat_mk",
                "lean_uint64_mul_mod",
                "lean_uint64_of_nat_mk",
                "lean_uint8_of_nat_mk",
                "lean_usize_of_nat_mk",
                "lean_void_mk",
            ],
        ),
        (
            "still to be done: a character put to a string takes a third longer than in C",
            &["lean_string_push"],
        ),
    ];

    /// spec 015 FR117: a function that `lean.h` defines and a declaration of Lean's library names is instructions in compiled code, or is
    /// named here with the reason for the call. (What another version of Lean has as well may stay here.)
    #[test]
    fn what_lean_h_defines_is_instructions_or_has_a_reason() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let modules = crate::stock_lean::modules(&stock, &["Init", "Std", "Lean", "Lake"]).unwrap();
        let externs = modules.values().flat_map(|m| externs(&stock, m));
        let named: BTreeSet<String> = externs
            .filter_map(|d| d.names_in_c().map(str::to_string))
            .collect();
        let defined = |s: &str| slean_ir::c_types::in_header(s).is_some_and(|f| f.inline);
        let called: BTreeSet<&str> = (named.iter().map(String::as_str))
            .filter(|s| defined(s) && !slean_ir::jit::has_instructions(s))
            .collect();
        let listed: BTreeSet<&str> = CALLED.iter().flat_map(|(_, of)| *of).copied().collect();
        let no_reason: Vec<_> = called.difference(&listed).collect();
        assert!(
            no_reason.is_empty(),
            "called without a reason here: {no_reason:?}"
        );
        let no_call: Vec<_> = listed
            .iter()
            .filter(|s| defined(s) && !called.contains(*s))
            .collect();
        assert!(no_call.is_empty(), "never called: {no_call:?}");
    }

    /// spec 015 FR100: a function's result is an object where the table says so, as in each declaration of Lean's library
    /// that names it; and the programs call each function that a declaration names, by that name.
    #[test]
    fn the_table_is_what_lean_declares_and_each_function_is_called() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let mut names: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let modules = crate::stock_lean::modules(&stock, &["Init", "Std", "Lean", "Lake"]).unwrap();
        for d in modules.values().flat_map(|m| externs(&stock, m)) {
            let Some(f) = d.names_in_c().and_then(CFn::of) else {
                continue;
            };
            let of = names.entry(f.symbol()).or_default();
            of.push(d.name().to_string());
            let object = |t: &IrType| !t.is_scalar() && !matches!(t, IrType::Erased | IrType::Void);
            let result_is_an_object = !matches!(
                f.counts(),
                Counts::Nothing {
                    result_is_an_object: false
                }
            );
            assert_eq!(object(d.result_type()), result_is_an_object, "{}", d.name());
            if let Counts::Lends(e) = f.counts() {
                assert!(object(&d.params()[e.array].ty), "{}", d.name());
            }
        }
        for (name, f) in CFn::IN_LEAN {
            names.entry(f.symbol()).or_default().push(name.to_string());
        }
        for f in CFn::all() {
            let names = names.get(&f.symbol()).cloned().unwrap_or_default();
            let Some((term, _)) = call(f) else {
                assert!(names.is_empty(), "{f:?} is not called: {names:?}");
                continue;
            };
            let named = |n: &String| {
                let n = Name::from_dotted(n).to_string();
                term.contains(n.strip_suffix("Borrowed").unwrap_or(&n))
            };
            assert!(names.iter().any(named), "{term} is no call of {names:?}");
        }
    }
}
