//! spec 035 FR51: slean's library in parts, from which a program gets what it uses. A program that stock Lean links has all of Lean that it
//! uses within it, and starts on a machine without Lean. slean's does, too.
//!
//! When a toolchain is built, the object files that its `libleanshared` was linked from are taken apart ([`make`]): each function, each
//! variable, each table is a part, with what it refers to and what the unwinder has to know of it. They go into one file, [`FILE`]. As a
//! program is linked, [`take`] walks from the names that its own objects lack to all that these reach, and writes ONE object file with it.
//! The host's linker joins that with the program's own. So a name of slean's library can't meet one of the program's or of its C and C++
//! code: but for the names that the program asked for, the object gives none.
//!
//! What a part needs is in the parts or in the C library: [`make`] refuses a library with a name that neither has. So a link never lacks
//! anything, whatever the program uses.

mod coff;
mod elf;
mod first;
mod macho;
pub mod make;
pub mod take;

/// The file of a toolchain's `lib/lean`.
pub const FILE: &str = "lean.parts";

/// How the file begins, with the number of its form.
const MAGIC: &[u8; 16] = b"slean's parts 2\n";

/// How far an ARM processor's call goes, in bytes.
const A_CALL: u64 = 1 << 27;

/// Whose object files the parts are made of, and a program's link gets one of: the system's form, and the processor's instructions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum System {
    LinuxX86,
    LinuxArm,
    WindowsX86,
    MacX86,
    MacArm,
}

impl System {
    fn of(number: u16) -> Option<System> {
        let all = [
            System::LinuxX86,
            System::LinuxArm,
            System::WindowsX86,
            System::MacX86,
            System::MacArm,
        ];
        all.into_iter().find(|s| s.number() == number)
    }

    /// The number that its object files have for the processor. (No two have the same.)
    fn number(self) -> u16 {
        match self {
            System::LinuxX86 => elf::EM_X86_64,
            System::LinuxArm => elf::EM_AARCH64,
            System::WindowsX86 => coff::MACHINE,
            System::MacX86 => macho::X86,
            System::MacArm => macho::ARM,
        }
    }

    fn is_mac(self) -> bool {
        matches!(self, System::MacX86 | System::MacArm)
    }

    /// What's between two functions, where no processor goes on: instructions that end the process.
    fn between(self) -> u8 {
        match self {
            System::LinuxX86 | System::WindowsX86 | System::MacX86 => 0xcc,
            System::LinuxArm | System::MacArm => 0,
        }
    }
}

/// What of an object file a part goes into.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Kind {
    Text,
    RoData,
    /// What a function does with a panic that passes it.
    Except,
    /// Written by the loader alone.
    RelRo,
    /// What runs as a program starts, in this order: the C++ library's streams and its constants, what Rust's standard library does (it takes
    /// the program's arguments), and all others.
    InitStreams,
    InitConstants,
    InitRust,
    Init,
    TData,
    TBss,
    Data,
    /// lean-obj's `lean_export`.
    Exports,
    Bss,
    /// Which records of the unwinder's each function has, on Windows; a line for each function, on macOS.
    Functions,
    /// macOS' alone: what the loader has for each thread's own variables, and the unwinder's other records.
    Variables,
    Unwinding,
    /// Windows' alone, as all that follow: where `lean_export`'s list begins, and where it ends.
    FirstExport,
    LastExport,
    /// The tables of what a program takes from DLLs: the DLLs, each one's names, their addresses, which the loader writes, and both sorts of names.
    Libraries,
    Lookups,
    Addresses,
    Hints,
    LibraryNames,
}

const KINDS: [Kind; 23] = [
    Kind::Text,
    Kind::RoData,
    Kind::Except,
    Kind::RelRo,
    Kind::InitStreams,
    Kind::InitConstants,
    Kind::InitRust,
    Kind::Init,
    Kind::TData,
    Kind::TBss,
    Kind::Data,
    Kind::Exports,
    Kind::Bss,
    Kind::Functions,
    Kind::Variables,
    Kind::Unwinding,
    Kind::FirstExport,
    Kind::LastExport,
    Kind::Libraries,
    Kind::Lookups,
    Kind::Addresses,
    Kind::Hints,
    Kind::LibraryNames,
];

impl Kind {
    /// Whether it lists functions that run as a program starts.
    fn runs_first(self) -> bool {
        use Kind::{Init, InitConstants, InitRust, InitStreams};
        matches!(self, InitStreams | InitConstants | InitRust | Init)
    }

    /// Whether nobody writes it while a program runs.
    fn is_fixed(self) -> bool {
        matches!(self, Kind::Text | Kind::RoData | Kind::Except | Kind::RelRo)
    }

    /// Whether it's zeros that no file holds.
    fn is_empty(self) -> bool {
        matches!(self, Kind::Bss | Kind::TBss)
    }
}

/// What a reference is to. Its number in the file: the parts', then the other names', then each kind's begin and end.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum To {
    Part(u32),
    /// A name of the C library's or the linker's.
    Name(u32),
    /// Where all parts of a kind begin.
    Begin(u8),
    End(u8),
}

/// How many parts and other names there are.
#[derive(Clone, Copy)]
struct Counts {
    parts: u32,
    names: u32,
}

impl Counts {
    fn number(self, to: To) -> u32 {
        let bounds = self.parts + self.names;
        match to {
            To::Part(p) => p,
            To::Name(n) => self.parts + n,
            To::Begin(kind) => bounds + 2 * u32::from(kind),
            To::End(kind) => bounds + 2 * u32::from(kind) + 1,
        }
    }

    fn to(self, number: u32) -> To {
        match number.checked_sub(self.parts) {
            None => To::Part(number),
            Some(n) if n < self.names => To::Name(n),
            Some(n) => {
                let of = n - self.names;
                // fits: below twice the kinds
                match (of / 2) as u8 {
                    kind if of % 2 == 0 => To::Begin(kind),
                    kind => To::End(kind),
                }
            }
        }
    }
}

/// A reference in a part: where, the relocation's type in ELF (or one of [`coff`]'s or [`macho`]'s own), to what, and what's added.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Ref {
    at: u32,
    how: u32,
    to: To,
    plus: i64,
}

// ---- Numbers in the file: seven bits a byte, the smallest first

fn put(out: &mut Vec<u8>, mut n: u64) {
    while n >= 0x80 {
        out.push(n as u8 | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

fn put_signed(out: &mut Vec<u8>, n: i64) {
    put(out, ((n << 1) ^ (n >> 63)) as u64);
}

fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    put(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

/// Reads what the `put`s write. (A frame has a checksum, so what's read is what was written.)
struct Bytes<'a>(&'a [u8]);

impl<'a> Bytes<'a> {
    fn get(&mut self) -> u64 {
        let (mut n, mut shift) = (0, 0);
        loop {
            let b = self.0[0];
            self.0 = &self.0[1..];
            n |= u64::from(b & 0x7f) << shift;
            if b < 0x80 {
                return n;
            }
            shift += 7;
        }
    }

    /// A number that was a `u32`.
    fn small(&mut self) -> u32 {
        self.get() as u32
    }

    fn signed(&mut self) -> i64 {
        let n = self.get();
        (n >> 1) as i64 ^ -((n & 1) as i64)
    }

    fn take(&mut self, len: usize) -> &'a [u8] {
        let (taken, rest) = self.0.split_at(len);
        self.0 = rest;
        taken
    }

    fn bytes(&mut self) -> &'a [u8] {
        let len = self.get() as usize;
        self.take(len)
    }
}

/// The references `refs` of the part `of`, in their places' order.
fn put_refs(out: &mut Vec<u8>, refs: &[Ref], of: u32, counts: Counts) {
    put(out, refs.len() as u64);
    let mut last = 0;
    for r in refs {
        put(out, u64::from(r.at - last));
        last = r.at;
        put(out, u64::from(r.how));
        put_signed(out, i64::from(counts.number(r.to)) - i64::from(of));
        put_signed(out, r.plus);
    }
}

fn refs(from: &mut Bytes<'_>, of: u32, counts: Counts) -> Vec<Ref> {
    let mut last = 0;
    let n = from.get();
    let one = |_| {
        last += from.small();
        let how = from.small();
        // fits: it was made of a `u32`
        let to = counts.to((from.signed() + i64::from(of)) as u32);
        let plus = from.signed();
        let at = last;
        Ref { at, how, to, plus }
    };
    (0..n).map(one).collect()
}

/// A program's or a part's symbol: a function's (`true`) or a variable's.
struct Named<'a> {
    at: u32,
    size: u32,
    function: bool,
    name: &'a [u8],
}

fn put_named(out: &mut Vec<u8>, s: &Named<'_>) {
    put(out, u64::from(s.at));
    put(out, u64::from(s.size) << 1 | u64::from(s.function));
    put_bytes(out, s.name);
}

fn named<'a>(from: &mut Bytes<'a>) -> Named<'a> {
    let at = from.small();
    let size = from.get();
    Named {
        at,
        size: (size >> 1) as u32,
        function: size & 1 == 1,
        name: from.bytes(),
    }
}

/// A record of `.eh_frame` without its length and its reference to the common one: its bytes, and the references in them.
struct Unwinding {
    /// Which common record it goes with (none of a common one).
    common: u32,
    bytes: Vec<u8>,
    refs: Vec<Ref>,
}
