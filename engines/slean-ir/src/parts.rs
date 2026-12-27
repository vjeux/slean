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

pub mod make;
pub mod take;

/// The file of a toolchain's `lib/lean`.
pub const FILE: &str = "lean.parts";

/// How the file begins, with the number of its form.
const MAGIC: &[u8; 16] = b"slean's parts 2\n";

/// How far an ARM processor's call goes, in bytes.
const A_CALL: u64 = 1 << 27;

/// Whose instructions the parts have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Processor {
    X86,
    Arm,
}

impl Processor {
    fn of(number: u16) -> Option<Processor> {
        [Processor::X86, Processor::Arm]
            .into_iter()
            .find(|p| p.number() == number)
    }

    /// ELF's number for it.
    fn number(self) -> u16 {
        match self {
            Processor::X86 => elf::EM_X86_64,
            Processor::Arm => elf::EM_AARCH64,
        }
    }

    /// What's between two functions, where no processor goes on: instructions that end the process.
    fn between(self) -> u8 {
        match self {
            Processor::X86 => 0xcc,
            Processor::Arm => 0,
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
}

const KINDS: [Kind; 13] = [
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
];

impl Kind {
    /// The section's name, type and flags.
    fn section(self) -> (&'static str, u32, u32) {
        use elf::*;
        let (write, all) = (SHF_ALLOC | SHF_WRITE, SHF_ALLOC);
        match self {
            Kind::Text => (".text", SHT_PROGBITS, all | SHF_EXECINSTR),
            Kind::RoData => (".rodata", SHT_PROGBITS, all),
            Kind::Except => (".gcc_except_table", SHT_PROGBITS, all),
            Kind::RelRo => (".data.rel.ro", SHT_PROGBITS, write),
            Kind::InitStreams => (".init_array.00090", SHT_INIT_ARRAY, write),
            Kind::InitRust => (".init_array.00099", SHT_INIT_ARRAY, write),
            Kind::InitConstants => (".init_array.00098", SHT_INIT_ARRAY, write),
            Kind::Init => (".init_array", SHT_INIT_ARRAY, write),
            Kind::TData => (".tdata", SHT_PROGBITS, write | SHF_TLS),
            Kind::TBss => (".tbss", SHT_NOBITS, write | SHF_TLS),
            Kind::Data => (".data", SHT_PROGBITS, write),
            Kind::Exports => ("slean_exports", SHT_PROGBITS, write),
            Kind::Bss => (".bss", SHT_NOBITS, write),
        }
    }

    /// The kind of a section by that name that lists functions which run as a program starts.
    fn of_an_init(name: &[u8]) -> Option<Kind> {
        // (a linker goes by the number: Rust's `compiler_builtins` asks so which instructions an ARM processor has)
        let name = if name == b".init_array.90" {
            b".init_array.00090"
        } else {
            name
        };
        let mut inits = KINDS.into_iter().filter(|k| k.runs_first());
        inits.find(|k| k.section().0.as_bytes() == name)
    }

    /// Whether it lists functions that run as a program starts.
    fn runs_first(self) -> bool {
        self.section().1 == elf::SHT_INIT_ARRAY
    }

    /// Whether it's zeros that no file holds.
    fn is_empty(self) -> bool {
        matches!(self, Kind::Bss | Kind::TBss)
    }
}

/// ELF's numbers, as the files have them.
#[rustfmt::skip]
mod elf {
    pub const SHT_PROGBITS: u32 = 1;
    pub const SHT_SYMTAB: u32 = 2;
    pub const SHT_STRTAB: u32 = 3;
    pub const SHT_RELA: u32 = 4;
    pub const SHT_NOTE: u32 = 7;
    pub const SHT_NOBITS: u32 = 8;
    pub const SHT_REL: u32 = 9;
    pub const SHT_INIT_ARRAY: u32 = 14;
    pub const SHT_FINI_ARRAY: u32 = 15;
    pub const SHT_PREINIT_ARRAY: u32 = 16;
    pub const SHT_GROUP: u32 = 17;
    pub const SHT_SYMTAB_SHNDX: u32 = 18;
    pub const SHF_WRITE: u32 = 0x1;
    pub const SHF_ALLOC: u32 = 0x2;
    pub const SHF_EXECINSTR: u32 = 0x4;
    pub const SHF_MERGE: u32 = 0x10;
    pub const SHF_INFO_LINK: u32 = 0x40;
    pub const SHF_TLS: u32 = 0x400;
    pub const SHF_GNU_RETAIN: u32 = 0x20_0000;
    pub const SHN_UNDEF: u16 = 0;
    pub const SHN_COMMON: u16 = 0xfff2;
    pub const SHN_XINDEX: u16 = 0xffff;
    pub const STB_LOCAL: u8 = 0;
    pub const STB_GLOBAL: u8 = 1;
    pub const STB_WEAK: u8 = 2;
    pub const STT_NOTYPE: u8 = 0;
    pub const STT_OBJECT: u8 = 1;
    pub const STT_FUNC: u8 = 2;
    pub const STT_SECTION: u8 = 3;
    pub const STT_TLS: u8 = 6;
    pub const STT_GNU_IFUNC: u8 = 10;
    pub const GRP_COMDAT: u32 = 1;
    pub const ET_REL: u16 = 1;
    pub const EM_X86_64: u16 = 62;
    pub const R_X86_64_64: u32 = 1;
    pub const R_X86_64_PC32: u32 = 2;
    pub const R_X86_64_PLT32: u32 = 4;
    pub const R_X86_64_GOTPCREL: u32 = 9;
    pub const R_X86_64_DTPOFF64: u32 = 17;
    pub const R_X86_64_TLSGD: u32 = 19;
    pub const R_X86_64_TLSLD: u32 = 20;
    pub const R_X86_64_DTPOFF32: u32 = 21;
    pub const R_X86_64_GOTTPOFF: u32 = 22;
    pub const R_X86_64_PC64: u32 = 24;
    pub const R_X86_64_GOTPC32_TLSDESC: u32 = 34;
    pub const R_X86_64_TLSDESC_CALL: u32 = 35;
    pub const R_X86_64_GOTPCRELX: u32 = 41;
    pub const R_X86_64_REX_GOTPCRELX: u32 = 42;
    pub const EM_AARCH64: u16 = 183;
    pub const R_AARCH64_ABS64: u32 = 257;
    pub const R_AARCH64_PREL64: u32 = 260;
    pub const R_AARCH64_PREL32: u32 = 261;
    pub const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;
    pub const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277;
    pub const R_AARCH64_LDST8_ABS_LO12_NC: u32 = 278;
    pub const R_AARCH64_JUMP26: u32 = 282;
    pub const R_AARCH64_CALL26: u32 = 283;
    pub const R_AARCH64_LDST16_ABS_LO12_NC: u32 = 284;
    pub const R_AARCH64_LDST32_ABS_LO12_NC: u32 = 285;
    pub const R_AARCH64_LDST64_ABS_LO12_NC: u32 = 286;
    pub const R_AARCH64_LDST128_ABS_LO12_NC: u32 = 299;
    pub const R_AARCH64_ADR_GOT_PAGE: u32 = 311;
    pub const R_AARCH64_LD64_GOT_LO12_NC: u32 = 312;
    pub const R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21: u32 = 541;
    pub const R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC: u32 = 542;
    pub const R_AARCH64_TLSDESC_ADR_PAGE21: u32 = 562;
    pub const R_AARCH64_TLSDESC_LD64_LO12: u32 = 563;
    pub const R_AARCH64_TLSDESC_ADD_LO12: u32 = 564;
    pub const R_AARCH64_TLSDESC_CALL: u32 = 569;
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

/// A reference in a part: where, the relocation's type in ELF, to what, and what's added.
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
