//! spec 035 FR51: macOS' object files, Mach-O: how [`super::make`] reads one, and how [`super::take`] writes one.
//!
//! A Mach-O file has few sections, each with all that it has of a sort, and says that a linker may cut them at each of its names. So what lies between two names is a
//! part. What's added to a reference is in the reference's own place, or, for an ARM processor's instructions, in a relocation before it. The parts have it
//! beside the place, as ELF's files do, and the numbers of ELF's relocations wherever ELF has the same one.

use super::elf::{
    R_AARCH64_ABS64, R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_GOT_PAGE, R_AARCH64_ADR_PREL_PG_HI21,
    R_AARCH64_CALL26, R_AARCH64_LD64_GOT_LO12_NC, R_AARCH64_PREL64, R_X86_64_64, R_X86_64_GOTPCREL,
    R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32, R_X86_64_REX_GOTPCRELX,
};
use super::make::{File, Object, Raw, Section, Symbol};
use super::take::{self, Relocation};
use super::*;
use crate::code::{FxMap, FxSet};
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::io::Write as _;

/// The processors' numbers, without the zeros in the middle of them.
pub const X86: u16 = 0x0107;
pub const ARM: u16 = 0x010c;

/// A reference to what the loader has for a thread's own variable: an ARM processor's two instructions, and the four bytes of the other's. (No relocations of ELF's:
/// numbers that none has.)
pub const VARIABLE_PAGE: u32 = (1 << 16) + 1;
pub const VARIABLE_IN_PAGE: u32 = (1 << 16) + 2;
pub const VARIABLE_PC32: u32 = (1 << 16) + 3;
/// A distance from its own place in 4 bytes, which two relocations say, as one in 8 bytes. (ELF's of the same meaning is an instruction's here, for one of the processors.)
pub const DISTANCE_IN_4: u32 = (1 << 16) + 4;
/// And the distance to an entry in the linker's table: in the unwinder's records, whose function deals with a panic.
pub const DISTANCE_TO_WHOSE: u32 = (1 << 16) + 5;

const MAGIC: u32 = 0xfeed_facf;
const OBJECT: u32 = 1;
const SUBSECTIONS_VIA_SYMBOLS: u32 = 0x2000;
const LC_SYMTAB: u32 = 2;
const LC_DYSYMTAB: u32 = 0xb;
const LC_SEGMENT_64: u32 = 0x19;
const LC_BUILD_VERSION: u32 = 0x32;

const S_ZEROFILL: u32 = 1;
const S_CSTRING_LITERALS: u32 = 2;
const S_4BYTE_LITERALS: u32 = 3;
const S_8BYTE_LITERALS: u32 = 4;
const S_MOD_INIT_FUNC_POINTERS: u32 = 9;
const S_COALESCED: u32 = 0xb;
const S_16BYTE_LITERALS: u32 = 0xe;
const S_THREAD_LOCAL_REGULAR: u32 = 0x11;
const S_THREAD_LOCAL_ZEROFILL: u32 = 0x12;
const S_THREAD_LOCAL_VARIABLES: u32 = 0x13;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x400;
const S_ATTR_DEBUG: u32 = 0x0200_0000;
const S_ATTR_LIVE_SUPPORT: u32 = 0x0800_0000;
const S_ATTR_NO_DEAD_STRIP: u32 = 0x1000_0000;
const S_ATTR_STRIP_STATIC_SYMS: u32 = 0x2000_0000;
const S_ATTR_NO_TOC: u32 = 0x4000_0000;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;

const N_STAB: u8 = 0xe0;
const N_PEXT: u8 = 0x10;
const N_TYPE: u8 = 0xe;
const N_EXT: u8 = 1;
const N_UNDF: u8 = 0;
const N_ABS: u8 = 2;
const N_SECT: u8 = 0xe;
const N_NO_DEAD_STRIP: u16 = 0x20;
const N_WEAK_REF: u16 = 0x40;
const N_WEAK_DEF: u16 = 0x80;
const N_SYMBOL_RESOLVER: u16 = 0x100;
const N_ALT_ENTRY: u16 = 0x200;

const ARM64_RELOC_UNSIGNED: u8 = 0;
const ARM64_RELOC_SUBTRACTOR: u8 = 1;
const ARM64_RELOC_BRANCH26: u8 = 2;
const ARM64_RELOC_PAGE21: u8 = 3;
const ARM64_RELOC_PAGEOFF12: u8 = 4;
const ARM64_RELOC_GOT_LOAD_PAGE21: u8 = 5;
const ARM64_RELOC_GOT_LOAD_PAGEOFF12: u8 = 6;
const ARM64_RELOC_POINTER_TO_GOT: u8 = 7;
const ARM64_RELOC_TLVP_LOAD_PAGE21: u8 = 8;
const ARM64_RELOC_TLVP_LOAD_PAGEOFF12: u8 = 9;
const ARM64_RELOC_ADDEND: u8 = 10;
const X86_64_RELOC_UNSIGNED: u8 = 0;
const X86_64_RELOC_SIGNED: u8 = 1;
const X86_64_RELOC_BRANCH: u8 = 2;
const X86_64_RELOC_GOT_LOAD: u8 = 3;
const X86_64_RELOC_GOT: u8 = 4;
const X86_64_RELOC_SUBTRACTOR: u8 = 5;
const X86_64_RELOC_SIGNED_1: u8 = 6;
const X86_64_RELOC_SIGNED_2: u8 = 7;
const X86_64_RELOC_SIGNED_4: u8 = 8;
const X86_64_RELOC_TLV: u8 = 9;

/// The sections of a program's parts, each with its segment and what it is. What a file holds no bytes of comes last.
const SECTIONS: [(Kind, &str, &str, u32); 13] = [
    (
        Kind::Text,
        "__TEXT",
        "__text",
        S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS,
    ),
    (Kind::RoData, "__TEXT", "__const", 0),
    (Kind::Except, "__TEXT", "__gcc_except_tab", 0),
    (Kind::RelRo, "__DATA", "__const", 0),
    (Kind::Data, "__DATA", "__data", 0),
    (Kind::Exports, "__DATA", EXPORTS, S_ATTR_NO_DEAD_STRIP),
    (
        Kind::Init,
        "__DATA",
        "__mod_init_func",
        S_MOD_INIT_FUNC_POINTERS,
    ),
    (
        Kind::Variables,
        "__DATA",
        "__thread_vars",
        S_THREAD_LOCAL_VARIABLES,
    ),
    (
        Kind::TData,
        "__DATA",
        "__thread_data",
        S_THREAD_LOCAL_REGULAR,
    ),
    (Kind::Functions, "__LD", "__compact_unwind", S_ATTR_DEBUG),
    (
        Kind::Unwinding,
        "__TEXT",
        "__eh_frame",
        S_COALESCED | S_ATTR_NO_TOC | S_ATTR_STRIP_STATIC_SYMS | S_ATTR_LIVE_SUPPORT,
    ),
    (
        Kind::TBss,
        "__DATA",
        "__thread_bss",
        S_THREAD_LOCAL_ZEROFILL,
    ),
    (Kind::Bss, "__DATA", "__bss", S_ZEROFILL),
];

/// The section of `lean_export`'s list, in `__DATA`. A linker gives where it begins and where it ends names with these before it.
const EXPORTS: &str = "slean_exports";
const BEGIN: &str = "section$start$__DATA$";
const END: &str = "section$end$__DATA$";

/// How many bytes a line of `__compact_unwind` has, and where in it is whose function deals with a panic.
const LINE: u64 = 32;
const WHOSE: u64 = 16;

/// The system whose object file `data` is; `None` for anything else.
pub(super) fn system(data: &[u8]) -> Option<System> {
    let file = File(data);
    let word = |at| file.word(at).ok();
    match (word(0)?, word(4)?, word(12)?) {
        (MAGIC, 0x0100_0007, OBJECT) => Some(System::MacX86),
        (MAGIC, 0x0100_000c, OBJECT) => Some(System::MacArm),
        _ => None,
    }
}

/// The begin or the end of `lean_export`'s list, where `name` is one's name.
pub(super) fn bound(name: &[u8]) -> Option<To> {
    let kind = Kind::Exports as u8;
    let of = |before: &str| name.strip_prefix(before.as_bytes()) == Some(EXPORTS.as_bytes());
    match (of(BEGIN), of(END)) {
        (true, _) => Some(To::Begin(kind)),
        (_, true) => Some(To::End(kind)),
        _ => None,
    }
}

/// A section's header.
struct Header<'a> {
    name: &'a [u8],
    segment: &'a [u8],
    /// Where it lies, by the file's own addresses, and how long it is.
    at: u64,
    size: u64,
    /// Where its bytes are in the file.
    from: u64,
    align: u64,
    /// Its relocations: where they are, and how many.
    refs: (u64, u64),
    flags: u32,
    /// Where its pieces begin, none for a section that no program has; whether that goes by the names in it; and the first one's number.
    cuts: Vec<u64>,
    by_names: bool,
    first: usize,
}

impl Header<'_> {
    /// Which piece the place `at` is in, and how far from its begin. (The section's end is its last piece's.)
    fn piece(&self, at: u64) -> Option<(usize, u64)> {
        let i = self.cuts.partition_point(|cut| *cut <= at).checked_sub(1)?;
        (at <= self.size).then(|| (self.first + i, at - self.cuts[i]))
    }

    /// Which kind of part it makes: none where no program has it as it runs.
    fn kind(&self) -> Result<Option<Kind>, String> {
        Ok(Some(match (self.segment, self.name) {
            (b"__DWARF" | b"__LLVM", _) => return Ok(None),
            (b"__TEXT", b"__text" | b"__StaticInit") => Kind::Text,
            (
                b"__TEXT",
                b"__const" | b"__cstring" | b"__literal4" | b"__literal8" | b"__literal16",
            ) => Kind::RoData,
            (b"__TEXT", b"__gcc_except_tab") => Kind::Except,
            (b"__TEXT", b"__eh_frame") => Kind::Unwinding,
            (b"__DATA", b"__const") => Kind::RelRo,
            // (an assembler's `.static_data` is one more of these)
            (b"__DATA", b"__data" | b"__static_data") => Kind::Data,
            (b"__DATA", b"__bss" | b"__common") => Kind::Bss,
            (b"__DATA", b"__thread_vars") => Kind::Variables,
            (b"__DATA", b"__thread_data") => Kind::TData,
            (b"__DATA", b"__thread_bss") => Kind::TBss,
            (b"__DATA", b"__mod_init_func") => Kind::Init,
            (b"__DATA", name) if name == EXPORTS.as_bytes() => Kind::Exports,
            (b"__LD", b"__compact_unwind") => Kind::Functions,
            _ => {
                let [segment, name] = [self.segment, self.name].map(String::from_utf8_lossy);
                return Err(format!("{segment},{name}: what does a program do with it?"));
            }
        }))
    }

    /// Where the pieces of its `bytes` begin that go by what's in it. `None`: they go by the names in it.
    fn by_content(&self, bytes: &[u8]) -> Option<Vec<u64>> {
        let each = |len: u64| Some((0..self.size).step_by(len as usize).collect());
        match self.flags & 0xff {
            _ if self.name == b"__compact_unwind" => each(LINE),
            _ if self.name == b"__eh_frame" => Some(vec![0]),
            S_4BYTE_LITERALS => each(4),
            S_8BYTE_LITERALS | S_MOD_INIT_FUNC_POINTERS => each(8),
            S_16BYTE_LITERALS => each(16),
            S_CSTRING_LITERALS => {
                let ends = (1..).zip(bytes).filter(|(_, b)| **b == 0).map(|(i, _)| i);
                let begins = std::iter::once(0).chain(ends);
                Some(begins.filter(|at| *at < self.size).collect())
            }
            _ => None,
        }
    }
}

/// Reads one object file of `of`'s.
pub(super) fn read<'a>(name: &str, data: &'a [u8], of: System) -> Result<Object<'a>, String> {
    let file = File(data);
    if system(data) != Some(of) {
        return Err("not an object file of this processor's".into());
    }
    let is_cut = file.word(24)? & SUBSECTIONS_VIA_SYMBOLS != 0;
    let (mut headers, mut table) = (Vec::new(), None);
    let mut at = 32;
    for _ in 0..file.word(16)? {
        match file.word(at)? {
            LC_SEGMENT_64 => {
                for i in 0..u64::from(file.word(at + 64)?) {
                    headers.push(header(&file, at + 72 + 80 * i)?);
                }
            }
            LC_SYMTAB => table = Some(at),
            _ => {}
        }
        at += u64::from(file.word(at + 4)?.max(8));
    }
    let table = table.map(|at| {
        let word = |i: u64| file.word(at + 4 * i).map(u64::from);
        Ok::<_, String>((word(2)?, word(3)?, word(4)?))
    });
    let (table, count, strings) = table.unwrap_or(Ok((0, 0, 0)))?;

    // The symbols as they are, and where the sections' pieces begin.
    let mut said = Vec::new();
    for at in (0..count).map(|i| table + 16 * i) {
        let [sort, section] = *file.part(at + 4, 2)? else {
            unreachable!("two")
        };
        let its_name = file.text(strings + u64::from(file.word(at)?))?;
        said.push((
            its_name,
            sort,
            section,
            file.half(at + 6)?,
            file.long(at + 8)?,
        ));
    }
    let mut kinds = Vec::with_capacity(headers.len());
    for h in &mut headers {
        let kind = h.kind()?;
        kinds.push(kind);
        let Some(kind) = kind else { continue };
        let bytes = match kind.is_empty() {
            true => &[][..],
            false => file.part(h.from, h.size)?,
        };
        let cuts = h.by_content(bytes);
        h.by_names = cuts.is_none();
        h.cuts = cuts.unwrap_or(vec![0]);
    }
    if is_cut {
        for (its_name, sort, section, more, at) in &said {
            // (an assembler's own label begins nothing, and neither does another way into a function)
            let begins = sort & N_STAB == 0
                && sort & N_TYPE == N_SECT
                && more & N_ALT_ENTRY == 0
                && !its_name.starts_with(b"ltmp");
            let of = usize::from(*section).checked_sub(1);
            let its = of.and_then(|s| headers.get_mut(s));
            if let Some(h) = its.filter(|h| begins && h.by_names) {
                h.cuts
                    .push(at.checked_sub(h.at).ok_or("a name before its section")?);
            }
        }
    }
    let mut pieces = 0;
    for h in &mut headers {
        h.cuts.sort_unstable();
        h.cuts.dedup();
        h.first = pieces;
        pieces += h.cuts.len();
    }

    // Behind the file's own symbols each piece has one, for what's referred to by its place alone.
    let own = said.len();
    let mut symbols = Vec::with_capacity(own + pieces);
    let mut shared = Vec::new();
    // (Rust's `#[used]`)
    let mut stays = FxSet::default();
    for (its_name, sort, section, more, at) in &said {
        let mut its = Symbol::none();
        its.local = sort & N_EXT == 0;
        its.name = Cow::Borrowed(match its_name.strip_prefix(b"_") {
            Some(name) => name,
            // (by what's left of it, as one of C's, it would be another. An assembler's file can have a function under both.)
            None if sort & (N_STAB | N_TYPE) == N_UNDF
                && !its.local
                && bound(its_name).is_none() =>
            {
                let its_name = String::from_utf8_lossy(its_name);
                return Err(format!("`{its_name}`: no name of C's"));
            }
            None => {
                its.local |= sort & N_TYPE != N_UNDF;
                its_name
            }
        });
        match sort & N_TYPE {
            _ if sort & N_STAB != 0 => its = Symbol::none(),
            N_UNDF if *at == 0 => its.weak = more & N_WEAK_REF != 0,
            // (a variable that several files may have, whose size stands there: a piece of its own, unless another file has it otherwise)
            N_UNDF => {
                its.section = Some(pieces + shared.len());
                (its.weak, its.shared) = (true, true);
                shared.push(Section {
                    kind: Kind::Bss,
                    align: 1 << (more >> 8 & 15),
                    lead: 0,
                    size: *at,
                    bytes: Cow::Borrowed(&[]),
                    merges: false,
                    stays: false,
                    refs: Vec::new(),
                });
            }
            N_ABS if its.local => {}
            N_SECT if more & N_SYMBOL_RESOLVER == 0 => {
                let of = usize::from(*section).checked_sub(1);
                let of = of.ok_or("a name in no section")?;
                let h = headers.get(of).ok_or("a section that isn't there")?;
                let far = at.checked_sub(h.at).ok_or("a name before its section")?;
                its.weak = more & N_WEAK_DEF != 0;
                its.shared = its.weak;
                if let Some((piece, at)) = h.piece(far) {
                    (its.section, its.at) = (Some(piece), at);
                    if more & N_NO_DEAD_STRIP != 0 {
                        stays.insert(piece);
                    }
                    let is_label = its_name.starts_with(b"ltmp");
                    its.function = kinds[of] == Some(Kind::Text) && !is_label;
                    let next = h.cuts.get(piece + 1 - h.first).copied();
                    its.size = next.unwrap_or(h.size) - far;
                }
            }
            _ => {
                let its_name = String::from_utf8_lossy(its_name);
                return Err(format!("`{its_name}`: a name of the sort {sort:#x}"));
            }
        }
        symbols.push(its);
    }
    symbols.extend((0..pieces).map(|piece| Symbol {
        // (one without a name stands for nothing)
        name: Cow::Borrowed(b"its own"),
        section: Some(piece),
        ..Symbol::none()
    }));

    let tables = headers.iter().zip(&kinds);
    let tables = tables.filter(|(_, kind)| **kind == Some(Kind::Except));
    let tables: Vec<_> = tables
        .map(|(h, _)| own + h.first..own + h.first + h.cuts.len())
        .collect();
    let mut sections = Vec::with_capacity(pieces);
    let (mut unwinding, mut beside) = (Vec::new(), Vec::new());
    for (h, kind) in headers.iter().zip(kinds) {
        let Some(kind) = kind else { continue };
        let mut bytes = Cow::Borrowed(match kind.is_empty() {
            true => &[][..],
            false => file.part(h.from, h.size)?,
        });
        let places = Places {
            headers: &headers,
            symbols: &symbols,
            own,
        };
        let mut refs = places.references(&file, h, of, &mut bytes)?;
        if kind == Kind::Unwinding {
            places.of_records(h, of, &mut refs, &mut bytes)?;
        }
        for r in &mut refs {
            let is_whose = match kind {
                Kind::Functions => u64::from(r.at) % LINE == WHOSE,
                Kind::Unwinding => r.how == DISTANCE_TO_WHOSE,
                _ => true,
            };
            if !is_whose {
                places.its_own(r);
                // (A linker knows each by the thing that begins there. Where a file may not be cut all of them are one.)
                if r.plus != 0 && tables.iter().any(|its| its.contains(&r.symbol)) {
                    return Err("a function's table within another thing".into());
                }
            }
        }
        if kind == Kind::Unwinding {
            unwinding.push(Section {
                kind,
                align: 8,
                lead: 0,
                size: h.size,
                bytes,
                merges: false,
                stays: false,
                refs,
            });
            sections.push(None);
            continue;
        }
        let mut refs = refs.into_iter().peekable();
        let merges = kind == Kind::RoData && !h.by_names;
        // How a place that's `at` after the section's begin lies towards what the section asks for.
        let lies = |at: u64| match kind {
            // (of a list nothing may be between two entries, and the loader reads numbers of 8 bytes there, whatever the section says)
            Kind::Functions | Kind::Exports | Kind::Init | Kind::Variables => (8, 0),
            // (any place will do for a function, and for bytes that are the same wherever they are: no more than it has)
            _ if kind == Kind::Text || merges => match at.trailing_zeros() {
                64 => (h.align, 0),
                n => (h.align.min(1 << n), 0),
            },
            // (something in it without a name may have to lie as it does)
            _ => (h.align, at % h.align),
        };
        for (i, begin) in h.cuts.iter().enumerate() {
            let end = h.cuts.get(i + 1).copied().unwrap_or(h.size);
            let mut its = Vec::new();
            while let Some(mut r) = refs.next_if(|r| u64::from(r.at) < end) {
                // fits: what it's less than does
                r.at -= *begin as u32;
                its.push(r);
            }
            if kind == Kind::Functions {
                let to = its
                    .first()
                    .filter(|r| r.at == 0)
                    .map(|r| &symbols[r.symbol]);
                let function = to.and_then(|s| s.section);
                let function = function.ok_or("a line of the unwinder's without a function")?;
                beside.push((function, h.first + i));
            }
            let (from, to) = (*begin as usize, end as usize);
            let (align, lead) = lies(*begin);
            sections.push(Some(Section {
                kind,
                align,
                lead,
                size: end - begin,
                bytes: match &bytes {
                    _ if kind.is_empty() => Cow::Borrowed(&[]),
                    Cow::Borrowed(all) => Cow::Borrowed(&all[from..to]),
                    Cow::Owned(all) => Cow::Owned(all[from..to].to_vec()),
                },
                merges,
                stays: stays.contains(&(h.first + i)),
                refs: its,
            }));
        }
    }
    sections.extend(shared.into_iter().map(Some));
    Ok(Object {
        name: name.to_string(),
        sections,
        symbols,
        groups: Vec::new(),
        unwinding,
        beside,
    })
}

fn header<'a>(file: &File<'a>, at: u64) -> Result<Header<'a>, String> {
    let short = |at: u64| {
        let its = file.part(at, 16)?;
        let len = its.iter().position(|b| *b == 0);
        Ok::<_, String>(&its[..len.unwrap_or(16)])
    };
    let align = file.word(at + 52)?;
    Ok(Header {
        name: short(at)?,
        segment: short(at + 16)?,
        at: file.long(at + 32)?,
        size: file.long(at + 40)?,
        from: file.word(at + 48)?.into(),
        align: 1u64.checked_shl(align).ok_or("a section's alignment")?,
        refs: (file.word(at + 56)?.into(), file.word(at + 60)?.into()),
        flags: file.word(at + 64)?,
        cuts: Vec::new(),
        by_names: false,
        first: 0,
    })
}

/// Where everything is in a file.
struct Places<'a> {
    headers: &'a [Header<'a>],
    symbols: &'a [Symbol<'a>],
    /// How many of the symbols are the file's: behind them each piece has one.
    own: usize,
}

impl Places<'_> {
    /// The symbol of the piece that has the file's address `at`, which is in the section `of`, and how far from its begin that is.
    fn piece(&self, of: &Header<'_>, at: u64) -> Result<(usize, i64), String> {
        let its = at.checked_sub(of.at).and_then(|at| of.piece(at));
        let (piece, at) = its.ok_or("a reference to no section")?;
        Ok((self.own + piece, at as i64))
    }

    /// The references of the section `h`, by their places in it, without what's added to each in its `bytes`.
    fn references(
        &self,
        file: &File<'_>,
        h: &Header<'_>,
        of: System,
        bytes: &mut Cow<'_, [u8]>,
    ) -> Result<Vec<Raw>, String> {
        let mut refs = Vec::with_capacity(h.refs.1 as usize);
        // (what one says of the next: what's added, and what's taken away)
        let (mut added, mut less) = (0, None);
        for at in (0..h.refs.1).map(|i| h.refs.0 + 8 * i) {
            let (at, how) = (file.word(at)?, file.word(at + 4)?);
            let number = how & 0xff_ffff;
            let (by_distance, len) = (how >> 24 & 1 != 0, 1 << (how >> 25 & 3));
            let (by_name, sort) = (how >> 27 & 1 != 0, (how >> 28) as u8);
            let is_arm = of == System::MacArm;
            if is_arm && sort == ARM64_RELOC_ADDEND {
                added = i64::from((number << 8) as i32 >> 8);
                continue;
            }
            let takes = if is_arm {
                ARM64_RELOC_SUBTRACTOR
            } else {
                X86_64_RELOC_SUBTRACTOR
            };
            if sort == takes {
                less = Some(number as usize).filter(|_| by_name);
                less.ok_or("a distance from no name")?;
                continue;
            }
            // (an ARM processor's instructions have nothing there)
            let is_instruction =
                is_arm && !matches!(sort, ARM64_RELOC_UNSIGNED | ARM64_RELOC_POINTER_TO_GOT);
            let there = match is_instruction {
                true => std::mem::take(&mut added),
                false => taken(bytes, at as usize, len)?,
            };
            let less_of = less.take();
            // Where it leads: to a name, or to a place in the file. `end`: from where it counts, behind its own place.
            let to = |end: i64| match by_name {
                true => Ok((number as usize, there - end)),
                false if is_instruction => {
                    Err("a reference by a place that has to be by a name".to_string())
                }
                false => {
                    let of = (number as usize).checked_sub(1);
                    let of = of.and_then(|s| self.headers.get(s));
                    let place = match by_distance {
                        true => (h.at + u64::from(at)).wrapping_add_signed(end),
                        false => 0,
                    };
                    let place = place.wrapping_add_signed(there);
                    let (symbol, at) = self.piece(of.ok_or("a reference to no section")?, place)?;
                    Ok::<_, String>((symbol, at - end))
                }
            };
            let (how, (symbol, plus)) = match (sort, is_arm) {
                // (both have the same number, and the names on both sides of it)
                (ARM64_RELOC_UNSIGNED, _) if len >= 4 && !by_distance => match less_of {
                    None if len == 4 => return Err("an address in 4 bytes".into()),
                    None if is_arm => (R_AARCH64_ABS64, to(0)?),
                    None => (R_X86_64_64, to(0)?),
                    Some(less) => {
                        let less = self.symbols.get(less).ok_or("a name that isn't there")?;
                        let from = less.section.map(|s| (s, less.at));
                        let (piece, here) = h.piece(at.into()).ok_or("a place in no section")?;
                        let from = from.filter(|(s, _)| *s == piece);
                        let (_, from) = from.ok_or("a distance between two others")?;
                        let (symbol, plus) = to(0)?;
                        let plus = plus + here as i64 - from as i64;
                        (distance(of, len), (symbol, plus))
                    }
                },
                (ARM64_RELOC_BRANCH26, true) => (R_AARCH64_CALL26, to(0)?),
                (ARM64_RELOC_PAGE21, true) => (R_AARCH64_ADR_PREL_PG_HI21, to(0)?),
                // (of an addition or of a load: a linker sees it at the instruction)
                (ARM64_RELOC_PAGEOFF12, true) => (R_AARCH64_ADD_ABS_LO12_NC, to(0)?),
                (ARM64_RELOC_GOT_LOAD_PAGE21, true) => (R_AARCH64_ADR_GOT_PAGE, to(0)?),
                (ARM64_RELOC_GOT_LOAD_PAGEOFF12, true) => (R_AARCH64_LD64_GOT_LO12_NC, to(0)?),
                // (it's to the linker's entry for the name, whatever is there. Compilers leave how far the name lies into its own section, where the file has it, less how far this place
                // does; Rust's standard library has it so.)
                (ARM64_RELOC_POINTER_TO_GOT, true) if by_distance && by_name => {
                    (DISTANCE_TO_WHOSE, (number as usize, 0))
                }
                (X86_64_RELOC_GOT, false) if h.name == b"__eh_frame" => (DISTANCE_TO_WHOSE, to(4)?),
                (ARM64_RELOC_TLVP_LOAD_PAGE21, true) => (VARIABLE_PAGE, to(0)?),
                (ARM64_RELOC_TLVP_LOAD_PAGEOFF12, true) => (VARIABLE_IN_PAGE, to(0)?),
                (X86_64_RELOC_SIGNED, false) => (R_X86_64_PC32, to(4)?),
                // (from the end of the instruction, which has more behind the place. By a name that's in what's added.)
                (X86_64_RELOC_SIGNED_1 | X86_64_RELOC_SIGNED_2 | X86_64_RELOC_SIGNED_4, false) => {
                    let more = match sort {
                        X86_64_RELOC_SIGNED_1 => 1,
                        X86_64_RELOC_SIGNED_2 => 2,
                        _ => 4,
                    };
                    (R_X86_64_PC32, to(if by_name { 4 } else { 4 + more })?)
                }
                (X86_64_RELOC_BRANCH, false) => (R_X86_64_PLT32, to(4)?),
                (X86_64_RELOC_GOT_LOAD, false) => (R_X86_64_REX_GOTPCRELX, to(4)?),
                (X86_64_RELOC_GOT, false) => (R_X86_64_GOTPCREL, to(4)?),
                (X86_64_RELOC_TLV, false) => (VARIABLE_PC32, to(4)?),
                _ => return Err(format!("a relocation of the sort {sort} with {len} bytes")),
            };
            let is_a_distance = matches!(sort_of(how, of), Ok(Sort::Two(_)));
            if added != 0 || less_of.is_some() && !is_a_distance {
                return Err("a relocation that says something of another one".into());
            }
            // (nobody knows what's behind it)
            if is_by_name(how).is_some_and(|end| plus != -end) {
                return Err("a reference to more than what a linker makes for a name".into());
            }
            refs.push(Raw {
                at,
                how,
                symbol,
                plus,
            });
        }
        refs.sort_by_key(|r| r.at);
        Ok(refs)
    }

    /// Adds to `refs`, those of the unwinder's records in the section `h`, the ones that an assembler has written there as a distance alone: to a function, and to what it
    /// does with a panic.
    fn of_records(
        &self,
        h: &Header<'_>,
        of: System,
        refs: &mut Vec<Raw>,
        bytes: &mut Cow<'_, [u8]>,
    ) -> Result<(), String> {
        /// How the records of these systems say where something is, by the distance: in 8 bytes, or in 4, as slean's own object files.
        const BY_DISTANCE: [(u8, usize); 2] = [(0x10, 8), (0x1b, 4)];
        /// And whose function deals with a panic: in 4 bytes, by the linker's table.
        const BY_THE_TABLE: u8 = 0x9b;
        let known: FxSet<u32> = refs.iter().map(|r| r.at).collect();
        // (how long a function's place is in the records that go by one, and that of what it does with a panic, if they have it)
        let mut commons: FxMap<usize, (usize, usize)> = FxMap::default();
        let (mut at, mut places) = (0, Vec::new());
        let word = |at: usize| {
            let its = bytes.get(at..at + 4)?;
            Some(u32::from_le_bytes(its.try_into().expect("four")) as usize)
        };
        let cut = "a cut record of the unwinder's";
        while let Some(len) = word(at).filter(|len| *len != 0) {
            let (id, end) = (word(at + 4).ok_or(cut)?, at + 4 + len);
            let its = bytes.get(at + 8..end).ok_or(cut)?;
            if id == 0 {
                // (a version, then what the functions' records have: `z`, and a letter for each)
                let says = its.get(1..).ok_or(cut)?;
                let says = says.split(|b| *b == 0).next().unwrap_or_default();
                if !matches!(says, b"zR" | b"zPLR" | b"zLR" | b"zPR") {
                    let says = String::from_utf8_lossy(says);
                    return Err(format!("a record of the unwinder's of the sort `{says}`"));
                }
                // (how far a step in the code goes, and one on the stack; the register; how much is said of the letters: each ends with a byte below 0x80)
                let rest = its.get(1 + says.len() + 1..).ok_or(cut)?;
                let mut rest = rest.iter().copied();
                for _ in 0..4 {
                    rest.find(|b| *b < 0x80).ok_or(cut)?;
                }
                let (mut of_function, mut of_table) = (0, 0);
                for letter in &says[1..] {
                    let how = rest.next().ok_or(cut)?;
                    let known = BY_DISTANCE.iter().find(|(by, _)| *by == how);
                    match (letter, known) {
                        (b'P', _) if how == BY_THE_TABLE => drop(rest.nth(3).ok_or(cut)?),
                        (b'R', Some((_, len))) => of_function = *len,
                        (b'L', Some((_, len))) => of_table = *len,
                        _ => return Err(format!("a record of the unwinder's by {how:#x}")),
                    }
                }
                commons.insert(at, (of_function, of_table));
            } else {
                let common = (at + 4).checked_sub(id).and_then(|c| commons.get(&c));
                let common = common.ok_or("a record of the unwinder's without a common one")?;
                let (of_function, of_table) = *common;
                places.push((at + 8, of_function));
                // (behind the function's begin and its length, how much more there is: that alone, or nothing)
                let more = its.get(2 * of_function).copied().ok_or(cut)?;
                if of_table != 0 && usize::from(more) == of_table {
                    places.push((at + 8 + 2 * of_function + 1, of_table));
                }
            }
            at = end;
        }
        for (place, len) in places {
            // fits: a section of a file below 4 GB, as its other references are
            let at = place as u32;
            if known.contains(&at) {
                continue;
            }
            let far = taken(bytes, place, len)?;
            if far == 0 {
                continue;
            }
            let to = (h.at + place as u64).wrapping_add_signed(far);
            let is_its =
                |of: &&Header<'_>| !of.cuts.is_empty() && (of.at..of.at + of.size).contains(&to);
            let section = self.headers.iter().find(is_its);
            let (symbol, plus) = self.piece(section.ok_or("a reference to no section")?, to)?;
            refs.push(Raw {
                at,
                how: distance(of, len),
                symbol,
                plus,
            });
        }
        refs.sort_by_key(|r| r.at);
        Ok(())
    }

    /// Has `r`, where the unwinder's finds a function or what this does with a panic, be to its own file's, though it may say it by a name that another file has, too.
    fn its_own(&self, r: &mut Raw) {
        let its = self.symbols.get(r.symbol);
        if let Some((piece, at)) = its.and_then(|s| Some((s.section?, s.at))) {
            (r.symbol, r.plus) = (self.own + piece, r.plus + at as i64);
        }
    }
}

/// The number in the `len` bytes at `at`, which are 0 from then on.
fn taken(bytes: &mut Cow<'_, [u8]>, at: usize, len: usize) -> Result<i64, String> {
    let its = at.checked_add(len).and_then(|end| bytes.get(at..end));
    let its = its.ok_or("a relocation beyond its section")?;
    let sign = if its[len - 1] & 0x80 != 0 { -1 } else { 0 };
    let number = (its.iter().rev()).fold(sign, |n: i64, b| n << 8 | i64::from(*b));
    if number != 0 {
        bytes.to_mut()[at..at + len].fill(0);
    }
    Ok(number)
}

/// Whether a linker makes something for the name alone that a reference of the sort `how` is to: an entry in its table, or what the loader has for a thread's own variable.
/// Then how far behind its place the reference counts from. (An Intel processor's instructions that read the table count from where they end, and the unwinder's tables from the
/// place itself: [`make`](super::make) gives both a part for the entry.)
pub(super) fn is_by_name(how: u32) -> Option<i64> {
    match how {
        R_AARCH64_ADR_GOT_PAGE | R_AARCH64_LD64_GOT_LO12_NC => Some(0),
        VARIABLE_PAGE | VARIABLE_IN_PAGE | DISTANCE_TO_WHOSE => Some(0),
        VARIABLE_PC32 => Some(4),
        _ => None,
    }
}

/// A distance from its own place in `len` bytes, 4 or 8.
fn distance(of: System, len: usize) -> u32 {
    match of {
        _ if len == 4 => DISTANCE_IN_4,
        System::MacArm => R_AARCH64_PREL64,
        _ => R_X86_64_PC64,
    }
}

/// How a reference goes into an object file.
enum Sort {
    /// By one relocation of this sort and of so many bytes (their logarithm), which may count from its own place.
    One(u8, u32, bool),
    /// By the distance between two names, in so many bytes (their logarithm).
    Two(u32),
}

fn sort_of(how: u32, of: System) -> std::io::Result<Sort> {
    Ok(match (how, of) {
        (R_AARCH64_ABS64, System::MacArm) => Sort::One(ARM64_RELOC_UNSIGNED, 3, false),
        (R_AARCH64_CALL26, _) => Sort::One(ARM64_RELOC_BRANCH26, 2, true),
        (R_AARCH64_ADR_PREL_PG_HI21, _) => Sort::One(ARM64_RELOC_PAGE21, 2, true),
        (R_AARCH64_ADD_ABS_LO12_NC, _) => Sort::One(ARM64_RELOC_PAGEOFF12, 2, false),
        (R_AARCH64_ADR_GOT_PAGE, _) => Sort::One(ARM64_RELOC_GOT_LOAD_PAGE21, 2, true),
        (R_AARCH64_LD64_GOT_LO12_NC, _) => Sort::One(ARM64_RELOC_GOT_LOAD_PAGEOFF12, 2, false),
        (DISTANCE_TO_WHOSE, System::MacArm) => Sort::One(ARM64_RELOC_POINTER_TO_GOT, 2, true),
        (DISTANCE_TO_WHOSE, _) => Sort::One(X86_64_RELOC_GOT, 2, true),
        (VARIABLE_PAGE, _) => Sort::One(ARM64_RELOC_TLVP_LOAD_PAGE21, 2, true),
        (VARIABLE_IN_PAGE, _) => Sort::One(ARM64_RELOC_TLVP_LOAD_PAGEOFF12, 2, false),
        (R_X86_64_64, _) => Sort::One(X86_64_RELOC_UNSIGNED, 3, false),
        (R_X86_64_PC32, _) => Sort::One(X86_64_RELOC_SIGNED, 2, true),
        (R_X86_64_PLT32, _) => Sort::One(X86_64_RELOC_BRANCH, 2, true),
        (R_X86_64_REX_GOTPCRELX, _) => Sort::One(X86_64_RELOC_GOT_LOAD, 2, true),
        (R_X86_64_GOTPCREL, _) => Sort::One(X86_64_RELOC_GOT, 2, true),
        (VARIABLE_PC32, _) => Sort::One(X86_64_RELOC_TLV, 2, true),
        (R_AARCH64_PREL64 | R_X86_64_PC64, _) => Sort::Two(3),
        (DISTANCE_IN_4, _) => Sort::Two(2),
        _ => {
            let what = format!("a relocation of the sort {how}");
            return Err(std::io::Error::other(what));
        }
    })
}

/// Writes into `bytes`, where the reference `r` is, what a linker adds there. (Of an ARM processor's instruction a relocation says it.)
pub(super) fn add(of: System, r: &Relocation, bytes: &mut [u8]) -> Result<(), String> {
    // (from where the part begins, as [`Sort::Two`] counts. An address can have any number beside it: C++ marks a type's name on ARM by the highest bit.)
    let from_its_begin = || r.plus - (r.at - r.from) as i64;
    match r.how {
        R_AARCH64_ABS64 | R_X86_64_64 => bytes[..8].copy_from_slice(&r.plus.to_le_bytes()),
        R_AARCH64_PREL64 | R_X86_64_PC64 => {
            bytes[..8].copy_from_slice(&from_its_begin().to_le_bytes());
        }
        DISTANCE_IN_4 => in_four(from_its_begin(), bytes)?,
        // (from the section's begin)
        DISTANCE_TO_WHOSE if of == System::MacArm => in_four(r.plus - r.at as i64, bytes)?,
        // (from the end of the four bytes)
        R_X86_64_PC32
        | R_X86_64_PLT32
        | R_X86_64_GOTPCREL
        | R_X86_64_REX_GOTPCRELX
        | VARIABLE_PC32
        | DISTANCE_TO_WHOSE => in_four(r.plus + 4, bytes)?,
        _ => {}
    }
    Ok(())
}

fn in_four(number: i64, bytes: &mut [u8]) -> Result<(), String> {
    let number = i32::try_from(number).map_err(|_| "a program of 2 GB")?;
    bytes[..4].copy_from_slice(&number.to_le_bytes());
    Ok(())
}

/// A file's symbols and their names, as they're written.
struct Symbols {
    all: Vec<u8>,
    names: Vec<u8>,
    count: u32,
}

impl Symbols {
    /// One more, `name` as the file has it: its sort, its section, what else is said of it, and where it is.
    fn put(&mut self, name: &[&[u8]], sort: u8, section: u8, more: u16, at: u64) -> u32 {
        // fits: names of a program's functions below 4 GB
        self.all.extend((self.names.len() as u32).to_le_bytes());
        name.iter().for_each(|part| self.names.extend(*part));
        self.names.push(0);
        self.all.extend([sort, section]);
        self.all.extend(more.to_le_bytes());
        self.all.extend(at.to_le_bytes());
        self.count += 1;
        self.count - 1
    }
}

impl take::Object<'_> {
    /// The object file.
    ///
    /// Apple's linker reads some of it otherwise than by the relocations, and has compilers' files in mind. So this does what they do: it says that a linker may cut it at each name, and a part that
    /// has any has one where it begins; each place that's referred to has a label of its own there, which begins with `l` (the linker takes those out); a distance counts from a label in
    /// the same thing; the unwinder's lines say a function's place by the section, and whose function deals with a panic by a name that other files could see. (Of a file that it may not cut each
    /// section is one thing to the linker. Then it knows of a function's table only that it's in that one, and takes the first function's: what another one catches isn't caught.)
    pub(super) fn write_macho(&self, file: std::fs::File) -> std::io::Result<()> {
        let other = |what: &str| std::io::Error::other(what.to_string());
        let of = self.index.system;
        let (mut records, of_records) = self.unwinding();
        let mut lines = Vec::new();
        self.bytes(Kind::Functions, &mut lines)?;
        for r in &of_records {
            add(of, r, &mut records[r.at as usize..]).map_err(|e| other(&e))?;
        }
        let refs = SECTIONS.map(|(kind, ..)| -> Vec<&Relocation> {
            match kind {
                Kind::Unwinding => of_records.iter().collect(),
                _ => {
                    let its = self.read.iter().map(|t| &t.sections[kind as usize].2);
                    its.flatten().collect()
                }
            }
        });
        let is_whose = |kind: Kind, r: &Relocation| match kind {
            Kind::Functions => r.at % LINE == WHOSE,
            Kind::Unwinding => r.how == DISTANCE_TO_WHOSE,
            _ => false,
        };
        // What has to have a symbol: what's referred to, and the begin of a part from which a distance counts.
        let (mut places, mut whose) = (BTreeSet::new(), BTreeSet::new());
        let mut lists_bounds = [false; 2];
        for ((kind, ..), refs) in SECTIONS.iter().zip(&refs) {
            for r in refs {
                match r.to {
                    take::Symbol::At(kind_, at) if is_whose(*kind, r) => {
                        whose.insert((kind_ as usize, at));
                    }
                    take::Symbol::At(kind, at) => drop(places.insert((kind as usize, at))),
                    take::Symbol::Section(_) => lists_bounds[0] = true,
                    take::Symbol::End(_) => lists_bounds[1] = true,
                    take::Symbol::Name(_) => {}
                }
                if let Sort::Two(_) = sort_of(r.how, of)? {
                    places.insert((*kind as usize, r.from));
                }
            }
        }
        let size = |kind: Kind| match kind {
            Kind::Unwinding => records.len() as u64,
            _ => self.sizes[kind as usize],
        };
        let named = |kind: Kind| places.range((kind as usize, 0)..=(kind as usize, u64::MAX));
        let there = |kind: Kind| size(kind) > 0 || named(kind).next().is_some();
        let sections: Vec<_> = (SECTIONS.iter().zip(&refs))
            .filter(|((kind, ..), _)| there(*kind))
            .collect();

        // Where each section lies, by the file's own addresses, and its number.
        let (mut at, mut lies) = (0u64, [(0u64, 0u8); KINDS.len()]);
        let mut held = 0;
        let mut aligns = Vec::new();
        for (number, ((kind, ..), _)) in (1..).zip(&sections) {
            let of = self.index.parts.iter().filter(|p| p.kind == *kind);
            let align = of.map(|p| p.align).max().unwrap_or(8);
            at = at.next_multiple_of(align);
            lies[*kind as usize] = (at, number);
            at += size(*kind);
            if !kind.is_empty() {
                held = at;
            }
            aligns.push(align.trailing_zeros());
        }
        let all = at;

        // The symbols: what's for this file alone, what the program asked for, and what's not here.
        let mut symbols = Symbols {
            all: Vec::new(),
            names: vec![0],
            count: 0,
        };
        let given = self.given.iter().map(|(part, named)| {
            let kind = self.index.parts[*part as usize].kind as usize;
            let at = self.places[*part as usize] + u64::from(named.at);
            ((kind, at), named.name)
        });
        let mut given: Vec<(_, Cow<'_, [u8]>)> =
            (given.map(|(place, name)| (place, Cow::Borrowed(name)))).collect();
        let mut is_given: FxSet<(usize, u64)> = given.iter().map(|(place, _)| *place).collect();
        for (i, place) in whose.into_iter().enumerate() {
            if is_given.insert(place) {
                given.push((place, format!("slean.personality.{i}").into_bytes().into()));
            }
        }
        // A name begins a thing of its own, but for one that's within a part: a file that may not be cut has several functions in one. Such a part has a name where it begins, too: else a linker would
        // take it for more of the thing before it.
        let parts = self.index.parts.iter().zip(self.places);
        let parts = parts.map(|(p, at)| (p.kind as usize, *at));
        let begins: FxSet<(usize, u64)> = parts.clone().collect();
        let functions = self.read.iter().flat_map(|t| &t.functions);
        let names = functions.map(|(at, ..)| (Kind::Text as usize, *at));
        let names = names.chain(is_given.iter().chain(&places).copied());
        let within = names.filter(|place| place.1 != 0 && !begins.contains(place));
        let within: FxSet<(usize, u64)> = within.collect();
        for place in &within {
            places.extend(parts.clone().filter(|begin| begin < place).max());
        }
        let more = |place: &(usize, u64)| match within.contains(place) {
            true => N_ALT_ENTRY,
            false => 0,
        };
        // (one for each place)
        let mut by_place: FxMap<(usize, u64), u32> = FxMap::default();
        for (at, _, name) in self.read.iter().flat_map(|t| &t.functions) {
            let place = (Kind::Text as usize, *at);
            if !is_given.contains(&place) && !by_place.contains_key(&place) {
                let (text, number) = lies[place.0];
                let its = symbols.put(&[b"_", name], N_SECT, number, more(&place), text + at);
                by_place.insert(place, its);
            }
        }
        for (i, place) in places.iter().enumerate() {
            if !is_given.contains(place) && !by_place.contains_key(place) {
                let ((from, number), name) = (lies[place.0], format!("l_{i}"));
                let at = from + place.1;
                let its = symbols.put(&[name.as_bytes()], N_SECT, number, more(place), at);
                by_place.insert(*place, its);
            }
        }
        let local = symbols.count;
        for (place, name) in given {
            const TO_OTHERS: u8 = N_SECT | N_EXT | N_PEXT;
            let (from, number) = lies[place.0];
            let at = from + place.1;
            let its = symbols.put(&[b"_", &name], TO_OTHERS, number, more(&place), at);
            by_place.insert(place, its);
        }
        let defined = symbols.count - local;
        let mut others: FxMap<u32, u32> = FxMap::default();
        for n in &self.names {
            let (name, weak) = self.index.names[*n as usize];
            let more = if weak { N_WEAK_REF } else { 0 };
            others.insert(*n, symbols.put(&[b"_", name], N_EXT, 0, more, 0));
        }
        let mut bounds = [0; 2];
        for (i, before) in [BEGIN, END].iter().enumerate() {
            if lists_bounds[i] {
                let name = [before.as_bytes(), EXPORTS.as_bytes()];
                bounds[i] = symbols.put(&name, N_EXT, 0, 0, 0);
            }
        }

        // The relocations, the last place's first, as compilers have them.
        let mut relocations: Vec<Vec<u8>> = Vec::new();
        for ((kind, ..), refs) in &sections {
            let mut out = Vec::with_capacity(8 * refs.len());
            for r in refs.iter().rev() {
                // (a place in the unwinder's lines: the file's own address, and the number of its section)
                if let take::Symbol::At(to, at) = r.to
                    && *kind == Kind::Functions
                    && !is_whose(*kind, r)
                {
                    let (from, number) = lies[to as usize];
                    let its = (from + at).wrapping_add_signed(r.plus);
                    lines[r.at as usize..][..8].copy_from_slice(&its.to_le_bytes());
                    // fits: a section of the unwinder's, whose lines are fewer than 2^27
                    out.extend((r.at as u32).to_le_bytes());
                    out.extend((u32::from(number) | 3 << 25).to_le_bytes());
                    continue;
                }
                let symbol = match r.to {
                    take::Symbol::At(kind, at) => by_place[&(kind as usize, at)],
                    take::Symbol::Name(n) => others[&n],
                    take::Symbol::Section(Kind::Exports) => bounds[0],
                    take::Symbol::End(Kind::Exports) => bounds[1],
                    _ => return Err(other("the begin of a section that has no name")),
                };
                let at = u32::try_from(r.at).map_err(|_| other("a section of 4 GB"))?;
                let mut put =
                    |symbol: u32, sort: u8, len: u32, by_distance: bool, by_name: bool| {
                        let how = symbol
                            | u32::from(by_distance) << 24
                            | len << 25
                            | u32::from(by_name) << 27
                            | u32::from(sort) << 28;
                        out.extend(at.to_le_bytes());
                        out.extend(how.to_le_bytes());
                    };
                match sort_of(r.how, of)? {
                    Sort::One(sort, len, by_distance) => {
                        let is_instruction =
                            of == System::MacArm && len == 2 && sort != ARM64_RELOC_POINTER_TO_GOT;
                        if is_instruction && r.plus != 0 {
                            let takes = [
                                ARM64_RELOC_BRANCH26,
                                ARM64_RELOC_PAGE21,
                                ARM64_RELOC_PAGEOFF12,
                            ];
                            let fits = (-(1 << 23)..1 << 23).contains(&r.plus);
                            if !fits || !takes.contains(&sort) {
                                return Err(other(
                                    "a reference with more than an instruction takes",
                                ));
                            }
                            // fits: 24 bits, as asked
                            let plus = r.plus as u32 & 0xff_ffff;
                            put(plus, ARM64_RELOC_ADDEND, 2, false, false);
                        }
                        put(symbol, sort, len, by_distance, true);
                    }
                    Sort::Two(len) => {
                        let less = match of {
                            System::MacArm => ARM64_RELOC_SUBTRACTOR,
                            _ => X86_64_RELOC_SUBTRACTOR,
                        };
                        put(by_place[&(*kind as usize, r.from)], less, len, false, true);
                        put(symbol, ARM64_RELOC_UNSIGNED, len, false, true);
                    }
                }
            }
            relocations.push(out);
        }

        // The file: what's in it, the sections' bytes, their relocations, the symbols and their names.
        let small = |n: u64| u32::try_from(n).map_err(|_| other("an object file of 4 GB"));
        let commands = [72 + 80 * sections.len() as u64, 24, 24, 80];
        let begin = (32 + commands.iter().sum::<u64>()).next_multiple_of(16);
        let (processor, sort) = match of {
            System::MacArm => (0x0100_000c, 0),
            _ => (0x0100_0007, 3),
        };
        let (count, long) = (commands.len() as u32, small(commands.iter().sum())?);
        let flags = SUBSECTIONS_VIA_SYMBOLS;
        let head = [MAGIC, processor, sort, OBJECT, count, long, flags, 0];
        let segment = [LC_SEGMENT_64, small(commands[0])?, 0, 0, 0, 0];
        let words = |of: &[u32]| -> Vec<u8> { of.iter().flat_map(|n| n.to_le_bytes()).collect() };
        let mut first = words(&[&head[..], &segment].concat());
        for n in [0, all, begin, held] {
            first.extend(n.to_le_bytes());
        }
        first.extend(words(&[7, 7, sections.len() as u32, 0]));
        let mut at = (begin + held).next_multiple_of(8);
        for ((((kind, segment, name, flags), _), its), align) in
            sections.iter().zip(&relocations).zip(aligns)
        {
            for text in [name, segment] {
                let mut its = [0; 16];
                its[..text.len()].copy_from_slice(text.as_bytes());
                first.extend(its);
            }
            let from = lies[*kind as usize].0;
            first.extend(from.to_le_bytes());
            first.extend(size(*kind).to_le_bytes());
            let held = if kind.is_empty() { 0 } else { begin + from };
            let refs = if its.is_empty() { 0 } else { at };
            for n in [
                held,
                align.into(),
                refs,
                its.len() as u64 / 8,
                (*flags).into(),
                0,
                0,
                0,
            ] {
                first.extend(small(n)?.to_le_bytes());
            }
            at += its.len() as u64;
        }
        let (table, names) = (at, at + symbols.all.len() as u64);
        // (macOS 11, the oldest that slean's own programs run on)
        const MACOS: u32 = 1;
        let version = [LC_BUILD_VERSION, 24, MACOS, 11 << 16, 0, 0];
        let count = symbols.count;
        let of_symbols = [
            LC_SYMTAB,
            24,
            small(table)?,
            count,
            small(names)?,
            small(symbols.names.len() as u64)?,
        ];
        let others = local + defined;
        let sorts = [
            LC_DYSYMTAB,
            80,
            0,
            local,
            local,
            defined,
            others,
            count - others,
        ];
        first.extend(words(
            &[&version[..], &of_symbols, &sorts, &[0; 12]].concat(),
        ));

        const ZEROS: [u8; 4096] = [0; 4096];
        let mut out = std::io::BufWriter::with_capacity(1 << 20, file);
        out.write_all(&first)?;
        out.write_all(&ZEROS[..(begin - first.len() as u64) as usize])?;
        let mut written = 0;
        for ((kind, ..), _) in sections.iter().filter(|s| !s.0.0.is_empty()) {
            let from = lies[*kind as usize].0;
            out.write_all(&vec![0; (from - written) as usize])?;
            match kind {
                Kind::Unwinding => out.write_all(&records)?,
                Kind::Functions => out.write_all(&lines)?,
                _ => self.bytes(*kind, &mut out)?,
            }
            written = from + size(*kind);
        }
        let end = begin + held;
        out.write_all(&ZEROS[..(end.next_multiple_of(8) - end) as usize])?;
        relocations.iter().try_for_each(|its| out.write_all(its))?;
        out.write_all(&symbols.all)?;
        out.write_all(&symbols.names)?;
        out.flush()
    }
}

#[cfg(test)]
mod tests;
