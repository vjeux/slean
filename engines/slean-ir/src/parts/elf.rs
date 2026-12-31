//! spec 035 FR51: Linux' object files, ELF: how [`super::make`] reads one, and how [`super::take`] writes one.

use super::make::{Object, Raw, Section, Symbol};
use super::take::{self, Relocation};
use super::*;
use crate::code::FxMap;
use std::io::Write as _;

// ---- ELF's numbers, as the files have them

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

/// The sections of a Linux program's parts, each with its type and flags: in the order of the kinds' numbers, of which Linux has the first.
const SECTIONS: [(Kind, &str, u32, u32); 13] = {
    let (write, all) = (SHF_ALLOC | SHF_WRITE, SHF_ALLOC);
    [
        (Kind::Text, ".text", SHT_PROGBITS, all | SHF_EXECINSTR),
        (Kind::RoData, ".rodata", SHT_PROGBITS, all),
        (Kind::Except, ".gcc_except_table", SHT_PROGBITS, all),
        (Kind::RelRo, ".data.rel.ro", SHT_PROGBITS, write),
        (
            Kind::InitStreams,
            ".init_array.00090",
            SHT_INIT_ARRAY,
            write,
        ),
        (
            Kind::InitConstants,
            ".init_array.00098",
            SHT_INIT_ARRAY,
            write,
        ),
        (Kind::InitRust, ".init_array.00099", SHT_INIT_ARRAY, write),
        (Kind::Init, ".init_array", SHT_INIT_ARRAY, write),
        (Kind::TData, ".tdata", SHT_PROGBITS, write | SHF_TLS),
        (Kind::TBss, ".tbss", SHT_NOBITS, write | SHF_TLS),
        (Kind::Data, ".data", SHT_PROGBITS, write),
        (Kind::Exports, "slean_exports", SHT_PROGBITS, write),
        (Kind::Bss, ".bss", SHT_NOBITS, write),
    ]
};

const _: () = {
    let mut i = 0;
    while i < SECTIONS.len() {
        assert!(SECTIONS[i].0 as usize == i);
        i += 1;
    }
};

/// The kind of a section by that name that lists functions which run as a program starts.
fn of_an_init(name: &[u8]) -> Option<Kind> {
    // (a linker goes by the number: Rust's `compiler_builtins` asks so which instructions an ARM processor has)
    let name = if name == b".init_array.90" {
        b".init_array.00090"
    } else {
        name
    };
    let mut inits = SECTIONS.into_iter().filter(|s| s.0.runs_first());
    let its = inits.find(|s| s.1.as_bytes() == name);
    its.map(|s| s.0)
}

/// Which kind of part a section makes: none where no program has it as it runs.
fn kind_of(name: &[u8], flags: u32, of: u32) -> Result<Option<Kind>, String> {
    if flags & SHF_ALLOC == 0 || of == SHT_NOTE {
        return Ok(None);
    }
    let is = |flag| flags & flag != 0;
    let begins = |with: &[u8]| {
        name.strip_prefix(with)
            .is_some_and(|rest| rest.is_empty() || rest[0] == b'.')
    };
    let empty = of == SHT_NOBITS;
    Ok(Some(if name == b"slean_exports" {
        Kind::Exports
    } else if [SHT_FINI_ARRAY, SHT_PREINIT_ARRAY].contains(&of)
        || [
            &b".fini_array"[..],
            b".preinit_array",
            b".ctors",
            b".dtors",
            b".init",
            b".fini",
        ]
        .iter()
        .any(|with| begins(with))
    {
        return Err(format!("{}: nobody runs it", String::from_utf8_lossy(name)));
    } else if of == SHT_INIT_ARRAY || begins(b".init_array") {
        let kind = of_an_init(name);
        kind.ok_or_else(|| format!("{}: when does it run?", String::from_utf8_lossy(name)))?
    } else if is(SHF_TLS) {
        if empty { Kind::TBss } else { Kind::TData }
    } else if is(SHF_EXECINSTR) {
        Kind::Text
    } else if empty {
        Kind::Bss
    } else if begins(b".gcc_except_table") {
        Kind::Except
    } else if begins(b".data.rel.ro") {
        Kind::RelRo
    } else if is(SHF_WRITE) {
        Kind::Data
    } else {
        Kind::RoData
    }))
}

/// An object file's headers and tables.
struct File<'a>(&'a [u8]);

/// A section's header.
#[derive(Clone, Copy)]
struct Header {
    name: u32,
    sort: u32,
    flags: u64,
    at: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
}

impl<'a> File<'a> {
    fn part(&self, at: u64, size: u64) -> Result<&'a [u8], String> {
        let end = at.checked_add(size).ok_or("a cut object file")?;
        let its = self.0.get(at as usize..end as usize);
        its.ok_or_else(|| "a cut object file".into())
    }

    fn number<const N: usize>(&self, at: u64) -> Result<u64, String> {
        let its = self.part(at, N as u64)?;
        Ok(its.iter().rev().fold(0, |n, b| n << 8 | u64::from(*b)))
    }

    fn half(&self, at: u64) -> Result<u16, String> {
        self.number::<2>(at).map(|n| n as u16)
    }

    fn word(&self, at: u64) -> Result<u32, String> {
        self.number::<4>(at).map(|n| n as u32)
    }

    fn long(&self, at: u64) -> Result<u64, String> {
        self.number::<8>(at)
    }

    fn header(&self, i: u64) -> Result<Header, String> {
        let at = self.long(0x28)? + 64 * i;
        Ok(Header {
            name: self.word(at)?,
            sort: self.word(at + 4)?,
            flags: self.long(at + 8)?,
            at: self.long(at + 24)?,
            size: self.long(at + 32)?,
            link: self.word(at + 40)?,
            info: self.word(at + 44)?,
            align: self.long(at + 48)?,
        })
    }

    /// The headers, and which section has their names.
    fn headers(&self) -> Result<(Vec<Header>, u32), String> {
        // (more sections than a number of 16 bits counts: the first header says how many)
        let count = match self.half(0x3c)? {
            0 => self.header(0)?.size,
            count => count.into(),
        };
        let names = match self.half(0x3e)? {
            SHN_XINDEX => self.header(0)?.link,
            names => names.into(),
        };
        let all = (0..count).map(|i| self.header(i));
        Ok((all.collect::<Result<_, String>>()?, names))
    }

    /// The name at `at` in the section `names`.
    fn name(&self, names: &Header, at: u32) -> Result<&'a [u8], String> {
        let all = self.part(names.at, names.size)?;
        let from = all.get(at as usize..).ok_or("a name beyond its table")?;
        let len = from
            .iter()
            .position(|b| *b == 0)
            .ok_or("a name without its end")?;
        Ok(&from[..len])
    }
}

/// Whose instructions the object file `data` has.
pub(super) fn processor(data: &[u8]) -> Result<Option<Processor>, String> {
    Ok(Processor::of(File(data).half(0x12)?))
}

/// Reads one object file.
pub(super) fn read<'a>(name: &str, data: &'a [u8], of: Processor) -> Result<Object<'a>, String> {
    let file = File(data);
    if data.get(4..6) != Some(&[2, 1]) || file.half(0x12)? != of.number() {
        return Err("not an object file of this processor's".into());
    }
    let (headers, names) = file.headers()?;
    let of = |i: u32| headers.get(i as usize).ok_or("a section that isn't there");
    let names = of(names)?;
    let mut sections: Vec<Option<Section<'a>>> = Vec::new();
    let mut unwinding_at = Vec::new();
    for h in &headers {
        let name = file.name(names, h.name)?;
        // fits: ELF's flags for a relocatable object are below 2^32
        let mut kind = kind_of(name, h.flags as u32, h.sort)?;
        if name == b".eh_frame" {
            unwinding_at.push(sections.len());
            kind = Some(Kind::RoData);
        }
        sections.push(match kind {
            None => None,
            Some(kind) => Some(Section {
                kind,
                align: h.align.max(1),
                size: h.size,
                bytes: match h.sort {
                    SHT_NOBITS => &[],
                    _ => file.part(h.at, h.size)?,
                },
                merges: h.flags as u32 & SHF_MERGE != 0,
                stays: h.flags as u32 & SHF_GNU_RETAIN != 0,
                refs: Vec::new(),
            }),
        });
    }
    let (mut symbols, mut groups, mut table) = (Vec::new(), Vec::new(), None);
    for (i, h) in headers.iter().enumerate() {
        match h.sort {
            SHT_REL | SHT_RELA => {
                // (those of what no program has as it runs say nothing: debug data's, or the counts of calls that a build with a profile
                // leaves for the linker, `.llvm.call-graph-profile`, whose relocations have no addends)
                let Some(of) = sections.get_mut(h.info as usize).and_then(Option::as_mut) else {
                    continue;
                };
                if h.sort == SHT_REL {
                    return Err("its relocations have no addends".into());
                }
                for at in (h.at..h.at + h.size).step_by(24) {
                    of.refs.push(Raw {
                        at: u32::try_from(file.long(at)?).map_err(|_| "a section of 4 GB")?,
                        how: file.word(at + 8)?,
                        symbol: file.word(at + 12)? as usize,
                        plus: file.long(at + 16)? as i64,
                    });
                }
                of.refs.sort_by_key(|r| r.at);
            }
            SHT_SYMTAB => table = Some((i, h)),
            _ => {}
        }
    }
    let Some((number, table)) = table else {
        // (nobody can refer to it)
        return Ok(Object {
            name: name.to_string(),
            sections: Vec::new(),
            symbols: Vec::new(),
            groups: Vec::new(),
            unwinding: Vec::new(),
        });
    };
    // (where a symbol's section has a number beyond 16 bits, another section says it)
    let far = headers
        .iter()
        .find(|h| h.sort == SHT_SYMTAB_SHNDX && h.link as usize == number);
    let strings = of(table.link)?;
    for (i, at) in (table.at..table.at + table.size).step_by(24).enumerate() {
        let info = file.part(at + 4, 1)?[0];
        let (bind, sort) = (info >> 4, info & 0xf);
        let section = match file.half(at + 6)? {
            SHN_UNDEF => None,
            SHN_XINDEX => {
                let far = far.ok_or("a section's number without its table")?;
                Some(file.word(far.at + 4 * i as u64)? as usize)
            }
            SHN_COMMON => return Err("a variable without a place".into()),
            section => Some(section.into()),
        };
        if sort == STT_GNU_IFUNC {
            return Err("a function that is chosen as the program starts".into());
        }
        symbols.push(Symbol {
            name: file.name(strings, file.word(at)?)?,
            section,
            at: file.long(at + 8)?,
            size: file.long(at + 16)?,
            function: sort == STT_FUNC,
            local: bind == STB_LOCAL,
            weak: bind == STB_WEAK,
        });
    }
    for h in headers.iter().filter(|h| h.sort == SHT_GROUP) {
        let by = symbols
            .get(h.info as usize)
            .ok_or("a group without a name")?;
        let members = (h.at + 4..h.at + h.size)
            .step_by(4)
            .map(|at| Ok(file.word(at)? as usize));
        let members = members.collect::<Result<Vec<_>, String>>()?;
        if file.word(h.at)? & GRP_COMDAT != 0 {
            groups.push((by.name, members));
        }
    }
    let unwinding = unwinding_at
        .into_iter()
        .filter_map(|i| sections[i].take())
        .collect();
    Ok(Object {
        name: name.to_string(),
        sections,
        symbols,
        groups,
        unwinding,
    })
}

/// The begin or the end of a kind's parts, which a linker gives the names `__start_<section>` and `__stop_<section>`.
pub(super) fn bound(name: &[u8]) -> Option<To> {
    let kind = Kind::Exports as u8;
    match name {
        b"__start_slean_exports" => Some(To::Begin(kind)),
        b"__stop_slean_exports" => Some(To::End(kind)),
        _ => None,
    }
}

/// The object's sections besides the parts' and their relocations'.
const UNWINDING: usize = SECTIONS.len() + 1;

impl take::Object<'_> {
    /// `.eh_frame` and its relocations.
    fn unwinding(&self) -> (Vec<u8>, Vec<Relocation>) {
        let (mut bytes, mut relocations) = (Vec::new(), Vec::new());
        let mut commons = vec![None; self.index.commons.len()];
        let mut put = |id: Option<usize>, u: &Unwinding| {
            let at = bytes.len();
            let len = 4 + u.bytes.len() as u32;
            bytes.extend_from_slice(&len.to_le_bytes());
            // (a function's record says how far before it the common one is)
            let back = id.map_or(0, |common| (at + 4 - common) as u32);
            bytes.extend_from_slice(&back.to_le_bytes());
            bytes.extend_from_slice(&u.bytes);
            let of = |r: &Ref| {
                let at = at as u64 + 8 + u64::from(r.at);
                self.index.relocation(at, r, self.places)
            };
            relocations.extend(u.refs.iter().map(of));
            at
        };
        for (_, u) in self.read.iter().flat_map(|t| &t.unwinding) {
            let common = &mut commons[u.common as usize];
            let common =
                *common.get_or_insert_with(|| put(None, &self.index.commons[u.common as usize]));
            put(Some(common), u);
        }
        (bytes, relocations)
    }

    pub(super) fn write_elf(&self, file: std::fs::File) -> std::io::Result<()> {
        let mut out = std::io::BufWriter::with_capacity(1 << 20, file);
        let (unwinding, its_relocations) = self.unwinding();
        // The symbols: the sections, the functions, the threads' own variables; then what the program asked for, and what's not here.
        let mut strings = vec![0u8];
        let mut symbols = Vec::new();
        let mut count = 0u32;
        let mut put = |name: &[u8], info: u8, section: u16, at: u64, size: u64| {
            let mut from = 0;
            if !name.is_empty() {
                from = strings.len() as u32;
                strings.extend_from_slice(name);
                strings.push(0);
            }
            symbols.extend_from_slice(&from.to_le_bytes());
            symbols.extend_from_slice(&[info, 0]);
            symbols.extend_from_slice(&section.to_le_bytes());
            symbols.extend_from_slice(&at.to_le_bytes());
            symbols.extend_from_slice(&size.to_le_bytes());
            count += 1;
            count - 1
        };
        let info = |bind: u8, sort: u8| bind << 4 | sort;
        let section = |kind: Kind| kind as u16 + 1;
        put(b"", 0, SHN_UNDEF, 0, 0);
        for (kind, ..) in SECTIONS {
            put(b"", info(STB_LOCAL, STT_SECTION), section(kind), 0, 0);
        }
        if self.index.processor == Processor::Arm {
            // (ARM's linkers ask where a section has instructions, and where data: they work around a processor's mistake)
            put(
                b"$x",
                info(STB_LOCAL, STT_NOTYPE),
                section(Kind::Text),
                0,
                0,
            );
        }
        for (at, size, name) in self.read.iter().flat_map(|t| &t.functions) {
            let sort = info(STB_LOCAL, STT_FUNC);
            put(name, sort, section(Kind::Text), *at, u64::from(*size));
        }
        let relocations = |kind: usize| self.read.iter().flat_map(move |t| &t.sections[kind].2);
        let all = (0..SECTIONS.len()).flat_map(relocations);
        let mut threads: FxMap<(u16, u64), u32> = FxMap::default();
        for r in all {
            if let take::Symbol::Thread(kind, at) = r.to {
                let known = threads.entry((section(kind), at));
                known.or_insert_with(|| put(b"", info(STB_LOCAL, STT_TLS), section(kind), at, 0));
            }
        }
        let locals = put(b"", 0, SHN_UNDEF, 0, 0);
        for (part, named) in self.given {
            let kind = self.index.parts[*part as usize].kind;
            let sort = match kind {
                Kind::TData | Kind::TBss => STT_TLS,
                _ if named.function => STT_FUNC,
                _ => STT_OBJECT,
            };
            let at = self.places[*part as usize] + u64::from(named.at);
            put(
                named.name,
                info(STB_GLOBAL, sort),
                section(kind),
                at,
                u64::from(named.size),
            );
        }
        let mut others: FxMap<u32, u32> = FxMap::default();
        for n in &self.names {
            let (name, weak) = self.index.names[*n as usize];
            let bind = if weak { STB_WEAK } else { STB_GLOBAL };
            others.insert(*n, put(name, info(bind, STT_NOTYPE), SHN_UNDEF, 0, 0));
        }
        let encoded = |r: &Relocation| {
            let (symbol, plus) = match r.to {
                take::Symbol::Section(kind) => (u32::from(section(kind)), r.plus),
                take::Symbol::End(kind) => {
                    let size = self.sizes[kind as usize] as i64;
                    (u32::from(section(kind)), r.plus + size)
                }
                take::Symbol::Name(n) => (others[&n], r.plus),
                take::Symbol::Thread(kind, at) => (threads[&(section(kind), at)], r.plus),
            };
            let mut bytes = [0; 24];
            bytes[..8].copy_from_slice(&r.at.to_le_bytes());
            bytes[8..12].copy_from_slice(&r.how.to_le_bytes());
            bytes[12..16].copy_from_slice(&symbol.to_le_bytes());
            bytes[16..].copy_from_slice(&plus.to_le_bytes());
            bytes
        };
        // The sections: nothing, the parts', `.eh_frame`, a note that no code runs on the stack, the relocations', the names'.
        let mut names = vec![0u8];
        let mut heads: Vec<[u64; 10]> = vec![[0; 10]];
        let mut at = 64u64;
        out.write_all(&[0; 64])?;
        let mut head = |name: &str,
                        sort: u32,
                        flags: u32,
                        size: u64,
                        [link, more, align, each]: [u64; 4],
                        at: &mut u64| {
            let from = names.len() as u64;
            names.extend_from_slice(name.as_bytes());
            names.push(0);
            let begin = at.next_multiple_of(align);
            heads.push([
                from,
                u64::from(sort),
                u64::from(flags),
                0,
                begin,
                size,
                link,
                more,
                align,
                each,
            ]);
            let pad = begin - *at;
            *at = begin + if sort == SHT_NOBITS { 0 } else { size };
            pad as usize
        };
        const ZEROS: [u8; 4096] = [0; 4096];
        for (kind, name, sort, flags) in SECTIONS {
            let of = self
                .index
                .parts
                .iter()
                .filter(|p| p.kind == kind)
                .map(|p| p.align);
            let align = of.max().unwrap_or(1);
            let size = self.sizes[kind as usize];
            let each = if sort == SHT_INIT_ARRAY { 8 } else { 0 };
            let pad = head(name, sort, flags, size, [0, 0, align, each], &mut at);
            out.write_all(&ZEROS[..pad])?;
            if kind.is_empty() {
                continue;
            }
            let mut written = 0;
            let between = |far: u64| vec![self.index.between(kind); far as usize];
            for (begin, bytes, _) in self.read.iter().map(|t| &t.sections[kind as usize]) {
                if !bytes.is_empty() {
                    out.write_all(&between(begin - written))?;
                    out.write_all(bytes)?;
                    written = begin + bytes.len() as u64;
                }
            }
            // (its last part can be one without a byte)
            out.write_all(&between(size - written))?;
        }
        let pad = head(
            ".eh_frame",
            SHT_PROGBITS,
            SHF_ALLOC,
            unwinding.len() as u64,
            [0, 0, 8, 0],
            &mut at,
        );
        out.write_all(&ZEROS[..pad])?;
        out.write_all(&unwinding)?;
        head(".note.GNU-stack", SHT_PROGBITS, 0, 0, [0, 0, 1, 0], &mut at);
        let relocated = SECTIONS.iter().map(|s| (s.0 as usize + 1, s.1));
        let relocated: Vec<(usize, &str)> = relocated.chain([(UNWINDING, ".eh_frame")]).collect();
        let symbol_table = UNWINDING as u64 + 2 + relocated.len() as u64;
        for (of, name) in relocated {
            let count = match of {
                UNWINDING => its_relocations.len(),
                _ => relocations(of - 1).count(),
            };
            let more = [symbol_table, of as u64, 8, 24];
            let name = format!(".rela{name}");
            let pad = head(
                &name,
                SHT_RELA,
                SHF_INFO_LINK,
                24 * count as u64,
                more,
                &mut at,
            );
            out.write_all(&ZEROS[..pad])?;
            if of == UNWINDING {
                its_relocations
                    .iter()
                    .try_for_each(|r| out.write_all(&encoded(r)))?;
            } else {
                relocations(of - 1).try_for_each(|r| out.write_all(&encoded(r)))?;
            }
        }
        let more = [symbol_table + 1, u64::from(locals) + 1, 8, 24];
        let pad = head(
            ".symtab",
            SHT_SYMTAB,
            0,
            symbols.len() as u64,
            more,
            &mut at,
        );
        out.write_all(&ZEROS[..pad])?;
        out.write_all(&symbols)?;
        head(
            ".strtab",
            SHT_STRTAB,
            0,
            strings.len() as u64,
            [0, 0, 1, 0],
            &mut at,
        );
        out.write_all(&strings)?;
        const LAST: &str = ".shstrtab";
        let begin = at;
        let long = names.len() as u64 + LAST.len() as u64 + 1;
        heads.push([
            names.len() as u64,
            u64::from(SHT_STRTAB),
            0,
            0,
            begin,
            long,
            0,
            0,
            1,
            0,
        ]);
        names.extend_from_slice(LAST.as_bytes());
        names.push(0);
        out.write_all(&names)?;
        let table = (begin + long).next_multiple_of(8);
        out.write_all(&ZEROS[..(table - begin - long) as usize])?;
        for h in &heads {
            // (two numbers of 32 bits are there where the others have 64)
            let of = [
                (0, 4),
                (1, 4),
                (2, 8),
                (3, 8),
                (4, 8),
                (5, 8),
                (6, 4),
                (7, 4),
                (8, 8),
                (9, 8),
            ];
            for (i, len) in of {
                out.write_all(&h[i].to_le_bytes()[..len])?;
            }
        }
        let mut first = Vec::with_capacity(64);
        first.extend_from_slice(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
        first.extend_from_slice(&ET_REL.to_le_bytes());
        first.extend_from_slice(&self.index.processor.number().to_le_bytes());
        first.extend_from_slice(&1u32.to_le_bytes());
        first.extend_from_slice(&[0; 16]);
        first.extend_from_slice(&table.to_le_bytes());
        first.extend_from_slice(&[0; 4]);
        for n in [64, 0, 0, 64, heads.len() as u16, heads.len() as u16 - 1] {
            first.extend_from_slice(&n.to_le_bytes());
        }
        use std::io::Seek as _;
        out.seek(std::io::SeekFrom::Start(0))?;
        out.write_all(&first)?;
        out.flush()
    }
}
