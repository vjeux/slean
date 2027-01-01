//! spec 035 FR51: Windows' object files, COFF: how [`super::make`] reads one, and how [`super::take`] writes one.
//!
//! A COFF file has what's added to a reference in the reference's own place. The parts have it beside the place, as ELF's files do, and the numbers of
//! ELF's relocations wherever ELF has the same one.

use super::elf::{R_X86_64_64, R_X86_64_DTPOFF32, R_X86_64_PC32};
use super::make::{File, Object, Raw, Section, Symbol};
use super::take::{self, Relocation};
use super::*;
use crate::code::{FxMap, FxSet};
use std::borrow::Cow;
use std::io::Write as _;

/// PE's number for the processor.
pub const MACHINE: u16 = 0x8664;

/// A reference by the distance from where the program or library begins in memory, in 32 bits: the unwinder's and the import tables' have it. (No relocation of
/// ELF's: a number that none has.)
pub const FROM_THE_IMAGE: u32 = 1 << 16;

const REL_AMD64_ADDR64: u16 = 1;
const REL_AMD64_ADDR32NB: u16 = 3;
const REL_AMD64_REL32: u16 = 4;
const REL_AMD64_REL32_5: u16 = 9;
const REL_AMD64_SECREL: u16 = 11;

const SCN_CNT_CODE: u32 = 0x20;
const SCN_CNT_INITIALIZED_DATA: u32 = 0x40;
const SCN_CNT_UNINITIALIZED_DATA: u32 = 0x80;
const SCN_LNK_INFO: u32 = 0x200;
const SCN_LNK_REMOVE: u32 = 0x800;

const SCN_LNK_NRELOC_OVFL: u32 = 0x0100_0000;
const SCN_MEM_DISCARDABLE: u32 = 0x0200_0000;
const SCN_MEM_EXECUTE: u32 = 0x2000_0000;
const SCN_MEM_READ: u32 = 0x4000_0000;
const SCN_MEM_WRITE: u32 = 0x8000_0000;

const SYM_CLASS_EXTERNAL: u8 = 2;
const SYM_CLASS_STATIC: u8 = 3;
const SYM_CLASS_WEAK_EXTERNAL: u8 = 105;
/// The highest number of a section in a file that counts them with 16 bits.
const MOST_SECTIONS: u16 = 0xfeff;
/// The section of what's a constant.
const SYM_ABSOLUTE: u32 = 0xffff;
/// A function's type.
const SYM_FUNCTION: u16 = 0x20;
/// Of a weak name: it's the one that it says where nobody has it.
const WEAK_EXTERN_SEARCH_ALIAS: u8 = 3;
/// The selection of a section that no other file has, and that of one that goes with another.
const COMDAT_NODUPLICATES: u8 = 1;
const COMDAT_ASSOCIATIVE: u8 = 5;

/// The sections of a Windows program's parts, each with what it is. (A linker puts those of one name before the `$` together, by what follows it.)
const SECTIONS: [(Kind, &str, u32); 17] = {
    let read = SCN_CNT_INITIALIZED_DATA | SCN_MEM_READ;
    let write = read | SCN_MEM_WRITE;
    let code = SCN_CNT_CODE | SCN_MEM_EXECUTE | SCN_MEM_READ;
    let empty = SCN_CNT_UNINITIALIZED_DATA | SCN_MEM_READ | SCN_MEM_WRITE;
    [
        (Kind::Text, ".text", code),
        (Kind::RoData, ".rdata", read),
        (Kind::Except, ".xdata", read),
        (Kind::Functions, ".pdata", read),
        (Kind::Init, ".ctors", write),
        (Kind::InitStreams, ".ctors.65435", write),
        (Kind::TData, ".tls$", write),
        (Kind::Data, ".data", write),
        (Kind::FirstExport, ".slexp$a", read),
        (Kind::Exports, ".slexp$m", read),
        (Kind::LastExport, ".slexp$z", read),
        (Kind::Libraries, ".idata$2", write),
        (Kind::Lookups, ".idata$4", write),
        (Kind::Addresses, ".idata$5", write),
        (Kind::Hints, ".idata$6", write),
        (Kind::LibraryNames, ".idata$7", write),
        (Kind::Bss, ".bss", empty),
    ]
};

/// What a file or an archive's member is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Is {
    Object,
    /// An object file with more sections than a number of 16 bits counts.
    Big,
    /// Says of one name which DLL has it.
    Import,
}

/// What `data` is of Windows'; `None` for anything else.
pub(super) fn is(data: &[u8]) -> Option<Is> {
    let word = |at: usize| Some(u16::from_le_bytes(*data.get(at..)?.first_chunk()?));
    match (word(0)?, word(2)?) {
        (MACHINE, _) => Some(Is::Object),
        (0, 0xffff) if word(6)? == MACHINE => Some(match word(4)? {
            0 => Is::Import,
            _ => Is::Big,
        }),
        _ => None,
    }
}

/// Which kind of part a section makes: none where no program has it as it runs.
fn kind_of(name: &[u8], flags: u32) -> Result<Option<Kind>, String> {
    let (base, rest) = match name.iter().position(|b| *b == b'$') {
        Some(at) => (&name[..at], &name[at + 1..]),
        None => (name, &[][..]),
    };
    // (a compiler's own notes, for the linker or for a debugger. The four of `.g…` say where a jump may go, for programs that have it checked)
    let is_a_note = [
        &b".debug"[..],
        b".llvm",
        b".rmeta",
        b".drectve",
        b".rsrc",
        b".gfids",
        b".giats",
        b".gljmp",
        b".gehcont",
    ]
    .iter()
    .any(|of| base.starts_with(of));
    if is_a_note || flags & (SCN_LNK_INFO | SCN_LNK_REMOVE | SCN_MEM_DISCARDABLE) != 0 {
        return Ok(None);
    }
    Ok(Some(match (base, rest) {
        (b".text", _) => Kind::Text,
        (b".rdata", _) => Kind::RoData,
        (b".data", _) => Kind::Data,
        (b".bss", _) => Kind::Bss,
        (b".tls", _) => Kind::TData,
        (b".xdata", _) => Kind::Except,
        (b".pdata", _) => Kind::Functions,
        (b".ctors", b"") => Kind::Init,
        // (the C++ library's streams and its constants: 65535 less what C++ says, and the largest runs first)
        (b".ctors.65435", b"") => Kind::InitStreams,
        (b".slexp", b"a") => Kind::FirstExport,
        (b".slexp", b"m") => Kind::Exports,
        (b".slexp", b"z") => Kind::LastExport,
        _ => {
            let name = String::from_utf8_lossy(name);
            return Err(format!("{name}: what does a program do with it?"));
        }
    }))
}

/// Reads one object file.
pub(super) fn read<'a>(name: &str, data: &'a [u8]) -> Result<Object<'a>, String> {
    let file = File(data);
    let big = match is(data) {
        Some(Is::Object) => false,
        Some(Is::Big) => true,
        _ => return Err("not an object file of this processor's".into()),
    };
    let (head, count, table, entries) = if big {
        (56, file.word(44)?, file.word(48)?, file.word(52)?)
    } else {
        let head = 20 + u64::from(file.half(16)?);
        (head, file.half(2)?.into(), file.word(8)?, file.word(12)?)
    };
    let (table, entries) = (u64::from(table), u64::from(entries));
    let entry = if big { 20 } else { 18 };
    let strings = table + entry * entries;
    let short = |bytes: &'a [u8]| {
        let len = bytes.iter().position(|b| *b == 0);
        &bytes[..len.unwrap_or(bytes.len())]
    };

    let mut sections = Vec::new();
    for at in (0..u64::from(count)).map(|i| head + 40 * i) {
        let its = short(file.part(at, 8)?);
        let its = match its.strip_prefix(b"/") {
            None => its,
            Some(number) => {
                let number = std::str::from_utf8(number)
                    .ok()
                    .and_then(|n| n.parse().ok());
                let number: u32 = number.ok_or("a section's name far away")?;
                file.text(strings + u64::from(number))?
            }
        };
        let (size, of) = (file.word(at + 16)?, file.word(at + 36)?);
        if its.starts_with(b".idata") {
            // (an import library's own, before and behind what its members say: those tables are made anew, [`imports`])
            return Ok(Object::empty(name));
        }
        let Some(kind) = kind_of(its, of)? else {
            sections.push(None);
            continue;
        };
        let mut bytes = Cow::Borrowed(match kind.is_empty() {
            true => &[][..],
            false => file.part(file.word(at + 20)?.into(), size.into())?,
        });
        let refs = references(&file, (at, of), &mut bytes)?;
        sections.push(Some(Section {
            kind,
            // (without a number it's 16)
            align: match of >> 20 & 15 {
                0 => 16,
                n => 1 << (n - 1),
            },
            lead: 0,
            size: size.into(),
            bytes,
            merges: false,
            stays: false,
            refs,
        }));
    }

    // (Several files can have a section by one name, of which a linker takes one. Here each file's is there, others mean the first by the name, and nobody
    // reaches the rest.)
    let (mut symbols, mut beside, mut weak) = (Vec::new(), Vec::new(), Vec::new());
    let mut shared: FxSet<usize> = FxSet::default();
    let mut more = 0;
    for i in 0..entries {
        let at = table + entry * i;
        if more > 0 {
            // (what a record says beside the symbol before it: no symbol, but it's counted)
            more -= 1;
            symbols.push(Symbol::none());
            continue;
        }
        let its = file.part(at, entry)?;
        let its_name = match its.starts_with(&[0; 4]) {
            true => file.text(strings + u64::from(file.word(at + 4)?))?,
            false => short(&its[..8]),
        };
        let value = file.word(at + 8)?;
        let section = match big {
            true => file.word(at + 12)? as i32,
            // (the highest numbers stand for those below 0)
            false => match file.half(at + 12)? {
                n if n > MOST_SECTIONS => i32::from(n as i16),
                n => n.into(),
            },
        };
        let [.., class, beside_it] = *its else {
            return Err("a cut object file".into());
        };
        let sort = file.half(at + entry - 4)?;
        more = beside_it;
        if class == SYM_CLASS_WEAK_EXTERNAL {
            weak.push((symbols.len(), file.word(at + entry)? as usize));
        }
        if section == 0 && class == SYM_CLASS_EXTERNAL && value != 0 {
            return Err("a variable without a place".into());
        }
        // (a number below 0: a constant, or a note for a debugger)
        let of = usize::try_from(section).ok().and_then(|s| s.checked_sub(1));
        symbols.push(Symbol {
            name: Cow::Borrowed(its_name),
            section: of,
            at: value.into(),
            size: 0,
            function: sort == SYM_FUNCTION,
            local: ![SYM_CLASS_EXTERNAL, SYM_CLASS_WEAK_EXTERNAL].contains(&class) || section < 0,
            weak: class == SYM_CLASS_WEAK_EXTERNAL,
            shared: false,
        });
        // (what's said beside a section's own symbol: which of several files' a linker takes)
        let said = at + entry;
        let is_a_sections = class == SYM_CLASS_STATIC && value == 0 && more > 0;
        let Some(of) = of.filter(|_| is_a_sections) else {
            continue;
        };
        match file.part(said + 14, 1)?[0] {
            0 | COMDAT_NODUPLICATES => {}
            COMDAT_ASSOCIATIVE => {
                let number = usize::from(file.half(said + 12)?);
                let high = if big { file.half(said + 16)?.into() } else { 0 };
                let with = (high << 16 | number).checked_sub(1);
                beside.push((with.ok_or("a section that goes with none")?, of));
            }
            _ => drop(shared.insert(of)),
        }
    }
    for its in &mut symbols {
        its.shared = !its.local && its.section.is_some_and(|s| shared.contains(&s));
    }

    // A weak name is another's place, unless somebody defines it: nothing's, where that one is a constant (0).
    for (i, instead) in weak {
        let its = symbols.get(instead).ok_or("a weak name for nothing")?;
        let (section, at, function) = (its.section, its.at, its.function);
        let its = &mut symbols[i];
        (its.section, its.at, its.function) = (section, at, function);
    }

    // A function's records of the unwinder's go where the function goes. (MinGW's compilers don't say it in the symbols.)
    let to = |section: &Option<Section<'_>>, i: usize| {
        let its = section.as_ref()?.refs.get(i)?;
        symbols.get(its.symbol)?.section
    };
    for (i, section) in sections.iter().enumerate() {
        let Some(its) = section.as_ref().filter(|s| s.kind == Kind::Functions) else {
            continue;
        };
        let of = to(section, 0);
        let one = (0..its.refs.len()).step_by(3).all(|r| to(section, r) == of);
        let whole = its.refs.len() * 4 == its.bytes.len();
        let of = of
            .filter(|_| one && whole)
            .ok_or("records of the unwinder's for functions apart")?;
        beside.push((of, i));
    }
    entries_apart(&mut sections, &mut symbols);
    Ok(Object {
        name: name.to_string(),
        sections,
        symbols,
        groups: Vec::new(),
        unwinding: Vec::new(),
        beside,
    })
}

/// The references of the section whose header is at `head` and that is `flags`, without what's added to each in its `bytes`.
fn references(
    file: &File<'_>,
    (head, flags): (u64, u32),
    bytes: &mut Cow<'_, [u8]>,
) -> Result<Vec<Raw>, String> {
    let mut at = u64::from(file.word(head + 24)?);
    let mut count = u32::from(file.half(head + 32)?);
    if flags & SCN_LNK_NRELOC_OVFL != 0 && count == 0xffff {
        // (more than a number of 16 bits counts: the first says how many, itself among them)
        let its = file.word(at)?.checked_sub(1);
        count = its.ok_or("no relocations, and too many")?;
        at += 10;
    }
    let mut refs = Vec::new();
    for at in (0..u64::from(count)).map(|i| at + 10 * i) {
        let (place, symbol, how) = (file.word(at)?, file.word(at + 4)?, file.half(at + 8)?);
        let here = place as usize;
        let mut added = |len: usize| {
            let its = here.checked_add(len).filter(|end| *end <= bytes.len());
            let end = its.ok_or("a relocation beyond its section")?;
            let its = &bytes[here..end];
            let sign = if its[len - 1] & 0x80 != 0 { -1 } else { 0 };
            let plus = its
                .iter()
                .rev()
                .fold(sign, |n: i64, b| n << 8 | i64::from(*b));
            if plus != 0 {
                bytes.to_mut()[here..end].fill(0);
            }
            Ok::<_, String>(plus)
        };
        let (how, plus) = match how {
            REL_AMD64_ADDR64 => (R_X86_64_64, added(8)?),
            REL_AMD64_ADDR32NB => (FROM_THE_IMAGE, added(4)?),
            REL_AMD64_SECREL => (R_X86_64_DTPOFF32, added(4)?),
            // (from the end of the instruction, which has up to five bytes more behind the place)
            REL_AMD64_REL32..=REL_AMD64_REL32_5 => (
                R_X86_64_PC32,
                added(4)? - 4 - i64::from(how - REL_AMD64_REL32),
            ),
            how => return Err(format!("a relocation of the sort {how}")),
        };
        refs.push(Raw {
            at: place,
            how,
            symbol: symbol as usize,
            plus,
        });
    }
    refs.sort_by_key(|r| r.at);
    Ok(refs)
}

/// `lean_obj`'s list of what slean defines for Lean has a pointer for each entry, all of a file's in one section. Here each is a section, so that a program has those of what it
/// uses.
fn entries_apart(sections: &mut Vec<Option<Section<'_>>>, symbols: &mut [Symbol<'_>]) {
    let is_list = |s: &Option<Section<'_>>| s.as_ref().is_some_and(|s| s.kind == Kind::Exports);
    for i in 0..sections.len() {
        if !is_list(&sections[i]) {
            continue;
        }
        let list = sections[i].take().expect("one");
        for its in symbols.iter_mut().filter(|s| s.section == Some(i)) {
            let line = list.refs.iter().position(|r| u64::from(r.at) == its.at);
            its.section = line.map(|line| sections.len() + line);
            its.at = 0;
        }
        sections.extend(list.refs.iter().map(|r| {
            Some(Section {
                kind: Kind::Exports,
                align: 8,
                lead: 0,
                size: 8,
                bytes: Cow::Borrowed(&[0; 8]),
                merges: false,
                stays: false,
                refs: vec![Raw { at: 0, ..*r }],
            })
        }));
    }
}

/// What a member of an import library says: which DLL has a name, by which name or number.
pub(super) struct Import<'a> {
    name: &'a [u8],
    library: &'a [u8],
    /// The name that the DLL has it by, or the number.
    theirs: Result<&'a [u8], u16>,
    function: bool,
}

/// Reads one.
pub(super) fn import(data: &[u8]) -> Result<Import<'_>, String> {
    use object::read::coff::{ImportFile, ImportName, ImportType};
    let its = ImportFile::parse(data).map_err(|e| e.to_string())?;
    Ok(Import {
        name: its.symbol(),
        library: its.dll(),
        theirs: match its.import() {
            ImportName::Name(name) => Ok(name),
            ImportName::Ordinal(number) => Err(number),
        },
        function: its.import_type() == ImportType::Code,
    })
}

/// An object file with the tables that Windows' loader goes by: for each name of `imports`, by which code finds its address (`__imp_f`), and a function that goes on
/// there (`f`). A linker makes them of an import library; a program gets the lines of the names that it uses.
///
/// Of a DLL's lines nothing but its own may lie between its first and its last. So they are parts in this order, all that a program has of them stays in it,
/// and the first and the last one come with any of them.
pub(super) fn imports<'a>(all: Vec<Import<'a>>) -> Object<'a> {
    let mut made = Object::empty("the import tables");
    made.symbols.push(Symbol::none());
    // (each section has a symbol of its own first; those that others know them by come behind all of these)
    let mut names_: Vec<Symbol<'a>> = Vec::new();
    let mut gives = |name: Vec<u8>, of: usize, function: bool| {
        names_.push(Symbol {
            name: Cow::Owned(name),
            section: Some(of),
            function,
            local: false,
            ..Symbol::none()
        });
    };
    let mut known: FxSet<&[u8]> = FxSet::default();
    let mut libraries: Vec<(&[u8], Vec<Import<'a>>)> = Vec::new();
    for import in all.into_iter().filter(|i| known.insert(i.name)) {
        let same = |l: &&mut (&[u8], Vec<Import<'_>>)| l.0.eq_ignore_ascii_case(import.library);
        match libraries.iter_mut().find(same) {
            Some(library) => library.1.push(import),
            None => libraries.push((import.library, vec![import])),
        }
    }
    let ends = |mut bytes: Vec<u8>, even: bool| {
        bytes.push(0);
        if even && bytes.len() % 2 == 1 {
            bytes.push(0);
        }
        bytes
    };
    for (library, names) in libraries {
        let name = made.part(Kind::LibraryNames, 1, ends(library.to_vec(), false), &[]);
        // (before each name a number, where the loader would look first)
        let its = names.iter().map(|i| {
            let hint = |name: &[u8]| ends([&[0, 0], name].concat(), true);
            let theirs = i.theirs;
            theirs.map(|name| made.part(Kind::Hints, 2, hint(name), &[]))
        });
        let its: Vec<Result<usize, u16>> = its.collect();
        let mut list = |kind: Kind| {
            let first = made.part(kind, 8, Vec::new(), &[]);
            let lines = its.iter().map(|its| match *its {
                Ok(hint) => made.part(kind, 8, vec![0; 8], &[(0, FROM_THE_IMAGE, hint, 0)]),
                Err(number) => {
                    let number = 1 << 63 | u64::from(number);
                    made.part(kind, 8, number.to_le_bytes().to_vec(), &[])
                }
            });
            let lines: Vec<usize> = lines.collect();
            (first, lines, made.part(kind, 8, vec![0; 8], &[]))
        };
        let (lookups, addresses) = (list(Kind::Lookups), list(Kind::Addresses));
        let to = [(0, lookups.0), (12, name), (16, addresses.0)];
        let to = to.map(|(at, part)| (at, FROM_THE_IMAGE, part, 0));
        let entry = made.part(Kind::Libraries, 4, vec![0; 20], &to);
        for ((i, line), lookup) in names.iter().zip(&addresses.1).zip(&lookups.1) {
            let with = [*lookup, entry, lookups.2, addresses.2];
            made.beside.extend(with.map(|it| (*line, it)));
            gives([b"__imp_", i.name].concat(), *line, false);
            if i.function {
                // jmp *__imp_f(%rip)
                let goes_on = vec![0xff, 0x25, 0, 0, 0, 0];
                let code = made.part(Kind::Text, 16, goes_on, &[(2, R_X86_64_PC32, *line, -4)]);
                gives(i.name.to_vec(), code, true);
            }
        }
    }
    made.symbols.extend(names_);
    made
}

impl Object<'_> {
    /// Adds a section with these `bytes` and references: each at a place, of a sort, to a section, and what's added.
    fn part(
        &mut self,
        kind: Kind,
        align: u64,
        bytes: Vec<u8>,
        to: &[(u32, u32, usize, i64)],
    ) -> usize {
        let refs = to.iter().map(|(at, how, section, plus)| Raw {
            at: *at,
            how: *how,
            // (each section's own symbol, behind the first one)
            symbol: section + 1,
            plus: *plus,
        });
        let refs = refs.collect();
        self.sections.push(Some(Section {
            kind,
            align,
            lead: 0,
            size: bytes.len() as u64,
            bytes: Cow::Owned(bytes),
            merges: false,
            stays: false,
            refs,
        }));
        let number = self.sections.len() - 1;
        self.symbols.push(Symbol {
            // (one without a name stands for nothing)
            name: Cow::Borrowed(b"its own"),
            section: Some(number),
            ..Symbol::none()
        });
        number
    }
}

/// Writes into `bytes`, where the reference `r` is, what's added to what it's to.
pub(super) fn add(r: &Relocation, bytes: &mut [u8]) -> Result<(), String> {
    if r.how == R_X86_64_64 {
        bytes[..8].copy_from_slice(&r.plus.to_le_bytes());
        return Ok(());
    }
    // (from the end of the four bytes)
    let plus = if r.how == R_X86_64_PC32 {
        r.plus + 4
    } else {
        r.plus
    };
    let plus = i32::try_from(plus).map_err(|_| "a program of 2 GB")?;
    bytes[..4].copy_from_slice(&plus.to_le_bytes());
    Ok(())
}

impl take::Object<'_> {
    /// The object file. (Its relocations' places have what's added already: [`add`].)
    pub(super) fn write_coff(&self, file: std::fs::File) -> std::io::Result<()> {
        let small = |n: usize| {
            let its = u32::try_from(n);
            its.map_err(|_| std::io::Error::other("an object file of 4 GB"))
        };
        let relocations = |kind: Kind| {
            self.read
                .iter()
                .flat_map(move |t| &t.sections[kind as usize].2)
        };
        // (some parts have no byte: whatever is referred to is there)
        let mut has = self.sizes.map(|size| size > 0);
        for r in SECTIONS.iter().flat_map(|s| relocations(s.0)) {
            if let take::Symbol::Section(kind) = r.to {
                has[kind as usize] = true;
            }
        }
        let sections: Vec<&(Kind, &str, u32)> =
            SECTIONS.iter().filter(|s| has[s.0 as usize]).collect();
        let mut number = [0u32; KINDS.len()];
        sections
            .iter()
            .zip(0..)
            .for_each(|(s, i)| number[s.0 as usize] = i);

        // The symbols: the sections and the functions; then what the program asked for, and what's not here.
        let (mut symbols, mut strings) = (Vec::new(), vec![0u8; 4]);
        let mut put = |name: &[u8], at: u64, section: u32, (sort, class): (u16, u8), instead| {
            let mut its = [0; 18];
            match name.len() {
                0..=8 => its[..name.len()].copy_from_slice(name),
                _ => {
                    its[4..8].copy_from_slice(&small(strings.len())?.to_le_bytes());
                    strings.extend_from_slice(name);
                    strings.push(0);
                }
            }
            its[8..12].copy_from_slice(&small(at as usize)?.to_le_bytes());
            // fits: there are not twenty sections
            its[12..14].copy_from_slice(&(section as u16).to_le_bytes());
            its[14..16].copy_from_slice(&sort.to_le_bytes());
            its[16] = class;
            let number = small(symbols.len());
            symbols.push(its);
            if let Some(instead) = instead {
                let mut said = [0; 18];
                said[..4].copy_from_slice(&u32::to_le_bytes(instead));
                said[4] = WEAK_EXTERN_SEARCH_ALIAS;
                symbols.last_mut().expect("just put there")[17] = 1;
                symbols.push(said);
            }
            number
        };
        for (i, (_, name, _)) in (1..).zip(&sections) {
            put(name.as_bytes(), 0, i, (0, SYM_CLASS_STATIC), None)?;
        }
        let of = |kind: Kind| number[kind as usize] + 1;
        for (at, _, name) in self.read.iter().flat_map(|t| &t.functions) {
            let function = (SYM_FUNCTION, SYM_CLASS_STATIC);
            put(name, *at, of(Kind::Text), function, None)?;
        }
        for (part, named) in self.given {
            let at = self.places[*part as usize] + u64::from(named.at);
            let sort = if named.function { SYM_FUNCTION } else { 0 };
            let kind = self.index.parts[*part as usize].kind;
            put(named.name, at, of(kind), (sort, SYM_CLASS_EXTERNAL), None)?;
        }
        let mut others: FxMap<u32, u32> = FxMap::default();
        for n in &self.names {
            let (name, weak) = self.index.names[*n as usize];
            let number = match weak {
                false => put(name, 0, 0, (0, SYM_CLASS_EXTERNAL), None)?,
                // (where nobody has it, it's 0)
                true => {
                    let zero = put(b"zero", 0, SYM_ABSOLUTE, (0, SYM_CLASS_STATIC), None)?;
                    put(name, 0, 0, (0, SYM_CLASS_WEAK_EXTERNAL), Some(zero))?
                }
            };
            others.insert(*n, number);
        }

        // Where each section's bytes and its relocations go: behind the headers, one after the other.
        let mut at = 20 + 40 * sections.len();
        let mut heads = Vec::with_capacity(at);
        for (kind, name, flags) in &sections {
            let size = self.sizes[*kind as usize] as usize;
            let bytes = if kind.is_empty() { 0 } else { size };
            let count = relocations(*kind).count();
            // (more than a number of 16 bits counts: the first one says how many, itself among them)
            let many = count >= 0xffff;
            let of = self.index.parts.iter().filter(|p| p.kind == *kind);
            let align = of.map(|p| p.align).max().unwrap_or(1);
            if align > 8192 {
                return Err(std::io::Error::other(
                    "a part that lies at a multiple of more than 8192",
                ));
            }
            let mut flags = flags | (align.trailing_zeros() + 1) << 20;
            if many {
                flags |= SCN_LNK_NRELOC_OVFL;
            }
            let mut its = [0; 40];
            let far = format!("/{}", strings.len());
            let short = if name.len() > 8 { &far } else { *name };
            its[..short.len()].copy_from_slice(short.as_bytes());
            if name.len() > 8 {
                strings.extend_from_slice(name.as_bytes());
                strings.push(0);
            }
            its[16..20].copy_from_slice(&small(size)?.to_le_bytes());
            if bytes > 0 {
                its[20..24].copy_from_slice(&small(at)?.to_le_bytes());
            }
            if count > 0 {
                its[24..28].copy_from_slice(&small(at + bytes)?.to_le_bytes());
            }
            // fits: a number below the largest
            its[32..34].copy_from_slice(&(count.min(0xffff) as u16).to_le_bytes());
            its[36..].copy_from_slice(&flags.to_le_bytes());
            heads.extend_from_slice(&its);
            at += bytes + 10 * (count + usize::from(many));
        }
        let mut out = std::io::BufWriter::with_capacity(1 << 20, file);
        out.write_all(&MACHINE.to_le_bytes())?;
        // fits: there are not twenty
        out.write_all(&(sections.len() as u16).to_le_bytes())?;
        for n in [0, small(at)?, small(symbols.len())?, 0] {
            out.write_all(&n.to_le_bytes())?;
        }
        out.write_all(&heads)?;
        for (kind, ..) in sections {
            if !kind.is_empty() {
                self.bytes(*kind, &mut out)?;
            }
            let count = relocations(*kind).count();
            if count >= 0xffff {
                out.write_all(&small(count + 1)?.to_le_bytes())?;
                out.write_all(&[0; 6])?;
            }
            for r in relocations(*kind) {
                let symbol = match r.to {
                    take::Symbol::Section(kind) => number[kind as usize],
                    take::Symbol::Name(n) => others[&n],
                    take::Symbol::End(_) | take::Symbol::At(..) => {
                        return Err(std::io::Error::other("a reference that only Linux has"));
                    }
                };
                let how = match r.how {
                    R_X86_64_64 => REL_AMD64_ADDR64,
                    R_X86_64_PC32 => REL_AMD64_REL32,
                    R_X86_64_DTPOFF32 => REL_AMD64_SECREL,
                    FROM_THE_IMAGE => REL_AMD64_ADDR32NB,
                    how => {
                        return Err(std::io::Error::other(format!(
                            "a relocation of the sort {how}"
                        )));
                    }
                };
                out.write_all(&small(r.at as usize)?.to_le_bytes())?;
                out.write_all(&symbol.to_le_bytes())?;
                out.write_all(&how.to_le_bytes())?;
            }
        }
        symbols.iter().try_for_each(|s| out.write_all(s))?;
        let size = small(strings.len())?;
        strings[..4].copy_from_slice(&size.to_le_bytes());
        out.write_all(&strings)?;
        out.flush()
    }
}

#[cfg(test)]
mod tests;
