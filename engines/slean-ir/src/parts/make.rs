//! spec 035 FR51: the object files that slean's library was linked from, taken apart ([`super`]). This runs once, as a toolchain is built.

use super::*;
use crate::code::{FxMap, FxSet};
use slean_base::concurrency::par_map;
use std::borrow::Cow;
use std::path::PathBuf;

/// What the library is made of.
pub struct Library<'a> {
    /// The object files and archives of its link, in their order. The first definition of a name counts, as a linker has it.
    pub files: &'a [PathBuf],
    /// The names that it gives a program.
    pub given: &'a [String],
    /// Names that the library calls something by, each with the function or variable of the library's that a program has there.
    pub instead: &'a [(&'a str, &'a str)],
    /// The initializers that do nothing, where no object defines them, and the function that does it.
    pub nothing: (&'a [String], &'a str),
    /// The libraries that every host has which links programs, the C library's: they have the names that no part has.
    pub outside: &'a [PathBuf],
    /// zstd's level.
    pub level: i32,
}

/// What came out.
pub struct Made {
    pub parts: usize,
    pub bytes: u64,
}

/// Whether anything in `objects` refers to `name` by a relocation.
fn is_called(objects: &[Object<'_>], name: &str) -> bool {
    objects.iter().any(|object| {
        let is = |raw: &Raw| {
            let symbol = object.symbols.get(raw.symbol);
            symbol.is_some_and(|s| s.name == name.as_bytes())
        };
        (object.sections.iter().flatten()).any(|section| section.refs.iter().any(is))
    })
}

/// One object file, read.
struct Object<'a> {
    name: String,
    /// By the section's number.
    sections: Vec<Option<Section<'a>>>,
    symbols: Vec<Symbol<'a>>,
    /// The sections that go where another object has a group of that name already.
    groups: Vec<(&'a [u8], Vec<usize>)>,
    unwinding: Vec<Section<'a>>,
}

struct Section<'a> {
    kind: Kind,
    align: u64,
    size: u64,
    bytes: &'a [u8],
    /// Whether another section with the same bytes can stand for it.
    merges: bool,
    /// Whether it's there whatever refers to it (Rust's `#[used]`).
    stays: bool,
    refs: Vec<Raw>,
}

/// A relocation as the object file has it.
#[derive(Clone, Copy)]
struct Raw {
    at: u32,
    how: u32,
    symbol: usize,
    plus: i64,
}

struct Symbol<'a> {
    name: &'a [u8],
    /// The section that defines it. `None`: another object does.
    section: Option<usize>,
    at: u64,
    size: u64,
    function: bool,
    local: bool,
    weak: bool,
}

/// What a symbol of an object stands for.
#[derive(Clone, Copy)]
enum Means {
    At(To, i64),
    /// Something in a section that another object's stands for.
    Gone,
}

/// Where the library has a name.
#[derive(Clone, Copy)]
struct Place {
    part: u32,
    at: u32,
    size: u32,
    function: bool,
    weak: bool,
}

/// Makes the file `out` of `library`.
pub fn make(library: &Library<'_>, out: &std::path::Path) -> Result<Made, String> {
    let maps = library.files.iter().map(|file| {
        slean_olean::archive::map_readonly(file)
            .ok_or_else(|| format!("{}: not read", file.display()))
    });
    let maps = maps.collect::<Result<Vec<_>, String>>()?;
    let mut members = Vec::new();
    for (file, bytes) in library.files.iter().zip(&maps) {
        let name = file
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        members_of(&name, bytes, &mut members).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    let (_, first) = members.first().ok_or("a library of no object files")?;
    let processor =
        Processor::of(File(first).half(0x12)?).ok_or("a library for another processor")?;
    let objects = par_map(members.len(), |i| {
        let (name, bytes) = &members[i];
        read(name, bytes, processor).map_err(|e| format!("{name}: {e}"))
    });
    let objects = objects.into_iter().collect::<Result<Vec<_>, String>>()?;
    let whole = Whole::of(&objects, library, processor)?;
    whole.write(library, out)
}

/// The object files in the file `name` with `bytes`: itself, or an archive's members.
fn members_of<'a>(
    name: &str,
    bytes: &'a [u8],
    all: &mut Vec<(String, &'a [u8])>,
) -> Result<(), String> {
    const IS_ELF: &[u8] = b"\x7fELF";
    if bytes.starts_with(IS_ELF) {
        all.push((name.to_string(), bytes));
        return Ok(());
    }
    let archive = object::read::archive::ArchiveFile::parse(bytes).map_err(|e| e.to_string())?;
    for member in archive.members() {
        let member = member.map_err(|e| e.to_string())?;
        let data = member.data(bytes).map_err(|e| e.to_string())?;
        // (Rust's metadata is no object)
        if data.starts_with(IS_ELF) {
            let of = String::from_utf8_lossy(member.name());
            all.push((format!("{name}({of})"), data));
        }
    }
    Ok(())
}

/// Which kind of part a section makes: none where no program has it as it runs.
fn kind_of(name: &[u8], flags: u32, of: u32) -> Result<Option<Kind>, String> {
    if flags & elf::SHF_ALLOC == 0 || of == elf::SHT_NOTE {
        return Ok(None);
    }
    let is = |flag| flags & flag != 0;
    let begins = |with: &[u8]| {
        name.strip_prefix(with)
            .is_some_and(|rest| rest.is_empty() || rest[0] == b'.')
    };
    let empty = of == elf::SHT_NOBITS;
    Ok(Some(if name == b"slean_exports" {
        Kind::Exports
    } else if [elf::SHT_FINI_ARRAY, elf::SHT_PREINIT_ARRAY].contains(&of)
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
    } else if of == elf::SHT_INIT_ARRAY || begins(b".init_array") {
        let kind = Kind::of_an_init(name);
        kind.ok_or_else(|| format!("{}: when does it run?", String::from_utf8_lossy(name)))?
    } else if is(elf::SHF_TLS) {
        if empty { Kind::TBss } else { Kind::TData }
    } else if is(elf::SHF_EXECINSTR) {
        Kind::Text
    } else if empty {
        Kind::Bss
    } else if begins(b".gcc_except_table") {
        Kind::Except
    } else if begins(b".data.rel.ro") {
        Kind::RelRo
    } else if is(elf::SHF_WRITE) {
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
            elf::SHN_XINDEX => self.header(0)?.link,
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

/// Reads one object file.
fn read<'a>(name: &str, data: &'a [u8], of: Processor) -> Result<Object<'a>, String> {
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
                    elf::SHT_NOBITS => &[],
                    _ => file.part(h.at, h.size)?,
                },
                merges: h.flags as u32 & elf::SHF_MERGE != 0,
                stays: h.flags as u32 & elf::SHF_GNU_RETAIN != 0,
                refs: Vec::new(),
            }),
        });
    }
    let (mut symbols, mut groups, mut table) = (Vec::new(), Vec::new(), None);
    for (i, h) in headers.iter().enumerate() {
        match h.sort {
            elf::SHT_REL | elf::SHT_RELA => {
                // (those of what no program has as it runs say nothing: debug data's, or the counts of calls that a build with a profile
                // leaves for the linker, `.llvm.call-graph-profile`, whose relocations have no addends)
                let Some(of) = sections.get_mut(h.info as usize).and_then(Option::as_mut) else {
                    continue;
                };
                if h.sort == elf::SHT_REL {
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
            elf::SHT_SYMTAB => table = Some((i, h)),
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
        .find(|h| h.sort == elf::SHT_SYMTAB_SHNDX && h.link as usize == number);
    let strings = of(table.link)?;
    for (i, at) in (table.at..table.at + table.size).step_by(24).enumerate() {
        let info = file.part(at + 4, 1)?[0];
        let (bind, sort) = (info >> 4, info & 0xf);
        let section = match file.half(at + 6)? {
            elf::SHN_UNDEF => None,
            elf::SHN_XINDEX => {
                let far = far.ok_or("a section's number without its table")?;
                Some(file.word(far.at + 4 * i as u64)? as usize)
            }
            elf::SHN_COMMON => return Err("a variable without a place".into()),
            section => Some(section.into()),
        };
        if sort == elf::STT_GNU_IFUNC {
            return Err("a function that is chosen as the program starts".into());
        }
        symbols.push(Symbol {
            name: file.name(strings, file.word(at)?)?,
            section,
            at: file.long(at + 8)?,
            size: file.long(at + 16)?,
            function: sort == elf::STT_FUNC,
            local: bind == elf::STB_LOCAL,
            weak: bind == elf::STB_WEAK,
        });
    }
    for h in headers.iter().filter(|h| h.sort == elf::SHT_GROUP) {
        let by = symbols
            .get(h.info as usize)
            .ok_or("a group without a name")?;
        let members = (h.at + 4..h.at + h.size)
            .step_by(4)
            .map(|at| Ok(file.word(at)? as usize));
        let members = members.collect::<Result<Vec<_>, String>>()?;
        if file.word(h.at)? & elf::GRP_COMDAT != 0 {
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

/// A part, whole.
struct Part<'a> {
    kind: Kind,
    align: u64,
    size: u64,
    bytes: Cow<'a, [u8]>,
    refs: Vec<Ref>,
    functions: Vec<Named<'a>>,
    unwinding: Vec<Unwinding>,
    /// Parts that are there where this one is, though it doesn't refer to them.
    brings: Vec<u32>,
}

/// All that's in the library.
struct Whole<'a> {
    processor: Processor,
    parts: Vec<Part<'a>>,
    names: Vec<(&'a [u8], bool)>,
    commons: Vec<Unwinding>,
    defined: FxMap<&'a [u8], Place>,
    /// The parts with something's address, by what it is.
    tables: FxMap<(To, i64), u32>,
    /// What each program does as it starts, whatever it uses: Rust's `#[used]` functions of `.init_array`.
    always: Vec<u32>,
    /// The entry that `slean_exports` begins with, which names nothing.
    first: Option<u32>,
}

impl<'a> Whole<'a> {
    fn of(
        objects: &'a [Object<'a>],
        library: &'a Library<'_>,
        processor: Processor,
    ) -> Result<Whole<'a>, String> {
        // The parts' numbers, by object and section.
        let mut whole = Whole {
            processor,
            parts: Vec::new(),
            names: Vec::new(),
            commons: Vec::new(),
            defined: FxMap::default(),
            tables: FxMap::default(),
            always: Vec::new(),
            first: None,
        };
        let mut groups: FxSet<&[u8]> = FxSet::default();
        let mut same: FxMap<(&[u8], u64), u32> = FxMap::default();
        let mut numbers: Vec<Vec<Option<u32>>> = Vec::with_capacity(objects.len());
        for object in objects {
            let mut gone = FxSet::default();
            for (by, members) in &object.groups {
                if !groups.insert(by) {
                    gone.extend(members.iter().copied());
                }
            }
            let mut its = vec![None; object.sections.len()];
            for (i, section) in object.sections.iter().enumerate() {
                let Some(section) = section.as_ref().filter(|_| !gone.contains(&i)) else {
                    continue;
                };
                let next = u32::try_from(whole.parts.len()).map_err(|_| "too many parts")?;
                let number = match section.merges && section.refs.is_empty() {
                    true => *same.entry((section.bytes, section.align)).or_insert(next),
                    false => next,
                };
                its[i] = Some(number);
                if number == next {
                    whole.parts.push(Part {
                        kind: section.kind,
                        align: section.align,
                        size: section.size,
                        bytes: Cow::Borrowed(section.bytes),
                        refs: Vec::new(),
                        functions: Vec::new(),
                        unwinding: Vec::new(),
                        brings: Vec::new(),
                    });
                }
            }
            numbers.push(its);
        }
        whole.define(objects, &numbers)?;
        let place = |whole: &Whole<'_>, name: &str| {
            let place = whole.defined.get(name.as_bytes()).copied();
            place.ok_or_else(|| format!("the library has no `{name}`"))
        };
        for (name, of) in library.instead {
            let its = place(&whole, of)?;
            let has_its_own = whole.defined.insert(name.as_bytes(), its).is_some();
            // (With `--lto` a compiler puts one function into another. A release's programs had slean's whole set-up so, some 60 MB.)
            if has_its_own && !is_called(objects, name) {
                return Err(format!(
                    "nobody calls `{name}` by its name, so a program can't have `{of}` there"
                ));
            }
        }
        let nothing = place(&whole, library.nothing.1)?;
        for name in library.nothing.0 {
            whole.defined.entry(name.as_bytes()).or_insert(nothing);
        }
        let outside = Outside::of(library.outside)?;
        let mut named: FxMap<&[u8], u32> = FxMap::default();
        for (object, its) in objects.iter().zip(&numbers) {
            whole
                .refer(object, its, (&outside, &mut named))
                .map_err(|e| format!("{}: {e}", object.name))?;
        }
        whole.bring(objects, &numbers)?;
        whole.reached(library)
    }

    /// Which part has each name, and the functions' names.
    fn define(
        &mut self,
        objects: &'a [Object<'a>],
        numbers: &[Vec<Option<u32>>],
    ) -> Result<(), String> {
        for (object, its) in objects.iter().zip(numbers) {
            for symbol in &object.symbols {
                let part = symbol.section.and_then(|s| its.get(s).copied().flatten());
                let Some(part) = part else { continue };
                let small = |n: u64| u32::try_from(n).map_err(|_| "a symbol beyond 4 GB");
                let place = Place {
                    part,
                    at: small(symbol.at)?,
                    size: small(symbol.size)?,
                    function: symbol.function,
                    weak: symbol.weak,
                };
                if symbol.function && !symbol.name.is_empty() {
                    self.parts[part as usize].functions.push(Named {
                        at: place.at,
                        size: place.size,
                        function: true,
                        name: symbol.name,
                    });
                }
                if symbol.local {
                    continue;
                }
                let known = self.defined.entry(symbol.name).or_insert(place);
                if known.weak && !place.weak {
                    *known = place;
                }
            }
        }
        Ok(())
    }

    /// What the parts of `object`, `its`, refer to.
    fn refer(
        &mut self,
        object: &'a Object<'a>,
        its: &[Option<u32>],
        (outside, named): (&Outside, &mut FxMap<&'a [u8], u32>),
    ) -> Result<(), String> {
        let mut stand = Vec::with_capacity(object.symbols.len());
        for symbol in &object.symbols {
            let part = |s: usize| its.get(s).copied().flatten();
            let its_own = symbol.section.and_then(part);
            stand.push(
                match (
                    its_own,
                    symbol.local && !symbol.name.is_empty() || symbol.section.is_some(),
                ) {
                    _ if symbol.name.is_empty() && symbol.section.is_none() => Means::Gone,
                    (Some(part), _) if symbol.local => Means::At(To::Part(part), symbol.at as i64),
                    (None, true) if symbol.local => Means::Gone,
                    _ => {
                        let name = symbol.name;
                        // (Rust's archives have the C library's memory and math functions, too, weakly: for systems without one)
                        let its_own = self.defined.get(name);
                        let its_own = its_own.filter(|p| !(p.weak && outside.is_of_c(name)));
                        match (its_own, bound(name)) {
                            (Some(place), _) => {
                                Means::At(To::Part(place.part), i64::from(place.at))
                            }
                            (None, Some(bound)) => Means::At(bound, 0),
                            (None, None) => {
                                if !symbol.weak && !outside.has(name) {
                                    let name = String::from_utf8_lossy(name);
                                    return Err(format!("nobody has `{name}`"));
                                }
                                let next = self.names.len() as u32;
                                let n = *named.entry(symbol.name).or_insert(next);
                                if n == next {
                                    self.names.push((symbol.name, symbol.weak));
                                } else if !symbol.weak {
                                    self.names[n as usize].1 = false;
                                }
                                Means::At(To::Name(n), 0)
                            }
                        }
                    }
                },
            );
        }
        let stands = |raw: &Raw| match stand.get(raw.symbol) {
            Some(Means::At(to, at)) => Some((*to, *at)),
            _ => None,
        };
        for (i, section) in object.sections.iter().enumerate() {
            let (Some(section), Some(part)) = (section, its[i]) else {
                continue;
            };
            let mut bytes = Cow::Borrowed(section.bytes);
            let mut refs = Vec::with_capacity(section.refs.len());
            for raw in &section.refs {
                let to = stands(raw);
                let to = to.ok_or("it refers to a section that another object's stands for")?;
                refs.push(self.reference(raw, to, &mut bytes)?);
            }
            let part = &mut self.parts[part as usize];
            (part.bytes, part.refs) = (bytes, refs);
        }
        let resolved = |raw: &Raw| {
            let (to, at) = stands(raw)?;
            let (at, how, plus) = (raw.at, raw.how, raw.plus + at);
            Some(Ref { at, how, to, plus })
        };
        for section in &object.unwinding {
            self.unwinding(section, &resolved)?;
        }
        Ok(())
    }

    /// The relocation `raw` of a section with `bytes`, which is to what lies at the place `at` in `to`.
    ///
    /// A compiler that doesn't know where a function is has its address read from a table that the linker makes. Here the program has it, so
    /// what reads the table is made to have the address itself, as linkers do where they can (the ABI's `GOTPCRELX`). For the few
    /// instructions that can't, the table's place is a part.
    fn reference(
        &mut self,
        raw: &Raw,
        (to, at): (To, i64),
        bytes: &mut Cow<'a, [u8]>,
    ) -> Result<Ref, String> {
        use elf::*;
        let of = |at: u32, plus| Ref {
            at,
            how: R_X86_64_PC32,
            to,
            plus,
        };
        let plain = Ref {
            how: raw.how,
            ..of(raw.at, raw.plus + at)
        };
        if matches!(to, To::Name(_)) {
            return Ok(plain);
        }
        match raw.how {
            // ARM's processors have the address in two instructions: adrp x, :got:f is adrp x, f
            R_AARCH64_ADR_GOT_PAGE => Ok(Ref {
                how: R_AARCH64_ADR_PREL_PG_HI21,
                ..plain
            }),
            // and ldr y, [x, :got_lo12:f] is add y, x, :lo12:f. (Whatever has a page of the table's reads this name's place there, and that's
            // done anew at each: so all are, or the library isn't made.)
            R_AARCH64_LD64_GOT_LO12_NC => {
                let here = raw.at as usize..raw.at as usize + 4;
                let word = bytes
                    .get(here.clone())
                    .ok_or("a relocation beyond its section")?;
                let word = u32::from_le_bytes(word.try_into().expect("four"));
                let (load, from, into) = (word & 0xffc0_0000, word >> 5 & 31, word & 31);
                // (the number 31 is another register for the two)
                if load != 0xf940_0000 || from == 31 || into == 31 {
                    return Err(format!("{word:#x} reads the linker's table"));
                }
                let add = 0x9100_0000 | from << 5 | into;
                bytes.to_mut()[here].copy_from_slice(&add.to_le_bytes());
                Ok(Ref {
                    how: R_AARCH64_ADD_ABS_LO12_NC,
                    ..plain
                })
            }
            R_X86_64_PLT32 => Ok(of(raw.at, raw.plus + at)),
            R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                let here = raw.at as usize;
                // (its last bytes before the address; a section can begin with it)
                let byte = |before: usize| here.checked_sub(before).map_or(0, |at| bytes[at]);
                match (byte(3) & 0xf8, byte(2), byte(1)) {
                    _ if raw.plus != -4 => {}
                    // call *f@GOTPCREL(%rip) is addr32 call f
                    (_, 0xff, 0x15) => {
                        bytes.to_mut()[here - 2..here].copy_from_slice(&[0x67, 0xe8]);
                        return Ok(of(raw.at, at - 4));
                    }
                    // jmp *f@GOTPCREL(%rip) is jmp f; nop
                    (_, 0xff, 0x25) => {
                        bytes.to_mut()[here - 2] = 0xe9;
                        bytes.to_mut()[here + 3] = 0x90;
                        return Ok(of(raw.at - 1, at - 4));
                    }
                    // mov f@GOTPCREL(%rip), %r is lea f(%rip), %r
                    (0x48, 0x8b, how) if how & 0xc7 == 5 => {
                        bytes.to_mut()[here - 2] = 0x8d;
                        return Ok(of(raw.at, at - 4));
                    }
                    _ => {}
                }
                Ok(Ref {
                    to: To::Part(self.table(to, at)),
                    ..of(raw.at, raw.plus)
                })
            }
            R_X86_64_64
            | R_X86_64_PC32
            | R_X86_64_PC64
            | R_X86_64_TLSGD
            | R_X86_64_TLSLD
            | R_X86_64_DTPOFF32
            | R_X86_64_DTPOFF64
            | R_X86_64_GOTTPOFF
            | R_X86_64_GOTPC32_TLSDESC
            | R_X86_64_TLSDESC_CALL
            | R_AARCH64_ABS64
            | R_AARCH64_PREL64
            | R_AARCH64_PREL32
            | R_AARCH64_ADR_PREL_PG_HI21
            | R_AARCH64_ADD_ABS_LO12_NC
            | R_AARCH64_LDST8_ABS_LO12_NC
            | R_AARCH64_LDST16_ABS_LO12_NC
            | R_AARCH64_LDST32_ABS_LO12_NC
            | R_AARCH64_LDST64_ABS_LO12_NC
            | R_AARCH64_LDST128_ABS_LO12_NC
            | R_AARCH64_JUMP26
            | R_AARCH64_CALL26
            | R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21
            | R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC
            | R_AARCH64_TLSDESC_ADR_PAGE21
            | R_AARCH64_TLSDESC_LD64_LO12
            | R_AARCH64_TLSDESC_ADD_LO12
            | R_AARCH64_TLSDESC_CALL => Ok(plain),
            how => Err(format!("a relocation of the sort {how}")),
        }
    }

    /// A part with the address of what lies at `at` in `to`.
    fn table(&mut self, to: To, at: i64) -> u32 {
        let next = self.parts.len() as u32;
        let known = *self.tables.entry((to, at)).or_insert(next);
        if known == next {
            self.parts.push(Part {
                kind: Kind::RelRo,
                align: 8,
                size: 8,
                bytes: Cow::Borrowed(&[0; 8]),
                refs: vec![Ref {
                    at: 0,
                    how: elf::R_X86_64_64,
                    to,
                    plus: at,
                }],
                functions: Vec::new(),
                unwinding: Vec::new(),
                brings: Vec::new(),
            });
        }
        known
    }

    /// The records of the unwinder's section `of`, each to its function.
    fn unwinding(
        &mut self,
        of: &Section<'a>,
        resolved: &dyn Fn(&Raw) -> Option<Ref>,
    ) -> Result<(), String> {
        let word = |at: usize| {
            let bytes = of.bytes.get(at..at + 4)?;
            Some(u32::from_le_bytes(bytes.try_into().expect("four")) as usize)
        };
        let mut commons: FxMap<usize, Option<u32>> = FxMap::default();
        let (mut at, mut next) = (0, 0);
        while let Some(len) = word(at).filter(|len| *len != 0) {
            let (begin, end) = (at + 8, at + 4 + len);
            let id = word(at + 4).ok_or("a cut record of the unwinder's")?;
            let bytes = of
                .bytes
                .get(begin..end)
                .ok_or("a cut record of the unwinder's")?;
            let from = next;
            while next < of.refs.len() && (of.refs[next].at as usize) < end {
                next += 1;
            }
            let refs = of.refs[from..next].iter().map(|raw| {
                let r = resolved(raw)?;
                let at = r.at.checked_sub(begin as u32)?;
                Some(Ref { at, ..r })
            });
            let refs: Option<Vec<Ref>> = refs.collect();
            if id == 0 {
                let common = refs.map(|refs| {
                    let its = Unwinding {
                        common: 0,
                        bytes: bytes.to_vec(),
                        refs,
                    };
                    let is = |c: &Unwinding| c.bytes == its.bytes && c.refs == its.refs;
                    let known = self.commons.iter().position(is);
                    known.unwrap_or_else(|| {
                        self.commons.push(its);
                        self.commons.len() - 1
                    }) as u32
                });
                commons.insert(at, common);
            } else if let Some(refs) = refs {
                // (one of a function that another object's stands for is left)
                let common = (at + 4)
                    .checked_sub(id)
                    .and_then(|c| commons.get(&c).copied());
                let common = common
                    .flatten()
                    .ok_or("a record of the unwinder's without a common one")?;
                let of_function = refs.first().filter(|r| r.at == 0).map(|r| r.to);
                let Some(To::Part(function)) = of_function else {
                    return Err("a record of the unwinder's without a function".into());
                };
                self.parts[function as usize].unwinding.push(Unwinding {
                    common,
                    bytes: bytes.to_vec(),
                    refs,
                });
            }
            at = end;
        }
        Ok(())
    }

    /// What's there where another part is. An entry of `slean_exports` is one for those who use what it names: the C function, or the
    /// constant's variable. And what a C++ file does as a program starts belongs to its code; what a file of Rust's does, to every
    /// program.
    fn bring(
        &mut self,
        objects: &[Object<'_>],
        numbers: &[Vec<Option<u32>>],
    ) -> Result<(), String> {
        for entry in 0..self.parts.len() {
            if self.parts[entry].kind != Kind::Exports {
                continue;
            }
            let its = &self.parts[entry];
            let named = its.refs.iter().filter_map(|r| {
                let len = its.bytes.get(r.at as usize + 8..r.at as usize + 16)?;
                let len = u64::from_le_bytes(len.try_into().expect("eight")) as usize;
                let To::Part(text) = r.to else { return None };
                let from = usize::try_from(r.plus).ok()?;
                let name = self.parts[text as usize]
                    .bytes
                    .get(from..from.checked_add(len)?)?;
                self.defined.get(name).map(|place| place.part)
            });
            let named: Vec<u32> = named.collect();
            match named[..] {
                [of] => self.parts[of as usize].brings.push(entry as u32),
                [] if self.first.is_none() => self.first = Some(entry as u32),
                _ => {
                    return Err(format!(
                        "an entry of `slean_exports` names {} things",
                        named.len()
                    ));
                }
            }
        }
        for (object, its) in objects.iter().zip(numbers) {
            let numbered = || its.iter().flatten().copied();
            let mut inits = Vec::new();
            for (section, part) in object.sections.iter().zip(its) {
                if let (Some(section), Some(part)) = (section, part)
                    && section.kind.runs_first()
                {
                    match section.stays {
                        true => self.always.push(*part),
                        false => inits.push(*part),
                    }
                }
            }
            if !inits.is_empty() {
                for part in numbered() {
                    self.parts[part as usize].brings.extend(&inits);
                }
            }
        }
        Ok(())
    }

    /// What a part needs: other parts, and names.
    fn needs(&self, part: u32) -> impl Iterator<Item = To> + '_ {
        let part = &self.parts[part as usize];
        let common = |u: &Unwinding| self.commons[u.common as usize].refs.iter();
        let unwinding = part.unwinding.iter();
        let unwinding = unwinding.flat_map(move |u| u.refs.iter().chain(common(u)));
        let refs = part.refs.iter().chain(unwinding).map(|r| r.to);
        // (who walks the entries of `slean_exports` finds its first one there)
        let walks = part.refs.iter().any(|r| matches!(r.to, To::Begin(_)));
        let first = self.first.filter(|_| walks).map(To::Part);
        refs.chain(part.brings.iter().map(|b| To::Part(*b)))
            .chain(first)
    }

    /// The library without what no given name reaches, its parts and names numbered anew.
    fn reached(self, library: &Library<'_>) -> Result<Whole<'a>, String> {
        let mut parts = vec![None; self.parts.len()];
        let mut names = vec![None; self.names.len()];
        let mut next: Vec<u32> = Vec::new();
        for name in library.given {
            let place = self.defined.get(name.as_bytes());
            let place = place.ok_or_else(|| format!("the library has no `{name}`"))?;
            next.push(place.part);
        }
        next.extend(self.first);
        next.extend(&self.always);
        while let Some(part) = next.pop() {
            if parts[part as usize].replace(0).is_some() {
                continue;
            }
            for to in self.needs(part) {
                match to {
                    To::Part(p) if parts[p as usize].is_none() => next.push(p),
                    To::Name(n) => names[n as usize] = Some(0),
                    _ => {}
                }
            }
        }
        let number = |all: &mut Vec<Option<u32>>| {
            let there = all.iter_mut().filter_map(Option::as_mut);
            there.zip(0..).for_each(|(n, i)| *n = i);
        };
        number(&mut parts);
        number(&mut names);
        let to = |to: To| match to {
            To::Part(p) => To::Part(parts[p as usize].expect("reached")),
            To::Name(n) => To::Name(names[n as usize].expect("reached")),
            bound => bound,
        };
        let moved = |refs: Vec<Ref>| -> Vec<Ref> {
            refs.into_iter()
                .map(|r| Ref { to: to(r.to), ..r })
                .collect()
        };
        let there = |of: &[Option<u32>], i: usize| of[i].is_some();
        let mut kept = Vec::new();
        for (i, mut part) in self.parts.into_iter().enumerate() {
            if there(&parts, i) {
                part.refs = moved(part.refs);
                for u in &mut part.unwinding {
                    u.refs = moved(std::mem::take(&mut u.refs));
                }
                part.brings = (part.brings.iter())
                    .map(|b| parts[*b as usize].expect("reached"))
                    .collect();
                part.brings.sort_unstable();
                part.brings.dedup();
                kept.push(part);
            }
        }
        // (a common record that only parts left out go by stays with nothing)
        let known = |r: &Ref| match r.to {
            To::Part(p) => there(&parts, p as usize),
            To::Name(n) => there(&names, n as usize),
            _ => true,
        };
        let commons = self
            .commons
            .into_iter()
            .map(|c| match c.refs.iter().all(known) {
                true => Unwinding {
                    refs: moved(c.refs),
                    ..c
                },
                false => Unwinding {
                    refs: Vec::new(),
                    ..c
                },
            });
        let commons = commons.collect();
        let mut defined = FxMap::default();
        for name in library.given {
            let (name, place) = self
                .defined
                .get_key_value(name.as_bytes())
                .expect("asked above");
            let part = parts[place.part as usize].expect("reached");
            defined.insert(*name, Place { part, ..*place });
        }
        let all = self.names.into_iter().enumerate();
        let names = all
            .filter(|(i, _)| there(&names, *i))
            .map(|(_, n)| n)
            .collect();
        Ok(Whole {
            processor: self.processor,
            parts: kept,
            names,
            commons,
            defined,
            tables: FxMap::default(),
            always: (self.always.iter().filter_map(|p| parts[*p as usize])).collect(),
            first: self.first.and_then(|first| parts[first as usize]),
        })
    }

    /// Writes the file.
    fn write(&self, library: &Library<'_>, out: &std::path::Path) -> Result<Made, String> {
        /// How much of the library a frame has, about.
        const FRAME: usize = 1 << 20;
        let counts = Counts {
            parts: self.parts.len() as u32,
            names: self.names.len() as u32,
        };
        let mut frames = Vec::new();
        let (mut begin, mut held) = (0, 0);
        for (i, part) in self.parts.iter().enumerate() {
            held += part.bytes.len() + 6 * part.refs.len();
            if held >= FRAME || i + 1 == self.parts.len() {
                frames.push(begin..i + 1);
                (begin, held) = (i + 1, 0);
            }
        }
        let packed = |bytes: &[u8]| {
            // (with a checksum: whoever reads it sees that it's damaged)
            let made = (|| {
                let mut pack = zstd::bulk::Compressor::new(library.level)?;
                pack.include_checksum(true)?;
                pack.compress(bytes)
            })();
            Ok::<_, String>((
                made.map_err(|e: std::io::Error| e.to_string())?,
                bytes.len(),
            ))
        };
        let made = par_map(frames.len(), |i| {
            let mut frame = Vec::new();
            for p in frames[i].clone() {
                let part = &self.parts[p];
                if !part.kind.is_empty() {
                    frame.extend_from_slice(&part.bytes);
                }
                put_refs(&mut frame, &part.refs, p as u32, counts);
                put(&mut frame, part.functions.len() as u64);
                part.functions.iter().for_each(|f| put_named(&mut frame, f));
                put(&mut frame, part.unwinding.len() as u64);
                for u in &part.unwinding {
                    put(&mut frame, u64::from(u.common));
                    put_bytes(&mut frame, &u.bytes);
                    put_refs(&mut frame, &u.refs, p as u32, counts);
                }
            }
            packed(&frame)
        });
        let made = made.into_iter().collect::<Result<Vec<_>, String>>()?;
        let mut index = Vec::new();
        put(&mut index, u64::from(self.processor.number()));
        put(&mut index, u64::from(counts.parts));
        put(&mut index, u64::from(counts.names));
        for (name, weak) in &self.names {
            index.push(u8::from(*weak));
            put_bytes(&mut index, name);
        }
        put(&mut index, self.commons.len() as u64);
        for c in &self.commons {
            put_bytes(&mut index, &c.bytes);
            put_refs(&mut index, &c.refs, 0, counts);
        }
        put(&mut index, frames.len() as u64);
        for (parts, (bytes, long)) in frames.iter().zip(&made) {
            put(&mut index, parts.len() as u64);
            put(&mut index, bytes.len() as u64);
            put(&mut index, *long as u64);
        }
        let mut given: Vec<(&&[u8], &Place)> = self.defined.iter().collect();
        given.sort_unstable_by_key(|(name, _)| **name);
        put(&mut index, self.always.len() as u64);
        self.always
            .iter()
            .for_each(|p| put(&mut index, u64::from(*p)));
        put(&mut index, given.len() as u64);
        for (name, place) in given {
            put(&mut index, u64::from(place.part));
            let (at, size, function) = (place.at, place.size, place.function);
            put_named(
                &mut index,
                &Named {
                    at,
                    size,
                    function,
                    name,
                },
            );
        }
        for (p, part) in self.parts.iter().enumerate() {
            index.push(part.kind as u8);
            index.push(part.align.trailing_zeros() as u8);
            put(&mut index, part.size);
            let mut needs: Vec<u32> = self.needs(p as u32).map(|to| counts.number(to)).collect();
            needs.sort_unstable();
            needs.dedup();
            put(&mut index, needs.len() as u64);
            let mut last = p as i64;
            for n in needs {
                put_signed(&mut index, i64::from(n) - last);
                last = i64::from(n);
            }
        }
        let (index, _) = packed(&index)?;
        let mut file = MAGIC.to_vec();
        file.extend_from_slice(&(index.len() as u64).to_le_bytes());
        file.extend_from_slice(&index);
        made.iter()
            .for_each(|(bytes, _)| file.extend_from_slice(bytes));
        std::fs::write(out, &file).map_err(|e| format!("{}: {e}", out.display()))?;
        Ok(Made {
            parts: self.parts.len(),
            bytes: file.len() as u64,
        })
    }
}

/// The begin or the end of a kind's parts, which a linker gives the names `__start_<section>` and `__stop_<section>`.
fn bound(name: &[u8]) -> Option<To> {
    let kind = Kind::Exports as u8;
    match name {
        b"__start_slean_exports" => Some(To::Begin(kind)),
        b"__stop_slean_exports" => Some(To::End(kind)),
        _ => None,
    }
}

/// The names that every host has, each with whether that's by the C library.
struct Outside(FxMap<Vec<u8>, bool>);

impl Outside {
    fn of(libraries: &[PathBuf]) -> Result<Outside, String> {
        use object::read::{Object as _, ObjectSymbol as _};
        // (the linker's own)
        const THE_LINKERS: [&[u8]; 3] = [b"_GLOBAL_OFFSET_TABLE_", b"__dso_handle", b"_DYNAMIC"];
        const OF_C: [&str; 4] = ["libc.", "libm.", "libc_nonshared.", "ld-linux"];
        let of_the_linker = THE_LINKERS.iter().map(|n| (n.to_vec(), false));
        let mut names: FxMap<Vec<u8>, bool> = of_the_linker.collect();
        for library in libraries {
            let why = |e: &dyn std::fmt::Display| format!("{}: {e}", library.display());
            let file_name = library.file_name().unwrap_or_default().to_string_lossy();
            let of_c = OF_C.iter().any(|c| file_name.starts_with(c));
            let mut add = |name: &[u8]| *names.entry(name.to_vec()).or_default() |= of_c;
            let data = std::fs::read(library).map_err(|e| why(&e))?;
            if data.starts_with(b"!<arch>") {
                // (glibc's `libc_nonshared.a` has a few that go into each program: `atexit`)
                let archive = object::read::archive::ArchiveFile::parse(&*data);
                let archive = archive.map_err(|e| why(&e))?;
                let index = archive.symbols().map_err(|e| why(&e))?;
                for s in index.into_iter().flatten() {
                    add(s.map_err(|e| why(&e))?.name());
                }
                continue;
            }
            let file = object::File::parse(&*data).map_err(|e| why(&e))?;
            // (some are functions that the C library chooses by the processor, some a thread's own variables)
            let defined = file.dynamic_symbols().filter(|s| !s.is_undefined());
            defined.filter_map(|s| s.name_bytes().ok()).for_each(add);
        }
        Ok(Outside(names))
    }

    fn has(&self, name: &[u8]) -> bool {
        self.0.contains_key(name)
    }

    /// Whether the C library has `name`.
    fn is_of_c(&self, name: &[u8]) -> bool {
        self.0.get(name) == Some(&true)
    }
}
