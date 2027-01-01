//! spec 035 FR51: the object files that slean's library was linked from, taken apart ([`super`]). This runs once, as a toolchain is built.

use super::first::{First, One};
use super::*;
use crate::code::{FxMap, FxSet};
use slean_base::desks::each;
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
    /// And names that a system's libraries have where no file says it, macOS', each with whether that's the C library.
    pub named: &'a [(String, bool)],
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

/// The bytes of a file, whose numbers have the smallest byte first.
pub(super) struct File<'a>(pub &'a [u8]);

impl<'a> File<'a> {
    pub fn part(&self, at: u64, size: u64) -> Result<&'a [u8], String> {
        let end = at.checked_add(size).ok_or("a cut object file")?;
        let its = self.0.get(at as usize..end as usize);
        its.ok_or_else(|| "a cut object file".into())
    }

    fn number<const N: usize>(&self, at: u64) -> Result<u64, String> {
        let its = self.part(at, N as u64)?;
        Ok(its.iter().rev().fold(0, |n, b| n << 8 | u64::from(*b)))
    }

    pub fn half(&self, at: u64) -> Result<u16, String> {
        self.number::<2>(at).map(|n| n as u16)
    }

    pub fn word(&self, at: u64) -> Result<u32, String> {
        self.number::<4>(at).map(|n| n as u32)
    }

    pub fn long(&self, at: u64) -> Result<u64, String> {
        self.number::<8>(at)
    }

    /// The text at `at`, up to its 0.
    pub fn text(&self, at: u64) -> Result<&'a [u8], String> {
        let from = self.0.get(at as usize..);
        let from = from.ok_or("a name beyond its table")?;
        let len = from.iter().position(|b| *b == 0);
        Ok(&from[..len.ok_or("a name without its end")?])
    }
}

/// One object file, read.
pub(super) struct Object<'a> {
    pub name: String,
    /// By the section's number.
    pub sections: Vec<Option<Section<'a>>>,
    pub symbols: Vec<Symbol<'a>>,
    /// The sections that go where another object has a group of that name already.
    pub groups: Vec<(Cow<'a, [u8]>, Vec<usize>)>,
    pub unwinding: Vec<Section<'a>>,
    /// Sections, each with one that's there where it is, though it doesn't refer to it.
    pub beside: Vec<(usize, usize)>,
}

pub(super) struct Section<'a> {
    pub kind: Kind,
    /// Its place is `lead` more than a multiple of `align`.
    pub align: u64,
    pub lead: u64,
    pub size: u64,
    pub bytes: Cow<'a, [u8]>,
    /// Whether another section with the same bytes can stand for it.
    pub merges: bool,
    /// Whether it's there whatever refers to it (Rust's `#[used]`).
    pub stays: bool,
    pub refs: Vec<Raw>,
}

/// One of the unwinder's records (`.eh_frame`).
pub(super) struct Record<'b> {
    /// Where it lies in its section.
    pub at: usize,
    /// Where the common one lies that it goes by; none for one of those.
    pub goes_by: Option<usize>,
    /// What's in it behind its length and what it goes by.
    pub bytes: &'b [u8],
    pub refs: &'b [Raw],
}

impl Section<'_> {
    /// The unwinder's records that it has, one after the other.
    pub fn records(&self) -> Result<Vec<Record<'_>>, String> {
        let word = |at: usize| {
            let bytes = self.bytes.get(at..at + 4)?;
            Some(u32::from_le_bytes(bytes.try_into().expect("four")) as usize)
        };
        let (mut all, mut at, mut refs) = (Vec::new(), 0, &*self.refs);
        while let Some(len) = word(at).filter(|len| *len != 0) {
            const CUT: &str = "a cut record of the unwinder's";
            let end = at + 4 + len;
            let (its, others) = refs.split_at(refs.partition_point(|r| (r.at as usize) < end));
            let goes_by = match word(at + 4).ok_or(CUT)? {
                0 => None,
                // (how far before it)
                far => Some((at + 4).checked_sub(far).ok_or(CUT)?),
            };
            all.push(Record {
                at,
                goes_by,
                bytes: self.bytes.get(at + 8..end).ok_or(CUT)?,
                refs: its,
            });
            (at, refs) = (end, others);
        }
        Ok(all)
    }
}

/// A relocation as the object file has it.
#[derive(Clone, Copy)]
pub(super) struct Raw {
    pub at: u32,
    pub how: u32,
    pub symbol: usize,
    pub plus: i64,
}

pub(super) struct Symbol<'a> {
    pub name: Cow<'a, [u8]>,
    /// The section that defines it. `None`: another object does.
    pub section: Option<usize>,
    pub at: u64,
    pub size: u64,
    pub function: bool,
    pub local: bool,
    /// Whether another file's goes before it, and nothing is lacking where nobody has it.
    pub weak: bool,
    /// Whether another file that has one of this name has the same, as of C++'s inline functions.
    pub shared: bool,
}

impl Object<'_> {
    /// One with nothing in it.
    pub fn empty(name: &str) -> Self {
        Object {
            name: name.to_string(),
            sections: Vec::new(),
            symbols: Vec::new(),
            groups: Vec::new(),
            unwinding: Vec::new(),
            beside: Vec::new(),
        }
    }
}

impl Symbol<'_> {
    /// One of the file's own, without a name, that stands for nothing.
    pub fn none() -> Self {
        Symbol {
            name: Cow::Borrowed(&[]),
            section: None,
            at: 0,
            size: 0,
            function: false,
            local: true,
            weak: false,
            shared: false,
        }
    }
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
pub(super) struct Place {
    part: u32,
    at: u32,
    size: u32,
    function: bool,
    weak: bool,
    /// Whether another file that has the name has the same.
    pub shared: bool,
    /// The number of the file that has it.
    pub of: u32,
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
    let system = system_of(first)?.ok_or("a library for another processor")?;
    let is_import = |(_, bytes): &(String, &[u8])| coff::is(bytes) == Some(coff::Is::Import);
    let (imports, members): (Vec<_>, Vec<_>) = members.into_iter().partition(is_import);
    let objects = each(members.len(), |i| {
        let (name, bytes) = &members[i];
        let read = match system {
            System::LinuxX86 | System::LinuxArm => elf::read(name, bytes, system),
            System::WindowsX86 => coff::read(name, bytes),
            System::MacX86 | System::MacArm => macho::read(name, bytes, system),
        };
        read.map_err(|e| format!("{name}: {e}"))
    });
    let mut objects = objects.into_iter().collect::<Result<Vec<_>, String>>()?;
    if !imports.is_empty() {
        let read = imports
            .into_iter()
            .map(|(name, bytes)| coff::import(bytes).map_err(|e| format!("{name}: {e}")));
        objects.push(coff::imports(read.collect::<Result<Vec<_>, _>>()?));
    }
    let whole = Whole::of(&objects, library, system)?;
    whole.write(library, out)
}

/// The object files in the file `name` with `bytes`: itself, or an archive's members.
fn members_of<'a>(
    name: &str,
    bytes: &'a [u8],
    all: &mut Vec<(String, &'a [u8])>,
) -> Result<(), String> {
    let is_object = |bytes: &[u8]| {
        elf::is(bytes) || coff::is(bytes).is_some() || macho::system(bytes).is_some()
    };
    if is_object(bytes) {
        all.push((name.to_string(), bytes));
        return Ok(());
    }
    let archive = object::read::archive::ArchiveFile::parse(bytes).map_err(|e| e.to_string())?;
    for member in archive.members() {
        let member = member.map_err(|e| e.to_string())?;
        let data = member.data(bytes).map_err(|e| e.to_string())?;
        // (Rust's metadata is no object)
        if is_object(data) {
            let of = String::from_utf8_lossy(member.name());
            all.push((format!("{name}({of})"), data));
        }
    }
    Ok(())
}

/// A part, whole.
struct Part<'a> {
    kind: Kind,
    align: u64,
    lead: u64,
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
    system: System,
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
    /// Names that nobody has, each with a file that asks for it.
    lacks: FxMap<u32, &'a str>,
}

impl<'a> Whole<'a> {
    fn of(
        objects: &'a [Object<'a>],
        library: &'a Library<'_>,
        system: System,
    ) -> Result<Whole<'a>, String> {
        // The parts' numbers, by object and section.
        let mut whole = Whole {
            system,
            parts: Vec::new(),
            names: Vec::new(),
            commons: Vec::new(),
            defined: FxMap::default(),
            tables: FxMap::default(),
            always: Vec::new(),
            first: None,
            lacks: FxMap::default(),
        };
        let mut groups: FxSet<&[u8]> = FxSet::default();
        let mut same: FxMap<(&[u8], u64), u32> = FxMap::default();
        let mut numbers: Vec<Vec<Option<u32>>> = Vec::with_capacity(objects.len());
        for object in objects {
            let mut gone = FxSet::default();
            for (by, members) in &object.groups {
                if !groups.insert(&**by) {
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
                    true => *same.entry((&section.bytes, section.align)).or_insert(next),
                    false => next,
                };
                its[i] = Some(number);
                if number == next {
                    whole.parts.push(Part {
                        kind: section.kind,
                        align: section.align,
                        lead: section.lead,
                        size: section.size,
                        bytes: Cow::Borrowed(&section.bytes),
                        refs: Vec::new(),
                        functions: Vec::new(),
                        unwinding: Vec::new(),
                        brings: Vec::new(),
                    });
                }
            }
            for (of, it) in &object.beside {
                if let (Some(of), Some(it)) = (its[*of], its[*it]) {
                    whole.parts[of as usize].brings.push(it);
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
        let outside = Outside::of(library.outside, library.named)?;
        let mut named: FxMap<&[u8], u32> = FxMap::default();
        let files = (0..).zip(objects.iter().zip(&numbers));
        let files = files.map(|(number, (object, parts))| One {
            number,
            object,
            parts,
        });
        let first = First::of(files.clone());
        for file in files {
            whole
                .refer(file, &first, (&outside, &mut named))
                .map_err(|e| format!("{}: {e}", file.object.name))?;
        }
        // (a name that's given is one that a program asks for)
        for name in library.given {
            if let Some(place) = whole.defined.get(name.as_bytes()) {
                let its = &mut whole.parts[place.part as usize];
                its.brings.extend(first.with(place));
            }
        }
        whole.always = first.always;
        whole.bring()?;
        whole.reached(library)
    }

    /// Which part has each name, and the functions' names.
    fn define(
        &mut self,
        objects: &'a [Object<'a>],
        numbers: &[Vec<Option<u32>>],
    ) -> Result<(), String> {
        for (of, (object, its)) in (0..).zip(objects.iter().zip(numbers)) {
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
                    shared: symbol.shared,
                    of,
                };
                if symbol.function && !symbol.name.is_empty() {
                    self.parts[part as usize].functions.push(Named {
                        at: place.at,
                        size: place.size,
                        function: true,
                        name: &symbol.name,
                    });
                }
                if symbol.local {
                    continue;
                }
                let known = self.defined.entry(&symbol.name).or_insert(place);
                if known.weak && !place.weak {
                    *known = place;
                }
            }
        }
        Ok(())
    }

    /// What the parts of `file` refer to.
    fn refer(
        &mut self,
        file: One<'a, '_>,
        first: &First,
        (outside, named): (&Outside, &mut FxMap<&'a [u8], u32>),
    ) -> Result<(), String> {
        let (object, its) = (file.object, file.parts);
        // (Rust's archives have the C library's memory and math functions, too, weakly: for systems without one)
        let defined = &self.defined;
        let defined = |name: &[u8]| {
            let place = defined.get(name);
            place
                .filter(|p| !(p.weak && outside.is_of_c(name)))
                .copied()
        };
        let besides = first.besides(object)?;
        let comes = |symbol| first.comes(file, &besides, symbol, &defined);
        let comes: Vec<Vec<u32>> = (0..object.symbols.len()).map(comes).collect();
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
                        let name: &'a [u8] = &symbol.name;
                        match (
                            defined(name),
                            elf::bound(name).or_else(|| macho::bound(name)),
                        ) {
                            (Some(place), _) => {
                                Means::At(To::Part(place.part), i64::from(place.at))
                            }
                            (None, Some(bound)) => Means::At(bound, 0),
                            (None, None) => {
                                let next = self.names.len() as u32;
                                let n = *named.entry(name).or_insert(next);
                                if !symbol.weak && !outside.has(name) {
                                    self.lacks.entry(n).or_insert(&object.name);
                                }
                                if n == next {
                                    self.names.push((name, symbol.weak));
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
        // (with what comes along)
        let stands = |raw: &Raw| match stand.get(raw.symbol) {
            Some(Means::At(to, at)) => Some(((*to, *at), &comes[raw.symbol])),
            _ => None,
        };
        for (i, section) in object.sections.iter().enumerate() {
            let (Some(section), Some(part)) = (section, its[i]) else {
                continue;
            };
            let mut bytes: Cow<'a, [u8]> = Cow::Borrowed(&section.bytes);
            let mut refs = Vec::with_capacity(section.refs.len());
            let mut along = Vec::new();
            for raw in &section.refs {
                let to = stands(raw);
                let (to, comes) =
                    to.ok_or("it refers to a section that another object's stands for")?;
                refs.push(self.reference(raw, to, &mut bytes)?);
                along.extend(comes);
            }
            let part = &mut self.parts[part as usize];
            (part.bytes, part.refs) = (bytes, refs);
            part.brings.append(&mut along);
        }
        let resolved = |raw: &Raw| {
            let ((to, at), comes) = stands(raw)?;
            let (at, how, plus) = (raw.at, raw.how, raw.plus + at);
            Some((Ref { at, how, to, plus }, &**comes))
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
            coff::FROM_THE_IMAGE
            | macho::VARIABLE_PAGE
            | macho::VARIABLE_IN_PAGE
            | macho::VARIABLE_PC32
            | macho::DISTANCE_IN_4
            | macho::DISTANCE_TO_WHOSE
            | R_X86_64_64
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
                lead: 0,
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

    /// The records of the unwinder's section `of`, each to its function. `resolved`: what a relocation there refers to, and what comes along.
    fn unwinding<'b>(
        &mut self,
        of: &Section<'a>,
        resolved: &dyn Fn(&Raw) -> Option<(Ref, &'b [u32])>,
    ) -> Result<(), String> {
        let mut commons: FxMap<usize, Option<(u32, Vec<u32>)>> = FxMap::default();
        for record in of.records()? {
            let (begin, bytes) = (record.at + 8, record.bytes);
            let mut along = Vec::new();
            let refs = record.refs.iter().map(|raw| {
                let (r, comes) = resolved(raw)?;
                let at = r.at.checked_sub(begin as u32)?;
                along.extend(comes);
                Some(Ref { at, ..r })
            });
            let refs: Option<Vec<Ref>> = refs.collect();
            let Some(goes_by) = record.goes_by else {
                let common = refs.map(|refs| {
                    let its = Unwinding {
                        common: 0,
                        bytes: bytes.to_vec(),
                        refs,
                    };
                    let is = |c: &Unwinding| c.bytes == its.bytes && c.refs == its.refs;
                    let known = self.commons.iter().position(is);
                    let number = known.unwrap_or_else(|| {
                        self.commons.push(its);
                        self.commons.len() - 1
                    });
                    (number as u32, along)
                });
                commons.insert(record.at, common);
                continue;
            };
            // (one of a function that another object's stands for is left)
            if let Some(refs) = refs {
                let common = commons.get(&goes_by).and_then(Option::as_ref);
                let (common, with_it) =
                    common.ok_or("a record of the unwinder's without a common one")?;
                let of_function = refs.first().filter(|r| r.at == 0).map(|r| r.to);
                let Some(To::Part(function)) = of_function else {
                    return Err("a record of the unwinder's without a function".into());
                };
                let function = &mut self.parts[function as usize];
                function.brings.extend(along.iter().chain(with_it));
                function.unwinding.push(Unwinding {
                    common: *common,
                    bytes: bytes.to_vec(),
                    refs,
                });
            }
        }
        Ok(())
    }

    /// An entry of `slean_exports` is there where that is which it names: the C function, or the constant's variable.
    fn bring(&mut self) -> Result<(), String> {
        for entry in 0..self.parts.len() {
            if self.parts[entry].kind != Kind::Exports {
                continue;
            }
            // (Windows' list has a pointer to each)
            let there = self.parts[entry].refs.first().map(|r| (r.to, r.plus));
            let its = match there {
                Some((To::Part(its), 0)) if self.system == System::WindowsX86 => its as usize,
                _ if self.system == System::WindowsX86 => {
                    return Err("an entry of `.slexp` that leads to none".into());
                }
                _ => entry,
            };
            let its = &self.parts[its];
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
        let mut lacks = self.lacks.iter();
        if let Some((n, object)) = lacks.find(|(n, _)| names[**n as usize].is_some()) {
            let name = String::from_utf8_lossy(self.names[*n as usize].0);
            return Err(format!("{object}: nobody has `{name}`"));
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
            system: self.system,
            parts: kept,
            names,
            commons,
            defined,
            tables: FxMap::default(),
            always: (self.always.iter().filter_map(|p| parts[*p as usize])).collect(),
            first: self.first.and_then(|first| parts[first as usize]),
            lacks: FxMap::default(),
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
        let made = each(frames.len(), |i| {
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
        put(&mut index, u64::from(self.system.number()));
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
            // (one byte where its place is a multiple of the alignment, as nearly everywhere)
            put(
                &mut index,
                part.lead << 6 | u64::from(part.align.trailing_zeros()),
            );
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

/// The names that every host has, each with whether that's by the C library.
struct Outside(FxMap<Vec<u8>, bool>);

impl Outside {
    fn of(libraries: &[PathBuf], named: &[(String, bool)]) -> Result<Outside, String> {
        use object::read::{Object as _, ObjectSymbol as _};
        // (the linker's own)
        const THE_LINKERS: [&[u8]; 3] = [b"_GLOBAL_OFFSET_TABLE_", b"__dso_handle", b"_DYNAMIC"];
        const OF_C: [&str; 4] = ["libc.", "libm.", "libc_nonshared.", "ld-linux"];
        let of_the_linker = THE_LINKERS.iter().map(|n| (n.to_vec(), false));
        let named = named
            .iter()
            .map(|(n, of_c)| (n.clone().into_bytes(), *of_c));
        let mut names: FxMap<Vec<u8>, bool> = of_the_linker.chain(named).collect();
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

/// The system whose object file `data` is; `None`: one that has no library in parts.
fn system_of(data: &[u8]) -> Result<Option<System>, String> {
    let windows = coff::is(data).map(|_| System::WindowsX86);
    match windows.or_else(|| macho::system(data)) {
        Some(system) => Ok(Some(system)),
        None => elf::system(data),
    }
}
