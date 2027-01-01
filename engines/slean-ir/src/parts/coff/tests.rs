//! Libraries of Windows' object files in parts. The files are made here by hand and the object that comes out is linked here, by `object`'s reader, so these
//! run on every system. What a program does with them on Windows: `xtask lake-slean-check`, step 170.

use crate::parts::{FILE, make, take};
use object::read::{Object as _, ObjectSection as _, ObjectSymbol as _};
use std::collections::BTreeMap;
use std::path::PathBuf;

const CODE: u32 = 0x6050_0020;
const READ: u32 = 0x4040_0040;
const WRITE: u32 = 0xc040_0040;
const ONCE: u32 = 0x1000;
const ADDR64: u16 = 1;
const ADDR32NB: u16 = 3;
const REL32: u16 = 4;
const REL32_3: u16 = 7;
const SECREL: u16 = 11;

/// A symbol without its name: its place, its section (0: another file's), whether it's a function, its class, and what's said beside it.
type Said = (u32, u32, bool, u8, Option<Beside>);

/// What's said beside a symbol.
#[derive(Clone, Copy)]
enum Beside {
    /// Of a section's own: how a linker chooses between several, and with which section it goes.
    Chosen(u8, u32),
    /// Of a weak name: the symbol that it stands for.
    Weak(usize),
}

/// An object file, as a compiler writes it: each thing that a program has is a section with a symbol.
#[derive(Default)]
struct Made {
    /// The name, the flags, the bytes, and the references: where, to which symbol, how.
    sections: Vec<(String, u32, Vec<u8>, Vec<(u32, usize, u16)>)>,
    symbols: Vec<(String, Said)>,
}

/// What a section starts with, by which it's known wherever it lies.
fn begin(id: u8) -> Vec<u8> {
    vec![id; 8]
}

impl Made {
    /// The number of the symbol `name`, which another file or a later thing has unless it's there.
    fn to(&mut self, name: &str) -> usize {
        let known = self.symbols.iter().position(|s| s.0 == name);
        known.unwrap_or_else(|| {
            self.symbols.push((name.into(), (0, 0, false, 2, None)));
            self.symbols.len() - 1
        })
    }

    /// Adds a section with these references behind its first bytes, eight bytes for each: how, to what, and what's added in its place.
    fn section(&mut self, name: &str, flags: u32, id: u8, refs: &[(u16, &str, i64)]) -> u32 {
        let (mut bytes, mut all) = (begin(id), Vec::new());
        for (how, to, plus) in refs {
            all.push((bytes.len() as u32, self.to(to), *how));
            match *how {
                ADDR64 => bytes.extend(plus.to_le_bytes()),
                _ => bytes.extend([(*plus as i32).to_le_bytes(), [0; 4]].concat()),
            }
        }
        self.sections.push((name.into(), flags, bytes, all));
        self.sections.len() as u32
    }

    /// The symbol `name` at `at` in `section`.
    fn is(&mut self, name: &str, (at, section): (u32, u32), function: bool, class: u8) {
        let i = self.to(name);
        self.symbols[i].1 = (at, section, function, class, None);
    }

    /// A thing that others know by its name.
    fn thing(&mut self, name: &str, of: &str, flags: u32, id: u8, refs: &[(u16, &str, i64)]) {
        let section = self.section(of, flags, id, refs);
        if flags & ONCE != 0 {
            self.own_symbol(section, 2, 0);
        }
        self.is(name, (0, section), flags & 0x20 != 0, 2);
    }

    /// The symbol of the section itself, which says how a linker chooses between several, and with which section it goes.
    fn own_symbol(&mut self, section: u32, selection: u8, with: u32) {
        let name = self.sections[section as usize - 1].0.clone();
        let said = Some(Beside::Chosen(selection, with));
        self.symbols.push((name, (0, section, false, 3, said)));
    }

    /// The file's bytes, `big`: in the form for more sections than 16 bits count.
    fn bytes(&self, big: bool) -> Vec<u8> {
        // (a section's own symbol is before the one that others know it by)
        let is_a_sections = |i: &usize| matches!(self.symbols[*i].1.4, Some(Beside::Chosen(..)));
        let all = 0..self.symbols.len();
        let (mut order, others): (Vec<usize>, Vec<usize>) = all.partition(is_a_sections);
        order.extend(others);
        let (mut numbers, mut next) = (vec![0u32; order.len()], 0u32);
        for i in &order {
            numbers[*i] = next;
            next += 1 + u32::from(self.symbols[*i].1.4.is_some());
        }
        let head = if big { 56 } else { 20 };
        let mut at = head + 40 * self.sections.len();
        let (mut heads, mut rest, mut strings) = (Vec::new(), Vec::new(), vec![0u8; 4]);
        let mut far = |name: &str| {
            let at = strings.len();
            strings.extend(name.bytes().chain([0]));
            at
        };
        for (name, flags, bytes, refs) in &self.sections {
            let mut its = [0u8; 40];
            let short = if name.len() > 8 {
                format!("/{}", far(name))
            } else {
                name.clone()
            };
            its[..short.len()].copy_from_slice(short.as_bytes());
            its[16..20].copy_from_slice(&(bytes.len() as u32).to_le_bytes());
            its[20..24].copy_from_slice(&(at as u32).to_le_bytes());
            its[24..28].copy_from_slice(&((at + bytes.len()) as u32).to_le_bytes());
            let many = refs.len() >= 0xffff;
            its[32..34].copy_from_slice(&(refs.len().min(0xffff) as u16).to_le_bytes());
            let flags = if many { flags | 0x0100_0000 } else { *flags };
            its[36..].copy_from_slice(&flags.to_le_bytes());
            heads.extend(its);
            rest.extend(bytes);
            if many {
                rest.extend((refs.len() as u32 + 1).to_le_bytes());
                rest.extend([0; 6]);
            }
            for (place, to, how) in refs {
                rest.extend(place.to_le_bytes());
                rest.extend(numbers[*to].to_le_bytes());
                rest.extend(how.to_le_bytes());
            }
            at = head + 40 * self.sections.len() + rest.len();
        }
        for i in order {
            let (name, (place, section, function, class, said)) = &self.symbols[i];
            let mut its = [0u8; 8];
            match name.len() {
                0..=8 => its[..name.len()].copy_from_slice(name.as_bytes()),
                _ => its[4..].copy_from_slice(&(far(name) as u32).to_le_bytes()),
            }
            rest.extend(its);
            rest.extend(place.to_le_bytes());
            let number = section.to_le_bytes();
            rest.extend(if big { &number[..] } else { &number[..2] });
            rest.extend(if *function { 0x20u16 } else { 0 }.to_le_bytes());
            rest.extend([*class, u8::from(said.is_some())]);
            if let Some(beside) = said {
                let mut said = [0u8; 20];
                match beside {
                    Beside::Chosen(selection, with) => {
                        let [a, b, c, d] = with.to_le_bytes();
                        said[12..17].copy_from_slice(&[a, b, *selection, 0, c]);
                        said[17] = d;
                    }
                    Beside::Weak(instead) => {
                        said[..4].copy_from_slice(&numbers[*instead].to_le_bytes());
                        said[4] = 3;
                    }
                }
                rest.extend(&said[..if big { 20 } else { 18 }]);
            }
        }
        let size = strings.len() as u32;
        strings[..4].copy_from_slice(&size.to_le_bytes());
        let (table, count) = ((at as u32).to_le_bytes(), next.to_le_bytes());
        let sections = (self.sections.len() as u32).to_le_bytes();
        let first = if big {
            let class = *b"\xc7\xa1\xba\xd1\xee\xba\xa9\x4b\xaf\x20\xfa\xf6\x6a\xa4\xdc\xb8";
            [
                &[0, 0, 0xff, 0xff, 2, 0, 0x64, 0x86, 0, 0, 0, 0][..],
                &class,
                &[0; 16],
                &sections,
                &table,
                &count,
            ]
            .concat()
        } else {
            [
                &[0x64, 0x86][..],
                &sections[..2],
                &[0; 4],
                &table,
                &count,
                &[0; 4],
            ]
            .concat()
        };
        [first, heads, rest, strings].concat()
    }
}

/// A member of an import library: which DLL has a name.
fn import(name: &str, library: &str, sort: u16, number: u16) -> Vec<u8> {
    let names = [name.as_bytes(), b"\0", library.as_bytes(), b"\0"].concat();
    let size = (names.len() as u32).to_le_bytes();
    let head = [
        &[0, 0, 0xff, 0xff, 0, 0, 0x64, 0x86, 0, 0, 0, 0][..],
        &size,
        &number.to_le_bytes(),
        &sort.to_le_bytes(),
    ];
    [head.concat(), names].concat()
}

struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The library of the files `files`, which gives `given`; then the object of what `wanted` reach in it, linked.
fn linked(name: &str, files: &[Vec<u8>], given: &[&str], wanted: &[&str]) -> Result<Image, String> {
    let dir = Dir(std::env::temp_dir().join(format!("slean-coff-{name}-{}", std::process::id())));
    std::fs::create_dir_all(&dir.0).unwrap();
    // (every library has the two)
    let mut always = Made::default();
    always.thing("nothing", ".text$nothing", CODE | ONCE, 0xf0, &[]);
    always.thing("set_up", ".text$set_up", CODE | ONCE, 0xf1, &[]);
    let mut all = Vec::new();
    for (i, bytes) in files.iter().chain([&always.bytes(false)]).enumerate() {
        let file = dir.0.join(format!("{i}.o"));
        std::fs::write(&file, bytes).unwrap();
        all.push(file);
    }
    let given: Vec<String> = given.iter().map(|g| g.to_string()).collect();
    let library = make::Library {
        files: &all,
        given: &given,
        instead: &[("its_set_up", "set_up")],
        nothing: (&[], "nothing"),
        outside: &[],
        named: &[],
        level: 1,
    };
    make::make(&library, &dir.0.join(FILE))?;
    let library = take::Library::of(&dir.0)?.expect("just made");
    let object = dir.0.join("taken.o");
    let wanted = wanted.iter().map(|w| w.to_string()).collect();
    library.parts().take(&wanted, &object)?;
    Ok(Image::of(&std::fs::read(&object).unwrap()))
}

/// Where the program lies in memory.
const BASE: u64 = 0x1_4000_0000;

/// A program that a linker made of one object file: its bytes from [`BASE`] on, and where its names are.
struct Image {
    bytes: Vec<u8>,
    names: BTreeMap<String, u64>,
    /// Where each section begins and ends, by its name in the file.
    sections: BTreeMap<String, (u64, u64)>,
}

impl Image {
    fn of(data: &[u8]) -> Image {
        let file = object::File::parse(data).unwrap();
        let mut order: Vec<_> = file.sections().collect();
        order.sort_by_key(|s| s.name().unwrap().to_string());
        let mut bytes = vec![0u8; 0x1000];
        let (mut sections, mut at) = (BTreeMap::new(), BTreeMap::new());
        for s in &order {
            bytes.resize(bytes.len().next_multiple_of(s.align() as usize), 0);
            let begin = bytes.len() as u64;
            // (a section without bytes in the file is zeros)
            bytes.extend(s.data().unwrap());
            bytes.resize((begin + s.size()) as usize, 0);
            at.insert(s.index().0, begin);
            sections.insert(s.name().unwrap().to_string(), (begin, begin + s.size()));
        }
        let place = |s: &object::Symbol<'_, '_>| Some(at[&s.section_index()?.0] + s.address());
        let mut names = BTreeMap::new();
        for s in file.symbols().filter(|s| s.is_global()) {
            // (a weak name that nobody has has no place)
            let Some(place) = place(&s) else { continue };
            let known = names.insert(s.name().unwrap().to_string(), place);
            assert!(known.is_none(), "{:?} twice", s.name());
        }
        for s in &order {
            for (offset, r) in s.relocations() {
                let object::RelocationTarget::Symbol(to) = r.target() else {
                    panic!("a relocation to no symbol")
                };
                let to = file.symbol_by_index(to).unwrap();
                let object::RelocationFlags::Coff { typ } = r.flags() else {
                    panic!("another system's relocation")
                };
                let typ = typ.0;
                let (from, to) = (at[&s.index().0] + offset, place(&to));
                let tls = sections.get(".tls$").map_or(0, |s| s.0);
                let here = from as usize;
                if typ == ADDR64 {
                    let added = u64::from_le_bytes(bytes[here..here + 8].try_into().unwrap());
                    let its = to.map_or(0, |to| BASE + to).wrapping_add(added);
                    bytes[here..here + 8].copy_from_slice(&its.to_le_bytes());
                    continue;
                }
                let added = i32::from_le_bytes(bytes[here..here + 4].try_into().unwrap());
                let to = to.expect("a place") as i64 + i64::from(added);
                let its = match typ {
                    ADDR32NB => to,
                    REL32 => to - from as i64 - 4,
                    SECREL => to - tls as i64,
                    _ => panic!("a relocation of the sort {typ}"),
                };
                bytes[here..here + 4].copy_from_slice(&(its as i32).to_le_bytes());
            }
        }
        Image {
            bytes,
            names,
            sections,
        }
    }

    fn number(&self, at: u64) -> i64 {
        i32::from_le_bytes(self.bytes[at as usize..at as usize + 4].try_into().unwrap()).into()
    }

    /// The address in the 8 bytes at `at`, from the program's begin.
    fn address(&self, at: u64) -> Option<u64> {
        let its = u64::from_le_bytes(self.bytes[at as usize..at as usize + 8].try_into().unwrap());
        its.checked_sub(BASE)
    }

    /// Where the `i`th reference leads of the thing at `at`, by the way `how`.
    fn leads(&self, at: u64, i: u64, how: u16) -> u64 {
        let from = at + 8 + 8 * i;
        let to = match how {
            ADDR64 => return self.address(from).expect("an address"),
            ADDR32NB => self.number(from),
            REL32 => from as i64 + 4 + self.number(from),
            // (three bytes more behind it)
            REL32_3 => from as i64 + 7 + self.number(from),
            _ => self.sections[".tls$"].0 as i64 + self.number(from),
        };
        to as u64
    }

    /// Whose the thing at `at` is: what it begins with.
    fn id(&self, at: u64) -> u8 {
        let its = &self.bytes[at as usize..at as usize + 8];
        assert!(
            its.iter().all(|b| *b == its[0]),
            "in the middle of something: {its:x?}"
        );
        its[0]
    }

    /// How many things begin with `id`.
    fn count(&self, id: u8) -> usize {
        self.bytes
            .windows(8)
            .filter(|w| **w == begin(id)[..])
            .count()
    }

    /// The text at `at`, up to its 0.
    fn text(&self, at: u64) -> String {
        let its = self.bytes[at as usize..].split(|b| *b == 0).next().unwrap();
        String::from_utf8_lossy(its).into_owned()
    }
}

/// spec 035 FR51: on Windows, too, what a name reaches is there, by a call, an address, the distance from the program's begin or a thread's own variable, with what's added
/// to each, and what nothing reaches isn't. Both forms of an object file, the one with more sections than 16 bits count.
#[test]
fn a_program_for_windows_gets_what_it_reaches_and_no_more() {
    for big in [false, true] {
        let mut first = Made::default();
        let refs = [
            (REL32, "counted", 0),
            (REL32_3, "table", 8),
            (SECREL, "here", 8),
            (REL32, "zeros", 16),
            (REL32, "its_set_up", 0),
        ];
        first.thing("start", ".text$start", CODE | ONCE, 1, &refs);
        first.thing(
            "unused",
            ".text$unused",
            CODE | ONCE,
            2,
            &[(REL32, "start", 0)],
        );
        first.thing(
            "table",
            ".rdata$table",
            READ | ONCE,
            3,
            &[(ADDR64, "by_its_address", 0), (ADDR64, "counted", 8)],
        );
        first.thing("here", ".tls$here", WRITE | ONCE, 4, &[]);
        // two that nobody names, each of which goes with a function
        for (id, with) in [(10, 1), (11, 2)] {
            let beside = first.section(".rdata", READ | ONCE, id, &[]);
            first.own_symbol(beside, 5, with);
        }
        // the unwinder's: where the function begins and ends, and the record, which names a function as well
        first.section(
            ".xdata$start",
            READ | ONCE,
            5,
            &[(ADDR32NB, "personality", 0)],
        );
        let record = first.sections.len() as u32;
        first.own_symbol(record, 2, 0);
        first.is("record", (0, record), false, 3);
        let (start, record) = (first.to("start"), first.to("record"));
        let ends = [0u32, 48, 8].map(u32::to_le_bytes).concat();
        let its = vec![
            (0, start, ADDR32NB),
            (4, start, ADDR32NB),
            (8, record, ADDR32NB),
        ];
        first
            .sections
            .push((".pdata$start".into(), READ | ONCE, ends, its));
        let mut second = Made::default();
        second.thing("counted", ".text", CODE, 6, &[]);
        second.thing(
            "by_its_address",
            ".text$by_its_address",
            CODE | ONCE,
            7,
            &[],
        );
        second.thing("personality", ".text$personality", CODE | ONCE, 8, &[]);
        second.thing(
            "nobody_calls_it",
            ".text$nobody_calls_it",
            CODE | ONCE,
            9,
            &[],
        );
        second
            .sections
            .push((".bss$zeros".into(), 0xc040_0080, vec![0; 64], Vec::new()));
        let zeros = second.sections.len() as u32;
        second.is("zeros", (0, zeros), false, 2);
        let files = [first.bytes(big), second.bytes(big)];
        let has = linked("reaches", &files, &["start", "unused"], &["start"]).unwrap();
        assert_eq!(has.names.keys().collect::<Vec<_>>(), ["start"]);
        let start = has.names["start"];
        assert_eq!(has.id(start), 1);
        assert_eq!(has.id(has.leads(start, 0, REL32)), 6);
        let table = has.leads(start, 1, REL32_3) - 8;
        assert_eq!(has.id(table), 3);
        assert_eq!(has.id(has.leads(table, 0, ADDR64)), 7);
        assert_eq!(has.id(has.leads(table, 1, ADDR64) - 8), 6);
        assert_eq!(has.id(has.leads(start, 2, SECREL) - 8), 4);
        let zeros = has.sections[".bss"];
        assert_eq!(
            (has.leads(start, 3, REL32) - 16, zeros.1 - zeros.0),
            (zeros.0, 64)
        );
        // a program's set-up is another one than the library's
        assert_eq!(has.id(has.leads(start, 4, REL32)), 0xf1);
        let functions = has.sections[".pdata"];
        assert_eq!(functions.1 - functions.0, 12);
        let of = |i: u64| has.number(functions.0 + 4 * i) as u64;
        assert_eq!((of(0), of(1)), (start, start + 48));
        assert_eq!(has.id(of(2) - 8), 5);
        assert_eq!(has.id(has.leads(of(2) - 8, 0, ADDR32NB)), 8);
        for (id, count) in [(1, 1), (2, 0), (6, 1), (9, 0), (10, 1), (11, 0), (0xf0, 0)] {
            assert_eq!(has.count(id), count, "{id}");
        }
    }
}

/// Of what several files have by one name a program has the first, with its records of the unwinder's alone; of what a file has to itself, each file's.
#[test]
fn what_several_files_of_windows_have() {
    let file = |id: u8| {
        let mut made = Made::default();
        let calls = if id == 1 { "first" } else { "second" };
        made.thing(
            calls,
            &format!(".text${calls}"),
            CODE | ONCE,
            id,
            &[(REL32, "shared", 0), (REL32, "hidden", 0)],
        );
        made.thing("shared", ".text$shared", CODE | ONCE, id + 0x10, &[]);
        // (the records name the function by its section, as LLVM's do)
        let shared = made.to(".text$shared");
        let record = made.section(".xdata$shared", READ | ONCE, id + 0x20, &[]);
        made.own_symbol(record, 2, 0);
        made.is("record", (0, record), false, 3);
        let record = made.to("record");
        let its = vec![
            (0, shared, ADDR32NB),
            (4, shared, ADDR32NB),
            (8, record, ADDR32NB),
        ];
        made.sections
            .push((".pdata$shared".into(), READ | ONCE, vec![0; 12], its));
        // (nobody else can name it)
        let hidden = made.section(".text$hidden", CODE | ONCE, id + 0x30, &[]);
        made.own_symbol(hidden, 1, 0);
        made.is("hidden", (0, hidden), true, 3);
        made.bytes(false)
    };
    let has = linked(
        "several",
        &[file(1), file(2)],
        &["first", "second"],
        &["first", "second"],
    )
    .unwrap();
    let (first, second) = (has.names["first"], has.names["second"]);
    assert_eq!(has.leads(first, 0, REL32), has.leads(second, 0, REL32));
    assert_eq!(has.id(has.leads(first, 0, REL32)), 0x11);
    assert_eq!(
        [first, second].map(|f| has.id(has.leads(f, 1, REL32))),
        [0x31, 0x32]
    );
    let functions = has.sections[".pdata"];
    assert_eq!(
        (functions.1 - functions.0, has.count(0x21), has.count(0x22)),
        (12, 1, 0)
    );
}

/// A weak name is what its file has for it, unless another file defines it; one that nobody has is 0.
#[test]
fn weak_names_on_windows() {
    let mut first = Made::default();
    first.thing(
        "start",
        ".text$start",
        CODE | ONCE,
        1,
        &[
            (REL32, "made_anew", 0),
            (REL32, "its_own", 0),
            (ADDR64, "nobodys", 0),
        ],
    );

    let instead = first.section(".text$weak1", CODE, 2, &[]);
    first.is(".weak.made_anew", (0, instead), true, 2);
    let instead = first.section(".text$weak2", CODE, 3, &[]);
    first.is(".weak.its_own", (0, instead), true, 2);
    // (the number of the section of what's a constant)
    first.is(".weak.nobodys", (0, 0xffff), false, 2);
    for name in ["made_anew", "its_own", "nobodys"] {
        let instead = first.to(&format!(".weak.{name}"));
        let i = first.to(name);
        first.symbols[i].1 = (0, 0, false, 105, Some(Beside::Weak(instead)));
    }
    let mut second = Made::default();
    second.thing("made_anew", ".text$made_anew", CODE | ONCE, 4, &[]);
    let has = linked(
        "weak",
        &[first.bytes(false), second.bytes(false)],
        &["start"],
        &["start"],
    )
    .unwrap();
    let start = has.names["start"];
    assert_eq!(has.id(has.leads(start, 0, REL32)), 4);
    assert_eq!(has.id(has.leads(start, 1, REL32)), 3);
    assert_eq!(has.address(start + 8 + 16), None);
    assert_eq!(has.bytes[start as usize + 24..][..8], [0; 8]);
}

/// What a program takes from the system's libraries: the tables that Windows' loader goes by have a line for each name that it uses, and no other, by the
/// name or by the number that the library has it by; a function's name is that of one that goes on there.
#[test]
fn a_program_for_windows_has_the_import_tables_of_what_it_uses() {
    let mut made = Made::default();
    let refs = [
        (REL32, "__imp_Third", 0),
        (REL32, "First", 0),
        (REL32, "__imp_ByNumber", 0),
        (REL32, "__imp_Alone", 0),
    ];
    made.thing("start", ".text$start", CODE | ONCE, 1, &refs);
    let by_name = 1 << 2;
    let files = [
        made.bytes(false),
        import("First", "one.dll", by_name, 5),
        import("Second", "one.dll", by_name, 6),
        import("Third", "one.dll", by_name, 7),
        import("Alone", "two.dll", by_name | 1, 0),
        import("ByNumber", "one.dll", 0, 17),
        import("Nobodys", "three.dll", by_name, 0),
    ];
    let has = linked("imports", &files, &["start"], &["start"]).unwrap();
    let start = has.names["start"];
    let table = has.sections[".idata$2"];
    assert_eq!(table.1 - table.0, 40);
    let mut said = Vec::new();
    for at in [table.0, table.0 + 20] {
        let word = |i: u64| has.number(at + 4 * i) as u64;
        let line = |i: u64| {
            let (looks, goes) = (word(0) + 8 * i, word(4) + 8 * i);
            let its = u64::from_le_bytes(has.bytes[looks as usize..][..8].try_into().unwrap());
            assert_eq!(
                has.bytes[looks as usize..][..8],
                has.bytes[goes as usize..][..8]
            );
            match its {
                0 => None,
                n if n >> 63 == 1 => Some((goes, format!("{}", n & 0xffff))),
                // (behind a number, where the loader would look first)
                n => Some((goes, has.text(n + 2))),
            }
        };
        let lines: Vec<(u64, String)> = (0..).map_while(line).collect();
        said.push((has.text(word(3)), lines));
    }
    let names: Vec<(&str, Vec<&str>)> = (said.iter())
        .map(|(library, lines)| (&**library, lines.iter().map(|l| &*l.1).collect()))
        .collect();
    assert_eq!(
        names,
        [
            ("one.dll", vec!["First", "Third", "17"]),
            ("two.dll", vec!["Alone"])
        ]
    );
    let place = |library: usize, line: usize| said[library].1[line].0;
    assert_eq!(has.leads(start, 0, REL32), place(0, 1));
    assert_eq!(
        (has.leads(start, 2, REL32), has.leads(start, 3, REL32)),
        (place(0, 2), place(1, 0))
    );
    // jmp *__imp_First(%rip)
    let first = has.leads(start, 1, REL32);
    assert_eq!(has.bytes[first as usize..][..2], [0xff, 0x25]);
    assert_eq!(
        (first as i64 + 6 + has.number(first + 2)) as u64,
        place(0, 0)
    );
}

/// spec 016: `lean_export`'s list has on Windows a pointer for each entry, all of a file's in one section. A program has those of what it uses, between the list's ends.
#[test]
fn a_program_for_windows_has_the_exports_that_it_uses() {
    let mut made = Made::default();
    made.thing(
        "used",
        ".text$used",
        CODE | ONCE,
        1,
        &[(REL32, "begin", 0), (REL32, "end", 0)],
    );
    made.thing("unused", ".text$unused", CODE | ONCE, 2, &[]);
    for (name, of) in [("begin", ".slexp$a"), ("end", ".slexp$z")] {
        made.sections
            .push((of.into(), READ, Vec::new(), Vec::new()));
        let section = made.sections.len() as u32;
        made.is(name, (0, section), false, 3);
    }
    let mut list = Vec::new();
    for (name, len) in [("nobodys", 0u64), ("used", 4), ("unused", 6)] {
        let text = made.section(".rdata", READ | ONCE, 0, &[]);
        made.sections[text as usize - 1].2 = name.as_bytes().to_vec();
        let text_name = format!("text of {name}");
        made.is(&text_name, (0, text), false, 3);
        let entry = made.section(".rdata", READ | ONCE, 0, &[]);
        made.sections[entry as usize - 1].2 = [[0; 8], len.to_le_bytes()].concat();
        let to = made.to(&text_name);
        made.sections[entry as usize - 1].3 = vec![(0, to, ADDR64)];
        let entry_name = format!("entry of {name}");
        made.is(&entry_name, (0, entry), false, 3);
        list.push((8 * list.len() as u32, made.to(&entry_name), ADDR64));
    }
    made.sections
        .push((".slexp$m".into(), READ, vec![0; 24], list));
    let has = linked(
        "exports",
        &[made.bytes(false)],
        &["used", "unused"],
        &["used"],
    )
    .unwrap();
    let used = has.names["used"];
    let (begin, end) = (has.leads(used, 0, REL32), has.leads(used, 1, REL32));
    let list: Vec<String> = (begin..end)
        .step_by(8)
        .map(|at| {
            let entry = has.address(at).unwrap();
            let len = has.number(entry + 8) as usize;
            has.text(has.address(entry).unwrap())[..len].to_string()
        })
        .collect();
    assert_eq!(list, ["used"]);
}

/// A section with more references than a number of 16 bits counts is read and written whole.
#[test]
fn more_references_than_16_bits_count() {
    const MANY: usize = 70_000;
    let mut made = Made::default();
    made.thing(
        "start",
        ".text$start",
        CODE | ONCE,
        1,
        &[(REL32, "table", 0)],
    );
    made.thing("other", ".text$other", CODE | ONCE, 2, &[]);
    let other = made.to("other");
    let refs = (0..MANY).map(|i| (8 * i as u32, other, ADDR64)).collect();
    let numbers = (0..MANY as u64).flat_map(u64::to_le_bytes).collect();
    made.sections
        .push((".data$table".into(), WRITE, numbers, refs));
    let table = made.sections.len() as u32;
    made.is("table", (0, table), false, 2);
    let has = linked("many", &[made.bytes(false)], &["start"], &["start"]).unwrap();
    let table = has.leads(has.names["start"], 0, REL32);
    let other = has.address(table).unwrap();
    assert_eq!(has.id(other), 2);
    for i in 0..MANY as u64 {
        assert_eq!(has.address(table + 8 * i), Some(other + i));
    }
}

/// A file that's cut somewhere is an error, and so is a section of which nobody knows what a program does with it.
#[test]
fn what_is_no_object_file_of_windows() {
    let mut made = Made::default();
    made.thing(
        "start",
        ".text$start",
        CODE | ONCE,
        1,
        &[(REL32, "other", 0)],
    );
    made.thing("other", ".text$other", CODE | ONCE, 2, &[]);
    for big in [false, true] {
        let whole = made.bytes(big);
        assert!(super::read("whole", &whole).is_ok());
        for cut in 0..whole.len() {
            assert!(super::read("cut", &whole[..cut]).is_err(), "at {cut}");
        }
    }
    made.section(".CRT$XCU", READ, 3, &[]);
    let why = super::read("one", &made.bytes(false))
        .err()
        .expect("an error");
    assert_eq!(why, ".CRT$XCU: what does a program do with it?");
    let mut lacks = Made::default();
    lacks.thing(
        "start",
        ".text$start",
        CODE | ONCE,
        1,
        &[(REL32, "nowhere", 0)],
    );
    let why = linked("lacks", &[lacks.bytes(false)], &["start"], &["start"]);
    let why = why.err().expect("an error");
    assert!(why.ends_with("nobody has `nowhere`"), "{why}");
}
