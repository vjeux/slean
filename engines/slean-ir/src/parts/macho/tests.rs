//! Libraries of macOS' object files in parts, for both of its processors. The files are made here by hand and the object that comes out is linked here, so these run on every
//! system. What a program does with them on a Mac: slean-ir's `tests/parts.rs` there, and `xtask lake-slean-check`, step 170.

use super::*;
use crate::parts::{FILE, make, take};
use std::collections::BTreeMap;
use std::path::PathBuf;

/// How a thing refers to another one. Each takes 8 bytes behind what the thing begins with.
#[derive(Clone, Copy, PartialEq)]
enum How {
    Call,
    /// An address, by the distance.
    Address,
    /// An address out of the linker's table.
    Table,
    /// A thread's own variable.
    Variable,
    Pointer,
    /// The distance from the thing's own begin.
    Distance,
    /// The same in 4 bytes.
    Near,
    /// The same, which the relocation says by the section that has it: an assembler's label is in no table.
    NearPlace,
}

/// What's behind a distance in 4 bytes.
const BEHIND: &[u8] = b"next";

/// A section: its segment, its name and what it is.
type Of = (&'static str, &'static str, u32);
const TEXT: Of = ("__TEXT", "__text", 0x8000_0400);
const CONST: Of = ("__TEXT", "__const", 0);
const STRINGS: Of = ("__TEXT", "__cstring", S_CSTRING_LITERALS);
const EXCEPT: Of = ("__TEXT", "__gcc_except_tab", 0);
const POINTERS: Of = ("__DATA", "__const", 0);
const LIST: Of = ("__DATA", EXPORTS, 0);
const FIRST: Of = ("__DATA", "__mod_init_func", S_MOD_INIT_FUNC_POINTERS);
const VARIABLES: Of = ("__DATA", "__thread_vars", S_THREAD_LOCAL_VARIABLES);
const FIRST_VALUES: Of = ("__DATA", "__thread_data", S_THREAD_LOCAL_REGULAR);

/// An object file, as a compiler writes it.
struct Made {
    is_arm: bool,
    /// With each its bytes and its relocations.
    sections: Vec<(Of, Vec<u8>, Vec<[u32; 2]>)>,
    /// The name, its sort, its section, what else is said of it, and where it is there.
    symbols: Vec<(String, u8, usize, u16, u64)>,
    /// The places ([`How::NearPlace`]) whose bytes have a symbol's place added: the section, where there, and the symbol.
    by_place: Vec<(usize, u32, u32)>,
    /// The unwinder's: the function, what it does with a panic, if it's anything, and whose function deals with that, by names.
    lines: Vec<[&'static str; 3]>,
    /// Whether it's one of slean's own: records alone, which say where a function is in 4 bytes, and nothing of a panic.
    is_sleans: bool,
    /// Whether it has the lines alone, as Apple's compiler writes for ARM what they can say.
    has_no_records: bool,
    is_cut: bool,
}

/// What a thing starts with, by which it's known wherever it lies.
fn begin(id: u8) -> Vec<u8> {
    vec![id; 8]
}

impl Made {
    fn new(is_arm: bool) -> Made {
        Made {
            is_arm,
            sections: Vec::new(),
            symbols: Vec::new(),
            by_place: Vec::new(),
            lines: Vec::new(),
            is_sleans: false,
            has_no_records: false,
            is_cut: true,
        }
    }

    /// The number of the symbol `name`, which another file or a later thing has unless it's there.
    fn to(&mut self, name: &str) -> u32 {
        let known = self.symbols.iter().position(|s| s.0 == name);
        known.unwrap_or_else(|| {
            self.symbols.push((name.into(), N_EXT, 0, 0, 0));
            self.symbols.len() - 1
        }) as u32
    }

    fn section(&mut self, of: Of) -> usize {
        let known = self.sections.iter().position(|s| s.0 == of);
        known.unwrap_or_else(|| {
            self.sections.push((of, Vec::new(), Vec::new()));
            self.sections.len() - 1
        })
    }

    /// Puts `bytes` into the section `of` under the name `name`, which is as `sort` and `more` say.
    fn put(&mut self, name: &str, (sort, more): (u8, u16), of: Of, bytes: &[u8]) -> (usize, u32) {
        let i = self.to(name) as usize;
        let section = self.section(of);
        let its = &mut self.sections[section].1;
        let at = its.len();
        its.extend(bytes);
        self.symbols[i] = (name.into(), N_SECT | sort, section + 1, more, at as u64);
        (section, at as u32)
    }

    /// A thing that others know by its name, with these references: how, to what, and what's added.
    fn thing(&mut self, name: &str, of: Of, id: u8, refs: &[(How, &str, i64)]) {
        self.a_thing(name, (N_EXT, 0), of, id, refs);
    }

    fn a_thing(&mut self, name: &str, as_: (u8, u16), of: Of, id: u8, refs: &[(How, &str, i64)]) {
        let (section, _) = self.put(name, as_, of, &begin(id));
        for (how, to, plus) in refs {
            let (to, own) = (self.to(to), self.to(name));
            let at = self.sections[section].1.len() as u32;
            let (bytes, refs) = match how {
                How::Pointer | How::Distance | How::Near | How::NearPlace => {
                    let is_near = [How::Near, How::NearPlace].contains(how);
                    let len = if is_near { 2 } else { 3 } << 25;
                    let less = [at, own | len | 1 << 27 | takes(self.is_arm) << 28];
                    let mut refs = vec![less, [at, to | len | 1 << 27]];
                    if how == &How::Pointer {
                        refs.remove(0);
                    }
                    if how == &How::NearPlace {
                        refs[1][1] = self.symbols[to as usize].2 as u32 | len;
                        self.by_place.push((section, at, to));
                    }
                    let mut bytes = plus.to_le_bytes();
                    if is_near {
                        bytes[4..].copy_from_slice(BEHIND);
                    }
                    (bytes.to_vec(), refs)
                }
                _ if self.is_arm => arms(*how, at, to, *plus),
                _ => the_others(*how, at, to, *plus),
            };
            let its = &mut self.sections[section];
            its.1.extend(bytes);
            its.2.extend::<Vec<[u32; 2]>>(refs);
        }
    }

    /// The file's bytes.
    fn bytes(&self) -> Vec<u8> {
        let mut sections: Vec<(Of, Vec<u8>, Vec<[u32; 2]>)> = self.sections.clone();
        let mut places = vec![0u64];
        for (_, bytes, _) in &sections {
            let end = places[places.len() - 1] + bytes.len() as u64;
            places.push(end.next_multiple_of(16));
        }
        let find = |name: &str| self.symbols.iter().position(|s| s.0 == name).unwrap();
        let place = |symbol: usize| {
            let (_, _, section, _, at) = self.symbols[symbol];
            (places[section - 1] + at, section as u32)
        };
        for (section, at, symbol) in &self.by_place {
            let bytes = &mut sections[*section].1[*at as usize..][..4];
            // fits: a file made here
            let its = place(*symbol as usize).0 as i32;
            let there = i32::from_le_bytes(bytes.try_into().unwrap()) + its;
            bytes.copy_from_slice(&there.to_le_bytes());
        }
        // The unwinder's lines have the places, which only a relocation by the section goes with; and its records the distances.
        let lies = |name: &str| place(find(name));
        let (mut lines, mut of_lines) = (Vec::new(), Vec::new());
        let (mut records, mut of_records) = (Vec::new(), Vec::new());
        // (a version, the letters, the steps, the register, how much of the letters: whose function, by which way, and the ways of the two others; and the same for functions without a table)
        let commons = [
            &b"\x01zPLR\0\x01\x78\x1e\x07\x9b\0\0\0\0\x10\x10\0\0\0"[..],
            &b"\x01zPR\0\x01\x78\x1e\x06\x9b\0\0\0\0\x10\0\0\0\0\0"[..],
        ];
        let mut commons_at = [None; 2];
        let records_at =
            (places[places.len() - 1] + 32 * self.lines.len() as u64).next_multiple_of(16);
        // (the section's own name, behind all others)
        let own = self.symbols.len() as u32;
        for [function, ..] in self.lines.iter().filter(|_| self.is_sleans) {
            if records.is_empty() {
                records.extend(b"\x10\0\0\0\0\0\0\0\x01zR\0\x01\x78\x1e\x01\x1b\0\0\0");
            }
            let at = records.len() as u32;
            records.extend([[16, 0, 0, 0], (at + 4).to_le_bytes()].concat());
            let place = at + 8;
            let less = own | 2 << 25 | 1 << 27 | takes(self.is_arm) << 28;
            of_records.push([place, less]);
            of_records.push([place, find(function) as u32 | 2 << 25 | 1 << 27]);
            records.extend([(-(place as i32)).to_le_bytes(), [48, 0, 0, 0], [0; 4]].concat());
        }
        for [function, table, whose] in self.lines.iter().filter(|_| !self.is_sleans) {
            let at = lines.len() as u32;
            let (from, has_table) = (lies(function), !table.is_empty());
            let table_ = if has_table { lies(table) } else { (0, 0) };
            let words = [from.0, 48, 0, table_.0];
            lines.extend(words.iter().flat_map(|n| n.to_le_bytes()));
            let whose = find(whose) as u32;
            of_lines.push([at, from.1 | 3 << 25]);
            of_lines.push([at + 16, whose | 3 << 25 | 1 << 27]);
            if has_table {
                of_lines.push([at + 24, table_.1 | 3 << 25]);
            }
            let which = usize::from(!has_table);
            let common = *commons_at[which].get_or_insert_with(|| {
                let (at, text) = (records.len() as u32, commons[which]);
                records.extend([[text.len() as u8 + 4, 0, 0, 0], [0; 4]].concat());
                // (the place is behind the byte that says how)
                let place = text.iter().position(|b| *b == 0x9b).unwrap() as u32 + 1;
                let (place, how) = (at + 8 + place, if self.is_arm { 7 } else { 4 });
                records.extend(text);
                // (ARM's compilers have there how far the name lies into its section, if the file has it, less how far this place does. No linker goes by it.)
                // fits: a file made here
                let its = self.symbols[whose as usize].4 as i32;
                let there = if self.is_arm { its - place as i32 } else { 4 };
                records[place as usize..][..4].copy_from_slice(&there.to_le_bytes());
                of_records.push([place, whose | 1 << 24 | 2 << 25 | 1 << 27 | how << 28]);
                at
            });
            let at = records.len() as u32;
            records.extend([[28, 0, 0, 0], (at + 4 - common).to_le_bytes()].concat());
            let both = [(at + 8, from, function), (at + 25, table_, table)];
            for (place, (to, _), name) in both.into_iter().take(1 + usize::from(has_table)) {
                records.resize(place as usize, 0);
                if self.is_arm {
                    // (from the section's begin, which has a name)
                    of_records.push([place, own | 3 << 25 | 1 << 27 | 1 << 28]);
                    of_records.push([place, find(name) as u32 | 3 << 25 | 1 << 27]);
                    records.extend((-i64::from(place)).to_le_bytes());
                } else {
                    records
                        .extend((to as i64 - records_at as i64 - i64::from(place)).to_le_bytes());
                }
                if place == at + 8 {
                    records.extend(48u64.to_le_bytes());
                    records.push(if has_table { 8 } else { 0 });
                }
            }
            // (up to a multiple of 4)
            records[at as usize] = (records.len() as u32 - at).next_multiple_of(4) as u8 - 4;
            records.resize(records.len().next_multiple_of(4), 0);
        }
        if self.has_no_records {
            (records.clear(), of_records.clear());
        }
        let mut symbols = self.symbols.clone();
        if !lines.is_empty() || !records.is_empty() {
            sections.push((("__LD", "__compact_unwind", S_ATTR_DEBUG), lines, of_lines));
            sections.push((("__TEXT", "__eh_frame", S_COALESCED), records, of_records));
            places.push(records_at);
            symbols.push(("ltmp0".into(), N_SECT, sections.len(), 0, 0));
        }

        let commands = [72 + 80 * sections.len() as u32, 24];
        let begin = (32 + commands.iter().sum::<u32>()).next_multiple_of(16);
        let end = places[sections.len() - 1] as u32 + sections[sections.len() - 1].1.len() as u32;
        let mut at = begin + end;
        let words = |of: &[u32]| -> Vec<u8> { of.iter().flat_map(|n| n.to_le_bytes()).collect() };
        let processor = if self.is_arm {
            0x0100_000c
        } else {
            0x0100_0007
        };
        let flags = if self.is_cut {
            SUBSECTIONS_VIA_SYMBOLS
        } else {
            0
        };
        let mut out = words(&[
            MAGIC,
            processor,
            0,
            OBJECT,
            2,
            commands.iter().sum(),
            flags,
            0,
        ]);
        out.extend(words(&[
            LC_SEGMENT_64,
            commands[0],
            0,
            0,
            0,
            0,
            0,
            0,
            end,
            0,
            begin,
            0,
            end,
            0,
        ]));
        out.extend(words(&[7, 7, sections.len() as u32, 0]));
        let (mut refs, mut data) = (Vec::new(), Vec::new());
        for (((segment, name, flags), bytes, its), place) in sections.iter().zip(&places) {
            for text in [name, segment] {
                let mut its = [0; 16];
                its[..text.len()].copy_from_slice(text.as_bytes());
                out.extend(its);
            }
            out.extend(place.to_le_bytes());
            out.extend((bytes.len() as u64).to_le_bytes());
            out.extend(words(&[
                begin + *place as u32,
                4,
                at,
                its.len() as u32,
                *flags,
                0,
                0,
                0,
            ]));
            at += 8 * its.len() as u32;
            refs.extend(its.iter().flat_map(|r| words(r)));
            data.resize(*place as usize, 0);
            data.extend(bytes);
        }
        let mut names = vec![0];
        let (mut table, count) = (Vec::new(), symbols.len() as u32);
        for (name, sort, section, more, value) in &symbols {
            table.extend((names.len() as u32).to_le_bytes());
            table.extend([*sort, *section as u8]);
            table.extend(more.to_le_bytes());
            let place = if *section == 0 {
                0
            } else {
                places[section - 1]
            };
            table.extend((place + value).to_le_bytes());
            // (C's names have a line before them, a linker's and an assembler's haven't)
            let is_bare = name.starts_with("section$") || name.starts_with("ltmp");
            names.extend(if is_bare { &b""[..] } else { b"_" });
            names.extend(name.bytes().chain([0]));
        }
        out.extend(words(&[
            LC_SYMTAB,
            24,
            at,
            count,
            at + 16 * count,
            names.len() as u32,
        ]));
        out.resize(begin as usize, 0);
        [out, data, refs, table, names].concat()
    }
}

/// What takes a name's place away, for the two processors.
fn takes(is_arm: bool) -> u32 {
    if is_arm { 1 } else { 5 }
}

/// An ARM processor's two instructions for `how` at `at`, and their relocations.
fn arms(how: How, at: u32, to: u32, plus: i64) -> (Vec<u8>, Vec<[u32; 2]>) {
    let (words, sorts): ([u32; 2], &[u32]) = match how {
        // bl f; nop
        How::Call => ([0x9400_0000, 0xd503_201f], &[2]),
        // adrp x3, f; add x3, x3, f
        How::Address => ([0x9000_0003, 0x9100_0063], &[3, 4]),
        // adrp x3, f; ldr x3, [x3, f]
        How::Table => ([0x9000_0003, 0xf940_0063], &[5, 6]),
        _ => ([0x9000_0003, 0xf940_0063], &[8, 9]),
    };
    let mut refs = Vec::new();
    for (i, sort) in (0..).zip(sorts) {
        let (at, by_distance) = (at + 4 * i, u32::from(i == 0));
        if plus != 0 {
            refs.push([at, plus as u32 & 0xff_ffff | 2 << 25 | 10 << 28]);
        }
        refs.push([at, to | by_distance << 24 | 2 << 25 | 1 << 27 | sort << 28]);
    }
    (words.iter().flat_map(|w| w.to_le_bytes()).collect(), refs)
}

/// The other processor's instruction for `how` at `at`, and its relocation.
fn the_others(how: How, at: u32, to: u32, plus: i64) -> (Vec<u8>, Vec<[u32; 2]>) {
    let (code, sort): (&[u8], u32) = match how {
        // call f
        How::Call => (&[0xe8], 2),
        // lea f(%rip), %rax
        How::Address => (&[0x48, 0x8d, 0x05], 1),
        // mov f@GOTPCREL(%rip), %rax
        How::Table => (&[0x48, 0x8b, 0x05], 3),
        // mov f@TLVP(%rip), %rdi
        _ => (&[0x48, 0x8b, 0x3d], 9),
    };
    let place = at + code.len() as u32;
    let mut bytes = [code, &(plus as i32).to_le_bytes()].concat();
    bytes.resize(8, 0x90);
    let how = to | 1 << 24 | 2 << 25 | 1 << 27 | sort << 28;
    (bytes, vec![[place, how]])
}

struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The library of the files `files`, which gives `given`; then the object of what `wanted` reach in it, linked.
fn linked(name: &str, files: &[&Made], given: &[&str], wanted: &[&str]) -> Result<Image, String> {
    let is_arm = files[0].is_arm;
    let dir = format!("slean-macho-{name}-{is_arm}-{}", std::process::id());
    let dir = Dir(std::env::temp_dir().join(dir));
    std::fs::create_dir_all(&dir.0).unwrap();
    // (every library has the two)
    let mut always = Made::new(is_arm);
    always.thing("nothing", TEXT, 0xf0, &[]);
    always.thing("set_up", TEXT, 0xf1, &[]);
    let mut all = Vec::new();
    for (i, made) in files.iter().copied().chain([&always]).enumerate() {
        let file = dir.0.join(format!("{i}.o"));
        std::fs::write(&file, made.bytes()).unwrap();
        all.push(file);
    }
    let given: Vec<String> = given.iter().map(|g| g.to_string()).collect();
    let library = make::Library {
        files: &all,
        given: &given,
        instead: &[("its_set_up", "set_up")],
        nothing: (&[], "nothing"),
        outside: &[],
        named: &[("_tlv_bootstrap".into(), true), ("puts".into(), true)],
        level: 1,
    };
    make::make(&library, &dir.0.join(FILE))?;
    let library = take::Library::of(&dir.0)?.expect("just made");
    let object = dir.0.join("taken.o");
    let wanted = wanted.iter().map(|w| w.to_string()).collect();
    library.parts().take(&wanted, &object)?;
    Ok(Image::of(&std::fs::read(&object).unwrap(), is_arm))
}

/// Where the program lies in memory, and where what it doesn't have itself: as near as an ARM processor's call reaches, for which a linker makes a stub.
const BASE: u64 = 0x1_0000_0000;
const OUTSIDE: u64 = BASE + 0x0400_0000;

/// Where a linker puts a section's pieces: each one's begin by the file's own addresses, and in memory.
struct Laid(Vec<(u64, u64)>);

impl Laid {
    /// The section `h` from `next` on. It may be cut at `names`, so the last piece comes first here: what isn't said by a relocation is wrong then. Each lies towards the
    /// section's alignment as it did. Gives where the section begins and ends.
    fn out(h: &Header<'_>, names: impl Iterator<Item = u64>, next: u64) -> (Laid, u64, u64) {
        let is_by_names = ![S_MOD_INIT_FUNC_POINTERS, S_COALESCED].contains(&(h.flags & 0xff));
        let is_by_names = is_by_names && h.name != b"__compact_unwind";
        let mut cuts: Vec<u64> = names.filter(|_| is_by_names).chain([h.at]).collect();
        cuts.sort_unstable();
        cuts.dedup();
        let ends = cuts.iter().skip(1).copied().chain([h.at + h.size]);
        let pieces: Vec<(u64, u64)> = cuts.iter().copied().zip(ends).collect();
        let (begin, mut at, mut laid) = (next.next_multiple_of(h.align), None, Vec::new());
        for (from, to) in pieces.into_iter().rev() {
            let lies = from % h.align;
            let after: u64 = at.unwrap_or(begin);
            let place = after.saturating_sub(lies).next_multiple_of(h.align) + lies;
            laid.push((from, place));
            at = Some(place + to - from);
        }
        laid.sort_unstable();
        (Laid(laid), begin, at.unwrap_or(begin))
    }

    /// Where that lies which the file has at `at`, and whether a piece begins with it.
    fn place(&self, at: u64) -> (u64, bool) {
        let i = self.0.partition_point(|(from, _)| *from <= at) - 1;
        let (from, place) = self.0[i];
        (BASE + place + (at - from), at == from)
    }
}

/// A name of an object file's.
struct Put {
    /// By the file's own addresses, and in memory.
    own: u64,
    at: u64,
    /// Whether other files see it.
    is_seen: bool,
}

/// A program that a linker made of one object file: its bytes from [`BASE`] on, and where its names are.
struct Image {
    is_arm: bool,
    bytes: Vec<u8>,
    names: BTreeMap<String, u64>,
    /// Where each section begins and ends, by its segment and its name.
    sections: BTreeMap<String, (u64, u64)>,
    /// Where each thing begins that the linker may put by itself.
    begins: Vec<u64>,
}

impl Image {
    fn of(data: &[u8], is_arm: bool) -> Image {
        let file = File(data);
        let word = |at: u64| file.word(at).unwrap();
        assert_eq!(
            system(data),
            Some(if is_arm {
                System::MacArm
            } else {
                System::MacX86
            })
        );
        // (the segment, the version, then the symbols)
        let (count, symtab) = (word(32 + 64), 32 + u64::from(word(36)) + 24);
        assert_eq!(
            (word(24), word(symtab)),
            (SUBSECTIONS_VIA_SYMBOLS, LC_SYMTAB),
            "it may be cut"
        );
        let headers: Vec<Header<'_>> = (0..u64::from(count))
            .map(|i| header(&file, 32 + 72 + 80 * i).unwrap())
            .collect();
        let (table, count, strings) = (word(symtab + 8), word(symtab + 12), word(symtab + 16));
        let said = (0..u64::from(count)).map(|i| {
            let at = u64::from(table) + 16 * i;
            let name = file.text(u64::from(strings) + u64::from(word(at))).unwrap();
            let name = String::from_utf8(name.to_vec()).unwrap();
            let [sort, section] = *file.part(at + 4, 2).unwrap() else {
                panic!("two")
            };
            let (more, value) = (file.half(at + 6).unwrap(), file.long(at + 8).unwrap());
            (name, sort, usize::from(section), more, value)
        });
        let said: Vec<_> = said.collect();
        let (mut bytes, mut sections) = (Vec::new(), BTreeMap::new());
        let (mut end, mut laid, mut things) = (0, Vec::new(), Vec::new());
        for (number, h) in (1..).zip(&headers) {
            assert!(h.at >= end && h.at % h.align == 0, "one after the other");
            end = h.at + h.size;
            let begins = said.iter().filter(|(_, sort, section, more, _)| {
                sort & N_TYPE == N_SECT && *section == number && more & N_ALT_ENTRY == 0
            });
            let begins = begins.map(|(.., at)| *at);
            let (its, from, to) = Laid::out(h, begins, bytes.len() as u64);
            bytes.resize(to as usize, 0);
            let empty = [S_ZEROFILL, S_THREAD_LOCAL_ZEROFILL].contains(&(h.flags & 0xff));
            for (i, (own, _)) in its.0.iter().enumerate().filter(|_| !empty) {
                let until = its.0.get(i + 1).map_or(end, |next| next.0);
                let piece = file.part(h.from + (own - h.at), until - own).unwrap();
                let place = (its.place(*own).0 - BASE) as usize;
                bytes[place..][..piece.len()].copy_from_slice(piece);
            }
            let name = [h.segment, b",", h.name].concat();
            let name = String::from_utf8(name).unwrap();
            let is_new = sections.insert(name, (BASE + from, BASE + to)).is_none();
            assert!(is_new);
            things.extend(its.0.iter().map(|(_, place)| BASE + place));
            laid.push(its);
        }
        let (mut names, mut places) = (BTreeMap::new(), Vec::new());
        for (i, (name, sort, section, _, value)) in said.into_iter().enumerate() {
            let list = sections
                .get(&format!("__DATA,{EXPORTS}"))
                .copied()
                .unwrap_or_default();
            let place = match (sort & N_TYPE, &*name) {
                (N_SECT, _) => {
                    let h = &headers[section - 1];
                    assert!(
                        h.at <= value && value <= h.at + h.size,
                        "{name} is in its section"
                    );
                    laid[section - 1].place(value).0
                }
                (_, name) if name.starts_with(BEGIN) => list.0,
                (_, name) if name.starts_with(END) => list.1,
                _ => OUTSIDE + 16 * i as u64,
            };
            places.push(Put {
                own: value,
                at: place,
                is_seen: sort & N_EXT != 0,
            });
            if sort & N_EXT != 0 {
                let name = name.strip_prefix('_').unwrap_or(&name).to_string();
                names.insert(name, place);
            }
        }
        let mut made = Image {
            is_arm,
            bytes,
            names,
            sections,
            begins: things,
        };
        for (i, h) in headers.iter().enumerate() {
            made.relocate(&file, (i, h), &laid, &places);
        }
        made
    }

    /// Does to the section `h` what a linker does by its relocations, and takes them as strictly as Apple's. `laid`: where it has put each section's pieces. `names`: the file's.
    fn relocate(
        &mut self,
        file: &File<'_>,
        (section, h): (usize, &Header<'_>),
        laid: &[Laid],
        names: &[Put],
    ) {
        let (mut added, mut less) = (0i64, 0u64);
        let is_lines = h.name == b"__compact_unwind";
        for i in 0..h.refs.1 {
            let (at, how) = (
                file.word(h.refs.0 + 8 * i).unwrap(),
                file.word(h.refs.0 + 8 * i + 4).unwrap(),
            );
            let (number, sort) = (how & 0xff_ffff, how >> 28);
            let own = h.at + u64::from(at);
            let place = laid[section].place(own).0;
            let from = (place - BASE) as usize;
            if self.is_arm && sort == 10 {
                added = i64::from((number << 8) as i32 >> 8);
                continue;
            }
            let four = i64::from(i32::from_le_bytes(
                self.bytes[from..from + 4].try_into().unwrap(),
            ));
            let is_whose = is_lines && at % 32 == 16;
            if is_lines && !is_whose {
                // (by the section, where the file's own address says. It knows the piece by that: of one that has no name there it would take what's before.)
                assert_eq!(how >> 24, 3 << 1, "8 bytes");
                let to = file.long(h.from + u64::from(at)).unwrap();
                let (to, begins) = laid[number as usize - 1].place(to);
                assert!(begins, "a name where it begins");
                self.bytes[from..from + 8].copy_from_slice(&to.to_le_bytes());
                continue;
            }
            assert!(how >> 27 & 1 == 1, "each is by a name");
            let Put { at: to, .. } = names[number as usize];
            assert!(
                names[number as usize].is_seen || !is_whose,
                "a name that others see"
            );
            // (what it makes for a name is for the name alone)
            assert!(added == 0 || [2, 3, 4].contains(&sort));
            let to = to.wrapping_add_signed(std::mem::take(&mut added));
            if sort == takes(self.is_arm) {
                // (from the last name before)
                let before = names.iter().map(|its| its.own).filter(|its| *its <= own);
                assert_eq!(before.max(), Some(names[number as usize].own));
                less = to;
                continue;
            }
            let mut put =
                |bytes: &[u8]| self.bytes[from..from + bytes.len()].copy_from_slice(bytes);
            if sort == 0 {
                let is_long = how >> 25 & 3 == 3;
                let there = if is_long {
                    file.long(h.from + u64::from(at)).unwrap()
                } else {
                    four as u64
                };
                let its = to
                    .wrapping_add(there)
                    .wrapping_sub(std::mem::take(&mut less));
                put(&its.to_le_bytes()[..if is_long { 8 } else { 4 }]);
            } else if self.is_arm {
                let pages = ((to >> 12) as i64 - (place >> 12) as i64) as u32;
                // (a load from a table that isn't needed becomes the addition)
                let add = |its: u32| (its & 0x3ff | 0x9100_0000) | (to as u32 & 0xfff) << 10;
                put(&match sort {
                    2 => four as u32 | (to as i64 - place as i64 >> 2) as u32 & 0x03ff_ffff,
                    3 | 5 | 8 => four as u32 | (pages & 3) << 29 | (pages >> 2 & 0x7_ffff) << 5,
                    4 | 6 | 9 => add(four as u32),
                    // (what's there says nothing)
                    7 => {
                        assert_eq!(four, -i64::from(at));
                        (to as i64 - place as i64) as u32
                    }
                    _ => panic!("a relocation of the sort {sort}"),
                }
                .to_le_bytes());
            } else {
                let far = to as i64 + four - place as i64 - 4;
                put(&(far as i32).to_le_bytes());
                match sort {
                    1 | 2 => {}
                    3 | 9 => assert_eq!(four, 0),
                    // (the unwinder counts from the place)
                    4 => assert_eq!((h.name, four), (&b"__eh_frame"[..], 4)),
                    _ => panic!("a relocation of the sort {sort}"),
                }
            }
        }
    }

    fn word(&self, at: u64) -> u32 {
        let at = (at - BASE) as usize;
        u32::from_le_bytes(self.bytes[at..at + 4].try_into().unwrap())
    }

    fn long(&self, at: u64) -> u64 {
        u64::from(self.word(at)) | u64::from(self.word(at + 4)) << 32
    }

    /// Where the `i`th reference leads of the thing at `at`, which is of the sort `how`.
    fn leads(&self, at: u64, i: u64, how: How) -> u64 {
        let from = at + 8 + 8 * i;
        let first = self.word(from);
        match how {
            How::Pointer => self.long(from),
            How::Distance => at.wrapping_add(self.long(from)),
            How::Near | How::NearPlace => {
                assert_eq!(self.word(from + 4).to_le_bytes(), BEHIND);
                at.wrapping_add_signed((first as i32).into())
            }
            How::Call if self.is_arm => {
                assert_eq!(first >> 26, 0x25, "bl");
                from.wrapping_add_signed(i64::from((first << 6) as i32 >> 4))
            }
            _ if self.is_arm => {
                let then = self.word(from + 4);
                assert_eq!((first >> 24 & 0x9f, first & 31), (0x90, 3), "adrp x3");
                assert_eq!((then >> 22, then & 0x3ff), (0x244, 0x63), "add x3, x3");
                let pages =
                    i64::from(((first >> 5 & 0x7_ffff) << 2 | first >> 29 & 3) << 11) as i32 >> 11;
                (from & !0xfff).wrapping_add_signed(i64::from(pages) << 12)
                    + u64::from(then >> 10 & 0xfff)
            }
            _ => {
                let code: &[u8] = match how {
                    How::Call => &[0xe8],
                    How::Variable => &[0x48, 0x8b, 0x3d],
                    _ => &[0x48, 0x8d, 0x05],
                };
                assert_eq!(self.bytes[(from - BASE) as usize..][..code.len()], *code);
                let place = from + code.len() as u64;
                (place + 4).wrapping_add_signed(i64::from(self.word(place) as i32))
            }
        }
    }

    /// Whose the thing at `at` is: what it begins with.
    fn id(&self, at: u64) -> u8 {
        let its = &self.bytes[(at - BASE) as usize..][..8];
        assert!(
            its.iter().all(|b| *b == its[0]),
            "in the middle of something: {its:x?}"
        );
        its[0]
    }

    /// How many things begin with `bytes`.
    fn count(&self, bytes: &[u8]) -> usize {
        self.bytes
            .windows(bytes.len())
            .filter(|w| *w == bytes)
            .count()
    }

    /// The text at `at`, up to its 0.
    fn text(&self, at: u64) -> String {
        let its = self.bytes[(at - BASE) as usize..]
            .split(|b| *b == 0)
            .next()
            .unwrap();
        String::from_utf8_lossy(its).into_owned()
    }

    /// The functions that the unwinder knows in the lines, each with its table and whose function deals with that; and the same in the records.
    fn unwinding(&self) -> (Vec<[u64; 3]>, Vec<[u64; 3]>) {
        let of = |name: &str| self.sections.get(name).copied().unwrap_or_default();
        let (from, to) = of("__LD,__compact_unwind");
        let lines = (from..to).step_by(32);
        let lines = lines.map(|at| [self.long(at), self.long(at + 24), self.long(at + 16)]);
        let (mut at, to) = of("__TEXT,__eh_frame");
        let mut records = Vec::new();
        while at < to {
            let back = u64::from(self.word(at + 4));
            if back != 0 {
                let common = at + 4 - back;
                let far = |at: u64| at.wrapping_add(self.long(at));
                let near = |at: u64| at.wrapping_add_signed((self.word(at) as i32).into());
                // (and how long each function is)
                records.push(match &*self.text(common + 9) {
                    "zR" => {
                        assert_eq!(self.word(at + 12), 48);
                        [near(at + 8), 0, 0]
                    }
                    "zPR" => {
                        assert_eq!((self.long(at + 16), self.word(at + 24) & 0xff), (48, 0));
                        [far(at + 8), 0, near(common + 18)]
                    }
                    _ => {
                        assert_eq!(self.long(at + 16), 48);
                        [far(at + 8), far(at + 25), near(common + 19)]
                    }
                });
            }
            at += 4 + u64::from(self.word(at));
        }
        (lines.collect(), records)
    }
}

/// spec 035 FR51: on macOS, too, what a name reaches is there, by a call, an address, the linker's table, a table of pointers, a distance or a thread's own variable, with what's
/// added to each, and what nothing reaches isn't.
#[test]
fn a_program_for_macos_gets_what_it_reaches_and_no_more() {
    use How::*;
    for is_arm in [true, false] {
        let mut first = Made::new(is_arm);
        let refs = [
            (Call, "counted", 0),
            (Address, "table", 8),
            (Variable, "here", 0),
            (Address, "zeros", 16),
            (Call, "its_set_up", 0),
            (Table, "word", 0),
            (Call, "puts", 0),
        ];
        first.thing("start", TEXT, 1, &refs);
        first.thing("unused", TEXT, 2, &[(Call, "start", 0)]);
        let table = [
            (Pointer, "by_its_address", 0),
            (Pointer, "counted", 8),
            (Distance, "word", 24),
        ];
        first.thing("table", POINTERS, 3, &table);
        first.a_thing("table_of_start", (0, 0), EXCEPT, 5, &[]);
        first.lines.push(["start", "table_of_start", "whose"]);
        first.to("whose");
        // a thread's own variable: whose function finds it, a number of the loader's, and its first value
        first.a_thing("here$tlv$init", (0, 0), FIRST_VALUES, 4, &[]);
        let (section, at) = first.put("here", (N_EXT, 0), VARIABLES, &[0; 24]);
        for (place, to) in [(at, "_tlv_bootstrap"), (at + 16, "here$tlv$init")] {
            let to = first.to(to);
            first.sections[section]
                .2
                .push([place, to | 3 << 25 | 1 << 27]);
        }
        let mut second = Made::new(is_arm);
        second.thing("counted", TEXT, 6, &[]);
        second.thing("by_its_address", TEXT, 7, &[]);
        second.thing("whose", TEXT, 8, &[]);
        second.thing("nobody_calls_it", TEXT, 9, &[]);
        second.thing("word", CONST, 10, &[]);
        // (a variable that several files may have: 64 bytes at a multiple of 32)
        for made in [&mut first, &mut second] {
            let i = made.to("zeros") as usize;
            made.symbols[i] = ("zeros".into(), N_EXT, 0, 5 << 8, 64);
        }
        let has = linked(
            "reaches",
            &[&first, &second],
            &["start", "unused"],
            &["start"],
        )
        .unwrap();
        let start = has.names["start"];
        assert_eq!(has.id(start), 1);
        assert_eq!(has.id(has.leads(start, 0, Call)), 6);
        let table = has.leads(start, 1, Address) - 8;
        assert_eq!(has.id(table), 3);
        assert_eq!(has.id(has.leads(table, 0, Pointer)), 7);
        assert_eq!(has.id(has.leads(table, 1, Pointer) - 8), 6);
        assert_eq!(has.id(has.leads(table, 2, Distance) - 24), 10);
        let here = has.leads(start, 2, Variable);
        assert_eq!(here, has.sections["__DATA,__thread_vars"].0);
        assert_eq!(has.id(has.long(here + 16)), 4);
        assert_eq!(has.long(here), has.names["_tlv_bootstrap"]);
        let zeros = has.sections["__DATA,__bss"];
        assert_eq!(
            (
                has.leads(start, 3, Address) - 16,
                zeros.1 - zeros.0,
                zeros.0 % 32
            ),
            (zeros.0, 64, 0)
        );
        // a program's set-up is another one than the library's
        assert_eq!(has.id(has.leads(start, 4, Call)), 0xf1);
        assert_eq!(has.id(has.leads(start, 5, Table)), 10);
        assert_eq!(has.leads(start, 6, Call), has.names["puts"]);
        let (lines, records) = has.unwinding();
        let [[line, its, whose]] = lines[..] else {
            panic!("one line")
        };
        assert_eq!((line, has.id(its), has.id(whose)), (start, 5, 8));
        let [[record, its, whose]] = records[..] else {
            panic!("one record")
        };
        assert_eq!((record, has.id(its), has.id(whose)), (start, 5, 8));
        for (id, count) in [(1, 1), (2, 0), (6, 1), (9, 0), (0xf0, 0)] {
            assert_eq!(has.count(&begin(id)), count, "{id}");
        }
    }
}

/// Of what several files have by one name a program has the first, or the one that says it's the only one, with its records of the unwinder's alone, though those name it by its
/// name; of what a file has to itself each file's; and texts that are the same are there once. What a file does before `main` isn't done for what others have, too.
#[test]
fn what_several_files_of_macos_have() {
    use How::*;
    for is_arm in [true, false] {
        let file = |id: u8, start: &'static str, text: &str| {
            let mut made = Made::new(is_arm);
            let refs = [
                (Call, "shared", 0),
                (Call, "hidden", 0),
                (Address, "same", 0),
                (Address, "its", 0),
                (Call, "chosen", 0),
            ];
            made.thing(start, TEXT, id, &refs);
            made.a_thing("shared", (N_EXT, N_WEAK_DEF), TEXT, id + 0x10, &[]);
            made.a_thing("table", (0, 0), EXCEPT, id + 0x20, &[]);
            made.a_thing("hidden", (0, 0), TEXT, id + 0x30, &[]);
            let weak = if id == 1 { N_WEAK_DEF } else { 0 };
            made.a_thing("chosen", (N_EXT, weak), TEXT, id + 0x40, &[]);
            made.a_thing("begins", (0, 0), TEXT, id + 0x50, &[]);
            let (section, at) = made.put("the pointer to it", (0, 0), FIRST, &[0; 8]);
            let to = made.to("begins");
            made.sections[section].2.push([at, to | 3 << 25 | 1 << 27]);
            made.lines.push(["shared", "table", "whose"]);
            // (one that doesn't do it, as compilers' own libraries have it, unless a file has the real one)
            made.a_thing("whose", (N_EXT, N_WEAK_DEF), TEXT, id + 0x60, &[]);
            made.put("same", (0, 0), STRINGS, b"the same text\0");
            made.put("its", (0, 0), STRINGS, text.as_bytes());
            made
        };
        let (one, two) = (file(1, "first", "one\0"), file(2, "second", "two\0"));
        let mut three = Made::new(is_arm);
        three.thing("whose", TEXT, 8, &[]);
        let (files, both) = ([&one, &two, &three], ["first", "second"]);
        let has = linked("several", &files, &both, &both).unwrap();
        let [first, second] = both.map(|name| has.names[name]);
        assert_eq!(has.leads(first, 0, Call), has.leads(second, 0, Call));
        assert_eq!(has.id(has.leads(first, 0, Call)), 0x11);
        assert_eq!(
            [first, second].map(|f| has.id(has.leads(f, 1, Call))),
            [0x31, 0x32]
        );
        assert_eq!(has.leads(first, 2, Address), has.leads(second, 2, Address));
        assert_eq!(has.text(has.leads(first, 2, Address)), "the same text");
        assert_eq!(
            [first, second].map(|f| has.text(has.leads(f, 3, Address))),
            ["one", "two"]
        );
        assert_eq!(has.count(b"the same text"), 1);
        assert_eq!(has.id(has.leads(first, 4, Call)), 0x42);
        let begins = |has: &Image| {
            let (from, to) = has.sections["__DATA,__mod_init_func"];
            let all = (from..to).step_by(8).map(|at| has.id(has.long(at)));
            all.collect::<Vec<_>>()
        };
        assert_eq!(begins(&has), [0x51, 0x52]);
        let alone = linked("several", &files, &both, &["second"]).unwrap();
        assert_eq!(begins(&alone), [0x52]);
        assert_eq!(alone.count(&begin(0x11)), 1);
        // (`first` calls `chosen`, and the second file's goes before its own: so that file is asked for. It has to do first what it does, whichever of the two is a linker's to choose.)
        let alone = linked("several", &files, &both, &["first"]).unwrap();
        assert_eq!(begins(&alone), [0x51, 0x52]);
        // (but for what says that it stays whatever refers to it)
        let mut stays = file(1, "first", "one\0");
        let i = stays.to("the pointer to it") as usize;
        stays.symbols[i].3 |= N_NO_DEAD_STRIP;
        let files = [&stays, &two, &three];
        let alone = linked("several", &files, &both, &["second"]).unwrap();
        assert_eq!(begins(&alone), [0x51, 0x52]);
        let (lines, records) = has.unwinding();
        assert_eq!((lines.len(), records.len()), (1, 1));
        assert_eq!(lines[0].map(|at| has.id(at)), [0x11, 0x21, 8]);
        assert_eq!(records[0].map(|at| has.id(at)), [0x11, 0x21, 8]);
    }
}

/// Each function has its own table for what's thrown there, also where one file has several: a linker knows one for each thing that it may put by itself. (Red first: each had the first one's, since
/// a program's object said that it may not be cut, and for ARM none of the tables had a name. What a function catches wasn't caught.) And a function without a table has who deals with a panic alone.
#[test]
fn each_function_of_macos_has_its_own_table() {
    for (is_arm, has_no_records) in [(true, true), (true, false), (false, true), (false, false)] {
        let mut made = Made::new(is_arm);
        made.has_no_records = has_no_records;
        let all = [("first", "a", 1), ("unused", "b", 2), ("second", "c", 3)];
        for (function, table, id) in all {
            made.thing(function, TEXT, id, &[(How::Call, "without", 0)]);
            made.a_thing(table, (0, 0), EXCEPT, id + 0x10, &[]);
            made.lines.push([function, table, "whose"]);
        }
        made.thing("whose", TEXT, 8, &[]);
        made.thing("without", TEXT, 4, &[]);
        made.lines.push(["without", "", "whose"]);
        let given = ["first", "unused", "second"];
        let has = linked("tables", &[&made], &given, &["first", "second"]).unwrap();
        let (lines, records) = has.unwinding();
        assert_eq!(records.is_empty(), has_no_records);
        let both = [lines, records];
        for mut all in both.into_iter().take(2 - usize::from(has_no_records)) {
            all.sort_by_key(|its| has.id(its[0]));
            let ids = all.iter().map(|[function, table, whose]| {
                let table = (*table != 0).then(|| has.id(*table));
                (has.id(*function), table, has.id(*whose))
            });
            let ids: Vec<_> = ids.collect();
            assert_eq!(ids, [(1, Some(0x11), 8), (3, Some(0x13), 8), (4, None, 8)]);
        }
    }
}

/// An address may have any number beside it: on ARM C++ marks a type's name so that others may have, too, by the highest bit of the address. And a distance may be to what has no name, as an assembler's
/// labels have none: a relocation says it by the section.
#[test]
fn what_lies_beside_a_reference_of_macos() {
    use How::*;
    for is_arm in [true, false] {
        let mut made = Made::new(is_arm);
        made.thing("unused", CONST, 1, &[]);
        made.thing("text", CONST, 2, &[]);
        let refs = [
            (Pointer, "text", i64::MIN),
            (NearPlace, "text", 0),
            (NearPlace, "text", 8),
        ];
        made.thing("start", POINTERS, 3, &refs);
        let has = linked("beside", &[&made], &["start", "unused"], &["start"]).unwrap();
        let start = has.names["start"];
        assert_eq!(has.id(has.leads(start, 0, Pointer) ^ 1 << 63), 2);
        assert_eq!(has.id(has.leads(start, 1, NearPlace)), 2);
        assert_eq!(has.id(has.leads(start, 2, NearPlace) - 8), 2);
        assert_eq!(has.count(&begin(1)), 0);
    }
}

/// Of a file that may not be cut each section is one thing, in a program, too, whichever name it has within: nobody takes it for a piece of what's before it. And its functions' tables are one thing
/// then, of which a linker would know the first alone: no library is made of it.
#[test]
fn a_thing_of_macos_that_is_named_within() {
    for is_arm in [true, false] {
        let mut made = Made::new(is_arm);
        made.is_cut = false;
        made.sections.push((TEXT, begin(1), Vec::new()));
        made.thing("second", TEXT, 2, &[]);
        let mut another = Made::new(is_arm);
        another.thing("first", TEXT, 3, &[]);
        // (nobody refers to it: the program asks for it by the name that's within)
        let (files, both) = ([&another, &made], ["first", "second"]);
        let has = linked("within", &files, &both, &both).unwrap();
        let second = has.names["second"];
        assert_eq!((has.id(second), has.id(second - 8)), (2, 1));
        assert!(has.begins.contains(&(second - 8)) && !has.begins.contains(&second));

        for (function, table, id) in [("first", "a", 1), ("second", "b", 2)] {
            made.thing(function, TEXT, id, &[]);
            made.a_thing(table, (0, 0), EXCEPT, id + 0x10, &[]);
            made.lines.push([function, table, "whose"]);
        }
        made.thing("whose", TEXT, 8, &[]);
        for has_no_records in [true, false] {
            made.has_no_records = has_no_records;
            let why = linked("within", &[&made], &["first"], &["first"]).err();
            let why = why.expect("an error");
            assert!(
                why.ends_with("a function's table within another thing"),
                "{why}"
            );
        }
    }
}

/// What has no name of its own belongs to the thing before it, and lies towards its section's alignment as in its file: an instruction may ask for that.
#[test]
fn what_has_no_name_lies_as_it_did_on_macos() {
    use How::*;
    for is_arm in [true, false] {
        let mut made = Made::new(is_arm);
        let refs = [(Address, "small", 12), (Address, "other", 0)];
        made.thing("start", TEXT, 1, &refs);
        for (name, len) in [("other", 8), ("unused", 12), ("small", 12)] {
            made.put(name, (N_EXT, 0), CONST, &vec![5; len]);
        }
        let section = made.section(CONST);
        made.sections[section].1.extend([4; 16]);
        let has = linked("lies", &[&made], &["start", "unused"], &["start"]).unwrap();
        let unnamed = has.leads(has.names["start"], 0, Address);
        assert_eq!(has.bytes[(unnamed - BASE) as usize..][..16], [4; 16]);
        assert_eq!(unnamed % 16, 0);
    }
}

/// slean's own object files say a distance in 4 bytes, by two relocations, too: where their functions are for the unwinder, of which they have the records alone.
#[test]
fn distances_in_4_bytes_on_macos() {
    use How::*;
    for is_arm in [true, false] {
        let mut made = Made::new(is_arm);
        made.is_sleans = true;
        made.thing("unused", TEXT, 1, &[]);
        made.thing("start", TEXT, 2, &[]);
        made.thing(
            "table",
            POINTERS,
            3,
            &[(Near, "start", 8), (Near, "text", -4)],
        );
        made.thing("text", CONST, 4, &[]);
        made.lines.extend([["unused", "", ""], ["start", "", ""]]);
        let has = linked("in4", &[&made], &["table", "unused"], &["table"]).unwrap();
        let table = has.names["table"];
        let start = has.leads(table, 0, Near) - 8;
        assert_eq!(has.id(start), 2);
        assert_eq!(has.id(has.leads(table, 1, Near) + 4), 4);
        assert_eq!(has.unwinding(), (vec![], vec![[start, 0, 0]]));
        assert_eq!(has.count(&begin(1)), 0);
    }
}

/// A file that doesn't say that it may be cut is one part for each of its sections.
#[test]
fn a_file_of_macos_that_may_not_be_cut() {
    for is_arm in [true, false] {
        let mut made = Made::new(is_arm);
        made.thing("start", TEXT, 1, &[(How::Pointer, "other", 0)]);
        made.thing("other", TEXT, 2, &[]);
        made.thing("behind", TEXT, 3, &[]);
        for (is_cut, count) in [(true, 0), (false, 1)] {
            made.is_cut = is_cut;
            let has = linked("whole", &[&made], &["start"], &["start"]).unwrap();
            let start = has.names["start"];
            assert_eq!(has.id(has.leads(start, 0, How::Pointer)), 2);
            assert_eq!(has.count(&begin(3)), count);
        }
    }
}

/// spec 016: a program has the entries of `lean_export`'s list that it uses, and finds where the list begins and where it ends.
#[test]
fn a_program_for_macos_has_the_exports_that_it_uses() {
    use How::*;
    let (begins, ends) = (format!("{BEGIN}{EXPORTS}"), format!("{END}{EXPORTS}"));
    for is_arm in [true, false] {
        let mut made = Made::new(is_arm);
        made.thing("used", TEXT, 1, &[(Table, &begins, 0), (Address, &ends, 0)]);
        made.thing("unused", TEXT, 2, &[]);
        for (name, len) in [("nobodys", 0u64), ("used", 4), ("unused", 6)] {
            made.put(&format!("text of {name}"), (0, 0), CONST, name.as_bytes());
            let entry = [[0; 8], len.to_le_bytes()].concat();
            let (section, at) = made.put(&format!("entry of {name}"), (0, 0), LIST, &entry);
            let to = made.to(&format!("text of {name}"));
            made.sections[section].2.push([at, to | 3 << 25 | 1 << 27]);
        }
        let has = linked("exports", &[&made], &["used", "unused"], &["used"]).unwrap();
        let used = has.names["used"];
        let list = (has.leads(used, 0, Table)..has.leads(used, 1, Address)).step_by(16);
        let list = list.map(|at| {
            let (from, len) = ((has.long(at) - BASE) as usize, has.long(at + 8) as usize);
            String::from_utf8(has.bytes[from..from + len].to_vec()).unwrap()
        });
        assert_eq!(list.collect::<Vec<_>>(), ["", "used"]);
    }
}

/// A file that's cut somewhere is an error, and so is a section of which nobody knows what a program does with it, or a reference to something behind what a linker makes for a name.
#[test]
fn what_is_no_object_file_of_macos() {
    for (is_arm, of) in [(true, System::MacArm), (false, System::MacX86)] {
        let mut made = Made::new(is_arm);
        made.thing("start", TEXT, 1, &[(How::Call, "whose", 0)]);
        made.a_thing("table", (0, 0), EXCEPT, 2, &[]);
        made.thing("whose", TEXT, 3, &[]);
        made.lines.push(["start", "table", "whose"]);
        let whole = made.bytes();
        assert!(read("whole", &whole, of).is_ok());
        for cut in 0..whole.len() {
            assert!(read("cut", &whole[..cut], of).is_err(), "at {cut}");
        }
        // (a name without a line before it is none of C's, which another file could have)
        made.thing("section$here", TEXT, 5, &[]);
        let bytes = made.bytes();
        let its = read("one", &bytes, of).unwrap();
        let named = its.symbols.iter().find(|s| *s.name == *b"section$here");
        assert!(named.unwrap().local);
        made.to("section$of$another");
        let why = read("one", &made.bytes(), of).err().expect("an error");
        assert_eq!(why, "`section$of$another`: no name of C's");
        made.symbols.pop();
        for how in [How::Variable, How::Table]
            .into_iter()
            .take(1 + usize::from(is_arm))
        {
            let mut behind = Made::new(is_arm);
            behind.thing("start", TEXT, 1, &[(how, "another", 8)]);
            let why = read("one", &behind.bytes(), of).err().expect("an error");
            assert!(why.starts_with("a reference to more than"), "{why}");
        }
        made.thing("odd", ("__DATA", "__odd", 0), 4, &[]);
        let why = read("one", &made.bytes(), of).err().expect("an error");
        assert_eq!(why, "__DATA,__odd: what does a program do with it?");
    }
}
