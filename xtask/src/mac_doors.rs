//! spec 015 FR18, spec 035 FR10 on macOS: the libraries by which a user's library gets what it calls of Lean's own from `lean`.
//!
//! On macOS a library says of each name that it takes from another one which library that is. One that a user's C code is in was linked against
//! Lean's, so the system looks for these names in the library that's called so, and in no other; and it takes no second one of that name into a
//! process. `lean` has what it has of Lean's in its program. So the toolchain has libraries of the same names in [`DIRECTORY`], for `lean`
//! alone, which have nothing but the names: `libleanshared.dylib` has all of them, and the others pass on to that one ([`passes_on`]).
//!
//! **A function** there is a few instructions that jump to the address in its place ([`Processor::jump`]), with the place's own address in a register
//! that no caller expects anything of. `lean` fills the places before it loads anybody else (slean-ir's `jit::plugin::doors`): with where the
//! function is, or for all that nobody has asked for yet with what finds that out. **A constant** is 8 bytes, which it fills too. The places come one
//! behind the other in the order of the functions, and so do their jumps, so that a place says which function it is of. One name more, [`HEAD`], has
//! the numbers that say where all that is, and how much of it.
//!
//! The files are written here byte by byte, with no compiler and no linker, and signed as a linker signs what nobody has a certificate for: by the
//! hash of each page.

use crate::platform::Platform;
use sha2::{Digest as _, Sha256};
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

/// Where the files are in a toolchain.
const DIRECTORY: &str = "lib/lean/doors";

/// The one that has all names.
const ALL: &str = "libleanshared.dylib";
/// Those that a user's library may name besides.
const OTHERS: [&str; 5] = [
    "libInit_shared.dylib",
    "libLake_shared.dylib",
    "libleanshared_1.dylib",
    "libleanshared_2.dylib",
    "libleanshared_3.dylib",
];

/// The name of what the library says of itself, before the first jump: at which of the file's addresses this is, and the first jump, the first place
/// and the first constant; and how many functions there are, and how many constants. 8 bytes each.
const HEAD: &str = "slean_door";
/// How many bytes that has.
const HEAD_LEN: usize = 48;

/// What stands at a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Is {
    Function,
    Constant,
}

/// The processor that a library is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Processor {
    Arm,
    Intel,
}

/// How many bytes a function's jump has.
const JUMP: usize = 16;
/// How many bytes a place has, and a constant.
const PLACE: usize = 8;
/// A segment begins at one of these (an ARM Mac's page).
const PAGE: usize = 0x4000;
/// Where the code is: behind all that's said of the file.
const CODE_AT: usize = 0x1000;

impl Processor {
    fn of(platform: Platform) -> Processor {
        match platform.is_x86_64() {
            true => Processor::Intel,
            false => Processor::Arm,
        }
    }

    /// The instructions at `at` that jump to the address in `place`, whose own address is in `x16` then, or in `r11`.
    fn jump(self, at: usize, place: usize) -> [u8; JUMP] {
        let mut out = [0xcc; JUMP];
        match self {
            Processor::Arm => {
                let pages = (place / 4096) as u32 - (at / 4096) as u32;
                let all = [
                    // adrp x16, place's page; add x16, x16, the rest; ldr x17, [x16]; br x17
                    0x9000_0010 | (pages & 3) << 29 | (pages >> 2) << 5,
                    0x9100_0210 | (place as u32 & 0xfff) << 10,
                    0xf940_0211,
                    0xd61f_0220,
                ];
                for (to, one) in out.chunks_mut(4).zip(all) {
                    to.copy_from_slice(&u32::to_le_bytes(one));
                }
            }
            Processor::Intel => {
                // lea r11, [rip + how far]; jmp [r11]
                out[..3].copy_from_slice(&[0x4c, 0x8d, 0x1d]);
                out[3..7].copy_from_slice(&((place - (at + 7)) as u32).to_le_bytes());
                out[7..10].copy_from_slice(&[0x41, 0xff, 0x23]);
            }
        }
        out
    }
}

/// Where each file is in a toolchain.
pub fn files() -> impl Iterator<Item = String> {
    std::iter::once(ALL).chain(OTHERS).map(file_of)
}

/// Where the file of the library `name` is in a toolchain. It's called otherwise than the library: where `DYLD_LIBRARY_PATH` is set, as `lake env` does, the system
/// looks in the directories there first, by the last part of the path that it's given, and slean's own library of that name is in one of them.
fn file_of(name: &str) -> String {
    format!("{DIRECTORY}/{}", called(name))
}

/// What the file of the library `name` is called.
fn called(name: &str) -> String {
    format!("to_{name}")
}

/// Gives `toolchain`, one for macOS, the libraries: with the names that official Lean's have of the modules in `host`, the toolchain for this machine that its
/// core comes from, or itself, as the `lean` there says them; and with the functions that slean's own `libleanshared` has besides: C code calls
/// the runtime by those. One that has no `libleanshared` gets none: that's the toolchain that only trains (spec 035 FR10), and nobody links a library against that.
pub fn add(toolchain: &Path, host: &Path) -> Result<(), String> {
    let library = toolchain.join("lib/lean").join(ALL);
    if !library.is_file() {
        return Ok(());
    }
    let (lean, core) = (host.join("bin/lean"), host.join("lib/lean"));
    let mut lean = Command::new(lean);
    let said = lean.arg("--slean-library-names").arg(core).output();
    let said = said.map_err(|e| format!("the names of Lean's libraries: {e}"))?;
    if !said.status.success() {
        let why = String::from_utf8_lossy(&said.stderr);
        return Err(format!("the names of Lean's libraries: {why}"));
    }
    let mut names = BTreeMap::new();
    for line in String::from_utf8_lossy(&said.stdout).lines() {
        // (`libleanshared f l_Lean_f`, `libleanshared i initialize_Lean`, `libInit_shared 8 l_c`)
        let mut words = line.split(' ').skip(1);
        let (Some(is), Some(name)) = (words.next(), words.next()) else {
            return Err(format!("no name of Lean's libraries: {line}"));
        };
        let is = match is {
            "f" | "i" => Is::Function,
            _ => Is::Constant,
        };
        names.insert(name.to_string(), is);
    }
    let data = crate::symbols::object_data_symbols(&library)?;
    for name in crate::shared_lib::called_by_c(&library)? {
        if !data.contains_key(&name) {
            names.entry(name).or_insert(Is::Function);
        }
    }
    write(toolchain, &names, crate::platform::made_for())?;
    let of = |kind| names.values().filter(|is| **is == kind).count();
    let (functions, constants) = (of(Is::Function), of(Is::Constant));
    eprintln!("{DIRECTORY}: {functions} functions and {constants} constants (spec 015 FR18)");
    Ok(())
}

/// Writes the libraries into the toolchain at `root`, by what stands at each name.
fn write(root: &Path, names: &BTreeMap<String, Is>, platform: Platform) -> Result<(), String> {
    let dir = root.join(DIRECTORY);
    let why = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    std::fs::create_dir_all(&dir).map_err(|e| why(&dir, e))?;
    let processor = Processor::of(platform);
    let put = |name: &str, bytes: Vec<u8>| {
        let file = root.join(file_of(name));
        std::fs::write(&file, bytes).map_err(|e| why(&file, e))
    };
    put(ALL, with_names(names, processor))?;
    OTHERS
        .into_iter()
        .try_for_each(|name| put(name, passes_on(name, processor)))
}

/// The library that has `names`.
fn with_names(names: &BTreeMap<String, Is>, processor: Processor) -> Vec<u8> {
    let functions = names.values().filter(|is| **is == Is::Function).count();
    let others = names.len() - functions;
    let jumps = CODE_AT + HEAD_LEN;
    let places = (jumps + JUMP * functions).next_multiple_of(PAGE);
    let constants = places + PLACE * functions;
    let head = [CODE_AT, jumps, places, constants, functions, others];
    let mut code = head
        .map(|n| (n as u64).to_le_bytes())
        .as_flattened()
        .to_vec();
    let mut all = BTreeMap::from([(HEAD.to_string(), CODE_AT)]);
    let (mut place, mut constant) = (places, constants);
    for (name, is) in names {
        let at = match is {
            Is::Function => {
                let at = CODE_AT + code.len();
                code.extend(processor.jump(at, place));
                place += PLACE;
                at
            }
            Is::Constant => {
                constant += PLACE;
                constant - PLACE
            }
        };
        all.insert(name.clone(), at);
    }
    let its = Contents {
        code,
        zeros: constant - places,
        names: all,
        passes_on_to: None,
    };
    file(ALL, &its, processor)
}

/// The library `name`, which has no names itself: who looks for one there gets it from the one that has them.
fn passes_on(name: &str, processor: Processor) -> Vec<u8> {
    let its = Contents {
        passes_on_to: Some(ALL),
        ..Contents::default()
    };
    file(name, &its, processor)
}

#[derive(Default)]
struct Contents<'a> {
    code: Vec<u8>,
    /// How many bytes come behind the code that are zeros at first.
    zeros: usize,
    /// Each name with its address.
    names: BTreeMap<String, usize>,
    passes_on_to: Option<&'a str>,
}

/// The dynamic library `name` in Apple's format (Mach-O), signed.
fn file(name: &str, its: &Contents<'_>, processor: Processor) -> Vec<u8> {
    let code_end = (CODE_AT + its.code.len()).next_multiple_of(PAGE);
    let rest_at = code_end + its.zeros.next_multiple_of(PAGE);
    let tree = tree(&its.names);
    // (behind the names a table of symbols, which has none)
    let symbols_at = code_end + tree.len();
    let rest = [&*tree, &[0; 16]].concat();
    let signature_at = code_end + rest.len();
    let signature_len = signature_len(name, signature_at);
    let end = signature_at + signature_len;

    let mut commands = vec![segment(
        "__TEXT",
        [0, code_end, 0, code_end],
        READ | RUN,
        (!its.code.is_empty()).then_some(("__text", [CODE_AT, its.code.len(), CODE_AT], HAS_CODE)),
    )];
    if its.zeros != 0 {
        let at = [code_end, rest_at - code_end, 0, 0];
        let zeros = ("__bss", [code_end, its.zeros, 0], ZEROS);
        commands.push(segment("__DATA", at, READ | WRITE, Some(zeros)));
    }
    let linkedit = [rest_at, end - code_end, code_end, end - code_end];
    let linkedit = [
        linkedit[0],
        linkedit[1].next_multiple_of(PAGE),
        linkedit[2],
        linkedit[3],
    ];
    commands.push(segment("__LINKEDIT", linkedit, READ, None));
    // (its version, and the one that it can stand for: newer than any that a library was linked against)
    let new = 1000 << 16;
    commands.push(by_name(
        LC_ID_DYLIB,
        &[1, new, new],
        &format!("@rpath/{name}"),
    ));
    let u = |n: usize| u32::try_from(n).expect("a file of less than 4 GiB");
    let names = [u(code_end), u(tree.len())];
    let dyld_info = [&[0; 8][..], &names].concat();
    commands.push(command(LC_DYLD_INFO_ONLY, &words(&dyld_info)));
    commands.push(command(
        LC_SYMTAB,
        &words(&[u(symbols_at), 0, u(symbols_at), 16]),
    ));
    commands.push(command(LC_DYSYMTAB, &words(&[0; 18])));
    let made_of = Sha256::new()
        .chain_update(name)
        .chain_update(&its.code)
        .chain_update(&rest);
    commands.push(command(LC_UUID, &made_of.finalize()[..16]));
    // (macOS 11, by the SDK of 15.5, as `kit::MACOS_VERSIONS` has it for all of slean's)
    let versions = [1, 11 << 16, 15 << 16 | 5 << 8, 0];
    commands.push(command(LC_BUILD_VERSION, &words(&versions)));
    let system = "/usr/lib/libSystem.B.dylib";
    commands.push(by_name(LC_LOAD_DYLIB, &[2, 1351 << 16, 1 << 16], system));
    if let Some(other) = its.passes_on_to {
        // (by its file, which lies beside this one)
        let other = format!("@loader_path/{}", called(other));
        commands.push(by_name(LC_REEXPORT_DYLIB, &[2, new, new], &other));
    }
    let signature = [u(signature_at), u(signature_len)];
    commands.push(command(LC_CODE_SIGNATURE, &words(&signature)));

    let (kind, model) = match processor {
        Processor::Arm => (0x0100_000c, 0),
        Processor::Intel => (0x0100_0007, 3),
    };
    let passes_on = if its.passes_on_to.is_none() {
        NO_REEXPORTS
    } else {
        0
    };
    let head = [
        0xfeed_facf,
        kind,
        model,
        DYLIB,
        u(commands.len()),
        u(commands.iter().map(Vec::len).sum()),
        COMPLETE | FOR_THE_LOADER | TWO_LEVELS | passes_on,
        0,
    ];
    let mut out = words(&head);
    out.extend(commands.into_iter().flatten());
    assert!(out.len() <= CODE_AT);
    out.resize(CODE_AT, 0);
    out.extend(&its.code);
    out.resize(code_end, 0);
    out.extend(rest);
    out.extend(signature_of(&out, name, code_end));
    assert_eq!(out.len(), end);
    out
}

// The numbers of `mach-o/loader.h`.
const DYLIB: u32 = 6;
const COMPLETE: u32 = 1;
const FOR_THE_LOADER: u32 = 4;
const TWO_LEVELS: u32 = 0x80;
const NO_REEXPORTS: u32 = 0x10_0000;
const LC_SYMTAB: u32 = 2;
const LC_DYSYMTAB: u32 = 0xb;
const LC_LOAD_DYLIB: u32 = 0xc;
const LC_ID_DYLIB: u32 = 0xd;
const LC_SEGMENT_64: u32 = 0x19;
const LC_UUID: u32 = 0x1b;
const LC_CODE_SIGNATURE: u32 = 0x1d;
const LC_BUILD_VERSION: u32 = 0x32;
const LC_REEXPORT_DYLIB: u32 = 0x8000_001f;
const LC_DYLD_INFO_ONLY: u32 = 0x8000_0022;
const READ: u32 = 1;
const WRITE: u32 = 2;
const RUN: u32 = 4;
/// A section of instructions alone.
const HAS_CODE: u32 = 0x8000_0400;
/// A section that has no bytes in the file.
const ZEROS: u32 = 1;

fn words(all: &[u32]) -> Vec<u8> {
    all.iter().flat_map(|n| n.to_le_bytes()).collect()
}

/// A load command: what the system does with the file.
fn command(kind: u32, body: &[u8]) -> Vec<u8> {
    let size = (8 + body.len()).next_multiple_of(8);
    let mut out = words(&[kind, size as u32]);
    out.extend(body);
    out.resize(size, 0);
    out
}

/// A load command about the library `name`.
fn by_name(kind: u32, says: &[u32], name: &str) -> Vec<u8> {
    let mut body = words(&[12 + 4 * says.len() as u32]);
    body.extend(words(says));
    body.extend(name.bytes());
    body.push(0);
    command(kind, &body)
}

/// The segment `name`: `at` which address, how many bytes there, where in the file, and how many of these; what `may` be done with it; and the
/// section in it, with its address, its bytes and its place in the file.
fn segment(
    name: &str,
    at: [usize; 4],
    may: u32,
    section: Option<(&str, [usize; 3], u32)>,
) -> Vec<u8> {
    let named = |name: &str| {
        let mut out = [0; 16];
        out[..name.len()].copy_from_slice(name.as_bytes());
        out
    };
    let long = |n: usize| (n as u64).to_le_bytes();
    let mut body = named(name).to_vec();
    body.extend(at.map(long).as_flattened());
    body.extend(words(&[may, may, u32::from(section.is_some()), 0]));
    if let Some((its, [at, len, file], kind)) = section {
        body.extend(named(its));
        body.extend(named(name));
        body.extend([at, len].map(long).as_flattened());
        // (at a multiple of 16)
        body.extend(words(&[file as u32, 4, 0, 0, kind, 0, 0, 0]));
    }
    command(LC_SEGMENT_64, &body)
}

/// A number, 7 bits a byte, the lowest first, all but the last one with the highest bit set.
fn put_number(out: &mut Vec<u8>, mut n: usize) {
    while n >= 0x80 {
        out.push(n as u8 | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

/// How many bytes [`put_number`] takes for it.
fn len_of_number(n: usize) -> usize {
    (usize::BITS - n.leading_zeros()).max(1).div_ceil(7) as usize
}

/// A place in the names' tree, where some begin alike.
struct Node<'a> {
    /// The address of the name that ends here.
    ends: Option<usize>,
    /// How each goes on, and the number of the place that it leads to.
    on: Vec<(&'a [u8], usize)>,
}

/// The names with their addresses, as the system's loader reads them: a tree of what they begin with. (Each with an underscore before it, as a name in C
/// has there.)
fn tree(names: &BTreeMap<String, usize>) -> Vec<u8> {
    let all: Vec<(Vec<u8>, usize)> = names
        .iter()
        .map(|(name, at)| ([b"_", name.as_bytes()].concat(), *at))
        .collect();
    let mut nodes = Vec::new();
    grow(&mut nodes, &all, 0);
    let says = |at: usize| 1 + len_of_number(at);
    // Where each is depends on how long the numbers are that say where the others are: from the shortest on until nothing changes.
    let mut at = vec![0; nodes.len()];
    let mut end = 0;
    loop {
        let mut next = 0;
        let is_there = nodes.iter().enumerate().fold(true, |is_there, (i, node)| {
            let was = std::mem::replace(&mut at[i], next);
            let ends = node.ends.map_or(1, |its| {
                let len = says(its);
                len_of_number(len) + len
            });
            let on = node.on.iter();
            let on = on.map(|(name, to)| name.len() + 1 + len_of_number(at[*to]));
            next += ends + 1 + on.sum::<usize>();
            is_there && was == at[i]
        });
        if is_there && end == next {
            break;
        }
        end = next;
    }
    let mut out = Vec::with_capacity(end.next_multiple_of(8));
    for (i, node) in nodes.iter().enumerate() {
        assert_eq!(out.len(), at[i]);
        match node.ends {
            Some(its) => {
                put_number(&mut out, says(its));
                // (an address, and nothing special of it)
                out.push(0);
                put_number(&mut out, its);
            }
            None => out.push(0),
        }
        out.push(u8::try_from(node.on.len()).expect("fewer than 256 ways on"));
        for (name, to) in &node.on {
            out.extend(*name);
            out.push(0);
            put_number(&mut out, at[*to]);
        }
    }
    out.resize(out.len().next_multiple_of(8), 0);
    out
}

/// The tree of `names`, which are sorted and all begin with the same `len` bytes, behind `nodes`; its number there.
fn grow<'a>(nodes: &mut Vec<Node<'a>>, names: &'a [(Vec<u8>, usize)], len: usize) -> usize {
    let number = nodes.len();
    nodes.push(Node {
        ends: None,
        on: Vec::new(),
    });
    let mut rest = names;
    if let Some((first, at)) = rest.first()
        && first.len() == len
    {
        nodes[number].ends = Some(*at);
        rest = &rest[1..];
    }
    while let Some((first, _)) = rest.first() {
        let alike = rest.partition_point(|(name, _)| name[len] == first[len]);
        let (these, others) = rest.split_at(alike);
        // (sorted: what the first and the last have in common all have)
        let last = &these[these.len() - 1].0;
        let common = first.iter().zip(last).take_while(|(a, b)| a == b).count();
        let to = grow(nodes, these, common);
        nodes[number].on.push((&first[len..common], to));
        rest = others;
    }
    number
}

/// The pages that a signature has the hashes of.
const SIGNED: usize = 4096;
/// How many bytes the head of the list of these has.
const LIST_HEAD: usize = 88;

/// How many bytes the signature has of a file whose first `len` bytes it's of.
fn signature_len(name: &str, len: usize) -> usize {
    20 + LIST_HEAD + name.len() + 1 + 32 * len.div_ceil(SIGNED)
}

/// The signature that says of each page of `code` what it is, and nothing of who made it: a linker's (`cs_blobs.h`). The first `runs` bytes are the segment
/// that has instructions.
fn signature_of(code: &[u8], name: &str, runs: usize) -> Vec<u8> {
    let u = |n: usize| (n as u32).to_be_bytes();
    let len = signature_len(name, code.len());
    let hashes_at = LIST_HEAD + name.len() + 1;
    let mut out = Vec::with_capacity(len);
    // one part, the list, which begins behind these 20 bytes
    out.extend([0xfade_0cc0, len, 1, 0, 20].map(u).as_flattened());
    let head = [
        0xfade_0c02,
        len - 20,
        // the version that says where the segment with instructions is
        0x2_0400,
        // made for the moment, and by a linker
        0x2_0002,
        hashes_at,
        LIST_HEAD,
        0,
        code.len().div_ceil(SIGNED),
        code.len(),
    ];
    out.extend(head.map(u).as_flattened());
    // 32 bytes for each page of 2 to the 12th, by SHA-256
    out.extend([32, 2, 0, 12]);
    out.extend([0; 16]);
    let where_it_runs = [0, 0, runs as u64, 0];
    out.extend(where_it_runs.map(u64::to_be_bytes).as_flattened());
    out.extend(name.bytes());
    out.push(0);
    for page in code.chunks(SIGNED) {
        out.extend(Sha256::digest(page));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use object::LittleEndian as Le;
    use object::macho::MachHeader64;
    use object::read::macho::{MachHeader as _, MachOFile64, Segment as _};
    use object::{Object as _, ObjectSection as _, ObjectSegment as _};

    /// As many functions that no table of theirs fits on a page, some of whose names begin as others do, and a few constants.
    fn some() -> BTreeMap<String, Is> {
        let mut names: BTreeMap<String, Is> = (0..3000)
            .map(|i| (format!("l_Lean_Name_{i}"), Is::Function))
            .collect();
        for name in ["l_Lean", "l_Lean_Name", "initialize_Lean", "lean_dec"] {
            names.insert(name.into(), Is::Function);
        }
        for name in ["l_Lean_list", "l_Lean_Name_7___closed", "l_z"] {
            names.insert(name.into(), Is::Constant);
        }
        names
    }

    fn number(bytes: &[u8], at: &mut usize) -> usize {
        let (mut n, mut bits) = (0, 0);
        loop {
            let byte = bytes[*at];
            *at += 1;
            n |= usize::from(byte & 0x7f) << bits;
            bits += 7;
            if byte < 0x80 {
                return n;
            }
        }
    }

    /// The address of `name` in the tree, as the system's loader looks it up.
    fn found(tree: &[u8], name: &str) -> Option<usize> {
        let whole = format!("_{name}");
        let (mut left, mut node) = (whole.as_bytes(), 0);
        loop {
            let mut at = node;
            let says = number(tree, &mut at);
            if left.is_empty() {
                assert!(says == 0 || tree[at] == 0, "an address");
                at += 1;
                return (says != 0).then(|| number(tree, &mut at));
            }
            at += says;
            let ways = tree[at];
            at += 1;
            let mut on = None;
            for _ in 0..ways {
                let end = at + tree[at..].iter().position(|b| *b == 0).unwrap();
                let its = &tree[at..end];
                at = end + 1;
                let to = number(tree, &mut at);
                if let Some(rest) = left.strip_prefix(its) {
                    on = Some((rest, to));
                }
            }
            (left, node) = on?;
        }
    }

    fn exports(file: &[u8]) -> &[u8] {
        let header = MachHeader64::<Le>::parse(file, 0).unwrap();
        let mut commands = header.load_commands(Le, file, 0).unwrap();
        while let Some(command) = commands.next().unwrap() {
            if let Some(info) = command.dyld_info().unwrap() {
                let at = info.export_off.get(Le) as usize;
                return &file[at..at + info.export_size.get(Le) as usize];
            }
        }
        panic!("no names")
    }

    /// spec 015 FR18: each name is found, and no other; a function's address is that of its own jump, and a constant's 8 bytes of its own.
    #[test]
    fn each_name_has_its_place() {
        for processor in [Processor::Arm, Processor::Intel] {
            let names = some();
            let bytes = with_names(&names, processor);
            let tree = exports(&bytes);
            let at = |name: &str| found(tree, name).unwrap_or_else(|| panic!("{name}"));
            // (that part lies in the file as it does in memory)
            let head = bytes[at(HEAD)..][..HEAD_LEN].chunks(8);
            let head = head.map(|n| u64::from_le_bytes(n.try_into().unwrap()) as usize);
            let head: Vec<usize> = head.collect();
            let [here, code, places, constants, functions, others] = head[..] else {
                panic!("{head:?}")
            };
            assert_eq!((here, code), (at(HEAD), here + HEAD_LEN));
            assert_eq!((functions, others), (3004, 3));
            assert_eq!(constants - places, PLACE * functions);
            let of = |kind| names.iter().filter(move |(_, is)| **is == kind);
            for (i, (name, _)) in of(Is::Function).enumerate() {
                assert_eq!(at(name), code + JUMP * i, "{name}");
            }
            for (i, (name, _)) in of(Is::Constant).enumerate() {
                assert_eq!(at(name), constants + PLACE * i, "{name}");
            }
            for name in [
                "",
                "l_",
                "l_Lean_Name_",
                "l_Lean_Name_3000",
                "l_Lean_Name_70000",
                "m",
            ] {
                assert_eq!(found(tree, name), None, "{name}");
            }
            assert!(found(exports(&passes_on(OTHERS[0], processor)), "l_Lean").is_none());
        }
    }

    /// spec 015 FR18: no file is called as one of Lean's libraries, for which the system may look elsewhere first. Inside it has that library's name, and what it passes on to is a
    /// file that's there. (On a Mac each package with C code was refused where one of the two wasn't so.)
    #[test]
    fn each_file_leads_to_one_that_is_there() {
        let root = std::env::temp_dir().join(format!("slean-doors-{}", std::process::id()));
        write(&root, &some(), Platform::DarwinAarch64).unwrap();
        let names: Vec<&str> = std::iter::once(ALL).chain(OTHERS).collect();
        for (file, name) in files().zip(&names) {
            let path = root.join(&file);
            let called = path.file_name().unwrap().to_str().unwrap();
            assert!(!names.contains(&called), "{file}");
            let bytes = std::fs::read(&path).unwrap();
            let header = MachHeader64::<Le>::parse(&*bytes, 0).unwrap();
            let mut commands = header.load_commands(Le, &*bytes, 0).unwrap();
            let (mut own, mut passes_on) = (Vec::new(), Vec::new());
            while let Some(command) = commands.next().unwrap() {
                let name = |its: &object::macho::DylibCommand<Le>| {
                    let name = command.string(Le, its.dylib.name).unwrap();
                    String::from_utf8_lossy(name).into_owned()
                };
                match command.cmd().0 {
                    LC_ID_DYLIB => own.push(name(command.data().unwrap())),
                    LC_REEXPORT_DYLIB => passes_on.push(name(command.data().unwrap())),
                    LC_LOAD_DYLIB => {
                        let system = name(command.data().unwrap());
                        assert_eq!(system, "/usr/lib/libSystem.B.dylib");
                    }
                    _ => {}
                }
            }
            assert_eq!(own, [format!("@rpath/{name}")]);
            assert_eq!(passes_on.len(), usize::from(*name != ALL), "{file}");
            for to in passes_on {
                let beside = to.strip_prefix("@loader_path/").unwrap();
                assert!(path.with_file_name(beside).is_file(), "{file}: {to}");
            }
        }
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 035 FR10: the toolchain that only trains has no `libleanshared`, and is made without these. (An Apple Silicon release begins with one: no other build has none.)
    #[test]
    fn a_toolchain_that_only_trains_has_none() {
        let root = std::env::temp_dir().join(format!("slean-trains-{}", std::process::id()));
        std::fs::create_dir_all(root.join("lib/lean")).unwrap();
        add(&root, &root).unwrap();
        assert!(!root.join(DIRECTORY).exists());
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// The file is one that a reader of the format takes: its parts lie where it says, one behind the other; the places take no room in it; and each page's hash is
    /// in the signature, which ends it.
    #[test]
    fn the_file_is_what_it_says() {
        for (bytes, parts) in [
            (with_names(&some(), Processor::Arm), 3),
            (with_names(&some(), Processor::Intel), 3),
            (passes_on("libInit_shared.dylib", Processor::Arm), 2),
        ] {
            let file = MachOFile64::<Le>::parse(&*bytes).unwrap();
            let mut end = 0;
            let segments: Vec<_> = file.segments().collect();
            assert_eq!(segments.len(), parts);
            for segment in &segments {
                assert_eq!(segment.address() % PAGE as u64, 0);
                assert_eq!(segment.address(), end);
                end = segment.address() + segment.size();
            }
            for section in file.sections() {
                assert_eq!(section.address() % section.align(), 0);
            }
            let header = MachHeader64::<Le>::parse(&*bytes, 0).unwrap();
            let mut commands = header.load_commands(Le, &*bytes, 0).unwrap();
            let (mut signature, mut others) = (0..0, Vec::new());
            while let Some(command) = commands.next().unwrap() {
                if let Some((its, _)) = command.segment_64().unwrap()
                    && its.name() == b"__DATA"
                {
                    assert_eq!(its.filesize.get(Le), 0);
                }
                if command.cmd() == object::macho::LC_CODE_SIGNATURE {
                    let its: &object::macho::LinkeditDataCommand<Le> = command.data().unwrap();
                    let at = its.dataoff.get(Le) as usize;
                    signature = at..at + its.datasize.get(Le) as usize;
                }
                if let Some(its) = command.dylib().unwrap() {
                    let name = command.string(Le, its.dylib.name).unwrap();
                    others.push(String::from_utf8_lossy(name).into_owned());
                }
            }
            assert_eq!(signature.end, bytes.len());
            let pages = signature.start.div_ceil(SIGNED);
            assert_eq!(crate::macho::signed_pages(&bytes), Some((0, pages)));
            let system = "/usr/lib/libSystem.B.dylib".to_string();
            assert!(others.contains(&system), "{others:?}");
        }
    }

    /// A jump is what clang makes of `adrp x16, _p@PAGE; add x16, x16, _p@PAGEOFF; ldr x17, [x16]; br x17`, or of `leaq _p(%rip), %r11; jmpq *(%r11)`, and `ld64.lld`
    /// puts at the same address, for a place at the same one.
    #[test]
    fn a_jump_is_what_an_assembler_makes_of_it() {
        let arm = [
            0xb0, 0, 0, 0x90, 0x10, 2, 0x0d, 0x91, 0x11, 2, 0x40, 0xf9, 0x20, 2, 0x1f, 0xd6,
        ];
        assert_eq!(Processor::Arm.jump(0x22c8, 0x16340), arm);
        let intel = [0x4c, 0x8d, 0x1d, 0x81, 0x30, 1, 0, 0x41, 0xff, 0x23];
        let made = Processor::Intel.jump(0x22b8, 0x15340);
        assert_eq!(made.split_at(10), (&intel[..], &[0xcc; 6][..]));
    }
}
