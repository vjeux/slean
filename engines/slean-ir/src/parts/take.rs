//! spec 035 FR51: the object file of what a program uses of slean's library ([`super`]). Every link of such a program makes one.

use super::*;
use crate::code::{FxMap, FxSet};
use slean_base::concurrency::par_map;
use slean_olean::archive::ReadOnlyMap;
use std::collections::BTreeSet;
use std::io::Write as _;
use std::path::Path;

/// slean's library in parts, a toolchain's [`FILE`].
pub struct Library {
    file: ReadOnlyMap,
    index: Vec<u8>,
}

/// What's known of a part without reading it.
struct Head<'a> {
    kind: Kind,
    align: u64,
    size: u64,
    needs: &'a [u8],
}

/// Some parts, packed together.
struct Frame {
    parts: std::ops::Range<usize>,
    bytes: std::ops::Range<usize>,
    long: usize,
}

/// The library, opened.
pub struct Parts<'a> {
    processor: Processor,
    file: &'a [u8],
    counts: Counts,
    names: Vec<(&'a [u8], bool)>,
    commons: Vec<Unwinding>,
    frames: Vec<Frame>,
    /// What every program has.
    always: Vec<u32>,
    given: FxMap<&'a [u8], (u32, Named<'a>)>,
    parts: Vec<Head<'a>>,
}

/// What a relocation of the object is to.
#[derive(Clone, Copy)]
enum Symbol {
    /// Where a kind's section begins.
    Section(Kind),
    /// And where it ends.
    End(Kind),
    Name(u32),
    /// A variable of each thread's own, at this place in its section.
    Thread(Kind, u64),
}

/// A relocation of the object.
struct Relocation {
    at: u64,
    how: u32,
    to: Symbol,
    plus: i64,
}

/// What a frame has of the object.
#[derive(Default)]
struct Taken {
    /// By kind: where it begins in the section, its bytes and its relocations.
    sections: [(u64, Vec<u8>, Vec<Relocation>); KINDS.len()],
    /// The functions, by their places.
    functions: Vec<(u64, u32, Vec<u8>)>,
    unwinding: Vec<(u32, Unwinding)>,
}

/// The object's sections besides the parts' and their relocations'.
const UNWINDING: usize = KINDS.len() + 1;

impl Library {
    /// The library of the toolchain whose `lib/lean` is `lib_dir`; `None` where it has none in parts.
    pub fn of(lib_dir: &Path) -> Result<Option<Library>, String> {
        let path = lib_dir.join(FILE);
        if !path.is_file() {
            return Ok(None);
        }
        let why = |e: &str| format!("{}: {e}", path.display());
        let file = slean_olean::archive::map_readonly(&path).ok_or_else(|| why("not read"))?;
        let Some(rest) = file.strip_prefix(MAGIC) else {
            return Err(why("not of this version of slean"));
        };
        let index = rest.split_first_chunk::<8>().and_then(|(len, rest)| {
            let len = usize::try_from(u64::from_le_bytes(*len)).ok()?;
            rest.get(..len)
        });
        let index = index.ok_or_else(|| why("a cut file"))?;
        let index = zstd::decode_all(index).map_err(|e| why(&e.to_string()))?;
        Ok(Some(Library { file, index }))
    }

    /// What it has.
    pub fn parts(&self) -> Parts<'_> {
        let mut from = Bytes(&self.index);
        let processor = Processor::of(from.get() as u16).expect("as it was made");
        let counts = Counts {
            parts: from.small(),
            names: from.small(),
        };
        let names = (0..counts.names).map(|_| {
            let weak = from.take(1)[0] == 1;
            (from.bytes(), weak)
        });
        let names = names.collect();
        let commons = (0..from.get()).map(|_| Unwinding {
            common: 0,
            bytes: from.bytes().to_vec(),
            refs: refs(&mut from, 0, counts),
        });
        let commons = commons.collect();
        // (the frames lie behind the index, one after the other)
        let packed = u64::from_le_bytes(self.file[MAGIC.len()..][..8].try_into().expect("eight"));
        let (mut part, mut at) = (0, MAGIC.len() + 8 + packed as usize);
        let frames = (0..from.get()).map(|_| {
            let (parts, bytes) = (from.get() as usize, from.get() as usize);
            let frame = Frame {
                parts: part..part + parts,
                bytes: at..at + bytes,
                long: from.get() as usize,
            };
            (part, at) = (part + parts, at + bytes);
            frame
        });
        let frames = frames.collect();
        let always = (0..from.get()).map(|_| from.small()).collect();
        let given = (0..from.get()).map(|_| {
            let part = from.small();
            let named = named(&mut from);
            (named.name, (part, named))
        });
        let given = given.collect();
        let parts = (0..counts.parts).map(|_| {
            let [kind, align] = *from.take(2) else {
                unreachable!("two")
            };
            let size = from.get();
            let needs = from.0;
            for _ in 0..from.get() {
                from.get();
            }
            Head {
                kind: KINDS[usize::from(kind)],
                align: 1 << align,
                size,
                needs,
            }
        });
        let parts = parts.collect();
        Parts {
            processor,
            file: &self.file,
            counts,
            names,
            commons,
            frames,
            always,
            given,
            parts,
        }
    }
}

impl Parts<'_> {
    /// Whether it gives a program the name `name`.
    pub fn gives(&self, name: &str) -> bool {
        self.given.contains_key(name.as_bytes())
    }

    /// Writes the object file `out` with what the names `wanted` need, all of which the library gives.
    pub fn take(&self, wanted: &BTreeSet<String>, out: &Path) -> Result<(), String> {
        let index = self;
        let mut given = Vec::new();
        for name in wanted {
            let its = index.given.get(name.as_bytes());
            given.push(its.ok_or_else(|| format!("slean's library has no `{name}`"))?);
        }
        let asked = given.iter().map(|(part, _)| *part);
        let (taken, names) = index.reached(asked.chain(index.always.iter().copied()));
        let (places, sizes) = index.places(&taken);
        let global: FxSet<(u32, u32)> = given.iter().map(|(p, n)| (*p, n.at)).collect();
        let some = |f: &&Frame| f.parts.clone().any(|p| taken[p]);
        let frames: Vec<&Frame> = index.frames.iter().filter(some).collect();
        let read = par_map(frames.len(), |i| {
            let frame = frames[i];
            let bytes = self.file.get(frame.bytes.clone()).ok_or("a cut file")?;
            let bytes = zstd::bulk::decompress(bytes, frame.long).map_err(|e| e.to_string())?;
            index.frame(frame, &bytes, &taken, &places, &global)
        });
        let read = read.into_iter().collect::<Result<Vec<_>, String>>()?;
        let object = Object {
            index,
            places: &places,
            sizes,
            given: &given,
            names,
            read,
        };
        let why = |e: std::io::Error| format!("{}: {e}", out.display());
        let file = std::fs::File::create(out).map_err(why)?;
        object.write(file).map_err(why)
    }
}

impl<'a> Parts<'a> {
    /// Which parts, and which of the C library's names, what's in the parts `from` reaches.
    fn reached(&self, from: impl Iterator<Item = u32>) -> (Vec<bool>, Vec<u32>) {
        let mut taken = vec![false; self.parts.len()];
        let mut names = BTreeSet::new();
        let mut next: Vec<u32> = from.collect();
        while let Some(part) = next.pop() {
            if std::mem::replace(&mut taken[part as usize], true) {
                continue;
            }
            let mut needs = Bytes(self.parts[part as usize].needs);
            let mut last = i64::from(part);
            for _ in 0..needs.get() {
                last += needs.signed();
                // fits: it was made of a `u32`
                match self.counts.to(last as u32) {
                    To::Part(p) if !taken[p as usize] => next.push(p),
                    To::Name(n) => drop(names.insert(n)),
                    _ => {}
                }
            }
        }
        (taken, names.into_iter().collect())
    }

    /// Where each part goes in its section, and how long the sections are.
    fn places(&self, taken: &[bool]) -> (Vec<u64>, [u64; KINDS.len()]) {
        let mut sizes = [0u64; KINDS.len()];
        let places = self.parts.iter().zip(taken).map(|(part, taken)| {
            let size = &mut sizes[part.kind as usize];
            if !taken {
                return 0;
            }
            let at = size.next_multiple_of(part.align);
            *size = at + part.size;
            at
        });
        let places = places.collect();
        (places, sizes)
    }

    /// The parts of `frame` that are `taken`, whose `bytes` are these, as they go into the object. `global`: the functions that have their
    /// names from the program.
    fn frame(
        &self,
        frame: &Frame,
        bytes: &[u8],
        taken: &[bool],
        places: &[u64],
        global: &FxSet<(u32, u32)>,
    ) -> Result<Taken, String> {
        let mut out = Taken::default();
        let mut from = Bytes(bytes);
        for p in frame.parts.clone() {
            let head = &self.parts[p];
            let (kind, number) = (head.kind as usize, p as u32);
            let its = match head.kind.is_empty() {
                true => &[],
                false => from.take(head.size as usize),
            };
            let refs_ = refs(&mut from, number, self.counts);
            let functions: Vec<Named<'_>> = (0..from.get()).map(|_| named(&mut from)).collect();
            let unwinding: Vec<Unwinding> = (0..from.get())
                .map(|_| Unwinding {
                    common: from.small(),
                    bytes: from.bytes().to_vec(),
                    refs: refs(&mut from, number, self.counts),
                })
                .collect();
            if !taken[p] {
                continue;
            }
            let place = places[p];
            let (begin, data, relocations) = &mut out.sections[kind];
            if !head.kind.is_empty() {
                if data.is_empty() {
                    *begin = place;
                }
                // (no processor goes on into what's between two functions)
                data.resize((place - *begin) as usize, self.between(head.kind));
                data.extend_from_slice(its);
            }
            for r in &refs_ {
                let at = place + u64::from(r.at);
                if let To::Part(to) = r.to
                    && self.parts[to as usize].kind == head.kind
                {
                    // Both lie in one section: what goes by the distance is done here.
                    let far = places[to as usize] as i64 + r.plus - at as i64;
                    let here = (at - *begin) as usize;
                    if by_distance(r.how, far, &mut data[here..])? {
                        continue;
                    }
                }
                relocations.push(self.relocation(at, r, places));
            }
            for f in functions {
                if !global.contains(&(number, f.at)) {
                    let at = place + u64::from(f.at);
                    out.functions.push((at, f.size, f.name.to_vec()));
                }
            }
            out.unwinding
                .extend(unwinding.into_iter().map(|u| (number, u)));
        }
        Ok(out)
    }

    /// What's between two parts of the kind `kind`.
    fn between(&self, kind: Kind) -> u8 {
        match kind {
            Kind::Text => self.processor.between(),
            _ => 0,
        }
    }

    /// The reference `r`, which is at `at` in its section.
    fn relocation(&self, at: u64, r: &Ref, places: &[u64]) -> Relocation {
        use elf::*;
        let (to, plus) = match r.to {
            To::Part(p) => {
                let (kind, place) = (self.parts[p as usize].kind, places[p as usize]);
                match (kind, r.how) {
                    // (a thread's own variable has to be a symbol: its address is made by the loader or the linker)
                    (
                        Kind::TData | Kind::TBss,
                        R_X86_64_TLSGD
                        | R_X86_64_GOTTPOFF
                        | R_X86_64_TLSLD
                        | R_X86_64_GOTPC32_TLSDESC,
                    ) => {
                        // fits: `make` has the symbol's place in `plus`, which counts from the instruction's end
                        let of = place.wrapping_add_signed(r.plus + 4);
                        (Symbol::Thread(kind, of), -4)
                    }
                    // (a call belongs to the reference before it, and has the same symbol. All of ARM's have the variable's own place.)
                    (
                        Kind::TData | Kind::TBss,
                        R_X86_64_TLSDESC_CALL
                        | R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21
                        | R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC
                        | R_AARCH64_TLSDESC_ADR_PAGE21
                        | R_AARCH64_TLSDESC_LD64_LO12
                        | R_AARCH64_TLSDESC_ADD_LO12
                        | R_AARCH64_TLSDESC_CALL,
                    ) => {
                        let of = place.wrapping_add_signed(r.plus);
                        (Symbol::Thread(kind, of), 0)
                    }
                    (Kind::TData | Kind::TBss, _) => (Symbol::Thread(kind, place), r.plus),
                    // fits: an object of 2^63 bytes
                    _ => (Symbol::Section(kind), place as i64 + r.plus),
                }
            }
            To::Name(n) => (Symbol::Name(n), r.plus),
            To::Begin(kind) => (Symbol::Section(KINDS[usize::from(kind)]), r.plus),
            To::End(kind) => (Symbol::End(KINDS[usize::from(kind)]), r.plus),
        };
        let how = r.how;
        Relocation { at, how, to, plus }
    }
}

/// Writes into `bytes` a reference of the sort `how` to what's `far` from there, if that goes by the distance alone: whether it does.
fn by_distance(how: u32, far: i64, bytes: &mut [u8]) -> Result<bool, String> {
    let word = match how {
        elf::R_X86_64_PC32 | elf::R_AARCH64_PREL32 => {
            i32::try_from(far).map_err(|_| "a program of 2 GB")? as u32
        }
        elf::R_AARCH64_CALL26 | elf::R_AARCH64_JUMP26 => {
            if far.unsigned_abs() >= A_CALL {
                let what = "this program uses more than 128 MB of Lean's instructions, and a call on ARM goes no further";
                return Err(format!(
                    "{what}: with `supportInterpreter = true` it runs on the toolchain's library"
                ));
            }
            let call = u32::from_le_bytes(*bytes.first_chunk().expect("an instruction"));
            call & 0xfc00_0000 | (far >> 2) as u32 & 0x03ff_ffff
        }
        _ => return Ok(false),
    };
    bytes[..4].copy_from_slice(&word.to_le_bytes());
    Ok(true)
}

/// The object file, before it's written.
struct Object<'a> {
    index: &'a Parts<'a>,
    places: &'a [u64],
    sizes: [u64; KINDS.len()],
    given: &'a [&'a (u32, Named<'a>)],
    names: Vec<u32>,
    read: Vec<Taken>,
}

impl Object<'_> {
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

    fn write(&self, file: std::fs::File) -> std::io::Result<()> {
        use elf::*;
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
        for kind in KINDS {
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
        let all = (0..KINDS.len()).flat_map(relocations);
        let mut threads: FxMap<(u16, u64), u32> = FxMap::default();
        for r in all {
            if let Symbol::Thread(kind, at) = r.to {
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
                Symbol::Section(kind) => (u32::from(section(kind)), r.plus),
                Symbol::End(kind) => {
                    let size = self.sizes[kind as usize] as i64;
                    (u32::from(section(kind)), r.plus + size)
                }
                Symbol::Name(n) => (others[&n], r.plus),
                Symbol::Thread(kind, at) => (threads[&(section(kind), at)], r.plus),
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
        for kind in KINDS {
            let (name, sort, flags) = kind.section();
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
        let relocated = KINDS.iter().map(|k| (*k as usize + 1, k.section().0));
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
