//! spec 035 FR51: the object file of what a program uses of slean's library ([`super`]). Every link of such a program makes one.

use super::*;
use crate::code::{FxMap, FxSet};
use slean_base::desks::each;
use slean_olean::archive::ReadOnlyMap;
use std::collections::BTreeSet;
use std::path::Path;

/// slean's library in parts, a toolchain's [`FILE`].
pub struct Library {
    file: ReadOnlyMap,
    index: Vec<u8>,
}

/// What's known of a part without reading it.
pub(super) struct Head<'a> {
    pub kind: Kind,
    pub align: u64,
    lead: u64,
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
    pub(super) system: System,
    file: &'a [u8],
    counts: Counts,
    pub(super) names: Vec<(&'a [u8], bool)>,
    pub(super) commons: Vec<Unwinding>,
    frames: Vec<Frame>,
    /// What every program has.
    always: Vec<u32>,
    given: FxMap<&'a [u8], (u32, Named<'a>)>,
    pub(super) parts: Vec<Head<'a>>,
}

/// What a relocation of the object is to.
#[derive(Clone, Copy)]
pub(super) enum Symbol {
    /// Where a kind's section begins.
    Section(Kind),
    /// And where it ends.
    End(Kind),
    Name(u32),
    /// A variable of each thread's own, at this place in its section.
    At(Kind, u64),
}

/// A relocation of the object.
pub(super) struct Relocation {
    pub at: u64,
    /// Where its part begins.
    pub from: u64,
    pub how: u32,
    pub to: Symbol,
    pub plus: i64,
}

/// What a frame has of the object.
#[derive(Default)]
pub(super) struct Taken {
    /// By kind: where it begins in the section, its bytes and its relocations.
    pub sections: [(u64, Vec<u8>, Vec<Relocation>); KINDS.len()],
    /// The functions, by their places.
    pub functions: Vec<(u64, u32, Vec<u8>)>,
    pub unwinding: Vec<(u32, Unwinding)>,
}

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
        let system = System::of(from.get() as u16).expect("as it was made");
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
            let kind = from.take(1)[0];
            let (align, size) = (from.get(), from.get());
            let needs = from.0;
            for _ in 0..from.get() {
                from.get();
            }
            Head {
                kind: KINDS[usize::from(kind)],
                align: 1 << (align & 63),
                lead: align >> 6,
                size,
                needs,
            }
        });
        let parts = parts.collect();
        Parts {
            system,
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
        let read = each(frames.len(), |i| {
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
        match self.system {
            System::LinuxX86 | System::LinuxArm => object.write_elf(file).map_err(why),
            System::WindowsX86 => object.write_coff(file).map_err(why),
            System::MacX86 | System::MacArm => object.write_macho(file).map_err(why),
        }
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
            let at = size.saturating_sub(part.lead).next_multiple_of(part.align) + part.lead;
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
                    && (to == number || !self.system.is_mac())
                {
                    // Both lie in one section: what goes by the distance is done here. (A linker for macOS may put each part of it somewhere else.)
                    let far = || places[to as usize] as i64 + r.plus - at as i64;
                    let here = (at - *begin) as usize;
                    if by_distance(r.how, far, &mut data[here..])? {
                        continue;
                    }
                }
                let made = self.relocation(at, place, r, places);
                let there = &mut data[(at - *begin) as usize..];
                match self.system {
                    System::LinuxX86 | System::LinuxArm => {}
                    System::WindowsX86 => coff::add(&made, there)?,
                    System::MacX86 | System::MacArm => macho::add(self.system, &made, there)?,
                }
                relocations.push(made);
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
    pub(super) fn between(&self, kind: Kind) -> u8 {
        match kind {
            Kind::Text => self.system.between(),
            _ => 0,
        }
    }

    /// The reference `r`, which is at `at` in its section, in the part that begins at `from`.
    fn relocation(&self, at: u64, from: u64, r: &Ref, places: &[u64]) -> Relocation {
        use elf::*;
        let (to, plus) = match r.to {
            To::Part(p) => {
                let (kind, place) = (self.parts[p as usize].kind, places[p as usize]);
                match (kind, r.how) {
                    // (few of macOS' relocations are to more than a symbol. What a linker makes for a name is for the name alone.)
                    (_, how) if self.system.is_mac() => {
                        match macho::is_by_name(how) {
                            // fits: a name's place in its part, counted from the reference's end
                            Some(end) => {
                                let of = place.wrapping_add_signed(r.plus + end);
                                (Symbol::At(kind, of), -end)
                            }
                            None => (Symbol::At(kind, place), r.plus),
                        }
                    }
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
                        (Symbol::At(kind, of), -4)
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
                        (Symbol::At(kind, of), 0)
                    }
                    (Kind::TData | Kind::TBss, _) if self.system != System::WindowsX86 => {
                        (Symbol::At(kind, place), r.plus)
                    }
                    // fits: an object of 2^63 bytes
                    _ => (Symbol::Section(kind), place as i64 + r.plus),
                }
            }
            To::Name(n) => (Symbol::Name(n), r.plus),
            To::Begin(kind) => (Symbol::Section(KINDS[usize::from(kind)]), r.plus),
            To::End(kind) => (Symbol::End(KINDS[usize::from(kind)]), r.plus),
        };
        let how = r.how;
        Relocation {
            at,
            from,
            how,
            to,
            plus,
        }
    }
}

/// Writes into `bytes` a reference of the sort `how` to what's `far` from there, if that goes by the distance alone: whether it does.
fn by_distance(how: u32, far: impl Fn() -> i64, bytes: &mut [u8]) -> Result<bool, String> {
    let word = match how {
        elf::R_X86_64_PC32 | elf::R_AARCH64_PREL32 => {
            i32::try_from(far()).map_err(|_| "a program of 2 GB")? as u32
        }
        elf::R_AARCH64_CALL26 | elf::R_AARCH64_JUMP26 => {
            let far = far();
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
pub(super) struct Object<'a> {
    pub index: &'a Parts<'a>,
    pub places: &'a [u64],
    pub sizes: [u64; KINDS.len()],
    pub given: &'a [&'a (u32, Named<'a>)],
    pub names: Vec<u32>,
    pub read: Vec<Taken>,
}

impl Object<'_> {
    /// The unwinder's records (`.eh_frame`) and their relocations.
    pub fn unwinding(&self) -> (Vec<u8>, Vec<Relocation>) {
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
                self.index.relocation(at, 0, r, self.places)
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

    /// Writes the bytes of the section of `kind`.
    pub fn bytes(&self, kind: Kind, out: &mut dyn std::io::Write) -> std::io::Result<()> {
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
        out.write_all(&between(self.sizes[kind as usize] - written))
    }
}
