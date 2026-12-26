//! Where functions lie (spec 015 FR113): a loop's function begins some bytes further on in an object than Cranelift would have it. Every
//! function of `Init`, as slean writes it into an object for Linux and for Windows, has to be what Cranelift made of it, byte for byte, with
//! the same symbols written into it at the same places; nothing may stand around it but the byte that nobody runs, and who looks for its
//! frame has to find it where it begins. (Its jumps say how far they go, so each lands where it did.)

use super::{LIMIT, LINUX, run_capture};
use object::{Object as _, ObjectSection as _, ObjectSymbol as _, RelocationTarget, SectionIndex};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;

const WINDOWS: (&str, &str) = ("Windows x86-64", "x86_64-pc-windows-gnu");

/// How long a function is, and the hashes of its code and of what the linker writes into that.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Is {
    len: u64,
    code: String,
    linked: String,
}

/// What `SLEAN_LOG=places` says of a function, as Cranelift made it: where it has to begin, and what it is.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Said {
    align: u64,
    behind: u64,
    is: Is,
}

/// A line of that log: `name align behind len code linked`.
fn said(line: &str) -> Option<(String, Said)> {
    let words: Vec<&str> = line.split(' ').collect();
    let [name, align, behind, len, code, linked] = words[..] else {
        return None;
    };
    let is = Is {
        len: len.parse().ok()?,
        code: code.into(),
        linked: linked.into(),
    };
    let (align, behind) = (align.parse().ok()?, behind.parse().ok()?);
    Some((name.into(), Said { align, behind, is }))
}

/// A function in an object.
#[derive(Debug)]
struct Found {
    name: String,
    /// Where it begins in its section, and what that's aligned to.
    begins: u64,
    align: u64,
    /// How many `int3` stand right before it.
    nothing: u64,
    is: Is,
}

impl Found {
    /// Whether it's what `made` says, and begins where that has it.
    fn is(&self, made: &Said) -> bool {
        let Said { align, behind, is } = made;
        let begins = self.align >= *align && self.begins % align == *behind;
        self.is == *is && begins && self.nothing == *behind
    }
}

/// What the relocation `r` at `at` of a section with the contents `data` is of, and how far from there.
fn link<'a, 'd>(
    file: &'a object::File<'d>,
    data: &[u8],
    at: u64,
    r: &object::Relocation,
) -> Result<(object::Symbol<'d, 'a>, i64), String> {
    let RelocationTarget::Symbol(i) = r.target() else {
        return Err("a relocation of no symbol".into());
    };
    let of = file.symbol_by_index(i).map_err(|e| e.to_string())?;
    let number = data.get(at as usize..).and_then(|d| d.first_chunk());
    let number = number.ok_or("a relocation past the end")?;
    let there = match r.has_implicit_addend() {
        true => i32::from_le_bytes(*number),
        false => 0,
    };
    Ok((of, r.addend() + i64::from(there)))
}

/// Where the functions begin that an object says how to unwind, and how long they are: ELF's `.eh_frame` names a function by its section
/// and its distance from there, and COFF's `.pdata` its symbol twice, the second time from the function's end.
fn frames(file: &object::File) -> Result<HashMap<(SectionIndex, u64), Option<u64>>, String> {
    let mut all = HashMap::new();
    let table = [".eh_frame", ".pdata"].map(|name| file.section_by_name(name));
    let Some(table) = table.into_iter().flatten().next() else {
        return Ok(all);
    };
    let data = table.data().map_err(|e| e.to_string())?;
    let is_coff = file.format() == object::BinaryFormat::Coff;
    let mut begun = None;
    for (at, r) in table.relocations() {
        if is_coff && at % 12 == 8 {
            continue;
        }
        let (of, addend) = link(file, data, at, &r)?;
        let section = of.section_index().ok_or("a frame of nothing")?;
        let there = file.section_by_index(section).map_err(|e| e.to_string())?;
        let symbol = of.address() - there.address();
        let to = symbol.checked_add_signed(addend).ok_or("before it")?;
        if !is_coff {
            all.insert((section, to), None);
        } else if at % 12 == 0 {
            begun = Some(to);
        } else {
            let begins = begun.take().ok_or("an end without a beginning")?;
            all.insert((section, begins), Some(to - begins));
        }
    }
    Ok(all)
}

/// The functions of an object. An error where something else than bytes that nobody runs stands beside them, where the linker writes into
/// none of them, or where the table for unwinding has other ones.
fn functions(bytes: &[u8]) -> Result<Vec<Found>, String> {
    let file = object::File::parse(bytes).map_err(|e| e.to_string())?;
    let mut frames = frames(&file)?;
    let mut all = Vec::new();
    for section in file.sections() {
        if section.kind() != object::SectionKind::Text {
            continue;
        }
        let its = |s: &object::Symbol| {
            s.section_index() == Some(section.index()) && s.kind() == object::SymbolKind::Text
        };
        let mut its: Vec<_> = file.symbols().filter(its).collect();
        its.sort_by_key(|s| s.address());
        let data = section.data().map_err(|e| e.to_string())?;
        let mut links = section.relocations().collect::<Vec<_>>();
        links.sort_by_key(|(at, _)| *at);
        let mut links = links.into_iter().peekable();
        let mut end = 0;
        for s in its {
            let name = s.name().map_err(|e| e.to_string())?.to_string();
            let failed = |why: &str| format!("{name}: {why}");
            let begins = s.address() - section.address();
            let frame = frames.remove(&(section.index(), begins));
            let frame = frame.ok_or_else(|| failed("its frame isn't said to be there"))?;
            // (a COFF symbol has no size)
            let len = frame.unwrap_or(s.size());
            let before = data.get(end as usize..begins as usize);
            let before = before.ok_or_else(|| failed("it lies in another one"))?;
            // (where functions share a section, zeros stand up to the next one's multiple of what it needs)
            let zeros = before.iter().take_while(|b| **b == 0).count();
            if end == 0 && zeros > 0 || before[zeros..].iter().any(|b| *b != 0xcc) {
                return Err(failed("something else stands before it"));
            }
            end = begins + len;
            let code = data.get(begins as usize..end as usize);
            let code = code.ok_or_else(|| failed("it's longer than its section"))?;
            let mut code = code.to_vec();
            let mut to = Vec::new();
            while let Some((at, r)) = links.next_if(|(at, _)| *at < end) {
                let (of, addend) = link(&file, data, at, &r).map_err(|e| failed(&e))?;
                // (code for Windows reads the address of what's in another file from a word of this name)
                let of = of.name().map_err(|e| e.to_string())?;
                let of = of.strip_prefix(".refptr.").unwrap_or(of);
                let at = at.checked_sub(begins).filter(|at| at + 4 <= len);
                let at = at.ok_or_else(|| failed("the linker writes beside it"))?;
                code[at as usize..][..4].fill(0);
                to.push((at as u32, of.to_string(), addend));
            }
            to.sort_unstable();
            let hash = |bytes: &[u8]| blake3::hash(bytes).to_hex().to_string();
            let (code, linked) = (hash(&code), hash(format!("{to:?}").as_bytes()));
            all.push(Found {
                name,
                begins,
                align: section.align(),
                nothing: (before.len() - zeros) as u64,
                is: Is { len, code, linked },
            });
        }
        if data[end as usize..].iter().any(|b| *b != 0xcc) || links.next().is_some() {
            return Err("something stands behind the last function".into());
        }
    }
    match frames.is_empty() {
        true => Ok(all),
        false => Err("a frame of no function".into()),
    }
}

/// Holds each of `found` to what the log `made` says of it: how many there are, and how many have a place of their own. (Two modules may
/// have a function of one name each: a helper, a specialization.)
fn held(found: Vec<Found>, made: &str) -> Result<(usize, usize), String> {
    let mut all: BTreeMap<String, Vec<Said>> = BTreeMap::new();
    for l in made.lines() {
        let (name, its) = said(l).ok_or_else(|| l.to_string())?;
        all.entry(name).or_default().push(its);
    }
    let (count, mut placed) = (found.len(), 0);
    for its in found {
        let of = all.get_mut(&its.name).map(|of| {
            let at = of.iter().position(|made| its.is(made));
            at.map(|at| of.swap_remove(at)).ok_or(&*of)
        });
        let made = match of {
            Some(Ok(made)) => made,
            Some(Err(of)) => return Err(format!("{its:?} was made as {of:?}")),
            None => return Err(format!("{its:?} was never made")),
        };
        placed += usize::from(made.behind != 0 || made.align > 4);
    }
    match all.iter().find(|(_, left)| !left.is_empty()) {
        None => Ok((count, placed)),
        Some((name, _)) => Err(format!("{name} is in no object")),
    }
}

/// Holds every function that `slean_ir` puts into `Init`'s objects to what it says of it as it's made.
pub(super) fn run(stock: &Path, slean_ir: &Path, dir: &Path) -> Result<(), String> {
    let linux = (LINUX.0, LINUX.2.expect("a platform"));
    for (name, platform) in [linux, WINDOWS] {
        let failed = |e: String| format!("places: {name}: {e} ({} kept)", dir.display());
        let (log, objects) = (dir.join("places.log"), dir.join("objects"));
        let _ = std::fs::remove_dir_all(&objects);
        let _ = std::fs::remove_file(&log);
        let mut cmd = Command::new(slean_ir);
        cmd.args(["lower", "exe", "Init"])
            .arg(&objects)
            .env("LEAN_SYSROOT", stock)
            .env("SLEAN_LOG", format!("places={}", log.display()))
            .env(slean_base::env::SLEAN_INTERNAL_OBJECTS_FOR.name, platform);
        let (code, out) = run_capture(cmd, &dir.join("lower.log"), LIMIT, false)?;
        if code != 0 {
            let why = format!("slean-ir lower ended with {code}:\n{out}");
            return Err(failed(why));
        }
        let made = std::fs::read_to_string(&log).map_err(|e| failed(e.to_string()))?;
        let files = std::fs::read_dir(&objects).map_err(|e| failed(e.to_string()))?;
        let files = files.map(|f| f.map(|f| f.path()));
        let files: Vec<PathBuf> = files
            .collect::<Result<_, _>>()
            .map_err(|e| failed(e.to_string()))?;
        let read = |f: &PathBuf| {
            let bytes = std::fs::read(f).map_err(|e| e.to_string());
            let found = bytes.and_then(|bytes| functions(&bytes));
            found.map_err(|e| format!("{}: {e}", f.display()))
        };
        let read: Result<Vec<_>, String> = files.par_iter().map(read).collect();
        let found = read.map_err(failed)?.into_iter().flatten().collect();
        let (all, placed) = held(found, &made).map_err(failed)?;
        if all < 40_000 || placed < 1_000 {
            return Err(failed(format!("{all} functions, {placed} of them placed")));
        }
        println!(
            "places: {name}: {all} functions are what Cranelift made, {placed} at a place of their own"
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use object::write::{Object, Relocation, StandardSection, Symbol, SymbolSection};

    /// An object with the function `f` of `code` behind `behind` bytes, where the linker writes `callee` at `at`; and the table for unwinding
    /// has it at `frame`.
    fn object(code: &[u8], behind: u64, at: u64, callee: &str, frame: u64) -> Vec<u8> {
        let (elf, x64) = (object::BinaryFormat::Elf, object::Architecture::X86_64);
        let mut o = Object::new(elf, x64, object::Endianness::Little);
        let section = o.section_id(StandardSection::Text);
        o.append_section_data(section, code, 64);
        let symbol = |name: &str, section, value, size| Symbol {
            name: name.into(),
            value,
            size,
            kind: object::SymbolKind::Text,
            scope: object::SymbolScope::Linkage,
            weak: false,
            section,
            flags: object::SymbolFlags::None,
        };
        let size = code.len() as u64 - behind;
        o.add_symbol(symbol("f", SymbolSection::Section(section), behind, size));
        let of = |o: &mut Object, section, offset, symbol, addend, kind, encoding| {
            let flags = object::RelocationFlags::Generic {
                kind,
                encoding,
                size: 32,
            };
            let r = Relocation {
                offset,
                symbol,
                addend,
                flags,
            };
            o.add_relocation(section, r).unwrap();
        };
        let callee = o.add_symbol(symbol(callee, SymbolSection::Undefined, 0, 0));
        use object::{RelocationEncoding as Encoding, RelocationKind as Kind};
        let call = (Kind::PltRelative, Encoding::X86Branch);
        of(&mut o, section, at, callee, -4, call.0, call.1);
        let there = o.section_symbol(section);
        let frames = o.section_id(StandardSection::EhFrame);
        o.append_section_data(frames, &[0; 8], 8);
        let by_place = (Kind::Relative, Encoding::Generic);
        of(
            &mut o,
            frames,
            0,
            there,
            frame as i64,
            by_place.0,
            by_place.1,
        );
        o.write().unwrap()
    }

    /// spec 015 FR113: a function that isn't as it was made is seen: another byte, another symbol, one written elsewhere, another place,
    /// something else before it, its frame somewhere else.
    #[test]
    fn a_function_that_was_moved_wrongly_is_seen() {
        let code = [0x55, 0xe8, 0, 0, 0, 0, 0x5d, 0xc3];
        let behind = |n: usize| [&vec![0xcc; n][..], &code].concat();
        let is = functions(&object(&code, 0, 2, "g", 0))
            .unwrap()
            .remove(0)
            .is;
        let made = format!("f 64 16 8 {} {}\n", is.code, is.linked);
        let as_made = |bytes: &[u8]| functions(bytes).and_then(|found| held(found, &made));
        assert_eq!(as_made(&object(&behind(16), 16, 18, "g", 16)), Ok((1, 1)));
        let mut other = behind(16);
        other[16] = 0x54;
        let mut before = behind(16);
        before[3] = 0x90;
        for (why, bytes) in [
            ("was made as", object(&other, 16, 18, "g", 16)),
            ("was made as", object(&behind(16), 16, 18, "h", 16)),
            ("was made as", object(&behind(16), 16, 17, "g", 16)),
            ("was made as", object(&behind(8), 8, 10, "g", 8)),
            ("something else", object(&before, 16, 18, "g", 16)),
            ("writes beside it", object(&behind(16), 16, 2, "g", 16)),
            ("its frame", object(&behind(16), 16, 18, "g", 0)),
        ] {
            let wrong = as_made(&bytes).unwrap_err();
            assert!(wrong.contains(why), "{wrong}");
        }
        assert!(held(vec![], &made).unwrap_err().contains("no object"));
        assert!(held(vec![], "f 64 16\n").is_err());
    }
}
