//! One function per untrusted-input boundary: bytes in, [`Outcome`] out. A target calls the
//! boundary's own entry points as slean's readers do, and, for an input they accept, reads on
//! through it as their users would (a validated region's module data and constants, an
//! archive's regions, a store's modules, a database's records). A target must return for every
//! input: a panic, an abort or an out-of-memory kill is a bug, which the harness ([`crate::run`])
//! and cargo-fuzz both report.

use std::path::Path;
use std::sync::Arc;

/// What a target made of an input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Accepted,
    Refused,
}

impl Outcome {
    fn of(ok: bool) -> Outcome {
        if ok {
            Outcome::Accepted
        } else {
            Outcome::Refused
        }
    }
}

/// A `.olean` file as `lean_compacted_region_read` reads it (spec 017 FR22): its header, then its
/// data section validated at the header's base by slean-olean-abi before anything reads it; and,
/// validated, read through slean-olean's views ([`olean_decode`]).
pub fn olean_region(bytes: &[u8]) -> Outcome {
    use slean_olean::header::HEADER_SIZE;
    use slean_olean_abi::validate::{Policy, object_starts, validate};
    if bytes.len() < HEADER_SIZE || &bytes[..5] != b"olean" || bytes[5] != 2 {
        return Outcome::Refused;
    }
    let addr = u64::from_le_bytes(bytes[80..88].try_into().unwrap());
    let Some(base) = addr.checked_add(HEADER_SIZE as u64) else {
        return Outcome::Refused;
    };
    let data = &bytes[HEADER_SIZE..];
    let _ = object_starts(data, base, Policy::DATA);
    let ok = validate(data, base, &[], Policy::DATA).is_ok();
    if ok {
        olean_decode(bytes);
    }
    Outcome::of(ok)
}

/// A `.olean` file read through slean-olean's bounds-checked views, as slean's own tools read one
/// (the database builder, the store encoder, `slean-olean`): its module data, its constants
/// decoded into a term store, its extensions' entries.
pub fn olean_decode(bytes: &[u8]) -> Outcome {
    use slean_olean::decode::Decoder;
    use slean_olean::image::{Image, Part};
    use slean_olean::module::ModuleData;
    let Ok(part) = Part::from_vec("fuzz.olean".into(), bytes.to_vec()) else {
        return Outcome::Refused;
    };
    let Ok(img) = Image::from_parts(vec![part]) else {
        return Outcome::Refused;
    };
    let Ok(md) = ModuleData::read(&img, img.root()) else {
        return Outcome::Refused;
    };
    let store = slean_term::Store::new();
    let mut b = store.builder();
    let mut sink = slean_olean::term::TermsSink(&mut b);
    let mut dec = Decoder::new(&img, &mut sink);
    let mut ok = true;
    for (&n, &c) in md.const_names.iter().zip(&md.constants) {
        ok &= dec.name(n).is_ok();
        ok &= dec.constant(c).is_ok();
    }
    for &(n, entries) in &md.entries {
        ok &= dec.name(n).is_ok();
        ok &= img.array(entries).is_ok();
    }
    Outcome::of(ok)
}

/// A `.slean-regions` archive (slean-olean's `Archive`), written to `dir` and opened: its tables,
/// and each entry's region read through it (its header, first page and last word).
pub fn regions_archive(bytes: &[u8], dir: &Path) -> Outcome {
    use slean_olean::archive::{Archive, FILE_NAME, read_content_addressed};
    let _ = std::fs::create_dir_all(dir);
    let path = dir.join(FILE_NAME);
    if std::fs::write(&path, bytes).is_err() {
        return Outcome::Refused;
    }
    let _ = read_content_addressed(&path);
    let Some(a) = Archive::open(dir) else {
        return Outcome::Refused;
    };
    let _ = (a.len(), a.is_empty(), a.content_addressed(), a.whole());
    for e in a.entries() {
        let _ = a.read_at(&e, 0, e.size.min(4096) as usize);
        let _ = a.read_at(&e, 88, 8);
        let _ = a.read_at(&e, e.size.saturating_sub(8), 8);
    }
    for name in ["FuzzTiny.olean", "FuzzBig.olean", "Init/Data/Ord.olean", ""] {
        if let Some(e) = a.find(name.as_bytes()) {
            let _ = a.read_at(&e, 0, 88);
        }
    }
    Outcome::Accepted
}

/// A `.slean` value store (slean-db; spec 018 FR12, spec 038), as a fill or an import reads one:
/// its header and module table; the store decoded whole, each module's files re-compacted from
/// it; and the store decoded segment by segment (`values::Lazy`, every fill's path), each module
/// from the shared table and its own segment.
pub fn store(bytes: &[u8]) -> Outcome {
    use slean_db::values;
    let _ = slean_db::format::parse_header(bytes);
    let enc = match values::of_file(bytes) {
        Ok(Some(e)) => e,
        _ => return Outcome::Refused,
    };
    let mut ok = true;
    let count = match values::modules(&enc) {
        Ok(m) => m.len(),
        Err(_) => {
            ok = false;
            0
        }
    };
    match values::decode(&enc) {
        Ok(dec) => {
            for m in 0..count {
                ok &= dec.module_files(m).is_ok();
            }
        }
        Err(_) => ok = false,
    }
    match values::Lazy::new(Arc::new(enc), None) {
        Ok(lazy) => {
            ok &= lazy.decode_shared().is_ok();
            for i in 0..lazy.modules().len() {
                let _ = lazy.own_segment(i);
                ok &= lazy.module_files(i).is_ok();
            }
            for k in 0..lazy.segments() {
                let _ = lazy.decode_segment(k);
                lazy.release(k);
            }
        }
        Err(_) => ok = false,
    }
    Outcome::of(ok)
}

/// A database file (slean-db's `Db`, spec 018), written to `dir` and opened: checked whole
/// (`Db::validate`), and, valid, every module, import, root and constant record read back.
pub fn database(bytes: &[u8], dir: &Path) -> Outcome {
    let _ = std::fs::create_dir_all(dir);
    let path = dir.join("fuzz.db");
    if std::fs::write(&path, bytes).is_err() {
        return Outcome::Refused;
    }
    let Ok(db) = slean_db::Db::open(&path) else {
        return Outcome::Refused;
    };
    if db.validate().is_err() {
        return Outcome::Refused;
    }
    let mut ok = true;
    for m in 0..db.modules().len() as u32 {
        let _ = db.module_name(m);
        let _ = db.imports(m);
    }
    let _ = db.roots();
    for c in 0..db.consts().len() as u32 {
        ok &= db.constant(c).is_ok();
    }
    Outcome::of(ok)
}

/// The code address closures may point at in [`image_section`].
pub const IMAGE_CODE: u64 = 0xc0de;

/// A heap image's data section as slean-image validates it after its MAC (spec 011 FR11, FR16):
/// the first 8 bytes give the address the section is mapped at (aligned; refused if the section
/// would wrap the address space), the rest is the section, whose closures may point at
/// [`IMAGE_CODE`] only.
pub fn image_section(bytes: &[u8]) -> Outcome {
    use slean_image::verify::{closure_code, validate};
    if bytes.len() < 8 {
        return Outcome::Refused;
    }
    let addr = (u64::from_le_bytes(bytes[..8].try_into().unwrap()) & !7) as usize;
    let data = &bytes[8..];
    if addr.checked_add(data.len()).is_none() {
        return Outcome::Refused;
    }
    let _ = closure_code(data);
    Outcome::of(validate(data, addr, &[], &[IMAGE_CODE], None).is_ok())
}

/// An image file's tail as slean-image reads it: authenticated under
/// [`crate::seeds::IMAGE_KEY`], then its closure code table split off. Only an unchanged sealed
/// file is accepted.
pub fn image_sealed(bytes: &[u8]) -> Outcome {
    use slean_image::verify::{split_code_names, unseal};
    let _ = split_code_names(bytes);
    let Ok(inner) = unseal(bytes, &crate::seeds::IMAGE_KEY) else {
        return Outcome::Refused;
    };
    Outcome::of(split_code_names(inner).is_ok())
}

/// A JSON text as Lean's `Json.parse` reads it (slean-data): the language server's messages and
/// the REPL's commands; parsed, printed back compact.
pub fn json(bytes: &[u8]) -> Outcome {
    use lean_types::init::prelude::ExceptView;
    let text = String::from_utf8_lossy(bytes);
    let r = slean_data::data::json_parse::parse(lean_obj::LString::new(&text));
    match r.view() {
        ExceptView::Ok { a0 } => {
            let _ = slean_data::data::json::compress(a0.clone());
            Outcome::Accepted
        }
        _ => Outcome::Refused,
    }
}

/// A REPL session's input (slean-driver's REPL, spec 034 FR1): queries up to blank lines, each
/// parsed as the reference REPL parses a command (its JSON first, then each command's fields).
pub fn repl(bytes: &[u8]) -> Outcome {
    let mut r = std::io::Cursor::new(bytes);
    let mut any = false;
    loop {
        let Ok((query, end)) = slean_driver::get_lines_parts(&mut r) else {
            return Outcome::Refused;
        };
        if !query.is_empty() {
            any |= slean_driver::parse(&query).is_ok();
        }
        if end.is_empty() {
            return Outcome::of(any);
        }
    }
}
