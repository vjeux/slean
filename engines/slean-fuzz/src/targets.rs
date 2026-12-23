//! One function per untrusted-input boundary: bytes in, [`Outcome`] out. A target calls the
//! boundary's own entry points as slean's readers do, and, for an input they accept, reads on
//! through it as their users would (a validated region's module data and constants, an
//! archive's regions). A target must return for every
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
/// (the pack writer, the kernel's `--olean` check): its module data, its constants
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
    use slean_olean::archive::{Archive, FILE_NAME};
    let _ = std::fs::create_dir_all(dir);
    let path = dir.join(FILE_NAME);
    if std::fs::write(&path, bytes).is_err() {
        return Outcome::Refused;
    }
    let Some(a) = Archive::open(dir) else {
        return Outcome::Refused;
    };
    let _ = (a.len(), a.is_empty());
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

/// A `.slean` module pack as `lean` imports one (spec 017 FR44, FR54: slean-lean's `pack_read`):
/// its data parts, then its IR parts, built from the pack's rows, with each part's constants and
/// extension entries read; and the pack's tables, its `.ilean` section and Lake's trace records as
/// their readers read them (spec 017 DEC-10, FR62). The input is written to a file of its own in
/// `dir`, with a content id of its own (the reader keeps what it built by the pack's id).
pub fn slean_pack(bytes: &[u8], dir: &Path) -> Outcome {
    use lean_types::ProdApi as _;
    use slean_lean::env::pack_read;
    use std::sync::atomic::{AtomicU64, Ordering};
    static CASE: AtomicU64 = AtomicU64::new(0);
    let mut b = bytes.to_vec();
    if b.len() >= 80 {
        let h = b.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &x| {
            (h ^ u64::from(x)).wrapping_mul(0x100_0000_01b3)
        });
        let n = CASE.fetch_add(1, Ordering::Relaxed);
        b[48..56].copy_from_slice(&h.to_le_bytes());
        b[56..64].copy_from_slice(&n.to_le_bytes());
    }
    let _ = std::fs::create_dir_all(dir);
    let path = dir.join(format!(
        "Fuzz{}.slean",
        CASE.fetch_add(1, Ordering::Relaxed)
    ));
    if std::fs::write(&path, &b).is_err() {
        return Outcome::Refused;
    }
    let mut ok = false;
    for ir in [false, true] {
        if let Ok(parts) = pack_read::read_parts(&path, ir, usize::MAX) {
            ok |= !ir;
            for p in parts.iter() {
                read_module_data(p.fst());
            }
        }
    }
    pack_read::release_open();
    let _ = slean_pack::ilean::of_module_pack(&path);
    let backing: slean_pack::raw::Backing = std::sync::Arc::new(b.clone());
    for pack in [
        slean_pack::raw::Pack::open(backing.clone()),
        slean_pack::raw::Pack::open_compact(backing),
    ]
    .into_iter()
    .flatten()
    {
        if let Ok(ms) = pack.modules() {
            for i in 0..ms.len().min(64) {
                let _ = ms.get(i);
            }
        }
        if let Ok(cs) = pack.consts() {
            for i in 0..cs.len().min(4096) {
                let _ = cs.get(i);
            }
        }
        if let Ok(vs) = pack.values() {
            for i in 0..vs.len().min(4096) {
                if let Ok(v) = vs.get(i) {
                    for f in v.fields() {
                        let _ = f;
                    }
                }
            }
        }
        for kind in [
            slean_pack::format::SectionKind::Ilean,
            slean_pack::format::SectionKind::CText,
            slean_pack::format::SectionKind::LakeTraces,
        ] {
            if let Ok((sec, _)) = pack.section(kind) {
                match kind {
                    slean_pack::format::SectionKind::Ilean => {
                        if let Some(s) = slean_pack::ilean::open(sec) {
                            let keys: Vec<String> = s.keys().take(8).map(str::to_owned).collect();
                            for k in keys {
                                let _ = s.get(&k);
                            }
                        }
                    }
                    slean_pack::format::SectionKind::CText => {
                        let _ = slean_pack::c_text::decode(sec);
                    }
                    _ => {
                        let _ = slean_pack::lake_traces::decode(sec);
                    }
                }
            }
        }
    }
    let _ = std::fs::remove_file(&path);
    Outcome::of(ok)
}

/// A built part's module data read as far as the pack's reader answers for it: its arrays, and
/// each extension's entries built from the pack where they were deferred ([`slean_lean`]'s
/// `pack_read::build`). The objects' types are the writer's: a pack whose rows are well formed but
/// not the module data's shapes is no part of this boundary, as an `.olean`'s objects are not
/// (validated, then trusted).
fn read_module_data(md: &lean_types::lean::environment::ModuleData) {
    use lean_obj::Value as _;
    use lean_types::lean::environment::ModuleDataApi as _;
    let _ = md.constants().len();
    let _ = md.const_names().len();
    let entries = md.entries().as_obj().clone();
    if !entries.is_array() {
        return;
    }
    for e in lean_obj::LArray::<lean_obj::Obj>::from_obj(entries)
        .iter()
        .take(256)
    {
        let Some(pair) = e.ctor().filter(|c| c.has_shape(2, 0)) else {
            continue;
        };
        if !pair.field(1).is_array() {
            continue;
        }
        let es = lean_obj::LArray::<lean_obj::Obj>::from_obj(pair.field(1).clone());
        let _ = slean_lean::env::pack_read::build(&es);
    }
}

/// Whether `text` holds an exponent of more than five digits. v4.35.0's `Json.parse` works out `10 ^ e` for each up to
/// 2^64, for hours, and ends the process past 2^32; v4.36.0 refuses it.
fn has_a_huge_exponent(text: &str) -> bool {
    text.match_indices(['e', 'E']).any(|(at, _)| {
        let digits = text[at + 1..]
            .trim_start_matches('+')
            .trim_start_matches('0');
        digits.bytes().take_while(u8::is_ascii_digit).count() > 5
    })
}

/// A JSON text as Lean's `Json.parse` reads it (slean-data): the language server's messages and
/// the REPL's commands; parsed, printed back compact.
pub fn json(bytes: &[u8]) -> Outcome {
    use lean_types::init::prelude::ExceptView;
    let text = String::from_utf8_lossy(bytes);
    if has_a_huge_exponent(&text) {
        return Outcome::Refused;
    }
    let r = slean_lean::data::data::json_parse::parse(lean_obj::LString::new(&text));
    match r.view() {
        ExceptView::Ok { a0 } => {
            let _ = slean_lean::data::data::json::compress(a0.clone());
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

/// A language server's input as its watchdog and file workers frame it (slean-data's
/// `read_lsp_message_as_string`): header fields up to an empty line, a `Content-Length`, that
/// many bytes of UTF-8, then parsed as JSON ([`json`]); message after message to the input's end
/// (at most 64). Decoding a parsed message as JSON-RPC is Lean's compiled `FromJson Message`
/// instance, which test processes are linked without.
pub fn lsp(bytes: &[u8]) -> Outcome {
    let stream = byte_stream(bytes);
    let mut any = false;
    for _ in 0..64 {
        match slean_lean::data::data::stream_io::read_lsp_message_as_string(stream.clone()) {
            Ok(text) => any |= json(text.as_str().as_bytes()) == Outcome::Accepted,
            Err(_) => break,
        }
    }
    Outcome::of(any)
}

/// An `IO.FS.Stream` over `bytes`: `read n` and `getLine` take from them (an empty result at
/// their end), writes and flushes do nothing, and it is no terminal.
fn byte_stream(bytes: &[u8]) -> lean_types::init::system::io::Stream {
    use lean_obj::closure::{Closure, est_out};
    use lean_obj::ffi::FromBoxed;
    use lean_obj::{LByteArray, LString, Obj, Value};
    use lean_types::init::system::io::{Stream, StreamApi};
    let input = Arc::new(std::sync::Mutex::new((bytes.to_vec(), 0usize)));
    let nothing = |arity| Closure::from_fn(arity, |_| est_out(Ok(Obj::boxed(0)))).into_obj();
    let read = {
        let input = input.clone();
        Closure::from_fn(2, move |args| {
            let n = args.into_iter().next().map_or(0, usize::from_boxed);
            est_out(Ok(
                LByteArray::from_slice(&take(&input, n, false)).into_obj()
            ))
        })
    };
    let get_line = Closure::from_fn(1, move |_| {
        let line = take(&input, usize::MAX, true);
        est_out(Ok(LString::new(&String::from_utf8_lossy(&line)).into_obj()))
    });
    Stream::mk(
        nothing(1),
        read.into_obj(),
        nothing(2),
        get_line.into_obj(),
        nothing(2),
        nothing(1),
    )
}

/// Up to `max` of `input`'s next bytes (through the first newline, if `line`).
fn take(input: &std::sync::Mutex<(Vec<u8>, usize)>, max: usize, line: bool) -> Vec<u8> {
    let mut g = input.lock().unwrap_or_else(|e| e.into_inner());
    let (bytes, pos) = &mut *g;
    let rest = &bytes[*pos..];
    let mut n = rest.len().min(max);
    if line && let Some(i) = rest[..n].iter().position(|&b| b == b'\n') {
        n = i + 1;
    }
    let out = rest[..n].to_vec();
    *pos += n;
    out
}
