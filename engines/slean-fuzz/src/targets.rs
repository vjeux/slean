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
    use slean_olean_abi::validate::{Policy, object_starts, validate};
    let Ok(header) = slean_olean::header::Header::parse(bytes) else {
        return Outcome::Refused;
    };
    let Ok(sections) = header.sections(bytes, None) else {
        return Outcome::Refused;
    };
    let base = header.base_addr.checked_add(sections.data.start as u64);
    let Some(base) = base.filter(|_| !sections.code && !header.pack_refs()) else {
        return Outcome::Refused;
    };
    let data = &bytes[sections.data];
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
    let raw = slean_pack::compact::decode(&b).ok();
    for pack in [Some(b.clone()), raw]
        .into_iter()
        .flatten()
        .filter_map(|b| slean_pack::raw::Pack::of_bytes(b).ok())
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

/// A JSON text as Lean's `Json.parse` reads it (slean-data): the language server's messages and
/// the REPL's commands; parsed, printed back compact.
pub fn json(bytes: &[u8]) -> Outcome {
    use lean_types::init::prelude::ExceptView;
    let text = String::from_utf8_lossy(bytes);
    if has_huge_exponent(&text) {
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

/// Whether a number of `text` has an exponent of six digits or more. Up to v4.35 `Json.parse` works out
/// `10 ^ e` for every exponent `e` (from v4.36 it refuses one past 100,000): it takes time and memory, and
/// Lean's runtime ends the process where `e` doesn't fit 32 bits, as slean's does
/// (`tests/lean/runtime/json_exponent_past_a_word.lean`).
fn has_huge_exponent(text: &str) -> bool {
    text.split(['e', 'E']).skip(1).any(|after| {
        let digits = after.trim_start_matches(['+', '-']).trim_start_matches('0');
        digits.bytes().take_while(u8::is_ascii_digit).count() > 5
    })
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
        if !query.is_empty() && !has_huge_exponent(&query) {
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
