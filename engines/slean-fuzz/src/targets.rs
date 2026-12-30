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

/// A module's own file (`.slean`) as `lean` imports one (spec 017 FR44, FR54: slean-lean's `pack_read`): its data parts, then those of its code, built from the file's rows, with each part's lists and
/// extension entries read; what an import's walk asks of it; and the file's tables, its `.ilean` and Lake's trace records as their readers read them (spec 017 DEC-10, FR62). The input is written to a
/// file of its own in `dir` (the reader keeps what it built by the file), with its checksums made right again: one whose contents are others isn't opened (spec 017 FR74).
pub fn slean_pack(bytes: &[u8], dir: &Path) -> Outcome {
    use lean_types::ProdApi as _;
    use slean_lean::env::pack_read;
    use std::sync::atomic::{AtomicU64, Ordering};
    static CASE: AtomicU64 = AtomicU64::new(0);
    let b = slean_pack::form::changed::sealed_again(bytes.to_vec());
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
    if let Ok(pack) = slean_pack::raw::Pack::of_bytes(b) {
        if let Ok(ms) = pack.modules() {
            for i in 0..ms.len().min(64) {
                let Ok(m) = ms.get(i) else { continue };
                let _ =
                    slean_pack::adapter::each_import(&pack, m.imports, |name, how| Ok((name, how)));
                let _ = slean_pack::adapter::module_files_of(&pack, i);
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
        let _ = slean_pack::c_text::in_pack(&pack);
        let _ = slean_pack::held::part_hashes_of(&path);
    }
    let _ = slean_pack::lake_traces::read_pack(&path);
    let _ = std::fs::remove_file(&path);
    Outcome::of(ok)
}

/// A built part's module data, read as an import reads it: its lists, each a list of what it's one of (a file in which something else is there is refused, spec 003 FR18), and each extension's entries,
/// built from the file where they were left for later (`pack_read::build`). What an entry is, only its extension knows: that's no part of this boundary, as an `.olean`'s objects are not.
fn read_module_data(md: &lean_types::lean::environment::ModuleData) {
    use lean_types::ProdApi as _;
    use lean_types::derive::Hashable as _;
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::environment::ModuleDataApi as _;
    use lean_types::lean::setup::ImportApi as _;
    for import in md.imports().iter() {
        let _ = (
            import.module().to_string(),
            import.import_all(),
            import.is_exported(),
            import.is_meta(),
        );
    }
    // (what waits in a file is built when somebody reads it. Whoever finds only there that the file is damaged ends with its name, which is right, and would end this process)
    fn there<T: lean_obj::Value>(array: &lean_obj::LArray<T>) -> &[T] {
        use lean_obj::{LArray, Obj, Value as _};
        let of_any = LArray::<Obj>::cast_ref(array.as_obj());
        let is_there = slean_lean::env::pack_read::build(of_any).is_ok();
        if is_there { array.as_slice() } else { &[] }
    }
    for name in [md.const_names(), md.extra_const_names()]
        .into_iter()
        .flat_map(there)
    {
        let _ = name.hash();
    }
    for constant in there(md.constants()) {
        let _ = slean_lean::data::vocab::declaration::to_constant_val(constant)
            .name()
            .hash();
    }
    for pair in md.entries().iter() {
        let _ = (pair.fst().hash(), there(pair.snd()).len());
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
            Ok(text) => any |= json(text.as_bytes()) == Outcome::Accepted,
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
