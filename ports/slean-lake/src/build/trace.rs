//! Port of Lake's `Lake.Build.Trace` (`src/lake/Lake/Build/Trace.lean`): hashes, modification
//! times and build traces. The trace classes' generic combinators (`computeTrace`, `mixTraceList`,
//! `computeArrayTrace`, ...), the instances and `MTime.checkUpToDate`, which take or build
//! type-class closures, are the original's (export!'s forwarders and aliases).
//!
//! `Hash` is a `UInt64`; `MTime` is `IO.FS.SystemTime`; a `BuildTrace` is a structure with the
//! object fields `caption`, `inputs`, `mtime` and the scalar `hash`. Since v4.37 `inputs` is a
//! `List`, stored in reverse order so that `mix` is O(1) (`serializeInputs` restores mix order).
//! Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::containers::{BoxedApi, OptionApi};
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io::{MetadataApi, SystemTime};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonNumber, JsonNumberApi, JsonView};
use lean_types::{Boxed, Option};

/// `Hash.nil`, "same as `Name.anonymous`".
pub const NIL: u64 = slean_base::names::ANONYMOUS_HASH;

/// `Hash.mix`: `mixHash`.
pub fn mix(a: u64, b: u64) -> u64 {
    slean_rt::hash::hash(a, b)
}

/// `Lake.Hash.mix`.
#[lean_obj::lean_export("Lake.Hash.mix", boxed)]
pub fn hash_mix(a: u64, b: u64) -> u64 {
    mix(a, b)
}

/// `Hash.ofHex`: digits up to `'9'` count from `'0'`, bytes from `'a'` on from `'a' - 10`, the
/// rest from `'A' - 10`, in wrapping `UInt8`/`UInt64` arithmetic; no validation.
pub fn of_hex(s: &[u8]) -> u64 {
    s.iter().fold(0u64, |n, &c| {
        let d = if c <= 57 {
            c.wrapping_sub(48)
        } else if 97 <= c {
            c.wrapping_sub(87)
        } else {
            c.wrapping_sub(55)
        };
        n.wrapping_mul(16).wrapping_add(u64::from(d))
    })
}

/// `Lake.Hash.ofHex`.
#[lean_obj::lean_export("Lake.Hash.ofHex", boxed)]
pub fn of_hex_port(s: &LString) -> u64 {
    of_hex(s.as_bytes())
}

/// `Hash.ofHex?` on bytes: 16 hex digits (as `isHex` counts them) or nothing.
pub(crate) fn of_hex_opt(s: &[u8]) -> std::option::Option<u64> {
    (s.len() == 16 && crate::util::string::is_hex(s)).then(|| of_hex(s))
}

fn some_hash(h: std::option::Option<u64>) -> Option<Boxed<u64>> {
    Option::from_option(h.map(Boxed::new))
}

/// `Lake.Hash.ofHex?`.
#[lean_obj::lean_export("Lake.Hash.ofHex?", boxed)]
pub fn of_hex_q(s: &LString) -> Option<Boxed<u64>> {
    some_hash(of_hex_opt(s.as_bytes()))
}

/// `Lake.Hash.ofString?` (`ofHex?`).
#[lean_obj::lean_export("Lake.Hash.ofString?", boxed)]
pub fn of_string_q(s: &LString) -> Option<Boxed<u64>> {
    of_hex_q(s)
}

/// `Lake.Hash.ofNat n := ⟨n.toUInt64⟩`: the low 64 bits.
#[lean_obj::lean_export("Lake.Hash.ofNat", boxed)]
pub fn of_nat(n: &Nat) -> u64 {
    n.low_u64()
}

/// `Lake.Hash.ofDecimal? s := s.toNat?.map ofNat`: `String.toNat?`'s digits with `_` separators,
/// taken modulo 2^64 as `toUInt64` does.
#[lean_obj::lean_export("Lake.Hash.ofDecimal?")]
pub fn of_decimal_q(s: LString) -> Option<Boxed<u64>> {
    let b = s.as_bytes();
    let mut last_was_digit = false;
    for &c in b {
        if c == b'_' {
            if !last_was_digit {
                return Option::none();
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return Option::none();
        }
    }
    if !last_was_digit {
        return Option::none();
    }
    let n = b.iter().filter(|&&c| c != b'_').fold(0u64, |n, &c| {
        n.wrapping_mul(10).wrapping_add(u64::from(c - b'0'))
    });
    some_hash(Some(n))
}

/// `Lake.Hash.hex`: 16 lower-case hex digits.
#[lean_obj::lean_export("Lake.Hash.hex", boxed)]
pub fn hex(h: u64) -> LString {
    LString::new(&crate::util::string::lower_hex_u64(h))
}

/// `Lake.Hash.toString` (`hex`).
#[lean_obj::lean_export("Lake.Hash.toString", boxed)]
pub fn to_string_port(h: u64) -> LString {
    hex(h)
}

/// `Hash.ofHashable s` for a string: `mix nil (hash s)` (`lean_string_hash`).
fn string_hash(s: &LString) -> u64 {
    mix(NIL, slean_rt::string::hash(s))
}

/// `Lake.Hash.ofString`.
#[lean_obj::lean_export("Lake.Hash.ofString", boxed)]
pub fn of_string(s: &LString) -> u64 {
    string_hash(s)
}

/// `String.crlfToLf`: every `\r\n` becomes `\n`.
pub(crate) fn crlf_to_lf(s: &str) -> std::borrow::Cow<'_, str> {
    if s.contains("\r\n") {
        std::borrow::Cow::Owned(s.replace("\r\n", "\n"))
    } else {
        std::borrow::Cow::Borrowed(s)
    }
}

/// `Lake.Hash.ofText`: `ofString` of the text with its line endings normalized.
#[lean_obj::lean_export("Lake.Hash.ofText", boxed)]
pub fn of_text(s: &LString) -> u64 {
    match crlf_to_lf(s.as_str()) {
        std::borrow::Cow::Borrowed(_) => string_hash(s),
        std::borrow::Cow::Owned(t) => string_hash(&LString::new(&t)),
    }
}

/// `Lake.Hash.ofBool` (deprecated): `ofHashable b`, with `hash true = 11`, `hash false = 13`.
#[lean_obj::lean_export("Lake.Hash.ofBool", boxed)]
pub fn of_bool(b: bool) -> u64 {
    mix(NIL, if b { 11 } else { 13 })
}

/// `Lake.Hash.toJson`: the hex string.
#[lean_obj::lean_export("Lake.Hash.toJson", boxed)]
pub fn to_json(h: u64) -> Json {
    Json::str(hex(h))
}

/// `Lake.Hash.ofJsonNumber?`: a natural number below 2^64 (exponent 0, mantissa ≥ 0).
#[lean_obj::lean_export("Lake.Hash.ofJsonNumber?", boxed)]
pub fn of_json_number_q(n: &JsonNumber) -> Except<LString, Boxed<u64>> {
    let natural = n.exponent().to_u64() == Some(0) && *n.mantissa() >= lean_obj::Int::from_i64(0);
    if !natural {
        return Except::error(LString::new("number is not a natural"));
    }
    match n.mantissa().to_nat().to_u64() {
        Some(v) => Except::ok(Boxed::new(v)),
        None => Except::error(LString::new("number too big")),
    }
}

/// `Lake.Hash.fromJson?`.
#[lean_obj::lean_export("Lake.Hash.fromJson?")]
pub fn from_json_q(j: Json) -> Except<LString, Boxed<u64>> {
    match j.view() {
        JsonView::Str { s } => {
            let b = s.as_bytes();
            if !crate::util::string::is_hex(b) {
                Except::error(LString::new("invalid hash: expected hexadecimal string"))
            } else if b.len() != 16 {
                Except::error(LString::new(
                    "invalid hash: expected hexadecimal string of length 16",
                ))
            } else {
                Except::ok(Boxed::new(of_hex(b)))
            }
        }
        JsonView::Num { n } => {
            // `mapError (s!"invalid hash: {·}")`.
            let r = of_json_number_q(n);
            match r.view() {
                lean_types::init::prelude::ExceptView::Error { a0 } => {
                    Except::error(LString::new(&format!("invalid hash: {}", a0.as_str())))
                }
                lean_types::init::prelude::ExceptView::Ok { .. } => r,
            }
        }
        _ => Except::error(LString::new("invalid hash: expected string or number")),
    }
}

/// `Lake.instDecidableEqHash`.
pub fn dec_eq_hash(a: u64, b: u64) -> bool {
    a == b
}

/// `Lake.computeBinFileHash`: `Hash.ofByteArray` of the file's bytes (`mix nil (hash bytes)`).
#[lean_obj::lean_export("Lake.computeBinFileHash", io, boxed)]
pub fn compute_bin_file_hash(file: &FilePath) -> Result<u64, IoError> {
    let bytes = crate::util::io::read_bin_file(file)?;
    let bytes = lean_obj::LByteArray::cast_ref(bytes.as_obj());
    Ok(mix(NIL, slean_rt::array::byte_array_hash(bytes)))
}

/// `Lake.computeTextFileHash`: `Hash.ofText` of the file's text.
#[lean_obj::lean_export("Lake.computeTextFileHash", io, boxed)]
pub fn compute_text_file_hash(file: &FilePath) -> Result<u64, IoError> {
    let text = crate::util::io::read_file(file)?;
    Ok(of_text(&text))
}

/// `Lake.computeFileHash file text`.
#[lean_obj::lean_export("Lake.computeFileHash", io, boxed)]
pub fn compute_file_hash(file: &FilePath, text: bool) -> Result<u64, IoError> {
    if text {
        compute_text_file_hash(file)
    } else {
        compute_bin_file_hash(file)
    }
}

/// `Lake.Hash.load?`: the file's hash (`ofString?` of its text), or nothing when it cannot be
/// read.
#[lean_obj::lean_export("Lake.Hash.load?", world, boxed)]
pub fn load_q(file: &FilePath) -> Option<Boxed<u64>> {
    match crate::util::io::read_file(file) {
        Ok(text) => of_string_q(&text),
        Err(_) => Option::none(),
    }
}

/// `Lake.getFileMTime`: the `modified` time of the file's metadata.
#[lean_obj::lean_export("Lake.getFileMTime", io, boxed)]
pub fn get_file_m_time(file: &FilePath) -> Result<SystemTime, IoError> {
    // spec 031 FR117: a record a pack holds (spec 017 FR60) has the time it was written.
    use lean_types::init::system::file_path::FilePathApi;
    if let Some(r) = slean_pack::lake_traces::get(std::path::Path::new(file.to_string().as_str())) {
        use lean_types::init::system::io::SystemTimeApi;
        return Ok(SystemTime::mk(
            lean_obj::Int::from_i64(r.mtime.0),
            r.mtime.1,
        ));
    }
    // spec 031 FR118: a module's `.ilean` its pack holds has the pack's time.
    if let Some(pack) = slean_pack::ilean::holder(std::path::Path::new(file.to_string().as_str())) {
        let pack = FilePath::mk(LString::new(&pack.to_string_lossy()));
        return modified(&pack);
    }
    modified(file)
}

/// The time `file` was modified, of its metadata.
fn modified(file: &FilePath) -> Result<SystemTime, IoError> {
    let md = slean_rt::observe::own(|| lean_types::externs::init::system::io::metadata(file));
    Ok(md?.modified().clone())
}

// ---- BuildTrace ---------------------------------------------------------------------------------

/// A `BuildTrace` object.
pub(crate) fn trace(caption: LString, inputs: Obj, hash: u64, mtime: Obj) -> Obj {
    Obj::new_ctor(0, [caption.into_obj(), inputs, mtime], 8)
        .u64(0, hash)
        .finish()
}

/// The `inputs` of a trace with none: `[]` (v4.37's `List`).
pub(crate) fn no_inputs() -> Obj {
    Obj::boxed(0)
}

/// A trace's fields: caption, inputs, mtime and hash.
pub(crate) fn fields(t: &Obj) -> (&Obj, &Obj, &Obj, u64) {
    let c = t.ctor().expect("a BuildTrace is a structure");
    (c.field(0), c.field(1), c.field(2), c.u64(0))
}

/// `(0 : MTime)`: `⟨0, 0⟩`.
pub(crate) fn mtime_zero() -> Obj {
    use lean_types::init::system::io::SystemTimeApi;
    SystemTime::mk(lean_obj::Int::from_i64(0), 0).into_obj()
}

/// `Lake.BuildTrace.withCaption`.
#[lean_obj::lean_export("Lake.BuildTrace.withCaption")]
pub fn with_caption(caption: LString, t: Obj) -> Obj {
    let (_, inputs, mtime, hash) = fields(&t);
    trace(caption, inputs.clone(), hash, mtime.clone())
}

/// `Lake.BuildTrace.withoutInputs`: `{self with inputs := []}`.
#[lean_obj::lean_export("Lake.BuildTrace.withoutInputs")]
pub fn without_inputs(t: Obj) -> Obj {
    let (caption, _, mtime, hash) = fields(&t);
    trace(
        LString::cast_ref(caption).clone(),
        no_inputs(),
        hash,
        mtime.clone(),
    )
}

/// `Lake.BuildTrace.ofHash`.
#[lean_obj::lean_export("Lake.BuildTrace.ofHash", boxed)]
pub fn of_hash(hash: u64, caption: LString) -> Obj {
    trace(caption, no_inputs(), hash, mtime_zero())
}

/// `.ofHash (pureHash s) s!"{caption}: {s}"`, what `addPureTrace s caption` adds, of a string.
pub(crate) fn of_pure_string(caption: &str, s: &str) -> Obj {
    of_hash(pure_hash(s), LString::new(&format!("{caption}: {s}")))
}

/// [`of_pure_string`] of an array of strings. The pure hash is `computeArrayHash`: `Hash.nil` mixed left to right with
/// each string's. That instance wins over `Hashable (Array α)`'s. The caption has the `#[a, b]` form.
pub(crate) fn of_pure_strings(caption: &str, args: &[String]) -> Obj {
    let hash = args.iter().map(|s| pure_hash(s)).fold(NIL, hash_mix);
    let caption = format!("{caption}: #[{}]", args.join(", "));
    of_hash(hash, LString::new(&caption))
}

/// `Hash.ofHashable s`.
fn pure_hash(s: &str) -> u64 {
    hash_mix(NIL, slean_rt::string::hash(&LString::new(s)))
}

/// `Lake.BuildTrace.ofMTime`.
#[lean_obj::lean_export("Lake.BuildTrace.ofMTime")]
pub fn of_m_time(mtime: SystemTime, caption: LString) -> Obj {
    trace(caption, no_inputs(), NIL, mtime.into_obj())
}

/// `Lake.BuildTrace.nil`.
#[lean_obj::lean_export("Lake.BuildTrace.nil")]
pub fn build_trace_nil(caption: LString) -> Obj {
    trace(caption, no_inputs(), NIL, mtime_zero())
}

/// `MTime`'s `compare` (`SystemTime`'s derived `Ord`: seconds, then nanoseconds).
fn mtime_cmp(a: &Obj, b: &Obj) -> std::cmp::Ordering {
    use lean_types::init::system::io::SystemTimeApi;
    let (a, b) = (SystemTime::cast_ref(a), SystemTime::cast_ref(b));
    a.sec().cmp(b.sec()).then(a.nsec().cmp(&b.nsec()))
}

/// `Lake.BuildTrace.mix t1 t2` (v4.37): `t1`'s caption, `t2 :: t1.inputs` (the inputs are kept
/// in reverse), mixed hashes and the later time (`max`: `t1`'s if it compares greater, else
/// `t2`'s).
#[lean_obj::lean_export("Lake.BuildTrace.mix")]
pub fn build_trace_mix(t1: Obj, t2: Obj) -> Obj {
    let (_, _, m1, h1) = fields(&t1);
    let (_, _, m2, h2) = fields(&t2);
    let mtime = if mtime_cmp(m1, m2).is_gt() {
        m1.clone()
    } else {
        m2.clone()
    };
    let hash = mix(h1, h2);
    // In place when `t1` is exclusive, as Lean's compiled `mix` reuses its cell.
    let mut t = t1;
    let mut m = t.make_mut().expect("a BuildTrace is a structure");
    let inputs = m.take(1);
    m.set(1, Obj::new_ctor(1, [t2, inputs], 0).finish());
    m.set(2, mtime);
    m.set_u64(0, hash);
    t
}

/// `Lake.Hash.ofByteArray bytes`: `ofHashable bytes`.
#[lean_obj::lean_export("Lake.Hash.ofByteArray", boxed)]
pub fn hash_of_byte_array(bytes: &lean_types::ByteArray) -> u64 {
    of_bytes(lean_obj::LByteArray::cast_ref(bytes.as_obj()).as_slice())
}

/// `Hash.ofByteArray` of `bytes` (`computeBinFileHash`'s hash of a file's bytes).
pub fn of_bytes(bytes: &[u8]) -> u64 {
    mix(NIL, slean_rt::hash::hash_str(bytes, 11))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR21: mixing into an exclusive trace updates its cell in place, as Lean's compiled
    /// `BuildTrace.mix` does, and since v4.37 conses the mixed trace onto `inputs` (kept in reverse
    /// mix order), the old list reused as the tail; a shared trace is left as it was.
    #[test]
    fn mixing_into_an_exclusive_trace_reuses_its_inputs() {
        use lean_types::containers::ListApi;
        let leaf = |h: u64| trace(LString::new("leaf"), no_inputs(), h, mtime_zero());
        let hashes = |t: &Obj| -> Vec<u64> {
            lean_types::List::<Obj>::cast_ref(fields(t).1)
                .iter()
                .map(|i| fields(i).3)
                .collect()
        };
        let t1 = trace(LString::new("t1"), no_inputs(), 1, mtime_zero());
        let cell = t1.addr();
        let t = build_trace_mix(t1, leaf(2));
        let inputs = fields(&t).1.addr();
        let t = build_trace_mix(t, leaf(3));
        assert_eq!(t.addr(), cell, "the same cell, updated in place");
        let tail = fields(&t).1.ctor().expect("a cons").field(1).addr();
        assert_eq!(tail, inputs, "the old inputs, the new list's tail");
        assert_eq!(hashes(&t), [3, 2], "the inputs, latest first");
        assert_eq!(LString::cast_ref(fields(&t).0).as_str(), "t1");
        // A shared trace keeps its inputs: the mix gets a copy of the cell.
        let kept = t.clone();
        let mixed = build_trace_mix(t, leaf(4));
        assert_eq!(hashes(&kept), [3, 2]);
        assert_eq!(hashes(&mixed), [4, 3, 2]);
        assert_eq!(fields(&mixed).3, mix(fields(&kept).3, 4));
    }

    #[test]
    fn hex_and_text_as_lake_reads_them() {
        // Lake's own examples (Trace.lean): ofHex "0123456789", "abcdeF", "ABCDEF".
        assert_eq!(of_hex(b"0123456789"), 0x0123456789);
        assert_eq!(of_hex(b"abcdeF"), 0xabcdef);
        assert_eq!(of_hex(b"ABCDEF"), 0xABCDEF);
        assert_eq!(of_hex_opt(b"0123456789abcdef"), Some(0x0123456789abcdef));
        assert_eq!(of_hex_opt(b"0123456789ABCDEF"), None);
        assert_eq!(of_hex_opt(b"123"), None);
        assert_eq!(crlf_to_lf("a\r\nb\rc\r\n"), "a\nb\rc\n");
    }
}

/// `MTime`'s `compare`, for ports in other files.
pub(crate) fn mtime_cmp_pub(a: &Obj, b: &Obj) -> std::cmp::Ordering {
    mtime_cmp(a, b)
}
