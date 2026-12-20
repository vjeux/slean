//! Port of Lake's `Lake.Util.Version` (`src/lake/Lake/Util/Version.lean`): semantic version
//! cores and standard versions (`major.minor.patch[-descr]`), their parsers, printing, ordering and
//! equality. The parser monad's inner steps (`parseM`, `parseVerComponents`, ...), the derived
//! `Repr`s and the instances are the original's. Lake code is not under a heartbeat budget.
//!
//! A `SemVerCore` is a structure of three `Nat`s; a `StdVer` holds its `SemVerCore` and the
//! special descriptor string.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::containers::{BoxedApi, OptionApi};
use lean_types::init::data::ord::basic::Ordering as LeanOrdering;
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorView as IoErrorView};
use lean_types::{Boxed, Option as LOption};
use std::cmp::Ordering;

/// `String.Slice.toNat?`: decimal digits with single `_` separators between digits, as the
/// little-endian base-2^64 limbs of a number of any size.
pub fn decimal_limbs(s: &[u8]) -> Option<Vec<u64>> {
    let mut last_was_digit = false;
    for &c in s {
        if c == b'_' {
            if !last_was_digit {
                return None;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return None;
        }
    }
    if !last_was_digit {
        return None;
    }
    // Times ten plus each digit.
    let mut limbs: Vec<u64> = vec![0];
    for &c in s.iter().filter(|&&c| c != b'_') {
        let mut carry = u128::from(c - b'0');
        for l in limbs.iter_mut() {
            let v = u128::from(*l) * 10 + carry;
            *l = v as u64;
            carry = v >> 64;
        }
        if carry != 0 {
            limbs.push(carry as u64);
        }
    }
    Some(limbs)
}

/// `String.Slice.toNat?` as a `Nat`.
pub fn decimal_nat(s: &[u8]) -> Option<Nat> {
    decimal_limbs(s).map(|l| Nat::from_limbs(&l))
}

/// `parseVerComponents` from byte `p`: the `.`-separated components made of ASCII letters,
/// digits and `*`, and the position where they end.
fn ver_components(s: &str, mut p: usize) -> (Vec<&str>, usize) {
    let b = s.as_bytes();
    let mut cs = Vec::new();
    let mut ini = p;
    while p < b.len() {
        let c = b[p];
        if c == b'.' {
            cs.push(&s[ini..p]);
            p += 1;
            ini = p;
        } else if c.is_ascii_alphanumeric() || c == b'*' {
            p += 1;
        } else {
            break;
        }
    }
    cs.push(&s[ini..p]);
    (cs, p)
}

/// A version core's numbers, as limbs.
type Core = [Vec<u64>; 3];

/// `SemVerCore.parseM` from byte `p`: three numeric components, or Lake's message.
fn sem_ver_core_at(s: &str, p: usize) -> Result<(Core, usize), String> {
    let (cs, p) = ver_components(s, p);
    let r = if cs.len() == 3 {
        let mut v = Vec::with_capacity(3);
        let mut err = None;
        for (what, c) in ["major", "minor", "patch"].iter().zip(&cs) {
            match decimal_limbs(c.as_bytes()) {
                Some(n) => v.push(n),
                None => {
                    err = Some(format!(
                        "invalid {what} version: expected numeral, got '{c}'"
                    ));
                    break;
                }
            }
        }
        match err {
            Some(e) => Err(e),
            None => Ok(<Core>::try_from(v).expect("three components")),
        }
    } else {
        Err(format!(
            "incorrect number of components: got {}, expected 3",
            cs.len()
        ))
    };
    r.map(|v| (v, p))
        .map_err(|e| format!("invalid version core: {e}"))
}

/// `parseSpecialDescr` at byte `p`: `""` unless a `-` starts the descriptor, which then runs to
/// the next whitespace and must not be empty.
fn special_descr_at(s: &str, p: usize) -> Result<(String, usize), String> {
    let b = s.as_bytes();
    if p >= b.len() || b[p] != b'-' {
        return Ok((String::new(), p));
    }
    let start = p + 1;
    let end = s[start..]
        .char_indices()
        .find(|(_, c)| matches!(c, ' ' | '\t' | '\r' | '\n'))
        .map_or(s.len(), |(i, _)| start + i);
    if end == start {
        return Err("invalid version: '-' suffix cannot be empty".into());
    }
    Ok((s[start..end].to_string(), end))
}

/// `runVerParse`: the whole string must be consumed.
fn run_ver_parse<T>(s: &str, r: Result<(T, usize), String>) -> Result<T, String> {
    let (v, p) = r?;
    if p == s.len() {
        Ok(v)
    } else {
        Err(format!(
            "unexpected characters at end of version: {}",
            &s[p..]
        ))
    }
}

/// A `SemVerCore` object.
fn sem_ver_core(core: Core) -> Obj {
    let [a, b, c] = core.map(|l| Nat::from_limbs(&l).into_obj());
    Obj::new_ctor(0, [a, b, c], 0).finish()
}

/// A `StdVer` object.
fn std_ver(core: Obj, descr: LString) -> Obj {
    Obj::new_ctor(0, [core, descr.into_obj()], 0).finish()
}

fn except(r: Result<Obj, String>) -> Except<LString, Obj> {
    match r {
        Ok(v) => Except::ok(v),
        Err(e) => Except::error(LString::new(&e)),
    }
}

/// `Lake.SemVerCore.parse`.
#[lean_obj::lean_export("Lake.SemVerCore.parse")]
pub fn sem_ver_core_parse(s: LString) -> Except<LString, Obj> {
    let s = s.as_str();
    except(run_ver_parse(s, sem_ver_core_at(s, 0)).map(sem_ver_core))
}

/// `Lake.StdVer.parse`: a version core and an optional `-descr`.
#[lean_obj::lean_export("Lake.StdVer.parse")]
pub fn std_ver_parse(s: LString) -> Except<LString, Obj> {
    except(parse_std_ver(s.as_str()))
}

/// `StdVer.parse` of a string slice, as the version's object.
pub(crate) fn parse_std_ver(s: &str) -> Result<Obj, String> {
    let r = sem_ver_core_at(s, 0).and_then(|(core, p)| {
        let (descr, p) = special_descr_at(s, p)?;
        Ok(((core, descr), p))
    });
    run_ver_parse(s, r).map(|(core, descr)| std_ver(sem_ver_core(core), LString::new(&descr)))
}

/// A version core's numbers.
fn core_fields(v: &Obj) -> [&Nat; 3] {
    let c = v.ctor().expect("a SemVerCore is a structure");
    [0, 1, 2].map(|i| Nat::cast_ref(c.field(i)))
}

/// A standard version's core and descriptor.
fn std_fields(v: &Obj) -> (&Obj, &LString) {
    let c = v.ctor().expect("a StdVer is a structure");
    (c.field(0), LString::cast_ref(c.field(1)))
}

pub(crate) fn core_string(v: &Obj) -> String {
    let [a, b, c] = core_fields(v);
    format!("{a}.{b}.{c}")
}

/// `Lake.SemVerCore.toString`: `major.minor.patch`.
#[lean_obj::lean_export("Lake.SemVerCore.toString", boxed)]
pub fn sem_ver_core_to_string(v: &Obj) -> LString {
    LString::new(&core_string(v))
}

/// `Lake.StdVer.toString`: the core, then `-descr` when there is one.
#[lean_obj::lean_export("Lake.StdVer.toString", boxed)]
pub fn std_ver_to_string(v: &Obj) -> LString {
    let (core, descr) = std_fields(v);
    let core = core_string(core);
    LString::new(&if descr.as_str().is_empty() {
        core
    } else {
        format!("{core}-{}", descr.as_str())
    })
}

/// The derived `Ord` of `SemVerCore`: major, minor, then patch.
pub(crate) fn core_cmp(a: &Obj, b: &Obj) -> Ordering {
    let (a, b) = (core_fields(a), core_fields(b));
    a[0].cmp(b[0]).then(a[1].cmp(b[1])).then(a[2].cmp(b[2]))
}

fn lean_ordering(o: Ordering) -> LeanOrdering {
    match o {
        Ordering::Less => LeanOrdering::Lt,
        Ordering::Equal => LeanOrdering::Eq,
        Ordering::Greater => LeanOrdering::Gt,
    }
}

/// `Lake.instOrdSemVerCore.ord`.
pub fn sem_ver_core_ord(a: &Obj, b: &Obj) -> LeanOrdering {
    lean_ordering(core_cmp(a, b))
}

/// `Lake.StdVer.compare`: the cores, then a version without a descriptor after one with, then
/// the descriptors' strings.
#[lean_obj::lean_export("Lake.StdVer.compare", boxed, ret_repr = u8)]
pub fn std_ver_compare(a: &Obj, b: &Obj) -> LeanOrdering {
    lean_ordering(std_ver_cmp(a, b))
}

fn std_ver_cmp(a: &Obj, b: &Obj) -> Ordering {
    let ((ca, da), (cb, db)) = (std_fields(a), std_fields(b));
    core_cmp(ca, cb).then_with(|| match (da.as_str().is_empty(), db.as_str().is_empty()) {
        (true, true) => Ordering::Equal,
        (false, true) => Ordering::Less,
        (true, false) => Ordering::Greater,
        (false, false) => da.as_bytes().cmp(db.as_bytes()),
    })
}

/// `Lake.instDecidableEqSemVerCore.decEq`.
pub fn sem_ver_core_dec_eq(a: &Obj, b: &Obj) -> bool {
    core_cmp(a, b).is_eq()
}

/// `Lake.instDecidableEqSemVerCore`.
pub fn inst_decidable_eq_sem_ver_core(a: &Obj, b: &Obj) -> bool {
    core_cmp(a, b).is_eq()
}

/// `Lake.instDecidableEqStdVer`: equal cores and descriptors.
pub fn inst_decidable_eq_std_ver(a: &Obj, b: &Obj) -> bool {
    let ((ca, da), (cb, db)) = (std_fields(a), std_fields(b));
    core_cmp(ca, cb).is_eq() && da.as_bytes() == db.as_bytes()
}

/// `Lake.StdVer.ofSemVerCore`: no descriptor.
#[lean_obj::lean_export("Lake.StdVer.ofSemVerCore")]
pub fn of_sem_ver_core(core: Obj) -> Obj {
    std_ver(core, LString::new(""))
}

// ---- ToolchainVer -------------------------------------------------------------------------------
//
// Constructors: 0 `release ver`, 1 `nightly date rev?`, 2 `pr n`, 3 `other v`; the computed field
// `toString` is each constructor's first field.

const DEFAULT_ORIGIN: &str = "leanprover/lean4";
const PR_ORIGIN: &str = "leanprover/lean4-pr-releases";

fn toolchain2(tag: u8, string: &str, field: Obj) -> Obj {
    Obj::new_ctor(tag, [LString::new(string).into_obj(), field], 0).finish()
}

fn std_ver_string(v: &Obj) -> String {
    let (core, descr) = std_fields(v);
    let core = core_string(core);
    if descr.as_str().is_empty() {
        core
    } else {
        format!("{core}-{}", descr.as_str())
    }
}

/// `Lake.ToolchainVer.release._override`: `leanprover/lean4:v{ver}`.
#[lean_obj::lean_export("Lake.ToolchainVer.release._override")]
pub fn release_override(ver: Obj) -> Obj {
    let s = format!("{DEFAULT_ORIGIN}:v{}", std_ver_string(&ver));
    toolchain2(0, &s, ver)
}

/// `Lake.ToolchainVer.nightly._override`: `leanprover/lean4:nightly-{date}`, then `-rev{r}`.
#[lean_obj::lean_export("Lake.ToolchainVer.nightly._override")]
pub fn nightly_override(date: Obj, rev: LOption<Nat>) -> Obj {
    let mut s = format!(
        "{DEFAULT_ORIGIN}:nightly-{}",
        crate::util::date::to_string_port(&date).as_str()
    );
    if let Some(r) = rev.get() {
        s.push_str(&format!("-rev{r}"));
    }
    Obj::new_ctor(1, [LString::new(&s).into_obj(), date, rev.into_obj()], 0).finish()
}

/// `Lake.ToolchainVer.pr._override`: `leanprover/lean4-pr-releases:pr-release-{n}`.
#[lean_obj::lean_export("Lake.ToolchainVer.pr._override")]
pub fn pr_override(n: Nat) -> Obj {
    let s = format!("{PR_ORIGIN}:pr-release-{n}");
    toolchain2(2, &s, n.into_obj())
}

/// `Lake.ToolchainVer.other._override`: the string itself.
#[lean_obj::lean_export("Lake.ToolchainVer.other._override")]
pub fn other_override(v: LString) -> Obj {
    let s = v.as_str().to_string();
    toolchain2(3, &s, v.into_obj())
}

/// The computed `toString` of a toolchain version.
fn toolchain_string(t: &Obj) -> &LString {
    LString::cast_ref(t.ctor().expect("a ToolchainVer is a constructor").field(0))
}

/// `Lake.ToolchainVer.ofString`: a release (`v` and a standard version, or a bare standard
/// version), a nightly (`nightly-YYYY-MM-DD[-revN]`), a PR release (`pr-release-N`), each with its
/// origin or none, else `other`.
#[lean_obj::lean_export("Lake.ToolchainVer.ofString")]
pub fn of_string(ver: LString) -> Obj {
    let v = ver.as_str();
    let (origin, tag) = match v.find(':') {
        Some(i) => (&v[..i], &v[i + 1..]),
        None => ("", v),
    };
    let no_origin = origin.is_empty();
    if let Some(rest) = tag.strip_prefix('v') {
        if let Ok(sv) = parse_std_ver(rest) {
            if no_origin || origin == DEFAULT_ORIGIN {
                return release_override(sv);
            }
        }
    } else if let Some(rest) = tag.strip_prefix("nightly-") {
        let cut = rest.char_indices().nth(10).map_or(rest.len(), |(i, _)| i);
        let date = crate::util::date::of_string_q(LString::new(&rest[..cut]));
        if let Some(date) = date.get() {
            let rev = rest[cut..]
                .strip_prefix("-rev")
                .and_then(|s| decimal_nat(s.as_bytes()));
            if rest.chars().count() <= 10 || rev.is_some() {
                let nightly_origin = no_origin
                    || origin
                        .strip_prefix(DEFAULT_ORIGIN)
                        .is_some_and(|s| s.is_empty() || s == "-nightly");
                if nightly_origin {
                    return nightly_override(date.clone(), LOption::from_option(rev));
                }
            }
        }
    } else if let Some(n) = tag.strip_prefix("pr-release-") {
        if let Some(n) = decimal_nat(n.as_bytes()) {
            if no_origin || origin == PR_ORIGIN {
                return pr_override(n);
            }
        }
    } else if let Ok(sv) = parse_std_ver(v) {
        if no_origin || origin == DEFAULT_ORIGIN {
            return release_override(sv);
        }
    }
    other_override(ver)
}

/// `Lake.normalizeToolchain s := (ToolchainVer.ofString s).toString`.
#[lean_obj::lean_export("Lake.normalizeToolchain")]
pub fn normalize_toolchain(s: LString) -> LString {
    toolchain_string(&of_string(s)).clone()
}

/// A toolchain version's constructor index and fields after the computed string.
fn toolchain_parts(t: &Obj) -> (u8, &Obj, Option<&Obj>) {
    let c = t.ctor().expect("a ToolchainVer is a constructor");
    (c.tag(), c.field(1), (c.num_objs() > 2).then(|| c.field(2)))
}

/// A nightly's `rev.getD 0` comparison key and its date.
fn nightly_key(t: &Obj) -> (&Obj, Nat) {
    let (_, date, rev) = toolchain_parts(t);
    let rev = LOption::<Nat>::cast_ref(rev.expect("a nightly has a revision field"));
    (date, rev.get().cloned().unwrap_or_else(|| Nat::from_u64(0)))
}

/// `ToolchainVer.blt` (`strict`) and `ble`.
fn toolchain_le(a: &Obj, b: &Obj, strict: bool) -> bool {
    let ((ta, fa, _), (tb, fb, _)) = (toolchain_parts(a), toolchain_parts(b));
    match (ta, tb) {
        (0, 0) => {
            let o = std_ver_cmp(fa, fb);
            if strict { o.is_lt() } else { o.is_le() }
        }
        (1, 1) => {
            let ((da, ra), (db, rb)) = (nightly_key(a), nightly_key(b));
            let d = date_cmp(da, db);
            d.is_lt() || (d.is_eq() && if strict { ra < rb } else { ra <= rb })
        }
        (2, 2) if !strict => Nat::cast_ref(fa) == Nat::cast_ref(fb),
        (3, 3) if !strict => LString::cast_ref(fa).as_bytes() == LString::cast_ref(fb).as_bytes(),
        _ => false,
    }
}

fn date_cmp(a: &Obj, b: &Obj) -> Ordering {
    match crate::util::date::ord(a, b) {
        LeanOrdering::Lt => Ordering::Less,
        LeanOrdering::Eq => Ordering::Equal,
        LeanOrdering::Gt => Ordering::Greater,
    }
}

/// `Lake.ToolchainVer.blt`.
#[lean_obj::lean_export("Lake.ToolchainVer.blt", boxed)]
pub fn blt(a: &Obj, b: &Obj) -> bool {
    toolchain_le(a, b, true)
}

/// `Lake.ToolchainVer.ble`.
#[lean_obj::lean_export("Lake.ToolchainVer.ble", boxed)]
pub fn ble(a: &Obj, b: &Obj) -> bool {
    toolchain_le(a, b, false)
}

/// `Lake.ToolchainVer.decLt`.
#[lean_obj::lean_export("Lake.ToolchainVer.decLt", boxed)]
pub fn dec_lt(a: &Obj, b: &Obj) -> bool {
    toolchain_le(a, b, true)
}

/// `Lake.ToolchainVer.decLe`.
#[lean_obj::lean_export("Lake.ToolchainVer.decLe", boxed)]
pub fn dec_le(a: &Obj, b: &Obj) -> bool {
    toolchain_le(a, b, false)
}

/// The derived `DecidableEq` of `ToolchainVer`: the same constructor and fields (the computed
/// string follows from them).
fn toolchain_eq(a: &Obj, b: &Obj) -> bool {
    let ((ta, fa, ga), (tb, fb, gb)) = (toolchain_parts(a), toolchain_parts(b));
    if ta != tb {
        return false;
    }
    match ta {
        0 => std_ver_cmp(fa, fb).is_eq() && std_descr_eq(fa, fb),
        1 => {
            let ra = LOption::<Nat>::cast_ref(ga.expect("a nightly has a revision field"));
            let rb = LOption::<Nat>::cast_ref(gb.expect("a nightly has a revision field"));
            date_cmp(fa, fb).is_eq() && ra.get() == rb.get()
        }
        2 => Nat::cast_ref(fa) == Nat::cast_ref(fb),
        _ => LString::cast_ref(fa).as_bytes() == LString::cast_ref(fb).as_bytes(),
    }
}

fn std_descr_eq(a: &Obj, b: &Obj) -> bool {
    std_fields(a).1.as_bytes() == std_fields(b).1.as_bytes()
}

/// `Lake.instDecidableEqToolchainVer.decEq`.
pub fn toolchain_dec_eq(a: Obj, b: Obj) -> bool {
    toolchain_eq(&a, &b)
}

/// `Lake.instDecidableEqToolchainVer`.
pub fn inst_decidable_eq_toolchain_ver(a: Obj, b: Obj) -> bool {
    toolchain_eq(&a, &b)
}

/// `Lake.ToolchainVer.ofDir? dir`: `ofString` of `dir/lean-toolchain`'s trimmed text, or nothing
/// when the file does not exist; other errors are raised.
#[lean_obj::lean_export("Lake.ToolchainVer.ofDir?", io, boxed)]
pub fn of_dir_q(dir: FilePath) -> Result<LOption<Obj>, IoError> {
    // `dir / toolchainFileName` (`mkFilePath [dir, "lean-toolchain"]`).
    let file = FilePath::mk(LString::new(&format!(
        "{}/lean-toolchain",
        dir.to_string().as_str()
    )));
    match slean_init::system::init::system::io::read_file(&file) {
        Ok(text) => {
            let ws = |c: char| matches!(c, ' ' | '\t' | '\r' | '\n');
            let t = text.as_str().trim_matches(ws);
            Ok(LOption::some(of_string(LString::new(t))))
        }
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => Ok(LOption::none()),
        Err(e) => Err(e),
    }
}

// ---- ComparatorOp and VerComparator -------------------------------------------------------------
//
// `ComparatorOp`: 0 `lt`, 1 `le`, 2 `gt`, 3 `ge`, 4 `eq`, 5 `ne`. A `VerComparator` holds its
// `StdVer` and the scalars `op` (byte 0) and `includeSuffixes` (byte 1).

/// `ComparatorOp.parseM`'s trie: the longest operator at byte `p`.
fn comparator_op_at(s: &str, p: usize) -> Option<(u8, usize)> {
    const OPS: [(&str, u8); 9] = [
        ("<=", 1),
        (">=", 3),
        ("!=", 5),
        ("≤", 1),
        ("≥", 3),
        ("≠", 5),
        ("<", 0),
        (">", 2),
        ("=", 4),
    ];
    OPS.iter()
        .filter(|(tk, _)| s[p..].starts_with(tk))
        .max_by_key(|(tk, _)| tk.len())
        .map(|&(tk, op)| (op, p + tk.len()))
}

/// `Lake.ComparatorOp.ofString?`: exactly one operator.
#[lean_obj::lean_export("Lake.ComparatorOp.ofString?", boxed)]
pub fn comparator_op_of_string_q(s: &LString) -> LOption<Boxed<u8>> {
    let s = s.as_str();
    LOption::from_option(
        comparator_op_at(s, 0)
            .filter(|&(_, p)| p == s.len())
            .map(|(op, _)| Boxed::new(op)),
    )
}

fn comparator_op_str(op: u8) -> &'static str {
    ["<", "≤", ">", "≥", "=", "≠"][usize::from(op)]
}

/// `Lake.ComparatorOp.toString`.
#[lean_obj::lean_export("Lake.ComparatorOp.toString", boxed)]
pub fn comparator_op_to_string(op: u8) -> LString {
    LString::new(comparator_op_str(op))
}

/// A `VerComparator` object.
fn ver_comparator(ver: Obj, op: u8, include_suffixes: bool) -> Obj {
    Obj::new_ctor(0, [ver], 2)
        .u8(0, op)
        .u8(1, u8::from(include_suffixes))
        .finish()
}

/// `VerComparator.parseM` from byte `p`.
fn ver_comparator_at(s: &str, p: usize) -> Result<(Obj, usize), String> {
    let (op, q) = comparator_op_at(s, p).ok_or("expected comparison operator")?;
    if q == s.len() {
        return Err(format!(
            "invalid comparison: expected version after `{}`",
            &s[p..]
        ));
    }
    let (core, q) = sem_ver_core_at(s, q)?;
    let core = sem_ver_core(core);
    // `parseSpecialDescr?`: an empty `-` descriptor means "include suffixes".
    let b = s.as_bytes();
    if q < b.len() && b[q] == b'-' {
        let start = q + 1;
        let end = s[start..]
            .char_indices()
            .find(|(_, c)| matches!(c, ' ' | '\t' | '\r' | '\n'))
            .map_or(s.len(), |(i, _)| start + i);
        let descr = &s[start..end];
        let v = if descr.is_empty() {
            ver_comparator(of_sem_ver_core(core), op, true)
        } else {
            ver_comparator(std_ver(core, LString::new(descr)), op, false)
        };
        Ok((v, end))
    } else {
        Ok((ver_comparator(of_sem_ver_core(core), op, false), q))
    }
}

/// `Lake.VerComparator.parse`.
#[lean_obj::lean_export("Lake.VerComparator.parse")]
pub fn ver_comparator_parse(s: LString) -> Except<LString, Obj> {
    let s = s.as_str();
    except(run_ver_parse(s, ver_comparator_at(s, 0)))
}

/// A comparator's version, operator and `includeSuffixes`.
fn comparator_fields(c: &Obj) -> (&Obj, u8, bool) {
    let k = c.ctor().expect("a VerComparator is a structure");
    (k.field(0), k.u8(0), k.u8(1) != 0)
}

/// `op` applied to `ord = compare ver selfVer`.
fn op_holds(op: u8, ord: Ordering) -> bool {
    match op {
        0 => ord.is_lt(),
        1 => ord.is_le(),
        2 => ord.is_gt(),
        3 => ord.is_ge(),
        4 => ord.is_eq(),
        _ => ord.is_ne(),
    }
}

/// `Lake.VerComparator.test self ver`.
#[lean_obj::lean_export("Lake.VerComparator.test", boxed)]
pub fn ver_comparator_test(c: &Obj, ver: &Obj) -> bool {
    let (self_ver, op, include_suffixes) = comparator_fields(c);
    // `ver = selfVer` is the derived equality; `<` and `≤` are `StdVer.compare`'s.
    let full = || match op {
        4 => inst_decidable_eq_std_ver(ver, self_ver),
        5 => !inst_decidable_eq_std_ver(ver, self_ver),
        _ => op_holds(op, std_ver_cmp(ver, self_ver)),
    };
    if include_suffixes {
        return full();
    }
    let ((self_core, self_descr), (ver_core, ver_descr)) = (std_fields(self_ver), std_fields(ver));
    if ver_descr.as_str().is_empty() {
        full()
    } else if self_descr.as_str().is_empty() {
        false
    } else if core_cmp(self_core, ver_core).is_eq() {
        op_holds(op, ver_descr.as_bytes().cmp(self_descr.as_bytes()))
    } else {
        false
    }
}

/// `Lake.VerComparator.toString`: the operator, the version, then `-` when it includes suffixes.
#[lean_obj::lean_export("Lake.VerComparator.toString", boxed)]
pub fn ver_comparator_to_string(c: &Obj) -> LString {
    let (ver, op, include_suffixes) = comparator_fields(c);
    LString::new(&format!(
        "{}{}{}",
        comparator_op_str(op),
        std_ver_string(ver),
        if include_suffixes { "-" } else { "" }
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_parse_as_lake_parses_them() {
        let core = |s: &str| run_ver_parse(s, sem_ver_core_at(s, 0));
        assert_eq!(core("4.37.0"), Ok([vec![4], vec![37], vec![0]]));
        assert_eq!(
            core("4.37"),
            Err("invalid version core: incorrect number of components: got 2, expected 3".into())
        );
        assert_eq!(
            core("4.x.0"),
            Err("invalid version core: invalid minor version: expected numeral, got 'x'".into())
        );
        assert_eq!(
            core("1.2.3 "),
            Err("unexpected characters at end of version:  ".into())
        );
        assert_eq!(special_descr_at("1.2.3-rc1", 5), Ok(("rc1".into(), 9)));
        assert_eq!(
            special_descr_at("1.2.3-", 5),
            Err("invalid version: '-' suffix cannot be empty".into())
        );
        assert_eq!(decimal_limbs(b"18446744073709551616"), Some(vec![0, 1]));
        assert_eq!(decimal_limbs(b"1_0"), Some(vec![10]));
        assert!(decimal_limbs(b"_1").is_none() && decimal_limbs(b"").is_none());
        // ComparatorOp's trie matches the longest operator.
        assert_eq!(comparator_op_at("<=1.2.3", 0), Some((1, 2)));
        assert_eq!(comparator_op_at("<1.2.3", 0), Some((0, 1)));
        assert_eq!(comparator_op_at("≥1", 0), Some((3, 3)));
        assert_eq!(comparator_op_at("!1", 0), None);
    }
}

// ----- Version ranges.
//
// A `VerRange` holds the string it was parsed from (or its clauses' rendering) and its clauses:
// an array of alternatives (`||`), each an array of comparators that must all hold (`,`). A
// version comparator is `ver_comparator` above (`ComparatorOp`: 0 `<`, 1 `≤`, 2 `>`, 3 `≥`,
// 4 `=`, 5 `≠`).

/// The limbs of `n + 1`.
fn limbs_succ(n: &[u64]) -> Vec<u64> {
    let mut v = n.to_vec();
    for l in v.iter_mut() {
        let (r, carry) = l.overflowing_add(1);
        *l = r;
        if !carry {
            return v;
        }
    }
    v.push(1);
    v
}

fn limbs_is_zero(n: &[u64]) -> bool {
    n.iter().all(|&l| l == 0)
}

fn zero() -> Vec<u64> {
    vec![0]
}

/// `parseVerNat what s`.
fn ver_nat(what: &str, c: &str) -> Result<Vec<u64>, String> {
    decimal_limbs(c.as_bytes())
        .ok_or_else(|| format!("invalid {what} version: expected numeral, got '{c}'"))
}

/// `VerComponent`: none, a wildcard or a number.
enum VerComponent {
    Missing,
    Wild,
    Num(Vec<u64>),
}

/// `parseVerComponent what s?`.
fn ver_component(what: &str, c: Option<&&str>) -> Result<VerComponent, String> {
    let Some(c) = c else {
        return Ok(VerComponent::Missing);
    };
    if matches!(*c, "x" | "X" | "*") {
        return Ok(VerComponent::Wild);
    }
    decimal_limbs(c.as_bytes())
        .map(VerComponent::Num)
        .ok_or_else(|| format!("invalid {what} version: expected numeral or wildcard, got '{c}'"))
}

/// `appendRange ands minVer maxVer specialDescr`: `≥ minVer-descr` and `< maxVer` (with suffixes).
fn append_range(ands: &mut Vec<Obj>, min: Core, max: Core, descr: &str) {
    ands.push(ver_comparator(
        std_ver(sem_ver_core(min), LString::new(descr)),
        3,
        false,
    ));
    ands.push(ver_comparator(of_sem_ver_core(sem_ver_core(max)), 0, true));
}

/// `VerComparator.wild`: `≥ 0.0.0`.
#[lean_obj::lean_export("Lake.VerComparator.wild", module = "Lake.Util.Version")]
pub fn wild() -> Obj {
    ver_comparator(
        of_sem_ver_core(sem_ver_core([zero(), zero(), zero()])),
        3,
        false,
    )
}

/// `parseWild`: `1`, `1.x`, `1.2.*`, `*`, …
fn parse_wild(s: &str, ands: &mut Vec<Obj>, p: usize) -> Result<usize, String> {
    let (cs, p) = ver_components(s, p);
    let major = ver_component("major", cs.first())?;
    let minor = ver_component("minor", cs.get(1))?;
    let patch = ver_component("patch", cs.get(2))?;
    if s[p..].starts_with('-') {
        return Err("invalid wildcard range: wildcard versions do not support suffixes".into());
    }
    if cs.len() > 3 {
        return Err(format!(
            "invalid wildcard range: incorrect number of components: got {}, expected 1-3",
            cs.len()
        ));
    }
    use VerComponent::{Num, Wild};
    match (major, minor, patch) {
        (Num(major), Num(minor), Wild) => {
            let max = [major.clone(), limbs_succ(&minor), zero()];
            append_range(ands, [major, minor, zero()], max, "");
        }
        (Wild, _, Num(_)) | (_, Wild, Num(_)) => {
            return Err(
                "invalid patch version: components after a wildcard must be wildcards".into(),
            );
        }
        (Wild, Num(_), _) => {
            return Err(
                "invalid minor version: components after a wildcard must be wildcards".into(),
            );
        }
        (Num(major), Wild, _) => {
            let max = [limbs_succ(&major), zero(), zero()];
            append_range(ands, [major, zero(), zero()], max, "");
        }
        (Num(_), _, _) => {
            return Err(
                "invalid version range: bare versions are not supported; if you want to \
                pin a specific version, use '=' before the full version; otherwise, use '≥' to \
                support it and future versions"
                    .into(),
            );
        }
        _ => ands.push(wild()),
    }
    Ok(p)
}

/// `parseCaret` (after `^`) and `parseTilde` (after `~`).
fn parse_caret_tilde(s: &str, ands: &mut Vec<Obj>, p: usize, caret: bool) -> Result<usize, String> {
    let (cs, p) = ver_components(s, p);
    let (descr, p) = special_descr_at(s, p)?;
    let kind = if caret { "caret" } else { "tilde" };
    match cs.len() {
        1 => {
            let major = ver_nat("major", cs[0])?;
            let max = [limbs_succ(&major), zero(), zero()];
            append_range(ands, [major, zero(), zero()], max, &descr);
        }
        2 => {
            let major = ver_nat("major", cs[0])?;
            let minor = ver_nat("minor", cs[1])?;
            let max = if !caret || limbs_is_zero(&major) {
                [major.clone(), limbs_succ(&minor), zero()]
            } else {
                [limbs_succ(&major), zero(), zero()]
            };
            append_range(ands, [major, minor, zero()], max, &descr);
        }
        3 => {
            let major = ver_nat("major", cs[0])?;
            let minor = ver_nat("minor", cs[1])?;
            let patch = ver_nat("patch", cs[2])?;
            let max = if !caret {
                [major.clone(), limbs_succ(&minor), zero()]
            } else if limbs_is_zero(&major) {
                if limbs_is_zero(&minor) {
                    if limbs_is_zero(&patch) && descr.is_empty() {
                        return Err("invalid caret range: `^0.0.0` is degenerate; use `=0.0.0` \
                            instead"
                            .into());
                    }
                    [major.clone(), minor.clone(), limbs_succ(&patch)]
                } else {
                    [major.clone(), limbs_succ(&minor), zero()]
                }
            } else {
                [limbs_succ(&major), zero(), zero()]
            };
            append_range(ands, [major, minor, patch], max, &descr);
        }
        n => {
            return Err(format!(
                "invalid {kind} range: incorrect number of components: got {n}, expected 1-3"
            ));
        }
    }
    Ok(p)
}

/// `VerRange.parseM`'s loop: the clauses, or Lake's message.
fn ver_range_clauses(s: &str) -> Result<Vec<Vec<Obj>>, String> {
    let mut ors: Vec<Vec<Obj>> = Vec::new();
    let mut ands: Vec<Obj> = Vec::new();
    let mut needs_range = true;
    let mut p = 0;
    loop {
        let Some(c) = s[p..].chars().next() else {
            if needs_range || ands.is_empty() {
                return Err("expected version range".into());
            }
            ors.push(ands);
            return Ok(ors);
        };
        if c.is_alphanumeric() && c.is_ascii() || c == '*' {
            p = parse_wild(s, &mut ands, p)?;
            needs_range = false;
        } else if c == '^' || c == '~' {
            let q = p + 1;
            if q == s.len() {
                return Err(if c == '^' {
                    "invalid caret range: expected version after `^`".into()
                } else {
                    "invalid tilde range: expected version after `~`".into()
                });
            }
            p = parse_caret_tilde(s, &mut ands, q, c == '^')?;
            needs_range = false;
        } else if matches!(c, ' ' | '\t' | '\r' | '\n') {
            p += 1;
        } else if c == ',' {
            if needs_range {
                return Err("expected version range".into());
            }
            needs_range = true;
            p += 1;
        } else if c == '|' {
            let q = p + 1;
            if s[q..].starts_with('|') {
                if ands.is_empty() {
                    return Err("expected version range".into());
                }
                ors.push(std::mem::take(&mut ands));
                needs_range = true;
                p = q + 1;
            } else {
                return Err("expected '|' after first '|'".into());
            }
        } else {
            let (cmp, q) = ver_comparator_at(s, p)?;
            ands.push(cmp);
            needs_range = false;
            p = q;
        }
    }
}

fn ver_range(text: LString, clauses: Vec<Vec<Obj>>) -> Obj {
    let clauses = LArray::from_vec(clauses.into_iter().map(LArray::from_vec).collect());
    Obj::new_ctor(0, [text.into_obj(), clauses.into_obj()], 0).finish()
}

/// `Lake.VerRange.parse s`.
#[lean_obj::lean_export("Lake.VerRange.parse")]
pub fn ver_range_parse(s: LString) -> Except<LString, Obj> {
    match ver_range_clauses(s.as_str()) {
        Ok(clauses) => Except::ok(ver_range(s, clauses)),
        Err(e) => Except::error(LString::new(&e)),
    }
}

/// `Lake.VerRange.ofClauses clauses`: rendered as `a, b || c`.
#[lean_obj::lean_export("Lake.VerRange.ofClauses")]
pub fn of_clauses(clauses: LArray<LArray<Obj>>) -> Obj {
    let fmt_ands = |ands: &LArray<Obj>| {
        if ands.is_empty() {
            "<empty>".to_string()
        } else {
            ands.iter()
                .map(|c| ver_comparator_to_string(c).as_str().to_string())
                .collect::<Vec<_>>()
                .join(", ")
        }
    };
    let text: Vec<String> = clauses.iter().map(|a| fmt_ands(a)).collect();
    let v = clauses
        .iter()
        .map(|a| a.iter().cloned().collect())
        .collect();
    ver_range(LString::new(&text.join(" || ")), v)
}

/// `Lake.VerRange.test self ver`: some alternative's comparators all hold.
#[lean_obj::lean_export("Lake.VerRange.test", boxed)]
pub fn ver_range_test(r: &Obj, ver: &Obj) -> bool {
    let clauses = LArray::<LArray<Obj>>::cast_ref(r.ctor().expect("a VerRange").field(1));
    clauses
        .iter()
        .any(|ands| ands.iter().all(|c| ver_comparator_test(c, ver)))
}

// ----- Toolchain constants and files, and the range helpers.

/// `Lake.toolchainFileName`.
#[lean_obj::lean_export("Lake.toolchainFileName", module = "Lake.Util.Version")]
pub fn toolchain_file_name() -> FilePath {
    FilePath::mk(LString::new("lean-toolchain"))
}

/// `Lake.ToolchainVer.defaultOrigin`.
#[lean_obj::lean_export("Lake.ToolchainVer.defaultOrigin", module = "Lake.Util.Version")]
pub fn default_origin() -> LString {
    LString::new("leanprover/lean4")
}

/// `Lake.ToolchainVer.prOrigin`.
#[lean_obj::lean_export("Lake.ToolchainVer.prOrigin", module = "Lake.Util.Version")]
pub fn pr_origin() -> LString {
    LString::new("leanprover/lean4-pr-releases")
}

/// `Lake.ToolchainVer.ofFile? file`: `ofString` of the file's trimmed text, or nothing when it
/// does not exist; other errors are raised.
#[lean_obj::lean_export("Lake.ToolchainVer.ofFile?", io, boxed)]
pub fn of_file_q(file: &FilePath) -> Result<LOption<Obj>, IoError> {
    match slean_init::system::init::system::io::read_file(file) {
        Ok(text) => {
            let ws = |c: char| matches!(c, ' ' | '\t' | '\r' | '\n');
            let t = text.as_str().trim_matches(ws);
            Ok(LOption::some(of_string(LString::new(t))))
        }
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => Ok(LOption::none()),
        Err(e) => Err(e),
    }
}

fn fmt_ands_str(ands: &LArray<Obj>) -> String {
    if ands.is_empty() {
        "<empty>".to_string()
    } else {
        ands.iter()
            .map(|c| ver_comparator_to_string(c).as_str().to_string())
            .collect::<Vec<_>>()
            .join(", ")
    }
}

/// `VerRange.ofClauses.fmtAnds ands`: the comparators joined by `, ` (`<empty>` for none).
#[lean_obj::lean_export("_private.Lake.Util.Version.0.Lake.VerRange.ofClauses.fmtAnds", boxed)]
pub fn fmt_ands(ands: &LArray<Obj>) -> LString {
    LString::new(&fmt_ands_str(ands))
}

/// `VerRange.ofClauses.fmtOrs ors`: the alternatives joined by ` || `.
#[lean_obj::lean_export("_private.Lake.Util.Version.0.Lake.VerRange.ofClauses.fmtOrs", boxed)]
pub fn fmt_ors(ors: &LArray<LArray<Obj>>) -> LString {
    let parts: Vec<String> = ors.iter().map(fmt_ands_str).collect();
    LString::new(&parts.join(" || "))
}

/// `VerRange.parseM.appendRange ands minVer maxVer specialDescr`: `≥ minVer-descr` and
/// `< maxVer` (including suffixes).
#[lean_obj::lean_export("_private.Lake.Util.Version.0.Lake.VerRange.parseM.appendRange")]
pub fn append_range_port(ands: LArray<Obj>, min: Obj, max: Obj, descr: LString) -> LArray<Obj> {
    ands.push(ver_comparator(std_ver(min, descr), 3, false))
        .push(ver_comparator(of_sem_ver_core(max), 0, true))
}

// ----- The module's instances, built in Rust (spec 002 FR16): each class instance of a method
// is the closure over the method's exported symbol (the shape compiled code builds).

lean_obj::import! {
    pap fn comparator_op_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_ComparatorOp_toString___boxed" / 1;
    pap fn repr_comparator_op_pap() -> lean_obj::closure::Closure = "l_Lake_instReprComparatorOp_repr___boxed" / 2;
    pap fn sem_ver_core_from_json_pap() -> lean_obj::closure::Closure = "l_Lake_SemVerCore_instFromJson___lam__0" / 1;
    pap fn sem_ver_core_max_pap() -> lean_obj::closure::Closure = "l_Lake_SemVerCore_instMax___lam__0___boxed" / 2;
    pap fn sem_ver_core_min_pap() -> lean_obj::closure::Closure = "l_Lake_SemVerCore_instMin___lam__0___boxed" / 2;
    pap fn sem_ver_core_to_json_pap() -> lean_obj::closure::Closure = "l_Lake_SemVerCore_instToJson___lam__0___boxed" / 1;
    pap fn sem_ver_core_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_SemVerCore_toString___boxed" / 1;
    pap fn sem_ver_core_ord_pap() -> lean_obj::closure::Closure = "l_Lake_instOrdSemVerCore_ord___boxed" / 2;
    pap fn repr_sem_ver_core_pap() -> lean_obj::closure::Closure = "l_Lake_instReprSemVerCore_repr___boxed" / 2;
    pap fn sem_ver_core_parse_pap() -> lean_obj::closure::Closure = "l_Lake_SemVerCore_parse" / 1;
    pap fn std_ver_to_sem_ver_core_pap() -> lean_obj::closure::Closure = "l_Lake_StdVer_instCoeSemVerCore___lam__0___boxed" / 1;
    pap fn std_ver_of_sem_ver_core_pap() -> lean_obj::closure::Closure = "l_Lake_StdVer_ofSemVerCore" / 1;
    pap fn std_ver_from_json_pap() -> lean_obj::closure::Closure = "l_Lake_StdVer_instFromJson___lam__0" / 1;
    pap fn std_ver_max_pap() -> lean_obj::closure::Closure = "l_Lake_StdVer_instMax___lam__0___boxed" / 2;
    pap fn std_ver_min_pap() -> lean_obj::closure::Closure = "l_Lake_StdVer_instMin___lam__0___boxed" / 2;
    pap fn std_ver_compare_pap() -> lean_obj::closure::Closure = "l_Lake_StdVer_compare___boxed" / 2;
    pap fn std_ver_to_json_pap() -> lean_obj::closure::Closure = "l_Lake_StdVer_instToJson___lam__0___boxed" / 1;
    pap fn std_ver_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_StdVer_toString___boxed" / 1;
    pap fn repr_std_ver_pap() -> lean_obj::closure::Closure = "l_Lake_instReprStdVer_repr___boxed" / 2;
    pap fn std_ver_parse_pap() -> lean_obj::closure::Closure = "l_Lake_StdVer_parse" / 1;
    pap fn toolchain_ver_release_pap() -> lean_obj::closure::Closure = "l_Lake_ToolchainVer_release___override" / 1;
    pap fn toolchain_ver_from_json_pap() -> lean_obj::closure::Closure = "l_Lake_ToolchainVer_instFromJson___lam__0" / 1;
    pap fn toolchain_ver_to_json_pap() -> lean_obj::closure::Closure = "l_Lake_ToolchainVer_instToJson___lam__0___boxed" / 1;
    pap fn toolchain_ver_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_ToolchainVer_toString___override___boxed" / 1;
    pap fn repr_toolchain_ver_pap() -> lean_obj::closure::Closure = "l_Lake_instReprToolchainVer_repr___boxed" / 2;
    pap fn toolchain_ver_decode_pap() -> lean_obj::closure::Closure = "l_Lake_instDecodeVersionToolchainVer___lam__0" / 1;
    pap fn ver_comparator_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_VerComparator_toString___boxed" / 1;
    pap fn repr_ver_comparator_pap() -> lean_obj::closure::Closure = "l_Lake_instReprVerComparator_repr___boxed" / 2;
    pap fn ver_range_parse_pap() -> lean_obj::closure::Closure = "l_Lake_VerRange_parse" / 1;
    pap fn ver_range_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_VerRange_instToString___lam__0___boxed" / 1;
    pap fn repr_ver_range_pap() -> lean_obj::closure::Closure = "l_Lake_instReprVerRange_repr___boxed" / 2;
}

/// `Lake.ComparatorOp.instToString`: `⟨ComparatorOp.toString⟩`.
#[lean_obj::lean_export("Lake.ComparatorOp.instToString", module = "Lake.Util.Version")]
pub fn comparator_op_inst_to_string() -> Obj {
    comparator_op_to_string_pap().into_obj()
}

/// `Lake.instReprComparatorOp` (derived).
pub fn inst_repr_comparator_op() -> Obj {
    repr_comparator_op_pap().into_obj()
}

/// `Lake.SemVerCore.instFromJson`: `⟨(do SemVerCore.parse <| ← fromJson? ·)⟩`.
#[lean_obj::lean_export("Lake.SemVerCore.instFromJson", module = "Lake.Util.Version")]
pub fn sem_ver_core_inst_from_json() -> Obj {
    sem_ver_core_from_json_pap().into_obj()
}

/// `Lake.SemVerCore.instMax`: `maxOfLe`.
#[lean_obj::lean_export("Lake.SemVerCore.instMax", module = "Lake.Util.Version")]
pub fn sem_ver_core_inst_max() -> Obj {
    sem_ver_core_max_pap().into_obj()
}

/// `Lake.SemVerCore.instMin`: `minOfLe`.
#[lean_obj::lean_export("Lake.SemVerCore.instMin", module = "Lake.Util.Version")]
pub fn sem_ver_core_inst_min() -> Obj {
    sem_ver_core_min_pap().into_obj()
}

/// `Lake.SemVerCore.instToJson`: `⟨(·.toString)⟩`.
#[lean_obj::lean_export("Lake.SemVerCore.instToJson", module = "Lake.Util.Version")]
pub fn sem_ver_core_inst_to_json() -> Obj {
    sem_ver_core_to_json_pap().into_obj()
}

/// `Lake.SemVerCore.instToString`: `⟨SemVerCore.toString⟩`.
#[lean_obj::lean_export("Lake.SemVerCore.instToString", module = "Lake.Util.Version")]
pub fn sem_ver_core_inst_to_string() -> Obj {
    sem_ver_core_to_string_pap().into_obj()
}

/// `Lake.instOrdSemVerCore`: the derived `⟨ord⟩`.
pub fn inst_ord_sem_ver_core() -> Obj {
    sem_ver_core_ord_pap().into_obj()
}

/// `Lake.instReprSemVerCore` (derived).
pub fn inst_repr_sem_ver_core() -> Obj {
    repr_sem_ver_core_pap().into_obj()
}

/// `Lake.instInhabitedSemVerCore.default` and `Lake.instInhabitedSemVerCore`: `⟨0, 0, 0⟩`.
pub fn inst_inhabited_sem_ver_core() -> Obj {
    let z = || Nat::from_u64(0).into_obj();
    Obj::new_ctor(0, [z(), z(), z()], 0).finish()
}

/// `Lake.StdVer.instCoeSemVerCore`: `⟨StdVer.toSemVerCore⟩`.
#[lean_obj::lean_export("Lake.StdVer.instCoeSemVerCore", module = "Lake.Util.Version")]
pub fn std_ver_inst_coe_sem_ver_core() -> Obj {
    std_ver_to_sem_ver_core_pap().into_obj()
}

/// `Lake.StdVer.instCoeSemVerCore_1`: `⟨StdVer.ofSemVerCore⟩`.
#[lean_obj::lean_export("Lake.StdVer.instCoeSemVerCore_1", module = "Lake.Util.Version")]
pub fn std_ver_inst_coe_sem_ver_core_1() -> Obj {
    std_ver_of_sem_ver_core_pap().into_obj()
}

/// `Lake.StdVer.instFromJson`: `⟨(do StdVer.parse <| ← fromJson? ·)⟩`.
#[lean_obj::lean_export("Lake.StdVer.instFromJson", module = "Lake.Util.Version")]
pub fn std_ver_inst_from_json() -> Obj {
    std_ver_from_json_pap().into_obj()
}

/// `Lake.StdVer.instMax`: `maxOfLe`.
#[lean_obj::lean_export("Lake.StdVer.instMax", module = "Lake.Util.Version")]
pub fn std_ver_inst_max() -> Obj {
    std_ver_max_pap().into_obj()
}

/// `Lake.StdVer.instMin`: `minOfLe`.
#[lean_obj::lean_export("Lake.StdVer.instMin", module = "Lake.Util.Version")]
pub fn std_ver_inst_min() -> Obj {
    std_ver_min_pap().into_obj()
}

/// `Lake.StdVer.instOrd`: `⟨StdVer.compare⟩`.
#[lean_obj::lean_export("Lake.StdVer.instOrd", module = "Lake.Util.Version")]
pub fn std_ver_inst_ord() -> Obj {
    std_ver_compare_pap().into_obj()
}

/// `Lake.StdVer.instToJson`: `⟨(·.toString)⟩`.
#[lean_obj::lean_export("Lake.StdVer.instToJson", module = "Lake.Util.Version")]
pub fn std_ver_inst_to_json() -> Obj {
    std_ver_to_json_pap().into_obj()
}

/// `Lake.StdVer.instToString`: `⟨StdVer.toString⟩`.
#[lean_obj::lean_export("Lake.StdVer.instToString", module = "Lake.Util.Version")]
pub fn std_ver_inst_to_string() -> Obj {
    std_ver_to_string_pap().into_obj()
}

/// `Lake.instReprStdVer` (derived).
pub fn inst_repr_std_ver() -> Obj {
    repr_std_ver_pap().into_obj()
}

/// `Lake.instInhabitedStdVer.default` and `Lake.instInhabitedStdVer`: `⟨⟨0, 0, 0⟩, ""⟩`.
pub fn inst_inhabited_std_ver() -> Obj {
    Obj::new_ctor(
        0,
        [inst_inhabited_sem_ver_core(), LString::new("").into_obj()],
        0,
    )
    .finish()
}

/// `Lake.ToolchainVer.instCoeLeanVer`: `⟨ToolchainVer.release⟩`.
#[lean_obj::lean_export("Lake.ToolchainVer.instCoeLeanVer", module = "Lake.Util.Version")]
pub fn toolchain_ver_inst_coe_lean_ver() -> Obj {
    toolchain_ver_release_pap().into_obj()
}

/// `Lake.ToolchainVer.instFromJson`: `⟨(ToolchainVer.ofString <$> fromJson? ·)⟩`.
#[lean_obj::lean_export("Lake.ToolchainVer.instFromJson", module = "Lake.Util.Version")]
pub fn toolchain_ver_inst_from_json() -> Obj {
    toolchain_ver_from_json_pap().into_obj()
}

/// `Lake.ToolchainVer.instToJson`: `⟨(·.toString)⟩`.
#[lean_obj::lean_export("Lake.ToolchainVer.instToJson", module = "Lake.Util.Version")]
pub fn toolchain_ver_inst_to_json() -> Obj {
    toolchain_ver_to_json_pap().into_obj()
}

/// `Lake.ToolchainVer.instToString`: `⟨ToolchainVer.toString⟩` (the computed field).
#[lean_obj::lean_export("Lake.ToolchainVer.instToString", module = "Lake.Util.Version")]
pub fn toolchain_ver_inst_to_string() -> Obj {
    toolchain_ver_to_string_pap().into_obj()
}

/// `Lake.instReprToolchainVer` (derived).
pub fn inst_repr_toolchain_ver() -> Obj {
    repr_toolchain_ver_pap().into_obj()
}

/// `Lake.instDecodeVersionSemVerCore`: `⟨SemVerCore.parse⟩`.
#[lean_obj::lean_export("Lake.instDecodeVersionSemVerCore", module = "Lake.Util.Version")]
pub fn inst_decode_version_sem_ver_core() -> Obj {
    sem_ver_core_parse_pap().into_obj()
}

/// `Lake.instDecodeVersionStdVer`: `⟨StdVer.parse⟩`.
#[lean_obj::lean_export("Lake.instDecodeVersionStdVer", module = "Lake.Util.Version")]
pub fn inst_decode_version_std_ver() -> Obj {
    std_ver_parse_pap().into_obj()
}

/// `Lake.instDecodeVersionToolchainVer`: `⟨(pure <| ToolchainVer.ofString ·)⟩`.
#[lean_obj::lean_export("Lake.instDecodeVersionToolchainVer", module = "Lake.Util.Version")]
pub fn inst_decode_version_toolchain_ver() -> Obj {
    toolchain_ver_decode_pap().into_obj()
}

/// `Lake.VerComparator.instInhabited`: `⟨.wild⟩`.
#[lean_obj::lean_export("Lake.VerComparator.instInhabited", module = "Lake.Util.Version")]
pub fn ver_comparator_inst_inhabited() -> Obj {
    wild()
}

/// `Lake.VerComparator.instToString`: `⟨VerComparator.toString⟩`.
#[lean_obj::lean_export("Lake.VerComparator.instToString", module = "Lake.Util.Version")]
pub fn ver_comparator_inst_to_string() -> Obj {
    ver_comparator_to_string_pap().into_obj()
}

/// `Lake.instReprVerComparator` (derived).
pub fn inst_repr_ver_comparator() -> Obj {
    repr_ver_comparator_pap().into_obj()
}

/// `Lake.VerRange.instDecodeVersion`: `⟨VerRange.parse⟩`.
#[lean_obj::lean_export("Lake.VerRange.instDecodeVersion", module = "Lake.Util.Version")]
pub fn ver_range_inst_decode_version() -> Obj {
    ver_range_parse_pap().into_obj()
}

/// `Lake.VerRange.instToString`: `⟨VerRange.toString⟩`.
#[lean_obj::lean_export("Lake.VerRange.instToString", module = "Lake.Util.Version")]
pub fn ver_range_inst_to_string() -> Obj {
    ver_range_to_string_pap().into_obj()
}

/// `Lake.instReprVerRange` (derived).
pub fn inst_repr_ver_range() -> Obj {
    repr_ver_range_pap().into_obj()
}

/// `Lake.instInhabitedVerRange.default` and `Lake.instInhabitedVerRange`: `⟨"", #[]⟩`.
pub fn inst_inhabited_ver_range() -> Obj {
    Obj::new_ctor(
        0,
        [LString::new("").into_obj(), LArray::<Obj>::new().into_obj()],
        0,
    )
    .finish()
}

/// `Lake.SemVerCore.instLE`, `instLT` and their `StdVer` and `ToolchainVer` counterparts: a
/// structure of a proof (nothing at run time).
#[lean_obj::lean_export("Lake.ToolchainVer.instLT", module = "Lake.Util.Version")]
#[lean_obj::lean_export("Lake.ToolchainVer.instLE", module = "Lake.Util.Version")]
#[lean_obj::lean_export("Lake.StdVer.instLT", module = "Lake.Util.Version")]
#[lean_obj::lean_export("Lake.StdVer.instLE", module = "Lake.Util.Version")]
#[lean_obj::lean_export("Lake.SemVerCore.instLT", module = "Lake.Util.Version")]
#[lean_obj::lean_export("Lake.SemVerCore.instLE", module = "Lake.Util.Version")]
pub fn inst_le() -> Obj {
    Obj::boxed(0)
}

/// `Lake.ComparatorOp.parseM.trie` (private): the operators by symbol, each with its symbol.
#[lean_obj::lean_export(
    "_private.Lake.Util.Version.0.Lake.ComparatorOp.parseM.trie",
    module = "Lake.Util.Version"
)]
pub fn comparator_op_parse_m_trie() -> Obj {
    // `ComparatorOp`: 0 `lt`, 1 `le`, 2 `gt`, 3 `ge`, 4 `eq`, 5 `ne`
    let ops: [(&str, usize); 9] = [
        ("<", 0),
        ("<=", 1),
        ("≤", 1),
        (">", 2),
        (">=", 3),
        ("≥", 3),
        ("=", 4),
        ("!=", 5),
        ("≠", 5),
    ];
    let mut t = slean_lean::data::data::trie::empty();
    for (sym, op) in ops {
        let sym = LString::new(sym);
        let v = Obj::new_ctor(0, [sym.clone().into_obj(), Obj::boxed(op)], 0).finish();
        t = slean_lean::data::data::trie::insert(t, &sym, v);
    }
    t.into_obj()
}

/// `Lake.isWildVer s` (private): whether a version component is the one character `x`, `X` or
/// `*`.
#[lean_obj::lean_export("_private.Lake.Util.Version.0.Lake.isWildVer", boxed)]
pub fn is_wild_ver(s: &lean_types::init::data::string::defs::Slice) -> bool {
    let c = s.as_obj().ctor().expect("a String.Slice");
    let str = LString::cast_ref(c.field(0)).as_str();
    let start = Nat::cast_ref(c.field(1)).to_u64().unwrap_or(0) as usize;
    let stop = Nat::cast_ref(c.field(2)).to_u64().unwrap_or(0) as usize;
    let mut chars = str.get(start..stop).unwrap_or("").chars();
    match (chars.next(), chars.next()) {
        (Some(c), None) => c == 'x' || c == 'X' || c == '*',
        _ => false,
    }
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `fromJson? j` at `String` (`Json.getStr?`), then `k` on the string.
fn from_json_string(j: Obj, k: impl FnOnce(LString) -> Obj) -> Obj {
    let r = slean_lean::data::data::json::get_str_q(
        lean_types::lean::data::json::basic::Json::from_obj(j),
    );
    let c = r.as_obj().ctor().expect("an Except");
    if c.tag() == 0 {
        r.into_obj()
    } else {
        k(LString::cast_ref(c.field(0)).clone())
    }
}

/// `toJson s` of a string (`Json.str`).
fn json_str(s: LString) -> Obj {
    lean_types::lean::data::json::basic::Json::from_obj(
        Obj::new_ctor(3, [s.into_obj()], 0).finish(),
    )
    .into_obj()
}

/// `Lake.SemVerCore.instMax._lam_0`: `maxOfLe`.
#[lean_obj::lean_export("Lake.SemVerCore.instMax._lam_0", boxed)]
pub fn sem_ver_core_inst_max_lam_0(a: &Obj, b: &Obj) -> Obj {
    if matches!(sem_ver_core_ord(a, b), LeanOrdering::Gt) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `Lake.SemVerCore.instMin._lam_0`: `minOfLe`.
#[lean_obj::lean_export("Lake.SemVerCore.instMin._lam_0", boxed)]
pub fn sem_ver_core_inst_min_lam_0(a: &Obj, b: &Obj) -> Obj {
    if matches!(sem_ver_core_ord(a, b), LeanOrdering::Gt) {
        b.clone()
    } else {
        a.clone()
    }
}

/// `Lake.StdVer.instMax._lam_0`: `maxOfLe`.
#[lean_obj::lean_export("Lake.StdVer.instMax._lam_0", boxed)]
pub fn std_ver_inst_max_lam_0(a: &Obj, b: &Obj) -> Obj {
    if matches!(std_ver_compare(a, b), LeanOrdering::Gt) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `Lake.StdVer.instMin._lam_0`: `minOfLe`.
#[lean_obj::lean_export("Lake.StdVer.instMin._lam_0", boxed)]
pub fn std_ver_inst_min_lam_0(a: &Obj, b: &Obj) -> Obj {
    if matches!(std_ver_compare(a, b), LeanOrdering::Gt) {
        b.clone()
    } else {
        a.clone()
    }
}

/// `Lake.SemVerCore.instFromJson._lam_0`: `do SemVerCore.parse <| ← fromJson? j`.
#[lean_obj::lean_export("Lake.SemVerCore.instFromJson._lam_0")]
pub fn sem_ver_core_inst_from_json_lam_0(j: Obj) -> Obj {
    from_json_string(j, |s| sem_ver_core_parse(s).into_obj())
}

/// `Lake.SemVerCore.instToJson._lam_0`: `toJson v.toString`.
#[lean_obj::lean_export("Lake.SemVerCore.instToJson._lam_0", boxed)]
pub fn sem_ver_core_inst_to_json_lam_0(v: &Obj) -> Obj {
    json_str(sem_ver_core_to_string(v))
}

/// `Lake.StdVer.instFromJson._lam_0`: `do StdVer.parse <| ← fromJson? j`.
#[lean_obj::lean_export("Lake.StdVer.instFromJson._lam_0")]
pub fn std_ver_inst_from_json_lam_0(j: Obj) -> Obj {
    from_json_string(j, |s| std_ver_parse(s).into_obj())
}

/// `Lake.StdVer.instToJson._lam_0`: `toJson v.toString`.
#[lean_obj::lean_export("Lake.StdVer.instToJson._lam_0", boxed)]
pub fn std_ver_inst_to_json_lam_0(v: &Obj) -> Obj {
    json_str(std_ver_to_string(v))
}

/// `Lake.StdVer.instCoeSemVerCore._lam_0`: `StdVer.toSemVerCore` (the parent field).
#[lean_obj::lean_export("Lake.StdVer.instCoeSemVerCore._lam_0", boxed)]
pub fn std_ver_inst_coe_sem_ver_core_lam_0(v: &Obj) -> Obj {
    v.ctor().expect("a StdVer").field(0).clone()
}

/// `Lake.ToolchainVer.instFromJson._lam_0`: `ToolchainVer.ofString <$> fromJson? j`.
#[lean_obj::lean_export("Lake.ToolchainVer.instFromJson._lam_0")]
pub fn toolchain_ver_inst_from_json_lam_0(j: Obj) -> Obj {
    from_json_string(j, |s| Except::<LString, Obj>::ok(of_string(s)).into_obj())
}

/// `Lake.ToolchainVer.instToJson._lam_0`: `toJson v.toString` (the computed field).
#[lean_obj::lean_export("Lake.ToolchainVer.instToJson._lam_0", boxed)]
pub fn toolchain_ver_inst_to_json_lam_0(v: &Obj) -> Obj {
    json_str(toolchain_string(v).clone())
}

/// `Lake.VerRange.instToString._lam_0`: `VerRange.toString` (the stored string).
#[lean_obj::lean_export("Lake.VerRange.instToString._lam_0", boxed)]
pub fn ver_range_inst_to_string_lam_0(r: &Obj) -> Obj {
    r.ctor().expect("a VerRange").field(0).clone()
}

/// `Lake.instDecodeVersionToolchainVer._lam_0`: `pure (ToolchainVer.ofString s)`.
#[lean_obj::lean_export("Lake.instDecodeVersionToolchainVer._lam_0")]
pub fn inst_decode_version_toolchain_ver_lam_0(s: Obj) -> Obj {
    Except::<LString, Obj>::ok(of_string(LString::from_obj(s))).into_obj()
}

/// `Lake.ComparatorOp.parseM.trie._lam_0` (`add sym cmp t := t.insert sym (sym, cmp)`).
#[lean_obj::lean_export(
    "_private.Lake.Util.Version.0.Lake.ComparatorOp.parseM.trie._lam_0",
    boxed
)]
pub fn comparator_op_parse_m_trie_lam_0(sym: Obj, op: u8, t: Obj) -> Obj {
    let s = LString::from_obj(sym);
    let v = Obj::new_ctor(0, [s.clone().into_obj(), Obj::boxed(op as usize)], 0).finish();
    slean_lean::data::data::trie::insert(
        lean_types::lean::data::trie::Trie::<Obj>::from_obj(t),
        &s,
        v,
    )
    .into_obj()
}

/// `Lake.ToolchainVer.toString._override`: the computed `toString` field.
#[lean_obj::lean_export("Lake.ToolchainVer.toString._override", boxed)]
pub fn toolchain_ver_to_string_override(x: &lean_obj::Obj) -> lean_obj::LString {
    use lean_obj::Value as _;
    lean_obj::LString::cast_ref(x.ctor().expect("a ToolchainVer").field(0)).clone()
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "version/derived.rs"]
pub mod derived;
