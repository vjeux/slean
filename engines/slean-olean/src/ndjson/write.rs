//! Records written as lean4export writes them: `Json.compress` of the record's object, its
//! keys in Lean's `String` order (Lean's `Json` objects are maps ordered by key), with
//! `Json.renderString`'s escapes and `JsonNumber.toString`'s numbers. A line is appended to a
//! byte buffer without its newline; the caller prints it (lean4export's `IO.println`).
//!
//! Every function here writes exactly the bytes Lean v4.36.0's `LeanExport.Basic` prints for
//! the same values; [`crate::ndjson::parse`] and [`crate::ndjson::fast`] read them back.

#![forbid(unsafe_code)]

use crate::ndjson::{BinderInfo, DefinitionSafety, QuotKind, ReducibilityHints};

/// A natural number as written: a `u64`, or the decimal digits of a bigger one.
#[derive(Clone, Copy, Debug)]
pub enum Num<'a> {
    /// A number below `2^64`.
    Small(u64),
    /// The decimal digits of any number (no sign, no leading zero unless it is `0`).
    Digits(&'a str),
}

/// `n` in decimal (`Nat.repr`, which `JsonNumber.toString` prints for a natural number).
#[inline]
pub fn u64(out: &mut Vec<u8>, n: u64) {
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    let mut n = n;
    loop {
        i -= 1;
        buf[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    out.extend_from_slice(&buf[i..]);
}

/// A [`Num`] in decimal.
#[inline]
pub fn num(out: &mut Vec<u8>, n: Num<'_>) {
    match n {
        Num::Small(v) => u64(out, v),
        Num::Digits(d) => out.extend_from_slice(d.as_bytes()),
    }
}

/// Whether byte `b` of a UTF-8 string is written as itself: `Json.escape` escapes `"`, `\`
/// and the characters below `0x20`, and writes every other character as it is.
#[inline(always)]
fn plain(b: u8) -> bool {
    b >= 0x20 && b != b'"' && b != b'\\'
}

/// `s` as a JSON string (`Json.renderString`): `"` and `\` escaped with a backslash, `\n`
/// and `\r` as such, the other characters below `0x20` as `\u00xx` (lower-case hex), and
/// every other character, non-ASCII ones included, as it is.
pub fn str(out: &mut Vec<u8>, s: &str) {
    out.push(b'"');
    let b = s.as_bytes();
    let mut start = 0;
    for (i, &c) in b.iter().enumerate() {
        if plain(c) {
            continue;
        }
        out.extend_from_slice(&b[start..i]);
        match c {
            b'"' => out.extend_from_slice(b"\\\""),
            b'\\' => out.extend_from_slice(b"\\\\"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\r' => out.extend_from_slice(b"\\r"),
            _ => {
                const HEX: &[u8; 16] = b"0123456789abcdef";
                out.extend_from_slice(b"\\u00");
                out.push(HEX[(c >> 4) as usize]);
                out.push(HEX[(c & 15) as usize]);
            }
        }
        start = i + 1;
    }
    out.extend_from_slice(&b[start..]);
    out.push(b'"');
}

/// `b` as JSON.
#[inline]
pub fn bool(out: &mut Vec<u8>, b: bool) {
    out.extend_from_slice(if b { b"true" } else { b"false" });
}

/// `[x, …]` of numbers (a `List Nat`'s `toJson`).
pub fn u64_array(out: &mut Vec<u8>, xs: &[u64]) {
    out.push(b'[');
    for (i, &x) in xs.iter().enumerate() {
        if i > 0 {
            out.push(b',');
        }
        u64(out, x);
    }
    out.push(b']');
}

/// `BinderInfo.toJson`.
pub fn binder_info(out: &mut Vec<u8>, bi: BinderInfo) {
    out.extend_from_slice(match bi {
        BinderInfo::Default => b"\"default\"" as &[u8],
        BinderInfo::Implicit => b"\"implicit\"",
        BinderInfo::StrictImplicit => b"\"strictImplicit\"",
        BinderInfo::InstImplicit => b"\"instImplicit\"",
    });
}

/// `ReducibilityHints.toJson`.
pub fn hints(out: &mut Vec<u8>, h: ReducibilityHints) {
    match h {
        ReducibilityHints::Opaque => out.extend_from_slice(b"\"opaque\""),
        ReducibilityHints::Abbrev => out.extend_from_slice(b"\"abbrev\""),
        ReducibilityHints::Regular(n) => {
            out.extend_from_slice(b"{\"regular\":");
            u64(out, u64::from(n));
            out.push(b'}');
        }
    }
}

/// `DefinitionSafety.toJson`.
pub fn safety(out: &mut Vec<u8>, s: DefinitionSafety) {
    out.extend_from_slice(match s {
        DefinitionSafety::Unsafe => b"\"unsafe\"" as &[u8],
        DefinitionSafety::Safe => b"\"safe\"",
        DefinitionSafety::Partial => b"\"partial\"",
    });
}

/// `QuotKind.toJson`.
pub fn quot_kind(out: &mut Vec<u8>, k: QuotKind) {
    out.extend_from_slice(match k {
        QuotKind::Type => b"\"type\"" as &[u8],
        QuotKind::Ctor => b"\"ctor\"",
        QuotKind::Lift => b"\"lift\"",
        QuotKind::Ind => b"\"ind\"",
    });
}

// ----- Names, levels and expressions: `{…}` with the record's id key in its place -----

/// `{"in":id,"str":{"pre":pre,"str":s}}`.
pub fn name_str(out: &mut Vec<u8>, id: u64, pre: u64, s: &str) {
    out.extend_from_slice(b"{\"in\":");
    u64(out, id);
    out.extend_from_slice(b",\"str\":{\"pre\":");
    u64(out, pre);
    out.extend_from_slice(b",\"str\":");
    str(out, s);
    out.extend_from_slice(b"}}");
}

/// `{"in":id,"num":{"i":i,"pre":pre}}`.
pub fn name_num(out: &mut Vec<u8>, id: u64, pre: u64, i: Num<'_>) {
    out.extend_from_slice(b"{\"in\":");
    u64(out, id);
    out.extend_from_slice(b",\"num\":{\"i\":");
    num(out, i);
    out.extend_from_slice(b",\"pre\":");
    u64(out, pre);
    out.extend_from_slice(b"}}");
}

/// `{"il":id,"succ":l}`.
pub fn level_succ(out: &mut Vec<u8>, id: u64, l: u64) {
    out.extend_from_slice(b"{\"il\":");
    u64(out, id);
    out.extend_from_slice(b",\"succ\":");
    u64(out, l);
    out.push(b'}');
}

/// `{"il":id,"max":[a,b]}`, or `"imax"` when `imax`.
pub fn level_max(out: &mut Vec<u8>, id: u64, imax: bool, a: u64, b: u64) {
    out.extend_from_slice(b"{\"il\":");
    u64(out, id);
    out.extend_from_slice(if imax {
        b",\"imax\":[" as &[u8]
    } else {
        b",\"max\":["
    });
    u64(out, a);
    out.push(b',');
    u64(out, b);
    out.extend_from_slice(b"]}");
}

/// `{"il":id,"param":n}`.
pub fn level_param(out: &mut Vec<u8>, id: u64, n: u64) {
    out.extend_from_slice(b"{\"il\":");
    u64(out, id);
    out.extend_from_slice(b",\"param\":");
    u64(out, n);
    out.push(b'}');
}

/// `{"bvar":i,"ie":id}`.
pub fn expr_bvar(out: &mut Vec<u8>, id: u64, i: Num<'_>) {
    out.extend_from_slice(b"{\"bvar\":");
    num(out, i);
    out.extend_from_slice(b",\"ie\":");
    u64(out, id);
    out.push(b'}');
}

/// `{"ie":id,"sort":l}`.
pub fn expr_sort(out: &mut Vec<u8>, id: u64, l: u64) {
    out.extend_from_slice(b"{\"ie\":");
    u64(out, id);
    out.extend_from_slice(b",\"sort\":");
    u64(out, l);
    out.push(b'}');
}

/// `{"const":{"name":n,"us":[…]},"ie":id}`.
pub fn expr_const(out: &mut Vec<u8>, id: u64, n: u64, us: &[u64]) {
    out.extend_from_slice(b"{\"const\":{\"name\":");
    u64(out, n);
    out.extend_from_slice(b",\"us\":");
    u64_array(out, us);
    out.extend_from_slice(b"},\"ie\":");
    u64(out, id);
    out.push(b'}');
}

/// `{"app":{"arg":a,"fn":f},"ie":id}`.
pub fn expr_app(out: &mut Vec<u8>, id: u64, f: u64, a: u64) {
    out.extend_from_slice(b"{\"app\":{\"arg\":");
    u64(out, a);
    out.extend_from_slice(b",\"fn\":");
    u64(out, f);
    out.extend_from_slice(b"},\"ie\":");
    u64(out, id);
    out.push(b'}');
}

/// The binder object `{"binderInfo":…,"body":b,"name":n,"type":t}`.
fn binder(out: &mut Vec<u8>, n: u64, t: u64, b: u64, bi: BinderInfo) {
    out.extend_from_slice(b"{\"binderInfo\":");
    binder_info(out, bi);
    out.extend_from_slice(b",\"body\":");
    u64(out, b);
    out.extend_from_slice(b",\"name\":");
    u64(out, n);
    out.extend_from_slice(b",\"type\":");
    u64(out, t);
    out.push(b'}');
}

/// `{"ie":id,"lam":{…}}`.
pub fn expr_lam(out: &mut Vec<u8>, id: u64, n: u64, t: u64, b: u64, bi: BinderInfo) {
    out.extend_from_slice(b"{\"ie\":");
    u64(out, id);
    out.extend_from_slice(b",\"lam\":");
    binder(out, n, t, b, bi);
    out.push(b'}');
}

/// `{"forallE":{…},"ie":id}`.
pub fn expr_pi(out: &mut Vec<u8>, id: u64, n: u64, t: u64, b: u64, bi: BinderInfo) {
    out.extend_from_slice(b"{\"forallE\":");
    binder(out, n, t, b, bi);
    out.extend_from_slice(b",\"ie\":");
    u64(out, id);
    out.push(b'}');
}

/// `{"ie":id,"letE":{"body":b,"name":n,"nondep":nd,"type":t,"value":v}}`.
pub fn expr_let(out: &mut Vec<u8>, id: u64, n: u64, t: u64, v: u64, b: u64, nondep: bool) {
    out.extend_from_slice(b"{\"ie\":");
    u64(out, id);
    out.extend_from_slice(b",\"letE\":{\"body\":");
    u64(out, b);
    out.extend_from_slice(b",\"name\":");
    u64(out, n);
    out.extend_from_slice(b",\"nondep\":");
    bool(out, nondep);
    out.extend_from_slice(b",\"type\":");
    u64(out, t);
    out.extend_from_slice(b",\"value\":");
    u64(out, v);
    out.extend_from_slice(b"}}");
}

/// `{"ie":id,"proj":{"idx":i,"struct":e,"typeName":s}}`.
pub fn expr_proj(out: &mut Vec<u8>, id: u64, s: u64, i: Num<'_>, e: u64) {
    out.extend_from_slice(b"{\"ie\":");
    u64(out, id);
    out.extend_from_slice(b",\"proj\":{\"idx\":");
    num(out, i);
    out.extend_from_slice(b",\"struct\":");
    u64(out, e);
    out.extend_from_slice(b",\"typeName\":");
    u64(out, s);
    out.extend_from_slice(b"}}");
}

/// `{"ie":id,"natVal":"digits"}` (lean4export writes the number as a string).
pub fn expr_nat(out: &mut Vec<u8>, id: u64, v: Num<'_>) {
    out.extend_from_slice(b"{\"ie\":");
    u64(out, id);
    out.extend_from_slice(b",\"natVal\":\"");
    num(out, v);
    out.extend_from_slice(b"\"}");
}

/// `{"ie":id,"strVal":s}`.
pub fn expr_str(out: &mut Vec<u8>, id: u64, s: &str) {
    out.extend_from_slice(b"{\"ie\":");
    u64(out, id);
    out.extend_from_slice(b",\"strVal\":");
    str(out, s);
    out.push(b'}');
}

/// `{"ie":id,"byteArrayVal":"<lowercase hex>"}`.
pub fn expr_byte_array(out: &mut Vec<u8>, id: u64, bytes: &[u8]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.extend_from_slice(b"{\"ie\":");
    u64(out, id);
    out.extend_from_slice(b",\"byteArrayVal\":\"");
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize]);
        out.push(HEX[(b & 0xf) as usize]);
    }
    out.extend_from_slice(b"\"}");
}

/// `{"ie":id,"mdata":{"data":data,"expr":e}}`, `data` the compressed JSON of the
/// metadata (`KVMap.toJson`), written as given.
pub fn expr_mdata(out: &mut Vec<u8>, id: u64, data: &[u8], e: u64) {
    out.extend_from_slice(b"{\"ie\":");
    u64(out, id);
    out.extend_from_slice(b",\"mdata\":{\"data\":");
    out.extend_from_slice(data);
    out.extend_from_slice(b",\"expr\":");
    u64(out, e);
    out.extend_from_slice(b"}}");
}

// ----- Declarations -----

/// A constant's common fields (`ConstantVal`).
#[derive(Clone, Copy, Debug)]
pub struct Cval<'a> {
    /// The name's id.
    pub name: u64,
    /// The universe parameters' name ids.
    pub level_params: &'a [u64],
    /// The type's id.
    pub ty: u64,
}

/// `,"levelParams":[…],"name":n`: the two fields that sort between `isUnsafe`/`kind` and
/// `type`.
fn level_params_name(out: &mut Vec<u8>, c: &Cval<'_>) {
    out.extend_from_slice(b",\"levelParams\":");
    u64_array(out, c.level_params);
    out.extend_from_slice(b",\"name\":");
    u64(out, c.name);
}

/// `{"axiom":{"isUnsafe":u,"levelParams":[…],"name":n,"type":t}}`.
pub fn axiom(out: &mut Vec<u8>, c: &Cval<'_>, is_unsafe: bool) {
    out.extend_from_slice(b"{\"axiom\":{\"isUnsafe\":");
    bool(out, is_unsafe);
    level_params_name(out, c);
    out.extend_from_slice(b",\"type\":");
    u64(out, c.ty);
    out.extend_from_slice(b"}}");
}

/// `{"def":{"all":[…],"hints":h,"levelParams":[…],"name":n,"safety":s,"type":t,"value":v}}`.
pub fn def(
    out: &mut Vec<u8>,
    c: &Cval<'_>,
    value: u64,
    hints_: ReducibilityHints,
    safety_: DefinitionSafety,
    all: &[u64],
) {
    out.extend_from_slice(b"{\"def\":{\"all\":");
    u64_array(out, all);
    out.extend_from_slice(b",\"hints\":");
    hints(out, hints_);
    level_params_name(out, c);
    out.extend_from_slice(b",\"safety\":");
    safety(out, safety_);
    out.extend_from_slice(b",\"type\":");
    u64(out, c.ty);
    out.extend_from_slice(b",\"value\":");
    u64(out, value);
    out.extend_from_slice(b"}}");
}

/// `{"opaque":{"all":[…],"isUnsafe":u,"levelParams":[…],"name":n,"type":t,"value":v}}`.
pub fn opaque(out: &mut Vec<u8>, c: &Cval<'_>, value: u64, all: &[u64], is_unsafe: bool) {
    out.extend_from_slice(b"{\"opaque\":{\"all\":");
    u64_array(out, all);
    out.extend_from_slice(b",\"isUnsafe\":");
    bool(out, is_unsafe);
    level_params_name(out, c);
    out.extend_from_slice(b",\"type\":");
    u64(out, c.ty);
    out.extend_from_slice(b",\"value\":");
    u64(out, value);
    out.extend_from_slice(b"}}");
}

/// `{"thm":{"all":[…],"levelParams":[…],"name":n,"type":t,"value":v}}`.
pub fn thm(out: &mut Vec<u8>, c: &Cval<'_>, value: u64, all: &[u64]) {
    out.extend_from_slice(b"{\"thm\":{\"all\":");
    u64_array(out, all);
    level_params_name(out, c);
    out.extend_from_slice(b",\"type\":");
    u64(out, c.ty);
    out.extend_from_slice(b",\"value\":");
    u64(out, value);
    out.extend_from_slice(b"}}");
}

/// `{"quot":{"kind":k,"levelParams":[…],"name":n,"type":t}}`.
pub fn quot(out: &mut Vec<u8>, c: &Cval<'_>, kind: QuotKind) {
    out.extend_from_slice(b"{\"quot\":{\"kind\":");
    quot_kind(out, kind);
    level_params_name(out, c);
    out.extend_from_slice(b",\"type\":");
    u64(out, c.ty);
    out.extend_from_slice(b"}}");
}

/// An inductive type of an `inductive` record.
#[derive(Clone, Copy, Debug)]
pub struct Inductive<'a> {
    /// Its constant fields.
    pub cval: Cval<'a>,
    /// `numParams`.
    pub num_params: Num<'a>,
    /// `numIndices`.
    pub num_indices: Num<'a>,
    /// `all`.
    pub all: &'a [u64],
    /// `ctors`.
    pub ctors: &'a [u64],
    /// `numNested`.
    pub num_nested: Num<'a>,
    /// `isRec`.
    pub is_rec: bool,
    /// `isUnsafe`.
    pub is_unsafe: bool,
    /// `isImpredicative`.
    pub is_impredicative: bool,
    /// `isK`.
    pub is_k: bool,
    /// `hasProjections`.
    pub has_projections: bool,
    /// `hasEta`.
    pub has_eta: bool,
    /// `hasLargeElim`.
    pub has_large_elim: bool,
}

/// A constructor of an `inductive` record.
#[derive(Clone, Copy, Debug)]
pub struct Ctor<'a> {
    /// Its constant fields.
    pub cval: Cval<'a>,
    /// `induct`: the inductive type's name id.
    pub induct: u64,
    /// `cidx`.
    pub cidx: Num<'a>,
    /// `numParams`.
    pub num_params: Num<'a>,
    /// `numFields`.
    pub num_fields: Num<'a>,
    /// `isUnsafe`.
    pub is_unsafe: bool,
}

/// A recursor rule.
#[derive(Clone, Copy, Debug)]
pub struct Rule<'a> {
    /// `ctor`: the constructor's name id.
    pub ctor: u64,
    /// `nfields`.
    pub nfields: Num<'a>,
    /// `rhs`.
    pub rhs: u64,
}

/// A recursor of an `inductive` record.
#[derive(Clone, Copy, Debug)]
pub struct Recursor<'a> {
    /// Its constant fields.
    pub cval: Cval<'a>,
    /// `all`.
    pub all: &'a [u64],
    /// `numParams`.
    pub num_params: Num<'a>,
    /// `numIndices`.
    pub num_indices: Num<'a>,
    /// `numMotives`.
    pub num_motives: Num<'a>,
    /// `numMinors`.
    pub num_minors: Num<'a>,
    /// `rules`.
    pub rules: &'a [Rule<'a>],
    /// `k`.
    pub k: bool,
    /// `isUnsafe`.
    pub is_unsafe: bool,
}

/// `{"all":[…],"ctors":[…],"hasEta":b,"hasLargeElim":b,"hasProjections":b,"isImpredicative":b,
/// "isK":b,"isRec":b,"isUnsafe":b,"levelParams":[…],"name":n,"numIndices":i,"numNested":i,
/// "numParams":i,"type":t}`.
fn inductive_type(out: &mut Vec<u8>, t: &Inductive<'_>) {
    out.extend_from_slice(b"{\"all\":");
    u64_array(out, t.all);
    out.extend_from_slice(b",\"ctors\":");
    u64_array(out, t.ctors);
    out.extend_from_slice(b",\"hasEta\":");
    bool(out, t.has_eta);
    out.extend_from_slice(b",\"hasLargeElim\":");
    bool(out, t.has_large_elim);
    out.extend_from_slice(b",\"hasProjections\":");
    bool(out, t.has_projections);
    out.extend_from_slice(b",\"isImpredicative\":");
    bool(out, t.is_impredicative);
    out.extend_from_slice(b",\"isK\":");
    bool(out, t.is_k);
    out.extend_from_slice(b",\"isRec\":");
    bool(out, t.is_rec);
    out.extend_from_slice(b",\"isUnsafe\":");
    bool(out, t.is_unsafe);
    level_params_name(out, &t.cval);
    out.extend_from_slice(b",\"numIndices\":");
    num(out, t.num_indices);
    out.extend_from_slice(b",\"numNested\":");
    num(out, t.num_nested);
    out.extend_from_slice(b",\"numParams\":");
    num(out, t.num_params);
    out.extend_from_slice(b",\"type\":");
    u64(out, t.cval.ty);
    out.push(b'}');
}

/// `{"cidx":i,"induct":n,"isUnsafe":b,"levelParams":[…],"name":n,"numFields":i,"numParams":i,
/// "type":t}`.
fn ctor(out: &mut Vec<u8>, c: &Ctor<'_>) {
    out.extend_from_slice(b"{\"cidx\":");
    num(out, c.cidx);
    out.extend_from_slice(b",\"induct\":");
    u64(out, c.induct);
    out.extend_from_slice(b",\"isUnsafe\":");
    bool(out, c.is_unsafe);
    level_params_name(out, &c.cval);
    out.extend_from_slice(b",\"numFields\":");
    num(out, c.num_fields);
    out.extend_from_slice(b",\"numParams\":");
    num(out, c.num_params);
    out.extend_from_slice(b",\"type\":");
    u64(out, c.cval.ty);
    out.push(b'}');
}

/// `{"all":[…],"isUnsafe":b,"k":b,"levelParams":[…],"name":n,"numIndices":i,"numMinors":i,
/// "numMotives":i,"numParams":i,"rules":[…],"type":t}`.
fn recursor(out: &mut Vec<u8>, r: &Recursor<'_>) {
    out.extend_from_slice(b"{\"all\":");
    u64_array(out, r.all);
    out.extend_from_slice(b",\"isUnsafe\":");
    bool(out, r.is_unsafe);
    out.extend_from_slice(b",\"k\":");
    bool(out, r.k);
    level_params_name(out, &r.cval);
    out.extend_from_slice(b",\"numIndices\":");
    num(out, r.num_indices);
    out.extend_from_slice(b",\"numMinors\":");
    num(out, r.num_minors);
    out.extend_from_slice(b",\"numMotives\":");
    num(out, r.num_motives);
    out.extend_from_slice(b",\"numParams\":");
    num(out, r.num_params);
    out.extend_from_slice(b",\"rules\":[");
    for (i, rule) in r.rules.iter().enumerate() {
        if i > 0 {
            out.push(b',');
        }
        out.extend_from_slice(b"{\"ctor\":");
        u64(out, rule.ctor);
        out.extend_from_slice(b",\"nfields\":");
        num(out, rule.nfields);
        out.extend_from_slice(b",\"rhs\":");
        u64(out, rule.rhs);
        out.push(b'}');
    }
    out.extend_from_slice(b"],\"type\":");
    u64(out, r.cval.ty);
    out.push(b'}');
}

/// `{"inductive":{"ctors":[…],"recs":[…],"types":[…]}}`.
pub fn inductive(
    out: &mut Vec<u8>,
    types: &[Inductive<'_>],
    ctors: &[Ctor<'_>],
    recs: &[Recursor<'_>],
) {
    out.extend_from_slice(b"{\"inductive\":{\"ctors\":[");
    for (i, c) in ctors.iter().enumerate() {
        if i > 0 {
            out.push(b',');
        }
        ctor(out, c);
    }
    out.extend_from_slice(b"],\"recs\":[");
    for (i, r) in recs.iter().enumerate() {
        if i > 0 {
            out.push(b',');
        }
        recursor(out, r);
    }
    out.extend_from_slice(b"],\"types\":[");
    for (i, t) in types.iter().enumerate() {
        if i > 0 {
            out.push(b',');
        }
        inductive_type(out, t);
    }
    out.extend_from_slice(b"]}}");
}

/// The metadata record lean4export writes first: `{"meta":{"exporter":{"name":"lean4export",
/// "version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"githash":g,"version":v}}}`.
pub fn meta(out: &mut Vec<u8>, lean_version: &str, lean_githash: &str) {
    out.extend_from_slice(
        b"{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.2.0\"},\"format\":{\"version\":\"3.2.0\"},\"lean\":{\"githash\":",
    );
    str(out, lean_githash);
    out.extend_from_slice(b",\"version\":");
    str(out, lean_version);
    out.extend_from_slice(b"}}}");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ndjson::{Arenas, ERec, LRec, Rec};

    fn line(f: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> {
        let mut v = Vec::new();
        f(&mut v);
        v
    }

    /// spec 014 FR11: `LeanExport.parseStream` reads through this codec too, so what Lean's reader
    /// takes the codec takes as Lean's reader does: an `opaque` record without `isUnsafe` is safe.
    #[test]
    fn an_opaque_without_is_unsafe_is_safe() {
        let mut a = Arenas::default();
        let l = br#"{"opaque":{"all":[1],"levelParams":[],"name":1,"type":2,"value":3}}"#;
        match crate::ndjson::parse::parse_line(l, &mut a).expect("an opaque record") {
            Rec::Decl(d) => match *d {
                crate::ndjson::parse::DRec::Opaque {
                    is_unsafe, value, ..
                } => {
                    assert!(!is_unsafe);
                    assert_eq!(value, 3);
                }
                other => panic!("{other:?}"),
            },
            other => panic!("{other:?}"),
        }
    }

    /// spec 014 FR11: a definitional height past 2^32 is taken modulo 2^32, as Lean's reader takes
    /// it (`.regular level.toUInt32`), whatever its number of digits.
    #[test]
    fn a_height_past_2_32_wraps() {
        for (digits, want) in [
            ("4294967297", 1u32),
            ("12", 12),
            ("18446744073709551617", 1),
        ] {
            let l = format!(
                r#"{{"def":{{"all":[1],"hints":{{"regular":{digits}}},"levelParams":[],"name":1,"safety":"safe","type":2,"value":3}}}}"#
            );
            let mut a = Arenas::default();
            match crate::ndjson::parse::parse_line(l.as_bytes(), &mut a).expect("a definition") {
                Rec::Decl(d) => match *d {
                    crate::ndjson::parse::DRec::Def { hints, .. } => {
                        assert_eq!(
                            hints,
                            crate::ndjson::ReducibilityHints::Regular(want),
                            "{digits}"
                        )
                    }
                    other => panic!("{other:?}"),
                },
                other => panic!("{other:?}"),
            }
        }
    }

    /// spec 014 FR11: what the writer writes, both decoders read back, as the same record.
    #[test]
    fn records_read_back() {
        let lines = [
            line(|o| name_str(o, 3, 1, "a\"b\\c\nd\re\u{1}é")),
            line(|o| name_num(o, 4, 3, Num::Small(7))),
            line(|o| level_succ(o, 1, 0)),
            line(|o| level_max(o, 2, false, 1, 0)),
            line(|o| level_max(o, 3, true, 2, 1)),
            line(|o| level_param(o, 4, 3)),
            line(|o| expr_bvar(o, 0, Num::Small(2))),
            line(|o| expr_sort(o, 1, 4)),
            line(|o| expr_const(o, 2, 3, &[1, 4])),
            line(|o| expr_app(o, 3, 2, 0)),
            line(|o| expr_lam(o, 4, 3, 1, 0, BinderInfo::InstImplicit)),
            line(|o| expr_pi(o, 5, 3, 1, 4, BinderInfo::Default)),
            line(|o| expr_let(o, 6, 3, 1, 0, 5, true)),
            line(|o| expr_proj(o, 7, 3, Num::Small(1), 6)),
            line(|o| expr_nat(o, 8, Num::Digits("123456789012345678901234567890"))),
            line(|o| expr_str(o, 9, "x\u{7f}y")),
        ];
        for l in &lines {
            let mut a = Arenas::default();
            let general = crate::ndjson::parse::parse_line(l, &mut a)
                .unwrap_or_else(|e| panic!("{}: {e:?}", String::from_utf8_lossy(l)));
            let mut b = Arenas::default();
            if let Some(fast) = crate::ndjson::fast::fast_line(l, &mut b) {
                assert_eq!(format!("{:?}", Rec::from(fast)), format!("{general:?}"));
            }
        }
        let mut a = Arenas::default();
        match crate::ndjson::parse::parse_line(&lines[0], &mut a).expect("name") {
            Rec::Name {
                id: 3,
                pre: 1,
                comp: crate::ndjson::Comp::Str(s),
            } => assert_eq!(a.str(s), "a\"b\\c\nd\re\u{1}é"),
            r => panic!("{r:?}"),
        }
        match crate::ndjson::parse::parse_line(&lines[4], &mut a).expect("imax") {
            Rec::Level {
                id: 3,
                l: LRec::IMax(2, 1),
            } => {}
            r => panic!("{r:?}"),
        }
        match crate::ndjson::parse::parse_line(&lines[10], &mut a).expect("lam") {
            Rec::Expr {
                id: 4,
                e: ERec::Lam(3, 1, 0, BinderInfo::InstImplicit),
            } => {}
            r => panic!("{r:?}"),
        }
    }

    /// spec 014 FR11: `Json.renderString`'s escapes, byte for byte.
    #[test]
    fn strings_as_lean_escapes_them() {
        assert_eq!(
            line(|o| str(o, "\"\\\n\r\t\u{0}\u{1f} \u{7f}é😀/")),
            "\"\\\"\\\\\\n\\r\\u0009\\u0000\\u001f \u{7f}é😀/\"".as_bytes()
        );
    }

    #[test]
    fn numbers() {
        for n in [0u64, 1, 9, 10, 99, 100, 12345, u64::MAX] {
            assert_eq!(line(|o| u64(o, n)), n.to_string().as_bytes());
        }
    }
}
