//! Port of Lake's `Lake.Load.Toml` (`src/lake/Lake/Load/Toml.lean`), its value decoders so far:
//! `Glob.ofString?` (a module name, `.+` or `.*`) and the decoders of globs, build types,
//! backends, versions, build keys, dependency version constraints and cache service kinds. The
//! decoders of whole configurations and the loaders stay the original's for now. Lake code is not
//! under a heartbeat budget.
//!
//! Layouts: `EDecodeM α` is `EStateM Unit (Array DecodeError) α`, compiled a function of the error
//! array returning `EStateM.Result`: 0 `ok a es`, 1 `error () es`; a `DecodeError` is `{ref, msg}`;
//! `Glob`: 0 `one`, 1 `submodules`, 2 `andSubmodules` (each over a `Name`); an `Except`: 0
//! `error`, 1 `ok`.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;

lean_obj::import! {
    /// `Lean.isIdFirst`
    fn is_id_first(c: u32) -> u8 = "l_Lean_isIdFirst";
    /// `Lean.isIdRest`
    fn is_id_rest(c: u32) -> u8 = "l_Lean_isIdRest";
    /// `Lean.Syntax.decodeNatLitVal?`
    fn decode_nat_lit_val(s: LString) -> Obj = "l_Lean_Syntax_decodeNatLitVal_x3f";
    /// `Lean.Name.mkStr` (`@[export lean_name_mk_string]`)
    fn name_mk_str(p: Obj, s: LString) -> Obj = "lean_name_mk_string";
    /// `Lean.Name.mkNum` (`@[export lean_name_mk_numeral]`)
    fn name_mk_num(p: Obj, n: Obj) -> Obj = "lean_name_mk_numeral";
    /// `Lake.Toml.Value.decodeString` (EDecodeM)
    fn decode_string(v: Obj, es: Obj) -> Obj = "l_Lake_Toml_Value_decodeString";
    /// `Lake.Toml.Value.ref`
    fn value_ref(v: &Obj) -> Obj = "l_Lake_Toml_Value_ref";
    /// `Lake.BuildType.ofString?`
    fn build_type_of_string(s: LString) -> Obj = "l_Lake_BuildType_ofString_x3f";
    /// `Lake.Backend.ofString?`
    fn backend_of_string(s: &LString) -> Obj = "l_Lake_Backend_ofString_x3f";
    /// `Lake.CacheServiceKind.ofString?`
    fn cache_service_kind_of_string(s: &LString) -> Obj = "l_Lake_CacheServiceKind_ofString_x3f";
    /// `Lake.StdVer.parse`
    fn std_ver_parse(s: LString) -> Obj = "l_Lake_StdVer_parse";
    /// `Lake.PartialBuildKey.parse`
    fn partial_build_key_parse(s: LString) -> Obj = "l_Lake_PartialBuildKey_parse";
    /// `Lake.InputVer.parse`
    fn input_ver_parse(s: LString) -> Obj = "l_Lake_InputVer_parse";
}

/// `EStateM.Result.ok a es`.
fn ok(a: Obj, es: Obj) -> Obj {
    Obj::new_ctor(0, [a, es], 0).finish()
}

/// `throwDecodeErrorAt ref msg` on `es`.
fn throw_at(r: Obj, msg: &str, es: Obj) -> Obj {
    let err = Obj::new_ctor(0, [r, LString::new(msg).into_obj()], 0).finish();
    let es = LArray::<Obj>::from_obj(es).push(err);
    Obj::new_ctor(1, [Obj::boxed(0), es.into_obj()], 0).finish()
}

/// An `EDecodeM` result: the value and errors, or the result to return as is.
fn bind(r: Obj) -> Result<(Obj, Obj), Obj> {
    let c = r.ctor().expect("an EStateM.Result");
    if c.tag() == 0 {
        Ok((c.field(0).clone(), c.field(1).clone()))
    } else {
        Err(r)
    }
}

/// The characters of `s` from byte `i`, with their byte offsets.
fn front(s: &str, i: usize) -> Option<char> {
    s.get(i..).and_then(|t| t.chars().next())
}

/// `takeNamePart ss pre` on `s` from byte `i`: where the part ends and the name, or the anonymous
/// name (an escaped part leaves `i` at its closing `»`).
fn take_name_part(s: &str, i: usize, pre: Obj) -> (usize, Option<Obj>) {
    let Some(curr) = front(s, i) else {
        return (i, None);
    };
    let take_while = |mut j: usize, p: &dyn Fn(char) -> bool| {
        while let Some(c) = front(s, j) {
            if !p(c) {
                break;
            }
            j += c.len_utf8();
        }
        j
    };
    if curr == '«' {
        let start = i + curr.len_utf8();
        let j = take_while(start, &|c| c != '»');
        if front(s, j) == Some('»') {
            return (j, Some(name_mk_str(pre, LString::new(&s[start..j]))));
        }
        (j, None)
    } else if is_id_first(curr as u32) != 0 {
        let j = take_while(i + curr.len_utf8(), &|c| is_id_rest(c as u32) != 0);
        (j, Some(name_mk_str(pre, LString::new(&s[i..j]))))
    } else if curr.is_ascii_digit() {
        let j = take_while(i + 1, &|c| c.is_ascii_digit());
        let n = decode_nat_lit_val(LString::new(&s[i..j]));
        let n = LOption::<Obj>::cast_ref(&n)
            .get()
            .cloned()
            .expect("digits decode as a natural number");
        (j, Some(name_mk_num(pre, n)))
    } else {
        (i, None)
    }
}

/// `takeName ss`: a dotted name at the start of `s`, and where it ends.
fn take_name(s: &str) -> (usize, Option<Obj>) {
    let (mut i, n) = take_name_part(s, 0, Obj::boxed(0));
    let Some(mut pre) = n else {
        return (i, None);
    };
    while front(s, i) == Some('.') {
        let (j, n) = take_name_part(s, i + 1, pre.clone());
        match n {
            Some(n) => {
                i = j;
                pre = n;
            }
            None => break,
        }
    }
    (i, Some(pre))
}

/// `Lake.Glob.ofString? v`: `Mod` (`one`), `Mod.+` (`submodules`) or `Mod.*` (`andSubmodules`).
fn glob_of_string_q_o(v: LString) -> Obj {
    let s = v.as_str();
    let (i, n) = take_name(s);
    let Some(n) = n else {
        return LOption::<Obj>::none().into_obj();
    };
    let glob = |tag: u8| LOption::some(Obj::new_ctor(tag, [n.clone()], 0).finish()).into_obj();
    match front(s, i) {
        None => glob(0),
        Some('.') => match front(s, i + 1) {
            Some('+') => glob(1),
            Some('*') => glob(2),
            _ => LOption::<Obj>::none().into_obj(),
        },
        _ => LOption::<Obj>::none().into_obj(),
    }
}

/// A decoder of a string value through `parse`: `ok` its result, or the error `msg` at the value.
fn decode_with(
    v: Obj,
    es: Obj,
    parse: impl FnOnce(LString) -> Option<Obj>,
    msg: impl FnOnce() -> String,
) -> Obj {
    let r = value_ref(&v);
    match bind(decode_string(v, es)) {
        Err(e) => e,
        Ok((s, es)) => match parse(LString::from_obj(s)) {
            Some(x) => ok(x, es),
            None => throw_at(r, &msg(), es),
        },
    }
}

fn option(o: Obj) -> Option<Obj> {
    LOption::<Obj>::cast_ref(&o).get().cloned()
}

/// An `Except String α`: the value, or the error message.
fn except(e: Obj) -> Result<Obj, String> {
    let c = e.ctor().expect("an Except");
    if c.tag() == 1 {
        Ok(c.field(0).clone())
    } else {
        Err(LString::cast_ref(c.field(0)).as_str().to_string())
    }
}

/// `Lake.Glob.decodeToml v`.
fn glob_decode_toml_o(v: Obj, es: Obj) -> Obj {
    decode_with(
        v,
        es,
        |s| option(glob_of_string_q_o(s)),
        || "expected glob".into(),
    )
}

/// `Lake.BuildType.decodeToml v`.
fn build_type_decode_toml_o(v: Obj, es: Obj) -> Obj {
    decode_with(
        v,
        es,
        |s| option(build_type_of_string(s)),
        || "expected one of 'debug', 'relWithDebInfo', 'minSizeRel', 'release'".into(),
    )
}

/// `Lake.Backend.decodeToml v`.
fn backend_decode_toml_o(v: Obj, es: Obj) -> Obj {
    decode_with(
        v,
        es,
        |s| option(backend_of_string(&s)),
        || "expected one of 'c', 'llvm', or 'default'".into(),
    )
}

/// `Lake.CacheServiceKind.decodeToml v`.
fn cache_service_kind_decode_toml_o(v: Obj, es: Obj) -> Obj {
    decode_with(
        v,
        es,
        |s| option(cache_service_kind_of_string(&s)),
        || "expected one of 'reservoir' or 's3'".into(),
    )
}

/// A decoder through an `Except String α` parser: its error message is the decode error.
fn decode_parsed(v: Obj, es: Obj, parse: fn(LString) -> Obj, prefix: &str) -> Obj {
    let r = value_ref(&v);
    match bind(decode_string(v, es)) {
        Err(e) => e,
        Ok((s, es)) => match except(parse(LString::from_obj(s))) {
            Ok(x) => ok(x, es),
            Err(m) => throw_at(r, &format!("{prefix}{m}"), es),
        },
    }
}

/// `Lake.StdVer.decodeToml v`.
fn std_ver_decode_toml_o(v: Obj, es: Obj) -> Obj {
    decode_parsed(v, es, std_ver_parse, "")
}

/// `Lake.PartialBuildKey.decodeToml v`.
fn partial_build_key_decode_toml_o(v: Obj, es: Obj) -> Obj {
    decode_parsed(v, es, partial_build_key_parse, "")
}

/// `Lake.InputVer.decodeToml v`.
fn input_ver_decode_toml_o(v: Obj, es: Obj) -> Obj {
    decode_parsed(
        v,
        es,
        input_ver_parse,
        "invalid dependency version constraint: ",
    )
}

// ----- Option, pattern and facet decoders

lean_obj::import! {
    /// `Lake.Toml.Value.decodeName` (EDecodeM)
    fn decode_name(v: Obj, es: Obj) -> Obj = "l_Lake_Toml_Value_decodeName";
    /// `Lake.Toml.Value.decodeValueArray` (EDecodeM)
    fn decode_value_array(v: Obj, es: Obj) -> Obj = "l_Lake_Toml_Value_decodeValueArray";
    /// `Lake.Toml.ppKey`
    fn pp_key(k: Obj) -> LString = "l_Lake_Toml_ppKey";
    /// `Lean.Name.append`
    fn name_append(a: Obj, b: Obj) -> Obj = "l_Lean_Name_append";
    /// `Lean.Name.beq`
    fn name_eq(a: &Obj, b: &Obj) -> u8 = "lean_name_eq";
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor object").field(i)
}

fn err_count(es: &Obj) -> usize {
    LArray::<Obj>::cast_ref(es).len()
}

/// `EStateM.Result.error () es`.
fn fail(es: Obj) -> Obj {
    Obj::new_ctor(1, [Obj::boxed(0), es], 0).finish()
}

/// The errors of an `EDecodeM` result.
fn errors_of(r: &Obj) -> Obj {
    field(r, 1).clone()
}

/// `t.find? k` on a `Table` (`RBDict`: its items, in order, keys unique).
fn table_find(t: &Obj, k: &Obj) -> Option<Obj> {
    LArray::<Obj>::cast_ref(field(t, 0))
        .iter()
        .find(|p| name_eq(field(p, 0), k) != 0)
        .map(|p| field(p, 1).clone())
}

/// `decodeKeyval k v` with the decoder `dec`: errors it adds get the prefix "key <k>: ".
fn decode_keyval(k: &Obj, v: Obj, es: Obj, dec: &dyn Fn(Obj, Obj) -> Obj) -> Obj {
    let ini = err_count(&es);
    let r = dec(v, es);
    let c = r.ctor().expect("an EStateM.Result");
    let (tag, a) = (c.tag(), c.field(0).clone());
    let errs: Vec<Obj> = LArray::<Obj>::cast_ref(c.field(1))
        .iter()
        .enumerate()
        .map(|(i, e)| {
            if i < ini {
                return e.clone();
            }
            let msg = format!(
                "key {}: {}",
                pp_key(k.clone()).as_str(),
                LString::cast_ref(field(e, 1)).as_str()
            );
            Obj::new_ctor(0, [field(e, 0).clone(), LString::new(&msg).into_obj()], 0).finish()
        })
        .collect();
    Obj::new_ctor(tag, [a, LArray::from_vec(errs).into_obj()], 0).finish()
}

/// `t.decode? k`: `none` without the key, else the key's value decoded (`EDecodeM`).
fn table_decode_opt(t: &Obj, k: &Obj, es: Obj, dec: &dyn Fn(Obj, Obj) -> Obj) -> Obj {
    match table_find(t, k) {
        None => ok(LOption::<Obj>::none().into_obj(), es),
        Some(v) => match bind(decode_keyval(k, v, es, dec)) {
            Ok((a, es)) => ok(LOption::some(a).into_obj(), es),
            Err(e) => e,
        },
    }
}

/// `t.tryDecode k ref` (`DecodeM`): the key's value decoded, or `default` with the errors kept
/// (a missing key is the error "missing required key: <k>" at `ref`).
fn table_try_decode(
    t: &Obj,
    k: &Obj,
    r: &Obj,
    default: Obj,
    es: Obj,
    dec: &dyn Fn(Obj, Obj) -> Obj,
) -> (Obj, Obj) {
    let res = match table_find(t, k) {
        None => throw_at(
            r.clone(),
            &format!("missing required key: {}", pp_key(k.clone()).as_str()),
            es,
        ),
        Some(v) => decode_keyval(k, v, es, dec),
    };
    match bind(res) {
        Ok((a, es)) => (a, es),
        Err(e) => (default, errors_of(&e)),
    }
}

/// `tryDecode x` (`DecodeM`): `x`'s value, or `default` with its errors kept.
fn try_decode(r: Obj, default: Obj) -> (Obj, Obj) {
    match bind(r) {
        Ok(p) => p,
        Err(e) => (default, errors_of(&e)),
    }
}

/// `ensureDecode x`: `x`'s value when the error array is then empty, else a failure.
fn ensure(a: Obj, es: Obj) -> Obj {
    if err_count(&es) == 0 {
        ok(a, es)
    } else {
        fail(es)
    }
}

/// `decodeArray vs` with `dec` (v4.37): every element decoded in order, the failures' errors kept
/// (`tryDecodeD`), then `ensureDecode`: a failure if the error array is not empty, errors from
/// before included.
fn decode_array(vs: &Obj, es: Obj, dec: &dyn Fn(Obj, Obj) -> Obj) -> Obj {
    let mut out: Vec<Obj> = vec![];
    let mut es = es;
    for v in LArray::<Obj>::cast_ref(vs).iter() {
        match bind(dec(v.clone(), es)) {
            Ok((a, e)) => {
                out.push(a);
                es = e;
            }
            Err(e) => es = errors_of(&e),
        }
    }
    ensure(LArray::from_vec(out).into_obj(), es)
}

fn value_tag(v: &Obj) -> u8 {
    v.ctor().expect("a TOML Value").tag()
}

const V_STRING: u8 = 0;
const V_INTEGER: u8 = 1;
const V_BOOLEAN: u8 = 3;
const V_ARRAY: u8 = 5;
const V_TABLE: u8 = 6;

fn name_lit(s: &str) -> Obj {
    name_mk_str(Obj::boxed(0), LString::new(s))
}

/// `Lake.LeanOptionValue.decodeToml v`: a string, boolean or nonnegative integer.
fn lean_option_value_decode_toml_o(v: Obj, es: Obj) -> Obj {
    let c = v.ctor().expect("a TOML Value");
    match c.tag() {
        V_STRING => ok(Obj::new_ctor(0, [c.field(1).clone()], 0).finish(), es),
        V_BOOLEAN => ok(
            Obj::new_ctor(1, [] as [Obj; 0], 1).u8(0, c.u8(0)).finish(),
            es,
        ),
        V_INTEGER if *lean_obj::Int::cast_ref(c.field(1)) >= lean_obj::Int::from_i64(0) => {
            let n = lean_obj::Int::cast_ref(c.field(1)).to_nat().into_obj();
            ok(Obj::new_ctor(2, [n], 0).finish(), es)
        }
        _ => throw_at(
            value_ref(&v),
            "expected string, boolean, or nonnegative integer",
            es,
        ),
    }
}

fn default_option_value() -> Obj {
    Obj::new_ctor(0, [LString::new("").into_obj()], 0).finish()
}

/// `Lake.LeanOption.decodeToml v`: `[name, value]` or `{name, value}`.
fn lean_option_decode_toml_o(v: Obj, es: Obj) -> Obj {
    let c = v.ctor().expect("a TOML Value");
    let option = |name: Obj, value: Obj| Obj::new_ctor(0, [name, value], 0).finish();
    match c.tag() {
        V_ARRAY => {
            let vs = LArray::<Obj>::cast_ref(c.field(1));
            if vs.len() != 2 {
                return throw_at(c.field(0).clone(), "expected array of size 2", es);
            }
            let (name, es) = try_decode(decode_name(vs.get(0).unwrap().clone(), es), Obj::boxed(0));
            let (value, es) = try_decode(
                lean_option_value_decode_toml_o(vs.get(1).unwrap().clone(), es),
                default_option_value(),
            );
            ensure(option(name, value), es)
        }
        V_TABLE => {
            let (r, t) = (c.field(0), c.field(1));
            let (name, es) =
                table_try_decode(t, &name_lit("name"), r, Obj::boxed(0), es, &decode_name);
            let (value, es) = table_try_decode(
                t,
                &name_lit("value"),
                r,
                default_option_value(),
                es,
                &lean_option_value_decode_toml_o,
            );
            ensure(option(name, value), es)
        }
        _ => throw_at(value_ref(&v), "expected array or table", es),
    }
}

/// The options under a table's key `k` (nested tables extend the key), pushed onto `acc` in
/// order; `false` once a value failed (v4.37's `mergeErrors` still decodes the values after a
/// failure, for their errors, but keeps none of them).
fn lean_options_aux(v: &Obj, k: Obj, acc: &mut Vec<Obj>, es: &mut Obj, ok_so_far: &mut bool) {
    if value_tag(v) == V_TABLE {
        for p in LArray::<Obj>::cast_ref(field(field(v, 1), 0)).iter() {
            lean_options_aux(
                field(p, 1),
                name_append(k.clone(), field(p, 0).clone()),
                acc,
                es,
                ok_so_far,
            );
        }
        return;
    }
    match bind(lean_option_value_decode_toml_o(v.clone(), es.clone())) {
        Ok((a, e)) => {
            if *ok_so_far {
                acc.push(Obj::new_ctor(0, [k, a], 0).finish());
            }
            *es = e;
        }
        Err(e) => {
            *es = errors_of(&e);
            *ok_so_far = false;
        }
    }
}

/// `Lake.decodeLeanOptionsAux v k vs`: `vs` (an `EDecodeM` action) run, then the options of `v`
/// under `k` added.
fn decode_lean_options_aux_o(v: Obj, k: Obj, vs: Obj, es: Obj) -> Obj {
    let r = lean_obj::closure::Closure::from_obj(vs).apply1(es);
    let (mut acc, mut es, mut good) = match bind(r) {
        Ok((a, e)) => (
            LArray::<Obj>::cast_ref(&a).iter().cloned().collect(),
            e,
            true,
        ),
        Err(e) => (vec![], errors_of(&e), false),
    };
    lean_options_aux(&v, k, &mut acc, &mut es, &mut good);
    if good {
        ok(LArray::from_vec(acc).into_obj(), es)
    } else {
        fail(es)
    }
}

/// `Lake.decodeLeanOptions v`: an array of options, or a table of them (nested tables extend
/// the option names).
fn decode_lean_options_o(v: Obj, es: Obj) -> Obj {
    match value_tag(&v) {
        V_ARRAY => decode_array(field(&v, 1), es, &lean_option_decode_toml_o),
        V_TABLE => {
            let (mut acc, mut es, mut good) = (vec![], es, true);
            for p in LArray::<Obj>::cast_ref(field(field(&v, 1), 0)).iter() {
                lean_options_aux(
                    field(p, 1),
                    field(p, 0).clone(),
                    &mut acc,
                    &mut es,
                    &mut good,
                );
            }
            if good {
                ok(LArray::from_vec(acc).into_obj(), es)
            } else {
                fail(es)
            }
        }
        _ => throw_at(value_ref(&v), "expected array or table", es),
    }
}

/// `Lake.StrPatDescr.decodeToml v`: an array of strings, `{startsWith}` or `{endsWith}`.
fn str_pat_descr_decode_toml_o(v: Obj, es: Obj) -> Obj {
    let c = v.ctor().expect("a TOML Value");
    match c.tag() {
        V_ARRAY => match bind(decode_array(c.field(1), es, &decode_string)) {
            Ok((xs, es)) => ok(Obj::new_ctor(0, [xs], 0).finish(), es),
            Err(e) => e,
        },
        V_TABLE => {
            let (r, t) = (c.field(0), c.field(1));
            for (key, tag) in [("startsWith", 1u8), ("endsWith", 2u8)] {
                match bind(table_decode_opt(
                    t,
                    &name_lit(key),
                    es.clone(),
                    &decode_string,
                )) {
                    Err(e) => return e,
                    Ok((o, e)) => match option(o) {
                        Some(affix) => return ok(Obj::new_ctor(tag, [affix], 0).finish(), e),
                        None => {
                            // `decode?` of a missing key changes nothing.
                            let _ = e;
                        }
                    },
                }
            }
            throw_at(r.clone(), "expected string pattern", es)
        }
        _ => throw_at(value_ref(&v), "expected string pattern", es),
    }
}

/// `Lake.decodeFacets kind val`: an array of names, each under `kind`.
fn decode_facets_o(kind: Obj, val: Obj, es: Obj) -> Obj {
    match bind(decode_value_array(val, es)) {
        Err(e) => e,
        Ok((vs, es)) => match bind(decode_array(&vs, es, &decode_name)) {
            Err(e) => e,
            Ok((names, es)) => {
                let out: Vec<Obj> = LArray::<Obj>::cast_ref(&names)
                    .iter()
                    .map(|n| name_append(kind.clone(), n.clone()))
                    .collect();
                ok(LArray::from_vec(out).into_obj(), es)
            }
        },
    }
}

// ----- Path patterns (`PathPatDescr.decodeToml`) and the string patterns they hold:
// `Pattern.decodeToml` and `PatternDescr.decodeToml` at `StrPat`, without presets, as the compiled
// `PathPatDescr.decodeToml` specializes them. A `Pattern` is `{filter, name, descr?}`; a
// `PatternDescr` is 0 `not`, 1 `all`, 2 `any` or 3 `coe`; a `PathPatDescr` 0 `path`, 1
// `extension` or 2 `fileName`.

/// `PatternDescr.matches s descr` at `StrPat`: a sub-pattern through its `filter`.
fn str_pattern_descr_matches(descr: &Obj, s: &Obj) -> bool {
    let sat = |p: &Obj| {
        lean_obj::closure::Closure::cast_ref(field(p, 0))
            .apply1(s.clone())
            .unbox()
            == Some(1)
    };
    let c = descr.ctor().expect("a PatternDescr");
    match c.tag() {
        0 => !sat(c.field(0)),
        1 => LArray::<Obj>::cast_ref(c.field(0)).iter().all(sat),
        2 => LArray::<Obj>::cast_ref(c.field(0)).iter().any(sat),
        _ => crate::config::pattern::str_pat_descr_matches(LString::cast_ref(s), c.field(0)),
    }
}

/// `Pattern.ofDescr descr` at `StrPat`: `{filter := (descr =~ ·), descr? := descr}`.
fn str_pattern_of_descr(descr: Obj) -> Obj {
    let filter = lean_obj::closure::Closure::from_fn_with(vec![descr.clone()], 1, |caps, args| {
        Obj::boxed(str_pattern_descr_matches(&caps[0], &args[0]) as usize)
    });
    let fields = [
        filter.into_obj(),
        Obj::boxed(0),
        LOption::some(descr).into_obj(),
    ];
    Obj::new_ctor(0, fields, 0).finish()
}

/// `Pattern.star` at `StrPat`: `{filter := fun _ => true, descr? := some .star, name := `star}`
/// (`PatternDescr.star` is `.all #[]`), a closed term.
static STR_PATTERN_STAR: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    let filter = lean_obj::closure::Closure::from_fn_with(vec![], 1, |_, _| Obj::boxed(1));
    let star = Obj::new_ctor(1, [LArray::<Obj>::new().into_obj()], 0).finish();
    let fields = [
        filter.into_obj(),
        name_lit("star"),
        LOption::some(star).into_obj(),
    ];
    Obj::new_ctor(0, fields, 0).finish()
});

/// `.ofDescr <$> x` on an `EDecodeM` result.
fn of_descr(r: Obj) -> Obj {
    match bind(r) {
        Ok((d, es)) => ok(str_pattern_of_descr(d), es),
        Err(e) => e,
    }
}

/// `Pattern.decodeToml v` at `StrPat` with no presets: `"*"` is `.star`, a table's `preset` is
/// unknown, anything else a description (`PatternDescr.decodeToml`).
fn str_pattern_decode(v: Obj, es: Obj) -> Obj {
    let c = v.ctor().expect("a TOML Value");
    match c.tag() {
        V_STRING if LString::cast_ref(c.field(1)).as_str() == "*" => {
            ok(STR_PATTERN_STAR.get().clone(), es)
        }
        V_TABLE => {
            let r = c.field(0).clone();
            match bind(table_decode_opt(
                c.field(1),
                &name_lit("preset"),
                es,
                &decode_name,
            )) {
                Err(e) => e,
                Ok((o, es)) => match option(o) {
                    Some(name) => {
                        let msg = format!("unknown preset '{}'", name_to_string(name, 1).as_str());
                        throw_at(r, &msg, es)
                    }
                    None => of_descr(str_pattern_descr_decode(v, es)),
                },
            }
        }
        _ => of_descr(str_pattern_descr_decode(v, es)),
    }
}

/// `PatternDescr.decodeToml v` at `StrPat`: a table's `not`, `any` or `all`, else a string pattern
/// description (`StrPatDescr.decodeToml`).
fn str_pattern_descr_decode(v: Obj, es: Obj) -> Obj {
    let c = v.ctor().expect("a TOML Value");
    if c.tag() == V_TABLE {
        let t = c.field(1);
        match bind(table_decode_opt(
            t,
            &name_lit("not"),
            es.clone(),
            &str_pattern_decode,
        )) {
            Err(e) => return e,
            Ok((o, e)) => {
                if let Some(p) = option(o) {
                    return ok(Obj::new_ctor(0, [p], 0).finish(), e);
                }
            }
        }
        // `DecodeToml (Array α)` is `Value.decodeArray`.
        let patterns = |v: Obj, es: Obj| match bind(decode_value_array(v, es)) {
            Err(e) => e,
            Ok((vs, es)) => decode_array(&vs, es, &str_pattern_decode),
        };
        for (key, tag) in [("any", 2u8), ("all", 1u8)] {
            match bind(table_decode_opt(t, &name_lit(key), es.clone(), &patterns)) {
                Err(e) => return e,
                Ok((o, e)) => {
                    if let Some(ps) = option(o) {
                        return ok(Obj::new_ctor(tag, [ps], 0).finish(), e);
                    }
                }
            }
        }
    }
    match bind(str_pat_descr_decode_toml_o(v, es)) {
        Ok((d, es)) => ok(Obj::new_ctor(3, [d], 0).finish(), es),
        Err(e) => e,
    }
}

/// `Lake.PathPatDescr.decodeToml v`: a table's `path`, `extension` or `fileName` string pattern.
fn path_pat_descr_decode_toml_o(v: Obj, es: Obj) -> Obj {
    let c = v.ctor().expect("a TOML Value");
    if c.tag() != V_TABLE {
        return throw_at(value_ref(&v), "expected file path pattern", es);
    }
    let (r, t) = (c.field(0), c.field(1));
    for (key, tag) in [("path", 0u8), ("extension", 1u8), ("fileName", 2u8)] {
        match bind(table_decode_opt(
            t,
            &name_lit(key),
            es.clone(),
            &str_pattern_decode,
        )) {
            Err(e) => return e,
            Ok((o, e)) => {
                if let Some(p) = option(o) {
                    return ok(Obj::new_ctor(tag, [p], 0).finish(), e);
                }
            }
        }
    }
    throw_at(r.clone(), "expected file path pattern", es)
}

/// `Lake.decodeRoots t v cfg` (`DecodeM`): the `roots` field decoded into the library's
/// configuration (`decodeFieldCore`: a failure keeps `cfg`, its errors kept); without a `globs` key
/// in `t`, `globs` set to its default for the new roots (`roots.map Glob.one`).
fn decode_roots_o(t: &Obj, v: Obj, cfg: Obj, es: Obj) -> Obj {
    use lean_types::lake::config::glob::{Glob, GlobApi};
    use lean_types::lake::config::lean_lib_config::{LeanLibConfig, LeanLibConfigApi};
    let cfg = LeanLibConfig::from_obj(cfg);
    let (cfg, es) = match bind(decode_value_array(v, es)) {
        Err(e) => (cfg, errors_of(&e)),
        Ok((vs, es)) => match bind(decode_array(&vs, es, &decode_name)) {
            Err(e) => (cfg, errors_of(&e)),
            Ok((roots, es)) => (cfg.with_roots(LArray::from_obj(roots)), es),
        },
    };
    if table_find(t, &name_lit("globs")).is_some() {
        return ok(cfg.into_obj(), es);
    }
    let globs: Vec<Glob> = cfg.roots().iter().map(|r| Glob::one(r.clone())).collect();
    ok(cfg.with_globs(LArray::from_vec(globs)).into_obj(), es)
}

// ----- Dependency decoders

lean_obj::import! {
    /// `Lake.stringToLegalOrSimpleName`
    fn string_to_legal_or_simple_name(s: LString) -> Obj = "l_Lake_stringToLegalOrSimpleName";
    /// `Lake.Toml.Value.decodeBool` (EDecodeM)
    fn decode_bool(v: Obj, es: Obj) -> Obj = "l_Lake_Toml_Value_decodeBool";
    /// `Lake.Toml.Value.decodeTable` (EDecodeM)
    fn decode_table(v: Obj, es: Obj) -> Obj = "l_Lake_Toml_Value_decodeTable";
    /// `Lake.Toml.Table.decodeNameMap` (EDecodeM, over a `DecodeToml α` instance)
    fn decode_name_map(erased: Obj, inst: Obj, t: Obj, es: Obj) -> Obj = "l_Lake_Toml_Table_decodeNameMap";
}

lean_obj::global! {
    /// `Lake.Toml.Value.instDecodeTomlString`
    pub static INST_DECODE_TOML_STRING: Obj = "l_Lake_Toml_Value_instDecodeTomlString";
}

/// `Syntax.missing`.
fn missing() -> Obj {
    Obj::boxed(0)
}

/// `optDecodeD default (t.find? k) dec` (`DecodeM`, no key prefix): the value decoded, `default`
/// without the key, or `default` with the errors kept.
fn table_try_decode_d(
    t: &Obj,
    k: &str,
    default: Obj,
    es: Obj,
    dec: &dyn Fn(Obj, Obj) -> Obj,
) -> (Obj, Obj) {
    match table_find(t, &name_lit(k)) {
        None => (default, es),
        Some(v) => try_decode(dec(v, es), default),
    }
}

/// `t.tryDecode? k` (`DecodeM`, no key prefix): `some` the value decoded, else `none` (errors
/// kept).
fn table_try_decode_opt(t: &Obj, k: &str, es: Obj, dec: &dyn Fn(Obj, Obj) -> Obj) -> (Obj, Obj) {
    let none = LOption::<Obj>::none().into_obj();
    match table_find(t, &name_lit(k)) {
        None => (none, es),
        Some(v) => match bind(dec(v, es)) {
            Ok((a, es)) => (LOption::some(a).into_obj(), es),
            Err(e) => (none, errors_of(&e)),
        },
    }
}

fn some(a: Obj) -> Obj {
    LOption::some(a).into_obj()
}

/// `DependencySrc.path dir copy`.
fn src_path(dir: Obj, copy: bool) -> Obj {
    Obj::new_ctor(0, [dir], 1).u8(0, copy as u8).finish()
}

/// `DependencySrc.git url rev? subDir?`.
fn src_git(url: Obj, rev: Obj, sub_dir: Obj) -> Obj {
    Obj::new_ctor(1, [url, rev, sub_dir], 0).finish()
}

fn bool_of(b: &Obj) -> bool {
    b.unbox().is_some_and(|x| x != 0)
}

/// `Lake.DependencySrc.decodeToml t ref`: `{type = "path", dir, copy?}` or `{type = "git", url,
/// rev?, subDir?}`.
fn dependency_src_decode_toml_o(t: Obj, r: Obj, es: Obj) -> Obj {
    let type_key = name_lit("type");
    let Some(type_val) = table_find(&t, &type_key) else {
        return throw_at(
            missing(),
            &format!("missing required key: {}", pp_key(type_key).as_str()),
            es,
        );
    };
    let (kind, es) = match bind(decode_string(type_val.clone(), es)) {
        Ok(p) => p,
        Err(e) => return e,
    };
    match LString::cast_ref(&kind).as_str() {
        "path" => {
            let (dir, es) = table_try_decode(
                &t,
                &name_lit("dir"),
                &missing(),
                LString::new("").into_obj(),
                es,
                &decode_string,
            );
            let (copy, es) = table_try_decode_d(&t, "copy", Obj::boxed(0), es, &decode_bool);
            ensure(src_path(dir, bool_of(&copy)), es)
        }
        "git" => {
            let (url, es) = table_try_decode(
                &t,
                &name_lit("url"),
                &r,
                LString::new("").into_obj(),
                es,
                &decode_string,
            );
            let (rev, es) = table_try_decode_opt(&t, "rev", es, &decode_string);
            let (sub_dir, es) = table_try_decode_opt(&t, "subDir", es, &decode_string);
            ensure(src_git(url, rev, sub_dir), es)
        }
        _ => throw_at(value_ref(&type_val), "expected one of 'path' or 'git'", es),
    }
}

/// The `DecodeToml DependencySrc` instance's decoder: a table, decoded at the value's position.
fn dependency_src_value(v: Obj, es: Obj) -> Obj {
    let r = value_ref(&v);
    match bind(decode_table(v, es)) {
        Ok((t, es)) => dependency_src_decode_toml_o(t, r, es),
        Err(e) => e,
    }
}

/// The `DecodeToml (NameMap String)` instance's decoder.
fn string_map_value(v: Obj, es: Obj) -> Obj {
    match bind(decode_table(v, es)) {
        Ok((t, es)) => decode_name_map(Obj::boxed(0), INST_DECODE_TOML_STRING.get().clone(), t, es),
        Err(e) => e,
    }
}

/// `Lake.Dependency.decodeToml t ref`: a `[[require]]` entry.
fn dependency_decode_toml_o(t: Obj, r: Obj, es: Obj) -> Obj {
    let (name, es) = table_try_decode(
        &t,
        &name_lit("name"),
        &r,
        LString::new("").into_obj(),
        es,
        &decode_string,
    );
    let name = string_to_legal_or_simple_name(LString::from_obj(name));
    let (rev, es) = table_try_decode_opt(&t, "rev", es, &decode_string);
    // `tryDecode do …`: the source, or `none` with the errors kept.
    let src = (|| -> Obj {
        match bind(table_decode_opt(
            &t,
            &name_lit("path"),
            es.clone(),
            &decode_string,
        )) {
            Err(e) => return e,
            Ok((dir, es1)) => {
                if let Some(dir) = option(dir) {
                    let copy_key = name_lit("copy");
                    let r = match table_find(&t, &copy_key) {
                        None => ok(Obj::boxed(0), es1),
                        Some(v) => decode_keyval(&copy_key, v, es1, &decode_bool),
                    };
                    return match bind(r) {
                        Ok((copy, es)) => ok(some(src_path(dir, bool_of(&copy))), es),
                        Err(e) => e,
                    };
                }
                if let Some(g) = table_find(&t, &name_lit("git")) {
                    let gc = g.ctor().expect("a TOML Value");
                    return match gc.tag() {
                        V_STRING => {
                            let (sub_dir, es) =
                                table_try_decode_opt(&t, "subDir", es1, &decode_string);
                            ensure(some(src_git(gc.field(1).clone(), rev.clone(), sub_dir)), es)
                        }
                        V_TABLE => {
                            let (gr, gt) = (gc.field(0), gc.field(1));
                            let (url, es) = table_try_decode(
                                gt,
                                &name_lit("url"),
                                gr,
                                LString::new("").into_obj(),
                                es1,
                                &decode_string,
                            );
                            let (sub_dir, es) =
                                table_try_decode_opt(gt, "subDir", es, &decode_string);
                            ensure(some(src_git(url, rev.clone(), sub_dir)), es)
                        }
                        _ => throw_at(value_ref(&g), "expected string or table", es1),
                    };
                }
                table_decode_opt(&t, &name_lit("source"), es1, &dependency_src_value)
            }
        }
    })();
    let (src, es) = try_decode(src, LOption::<Obj>::none().into_obj());
    let (scope, es) =
        table_try_decode_d(&t, "scope", LString::new("").into_obj(), es, &decode_string);
    let version = match table_find(&t, &name_lit("version")) {
        Some(val) => input_ver_decode_toml_o(val, es),
        None => match option(rev) {
            Some(rev) => ok(Obj::new_ctor(1, [rev], 0).finish(), es),
            None => ok(Obj::boxed(0), es),
        },
    };
    let (version, es) = try_decode(version, Obj::boxed(0));
    let (opts, es) = table_try_decode_d(&t, "options", Obj::boxed(1), es, &string_map_value);
    ensure(
        Obj::new_ctor(0, [name, scope, version, src, opts], 0).finish(),
        es,
    )
}

// ----- The package configuration loader

use crate::util::elog::{ERROR, Failed, Log, error_with_log};
use lean_obj::Nat;
use lean_types::init::system::file_path::FilePath;

lean_obj::import! {
    /// `IO.FS.readFile`
    fn read_file(p: &FilePath) -> Result<LString, lean_types::init::system::io_error::Error> = "l_IO_FS_readFile";
    /// `Lean.Parser.mkInputContext`
    fn mk_input_context(input: LString, file_name: LString, normalize: u8, end_pos: Obj, valid: Obj) -> Obj = "l_Lean_Parser_mkInputContext";
    /// `Lake.Toml.loadToml` (`EIO MessageLog Table`, the raw `EStateM.Result`)
    fn load_toml(ictx: Obj) -> Obj = "l_Lake_Toml_loadToml";
    /// `Lean.Name.toString n escape`
    fn name_to_string(n: Obj, escape: u8) -> LString = "l_Lean_Name_toString";
    /// `Lean.FileMap.toPosition`
    fn file_map_to_position(fm: Obj, pos: &Obj) -> Obj = "l_Lean_FileMap_toPosition";
    /// `Lean.Syntax.getPos? stx canonicalOnly`
    fn syntax_get_pos(stx: &Obj, canonical_only: u8) -> Obj = "l_Lean_Syntax_getPos_x3f";
    /// `Lean.mkErrorStringWithPos fileName pos msg endPos? kind? name?`
    fn mk_error_string_with_pos(file_name: LString, pos: &Obj, msg: &LString, end_pos: &Obj, kind: &Obj, name: Obj) -> LString = "l_Lean_mkErrorStringWithPos";
    /// `Lean.MessageLog.toList` (the unreported messages, oldest first)
    fn message_log_to_list(log: &Obj) -> Obj = "l_Lean_MessageLog_toList";
    /// `Lean.Message.toString msg includeEndPos` (BaseIO)
    fn message_to_string(msg: Obj, include_end_pos: u8) -> LString = "l_Lean_Message_toString";
}

/// An array decoder (`Value.decodeArray`) over the element decoder `dec`.
fn array_value(v: Obj, es: Obj, dec: &dyn Fn(Obj, Obj) -> Obj) -> Obj {
    match bind(decode_value_array(v, es)) {
        Ok((vs, es)) => decode_array(&vs, es, dec),
        Err(e) => e,
    }
}

/// The `DecodeToml Dependency` instance's decoder.
fn dependency_value(v: Obj, es: Obj) -> Obj {
    let r = value_ref(&v);
    match bind(decode_table(v, es)) {
        Ok((t, es)) => dependency_decode_toml_o(t, r, es),
        Err(e) => e,
    }
}

/// A `DecodeM` result (it never fails): the value and errors.
fn decoded(r: Obj) -> (Obj, Obj) {
    let c = r.ctor().expect("an EStateM.Result");
    (c.field(0).clone(), c.field(1).clone())
}

/// The elements of a Lean `List`.
fn list_items(mut l: Obj) -> Vec<Obj> {
    let mut out = vec![];
    while let Some(c) = l.ctor() {
        out.push(c.field(0).clone());
        let next = c.field(1).clone();
        l = next;
    }
    out
}

/// The declarative target kinds of a `lakefile.toml`, in `decodeTargetDecls`'s order: each one's
/// keyword (its table array's key and its configuration kind) and its configuration's generated
/// decoder (spec 016).
const TARGET_KINDS: [(&str, fn(Name, Obj, LArray<Obj>) -> Obj); 4] = [
    (
        "lean_lib",
        crate::config::encoding::lean_lib_config_decode_toml,
    ),
    (
        "lean_exe",
        crate::config::encoding::lean_exe_config_decode_toml,
    ),
    (
        "input_file",
        crate::config::encoding::input_file_config_decode_toml,
    ),
    (
        "input_dir",
        crate::config::encoding::input_dir_config_decode_toml,
    ),
];

/// `logDecodeErrorAt ref msg`: the error `{ref, msg}` pushed onto the errors.
fn log_decode_error_at(es: Obj, r: Obj, msg: &str) -> Obj {
    LArray::<Obj>::from_obj(es)
        .push(Obj::new_ctor(0, [r, LString::new(msg).into_obj()], 0).finish())
        .into_obj()
}

/// `Lake.decodeTargetDecls pkg prettyName t` (private, `DecodeM`, `Lake/Load/Toml.lean`): the
/// `lean_lib`, `lean_exe`, `input_file` and `input_dir` table arrays' declarations in order, each
/// table's `name` made a legal or simple name and its configuration decoded; a value that is not
/// an array or a table, or a table without a `name`, is skipped with its errors kept. A name
/// declared twice, or an executable whose root module another one has, is a decode error at the
/// value (the executable is still declared). The declarations are `ConfigDecl`s (`pkg`, `name`,
/// `kind`, `config`; `PConfigDecl` and `NConfigDecl` add only proofs), returned with their
/// `DNameMap`.
fn decode_target_decls(pkg: Obj, pretty_name: LString, t: Obj, es: Obj) -> Obj {
    let mut es = es;
    let mut decls: Vec<Obj> = vec![];
    let mut map = Obj::boxed(1);
    // `r.map`'s kinds and `r.exeRoots`, by escaped name: only looked up.
    let mut kinds: std::collections::HashMap<String, String> = Default::default();
    let mut exe_roots: std::collections::HashMap<String, String> = Default::default();
    let show = |n: &Obj| name_to_string(n.clone(), 1).as_str().to_string();
    for (kw, decode) in TARGET_KINDS {
        let Some(array) = table_find(&t, &name_lit(kw)) else {
            continue;
        };
        let vals = match bind(decode_value_array(array, es)) {
            Ok((vs, e)) => {
                es = e;
                vs
            }
            Err(e) => {
                es = errors_of(&e);
                continue;
            }
        };
        for val in LArray::<Obj>::cast_ref(&vals).iter() {
            let tbl = match bind(decode_table(val.clone(), es)) {
                Ok((tb, e)) => {
                    es = e;
                    tb
                }
                Err(e) => {
                    es = errors_of(&e);
                    continue;
                }
            };
            let key = name_lit("name");
            let res = match table_find(&tbl, &key) {
                None => throw_at(
                    missing(),
                    &format!("missing required key: {}", pp_key(key.clone()).as_str()),
                    es,
                ),
                Some(v) => decode_keyval(&key, v, es, &decode_string),
            };
            let name = match bind(res) {
                Ok((s, e)) => {
                    es = e;
                    string_to_legal_or_simple_name(LString::from_obj(s))
                }
                Err(e) => {
                    es = errors_of(&e);
                    continue;
                }
            };
            let name_s = show(&name);
            if let Some(orig) = kinds.get(&name_s) {
                let msg = format!(
                    "{}: target '{name_s}' was already defined as a '{orig}', but then redefined as a '{kw}'",
                    pretty_name.as_str()
                );
                es = log_decode_error_at(es, value_ref(val), &msg);
                continue;
            }
            let (config, e) = decoded(decode(
                Name::from_obj(name.clone()),
                tbl,
                LArray::from_obj(es),
            ));
            es = e;
            if kw == "lean_exe" {
                let root_s = show(field(&config, 2));
                if let Some(orig) = exe_roots.get(&root_s) {
                    let msg = format!(
                        "{}: executable '{name_s}' has the same root module '{root_s}' as executable '{orig}'",
                        pretty_name.as_str()
                    );
                    es = log_decode_error_at(es, value_ref(val), &msg);
                } else {
                    exe_roots.insert(root_s, name_s.clone());
                }
            }
            let decl =
                Obj::new_ctor(0, [pkg.clone(), name.clone(), name_lit(kw), config], 0).finish();
            decls.push(decl.clone());
            map = crate::build::init_facets::dname_map_insert(name, decl, map);
            kinds.insert(name_s, kw.to_string());
        }
    }
    ok(
        Obj::new_ctor(0, [LArray::from_vec(decls).into_obj(), map], 0).finish(),
        es,
    )
}

/// `Lake.loadTomlConfig cfg`, a `LogIO` computation: the package's `lakefile.toml` decoded.
#[lean_obj::lean_export("Lake.loadTomlConfig", world, boxed)]
pub fn load_toml_config(cfg: Obj, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = load_toml_config_go(&cfg, &mut log);
    log.finish(r)
}

fn load_toml_config_go(cfg: &Obj, log: &mut Log) -> Result<Obj, Failed> {
    let c = cfg.ctor().expect("a LoadConfig");
    let config_file = FilePath::cast_ref(c.field(8)).clone();
    let input = log.io(read_file(&config_file))?;
    let end_pos = Nat::from_u64(input.as_str().len() as u64).into_obj();
    let rel = LString::cast_ref(c.field(7)).clone();
    let ictx = mk_input_context(input, rel, 1, end_pos, Obj::boxed(0));
    let r = load_toml(ictx.clone());
    let rc = r.ctor().expect("an EStateM.Result");
    if rc.tag() != 0 {
        let msgs = list_items(message_log_to_list(rc.field(0)));
        return error_with_log(log, |log| {
            for m in msgs {
                let s = message_to_string(m, 0);
                log.push(ERROR, s.as_str());
            }
        });
    }
    let table = rc.field(0).clone();
    let es = LArray::<Obj>::new().into_obj();
    let (orig, es) = table_try_decode(
        &table,
        &name_lit("name"),
        &missing(),
        LString::new("").into_obj(),
        es,
        &decode_string,
    );
    let orig_name = string_to_legal_or_simple_name(LString::from_obj(orig));
    let ws_idx = c.field(3).clone();
    let pkg_name = c.field(4).clone();
    let base_name = if pkg_name.is_scalar() {
        orig_name.clone()
    } else {
        pkg_name
    };
    let key_name = name_mk_num(base_name.clone(), ws_idx);
    let pretty_name = name_to_string(base_name.clone(), 0);
    // `PackageConfig.decodeToml keyName origName t`, generated (spec 016).
    let (config, es) = decoded(crate::config::encoding::package_config_decode_toml(
        lean_types::init::prelude::Name::cast_ref(&key_name),
        lean_types::init::prelude::Name::cast_ref(&orig_name),
        table.clone(),
        lean_obj::LArray::from_obj(es),
    ));
    let (test_driver, lint_driver) = (field(&config, 13).clone(), field(&config, 15).clone());
    let pkg_decl = Obj::new_ctor(0, [base_name, key_name.clone(), orig_name, config], 0).finish();
    let (targets, es) = decoded(decode_target_decls(
        key_name,
        pretty_name,
        table.clone(),
        es,
    ));
    let (target_decls, target_decl_map) = (field(&targets, 0).clone(), field(&targets, 1).clone());
    let empty = || LArray::<Obj>::new().into_obj();
    let (default_targets, es) =
        table_try_decode_d(&table, "defaultTargets", empty(), es, &|v, es| {
            array_value(v, es, &decode_string)
        });
    let default_targets: Vec<Obj> = LArray::<Obj>::cast_ref(&default_targets)
        .iter()
        .map(|s| string_to_legal_or_simple_name(LString::cast_ref(s).clone()))
        .collect();
    // `table.tryDecodeD `cache_service {}` (v4.37; `{}`: `mkNameMap`'s `box(1)`)
    let (cache_services, es) = table_try_decode_d(
        &table,
        "cache_service",
        lake_mk_name_map(Obj::boxed(0)),
        es,
        &cache_service_map_decode_toml_o,
    );
    let (dep_configs, es) = table_try_decode_d(&table, "require", empty(), es, &|v, es| {
        array_value(v, es, &dependency_value)
    });
    let errs = LArray::<Obj>::from_obj(es);
    if errs.is_empty() {
        // A `LakefileConfig` (v4.37: `cacheServices` at 6).
        return Ok(Obj::new_ctor(
            0,
            [
                pkg_decl,
                dep_configs,
                empty(),
                target_decls,
                target_decl_map,
                LArray::from_vec(default_targets).into_obj(),
                cache_services,
                Obj::boxed(1),
                empty(),
                empty(),
                test_driver,
                lint_driver,
            ],
            0,
        )
        .finish());
    }
    decode_errors(log, &ictx, &errs)
}

/// The decode errors of a TOML file, each logged at its position (`errorWithLog <| errs.forM fun
/// {ref, msg} => logError <| mkErrorStringWithPos ictx.fileName pos msg`).
fn decode_errors<T>(log: &mut Log, ictx: &Obj, errs: &LArray<Obj>) -> Result<T, Failed> {
    let ic = ictx.ctor().expect("an InputContext");
    let (file_name, file_map) = (LString::cast_ref(ic.field(1)).clone(), ic.field(2).clone());
    error_with_log(log, |log| {
        for e in errs.iter() {
            let pos = option(syntax_get_pos(field(e, 0), 0))
                .unwrap_or_else(|| Nat::from_u64(0).into_obj());
            let pos = file_map_to_position(file_map.clone(), &pos);
            let msg = mk_error_string_with_pos(
                file_name.clone(),
                &pos,
                LString::cast_ref(field(e, 1)),
                &Obj::boxed(0),
                &Obj::boxed(0),
                Obj::boxed(0),
            );
            log.push(ERROR, msg.as_str());
        }
    })
}

lean_obj::import! {
    fn lake_mk_name_map(e: Obj) -> Obj = "l_Lean_mkNameMap";
    fn lake_name_map_insert(e: Obj, m: Obj, k: Name, v: Obj) -> Obj = "l_Lean_NameMap_insert";
    fn lake_name_map_find(e: Obj, m: &Obj, k: &Name) -> Obj = "l_Lean_NameMap_find_x3f";
}

/// The one-component name `` `s ``.
fn simple_name(s: &str) -> Name {
    Name::from_obj(crate::cli::encode_rt::name(s))
}

/// `Lake.Env.reservoirService lakeEnv` (private, v4.37): the Reservoir service of the
/// environment's API URL, named `reservoir` (`CacheServiceName.reservoir`, a one-field
/// structure: its string).
fn env_reservoir_service_o(env: &Obj) -> Obj {
    let api = LString::cast_ref(field(env, 3)).clone();
    crate::config::cache::reservoir_service(
        api,
        LOption::some(LString::new("reservoir").into_obj()),
    )
}

/// `Lake.Env.reservoirService lakeEnv` (private, v4.37).
#[lean_obj::lean_export("_private.Lake.Load.Toml.0.Lake.Env.reservoirService", boxed)]
pub fn env_reservoir_service(env: &Obj) -> Obj {
    env_reservoir_service_o(env)
}

/// `{config, defaultCacheService, defaultCacheUploadService?, cacheServices} : LoadedLakeConfig`.
fn loaded_lake_config(config: Obj, default: Obj, upload: LOption<Obj>, services: Obj) -> Obj {
    Obj::new_ctor(0, [config, default, upload.into_obj(), services], 0).finish()
}

/// `{name ↦ service}` added to a `CacheServiceMap` (`NameMap.insert`).
fn services_insert(services: Obj, name: &str, service: Obj) -> Obj {
    lake_name_map_insert(Obj::boxed(0), services, simple_name(name), service)
}

/// `LoadedLakeConfig.mkDefault lakeEnv` (private, v4.37): `{cacheServices, defaultCacheService}`,
/// the environment's Reservoir service the only one, under `reservoir`; `config` is `∅`
/// (`LakeConfig` has one field, `cache`, so at runtime it is its `CacheConfig`: `""`, `""` and
/// no services).
fn loaded_lake_config_mk_default_o(env: &Obj) -> Obj {
    let default = env_reservoir_service_o(env);
    // `NameMap.empty`: `mkNameMap`'s `box(1)` (`Impl.leaf`).
    let services = services_insert(
        lake_mk_name_map(Obj::boxed(0)),
        "reservoir",
        default.clone(),
    );
    let config = crate::config::lake_config::inst_inhabited_cache_config();
    loaded_lake_config(config, default, LOption::none(), services)
}

/// `LoadedLakeConfig.mkDefault lakeEnv` (private, v4.37).
#[lean_obj::lean_export("_private.Lake.Load.Toml.0.Lake.LoadedLakeConfig.mkDefault", boxed)]
pub fn loaded_lake_config_mk_default(env: &Obj) -> Obj {
    loaded_lake_config_mk_default_o(env)
}

/// `Lake.loadLakeConfigCore path lakeEnv` (private), a `LogIO` computation: the system Lake
/// configuration read and decoded (the generated `LakeConfig.decodeToml`, spec 016; v4.37 decodes
/// its cache services into a `CacheServiceMap` there), the default and upload services chosen,
/// and the environment's Reservoir service added unless one is named `reservoir`.
#[lean_obj::lean_export("_private.Lake.Load.Toml.0.Lake.loadLakeConfigCore", world, boxed)]
pub fn load_lake_config_core(path: Obj, env: &Obj, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = load_lake_config_core_go(path, env, &mut log);
    log.finish(r)
}

fn load_lake_config_core_go(path: Obj, env: &Obj, log: &mut Log) -> Result<Obj, Failed> {
    let path = FilePath::from_obj(path);
    let input = log.io(read_file(&path))?;
    let end_pos = Nat::from_u64(input.as_str().len() as u64).into_obj();
    // `path.toString`: a `FilePath` is its string.
    let file_name = LString::cast_ref(path.as_obj()).clone();
    let ictx = mk_input_context(input, file_name, 1, end_pos, Obj::boxed(0));
    let r = load_toml(ictx.clone());
    let rc = r.ctor().expect("an EStateM.Result");
    if rc.tag() != 0 {
        let msgs = list_items(message_log_to_list(rc.field(0)));
        return error_with_log(log, |log| {
            for m in msgs {
                let s = message_to_string(m, 0);
                log.push(ERROR, s.as_str());
            }
        });
    }
    let table = rc.field(0).clone();
    let (config, es) = decoded(crate::config::encoding::lake_config_decode_toml(
        table,
        LArray::new(),
    ));
    let errs = LArray::<Obj>::from_obj(es);
    if !errs.is_empty() {
        return decode_errors(log, &ictx, &errs);
    }
    let services = field(&config, 2).clone();
    let default_reservoir_service = env_reservoir_service_o(env);
    let find = |services: &Obj, n: &str| {
        option(lake_name_map_find(Obj::boxed(0), services, &simple_name(n)))
    };
    let default_name = LString::cast_ref(field(&config, 0)).clone();
    let default_cache_service = if default_name.as_str().is_empty() {
        find(&services, "reservoir").unwrap_or_else(|| default_reservoir_service.clone())
    } else {
        match find(&services, default_name.as_str()) {
            Some(s) => s,
            None => {
                return Err(log.error(&format!(
                    "the configured default cache service `{}` is not defined; please add a `cache.service` with that name",
                    default_name.as_str()
                )));
            }
        }
    };
    let upload_name = LString::cast_ref(field(&config, 1)).clone();
    let upload = if upload_name.as_str().is_empty() {
        LOption::none()
    } else {
        match find(&services, upload_name.as_str()) {
            Some(s) => LOption::some(s),
            None => {
                return Err(log.error(&format!(
                    "the configured default cache upload service `{}` is not defined; please add a `cache.service` with that name",
                    upload_name.as_str()
                )));
            }
        }
    };
    let services = if find(&services, "reservoir").is_some() {
        services
    } else {
        services_insert(services, "reservoir", default_reservoir_service)
    };
    Ok(loaded_lake_config(
        config,
        default_cache_service,
        upload,
        services,
    ))
}

// ----- Cache service decoders (v4.37): a `cache_service` table is an S3 or Reservoir service
// configuration (both parametric in the service's name), a `CacheServiceMap` an array of them.

/// `t.decode k ref` (`EDecodeM`): the key's value decoded (`decodeKeyval`), a missing key the
/// error "missing required key: <k>" at `ref`.
fn table_decode(t: &Obj, k: &Obj, r: &Obj, es: Obj, dec: &dyn Fn(Obj, Obj) -> Obj) -> Obj {
    match table_find(t, k) {
        None => throw_at(
            r.clone(),
            &format!("missing required key: {}", pp_key(k.clone()).as_str()),
            es,
        ),
        Some(v) => decode_keyval(k, v, es, dec),
    }
}

/// `CacheService.decodeTomlCore`'s `validateUrl name key url` (`DecodeM`): an empty URL is the
/// error "cache service `{name}` is missing required key `{key}`" at `ref` (the URL kept); else
/// the URL without one trailing `/`.
fn validate_url(name: &str, key: &str, url: &LString, r: &Obj, es: Obj) -> (LString, Obj) {
    let s = url.as_str();
    if s.is_empty() {
        let msg = format!("cache service `{name}` is missing required key `{key}`");
        return (url.clone(), log_decode_error_at(es, r.clone(), &msg));
    }
    match s.strip_suffix('/') {
        Some(t) => (LString::new(t), es),
        None => (url.clone(), es),
    }
}

/// `Lake.CacheService.decodeTomlCore name t ref` (v4.37): the service a `cache_service` table
/// describes, of the kind its `type` names (else its required `kind`): a Reservoir service of its
/// `apiEndpoint`, or an S3 download service of its `artifactEndpoint`, `revisionEndpoint` and
/// `hasPackageScopes`, named `name`. The configuration's decode errors and empty endpoints fail
/// it (`ensureDecode`: errors from before included).
fn cache_service_decode_toml_core_o(name: LString, t: Obj, r: Obj, es: Obj) -> Obj {
    // `(← t.decode? `type).getDM do t.decode `kind ref`
    let (kind, es) = match bind(table_decode_opt(
        &t,
        &name_lit("type"),
        es,
        &cache_service_kind_decode_toml_o,
    )) {
        Err(e) => return e,
        Ok((k, es)) => match LOption::<Obj>::cast_ref(&k).get() {
            Some(k) => (k.clone(), es),
            None => match bind(table_decode(
                &t,
                &name_lit("kind"),
                &r,
                es,
                &cache_service_kind_decode_toml_o,
            )) {
                Err(e) => return e,
                Ok(p) => p,
            },
        },
    };
    let service_name = || LOption::some(name.clone().into_obj());
    let name_obj = name.clone().into_obj();
    // `CacheServiceKind`: 0 `reservoir`, 1 `s3`.
    if kind.unbox() == Some(0) {
        let (cfg, es) = decoded(
            crate::config::encoding::cache_service_reservoir_config_decode_toml(
                &name_obj,
                t,
                LArray::from_obj(es),
            ),
        );
        // A `CacheServiceReservoirConfig` is its `apiEndpoint`.
        let (api, es) = validate_url(
            name.as_str(),
            "apiEndpoint",
            LString::cast_ref(&cfg),
            &r,
            es,
        );
        ensure(
            crate::config::cache::reservoir_service(api, service_name()),
            es,
        )
    } else {
        let (cfg, es) = decoded(
            crate::config::encoding::cache_service_s3_config_decode_toml(
                &name_obj,
                t,
                LArray::from_obj(es),
            ),
        );
        let c = cfg.ctor().expect("a CacheServiceS3Config");
        let (art, es) = validate_url(
            name.as_str(),
            "artifactEndpoint",
            LString::cast_ref(c.field(0)),
            &r,
            es,
        );
        let (rev, es) = validate_url(
            name.as_str(),
            "revisionEndpoint",
            LString::cast_ref(c.field(1)),
            &r,
            es,
        );
        let scopes = c.u8(0) != 0;
        ensure(
            crate::config::cache::download_service(art, rev, service_name(), scopes),
            es,
        )
    }
}

/// `Lake.CacheService.decodeTomlCore name t ref` (v4.37).
#[lean_obj::lean_export("Lake.CacheService.decodeTomlCore")]
pub fn cache_service_decode_toml_core(name: LString, t: Obj, r: Syntax, es: Es) -> Res<Obj> {
    res(cache_service_decode_toml_core_o(
        name,
        t,
        r.into_obj(),
        es.into_obj(),
    ))
}

/// `Lake.CacheService.decodeToml t ref` (v4.37): the table's required `name`, then its service.
fn cache_service_decode_toml_o(t: Obj, r: Obj, es: Obj) -> Obj {
    match bind(table_decode(&t, &name_lit("name"), &r, es, &decode_string)) {
        Err(e) => e,
        Ok((name, es)) => cache_service_decode_toml_core_o(LString::from_obj(name), t, r, es),
    }
}

/// `Lake.CacheService.decodeToml t ref` (v4.37).
#[lean_obj::lean_export("Lake.CacheService.decodeToml")]
pub fn cache_service_decode_toml(t: Obj, r: Syntax, es: Es) -> Res<Obj> {
    res(cache_service_decode_toml_o(t, r.into_obj(), es.into_obj()))
}

/// `instance : DecodeToml CacheService`'s method (`instDecodeTomlCacheService._lam_0`, v4.37):
/// the value's table decoded at the value.
fn cache_service_value(v: Obj, es: Obj) -> Obj {
    let r = value_ref(&v);
    match bind(decode_table(v, es)) {
        Ok((t, es)) => cache_service_decode_toml_o(t, r, es),
        Err(e) => e,
    }
}

/// `Lake.instDecodeTomlCacheService._lam_0 v` (v4.37).
#[lean_obj::lean_export("Lake.instDecodeTomlCacheService._lam_0")]
pub fn inst_decode_toml_cache_service_lam_0(v: Obj, es: Es) -> Res<Obj> {
    res(cache_service_value(v, es.into_obj()))
}

/// `Lake.CacheServiceMap.decodeToml v` (v4.37): an array of `cache_service` tables, each one's
/// service under its `name` (a later one of the same name replaces it); a table that fails is
/// left out with its errors kept, and then the whole fails (`ensureDecode`).
fn cache_service_map_decode_toml_o(v: Obj, es: Obj) -> Obj {
    let (vs, mut es) = match bind(decode_value_array(v, es)) {
        Err(e) => return e,
        Ok(p) => p,
    };
    // `∅`: `mkNameMap`'s `box(1)`.
    let mut map = lake_mk_name_map(Obj::boxed(0));
    for v in LArray::<Obj>::cast_ref(&vs).iter() {
        let r = value_ref(v);
        let step = match bind(decode_table(v.clone(), es)) {
            Err(e) => Err(e),
            Ok((t, es)) => {
                match bind(table_decode(&t, &name_lit("name"), &r, es, &decode_string)) {
                    Err(e) => Err(e),
                    Ok((name, es)) => {
                        let name = LString::from_obj(name);
                        match bind(cache_service_decode_toml_core_o(name.clone(), t, r, es)) {
                            Err(e) => Err(e),
                            Ok((service, es)) => {
                                Ok((services_insert(map.clone(), name.as_str(), service), es))
                            }
                        }
                    }
                }
            }
        };
        // not a Lean exception: a TOML decoding's result, its errors the decode errors
        match step {
            Ok((m, e)) => {
                map = m;
                es = e;
            }
            // `tryDecodeD map`: the map as it was, the errors kept.
            Err(e) => es = errors_of(&e),
        }
    }
    ensure(map, es)
}

/// `Lake.CacheServiceMap.decodeToml v` (v4.37).
#[lean_obj::lean_export("Lake.CacheServiceMap.decodeToml")]
pub fn cache_service_map_decode_toml(v: Obj, es: Es) -> Res<Obj> {
    res(cache_service_map_decode_toml_o(v, es.into_obj()))
}

lean_obj::import! {
    pap fn s3_config_decode_toml_pap(name: Obj) -> lean_obj::closure::Closure = "l_Lake_CacheServiceS3Config_decodeToml___boxed" / 3;
    pap fn reservoir_config_decode_toml_pap(name: Obj) -> lean_obj::closure::Closure = "l_Lake_CacheServiceReservoirConfig_decodeToml___boxed" / 3;
    pap fn decode_table_value_pap(alpha: Obj, decode: Obj) -> lean_obj::closure::Closure = "l_Lake_decodeTableValue" / 4;
}

/// `Lake.CacheServiceS3Config.instDecodeToml name` (v4.37): its decoder of a table value.
#[lean_obj::lean_export("Lake.CacheServiceS3Config.instDecodeToml")]
pub fn cache_service_s3_config_inst_decode_toml(name: Obj) -> Obj {
    let dec = s3_config_decode_toml_pap(name).into_obj();
    decode_table_value_pap(Obj::boxed(0), dec).into_obj()
}

/// `Lake.CacheServiceReservoirConfig.instDecodeToml name` (v4.37): its decoder of a table value.
#[lean_obj::lean_export("Lake.CacheServiceReservoirConfig.instDecodeToml")]
pub fn cache_service_reservoir_config_inst_decode_toml(name: Obj) -> Obj {
    let dec = reservoir_config_decode_toml_pap(name).into_obj();
    decode_table_value_pap(Obj::boxed(0), dec).into_obj()
}

// ----- The ports' typed signatures

type Es = LArray<Obj>;
type Res<T> = lean_types::init::prelude::Result<Obj, Es, T>;
type LeanOpt = lean_types::lean::util::lean_options::LeanOption;
type LeanOptValue = lean_types::lean::util::lean_options::LeanOptionValue;
type Name = lean_types::init::prelude::Name;
type Syntax = lean_types::init::prelude::Syntax;

fn res<T: Value>(r: Obj) -> Res<T> {
    Res::<T>::from_obj(r)
}

/// `Lake.Glob.ofString? v`.
#[lean_obj::lean_export("Lake.Glob.ofString?")]
pub fn glob_of_string_q(v: LString) -> LOption<Obj> {
    LOption::<Obj>::from_obj(glob_of_string_q_o(v))
}

/// `Lake.Glob.decodeToml v`.
#[lean_obj::lean_export("Lake.Glob.decodeToml")]
pub fn glob_decode_toml(v: Obj, es: Es) -> Res<Obj> {
    res(glob_decode_toml_o(v, es.into_obj()))
}

/// `Lake.BuildType.decodeToml v`.
#[lean_obj::lean_export("Lake.BuildType.decodeToml")]
pub fn build_type_decode_toml(v: Obj, es: Es) -> Res<Obj> {
    res(build_type_decode_toml_o(v, es.into_obj()))
}

/// `Lake.Backend.decodeToml v`.
#[lean_obj::lean_export("Lake.Backend.decodeToml")]
pub fn backend_decode_toml(v: Obj, es: Es) -> Res<Obj> {
    res(backend_decode_toml_o(v, es.into_obj()))
}

/// `Lake.CacheServiceKind.decodeToml v`.
#[lean_obj::lean_export("Lake.CacheServiceKind.decodeToml")]
pub fn cache_service_kind_decode_toml(v: Obj, es: Es) -> Res<Obj> {
    res(cache_service_kind_decode_toml_o(v, es.into_obj()))
}

/// `Lake.StdVer.decodeToml v`.
#[lean_obj::lean_export("Lake.StdVer.decodeToml")]
pub fn std_ver_decode_toml(v: Obj, es: Es) -> Res<Obj> {
    res(std_ver_decode_toml_o(v, es.into_obj()))
}

/// `Lake.PartialBuildKey.decodeToml v`.
#[lean_obj::lean_export("Lake.PartialBuildKey.decodeToml")]
pub fn partial_build_key_decode_toml(v: Obj, es: Es) -> Res<Obj> {
    res(partial_build_key_decode_toml_o(v, es.into_obj()))
}

/// `Lake.InputVer.decodeToml v`.
#[lean_obj::lean_export("Lake.InputVer.decodeToml")]
pub fn input_ver_decode_toml(v: Obj, es: Es) -> Res<Obj> {
    res(input_ver_decode_toml_o(v, es.into_obj()))
}

/// `Lake.LeanOptionValue.decodeToml v`.
#[lean_obj::lean_export("Lake.LeanOptionValue.decodeToml")]
pub fn lean_option_value_decode_toml(v: Obj, es: Es) -> Res<LeanOptValue> {
    res(lean_option_value_decode_toml_o(v, es.into_obj()))
}

/// `Lake.LeanOption.decodeToml v`.
#[lean_obj::lean_export("Lake.LeanOption.decodeToml")]
pub fn lean_option_decode_toml(v: Obj, es: Es) -> Res<LeanOpt> {
    res(lean_option_decode_toml_o(v, es.into_obj()))
}

/// `Lake.decodeLeanOptionsAux v k vs`.
#[lean_obj::lean_export("Lake.decodeLeanOptionsAux")]
pub fn decode_lean_options_aux(v: Obj, k: Name, vs: Obj, es: Es) -> Res<LArray<LeanOpt>> {
    res(decode_lean_options_aux_o(
        v,
        k.into_obj(),
        vs,
        es.into_obj(),
    ))
}

/// `Lake.decodeLeanOptions v`.
#[lean_obj::lean_export("Lake.decodeLeanOptions")]
pub fn decode_lean_options(v: Obj, es: Es) -> Res<LArray<LeanOpt>> {
    res(decode_lean_options_o(v, es.into_obj()))
}

/// `Lake.StrPatDescr.decodeToml v`.
#[lean_obj::lean_export("Lake.StrPatDescr.decodeToml")]
pub fn str_pat_descr_decode_toml(v: Obj, es: Es) -> Res<Obj> {
    res(str_pat_descr_decode_toml_o(v, es.into_obj()))
}

/// `Lake.PathPatDescr.decodeToml v`.
#[lean_obj::lean_export("Lake.PathPatDescr.decodeToml")]
pub fn path_pat_descr_decode_toml(v: Obj, es: Es) -> Res<Obj> {
    res(path_pat_descr_decode_toml_o(v, es.into_obj()))
}

/// `Lake.decodeRoots t v cfg` (`DecodeM`, never failing).
#[lean_obj::lean_export("Lake.decodeRoots")]
pub fn decode_roots(
    _n: lean_types::init::prelude::Name,
    t: Obj,
    v: Obj,
    cfg: Obj,
    es: Es,
) -> Res<Obj> {
    res(decode_roots_o(&t, v, cfg, es.into_obj()))
}

/// `Lake.decodeFacets kind val`.
#[lean_obj::lean_export("Lake.decodeFacets")]
pub fn decode_facets(kind: Name, val: Obj, es: Es) -> Res<LArray<Name>> {
    res(decode_facets_o(kind.into_obj(), val, es.into_obj()))
}

/// `Lake.DependencySrc.decodeToml t ref`.
#[lean_obj::lean_export("Lake.DependencySrc.decodeToml")]
pub fn dependency_src_decode_toml(t: Obj, r: Syntax, es: Es) -> Res<Obj> {
    res(dependency_src_decode_toml_o(t, r.into_obj(), es.into_obj()))
}

/// `Lake.Dependency.decodeToml t ref`.
#[lean_obj::lean_export("Lake.Dependency.decodeToml")]
pub fn dependency_decode_toml(t: Obj, r: Syntax, es: Es) -> Res<Obj> {
    res(dependency_decode_toml_o(t, r.into_obj(), es.into_obj()))
}

// ----- The system configuration loader

lean_obj::import! {
    /// `System.FilePath.pathExists`
    fn path_exists(p: &FilePath) -> u8 = "l_System_FilePath_pathExists";
}

/// `Lake.loadLakeConfig lakeEnv`, a `LogIO` computation: the system configuration file
/// (`lakeEnv.lakeConfig?`) when it exists, else the defaults.
#[lean_obj::lean_export("Lake.loadLakeConfig", world, boxed)]
pub fn load_lake_config(env: Obj, log: Obj) -> Obj {
    let path = option(field(&env, 10).clone());
    match path {
        Some(p) if path_exists(FilePath::cast_ref(&p)) != 0 => load_lake_config_core(p, &env, log),
        _ => ok(loaded_lake_config_mk_default(&env), log),
    }
}

// ----- the `DecodeToml` instances over the decoders (from build, Dec 10) -----

lean_obj::import! {
    pap fn decode_array_or_singleton_pap(alpha: Obj, inst: Obj) -> lean_obj::closure::Closure =
        "l_Lake_Toml_Value_decodeArrayOrSingleton" / 4;
    pap fn path_pat_descr_decode_toml_pap() -> lean_obj::closure::Closure = "l_Lake_PathPatDescr_decodeToml" / 2;
}

/// A `DecodeToml` instance (one field: its `decode`, a function of the value and the error array).
fn decoder(f: fn(Obj, Obj) -> Obj) -> Obj {
    lean_obj::closure::Closure::from_fn_with(vec![], 2, move |_, args| {
        f(args[0].clone(), args[1].clone())
    })
    .into_obj()
}

/// `instance : DecodeToml Glob := ⟨Glob.decodeToml⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlGlob", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_glob() -> Obj {
    decoder(glob_decode_toml_o)
}

/// `instance : DecodeToml (Array Glob) := ⟨Value.decodeArrayOrSingleton⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlArrayGlob", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_array_glob() -> Obj {
    decode_array_or_singleton_pap(Obj::boxed(0), inst_decode_toml_glob()).into_obj()
}

/// `instance : DecodeToml LeanOptionValue := ⟨LeanOptionValue.decodeToml⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlLeanOptionValue", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_lean_option_value() -> Obj {
    decoder(lean_option_value_decode_toml_o)
}

/// `instance : DecodeToml LeanOption := ⟨LeanOption.decodeToml⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlLeanOption", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_lean_option() -> Obj {
    decoder(lean_option_decode_toml_o)
}

/// `instance : DecodeToml BuildType := ⟨BuildType.decodeToml⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlBuildType", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_build_type() -> Obj {
    decoder(build_type_decode_toml_o)
}

/// `instance : DecodeToml Backend := ⟨Backend.decodeToml⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlBackend", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_backend() -> Obj {
    decoder(backend_decode_toml_o)
}

/// `instance : DecodeToml (Array LeanOption) := ⟨decodeLeanOptions⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlArrayLeanOption", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_array_lean_option() -> Obj {
    decoder(decode_lean_options_o)
}

/// `instance : DecodeToml StdVer := ⟨StdVer.decodeToml⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlStdVer", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_std_ver() -> Obj {
    decoder(std_ver_decode_toml_o)
}

/// `instance : DecodeToml StrPatDescr := ⟨StrPatDescr.decodeToml⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlStrPatDescr", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_str_pat_descr() -> Obj {
    decoder(str_pat_descr_decode_toml_o)
}

/// `instance : DecodeToml PathPatDescr := ⟨PathPatDescr.decodeToml⟩` (the decoder compiled).
#[lean_obj::lean_export("Lake.instDecodeTomlPathPatDescr", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_path_pat_descr() -> Obj {
    path_pat_descr_decode_toml_pap().into_obj()
}

/// `instance : DecodeToml PartialBuildKey := ⟨PartialBuildKey.decodeToml⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlPartialBuildKey", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_partial_build_key() -> Obj {
    decoder(partial_build_key_decode_toml_o)
}

/// `instance : DecodeToml DependencySrc`: the value's table decoded at its position.
#[lean_obj::lean_export("Lake.instDecodeTomlDependencySrc", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_dependency_src() -> Obj {
    decoder(dependency_src_value)
}

/// `instance : DecodeToml InputVer := ⟨InputVer.decodeToml⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlInputVer", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_input_ver() -> Obj {
    decoder(input_ver_decode_toml_o)
}

/// `instance : DecodeToml Dependency`: the value's table decoded at its position.
#[lean_obj::lean_export("Lake.instDecodeTomlDependency", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_dependency() -> Obj {
    decoder(dependency_value)
}

/// `instance : DecodeToml CacheServiceKind := ⟨CacheServiceKind.decodeToml⟩`.
#[lean_obj::lean_export("Lake.instDecodeTomlCacheServiceKind", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_cache_service_kind() -> Obj {
    decoder(cache_service_kind_decode_toml_o)
}

/// `instance : DecodeToml CacheService := ⟨fun v => do CacheService.decodeToml (← v.decodeTable)
/// v.ref⟩` (v4.37).
#[lean_obj::lean_export("Lake.instDecodeTomlCacheService", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_cache_service() -> Obj {
    decoder(cache_service_value)
}

/// `instance : DecodeToml CacheServiceMap := ⟨CacheServiceMap.decodeToml⟩` (v4.37).
#[lean_obj::lean_export("Lake.instDecodeTomlCacheServiceMap", module = "Lake.Load.Toml")]
pub fn inst_decode_toml_cache_service_map() -> Obj {
    decoder(cache_service_map_decode_toml_o)
}

// ----- What the generated configuration decoders (`gen/decoders.rs`, the generated constants'
// `ConfigTomlInfo`s) call by symbol: the field decoder, the instances it is built from.

lean_obj::import! {
    /// `Lake.decodeFieldCore` as a closure (its boxed form): the universe-erased `α` and `σ`, the
    /// field's name, decoder and `ConfigField` fixed.
    pap fn decode_field_core_pap(a: Obj, s: Obj, name: Obj, decode: Obj, field: Obj) -> lean_obj::closure::Closure = "l_Lake_decodeFieldCore___boxed" / 9;
    /// `Lake.decodeFacets kind` as a closure.
    pap fn decode_facets_pap(kind: Obj) -> lean_obj::closure::Closure = "l_Lake_decodeFacets" / 3;
    /// `Lake.decodeVersionTags` as a closure.
    pap fn decode_version_tags_pap() -> lean_obj::closure::Closure = "l_Lake_decodeVersionTags" / 2;
    /// `Lake.decodeRoots n` as a closure.
    pap fn decode_roots_pap(n: Obj) -> lean_obj::closure::Closure = "l_Lake_decodeRoots" / 5;
    /// `instDecodeTomlOption`'s decoder, `(some <$> decodeToml ·)`, over the element's instance.
    pap fn decode_toml_option_lam(inst: Obj) -> lean_obj::closure::Closure = "l_Lake_instDecodeTomlOption___redArg___lam__0" / 3;
    /// `instDecodeTomlTarget`'s decoder, `(Target.mk <$> PartialBuildKey.decodeToml ·)`.
    pap fn decode_toml_target_lam() -> lean_obj::closure::Closure = "l_Lake_instDecodeTomlTarget___redArg___lam__0" / 2;
    /// `instDecodeTomlPatternOfIsPattern`'s decoder, `Pattern.decodeToml`, over its instances
    /// ([`inst_decode_toml_pattern_lam`]).
    pap fn decode_toml_pattern_lam(is_pattern: Obj, decode: Obj) -> lean_obj::closure::Closure = "l_Lake_instDecodeTomlPatternOfIsPattern___redArg___lam__0" / 4;
    /// `PatternDescr.decodeToml`'s decoder of patterns, `Pattern.decodeToml` with no presets, over
    /// its instances ([`inst_decode_toml_pattern_lam`]).
    pap fn pattern_decoder_pap(is_pattern: Obj, decode: Obj) -> lean_obj::closure::Closure = "l_Lake_PatternDescr_decodeToml___redArg___lam__0" / 4;
    /// `Pattern.ofDescr descr`'s filter, `(descr =~ ·)` ([`pattern_of_descr_filter`]).
    pap fn pattern_filter_pap(is_pattern: Obj, descr: Obj) -> lean_obj::closure::Closure = "l_Lake_Pattern_decodeToml___redArg___lam__0___boxed" / 3;
    /// `Lake.Toml.Value.decodeArray dec` as a decoder.
    pap fn decode_array_pap(a: Obj, dec: Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeArray" / 4;
    /// `Lake.Toml.Value.decodeName` as a decoder.
    pap fn decode_name_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeName" / 2;
}

// ----- Pattern decoding (Lake/Load/Toml.lean: `Pattern.decodeToml`, `PatternDescr.decodeToml`),
// generic over the pattern's `IsPattern` and `DecodeToml` instances.

/// `Pattern.ofDescr descr` (Lake/Config/Pattern.lean): `{filter := (descr =~ ·), descr? := descr}`.
fn pattern_of_descr(is_pattern: Obj, descr: Obj) -> Obj {
    let filter = pattern_filter_pap(is_pattern, descr.clone()).into_obj();
    let some = Obj::new_ctor(1, [descr], 0).finish();
    Obj::new_ctor(0, [filter, Obj::boxed(0), some], 0).finish()
}

/// `Lake.Pattern.decodeToml._redArg._lam_0 isPat descr val`: `Pattern.ofDescr descr`'s filter,
/// `descr =~ val`.
#[lean_obj::lean_export("Lake.Pattern.decodeToml._redArg._lam_0", boxed)]
pub fn pattern_of_descr_filter(is_pattern: Obj, descr: Obj, val: Obj) -> u8 {
    crate::config::pattern::pattern_descr_matches(is_pattern, val, descr) as u8
}

/// `Lake.Pattern.decodeToml v presets` (`_redArg`, its instances first): `*` is `Pattern.star`, a
/// table with a `preset` key one of `presets` (an unknown one is an error at the table),
/// anything else a description (`PatternDescr.decodeToml`) as a pattern.
#[lean_obj::lean_export("Lake.Pattern.decodeToml._redArg", boxed)]
pub fn pattern_decode_toml_red_arg(
    is_pattern: Obj,
    decode: Obj,
    v: Obj,
    presets: &Obj,
    es: Obj,
) -> Obj {
    let c = v.ctor().expect("a TOML value");
    match c.tag() {
        0 if LString::cast_ref(c.field(1)).as_str() == "*" => {
            ok(crate::config::pattern::pattern_star_red_arg(), es)
        }
        6 => {
            let r = c.field(0).clone();
            let t = c.field(1).clone();
            let preset = crate::toml::decode::table_decode_q(
                decode_name_pap().into_obj(),
                t,
                crate::util::insts::dotted("preset"),
                LArray::<Obj>::from_obj(es),
            )
            .into_obj();
            match bind(preset) {
                Ok((name, es)) => match LOption::<Name>::from_obj(name).get() {
                    Some(name) => {
                        match slean_lean::data::data::name_map::basic::name_map_find_q(
                            presets, name,
                        )
                        .get()
                        {
                            Some(p) => ok(p.clone(), es),
                            None => {
                                let shown = slean_init::core_data::init::data::to_string::name::name_to_string(
                                    name.clone(),
                                    true,
                                );
                                let msg = format!("unknown preset '{}'", shown.as_str());
                                crate::toml::decode::throw_decode_error_at_red_arg(
                                    r,
                                    LString::new(&msg).into_obj(),
                                    es,
                                )
                            }
                        }
                    }
                    None => pattern_of_descr_result(is_pattern, decode, v, es),
                },
                Err(e) => e,
            }
        }
        _ => pattern_of_descr_result(is_pattern, decode, v, es),
    }
}

/// `.ofDescr <$> decodeToml v`: a description decoded as a pattern.
fn pattern_of_descr_result(is_pattern: Obj, decode: Obj, v: Obj, es: Obj) -> Obj {
    match bind(pattern_descr_decode_toml_red_arg(
        is_pattern.clone(),
        decode,
        v,
        es,
    )) {
        Ok((descr, es)) => ok(pattern_of_descr(is_pattern, descr), es),
        Err(e) => e,
    }
}

/// `Lake.PatternDescr.decodeToml v` (`_redArg`, its instances first): a table's `not`, `any` or
/// `all` key (patterns, decoded by `Pattern.decodeToml` with no presets), else the underlying
/// description (`coe`, the element's decoder).
#[lean_obj::lean_export("Lake.PatternDescr.decodeToml._redArg")]
pub fn pattern_descr_decode_toml_red_arg(is_pattern: Obj, decode: Obj, v: Obj, es: Obj) -> Obj {
    let c = v.ctor().expect("a TOML value");
    let mut es = es;
    if c.tag() == 6 {
        let t = c.field(1).clone();
        let patterns = pattern_decoder_pap(is_pattern, decode.clone()).into_obj();
        let arrays = decode_array_pap(Obj::boxed(0), patterns.clone()).into_obj();
        // PatternDescr's constructors: not 0, all 1, any 2, coe 3.
        for (key, dec, tag) in [
            ("not", patterns, 0u8),
            ("any", arrays.clone(), 2),
            ("all", arrays, 1),
        ] {
            let r = crate::toml::decode::table_decode_q(
                dec,
                t.clone(),
                crate::util::insts::dotted(key),
                LArray::<Obj>::from_obj(es),
            )
            .into_obj();
            match bind(r) {
                Ok((found, es2)) => match LOption::<Obj>::from_obj(found).get() {
                    Some(p) => return ok(Obj::new_ctor(tag, [p.clone()], 0).finish(), es2),
                    None => es = es2,
                },
                Err(e) => return e,
            }
        }
    }
    match bind(lean_obj::closure::Closure::from_obj(decode).apply2(v, es)) {
        Ok((b, es)) => ok(Obj::new_ctor(3, [b], 0).finish(), es),
        Err(e) => e,
    }
}

/// `Lake.PatternDescr.decodeToml._redArg._lam_0` and `instDecodeTomlPatternOfIsPattern`'s decoder:
/// `Pattern.decodeToml v` with no presets.
#[lean_obj::lean_export("Lake.PatternDescr.decodeToml._redArg._lam_0")]
#[lean_obj::lean_export("Lake.instDecodeTomlPatternOfIsPattern._redArg._lam_0")]
pub fn inst_decode_toml_pattern_lam(is_pattern: Obj, decode: Obj, v: Obj, es: Obj) -> Obj {
    pattern_decode_toml_red_arg(is_pattern, decode, v, &Obj::boxed(1), es)
}

/// `Lake.decodeFieldCore name decode t val cfg` (`DecodeM σ`): `decode val`, then on success the
/// configuration with the field set to its value (`field.set`), on failure the configuration
/// unchanged (the errors kept).
#[lean_obj::lean_export("Lake.decodeFieldCore", erased = [0, 1], boxed, red_arg(x3, x4, x6, x7, x8))]
pub fn decode_field_core(
    _name: &Name,
    decode: Obj,
    field: Obj,
    _t: &Obj,
    val: Obj,
    cfg: Obj,
    es: Es,
) -> Res<Obj> {
    let r = lean_obj::closure::Closure::from_obj(decode).apply2(val, es.into_obj());
    res(match bind(r) {
        Ok((a, es)) => {
            let set = lean_obj::closure::Closure::from_obj(field_of(&field, 1));
            ok(set.apply2(a, cfg), es)
        }
        Err(e) => ok(cfg, errors_of(&e)),
    })
}

/// Field `i` of a constructor object, retained.
fn field_of(o: &Obj, i: usize) -> Obj {
    field(o, i).clone()
}

/// `Lake.decodeTableValue decode v` (`EDecodeM α`): `ensureDecode <| decode (← v.decodeTable)`.
#[lean_obj::lean_export("Lake.decodeTableValue", erased = [0], red_arg(x1, x2, x3))]
pub fn decode_table_value(decode: Obj, v: Obj, es: Es) -> Res<Obj> {
    res(match bind(decode_table(v, es.into_obj())) {
        Ok((t, es)) => {
            let r = lean_obj::closure::Closure::from_obj(decode).apply2(t, es);
            let (a, es) = bind(r).expect("a `DecodeM` computation never fails");
            ensure(a, es)
        }
        Err(e) => e,
    })
}

/// `Lake.instDecodeTomlOption` (`⟨(some <$> decodeToml ·)⟩`): the decoder closed over the
/// element's.
#[lean_obj::lean_export("Lake.instDecodeTomlOption", erased = [0], red_arg(x1))]
pub fn inst_decode_toml_option(inst: Obj) -> Obj {
    decode_toml_option_lam(inst).into_obj()
}

/// `Lake.instDecodeTomlTarget` (`⟨(Target.mk <$> PartialBuildKey.decodeToml ·)⟩`).
#[lean_obj::lean_export("Lake.instDecodeTomlTarget", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_decode_toml_target() -> Obj {
    decode_toml_target_lam().into_obj()
}

/// `Lake.instDecodeTomlPatternOfIsPattern` (`⟨Pattern.decodeToml⟩`): the decoder closed over the
/// `IsPattern` and element instances.
#[lean_obj::lean_export("Lake.instDecodeTomlPatternOfIsPattern", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_decode_toml_pattern_of_is_pattern(is_pattern: Obj, decode: Obj) -> Obj {
    decode_toml_pattern_lam(is_pattern, decode).into_obj()
}

/// `Lake.decodeVersionTags v`: `Pattern.decodeToml (presets := versionTagPresets) v`, a string
/// pattern (`StrPat`: `StrPatDescr`'s instances).
#[lean_obj::lean_export("Lake.decodeVersionTags")]
pub fn decode_version_tags(v: Obj, es: Es) -> Res<Obj> {
    res(pattern_decode_toml_red_arg(
        crate::config::pattern::inst_is_pattern_str_pat_descr_string(),
        inst_decode_toml_str_pat_descr(),
        v,
        &crate::config::pattern::version_tag_presets(),
        es.into_obj(),
    ))
}

/// `Lake.instDecodeFieldPackageConfigMkStr1 p n`, the `versionTags` field's decoder:
/// `decodeFieldCore `versionTags decodeVersionTags`, built once.
#[lean_obj::lean_export(
    "Lake.instDecodeFieldPackageConfigMkStr1",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn inst_decode_field_package_config_version_tags(_p: &Name, _n: &Name) -> Obj {
    static DECODE: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        decode_field_core_pap(
            Obj::boxed(0),
            Obj::boxed(0),
            name_lit("versionTags"),
            decode_version_tags_pap().into_obj(),
            crate::config::package_config::version_tags_proj_red_arg(),
        )
        .into_obj()
    });
    DECODE.get().clone()
}

/// `Lake.instDecodeFieldLeanLibConfigMkStr1 n`, the `defaultFacets` field's decoder:
/// `decodeFieldCore `defaultFacets (decodeFacets LeanLib.facetKind)`, built once.
#[lean_obj::lean_export(
    "Lake.instDecodeFieldLeanLibConfigMkStr1",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn inst_decode_field_lean_lib_config_default_facets(_n: &Name) -> Obj {
    static DECODE: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        decode_field_core_pap(
            Obj::boxed(0),
            Obj::boxed(0),
            name_lit("defaultFacets"),
            decode_facets_pap(name_lit("lean_lib")).into_obj(),
            crate::config::lean_lib_config::default_facets_proj(),
        )
        .into_obj()
    });
    DECODE.get().clone()
}

/// `Lake.instDecodeFieldLeanLibConfigMkStr1_1 n`, the `roots` field's decoder: `⟨decodeRoots⟩`.
#[lean_obj::lean_export("Lake.instDecodeFieldLeanLibConfigMkStr1_1")]
pub fn inst_decode_field_lean_lib_config_roots(n: Name) -> Obj {
    decode_roots_pap(n.into_obj()).into_obj()
}

/// `instance [DecodeToml α] : DecodeToml (Option α) := ⟨(some <$> decodeToml ·)⟩`'s method
/// (Lake/Load/Toml.lean; `instDecodeTomlOption._redArg._lam_0`): `α`'s decoder (the instance is
/// its one method) run on the value, a success's value under `some` (`EStateM.Result.ok` is
/// constructor 0: the value, then the errors).
#[lean_obj::lean_export("Lake.instDecodeTomlOption._redArg._lam_0")]
pub fn inst_decode_toml_option_lam_0(decode: Obj, v: Obj, es: Obj) -> Obj {
    let r = lean_obj::closure::Closure::from_obj(decode).apply2(v, es);
    let c = r.ctor().expect("an EStateM result");
    if c.tag() != 0 {
        return r;
    }
    let (a, s) = (c.field(0).clone(), c.field(1).clone());
    let some = Obj::new_ctor(1, [a], 0).finish();
    Obj::new_ctor(0, [some, s], 0).finish()
}

/// `instance : DecodeToml (Target α) := ⟨(Target.mk <$> PartialBuildKey.decodeToml ·)⟩`'s method
/// (Lake/Load/Toml.lean; `instDecodeTomlTarget._redArg._lam_0`): the key decoded; a `Target` has
/// one field, so it is represented as its key.
#[lean_obj::lean_export("Lake.instDecodeTomlTarget._redArg._lam_0")]
pub fn inst_decode_toml_target_lam_0(v: Obj, es: Obj) -> Obj {
    partial_build_key_decode_toml_o(v, es)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg";
        pap fn p_l_lake_backend_decodetoml_0() -> lean_obj::closure::Closure = "l_Lake_Backend_decodeToml" / 2;
        pap fn p_l_lake_buildtype_decodetoml_0() -> lean_obj::closure::Closure = "l_Lake_BuildType_decodeToml" / 2;
        pap fn p_l_lake_cacheconfig_decodetoml_0() -> lean_obj::closure::Closure = "l_Lake_CacheConfig_decodeToml" / 2;
        pap fn p_l_lake_cacheservicemap_decodetoml_0() -> lean_obj::closure::Closure = "l_Lake_CacheServiceMap_decodeToml" / 2;
        pap fn p_l_lake_decodefieldcore_boxed_5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_decodeFieldCore___boxed" / 9;
        pap fn p_l_lake_decodeleanoptions_0() -> lean_obj::closure::Closure = "l_Lake_decodeLeanOptions" / 2;
        pap fn p_l_lake_decodetablevalue_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_decodeTableValue" / 4;
        pap fn p_l_lake_decodetoml_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_decodeToml" / 4;
        pap fn p_l_lake_instdecodetomloption_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_instDecodeTomlOption___redArg___lam__0" / 3;
        pap fn p_l_lake_instdecodetomltarget_redarg_lam_0_0() -> lean_obj::closure::Closure = "l_Lake_instDecodeTomlTarget___redArg___lam__0" / 2;
        pap fn p_l_lake_lakeconfig_decodetoml_0() -> lean_obj::closure::Closure = "l_Lake_LakeConfig_decodeToml" / 2;
        pap fn p_l_lake_leanconfig_decodetoml_0() -> lean_obj::closure::Closure = "l_Lake_LeanConfig_decodeToml" / 2;
        pap fn p_l_lake_toml_value_decodearray_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeArray" / 4;
        pap fn p_l_lake_toml_value_decodebool_0() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeBool" / 2;
        pap fn p_l_lake_toml_value_decodestring_0() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeString" / 2;
        pap fn p_l_lake_toml_value_instdecodetomlfilepath_lam_0_0() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_instDecodeTomlFilePath___lam__0" / 2;
        pap fn p_l_lake_workspaceconfig_decodetoml_0() -> lean_obj::closure::Closure = "l_Lake_WorkspaceConfig_decodeToml" / 2;
    }
    lean_obj::global! {
        pub static G_L_LAKE_CACHECONFIG_DEFAULTSERVICE_PROJ: lean_obj::Obj = "l_Lake_CacheConfig_defaultService___proj";
        pub static G_L_LAKE_CACHECONFIG_DEFAULTUPLOADSERVICE_PROJ: lean_obj::Obj = "l_Lake_CacheConfig_defaultUploadService___proj";
        pub static G_L_LAKE_CACHECONFIG_SERVICES_PROJ: lean_obj::Obj = "l_Lake_CacheConfig_services___proj";
        pub static G_L_LAKE_LAKECONFIG_CACHE_PROJ: lean_obj::Obj = "l_Lake_LakeConfig_cache___proj";
        pub static G_L_LAKE_LEANCONFIG_ALLOWNONMODULES_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_allowNonModules___proj";
        pub static G_L_LAKE_LEANCONFIG_BACKEND_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_backend___proj";
        pub static G_L_LAKE_LEANCONFIG_BUILDTYPE_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_buildType___proj";
        pub static G_L_LAKE_LEANCONFIG_DYNLIBS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_dynlibs___proj";
        pub static G_L_LAKE_LEANCONFIG_LEANOPTIONS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_leanOptions___proj";
        pub static G_L_LAKE_LEANCONFIG_MORELEANARGS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_moreLeanArgs___proj";
        pub static G_L_LAKE_LEANCONFIG_MORELEANCARGS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_moreLeancArgs___proj";
        pub static G_L_LAKE_LEANCONFIG_MORELINKARGS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_moreLinkArgs___proj";
        pub static G_L_LAKE_LEANCONFIG_MORELINKLIBS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_moreLinkLibs___proj";
        pub static G_L_LAKE_LEANCONFIG_MORELINKOBJS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_moreLinkObjs___proj";
        pub static G_L_LAKE_LEANCONFIG_MORESERVEROPTIONS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_moreServerOptions___proj";
        pub static G_L_LAKE_LEANCONFIG_PLATFORMINDEPENDENT_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_platformIndependent___proj";
        pub static G_L_LAKE_LEANCONFIG_PLUGINS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_plugins___proj";
        pub static G_L_LAKE_LEANCONFIG_PRECOMPILEIMPORTS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_precompileImports___proj";
        pub static G_L_LAKE_LEANCONFIG_REQUIRESMODULESYSTEM_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_requiresModuleSystem___proj";
        pub static G_L_LAKE_LEANCONFIG_WEAKLEANARGS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_weakLeanArgs___proj";
        pub static G_L_LAKE_LEANCONFIG_WEAKLEANCARGS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_weakLeancArgs___proj";
        pub static G_L_LAKE_LEANCONFIG_WEAKLINKARGS_PROJ: lean_obj::Obj = "l_Lake_LeanConfig_weakLinkArgs___proj";
        pub static G_L_LAKE_WORKSPACECONFIG_PACKAGESDIR_PROJ: lean_obj::Obj = "l_Lake_WorkspaceConfig_packagesDir___proj";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.CacheConfig.instDecodeToml", module = "Lake.Load.Toml")] pub c_l_lake_cacheconfig_instdecodetoml "Lake.CacheConfig.instDecodeToml" = {
        let v4_x_1 = obj(p_l_lake_cacheconfig_decodetoml_0());
        obj(p_l_lake_decodetablevalue_2(boxed(0), v4_x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_dependencysrc_decodetoml_closed_7 "Lake.DependencySrc.decodeToml._closed_7" = { let x_1 = s("type"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.LakeConfig.instDecodeToml", module = "Lake.Load.Toml")] pub c_l_lake_lakeconfig_instdecodetoml "Lake.LakeConfig.instDecodeToml" = {
        let v265_x_1 = obj(p_l_lake_lakeconfig_decodetoml_0());
        obj(p_l_lake_decodetablevalue_2(boxed(0), v265_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.LeanConfig.instDecodeToml", module = "Lake.Load.Toml")] pub c_l_lake_leanconfig_instdecodetoml "Lake.LeanConfig.instDecodeToml" = {
        let v270_x_1 = obj(p_l_lake_leanconfig_decodetoml_0());
        obj(p_l_lake_decodetablevalue_2(boxed(0), v270_x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_leanoption_decodetoml_closed_5 "Lake.LeanOption.decodeToml._closed_5" = { let x_1 = s("name"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.WorkspaceConfig.instDecodeToml", module = "Lake.Load.Toml")] pub c_l_lake_workspaceconfig_instdecodetoml "Lake.WorkspaceConfig.instDecodeToml" = {
        let v400_x_1 = obj(p_l_lake_workspaceconfig_decodetoml_0());
        obj(p_l_lake_decodetablevalue_2(boxed(0), v400_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Load.Toml.0.Lake.CacheConfig.instConfigTomlInfo", module = "Lake.Load.Toml")] pub c_l_private_lake_load_toml_0_lake_cacheconfig_instconfigtomlinfo "_private.Lake.Load.Toml.0.Lake.CacheConfig.instConfigTomlInfo" = {
        let v418_x_1 = boxed(1);
        let v417_x_1 = G_L_LAKE_CACHECONFIG_DEFAULTSERVICE_PROJ.get().clone();
        let v417_x_2 = c_l_private_lake_load_toml_0_lake_cacheservices3config_instconfigtomlinfo_redarg_closed_11();
        let v417_x_3 = c_l_private_lake_load_toml_0_lake_cacheconfig_instconfigtomlinfo_closed_6();
        let v418_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v417_x_3.clone(), v417_x_2.clone(), v417_x_1.clone()));
        let v418_x_3 = c_l_private_lake_load_toml_0_lake_cacheconfig_instconfigtomlinfo_closed_6();
        let v411_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v418_x_3.clone(), v418_x_2.clone(), v418_x_1.clone());
        let v419_x_1 = G_L_LAKE_CACHECONFIG_DEFAULTUPLOADSERVICE_PROJ.get().clone();
        let v419_x_2 = c_l_private_lake_load_toml_0_lake_cacheservices3config_instconfigtomlinfo_redarg_closed_11();
        let v419_x_3 = c_l_private_lake_load_toml_0_lake_cacheconfig_instconfigtomlinfo_closed_4();
        let v411_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v419_x_3.clone(), v419_x_2.clone(), v419_x_1.clone()));
        let v411_x_3 = c_l_private_lake_load_toml_0_lake_cacheconfig_instconfigtomlinfo_closed_4();
        let v414_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v411_x_3.clone(), v411_x_2.clone(), v411_x_1.clone());
        let v413_x_1 = G_L_LAKE_CACHECONFIG_SERVICES_PROJ.get().clone();
        let v412_x_1 = obj(p_l_lake_cacheservicemap_decodetoml_0());
        let v413_x_2 = obj(p_l_lake_decodetoml_2(boxed(0), v412_x_1.clone()));
        let v413_x_3 = c_l_private_lake_load_toml_0_lake_cacheconfig_instconfigtomlinfo_closed_2();
        let v414_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v413_x_3.clone(), v413_x_2.clone(), v413_x_1.clone()));
        let v414_x_3 = c_l_private_lake_load_toml_0_lake_cacheconfig_instconfigtomlinfo_closed_2();
        f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v414_x_3.clone(), v414_x_2.clone(), v414_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_cacheconfig_instconfigtomlinfo_closed_2 "_private.Lake.Load.Toml.0.Lake.CacheConfig.instConfigTomlInfo._closed_2" = {
        let x_1 = s("service");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_cacheconfig_instconfigtomlinfo_closed_4 "_private.Lake.Load.Toml.0.Lake.CacheConfig.instConfigTomlInfo._closed_4" = {
        let x_1 = s("defaultUploadService");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_cacheconfig_instconfigtomlinfo_closed_6 "_private.Lake.Load.Toml.0.Lake.CacheConfig.instConfigTomlInfo._closed_6" = {
        let x_1 = s("defaultService");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_cacheservices3config_instconfigtomlinfo_redarg_closed_1 "_private.Lake.Load.Toml.0.Lake.CacheServiceS3Config.instConfigTomlInfo._redArg._closed_1" = {
        obj(p_l_lake_toml_value_decodestring_0())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_cacheservices3config_instconfigtomlinfo_redarg_closed_11 "_private.Lake.Load.Toml.0.Lake.CacheServiceS3Config.instConfigTomlInfo._redArg._closed_11" = {
        let x_1 = c_l_private_lake_load_toml_0_lake_cacheservices3config_instconfigtomlinfo_redarg_closed_1();
        obj(p_l_lake_decodetoml_2(boxed(0), x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Load.Toml.0.Lake.LakeConfig.instConfigTomlInfo", module = "Lake.Load.Toml")] pub c_l_private_lake_load_toml_0_lake_lakeconfig_instconfigtomlinfo "_private.Lake.Load.Toml.0.Lake.LakeConfig.instConfigTomlInfo" = {
        let v439_x_1 = boxed(1);
        let v438_x_1 = G_L_LAKE_LAKECONFIG_CACHE_PROJ.get().clone();
        let v437_x_1 = c_l_lake_cacheconfig_instdecodetoml();
        let v438_x_2 = obj(p_l_lake_decodetoml_2(boxed(0), v437_x_1.clone()));
        let v438_x_3 = c_l_private_lake_load_toml_0_lake_lakeconfig_instconfigtomlinfo_closed_1();
        let v439_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v438_x_3.clone(), v438_x_2.clone(), v438_x_1.clone()));
        let v439_x_3 = c_l_private_lake_load_toml_0_lake_lakeconfig_instconfigtomlinfo_closed_1();
        f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v439_x_3.clone(), v439_x_2.clone(), v439_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_lakeconfig_instconfigtomlinfo_closed_1 "_private.Lake.Load.Toml.0.Lake.LakeConfig.instConfigTomlInfo._closed_1" = {
        let x_1 = s("cache");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo", module = "Lake.Load.Toml")] pub c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo" = {
        let v461_x_1 = boxed(1);
        let v460_x_1 = G_L_LAKE_LEANCONFIG_BUILDTYPE_PROJ.get().clone();
        let v459_x_1 = obj(p_l_lake_buildtype_decodetoml_0());
        let v460_x_2 = obj(p_l_lake_decodetoml_2(boxed(0), v459_x_1.clone()));
        let v460_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_39();
        let v461_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v460_x_3.clone(), v460_x_2.clone(), v460_x_1.clone()));
        let v461_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_39();
        let v463_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v461_x_3.clone(), v461_x_2.clone(), v461_x_1.clone());
        let v462_x_1 = G_L_LAKE_LEANCONFIG_LEANOPTIONS_PROJ.get().clone();
        let v462_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_43();
        let v462_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_37();
        let v463_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v462_x_3.clone(), v462_x_2.clone(), v462_x_1.clone()));
        let v463_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_37();
        let v465_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v463_x_3.clone(), v463_x_2.clone(), v463_x_1.clone());
        let v464_x_1 = G_L_LAKE_LEANCONFIG_MORELEANARGS_PROJ.get().clone();
        let v464_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_46();
        let v464_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_35();
        let v465_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v464_x_3.clone(), v464_x_2.clone(), v464_x_1.clone()));
        let v465_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_35();
        let v467_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v465_x_3.clone(), v465_x_2.clone(), v465_x_1.clone());
        let v466_x_1 = G_L_LAKE_LEANCONFIG_WEAKLEANARGS_PROJ.get().clone();
        let v466_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_46();
        let v466_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_33();
        let v467_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v466_x_3.clone(), v466_x_2.clone(), v466_x_1.clone()));
        let v467_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_33();
        let v469_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v467_x_3.clone(), v467_x_2.clone(), v467_x_1.clone());
        let v468_x_1 = G_L_LAKE_LEANCONFIG_MORELEANCARGS_PROJ.get().clone();
        let v468_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_46();
        let v468_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_31();
        let v469_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v468_x_3.clone(), v468_x_2.clone(), v468_x_1.clone()));
        let v469_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_31();
        let v471_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v469_x_3.clone(), v469_x_2.clone(), v469_x_1.clone());
        let v470_x_1 = G_L_LAKE_LEANCONFIG_MORESERVEROPTIONS_PROJ.get().clone();
        let v470_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_43();
        let v470_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_29();
        let v471_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v470_x_3.clone(), v470_x_2.clone(), v470_x_1.clone()));
        let v471_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_29();
        let v473_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v471_x_3.clone(), v471_x_2.clone(), v471_x_1.clone());
        let v472_x_1 = G_L_LAKE_LEANCONFIG_WEAKLEANCARGS_PROJ.get().clone();
        let v472_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_46();
        let v472_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_27();
        let v473_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v472_x_3.clone(), v472_x_2.clone(), v472_x_1.clone()));
        let v473_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_27();
        let v475_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v473_x_3.clone(), v473_x_2.clone(), v473_x_1.clone());
        let v474_x_1 = G_L_LAKE_LEANCONFIG_MORELINKOBJS_PROJ.get().clone();
        let v474_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_57();
        let v474_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_25();
        let v475_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v474_x_3.clone(), v474_x_2.clone(), v474_x_1.clone()));
        let v475_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_25();
        let v478_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v475_x_3.clone(), v475_x_2.clone(), v475_x_1.clone());
        let v477_x_1 = G_L_LAKE_LEANCONFIG_MORELINKLIBS_PROJ.get().clone();
        let v477_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_57();
        let v477_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_23();
        let v478_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v477_x_3.clone(), v477_x_2.clone(), v477_x_1.clone()));
        let v478_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_23();
        let v480_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v478_x_3.clone(), v478_x_2.clone(), v478_x_1.clone());
        let v479_x_1 = G_L_LAKE_LEANCONFIG_MORELINKARGS_PROJ.get().clone();
        let v479_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_46();
        let v479_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_21();
        let v480_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v479_x_3.clone(), v479_x_2.clone(), v479_x_1.clone()));
        let v480_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_21();
        let v482_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v480_x_3.clone(), v480_x_2.clone(), v480_x_1.clone());
        let v481_x_1 = G_L_LAKE_LEANCONFIG_WEAKLINKARGS_PROJ.get().clone();
        let v481_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_46();
        let v481_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_19();
        let v482_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v481_x_3.clone(), v481_x_2.clone(), v481_x_1.clone()));
        let v482_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_19();
        let v485_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v482_x_3.clone(), v482_x_2.clone(), v482_x_1.clone());
        let v484_x_1 = G_L_LAKE_LEANCONFIG_BACKEND_PROJ.get().clone();
        let v483_x_1 = obj(p_l_lake_backend_decodetoml_0());
        let v484_x_2 = obj(p_l_lake_decodetoml_2(boxed(0), v483_x_1.clone()));
        let v484_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_17();
        let v485_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v484_x_3.clone(), v484_x_2.clone(), v484_x_1.clone()));
        let v485_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_17();
        let v488_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v485_x_3.clone(), v485_x_2.clone(), v485_x_1.clone());
        let v487_x_1 = G_L_LAKE_LEANCONFIG_PLATFORMINDEPENDENT_PROJ.get().clone();
        let v446_x_1 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_0();
        let v486_x_1 = obj(p_l_lake_instdecodetomloption_redarg_lam_0_1(v446_x_1.clone()));
        let v487_x_2 = obj(p_l_lake_decodetoml_2(boxed(0), v486_x_1.clone()));
        let v487_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_15();
        let v488_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v487_x_3.clone(), v487_x_2.clone(), v487_x_1.clone()));
        let v488_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_15();
        let v490_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v488_x_3.clone(), v488_x_2.clone(), v488_x_1.clone());
        let v489_x_1 = G_L_LAKE_LEANCONFIG_PRECOMPILEIMPORTS_PROJ.get().clone();
        let v489_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_72();
        let v489_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_13();
        let v490_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v489_x_3.clone(), v489_x_2.clone(), v489_x_1.clone()));
        let v490_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_13();
        let v492_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v490_x_3.clone(), v490_x_2.clone(), v490_x_1.clone());
        let v491_x_1 = G_L_LAKE_LEANCONFIG_DYNLIBS_PROJ.get().clone();
        let v491_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_57();
        let v491_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_11();
        let v492_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v491_x_3.clone(), v491_x_2.clone(), v491_x_1.clone()));
        let v492_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_11();
        let v494_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v492_x_3.clone(), v492_x_2.clone(), v492_x_1.clone());
        let v493_x_1 = G_L_LAKE_LEANCONFIG_PLUGINS_PROJ.get().clone();
        let v493_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_57();
        let v493_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_9();
        let v494_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v493_x_3.clone(), v493_x_2.clone(), v493_x_1.clone()));
        let v494_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_9();
        let v497_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v494_x_3.clone(), v494_x_2.clone(), v494_x_1.clone());
        let v495_x_1 = G_L_LAKE_LEANCONFIG_REQUIRESMODULESYSTEM_PROJ.get().clone();
        let v495_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_72();
        let v495_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_7();
        let v497_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v495_x_3.clone(), v495_x_2.clone(), v495_x_1.clone()));
        let v497_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_7();
        let v499_x_1 = f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v497_x_3.clone(), v497_x_2.clone(), v497_x_1.clone());
        let v498_x_1 = G_L_LAKE_LEANCONFIG_ALLOWNONMODULES_PROJ.get().clone();
        let v498_x_2 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_72();
        let v498_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_5();
        let v499_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v498_x_3.clone(), v498_x_2.clone(), v498_x_1.clone()));
        let v499_x_3 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_5();
        f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v499_x_3.clone(), v499_x_2.clone(), v499_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_0 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_0" = {
        obj(p_l_lake_toml_value_decodebool_0())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_11 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_11" = {
        let x_1 = s("dynlibs");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_13 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_13" = {
        let x_1 = s("precompileImports");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_15 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_15" = {
        let x_1 = s("platformIndependent");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_17 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_17" = {
        let x_1 = s("backend");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_19 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_19" = {
        let x_1 = s("weakLinkArgs");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_21 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_21" = {
        let x_1 = s("moreLinkArgs");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_23 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_23" = {
        let x_1 = s("moreLinkLibs");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_25 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_25" = {
        let x_1 = s("moreLinkObjs");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_27 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_27" = {
        let x_1 = s("weakLeancArgs");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_29 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_29" = {
        let x_1 = s("moreServerOptions");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_31 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_31" = {
        let x_1 = s("moreLeancArgs");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_33 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_33" = {
        let x_1 = s("weakLeanArgs");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_35 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_35" = {
        let x_1 = s("moreLeanArgs");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_37 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_37" = {
        let x_1 = s("leanOptions");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_39 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_39" = {
        let x_1 = s("buildType");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_43 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_43" = {
        let x_1 = obj(p_l_lake_decodeleanoptions_0());
        obj(p_l_lake_decodetoml_2(boxed(0), x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_46 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_46" = {
        let v452_x_1 = c_l_private_lake_load_toml_0_lake_cacheservices3config_instconfigtomlinfo_redarg_closed_1();
        let x_1 = obj(p_l_lake_toml_value_decodearray_2(boxed(0), v452_x_1.clone()));
        obj(p_l_lake_decodetoml_2(boxed(0), x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_5 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_5" = {
        let x_1 = s("allowNonModules");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_57 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_57" = {
        let v440_x_1 = obj(p_l_lake_instdecodetomltarget_redarg_lam_0_0());
        let x_1 = obj(p_l_lake_toml_value_decodearray_2(boxed(0), v440_x_1.clone()));
        obj(p_l_lake_decodetoml_2(boxed(0), x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_7 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_7" = {
        let x_1 = s("requiresModuleSystem");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_72 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_72" = {
        let x_1 = c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_0();
        obj(p_l_lake_decodetoml_2(boxed(0), x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_leanconfig_instconfigtomlinfo_closed_9 "_private.Lake.Load.Toml.0.Lake.LeanConfig.instConfigTomlInfo._closed_9" = {
        let x_1 = s("plugins");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Load.Toml.0.Lake.WorkspaceConfig.instConfigTomlInfo", module = "Lake.Load.Toml")] pub c_l_private_lake_load_toml_0_lake_workspaceconfig_instconfigtomlinfo "_private.Lake.Load.Toml.0.Lake.WorkspaceConfig.instConfigTomlInfo" = {
        let v504_x_1 = boxed(1);
        let v503_x_1 = G_L_LAKE_WORKSPACECONFIG_PACKAGESDIR_PROJ.get().clone();
        let v501_x_1 = obj(p_l_lake_toml_value_instdecodetomlfilepath_lam_0_0());
        let v503_x_2 = obj(p_l_lake_decodetoml_2(boxed(0), v501_x_1.clone()));
        let v503_x_3 = c_l_private_lake_load_toml_0_lake_workspaceconfig_instconfigtomlinfo_closed_1();
        let v504_x_2 = obj(p_l_lake_decodefieldcore_boxed_5(boxed(0), boxed(0), v503_x_3.clone(), v503_x_2.clone(), v503_x_1.clone()));
        let v504_x_3 = c_l_private_lake_load_toml_0_lake_workspaceconfig_instconfigtomlinfo_closed_1();
        f_l_std_dtreemap_internal_impl_insert_at_00lean_namemap_insert_spec_0_redarg(v504_x_3.clone(), v504_x_2.clone(), v504_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lake_load_toml_0_lake_workspaceconfig_instconfigtomlinfo_closed_1 "_private.Lake.Load.Toml.0.Lake.WorkspaceConfig.instConfigTomlInfo._closed_1" = {
        let x_1 = s("packagesDir");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
}

#[cfg(test)]
mod tests {
    use lean_obj::{LArray, LString, Obj, Value};

    /// spec 031 FR84: a lakefile's `versionTags = ["v1"]` decodes as a string pattern, its
    /// description `coe (mem #["v1"])` (`StrPatDescr`'s decoder), not as a file path pattern, whose
    /// decoder refuses an array ("expected file path pattern", Dec 16).
    #[test]
    fn version_tags_decode_as_a_string_pattern() {
        let v1 = Obj::new_ctor(0, [Obj::boxed(0), LString::new("v1").into_obj()], 0).finish();
        let tags = LArray::<Obj>::from_vec(vec![v1]).into_obj();
        let v = Obj::new_ctor(5, [Obj::boxed(0), tags], 0).finish();
        let r = super::decode_version_tags(v, LArray::<Obj>::from_vec(vec![])).into_obj();
        let r = r.ctor().expect("an EStateM result");
        assert_eq!(r.tag(), 0, "decoded without an error");
        let pattern = r.field(0).ctor().expect("a Pattern");
        let descr = pattern.field(2).ctor().expect("`some` description");
        let coe = descr.field(0).ctor().expect("a PatternDescr");
        assert_eq!(coe.tag(), 3, "`coe`");
        let mem = coe.field(0).ctor().expect("a StrPatDescr");
        assert_eq!(mem.tag(), 0, "`mem`");
        let xs = LArray::<Obj>::cast_ref(mem.field(0));
        assert_eq!(xs.len(), 1);
        assert_eq!(LString::cast_ref(&xs.as_slice()[0]).as_str(), "v1");
    }
}
