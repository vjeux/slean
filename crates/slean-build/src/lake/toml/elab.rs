//! Lake's TOML elaboration (`src/lake/Lake/Toml/Elab/Expression.lean`, `Elab/Value.lean`,
//! `Data/Value.lean`, `Data/DateTime.lean`) in Rust: from the syntax of `super::grammar` to TOML
//! values, with Lake's errors ("cannot redefine table key `a`", "invalid date-time", ...) at the
//! positions Lake reports them, and its recovery (after an error, key-value pairs are skipped
//! until the next table header).

use super::grammar::{Atom, Expr, Key, KeyVal, Lit, Range, Val};
use std::collections::HashMap;

/// A TOML value with the range of the syntax it came from (Lake's `ref`, for decode errors).
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    String(Range, String),
    Integer(Range, i128),
    Float(Range, f64),
    Boolean(Range, bool),
    DateTime(Range, DateTime),
    Array(Range, Vec<Value>),
    Table(Range, Table),
}

impl Value {
    pub fn range(&self) -> Range {
        match self {
            Value::String(r, _)
            | Value::Integer(r, _)
            | Value::Float(r, _)
            | Value::Boolean(r, _)
            | Value::DateTime(r, _)
            | Value::Array(r, _)
            | Value::Table(r, _) => *r,
        }
    }
}

/// A table: its keys in insertion order (Lake's `NameDict`).
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Table(pub Vec<(String, Value)>);

impl Table {
    pub fn get(&self, k: &str) -> Option<&Value> {
        self.0.iter().find(|(key, _)| key == k).map(|(_, v)| v)
    }

    fn get_mut(&mut self, k: &str) -> Option<&mut Value> {
        self.0.iter_mut().find(|(key, _)| key == k).map(|(_, v)| v)
    }

    /// `alter`: the value at `k` (none if absent) replaced by `f`'s result, in place.
    fn alter(&mut self, k: &str, f: impl FnOnce(Option<Value>) -> Value) {
        match self.0.iter().position(|(key, _)| key == k) {
            Some(i) => {
                let old =
                    std::mem::replace(&mut self.0[i].1, Value::Boolean(Range::default(), false));
                self.0[i].1 = f(Some(old));
            }
            None => {
                let v = f(None);
                self.0.push((k.to_string(), v));
            }
        }
    }
}

/// `Lake.Toml.Time`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Time {
    pub hour: u64,
    pub minute: u64,
    pub second: u64,
    pub frac_exponent: usize,
    pub frac_mantissa: u64,
}

/// `Lake.Toml.DateTime`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DateTime {
    OffsetDateTime((u64, u64, u64), Time, Option<(bool, Time)>),
    LocalDateTime((u64, u64, u64), Time),
    LocalDate((u64, u64, u64)),
    LocalTime(Time),
}

/// `String.toNat?` (digits with single `_` separators).
fn to_nat(s: &str) -> Option<u64> {
    let mut last_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_digit {
                return None;
            }
            last_digit = false;
        } else if c.is_ascii_digit() {
            last_digit = true;
        } else {
            return None;
        }
    }
    if !last_digit {
        return None;
    }
    s.chars().filter(|c| *c != '_').try_fold(0u64, |n, c| {
        n.checked_mul(10)?.checked_add(c as u64 - '0' as u64)
    })
}

fn max_day(y: u64, m: u64) -> u64 {
    if m == 2 {
        if y.is_multiple_of(4) && (!y.is_multiple_of(100) || y.is_multiple_of(400)) {
            29
        } else {
            28
        }
    } else if m <= 7 {
        30 + m % 2
    } else {
        31 - m % 2
    }
}

/// `Lake.Date.ofString?`.
fn date_of_string(s: &str) -> Option<(u64, u64, u64)> {
    let parts: Vec<&str> = s.split('-').collect();
    let [y, m, d] = parts.as_slice() else {
        return None;
    };
    let (y, m, d) = (to_nat(y)?, to_nat(m)?, to_nat(d)?);
    ((1..=12).contains(&m) && d >= 1 && d <= max_day(y, m)).then_some((y, m, d))
}

/// `Lake.Toml.Time.ofString?`.
fn time_of_string(t: &str) -> Option<Time> {
    let valid = |h: u64, m: u64, s: u64| {
        (h <= 23 && m <= 59 && s <= 60).then_some(Time {
            hour: h,
            minute: m,
            second: s,
            frac_exponent: 0,
            frac_mantissa: 0,
        })
    };
    let parts: Vec<&str> = t.split(':').collect();
    match parts.as_slice() {
        [h, m, s] => {
            let sp: Vec<&str> = s.split('.').collect();
            match sp.as_slice() {
                [s, f] => {
                    let mut time = valid(to_nat(h)?, to_nat(m)?, to_nat(s)?)?;
                    time.frac_exponent = f.chars().count().saturating_sub(1);
                    time.frac_mantissa = to_nat(f)?;
                    Some(time)
                }
                [s] => valid(to_nat(h)?, to_nat(m)?, to_nat(s)?),
                _ => None,
            }
        }
        [h, m] => valid(to_nat(h)?, to_nat(m)?, 0),
        _ => None,
    }
}

/// `Lake.Toml.DateTime.ofString?`.
fn date_time_of_string(dt: &str) -> Option<DateTime> {
    let parts: Vec<&str> = dt.split(['T', 't', ' ']).collect();
    match parts.as_slice() {
        [d, t] => {
            let d = date_of_string(d)?;
            if t.ends_with('Z') || t.ends_with('z') {
                return Some(DateTime::OffsetDateTime(
                    d,
                    time_of_string(&t[..t.len() - 1])?,
                    None,
                ));
            }
            let plus: Vec<&str> = t.split('+').collect();
            if let [t, o] = plus.as_slice() {
                return Some(DateTime::OffsetDateTime(
                    d,
                    time_of_string(t)?,
                    Some((false, time_of_string(o)?)),
                ));
            }
            let minus: Vec<&str> = t.split('-').collect();
            if let [t, o] = minus.as_slice() {
                return Some(DateTime::OffsetDateTime(
                    d,
                    time_of_string(t)?,
                    Some((true, time_of_string(o)?)),
                ));
            }
            Some(DateTime::LocalDateTime(d, time_of_string(t)?))
        }
        [x] => {
            if x.contains(':') {
                Some(DateTime::LocalTime(time_of_string(x)?))
            } else {
                Some(DateTime::LocalDate(date_of_string(x)?))
            }
        }
        _ => None,
    }
}

/// An error: where (the start of the syntax it is about) and the message.
pub type ElabError = (usize, String);

/// Lean's `Name.toString` for a key: components joined by `.`, each in `«»` unless it is an
/// identifier.
pub fn name_to_string(k: &[String]) -> String {
    k.iter()
        .map(|c| {
            let mut cs = c.chars();
            let ident = cs.next().is_some_and(|f| f.is_alphabetic() || f == '_')
                && cs.all(|r| r.is_alphanumeric() || r == '_' || r == '\'' || r == '!' || r == '?');
            if ident { c.clone() } else { format!("«{c}»") }
        })
        .collect::<Vec<_>>()
        .join(".")
}

struct Elab<'a> {
    input: &'a str,
}

impl<'a> Elab<'a> {
    fn text(&self, r: Range) -> &'a str {
        &self.input[r.start..r.stop]
    }

    fn simple_key(&self, a: &Atom) -> Result<String, ElabError> {
        let t = self.text(a.range);
        match a.kind {
            Lit::UnquotedKey => Ok(t.to_string()),
            Lit::LiteralString => Ok(t[1..t.len() - 1].to_string()),
            Lit::BasicString => self.basic_string(&t[1..t.len() - 1], a.range),
            _ => Err((a.range.start, "ill-formed simple key syntax".into())),
        }
    }

    /// `elabBasicStringCore`.
    fn basic_string(&self, lit: &str, r: Range) -> Result<String, ElabError> {
        let mut out = String::new();
        let mut it = lit.char_indices().peekable();
        while let Some((_, c)) = it.next() {
            if c != '\\' {
                out.push(c);
                continue;
            }
            let Some(&(i, e)) = it.peek() else {
                return Ok(out);
            };
            it.next();
            let simple = match e {
                'b' => Some('\x08'),
                't' => Some('\t'),
                'n' => Some('\n'),
                'f' => Some('\x0c'),
                'r' => Some('\r'),
                '"' => Some('"'),
                '\\' => Some('\\'),
                _ => None,
            };
            if let Some(s) = simple {
                out.push(s);
            } else if e == 'u' || e == 'U' {
                let n = if e == 'u' { 4 } else { 8 };
                let start = i + 1;
                let esc: String = lit[start..].chars().take(n).collect();
                let val = esc
                    .chars()
                    .fold(0u64, |v, d| v * 16 + d.to_digit(16).unwrap_or(0) as u64);
                match u32::try_from(val).ok().and_then(char::from_u32) {
                    Some(ch) => out.push(ch),
                    None => return Err((r.start, format!("invalid unicode escape `{esc}`"))),
                }
                for _ in 0..esc.chars().count() {
                    it.next();
                }
            } else {
                // A string gap: skip the whitespace after the backslash.
                let rest = &lit[i..];
                let skip = rest.len() - rest.trim_start_matches([' ', '\t', '\r', '\n']).len();
                while let Some(&(j, _)) = it.peek() {
                    if j >= i + skip {
                        break;
                    }
                    it.next();
                }
                if skip == 0 {
                    // Not reachable after Lake's grammar, which rejects other escapes; keep `e`.
                    out.push(e);
                }
            }
        }
        Ok(out)
    }

    fn string(&self, a: &Atom) -> Result<String, ElabError> {
        let t = self.text(a.range);
        let drop_nl = |s: &str| -> String {
            if let Some(s) = s.strip_prefix("\r\n") {
                s.to_string()
            } else if let Some(s) = s.strip_prefix('\n') {
                s.to_string()
            } else {
                s.to_string()
            }
        };
        match a.kind {
            Lit::LiteralString => Ok(t[1..t.len() - 1].to_string()),
            Lit::BasicString => self.basic_string(&t[1..t.len() - 1], a.range),
            Lit::MlLiteralString => Ok(drop_nl(&t[3..t.len() - 3])),
            Lit::MlBasicString => self.basic_string(&drop_nl(&t[3..t.len() - 3]), a.range),
            _ => Err((a.range.start, "ill-formed string syntax".into())),
        }
    }

    fn lit(&self, a: &Atom) -> Result<Value, ElabError> {
        let t = self.text(a.range);
        let r = a.range;
        let digits = |s: &str, radix: u32| -> i128 {
            s.chars().filter(|c| *c != '_').fold(0i128, |n, c| {
                n.saturating_mul(radix as i128)
                    .saturating_add(c.to_digit(radix).unwrap_or(0) as i128)
            })
        };
        Ok(match a.kind {
            Lit::True => Value::Boolean(r, true),
            Lit::False => Value::Boolean(r, false),
            Lit::DecInt => {
                let (neg, s) = match t.as_bytes()[0] {
                    b'-' => (true, &t[1..]),
                    b'+' => (false, &t[1..]),
                    _ => (false, t),
                };
                let n = digits(s, 10);
                Value::Integer(r, if neg { -n } else { n })
            }
            Lit::BinNum => Value::Integer(r, digits(&t[2..], 2)),
            Lit::OctNum => Value::Integer(r, digits(&t[2..], 8)),
            Lit::HexNum => Value::Integer(r, digits(&t[2..], 16)),
            Lit::Float => {
                let (neg, s) = match t.as_bytes()[0] {
                    b'-' => (true, &t[1..]),
                    b'+' => (false, &t[1..]),
                    _ => (false, t),
                };
                let v = match s {
                    "inf" => f64::INFINITY,
                    "nan" => f64::NAN,
                    _ => s.replace('_', "").parse::<f64>().unwrap_or(0.0),
                };
                Value::Float(r, if neg { -v } else { v })
            }
            Lit::DateTime => match date_time_of_string(t) {
                Some(dt) => Value::DateTime(r, dt),
                None => return Err((r.start, "invalid date-time".into())),
            },
            _ => Value::String(r, self.string(a)?),
        })
    }

    fn val(&self, v: &Val) -> Result<Value, ElabError> {
        match v {
            Val::Lit(a) => self.lit(a),
            Val::Array(vs, r) => Ok(Value::Array(
                *r,
                vs.iter().map(|v| self.val(v)).collect::<Result<_, _>>()?,
            )),
            Val::Inline(kvs, r) => Ok(Value::Table(*r, self.inline_table(kvs, *r)?)),
        }
    }

    /// `elabInlineTable`.
    fn inline_table(&self, kvs: &[KeyVal], r: Range) -> Result<Table, ElabError> {
        // `Some`: a value; `None`: a partial table (a dotted prefix).
        let mut t: Vec<(Vec<String>, Option<Value>)> = Vec::new();
        for kv in kvs {
            let (tail, prefix) = kv.key.parts.split_last().unwrap();
            let mut k: Vec<String> = Vec::new();
            for p in prefix {
                k.push(self.simple_key(p)?);
                match t.iter().find(|(n, _)| *n == k) {
                    Some((_, Some(_))) => {
                        return Err((
                            p.range.start,
                            format!("cannot redefine key `{}`", name_to_string(&k)),
                        ));
                    }
                    Some((_, None)) => {}
                    None => t.push((k.clone(), None)),
                }
            }
            k.push(self.simple_key(tail)?);
            if t.iter().any(|(n, _)| *n == k) {
                return Err((
                    tail.range.start,
                    format!("cannot redefine key `{}`", name_to_string(&k)),
                ));
            }
            let v = self.val(&kv.val)?;
            t.push((k, Some(v)));
        }
        let mut out = Table::default();
        for (k, v) in t {
            if let Some(v) = v {
                insert(&mut out, r, &k, v);
            }
        }
        Ok(out)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum KeyTy {
    Value,
    StdTable,
    Array,
    DottedPrefix,
    HeaderPrefix,
}

impl KeyTy {
    fn name(self) -> &'static str {
        match self {
            KeyTy::Value => "value",
            KeyTy::StdTable => "table",
            KeyTy::Array => "array",
            KeyTy::DottedPrefix => "dotted",
            KeyTy::HeaderPrefix => "header",
        }
    }
}

type Name = Vec<String>;

/// `ElabState`.
#[derive(Default)]
struct State {
    key_tys: HashMap<Name, KeyTy>,
    arr_key_tys: HashMap<Name, HashMap<Name, KeyTy>>,
    arr_parents: HashMap<Name, Name>,
    curr_arr_key: Name,
    curr_key: Name,
    items: Vec<(Range, Name, Value)>,
}

fn redefine(at: usize, ty: KeyTy, k: &Name) -> ElabError {
    (
        at,
        format!("cannot redefine {} key `{}`", ty.name(), name_to_string(k)),
    )
}

impl<'a> Elab<'a> {
    fn sub_keys(&self, st: &mut State, ks: &[Atom]) -> Result<Name, ElabError> {
        let mut k = st.curr_key.clone();
        for a in ks {
            k.push(self.simple_key(a)?);
            match st.key_tys.get(&k) {
                Some(KeyTy::DottedPrefix) => {}
                Some(&ty) => return Err(redefine(a.range.start, ty, &k)),
                None => {
                    st.key_tys.insert(k.clone(), KeyTy::DottedPrefix);
                }
            }
        }
        Ok(k)
    }

    fn keyval(&self, st: &mut State, kv: &KeyVal) -> Result<(), ElabError> {
        let (tail, prefix) = kv.key.parts.split_last().unwrap();
        let mut k = self.sub_keys(st, prefix)?;
        k.push(self.simple_key(tail)?);
        if let Some(&ty) = st.key_tys.get(&k) {
            return Err(redefine(tail.range.start, ty, &k));
        }
        let v = self.val(&kv.val)?;
        st.items.push((kv.key.range, k.clone(), v));
        st.key_tys.insert(k, KeyTy::Value);
        Ok(())
    }

    fn header_keys(&self, st: &mut State, ks: &[Atom]) -> Result<Name, ElabError> {
        let tys = std::mem::take(&mut st.key_tys);
        st.arr_key_tys
            .insert(std::mem::take(&mut st.curr_arr_key), tys);
        st.key_tys = st
            .arr_key_tys
            .get(&Name::new())
            .cloned()
            .unwrap_or_default();
        let mut k = Name::new();
        for a in ks {
            k.push(self.simple_key(a)?);
            match st.key_tys.get(&k).copied() {
                Some(KeyTy::Array) => {
                    let Some(tys) = st.arr_key_tys.get(&k).cloned() else {
                        return Err((
                            a.range.start,
                            format!("(internal) bad array key `{}`", name_to_string(&k)),
                        ));
                    };
                    st.key_tys = tys;
                    st.curr_arr_key = k.clone();
                }
                Some(KeyTy::StdTable | KeyTy::HeaderPrefix | KeyTy::DottedPrefix) => {}
                Some(ty) => return Err(redefine(a.range.start, ty, &k)),
                None => {
                    st.key_tys.insert(k.clone(), KeyTy::HeaderPrefix);
                }
            }
        }
        Ok(k)
    }

    fn std_table(&self, st: &mut State, key: &Key, r: Range) -> Result<(), ElabError> {
        let (tail, prefix) = key.parts.split_last().unwrap();
        let mut k = self.header_keys(st, prefix)?;
        k.push(self.simple_key(tail)?);
        if let Some(&ty) = st.key_tys.get(&k)
            && ty != KeyTy::HeaderPrefix
        {
            return Err(redefine(tail.range.start, ty, &k));
        }
        st.curr_key = k.clone();
        st.key_tys.insert(k.clone(), KeyTy::StdTable);
        st.items.push((r, k, Value::Table(r, Table::default())));
        Ok(())
    }

    fn array_table(&self, st: &mut State, key: &Key, r: Range) -> Result<(), ElabError> {
        let (tail, prefix) = key.parts.split_last().unwrap();
        let mut k = self.header_keys(st, prefix)?;
        k.push(self.simple_key(tail)?);
        let item = Value::Array(r, vec![Value::Table(r, Table::default())]);
        match st.key_tys.get(&k).copied() {
            Some(KeyTy::Array) => {
                let tys = st
                    .arr_parents
                    .get(&k)
                    .and_then(|p| st.arr_key_tys.get(p))
                    .cloned();
                let Some(tys) = tys else {
                    return Err((
                        r.start,
                        format!("(internal) bad array key `{}`", name_to_string(&k)),
                    ));
                };
                st.key_tys = tys;
                st.curr_key = k.clone();
                st.curr_arr_key = k.clone();
                st.items.push((r, k, item));
            }
            Some(ty) => return Err(redefine(tail.range.start, ty, &k)),
            None => {
                st.key_tys.insert(k.clone(), KeyTy::Array);
                let tys = st.key_tys.clone();
                st.curr_key = k.clone();
                let parent = std::mem::replace(&mut st.curr_arr_key, k.clone());
                st.arr_key_tys.insert(parent.clone(), tys);
                st.arr_parents.insert(k.clone(), parent);
                st.items.push((r, k, item));
            }
        }
        Ok(())
    }
}

/// `mkSimpleTable.simpVal`.
fn simp_val(v: Value) -> Value {
    match v {
        Value::Table(r, t) => {
            let mut out = Table::default();
            for (k, v) in t.0 {
                insert(&mut out, r, &[k], v);
            }
            Value::Table(r, out)
        }
        Value::Array(r, vs) => Value::Array(r, vs.into_iter().map(simp_val).collect()),
        v => v,
    }
}

/// `mkSimpleTable.insert`: `new_v` at the dotted key `ks` of `t`, merging tables and arrays.
fn insert(t: &mut Table, k_ref: Range, ks: &[String], new_v: Value) {
    let Some((k, rest)) = ks.split_first() else {
        return;
    };
    if rest.is_empty() {
        t.alter(k, |v| match (v, simp_val(new_v)) {
            (Some(Value::Table(r, mut vt)), Value::Table(_, nt)) => {
                vt.0.extend(nt.0);
                Value::Table(r, vt)
            }
            (Some(Value::Array(r, mut vs)), Value::Array(_, nvs)) => {
                vs.extend(nvs);
                Value::Array(r, vs)
            }
            (Some(Value::Array(r, mut vs)), nv) => {
                vs.push(nv);
                Value::Array(r, vs)
            }
            (_, nv) => nv,
        });
        return;
    }
    if t.get(k).is_none() {
        let mut inner = Table::default();
        insert(&mut inner, k_ref, rest, new_v);
        t.0.push((k.clone(), Value::Table(k_ref, inner)));
        return;
    }
    let v = t.get_mut(k).unwrap();
    match v {
        Value::Array(_, vs) => {
            if let Some(last) = vs.last_mut() {
                match last {
                    Value::Table(_, t2) => insert(t2, k_ref, rest, new_v),
                    _ => *last = Value::Table(k_ref, Table::default()),
                }
            }
        }
        Value::Table(_, t2) => insert(t2, k_ref, rest, new_v),
        _ => {
            let mut inner = Table::default();
            insert(&mut inner, k_ref, rest, new_v);
            *v = Value::Table(k_ref, inner);
        }
    }
}

/// `elabToml`: the document's table and the errors logged, in order (positions are byte offsets
/// of the syntax each is about).
pub fn elab_toml(input: &str, exprs: &[Expr]) -> (Table, Vec<ElabError>) {
    let e = Elab { input };
    let mut st = State::default();
    let mut errors = Vec::new();
    let mut recovering = false;
    for x in exprs {
        let r = match x {
            Expr::KeyVal(kv) => {
                if recovering {
                    Ok(())
                } else {
                    e.keyval(&mut st, kv)
                }
            }
            Expr::StdTable(k, r) => e.std_table(&mut st, k, *r).map(|()| recovering = false),
            Expr::ArrayTable(k, r) => e.array_table(&mut st, k, *r).map(|()| recovering = false),
        };
        if let Err(err) = r {
            recovering = true;
            errors.push(err);
        }
    }
    let mut t = Table::default();
    for (r, k, v) in st.items {
        insert(&mut t, r, &k, v);
    }
    (t, errors)
}
