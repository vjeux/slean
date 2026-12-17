//! Port of Lake's `Lake.Toml.Data.Value` (`src/lake/Lake/Toml/Data/Value.lean`): TOML values'
//! accessors and printing (strings, keys, inline values and tables). The derived instances and the
//! `ToString` instance are the original's. Lake code is not under a heartbeat budget.
//!
//! A `Value` is constructor 0 `string [ref, s]`, 1 `integer [ref, n]`, 2 `float [ref] + f64`,
//! 3 `boolean [ref] + u8`, 4 `dateTime [ref, dt]`, 5 `array [ref, xs]` or 6 `table' [ref, t]`; a
//! `Table` is an `RBDict` (`items`, `indices`).

#![forbid(unsafe_code)]

use lean_obj::{Int, LArray, LString, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::containers::ProdApi;
use lean_types::init::prelude::{Name, NameView, Syntax};

fn pp_str(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\x08' => out.push_str("\\b"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\x0C' => out.push_str("\\f"),
            '\r' => out.push_str("\\r"),
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 || c as u32 == 0x7F => {
                // `lpadAscii (Nat.toDigits 16 c.val) '0' 4`: lower-case hex digits.
                out.push_str(&format!("\\u{:0>4}", format!("{:x}", c as u32)));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `Lake.Toml.Table.empty`.
#[lean_obj::lean_export("Lake.Toml.Table.empty", module = "Lake.Toml.Data.Value")]
pub fn table_empty() -> Obj {
    super::dict::empty(&Obj::boxed(0))
}

/// `Lake.Toml.Table.mkEmpty capacity`.
#[lean_obj::lean_export("Lake.Toml.Table.mkEmpty", boxed)]
pub fn table_mk_empty(capacity: &Nat) -> Obj {
    super::dict::mk_empty(&Obj::boxed(0), capacity)
}

/// `Lake.Toml.Value.table ref t`: `table' ref t` (constructor 6).
#[lean_obj::lean_export("Lake.Toml.Value.table")]
pub fn value_table(r: Syntax, t: Obj) -> Obj {
    Obj::new_ctor(6, [r.into_obj(), t], 0).finish()
}

/// `Lake.Toml.Value.ref`: the value's syntax.
#[lean_obj::lean_export("Lake.Toml.Value.ref", boxed)]
pub fn value_ref(v: &Obj) -> Syntax {
    Syntax::cast_ref(v.ctor().expect("a TOML value").field(0)).clone()
}

/// `Lake.Toml.ppString`: a basic string with TOML's escapes.
#[lean_obj::lean_export("Lake.Toml.ppString", boxed)]
pub fn pp_string(s: &LString) -> LString {
    LString::new(&pp_str(s.as_str()))
}

fn pp_simple_key_str(k: &str) -> String {
    if k.chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    {
        k.to_string()
    } else {
        pp_str(k)
    }
}

/// `Lake.Toml.ppSimpleKey`: a bare key when it can be one, else a quoted one.
#[lean_obj::lean_export("Lake.Toml.ppSimpleKey")]
pub fn pp_simple_key(k: LString) -> LString {
    LString::new(&pp_simple_key_str(k.as_str()))
}

fn pp_key_str(k: &Name) -> String {
    match k.view() {
        NameView::Str { pre, str } => {
            if matches!(pre.view(), NameView::Anonymous) {
                pp_simple_key_str(str.as_str())
            } else {
                format!("{}.{}", pp_key_str(pre), pp_simple_key_str(str.as_str()))
            }
        }
        _ => String::new(),
    }
}

/// `Lake.Toml.ppKey`: a dotted key of the name's string components.
#[lean_obj::lean_export("Lake.Toml.ppKey")]
pub fn pp_key(k: Name) -> LString {
    LString::new(&pp_key_str(&k))
}

/// A table's items.
fn items(t: &Obj) -> &LArray<Prod<Obj, Obj>> {
    LArray::cast_ref(t.ctor().expect("a TOML table is a structure").field(0))
}

/// `ppInlineTable t` into `out`.
fn inline_table(t: &Obj, out: &mut String) {
    out.push('{');
    for (i, kv) in items(t).iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&pp_key_str(Name::cast_ref(kv.fst())));
        out.push_str(" = ");
        value_string(kv.snd(), out);
    }
    out.push('}');
}

/// `ppInlineArray vs` into `out`.
fn inline_array(vs: &LArray<Obj>, out: &mut String) {
    out.push('[');
    for (i, v) in vs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        value_string(v, out);
    }
    out.push(']');
}

/// `Value.toString v` into `out`.
fn value_string(v: &Obj, out: &mut String) {
    let c = v.ctor().expect("a TOML value");
    match c.tag() {
        0 => out.push_str(&pp_str(LString::cast_ref(c.field(1)).as_str())),
        1 => out.push_str(&Int::cast_ref(c.field(1)).to_string()),
        2 => out.push_str(slean_rt_std::float::float_to_string(c.f64(0)).as_str()),
        3 => out.push_str(if c.u8(0) != 0 { "true" } else { "false" }),
        4 => out.push_str(super::date_time::date_time_to_string(c.field(1).clone()).as_str()),
        5 => inline_array(LArray::cast_ref(c.field(1)), out),
        _ => inline_table(c.field(1), out),
    }
}

/// `Lake.Toml.ppInlineTable t`: `{k = v, ...}`.
#[lean_obj::lean_export("Lake.Toml.ppInlineTable")]
pub fn pp_inline_table(t: Obj) -> LString {
    let mut out = String::new();
    inline_table(&t, &mut out);
    LString::new(&out)
}

/// `Lake.Toml.ppInlineArray vs`: `[v, ...]`.
#[lean_obj::lean_export("Lake.Toml.ppInlineArray")]
pub fn pp_inline_array(vs: LArray<Obj>) -> LString {
    let mut out = String::new();
    inline_array(&vs, &mut out);
    LString::new(&out)
}

/// `Lake.Toml.Value.toString v`.
#[lean_obj::lean_export("Lake.Toml.Value.toString")]
pub fn value_to_string(v: Obj) -> LString {
    let mut out = String::new();
    value_string(&v, &mut out);
    LString::new(&out)
}

/// `ppTable.appendKeyval s k v`: `s` then `{ppKey k} = {v}` and a newline.
fn append_keyval(s: &mut String, k: &Obj, v: &Obj) {
    s.push_str(&pp_key_str(Name::cast_ref(k)));
    s.push_str(" = ");
    value_string(v, s);
    s.push('\n');
}

/// `ppTable.appendKeyval s k v` (private).
#[lean_obj::lean_export("_private.Lake.Toml.Data.Value.0.Lake.Toml.ppTable.appendKeyval")]
pub fn pp_table_append_keyval(s: LString, k: Name, v: Obj) -> LString {
    let mut out = s.as_str().to_string();
    append_keyval(&mut out, k.as_obj(), &v);
    LString::new(&out)
}

/// `Lake.Toml.ppTable t`: the root keys, then the subtables (`[k]`) and arrays of tables
/// (`[[k]]`), each table's keys inline.
#[lean_obj::lean_export("Lake.Toml.ppTable", boxed)]
pub fn pp_table(t: &Obj) -> LString {
    let (mut ts, mut fs) = (String::new(), String::new());
    for kv in items(t).iter() {
        let (k, v) = (kv.fst(), kv.snd());
        let c = v.ctor().expect("a TOML value");
        match c.tag() {
            5 => {
                let vs = LArray::<Obj>::cast_ref(c.field(1));
                if vs.is_empty() {
                    ts.push_str(&format!("{} = []\n", pp_key_str(Name::cast_ref(k))));
                } else if vs.iter().all(|v| v.tag() == Some(6)) {
                    for v in vs.iter() {
                        fs.push_str(&format!("[[{}]]\n", pp_key_str(Name::cast_ref(k))));
                        let t = v.ctor().expect("a TOML table value").field(1);
                        for kv in items(t).iter() {
                            append_keyval(&mut fs, kv.fst(), kv.snd());
                        }
                        fs.push('\n');
                    }
                } else {
                    ts.push_str(&pp_key_str(Name::cast_ref(k)));
                    ts.push_str(" = ");
                    inline_array(vs, &mut ts);
                    ts.push('\n');
                }
            }
            6 => {
                fs.push_str(&format!("[{}]\n", pp_key_str(Name::cast_ref(k))));
                for kv in items(c.field(1)).iter() {
                    append_keyval(&mut fs, kv.fst(), kv.snd());
                }
                fs.push('\n');
            }
            _ => append_keyval(&mut ts, k, v),
        }
    }
    // Root keys before subtables (lean4#4099).
    ts.push('\n');
    ts.push_str(&fs);
    let mut out = ts.trim_end_matches([' ', '\t', '\r', '\n']).to_string();
    out.push('\n');
    LString::new(&out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toml_strings_escape_as_lake_escapes_them() {
        assert_eq!(
            pp_str("a\"b\\\n\x01\x7f"),
            "\"a\\\"b\\\\\\n\\u0001\\u007f\""
        );
        assert_eq!(pp_simple_key_str("foo-bar_1"), "foo-bar_1");
        assert_eq!(pp_simple_key_str("a.b"), "\"a.b\"");
        assert_eq!(pp_simple_key_str(""), "");
    }
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn beq_value_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_instBEqValue_beq___boxed" / 2;
    pap fn value_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_toString" / 1;
}

/// `Lake.Toml.instBEqValue` (derived).
pub fn inst_beq_value() -> Obj {
    beq_value_pap().into_obj()
}

/// `Lake.Toml.instToStringValue`: `⟨Value.toString⟩`.
#[lean_obj::lean_export("Lake.Toml.instToStringValue", module = "Lake.Toml.Data.Value")]
pub fn inst_to_string_value() -> Obj {
    value_to_string_pap().into_obj()
}

/// `Lake.Toml.instInhabitedValue.default` and `Lake.Toml.instInhabitedValue`: the derived
/// `.string .missing ""`.
pub fn inst_inhabited_value() -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), LString::new("").into_obj()], 0).finish()
}
