//! Lean's JSON printers, for the files Lake writes (traces, module setups, the manifest) and its
//! command outputs (`setup-file`): `Json.pretty` and `Json.compress` (`src/Lean/Data/Json/Printer.lean`)
//! over the renderer of `Std.Format` (`src/Init/Data/Format/Basic.lean`: `spaceUptoLine`,
//! `pushGroup`, `be`), for the formats JSON uses (text, line breaks, nesting and `allOrNone`
//! groups). Objects are Lean's `RBNode`s ordered by key: `pretty` lists the keys in reverse order
//! (its fold conses), `compress` in order.

use serde_json::Value;

/// A `Std.Format` without tags, alignment or `fill` groups.
enum Fmt {
    Nil,
    Line,
    Text(String),
    Append(Box<Fmt>, Box<Fmt>),
    Nest(i64, Box<Fmt>),
    Group(Box<Fmt>),
}

fn text(s: impl Into<String>) -> Fmt {
    Fmt::Text(s.into())
}

fn append(a: Fmt, b: Fmt) -> Fmt {
    Fmt::Append(Box::new(a), Box::new(b))
}

/// `Format.bracket l f r`: `group (nest l.length (l ++ f ++ r))`.
fn bracket(l: &str, f: Fmt, r: &str) -> Fmt {
    let n = l.chars().count() as i64;
    Fmt::Group(Box::new(Fmt::Nest(
        n,
        Box::new(append(append(text(l), f), text(r))),
    )))
}

/// `Format.joinSep xs ("," ++ line)`.
fn join_comma_line(xs: Vec<Fmt>) -> Fmt {
    let mut it = xs.into_iter().rev();
    let Some(mut acc) = it.next() else {
        return Fmt::Nil;
    };
    for x in it {
        acc = append(append(x, append(text(","), Fmt::Line)), acc);
    }
    acc
}

/// `Json.renderString`: the string quoted, with `escapeAux`'s escapes.
fn render_string(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) >= 0x20 => out.push(c),
            c => out.push_str(&format!("\\u{:04x}", c as u32)),
        }
    }
    out.push('"');
}

fn string_lit(s: &str) -> String {
    let mut out = String::new();
    render_string(s, &mut out);
    out
}

fn number(n: &serde_json::Number) -> String {
    n.to_string()
}

/// `Json.render`.
fn render(v: &Value) -> Fmt {
    match v {
        Value::Null => text("null"),
        Value::Bool(b) => text(if *b { "true" } else { "false" }),
        Value::Number(n) => text(number(n)),
        Value::String(s) => text(string_lit(s)),
        Value::Array(xs) => bracket("[", join_comma_line(xs.iter().map(render).collect()), "]"),
        Value::Object(m) => {
            let mut keys: Vec<&String> = m.keys().collect();
            keys.sort();
            let kvs = keys
                .into_iter()
                .rev()
                .map(|k| {
                    Fmt::Group(Box::new(append(
                        append(text(string_lit(k) + ":"), Fmt::Line),
                        render(&m[k]),
                    )))
                })
                .collect();
            bracket("{", join_comma_line(kvs), "}")
        }
    }
}

#[derive(Default, Clone, Copy)]
struct Space {
    found_line: bool,
    found_flattened_hard_line: bool,
    space: usize,
}

/// `merge w r₁ r₂`.
fn merge(w: usize, r1: Space, r2: impl FnOnce(usize) -> Space) -> Space {
    if r1.space > w || r1.found_line {
        r1
    } else {
        let r2 = r2(w - r1.space);
        Space {
            space: r1.space + r2.space,
            ..r2
        }
    }
}

/// `spaceUptoLine`.
fn space_upto_line(f: &Fmt, flatten: bool, w: usize) -> Space {
    match f {
        Fmt::Nil => Space::default(),
        Fmt::Line => {
            if flatten {
                Space {
                    space: 1,
                    ..Space::default()
                }
            } else {
                Space {
                    found_line: true,
                    ..Space::default()
                }
            }
        }
        Fmt::Text(s) => {
            let nl = s.find('\n');
            Space {
                found_line: nl.is_some(),
                found_flattened_hard_line: flatten && nl.is_some(),
                space: s[..nl.unwrap_or(s.len())].chars().count(),
            }
        }
        Fmt::Append(a, b) => merge(w, space_upto_line(a, flatten, w), |w| {
            space_upto_line(b, flatten, w)
        }),
        Fmt::Nest(_, f) => space_upto_line(f, flatten, w),
        Fmt::Group(f) => space_upto_line(f, true, w),
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Fla {
    Allow(bool),
    Disallow,
}

impl Fla {
    fn should_flatten(self) -> bool {
        self == Fla::Allow(true)
    }
}

#[derive(Clone, Copy)]
struct Item<'a> {
    f: &'a Fmt,
    indent: i64,
}

/// A work group; `items` is a stack (its last element is the list's head).
struct Group<'a> {
    fla: Fla,
    items: Vec<Item<'a>>,
}

/// `spaceUptoLine'` over groups given head first.
fn space_groups<'a>(gs: impl Iterator<Item = &'a Group<'a>>, w: usize) -> Space {
    let mut total = 0usize;
    for g in gs {
        for i in g.items.iter().rev() {
            let rem = w - total;
            let r = space_upto_line(i.f, g.fla.should_flatten(), rem);
            if r.space > rem || r.found_line {
                return Space {
                    space: total + r.space,
                    ..r
                };
            }
            total += r.space;
        }
    }
    Space {
        space: total,
        ..Space::default()
    }
}

struct Out {
    s: String,
    col: usize,
}

impl Out {
    fn push(&mut self, s: &str) {
        self.s.push_str(s);
        self.col += s.chars().count();
    }

    fn newline(&mut self, indent: i64) {
        let n = indent.max(0) as usize;
        self.s.push('\n');
        self.s.extend(std::iter::repeat_n(' ', n));
        self.col = n;
    }
}

/// `pushGroup`: `gs` is a stack (its last element is the head), the new group goes on top.
fn push_group<'a>(items: Vec<Item<'a>>, gs: &mut Vec<Group<'a>>, w: usize, col: usize) {
    let rem = w.saturating_sub(col);
    let g = Group {
        fla: Fla::Allow(true),
        items,
    };
    let r = space_groups(std::iter::once(&g), rem);
    let r2 = merge(rem, r, |w2| space_groups(gs.iter().rev(), w2));
    let fits = !r.found_flattened_hard_line && r2.space <= rem;
    gs.push(Group {
        fla: Fla::Allow(fits),
        items: g.items,
    });
}

/// `Format.pretty f width` (indent and column 0).
fn pretty_fmt(f: &Fmt, w: usize) -> String {
    let mut out = Out {
        s: String::new(),
        col: 0,
    };
    let mut gs: Vec<Group> = vec![Group {
        fla: Fla::Disallow,
        items: vec![Item { f, indent: 0 }],
    }];
    while let Some(g) = gs.last_mut() {
        let Some(i) = g.items.pop() else {
            gs.pop();
            continue;
        };
        let fla = g.fla;
        match i.f {
            Fmt::Nil => {}
            Fmt::Append(a, b) => {
                g.items.push(Item { f: b, ..i });
                g.items.push(Item { f: a, ..i });
            }
            Fmt::Nest(n, f) => g.items.push(Item {
                f,
                indent: i.indent + n,
            }),
            Fmt::Text(s) => match s.find('\n') {
                None => out.push(s),
                Some(_) => {
                    // A newline inside a text (never produced by `Json.render`, whose strings are
                    // escaped): Lean continues with the rest of the text as a new item.
                    unreachable!("Json.render produces no multi-line text")
                }
            },
            Fmt::Line => {
                if fla.should_flatten() {
                    out.push(" ");
                } else {
                    out.newline(i.indent);
                }
            }
            Fmt::Group(f) => {
                if fla.should_flatten() {
                    g.items.push(Item { f, ..i });
                } else {
                    push_group(vec![Item { f, ..i }], &mut gs, w, out.col);
                }
            }
        }
    }
    out.s
}

/// `Json.pretty` (line width 80).
pub fn pretty(v: &Value) -> String {
    pretty_fmt(&render(v), 80)
}

/// `Json.compress`.
pub fn compress(v: &Value) -> String {
    let mut out = String::new();
    compress_into(v, &mut out);
    out
}

fn compress_into(v: &Value, out: &mut String) {
    match v {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => out.push_str(&number(n)),
        Value::String(s) => render_string(s, out),
        Value::Array(xs) => {
            out.push('[');
            for (k, x) in xs.iter().enumerate() {
                if k > 0 {
                    out.push(',');
                }
                compress_into(x, out);
            }
            out.push(']');
        }
        Value::Object(m) => {
            let mut keys: Vec<&String> = m.keys().collect();
            keys.sort();
            out.push('{');
            for (k, key) in keys.into_iter().enumerate() {
                if k > 0 {
                    out.push(',');
                }
                render_string(key, out);
                out.push(':');
                compress_into(&m[key], out);
            }
            out.push('}');
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    /// spec 031 FR3: files written by Lean v4.36.0's Lake, byte for byte.
    #[test]
    fn as_lake_writes_them() {
        let manifest = json!({"version": "1.3.0", "fixedToolchain": false, "name": "nm",
            "lakeDir": ".lake", "packagesDir": ".lake/packages", "packages": []});
        assert_eq!(
            pretty(&manifest),
            "{\"version\": \"1.3.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [],\n \"name\": \"nm\",\n \"lakeDir\": \".lake\",\n \"fixedToolchain\": false}"
        );
        let setup = json!({"name": "Foo.A", "package": "archtest", "isModule": false,
            "importArts": {}, "dynlibs": [], "plugins": [], "options": {}});
        assert_eq!(
            pretty(&setup),
            "{\"plugins\": [],\n \"package\": \"archtest\",\n \"options\": {},\n \"name\": \"Foo.A\",\n \"isModule\": false,\n \"importArts\": {},\n \"dynlibs\": []}"
        );
        assert_eq!(
            pretty(&json!({"a": 1, "b": [true, null]})),
            "{\"b\": [true, null], \"a\": 1}"
        );
        assert_eq!(
            compress(&setup),
            "{\"dynlibs\":[],\"importArts\":{},\"isModule\":false,\"name\":\"Foo.A\",\"options\":{},\"package\":\"archtest\",\"plugins\":[]}"
        );
        assert_eq!(
            compress(&json!("a\"b\\c\nd\u{1}é")),
            "\"a\\\"b\\\\c\\nd\\u0001é\""
        );
    }
}
