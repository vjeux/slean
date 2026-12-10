//! `cargo xtask c-closed <file.c> <prefix>`: the closed constants (`static const lean_*_object`
//! values) of Lean-generated C whose names start with `<prefix>`, decoded into Lean values, so a
//! port can build exactly what compiled code does (quotation identifiers' preresolved names,
//! node kinds, atoms): strings, names (`Name.str`/`Name.num` with their hash bytes),
//! constructors (`C<tag>(fields…)`), boxed scalars, and the constants computed at initialization
//! (`lean_obj_once`), shown with the call that computes them.

use std::collections::HashMap;

enum Val {
    Str(String),
    Ctor(u32, Vec<Item>),
    Alias(String),
    Init(String),
}

enum Item {
    Ref(String),
    Scalar(u64),
    Bytes,
}

fn parse_items(s: &str) -> Vec<Item> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in s.chars() {
        match c {
            '(' => {
                depth += 1;
                cur.push(c);
            }
            ')' => {
                depth -= 1;
                cur.push(c);
            }
            ',' if depth == 0 => {
                out.push(cur.trim().to_string());
                cur.clear();
            }
            _ => cur.push(c),
        }
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_string());
    }
    out.into_iter()
        .map(|t| {
            if let Some(i) = t.find('&') {
                let name: String = t[i + 1..]
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                Item::Ref(name)
            } else if t.starts_with("LEAN_SCALAR_PTR_LITERAL") {
                Item::Bytes
            } else if let Some(i) = t.find("(size_t)(") {
                let n: String = t[i + 9..]
                    .chars()
                    .take_while(|c| c.is_ascii_digit())
                    .collect();
                Item::Scalar(n.parse().unwrap_or(0))
            } else {
                Item::Bytes
            }
        })
        .collect()
}

fn unescape(s: &str) -> String {
    let mut out = String::new();
    let mut it = s.chars();
    while let Some(c) = it.next() {
        if c == '\\' {
            match it.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('r') => out.push('\r'),
                Some(o) => out.push(o),
                None => {}
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn parse(text: &str) -> HashMap<String, Val> {
    let mut m = HashMap::new();
    for line in text.lines() {
        let l = line.trim();
        if let Some(rest) = l.strip_prefix("static const lean_string_object ") {
            let name: String = rest.chars().take_while(|c| *c != ' ').collect();
            if let Some(i) = rest.find(".m_data = \"") {
                let body = &rest[i + 11..];
                let end = body.rfind('"').unwrap_or(body.len());
                m.insert(name, Val::Str(unescape(&body[..end])));
            }
        } else if let Some(rest) = l.strip_prefix("static const lean_ctor_object ") {
            let name: String = rest.chars().take_while(|c| *c != ' ').collect();
            let tag = rest
                .find(".m_tag = ")
                .map(|i| {
                    rest[i + 9..]
                        .chars()
                        .take_while(|c| c.is_ascii_digit())
                        .collect::<String>()
                })
                .and_then(|t| t.parse().ok())
                .unwrap_or(0);
            let items = rest
                .find(".m_objs = {")
                .map(|i| {
                    let body = &rest[i + 11..];
                    let end = body.rfind("}}").unwrap_or(body.len());
                    parse_items(&body[..end])
                })
                .unwrap_or_default();
            m.insert(name, Val::Ctor(tag, items));
        } else if let Some(rest) = l.strip_prefix("static const lean_object* ") {
            let name: String = rest.chars().take_while(|c| *c != ' ').collect();
            if let Some(i) = rest.find('&') {
                let target: String = rest[i + 1..]
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                m.insert(name, Val::Alias(target));
            }
        }
    }
    // constants computed at initialization: the body of `_init_<name>`
    let mut cur: Option<String> = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("static lean_object* _init_") {
            cur = Some(rest.chars().take_while(|c| *c != '(').collect());
            continue;
        }
        if let Some(n) = &cur {
            let l = line.trim();
            if l.contains(" = l_") || l.contains(" = lean_") {
                let call = l
                    .split(" = ")
                    .nth(1)
                    .unwrap_or("")
                    .trim_end_matches(';')
                    .to_string();
                if !m.contains_key(n) {
                    m.insert(n.clone(), Val::Init(call));
                }
            }
            if line.starts_with('}') {
                cur = None;
            }
        }
    }
    m
}

fn show(m: &HashMap<String, Val>, name: &str, depth: usize) -> String {
    if depth > 40 {
        return "…".into();
    }
    match m.get(name) {
        None => format!("<{name}>"),
        Some(Val::Alias(t)) => show(m, t, depth + 1),
        Some(Val::Init(call)) => format!("init({call})"),
        Some(Val::Str(s)) => format!("{s:?}"),
        Some(Val::Ctor(tag, items)) => {
            let item = |it: &Item| match it {
                Item::Ref(r) => show(m, r, depth + 1),
                Item::Scalar(k) => format!("{k}"),
                Item::Bytes => "#".into(),
            };
            let refs: Vec<&Item> = items.iter().filter(|i| !matches!(i, Item::Bytes)).collect();
            let has_hash = items.iter().any(|i| matches!(i, Item::Bytes));
            // `Name.str p s` / `Name.num p n` (with their hash)
            if has_hash && refs.len() == 2 {
                let p = item(refs[0]);
                let p = if p == "0" {
                    String::new()
                } else {
                    format!("{}.", p.trim_start_matches('`'))
                };
                match (tag, refs[1]) {
                    (1, Item::Ref(r)) if matches!(m.get(r.as_str()), Some(Val::Str(_))) => {
                        if let Some(Val::Str(s)) = m.get(r.as_str()) {
                            return format!("`{p}{s}");
                        }
                    }
                    (2, Item::Scalar(k)) => return format!("`{p}{k}"),
                    _ => {}
                }
            }
            let fields: Vec<String> = items
                .iter()
                .filter(|i| !matches!(i, Item::Bytes))
                .map(item)
                .collect();
            format!("C{tag}({})", fields.join(", "))
        }
    }
}

pub fn run(args: &[String]) -> Result<(), String> {
    let [file, prefix] = args else {
        return Err("usage: cargo xtask c-closed <file.c> <closed-constant prefix>".into());
    };
    let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
    let m = parse(&text);
    let mut names: Vec<&String> = m
        .keys()
        .filter(|k| {
            k.starts_with(prefix.as_str()) && !k.contains("_value_aux_") && !k.ends_with("_value")
        })
        .collect();
    names.sort_by_key(|n| {
        let num: String = n
            .rsplit("closed__")
            .next()
            .unwrap_or("")
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .collect();
        (
            n.split("closed__").next().unwrap_or("").to_string(),
            num.parse::<u64>().unwrap_or(0),
        )
    });
    for n in names {
        let short = n.rsplit("___").next().unwrap_or(n);
        println!("{short} = {}", show(&m, n, 0));
    }
    Ok(())
}
