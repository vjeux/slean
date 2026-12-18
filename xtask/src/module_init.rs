//! spec 016: a crate's module initializers as one hand-maintained table
//! (`src/module_init.rs`, `lean_obj::lean_module_init!`), in place of the generated exports'
//! module tables. `cargo xtask abi-gen --module-init --crate <crate>` writes it from the IR (the
//! module tables abi-gen derives, read back), and `cargo xtask abi-verify` checks that it
//! still says what the IR does (each module's imports and phases, the globals its init entries
//! set, its init steps and its `@[extern]` declarations' boxed forms), naming the first module and
//! field that differ.

use std::collections::HashMap;

/// A crate's table, relative to the crate.
pub(crate) const FILE: &str = "src/module_init.rs";

/// One module's entry: its name and its fields' items, in the table's order (absent fields
/// empty; `runtime` absent when it is every import).
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Entry {
    pub module: String,
    pub imports: Vec<String>,
    pub runtime: Option<Vec<String>>,
    pub meta: Vec<String>,
    pub globals: Vec<String>,
    pub scalar_globals: Vec<String>,
    pub steps: Vec<String>,
    pub meta_steps: Vec<String>,
    pub extern_boxed: Vec<String>,
}

/// The items of `s` split at top-level `sep` (outside brackets and strings), trimmed, empty ones
/// dropped.
fn split_items(s: &str, sep: char) -> Vec<String> {
    let (mut out, mut cur, mut depth, mut in_str) = (Vec::new(), String::new(), 0i32, false);
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if in_str {
            cur.push(c);
            if c == '\\' {
                if let Some(n) = chars.next() {
                    cur.push(n);
                }
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => {
                in_str = true;
                cur.push(c);
            }
            '[' | '(' | '{' => {
                depth += 1;
                cur.push(c);
            }
            ']' | ')' | '}' => {
                depth -= 1;
                cur.push(c);
            }
            c if c == sep && depth == 0 => out.push(std::mem::take(&mut cur)),
            c => cur.push(c),
        }
    }
    out.push(cur);
    out.into_iter()
        .map(|i| i.split_whitespace().collect::<Vec<_>>().join(" "))
        .filter(|i| !i.is_empty())
        .collect()
}

/// The text between the bracket at `open` and its match, and the index past the match.
fn bracketed(s: &str, open: usize) -> Option<(&str, usize)> {
    let (mut depth, mut in_str, mut esc) = (0i32, false, false);
    for (i, c) in s[open..].char_indices() {
        if in_str {
            if esc {
                esc = false;
            } else if c == '\\' {
                esc = true;
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '[' | '{' | '(' => depth += 1,
            ']' | '}' | ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some((&s[open + 1..open + i], open + i + 1));
                }
            }
            _ => {}
        }
    }
    None
}

/// `text` without its `//` comments (outside strings).
fn strip_comments(text: &str) -> String {
    text.lines()
        .map(|l| {
            let mut in_str = false;
            let b = l.as_bytes();
            let mut i = 0;
            while i < b.len() {
                match b[i] {
                    b'"' => in_str = !in_str,
                    b'\\' if in_str => i += 1,
                    b'/' if !in_str && b.get(i + 1) == Some(&b'/') => return &l[..i],
                    _ => {}
                }
                i += 1;
            }
            l
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// The entries of the generated exports' module tables (`lean_obj::export! { module … }`), their
/// initializer stems named by `module_of_stem`. A module with a forward, an alias or no init
/// steps has no table entry (pure Rust runs no original): an error.
pub(crate) fn from_exports(
    text: &str,
    module_of_stem: &HashMap<String, String>,
) -> Result<Vec<Entry>, String> {
    let text = strip_comments(text);
    let name_of = |stem: &str| -> Result<String, String> {
        let m = module_of_stem
            .get(stem)
            .ok_or_else(|| format!("{stem}: no module has this initializer stem"))?;
        if lean_abi::module_initializer(m) != stem {
            return Err(format!(
                "{m}: its initializer stem is {stem}, not its name's ({})",
                lean_abi::module_initializer(m)
            ));
        }
        Ok(m.clone())
    };
    let phase = |l: &str| -> Result<Vec<String>, String> {
        split_items(l, ',')
            .iter()
            .map(|s| name_of(s.trim_start_matches("runtime_initialize_")))
            .collect()
    };
    let mut out = Vec::new();
    let mut at = 0;
    while let Some(i) = text[at..].find("lean_obj::export! {") {
        let open = at + i + "lean_obj::export! ".len();
        let (body, end) = bracketed(&text, open).ok_or("an unclosed export! block")?;
        at = end;
        let stmts = split_items(body, ';');
        // One module's entry: `None` for the crate's `entry_points`/`natives` blocks.
        let entry = (|| -> Result<Option<Entry>, String> {
            let mut fields: HashMap<&str, &str> = HashMap::new();
            let mut module = None;
            for stmt in &stmts {
                let stmt = stmt.as_str();
                if let Some(rest) = stmt.strip_prefix("module ") {
                    module = rest
                        .split_once(" = ")
                        .map(|(_, n)| n.trim_matches('"').to_string());
                    continue;
                }
                fields.insert(stmt.split([' ', '[']).next().unwrap_or(""), stmt);
            }
            // The crate's `entry_points [..]` and `natives` blocks have no module.
            let Some(module) = module else {
                return Ok(None);
            };
            let list = |key: &str| -> Result<String, String> {
                let Some(stmt) = fields.get(key) else {
                    return Ok(String::new());
                };
                let open = stmt
                    .find('[')
                    .ok_or_else(|| format!("{module}: {key} has no list"))?;
                Ok(bracketed(stmt, open)
                    .map(|(l, _)| l.to_string())
                    .unwrap_or_default())
            };
            for k in ["forward", "aliases"] {
                let items = list(k)?;
                if !items.trim().is_empty() {
                    return Err(format!(
                        "{module}: `{k}` is not empty (a pure-Rust module forwards and aliases nothing): {}",
                        items.split_whitespace().collect::<Vec<_>>().join(" ")
                    ));
                }
            }
            let imports: Vec<String> = split_items(&list("imports")?, ';')
                .iter()
                .map(|i| name_of(i.split(':').next().unwrap_or("").trim()))
                .collect::<Result<_, _>>()?;
            let (runtime, meta) = match fields.get("phases") {
                Some(p) => {
                    let r = p
                        .find("runtime [")
                        .ok_or_else(|| format!("{module}: phases"))?;
                    let (rt, after) = bracketed(p, r + "runtime ".len()).ok_or("phases")?;
                    let m = p[after..].find('[').map(|i| after + i).ok_or("phases")?;
                    let (mt, _) = bracketed(p, m).ok_or("phases")?;
                    (phase(rt)?, phase(mt)?)
                }
                None => (imports.clone(), Vec::new()),
            };
            let Some(steps) = fields.get("init_steps") else {
                return Err(format!(
                    "{module}: no init steps (pure Rust runs no compiled initializer)"
                ));
            };
            let r = steps
                .find("runtime [")
                .ok_or_else(|| format!("{module}: init_steps"))?;
            let (rs, after) = bracketed(steps, r + "runtime ".len()).ok_or("init_steps")?;
            let m = steps[after..]
                .find('[')
                .map(|i| after + i)
                .ok_or("init_steps")?;
            let (ms, _) = bracketed(steps, m).ok_or("init_steps")?;
            Ok(Some(Entry {
                module: module.clone(),
                runtime: (runtime != imports).then_some(runtime),
                imports,
                meta,
                globals: split_items(&list("globals")?, ','),
                scalar_globals: split_items(&list("scalar_globals")?, ','),
                steps: split_items(rs, ','),
                meta_steps: split_items(ms, ','),
                extern_boxed: split_items(&list("extern_boxed")?, ';'),
            }))
        })();
        match entry {
            Ok(Some(e)) => out.push(e),
            Ok(None) => {}
            // `--keep-going`: the module is left out of the table and reported.
            Err(e) => match crate::lean_export::DEFERRED_FAILURES
                .lock()
                .unwrap()
                .as_mut()
            {
                Some(failures) => failures.push(e),
                None => return Err(e),
            },
        }
    }
    Ok(out)
}

/// The table's text: one entry per module, a field per line, a long list one item per line.
pub(crate) fn render(entries: &[Entry]) -> String {
    let mut s = String::from(
        "//! The initializers of this crate's swapped modules (spec 016): per module, its imports, the\n\
         //! imports each phase initializes when they differ from every import at run time, the globals its\n\
         //! init entries set, its init steps in its compiled initializer's order and its `@[extern]`\n\
         //! declarations' boxed forms. Hand-maintained; `cargo xtask abi-verify` checks it against the IR\n\
         //! (`cargo xtask abi-gen --module-init --crate <crate>` rewrites it from the IR).\n\n\
         lean_obj::lean_module_init! {\n",
    );
    let field = |s: &mut String, key: &str, items: &[String], sep: &str, quote: bool| {
        if items.is_empty() {
            return;
        }
        let items: Vec<String> = items
            .iter()
            .map(|i| if quote { format!("{i:?}") } else { i.clone() })
            .collect();
        let one = format!("        {key} [{}];\n", items.join(&format!("{sep} ")));
        if one.len() <= 100 {
            s.push_str(&one);
        } else {
            s.push_str(&format!("        {key} [\n"));
            for i in &items {
                s.push_str(&format!("            {i}{sep}\n"));
            }
            s.push_str("        ];\n");
        }
    };
    for e in entries {
        s.push_str(&format!("    {:?} {{\n", e.module));
        field(&mut s, "imports", &e.imports, ",", true);
        if let Some(r) = &e.runtime {
            if r.is_empty() {
                s.push_str("        runtime [];\n");
            } else {
                field(&mut s, "runtime", r, ",", true);
            }
        }
        field(&mut s, "meta", &e.meta, ",", true);
        field(&mut s, "globals", &e.globals, ",", false);
        field(&mut s, "scalar_globals", &e.scalar_globals, ",", false);
        field(&mut s, "steps", &e.steps, ",", false);
        field(&mut s, "meta_steps", &e.meta_steps, ",", false);
        field(&mut s, "extern_boxed", &e.extern_boxed, ";", false);
        s.push_str("    }\n");
    }
    s.push_str("}\n");
    s
}

/// A table's entries, read back from its text.
pub(crate) fn parse(text: &str) -> Result<Vec<Entry>, String> {
    let text = strip_comments(text);
    let start = text
        .find("lean_module_init! {")
        .ok_or("no lean_module_init! table")?;
    let open = start + "lean_module_init! ".len();
    let (body, _) = bracketed(&text, open).ok_or("an unclosed lean_module_init! table")?;
    let mut out = Vec::new();
    let mut at = 0;
    while let Some(q) = body[at..].find('"') {
        let q = at + q;
        let close = body[q + 1..]
            .find('"')
            .map(|i| q + 1 + i)
            .ok_or("an unclosed module name")?;
        let module = body[q + 1..close].to_string();
        let open = body[close..]
            .find('{')
            .map(|i| close + i)
            .ok_or_else(|| format!("{module}: no entry"))?;
        let (fields, end) = bracketed(body, open).ok_or_else(|| format!("{module}: unclosed"))?;
        at = end;
        let mut e = Entry {
            module: module.clone(),
            ..Default::default()
        };
        for stmt in split_items(fields, ';') {
            let key = stmt.split([' ', '[']).next().unwrap_or("").to_string();
            let open = stmt
                .find('[')
                .ok_or_else(|| format!("{module}: {key} has no list"))?;
            let (list, _) = bracketed(&stmt, open).ok_or_else(|| format!("{module}: {key}"))?;
            let names = |l: &str| -> Vec<String> {
                split_items(l, ',')
                    .into_iter()
                    .map(|i| i.trim_matches('"').to_string())
                    .collect()
            };
            match key.as_str() {
                "imports" => e.imports = names(list),
                "runtime" => e.runtime = Some(names(list)),
                "meta" => e.meta = names(list),
                "globals" => e.globals = split_items(list, ','),
                "scalar_globals" => e.scalar_globals = split_items(list, ','),
                "steps" => e.steps = split_items(list, ','),
                "meta_steps" => e.meta_steps = split_items(list, ','),
                "extern_boxed" => e.extern_boxed = split_items(list, ';'),
                k => return Err(format!("{module}: `{k}`: not a field of a module's entry")),
            }
        }
        out.push(e);
    }
    Ok(out)
}

/// The first difference between the table the IR asks for and the one written, if any: the
/// module, the field, and what each says.
pub(crate) fn diff(expected: &[Entry], actual: &[Entry]) -> Option<String> {
    let by_module: HashMap<&str, &Entry> = actual.iter().map(|e| (e.module.as_str(), e)).collect();
    for e in expected {
        let Some(a) = by_module.get(e.module.as_str()) else {
            return Some(format!("{}: no entry (the IR swaps it)", e.module));
        };
        let fields: Vec<(&str, String, String)> = vec![
            (
                "imports",
                format!("{:?}", e.imports),
                format!("{:?}", a.imports),
            ),
            (
                "runtime",
                format!("{:?}", e.runtime),
                format!("{:?}", a.runtime),
            ),
            ("meta", format!("{:?}", e.meta), format!("{:?}", a.meta)),
            (
                "globals",
                format!("{:?}", e.globals),
                format!("{:?}", a.globals),
            ),
            (
                "scalar_globals",
                format!("{:?}", e.scalar_globals),
                format!("{:?}", a.scalar_globals),
            ),
            ("steps", format!("{:?}", e.steps), format!("{:?}", a.steps)),
            (
                "meta_steps",
                format!("{:?}", e.meta_steps),
                format!("{:?}", a.meta_steps),
            ),
            (
                "extern_boxed",
                format!("{:?}", e.extern_boxed),
                format!("{:?}", a.extern_boxed),
            ),
        ];
        for (k, x, y) in fields {
            if x != y {
                return Some(format!(
                    "{}: `{k}` differs from the IR's:\n    IR:    {x}\n    table: {y}",
                    e.module
                ));
            }
        }
    }
    let swapped: std::collections::HashSet<&str> =
        expected.iter().map(|e| e.module.as_str()).collect();
    actual
        .iter()
        .find(|a| !swapped.contains(a.module.as_str()))
        .map(|a| {
            format!(
                "{}: an entry for a module the IR does not swap here",
                a.module
            )
        })
}

/// The modules a crate's table swaps, with their imports (their initializer stems) and the
/// globals they define: what the generated exports' readers took from a module table.
pub(crate) fn tables_of(dir: &std::path::Path) -> Vec<Entry> {
    std::fs::read_to_string(dir.join(FILE))
        .ok()
        .and_then(|t| parse(&t).ok())
        .unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016: a module table of the generated exports becomes a table entry (names for
    /// stems, default phases left out, comments and empty fields dropped) that reads back the same,
    /// and a table that says otherwise than the IR is reported at its module and field.
    #[test]
    fn module_tables_become_table_entries_checked_against_the_ir() {
        let exports = "lean_obj::export! {\n    module init_core = \"Init.Core\";\n    initializers runtime_initialize_Init_Core, meta_initialize_Init_Core, initialize_Init_Core;\n    imports [\n        Init_Notation: runtime_initialize_Init_Notation, initialize_Init_Notation;\n        Init_Tactics: runtime_initialize_Init_Tactics, initialize_Init_Tactics;\n    ];\n    phases runtime [runtime_initialize_Init_Notation, runtime_initialize_Init_Tactics] meta [];\n    forward [\n    ];\n    extern_boxed [\n        l_strictAnd___boxed = lean_strict_and(u8, u8) -> u8; // strictAnd (boxed)\n    ];\n    aliases [];\n    globals [];\n    scalar_globals [];\n    init_steps runtime [exported l_instDecidableTrue, init l_f -> l_g] meta [];\n    keep [l_a, l_b];\n}\n\nlean_obj::export! {\n    entry_points [init_core];\n}\n";
        let stems: HashMap<String, String> = [
            ("Init_Core", "Init.Core"),
            ("Init_Notation", "Init.Notation"),
            ("Init_Tactics", "Init.Tactics"),
        ]
        .into_iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect();
        let entries = from_exports(exports, &stems).unwrap();
        assert_eq!(entries.len(), 1);
        let e = &entries[0];
        assert_eq!(e.imports, ["Init.Notation", "Init.Tactics"]);
        assert_eq!(e.runtime, None);
        assert_eq!(e.steps, ["exported l_instDecidableTrue", "init l_f -> l_g"]);
        assert_eq!(
            e.extern_boxed,
            ["l_strictAnd___boxed = lean_strict_and(u8, u8) -> u8"]
        );
        let text = render(&entries);
        assert!(
            text.contains(
                "    \"Init.Core\" {\n        imports [\"Init.Notation\", \"Init.Tactics\"];\n"
            ),
            "{text}"
        );
        assert_eq!(parse(&text).unwrap(), entries);
        assert_eq!(diff(&entries, &parse(&text).unwrap()), None);
        // Red: a step out of order.
        let edited = text.replace(
            "steps [exported l_instDecidableTrue, init l_f -> l_g]",
            "steps [init l_f -> l_g, exported l_instDecidableTrue]",
        );
        let d = diff(&entries, &parse(&edited).unwrap()).unwrap();
        assert!(d.starts_with("Init.Core: `steps` differs"), "{d}");
        // A forward has no table entry.
        let fwd = exports.replace(
            "forward [\n    ];",
            "forward [\n        l_x() -> O;\n    ];",
        );
        assert!(
            from_exports(&fwd, &stems)
                .unwrap_err()
                .contains("`forward` is not empty")
        );
    }
}
