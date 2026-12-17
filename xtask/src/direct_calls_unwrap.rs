//! `cargo xtask direct-calls --unwrap-args <callee>[,<callee>...] [--crate <crate>|all]` (spec 016
//! FR54): once a port is made generic over the views of its arguments, the conversions earlier
//! rewrites put around them (`::lean_obj::retype(x)`, `::lean_obj::retype_ref(x)`,
//! `::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(x))`,
//! `::lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(x))`) leave its type parameters to
//! inference from nothing. This drops them from the arguments of every call of the named callees,
//! each named by the end of its path (`scoped_env_extension::add_entry`).

use std::path::Path;

/// The conversions an argument may be wrapped in: an opening and the closing it needs.
const WRAPPERS: &[(&str, &str)] = &[
    ("lean_obj::retype(", ")"),
    ("lean_obj::retype_ref(", ")"),
    (
        "lean_obj::Value::from_obj(::lean_obj::Value::into_obj(",
        "))",
    ),
    ("lean_obj::Value::from_obj(lean_obj::Value::into_obj(", "))"),
    ("lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(", "))"),
    ("lean_obj::Value::cast_ref(lean_obj::Value::as_obj(", "))"),
];

/// The index just past the bracket closing the one at `open`, skipping string and character
/// literals and comments; `None` when unbalanced.
pub(crate) fn close_of(text: &str, open: usize) -> Option<usize> {
    let b = text.as_bytes();
    let mut depth = 0usize;
    let mut i = open;
    while i < b.len() {
        match b[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    if b[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
            }
            // A character literal (`'('`, `'\''`), not a lifetime (`'a`).
            b'\'' if b.get(i + 2) == Some(&b'\'') => i += 2,
            b'\'' if b.get(i + 1) == Some(&b'\\') => {
                i += 2;
                while i < b.len() && b[i] != b'\'' {
                    i += 1;
                }
            }
            b'/' if b.get(i + 1) == Some(&b'/') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// The argument list `inner` (between a call's parentheses) split at its top-level commas.
fn split_args(inner: &str) -> Vec<&str> {
    let b = inner.as_bytes();
    let mut parts = vec![];
    let mut start = 0;
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'(' | b'[' | b'{' | b'"' | b'\'' | b'/' => {
                if let Some(end) = close_of(inner, i).filter(|_| matches!(b[i], b'(' | b'[' | b'{'))
                {
                    i = end;
                    continue;
                }
                if b[i] == b'"' {
                    // Skip the string literal.
                    i += 1;
                    while i < b.len() && b[i] != b'"' {
                        if b[i] == b'\\' {
                            i += 1;
                        }
                        i += 1;
                    }
                }
            }
            b',' => {
                parts.push(&inner[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    parts.push(&inner[start..]);
    parts
}

/// `arg` without the conversions it is wrapped in (its surrounding whitespace kept), if any.
fn unwrapped(arg: &str) -> Option<String> {
    let lead = arg.len() - arg.trim_start().len();
    let trail = arg.len() - arg.trim_end().len();
    let mut core = arg.trim();
    let mut changed = false;
    loop {
        let body = core.strip_prefix("::").unwrap_or(core);
        let Some(inner) = WRAPPERS.iter().find_map(|(open, close)| {
            let rest = body.strip_prefix(open)?;
            let opened = body.len() - rest.len() - 1;
            // The wrapper's own parentheses close at the very end of the argument.
            (close_of(body, opened) == Some(body.len() - (close.len() - 1)))
                .then(|| rest.strip_suffix(close))
                .flatten()
        }) else {
            break;
        };
        // rustfmt's trailing comma of a multi-line call.
        core = inner
            .trim()
            .strip_suffix(',')
            .unwrap_or(inner.trim())
            .trim();
        changed = true;
    }
    changed.then(|| format!("{}{core}{}", &arg[..lead], &arg[arg.len() - trail..]))
}

/// `text` with the conversions around the arguments of the calls of `callees` dropped, and how
/// many arguments lost one.
pub fn unwrap_args(text: &str, callees: &[String]) -> (String, usize) {
    let mut starts = vec![];
    for callee in callees {
        let mut from = 0;
        while let Some(at) = text[from..].find(callee.as_str()) {
            let s = from + at;
            from = s + callee.len();
            // The whole last segments of a path: `x::f`, not `y_x::f` or `x::f_y`.
            let before = text[..s].chars().next_back();
            if before.is_some_and(|c| c.is_alphanumeric() || c == '_') {
                continue;
            }
            let mut rest = &text[from..];
            if rest.starts_with(|c: char| c.is_alphanumeric() || c == '_') {
                continue;
            }
            // A turbofish (`f::<A, B>(…)`).
            if let Some(t) = rest.strip_prefix("::<") {
                let Some(end) = t.find(">(") else { continue };
                rest = &t[end + 1..];
            }
            let rest_trimmed = rest.trim_start();
            if rest_trimmed.starts_with('(') {
                starts.push(text.len() - rest_trimmed.len());
            }
        }
    }
    starts.sort_unstable();
    starts.dedup();
    let mut out = text.to_string();
    let mut n = 0;
    // Last first: an inner call's edit leaves an outer one's start in place.
    for &open in starts.iter().rev() {
        let Some(close) = close_of(&out, open) else {
            continue;
        };
        let inner = &out[open + 1..close - 1];
        let parts = split_args(inner);
        let mut changed = 0;
        let new: Vec<String> = parts
            .iter()
            .map(|p| match unwrapped(p) {
                Some(u) => {
                    changed += 1;
                    u
                }
                None => p.to_string(),
            })
            .collect();
        if changed > 0 {
            out.replace_range(open + 1..close - 1, &new.join(","));
            n += changed;
        }
    }
    (out, n)
}

/// Runs [`unwrap_args`] over the Rust sources of `krate` (every crate for `all`), generated ones
/// (`src/gen/`) and lean-calls left alone; the number of arguments changed.
pub fn run(root: &Path, krate: &str, callees: &[String]) -> Result<usize, String> {
    let crates: Vec<String> = if krate == "all" {
        let mut v: Vec<String> = std::fs::read_dir(root.join("crates"))
            .map_err(|e| e.to_string())?
            .flatten()
            .filter(|e| e.path().join("src").is_dir())
            .map(|e| e.file_name().to_string_lossy().to_string())
            .filter(|c| c != "lean-calls")
            .collect();
        v.sort();
        v
    } else {
        vec![krate.to_string()]
    };
    let mut n = 0;
    for c in crates {
        let mut stack = vec![root.join("crates").join(&c).join("src")];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            for e in entries.flatten() {
                let p = e.path();
                if p.is_dir() {
                    if p.file_name().is_some_and(|f| f != "gen") {
                        stack.push(p);
                    }
                } else if p.extension().is_some_and(|x| x == "rs") {
                    let text = std::fs::read_to_string(&p).map_err(|e| e.to_string())?;
                    let (new, k) = unwrap_args(&text, callees);
                    if k > 0 {
                        std::fs::write(&p, new).map_err(|e| e.to_string())?;
                        n += k;
                    }
                }
            }
        }
    }
    Ok(n)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR54: the conversions around a generic port's arguments go, the call and other
    /// arguments as they were; a call of another function keeps its conversions.
    #[test]
    fn conversions_around_generic_ports_arguments_go() {
        let callees = vec!["scoped_env_extension::add_entry".to_string()];
        let text = "let e = slean_lean::env::scoped_env_extension::add_entry(\n    ::lean_obj::retype(ext.clone()),\n    env,\n    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(b)),\n);\nlet f = other::add_entry(::lean_obj::retype(x));\n";
        let (out, n) = unwrap_args(text, &callees);
        assert_eq!(n, 2);
        assert_eq!(
            out,
            "let e = slean_lean::env::scoped_env_extension::add_entry(\n    ext.clone(),\n    env,\n    b,\n);\nlet f = other::add_entry(::lean_obj::retype(x));\n"
        );
        // A multi-line wrapper's trailing comma, a turbofish, a nested call, a string.
        let text = "crate::scoped_env_extension::add_entry::<A, B, C>(::lean_obj::retype(\n    f(\"(\", g(1, 2)),\n), \"a, b\")";
        let (out, n) = unwrap_args(text, &callees);
        assert_eq!(n, 1);
        assert_eq!(
            out,
            "crate::scoped_env_extension::add_entry::<A, B, C>(f(\"(\", g(1, 2)), \"a, b\")"
        );
        // A wrapper that is only part of the argument stays.
        let text = "scoped_env_extension::add_entry(::lean_obj::retype(a).clone())";
        assert_eq!(unwrap_args(text, &callees).1, 0);
    }
}
