//! `cargo xtask panic-positions [--fix]` (spec 036 FR10): the source positions ported code writes
//! into Lean's panic messages, checked against the branch's vendored `stdlib/`.
//!
//! Lean bakes a `panic!`'s position into its message when it compiles the declaration
//! (`mkPanicMessageWithDecl module decl line col msg`, src/Init/Util.lean), so a port prints
//! `PANIC at <decl> <module>:<line>:<col>: <msg>` with numbers copied from one Lean version's
//! sources, and every release moves them. Two forms are recognized:
//! - a string literal holding `PANIC at D M:L:C`;
//! - a call whose arguments hold a declaration name, a module (a string naming a `stdlib/`
//!   module, or a `const` of the file holding one) and then two integer literals, the line and
//!   the column. `core_panic` (slean-lean's CoreM helper) implies `Lean.CoreM`.
//!
//! A position is right when its line and column (in codepoints, from 0, as Lean counts) start a
//! `panic!`, `unreachable!` or `assert!` of the module's source. Otherwise `--fix` moves it to the
//! one site of the declaration that matches: the same message when the port spells it out, else
//! the declaration's only panic site. An ambiguous or missing match fails instead of guessing.

use std::collections::HashMap;
use std::path::{Path, PathBuf};

/// `cargo xtask panic-positions [--fix]`.
pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let fix = args.any(|a| a == "--fix");
    check(&crate::util::repo_root(), fix)
}

/// The check over `root`'s ports, engines and crates against `root/stdlib/src`; with `fix`, the
/// moved positions rewritten in place.
pub fn check(root: &Path, fix: bool) -> Result<(), String> {
    let mut files = Vec::new();
    for d in ["ports", "engines", "crates"] {
        rust_files(&root.join(d), &mut files);
    }
    files.sort();
    let mut sources = Sources::new(root.join("stdlib/src"));
    let (mut checked, mut fixed) = (0usize, 0usize);
    let mut errors = Vec::new();
    for f in &files {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        let mut edits: Vec<(usize, usize, String)> = Vec::new();
        for site in scan(&text) {
            let at = line_of(&text, site.line_span.0);
            match sources.verify(&site) {
                Verdict::Skip => {}
                Verdict::Ok => checked += 1,
                Verdict::Moved(l, c) if fix => {
                    edits.push((site.line_span.0, site.line_span.1, l.to_string()));
                    edits.push((site.col_span.0, site.col_span.1, c.to_string()));
                    fixed += 1;
                }
                Verdict::Moved(l, c) => errors.push(format!(
                    "{rel}:{at}: {} {}:{}:{} is at {}:{l}:{c} in stdlib/",
                    site.decl, site.module, site.line, site.col, site.module
                )),
                Verdict::Reworded(l, c, m) => {
                    if fix {
                        edits.push((site.line_span.0, site.line_span.1, l.to_string()));
                        edits.push((site.col_span.0, site.col_span.1, c.to_string()));
                        fixed += 1;
                    }
                    errors.push(format!(
                        "{rel}:{at}: {} {}:{}:{}: the declaration's panic is at {}:{l}:{c} and reads {:?}, not {:?}",
                        site.decl, site.module, site.line, site.col, site.module, m, site.msg
                    ));
                }
                Verdict::Unresolved(why) => errors.push(format!(
                    "{rel}:{at}: {} {}:{}:{}: no panic there, and {why}",
                    site.decl, site.module, site.line, site.col
                )),
            }
        }
        if !edits.is_empty() {
            edits.sort_by_key(|e| std::cmp::Reverse(e.0));
            let mut out = text.clone();
            for (s, e, r) in edits {
                out.replace_range(s..e, &r);
            }
            std::fs::write(f, out).map_err(|e| format!("{rel}: {e}"))?;
        }
    }
    if fix && fixed > 0 {
        eprintln!("panic-positions: {fixed} position(s) moved to the branch's stdlib/");
    }
    if errors.is_empty() {
        eprintln!("panic-positions: {checked} panic positions match stdlib/");
        Ok(())
    } else {
        Err(format!(
            "panic-positions (spec 036 FR10): {} position(s) don't match the branch's stdlib/{}:\n  {}",
            errors.len(),
            if fix {
                ""
            } else {
                " (`cargo xtask panic-positions --fix` moves the unambiguous ones)"
            },
            errors.join("\n  ")
        ))
    }
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            if p.file_name().is_some_and(|n| n == "target") {
                continue;
            }
            rust_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// The 1-based line of byte offset `at`.
fn line_of(text: &str, at: usize) -> usize {
    text[..at].bytes().filter(|&b| b == b'\n').count() + 1
}

/// One position written in ported code: the panic of `decl` at `module:line:col`, with the byte
/// spans of its line and column digits in the file.
#[derive(Debug, Clone, PartialEq)]
struct Site {
    decl: String,
    module: String,
    line: u32,
    col: u32,
    msg: Option<String>,
    line_span: (usize, usize),
    col_span: (usize, usize),
}

// ----- the Rust side -----

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    /// A string literal: its value, and the byte span of its raw text between the quotes.
    Str(String, usize, usize),
    /// An integer literal and its digits' byte span.
    Int(u64, usize, usize),
    Ident(String),
    Punct(char),
}

/// Rust's tokens, roughly: comments skipped; strings (plain, byte and raw), characters,
/// lifetimes, integers, identifiers and punctuation.
fn lex(text: &str) -> Vec<Tok> {
    let b = text.as_bytes();
    let mut toks = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c.is_ascii_whitespace() {
            i += 1;
        } else if b[i..].starts_with(b"//") {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if b[i..].starts_with(b"/*") {
            let mut depth = 0;
            while i < b.len() {
                if b[i..].starts_with(b"/*") {
                    depth += 1;
                    i += 2;
                } else if b[i..].starts_with(b"*/") {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
        } else if c == b'"' || ((c == b'b' || c == b'c') && b.get(i + 1) == Some(&b'"')) {
            let start = if c == b'"' { i + 1 } else { i + 2 };
            let (value, end) = plain_string(text, start);
            toks.push(Tok::Str(value, start, end));
            i = end + 1;
        } else if let Some(hashes) = raw_string_open(&b[i..]) {
            let prefix = if c == b'r' { 1 } else { 2 };
            let start = i + prefix + hashes + 1;
            let close: Vec<u8> = std::iter::once(b'"')
                .chain(std::iter::repeat_n(b'#', hashes))
                .collect();
            let end = find(b, start, &close).unwrap_or(b.len());
            toks.push(Tok::Str(text[start..end].to_string(), start, end));
            i = end + close.len();
        } else if c == b'\'' {
            // a character literal, else a lifetime
            if b.get(i + 1) == Some(&b'\\') {
                let mut j = i + 2;
                while j < b.len() && b[j] != b'\'' {
                    j += 1;
                }
                i = j + 1;
            } else {
                let ch_len = text[i + 1..].chars().next().map_or(1, char::len_utf8);
                if b.get(i + 1 + ch_len) == Some(&b'\'') {
                    i += 2 + ch_len;
                } else {
                    i += 1;
                    while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                        i += 1;
                    }
                }
            }
        } else if c.is_ascii_digit() {
            let start = i;
            let hex = b[i..].starts_with(b"0x");
            if hex {
                i += 2;
            }
            while i < b.len()
                && (b[i].is_ascii_hexdigit() && hex || b[i].is_ascii_digit() || b[i] == b'_')
            {
                i += 1;
            }
            let digits_end = i;
            // a suffix (`u32`) or a float's rest
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let digits: String = text[start..digits_end]
                .chars()
                .filter(|&c| c != '_')
                .collect();
            let value = if hex {
                u64::from_str_radix(&digits[2..], 16).ok()
            } else {
                digits.parse().ok()
            };
            if b.get(i) == Some(&b'.') && b.get(i + 1).is_some_and(u8::is_ascii_digit) {
                i += 1;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                toks.push(Tok::Punct('0'));
            } else if let Some(v) = value {
                toks.push(Tok::Int(v, start, digits_end));
            }
        } else if c.is_ascii_alphabetic() || c == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            toks.push(Tok::Ident(text[start..i].to_string()));
        } else {
            let ch = text[i..].chars().next().unwrap_or('?');
            toks.push(Tok::Punct(ch));
            i += ch.len_utf8();
        }
    }
    toks
}

/// The number of `#`s of a raw string opening at `b` (`r"`, `r#"`, `br#"`), if one does.
fn raw_string_open(b: &[u8]) -> Option<usize> {
    let rest = if b.starts_with(b"br") || b.starts_with(b"cr") {
        &b[2..]
    } else if b.starts_with(b"r") {
        &b[1..]
    } else {
        return None;
    };
    let hashes = rest.iter().take_while(|&&c| c == b'#').count();
    (rest.get(hashes) == Some(&b'"')).then_some(hashes)
}

fn find(b: &[u8], from: usize, pat: &[u8]) -> Option<usize> {
    (from..b.len().saturating_sub(pat.len() - 1)).find(|&j| b[j..].starts_with(pat))
}

/// A plain string's value from byte `start` (after its quote), and the byte of its closing quote.
fn plain_string(text: &str, start: usize) -> (String, usize) {
    let mut value = String::new();
    let mut chars = text[start..].char_indices().peekable();
    while let Some((k, c)) = chars.next() {
        match c {
            '"' => return (value, start + k),
            '\\' => match chars.next() {
                Some((_, 'n')) => value.push('\n'),
                Some((_, 't')) => value.push('\t'),
                Some((_, 'r')) => value.push('\r'),
                Some((_, '0')) => value.push('\0'),
                Some((_, '\n')) => {
                    while chars.peek().is_some_and(|(_, c)| c.is_whitespace()) {
                        chars.next();
                    }
                }
                Some((_, 'u')) => {
                    let mut hex = String::new();
                    for (_, c) in chars.by_ref() {
                        match c {
                            '{' => {}
                            '}' => break,
                            c => hex.push(c),
                        }
                    }
                    if let Some(c) = u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32) {
                        value.push(c);
                    }
                }
                Some((_, c)) => value.push(c),
                None => {}
            },
            c => value.push(c),
        }
    }
    (value, text.len())
}

/// The positions `text` (a Rust file) writes.
fn scan(text: &str) -> Vec<Site> {
    let toks = lex(text);
    let consts = string_consts(&toks);
    let mut sites = Vec::new();
    for t in &toks {
        if let Tok::Str(_, start, end) = t {
            sites.extend(literal_sites(text, *start, *end));
        }
    }
    for (k, t) in toks.iter().enumerate() {
        if *t == Tok::Punct('(')
            && let Some(site) = call_site(&toks, k, &consts)
        {
            sites.push(site);
        }
    }
    sites
}

/// `const NAME: &str = "…"` items.
fn string_consts(toks: &[Tok]) -> HashMap<String, String> {
    let mut out = HashMap::new();
    for w in toks.windows(7) {
        if let [
            Tok::Ident(k),
            Tok::Ident(name),
            Tok::Punct(':'),
            Tok::Punct('&'),
            Tok::Ident(ty),
            Tok::Punct('='),
            Tok::Str(v, _, _),
        ] = w
            && k == "const"
            && ty == "str"
        {
            out.insert(name.clone(), v.clone());
        }
    }
    out
}

/// The `PANIC at D M:L:C: msg` positions of a string literal whose raw text is
/// `text[start..end]`.
fn literal_sites(text: &str, start: usize, end: usize) -> Vec<Site> {
    let raw = &text[start..end];
    let mut out = Vec::new();
    let mut from = 0;
    while let Some(k) = raw[from..].find("PANIC at ") {
        let at = from + k + "PANIC at ".len();
        from = at;
        let rest = &raw[at..];
        let Some(sp) = rest.find(' ') else { break };
        let decl = &rest[..sp];
        let pos = &rest[sp + 1..];
        let mend = pos
            .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.' || c == '\''))
            .unwrap_or(pos.len());
        let module = &pos[..mend];
        let after = &pos[mend..];
        let Some(nums) = after.strip_prefix(':') else {
            continue;
        };
        let lend = nums
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(nums.len());
        let Some(cnums) = nums[lend..].strip_prefix(':') else {
            continue;
        };
        let cend = cnums
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(cnums.len());
        if decl.contains('{') || module.is_empty() || lend == 0 || cend == 0 {
            continue;
        }
        let (Ok(line), Ok(col)) = (nums[..lend].parse(), cnums[..cend].parse()) else {
            continue;
        };
        let line_at = start + at + sp + 1 + mend + 1;
        let col_at = line_at + lend + 1;
        // the message: the rest of the literal, its escapes and line continuations undone
        let msg = cnums[cend..]
            .strip_prefix(": ")
            .map(|m| plain_string(&format!("{m}\""), 0).0)
            .filter(|m| !m.is_empty());
        out.push(Site {
            decl: decl.to_string(),
            module: module.to_string(),
            line,
            col,
            msg,
            line_span: (line_at, line_at + lend),
            col_span: (col_at, col_at + cend),
        });
    }
    out
}

#[derive(Debug)]
enum Arg {
    Str(String),
    Int(u64, usize, usize),
    Ident(String),
    Other,
}

/// What a call's argument is, when it is a plain literal or name: `"…"`, `&LString::new("…")`,
/// `969`, `Nat::small(46)`, `MODULE`.
fn classify(arg: &[Tok]) -> Arg {
    const WRAPPERS: &[&str] = &[
        "Nat", "small", "from_u64", "lean_obj", "as", "usize", "u32", "u64", "LString", "new",
    ];
    let strs: Vec<&Tok> = arg.iter().filter(|t| matches!(t, Tok::Str(..))).collect();
    let ints: Vec<&Tok> = arg.iter().filter(|t| matches!(t, Tok::Int(..))).collect();
    let idents: Vec<&String> = arg
        .iter()
        .filter_map(|t| match t {
            Tok::Ident(s) => Some(s),
            _ => None,
        })
        .collect();
    let plain = idents.iter().all(|s| WRAPPERS.contains(&s.as_str()));
    match (strs.as_slice(), ints.as_slice()) {
        ([Tok::Str(v, _, _)], []) if plain => Arg::Str(v.clone()),
        ([], [Tok::Int(v, s, e)]) if plain => Arg::Int(*v, *s, *e),
        ([], []) if arg.len() == 1 && idents.len() == 1 => Arg::Ident(idents[0].clone()),
        _ => Arg::Other,
    }
}

/// A Lean declaration's name as a port writes it.
fn is_decl_name(s: &str) -> bool {
    s.contains('.')
        && !s.ends_with('.')
        && !s.contains(char::is_whitespace)
        && s.starts_with(|c: char| c.is_alphabetic() || c == '_')
}

/// The position the call opening at `toks[open]` passes: a declaration, a module and then the
/// line and column.
fn call_site(toks: &[Tok], open: usize, consts: &HashMap<String, String>) -> Option<Site> {
    let callee = match open.checked_sub(1).map(|k| &toks[k]) {
        Some(Tok::Ident(s)) => s.as_str(),
        _ => "",
    };
    // the top-level arguments
    let mut args: Vec<Vec<Tok>> = vec![Vec::new()];
    let mut depth = 0usize;
    for t in &toks[open + 1..] {
        match t {
            Tok::Punct('(' | '[' | '{') => depth += 1,
            Tok::Punct(')' | ']' | '}') if depth == 0 => break,
            Tok::Punct(')' | ']' | '}') => depth -= 1,
            Tok::Punct(',') if depth == 0 => {
                args.push(Vec::new());
                continue;
            }
            _ => {}
        }
        args.last_mut().expect("an argument").push(t.clone());
    }
    let args: Vec<Arg> = args.iter().map(|a| classify(a)).collect();
    let i = (0..args.len().saturating_sub(1))
        .find(|&i| matches!((&args[i], &args[i + 1]), (Arg::Int(..), Arg::Int(..))))?;
    let (Arg::Int(line, ls, le), Arg::Int(col, cs, ce)) = (&args[i], &args[i + 1]) else {
        return None;
    };
    let before = &args[..i];
    let module = if callee == "core_panic" {
        Some("Lean.CoreM".to_string())
    } else {
        before.iter().find_map(|a| match a {
            Arg::Str(s) if s.contains('.') || s.starts_with(char::is_uppercase) => {
                (!s.contains(char::is_whitespace) && module_like(s)).then(|| s.clone())
            }
            Arg::Ident(n) => consts.get(n).cloned(),
            _ => None,
        })
    }?;
    let decl = before.iter().find_map(|a| match a {
        Arg::Str(s) if *s != module && is_decl_name(s) => Some(s.clone()),
        _ => None,
    })?;
    let msg = args.get(i + 2).and_then(|a| match a {
        Arg::Str(s) => Some(s.clone()),
        _ => None,
    });
    Some(Site {
        decl,
        module,
        line: u32::try_from(*line).ok()?,
        col: u32::try_from(*col).ok()?,
        msg,
        line_span: (*ls, *le),
        col_span: (*cs, *ce),
    })
}

/// A module name's shape: dot-separated capitalized components (`Lean.CoreM`, `Init.Prelude`).
fn module_like(s: &str) -> bool {
    s.split('.')
        .all(|c| c.starts_with(|ch: char| ch.is_ascii_uppercase()))
}

// ----- the Lean side -----

/// A panic macro of a Lean source: where it starts and the message it prints.
#[derive(Debug, Clone, PartialEq)]
struct PanicAt {
    line: u32,
    col: u32,
    /// `panic! "…"`'s literal, `unreachable!`'s and `assert!`'s fixed text, else `None`.
    msg: Option<String>,
}

enum Verdict {
    Ok,
    /// Not checkable here: the module has no source under `stdlib/`, or line 0 (a synthesized
    /// position).
    Skip,
    Moved(u32, u32),
    /// The declaration's only panic, whose message is not the port's: its position and message.
    Reworded(u32, u32, Option<String>),
    Unresolved(String),
}

struct Sources {
    root: PathBuf,
    files: HashMap<String, Option<Vec<Vec<char>>>>,
}

impl Sources {
    fn new(root: PathBuf) -> Sources {
        Sources {
            root,
            files: HashMap::new(),
        }
    }

    /// The source lines of `module` (`stdlib/src/<M>.lean`, Lake's under `lake/`).
    fn lines(&mut self, module: &str) -> Option<&Vec<Vec<char>>> {
        let root = self.root.clone();
        self.files
            .entry(module.to_string())
            .or_insert_with(|| {
                let rel = format!("{}.lean", module.replace('.', "/"));
                [root.join(&rel), root.join("lake").join(&rel)]
                    .iter()
                    .find_map(|p| std::fs::read_to_string(p).ok())
                    .map(|s| s.lines().map(|l| l.chars().collect()).collect())
            })
            .as_ref()
    }

    fn verify(&mut self, site: &Site) -> Verdict {
        if site.line == 0 {
            return Verdict::Skip;
        }
        let Some(lines) = self.lines(&site.module) else {
            return Verdict::Skip;
        };
        let panics = panics(lines);
        if let Some(p) = panics
            .iter()
            .find(|p| p.line == site.line && p.col == site.col)
        {
            let assertion = |m: &Option<String>| {
                m.as_deref()
                    .is_some_and(|m| m.starts_with("assertion violation: "))
            };
            return match (&site.msg, &p.msg) {
                (Some(m), Some(pm))
                    if !same_message(m, pm) && !(assertion(&site.msg) && assertion(&p.msg)) =>
                {
                    Verdict::Reworded(p.line, p.col, p.msg.clone())
                }
                _ => Verdict::Ok,
            };
        }
        let region = decl_region(lines, &site.decl);
        // without the declaration's region, a panic counts only inside a definition of the same
        // last name (`outOfBounds`'s panic is never `Array.get!Internal`'s)
        let defs = definitions(lines);
        let last = site
            .decl
            .rsplit('.')
            .next()
            .unwrap_or(&site.decl)
            .to_string();
        let enclosing_is_decl = |line: u32| {
            defs.iter()
                .filter(|(l, _)| *l <= line)
                .max_by_key(|(l, _)| *l)
                .is_some_and(|(_, full)| full.rsplit('.').next() == Some(last.as_str()))
        };
        let in_region = |p: &&PanicAt| match &region {
            Some(r) => r.contains(&p.line),
            None => enclosing_is_decl(p.line),
        };
        let matching: Vec<&PanicAt> = panics
            .iter()
            .filter(in_region)
            .filter(|p| match (&site.msg, &p.msg) {
                (Some(m), Some(pm)) => same_message(m, pm),
                (Some(_), None) => false,
                (None, _) => true,
            })
            .collect();
        if matching.is_empty() && region.is_some() {
            let all: Vec<&PanicAt> = panics.iter().filter(in_region).collect();
            if let [p] = all.as_slice() {
                // an `assert!`'s message prints the elaborated condition (`← x` as a `__do_lift`),
                // which the source doesn't spell: its position is all there is to compare
                let assertion = |m: &Option<String>| {
                    m.as_deref()
                        .is_some_and(|m| m.starts_with("assertion violation: "))
                };
                return if assertion(&p.msg) && assertion(&site.msg) {
                    Verdict::Moved(p.line, p.col)
                } else {
                    Verdict::Reworded(p.line, p.col, p.msg.clone())
                };
            }
        }
        match (matching.as_slice(), region.is_some() || site.msg.is_some()) {
            ([p], true) => Verdict::Moved(p.line, p.col),
            ([], _) => Verdict::Unresolved(format!(
                "no panic of {} matches{}",
                site.decl,
                site.msg
                    .as_ref()
                    .map(|m| format!(" \"{m}\""))
                    .unwrap_or_default()
            )),
            (_, false) => Verdict::Unresolved(format!("{} not found in the source", site.decl)),
            // several panics match: the one still at the port's column, when only one is (the line
            // moved, the code on it didn't)
            (ps, true) if ps.iter().filter(|p| p.col == site.col).count() == 1 => {
                let p = ps.iter().find(|p| p.col == site.col).expect("one match");
                Verdict::Moved(p.line, p.col)
            }
            (ps, true) => Verdict::Unresolved(format!(
                "{} panics of {} match: {}",
                ps.len(),
                site.decl,
                ps.iter()
                    .map(|p| format!("{}:{}", p.line, p.col))
                    .collect::<Vec<_>>()
                    .join(", ")
            )),
        }
    }
}

/// Whether a port's message `m` is the source's `pm`: equal, or up to the port's first
/// interpolation (`{`) when the source's is `s!"…"`.
fn same_message(m: &str, pm: &str) -> bool {
    // `assert!`'s text ends with the source's line break and indentation
    let (m, pm) = (m.trim_end(), pm.trim_end());
    if m == pm {
        return true;
    }
    let cut = |s: &str| s.split('{').next().unwrap_or(s).to_string();
    let (a, b) = (cut(m), cut(pm));
    !a.is_empty()
        && (a.starts_with(&b) || b.starts_with(&a))
        && (m.contains('{') || pm.contains('{'))
}

/// Every `panic!`, `unreachable!` and `assert!` of a source, its column in codepoints from 0.
fn panics(lines: &[Vec<char>]) -> Vec<PanicAt> {
    let mut out = Vec::new();
    for (l, line) in lines.iter().enumerate() {
        let s: String = line.iter().collect();
        if s.trim_start().starts_with("--") {
            continue;
        }
        for (kw, fixed) in [
            ("panic!", None),
            ("unreachable!", Some("unreachable code has been reached")),
            ("assert!", None),
        ] {
            let kwc: Vec<char> = kw.chars().collect();
            let mut c = 0;
            while c + kwc.len() <= line.len() {
                let word_start = c == 0
                    || !(line[c - 1].is_alphanumeric() || line[c - 1] == '_' || line[c - 1] == '.');
                if word_start && line[c..c + kwc.len()] == kwc[..] {
                    let rest: String = line[c + kwc.len()..].iter().collect();
                    let msg = match kw {
                        "panic!" => panic_literal(&rest, &lines[l + 1..(l + 11).min(lines.len())]),
                        "assert!" => Some(format!("assertion violation: {}", rest.trim())),
                        _ => fixed.map(str::to_string),
                    };
                    out.push(PanicAt {
                        line: l as u32 + 1,
                        col: c as u32,
                        msg,
                    });
                    c += kwc.len();
                } else {
                    c += 1;
                }
            }
        }
    }
    out
}

/// `panic! "…"`'s message (`s!"…"` included), read across the `\` line continuations of the
/// `following` lines.
fn panic_literal(rest: &str, following: &[Vec<char>]) -> Option<String> {
    let r = rest.trim_start();
    let r = r.strip_prefix("s!").unwrap_or(r).trim_start();
    let r = r.strip_prefix('"')?;
    let mut text = r.to_string();
    for l in following {
        text.push('\n');
        text.extend(l.iter());
    }
    let mut out = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' => return Some(out),
            '\n' => return Some(out),
            '\\' => match chars.next() {
                // a line continuation: the next line's indentation is skipped
                Some('\n') => {
                    while chars.peek().is_some_and(|c| *c == ' ' || *c == '\t') {
                        chars.next();
                    }
                }
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some(c) => out.push(c),
                None => {}
            },
            c => out.push(c),
        }
    }
    Some(out)
}

/// The lines of `decl`'s definition: from the line defining it (its name resolved against the
/// enclosing `namespace`s) to the line before the next one starting at column 0. A `where` helper
/// (`f.go`) is looked up inside its parent's definition.
fn decl_region(lines: &[Vec<char>], decl: &str) -> Option<std::ops::RangeInclusive<u32>> {
    let user = match decl.strip_prefix("_private.") {
        Some(rest) => rest.split_once(".0.").map_or(rest, |(_, d)| d),
        None => decl,
    };
    let defs = definitions(lines);
    let by = |name: &str| -> Vec<u32> {
        let exact: Vec<u32> = defs
            .iter()
            .filter(|(_, full)| full == name)
            .map(|(l, _)| *l)
            .collect();
        if !exact.is_empty() {
            return exact;
        }
        // the namespaces didn't resolve (an `open … in`, a `mutual` block): the last two
        // components, so that `Array.get!Internal` never finds `List.get!Internal`
        let tail = |s: &str| -> String {
            let parts: Vec<&str> = s.rsplitn(3, '.').collect();
            parts
                .iter()
                .take(2)
                .rev()
                .copied()
                .collect::<Vec<_>>()
                .join(".")
        };
        let want = tail(name);
        defs.iter()
            .filter(|(_, full)| tail(full) == want)
            .map(|(l, _)| *l)
            .collect()
    };
    if let [l] = by(user).as_slice() {
        return Some(region_from(lines, *l));
    }
    // a `where` helper: `parent.helper`, defined inside its parent
    let (parent, helper) = user.rsplit_once('.')?;
    let parents = by(parent);
    let [p] = parents.as_slice() else { return None };
    let pr = region_from(lines, *p);
    let inner: Vec<u32> = pr
        .clone()
        .filter(|&l| {
            let s: String = lines[l as usize - 1].iter().collect();
            let t = s.trim_start();
            let t = t.strip_prefix("where").map_or(t, str::trim_start);
            // `@[noinline] helper (x : α) : β :=`, or `helper : α → β` with its alternatives below
            let mut t = t;
            while let Some(rest) = t.strip_prefix("@[") {
                t = rest.split_once(']').map_or("", |(_, r)| r).trim_start();
            }
            let mut words = t.split_whitespace();
            l != *p
                && words.next() == Some(helper)
                && words
                    .next()
                    .is_some_and(|w| w.starts_with(['(', '{', '[', ':']))
        })
        .collect();
    match inner.as_slice() {
        [d] => Some(*d..=*pr.end()),
        _ => Some(pr),
    }
}

/// Every `def`/`theorem`/`abbrev`/`instance`/`opaque` of a source with the full name it defines:
/// the enclosing `namespace`s, then its (possibly dotted) name; `_root_.` resets them.
fn definitions(lines: &[Vec<char>]) -> Vec<(u32, String)> {
    let mut out = Vec::new();
    // `namespace` names, `section` as `None`
    let mut scopes: Vec<Option<String>> = Vec::new();
    for (k, line) in lines.iter().enumerate() {
        let s: String = line.iter().collect();
        let t = s.trim_start();
        let mut words = t.split_whitespace();
        match words.next() {
            Some("namespace") => {
                if let Some(n) = words.next() {
                    scopes.push(Some(n.to_string()));
                }
                continue;
            }
            Some("mutual") => {
                scopes.push(None);
                continue;
            }
            Some(w)
                if (w == "section"
                    || matches!(w, "public" | "private" | "noncomputable")
                    || w.starts_with("@["))
                    && t.split_whitespace().any(|x| x == "section") =>
            {
                scopes.push(None);
                continue;
            }
            Some("end") => {
                scopes.pop();
                continue;
            }
            _ => {}
        }
        let mut words = t.split_whitespace().peekable();
        while let Some(w) = words.next() {
            if matches!(w, "def" | "theorem" | "abbrev" | "instance" | "opaque") {
                if let Some(n) = words.peek() {
                    let name = n.trim_end_matches(':');
                    let full = match name.strip_prefix("_root_.") {
                        Some(abs) => abs.to_string(),
                        None => scopes
                            .iter()
                            .flatten()
                            .map(String::as_str)
                            .chain(std::iter::once(name))
                            .collect::<Vec<_>>()
                            .join("."),
                    };
                    out.push((k as u32 + 1, full));
                }
                break;
            }
            if !matches!(
                w,
                "private"
                    | "protected"
                    | "public"
                    | "partial"
                    | "unsafe"
                    | "noncomputable"
                    | "nonrec"
            ) && !w.starts_with("@[")
            {
                break;
            }
        }
    }
    out
}

fn region_from(lines: &[Vec<char>], start: u32) -> std::ops::RangeInclusive<u32> {
    let mut end = start;
    for l in start + 1..=(lines.len() as u32) {
        let line = &lines[l as usize - 1];
        let s: String = line.iter().collect();
        // a `where` clause at column 0 still belongs to the definition
        if line
            .first()
            .is_some_and(|c| !c.is_whitespace() && *c != '|' && *c != ')')
            && !(s.starts_with("where")
                || s.starts_with("termination_by")
                || s.starts_with("decreasing_by"))
        {
            break;
        }
        end = l;
    }
    start..=end
}

#[cfg(test)]
mod tests {
    use super::*;

    fn src(s: &str) -> Vec<Vec<char>> {
        s.lines().map(|l| l.chars().collect()).collect()
    }

    /// spec 036 FR10: a `PANIC at` literal and a call passing a declaration, a module and a line
    /// and column are both positions, with their digits' spans; a format placeholder is not.
    #[test]
    fn literal_and_call_positions_are_found() {
        let text = r#"
const MODULE: &str = "Lean.Compiler.LCNF.Basic";
fn f() {
    let a = "PANIC at Lean.Expr.appArg! Lean.Expr:1505:15: application expected";
    let b = format!("PANIC at {decl} Lean.CoreM:{line}:{col}: {msg}");
    panic_at(x, "Lean.Compiler.LCNF.collectType", MODULE, 1126, 9, "unreachable");
    core_panic(unit(), "Lean.recordExtGenAccess", 969, 13, &msg);
    mk_panic_message_with_decl(&LString::new("Init.Data.String.Basic"), &LString::new("String.fromUTF8!"), Nat::small(193), Nat::small(46), &m);
}
"#;
        let sites = scan(text);
        let got: Vec<(String, String, u32, u32)> = sites
            .iter()
            .map(|s| (s.decl.clone(), s.module.clone(), s.line, s.col))
            .collect();
        assert_eq!(
            got,
            vec![
                ("Lean.Expr.appArg!".into(), "Lean.Expr".into(), 1505, 15),
                (
                    "Lean.Compiler.LCNF.collectType".into(),
                    "Lean.Compiler.LCNF.Basic".into(),
                    1126,
                    9
                ),
                (
                    "Lean.recordExtGenAccess".into(),
                    "Lean.CoreM".into(),
                    969,
                    13
                ),
                (
                    "String.fromUTF8!".into(),
                    "Init.Data.String.Basic".into(),
                    193,
                    46
                ),
            ]
        );
        let s = &sites[0];
        assert_eq!(&text[s.line_span.0..s.line_span.1], "1505");
        assert_eq!(&text[s.col_span.0..s.col_span.1], "15");
        assert_eq!(s.msg.as_deref(), Some("application expected"));
    }

    /// spec 036 FR10: columns count codepoints (`→` is one), and a position is right only at a
    /// panic macro; a moved panic is found again by its declaration and message, and two
    /// matching panics are ambiguous rather than guessed.
    #[test]
    fn positions_are_checked_and_moved_by_declaration_and_message() {
        let lean = "def appFn! : Expr → Expr\n  | app f _ => f\n  | _ => panic! \"application expected\"\n\ndef twice : Nat → Nat\n  | 0 => panic! \"no\"\n  | _ => panic! \"no\"\n";
        let lines = src(lean);
        let ps = panics(&lines);
        assert_eq!(
            ps[0],
            PanicAt {
                line: 3,
                col: 9,
                msg: Some("application expected".into())
            }
        );
        let mut sources = Sources::new(PathBuf::new());
        sources.files.insert("M".into(), Some(lines));
        let site = |decl: &str, line, col, msg: Option<&str>| Site {
            decl: decl.into(),
            module: "M".into(),
            line,
            col,
            msg: msg.map(str::to_string),
            line_span: (0, 0),
            col_span: (0, 0),
        };
        assert!(matches!(
            sources.verify(&site("Lean.Expr.appFn!", 3, 9, None)),
            Verdict::Ok
        ));
        assert!(matches!(
            sources.verify(&site(
                "Lean.Expr.appFn!",
                931,
                14,
                Some("application expected")
            )),
            Verdict::Moved(3, 9)
        ));
        assert!(matches!(
            sources.verify(&site("twice", 1, 1, Some("no"))),
            Verdict::Unresolved(_)
        ));
        assert!(matches!(
            sources.verify(&site("Lean.Expr.appFn!", 0, 0, None)),
            Verdict::Skip
        ));
    }
}
