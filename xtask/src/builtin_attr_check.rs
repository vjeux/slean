//! spec 002 FR19: what a port's builtin attributes register checked against the release's
//! `_regBuiltin` entries (`cargo xtask builtin-attrs [--fix]`): a keyed attribute's key, a
//! parser's category, the doc string (the item's `///` lines under `doc`), the declaration ranges
//! (`range`, `selection`) and `lean_src`'s line. A release that moves or rewords a builtin
//! declaration changes what its compiled original registers; the port's attribute, copied from
//! an older release, would register the old text and positions (hovers, go-to-definition and
//! `builtin_decl_ranges`' oracle output). `--fix` rewrites the ranges, `lean_src` lines and doc
//! strings in place; keys and missing fields are reported.

use proc_macro2::{Delimiter, LineColumn, TokenStream, TokenTree};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

/// `cargo xtask builtin-attrs [--fix]`.
pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let fix = args.any(|a| a == "--fix");
    let (checked, errors) = check(&crate::util::repo_root(), fix)?;
    if errors.is_empty() {
        eprintln!("builtin-attrs: {checked} builtin attributes register what the release does");
        Ok(())
    } else {
        Err(format!(
            "builtin-attrs: {} of {checked} builtin attributes register something else than the release{}:\n  {}",
            errors.len(),
            if fix { " (fixable ones rewritten)" } else { "" },
            errors.join("\n  ")
        ))
    }
}

/// A span of the file: start and end (line 1-based, column in characters).
type Span = (LineColumn, LineColumn);

/// One `#[lean_obj::builtin_…(…)]` attribute and the doc lines of its item before it.
#[derive(Debug)]
struct Site {
    file: PathBuf,
    attr: String,
    line: usize,
    positional: Vec<String>,
    fields: Vec<(String, String, Span)>,
    flags: Vec<String>,
    docs: Vec<(String, Span)>,
}

impl Site {
    fn field(&self, name: &str) -> Option<&(String, String, Span)> {
        self.fields.iter().find(|f| f.0 == name)
    }
}

/// The string literal `t`'s value, if it is one.
fn str_lit(t: &TokenTree) -> Option<String> {
    match t {
        TokenTree::Literal(l) => syn::parse_str::<syn::LitStr>(&l.to_string())
            .ok()
            .map(|s| s.value()),
        _ => None,
    }
}

/// The builtin attributes of `ts` (in any group), each with the doc lines before it.
fn scan(ts: TokenStream, file: &Path, out: &mut Vec<Site>) {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let mut docs: Vec<(String, Span)> = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        if let TokenTree::Punct(p) = &toks[i]
            && p.as_char() == '#'
        {
            let mut j = i + 1;
            if let Some(TokenTree::Punct(b)) = toks.get(j)
                && b.as_char() == '!'
            {
                j += 1;
            }
            if let Some(TokenTree::Group(g)) = toks.get(j)
                && g.delimiter() == Delimiter::Bracket
            {
                attribute(g.stream(), file, &mut docs, out);
                i = j + 1;
                continue;
            }
        }
        if let TokenTree::Group(g) = &toks[i] {
            scan(g.stream(), file, out);
        }
        docs.clear();
        i += 1;
    }
}

/// One attribute's tokens: a doc line kept for the item's next builtin attribute, or a builtin
/// attribute recorded with them.
fn attribute(ts: TokenStream, file: &Path, docs: &mut Vec<(String, Span)>, out: &mut Vec<Site>) {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    if let [TokenTree::Ident(id), TokenTree::Punct(eq), lit] = toks.as_slice()
        && id == "doc"
        && eq.as_char() == '='
    {
        if let Some(v) = str_lit(lit) {
            let s = lit.span();
            docs.push((v, (s.start(), s.end())));
        }
        return;
    }
    // `lean_obj::builtin_x(…)` or `builtin_x(…)`
    let path: Vec<String> = toks
        .iter()
        .take_while(|t| !matches!(t, TokenTree::Group(_)))
        .filter_map(|t| match t {
            TokenTree::Ident(i) => Some(i.to_string()),
            _ => None,
        })
        .collect();
    let Some(name) = path.last().filter(|n| n.starts_with("builtin_")) else {
        return;
    };
    let Some(TokenTree::Group(args)) = toks.last() else {
        return;
    };
    let line = toks[0].span().start().line;
    let mut site = Site {
        file: file.to_path_buf(),
        attr: name.clone(),
        line,
        positional: Vec::new(),
        fields: Vec::new(),
        flags: Vec::new(),
        docs: std::mem::take(docs),
    };
    let arg_toks: Vec<TokenTree> = args.stream().into_iter().collect();
    for seg in arg_toks.split(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == ',')) {
        match seg {
            [lit] => match str_lit(lit) {
                Some(v) => site.positional.push(v),
                None => site.flags.push(lit.to_string()),
            },
            [TokenTree::Ident(k), TokenTree::Punct(eq), lit] if eq.as_char() == '=' => {
                if let Some(v) = str_lit(lit) {
                    let s = lit.span();
                    site.fields.push((k.to_string(), v, (s.start(), s.end())));
                }
            }
            _ => {}
        }
    }
    out.push(site);
}

/// The module of a `lean_src` path (`Lean/Elab/X.lean:17`, `lake/Lake/Y.lean:3`).
fn module_of_src(src: &str) -> Option<(String, usize)> {
    let (path, line) = src.rsplit_once(':')?;
    let path = path.strip_suffix(".lean")?;
    let path = path.strip_prefix("lake/").unwrap_or(path);
    Some((path.replace('/', "."), line.parse().ok()?))
}

/// The byte offset of `lc` in `text`.
fn offset(text: &str, lc: LineColumn) -> usize {
    let mut off = 0;
    for (i, l) in text.split_inclusive('\n').enumerate() {
        if i + 1 == lc.line {
            return off + l.char_indices().nth(lc.column).map_or(l.len(), |(b, _)| b);
        }
        off += l.len();
    }
    text.len()
}

/// The byte offsets of line `line`'s start and of the next line's (1-based).
fn line_bounds(text: &str, line: usize) -> (usize, usize) {
    let mut off = 0;
    for (i, l) in text.split_inclusive('\n').enumerate() {
        if i + 1 == line {
            return (off, off + l.len());
        }
        off += l.len();
    }
    (text.len(), text.len())
}

/// The doc string a site's `///` lines make, as the macros read them: each line without its first
/// space, joined by newlines.
fn doc_text(docs: &[(String, Span)]) -> String {
    docs.iter()
        .map(|(l, _)| l.strip_prefix(' ').unwrap_or(l))
        .collect::<Vec<_>>()
        .join("\n")
}

/// The check over `root`'s ports against the branch's toolchain: how many builtin attributes were
/// checked, and what differs. With `fix`, ranges, `lean_src` lines and doc strings are rewritten.
pub fn check(root: &Path, fix: bool) -> Result<(usize, Vec<String>), String> {
    let mut files = Vec::new();
    crate::util::walk(&root.join("ports"), &mut files);
    files.retain(|f| f.extension().is_some_and(|e| e == "rs"));
    files.sort();
    let mut sites = Vec::new();
    let mut texts: BTreeMap<PathBuf, String> = BTreeMap::new();
    for f in &files {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        if !text.contains("builtin_") {
            continue;
        }
        let Ok(ts) = text.parse::<TokenStream>() else {
            continue;
        };
        scan(ts, f, &mut sites);
        texts.insert(f.clone(), text);
    }
    let search = vec![crate::abi_gen::resolve_sysroot()?.join("lib").join("lean")];
    let mut modules: HashMap<String, Option<BTreeMap<String, crate::builtin_attrs::Fr19>>> =
        HashMap::new();
    // The declarations some site registers a doc string for.
    let mut documented: HashMap<String, bool> = HashMap::new();
    let mut errors = Vec::new();
    let mut edits: BTreeMap<PathBuf, Vec<(usize, usize, String)>> = BTreeMap::new();
    let mut checked = 0;
    for s in &sites {
        let (Some((_, decl, _)), Some((_, src, src_span))) = (s.field("decl"), s.field("lean_src"))
        else {
            continue;
        };
        let Some((module, src_line)) = module_of_src(src) else {
            continue;
        };
        let regs = modules.entry(module.clone()).or_insert_with(|| {
            crate::builtin_attrs::fr19_module(&search, &module)
                .ok()
                .map(|(m, _)| m)
        });
        let Some(regs) = regs else {
            continue;
        };
        checked += 1;
        let rel = s.file.strip_prefix(root).unwrap_or(&s.file).display();
        let at = format!("{rel}:{}: {decl} ({})", s.line, s.attr);
        let reg = regs.get(decl);
        let text = &texts[&s.file];
        // This site's rewrites (byte range, replacement).
        let mut mine: Vec<(usize, usize, String)> = Vec::new();
        let lit = |span: &Span, new: &str| {
            (
                offset(text, span.0),
                offset(text, span.1),
                format!("{new:?}"),
            )
        };
        // A keyed attribute or parser the release does not register for the declaration.
        let keyed_kind = s.attr == "builtin_parser"
            || crate::builtin_attrs::keyed_attribute_names().contains(&s.attr.as_str());
        if keyed_kind
            && !reg.is_some_and(|r| {
                r.keys.iter().any(|(a, _)| *a == s.attr)
                    || (s.attr == "builtin_parser" && matches!(r.parser, Some(Ok(_))))
            })
        {
            errors.push(format!("{at}: the release registers no {} for it", s.attr));
        }
        // The key or category of the attribute's registration.
        if let Some(r) = reg {
            let keys: Vec<&String> = r
                .keys
                .iter()
                .filter(|(a, _)| *a == s.attr)
                .map(|(_, k)| k)
                .collect();
            match &r.parser {
                _ if !keys.is_empty() => {
                    if !s.positional.first().is_some_and(|k| keys.contains(&k)) {
                        errors.push(format!(
                            "{at}: key {:?}, the release's {keys:?}",
                            s.positional.first()
                        ));
                    }
                }
                Some(Ok((cat, _, _))) if s.attr == "builtin_parser" => {
                    if s.positional.first() != Some(cat) {
                        errors.push(format!(
                            "{at}: category {:?}, the release's {cat:?}",
                            s.positional.first()
                        ));
                    }
                }
                _ => {}
            }
        }
        // The declaration ranges and `lean_src`'s line.
        let ranges = reg
            .and_then(|r| r.range.as_ref())
            .and_then(|r| r.as_ref().ok());
        match (ranges, s.field("range"), s.field("selection")) {
            (Some(r), Some(range), Some(sel)) => {
                for ((name, have, span), want) in [
                    (range, crate::builtin_attrs::fr19_range_text(&r.0)),
                    (sel, crate::builtin_attrs::fr19_range_text(&r.1)),
                ] {
                    if *have != want {
                        errors.push(format!("{at}: {name} {have:?}, the release's {want:?}"));
                        mine.push(lit(span, &want));
                    }
                }
                let want_line = (r.0).0.0 as usize;
                if src_line != want_line {
                    let want = format!("{}:{want_line}", src.rsplit_once(':').unwrap().0);
                    errors.push(format!("{at}: lean_src {src:?}, the release's {want:?}"));
                    mine.push(lit(src_span, &want));
                }
            }
            (None, Some(_), _) => errors.push(format!(
                "{at}: registers ranges the release registers none of"
            )),
            (Some(_), None, _) if s.flags.iter().any(|f| f == "doc") => {
                errors.push(format!("{at}: registers no ranges, the release does"))
            }
            _ => {}
        }
        // The doc string, which the item's first attribute with `doc` registers.
        if s.flags.iter().any(|f| f == "doc") {
            documented.insert(decl.clone(), true);
            match reg.and_then(|r| r.doc.as_ref()) {
                Some(Ok(want)) => {
                    if doc_text(&s.docs) != *want {
                        errors.push(format!("{at}: its doc string is not the release's"));
                        if !s.docs.is_empty() {
                            let first = s.docs[0].1.0.line;
                            let last = s.docs[s.docs.len() - 1].1.1.line;
                            let (start, _) = line_bounds(text, first);
                            let (_, end) = line_bounds(text, last);
                            let indent: String = text[start..]
                                .chars()
                                .take_while(|c| *c == ' ' || *c == '\t')
                                .collect();
                            mine.push((
                                start,
                                end,
                                crate::builtin_attrs::fr19_doc_lines(want, &indent),
                            ));
                        }
                    }
                }
                Some(Err(e)) => errors.push(format!("{at}: the release's doc string: {e}")),
                None => errors.push(format!(
                    "{at}: registers a doc string, the release registers none"
                )),
            }
        } else if reg.is_some_and(|r| matches!(r.doc, Some(Ok(_)))) {
            documented.entry(decl.clone()).or_insert(false);
        }
        if fix && !mine.is_empty() {
            edits.entry(s.file.clone()).or_default().extend(mine);
        }
    }
    for (decl, has) in &documented {
        if !has {
            errors.push(format!(
                "{decl}: the release registers its doc string, no attribute of it says `doc`"
            ));
        }
    }
    if fix {
        for (f, mut es) in edits {
            es.sort_by_key(|e| std::cmp::Reverse(e.0));
            es.dedup_by_key(|e| e.0);
            let mut text = texts[&f].clone();
            for (s, e, r) in es {
                text.replace_range(s..e, &r);
            }
            std::fs::write(&f, text).map_err(|e| format!("{}: {e}", f.display()))?;
        }
    }
    errors.sort();
    Ok((checked, errors))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR19: a builtin attribute is read with its item's doc lines before it (through
    /// other attributes), its leading key, its fields with their spans and its flags; the
    /// `lean_src` path names its module.
    #[test]
    fn builtin_attributes_are_read_with_their_doc_lines() {
        let src = "/// First line.\n///\n/// last\n#[lean_obj::builtin_tactic(\n    \"Lean.Parser.Tactic.foo\",\n    decl = \"Lean.Elab.Tactic.evalFoo\",\n    lean_src = \"Lean/Elab/Tactic/Foo.lean:12\",\n    doc,\n    range = \"12:0-14:3\",\n    selection = \"13:4-13:11\"\n)]\n#[lean_obj::lean_export(\"Lean.Elab.Tactic.evalFoo\")]\npub fn eval_foo() {}\n/// Not this one's.\nfn g() {}\n#[lean_obj::builtin_doc(decl = \"X.y\", lean_src = \"lake/Lake/Z.lean:3\")]\nfn h() {}\n";
        let mut sites = Vec::new();
        scan(src.parse().unwrap(), Path::new("f.rs"), &mut sites);
        assert_eq!(sites.len(), 2);
        let s = &sites[0];
        assert_eq!(s.attr, "builtin_tactic");
        assert_eq!(s.line, 4);
        assert_eq!(s.positional, ["Lean.Parser.Tactic.foo"]);
        assert_eq!(s.flags, ["doc"]);
        assert_eq!(doc_text(&s.docs), "First line.\n\nlast");
        let (_, range, span) = s.field("range").unwrap();
        assert_eq!(range, "12:0-14:3");
        assert_eq!(
            &src[offset(src, span.0)..offset(src, span.1)],
            "\"12:0-14:3\""
        );
        assert!(sites[1].docs.is_empty());
        assert_eq!(
            module_of_src("Lean/Elab/Tactic/Foo.lean:12"),
            Some(("Lean.Elab.Tactic.Foo".to_string(), 12))
        );
        assert_eq!(
            module_of_src("lake/Lake/Z.lean:3"),
            Some(("Lake.Z".to_string(), 3))
        );
    }
}
