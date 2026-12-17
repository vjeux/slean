//! spec 016 FR67: a macro-by-example expander for the `#[lean_export]` scanner: the items a
//! crate's own `macro_rules!` generate, so a function a macro writes (with the attributes its
//! invocation forwards through `$(#[$m:meta])*`) is read like one written out.

use proc_macro2::{Delimiter, Group, Ident, TokenStream, TokenTree};
use quote::ToTokens;
use std::collections::HashMap;
use syn::parse::discouraged::Speculative;
use syn::parse::{ParseStream, Parser};

/// One `macro_rules!` definition: its rules, in order.
pub(crate) struct Macro {
    rules: Vec<(Vec<Matcher>, TokenStream)>,
    /// Each rule's matcher and transcriber as written (their spans: `forwarding_insertions`).
    rules_src: Vec<(TokenStream, TokenStream)>,
}

/// A matcher's element.
#[derive(Clone, Debug)]
enum Matcher {
    /// A token to match exactly (an identifier, a punctuation, a literal).
    Token(TokenTree),
    /// A delimited group, matched by its own matchers.
    Group(Delimiter, Vec<Matcher>),
    /// `$name:fragment`.
    Var(String, String),
    /// `$( … ) sep? op`.
    Rep(Vec<Matcher>, Vec<TokenTree>, char),
}

/// A variable's binding: its tokens (and fragment), or one binding per repetition.
#[derive(Clone, Debug)]
enum Binding {
    Leaf(TokenStream, String),
    Seq(Vec<Binding>),
}

/// A `macro_rules!` body (`(matcher) => { transcriber }; …`).
pub(crate) fn parse_macro_rules(body: TokenStream) -> Result<Macro, String> {
    let toks: Vec<TokenTree> = body.into_iter().collect();
    let mut rules = Vec::new();
    let mut rules_src = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        let TokenTree::Group(m) = &toks[i] else {
            return Err(format!("macro_rules!: a matcher, found `{}`", toks[i]));
        };
        match (toks.get(i + 1), toks.get(i + 2)) {
            (Some(TokenTree::Punct(a)), Some(TokenTree::Punct(b)))
                if a.as_char() == '=' && b.as_char() == '>' => {}
            _ => return Err("macro_rules!: `=>` after a matcher".into()),
        }
        let Some(TokenTree::Group(t)) = toks.get(i + 3) else {
            return Err("macro_rules!: a transcriber after `=>`".into());
        };
        rules.push((parse_matcher(m.stream())?, t.stream()));
        rules_src.push((m.stream(), t.stream()));
        i += 4;
        if let Some(TokenTree::Punct(p)) = toks.get(i)
            && p.as_char() == ';'
        {
            i += 1;
        }
    }
    Ok(Macro { rules, rules_src })
}

/// The repetition operator and separator after `$( … )` at `toks[i]` (the group), and how many
/// tokens they take with the group. A separator is one of rustc's tokens: one token, or a run of
/// joined punctuation (`$( … )::+`'s `::`) up to the operator.
fn repetition(toks: &[TokenTree], i: usize) -> Option<(Vec<TokenTree>, char, usize)> {
    let op = |t: Option<&TokenTree>| match t {
        Some(TokenTree::Punct(p)) if matches!(p.as_char(), '*' | '+' | '?') => Some(p.as_char()),
        _ => None,
    };
    if let Some(o) = op(toks.get(i + 1)) {
        return Some((Vec::new(), o, 2));
    }
    let mut sep = vec![toks.get(i + 1)?.clone()];
    let mut j = i + 2;
    let mut joint =
        matches!(&sep[0], TokenTree::Punct(p) if p.spacing() == proc_macro2::Spacing::Joint);
    while joint && op(toks.get(j)).is_none() {
        match toks.get(j) {
            Some(TokenTree::Punct(p)) => {
                joint = p.spacing() == proc_macro2::Spacing::Joint;
                sep.push(toks[j].clone());
                j += 1;
            }
            _ => break,
        }
    }
    let o = op(toks.get(j))?;
    Some((sep, o, j - i + 1))
}

fn parse_matcher(ts: TokenStream) -> Result<Vec<Matcher>, String> {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        match &toks[i] {
            TokenTree::Punct(p) if p.as_char() == '$' => match toks.get(i + 1) {
                Some(TokenTree::Ident(name)) => match (toks.get(i + 2), toks.get(i + 3)) {
                    (Some(TokenTree::Punct(c)), Some(TokenTree::Ident(frag)))
                        if c.as_char() == ':' =>
                    {
                        out.push(Matcher::Var(name.to_string(), frag.to_string()));
                        i += 4;
                    }
                    _ => return Err(format!("macro_rules!: `${name}` with no fragment")),
                },
                Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis => {
                    let (sep, op, n) = repetition(&toks, i + 1)
                        .ok_or("macro_rules!: `$( … )` with no repetition operator")?;
                    out.push(Matcher::Rep(parse_matcher(g.stream())?, sep, op));
                    i += 1 + n;
                }
                _ => return Err("macro_rules!: a `$` that starts nothing".into()),
            },
            TokenTree::Group(g) => {
                out.push(Matcher::Group(g.delimiter(), parse_matcher(g.stream())?));
                i += 1;
            }
            t => {
                out.push(Matcher::Token(t.clone()));
                i += 1;
            }
        }
    }
    Ok(out)
}

fn same_token(a: &TokenTree, b: &TokenTree) -> bool {
    match (a, b) {
        (TokenTree::Ident(x), TokenTree::Ident(y)) => x == y,
        (TokenTree::Punct(x), TokenTree::Punct(y)) => x.as_char() == y.as_char(),
        (TokenTree::Literal(x), TokenTree::Literal(y)) => x.to_string() == y.to_string(),
        _ => false,
    }
}

fn parse_fragment(input: ParseStream, frag: &str) -> syn::Result<TokenStream> {
    Ok(match frag {
        "ident" => input
            .call(<Ident as syn::ext::IdentExt>::parse_any)?
            .to_token_stream(),
        "expr" => input.parse::<syn::Expr>()?.to_token_stream(),
        "ty" => input.parse::<syn::Type>()?.to_token_stream(),
        "path" => input.parse::<syn::Path>()?.to_token_stream(),
        "meta" => input.parse::<syn::Meta>()?.to_token_stream(),
        "tt" => input.parse::<TokenTree>()?.to_token_stream(),
        "literal" => input.parse::<syn::Lit>()?.to_token_stream(),
        "block" => input.parse::<syn::Block>()?.to_token_stream(),
        "pat" | "pat_param" => syn::Pat::parse_single(input)?.to_token_stream(),
        "vis" => input.parse::<syn::Visibility>()?.to_token_stream(),
        "lifetime" => input.parse::<syn::Lifetime>()?.to_token_stream(),
        "item" => input.parse::<syn::Item>()?.to_token_stream(),
        "stmt" => input.parse::<syn::Stmt>()?.to_token_stream(),
        f => return Err(input.error(format!("fragment `{f}`"))),
    })
}

/// The variables a matcher binds.
fn vars_of(ms: &[Matcher], out: &mut Vec<String>) {
    for m in ms {
        match m {
            Matcher::Var(n, _) => out.push(n.clone()),
            Matcher::Group(_, inner) | Matcher::Rep(inner, ..) => vars_of(inner, out),
            Matcher::Token(_) => {}
        }
    }
}

fn match_seq(
    input: ParseStream,
    ms: &[Matcher],
    b: &mut HashMap<String, Binding>,
) -> syn::Result<()> {
    for m in ms {
        match m {
            Matcher::Token(t) => {
                let got: TokenTree = input.parse()?;
                if !same_token(t, &got) {
                    return Err(input.error(format!("expected `{t}`")));
                }
            }
            Matcher::Group(d, inner) => {
                let got: TokenTree = input.parse()?;
                let TokenTree::Group(g) = got else {
                    return Err(input.error("expected a group"));
                };
                if g.delimiter() != *d {
                    return Err(input.error("a group of another delimiter"));
                }
                let inner_b = (|s: ParseStream| {
                    let mut bb = HashMap::new();
                    match_seq(s, inner, &mut bb)?;
                    if s.is_empty() {
                        Ok(bb)
                    } else {
                        Err(s.error("unexpected tokens"))
                    }
                })
                .parse2(g.stream())?;
                b.extend(inner_b);
            }
            Matcher::Var(name, frag) => {
                let ts = parse_fragment(input, frag)?;
                b.insert(name.clone(), Binding::Leaf(ts, frag.clone()));
            }
            Matcher::Rep(inner, sep, op) => {
                let mut iters: Vec<HashMap<String, Binding>> = Vec::new();
                loop {
                    if *op == '?' && iters.len() == 1 {
                        break;
                    }
                    let fork = input.fork();
                    if !iters.is_empty() && !sep.is_empty() {
                        let mut ok = true;
                        for s in sep {
                            match fork.parse::<TokenTree>() {
                                Ok(t) if same_token(s, &t) => {}
                                _ => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if !ok {
                            break;
                        }
                    }
                    let mut bb = HashMap::new();
                    if fork.is_empty() || match_seq(&fork, inner, &mut bb).is_err() {
                        break;
                    }
                    input.advance_to(&fork);
                    iters.push(bb);
                }
                if *op == '+' && iters.is_empty() {
                    return Err(input.error("expected a repetition"));
                }
                let mut names = Vec::new();
                vars_of(inner, &mut names);
                for n in names {
                    let seq = iters
                        .iter()
                        .map(|it| it.get(&n).cloned().unwrap_or(Binding::Seq(Vec::new())))
                        .collect();
                    b.insert(n, Binding::Seq(seq));
                }
            }
        }
    }
    Ok(())
}

/// The variables a transcriber's tokens use (`$name`, at any depth).
fn used_vars(ts: &TokenStream, out: &mut Vec<String>) {
    let toks: Vec<TokenTree> = ts.clone().into_iter().collect();
    for (i, t) in toks.iter().enumerate() {
        match t {
            TokenTree::Punct(p) if p.as_char() == '$' => {
                if let Some(TokenTree::Ident(n)) = toks.get(i + 1) {
                    out.push(n.to_string());
                }
            }
            TokenTree::Group(g) => used_vars(&g.stream(), out),
            _ => {}
        }
    }
}

fn transcribe(ts: TokenStream, b: &HashMap<String, Binding>) -> Result<TokenStream, String> {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let mut out = TokenStream::new();
    let mut i = 0;
    while i < toks.len() {
        match &toks[i] {
            TokenTree::Punct(p) if p.as_char() == '$' => match toks.get(i + 1) {
                Some(TokenTree::Ident(name)) if name == "crate" => {
                    out.extend([TokenTree::Ident(Ident::new("crate", name.span()))]);
                    i += 2;
                }
                Some(TokenTree::Ident(name)) => {
                    match b.get(&name.to_string()) {
                        // An expression keeps its precedence (an invisible group, as rustc's).
                        Some(Binding::Leaf(t, f)) if f == "expr" => {
                            out.extend([TokenTree::Group(Group::new(Delimiter::None, t.clone()))])
                        }
                        Some(Binding::Leaf(t, _)) => out.extend(t.clone()),
                        Some(Binding::Seq(_)) => {
                            return Err(format!("`${name}` is still repeating here"));
                        }
                        None => out.extend([toks[i].clone(), toks[i + 1].clone()]),
                    }
                    i += 2;
                }
                Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis => {
                    let (sep, _, n) =
                        repetition(&toks, i + 1).ok_or("`$( … )` with no repetition operator")?;
                    let mut names = Vec::new();
                    used_vars(&g.stream(), &mut names);
                    let seqs: Vec<(&String, &Vec<Binding>)> = names
                        .iter()
                        .filter_map(|n| match b.get(n) {
                            Some(Binding::Seq(s)) => Some((n, s)),
                            _ => None,
                        })
                        .collect();
                    let Some(len) = seqs.first().map(|(_, s)| s.len()) else {
                        return Err("a repetition over no repeating variable".into());
                    };
                    if seqs.iter().any(|(_, s)| s.len() != len) {
                        return Err("repetitions of different lengths".into());
                    }
                    for k in 0..len {
                        let mut bk = b.clone();
                        for (n, s) in &seqs {
                            bk.insert((*n).clone(), s[k].clone());
                        }
                        if k > 0 {
                            out.extend(sep.iter().cloned());
                        }
                        out.extend(transcribe(g.stream(), &bk)?);
                    }
                    i += 1 + n;
                }
                _ => {
                    out.extend([toks[i].clone()]);
                    i += 1;
                }
            },
            TokenTree::Group(g) => {
                let mut ng = Group::new(g.delimiter(), transcribe(g.stream(), b)?);
                ng.set_span(g.span());
                out.extend([TokenTree::Group(ng)]);
                i += 1;
            }
            t => {
                out.extend([t.clone()]);
                i += 1;
            }
        }
    }
    Ok(out)
}

/// The expansion of an invocation of `m` (its first rule whose matcher accepts the input), or
/// `None` when no rule does.
pub(crate) fn expand(m: &Macro, input: &TokenStream) -> Option<TokenStream> {
    for (matcher, transcriber) in &m.rules {
        let bound = (|s: ParseStream| {
            let mut b = HashMap::new();
            match_seq(s, matcher, &mut b)?;
            if s.is_empty() {
                Ok(b)
            } else {
                Err(s.error("unexpected tokens"))
            }
        })
        .parse2(input.clone());
        if let Ok(b) = bound {
            return transcribe(transcriber.clone(), &b).ok();
        }
    }
    None
}

/// The text insertions that make a macro forward an invocation's attributes to the functions it
/// writes: for each function-name metavariable (`fn $add`) in its transcribers that its matcher
/// binds as `$add:ident` with no `$(#[$m:meta])*` right before it, `$(#[$add_lean:meta])* `
/// before the binding and `$(#[$add_lean])* ` before the function's item (its `pub`, `fn`, …);
/// positions are (line, column) of the macro's source.
pub(crate) fn forwarding_insertions(m: &Macro) -> Vec<((usize, usize), String)> {
    let mut out = Vec::new();
    for (matcher, transcriber) in &m.rules_src {
        // The transcriber's function names and where their items start.
        let mut names: Vec<(String, (usize, usize))> = Vec::new();
        fn fn_names(ts: &TokenStream, out: &mut Vec<(String, (usize, usize))>) {
            let toks: Vec<TokenTree> = ts.clone().into_iter().collect();
            for i in 0..toks.len() {
                if let TokenTree::Group(g) = &toks[i] {
                    fn_names(&g.stream(), out);
                }
                let is_fn = matches!(&toks[i], TokenTree::Ident(f) if f == "fn");
                let var = match (toks.get(i + 1), toks.get(i + 2)) {
                    (Some(TokenTree::Punct(p)), Some(TokenTree::Ident(n)))
                        if p.as_char() == '$' =>
                    {
                        Some(n.to_string())
                    }
                    _ => None,
                };
                if let (true, Some(var)) = (is_fn, var) {
                    // Back over the item's qualifiers: `pub`, `pub(crate)`, `unsafe`, `const`,
                    // `async`, `extern "C"`.
                    let mut s = i;
                    while s > 0 {
                        let prev = &toks[s - 1];
                        let qualifier = match prev {
                            // A metavariable (`$vis`): its tokens precede the item's `fn` too.
                            TokenTree::Ident(_) if matches!(toks.get(s.wrapping_sub(2)), Some(TokenTree::Punct(d)) if d.as_char() == '$') =>
                            {
                                s -= 1;
                                true
                            }
                            TokenTree::Ident(q) => {
                                matches!(
                                    q.to_string().as_str(),
                                    "pub" | "unsafe" | "const" | "async" | "extern"
                                )
                            }
                            TokenTree::Group(g) => {
                                g.delimiter() == Delimiter::Parenthesis
                                    && matches!(toks.get(s.wrapping_sub(2)), Some(TokenTree::Ident(p)) if p == "pub")
                            }
                            TokenTree::Literal(l) => {
                                l.to_string().starts_with('"')
                                    && matches!(toks.get(s.wrapping_sub(2)), Some(TokenTree::Ident(e)) if e == "extern")
                            }
                            _ => false,
                        };
                        if !qualifier {
                            break;
                        }
                        s -= 1;
                    }
                    let start = toks[s].span().start();
                    out.push((var, (start.line, start.column)));
                }
            }
        }
        fn_names(transcriber, &mut names);
        // The matcher's `$name:ident` bindings, and whether attributes come right before them.
        let mut binds: HashMap<String, ((usize, usize), bool)> = HashMap::new();
        fn bindings(ts: &TokenStream, out: &mut HashMap<String, ((usize, usize), bool)>) {
            let toks: Vec<TokenTree> = ts.clone().into_iter().collect();
            for i in 0..toks.len() {
                if let TokenTree::Group(g) = &toks[i] {
                    bindings(&g.stream(), out);
                }
                let TokenTree::Punct(p) = &toks[i] else {
                    continue;
                };
                if p.as_char() != '$' {
                    continue;
                }
                if let (
                    Some(TokenTree::Ident(n)),
                    Some(TokenTree::Punct(c)),
                    Some(TokenTree::Ident(f)),
                ) = (toks.get(i + 1), toks.get(i + 2), toks.get(i + 3))
                    && c.as_char() == ':'
                    && f == "ident"
                {
                    // `$(#[$m:meta])*` right before: a `$`, a parenthesized group holding
                    // `#[…]`, and `*`.
                    let attrs_before = |j: usize| {
                        j >= 3
                            && matches!(&toks[j - 1], TokenTree::Punct(s) if s.as_char() == '*')
                            && matches!(&toks[j - 2], TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis && g.stream().to_string().starts_with('#'))
                            && matches!(&toks[j - 3], TokenTree::Punct(d) if d.as_char() == '$')
                    };
                    // The function's qualifiers right before its name in the matcher, written
                    // (`pub fn $f:ident`, `pub(crate) unsafe fn`) or bound (`$vis:vis $name:ident`,
                    // `$v:vis fn $f:ident`): attributes go before them (nothing but an identifier,
                    // type or path may follow a `vis`).
                    let mut j = i;
                    loop {
                        let is_vis_binding = j >= 4
                            && matches!(&toks[j - 1], TokenTree::Ident(v) if v == "vis")
                            && matches!(&toks[j - 2], TokenTree::Punct(c) if c.as_char() == ':')
                            && matches!(&toks[j - 3], TokenTree::Ident(_))
                            && matches!(&toks[j - 4], TokenTree::Punct(d) if d.as_char() == '$');
                        if is_vis_binding {
                            j -= 4;
                            continue;
                        }
                        let qualifier = j >= 1
                            && match &toks[j - 1] {
                                TokenTree::Ident(q) => matches!(
                                    q.to_string().as_str(),
                                    "fn" | "pub" | "unsafe" | "const" | "async" | "extern"
                                ),
                                TokenTree::Group(g) => {
                                    g.delimiter() == Delimiter::Parenthesis
                                        && matches!(toks.get(j.wrapping_sub(2)), Some(TokenTree::Ident(p)) if p == "pub")
                                }
                                TokenTree::Literal(l) => {
                                    l.to_string().starts_with('"')
                                        && matches!(toks.get(j.wrapping_sub(2)), Some(TokenTree::Ident(e)) if e == "extern")
                                }
                                _ => false,
                            };
                        if !qualifier {
                            break;
                        }
                        j -= 1;
                    }
                    let at = toks[j].span().start();
                    let forwarded = attrs_before(j);
                    out.insert(n.to_string(), ((at.line, at.column), forwarded));
                }
            }
        }
        bindings(matcher, &mut binds);
        for (var, item) in names {
            if let Some((at, false)) = binds.get(&var) {
                out.push((*at, format!("$(#[${var}_lean:meta])* ")));
                out.push((item, format!("$(#[${var}_lean])* ")));
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn macro_of(src: &str) -> Macro {
        let item: syn::ItemMacro = syn::parse_str(src).unwrap();
        parse_macro_rules(item.mac.tokens).unwrap()
    }

    /// spec 016 FR69: a separator is one of rustc's tokens, joined punctuation included: a derived
    /// item's instantiation macro takes its module as `$($m:ident)::+`.
    #[test]
    fn a_path_separator_separates_a_repetition() {
        let m = macro_of(
            "macro_rules! inst { ($rt:path, $($m:ident)::+) => { pub fn f() -> $rt { $crate $(::$m)+ ::g::<$rt>() } }; }",
        );
        let input: TokenStream = "crate::Rt, lean::message".parse().unwrap();
        let out = expand(&m, &input).unwrap().to_string().replace(' ', "");
        assert_eq!(
            out,
            "pubfnf()->crate::Rt{crate::lean::message::g::<crate::Rt>()}"
        );
        // A one-character separator joined to its operator and what follows (`,*;`).
        let m = macro_of("macro_rules! l { ($($x:ident),*) => { f($($x),*;); } }");
        let input: TokenStream = "a, b".parse().unwrap();
        let out = expand(&m, &input).unwrap().to_string().replace(' ', "");
        assert_eq!(out, "f(a,b;);");
    }

    /// spec 016 FR67: a crate's own macro expands as rustc would: repetitions with separators,
    /// forwarded attributes, fragments of several kinds; the functions it writes are items.
    #[test]
    fn a_macro_by_example_expands_to_its_functions() {
        let m = macro_of(
            "macro_rules! facet_infos {
                ($key:ident, $kind:expr; $($(#[$m:meta])* $fname:ident => $facet:ident),* $(,)?) => {
                    $(
                        $(#[$m])*
                        pub fn $fname(t: Obj) -> Obj { info($key(&t), $kind, t, $facet.get()) }
                    )*
                };
            }",
        );
        let input: TokenStream = syn::parse_str(
            "module_key, KIND.get().clone(); #[lean_obj::lean_export(\"Lake.Module.bc\")] module_bc => MODULE_BC, module_c => MODULE_C,",
        )
        .unwrap();
        let out = expand(&m, &input).unwrap();
        let file: syn::File = syn::parse2(out).unwrap();
        let fns: Vec<(String, usize)> = file
            .items
            .iter()
            .filter_map(|i| match i {
                syn::Item::Fn(f) => Some((f.sig.ident.to_string(), f.attrs.len())),
                _ => None,
            })
            .collect();
        assert_eq!(
            fns,
            [("module_bc".to_string(), 1), ("module_c".to_string(), 0)]
        );
        let multi = macro_of(
            "macro_rules! shifts {
                ($ty:ident: $($(#[$doc:meta])* $name:ident = $unit:expr, $sub:expr;)*) => {
                    $( $(#[$doc])* pub fn $name(t: &$ty) -> $ty { todo!() } )*
                };
                (none) => {};
            }",
        );
        let none: TokenStream = syn::parse_str("none").unwrap();
        assert!(expand(&multi, &none).unwrap().is_empty());
        let two: TokenStream =
            syn::parse_str("Duration: /// a\n a = 1, false; b = 2 + 3, true;").unwrap();
        let file: syn::File = syn::parse2(expand(&multi, &two).unwrap()).unwrap();
        assert_eq!(file.items.len(), 2);
        let bad: TokenStream = syn::parse_str("Duration a = 1").unwrap();
        assert!(expand(&multi, &bad).is_none());
    }

    /// spec 016 FR67: a macro that does not forward an invocation's attributes to the functions
    /// it writes is told where `$(#[$x_lean:meta])*` and `$(#[$x_lean])*` go; one that does is
    /// left as it is.
    #[test]
    fn a_macro_learns_to_forward_attributes() {
        let src = "macro_rules! ops {\n    ($($k:literal: $add:ident, $sub:ident;)*) => {\n        $(\n            /// doc\n            pub fn $add(x: &Obj) -> Obj { op($k, x) }\n            pub(crate) fn $sub(x: &Obj) -> Obj { op($k, x) }\n        )*\n    };\n}";
        let m = macro_of(src);
        let ins = forwarding_insertions(&m);
        let mut text = src.to_string();
        let starts: Vec<usize> = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i + 1))
            .collect();
        let mut at: Vec<(usize, String)> = ins
            .iter()
            .map(|((l, c), s)| (starts[l - 1] + c, s.clone()))
            .collect();
        at.sort_by_key(|(p, _)| std::cmp::Reverse(*p));
        for (p, s) in at {
            text.insert_str(p, &s);
        }
        assert!(
            text.contains("$($k:literal: $(#[$add_lean:meta])* $add:ident, $(#[$sub_lean:meta])* $sub:ident;)*"),
            "{text}"
        );
        assert!(text.contains("$(#[$add_lean])* pub fn $add"), "{text}");
        assert!(
            text.contains("$(#[$sub_lean])* pub(crate) fn $sub"),
            "{text}"
        );
        let forwarding = macro_of(&text);
        assert!(forwarding_insertions(&forwarding).is_empty());
        let input: TokenStream =
            syn::parse_str("1: #[lean_obj::lean_export(\"A.add\")] add1, sub1;").unwrap();
        let file: syn::File = syn::parse2(expand(&forwarding, &input).unwrap()).unwrap();
        let attrs: Vec<usize> = file
            .items
            .iter()
            .filter_map(|i| match i {
                syn::Item::Fn(f) => Some(f.attrs.len()),
                _ => None,
            })
            .collect();
        // `add1`: its doc and the forwarded attribute; `sub1`: none.
        assert_eq!(attrs, [2, 0]);
    }

    /// spec 016 FR67: a macro whose function's visibility is a binding (`$vis:vis $name:ident`,
    /// as `lean_const!` was) learns to take the attributes before the visibility, in its matcher
    /// and before `$vis fn` in its transcriber (nothing but an identifier, type or path may follow
    /// a `vis`).
    #[test]
    fn a_visibility_binding_takes_the_attributes_before_it() {
        let src = "macro_rules! k {\n    ($vis:vis $name:ident $lean:literal = $body:expr) => {\n        #[doc = $lean]\n        $vis fn $name() -> Obj { $body }\n    };\n}";
        let ins = forwarding_insertions(&macro_of(src));
        let mut text = src.to_string();
        let starts: Vec<usize> = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i + 1))
            .collect();
        let mut at: Vec<(usize, String)> = ins
            .iter()
            .map(|((l, c), s)| (starts[l - 1] + c, s.clone()))
            .collect();
        at.sort_by_key(|(p, _)| std::cmp::Reverse(*p));
        for (p, s) in at {
            text.insert_str(p, &s);
        }
        assert!(
            text.contains("($(#[$name_lean:meta])* $vis:vis $name:ident $lean:literal"),
            "{text}"
        );
        assert!(
            text.contains("#[doc = $lean]\n        $(#[$name_lean])* $vis fn $name()"),
            "{text}"
        );
        let taught = macro_of(&text);
        assert!(forwarding_insertions(&taught).is_empty());
        let input: TokenStream =
            syn::parse_str("#[lean_obj::lean_export(\"A.c\")] pub c \"A.c\" = { 1 }").unwrap();
        let file: syn::File = syn::parse2(expand(&taught, &input).unwrap()).unwrap();
        let syn::Item::Fn(f) = &file.items[0] else {
            panic!("a function");
        };
        assert_eq!(f.attrs.len(), 2);
        assert!(matches!(f.vis, syn::Visibility::Public(_)));
    }
}
