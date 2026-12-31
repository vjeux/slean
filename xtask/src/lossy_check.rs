//! spec 014 FR78 (spec 006 FR16, rule #1.2: no lossy casts at the Lean↔Rust boundary) and spec 010
//! FR68: no number is cut or defaulted where it crosses into a narrower one.
//!
//! - **A number read with a default.** `n.to_u64().unwrap_or(0)` and `n.unbox().unwrap_or(0)` make
//!   two numbers one: they read `x.«2^64»` as `x.0` (the correctness postmortem's F8), or a
//!   record's count past the scalar range as 0 (F9). The trusted core's crates and the runtime's
//!   refuse such a number instead: an `unsupported` decoding, an error, a `None` the caller
//!   answers. `Std.Time`'s port computes it exactly (spec 002 FR37): it read a year past 64 bits as
//!   0, and `native_decide` proved `False` with the answer. The check finds a number read (`to_u64`,
//!   `to_u32`, `to_usize`, `to_i64`, `to_small`, `unbox`) followed by `unwrap_or` or
//!   `unwrap_or_default` in their sources, a call chain split across lines included.
//! - **A length narrowed** (the runtime's crates): `n as i32` wrote the length of a number of 2^31
//!   words as a negative one, and the number became another. A cast of a length, a count or an
//!   index to 32 bits or fewer must be a checked conversion (`u32::try_from`), or say why the value
//!   fits in a `// fits: …` comment, on its line or among the three above it.
//! - **A second spelling of names** (spec 014 FR20). Lean's names become a store's, and a store's Lean's, in
//!   one file ([`NAMES`]), for the kernel and for Meta. Each of them had functions of its own, with other
//!   rules, and an export could pass off an axiom as `propext`. The check finds a call in their two crates
//!   that makes a store's name of a component, or takes one apart, anywhere else.
//! - **A second walk over terms** (spec 014 FR95). Lean's terms become a store's, and a store's Lean's, in one
//!   file too ([`TERMS`]). There were eight such walks, and one read the literal -2^70 as 2^70. A file of the two
//!   crates that takes apart the binders of one form and makes binders of the other is one more.
//! - **A sort by a part of what is sorted** (spec 002 FR39). Two elements with the same part are equal to the sort and may be told
//!   apart by whoever reads the list, and where Lean sorts, its steps say which comes first. So a port sorts by slean-base's
//!   `sort.rs`, or a `// order: …` comment, on the sort's line or among the three above it, says why it doesn't matter there.
//! - **A walk over a map whose order counts for nothing** (spec 043 FR38). A map's order goes by its keys' hashes, and a fresh name has another one below an edit:
//!   a command that sees an order of them is noted, unless the walk is one of those that aren't ([`IN_ANY_ORDER`]). There a `// order: …` comment
//!   says in the same place why what comes of it is the same in any order.

use std::path::Path;

/// The trusted core (AGENTS.md rule #1.2), the runtime ([`RUNTIME`]), and the ports whose numbers are
/// exact (spec 002 FR37).
const TRUSTED: &[&str] = &[
    "engines/slean-kernel",
    "ports/slean-kernel-lean",
    "engines/slean-term",
    "engines/slean-pack",
    "ports/slean-meta-arena",
    "engines/slean-rt-core",
    "engines/slean-rt",
    "engines/lean-obj",
    "ports/slean-init/src/system/lean_std/time",
    // between Lean's `Meta` and slean's engine
    "ports/slean-lean/src/meta/arena.rs",
    "ports/slean-lean/src/meta/arena_codec.rs",
    "ports/slean-lean/src/meta/level_def_eq.rs",
    "ports/slean-lean/src/meta/simp_foreign.rs",
    "ports/slean-lean/src/meta/simp_native.rs",
    "ports/slean-lean/src/meta/synth_shadow.rs",
];

/// The runtime's crates: Lean's objects, whose length fields are of 8, 16 and 32 bits.
const RUNTIME: &[&str] = &[
    "engines/slean-rt-core/src",
    "engines/slean-rt/src",
    "engines/lean-obj/src",
];

/// The crates between Lean's objects and a store's terms.
const BRIDGES: &[&str] = &[
    "ports/slean-kernel-lean/src",
    "ports/slean-lean/src",
    "ports/slean-reuse/src",
];

/// The one file of [`BRIDGES`] that makes a store's name of Lean's, and Lean's of a store's.
const NAMES: &str = "ports/slean-kernel-lean/src/names.rs";

/// The calls that make a store's name of a component, or take one apart.
const NAME_PARTS: &[&str] = &[
    ".intern_name(",
    ".mk_name_str(",
    ".mk_name_num(",
    ".mk_name_num_of_digits(",
    ".mk_name_num_of_limbs(",
    ".name_view(",
];

/// The one file of [`BRIDGES`] that makes a store's term of Lean's, and Lean's of a store's.
const TERMS: &str = "ports/slean-kernel-lean/src/codec.rs";

/// How each form of a term writes a binder: where one is taken apart, and where one is made.
const BINDERS: [(&str, &[&str], &[&str]); 2] = [
    (
        "Lean's",
        &["ForallE {", "Lam {", "LetE {"],
        &["Expr::forall_e(", "Expr::lam(", "Expr::let_e("],
    ),
    (
        "a store's",
        &["View::Pi(", "View::Lam(", "View::Let("],
        &[".mk_pi(", ".mk_lam(", ".mk_let(", ".intern_expr("],
    ),
];

/// Files of [`BRIDGES`] that seem to do both, with the reason why they aren't a walk.
const NO_WALK: &[(&str, &str)] = &[
    (
        "ports/slean-kernel-lean/src/cases_on.rs",
        "its `mk_pi` is the C++ local context's, over Lean's own terms",
    ),
    (
        "ports/slean-kernel-lean/src/stored_recursor.rs",
        "its `mk_pi` is the C++ local context's, over Lean's own terms",
    ),
];

/// Where a list may be what Lean would have made: a sort by a part of its elements needs a reason.
const AS_LEAN_SORTS: &[&str] = &[
    "ports",
    "engines/slean-kernel/src",
    "engines/slean-driver/src",
];

/// The standard library's sorts by a part, and what takes the first or the last by one.
const BY_A_PART: &[&str] = &[
    ".sort_by(",
    ".sort_by_key(",
    ".sort_by_cached_key(",
    ".sort_unstable_by(",
    ".sort_unstable_by_key(",
    ".select_nth_unstable_by(",
    ".select_nth_unstable_by_key(",
    ".max_by(",
    ".max_by_key(",
    ".min_by(",
    ".min_by_key(",
];

/// The walks over a map that nobody notes, and the comparison of two keys that nobody does.
const IN_ANY_ORDER: &[&str] = &[
    "fold_in_any_order(",
    "foldl_in_any_order(",
    "added_since_in_any_order(",
    "compared_in_any_order(",
];

/// The reads of a number that can fail.
const READS: &[&str] = &[
    "to_u64", "to_u32", "to_usize", "to_i64", "to_small", "unbox",
];

/// The defaults that swallow the failure.
const DEFAULTS: &[&str] = &["unwrap_or(", "unwrap_or_default("];

/// The integers a cast may cut a length to.
const NARROW: &[&str] = &[
    "u8",
    "i8",
    "u16",
    "i16",
    "u32",
    "i32",
    "c_int",
    "libc::c_int",
];

/// What the runtime calls a length, a count or an index ([`is_length`]), besides the names that end
/// in one of [`LENGTH_ENDS`].
const LENGTHS: &[&str] = &[
    "arity", "at", "bsize", "cap", "chunk", "count", "end", "fixed", "i", "idx", "index", "k",
    "len", "m", "n", "size", "start", "sz", "total",
];

/// The ends of a name that is a length: `num_objs`, `scalar_size`, `m_arity`.
const LENGTH_ENDS: &[&str] = &[
    "_arity", "_count", "_fixed", "_len", "_objs", "_size", "_sz",
];

/// `cargo xtask lossy-check`.
pub fn run(_args: impl Iterator<Item = String>) -> Result<(), String> {
    let n = check(&crate::util::repo_root())?;
    eprintln!(
        "lossy-check: {n} files of the trusted core and the runtime: no number read with a default, \
         no length narrowed without its reason, one spelling of names, one walk between two forms of a term; \
         no sort by a part without its reason"
    );
    Ok(())
}

/// The Rust files of [`TRUSTED`] that read a number with a default, and [`RUNTIME`]'s that narrow a
/// length without a reason, as errors (`file:line: …`); `Ok` with the number of files read when
/// there is none.
pub fn check(root: &Path) -> Result<usize, String> {
    let sources = |dirs: &[&str]| {
        let mut files = Vec::new();
        for path in dirs {
            let path = root.join(path);
            if path.is_file() {
                files.push(path);
            } else {
                crate::util::walk(&path, &mut files);
            }
        }
        files.retain(|f: &std::path::PathBuf| {
            f.extension().is_some_and(|e| e == "rs")
                && !f.components().any(|c| c.as_os_str() == "target")
        });
        files.sort();
        files
    };
    let rel = |f: &Path| f.strip_prefix(root).unwrap_or(f).display().to_string();
    let mut errors = Vec::new();
    // (One that has another name now would be checked no more.)
    let gone = TRUSTED.iter().filter(|p| !root.join(p).exists());
    errors.extend(gone.map(|p| format!("{p}: listed in xtask/src/lossy_check.rs, and not there")));
    for f in sources(BRIDGES) {
        let rel = rel(&f);
        let Ok(text) = std::fs::read_to_string(&f) else {
            continue;
        };
        if rel != NAMES {
            errors.extend(name_parts(&text).into_iter().map(|(line, call)| {
                format!(
                    "{rel}:{line}: a store's name made or taken apart, `{call}…)` (spec 014 FR20): use `name_id` and `name_obj` of {NAMES}"
                )
            }));
        }
    }
    for f in sources(BRIDGES) {
        let rel = rel(&f);
        let Ok(text) = std::fs::read_to_string(&f) else {
            continue;
        };
        if rel != TERMS && !NO_WALK.iter().any(|(f, _)| *f == rel) {
            errors.extend(walks(&text).into_iter().map(|(line, from, to)| {
                format!("{rel}:{line}: {to} binder is made in a file that takes {from} apart (spec 014 FR95): use {TERMS}")
            }));
        }
    }
    for f in sources(AS_LEAN_SORTS) {
        let rel = rel(&f);
        let Ok(text) = std::fs::read_to_string(&f) else {
            continue;
        };
        if rel.contains("/tests/") {
            continue;
        }
        errors.extend(without_a_reason(&text, IN_ANY_ORDER).into_iter().map(|(line, call)| {
            format!(
                "{rel}:{line}: a walk that nobody notes, `{call}…)` (spec 043 FR38): say in a `// order: …` comment why what comes of it is the same in \
                 any order of the keys"
            )
        }));
        errors.extend(without_a_reason(&text, BY_A_PART).into_iter().map(|(line, call)| {
            format!(
                "{rel}:{line}: a sort by a part, `{call}…)` (spec 002 FR39): where Lean sorts, use slean-base's `sort.rs`, whose steps \
                 are Lean's; where only slean does, say in a `// order: …` comment why two equal ones may come either way"
            )
        }));
    }
    let files = sources(TRUSTED);
    for f in &files {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        let rel = rel(f);
        for (line, read) in lossy_reads(&text) {
            errors.push(format!(
                "{rel}:{line}: a number read with `.{read}()` and a default: two numbers become one (spec 014 FR78); refuse the number instead"
            ));
        }
        if RUNTIME.iter().any(|dir| rel.starts_with(dir)) {
            for (line, cast) in narrowed_lengths(&text) {
                errors.push(format!(
                    "{rel}:{line}: a length cut without a check, `{cast}` (spec 010 FR68): convert it with `try_from`, or say why it fits in a `// fits: …` comment"
                ));
            }
        }
    }
    if errors.is_empty() {
        Ok(files.len())
    } else {
        Err(format!("lossy-check:\n{}", errors.join("\n")))
    }
}

/// The lines (1-based) of `text`, outside its test modules and comments, with a call of [`NAME_PARTS`].
fn name_parts(text: &str) -> Vec<(usize, &'static str)> {
    let lines: Vec<&str> = text.lines().collect();
    let tests = test_lines(&lines);
    let mut out = Vec::new();
    for (i, line) in lines.iter().enumerate().filter(|&(i, _)| !tests[i]) {
        let code = line.split("//").next().unwrap_or("");
        let calls = NAME_PARTS.iter().filter(|c| code.contains(**c));
        out.extend(calls.map(|c| (i + 1, *c)));
    }
    out
}

/// Where `text`, outside its test modules and comments, makes a binder of one form of a term and takes apart one of
/// the other: the line (1-based) that makes it, and the two forms. (`ForallE { .. }` only asks for the kind.)
fn walks(text: &str) -> Vec<(usize, &'static str, &'static str)> {
    let lines: Vec<&str> = text.lines().collect();
    let tests = test_lines(&lines);
    let first = |what: &[&str]| {
        lines.iter().enumerate().find_map(|(i, line)| {
            let code = line.split("//").next().unwrap_or("");
            let has = |w: &str| {
                let mut at = code.match_indices(w);
                at.any(|(k, _)| !code[k + w.len()..].trim_start().starts_with(".. }"))
            };
            (!tests[i] && what.iter().any(|w| has(w))).then_some(i + 1)
        })
    };
    let of = |from: usize, to: usize| {
        let ((from, parts, _), (to, _, made)) = (BINDERS[from], BINDERS[to]);
        first(parts)?;
        Some((first(made)?, from, to))
    };
    [of(0, 1), of(1, 0)].into_iter().flatten().collect()
}

/// The lines (1-based) of `text` where a number read is followed by a default, with the read.
fn lossy_reads(text: &str) -> Vec<(usize, &'static str)> {
    let mut out = Vec::new();
    for read in READS {
        let pat = format!(".{read}()");
        let mut from = 0;
        while let Some(i) = text[from..].find(&pat) {
            let at = from + i;
            from = at + pat.len();
            let rest = text[from..].trim_start();
            if let Some(rest) = rest.strip_prefix('.')
                && DEFAULTS.iter().any(|d| rest.trim_start().starts_with(d))
            {
                out.push((text[..at].matches('\n').count() + 1, *read));
            }
        }
    }
    out.sort();
    out
}

/// The lines (1-based) of `text`, outside its test modules, that cast a length to one of [`NARROW`]
/// with no `// fits: …` comment on the line or the three above it, with the cast.
fn narrowed_lengths(text: &str) -> Vec<(usize, String)> {
    let lines: Vec<&str> = text.lines().collect();
    let tests = test_lines(&lines);
    let mut out = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let code = line.split("//").next().unwrap_or("");
        if tests[i]
            || lines[i.saturating_sub(3)..=i]
                .iter()
                .any(|l| l.contains("// fits: "))
        {
            continue;
        }
        for (at, _) in code.match_indices(" as ") {
            let to = code[at + 4..]
                .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':'))
                .next()
                .unwrap_or("");
            let from = code[..at].trim_end();
            if NARROW.contains(&to)
                && let Some(from) = length_operand(from)
            {
                out.push((i + 1, format!("{from} as {to}")));
            }
        }
    }
    out
}

/// The lines (1-based) of `text`, outside its test modules and comments, with one of `calls` (not where the function is made) and no `// order: …` comment on
/// the line or the three above it.
fn without_a_reason(text: &str, calls: &[&'static str]) -> Vec<(usize, &'static str)> {
    let lines: Vec<&str> = text.lines().collect();
    let tests = test_lines(&lines);
    let mut out = Vec::new();
    for (i, line) in lines.iter().enumerate().filter(|&(i, _)| !tests[i]) {
        let code = line.split("//").next().unwrap_or("");
        let mut near = lines[i.saturating_sub(3)..=i].iter();
        if !near.any(|l| l.contains("// order: ")) {
            let made = |c: &&&str| code.contains(&format!("fn {}", c.trim_end_matches('(')));
            let calls = calls.iter().filter(|c| code.contains(**c) && !made(c));
            out.extend(calls.map(|c| (i + 1, *c)));
        }
    }
    out
}

/// Which of `lines` are in a test module (`#[cfg(test)]`, `#[cfg(all(test, …))]`), by its braces.
fn test_lines(lines: &[&str]) -> Vec<bool> {
    let mut out = vec![false; lines.len()];
    let mut i = 0;
    while i < lines.len() {
        let cfg = lines[i].trim();
        if (cfg == "#[cfg(test)]" || cfg.starts_with("#[cfg(all(test,"))
            && lines[i + 1..]
                .iter()
                .find(|l| !l.trim_start().starts_with("#["))
                .is_some_and(|l| l.trim_start().starts_with("mod "))
        {
            // rustfmt closes the module at its own indentation
            let indent = lines[i].len() - lines[i].trim_start().len();
            while i < lines.len() {
                out[i] = true;
                if lines[i].len() == indent + 1 && lines[i].ends_with('}') {
                    break;
                }
                i += 1;
            }
        }
        i += 1;
    }
    out
}

/// The operand that ends `code` (what a cast applies to) when it is a length: a `….len()`, a name
/// [`is_length`] knows, or a parenthesized sum of them. A value clipped (`.min(…)`) or masked (a
/// remainder) fits, and is none.
fn length_operand(code: &str) -> Option<&str> {
    let word = |s: &str| {
        s.rfind(|c: char| !(c.is_alphanumeric() || c == '_'))
            .map_or(0, |i| i + s[i..].chars().next().map_or(1, char::len_utf8))
    };
    if let Some(inner) = code.strip_suffix(')') {
        // the parenthesis this one closes
        let mut depth = 1;
        let open = inner
            .char_indices()
            .rev()
            .find(|&(_, c)| {
                depth += match c {
                    ')' => 1,
                    '(' => -1,
                    _ => 0,
                };
                depth == 0
            })?
            .0;
        let called = &code[..open];
        let name = &called[word(called)..];
        if !name.is_empty() {
            return (name == "len").then(|| &code[word(&called[..called.len() - 4])..]);
        }
        let group = &inner[open + 1..];
        let lengths = group.contains(".len()")
            || group
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .any(is_length);
        // a sum: no remainder, mask or comparison
        return (lengths && !group.contains(['%', '&', '|', '<', '>', '=', '!']))
            .then(|| &code[open..]);
    }
    let name = &code[word(code)..];
    is_length(name).then_some(name)
}

/// Whether `name` names a length, a count or an index.
fn is_length(name: &str) -> bool {
    LENGTHS.contains(&name) || LENGTH_ENDS.iter().any(|end| name.ends_with(end))
}

#[cfg(test)]
mod tests {
    use super::{
        BY_A_PART, IN_ANY_ORDER, lossy_reads, name_parts, narrowed_lengths, walks, without_a_reason,
    };

    /// spec 014 FR95: a file that takes the binders of one form of a term apart and makes those of the other is found,
    /// either way; one that stays in one form, or only asks what kind a term is, is not.
    #[test]
    fn a_second_walk_between_two_forms_of_a_term_is_found() {
        let read = "match e.view() {\n    ExprView::Lam { binder_type, body, .. } => {\n        ";
        let there = format!("{read}st.mk_lam(n, t, b, bi)\n");
        assert_eq!(walks(&there), [(3, "Lean's", "a store's")]);
        let same = format!("{read}Expr::lam(n, t, b, bi)\n");
        assert_eq!(walks(&same), []);
        let back = "match st.expr_view(e) {\n    TExprView::Let(n, t, v, b, nd) => Expr::let_e(n, t, v, b, nd),\n";
        assert_eq!(walks(back), [(2, "a store's", "Lean's")]);
        let kind = "matches!(e.view(), ExprView::ForallE { .. });\nst.mk_pi(n, t, b, bi); // ExprView::Lam { body }\n";
        assert_eq!(walks(kind), []);
    }

    /// spec 014 FR20: a store's name made of a component, or taken apart, is found; one made of a Lean
    /// name by the one function, a comment and a test's are not.
    #[test]
    fn a_second_spelling_of_names_is_found() {
        let text = "\
let id = slean_kernel_lean::names::name_id(st, n, ids);
let id = st.mk_name_num(p, i.to_u64()?); // a cut number
let v = match self.t.name_view(n) {
// .mk_name_str(p, s)
#[cfg(test)]
mod tests {
    fn f() {
        b.mk_name_str(p, s);
    }
}
let id = b.intern_name(NameView::Str(p, s));
";
        assert_eq!(
            name_parts(text),
            vec![
                (2, ".mk_name_num("),
                (3, ".name_view("),
                (11, ".intern_name("),
            ]
        );
    }

    /// spec 014 FR78: a number read with a default is found, on one line or across lines; a read
    /// whose failure is handled is not.
    #[test]
    fn a_number_read_with_a_default_is_found() {
        let text = "let a = i.to_u64().unwrap_or(0);\nlet b = n\n    .to_u64()\n    .unwrap_or(0) as u32;\nlet c = o.as_obj().unbox().unwrap_or_default();\nlet d = i.to_u64()?;\nlet e = i.to_u64().unwrap_or_else(|| refuse());\nlet f = o.unbox().ok_or(E)?;\n";
        assert_eq!(
            lossy_reads(text),
            vec![(1, "to_u64"), (3, "to_u64"), (5, "unbox")]
        );
    }

    /// spec 002 FR39: a sort by a part of the elements is found, also where the call stands on a line of its own; one with its reason, one
    /// of whole elements, slean-base's own, a comment and a test's are not.
    #[test]
    fn a_sort_by_a_part_without_its_reason_is_found() {
        let text = "\
v.sort_by(|a, b| a.0.cmp(&b.0));
v.iter()
    .max_by_key(|(k, _)| *k); // v.sort_by(f)
v.sort();
v.sort_unstable();
slean_base::sort::qsort(&mut v, |a, b| a.0 < b.0);
v.sort_by_key(|a| a.0); // order: each is there once
// order: a map's keys
v.sort_unstable_by_key(|(k, _)| *k);
#[cfg(test)]
mod tests {
    fn f() {
        v.sort_by_key(|a| a.0);
    }
}
let first = v.iter().min_by(|a, b| a.0.cmp(&b.0));
";
        assert_eq!(
            without_a_reason(text, BY_A_PART),
            [(1, ".sort_by("), (3, ".max_by_key("), (16, ".min_by(")]
        );
    }

    /// spec 043 FR38: a walk that nobody notes is found where nothing says why, one with its reason and the function itself are not.
    #[test]
    fn a_walk_in_any_order_without_its_reason_is_found() {
        let text = "\
let a = m.fold_in_any_order(0, |n, _| n + 1);
// order: how many
let b = s
    .foldl_in_any_order(0, |n, _| n + 1);
fn fold_in_any_order<A>(&self, init: A) -> A {
    self.foldl(init)
}
fn compared_in_any_order(a: &Obj) {}
let c = compared_in_any_order(a, b);
";
        assert_eq!(
            without_a_reason(text, IN_ANY_ORDER),
            [(1, "fold_in_any_order("), (9, "compared_in_any_order(")]
        );
    }

    /// spec 010 FR68: a length cast to 32 bits or fewer is found, by itself or in a sum; one with
    /// its reason, one clipped or masked, another number, a comment and a test's are not.
    #[test]
    fn a_length_narrowed_without_its_reason_is_found() {
        let text = "\
(*m).m_size = if neg { -(n as i32) } else { len };
let a = v.len() as u32 + (n + arity + 2) as u16;
f(o.num_objs as u8, (i + 1) as c_int);
// fits: at most 16 arguments
let b = apply(
    n as u32,
);
let c = args.len() as u32; // fits: checked above
let d = len.min(i32::MAX as usize) as c_int + (k % 64) as u32 + tag as u8;
let e = (n as u64) as usize; // n as u32
#[cfg(test)]
mod tests {
    fn f() {
        n as u32;
    }
}
let g = path.len() as u32;
";
        let found: Vec<(usize, String)> = narrowed_lengths(text);
        let found: Vec<(usize, &str)> = found.iter().map(|(l, c)| (*l, c.as_str())).collect();
        assert_eq!(
            found,
            vec![
                (1, "n as i32"),
                (2, "v.len() as u32"),
                (2, "(n + arity + 2) as u16"),
                (3, "num_objs as u8"),
                (3, "(i + 1) as c_int"),
                (17, "path.len() as u32"),
            ]
        );
    }
}
