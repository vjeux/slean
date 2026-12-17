//! Normalization of Lean's output before comparison, as Lean v4.36.0's test suite does it
//! (`tests/util.sh`: `normalize_mvar_suffixes`, `normalize_reference_urls`,
//! `normalize_measurements`), plus the line-ending rule of its `diff --strip-trailing-cr`.

/// Which normalizations a test applies.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Normalize {
    pub mvar_suffixes: bool,
    pub reference_urls: bool,
    pub measurements: bool,
}

impl Normalize {
    pub const ELAB: Normalize = Normalize {
        mvar_suffixes: true,
        reference_urls: true,
        measurements: true,
    };
    pub const NONE: Normalize = Normalize {
        mvar_suffixes: false,
        reference_urls: false,
        measurements: false,
    };

    pub fn apply(&self, text: &str) -> String {
        let mut s = text.to_string();
        if self.mvar_suffixes {
            s = mvar_suffixes(&s);
        }
        if self.reference_urls {
            s = reference_urls(&s);
        }
        if self.measurements {
            s = measurements(&s);
        }
        s
    }
}

fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// `perl -p -e 's/(\?(\w|_\w+))\.[0-9]+/\1/g'`: strips the numeric suffix of metavariable
/// names such as `?m.123` (one word character after the `?`) and `?_uniq.45` (`_` followed
/// by word characters). Perl's `\w` on bytes is ASCII-only, as here.
pub fn mvar_suffixes(text: &str) -> String {
    let b = text.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'?' {
            // Alternative 1: one word character.
            let try_end = |name_end: usize| -> Option<usize> {
                if name_end < b.len() && b[name_end] == b'.' {
                    let mut j = name_end + 1;
                    while j < b.len() && b[j].is_ascii_digit() {
                        j += 1;
                    }
                    if j > name_end + 1 {
                        return Some(j);
                    }
                }
                None
            };
            let mut matched = None;
            if i + 1 < b.len()
                && is_word(b[i + 1])
                && let Some(end) = try_end(i + 2)
            {
                matched = Some((i + 2, end));
            }
            // Alternative 2: `_` and one or more word characters (greedy, with
            // backtracking, which can only end the name before a `.`).
            if matched.is_none() && i + 1 < b.len() && b[i + 1] == b'_' {
                let mut k = i + 2;
                while k < b.len() && is_word(b[k]) {
                    k += 1;
                }
                if k > i + 2
                    && let Some(end) = try_end(k)
                {
                    matched = Some((k, end));
                }
            }
            if let Some((name_end, end)) = matched {
                out.extend_from_slice(&b[i..name_end]);
                i = end;
                continue;
            }
        }
        out.push(b[i]);
        i += 1;
    }
    String::from_utf8(out).expect("only ASCII was removed")
}

/// `perl -p -e 's#https://lean-lang\.org/doc/reference/(v?[0-9.]+(-rc[0-9]+)?|latest)#REFERENCE#g'`
pub fn reference_urls(text: &str) -> String {
    const PREFIX: &str = "https://lean-lang.org/doc/reference/";
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(p) = rest.find(PREFIX) {
        let after = &rest[p + PREFIX.len()..];
        let b = after.as_bytes();
        let mut j = 0;
        if j < b.len() && b[j] == b'v' {
            j += 1;
        }
        let digits_start = j;
        while j < b.len() && (b[j].is_ascii_digit() || b[j] == b'.') {
            j += 1;
        }
        let len = if j > digits_start {
            // optional `-rc[0-9]+`
            if after[j..].starts_with("-rc") {
                let mut k = j + 3;
                while k < b.len() && b[k].is_ascii_digit() {
                    k += 1;
                }
                if k > j + 3 {
                    j = k;
                }
            }
            Some(j)
        } else if after.starts_with("latest") {
            Some("latest".len())
        } else {
            None
        };
        match len {
            Some(n) => {
                out.push_str(&rest[..p]);
                out.push_str("REFERENCE");
                rest = &after[n..];
            }
            None => {
                out.push_str(&rest[..p + PREFIX.len()]);
                rest = after;
            }
        }
    }
    out.push_str(rest);
    out
}

/// `perl -p -e 's/^measurement: (\S+) \S+( \S+)?$/measurement: \1 .../'`
pub fn measurements(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        let (body, nl) = match line.strip_suffix('\n') {
            Some(b) => (b, "\n"),
            None => (line, ""),
        };
        if let Some(rest) = body.strip_prefix("measurement: ") {
            // Perl's `$` also matches before a final newline; `\S` excludes all whitespace.
            let parts: Vec<&str> = rest.split(' ').collect();
            let ok = (parts.len() == 2 || parts.len() == 3)
                && parts
                    .iter()
                    .all(|p| !p.is_empty() && !p.contains(char::is_whitespace));
            if ok {
                out.push_str("measurement: ");
                out.push_str(parts[0]);
                out.push_str(" ...");
                out.push_str(nl);
                continue;
            }
        }
        out.push_str(line);
    }
    out
}

/// spec 001 FR1, DEC-9: each side's `?m.<N>` and `_uniq.<N>` renumbered by first appearance (each
/// kind on its own, from 1): outputs that differ only in the generated counters' values read the
/// same, while two IDs merged into one, or one split into two, still differ. A `?m.` or `_uniq.`
/// right after a letter, digit or `_` is part of another name and stays.
pub fn alpha_ids(text: &str) -> String {
    let b = text.as_bytes();
    let mut maps: [std::collections::HashMap<&str, usize>; 2] = Default::default();
    let mut out = String::with_capacity(text.len());
    let (mut i, mut last) = (0, 0);
    while i < b.len() {
        let prefix = if b[i..].starts_with(b"?m.") {
            Some((0, 3))
        } else if b[i..].starts_with(b"_uniq.") && (i == 0 || !is_word(b[i - 1])) {
            Some((1, 6))
        } else {
            None
        };
        let Some((kind, len)) = prefix else {
            i += 1;
            continue;
        };
        let start = i + len;
        let mut j = start;
        while j < b.len() && b[j].is_ascii_digit() {
            j += 1;
        }
        if j == start {
            i += 1;
            continue;
        }
        let next = maps[kind].len() + 1;
        let n = *maps[kind].entry(&text[start..j]).or_insert(next);
        out.push_str(&text[last..start]);
        out.push_str(&n.to_string());
        (i, last) = (j, j);
    }
    out.push_str(&text[last..]);
    out
}

/// spec 001 FR1, DEC-9: two message texts compare equal up to [`alpha_ids`].
pub fn same_messages(a: &str, b: &str) -> bool {
    a == b || alpha_ids(a) == alpha_ids(b)
}

/// Equality of two outputs up to a carriage return at the end of a line, like
/// `diff --strip-trailing-cr`, and up to the generated IDs' numbers ([`alpha_ids`], spec 001 DEC-9).
pub fn same_output(a: &str, b: &str) -> bool {
    let strip = |s: &str| -> Vec<String> {
        alpha_ids(s)
            .split('\n')
            .map(|l| l.strip_suffix('\r').unwrap_or(l).to_string())
            .collect()
    };
    a == b || strip(a) == strip(b)
}

/// A unified-style line diff of two texts (`-` lines only in `a`, `+` lines only in `b`),
/// at most `max_lines` lines long, each side's generated IDs renumbered first ([`alpha_ids`], spec 001
/// DEC-9: only real differences are shown).
pub fn line_diff(a: &str, b: &str, max_lines: usize) -> String {
    let (a, b) = (alpha_ids(a), alpha_ids(b));
    let la: Vec<&str> = a.lines().collect();
    let lb: Vec<&str> = b.lines().collect();
    // Trim the common prefix and suffix, then run an LCS on what is left (outputs that
    // differ are usually small; very long ones are cut).
    let mut pre = 0;
    while pre < la.len() && pre < lb.len() && la[pre] == lb[pre] {
        pre += 1;
    }
    let mut suf = 0;
    while suf < la.len() - pre
        && suf < lb.len() - pre
        && la[la.len() - 1 - suf] == lb[lb.len() - 1 - suf]
    {
        suf += 1;
    }
    let ma = &la[pre..la.len() - suf];
    let mb = &lb[pre..lb.len() - suf];
    let mut out: Vec<String> = vec![];
    if pre > 0 {
        out.push(format!("@@ after line {pre} @@"));
    }
    if ma.len() * mb.len() > 4_000_000 {
        for l in ma {
            out.push(format!("-{l}"));
        }
        for l in mb {
            out.push(format!("+{l}"));
        }
    } else {
        let (n, m) = (ma.len(), mb.len());
        let mut dp = vec![vec![0u32; m + 1]; n + 1];
        for i in (0..n).rev() {
            for j in (0..m).rev() {
                dp[i][j] = if ma[i] == mb[j] {
                    dp[i + 1][j + 1] + 1
                } else {
                    dp[i + 1][j].max(dp[i][j + 1])
                };
            }
        }
        let (mut i, mut j) = (0, 0);
        while i < n || j < m {
            if i < n && j < m && ma[i] == mb[j] {
                out.push(format!(" {}", ma[i]));
                i += 1;
                j += 1;
            } else if j < m && (i == n || dp[i][j + 1] >= dp[i + 1][j]) {
                out.push(format!("+{}", mb[j]));
                j += 1;
            } else {
                out.push(format!("-{}", ma[i]));
                i += 1;
            }
        }
    }
    let total = out.len();
    if total > max_lines {
        out.truncate(max_lines);
        out.push(format!("… ({} more diff lines)", total - max_lines));
    }
    out.join("\n")
}

/// A Lean diagnostic's header line, `<file>:<line>:<column>: <severity>: <body>`: its prefix up to
/// and including the severity (`<file>:<line>:<column>: error: `) and its body.
fn diagnostic_header(line: &str) -> Option<(&str, &str)> {
    let line = line.strip_suffix('\r').unwrap_or(line);
    if line.is_empty() || line.starts_with(char::is_whitespace) {
        return None;
    }
    for sev in [": error: ", ": warning: ", ": info: "] {
        let Some(i) = line.find(sev) else {
            continue;
        };
        // `<file>:<line>:<column>` before the severity.
        let mut parts = line[..i].rsplitn(3, ':');
        let (col, row) = (parts.next()?, parts.next()?);
        let file = parts.next()?;
        if !file.is_empty()
            && !row.is_empty()
            && row.bytes().all(|b| b.is_ascii_digit())
            && !col.is_empty()
            && col.bytes().all(|b| b.is_ascii_digit())
        {
            let end = i + sev.len();
            return Some((&line[..end], &line[end..]));
        }
    }
    None
}

/// Whether a diagnostic body is the kernel's deterministic timeout (its heartbeat budget spent:
/// `(kernel) deterministic timeout`, or a timeout `at 'kernel'`/`` at `kernel` ``).
fn kernel_timeout(body: &str) -> bool {
    (body.starts_with("(kernel)") && body.contains("deterministic timeout"))
        || (body.contains("deterministic) timeout") && body.contains("kernel"))
}

/// Lean's output with each kernel rejection's message (a diagnostic whose body starts with
/// `(kernel) `) reduced to its position and verdict, `<file>:<line>:<column>: error: (kernel)`,
/// its continuation lines dropped; with `drop_timeouts`, the kernel's deterministic timeouts are
/// dropped whole. Every other line stays as it is.
fn kernel_normalized(text: &str, drop_timeouts: bool) -> String {
    let mut out = String::with_capacity(text.len());
    let mut skipping = false;
    for line in text.split('\n') {
        if let Some((prefix, body)) = diagnostic_header(line) {
            skipping = false;
            if drop_timeouts && kernel_timeout(body) {
                skipping = true;
                continue;
            }
            if body.starts_with("(kernel) ") || body == "(kernel)" {
                out.push_str(prefix);
                out.push_str("(kernel)\n");
                skipping = true;
                continue;
            }
        } else if skipping {
            continue;
        }
        out.push_str(line.strip_suffix('\r').unwrap_or(line));
        out.push('\n');
    }
    out
}

/// How two outputs of a test of Lean's suite compare once kernel-specific text is set aside
/// (spec 001 FR4 / DEC-6, spec 040 FR45).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelComparison {
    /// The same output.
    Same,
    /// The same output but for the wording of kernel rejections, both sides rejecting at the
    /// same positions.
    KernelWording,
    /// The same output but for the kernel's deterministic timeouts (its heartbeat budget: one
    /// kernel reduces faster than the other).
    KernelTimeout,
    /// A real difference: anything else, including a kernel rejection on one side only (an
    /// accept/reject difference always fails).
    Differs,
}

/// spec 040 FR45: the comparison of two outputs of a test of Lean's suite, insensitive to the
/// kernel's error wording at the same rejection positions and to its deterministic timeouts.
pub fn kernel_comparison(reference: &str, slean: &str) -> KernelComparison {
    if same_output(reference, slean) {
        return KernelComparison::Same;
    }
    if kernel_normalized(reference, false) == kernel_normalized(slean, false) {
        return KernelComparison::KernelWording;
    }
    if kernel_normalized(reference, true) == kernel_normalized(slean, true) {
        return KernelComparison::KernelTimeout;
    }
    KernelComparison::Differs
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 001 FR1, DEC-9: generated IDs compare up to their numbering: `?m.43` against `?m.44`
    /// passes, while two IDs merged into one or one split into two still fail (positive
    /// controls), and a `?m.`/`_uniq.` inside another name, or another kind of ID, stays.
    #[test]
    fn generated_ids_compare_up_to_renaming() {
        assert!(same_output(
            "type mismatch ?m.43 : ?m.44\n_uniq.7",
            "type mismatch ?m.12 : ?m.13\n_uniq.900"
        ));
        assert!(!same_output("?m.1 =?= ?m.2", "?m.5 =?= ?m.5"), "merged");
        assert!(!same_output("?m.1 =?= ?m.1", "?m.5 =?= ?m.6"), "split");
        assert!(!same_output("?m.1 ?m.2 ?m.1", "?m.3 ?m.4 ?m.4"));
        assert!(same_messages("?m.10 ?u.3", "?m.11 ?u.3"));
        assert!(
            !same_messages("?u.3", "?u.4"),
            "only ?m and _uniq are renumbered"
        );
        assert_eq!(alpha_ids("x_uniq.5 a?m.7 ?m.x"), "x_uniq.5 a?m.1 ?m.x");
        assert_eq!(
            alpha_ids("?m.9 ?m.10 ?m.9 _uniq.3"),
            "?m.1 ?m.2 ?m.1 _uniq.1"
        );
        // A diff shows only the real difference, with the IDs renumbered.
        let d = line_diff("?m.4 ok\nx", "?m.8 ok\ny", 10);
        assert!(
            d.contains("x") && d.contains("y") && !d.contains("?m.8") && !d.contains("ok"),
            "{d}"
        );
    }

    #[test]
    fn mvars() {
        assert_eq!(
            mvar_suffixes("?m.123 ?_uniq.45 ?x_1.2 ?a.1.2"),
            "?m ?_uniq ?x_1.2 ?a.2"
        );
        assert_eq!(mvar_suffixes("?m. ?m.x ?"), "?m. ?m.x ?");
        assert_eq!(mvar_suffixes("f ?u.7 : ?α.3"), "f ?u : ?α.3");
    }

    #[test]
    fn urls() {
        assert_eq!(
            reference_urls(
                "see https://lean-lang.org/doc/reference/4.36.0/x and https://lean-lang.org/doc/reference/latest/y"
            ),
            "see REFERENCE/x and REFERENCE/y"
        );
        assert_eq!(
            reference_urls("https://lean-lang.org/doc/reference/v4.37.0-rc2/a"),
            "REFERENCE/a"
        );
        assert_eq!(
            reference_urls("https://lean-lang.org/doc/reference/other"),
            "https://lean-lang.org/doc/reference/other"
        );
    }

    #[test]
    fn measurement_lines() {
        assert_eq!(
            measurements("measurement: size 1337 B\nmeasurement: it 42\nmeasurement: x\nkeep\n"),
            "measurement: size ...\nmeasurement: it ...\nmeasurement: x\nkeep\n"
        );
    }

    #[test]
    fn diff() {
        let d = line_diff("a\nb\nc\n", "a\nx\nc\n", 10);
        assert_eq!(d, "@@ after line 1 @@\n+x\n-b");
        assert!(same_output("a\r\nb", "a\nb"));
    }

    /// Inputs and the output of Lean's three `perl -p -i -e` normalizations applied in
    /// order (tests/util.sh), recorded with perl 5.
    #[test]
    fn agrees_with_perl() {
        let input = "?m.123 ?_uniq.45 ?x_1.2 ?a.1.2\n?m. ?m.x ?\nf ?u.7 : ?α.3\n?_.5 ?__a.6 ??m.1 ?m.12a\nx?m.3.4.5\nhttps://lean-lang.org/doc/reference/4.36.0/x https://lean-lang.org/doc/reference/latest/y\nhttps://lean-lang.org/doc/reference/v4.37.0-rc2/a https://lean-lang.org/doc/reference/other\nhttps://lean-lang.org/doc/reference/4.36.0-rc https://lean-lang.org/doc/reference/v.x\nmeasurement: size 1337 B\nmeasurement: it 42\nmeasurement: x\nmeasurement: a b c d\nmeasurement:  a b\n";
        let perl = "?m ?_uniq ?x_1.2 ?a.2\n?m. ?m.x ?\nf ?u : ?α.3\n?_ ?__a ??m ?ma\nx?m.4.5\nREFERENCE/x REFERENCE/y\nREFERENCE/a https://lean-lang.org/doc/reference/other\nREFERENCE-rc REFERENCEx\nmeasurement: size ...\nmeasurement: it ...\nmeasurement: x\nmeasurement: a b c d\nmeasurement:  a b\n";
        assert_eq!(Normalize::ELAB.apply(input), perl);
    }
}

#[cfg(test)]
mod kernel_tests {
    use super::*;

    /// spec 040 FR45 (a): two kernels rejecting the same declaration at the same position with
    /// different wording (and different continuation lines) compare as kernel wording only.
    #[test]
    fn kernel_wording_at_the_same_position_passes() {
        let reference = "t.lean:3:0: error: (kernel) declaration type mismatch, 'f' has type\n  Nat\nbut it is expected to have type\n  Bool\nt.lean:9:2: info: 3\n";
        let slean =
            "t.lean:3:0: error: (kernel) type mismatch at declaration 'f'\nt.lean:9:2: info: 3\n";
        assert_eq!(
            kernel_comparison(reference, slean),
            KernelComparison::KernelWording
        );
        // Positive control: the same output is Same, and a difference outside kernel messages
        // (the info line) still differs.
        assert_eq!(
            kernel_comparison(reference, reference),
            KernelComparison::Same
        );
        let other =
            "t.lean:3:0: error: (kernel) type mismatch at declaration 'f'\nt.lean:9:2: info: 4\n";
        assert_eq!(
            kernel_comparison(reference, other),
            KernelComparison::Differs
        );
    }

    /// spec 040 FR45 (b): a kernel rejection on one side only, at another position, or a
    /// non-kernel error in its place, is an accept/reject difference and always differs.
    #[test]
    fn a_missing_or_extra_kernel_rejection_still_fails() {
        let rejected = "t.lean:3:0: error: (kernel) declaration has metavariables 'f'\n";
        assert_eq!(kernel_comparison(rejected, ""), KernelComparison::Differs);
        assert_eq!(kernel_comparison("", rejected), KernelComparison::Differs);
        let elsewhere = "t.lean:4:0: error: (kernel) declaration has metavariables 'f'\n";
        assert_eq!(
            kernel_comparison(rejected, elsewhere),
            KernelComparison::Differs
        );
        let elab = "t.lean:3:0: error: type mismatch\n";
        assert_eq!(kernel_comparison(rejected, elab), KernelComparison::Differs);
        // An accepted declaration's output after the rejection still counts.
        let extra = "t.lean:3:0: error: (kernel) declaration has metavariables 'f'\nt.lean:5:0: error: (kernel) unknown constant 'g'\n";
        assert_eq!(
            kernel_comparison(rejected, extra),
            KernelComparison::Differs
        );
    }

    /// spec 040 FR45 (c): a difference only in the kernel's deterministic timeouts (one kernel
    /// reduces in fewer heartbeats) compares as a kernel timeout, on either side; with any other
    /// difference beside it, it differs (positive control).
    #[test]
    fn a_kernel_timeout_difference_passes() {
        let timeout = "t.lean:7:0: error: (kernel) deterministic timeout\nt.lean:9:2: info: ok\n";
        let accepted = "t.lean:9:2: info: ok\n";
        assert_eq!(
            kernel_comparison(timeout, accepted),
            KernelComparison::KernelTimeout
        );
        assert_eq!(
            kernel_comparison(accepted, timeout),
            KernelComparison::KernelTimeout
        );
        let at_kernel = "t.lean:7:0: error: (deterministic) timeout at `kernel`, maximum number of heartbeats (200000) has been reached\nt.lean:9:2: info: ok\n";
        assert_eq!(
            kernel_comparison(at_kernel, accepted),
            KernelComparison::KernelTimeout
        );
        let whnf = "t.lean:7:0: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached\nt.lean:9:2: info: ok\n";
        assert_eq!(kernel_comparison(whnf, accepted), KernelComparison::Differs);
        assert_eq!(
            kernel_comparison(timeout, "t.lean:9:2: info: no\n"),
            KernelComparison::Differs
        );
    }
}
