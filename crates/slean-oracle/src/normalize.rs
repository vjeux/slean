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
            if i + 1 < b.len() && is_word(b[i + 1]) {
                if let Some(end) = try_end(i + 2) {
                    matched = Some((i + 2, end));
                }
            }
            // Alternative 2: `_` and one or more word characters (greedy, with
            // backtracking, which can only end the name before a `.`).
            if matched.is_none() && i + 1 < b.len() && b[i + 1] == b'_' {
                let mut k = i + 2;
                while k < b.len() && is_word(b[k]) {
                    k += 1;
                }
                if k > i + 2 {
                    if let Some(end) = try_end(k) {
                        matched = Some((k, end));
                    }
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

/// Equality of two outputs up to a carriage return at the end of a line, like
/// `diff --strip-trailing-cr`.
pub fn same_output(a: &str, b: &str) -> bool {
    let strip = |s: &str| -> Vec<String> {
        s.split('\n')
            .map(|l| l.strip_suffix('\r').unwrap_or(l).to_string())
            .collect()
    };
    strip(a) == strip(b)
}

/// A unified-style line diff of two texts (`-` lines only in `a`, `+` lines only in `b`),
/// at most `max_lines` lines long.
pub fn line_diff(a: &str, b: &str, max_lines: usize) -> String {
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

#[cfg(test)]
mod tests {
    use super::*;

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
