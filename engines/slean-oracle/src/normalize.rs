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

/// The real path of `path`, as a user would give it to a program: on Windows without the `\\?\` with which the system's own answer begins, which a program
/// would take over into what it says and into the paths that it gives to others.
pub fn real_path(path: &std::path::Path) -> std::io::Result<std::path::PathBuf> {
    let real = path.canonicalize()?;
    Ok(match real.to_str().and_then(|p| p.strip_prefix(r"\\?\")) {
        // (a share's is `\\?\UNC\server\share`, which nothing here is on)
        Some(p) if p.as_bytes().get(1) == Some(&b':') => p.into(),
        _ => real,
    })
}

/// The ways in which a program writes the directory `dir`: as it is; and on Windows with its drive's letter small or large, with either separator, with
/// each `\` twice, as in JSON, and as the address of a file (`file:///z%3A/x`).
pub fn spelled(dir: &std::path::Path) -> Vec<String> {
    let text = dir.to_string_lossy();
    let text = text.strip_prefix(r"\\?\").unwrap_or(&text);
    let Some((drive, rest)) = text.split_once(':').filter(|(d, _)| d.len() == 1) else {
        return vec![text.to_string()];
    };
    let mut all = Vec::new();
    for drive in [drive.to_uppercase(), drive.to_lowercase()] {
        let slashes = rest.replace('\\', "/");
        all.push(format!("{drive}:{}", rest.replace('\\', r"\\")));
        all.push(format!("{drive}:{rest}"));
        all.push(format!("{drive}:{slashes}"));
        all.push(format!("{drive}%3A{slashes}"));
    }
    all
}

/// The address of `path` as an editor gives it: `file:///tmp/my%20package/A.lean`, `file:///c%3A/my%20package/A.lean`.
pub fn file_uri(path: &std::path::Path) -> String {
    uri_of(&path.display().to_string(), cfg!(windows))
}

/// [`file_uri`] of the path `path`, on Windows or elsewhere.
fn uri_of(path: &str, windows: bool) -> String {
    let path = match windows {
        true => format!("/{}", path.strip_prefix(r"\\?\").unwrap_or(path)).replace('\\', "/"),
        false => path.to_string(),
    };
    let mut uri = String::from("file://");
    for (at, byte) in path.bytes().enumerate() {
        match byte {
            // (the drive's)
            b'A'..=b'Z' if windows && at == 1 => uri.push(byte.to_ascii_lowercase().into()),
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'/' | b'-' | b'.' | b'_' | b'~' => {
                uri.push(byte.into())
            }
            _ => uri.push_str(&format!("%{byte:02X}")),
        }
    }
    uri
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

/// spec 001 FR1, DEC-9: each side's generated IDs renumbered by first appearance: slean-olean's `alpha_ids`, by which `#guard_msgs` compares its
/// docstring, too. Here one with two counters is one ID: Lean gives a part of its work names of its own below a number of the whole's
/// (`_uniq.8.4886`), and on Lean 4.37 both sides' second numbers differ (spec 027 FR115). That's so of `_uniq` and `_fvar` alone, and one digit
/// isn't taken for such a number: `_fvar.7.1` can be a variable's first field.
pub fn alpha_ids(text: &str) -> String {
    let digits = |s: &str| s.bytes().take_while(u8::is_ascii_digit).count();
    let mut ids: std::collections::HashMap<&str, usize> = Default::default();
    let (mut out, mut last) = (String::with_capacity(text.len()), 0);
    for (at, _) in text.match_indices('_') {
        let kind = &text[at..];
        if at < last || !kind.starts_with("_uniq.") && !kind.starts_with("_fvar.") {
            continue;
        }
        let first = digits(&kind[6..]);
        let second = kind[6 + first..].strip_prefix('.').map_or(0, digits);
        if first > 0 && second > 1 {
            let end = at + 6 + first + 1 + second;
            let next = ids.len() + 1;
            let n = *ids.entry(&text[at..end]).or_insert(next);
            // (a number that no counter comes to: as many of them as there are IDs in the text)
            out.push_str(&text[last..at + 6]);
            out.push_str(&format!("{}", u64::MAX - n as u64));
            last = end;
        }
    }
    out.push_str(&text[last..]);
    slean_olean::equiv::alpha_ids(&out)
}

/// spec 001 FR1, DEC-9: two message texts compare equal up to [`alpha_ids`].
pub fn same_messages(a: &str, b: &str) -> bool {
    a == b || alpha_ids(a) == alpha_ids(b)
}

/// `text` without the native stacks panics print after their messages (`backtrace:`, then a line for
/// each frame, ending in its address; on macOS one that begins with its number and its file, `3   libleanshared.dylib   0x000000011434bf18 name + 60`): no two builds
/// have the same. Threads that panic at once write between each other's lines.
pub fn without_backtraces(text: &str) -> String {
    // (a frame in code of no file, as compiled at run time, is its address alone)
    let address = |l: &str| {
        let last = l.trim_end().rsplit(' ').next().unwrap_or("");
        let digits = last.strip_prefix("[0x").and_then(|d| d.strip_suffix(']'));
        digits.is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_hexdigit()))
    };
    let numbered = |l: &str| {
        // (a file's name may have a space in it: what stands behind the address is `name + offset`)
        let mut words = l.split_whitespace();
        let number = words
            .next()
            .is_some_and(|n| n.bytes().all(|b| b.is_ascii_digit()));
        let at = words.find(|w| {
            let digits = w.strip_prefix("0x").unwrap_or("");
            digits.len() == 16 && digits.bytes().all(|b| b.is_ascii_hexdigit())
        });
        let last = l.rsplit_once(" + ").map(|(_, offset)| offset.trim_end());
        number
            && at.is_some()
            && last.is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    };
    let frame = |l: &str| l == "(stack trace unavailable)" || address(l) || numbered(l);
    let starts = |l: &str| l.trim_end() == "backtrace:";
    let panic = |l: &str| l.starts_with("PANIC at ");
    let mut lines = text.split('\n').peekable();
    let mut out = Vec::new();
    while let Some(l) = lines.next() {
        let next = lines
            .peek()
            .is_some_and(|n| frame(n) || starts(n) || panic(n));
        if !(starts(l) && next) {
            out.push(l);
            continue;
        }
        while let Some(l) = lines.next_if(|l| frame(l) || starts(l) || panic(l)) {
            if panic(l) {
                out.push(l);
            }
        }
    }
    out.join("\n")
}

/// `text` with the names that `IO.FS.createTempFile` and `createTempDir` made numbered by first appearance (`/tmp/tmp.x7Kq02Bd`: the C library's eight letters or
/// digits, another name in each run): two that are one name on one side are one on the other, too. They give whole paths, so such a name stands behind a `/` or a `\`: `tmp.antisymm`, a
/// hypothesis' theorem, isn't one.
pub fn temporary_names(text: &str) -> String {
    let mut names: std::collections::HashMap<&str, usize> = Default::default();
    let (mut out, mut last) = (String::with_capacity(text.len()), 0);
    for (at, start) in text.match_indices("tmp.") {
        let name = at + start.len();
        let its = &text[name..];
        let n = its
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric())
            .count();
        let begins = text[..at].ends_with(['/', '\\']);
        if n != 8 || !begins {
            continue;
        }
        let next = names.len() + 1;
        let number = *names.entry(&its[..n]).or_insert(next);
        out.push_str(&text[last..name]);
        out.push_str(&format!("<{number}>"));
        last = name + n;
    }
    out.push_str(&text[last..]);
    out
}

/// Equality of two outputs up to a carriage return at the end of a line, like
/// `diff --strip-trailing-cr`, up to the generated IDs' numbers ([`alpha_ids`], spec 001 DEC-9) and temporary files' names ([`temporary_names`]), and
/// but for the stacks of panics (spec 040 FR102). An internal panic ends the process, and says so again where another
/// thread comes to the same one before the end: its line counts once.
pub fn same_output(a: &str, b: &str) -> bool {
    let strip = |s: &str| -> Vec<String> {
        let text = alpha_ids(&temporary_names(&without_backtraces(s)));
        let lines = text.split('\n');
        let mut lines: Vec<String> = lines
            .map(|l| l.strip_suffix('\r').unwrap_or(l).to_string())
            .collect();
        lines.dedup_by(|again, l| again == l && l.starts_with("INTERNAL PANIC: "));
        lines
    };
    a == b || strip(a) == strip(b)
}

/// A unified-style line diff of two texts (`-` lines only in `a`, `+` lines only in `b`),
/// at most `max_lines` lines long, each side's generated IDs renumbered first ([`alpha_ids`], spec 001
/// DEC-9: only real differences are shown).
pub fn line_diff(a: &str, b: &str, max_lines: usize) -> String {
    let texts = [a, b].map(|t| alpha_ids(&temporary_names(&without_backtraces(t))));
    let [a, b] = &texts;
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
        // `<file>:<line>:<column>` before the severity, or `<file>:<line>:<column>-<line>:<column>`
        // (Lean's `printMessageEndPos`, as Lean's test suite runs).
        let mut pos = &line[..i];
        if let Some((start, end)) = pos.rsplit_once('-')
            && end
                .split_once(':')
                .is_some_and(|(r, c)| digits(r) && digits(c))
        {
            pos = start;
        }
        let mut parts = pos.rsplitn(3, ':');
        let (col, row) = (parts.next()?, parts.next()?);
        let file = parts.next()?;
        if !file.is_empty() && digits(row) && digits(col) {
            let end = i + sev.len();
            return Some((&line[..end], &line[end..]));
        }
    }
    None
}

/// Whether `s` is a nonempty run of decimal digits.
fn digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// Whether a diagnostic body is one of the kernel's resource limits: its deterministic timeout
/// (its heartbeat budget spent: `(kernel) deterministic timeout`, or a timeout `at
/// 'kernel'`/`` at `kernel` ``), or its recursion depth (`(kernel) deep recursion detected`),
/// which slean's kernel reaches at other points than Lean's (spec 001 DEC-6).
fn kernel_timeout(body: &str) -> bool {
    (body.starts_with("(kernel)")
        && (body.contains("deterministic timeout") || body.contains("deep recursion")))
        || (body.contains("deterministic) timeout") && body.contains("kernel"))
}

/// The first line of a message (a diagnostic's body, or one of `#guard_msgs`'s messages) up to and
/// including its kernel exception's text, when it holds one (`(kernel) …`, Lean's
/// `Kernel.Exception.toMessageData`, at its start or after another message's words): its verdict,
/// whatever the kernel's words.
fn kernel_verdict(line: &str) -> Option<&str> {
    let i = line.find("(kernel)")?;
    let end = i + "(kernel)".len();
    let rest = &line[end..];
    (rest.is_empty() || rest.starts_with(' ')).then(|| &line[..end])
}

/// Lean's output with each kernel rejection's message (a diagnostic whose body holds a kernel
/// exception's text, [`kernel_verdict`]) reduced to its position and verdict,
/// `<file>:<line>:<column>: error: (kernel)`, its continuation lines dropped, and each kernel
/// exception's message printed outside a diagnostic reduced as [`kernel_line`] does; with
/// `drop_timeouts`, the kernel's deterministic timeouts are dropped whole. Every other line stays
/// as it is.
fn kernel_normalized(text: &str, drop_timeouts: bool) -> String {
    let mut out = String::with_capacity(text.len());
    let mut skipping = false;
    // Under a kernel exception's message printed outside a diagnostic: its continuation lines go.
    let mut continuing = false;
    for line in text.split('\n') {
        if let Some((prefix, body)) = diagnostic_header(line) {
            skipping = false;
            continuing = false;
            if drop_timeouts && kernel_timeout(body) {
                skipping = true;
                continue;
            }
            if let Some(verdict) = kernel_verdict(body) {
                out.push_str(prefix);
                out.push_str(verdict);
                out.push('\n');
                skipping = true;
                continue;
            }
        } else if skipping || (continuing && kernel_continuation(line)) {
            continue;
        } else if let Some(verdict) = kernel_line(line) {
            out.push_str(verdict);
            out.push('\n');
            continuing = true;
            continue;
        }
        continuing = false;
        out.push_str(line.strip_suffix('\r').unwrap_or(line));
        out.push('\n');
    }
    out
}

/// A kernel exception's message printed at the start of a line outside a diagnostic (an uncaught
/// exception, leanchecker's report of a replay it rejects), reduced to its verdict: its first line
/// without the words that introduce the terms Lean's kernel prints after it (` has type`,
/// `, expression:`). Its kind and the declaration it names stay.
fn kernel_line(line: &str) -> Option<&str> {
    let l = line.strip_suffix('\r').unwrap_or(line).trim_end();
    if !l.starts_with("(kernel) ") {
        return None;
    }
    Some(
        l.strip_suffix(" has type")
            .or_else(|| l.strip_suffix(", expression:"))
            .unwrap_or(l),
    )
}

/// A continuation line of a kernel exception's message: an indented term, or a line Lean's
/// `Kernel.Exception.toMessageData` writes between its terms.
fn kernel_continuation(line: &str) -> bool {
    let l = line.strip_suffix('\r').unwrap_or(line);
    (l.starts_with(char::is_whitespace) && !l.trim().is_empty())
        || matches!(
            l,
            "but it is expected to have type" | "argument has type" | "but function has type"
        )
}

/// spec 040 FR45: how the detail of a test of Lean's suite that passes on the kernel's error
/// wording alone starts (spec 001 DEC-6).
pub const KERNEL_WORDING: &str =
    "the kernel's error wording differs, rejecting at the same positions";

/// How two outputs of a test of Lean's suite compare once kernel-specific text is set aside
/// (spec 001 FR4 / DEC-6, spec 040 FR45).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelComparison {
    /// The same output.
    Same,
    /// The same output but for the kernel's `diagnostics` counters (the evaluation-based kernel's
    /// unfoldings, spec 001 DEC-6).
    KernelCounters,
    /// The same output but for the wording of kernel rejections, both sides rejecting at the
    /// same positions (and for the kernel's counters).
    KernelWording,
    /// The same output but for the kernel's deterministic timeouts (its heartbeat budget: one
    /// kernel reduces faster than the other).
    KernelTimeout,
    /// A real difference: anything else, including a kernel rejection on one side only (an
    /// accept/reject difference always fails).
    Differs,
}

/// spec 040 FR45: the comparison of two outputs of a test of Lean's suite, insensitive to the
/// kernel's `diagnostics` counters, to its error wording at the same rejection positions (in a
/// `#guard_msgs` docstring too; spec 001 DEC-6) and to its deterministic timeouts; the counters
/// alone are told apart from the wording (spec 040 FR45).
pub fn kernel_comparison(reference: &str, slean: &str) -> KernelComparison {
    if same_output(reference, slean) {
        return KernelComparison::Same;
    }
    if same_output(
        &without_kernel_counters_in(&without_exempt_guards(reference, false)),
        &without_kernel_counters_in(&without_exempt_guards(slean, false)),
    ) {
        return KernelComparison::KernelCounters;
    }
    let (reference, slean) = (
        without_kernel_counters_in(&without_exempt_guards(reference, true)),
        without_kernel_counters_in(&without_exempt_guards(slean, true)),
    );
    if kernel_normalized(&reference, false) == kernel_normalized(&slean, false) {
        return KernelComparison::KernelWording;
    }
    if kernel_normalized(&reference, true) == kernel_normalized(&slean, true) {
        return KernelComparison::KernelTimeout;
    }
    KernelComparison::Differs
}

/// Lean's hint after the counters `diagnostics` reports (`Lean/Util/Diagnostics.lean`).
const DIAG_HINT: &str =
    "use `set_option diagnostics.threshold <num>` to control threshold for reporting counters";

/// Whether line `l` of a message is one of the kernel's `diagnostics` counters: `[kernel] unfolded
/// declarations (max: …, num: …):` or one of its `[kernel] <constant> ↦ <count>` lines.
fn kernel_counter(l: &str) -> bool {
    text_alone(l.trim_start()).starts_with("[kernel] ")
}

/// A message's first line without the severity Lean leaves out when it prints the message as its
/// text alone (an information's, a trace's).
fn text_alone(l: &str) -> &str {
    l.strip_prefix("info: ")
        .or_else(|| l.strip_prefix("trace: "))
        .unwrap_or(l)
}

/// What is left of a message (its lines, the first one's severity included or not) once the
/// kernel's `diagnostics` counters are set aside (spec 040 FR45, spec 001 DEC-6: they count the
/// evaluation-based kernel's unfoldings): `None` when nothing but them and Lean's hint is left, the
/// message itself when it holds none.
fn without_kernel_counters(lines: &[&str]) -> Option<Vec<String>> {
    if !lines.iter().any(|l| kernel_counter(l)) {
        return Some(lines.iter().map(|l| l.to_string()).collect());
    }
    let rest: Vec<String> = lines
        .iter()
        .filter(|l| !kernel_counter(l))
        .map(|l| l.to_string())
        .collect();
    // Lean's frame around the counters: the trace's header and its hint.
    let frame_only = rest.iter().all(|l| {
        let t = l.trim();
        let t = text_alone(t).trim();
        t.is_empty() || t == DIAG_HINT || t == DIAG_HEADER
    });
    (!frame_only).then_some(rest)
}

/// The first line of the trace `diagnostics` reports its counters in.
const DIAG_HEADER: &str = "[diag] Diagnostics";

/// `text` with each diagnostic's kernel `diagnostics` counters set aside
/// ([`without_kernel_counters`]): a diagnostic that held nothing else is left out.
fn without_kernel_counters_in(text: &str) -> String {
    let lines: Vec<&str> = text.split('\n').collect();
    let mut out: Vec<String> = Vec::with_capacity(lines.len());
    let mut i = 0;
    while i < lines.len() {
        // An information printed as its text alone (`lean` prints one so): the trace and its
        // indented lines.
        if lines[i].trim_end() == DIAG_HEADER {
            let end = (i + 1..lines.len())
                .find(|&j| !lines[j].starts_with(char::is_whitespace) || lines[j].trim().is_empty())
                .unwrap_or(lines.len());
            if let Some(rest) = without_kernel_counters(&lines[i..end]) {
                out.extend(rest);
            }
            i = end;
            continue;
        }
        let Some((prefix, body)) = diagnostic_header(lines[i]) else {
            out.push(lines[i].to_string());
            i += 1;
            continue;
        };
        let mut end = (i + 1..lines.len())
            .find(|&j| diagnostic_header(lines[j]).is_some())
            .unwrap_or(lines.len());
        // Blank lines after the message are not of it.
        while end > i + 1 && lines[end - 1].trim().is_empty() {
            end -= 1;
        }
        let mut msg = vec![body];
        msg.extend_from_slice(&lines[i + 1..end]);
        if let Some(rest) = without_kernel_counters(&msg) {
            let mut rest = rest.into_iter();
            if let Some(first) = rest.next() {
                out.push(format!("{prefix}{}", first.trim_start()));
            }
            out.extend(rest);
        }
        i = end;
    }
    out.join("\n")
}

/// The body of `#guard_msgs`'s failure (Lean's `Elab/GuardMsgs.lean`), whose continuation lines
/// are the diff of the docstring's messages against the generated ones (`guard_msgs.diff`).
const GUARD_MSGS_FAILED: &str = "❌️ Docstring on `#guard_msgs` does not match generated message:";

/// `text` without the `#guard_msgs` failures whose docstring differs from the generated messages
/// only in the kernel's `diagnostics` counters, or with `wording` also in the wording of kernel
/// rejections (spec 040 FR45), and without the generated messages each put back on the log just
/// before it: a passing `#guard_msgs` leaves neither.
fn without_exempt_guards(text: &str, wording: bool) -> String {
    let lines: Vec<&str> = text.split('\n').collect();
    let mut drop = vec![false; lines.len()];
    for (i, l) in lines.iter().enumerate() {
        let Some((_, body)) = diagnostic_header(l) else {
            continue;
        };
        if body.trim_end() != GUARD_MSGS_FAILED {
            continue;
        }
        // The diff ends at the next diagnostic or at the next message printed as its text alone
        // (one a later `#guard_msgs` put back): a line of neither side of the diff.
        let end = (i + 1..lines.len())
            .find(|&j| {
                diagnostic_header(lines[j]).is_some()
                    || !(lines[j].is_empty() || lines[j].starts_with(['-', '+', ' ']))
            })
            .unwrap_or(lines.len());
        let Some(generated) = guard_exempt(&lines[i + 1..end], wording) else {
            continue;
        };
        if let Some(start) = put_back(&lines[..i], &generated, wording) {
            drop[start..end].iter_mut().for_each(|x| *x = true);
        }
    }
    lines
        .iter()
        .zip(&drop)
        .filter(|(_, d)| !**d)
        .map(|(l, _)| *l)
        .collect::<Vec<_>>()
        .join("\n")
}

/// Where the generated messages a failed `#guard_msgs` put back on the log start, in the output
/// `before` it: the messages, in their order, end right before it, each printed as Lean prints it
/// (`<position>: error: …` and `<position>: warning: …` with their continuation lines, an
/// information's or a trace's text alone), with `wording` a kernel rejection's in any wording.
fn put_back(before: &[&str], generated: &[String], wording: bool) -> Option<usize> {
    let mut at = before.len();
    for m in generated.iter().rev() {
        let mut ls: Vec<&str> = m.lines().collect();
        if let Some(verdict) = ls
            .first()
            .and_then(|l| kernel_verdict(l))
            .filter(|_| wording)
        {
            // The nearest diagnostic above with this verdict, nothing but its continuation lines
            // after it.
            let h = (0..at)
                .rev()
                .find(|&j| diagnostic_header(before[j]).is_some())?;
            let (prefix, body) = diagnostic_header(before[h])?;
            let severity = prefix.trim_end().trim_end_matches(':').rsplit_once(": ")?.1;
            if kernel_verdict(&format!("{severity}: {body}"))? != verdict {
                return None;
            }
            at = h;
            continue;
        }
        if let Some(first) = ls.first().copied() {
            ls[0] = text_alone(first);
        }
        let start = at.checked_sub(ls.len())?;
        let printed = &before[start..at];
        let first_ok = match diagnostic_header(printed[0]) {
            Some((prefix, body)) => {
                let severity = prefix.trim_end().trim_end_matches(':').rsplit_once(": ")?.1;
                format!("{severity}: {body}") == ls[0]
            }
            None => printed[0] == ls[0],
        };
        if !first_ok || printed[1..] != ls[1..] {
            return None;
        }
        at = start;
    }
    Some(at)
}

/// For the diff of a `#guard_msgs` failure (`Diff.linesToString`: `- ` before a line of the
/// docstring only, `+ ` before one of the generated messages only, `  ` before one of both), the
/// generated messages when the two sides differ only in the kernel's `diagnostics` counters, or with
/// `wording` also in the wording of kernel rejections (a message holding a kernel exception's text,
/// its continuation lines included); `None` otherwise.
fn guard_exempt(diff: &[&str], wording: bool) -> Option<Vec<String>> {
    let (mut expected, mut generated) = (Vec::new(), Vec::new());
    for l in diff {
        let l = l.strip_suffix('\r').unwrap_or(l);
        let (side, rest) = match l.as_bytes().first() {
            Some(b'-') => (Some(true), &l[1..]),
            Some(b'+') => (Some(false), &l[1..]),
            Some(b' ') => (None, &l[1..]),
            // The blank line after the failure's first line, and the end of the output.
            None => continue,
            Some(_) => return None,
        };
        let line = rest.strip_prefix(' ').unwrap_or(rest);
        match side {
            Some(true) => expected.push(line),
            Some(false) => generated.push(line),
            None => {
                expected.push(line);
                generated.push(line);
            }
        }
    }
    // With `wording`, a kernel rejection's message reduced to its verdict.
    fn verdict(m: &str, wording: bool) -> Option<&str> {
        m.lines()
            .next()
            .and_then(kernel_verdict)
            .filter(|_| wording)
    }
    let reduced = |ms: &[String]| -> Vec<String> {
        ms.iter()
            .map(|m| match verdict(m, wording) {
                Some(v) => v.to_string(),
                None => m.clone(),
            })
            .collect()
    };
    let (e, g) = (messages(&expected), messages(&generated));
    let kernel = e
        .iter()
        .chain(&g)
        .any(|m| verdict(m, wording).is_some() || m.lines().any(kernel_counter));
    // The kernel's `diagnostics` counters set aside, a message of nothing else left out.
    let counted = |ms: &[String]| -> Vec<String> {
        ms.iter()
            .filter_map(|m| {
                let ls: Vec<&str> = m.lines().collect();
                without_kernel_counters(&ls).map(|r| r.join("\n"))
            })
            .collect()
    };
    if !kernel || reduced(&counted(&e)) != reduced(&counted(&g)) {
        return None;
    }
    Some(g)
}

/// The messages of one side of a `#guard_msgs` diff, which separates them with `---` lines.
fn messages(lines: &[&str]) -> Vec<String> {
    lines
        .split(|l| l.trim_end() == "---")
        .map(|m| m.join("\n").trim().to_string())
        .filter(|m| !m.is_empty())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR5: a file's address as an editor writes it, on each system.
    #[test]
    fn a_file_has_the_address_that_an_editor_gives_it() {
        assert_eq!(uri_of("/tmp/w/A.lean", false), "file:///tmp/w/A.lean");
        let named = "file:///tmp/my%20package%20%C3%A9/A.lean";
        assert_eq!(uri_of("/tmp/my package é/A.lean", false), named);
        let named = "file:///c%3A/my%20package%20%C3%A9/A.lean";
        assert_eq!(uri_of(r"C:\my package é\A.lean", true), named);
        assert_eq!(uri_of(r"\\?\C:\my package é\A.lean", true), named);
    }

    /// spec 040 FR137: a directory is found however a program writes it.
    #[test]
    fn a_directory_is_found_in_each_of_its_spellings() {
        let said = |dir: &str, text: &str| {
            (spelled(std::path::Path::new(dir)).iter())
                .fold(text.to_string(), |text, d| text.replace(d, "<x>"))
        };
        assert_eq!(
            said("/a/b", "file:///a/b/c.lean /a/b"),
            "file://<x>/c.lean <x>"
        );
        let dir = r"\\?\Z:\a b\c";
        for text in [
            r"Z:\a b\c",
            r"z:\a b\c",
            r"z:\\a b\\c",
            "Z:/a b/c",
            "z%3A/a b/c",
        ] {
            assert_eq!(said(dir, &format!("in {text}!")), "in <x>!", "{text}");
        }
        assert_eq!(said(dir, r"Y:\a b\c"), r"Y:\a b\c");
    }

    /// spec 040 FR102: a panic's stack is left out of a comparison, its message is not.
    #[test]
    fn a_panics_stack_is_not_compared() {
        let reference = "a\nPANIC at f M:1:2: no\nbacktrace:\n/lib/libleanshared.so(f+0x6e) [0x7f3e]\n\
                         /lib/libleanshared.so(+0x9a) [0x7f49]\nb";
        let slean = "a\nPANIC at f M:1:2: no\nbacktrace:\n(stack trace unavailable)\nb";
        assert!(same_output(reference, slean));
        assert!(!line_diff(reference, slean, 9).contains("0x7f"));
        assert!(!same_output(reference, &slean.replace(": no", ": yes")));
        let none = "a\nPANIC at f M:1:2: no\nb";
        assert!(same_output(reference, none), "a side that prints no stack");
        for (a, b) in [(reference, "a\nb"), ("a\nb", slean)] {
            assert!(!same_output(a, b), "one side alone panics");
        }
        assert!(!same_output("backtrace:\nx", "backtrace:\ny"), "no stack");
        // Two threads at once, then one after the other; and one panic too few.
        let one = "PANIC at f M:1:2: no\n";
        let (start, frame) = ("backtrace:\n", "/lib/a.so(f+0x6e) [0x7f3e]\n");
        let at_once = [one, start, one, frame, start, frame, frame, "b"].concat();
        let in_turn = [one, start, frame, frame, one, start, frame, "b"].concat();
        assert!(same_output(&at_once, &in_turn));
        assert!(!same_output(&at_once, &[one, start, frame, "b"].concat()));
        let compiled = slean.replace(
            "(stack trace unavailable)",
            "[0x7f84]\n/bin/lean(+0x3c) [0x56]",
        );
        assert!(
            same_output(reference, &compiled),
            "a frame that is no file's"
        );
        // As macOS writes it, each side in its own files; and what only looks like it stays.
        let of = |file: &str, at: &str, name: &str| {
            format!(
                "a\nPANIC at f M:1:2: no\nbacktrace:\n0   {file:<35} {at} {name} + 60\n10  libsystem_pthread.dylib             0x0000000187bc7bc8 _pthread_start + 136\nb"
            )
        };
        let stock = of(
            "libleanshared.dylib",
            "0x000000011434bf18",
            "_ZN4leanL15print_backtraceEb",
        );
        let slean = of("lean", "0x00000001061b4900", "_RNvNtCs5TzK0a2AyFB_4core");
        assert!(same_output(&stock, &slean) && same_output(&stock, none));
        assert!(!same_output(
            &stock,
            &slean.replace("\nb", "\n1 x 0x12 + 3\nb")
        ));
    }

    /// spec 040 FR137: a temporary file has another name in each run, so an error that names one is the same but for that (GitHub's Windows, Dec 30, 2026: two tests in which
    /// both Leans refuse to write over a file that they have mapped). Two names stay two, and what isn't such a name counts.
    #[test]
    fn a_temporary_files_name_is_another_in_each_run() {
        let of = |a: &str, b: &str| {
            format!(
                "invalid argument\n  file: C:\\Temp\\tmp.{a}\\x.olean\n/tmp/tmp.{b}/x /tmp/tmp.{a}"
            )
        };
        let one = of("XXvQQRKu", "x7Kq02Bd");
        assert!(same_output(&one, &of("XX7izzDs", "9vnsC2ux")));
        assert!(!same_output(&one, &of("XX7izzDs", "XX7izzDs")));
        assert!(!same_output(&one, &one.replace("x.olean", "y.olean")));
        assert!(!same_output("/tmp/tmp.x7Kq02B", "/tmp/tmp.x7Kq02C"));
        // (a theorem about a hypothesis `tmp`)
        assert!(!same_output("tmp.antisymm", "tmp.injective"));
        assert!(!same_output(" tmp.antisymm", " tmp.antisymp"));
    }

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
        // The universe metavariables and free variables the same generator mints (meta7: `_fvar.8020`
        // against `_fvar.7400`), each kind numbered on its own.
        assert!(same_messages(
            "?m.10 ?u.3 _fvar.8020",
            "?m.11 ?u.9 _fvar.7400"
        ));
        assert!(
            !same_messages("_fvar.1 _fvar.2", "_fvar.7 _fvar.7"),
            "merged free variables"
        );
        assert!(
            !same_messages("?u.1 ?u.1", "?u.4 ?u.5"),
            "split universe metavariables"
        );
        assert!(!same_messages("x.3", "x.4"), "other numbered names stay");
        assert_eq!(
            alpha_ids("?m.5 ?u.5 _fvar.5 _uniq.5"),
            "?m.1 ?u.1 _fvar.1 _uniq.1"
        );
        assert_eq!(alpha_ids("a_fvar.5"), "a_fvar.5");
        assert_eq!(alpha_ids("x_uniq.5 a?m.7 ?m.x"), "x_uniq.1 a?m.1 ?m.x");
        // an ID with two counters is one, and none of the others: the first number may say another thing (spec 027 FR115)
        let of = |a: &str, b: &str| {
            format!("[simp] _uniq.8.{a} ↦ 1\n[simp] _uniq.8.{b} ↦ 2, _fvar.96.3 _uniq.4")
        };
        assert!(same_messages(&of("4886", "4573"), &of("4472", "4177")));
        assert!(!same_messages(&of("4886", "4573"), &of("4472", "4472")));
        assert!(!same_messages(
            "_uniq.8.11 _uniq.8",
            "_uniq.8.11 _uniq.8.11"
        ));
        assert!(!same_messages(
            "_uniq.8.11 _uniq.9.11",
            "_uniq.8.11 _uniq.8.11"
        ));
        assert!(!same_messages(
            "_uniq.8.11 _fvar.8.11",
            "_uniq.8.11 _uniq.8.11"
        ));
        assert!(
            !same_messages("?m.7.1", "?m.7.2") && !same_messages("_fvar.7.1", "_fvar.7.2"),
            "a variable's fields"
        );
        // tests/server_interactive/completionPrefixIssue.lean: a completion item's `f_uniq.52`.
        assert!(same_messages("\"f_uniq.52\"", "\"f_uniq.23\""));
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

    /// spec 040 FR92: a second thread may come to the internal panic that ends the process before the end, and says the
    /// same: that line counts once. Another panic, one side's alone, and any other line said twice still differ.
    #[test]
    fn an_internal_panic_counts_once() {
        let once = "a\nINTERNAL PANIC: Nat.shiftl exponent is too big\n";
        let twice = "a\nINTERNAL PANIC: Nat.shiftl exponent is too big\nINTERNAL PANIC: Nat.shiftl exponent is too big\n";
        assert!(same_output(once, twice) && same_output(twice, once));
        assert!(!same_output(once, "a\n"));
        assert!(!same_output(once, &once.replace("shiftl", "pow")));
        let another = format!("{once}INTERNAL PANIC: out of memory\n");
        assert!(!same_output(once, &another));
        assert!(!same_output("a\nb\n", "a\nb\nb\n"));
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
        // With end positions too (`printMessageEndPos`, as Lean's test suite runs).
        let ranged = |s: &str| s.replace("t.lean:3:0:", "t.lean:3:0-4:9:");
        assert_eq!(
            kernel_comparison(&ranged(reference), &ranged(slean)),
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
        // spec 001 DEC-6: the kernel's recursion depth, which slean's kernel reaches at other
        // points than Lean's, is one of its limits too; the elaborator's is not.
        let deep = "t.lean:7:0: error: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit\nt.lean:9:2: info: ok\n";
        assert_eq!(
            kernel_comparison(deep, accepted),
            KernelComparison::KernelTimeout
        );
        let elab_deep =
            "t.lean:7:0: error: maximum recursion depth has been reached\nt.lean:9:2: info: ok\n";
        assert_eq!(
            kernel_comparison(elab_deep, accepted),
            KernelComparison::Differs
        );
    }

    /// spec 040 FR45 (d): a `#guard_msgs` whose docstring has Lean's kernel message fails on slean's
    /// wording; with the generated messages it put back, it compares as kernel wording. A failure
    /// of another kind (a kernel rejection on one side only, another message changed) still
    /// differs (positive controls).
    #[test]
    fn a_guard_msgs_failure_on_kernel_wording_alone_passes() {
        let guard = |diff: &str| {
            format!(
                "t.lean:2:0: info: before\nt.lean:4:0: error: (kernel) type mismatch at 'f'\nt.lean:3:0: error: \u{274c}\u{fe0f} Docstring on `#guard_msgs` does not match generated message:\n\n{diff}t.lean:9:2: info: ok\n"
            )
        };
        let reference = "t.lean:2:0: info: before\nt.lean:9:2: info: ok\n";
        let wording = guard(
            "- error: (kernel) declaration type mismatch, 'f' has type\n-   Nat\n- but it is expected to have type\n-   Bool\n+ error: (kernel) type mismatch at 'f'\n",
        );
        assert_eq!(
            kernel_comparison(reference, &wording),
            KernelComparison::KernelWording
        );
        let ranged = |s: &str| {
            s.replace(":4:0:", ":4:0-6:3:")
                .replace(":3:0:", ":3:0-3:11:")
        };
        assert_eq!(
            kernel_comparison(reference, &ranged(&wording)),
            KernelComparison::KernelWording
        );
        // Slean accepts where the docstring expects a kernel rejection: no message put back.
        let accepted = "t.lean:2:0: info: before\nt.lean:3:0: error: \u{274c}\u{fe0f} Docstring on `#guard_msgs` does not match generated message:\n\n- error: (kernel) declaration has metavariables 'f'\nt.lean:9:2: info: ok\n";
        assert_eq!(
            kernel_comparison(reference, accepted),
            KernelComparison::Differs
        );
        // Another message changed beside the kernel's.
        let more = guard(
            "- error: (kernel) declaration has metavariables 'f'\n+ error: (kernel) type mismatch at 'f'\n  ---\n- info: 3\n+ info: 4\n",
        );
        assert_eq!(
            kernel_comparison(reference, &more),
            KernelComparison::Differs
        );
        // Slean rejects where the docstring expects another message.
        let extra = guard("- info: 3\n+ error: (kernel) type mismatch at 'f'\n");
        assert_eq!(
            kernel_comparison(reference, &extra),
            KernelComparison::Differs
        );
        // An information among the generated messages (printed as its text alone), and a kernel
        // exception's text after another message's words.
        let both = "t.lean:2:0: info: before\nkernel accepted f\nt.lean:4:0: error: seed: (kernel) type expected\nt.lean:3:0: error: \u{274c}\u{fe0f} Docstring on `#guard_msgs` does not match generated message:\n\n  info: kernel accepted f\n  ---\n  error: seed: (kernel) type expected\n-   resultSort w\nt.lean:9:2: info: ok\n";
        assert_eq!(
            kernel_comparison(reference, both),
            KernelComparison::KernelWording
        );
        // The information put back is not the generated one's (positive control).
        let other = both.replacen("kernel accepted f\n", "kernel accepted g\n", 1);
        assert_eq!(
            kernel_comparison(reference, &other),
            KernelComparison::Differs
        );
    }

    /// spec 040 FR45, spec 001 DEC-6: the kernel's `diagnostics` counters (`[kernel] unfolded
    /// declarations …`, the evaluation-based kernel's unfoldings) are set aside: a message of
    /// nothing else on one side only, other counts, or a section of them inside a message with
    /// other counters compares as the kernel's counters alone (told apart from its wording), in the
    /// output and in a `#guard_msgs` docstring.
    /// Positive controls: another counter's count, and another message, still differ.
    #[test]
    fn the_kernel_s_diagnostics_counters_are_set_aside() {
        let hint = "use `set_option diagnostics.threshold <num>` to control threshold for reporting counters";
        let kernel = format!(
            "t.lean:3:0: info: [kernel] unfolded declarations (max: 86, num: 1):\n  [kernel] OfNat.ofNat \u{21a6} 86\n{hint}\n"
        );
        let reference = format!("{kernel}t.lean:5:0: error: boom\n");
        let wording =
            |a: &str, b: &str| kernel_comparison(a, b) == KernelComparison::KernelCounters;
        assert!(wording(&reference, "t.lean:5:0: error: boom\n"));
        assert!(wording(&reference, &reference.replace("86", "12")));
        assert!(!wording(&reference, "t.lean:5:0: error: bang\n"));
        let mixed = format!(
            "t.lean:3:0: info: [reduction] unfolded declarations (max: 9, num: 1):\n  [reduction] Nat.add \u{21a6} 9\n  [kernel] unfolded declarations (max: 86, num: 1):\n    [kernel] OfNat.ofNat \u{21a6} 86\n  {hint}\n"
        );
        let no_kernel = format!(
            "t.lean:3:0: info: [reduction] unfolded declarations (max: 9, num: 1):\n  [reduction] Nat.add \u{21a6} 9\n  {hint}\n"
        );
        assert!(wording(&mixed, &no_kernel));
        assert!(wording(&mixed, &mixed.replace("86", "3")));
        assert!(!wording(&mixed, &mixed.replace("\u{21a6} 9", "\u{21a6} 8")));
        // A `#guard_msgs` whose docstring differs from the generated messages in the counters (an
        // information put back is printed as its text alone).
        let guard = |diff: &str| {
            format!(
                "t.lean:2:0: info: before\n[kernel] unfolded declarations (max: 12, num: 1):\n  [kernel] OfNat.ofNat \u{21a6} 12\n  {hint}\nt.lean:3:0: error: \u{274c}\u{fe0f} Docstring on `#guard_msgs` does not match generated message:\n\n{diff}t.lean:9:2: info: ok\n"
            )
        };
        let passed = "t.lean:2:0: info: before\nt.lean:9:2: info: ok\n";
        let counts = guard(&format!(
            "- info: [kernel] unfolded declarations (max: 86, num: 1):\n-   [kernel] OfNat.ofNat \u{21a6} 86\n+ info: [kernel] unfolded declarations (max: 12, num: 1):\n+   [kernel] OfNat.ofNat \u{21a6} 12\n    {hint}\n"
        ));
        assert!(wording(passed, &counts));
        let more = guard(&format!(
            "- info: [kernel] unfolded declarations (max: 86, num: 1):\n-   [kernel] OfNat.ofNat \u{21a6} 86\n+ info: [kernel] unfolded declarations (max: 12, num: 1):\n+   [kernel] OfNat.ofNat \u{21a6} 12\n    {hint}\n  ---\n- info: 3\n+ info: 4\n"
        ));
        assert!(!wording(passed, &more));
        // `lean`'s output, which prints an information as its text alone: a `[diag] Diagnostics`
        // trace of the kernel's counters alone on one side, and beside the elaborator's.
        let trace = format!(
            "[diag] Diagnostics\n  [kernel] unfolded declarations (max: 86, num: 1):\n    [kernel] OfNat.ofNat \u{21a6} 86\n  {hint}\nt.lean:30:0: error: boom\n"
        );
        assert!(wording(&trace, "t.lean:30:0: error: boom\n"));
        assert!(wording(&trace, &trace.replace("86", "112")));
        let both = format!(
            "[diag] Diagnostics\n  [reduction] unfolded declarations (max: 79, num: 1):\n    [reduction] Nat.rec \u{21a6} 79\n  [kernel] unfolded declarations (max: 80, num: 1):\n    [kernel] Nat.rec \u{21a6} 80\n  {hint}\n"
        );
        let elab_only = format!(
            "[diag] Diagnostics\n  [reduction] unfolded declarations (max: 79, num: 1):\n    [reduction] Nat.rec \u{21a6} 79\n  {hint}\n"
        );
        assert!(wording(&both, &elab_only));
        assert!(!wording(&both, &elab_only.replace("79", "78")));
        assert!(!wording(&trace, "t.lean:30:0: error: bang\n"));
        // A `#guard_msgs` over traces (Lean's tests/elab/ack): the generated traces put back as
        // their text alone, the kernel's counters differing.
        let simp = format!(
            "[simp] Diagnostics\n  [simp] used theorems (max: 57, num: 1):\n    [simp] ack.eq_3 \u{21a6} 57\n  {hint}\n"
        );
        let traced = format!(
            "t.lean:2:0: info: before\n{simp}[diag] Diagnostics\n  [kernel] unfolded declarations (max: 112, num: 1):\n    [kernel] OfNat.ofNat \u{21a6} 112\n  {hint}\nt.lean:23:0: error: \u{274c}\u{fe0f} Docstring on `#guard_msgs` does not match generated message:\n\n  trace: [simp] Diagnostics\n    [simp] used theorems (max: 57, num: 1):\n      [simp] ack.eq_3 \u{21a6} 57\n    {hint}\n  ---\n  trace: [diag] Diagnostics\n-   [kernel] unfolded declarations (max: 86, num: 1):\n-     [kernel] OfNat.ofNat \u{21a6} 86\n+   [kernel] unfolded declarations (max: 112, num: 1):\n+     [kernel] OfNat.ofNat \u{21a6} 112\n    {hint}\nt.lean:9:2: info: ok\n"
        );
        assert!(wording(passed, &traced));
        // Two such `#guard_msgs` in a row: the second's traces, put back as their text alone,
        // end the first's diff.
        let block = traced
            .trim_start_matches("t.lean:2:0: info: before\n")
            .trim_end_matches("t.lean:9:2: info: ok\n")
            .to_string();
        let twice = format!("t.lean:2:0: info: before\n{block}{block}t.lean:9:2: info: ok\n");
        assert!(wording(passed, &twice));
        // The elaborator's trace put back is not the generated one (positive control).
        let other = traced.replacen(
            "ack.eq_3 \u{21a6} 57\n  use",
            "ack.eq_3 \u{21a6} 58\n  use",
            1,
        );
        assert!(!wording(passed, &other));
    }

    /// spec 040 FR45 (e): a kernel exception's message printed outside a diagnostic (leanchecker's
    /// report of a replay it rejects, Lean's tests/pkg/leanchecker) compares by its verdict: its
    /// kind and the declaration it names, without Lean's terms. Positive controls: another kind,
    /// no kernel rejection on one side, and a difference in the line after its continuation
    /// lines all differ.
    #[test]
    fn a_kernel_exception_outside_a_diagnostic_compares_by_its_verdict() {
        let head = "leanchecker found a problem in T.AddFalse\nuncaught exception: while replaying declaration 'false':\n";
        let reference = format!(
            "{head}(kernel) declaration type mismatch, 'false' has type\n  Prop\nbut it is expected to have type\n  False\ndone\n"
        );
        let slean = format!("{head}(kernel) declaration type mismatch, 'false'\ndone\n");
        assert_eq!(
            kernel_comparison(&reference, &slean),
            KernelComparison::KernelWording
        );
        let kind = format!("{head}(kernel) application type mismatch\n  f x\ndone\n");
        assert_eq!(
            kernel_comparison(&reference, &kind),
            KernelComparison::Differs
        );
        let none = format!("{head}No such constructor False.intro\ndone\n");
        assert_eq!(
            kernel_comparison(&reference, &none),
            KernelComparison::Differs
        );
        let after = format!("{head}(kernel) declaration type mismatch, 'false'\ndone twice\n");
        assert_eq!(
            kernel_comparison(&reference, &after),
            KernelComparison::Differs
        );
    }
}
