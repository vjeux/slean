//! spec 017 FR73: the number of what this slean writes. A repair that makes what was written before wrong
//! changes it, by a line in `rebuilds.txt`, and each Lean release has its own. A pack holds the number of the
//! slean that made it, and so does Lake's trace of a module kept as `.olean` files; the caches of what was
//! derived from modules are keyed by it. slean takes what has its own number, and builds the rest again. What
//! stock Lean wrote has none.

/// One line for each change, and one for each release, which changes nothing.
pub const REBUILDS: &str = include_str!("../rebuilds.txt");

/// The number of what a slean writes.
pub type Number = [u8; 16];

/// This slean's number.
pub fn number() -> &'static Number {
    static OURS: crate::sync::OnceLock<Number> = crate::sync::OnceLock::new();
    OURS.get_or_init(|| number_of(crate::lean_release::GITHASH, REBUILDS))
}

/// [`number`] in hexadecimal.
pub fn hex() -> String {
    number().iter().map(|b| format!("{b:02x}")).collect()
}

/// The number that the lines `rebuilds` give a slean for the Lean of commit `lean`: the start of their BLAKE3
/// hash.
pub fn number_of(lean: &str, rebuilds: &str) -> Number {
    let mut h = blake3::Hasher::new();
    h.update(lean.as_bytes());
    h.update(b"\n");
    for line in changes(rebuilds) {
        h.update(line.as_bytes());
        h.update(b"\n");
    }
    h.finalize().as_bytes()[..16].try_into().expect("16 bytes")
}

/// The lines of `rebuilds` that say a change, in order: no comment, no release.
pub fn changes(rebuilds: &str) -> impl Iterator<Item = &str> {
    lines(rebuilds).filter(|l| !l.starts_with("release "))
}

/// The lines of `rebuilds`, without its comments.
pub fn lines(rebuilds: &str) -> impl Iterator<Item = &str> {
    let said = |l: &&str| !l.is_empty() && !l.starts_with('#');
    rebuilds.lines().map(str::trim).filter(said)
}

/// What Lake's trace of a module begins with when slean's `lean` wrote the module as `.olean` files, which
/// have no place for the number: the first property of its JSON, which stock Lake passes over.
pub fn trace_start() -> &'static str {
    static START: crate::sync::OnceLock<String> = crate::sync::OnceLock::new();
    START.get_or_init(|| format!("{ANY_START}{}\",\n ", hex()))
}

/// How [`trace_start`] begins, of whichever slean.
const ANY_START: &str = "{\"slean\": \"";

/// `text`, Lake's trace of what this slean's `lean` wrote, saying so ([`trace_start`]).
pub fn signed(text: &str) -> String {
    match text.strip_prefix('{') {
        Some(rest) if numbered(text) == By::Stock => format!("{}{rest}", trace_start()),
        _ => text.to_string(),
    }
}

/// Whether a slean from before there was a number wrote `text`, the trace of a module it kept as `.olean`
/// files, or of code compiled apart from its module: Lake logs there the command that ran. It set variables of
/// slean's own, or its program was one of a toolchain with slean in its name, as elan has them.
fn unnumbered(text: &str) -> bool {
    let ran = |separator: &str, program: &str| {
        let toolchain = text
            .find(program)
            .and_then(|at| text[..at].rsplit(separator).next());
        toolchain.is_some_and(|name| name.contains("slean"))
    };
    text.contains(" SLEAN_INTERNAL_")
        || ran("/", "/bin/lean ")
        || ran("/", "/bin/leanir ")
        || ran(r"\\", r"\\bin\\lean.exe ")
        || ran(r"\\", r"\\bin\\leanir.exe ")
}

/// Who wrote the module that a trace is of ([`by`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum By {
    /// Nothing says a slean did: stock Lean.
    Stock,
    /// A slean with this one's number.
    Us,
    /// Another, or one from before there was a number.
    Another,
}

/// Who wrote the module that the trace `text` is of.
pub fn by(text: &str) -> By {
    match numbered(text) {
        By::Stock if unnumbered(text) => By::Another,
        by => by,
    }
}

/// [`by`], of a trace that may be of something else than a module: by its number alone.
pub fn numbered(text: &str) -> By {
    match (text.starts_with(trace_start()), text.starts_with(ANY_START)) {
        (true, _) => By::Us,
        (_, true) => By::Another,
        // (`leantar` writes the trace of a module's archive anew, its properties in another order)
        _ if text.contains("\"slean\"") => match property(text, "slean") {
            Some(n) if n == hex() => By::Us,
            Some(_) => By::Another,
            None => By::Stock,
        },
        _ => By::Stock,
    }
}

/// The text between the quotes of the string that the property `name` of the JSON object `text` is, if it is one.
fn property<'a>(text: &'a str, name: &str) -> Option<&'a str> {
    /// A string's text and what follows its end, `text` being what follows its start.
    fn string(text: &str) -> Option<(&str, &str)> {
        let mut at = 0;
        loop {
            at += text[at..].find(['"', '\\'])?;
            if text[at..].starts_with('"') {
                return Some((&text[..at], &text[at + 1..]));
            }
            // (a backslash and what it escapes, an ASCII character in JSON)
            at += 2;
            text.get(at..)?;
        }
    }
    let (mut depth, mut rest) = (0usize, text);
    loop {
        let at = rest.find(['"', '{', '[', '}', ']'])?;
        let (found, after) = rest[at..].split_at(1);
        rest = after;
        match found {
            "{" | "[" => depth += 1,
            "}" | "]" => depth = depth.checked_sub(1)?,
            _ => {
                let (own, after) = string(after)?;
                rest = after;
                if depth == 1
                    && own == name
                    && let Some(value) = after.trim_start().strip_prefix(':')
                {
                    return Some(string(value.trim_start().strip_prefix('"')?)?.0);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR73: each change gives a number of its own, two branches' changes together too, and so does
    /// each Lean; a comment or a release changes nothing.
    #[test]
    fn each_change_gives_a_number_of_its_own() {
        let number_of = |rebuilds| super::number_of("611c", rebuilds);
        let one = number_of("# a comment\nrelease 1.9.0\n2026-12-22\n");
        assert_eq!(one, number_of("2026-12-22\nrelease 1.10.0\n"));
        let (left, right) = ("2026-12-22\n2027-01-03\n", "2026-12-22\n2027-01-05\n");
        let both = number_of("2026-12-22\n2027-01-03\n2027-01-05\n");
        let all = [one, number_of(left), number_of(right), both, *number()];
        for (i, a) in all[..4].iter().enumerate() {
            assert!(all[..i].iter().all(|b| a != b));
        }
        assert_ne!(one, super::number_of("eb6c", "2026-12-22\n"));
        assert_eq!(
            *number(),
            super::number_of(crate::lean_release::GITHASH, REBUILDS)
        );
        assert!(changes(REBUILDS).count() > 0);
        assert_ne!(
            *number(),
            [0; 16],
            "zeros are of a slean before there was a number"
        );
    }

    /// spec 017 FR73: a trace says who wrote its module.
    #[test]
    fn a_trace_says_who_wrote_its_module() {
        let stock = "{\"synthetic\": false,\n \"depHash\": \"3143573bcda4e95d\"}";
        let ours = signed(stock);
        assert!(ours.starts_with(trace_start()) && ours.ends_with("3143573bcda4e95d\"}"));
        assert_eq!(signed(&ours), ours);
        // As `leantar` writes the trace of an archive; and what only looks like it.
        let last = format!(
            "{{\"log\":[{{\"message\":\"a \\\\\\\"{{\"}}],\"slean\":\"{}\"}}",
            hex()
        );
        assert_eq!(by(&last), By::Us);
        assert_eq!(by(&last.replace(&hex(), &"0".repeat(32))), By::Another);
        for other in [
            format!("{{\"outputs\": {{\"slean\": \"{}\"}}}}", hex()),
            format!("{{\"log\": \"\\\"slean\\\": \\\"{}\\\"\"}}", hex()),
            "{\"inputs\": [\"slean\", \"x\"]}".to_string(),
            "{\"slean\"".to_string(),
        ] {
            assert_eq!(by(&other), By::Stock, "{other}");
        }
        assert_eq!(by(stock), By::Stock);
        assert_eq!(by(&ours), By::Us);
        assert_eq!(by(&ours.replace(&hex(), &"0".repeat(32))), By::Another);
        assert_eq!(by(""), By::Stock);
        let logged = |env: &str| {
            format!(
                "{{\"log\":\n [{{\"message\": \".> LEAN_PATH=/w/lib{env} /t/bin/lean /w/A.lean\"}}]}}"
            )
        };
        assert_eq!(by(&logged("")), By::Stock);
        assert_eq!(by(&logged(" SLEAN_INTERNAL_OBSERVE=/w")), By::Another);
        let ran = |lean: &str| {
            format!(
                "{{\"log\":\n [{{\"message\": \".> LEAN_PATH=/slean/lib {lean} /slean/A.lean\"}}]}}"
            )
        };
        for (stock, slean) in [
            (
                "/h/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean",
                "/h/.elan/toolchains/vjeux--slean---v4.36.0-slean.1.5.0/bin/lean",
            ),
            (
                r"C:\\slean\\leanprover--lean4---v4.36.0\\bin\\lean.exe",
                r"C:\\h\\vjeux--slean---v4.36.0-slean.1.5.0\\bin\\lean.exe",
            ),
        ] {
            assert_eq!(by(&ran(stock)), By::Stock);
            assert_eq!(by(&ran(slean)), By::Another);
            assert_eq!(numbered(&ran(slean)), By::Stock);
        }
        assert_eq!(by(&signed(&logged(" SLEAN_INTERNAL_OBSERVE=/w"))), By::Us);
    }
}
