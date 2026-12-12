//! Holes (`sorry` tokens) in Lean source text, and splicing candidate tactics into them.

/// A `sorry` token: its LSP position (0-based line, UTF-16 column) and byte offset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Hole {
    pub line: u64,
    pub character: u64,
    pub offset: usize,
}

fn advance(c: char, line: &mut u64, col: &mut u64) {
    if c == '\n' {
        *line += 1;
        *col = 0;
    } else {
        *col += c.len_utf16() as u64;
    }
}

fn ident_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?' | '.')
}

/// The `sorry` tokens of `text` outside comments and string literals, in order.
pub fn find_sorries(text: &str) -> Vec<Hole> {
    let mut out = Vec::new();
    let (mut line, mut col) = (0u64, 0u64);
    let mut depth = 0usize; // block comment nesting
    let mut in_line_comment = false;
    let mut in_string = false;
    let mut prev: Option<char> = None;
    let mut it = text.char_indices().peekable();
    while let Some((i, c)) = it.next() {
        let rest = &text[i..];
        if in_line_comment {
            if c == '\n' {
                in_line_comment = false;
            }
        } else if depth > 0 {
            if rest.starts_with("/-") {
                depth += 1;
                advance(c, &mut line, &mut col);
                let (_, c2) = it.next().expect("two chars");
                advance(c2, &mut line, &mut col);
                prev = Some(c2);
                continue;
            } else if rest.starts_with("-/") {
                depth -= 1;
                advance(c, &mut line, &mut col);
                let (_, c2) = it.next().expect("two chars");
                advance(c2, &mut line, &mut col);
                prev = Some(c2);
                continue;
            }
        } else if in_string {
            if c == '\\' {
                advance(c, &mut line, &mut col);
                if let Some((_, c2)) = it.next() {
                    advance(c2, &mut line, &mut col);
                }
                prev = None;
                continue;
            } else if c == '"' {
                in_string = false;
            }
        } else if rest.starts_with("--") {
            in_line_comment = true;
        } else if rest.starts_with("/-") {
            depth = 1;
            advance(c, &mut line, &mut col);
            let (_, c2) = it.next().expect("two chars");
            advance(c2, &mut line, &mut col);
            prev = Some(c2);
            continue;
        } else if c == '"' {
            in_string = true;
        } else if rest.starts_with("sorry")
            && !prev.is_some_and(ident_char)
            && !rest[5..].chars().next().is_some_and(ident_char)
        {
            out.push(Hole {
                line,
                character: col,
                offset: i,
            });
        }
        advance(c, &mut line, &mut col);
        prev = Some(c);
    }
    out
}

/// `text` with the `sorry` of `hole` replaced by `replacement`; the replacement's further lines
/// are indented to the hole's column, so a multi-line tactic block stays aligned.
pub fn splice(text: &str, hole: &Hole, replacement: &str) -> String {
    let line_start = text[..hole.offset].rfind('\n').map_or(0, |i| i + 1);
    let indent = " ".repeat(text[line_start..hole.offset].chars().count());
    let mut lines = replacement.lines();
    let mut body = lines.next().unwrap_or("").to_string();
    for l in lines {
        body.push('\n');
        if !l.is_empty() {
            body.push_str(&indent);
        }
        body.push_str(l);
    }
    format!(
        "{}{}{}",
        &text[..hole.offset],
        body,
        &text[hole.offset + 5..]
    )
}

/// The text a candidate tactic takes at a hole (spec 032 FR11): the tactic itself at a tactic
/// hole, `(by …)` at a term-mode `sorry` (a capture's `holeKind` is `term`).
pub fn hole_text(candidate: &str, term: bool) -> String {
    if !term {
        return candidate.to_string();
    }
    let lines: Vec<&str> = candidate.lines().collect();
    if lines.len() <= 1 {
        return format!("(by {candidate})");
    }
    let body: Vec<String> = lines.iter().map(|l| format!("  {l}")).collect();
    format!("(by\n{})", body.join("\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 032 FR11: a candidate at a term-mode hole is spliced as `(by …)`.
    #[test]
    fn snapshot_client_term_hole_text() {
        assert_eq!(hole_text("omega", false), "omega");
        assert_eq!(hole_text("omega", true), "(by omega)");
        assert_eq!(hole_text("intro x\nsimp", true), "(by\n  intro x\n  simp)");
        let text = "theorem t : 0 + 1 = 1 := sorry\n";
        let h = find_sorries(text)[0];
        assert_eq!(
            splice(text, &h, &hole_text("simp", true)),
            "theorem t : 0 + 1 = 1 := (by simp)\n"
        );
    }

    /// spec 032 FR11: `sorry` tokens are found outside comments and strings, with LSP positions.
    #[test]
    fn snapshot_client_finds_sorries() {
        let text = "theorem a : True := by\n  sorry\n-- sorry here is a comment\n/- sorry /- nested sorry -/ still -/\ndef s := \"sorry\"\ntheorem b : 1 = 1 := by sorry\ndef notASorry := sorryAx\nexample : x := (sorry)\n";
        let hs = find_sorries(text);
        let pos: Vec<(u64, u64)> = hs.iter().map(|h| (h.line, h.character)).collect();
        assert_eq!(pos, vec![(1, 2), (5, 24), (7, 16)]);
        for h in &hs {
            assert_eq!(&text[h.offset..h.offset + 5], "sorry");
        }
    }

    /// spec 032 FR11: columns are UTF-16 code units, as LSP counts them.
    #[test]
    fn snapshot_client_utf16_columns() {
        let text = "theorem t : ∀ n : ℕ, n = n := by sorry";
        let hs = find_sorries(text);
        assert_eq!(hs.len(), 1);
        assert_eq!(
            hs[0].character,
            text[..hs[0].offset].encode_utf16().count() as u64
        );
    }

    /// spec 032 FR11: a multi-line candidate is indented to the hole's column.
    #[test]
    fn snapshot_client_splice_indents() {
        let text = "theorem t : A ∧ B := by\n  sorry\n";
        let h = find_sorries(text)[0];
        assert_eq!(
            splice(text, &h, "constructor\n· exact a\n· exact b"),
            "theorem t : A ∧ B := by\n  constructor\n  · exact a\n  · exact b\n"
        );
        assert_eq!(
            splice(text, &h, "simp"),
            "theorem t : A ∧ B := by\n  simp\n"
        );
    }
}
