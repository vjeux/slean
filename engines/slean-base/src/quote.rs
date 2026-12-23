//! Text as a literal of Lean's: `Char.quote` and `String.quote` (`src/Init/Data/Repr.lean` of Lean v4.36.0).

/// `c` as it stands in a string's literal, or in a character's.
pub fn char_in(c: char, string: bool, out: &mut String) {
    match c {
        '\n' => out.push_str("\\n"),
        '\t' => out.push_str("\\t"),
        '\\' => out.push_str("\\\\"),
        '"' => out.push_str("\\\""),
        '\'' if !string => out.push_str("\\'"),
        '\0'..='\x1f' | '\x7f' => out.push_str(&format!("\\x{:02x}", u32::from(c))),
        _ => out.push(c),
    }
}

/// `Char.quote`.
pub fn char(c: char) -> String {
    let mut out = String::from("'");
    char_in(c, false, &mut out);
    out.push('\'');
    out
}

/// `String.quote`.
pub fn string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    s.chars().for_each(|c| char_in(c, true, &mut out));
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    /// What `String.quote` and `Char.quote` of Lean v4.36.0 give.
    #[test]
    fn literals_are_leans() {
        assert_eq!(
            super::string("a\n\t\r\\\"'\x00\x1f\x7f é"),
            r#""a\n\t\x0d\\\"'\x00\x1f\x7f é""#
        );
        assert_eq!(super::char('\''), r"'\''");
        assert_eq!(super::char('"'), r#"'\"'"#);
        assert_eq!(super::char('é'), "'é'");
    }
}
