//! Response files, as the drivers of gcc and clang read them: a file named `@file` among a command's arguments, whose text
//! has arguments of its own, for a command that is too long for the system. White space is between two of them, a backslash
//! before a character that stands for itself, and quotes are around what belongs together.

/// The arguments that the text of a response file has.
pub fn split(text: &str) -> Vec<String> {
    let mut v = Vec::new();
    let mut cur = String::new();
    let mut started = false;
    let mut quote: Option<char> = None;
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match (c, quote) {
            ('\\', _) => {
                if let Some(n) = chars.next() {
                    cur.push(n);
                }
                started = true;
            }
            (q, Some(open)) if q == open => quote = None,
            (q @ ('"' | '\''), None) => {
                quote = Some(q);
                started = true;
            }
            (w, None) if w.is_whitespace() => {
                if started {
                    v.push(std::mem::take(&mut cur));
                    started = false;
                }
            }
            (c, _) => {
                cur.push(c);
                started = true;
            }
        }
    }
    if started {
        v.push(cur);
    }
    v
}

/// The text of a response file that has the arguments `args`, a line each.
pub fn text<S: AsRef<str>>(args: impl IntoIterator<Item = S>) -> String {
    let mut s = String::new();
    for a in args {
        // (an argument without a character is its quotes)
        s.push('"');
        for c in a.as_ref().chars() {
            if matches!(c, '\\' | '"') {
                s.push('\\');
            }
            s.push(c);
        }
        s.push_str("\"\n");
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    fn strs(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    /// spec 035 FR41: arguments apart by white space, a backslash before a character, quotes around several, one of no
    /// character.
    #[test]
    fn a_response_file_is_read_as_the_driver_reads_it() {
        assert_eq!(
            split("\"-o\"\n\"/a b/c\"\n-Wl,x\\ y 'q r'\n"),
            strs(&["-o", "/a b/c", "-Wl,x y", "q r"])
        );
        assert_eq!(split("\"\"\n"), strs(&[""]));
    }

    /// spec 035 FR41: whatever an argument has in it, its response file has it: what the driver takes for something else is
    /// escaped.
    #[test]
    fn a_response_file_has_the_arguments_that_it_was_made_of() {
        let args = strs(&[
            r"C:\Program Files\llvm\lib\a.o",
            "-Wl,--out-implib,x.dll.a",
            "say \"hi\"",
            "it's",
            "",
            "two\nlines",
        ]);
        assert_eq!(split(&text(&args)), args);
    }
}
