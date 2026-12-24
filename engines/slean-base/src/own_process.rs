//! spec 044 FR48: which modules have a process of their own in a `lake build` from the start. Lake asks before it runs one, and the
//! check that runs modules as sessions of one process leaves the same ones out (FR15).

/// What the text of a module names that needs a process of its own: a function that loads a native library (spec 044 FR43), tells the
/// process's id or waits for a signal, or its files in `/proc` (FR49), or `unsafe` code of its own (FR50). The module then has one from
/// the start. One that uses the other things without naming them (a function of its imports does) leaves when it does (slean-rt's
/// `session::leave`).
pub fn named_in(text: &str) -> Option<&'static str> {
    const NAMES: &[&str] = &[
        "Dynlib",
        "dynlib",
        "loadPlugin",
        "load_plugin",
        "getPID",
        "osGetPid",
        "/proc/self",
        "Signal.Waiter",
        "UV.Signal",
    ];
    let named = NAMES.iter().find(|name| text.contains(*name)).copied();
    named.or_else(|| has_unsafe_code(text).then_some("unsafe code"))
}

/// spec 044 FR50: whether the word `unsafe` stands in `text` for code: not for one of `aesop`'s rules, which has its
/// chance behind it (`@[aesop unsafe 90%]`), or a list of rules before it (`aesop (add unsafe h)`). A comment counts too,
/// as the text isn't parsed here: that costs the module an import.
fn has_unsafe_code(text: &str) -> bool {
    let part = |c: char| c.is_alphanumeric() || "_.'!?«»`".contains(c);
    let of_a_rule = |before: &str, after: &str| {
        let line = before.rsplit('\n').next().unwrap_or_default().trim_end();
        let list = ["aesop", "add"].iter().find_map(|w| line.strip_suffix(w));
        let in_a_list = list.is_some_and(|l| l.trim_end().ends_with(['(', '[', ',']));
        let number = after.trim_start();
        let rest = number.trim_start_matches(|c: char| c.is_ascii_digit());
        let has_a_chance = rest.len() < number.len() && rest.trim_start().starts_with('%');
        in_a_list || has_a_chance
    };
    text.match_indices("unsafe").any(|(at, word)| {
        let (before, after) = (&text[..at], &text[at + word.len()..]);
        !before.ends_with(part) && !after.starts_with(part) && !of_a_rule(before, after)
    })
}

#[cfg(test)]
mod tests {
    /// spec 044 FR50: the word stands for code wherever a module's text may have it, and not in another word, in a
    /// quoted one, or in a rule of `aesop`'s.
    #[test]
    fn the_word_unsafe_is_code_but_in_aesop_s_rules() {
        for text in [
            "unsafe def f := 1",
            "@[inline] private unsafe def f := 1",
            "def f := unsafe do g",
            "def f := (unsafe\n  g h)",
            "aesop (add unsafe h)\nunsafe def f := 1",
            "end add\nunsafe def f := 1",
            "-- what we add\nunsafe def f := 1",
            "f_add unsafe g",
            "def f := unsafe 1 + g (h x)",
        ] {
            assert!(super::has_unsafe_code(text), "{text}");
        }
        for text in [
            "def f := unsafeCast x",
            "def evalUnsafe := is_unsafe",
            "/-- Not `unsafe`. -/",
            "@[aesop unsafe 90%]",
            "attribute [aesop unsafe\n  5% forward] h",
            "aesop (add unsafe h, safe g)",
            "@[simp, aesop unsafe]",
            "aesop (add safe g,\n  unsafe 10 % h)",
        ] {
            assert!(!super::has_unsafe_code(text), "{text}");
        }
    }
}
