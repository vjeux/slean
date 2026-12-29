//! spec 015 FR92: the names that Lean's compiler gives to the functions it makes for others, and what is said where one
//! is a declared function's too.

use crate::names::Part;

/// The numbered forms: `f._lam_0`, `f._closed_3`.
const NUMBERED: [&str; 4] = ["_lam_", "_elam_", "_closed_", "_boxed_const_"];

/// Whether the text `part` ends with a number behind `form`.
fn is_numbered(form: &str, part: &str) -> bool {
    let number = part.strip_prefix(form);
    number.is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
}

/// Whether [`made_for`] may find a function for a name whose last part is this: most names end in none of them.
pub fn may_be_made(last: Option<&str>) -> bool {
    // (a number: that of macro scopes)
    last.is_none_or(|part| part.starts_with('_') || part.starts_with("spec_"))
}

/// The function that Lean's compiler makes a function of the name `parts` for, if it makes one of such a name: `f`, by its
/// parts' places, for `f._redArg`, `f._boxed`, `f._lam_0`, `f._elam_0`, `f._closed_0`, `f._boxed_const_0` and
/// `g._at_.f.spec_0`, for each of those in the place of `f` too. A name with macro scopes
/// (`f._redArg._@.M.12._hygCtx._hyg.3`) has them behind what the compiler adds, but for `_boxed`.
///
/// (Whether a name can be one shows its last part: [`may_be_made`].)
pub fn made_for(parts: &[Part<'_>]) -> Option<Vec<usize>> {
    before_it_was_made(parts, |of, at| drop(of.drain(..=at)))
}

/// The function whose code is in a function that Lean's compiler makes, if it makes one of the name `parts`: `f`, by its parts' places, as
/// in [`made_for`], but `g` for the copy `g._at_.f.spec_0`.
pub fn made_of(parts: &[Part<'_>]) -> Option<Vec<usize>> {
    before_it_was_made(parts, |of, at| of.truncate(at))
}

/// The same, with the function that a copy was made for, as that one is named itself: `f` for `g._at_.f.spec_0`, whatever `f` is made for. (Where `g` is a copy,
/// too, it's `g`'s.)
pub fn copied(parts: &[Part<'_>]) -> Option<(Vec<usize>, Option<Vec<usize>>)> {
    let copied_for = std::cell::RefCell::new(None);
    let of = before_it_was_made(parts, |of, at| {
        copied_for.replace(Some(of.split_off(at)[1..].to_vec()));
    })?;
    Some((of, copied_for.into_inner()))
}

/// What's left of the name `parts` without all that the compiler added. `copy` takes the one of a copy's two functions that's asked for: it
/// gets the name without the `spec_0`, and the place of its `_at_`.
fn before_it_was_made(
    parts: &[Part<'_>],
    copy: impl Fn(&mut Vec<usize>, usize),
) -> Option<Vec<usize>> {
    let text = |i: usize| parts[i].as_str().unwrap_or_default();
    let is_its = |i: usize| {
        let part = text(i);
        matches!(part, "_redArg" | "_boxed") || NUMBERED.iter().any(|form| is_numbered(form, part))
    };
    let mut of: Vec<usize> = (0..parts.len()).collect();
    let mut made = false;
    loop {
        let end = before_scopes(&of, parts);
        let last = |of: &[usize]| of.last().copied();
        if let Some(i) = last(&of)
            && of.len() > 1
            && is_its(i)
        {
            of.pop();
        } else if let Some(i) = last(&of[..end])
            && end > 1
            && is_its(i)
        {
            of.remove(end - 1);
        } else if let Some(at) = specialized_for(&of[..end], &text) {
            of.remove(end - 1);
            copy(&mut of, at);
        } else {
            return made.then_some(of);
        }
        made = true;
    }
}

/// How many of the parts `of` of the name `parts` are before its macro scopes, if it ends with them.
fn before_scopes(of: &[usize], parts: &[Part<'_>]) -> usize {
    let ends =
        matches!(of, [.., hyg, n] if parts[*hyg] == Part::Str("_hyg") && parts[*n].is_number());
    let scopes = of
        .iter()
        .rposition(|&i| ends && parts[i] == Part::Str("_@"));
    scopes.unwrap_or(of.len())
}

/// Whether the compiler gives the name `parts` in its first phase: to a function that it specializes
/// (`g._at_.f.spec_0`), or lifts out of an instance (`f._elam_0`).
pub fn is_made_first(parts: &[Part<'_>]) -> bool {
    let all: Vec<usize> = (0..parts.len()).collect();
    let last = before_scopes(&all, parts).checked_sub(1);
    let last = last.and_then(|i| parts[i].as_str()).unwrap_or_default();
    is_numbered("spec_", last) || is_numbered("_elam_", last)
}

/// Where in `of` the `_at_` is that its last part, a `spec_0`, belongs to: `g._at_.f.spec_0`, where `g` and `f` can be
/// such names too.
fn specialized_for<'a>(of: &[usize], text: &impl Fn(usize) -> &'a str) -> Option<usize> {
    let mut open = 0;
    for (at, &i) in of.iter().enumerate().rev() {
        let is_spec = is_numbered("spec_", text(i));
        if at + 1 == of.len() && !is_spec {
            return None;
        }
        open += usize::from(is_spec);
        open -= usize::from(text(i) == "_at_");
        if open == 0 {
            return (at > 0 && at + 2 < of.len()).then_some(at);
        }
    }
    None
}

/// spec 015 FR92 (DIFFERENCES.md): two functions of the name `f`, one that the module `declares` has and one that Lean's
/// compiler made for the function `of` in the module `made`, as the error says it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Two {
    pub f: String,
    pub of: String,
    pub declares: String,
    pub made: String,
}

impl std::fmt::Display for Two {
    fn fmt(&self, w: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Two {
            f,
            of,
            declares,
            made,
        } = self;
        let at = match made == declares {
            true => "there".to_string(),
            false => format!("in the module `{made}`"),
        };
        write!(
            w,
            "cannot tell which function `{f}` is: the module `{declares}` declares one, and Lean's compiler made \
             another one of that name {at}, for `{of}`. Rename the one that `{declares}` declares."
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parts(dotted: &str) -> Vec<Part<'_>> {
        dotted.split('.').map(Part::of).collect()
    }

    /// The parts of the function that one of the name `dotted` is made for, if the compiler gives such a name.
    fn of(dotted: &str) -> Option<Vec<Part<'_>>> {
        let parts = parts(dotted);
        Some(made_for(&parts)?.iter().map(|&i| parts[i]).collect())
    }

    /// spec 015 FR92: which of them it gives before the others, with macro scopes and without.
    #[test]
    fn specialized_and_lifted_functions_are_made_first() {
        let is = |dotted: &str| is_made_first(&parts(dotted));
        assert!(is("g._at_.f.spec_0") && is("f._elam_2") && is("f._elam_0._@.M.1._hygCtx._hyg.2"));
        for name in [
            "",
            "f",
            "f._lam_0",
            "g._at_.f.spec_0._redArg",
            "f._elam_0._@.M.1._hygCtx._hyg.2._boxed",
        ] {
            assert!(!is(name), "{name}");
        }
    }

    /// spec 043 FR38: which function a copy is made of, and for which one.
    #[test]
    fn a_copy_says_what_it_is_made_of_and_for_whom() {
        let is = |dotted: &str, of: &str, for_: Option<&str>| {
            let all = parts(dotted);
            let text = |of: &[usize]| of.iter().map(|&i| all[i]).collect::<Vec<_>>();
            let (made_of, made_for) = copied(&all).expect("a name of the compiler's");
            assert_eq!(text(&made_of), parts(of), "{dotted}");
            assert_eq!(made_for.map(|f| text(&f)), for_.map(parts), "{dotted}");
        };
        is("f._redArg", "f", None);
        is("f._lam_0._boxed", "f", None);
        is("g._at_.M.f.spec_0", "g", Some("M.f"));
        is("g._at_.f._redArg.spec_10._lam_1", "g", Some("f._redArg"));
        is(
            "g._at_.h._at_.f.spec_0.spec_1",
            "g",
            Some("h._at_.f.spec_0"),
        );
        is("g._at_.h.spec_0._at_.f.spec_1", "g", Some("h"));
        assert!(copied(&parts("M.f")).is_none());
    }

    /// spec 015 FR92: which names are the compiler's, and for which function it makes them: with macro scopes, through
    /// several of them, and none that only looks like one.
    #[test]
    fn a_name_of_the_compilers_says_which_function_it_is_for() {
        for (name, f) in [
            ("f._redArg", "f"),
            ("M.f._boxed", "M.f"),
            ("f._lam_0", "f"),
            ("f._elam_12", "f"),
            ("f._closed_3", "f"),
            ("f._boxed_const_0", "f"),
            ("f._lam_0._closed_1", "f"),
            ("f._redArg._boxed", "f"),
            (
                "f._redArg._@.M.36._hygCtx._hyg.3",
                "f._@.M.36._hygCtx._hyg.3",
            ),
            (
                "f._@.M.36._hygCtx._hyg.3._boxed",
                "f._@.M.36._hygCtx._hyg.3",
            ),
            (
                "f._lam_0._@.M.36._hygCtx._hyg.3._boxed",
                "f._@.M.36._hygCtx._hyg.3",
            ),
            ("List.mapTR.loop._at_.M.f.spec_0", "M.f"),
            ("List.mapTR.loop._at_.M.f._redArg.spec_10._lam_1", "M.f"),
            ("g._at_.h._at_.f.spec_0.spec_1", "f"),
            ("g._at_.h.spec_0._at_.f.spec_1", "f"),
            (
                "g._at_.f.spec_1._@.M.12._hygCtx._hyg.2._closed_1",
                "f._@.M.12._hygCtx._hyg.2",
            ),
            (
                "g._at_.f._@.M.12._hygCtx._hyg.2.spec_1._closed_1",
                "f._@.M.12._hygCtx._hyg.2",
            ),
        ] {
            assert_eq!(of(name), Some(parts(f)), "{name}");
        }
        for (name, f) in [
            (
                "f._redArg._@.M.36._hygCtx._hyg.3",
                "f._@.M.36._hygCtx._hyg.3",
            ),
            (
                "List.mapTR.loop._at_.M.f._redArg.spec_10._lam_1",
                "List.mapTR.loop",
            ),
            ("g._at_.h._at_.f.spec_0.spec_1", "g"),
            (
                "g._@.M.1._hygCtx._hyg.2._at_.f._@.M.12._hygCtx._hyg.2.spec_1._closed_1",
                "g._@.M.1._hygCtx._hyg.2",
            ),
        ] {
            let name_parts = parts(name);
            let of = made_of(&name_parts).map(|of| of.iter().map(|&i| name_parts[i]).collect());
            assert_eq!(of, Some(parts(f)), "{name}");
        }
        for name in [
            "",
            "f",
            "_redArg",
            "_boxed",
            "f._redArg'",
            "f._lam_",
            "f._lam_x",
            "f._lam_0.helper",
            "f._closed",
            "f._unsafe_rec",
            "f._proof_1",
            "f._@.M.36._hygCtx._hyg.3",
            "_redArg._@.M.36._hygCtx._hyg.3",
            "f.match_1",
            "f.spec_0",
            "f._at_.g",
            "_at_.g.spec_0",
            "f._at_.spec_0",
        ] {
            assert_eq!(of(name), None, "{name}");
        }
    }
}
