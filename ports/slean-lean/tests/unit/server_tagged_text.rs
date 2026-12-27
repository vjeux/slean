//! Lean.Widget.TaggedText: a message's text, built a piece at a time.

use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::Prod;
use lean_types::init::data::format::basic::Format;
use lean_types::lean::widget::tagged_text::{TaggedText, TaggedTextApi, TaggedTextView};
use lean_types::prelude::*;
use slean_lean::server::widget::tagged_text::{append_tag, append_text, pretty_tagged};

type TT = TaggedText<Obj>;

fn s(x: &str) -> LString {
    LString::new(x)
}

fn text(x: &str) -> Format {
    Format::text(s(x))
}

/// `t` written out: `"text"`, `[part, …]`, `<tag: part>` (a tag of `prettyTagged` as `number@column`).
fn show(t: &TT) -> String {
    match t.view() {
        TaggedTextView::Text { a0 } => format!("{:?}", a0.as_str()),
        TaggedTextView::Append { a0 } => {
            let parts: Vec<String> = a0.iter().map(show).collect();
            format!("[{}]", parts.join(", "))
        }
        TaggedTextView::Tag { a0, a1 } => {
            let tag = Prod::<Nat, Nat>::from_obj(a0.clone());
            let (n, col) = (tag.fst().to_string(), tag.snd().to_string());
            format!("<{n}@{col}: {}>", show(a1))
        }
        _ => unreachable!(),
    }
}

fn pretty(f: Format, w: usize) -> String {
    show(&lean_obj::retype(pretty_tagged(
        f,
        Nat::small(0),
        &Nat::small(w),
    )))
}

/// spec 042 FR10: `prettyTagged` keeps the text of a format in the fewest parts, each tag with its
/// number and the column it starts at: texts and line breaks beside each other are one part, a
/// tag directly inside another keeps its own, a tag of nothing holds the empty text, and one part is
/// not wrapped in an `append` (each expected value is what Lean v4.36.0's `prettyTagged` gives).
#[test]
fn a_tagged_message_is_built_as_lean_builds_it() {
    let tag = |n: usize, f: Format| Format::tag(Nat::small(n), f);
    let seq = |fs: Vec<Format>| fs.into_iter().fold(Format::nil(), Format::append);
    assert_eq!(pretty(Format::nil(), 80), r#""""#);
    let words = seq(vec![text("a"), Format::line(), text("b\nc")]);
    assert_eq!(pretty(words, 80), r#""a\nb\nc""#);
    assert_eq!(pretty(tag(1, text("x")), 80), r#"<1@0: "x">"#);
    assert_eq!(
        pretty(tag(1, tag(2, text("x"))), 80),
        r#"<1@0: <2@0: "x">>"#
    );
    assert_eq!(pretty(tag(1, Format::nil()), 80), r#"<1@0: "">"#);
    let f = seq(vec![
        text("ab "),
        tag(1, seq(vec![text("x"), tag(2, text("y")), text("z")])),
        text("!"),
        tag(3, text("w")),
    ]);
    assert_eq!(
        pretty(f, 80),
        r#"["ab ", <1@3: ["x", <2@4: "y">, "z"]>, "!", <3@7: "w">]"#
    );
    // Two tags with nothing between them, and an empty text after a tag.
    let f = seq(vec![tag(1, text("a")), tag(2, text("b")), text("")]);
    assert_eq!(pretty(f, 80), r#"[<1@0: "a">, <2@1: "b">, ""]"#);
    let nested = Format::nest(
        lean_obj::Int::from_i64(2),
        seq(vec![text("a"), Format::line(), tag(5, text("b"))]),
    );
    assert_eq!(pretty(nested, 80), r#"["a\n  ", <5@2: "b">]"#);
}

/// spec 042 FR10: a message of 400,000 pieces, 100,000 of them tagged, is built within the test's
/// time and memory: its text grows in place. (Each piece copied the parts before it, and every
/// copy was kept until the end.)
#[test]
fn a_long_message_is_built_in_place() {
    let n = 100_000usize;
    let mut f = Format::nil();
    for i in 0..n {
        f = Format::append(f, text("ab "));
        f = Format::append(f, Format::tag(Nat::small(i), text("c")));
        f = Format::append(f, Format::append(text(","), text(" ")));
    }
    // (a stack no deeper for a longer message: this thread's is 2 MiB)
    let t: TT = lean_obj::retype(pretty_tagged(f, Nat::small(0), &Nat::small(120)));
    let TaggedTextView::Append { a0 } = t.view() else {
        panic!("one part")
    };
    assert_eq!(a0.len(), 2 * n + 1);
}

/// spec 042 FR10: `appendText` and `appendTag` add to a text no one else holds in place (the same
/// object, its last text not copied), as Lean's compiled code does, and to a copy of one that
/// another holds, which stays as it was.
#[test]
fn a_text_held_alone_grows_in_place() {
    let mut t = TT::text(s("x"));
    let mut at = (t.as_obj().addr(), 0);
    for i in 0..1000 {
        t = append_text(s("abc"), t);
        assert_eq!(t.as_obj().addr(), at.0, "piece {i}");
    }
    let tag = |n| Prod::new(Nat::small(n), Nat::small(0)).into_obj();
    t = append_tag(t, tag(1), TT::text(s("y")));
    at.0 = t.as_obj().addr();
    let mut moved = 0;
    for _ in 0..1000 {
        t = append_text(s("abc"), t);
        assert_eq!(t.as_obj().addr(), at.0);
        let TaggedTextView::Append { a0 } = t.view() else {
            panic!("an append")
        };
        let TaggedTextView::Text { a0: last } = a0.iter().last().expect("a part").view() else {
            panic!("a text")
        };
        moved += usize::from(std::mem::replace(&mut at.1, last.as_obj().addr()) != at.1);
        assert_eq!(a0.len(), 3);
    }
    assert!(moved < 20, "the last text was copied {moved} times");
    let before = show(&t);
    let more = append_tag(append_text(s("!"), t.clone()), tag(2), TT::text(s("z")));
    assert_eq!(show(&t), before, "a text another holds is left as it was");
    assert!(show(&more).ends_with(r#"!", <2@0: "z">]"#));
    let parts = LArray::from_vec(vec![TT::text(s("a")), TT::tag(tag(1), TT::text(s("b")))]);
    assert_eq!(
        show(&append_text(s("c"), TT::append(parts))),
        r#"["a", <1@0: "b">, "c"]"#
    );
    let none = TT::append(LArray::new());
    assert_eq!(show(&append_text(s("c"), none)), "[]");
    let one = TT::tag(tag(4), TT::text(s("b")));
    assert_eq!(
        show(&append_text(s("c"), one.clone())),
        r#"[<4@0: "b">, "c"]"#
    );
    assert_eq!(
        show(&append_tag(TT::text(s("")), tag(4), one)),
        r#"<4@0: <4@0: "b">>"#
    );
}
