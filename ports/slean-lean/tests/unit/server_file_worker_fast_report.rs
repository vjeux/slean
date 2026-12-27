//! The file worker's fast report (spec 031 FR99) in a process of sessions (spec 044 FR3).

use lean_obj::session::{Ended, Session};
use slean_lean::server::server::file_worker::fast_report::{begin, on, turn_off};
use std::sync::Arc;

fn within(s: &Arc<Session>, f: impl FnOnce()) {
    match s.run(f) {
        Ok(()) => {}
        Err(Ended::Panic(m)) => panic!("{m}"),
        Err(Ended::Exit(c)) => panic!("exit {c}"),
        Err(Ended::Stopped(how)) => panic!("exit {}", how.code()),
        Err(Ended::Left) => unreachable!("nothing runs it elsewhere"),
    }
}

/// spec 031 FR99, spec 044 FR3: each file worker's fast path is its own: a worker's first change
/// turns recording on for it alone, and one worker's fast path turned off leaves the other's on
/// (in one process, one file's kept version decided another file's fast reports).
#[test]
fn each_file_worker_has_its_own_fast_path() {
    let (a, b) = (Session::new(), Session::new());
    within(&a, || {
        assert!(!on());
        begin();
        assert!(on());
    });
    within(&b, || {
        assert!(!on(), "another worker's change turned it on")
    });
    within(&a, || turn_off("a test".into()));
    within(&b, || {
        begin();
        assert!(on(), "another worker's fast path turned off this one's");
    });
    within(&a, || assert!(!on()));
}

/// spec 043 FR12: which answers can be made of a command that an edit interrupted, though the client took the version for processed: those about
/// a place in the commands that still ran, or about the whole file, once an edit has come, whether they were asked for before the version was said
/// to be processed or after it. By hand: the text's third line, whose command still runs, starts at byte 20.
#[test]
fn an_answer_can_be_of_an_interrupted_command() {
    use lean_obj::LString;
    use lean_types::init::prelude::ExceptView;
    use slean_base::sync::Arc;
    use slean_lean::server::server::file_worker::early::{Question, Version};
    let text = "def a := 1\n-- \u{1F600}!\n#eval a\n";
    let (from, end) = (text.find("#eval").unwrap(), text.len());
    assert_eq!((from, end), (20, 28));
    let text = slean_lean::data::data::position::string_to_file_map(LString::new(text));
    let json = |of: String| {
        let parsed = slean_lean::data::data::json_parse::parse(LString::new(&of));
        let ExceptView::Ok { a0 } = parsed.view() else {
            panic!("{of}")
        };
        a0.clone()
    };
    let at = |line: &str, character: &str| format!(r#"{{"line":{line},"character":{character}}}"#);
    let position = |place: String| json(format!(r#"{{"position":{place}}}"#));
    let call = |method: &str, params: String| {
        json(format!(
            r#"{{"method":"Lean.Widget.{method}","params":{params}}}"#
        ))
    };
    let none = || json("{}".into());
    let past_words = "36893488147419103232"; // 2^65
    // (whether the answer can be made of the last command)
    let questions = [
        ("textDocument/hover", position(at("2", "0")), true),
        ("textDocument/hover", position(at("1", "5")), false),
        // (the comment's line has 6 columns, two of them the one sign's: the 7th is where the next line starts)
        ("textDocument/hover", position(at("1", "6")), false),
        ("textDocument/hover", position(at("1", "7")), true),
        ("textDocument/hover", position(at("0", past_words)), true),
        (
            "textDocument/definition",
            position(at(past_words, "0")),
            true,
        ),
        ("textDocument/completion", position(at("0", "3")), false),
        ("$/lean/plainGoal", none(), true),
        (
            "textDocument/documentHighlight",
            position(at("0", "4")),
            true,
        ),
        ("textDocument/documentSymbol", none(), true),
        ("textDocument/waitForDiagnostics", none(), false),
        ("textDocument/inlayHint", none(), false),
        ("anything/else", none(), true),
        ("$/lean/rpc/call", none(), true),
        (
            "$/lean/rpc/call",
            call("getInteractiveDiagnostics", "{}".into()),
            false,
        ),
        ("$/lean/rpc/call", call("getWidgets", at("2", "3")), true),
        ("$/lean/rpc/call", call("getWidgets", at("0", "3")), false),
    ];
    let ask = |v: &Arc<Version>| -> Vec<Question> {
        let all = questions.iter();
        all.map(|(method, params, _)| Question::new(v.clone(), &text, method, params))
            .collect()
    };
    let expect = |asked: &[Question], cut: bool| {
        for (q, (method, params, last)) in asked.iter().zip(&questions) {
            assert_eq!(q.is_cut_off(), cut && *last, "{method} {params:?}");
        }
    };
    // The client sees which commands still run: an edit makes no answer another one.
    let v = Arc::<Version>::default();
    let asked = ask(&v);
    v.is_edited();
    expect(&asked, false);
    // It takes the version for processed, and an edit comes before it is.
    let v = Arc::<Version>::default();
    let before = ask(&v);
    v.is_said_to_be_done(from);
    let after = ask(&v);
    assert!(v.may_still_run());
    expect(&before, false);
    expect(&after, false);
    v.is_edited();
    expect(&before, true);
    expect(&after, true);
    // (the interrupted run's end makes no command whole)
    v.is_done();
    expect(&after, true);
    // Only the text's end is left of its commands: who asks about the last place asks about the command before.
    let v = Arc::<Version>::default();
    v.is_said_to_be_done(end);
    let asked = |of: (&str, String)| {
        let position = position(of.1);
        Question::new(v.clone(), &text, of.0, &position)
    };
    let typed = asked(("textDocument/completion", at("3", "0")));
    let marks = asked(("textDocument/documentHighlight", at("3", "0")));
    v.is_edited();
    assert!(!typed.is_cut_off() && marks.is_cut_off());
    // The edit comes once it's processed.
    let v = Arc::<Version>::default();
    v.is_said_to_be_done(from);
    let asked = ask(&v);
    v.is_done();
    assert!(!v.may_still_run());
    v.is_edited();
    expect(&asked, false);
}
