//! Focused positive/negative Chromium controls, independent of the release or its UI.
use super::*;
pub fn run(q: &mut Qa) -> R<Vec<Value>> {
    let mut checks = vec![];
    let markup=r#"<!doctype html><body><article id='reader-article'><figure data-figure='9.81'><figcaption><b>Two versions</b><p>Retaining the original makes a copy necessary.</p></figcaption><svg viewBox='0 0 320 160' width='320' height='160'><rect id='box' x='5' y='10' width='45' height='40' fill='blue'></rect><text x='20' y='90' id='count'>1</text></svg><button data-act='alias' onclick=\"let n=document.getElementById('count');n.textContent=1+ +n.textContent\">Retain</button></figure></article>"#.replace("\\\"","\"");
    let intent = json!({"title":"Two versions","caption":"Retaining the original makes a copy necessary.","format":"interactive","max_controls":1});
    let id = "9.81";
    for w in [390, 1440] {
        q.b.viewport(w)?;
        nav::embed(&q.b, &markup)?;
        let a = snapshot(&q.b, id)?;
        assert_intent(&a, &intent, id, w)?;
        let e = control(&q.b, id, "button", 0)?;
        key(&q.b, e, " ")?;
        let b = snapshot(&q.b, id)?;
        ensure(
            a["labels"] != b["labels"],
            "keyboard control fixture failed to advance the visible label",
        )?;
        ensure(
            change(&a, &b, "counter-only negative fixture").is_err(),
            "accepted number-only change",
        )?;
        let moving = markup.replace(
            "1+ +n.textContent",
            "1+ +n.textContent;document.getElementById('box').setAttribute('x','155')",
        );
        nav::embed(&q.b, &moving)?;
        let a = snapshot(&q.b, id)?;
        let el = control(&q.b, id, "button", 0)?;
        q.b.click(el)?;
        q.b.paint()?;
        let b = snapshot(&q.b, id)?;
        change(&a, &b, "actual position change")?;
        let mut static_intent = intent.clone();
        static_intent["format"] = json!("static");
        static_intent["max_controls"] = json!(0);
        ensure(
            assert_intent(&b, &static_intent, id, w).is_err(),
            "accepted a toolbar on a static plate",
        )?;
        let static_html =
            markup.split("<button").next().unwrap().to_owned() + "</figure></article>";
        nav::embed(&q.b, &static_html)?;
        assert_intent(&snapshot(&q.b, id)?, &static_intent, id, w)?;
        for old in [
            "<div data-readout>Result: 7</div>",
            "<details><summary>Test probe</summary>Readouts: ...</details>",
        ] {
            let bad = static_html.replace("</figure>", &format!("{old}</figure>"));
            nav::embed(&q.b, &bad)?;
            ensure(
                assert_intent(&snapshot(&q.b, id)?, &static_intent, id, w).is_err(),
                "exposed old readout/specification",
            )?
        }
        checks.push(json!({"viewport":w,"counterOnlyRejected":true,"realGeometryAccepted":true,"keyboardVerified":true,"staticWithoutControlsAccepted":true,"staticToolbarRejected":true,"oldPanelsRejected":true}));
    }
    Ok(checks)
}
