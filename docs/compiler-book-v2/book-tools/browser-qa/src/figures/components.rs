//! Isolated component contract test (not a candidate or a manuscript). The mock
//! host supplies only the public mount ABI, CSS tokens, the descriptor title and
//! caption. Release routing, markup and output files are never used or touched.
use super::*;
pub fn check(q: &mut Qa) -> R<Vec<Value>> {
    let dir = Path::new(WORK).parent().unwrap().join("figures/01-objects");
    let caps: Value = serde_json::from_slice(&fs::read(dir.join("captions.json"))?)?;
    let mut results = vec![];
    let mut errors = vec![];
    for (id, intent) in caps.as_object().ok_or("captions map")? {
        let n = id.split_once('.').unwrap().1.parse::<u8>()?;
        let module = match n {
            1..=3 => "backbone",
            4..=6 => "allocator",
            7 | 8 => "freeze",
            _ => "ownership",
        };
        let src = fs::read_to_string(dir.join(format!("{module}.js")))?;
        let esc = |s: &str| s.replace('&', "&amp;").replace('<', "&lt;");
        let title = esc(&text(&intent["title"])?);
        let cap = esc(&text(&intent["caption"])?);
        let doc=format!("<!doctype html><meta charset='utf-8'><style>:root{{--paper:#faf8f5;--ink:#1c1b18;--panel:#f1efea;--muted:#5e605b;--rule:#dedbd4;--accent:#284b63;--rust:#8c3b2b}}*{{box-sizing:border-box}}body{{margin:8px;color:var(--ink);background:var(--paper)}}figure{{margin:5px auto;max-width:720px}}svg{{display:block;max-width:100%}}[data-stage]{{background:var(--panel);padding:5px}}</style><article id='reader-article'><figure data-figure='{id}'><header>{title}</header><div data-stage></div><div data-controls></div><figcaption>{cap}</figcaption></figure></article><script>window.CH1={{}};{src}\nconst host=document.querySelector('figure'),stage=host.querySelector('[data-stage]'),controls=host.querySelector('[data-controls]');window.CH1['{id}']({{host,stage,controls,action(id,label,cb){{const b=document.createElement('button'),span=document.createElement('span');b.dataset.act=id;span.dir='auto';span.textContent=label;b.append(span);b.onclick=cb;controls.append(b);return b}}}});</script>");
        let r = (|| -> R<Value> {
            q.prefer_motion(id != "1.7")?;
            q.b.viewport(390)?;
            nav::embed(&q.b, &doc)?;
            media(&q.b, id != "1.7")?;
            let v = snapshot(&q.b, id)?;
            assert_intent(&v, intent, id, 390)?;
            let co = contrast::check(&q.b, id)?;
            let real = if intent["format"] == "static" {
                Value::Null
            } else {
                assert_ch1(q, id, id != "1.7")?
            };
            if id == "1.7" {
                q.prefer_motion(true)?;
                q.b.viewport(390)?;
                nav::embed(&q.b, &doc)?;
                media(&q.b, true)?;
                assert_ch1(q, id, true)?;
            }
            Ok(json!({"id":id,"format":intent["format"],"contrast":co,"interaction":real}))
        })();
        match r {
            Ok(v) => results.push(v),
            Err(e) => errors.push(format!("{id}: {e}")),
        }
    }
    ensure(
        errors.is_empty(),
        format!("component fixture: {}", errors.join("; ")),
    )?;
    Ok(results)
}
