//! Intro and search put data transformations, tie order, and measured bounds into drawn geometry. Inspect actual SVG stages after ordinary input.
use super::*;
pub(super) fn run(q: &mut Qa, id: &str) -> R<Value> {
    let inspect = |b: &Driver, expr: &str| {
        js(b,id,&format!("const q=s=>[...f.querySelectorAll('[data-stage] '+s)].filter(vis),t=q('text').map(e=>e.textContent);return ({expr});"),vec![])
    };
    let opening = scene(q, id, "first frame")?;
    match id {
        "0.1" => {
            ensure(inspect(&q.b,"q('[data-scene]')[0].dataset.scene==='2' && t.includes('two')&&t.includes('+')")?==true,"initial parser scene")?;
            let ctl = control(&q.b, id, "select", 0)?;
            key(&q.b, ctl.clone(), "\u{e011}")?;
            let first = scene(q, id, "object word")?;
            ensure(
                inspect(
                    &q.b,
                    "q('[data-scene]')[0].dataset.scene==='1'&&t.includes('Natural number 1')",
                )? == true,
                "stage 1 word",
            )?;
            let mut deltas = vec![change(&opening, &first, "new representation")?];
            let mut prev = first;
            for expected in 2..=9 {
                key(&q.b, ctl.clone(), "\u{e015}")?;
                let cur = scene(q, id, "next pipeline subject")?;
                ensure(
                    inspect(&q.b, "+q('[data-scene]')[0].dataset.scene")? == expected,
                    "subject did not advance",
                )?;
                deltas.push(change(&prev, &cur, "new subject geometry")?);
                prev = cur;
            }
            Ok(json!({"distinctStageChanges":deltas}))
        }
        "0.2" => {
            ensure(inspect(&q.b,"q('[data-share]').map(e=>e.dataset.share).join(',')==='42,19.5,11.5,8.5,6.6,11.9'&&t.some(v=>v.includes('85 CPU-hours'))")?==true,"all five profile shares and residual")?;
            Ok(json!({"denominator":"85 CPU-hours"}))
        }
        "5.1" => {
            ensure(
                inspect(&q.b, "t.includes('#synth → shapeNatB')")? == true,
                "declared A then B",
            )?;
            let ctl = control(&q.b, id, "button", 0)?;
            key(&q.b, ctl, " ")?;
            let flipped = scene(q, id, "reversed declaration order")?;
            ensure(inspect(&q.b,"t.includes('#synth → shapeNatA') && q('[data-insertion]').map(e=>e.dataset.insertion).join(',')==='shapeNatLow,shapeNatB,shapeNatA'")?==true,"wrong choice after reordering")?;
            Ok(
                json!({"changedShapes":change(&opening,&flipped,"highlighted declaration changes position")?}),
            )
        }
        "5.2" => {
            ensure(
                inspect(
                    &q.b,
                    "q('[data-first=yes]').map(e=>e.textContent).join(',')==='B,A'",
                )? == true,
                "wrong two tie directions",
            )?;
            Ok(json!({"sameLeaf":true}))
        }
        "5.3" => {
            let ctl = control(&q.b, id, RANGE, 0)?;
            key(&q.b, ctl.clone(), "\u{e011}")?;
            let mut before = scene(q, id, "2000")?;
            let mut deltas = vec![];
            for (i, vals) in ["643,1792,838", "1440,6727,1777", "2405,16575,2884"]
                .into_iter()
                .enumerate()
            {
                if i > 0 {
                    key(&q.b, ctl.clone(), "\u{e014}")?;
                    let next = scene(q, id, "larger budget")?;
                    deltas.push(change(&before, &next, "measured cutoff")?);
                    before = next
                }
                ensure(
                    inspect(&q.b, "q('[data-goals]').map(e=>e.dataset.goals).join(',')")? == vals,
                    "wrong goals at this budget",
                )?
            }
            Ok(json!({"changedShapes":deltas}))
        }
        _ => unregistered(id),
    }
}
