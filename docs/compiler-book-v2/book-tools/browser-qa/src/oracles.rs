//! Extension point for chapters after 1: reviewed JSON contains inert expected
//! JSON pointers and action names, not browser scripts, URLs or executable code.
use super::*;
fn plan(id: &str) -> R<Value> {
    ensure(
        id.bytes().all(|b| b.is_ascii_digit() || b == b'.'),
        "invalid figure id",
    )?;
    let p = Path::new(WORK).join("oracles").join(format!("{id}.json"));
    let bytes=fs::read(&p).map_err(|_|format!("unregistered figure oracle {id}: add {} with independent by-hand, contrast, and reset expectations",p.display()))?;
    let v: Value = serde_json::from_slice(&bytes)?;
    ensure(
        v["figure"] == id && !v["manuscript_reference"].as_str().unwrap_or("").is_empty(),
        "invalid oracle provenance",
    )?;
    for key in ["by_hand", "contrast"] {
        ensure(
            v[key].as_array().is_some_and(|s| !s.is_empty()),
            format!("missing oracle scenario {key}"),
        )?
    }
    Ok(v)
}
fn snap(b: &Driver, id: &str) -> R<Value> {
    let mut v=b.js(r#"const f=[...document.querySelectorAll('#reader-article figure[data-figure]')].find(e=>e.dataset.figure===arguments[0]);if(!f)throw Error('missing figure');const stage=f.querySelector('[data-stage]'),svgs=[...stage.querySelectorAll('svg')],readout=f.querySelector('[data-readout]');if(!svgs.some(e=>e.checkVisibility()&&e.getBoundingClientRect().width>5)||!readout.checkVisibility()||!readout.innerText.trim())throw Error('missing figure UI');return {state:JSON.parse(f.dataset.state),svg:svgs.map(s=>s.outerHTML).join(''),readout:readout.innerText};"#,json!([id]))?;
    v["svgSha"] = json!(digest(v["svg"].as_str().unwrap().as_bytes()));
    v.as_object_mut().unwrap().remove("svg");
    Ok(v)
}
fn press(b: &mut Driver, id: &str, a: &str) -> R<()> {
    let v=b.js("const [id,k]=arguments;const f=[...document.querySelectorAll('#reader-article figure')].find(e=>e.dataset.figure===id), c=[...f.querySelectorAll('[data-act]')].find(e=>e.dataset.act===k);return c&&!c.disabled&&c.getAttribute('aria-disabled')!=='true'?c:null",json!([id,a]))?;
    ensure(!v.is_null(), format!("missing/disabled {id}::{a}"))?;
    b.click(v)?;
    b.paint()
}
pub fn exercise(q: &mut Qa, i: usize, id: &str) -> R<Value> {
    let v = plan(id)?;
    q.b.viewport(1440)?;
    q.open(i, "")?;
    let base = snap(&q.b, id)?;
    let mut outcomes = vec![];
    for case in ["by_hand", "contrast"] {
        let mut changed = false;
        let mut asserts = 0;
        let mut end = Value::Null;
        for step in v[case].as_array().unwrap() {
            let a = text(&step["act"])?;
            let repeat = step["repeat"].as_u64().unwrap_or(1);
            ensure((1..=256).contains(&repeat), "invalid repeat count")?;
            for _ in 0..repeat {
                press(&mut q.b, id, &a)?
            }
            let after = snap(&q.b, id)?;
            q.trace.push(
                json!({"figure":id,"scenario":case,"action":a,"repeat":repeat,"after":after}),
            );
            changed |= after["state"] != base["state"]
                && after["svgSha"] != base["svgSha"]
                && after["readout"] != base["readout"];
            if let Some(assertions) = step["expect"].as_object() {
                for (k, x) in assertions {
                    asserts += 1;
                    ensure(
                        after["state"].pointer(k) == Some(x),
                        format!(
                            "{id}/{case}/{a}: expected {k} = {x}, got {}",
                            after["state"]
                        ),
                    )?
                }
            }
            end = after["state"].clone();
        }
        ensure(changed&&asserts>0,format!("{id}/{case}: need a real state/drawing/readout change and independent asserted values"))?;
        outcomes.push(end);
        press(&mut q.b, id, "reset")?;
        let reset = snap(&q.b, id)?;
        ensure(
            reset["state"] == base["state"],
            format!("{id}/{case}: reset failed"),
        )?
    }
    ensure(
        outcomes[0] != outcomes[1],
        "by-hand and contrast did not distinguish states",
    )?;
    Ok(json!({"provenance":v["manuscript_reference"],"outcomes":outcomes,"resetVerified":true}))
}
pub fn capture(q: &mut Qa, i: usize, id: &str, w: u32) -> R<Value> {
    q.b.viewport(w)?;
    q.open(i, "")?;
    nav::theme(&mut q.b, "dark")?;
    let geom=q.b.js(r#"const id=arguments[0],f=[...document.querySelectorAll('figure')].find(e=>e.dataset.figure===id),s=f.querySelector('[data-stage]');s.scrollIntoView({block:'center',behavior:'instant'});const r=s.getBoundingClientRect(),img=s.querySelector('svg')?.getBoundingClientRect();return {w:r.width,h:r.height,left:r.left,right:r.right,visibleHeight:Math.min(r.bottom,innerHeight)-Math.max(0,r.top),svgWidth:img?.width};"#,json!([id]))?;
    q.b.paint()?;
    let baseline = snap(&q.b, id)?;
    q.capture(
        i,
        w,
        "dark",
        &format!("figures/{w}-dark/figure-{id}.png"),
        json!({"figure":id,"geometry":geom,"state":baseline["state"]}),
    )?;
    ensure(
        geom["left"].as_f64().unwrap() >= -1.
            && geom["right"].as_f64().unwrap() <= w as f64 + 1.
            && geom["visibleHeight"].as_f64().unwrap() > 60.,
        format!("stage outside viewport: {geom}"),
    )?;
    Ok(geom)
}
