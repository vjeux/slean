//! Visible mechanics: phase count, list identity, slots, run thresholds, workspace overlays and undo marks. Never load a plugin or execute native code to test diagrams.
use super::*;
fn require(b: &Driver, id: &str, expr: &str) -> R<()> {
    let v=js(b,id,&format!("const q=s=>[...f.querySelectorAll('[data-stage] '+s)].filter(vis),t=q('text').map(e=>e.textContent);return ({expr});"),vec![])?;
    ensure(v == true, format!("{id}: figure oracle failed: {expr}"))
}
pub(super) fn run(q: &mut Qa, id: &str) -> R<Value> {
    let a = scene(q, id, "opening execution diagram")?;
    let test = |expr: &str| require(&q.b, id, expr);
    let button = |q: &mut Qa| -> R<()> { key(&q.b, control(&q.b, id, "button", 0)?, " ") };
    match id{
"7.1"=>test("q('[data-pass]').length===50&&q('[data-pass]').filter(e=>e.dataset.pass.startsWith('save')).map(e=>e.dataset.pass).join(',')==='saveBase,saveMono,saveImpure'")?,
"7.2"=>{test("q('[data-cell-value]').length===3&&!q('[data-new-cell=true]').length")?;button(q)?;require(&q.b,id,"q('[data-cell-value]').map(e=>e.dataset.cellValue).join(',')==='1,2,3,10,20,30'&&q('[data-new-cell=true]').length===3")?;let b=scene(q,id,"keep input alias")?;return Ok(json!({"changedShapes":change(&a,&b,"new result spine")?}))},
"7.3"=>test("q('[data-boxing]').length===3&&t.includes('IR frame')&&t.includes('Stub closure')")?,
"7.4"=>test("q('[data-route]').length===4&&t.includes('AOT workspace')&&t.includes('External plugin')")?,
"7.5"=>test("q('[data-frame-slot]').map(e=>e.dataset.frameSlot).join(',')==='0,1,2,3,4,5,6,7,8,9,10,11'&&t.includes('block_1 → jp 0')&&t.includes('block_2 → jp 1')")?,
"7.6"=>{test("q('[data-interpreter]').length===1&&q('[data-code]').length===6&&q('[data-constant]').length===1")?;button(q)?;require(&q.b,id,"q('[data-interpreter]').length===2&&q('[data-code]').length===12&&q('[data-constant]').length===2")?;let b=scene(q,id,"new environment")?;return Ok(json!({"changedShapes":change(&a,&b,"one vs two interpreter caches")?}))},
"7.7"=>{test("q('[data-billions]').map(e=>e.dataset.billions).join(',')==='4.88,12.63'")?;let r=control(&q.b,id,RANGE,0)?;key(&q.b,r.clone(),"\u{e011}")?;require(&q.b,id,"q('[data-billions]').map(e=>e.dataset.billions).join(',')==='5.24,12.56'&&t.some(x=>x.includes('5.15–5.33'))")?;let b=scene(q,id,"1024 runs")?;key(&q.b,r,"\u{e010}")?;require(&q.b,id,"q('[data-billions]').map(e=>e.dataset.billions).join(',')==='4.89,12.94'")?;let c=scene(q,id,"16384 runs")?;return Ok(json!({"changedShapes":change(&b,&c,"native compilation overhead")?}))},
"7.8"=>test("t.filter(v=>v==='Look up f').length===1&&t.filter(v=>v==='Call f').length===2&&t.includes('slot = &f')")?,
"7.9"=>test("q('[data-base-size]')[0].dataset.baseSize==='1000'&&q('[data-overlay-object]').length===3&&t.includes('limit: 100')")?,
"7.10"=>test("t.includes('SONAME stubs')&&t.includes('Executable')&&t.includes('Shim from IR')")?,
"7.11"=>test("t.includes('Keyed BLAKE3')&&t.includes('Matches: open')&&t.includes('Missing: refuse')")?,
"7.12"=>test("q('[data-live-array=static]').length===1&&q('[data-live-array=fresh]').length===3&&q('[data-call-allocations]').map(e=>+e.dataset.callAllocations).join(',')==='0,3'&&q('[data-file-array=static]').length===1&&q('[data-file-array=fresh]').length===1&&t.filter(x=>x==='File: one #[]').length===2&&q('[data-call-allocations]').every(el=>{const p=el.parentElement,top=el.getBoundingClientRect().bottom;return [...p.querySelectorAll('line')].every(l=>l.getBoundingClientRect().top>top+3)})")?,
"7.13"=>{test("q('[data-scope-model]').map(e=>e.dataset.count).join(',')==='10,4,4'")?;key(&q.b,control(&q.b,id,RANGE,0)?,"\u{e010}")?;require(&q.b,id,"q('[data-scope-model]').map(e=>e.dataset.count).join(',')==='500500,1000,1000'")?;let b=scene(q,id,"1000 binders")?;return Ok(json!({"changedShapes":change(&a,&b,"scope set entries and undo marks")?}))},_=>return unregistered(id)}
    Ok(json!({"visibleByHand":true}))
}
