//! Imported module, relocation, context, sharing and retry models. Independent of figure JS; inspect the visible SVG and drive real native UI.
use super::*;
fn test(b: &Driver, id: &str, expr: &str) -> R<()> {
    let v=js(b,id,&format!("const q=s=>[...f.querySelectorAll('[data-stage] '+s)].filter(vis),t=q('text').map(x=>x.textContent);return ({expr})"),vec![])?;
    ensure(v == true, format!("{id}: rendered picture violates {expr}"))
}
fn flip(q: &mut Qa, id: &str, expr: &str) -> R<Value> {
    let a = scene(q, id, "before ownership or context change")?;
    key(&q.b, control(&q.b, id, "button", 0)?, " ")?;
    let b = scene(q, id, "change by keyboard")?;
    test(&q.b, id, expr)?;
    let d = change(&a, &b, "visible changed geometry")?;
    Ok(json!({"changedShapes":d}))
}
pub(super) fn run(q: &mut Qa, id: &str) -> R<Value> {
    match id{
"3.1"=>{test(&q.b,id,"t.includes('first module = A')&&t.includes('payload = D')")?;return flip(q,id,"q('[data-conflict]').length===1&&t.includes('Import stops at D')")},
"3.2"=>test(&q.b,id,"q('[data-cost]').map(e=>+e.dataset.cost).join(',')==='93,44,24,15,80'&&t.includes('Eager construction: 256 ms')")?,
"3.3"=>{test(&q.b,id,"q('[data-stage-row]').every(e=>+e.dataset.stageRow===0)&&q('[data-cost]').reduce((z,e)=>z+ +e.dataset.cost,0)===256")?;return flip(q,id,"q('[data-stage-row]').map(e=>[e.dataset.stageRow,e.dataset.cost].join(':')).join(',')==='0:80,2:44,3:15'")},
"3.4"=>{test(&q.b,id,"q('[data-word-index]').length===20&&q('[data-edge]').length===13&&q('[data-adjusted=true]').length===0")?;return flip(q,id,"q('[data-adjusted=true]').map(e=>e.dataset.wordIndex).join(',')==='3,11,18'&&t.includes('old C')")},
"3.5"=>test(&q.b,id,"q('[data-first-page]').map(e=>e.dataset.firstPage).join(',')==='0,1,4,5'&&q('[data-pages]').map(e=>e.dataset.pages).join(',')==='1,3,1,6'&&t.includes('3 records · 240 B')")?,
"3.6"=>{test(&q.b,id,"q('[data-op]').length===25&&q('[data-base]').length===5")?;return flip(q,id,"q('[data-op]').length===11&&q('[data-op=open]').length===1 && q('[data-base]').map(e=>e.dataset.base).join(',')==='1,2,3,4,5'")},
"4.1"=>{test(&q.b,id,"t.includes('?m := fun a => a.add a')")?;return flip(q,id,"t.includes('?m := a.add')&&t.includes('Match the application heads first')")},
"4.2"=>{let r=control(&q.b,id,RANGE,0)?;test(&q.b,id,"q('[data-curve=tree]')[0].dataset.count==='2097151'&&q('[data-curve=dag]')[0].dataset.count==='21'")?;let a=scene(q,id,"depth 20")?;key(&q.b,r.clone(),"\u{e011}")?;let b=scene(q,id,"depth one")?;test(&q.b,id,"q('[data-curve=tree]')[0].dataset.count==='3'&&q('[data-curve=dag]')[0].dataset.count==='2'")?;let n=change(&a,&b,"depth one vs twenty")?;key(&q.b,r,"\u{e010}")?;test(&q.b,id,"q('[data-curve=tree]')[0].dataset.count==='2199023255551'&&q('[data-curve=dag]')[0].dataset.count==='41'")?;return Ok(json!({"changedShapes":n}))},
"4.3"=>test(&q.b,id,"q('[data-subset]').map(e=>e.dataset.subset).join(',')==='1500,730,96,9'&&q('[data-subset]').every((e,i,a)=>!i||+e.getAttribute('width')<+a[i-1].getAttribute('width'))")?, _=>return unregistered(id)}
    Ok(json!({"visibleByHand":true}))
}
