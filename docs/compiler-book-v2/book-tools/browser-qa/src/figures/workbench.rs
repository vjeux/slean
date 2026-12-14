//! Normal compiler traces, scheduling bounds and proof-consumer distinctions, checked on visible SVGs and native input. No compiler or proof service runs here.
use super::*;
fn sees(b: &Driver, id: &str, e: &str) -> R<()> {
    let v=js(b,id,&format!("const q=s=>[...f.querySelectorAll('[data-stage] '+s)].filter(vis),t=q('text').map(n=>n.textContent),vals=(s,k)=>q(s).map(n=>n.getAttribute(k)).join(',');return ({e})"),vec![])?;
    ensure(v == true, format!("{id}: worked example differs: {e}"))
}
fn flip(q: &mut Qa, id: &str, expect: &str, restore: &str, from: &Value) -> R<Value> {
    let c = control(&q.b, id, "button", 0)?;
    key(&q.b, c.clone(), " ")?;
    sees(&q.b, id, expect)?;
    let after = scene(q, id, "alternate teaching case")?;
    let n = change(from, &after, "actual drawing changes")?;
    key(&q.b, c, " ")?;
    sees(&q.b, id, restore)?;
    Ok(json!({"changedShapes":n}))
}
pub(super) fn run(q: &mut Qa, id: &str) -> R<Value> {
    let a = scene(q, id, "first reader state")?;
    match id{
"9.1"=>sees(&q.b,id,"q('[data-trace-root]')[0].dataset.traceRoot==='f43a88700c4b3e89' && t.includes('Demo.A:importArts') && t.includes('= 0xa9b605efd541b667') && t.some(s=>s.includes('ordinary import edge'))")?,
"9.2"=>{let c=control(&q.b,id,RANGE,0)?;let mut prev=a;let mut diffs=vec![];for (i,(public,private,normal)) in [("2120eeb2","dfbf951a","Built"),("87670c08","9945e603","Built"),("87670c08","a26d21a8","Replayed"),("87670c08","cb227660","Replayed")].iter().enumerate(){if i>0{key(&q.b,c.clone(),"\u{e014}")?;}sees(&q.b,id,&format!("q('[data-public]')[0].textContent==='{public}…'&&q('[data-private]')[0].textContent==='{private}…'&&q('[data-importer=normal]')[0].textContent==='{normal}'&&q('[data-importer=all]')[0].textContent==='Built'"))?;if i>0{let b=scene(q,id,"next stock build")?;diffs.push(change(&prev,&b,"changed selected proof or affected importers")?);prev=b;}}return Ok(json!({"buildTransitions":diffs}));},
"9.3"=>sees(&q.b,id,"vals('[data-snapshot-count]','data-snapshot-count')==='60,2,1,212'&&t.includes('213 elaborations: the edit and the 212 after it.')")?,
"9.4"=>{let c=control(&q.b,id,RANGE,0)?;let mut prev=a;let mut ds=vec![];for(i,n)in[62,62,62,67,107,112,128,156,195,270].iter().enumerate(){if i>0{key(&q.b,c.clone(),"\u{e014}")?;}sees(&q.b,id,&format!("vals('[data-reuse-number]','data-reuse-number')==='{n},1,{}' && q('[data-reuse-number]').reduce((s,e)=>s+ +e.dataset.reuseNumber,0)===275",274-n))?;if i>0{let b=scene(q,id,"increase read precision")?;ds.push(change(&prev,&b,"new precision, not invented command positions")?);prev=b;}}return Ok(json!({"precisionTransitions":ds}));},
"9.5"=>sees(&q.b,id,"vals('[data-reading]','data-verdict')==='match,match,match,no value,match,not read,match,not read'&&t.includes('Second read missing: stop after 2.')")?,
"9.6"=>sees(&q.b,id,"q('[data-daemon]').length===3&&q('[data-route-input]').length===3&&q('[data-routed=yes]')[0].textContent==='Mathlib'&&t.includes('Socket key')&&t.includes('Run cold')&&q('[data-route-input]').every(g=>{const b=g.querySelector('rect').getBoundingClientRect(),l=g.querySelector('text').getBoundingClientRect();return l.left>=b.left+4&&l.right<=b.right-4&&l.top>=b.top+2&&l.bottom<=b.bottom-2})")?,
"9.7"=>return flip(q,id,"q('[data-conflict=\"1\"]').length===1&&t.includes('Decline fast answer')&&t.includes('Use normal snapshot reuse from the edit.')","!q('[data-conflict=\"1\"]').length&&t.includes('Fast answer')",&a),
"9.8"=>{let first="q('[data-job=B]')[0].dataset.start==='1'&&q('[data-job=E]')[0].dataset.end==='6'&&t.includes('Build ends at 6 s')";sees(&q.b,id,first)?;return flip(q,id,"q('[data-job=B]')[0].dataset.start==='2'&&q('[data-job=E]')[0].dataset.end==='7'&&t.includes('Build ends at 7 s')",first,&a);},
"9.9"=>sees(&q.b,id,"vals('[data-bound-seconds]','data-bound-seconds')==='639.5,672,673'&&q('[data-chain-index]').length===156&&t.includes('25,580 s of module work ÷ 40 = 639.5 s')")?,
"9.10"=>{let n="q('[data-short-worker]').length===29&&t.includes('Window: 8 × 30 = 240')&&q('[data-short-worker]').every(e=>+e.dataset.workingUntil>2.0&&+e.dataset.workingUntil<2.4)";sees(&q.b,id,n)?;return flip(q,id,"q('[data-short-worker]').length===29&&t.includes('Window: 128 × 30 = 3,840')&&q('[data-short-worker]').every(e=>+e.dataset.workingUntil===15)",n,&a);},
"9.11"=>sees(&q.b,id,"q('[data-choice]').length===4&&q('[data-checked=yes]').length===2&&q('[data-saved-state]').length===2&&q('[data-child-choice]').length===2&&t.includes('A closed result alone is not a kernel receipt.')")?,
"9.12"=>sees(&q.b,id,"q('[data-phase]').length===24 && vals('[data-phase=statement][data-schedule=whole]','data-start')==='0,5,10,15,10,10' && vals('[data-phase=statement][data-schedule=statements]','data-start')==='0,1,2,3,2,2'&&vals('[data-phase=proof][data-module=D]','data-end')==='20,8'")?,_=>return unregistered(id)}
    Ok(json!({"visibleExample":true}))
}
