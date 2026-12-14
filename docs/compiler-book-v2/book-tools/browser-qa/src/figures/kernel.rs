//! The figures are tested via the shapes and labels Chromium actually rendered, not the JS factory's state object.
use super::*;
const VISIBLE:&str="const q=s=>[...f.querySelectorAll('[data-stage] '+s)].filter(vis);const labels=q('svg text').map(e=>e.textContent);";
fn probe(b: &Driver, id: &str, expr: &str) -> R<Value> {
    js(b, id, &format!("{VISIBLE}return ({expr});"), vec![])
}
fn test(b: &Driver, id: &str, expr: &str) -> R<()> {
    ensure(
        probe(b, id, expr)? == true,
        format!("{id}: visible kernel model violates {expr}"),
    )
}
pub(super) fn run(q: &mut Qa, id: &str) -> R<Value> {
    let a = scene(q, id, "kernel diagram at rest")?;
    let check = |v: &str| test(&q.b, id, v);
    let mut changes = vec![];
    match id{
"6.1"=>check("labels.filter(x=>x==='nat_lit 2').length===2 && labels.includes('Nat.add') && labels.some(x=>x.includes('nine unfoldings')) && q('[data-reduction-step]').length===5 && q('[data-reduction-step]').every(g=>g.querySelector('line').getBoundingClientRect().left-g.querySelector('text').getBoundingClientRect().right>=5)")?,
"6.2"=>check("q('[data-rebuilt=yes]').length===3 && labels.filter(x=>x==='a').length===1 && labels.filter(x=>x==='#0').length===2")?,
"6.3"=>check("labels.includes('Quick identity and shape') && labels.includes('Weak-head reduction') && labels.includes('Proof irrelevance') && labels.includes('Unit-like types') && q('circle').length===24")?,
"6.4"=>{check("q('[data-route]').filter(e=>e.dataset.first==='Exact kernel').length===2")?;key(&q.b,control(&q.b,id,"button",0)?," ")?;let b=scene(q,id,"nbe routing")?;test(&q.b,id,"q('[data-route]').every(e=>e.dataset.first==='Evaluator') && labels.some(x=>x.includes('Saturated range')) && labels.some(x=>x.includes('exact replay'))")?;changes.push(change(&a,&b,"two entry routes change")?);},
"6.5"=>check("q('[data-bytes]').slice(0,4).reduce((v,e)=>v+ +e.dataset.bytes,0)===32&&q('[data-bytes]').slice(4).reduce((v,e)=>v+ +e.dataset.bytes,0)===24")?,
"6.6"=>check("labels.includes('hash → shard 42')&&labels.includes('Nat.succ #0 · id 4096')&&labels.includes('[5120, 6144)')")?,
"6.7"=>{let r=control(&q.b,id,RANGE,0)?;check("q('[data-on=\"1\"]').map(e=>e.dataset.maskBit).join(',')==='5,2,0'")?;key(&q.b,r.clone(),"\u{e014}")?;let b=scene(q,id,"one binder")?;test(&q.b,id,"q('[data-on=\"1\"]').map(e=>e.dataset.maskBit).join(',')==='4,1' && labels.some(t=>t.includes('mask 18'))")?;changes.push(change(&a,&b,"one shift")?);key(&q.b,r,"\u{e010}")?;test(&q.b,id,"q('[data-on=\"1\"]').length===0 && labels.some(t=>t.includes('loose range 0'))")?;},
"6.8"=>{check("q('[data-full-frame]').length===1&&q('[data-trim-frame]').length===1")?;key(&q.b,control(&q.b,id,RANGE,0)?,"\u{e010}")?;let b=scene(q,id,"four different environments")?;test(&q.b,id,"q('[data-full-frame]').length===4&&q('[data-trim-frame]').length===1")?;changes.push(change(&a,&b,"frame sharing")?);},
"6.9"=>check("labels.filter(t=>t==='evaluate').length===2&&labels.filter(t=>t==='dontcare').length===2&&labels.includes('toStr')")?,
"6.10"=>check("labels.includes('whnf h')&&labels.includes('And.rec f ⟨h.1,h.2⟩')&&labels.includes('f h.1 h.2')")?,
"6.11"=>{check("q('[data-phase=running]').map(e=>e.dataset.job).join(',')==='0,8,16,24'")?;key(&q.b,control(&q.b,id,RANGE,0)?,"\u{e010}")?;let b=scene(q,id,"all four workers finish")?;test(&q.b,id,"q('[data-phase=done]').length===32&&q('[data-phase=running]').length===0&&q('[data-phase=done]').some(e=>+e.dataset.job<8&&+e.dataset.worker>0)")?;changes.push(change(&a,&b,"steal and finish")?);},
"6.12"=>check("labels.some(t=>t.includes('4 ≤ 5'))&&labels.some(t=>t.includes('10 > 5'))")?,
"6.13"=>{check("q('[data-probe]').filter(e=>+e.dataset.probe>0).map(e=>e.dataset.slot).join(',')==='3,4'")?;let el=control(&q.b,id,"select",0)?;key(&q.b,el,"\u{e010}")?;let b=scene(q,id,"absent key")?;test(&q.b,id,"q('[data-probe]').filter(e=>+e.dataset.probe>0).map(e=>e.dataset.slot).join(',')==='2,3,4,5'&&labels.some(t=>t.includes('first empty'))")?;changes.push(change(&a,&b,"probe path")?);},
"6.14"=>check("[1,2,4,8].every(n=>q('[data-digit-span]').filter(e=>+e.dataset.digitSpan===n).length===8/n)&&labels.includes('12345678')")?,
"6.15"=>check("labels.includes('Two fixers')&&labels.includes('Builders · up to 8')&&labels.filter(t=>t==='k+2').length===5")?,
"6.16"=>{check("Math.max(...q('[data-finish]').map(e=>+e.dataset.finish))===12")?;key(&q.b,control(&q.b,id,"button",0)?," ")?;let b=scene(q,id,"parallel checks")?;test(&q.b,id,"q('[data-finish]').map(e=>e.dataset.finish).join(',')==='4,2,5,4,6,6'&&q('[data-validation]').length===6")?;changes.push(change(&a,&b,"timing lanes")?);},
"6.17"=>check("labels.includes('List.map')&&labels.includes('C')&&labels.filter(t=>t==='none').length===3")?,
"6.18"=>check("labels.includes('Diagnostics / cancellation') && labels.includes('Confirm with exact') && labels.includes('Decline / unsupported') && q('[data-decision-cell]').length===10 && q('[data-decision-cell]').every(g=>{const r=g.querySelector('rect').getBoundingClientRect(),t=g.querySelector('text').getBoundingClientRect();return Math.min(t.left-r.left,r.right-t.right)>=4 && Math.min(t.top-r.top,r.bottom-t.bottom)>=2})")?,
"6.19"=>check("q('[data-import-unit=stock]').length===47&&q('[data-import-unit=bulk]').length===1&&q('[data-worker-slot]').length===40")?,
"6.20"=>check("q('[data-visible]').length===25&&Array.from({length:5},(_,i)=>q('[data-visible]').filter(e=>+e.dataset.row===i).reduce((v,e)=>v+(+e.dataset.visible<<+e.dataset.column),0)).join(',')==='0,1,3,1,11'")?,
"6.21"=>check("q('[data-stock]').map(e=>+e.dataset.stock).join(',')==='58,88.8,98.7,70.5,2010'&&q('[data-bulk]').map(e=>+e.dataset.bulk).join(',')==='2.1,3.1,3.6,3.7,17.6'&&q('[data-stock]').every((e,i)=>+e.getAttribute('cx')>+q('[data-bulk]')[i].getAttribute('cx'))")?,_=>return unregistered(id)};
    Ok(json!({"visibleByHand":true,"geometryChanges":changes}))
}
