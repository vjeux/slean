//! Independent checks for drawings of ordinary compiler-generated values, cache layouts and normal proof reuse. No untrusted files, plugins or code are executed.
use super::*;
fn require(b: &Driver, id: &str, expr: &str) -> R<()> {
    let actual=js(b,id,&format!("const q=s=>[...f.querySelectorAll('[data-stage] '+s)].filter(vis), t=q('text').map(e=>e.textContent), attr=(s,k)=>q(s).map(e=>e.getAttribute(k)).join(',');return ({expr});"),vec![])?;
    ensure(
        actual == true,
        format!("{id}: diagram differs from the worked example: {expr}"),
    )
}
fn toggle(q: &mut Qa, id: &str) -> R<()> {
    key(&q.b, control(&q.b, id, "button", 0)?, " ")
}
pub(super) fn run(q: &mut Qa, id: &str) -> R<Value> {
    let a = scene(q, id, "initial storage diagram")?;
    match id {
    "8.1"=>require(&q.b,id,"attr('[data-region-block]','data-start')==='0,88,96,136,168,208'&&attr('[data-region-block]','data-bytes')==='88,8,40,32,40,32'&&attr('[data-object-edge]','data-object-edge')==='1:5,5:3,5:4,3:2'&&t.some(x=>x.includes('11,442,535,297,760,353,691'))&&t.some(x=>x.includes('17,073,733,886,952,259,026'))")?,
    "8.2"=>{require(&q.b,id,"q('[data-source-word]').length===4&&!q('[data-translated]').length&&t.includes('No field adjustment')")?;toggle(q,id)?;require(&q.b,id,"q('[data-translated=result]').length===1&&q('[data-translated=field]').length===3&&t.includes('Root result: 0x7F3A200000D0')")?;let b=scene(q,id,"other placement of the same valid Name")?;toggle(q,id)?;require(&q.b,id,"!q('[data-translated]').length")?;return Ok(json!({"changedShapes":change(&a,&b,"three fields and a separate returned root")?}));},
    "8.3"=>require(&q.b,id,"new Set(q('[data-read-lane]').map(e=>e.dataset.readLane)).size===4&&t.includes('64-bit hash')&&t.includes('Walk or record')&&t.includes('Re-compact')")?,
    "8.4"=>{let range=control(&q.b,id,RANGE,0)?;require(&q.b,id,"q('[data-bit-index]').length===19&&!q('[data-bit-value=\"1\"]').length")?;let mut diffs=vec![];let mut prev=a;for (i,bits,targets) in [(1,"1",""),(2,"1,6","1"),(3,"1,6,10",""),(4,"1,6,10,15","6,10"),(5,"1,6,10,15","15")]{key(&q.b,range.clone(),"\u{e014}")?;require(&q.b,id,&format!("attr('[data-bit-value=\"1\"]','data-bit-index')==='{bits}'&&attr('[data-checked-start]','data-checked-start')==='{targets}'"))?;if i==4{require(&q.b,id,"(()=>{const s=q('[data-checked-start]').map(e=>e.getBoundingClientRect());return s.length===2&&Math.abs(s[0].x-s[1].x)<1&&Math.abs(s[0].y-s[1].y)>s[0].height})()")?;}let b=scene(q,id,&format!("valid walk step {i}"))?;diffs.push(change(&prev,&b,"start-bit/target change")?);prev=b;}key(&q.b,range,"\u{e011}")?;require(&q.b,id,"!q('[data-bit-value=\"1\"]').length")?;return Ok(json!({"distinctSteps":diffs}));},
    "8.5"=>require(&q.b,id,"attr('[data-lookup-step]','data-lookup-step')==='1,2,3'&&t.includes('Known in this process')&&t.includes('Recent log entries')&&t.includes('Sorted index')&&t.includes('Log: 96 B/entry')&&t.includes('Index: 104 B/entry')")?,
    "8.6"=>require(&q.b,id,"attr('[data-store-row]','data-store-row')==='0,1,2,3'&&q('[data-store-refs]').map(e=>e.textContent).join('|')==='—|imm 1, #0|—|#1, #2'&&t.includes('Body bytes: 4 + 2 + 4 + 2 = 12')")?,
    "8.7"=>require(&q.b,id,"attr('[data-base-objects]','data-base-objects')==='38750305'&&attr('[data-delta-objects]','data-delta-objects')==='124487861'&&t.includes('163,238,166 objects')&&t.includes('37 blocks')&&t.includes('119 blocks')")?,
    "8.8"=>require(&q.b,id,"attr('[data-container-header]','data-container-header')==='4096,196'&&attr('[data-container=Aligned]','data-section-start')==='4096,8192,12288,16384'&&attr('[data-container=Packed]','data-section-start')==='196,1220,2244,3268'&&t.includes('17,408 B total')&&t.includes('4,292 B total')")?,
    "8.9"=>{require(&q.b,id,"q('[data-cache-reader]').length===1&&q('[data-cache-fill]').length===3&&t.includes('7.92 s · 6.5 GB peak')")?;toggle(q,id)?;require(&q.b,id,"q('[data-cache-reader]').length===1&&!q('[data-cache-fill]').length&&q('[data-shared-page]').length>1&&t.includes('0.70 s · 1.4 GB peak')")?;let b=scene(q,id,"same one-process workload with cached pages")?;toggle(q,id)?;require(&q.b,id,"q('[data-cache-fill]').length===3")?;return Ok(json!({"changedShapes":change(&a,&b,"cold vs warm work")?}));},
    "8.10"=>require(&q.b,id,"q('[data-fetch-check]').length===2&&t.includes('File size and BLAKE3-256 match')&&t.includes('Hydrate parts')&&t.includes('Keep store')&&t.includes('.store.slean')")?,
    "8.11"=>{require(&q.b,id,"q('[data-cache-gate]').length===7&&q('[data-on-path=\"1\"]').length===7&&q('[data-real-check]').length===1&&!q('[data-proof-fallback]').length")?;toggle(q,id)?;require(&q.b,id,"attr('[data-on-path=\"1\"]','data-cache-gate')==='1,2,3,4'&&q('[data-proof-fallback]').length===1&&q('[data-real-check]').length===1")?;let b=scene(q,id,"scratch check rejects; normal elaboration")?;toggle(q,id)?;require(&q.b,id,"!q('[data-proof-fallback]').length")?;return Ok(json!({"changedShapes":change(&a,&b,"recheck path converges on declaration check")?}));},
    _=>return unregistered(id)
    }
    Ok(json!({"visibleExample":true}))
}
