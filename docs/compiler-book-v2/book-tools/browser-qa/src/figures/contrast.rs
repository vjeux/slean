//! SVG label contrast audit at a representative interior point. This is a gate for
//! solid fills (the book's palette), not a WCAG conformance claim for arbitrary art.
use super::*;
pub(super) fn check(b: &Driver, id: &str) -> R<Value> {
    let v = js(
        b,
        id,
        r#"const c=document.createElement('canvas').getContext('2d');function rgb(s){if(!s||s==='none'||s.startsWith('url('))return null;c.clearRect(0,0,1,1);c.fillStyle=s;c.fillRect(0,0,1,1);return [...c.getImageData(0,0,1,1).data]}function over(top,bottom){const a=top[3]/255;return top.slice(0,3).map((v,i)=>v*a+bottom[i]*(1-a)).concat(255)}function lumin(v){let [r,g,b]=v.map(x=>(x/=255)<=.04045?x/12.92:((x+.055)/1.055)**2.4);return .2126*r+.7152*g+.0722*b}let tested=0,skipped=0,min=Infinity,fail=[];for(const svg of [...f.querySelectorAll('svg')].filter(s=>vis(s)&&!s.closest('button'))){const surfaces=[...svg.querySelectorAll('rect,circle,path,polygon,ellipse')].filter(e=>!e.closest('defs,marker,clipPath,mask')&&e.checkVisibility({visibilityProperty:true,opacityProperty:true}));for(const t of [...svg.querySelectorAll('text')].filter(vis)){let r=t.getBoundingClientRect(),pt=new DOMPoint(r.x+r.width*.5,r.y+r.height*.5);let col=null;const css=getComputedStyle(t);const fg=rgb(css.fill);if(!fg){skipped++;continue}let chain=[];for(let p=t.parentElement;p;p=p.parentElement)chain.push(p);let bg=[255,255,255,255];for(const p of chain.reverse()){const z=rgb(getComputedStyle(p).backgroundColor);if(z)bg=over(z,bg)}let unknown=false;for(const s of surfaces){if(!(s.compareDocumentPosition(t)&4))continue;let m=s.getScreenCTM();if(!m)continue;try{if(!s.isPointInFill(pt.matrixTransform(m.inverse())))continue}catch{continue}let sc=getComputedStyle(s);if(sc.fill==='none')continue;const color=rgb(sc.fill);if(!color){unknown=true;continue}color[3]*=parseFloat(sc.fillOpacity)*parseFloat(sc.opacity);bg=over(color,bg);if(color[3]===255)unknown=false}if(unknown){skipped++;continue}fg[3]*=parseFloat(css.fillOpacity)*parseFloat(css.opacity);const l1=lumin(over(fg,bg)),l2=lumin(bg),ratio=(Math.max(l1,l2)+.05)/(Math.min(l1,l2)+.05);const large=parseFloat(css.fontSize)>=24||(+css.fontWeight>=700&&parseFloat(css.fontSize)>=18.66);tested++;if(ratio<min){min=ratio;col=t.textContent}if(ratio<(large?3:4.5)-.015)fail.push({label:t.textContent,ratio,fill:css.fill,background:bg.slice(0,3).map(Math.round)})}}return {tested,skipped,minimum:min,fail:fail.slice(0,12)};"#,
        vec![],
    )?;
    ensure(
        v["tested"].as_u64().unwrap_or(0) > 0,
        "no measurable visible SVG labels",
    )?;
    ensure(
        v["fail"].as_array().unwrap().is_empty(),
        format!("{id}: low contrast diagram labels: {}", v["fail"]),
    )?;
    Ok(v)
}
