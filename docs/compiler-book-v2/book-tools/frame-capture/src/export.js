// Return inert markup only; CSS for the authored static styles ships separately in the book.
const [figures,width]=arguments, registry=window.BookFigures||window.CH1||{};
return figures.map(f=>{
 const host=document.querySelector('#reader-article figure[data-figure="'+f.id+'"]'),stage=host?.querySelector('[data-stage]');
 const fail=m=>{throw Error('figure '+f.id+': '+m)};
 if(typeof registry[f.id]!=='function'||host?.dataset.ready!=='true'||!stage)fail('factory did not complete');
 const svg=[...stage.querySelectorAll('svg')];if(!svg.length||svg.some(s=>s.closest('.ssr-wide,.ssr-narrow')||s.getBoundingClientRect().width<8||s.getBoundingClientRect().height<8||!s.querySelector('path,rect,circle,line,polygon,text,polyline,ellipse,use')))fail('no live, visible drawing');
 const interactive=f.format==='interactive', controls=host.querySelector('[data-controls]');
 const controlCount=controls?.querySelectorAll('button,input,select,textarea,[role="button"]:not(button)').length||0;
 if(!['static','interactive'].includes(f.format)||!Number.isSafeInteger(f.max_controls)||controlCount>f.max_controls)fail(`unexpected format or ${controlCount} controls (budget ${f.max_controls})`);
 let state=null;if(host.dataset.state!==undefined)state=JSON.parse(host.dataset.state);if(interactive&&(!state||typeof state!=='object'||Array.isArray(state)||Object.keys(state).length===0))fail('interactive figure missing model telemetry');
 const tree=stage.cloneNode(true),css=[];
 // Only dynamically supplied component styles, not the reader's global theme. Keep media/keyframes.
 // Each emitted stylesheet is scoped to this figure and its matching pre-rendered viewport.
 for(const style of new Set([...host.querySelectorAll('style'),...document.head.querySelectorAll('style[id]')])){
  if(!style.sheet)continue;const within=host.contains(style);if(!within&&!style.textContent.includes('[data-figure="'+f.id+'"]')&&!style.textContent.includes("[data-figure='"+f.id+"']"))continue;
  const rules=Array.from(style.sheet.cssRules);function inspect(rule){if(!['CSSStyleRule','CSSMediaRule','CSSSupportsRule','CSSKeyframesRule','CSSKeyframeRule','CSSContainerRule','CSSLayerBlockRule'].includes(rule.constructor.name))fail('unsupported stylesheet rule: '+rule.constructor.name);if(rule.cssRules)Array.from(rule.cssRules).forEach(inspect);}rules.forEach(inspect);
  const body=rules.map(r=>r.cssText).join('\n');if(/[<>\\]|\b(?:url|image-set|image|src|cross-fade|paint)\s*\(|@import|@font-face/i.test(body))fail('nonlocal/unsupported stylesheet');
  if(body)css.push(`@media (${width===390?'max-width:600px':'min-width:601px'}) { @scope ([data-figure="${f.id}"]) {\n${body}\n} }`);
 }
 tree.querySelectorAll('style').forEach(n=>n.remove());const nodes=[...tree.querySelectorAll('*')],ids=new Map();for(const n of nodes)if(n.id){if(ids.has(n.id))fail('duplicate local id');ids.set(n.id,`ssr-${f.id.replace('.','-')}-${width}-${ids.size+1}`);}
 const ref=s=>{if(!ids.has(s))fail('reference leaves figure: '+s);return ids.get(s)};
 for(const n of nodes){if(n.id)n.id=ref(n.id);for(const a of [...n.attributes]){
   if(/^on/i.test(a.name))fail('event attributes do not belong in an SSR frame');
   if(/^(tabindex|focusable|data-act|data-word|aria-pressed|aria-selected|aria-controls|aria-expanded|aria-live)$/.test(a.name)){n.removeAttribute(a.name);continue;}
   let v=a.value;if(a.name==='aria-labelledby'||a.name==='aria-describedby')v=v.trim().split(/\s+/).map(ref).join(' ');
   if(a.name==='href'||a.name==='xlink:href'){if(n.localName!=='use'||!v.startsWith('#'))fail('nonlocal/non-use href');v='#'+ref(v.slice(1));}
   v=v.replace(/url\(\s*["']?#([\w.:-]+)["']?\s*\)/gi,(_,id)=>`url(#${ref(id)})`);if(v!==a.value)n.setAttribute(a.name,v);
 }if(['button','option','radio','slider','switch','checkbox','tab'].includes(n.getAttribute('role')))n.removeAttribute('role');}
 return {id:f.id,markup:tree.innerHTML,css:css.join('\n'),interactive,state,svg:svg.length};
});
