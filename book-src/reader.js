// Each physical folio also carries detachable leaves. Navigation never needs
// a network fetch, even when the containing frame has a different base URL.
const main = document.getElementById('reader');
const leaf = main.querySelector('article');
const pages = new Map([leaf,...document.querySelector('#leaves').content.querySelectorAll('article')].map(a=>[a.dataset.chapter,a]));
const anchors = new Map();
for (const [slug,a] of pages) for (const el of a.querySelectorAll('[id]')) anchors.set(el.id,slug);
let current=leaf.dataset.chapter;
let visibleHeadings=[], sectionUpdate=0;
function markSection(){
  sectionUpdate=0;
  const edge=document.querySelector('.mast').getBoundingClientRect().bottom+36;
  let lo=0,hi=visibleHeadings.length;
  while(lo<hi){const mid=(lo+hi)>>>1;if(visibleHeadings[mid].getBoundingClientRect().top<=edge)lo=mid+1;else hi=mid;}
  const id=lo?visibleHeadings[lo-1].id:null;
  for(const nav of [document.querySelector('#section-nav'),main.querySelector('.inline-contents nav')]){
    for(const l of nav.querySelectorAll('a')){if(id&&l.getAttribute('href').endsWith('#'+id))l.setAttribute('aria-current','location');else l.removeAttribute('aria-current');}
  }
}
function queueSection(){if(!sectionUpdate)sectionUpdate=requestAnimationFrame(markSection);}
window.addEventListener('scroll',queueSection,{passive:true});
window.addEventListener('resize',queueSection);
const stageNotes={
  syntax:['Parsing',2,'The parser reads <code>n + 1</code> and produces a syntax tree. This tree records the operator and its two operands.'],
  elaboration:['Elaboration',4,'The elaborator resolves <code>n</code> and determines the operand types. It supplies the missing arguments for addition and produces a core term.'],
  search:['Proof search',5,'Type class resolution selects an addition instance for the operand types. In a theorem, a tactic can also use search to construct a proof term.'],
  environment:['Module imports',3,'An imported module supplies the declaration of <code>Nat.add</code>. It can also supply an instance or register syntax for later commands.'],
  kernel:['Kernel checking',6,'The kernel checks the proof term against <code>bump 0 = 1</code>. It reduces <code>bump 0</code> to <code>1</code> during the comparison.'],
  execution:['Compilation and execution',7,'The compiler removes ordinary proofs from executable code. It lowers the body of <code>bump</code> to operations that an interpreter or a native backend can execute.'],
  storage:['Module storage',8,'The module file stores declarations for later imports. A pointer-free store uses object identifiers. A local region can provide direct access to decoded objects.'],
  objects:['Object memory',1,'Syntax trees, terms, and environments can share heap objects. The runtime can update an exclusive object in place when its layout permits the update.'],
  workbench:['Builds and interactive tools',9,'Lake schedules jobs by dependency. An editor retains command snapshots. Independent proof candidates can share an imported environment and keep separate declarations.']
};
const fileFor = slug=>slug==='introduction'?'index.html':`${slug}.html`;
const fromFile = name=>name==='index.html'?'introduction':name.endsWith('.html')?name.slice(0,-5):null;
const inSrcdoc = location.protocol==='about:' || location.protocol==='blob:' || location.protocol==='data:';
function decode(s){try{return decodeURIComponent(s)}catch{return s}}
function closeMenu(){document.querySelector('#contents').classList.remove('open');document.querySelector('#menu-button').setAttribute('aria-expanded','false');}
function show(slug, anchor, focus, scroll=true){
  const a=pages.get(slug); if(!a)return;
  prepare(a);
  closeMenu();
  if(current!==slug){main.replaceChildren(a);current=slug;document.querySelector('.margin').scrollTop=0;}
  visibleHeadings=Array.from(a.querySelectorAll('h2[id],h3[id]'));
  for(const link of document.querySelectorAll('#contents [data-chapter]')){
    if(link.dataset.chapter===slug)link.setAttribute('aria-current','page');else link.removeAttribute('aria-current');
  }
  const sec=document.querySelector('#section-nav');sec.replaceChildren();
  for(const h of visibleHeadings){const l=document.createElement('a');l.textContent=h.textContent;l.dataset.heading=h.tagName.slice(1);l.href=`${fileFor(slug)}#${h.id}`;if(h.id===anchor)l.setAttribute('aria-current','location');sec.append(l);}
  document.title=`${a.querySelector('h1').textContent} · The slean compiler book`;
  const target=anchor?(document.getElementById(anchor)||a.querySelector('h1')):a.querySelector('h1');
  if(focus){if(!target.hasAttribute('tabindex'))target.tabIndex=-1;target.focus({preventScroll:true});}
  if(scroll){if(anchor)target.scrollIntoView({block:'start'});else window.scrollTo(0,0);}
  queueSection();
}
function follow(slug,anchor,focus=true){
  if(!pages.has(slug))return;
  // A fragment on about:srcdoc can resolve against its embedder, replacing
  // the document. Switch leaves synchronously; don't touch the host's URL.
  if(!inSrcdoc){const hash='#'+encodeURIComponent(anchor||slug);if(location.hash!==hash){try{history.pushState(null,'',hash);}catch{location.hash=hash;}}}
  show(slug,anchor,focus);
}
function readAddress(initial=false){const h=decode(location.hash.slice(1)); if(pages.has(h)){show(h,'',!initial);return;}if(anchors.has(h)){show(anchors.get(h),h,!initial);return;}show(document.body.dataset.start,'',!initial,!initial);}
function renderPlate(f,s,m){const name=f.dataset.figure,def=plates.get(name);if(!def)return;const mode=def.modes[m];const step=mode.steps[s];f.dataset.step=String(s);f.dataset.mode=String(m);
  f.querySelector('.diagram').innerHTML=svgFor(def,s,m);
  const readout=f.querySelector('.plate-readout');readout.querySelector('strong').textContent=step[0];readout.querySelector('p').textContent=step[1];readout.querySelector('.progress').textContent=`Step ${s+1} of ${mode.steps.length}`;
  f.querySelector('[data-act=step]').disabled=s===mode.steps.length-1;f.querySelector('[data-act=reset]').disabled=s===0;f.querySelector('[data-act=compare]').value=String(m);
  const ol=f.querySelector('.transcript ol');ol.replaceChildren();for(const [t,n] of mode.steps){const li=document.createElement('li'),b=document.createElement('b');b.textContent=t+'. ';li.append(b,document.createTextNode(n));ol.append(li);}
}
function prepare(a){for(const f of a.querySelectorAll('.plate[data-figure]:not([data-figure=pipeline])')){if(f.dataset.ready)continue;const def=plates.get(f.dataset.figure);if(!def)throw Error(`Missing plate ${f.dataset.figure}`);const controls=document.querySelector('#plate-controls').content.cloneNode(true);const select=controls.querySelector('select');select.replaceChildren();def.modes.forEach((mode,i)=>select.add(new Option(mode.name,String(i))));f.querySelector('.plate-controls').append(controls);renderPlate(f,0,0);f.dataset.ready='true';}}
window.addEventListener('click',e=>{
  if(e.defaultPrevented||e.button!==0||e.metaKey||e.ctrlKey||e.altKey||e.shiftKey)return;
  const el=e.target instanceof Element?e.target:null;if(!el)return;
  if(el.closest('#menu-button')){const btn=document.querySelector('#menu-button');const isOpen=document.querySelector('#contents').classList.toggle('open');btn.setAttribute('aria-expanded',String(isOpen));return;}
  const station=el.closest('[data-station]');if(station){const fig=station.closest('figure');fig.querySelectorAll('[data-station]').forEach(b=>b.setAttribute('aria-pressed',String(b===station)));const slug=station.dataset.station,[label,num,note]=stageNotes[slug];const info=fig.querySelector('.map-info');info.querySelector('.map-kicker').textContent='Selected stage · '+label;info.querySelector('p').innerHTML=note;info.querySelector('a').setAttribute('href',fileFor(slug));info.querySelector('a').textContent=`Read chapter ${num} →`;return;}
  const action=el.closest('button[data-act]');if(action){const f=action.closest('[data-figure]'),m=+f.dataset.mode;renderPlate(f,action.dataset.act==='reset'?0:Math.min(+f.dataset.step+1,plates.get(f.dataset.figure).modes[m].steps.length-1),m);return;}
  const link=el.closest('a[href]');if(!link){if(!el.closest('#contents'))closeMenu();return;}
  const raw=link.getAttribute('href'),[file,frag='']=raw.split('#');const id=decode(frag),slug=file?fromFile(file):(anchors.get(id)||current);
  if(!pages.has(slug))return;
  // Real multi-page URLs and browser history on a static host. Inside an
  // embed use the included leaves: a relative URL may name the host instead.
  const disclosure=link.closest('.inline-contents');if(disclosure)disclosure.open=false;
  if(!inSrcdoc && window.self===window.top)return;
  e.preventDefault();if(id==='reader'){closeMenu();main.focus();main.scrollIntoView();return;}follow(slug,id);
},true);
window.addEventListener('change',e=>{if(e.target.matches?.('select[data-act=compare]'))renderPlate(e.target.closest('figure'),0,+e.target.value)});
window.addEventListener('keydown',e=>{if(e.key==='Escape'&&document.querySelector('#contents').classList.contains('open')){closeMenu();document.querySelector('#menu-button').focus();}});
window.addEventListener('hashchange',()=>readAddress());window.addEventListener('popstate',()=>readAddress());
readAddress(true);
