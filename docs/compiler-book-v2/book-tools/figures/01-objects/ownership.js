/* Ownership plates. Only the array arithmetic is simulated; the identity plate
 * is five prescribed pictures of two symbolic term roots, not an allocator. */
(() => {
  'use strict';
  const figures = window.CH1 ||= {};
  const ns = 'http://www.w3.org/2000/svg';
  const ink = 'var(--ink,#1c1b18)', blue = 'var(--accent,#284b63)', rust = 'var(--rust,#8c3b2b)',
    paper = 'var(--paper,#faf8f5)', muted = 'var(--muted,#5e605b)', rule = 'var(--rule,#dedbd4)';
  const mono = 'ui-monospace,Consolas,monospace', serif = 'Georgia,serif';
  function svg(p,t,a={},v) { const e=document.createElementNS(ns,t); for(const [k,x] of Object.entries(a))e.setAttribute(k,x); if(v!=null)e.textContent=v;p.append(e);return e; }
  const group=(s,r,a={})=>svg(s,'g',{'data-role':r,...a});
  const text=(s,x,y,v,opt={})=>svg(s,'text',{x,y,fill:ink,'font-family':serif,'font-size':15,...opt},v);
  const rect=(s,x,y,w,h,a={})=>svg(s,'rect',{x,y,width:w,height:h,rx:3,fill:paper,stroke:rule,...a});
  const path=(s,d,a={})=>svg(s,'path',{d,fill:'none',stroke:muted,'stroke-width':1.6,'stroke-linejoin':'round','stroke-linecap':'round',...a});
  const title=(s,v)=>text(s,12,25,v,{'font-size':18,'font-weight':600});
  function arrow(s,x1,y1,x2,y2,color=blue,extra={}) {
    const g=svg(s,'g',extra),a=Math.atan2(y2-y1,x2-x1),h=5;
    path(g,`M${x1} ${y1} L${x2} ${y2}`,{stroke:color,...(extra['stroke-dasharray']?{'stroke-dasharray':extra['stroke-dasharray']}:{})});
    const point=(ang)=>`${x2-h*Math.cos(ang)},${y2-h*Math.sin(ang)}`;
    svg(g,'polygon',{points:`${x2},${y2} ${point(a+.48)} ${point(a-.48)}`,fill:color,stroke:'none'});return g;
  }
  const arrangePair = new WeakMap();
  function pair(stage) {
    stage.replaceChildren();
    const drawing=svg(stage,'svg',{'data-role':'plate-pair',role:'img','aria-label':'Comparison of the two ownership cases',style:'display:block;width:100%;height:auto;margin:auto'});
    const arrange=()=>{const panels=[...drawing.children].filter(p=>p.hasAttribute('data-panel-height'));if(!panels.length)return;const wide=stage.clientWidth>=520;let y=0,max=0;for(const [i,p] of panels.entries()){const h=Number(p.getAttribute('data-panel-height'));p.setAttribute('transform',`translate(${wide?292*i:0} ${wide?0:y})`);y+=h+10;max=Math.max(max,h);}const w=wide?292*panels.length-10:282,h=wide?max:y-10;drawing.setAttribute('viewBox',`0 0 ${w} ${h}`);drawing.setAttribute('width',String(w));drawing.setAttribute('height',String(h));drawing.style.maxWidth=wide?'870px':'430px';};
    arrangePair.set(drawing,arrange);new ResizeObserver(()=>{if(stage.isConnected)requestAnimationFrame(arrange)}).observe(stage);return drawing;
  }
  function panel(g,role,h,desc) {
    const s=svg(g,'g',{'data-role':role,'data-panel-height':h,role:'group','aria-label':desc});svg(s,'title',{},desc);arrangePair.get(g)();return s;
  }
  function range(ctx,id,name,max,initial,callback){
    const label=document.createElement('label'),input=document.createElement('input'),value=document.createElement('span');
    label.style.cssText='display:inline-flex;align-items:center;gap:7px;flex-wrap:wrap;max-width:100%'; input.type='range';input.min='1';input.max=String(max);input.step='1';input.value=String(initial);input.dataset.act=id;input.setAttribute('aria-label',name);input.style.cssText='min-height:40px;width:clamp(85px,28vw,190px);accent-color:var(--accent)';
    function sync(){const n=Number(input.value);value.textContent=`${name} ${n}`;callback(n);}
    value.textContent=`${name} ${initial}`;label.append(value,input);ctx.controls.append(label);input.addEventListener('input',sync);input.addEventListener('change',sync);return input;
  }
  function arrayRun(n,shared){
    let cap=4,arrays=1,total=0,last=0,prevCap=cap;const points=[[0,0]];
    for(let size=0;size<n;size++){
      prevCap=cap;const alloc=shared||size===cap;last=alloc?size:0;
      if(alloc){arrays++;if(!shared||cap<2*size+1)cap=2*(cap+1);}
      total+=last;points.push([size+1,total]);
    }
    return {cap,arrays,total,last,prevCap,points};
  }
  function tail(s,y,n,after,color,r){
    const existing=n-1, compressed=existing>5;
    const cells=compressed?[0,1,'…',existing-2,existing-1]:Array.from({length:existing},(_,i)=>i);
    if(after) cells.push(`+${existing}`);
    const g=group(s,r,{'data-size':after?n:existing});
    if(!cells.length){rect(g,14,y,32,25,{stroke:muted,'stroke-dasharray':'3 2'});return;}
    for(let i=0;i<cells.length;i++){
      const v=cells[i],fresh=after&&i===cells.length-1,x=14+i*40;
      if(v!=='…'){rect(g,x,y,38,26,{rx:1,stroke:color,fill:fresh?color:paper});}
      text(g,x+19,y+18,String(v),{'text-anchor':'middle','font-family':mono,'font-size':13,fill:fresh?paper:color});
    }
  }
  figures['1.9']=ctx=>{
    let n=100,shared=false; const grid=pair(ctx.stage);
    const toggle=ctx.action('mode','Second owner at every push',()=>{shared=!shared;draw();});toggle.dataset.act='mode';toggle.style.minHeight='40px';
    const slider=range(ctx,'pushes','Pushes',100,n,v=>{n=v;draw();});
    function draw(){
      toggle.setAttribute('aria-pressed',String(shared));slider.setAttribute('aria-valuetext',`${n} pushes`);grid.replaceChildren();
      const single=arrayRun(n,false),both=arrayRun(n,true),r=shared?both:single, color=shared?rust:blue;
      const moved=!shared&&r.cap!==r.prevCap;
      const a=panel(grid,'array-push',187,`Push ${n} with ${shared?'two owners':'one owner'}. ${r.last} existing slots ${shared?'copied':'moved'}, result capacity ${r.cap}.`);
      title(a,`Push ${n} · ${shared?'two owners':'one owner'}`);
      if(shared||moved){
        text(a,14,52,shared?'Second owner keeps the old array':'Full array',{'font-size':14,fill:muted});
        tail(a,62,n,false,blue,'input-array');
        const count=Math.min(5,n-1);for(let i=0;i<count;i++){
          if(n-1>5&&i===2)continue;const x=33+40*i;arrow(a,x,91,x,111,color,{'data-role':'slot-transfer'});
        }
        tail(a,117,n,true,color,'result-array');text(a,14,168,`${r.last} ${r.last===1?'slot':'slots'} ${shared?'copied':'moved'} · capacity ${r.cap}`,{'font-size':15,fill:color});
      }else{
        text(a,14,63,'Accumulator',{'font-size':14,fill:blue});arrow(a,50,69,50,89);
        tail(a,95,n,true,color,'result-array');text(a,14,151,'Append in place',{'font-size':16,fill:blue});text(a,14,171,`0 slots moved · capacity ${r.cap}`,{'font-size':14,fill:muted});
      }
      const c=panel(grid,'array-work',187,`Cumulative slot transfers, zero to 4,950; ${r.total} after ${n} pushes. Both modes use the same axes.`);
      title(c,'Cumulative slot transfers');
      const X=x=>40+x*2.23,Y=y=>145-y*98/4950;
      path(c,'M40 47 V145 H263',{stroke:muted});path(c,'M40 47 H263',{stroke:rule,'stroke-dasharray':'3 4'});
      text(c,35,51,'4,950',{'text-anchor':'end',fill:muted,'font-size':12});text(c,34,148,'0',{'text-anchor':'end',fill:muted,'font-size':12});
      function drawCurve(run,mode,active){
        let d=`M40 145`;for(const [x,y] of run.points.slice(1))d+=` H${X(x).toFixed(2)} V${Y(y).toFixed(2)}`;
        const col=mode==='shared'?rust:blue,g=group(c,'work-curve',{'data-mode':mode,'data-total':run.total});
        if(active){path(g,`${d} V145 Z`,{fill:col,'fill-opacity':.2,stroke:'none','data-role':'work-area'});}
        path(g,d,{stroke:active?col:muted,'stroke-width':active?2.6:1.3,'stroke-dasharray':active?'none':'3 3',opacity:active?1:.58});
        if(active)svg(g,'circle',{cx:X(n),cy:Y(run.total),r:3.8,fill:col});
      }
      drawCurve(shared?single:both,shared?'exclusive':'shared',false);drawCurve(r,shared?'shared':'exclusive',true);
      text(c,41,166,`${r.total.toLocaleString('en-US')} ${shared?'copied':'moved'}`,{fill:color,'font-weight':600,'font-size':16});text(c,264,166,'100 pushes',{'text-anchor':'end',fill:muted,'font-size':13});
      path(c,'M41 178 h16',{stroke:muted,'stroke-dasharray':'3 3'});text(c,62,182,shared?'One owner':'Two owners',{'font-size':12,fill:muted});
      ctx.host.dataset.state=JSON.stringify({mode:shared?'shared':'exclusive',pushes:n,size:n,capacity:r.cap,totalCopied:r.total,lastCopied:r.last,arraysAllocated:r.arrays,inputRc:shared?2:1});
    }draw();
  };

  function tier(s,x,y,w,name,role,col){const g=group(s,role);rect(g,x,y,w,24,{stroke:col,rx:4});text(g,x+w/2,y+16,name,{'text-anchor':'middle','font-size':13,'font-family':mono,fill:col});}
  function cells(s,x,y,original,col){
    const g=group(s,'raw-slots',{'data-original':original,'data-count':original?3:4});
    const items=original?['a','b','c']:['a','b','c','+d'];
    items.forEach((v,i)=>{rect(g,x+i*23,y,22,22,{rx:1,stroke:col,fill:i===3?col:paper});text(g,x+i*23+11,y+16,v,{'text-anchor':'middle','font-family':mono,'font-size':12,fill:i===3?paper:col});});
  }
  figures['1.10']=ctx=>{
    const grid=pair(ctx.stage);
    for(const held of [false,true]){
      const s=panel(grid,held?'closure-held':'closure-released',254,held?'Closure holds the original state. The parser shallow-copies the state and stack records, then copies the array before appending d.':'Closure has been released. The parser owns the state and can append d to its raw array in place.');
      title(s,held?'Closure held':'Closure released');
      const left=held?70:141,right=212,W=103,ys=[86,132,178],tiers=['ParserState','SyntaxStack','raw array'];
      if(held){
        text(s,left,52,'closure',{'text-anchor':'middle',fill:blue});text(s,right,52,'parser',{'text-anchor':'middle',fill:rust});
        arrow(s,left,59,left,83,blue,{'data-role':'owner-edge','data-owner':'closure','data-to':'original'});
        arrow(s,right,59,right,83,rust,{'data-role':'owner-edge','data-owner':'parser','data-to':'copy'});
      }else{
        text(s,48,53,'closure',{'text-anchor':'middle',fill:muted});path(s,'M21 53 l54 -8',{stroke:muted});
        text(s,left,52,'parser',{'text-anchor':'middle',fill:blue});arrow(s,left,59,left,83,blue,{'data-role':'owner-edge','data-owner':'parser','data-to':'original'});
      }
      tiers.forEach((name,i)=>{
        const y=ys[i];tier(s,left-W/2,y,W,name,'original-tier',blue);
        if(i<2)arrow(s,left,y+24,left,ys[i+1]-2,blue,{'data-role':'field-edge'});
        if(held){
          tier(s,right-W/2,y,W,name,'copied-tier',rust);
          arrow(s,left+W/2+3,y+12,right-W/2-3,y+12,rust,{'data-role':'copy-edge','data-tier':i+1,'stroke-dasharray':'3 3'});
          text(s,141,y+6,String(i+1),{'text-anchor':'middle',fill:rust,'font-family':mono,'font-size':12});
          if(i<2)arrow(s,right,y+24,right,ys[i+1]-2,rust,{'data-role':'field-edge'});
        }
      });
      if(held){
        cells(s,left-35,206,true,blue);cells(s,right-46,221,false,rust);arrow(s,right,202,right,218,rust);
      }else cells(s,left-46,206,false,blue);
    }
    ctx.host.dataset.state=JSON.stringify({static:true,entriesBefore:3,appended:'d',released:{rootOwnersBeforePush:1,closureAlive:false,shallowCopies:0,arrays:1,slotsCopied:0},held:{rootOwnersBeforePush:2,closureAlive:true,shallowCopies:3,arrays:2,slotsCopied:3,originalRetained:true}});
  };

  const events=['Place X','Visit X','Release X','Place Y','Visit Y'];
  function token(s,cx,cy,id){const g=group(s,'occupant',{'data-object':id});
    if(id==='X')svg(g,'circle',{cx,cy,r:19,fill:blue});
    else svg(g,'polygon',{points:`${cx},${cy-23} ${cx+25},${cy} ${cx},${cy+23} ${cx-25},${cy}`,fill:rust});
    text(g,cx,cy+6,id,{'text-anchor':'middle',fill:paper,'font-family':mono,'font-weight':700,'font-size':17});
  }
  function identityTrack(grid,k,owns){
    const occupiedA=k<3||owns?'X':k===3?null:'Y',occupiedB=owns&&k>=4?'Y':null;
    const stale=!owns&&k>=3,hasA=k>=2,hasB=owns&&k===5;
    const s=panel(grid,owns?'owned-track':'bare-track',234,`${owns?'Owning keys':'Bare addresses'}: ${events[k-1]}. Slot A: ${occupiedA||'empty'}; B: ${occupiedB||'empty'}. ${k===5?(owns?'Y found in B.':'Y skipped in A.') : ''}`);
    title(s,owns?'Owning keys':'Bare addresses');text(s,12,47,'Symbolic term roots',{'font-size':13,fill:muted});
    for(const [i,id,occ] of [[0,'A',occupiedA],[1,'B',occupiedB]]){
      const x=13+128*i,g=group(s,'slot',{'data-slot':id,'data-occupant':occ||'empty'});
      rect(g,x,61,115,72,{rx:3,stroke:occ?ink:rule,'stroke-width':1.3,'stroke-dasharray':occ?'none':'4 3'});
      text(g,x+8,78,id,{'font-family':mono,fill:muted,'font-size':14});if(occ)token(g,x+61,100,occ);else text(g,x+59,105,'empty',{'text-anchor':'middle',fill:muted,'font-size':14});
    }
    const lookup=k===5,strokecol=stale?rust:blue;
    const cache=group(s,'visited-set',{'data-keeps-keys':owns});
    rect(cache,13,177,243,41,{stroke:stale?rust:rule,'stroke-dasharray':stale?'5 3':'none'});
    text(cache,22,202,'Visited',{'font-size':15});
    if(!hasA)text(cache,113,202,'∅',{'font-family':mono,fill:muted});
    function key(x,id,value){const g=group(cache,'cache-key',{'data-slot':id,'data-key':value||'none','data-stale':!owns&&stale});rect(g,x,184,value?58:40,26,{stroke:strokecol,fill:paper});text(g,x+(value?29:20),202,value?`${id} : ${value}`:id,{'text-anchor':'middle','font-family':mono,'font-size':13,fill:strokecol});}
    if(hasA)key(85,'A',owns?'X':null);if(hasB)key(177,'B','Y');
    if(owns&&hasA){arrow(s,115,183,75,134,blue,{'data-role':'retains','data-keeps':'X'});}
    if(lookup){
      if(!owns){
        arrow(s,75,134,105,182,rust,{'data-role':'membership','data-key':'A','stroke-dasharray':'4 3'});
        const seal=group(s,'verdict',{'data-outcome':'skipped',transform:'rotate(-7 93 123)'});rect(seal,44,113,88,23,{fill:paper,stroke:rust,'stroke-width':1.8,rx:1});text(seal,88,129,'SKIPPED',{'text-anchor':'middle','font-family':mono,'font-weight':700,'font-size':15,fill:rust});
      }else{
        arrow(s,202,135,205,182,blue,{'data-role':'record','data-key':'B'});const g=group(s,'verdict',{'data-outcome':'found'});text(g,211,156,'FOUND',{'font-family':mono,fill:blue,'font-size':14,'font-weight':700});
      }
    }else if(stale){text(s,137,161,'stale key',{'font-size':15,fill:rust});arrow(s,136,164,108,182,rust,{'data-role':'stale-key-label','stroke-dasharray':'3 3'});}
    return {slotA:occupiedA,slotB:occupiedB,visited:hasA?(hasB?['A','B']:['A']):[],stale,found:lookup&&owns?1:0,verdict:lookup?(owns?'found':'skipped'):null};
  }
  figures['1.11']=ctx=>{
    const grid=pair(ctx.stage);let k=5;const input=range(ctx,'event','Event',5,k,v=>{k=v;draw();});
    const label=input.previousElementSibling;
    function draw(){const name=events[k-1];label.textContent=`${k} / 5 · ${name}`;input.setAttribute('aria-valuetext',`${k} of 5: ${name}`);grid.replaceChildren();
      const bare=identityTrack(grid,k,false),owned=identityTrack(grid,k,true);ctx.host.dataset.state=JSON.stringify({event:k,name,bare,owned});}
    draw();
  };
})();
