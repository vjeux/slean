/* Chapter 1: ownership of a cache line, and two drawings of a still-owned node. */
(() => {
  'use strict';
  const chapter = window.CH1 || (window.CH1 = {});
  const paper = 'var(--paper)', panel = 'var(--panel)', ink = 'var(--ink)', muted = 'var(--muted)', rule = 'var(--rule)', blue = 'var(--accent)', red = 'var(--rust)';
  const mono = 'var(--mono, ui-monospace, monospace)', serif = 'var(--serif, Georgia, serif)';
  const ns = 'http://www.w3.org/2000/svg';
  let instance = 0;
  function el(p, tag, attrs, value) {
    const n = document.createElementNS(ns, tag);
    for (const [k,v] of Object.entries(attrs)) n.setAttribute(k,v);
    if (value !== undefined) n.textContent = value;
    p.append(n); return n;
  }
  const rect = (p,x,y,width,height,fill,stroke,more={}) => el(p,'rect',{x,y,width,height,fill,stroke,...more});
  const path = (p,d,stroke,width=1,more={}) => el(p,'path',{d,fill:'none',stroke,'stroke-width':width,'stroke-linejoin':'round',...more});
  const txt = (p,x,y,value,size=15,color=ink,more={}) => el(p,'text',{x,y,fill:color,'font-family':serif,'font-size':size,'text-anchor':'middle',...more},value);
  function arrow(p,x1,y1,x2,y2,color,weight=1.6) {
    const a=Math.atan2(y2-y1,x2-x1),u=Math.cos(a),v=Math.sin(a),len=6;
    path(p,`M${x1} ${y1} L${x2} ${y2} M${x2-len*u+3*v} ${y2-len*v-3*u} L${x2} ${y2} L${x2-len*u-3*v} ${y2-len*v+3*u}`,color,weight);
  }
  function plate(ctx,title) {
    const uid='freeze-plate-'+(++instance),svg=el(ctx.stage,'svg',{xmlns:ns,role:'img','aria-labelledby':`${uid}-title ${uid}-desc`,width:'100%',preserveAspectRatio:'xMidYMid meet'});
    svg.style.display='block'; svg.style.height='auto'; svg.style.width='100%';
    el(svg,'title',{id:uid+'-title'},title); const desc=el(svg,'desc',{id:uid+'-desc'}), art=el(svg,'g',{});
    function size(w,h) {svg.setAttribute('viewBox',`0 0 ${w} ${h}`);svg.setAttribute('height',h);}
    return {svg,art,desc,size};
  }
  function boxWidth(stage) {
    // clientWidth includes padding; the SVG is laid out in the content box.
    const css=getComputedStyle(stage);
    return Math.max(205,Math.round(stage.clientWidth-parseFloat(css.paddingLeft||0)-parseFloat(css.paddingRight||0))||310);
  }
  function onRemove(host,stop) {
    const observer=new MutationObserver(()=>{if(!host.isConnected){observer.disconnect();stop();}});
    for(let p=host.parentElement;p;p=p.parentElement) observer.observe(p,{childList:true});
  }
  const beats=[{core:'A',op:'retain',rc:'−3'},{core:'B',op:'retain',rc:'−4'},{core:'A',op:'release',rc:'−3'},{core:'B',op:'release',rc:'−2'}];
  chapter['1.7'] = function(ctx) {
    const {art,desc,size}=plate(ctx,'One cache line between two cores');
    const motion=matchMedia('(prefers-reduced-motion: reduce)');
    let frozen=false,visible=false,elapsed=0,handle=0,last=null,w=0,dead=false;
    let ports=[],chip=[],permissions=[],marks=[],line,tag,lastBeat=-1,lastMoving=null;
    // A single finite pass. Each second rests at a core for 540 ms, then crosses
    // the bus for 460 ms. It lands at B at 3 s and never schedules a fifth beat.
    const end=3000;
    const btn=ctx.action('mode','Counted / Frozen mode',()=>{
      frozen=!frozen; pause(); elapsed=0; layout(); sync();
    });
    btn.dataset.act='mode'; btn.setAttribute('role','switch'); btn.setAttribute('aria-label','Counted / Frozen mode');
    const legend=btn.querySelector('[dir]'), segments=[];
    if(legend){
      legend.replaceChildren(); legend.style.display='inline-flex'; legend.style.gap='2px';
      for(const label of ['Counted','Frozen']){
        const span=document.createElement('span');span.textContent=label;span.setAttribute('aria-hidden','true');
        span.style.cssText='display:inline-block;padding:2px 7px;border-radius:2px;';legend.append(span);segments.push(span);
      }
    }
    function glyph(p,core,x,y,fixed) {
      const g=el(p,'g',{'data-role':fixed?'resident-line':'moving-line','data-core':core,transform:`translate(${x} ${y})`});
      const c=fixed?blue:red;
      rect(g,-26,-14,52,28,c,c,{rx:2});
      // The tally belongs to the line: the tag and word cells move together.
      path(g,'M8 -13 V13 M13 -4 H22 M13 1 H22 M13 6 H22',paper,1.5,{opacity:.8});
      const label=txt(g,-9,5,fixed?'S':'−3',15,paper,{'font-family':mono,'font-weight':700,'data-role':'rc'});
      return {g,label};
    }
    function layout() {
      w=boxWidth(ctx.stage); art.replaceChildren(); size(w,233);
      const pad=w<380?3:12, width=Math.min(152,(w-pad*2-42)*.40),left=pad,right=w-pad-width;
      ports=[left+width/2,right+width/2]; marks=[]; permissions=[];chip=[];
      desc.textContent=frozen?'Frozen steady state. Both caches hold a read-only copy with count S. Neither copy moves.':'The tagged line passes from A to B, back to A, then to B. One cold fill and three ownership transfers across four writes.';
      btn.setAttribute('aria-checked',String(frozen));
      btn.title=frozen?'Switch to counted':'Switch to frozen';
      segments.forEach((segment,i)=>{
        const selected=i===Number(frozen);
        segment.style.background=selected?(frozen?blue:red):'transparent';
        segment.style.color=selected?paper:muted;
      });
      const c=frozen?blue:red,cy=90;
      txt(art,pad,17,frozen?'Frozen · shared reads':'Counted · alternating writes',17,c,{'text-anchor':'start'});
      for(const [i,core] of ['A','B'].entries()) {
        const x=i?right:left,cx=ports[i];
        const g=el(art,'g',{'data-role':'cache','data-core':core});chip.push(g);
        rect(g,x,37,width,95,paper,rule,{rx:5,'stroke-width':1.5});
        txt(g,cx,58,`Core ${core}`,17);
        rect(g,cx-29,cy-17,58,34,panel,muted,{rx:2,'stroke-dasharray':'3 3','data-role':'socket'});
        permissions.push(txt(g,cx,123,'',13,muted));
      }
      const a=left+width,b=right;
      // These two directional arrows stay visible even with all animation disabled.
      if(!frozen){
        const bus=el(art,'g',{'data-role':'handoff-track'});
        path(bus,`M${ports[0]+30} ${cy} H${ports[1]-30}`,rule,2,{'stroke-dasharray':'3 4'});
        arrow(bus,a+3,cy-7,b-3,cy-7,red);arrow(bus,b-3,cy+7,a+3,cy+7,red);
        for(let i=1;i<=5;i++){const x=a+(b-a)*i/6;path(bus,`M${x} ${cy-3} v6`,muted);}
        const token=glyph(art,'A',ports[0],cy,false);line=token.g;tag=token.label;
      }else{
        line=tag=null;
        for(const [i,core] of ['A','B'].entries()) glyph(art,core,ports[i],cy,true);
        // Deliberate gap: the bus is idle, not an arrow between the frozen copies.
        path(art,`M${a+4} ${cy} H${b-4}`,rule,1.4,{'stroke-dasharray':'2 5','data-role':'idle-bus'});
      }
      txt(art,w/2,154,frozen?'Both copies stay in their caches':'64-byte line · 3 ownership transfers',15,frozen?blue:ink);
      const leftBeat=pad,beatW=(w-2*pad)/4;
      path(art,`M${pad} 175 H${w-pad}`,rule);
      for(const [i,beat] of beats.entries()) {
        const x=leftBeat+(i+.5)*beatW,g=el(art,'g',{'data-role':'beat','data-beat':i+1});
        marks.push(rect(g,x-beatW*.38,173,beatW*.76,3,rule,'none'));
        txt(g,x,195,`${beat.core} ${beat.op}`,Math.min(15,beatW/4.3),ink);
        txt(g,x,217,frozen?'S':beat.rc,15,frozen?blue:red,{'font-family':mono});
      }
      lastBeat=-1;lastMoving=null; frame();
    }
    function state(k,moving) {
      const reduced=motion.matches;
      ctx.host.dataset.state=JSON.stringify({mode:frozen?'frozen':'counted',beat:frozen?null:k+1,
        owner:frozen||moving?null:beats[k].core,phase:frozen?'resident':moving?'crossing':'at-core',
        elapsedPhase:frozen?'steady':reduced?'reduced':elapsed>=end?'complete':visible&&!document.hidden?'playing':'paused',
        copies:frozen?['A','B']:moving?[]:[beats[k].core],handoffsInSchedule:frozen?0:3});
    }
    function frame() {
      const k=Math.min(3,Math.floor(elapsed/1000)),from=k%2,to=1-from;
      const q=!frozen&&k<3?Math.min(1,Math.max(0,((elapsed%1000)-540)/460)):0;
      const moving=q>0 && q<1,phase=q*q*(3-2*q),at=ports[from]+(ports[to]-ports[from])*phase;
      if(line) line.setAttribute('transform',`translate(${at.toFixed(2)} 90)`);
      if(k!==lastBeat||moving!==lastMoving){
        for(let i=0;i<2;i++){
          const perm=frozen?'read copy':moving?(i===from?'releasing':'acquiring'):(i===from?'write owner':'no copy');
          chip[i].setAttribute('data-permission',perm); permissions[i].textContent=perm;
          permissions[i].setAttribute('fill',frozen?blue:perm==='write owner'?red:muted);
        }
        if(tag){tag.textContent=beats[k].rc;line.setAttribute('data-core',moving?'bus':beats[k].core);}
        marks.forEach((m,i)=>m.setAttribute('fill',frozen?blue:i===k?red:rule));
        lastBeat=k;lastMoving=moving;state(k,moving);
      }
    }
    function pause(){if(handle) cancelAnimationFrame(handle);handle=0;last=null;}
    function eligible(){return !dead&&!frozen&&!motion.matches&&visible&&!document.hidden&&elapsed<end;}
    function tick(now){handle=0;if(!eligible()){last=null;return;}
      if(last!==null)elapsed=Math.min(end,elapsed+(now-last));last=now;frame();
      if(eligible())handle=requestAnimationFrame(tick);else last=null;
    }
    function sync(){if(eligible()){if(!handle)handle=requestAnimationFrame(tick);}else pause();state(Math.max(0,lastBeat),!!lastMoving);}
    const observe=new IntersectionObserver(e=>{visible=e[e.length-1].isIntersecting;sync();});
    const resize=new ResizeObserver(()=>{if(w!==boxWidth(ctx.stage))layout();});
    function reduced(){pause();elapsed=0;layout();sync();}
    observe.observe(ctx.stage);resize.observe(ctx.stage);
    document.addEventListener('visibilitychange',sync);motion.addEventListener('change',reduced);
    onRemove(ctx.host,()=>{dead=true;pause();observe.disconnect();resize.disconnect();document.removeEventListener('visibilitychange',sync);motion.removeEventListener('change',reduced);});
    layout();sync();
  };

  chapter['1.8'] = function(ctx) {
    const {art,desc,size}=plate(ctx,'A sticky count and a counterfactual zero');
    desc.textContent='The same two reference owners remain attached in both drawings. Near S the altered count remains protected. Near zero a count of minus one would falsely describe a single owner.';
    let lastW=0;
    function draw(){
      const w=boxWidth(ctx.stage);if(w===lastW)return;lastW=w;art.replaceChildren();
      const stacked=w<385,pad=4,gap=18,cw=stacked?w-2*pad:(w-2*pad-gap)/2,h=205;
      size(w,stacked?2*h+11:h);
      for(const [i,kind] of ['sticky','zero'].entries()) {
        const good=!i,c=good?blue:red,left=stacked?pad:pad+i*(cw+gap),top=stacked?i*(h+9):0;
        const g=el(art,'g',{transform:`translate(${left} ${top})`,'data-role':'comparison','data-target':kind});
        const cx=cw/2,delta=Math.min(cw*.26,70);
        path(g,`M4 7 H${cw-4}`,c,2);
        txt(g,cx,30,good?'Supported · sticky S':'Counterfactual · zero',18,c);
        for(const [n,owner] of ['A','B'].entries()){
          const x=cx+(n?1:-1)*delta;
          txt(g,x,60,`Owner ${owner}`,15,ink,{'data-role':'owner'});
          arrow(g,x,68,cx+(n?1:-1)*18,91,muted);
        }
        const node=el(g,'g',{'data-role':'owned-node','data-owners':'2'}),nw=Math.min(cw-12,153),nx=cx-nw/2;
        rect(node,nx,93,nw,48,paper,c,{rx:3,'stroke-width':1.6});
        rect(node,nx+.8,93.8,53,46.4,c,'none',{rx:2});
        txt(node,nx+27,123,good?'S−1':'−1',16,paper,{'font-family':mono,'data-role':'count'});
        txt(node,nx+53+(nw-53)/2,122,'Expr.app',15,ink,{'font-family':mono});
        path(g,`M${cx} 142 v11`,c,1.3,good?{}:{'stroke-dasharray':'2 3'});
        txt(g,cx,174,good?'Still in the protected range':'Count says one owner',16,c);
        txt(g,cx,196,good?'The node stays live.':'Two owners still hold the node.',14,ink);
      }
      ctx.host.dataset.state=JSON.stringify({mode:'static',layout:stacked?'stacked':'paired',targets:['S','0'],counts:['S−1','−1'],owners:[2,2]});
    }
    draw();const ro=new ResizeObserver(draw);ro.observe(ctx.stage);onRemove(ctx.host,()=>ro.disconnect());
  };
})();
