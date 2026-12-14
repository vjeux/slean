/* Production plates for the allocator article. Each position is a complete snapshot;
   neither the lookup nor the two round-boundary diagrams need a playback clock. */
(() => {
  'use strict';
  const figures = window.CH1 || (window.CH1 = {});
  const paper = 'var(--paper)', panel = 'var(--panel)', ink = 'var(--ink)', muted = 'var(--muted)';
  const rule = 'var(--rule)', accent = 'var(--accent)', rust = 'var(--rust)';
  const mono = "ui-monospace, 'SFMono-Regular', Consolas, 'Liberation Mono', monospace";
  const serif = "var(--serif, Georgia, serif)";
  const hex = n => '0x' + n.toString(16);
  let serial = 0;

  // All SVG strings come from local constants or finite integer choices.
  function label(x, y, value, {size = 15, fill = ink, align = 'start', code = false} = {}) {
    return `<text x="${x}" y="${y}" font-family="${code ? mono : serif}" font-size="${size}" fill="${fill}" text-anchor="${align}">${value}</text>`;
  }
  const rect = (x, y, w, h, fill, stroke = 'none', extra = '') =>
    `<rect x="${x}" y="${y}" width="${w}" height="${h}" fill="${fill}" stroke="${stroke}" ${extra}/>`;
  const path = (d, stroke, width = 1, extra = '') =>
    `<path d="${d}" fill="none" stroke="${stroke}" stroke-width="${width}" stroke-linejoin="round" ${extra}/>`;
  const group = (x, y, svg) => `<g transform="translate(${x} ${y})">${svg}</g>`;
  const row = (n, fn) => Array.from({length: n}, (_, i) => fn(i)).join('');
  const middle = {align: 'middle'};

  function surface({host, stage}) {
    const uid = `allocator-${++serial}`;
    const arrow = (d, color = accent) => path(d, color, 1.6,
      `marker-end="url(#${uid}-${color === rust ? 'rust' : 'blue'})"`);
    const hatch = `url(#${uid}-freed)`;
    const defs = `<defs>${[[accent, 'blue'], [rust, 'rust']].map(([color, name]) =>
      `<marker id="${uid}-${name}" markerUnits="userSpaceOnUse" markerWidth="8" markerHeight="8" refX="7" refY="4" orient="auto"><path d="M1 1L7 4L1 7" fill="none" stroke="${color}" stroke-width="1.5"/></marker>`).join('')}
      <pattern id="${uid}-freed" width="6" height="6" patternUnits="userSpaceOnUse">${rect(0,0,6,6,paper)}${path('M-1 1l2 -2M0 6l6 -6M5 7l2 -2', rust)}</pattern>
      </defs>`;
    let width, render;
    const draw = () => {
      const style = getComputedStyle(stage);
      width = Math.min(820, Math.floor(stage.clientWidth - parseFloat(style.paddingLeft) - parseFloat(style.paddingRight)));
      if (width <= 0) return;
      const {title, desc, height, art, state, interactive} = render(width);
      const focus = stage.contains(document.activeElement) && document.activeElement.dataset.act;
      stage.innerHTML = `<svg xmlns="http://www.w3.org/2000/svg" width="100%" viewBox="0 0 ${width} ${height}" style="display:block;max-width:820px;height:auto;margin:auto" role="${interactive ? 'group' : 'img'}" aria-labelledby="${uid}-title" aria-describedby="${uid}-desc"><title id="${uid}-title">${title}</title><desc id="${uid}-desc">${desc}</desc>${defs}${art}</svg>`;
      host.dataset.state = JSON.stringify(state);
      if (focus) stage.querySelector(`[data-act="${focus}"]`)?.focus({preventScroll:true});
    };
    const mount = fn => {
      render = fn;
      draw();
      // Observe the content box: the book's rail can change it without a viewport resize.
      const observer = new ResizeObserver(([entry]) => {
        if (Math.abs(Math.min(820, entry.contentRect.width) - width) >= 1) draw();
      });
      observer.observe(stage);
    };
    return {mount, draw, arrow, hatch};
  }

  const BASE = 1n << 32n, PAGE = 1 << 16, HEADER = 5888, SIZE = 24;
  function lookup(page, block) {
    const byteOffset = (page === 0 ? HEADER : 0) + block * SIZE;
    const offsetBytes = page * PAGE + byteOffset;
    const address = BASE + BigInt(offsetBytes);
    const masked = (address >> 22n) << 22n;
    const index = Number((address >> 16n) & 63n);
    return {base:hex(BASE), masked:hex(masked), address:hex(address), offset:hex(offsetBytes), offsetBytes,
      page, block, byteOffset, pageBits:index.toString(2).padStart(6,'0'), bitHigh:21, bitLow:16,
      recordIndex:index, block_size:SIZE, used:5, sizeClass:2, headerBytes:HEADER};
  }
  function cell(kind, index, selected, name, art) {
    return `<g role="gridcell" data-${kind}="${index}" data-act="${kind}-${index}" aria-selected="${selected}" tabindex="${selected ? 0 : -1}" aria-label="${name}" class="alloc-hit"><title>${name}</title>${art}</g>`;
  }
  function pageMap(w, s, compact) {
    const step = w / 8, dy = compact ? 28 : 30;
    let art = label(0,20,'4 MiB segment',{size:19}) + label(w,20,'64 KiB pages',{size:14,fill:muted,align:'end'});
    art += '<g role="grid" aria-label="Allocator pages" aria-rowcount="8" aria-colcount="8">';
    art += row(8, r => `<g role="row">${row(8, c => {
      const i=r*8+c, x=c*step, y=33+r*dy, selected=i===s.page;
      const face = rect(x,y,step,dy,'transparent') + rect(x+1,y+1,step-2,dy-2,selected?accent:paper,selected?accent:rule,'class="alloc-face"');
      const reserve = !i ? rect(x+1,y+1,(step-2)*HEADER/PAGE,dy-2,selected?paper:rust) : '';
      return cell('page',i,selected,`Page ${i}${!i?', starts with the 5,888-byte segment header':''}`,
        face+reserve+label(x+step/2,y+dy/2+5,i,{...middle,size:14,code:true,fill:selected?paper:ink}));
    })}</g>`) + '</g>';
    const foot = 33+8*dy+20;
    art += label(0,foot,'Base',{fill:muted,size:14}) + label(38,foot,s.base,{code:true,size:14});
    return {art,height:foot+4};
  }
  function pageDetail(w, s, ui) {
    const start = s.page===0 ? 14 : 0, step = (w-start)/5, cx = start+(s.block+.5)*step;
    let art = label(0,20,`Page ${s.page} · 24 B blocks`,{size:19}) + label(0,44,
      s.page===0?'5,888 B header → five assigned':'First five assigned · size class 2',{size:15,fill:muted});
    if (start) art += rect(0,53,start-3,34,ui.hatch,rust);
    art += `<g role="grid" aria-label="Assigned 24-byte blocks on page ${s.page}" aria-rowcount="1" aria-colcount="5"><g role="row">` + row(5,i=>{
      const x=start+i*step, selected=i===s.block;
      return cell('block',i,selected,`Block ${i}, ${24*i+(s.page===0?HEADER:0)} bytes from page ${s.page} base`,
        rect(x,52,step,36,'transparent')+rect(x+1,53,step-2,34,selected?accent:paper,selected?accent:muted,'class="alloc-face"')+
        label(x+step/2,76,i,{...middle,code:true,fill:selected?paper:ink}));
    }) + '</g></g>';
    art += path(`M${cx} 88v11H${w/2}v6`,accent,1.5) + label(w/2,124,s.address,{...middle,size:18,code:true,fill:accent});
    const splits = [0, .32*w, .63*w, w], bitCenter = (splits[1]+splits[2])/2;
    const fields = [['[63:22]',hex(BASE>>22n)],['[21:16]',s.pageBits],['[15:0]','0x'+s.byteOffset.toString(16).padStart(4,'0')]];
    fields.forEach(([bits,value],i)=>{
      const x=splits[i], fw=splits[i+1]-x, sel=i===1, tx=x+fw/2;
      art += rect(x,136,fw,48,sel?accent:paper,sel?accent:rule) + label(tx,153,bits,{...middle,code:true,size:13,fill:sel?paper:muted}) + label(tx,175,value,{...middle,code:true,size:15,fill:sel?paper:ink});
    });
    // These are the header's 64 records, not a second grid of allocator pages.
    const pitch = w/64, rx=(s.recordIndex+.5)*pitch;
    art += ui.arrow(`M${bitCenter} 185v12H${rx}v22`);
    const nearStart = rx < w/2;
    art += label(nearStart?w:0,215,'Segment header',{align:nearStart?'end':'start',size:15,fill:muted});
    art += row(64,i=>{
      const selected = i===s.recordIndex;
      return rect(i*pitch,selected?220:223,pitch,selected?19:13,selected?accent:paper,selected?accent:rule,`data-record="${i}"`);
    });
    // Keep the field name beside its own record, even at either end of the table.
    const field=`pages[${s.recordIndex}].block_size = 24`, halfLabel=field.length*4.3+2;
    const tx=Math.max(halfLabel,Math.min(w-halfLabel,rx));
    art += path(`M${rx} 241v8`,accent,1.5) + label(tx,269,field,{...middle,code:true,size:14,fill:accent});
    return art;
  }

  figures['1.4'] = ctx => {
    const ui=surface(ctx);
    let page=3, block=4;
    function select(kind,i) {
      if (kind==='page') page=i; else block=i;
      ui.draw();
      ctx.stage.querySelector(`[data-${kind}="${i}"]`).focus({preventScroll:true});
    }
    const hit = e => e.target.closest('[role="gridcell"]');
    ctx.stage.addEventListener('click',e=>{
      const target=hit(e); if (!target) return;
      const kind='page' in target.dataset?'page':'block';
      select(kind,Number(target.dataset[kind]));
    });
    ctx.stage.addEventListener('keydown',e=>{
      const target=hit(e); if (!target) return;
      const kind='page' in target.dataset?'page':'block', i=Number(target.dataset[kind]);
      const cols=kind==='page'?8:5, end=kind==='page'?63:4;
      const keys={ArrowLeft:i%cols===0?i:i-1, ArrowRight:i%cols===cols-1?i:i+1,
        ArrowUp:kind==='page'?(i>=cols?i-cols:i):Math.max(0,i-1), ArrowDown:kind==='page'?(i+cols<=end?i+cols:i):Math.min(end,i+1),
        Home:0,End:end,Enter:i,' ':i};
      if (!Object.hasOwn(keys,e.key)) return;
      e.preventDefault(); select(kind,keys[e.key]);
    });
    ui.mount(w=>{
      const side=w>=580, gutter=32, inset=5, inner=w-2*inset;
      const mapWidth=side?Math.floor((inner-gutter)*.47):inner, detailWidth=side?inner-mapWidth-gutter:inner;
      const s=lookup(page,block), map=pageMap(mapWidth,s,!side);
      const top=side?2:map.height+22, left=side?inset+mapWidth+gutter:inset;
      let art = `<style>.alloc-hit[data-act]{cursor:pointer;touch-action:manipulation}.alloc-hit:focus-visible{outline:none}.alloc-hit:is(:focus-visible,:hover) .alloc-face{stroke:var(--rust);stroke-width:3}.alloc-hit:focus-visible .alloc-face{stroke-dasharray:4 2}</style>`;
      art += group(inset,2,map.art) + group(left,top,pageDetail(detailWidth,s,ui));
      return {title:'Address-to-page lookup',desc:`Select a page and one of its first five assigned blocks; arrow keys move within each grid and Home or End selects an endpoint. The illustration assigns the selected page to size class 2. Page 0 reserves 5,888 bytes before block 0. Selected address ${s.address}, offset ${s.offset} from the aligned base. Bits 21 through 16 index record ${s.recordIndex} in the segment header.`,height:Math.max(2+map.height,top+283)+3,art,state:s,interactive:true};
    });
  };

  // Each column samples the same single-segment heap, H, on successive events.
  const timelines = [
    {title:'Abandon first', mechanism:'Thread-local destructor', events:['Heap H','Abandon','Late allocation','Thread exits'], owners:['thread','list','thread','dead thread'], outcome:'1 orphaned heap', orphaned:1, list:[]},
    {title:'Abandon after late allocation', mechanism:'POSIX key destructor', events:['Heap H','Late allocation','Abandon','Thread exits'], owners:['thread','thread','list','list'], outcome:'1 adoptable heap', orphaned:0, list:['H']}
  ];
  function timeline(w, t, ui) {
    const threadX=.48*w, listX=w-43, ys=[98,145,192,239];
    const xs=t.owners.map(o=>o==='list'?listX:threadX), bad=t.orphaned===1;
    let art=label(0,20,t.title,{size:19})+label(0,42,t.mechanism,{size:15,fill:muted});
    art+=label(threadX,71,'Thread',{...middle,size:14})+label(listX,71,'Abandoned list',{...middle,size:14});
    for(const x of [threadX,listX]) art+=path(`M${x} 80V248`,rule,1.3,'stroke-dasharray="2 4"');
    for(let i=1;i<4;i++) {
      const mid=(ys[i]+ys[i-1])/2;
      art+=ui.arrow(`M${xs[i-1]} ${ys[i-1]+10}V${mid}H${xs[i]}V${ys[i]-12}`,bad&&i===3?rust:accent);
    }
    t.events.forEach((event,i)=>{
      const x=xs[i], y=ys[i], color=bad&&i===3?rust:accent;
      art+=label(0,y+5,event,{size:15})+rect(x-13,y-10,26,20,color,color,`rx="2" data-heap="H" data-owner="${t.owners[i]}"`)+label(x,y+5,'H',{...middle,code:true,size:14,fill:paper});
      if(bad&&i===2) art+=label(0,y+22,'readopts H',{size:13,fill:muted});
    });
    art+=label(bad?threadX:w,271,t.outcome,{align:bad?'middle':'end',size:17,fill:bad?rust:accent});
    return art;
  }
  figures['1.5'] = ctx => {
    const ui=surface(ctx);
    ui.mount(w=>{
      const side=w>=570, inset=5, gap=30, inner=w-inset*2, span=side?(inner-gap)/2:inner, h=278;
      const art=group(inset,1,timeline(span,timelines[0],ui)) + (side?path(`M${w/2} 4v${h-7}`,rule):path(`M${inset} ${h+8}h${inner}`,rule)) + group(side?inset+span+gap:inset,side?1:h+23,timeline(span,timelines[1],ui));
      return {title:'Heap ownership at thread exit',desc:'Follow heap H down each timeline. If its owner abandons it first, a late allocation takes H back off the abandoned list. The thread exits without releasing it again. If the key destructor abandons H after the allocation, another thread can adopt it.',height:side?h+2:2*h+25,art,state:{heap:'H',segments:1,abandonFirst:timelines[0],abandonAfter:timelines[1]}};
    });
  };

  // End-of-round snapshots. The main thread freed the job's 64-byte blocks;
  // all eight workers keep their baseline segment, and the last worker is idle.
  function rotation(round) {
    const keep=[], sweep=[], pool=round?[9,10,11,12]:[];
    for(let i=0;i<8;i++) {
      const live=i+1, spare=i<round?Array.from({length:4},(_,j)=>9+4*i+j):[];
      keep.push({worker:live,live,spare}); sweep.push({worker:live,live,spare:[]});
    }
    return {round,lastWorker:round||null,mappedOff:8+4*round,mappedOn:8+pool.length,
      noSweep:{workers:keep,pool:[]},withSweep:{workers:sweep,pool},
      lastJob:round?{worker:round,withoutSweep:keep[round-1].spare,withSweep:pool,source:round===1?'new mapping':'shared pool',freedBy:'main'}:null};
  }
  function workerBoard(w,s,ui) {
    const compact=w<480, margin=4, gutter=compact?12:30, labels=compact?30:48;
    const half=(w-2*margin-labels-gutter)/2, left=margin+labels, right=left+half+gutter;
    const liveX=compact?1:8, spareX=compact?38:55, usable=half-spareX-2;
    const pitch=Math.min(42,usable/4), tw=pitch*(compact?.82:.86), th=15, sy=99, dy=26, poolY=sy+8*dy+14;
    const box=(x,y,id,owner,fill,stroke)=>rect(x,y-th/2,tw,th,fill,stroke,`data-segment="${id}" data-owner="${owner}"`);
    let art='';
    for (const [x,name,count] of [[left,'No sweep',s.mappedOff],[right,compact?'Idle sweep':'Sweep on idle',s.mappedOn]]) {
      art+=label(x,20,name,{size:compact?17:19})+label(x,42,`${count} mapped`,{size:16,fill:x===left?rust:accent});
      art+=path(`M${x} 55h${half}`,rule)+label(x+liveX,78,'Live',{size:14,fill:muted})+label(x+spareX,78,x===left?(compact?'Private':'Private spares'):(compact?'Reuse':'Pool reuse'),{size:14,fill:muted});
    }
    s.noSweep.workers.forEach(({worker,live,spare},i)=>{
      const y=sy+dy*i, who=`W${worker}`;
      art+=label(margin,y+5,who,{size:14,code:true,fill:worker===s.lastWorker?accent:ink});
      for(const x of [left,right]) art+=box(x+liveX,y,live,who,ink,ink);
      spare.forEach((id,j)=>{art+=box(left+spareX+j*pitch,y,id,who,ui.hatch,rust);});
    });
    art+=path(`M${margin} ${poolY-21}H${w-margin}`,rule)+label(margin,poolY+5,'Pool',{size:14})+label(left+spareX,poolY+5,'—',{size:16,fill:muted});
    if(s.round) {
      const x=right+spareX, y=sy+dy*(s.round-1), dest=x+2*pitch;
      // The paired routes connect only the four job segments, never the live segment.
      art+=label(x,y+5,'×4',{size:14,code:true,fill:accent});
      art+=ui.arrow(`M${x+21} ${y}H${dest+4}V${poolY-th/2-3}`);
      if(s.round>1) art+=ui.arrow(`M${dest+12} ${poolY-th/2-3}V${y-8}H${x+21}`);
      art+=`<g data-job-travel="${y-poolY}">${s.withSweep.pool.map((id,j)=>box(x+j*pitch,poolY,id,'shared pool',accent,accent)).join('')}</g>`;
    } else art+=label(right+spareX,poolY+5,'—',{size:16,fill:muted});
    return {art,height:poolY+17};
  }
  figures['1.6'] = ctx => {
    const ui=surface(ctx), slider=document.createElement('input'), labelEl=document.createElement('label');
    slider.type='range'; slider.min='0'; slider.max='8'; slider.step='1'; slider.value='5'; slider.dataset.act='round';
    slider.style.cssText='accent-color:var(--accent);width:clamp(7rem,27vw,16rem);max-width:60%;min-height:40px;margin:0';
    labelEl.style.cssText='display:flex;align-items:center;gap:12px;font-size:15px;color:var(--ink)';
    labelEl.append('Heavy round',slider); ctx.controls.append(labelEl);
    let previous=Number(slider.value);
    slider.addEventListener('input',()=>{
      const round=Number(slider.value), forward=round===previous+1;
      previous=round;
      ui.draw();
      // Scrubbing or going backwards selects a snapshot. A single forward step
      // traces the same quartet, not an extra copy of the mapped segments.
      const job=ctx.stage.querySelector('[data-job-travel]');
      if(!forward || !job || matchMedia('(prefers-reduced-motion: reduce)').matches) return;
      const atWorker=`translateY(${job.dataset.jobTravel}px)`;
      job.animate(round===1 ? [{transform:atWorker},{transform:'none'}] :
        [{transform:'none'},{transform:atWorker,offset:.42},{transform:atWorker,offset:.55},{transform:'none'}],
        {duration:round===1?250:450,easing:'ease-in-out'});
    });
    ui.mount(w=>{
      const s=rotation(Number(slider.value));
      slider.setAttribute('aria-valuetext',s.round?`Round ${s.round} of 8, worker ${s.lastWorker}`:'Before the first round');
      return {title:'Private spare segments and shared pooled segments',desc:`Illustrated rotation after ${s.round} heavy rounds. Each worker keeps one live segment. Each job fills four more segments of 64-byte blocks, freed by the main thread. Without a sweep the idle worker keeps those segments. Sweeping returns all four to the shared pool for the next heavy worker. The two allocators have mapped ${s.mappedOff} and ${s.mappedOn} segments respectively.`,...workerBoard(w,s,ui),state:s};
    });
  };
})();
