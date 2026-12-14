/* Chapter 1, stock Lean 64-bit ABI. Addresses are illustrative and byte-aligned. */
(() => {
  'use strict';
  const figures = window.CH1 || (window.CH1 = {});
  const ns = 'http://www.w3.org/2000/svg';
  const color = key => `var(--${key})`;
  const mono = 'var(--mono, ui-monospace), monospace';
  const sans = 'var(--sans, system-ui), sans-serif';

  function add(p, name, attrs, value) {
    const n = p.ownerDocument.createElementNS(ns, name);
    for (const [k, v] of Object.entries(attrs)) n.setAttribute(k, v);
    if (value !== undefined) n.textContent = value;
    p.append(n);
    return n;
  }
  const group = (p, attrs) => add(p, 'g', attrs);
  const at = (p, x, y) => group(p, {transform: `translate(${x} ${y})`});
  function text(p, x, y, value, size = 14, tone = 'ink', anchor = 'start', code = false, weight = 450) {
    return add(p, 'text', {x, y, fill: color(tone), 'text-anchor': anchor,
      'font-family': code ? mono : sans, 'font-size': size, 'font-weight': weight}, value);
  }
  function box(p, x, y, w, h, fill, stroke = 'none', rx = 0) {
    return add(p, 'rect', {x, y, width: w, height: h, rx, fill: color(fill), stroke: stroke === 'none' ? stroke : color(stroke)});
  }
  function dot(p, x, y, r, fill, stroke = fill) {
    return add(p, 'circle', {cx: x, cy: y, r, fill: color(fill), stroke: color(stroke), 'stroke-width': 1.7});
  }
  function path(p, d, tone = 'muted', width = 1.4, attrs = {}) {
    return add(p, 'path', {d, fill: 'none', stroke: color(tone), 'stroke-width': width,
      'stroke-linecap': 'round', 'stroke-linejoin': 'round', ...attrs});
  }
  // Open arrowheads keep connections visible in both palettes, without document-global marker IDs.
  function arrow(p, points, tone, from, to) {
    const g = group(p, {'data-from': from, 'data-to': to});
    const [x, y] = points.at(-1), [px, py] = points.at(-2);
    const a = Math.atan2(y - py, x - px), dx = 6 * Math.cos(a), dy = 6 * Math.sin(a);
    path(g, 'M' + points.map(q => q.join(' ')).join(' L'), tone, 1.8);
    path(g, `M${x-dx-dy*.57} ${y-dy+dx*.57} L${x} ${y} L${x-dx+dy*.57} ${y-dy-dx*.57}`, tone, 1.8);
    return g;
  }
  function scene(ctx, w, h, title, description) {
    ctx.stage.replaceChildren();
    const svg = add(ctx.stage, 'svg', {class: 'bb-plate', width: w, height: h,
      viewBox: `0 0 ${w} ${h}`, role: 'img', 'aria-label': `${title}. ${description}`});
    add(svg, 'title', {}, title);
    add(svg, 'desc', {}, description);
    return svg;
  }
  function fit(ctx, draw) {
    // SVG coordinates are CSS pixels of the *content box*. The shell adds padding.
    let width;
    const resize = raw => {
      if (raw <= 0) return;
      const w = Math.min(960, Math.floor(raw));
      if (w !== width) { width = w; draw(w); }
    };
    const css = getComputedStyle(ctx.stage);
    resize(ctx.stage.clientWidth - parseFloat(css.paddingLeft) - parseFloat(css.paddingRight));
    new ResizeObserver(([entry]) => {
      // Width changes may change the stage height. Commit outside the observer delivery.
      const next = entry.contentRect.width;
      if (next > 0 && Math.min(960, Math.floor(next)) !== width) requestAnimationFrame(() => resize(next));
    }).observe(ctx.stage);
    return () => { if (width) draw(width); };
  }
  const state = (ctx, value) => { ctx.host.dataset.state = JSON.stringify(value); };

  // 1.1. One register word on the left; three equally wide memory words per cell on the right.
  const cells = [
    {id: 'A', address: '0x1000', head: '0x3', tail: '0x1018'},
    {id: 'B', address: '0x1018', head: '0x5', tail: '0x1'},
  ];
  function taggedWord(p, w) {
    text(p, 0, 17, '64-bit tagged word', 16, 'ink', 'start', false, 650);
    text(p, 1, 61, '1', 32, 'ink', 'start', true);
    arrow(p, [[34, 50], [83, 50]], 'muted', '1', '0x3');
    text(p, 96, 61, '0x3', 32, 'rust', 'start', true, 600);
    text(p, 0, 83, 'Nat', 13, 'muted');
    text(p, 96, 83, 'lean_box(1)', 13, 'muted', 'start', true);

    const y = 117, bit = Math.min(30, (w - 68) / 4), hi = w - 4 * bit;
    const bits = group(p, {'data-word': 'immediate', 'data-value': '0x3'});
    box(bits, 0, y, w, 33, 'paper', 'rule');
    text(bits, hi/2, y-8, '63 … 4', 12, 'muted', 'middle', true);
    text(bits, hi/2, y+22, '0 ⋯ 0', 17, 'ink', 'middle', true);
    for (let i = 0; i < 4; ++i) {
      const x = hi + i * bit, n = 3 - i;
      const b = group(bits, {'data-bit': n, 'data-value': (3 >> n) & 1});
      if (!n) box(b, x, y, bit, 33, 'rust');
      else path(b, `M${x} ${y}v33`, 'rule', 1);
      text(b, x+bit/2, y-8, n, 12, 'muted', 'middle', true);
      text(b, x+bit/2, y+22, (3 >> n) & 1, 18, n ? 'ink' : 'paper', 'middle', true, n ? 450 : 700);
    }
    text(bits, 1, y+56, '63-bit payload', 13, 'muted');
    path(bits, `M${w-bit/2} ${y+34}v9`, 'rust');
    text(bits, w, y+56, 'tag = 1', 13, 'rust', 'end', true, 600);
  }
  // Boundary example, outside the twoFrom 1 graph. On a phone it follows the heap.
  function promotedNat(p, w, top) {
    path(p, `M0 ${top}H${w}`, 'rule', 1);
    const right = w - 1;
    text(p, 0, top+26, '2⁶³ − 1', 18, 'ink', 'start', true);
    text(p, right, top+26, '2⁶³', 18, 'ink', 'end', true);
    arrow(p, [[87, top+20], [right-47, top+20]], 'muted', 'max-small-nat', 'promoted-nat');
    text(p, (87+right-47)/2, top+14, 'succ', 12, 'muted', 'middle', true);
    text(p, 0, top+47, 'max small Nat', 13, 'muted');
    text(p, right, top+47, 'heap MPZ', 13, 'accent', 'end');
  }
  function consHeap(p, w) {
    const x = 22, col = (w-x-1)/3, h = 76;
    text(p, 0, 17, 'twoFrom 1', 17, 'ink', 'start', true, 650);
    const root = group(p, {'data-root': 'return', 'data-value': cells[0].address});
    text(root, 15, 48, 'return 0x1000', 15, 'accent', 'start', true, 600);
    text(root, w-1, 48, 'bit 0 = 0', 13, 'muted', 'end', true);
    dot(root, 5, 43, 3, 'accent');
    const rows = [86, 207];
    arrow(p, [[5, 46], [5, rows[0]+h/2], [x-2, rows[0]+h/2]], 'accent', 'return', 'A');
    arrow(p, [[x+2.5*col, rows[0]+h], [x+2.5*col, 178], [5, 178], [5, rows[1]+h/2], [x-2, rows[1]+h/2]], 'accent', 'A.tail', 'B');
    cells.forEach(({id, address, head, tail}, i) => {
      const g = group(p, {'data-cell': id, 'data-address': address, 'data-bytes': 24});
      const y = rows[i];
      text(g, x, y-8, `${id}  ${address}`, 14, 'ink', 'start', true, 600);
      text(g, w-1, y-8, '24 bytes', 13, 'muted', 'end');
      box(g, x, y, 3*col, h, 'paper', 'muted');
      const data = [
        ['header', 'cons', 'tag 1', '0x0102001800000001'],
        ['head', head, `Nat ${i+1}`, head],
        ['tail', tail, i ? 'List.nil' : 'pointer', tail],
      ];
      data.forEach(([name, value, kind, raw], j) => {
        const f = group(g, {'data-word': `${id}.${name}`, 'data-value': raw, 'data-offset': j*8});
        const left = x+j*col, mid = left+col/2;
        if (j === 0) box(f, left+.7, y+.7, col-1.4, h-1.4, 'panel');
        if (j) path(f, `M${left} ${y}v${h}`, j===1?'muted':'rule', 1);
        text(f, mid, y+17, name, 13, 'muted', 'middle');
        const tone = j===0?'ink':j===2 && !i?'accent':'rust';
        text(f, mid, y+43, value, col < 85 ? 16 : 20, tone, 'middle', true, 600);
        text(f, mid, y+64, kind, 13, 'muted', 'middle');
      });
    });
    const y = rows[1]+h+6;
    path(p, `M${x+col+2} ${y}v4H${w-3}v-4`, 'muted', 1);
    text(p, x+2*col, y+22, 'payload · 16 bytes', 13, 'muted', 'middle');
  }
  figures['1.1'] = ctx => {
    state(ctx, {wordBits:64, immediate:{nat:1, word:'0x3', tag:1}, returned:cells[0].address,
      cells:cells.map(c => ({...c, bytes:24})), nil:'0x1', maxSmallNat:'9223372036854775807'});
    fit(ctx, w => {
      const split = w >= 580, pad = w >= 580 ? 14 : 7;
      const inner = w-2*pad, left = Math.min(285, Math.floor(inner*.35));
      const svg = scene(ctx, w, split ? 339 : 595, 'Tagged words and twoFrom 1',
        'Nat 1 is encoded as 0x3 with bit 0 set. The returned aligned pointer leads to A. A and B are each 24 bytes: an 8-byte header, head, and tail. A contains 0x3 and a pointer to B; B contains 0x5 and List.nil, the immediate 0x1. The successor of the largest small Nat is a heap MPZ.');
      if (split) {
        const word = at(svg,pad,9);
        taggedWord(word,left);
        promotedNat(word,left,222);
        path(svg, `M${pad+left+16} 15V319`, 'rule', 1);
        consHeap(at(svg,pad+left+32,9), inner-left-32);
      } else {
        taggedWord(at(svg,pad,6), inner);
        path(svg, `M${pad} 198h${inner}`, 'rule', 1);
        consHeap(at(svg,pad,210), inner);
        promotedNat(at(svg,pad,0), inner, 535);
      }
    });
  };

  // 1.2. One ordered, broken signed axis. Persistent is a point on it; freed is not.
  const S = -0x70000000, D = -0x60000000;
  const regimes = {
    untouched: ['rc ≤ S', 'no updates'], shoulder: ['sticky shoulder', 'retain −1'],
    liveMT: ['live MT', 'atomic ±1'], persistent: ['persistent', 'never freed'], positiveST: ['positive ST', 'plain ±1'],
  };
  function regime(p, name, x, y, anchor='middle') {
    const g=group(p,{'data-region':name}), [title, note]=regimes[name];
    text(g,x,y,title,15,'ink',anchor,false,640);
    text(g,x,y+19,note,13,'muted',anchor);
  }
  function threshold(p, x, y) {
    const pin=group(p,{'data-threshold':'S','data-value':S});
    add(pin,'title',{},'S · LEAN_RC_STICKY · 0x90000000');
    add(pin,'path',{d:`M${x} ${y-7}l7 7 -7 7 -7 -7Z`,fill:color('rust')});
  }
  function axisWide(p, w) {
    const l = 12, r = w-12, pos = f => l + f*(r-l);
    const s = pos(.18), s1=s+19, d=pos(.414), m=pos(.658), z=pos(.757), u=pos(.856), y=96;
    const stroke = (a,b,tone,width=5) => path(p,`M${a} ${y}H${b}`,tone,width);
    const tick = (x, label, tone='ink') => {
      path(p, `M${x} ${y-6}v12`, tone);
      text(p,x,y+26,label,14,tone,'middle',true,600);
    };
    const cut = x => {
      box(p,x-7,y-7,14,14,'panel');
      path(p,`M${x-6} ${y+5}l5 -10m0 10l5 -10`,'muted');
    };
    text(p,l,17,'m_rc · signed 32-bit',15,'ink','start',true,600);
    stroke(l,r,'muted',1.5);
    stroke(l,s,'rust',7); stroke(s1,d,'rust',3); stroke(d+8,m,'accent'); stroke(u,r,'ink');
    cut(pos(.299)); cut(pos(.535));
    regime(p,'untouched',(l+s)/2,52);
    regime(p,'shoulder',(s1+d)/2,52);
    regime(p,'liveMT',(d+m)/2,52);
    regime(p,'persistent',z,52);
    regime(p,'positiveST',(u+r)/2,52);
    tick(s1,'S+1','rust'); tick(d,'D','rust'); tick(m,'−1','accent'); tick(u,'+1');
    threshold(p,s,y);
    text(p,s-5,y-11,'S',14,'rust','end',true,700);
    dot(p,z,y,5,'paper','ink');
    text(p,z,y+26,'0',14,'ink','middle',true,650);
    const sticky = group(p, {'data-region':'sticky'});
    path(sticky,`M${l} ${y+42}v7H${d}v-7`,'rust');
    text(sticky,(l+d)/2,y+71,'sticky · never freed',15,'rust','middle',false,630);
    text(sticky,(l+d)/2,y+91,'release ignored',13,'muted','middle');
    // The two release routes start at the one-owner ticks, not at zero.
    const fork = group(p, {'data-region':'freed','data-on-axis':'false'}), lane=y+46;
    path(fork,`M${m} ${y+32}V${lane}H${u}V${y+32}`,'accent');
    arrow(fork,[[z,lane],[z,lane+20]],'accent','last-release','freed');
    text(fork,z+10,lane+14,'last release',13,'muted');
    text(fork,z,lane+41,'freed · no header',15,'ink','middle',false,630);
  }
  function axisNarrow(p, w) {
    const x=Math.max(96,Math.round(w*.35)), right=w-7;
    text(p,7,19,'m_rc · signed 32-bit',15,'ink','start',true,600);
    const seg = (a,b,tone,sw) => path(p,`M${x} ${a}V${b}`,tone,sw);
    const tick = (y,label,tone='ink',left=false) => {
      path(p,`M${x-5} ${y}h10`,tone);
      text(p,x+(left?-10:10),y+5,label,14,tone,left?'end':'start',true,600);
    };
    const cut = y => {
      box(p,x-6,y-6,12,12,'panel');
      path(p,`M${x-5} ${y}l10 -5m-10 10l10 -5`,'muted');
    };
    seg(41,366,'muted',1.4); seg(41,81,'ink',5); seg(153,246,'accent',5);
    seg(252,303,'rust',3); seg(316,366,'rust',7);
    cut(219); cut(280);
    regime(p,'positiveST',x+14,48,'start');
    tick(81,'+1'); tick(153,'−1','accent');
    dot(p,x,117,5,'paper','ink'); text(p,x+11,122,'0',14,'ink','start',true,600);
    regime(p,'persistent',x+32,114,'start');
    const fork = group(p,{'data-region':'freed','data-on-axis':'false'});
    path(fork,`M${x-6} 81H${x-19}V153H${x-6}`,'accent');
    arrow(fork,[[x-19,117],[x-33,117]],'accent','last-release','freed');
    text(fork,x-39,121,'freed',15,'ink','end',false,630);
    text(fork,x-39,140,'no header',12,'muted','end');
    text(fork,x-9,74,'last release',13,'muted','end');
    regime(p,'liveMT',x+14,183,'start');
    tick(252,'D','rust',true); tick(303,'S+1','rust',true);
    threshold(p,x,316);
    text(p,x-10,326,'S',14,'rust','end',true,700);
    regime(p,'shoulder',x+15,264,'start');
    regime(p,'untouched',x+15,341,'start');
    const bracket=group(p,{'data-region':'sticky'});
    path(bracket,`M${right-10} 252h7V366h-7`, 'rust');
    text(bracket,right-3,389,'sticky · never freed',15,'rust','end',false,630);
    text(bracket,right-3,407,'release ignored',13,'muted','end');
  }
  figures['1.2'] = ctx => {
    state(ctx,{field:'m_rc',signedBits:32,S,D,regions:{untouched:[-2147483648,S],
      shoulder:[S+1,D],liveMT:[D+1,-1],persistent:0,positiveST:[1,2147483647]},freedOnAxis:false});
    fit(ctx,w => {
      const wide=w>=605;
      const svg=scene(ctx,w,wide?204:421,'Signed reference count',
        'Positive ordinary counts are single-threaded; zero is persistent. Live negative multi-threaded counts use atomic updates. A last release from +1 or −1 frees the object, leaving no header. The sticky band never frees: from S+1 through D retains still subtract one; at S and below neither fresh retain nor release changes the count. S is 0x90000000; D is 0xa0000000.');
      if (wide) axisWide(svg,w);
      else {
        const inner=Math.min(w,350);
        axisNarrow(at(svg,(w-inner)/2,0),inner);
      }
    });
  };

  // 1.3. Both drawings are post-return snapshots of the same call, not steps in a trace.
  const originals = ['0x1000','0x1018','0x1030'];
  const copies = ['0x2000','0x2018','0x2030'];
  const input = [1,2,3], output = [2,3,4];
  function spine(p, w, compact, root, addresses, values, reused) {
    const tone=root==='alias'?'muted':'accent';
    const lane=group(p,{'data-spine':root}), left=compact?3:94, gap=compact?13:30;
    const y=compact?34:5, h=38, mid=y+h/2;
    const cw=(w-left-3*gap-(compact?27:39))/3;
    const x = i => left+i*(cw+gap);
    const source = group(lane,{'data-root':root});
    if (compact) {
      text(source,left,14,root==='alias'?'held alias':'result',14,tone,'start',false,650);
      arrow(source,[[x(0)+cw/2,19],[x(0)+cw/2,y-2]],tone,root,addresses[0]);
    } else {
      text(source,1,mid+5,root==='alias'?'held alias':'result',14,tone,'start',false,650);
      arrow(source,[[root==='alias'?69:47,mid],[left-2,mid]],tone,root,addresses[0]);
    }
    values.forEach((n,i) => {
      const cell=group(lane,{'data-cell':addresses[i],'data-address':addresses[i],
        'data-head':n,'data-tail':addresses[i+1]||'nil','data-storage':addresses===copies?'new':'original'});
      box(cell,x(i),y,cw,h,'paper',tone,3);
      const midX=x(i)+cw/2;
      if (reused) {
        text(cell,midX-14,mid+5,input[i],15,'muted','middle',true);
        path(cell,`M${midX-5} ${mid}h10m-4 -3l4 3 -4 3`,'muted',1.25);
        text(cell,midX+15,mid+7,n,21,tone,'middle',true,650);
      } else text(cell,midX,mid+7,n,21,root==='alias'?'ink':tone,'middle',true,650);
      text(cell,midX,y+h+20,addresses[i],compact?12:14,'muted','middle',true);
      arrow(lane,[[x(i)+cw,mid],[x(i+1)-2,mid]],tone,addresses[i],addresses[i+1]||'nil');
    });
    text(lane,x(3)+1,mid+5,'nil',14,'muted','start',true);
  }
  figures['1.3'] = ctx => {
    let alias=false;
    const model=() => {
      const resultAddresses=alias?copies:originals;
      return {alias,allocations:alias?3:0,input,originalAddresses:originals,originalHeads:alias?input:output,
        result:output,resultAddresses,roots:{alias:alias?originals[0]:null,result:resultAddresses[0]}};
    };
    const button=ctx.action('alias','Hold second root',()=>{alias=!alias; sync(); redraw();});
    button.dataset.act='alias';
    const sync=()=>{button.setAttribute('aria-pressed',String(alias)); state(ctx,model());};
    sync();
    const redraw=fit(ctx,w => {
      const {allocations,resultAddresses}=model();
      const compact=w<460, pad=compact?5:12, inner=w-2*pad;
      const hRow=compact?99:71;
      const start=compact?74:54;
      const desc=alias?'The alias retains [1, 2, 3] at the original addresses. The result points to [2, 3, 4] in three newly allocated cells.':'The result points to the same three cells. Their heads change from 1, 2, 3 to 2, 3, 4 with no allocation.';
      const svg=scene(ctx,w,start+hRow+(alias?hRow+10:0)+5,'bump [1, 2, 3]',desc);
      text(svg,pad,25,'bump [1, 2, 3]',compact?18:20,'ink','start',true,600);
      const ownership=alias?'shared root':'unique root';
      const note=text(svg,compact?pad:w-pad,compact?48:24,`${ownership} · ${allocations} allocations`,14,
        alias?'rust':'accent',compact?'start':'end',false,650);
      note.dataset.allocations=allocations;
      path(svg,`M${pad} ${start-14}h${inner}`,'rule',1);
      if (alias) spine(at(svg,pad,start),inner,compact,'alias',originals,input,false);
      spine(at(svg,pad,start+(alias?hRow+10:0)),inner,compact,'result',resultAddresses,output,!alias);
    });
  };
})();
