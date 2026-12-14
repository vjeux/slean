/* Pointer-free storage, the cache and normal proof reuse. These drawings operate on illustrative labels and counts, not on a file, a theorem or a network service. */
(()=>{
  'use strict';
  const {el,label,rect,line,arrow,pill,fig,col}=window.BookPlate;
  const blue='accent',red='rust',grey='muted';
  const head=(s,w,t)=>label(s,w/2,23,t,w<500?15:18,'ink','middle');
  const foot=(s,w,y,t)=>label(s,w/2,y,t,w<500?12:13,grey,'middle');
  fig('8.6','Four pointer-free rows for Nat.add',null,(s,w)=>{
    head(s,w,'From a compacted Name to four object rows');
    const rows=[['0','“Nat”',4,'249 · Nat','—'],['1','Nat',2,'1 · 2 fields','imm 1, #0'],['2','“add”',4,'249 · add','—'],['3','Nat.add',2,'1 · 2 fields','#1, #2']];
    const xs=[11,w*.30,w*.53,w*.77], widths=[xs[1]-xs[0],xs[2]-xs[1],xs[3]-xs[2],w-10-xs[3]];
    ['Object','Length / formula','Body','References'].forEach((v,j)=>label(s,xs[j]+1,53,v,Math.min(13,(widths[j]-4)/(.60*v.length)),grey));
    rows.forEach(([n,name,bytes,body,refs],i)=>{const y=66+43*i,term=i%2===1;line(s,10,y-2,w-10,y-2);label(s,xs[0]+1,y+19,`#${n} ${name}`,w<470?12:15,'ink','start',true,{'data-store-row':n});label(s,xs[1]+1,y+12,`${bytes} B`,13,blue,'start',true);label(s,xs[1]+1,y+29,term?'derive hash':'literal',w<470?10.8:12,term?red:grey);label(s,xs[2]+1,y+19,body,w<470?11:14,'ink');label(s,xs[3]+1,y+19,refs,w<470?11:14,grey,'start',false,{'data-store-refs':refs})});
    line(s,10,236,w-10,236);foot(s,w,265,'Body bytes: 4 + 2 + 4 + 2 = 12');foot(s,w,283,'Two 8-byte hashes are derived from their children.');return 301;
  });
  fig('8.7','Object numbers in a base store and its delta',null,(s,w)=>{
    const base=38750305, delta=124487861, total=base+delta, x=12, W=w-24, B=W*base/total;
    head(s,w,'A base remains part of the object number space');
    rect(s,x,59,B,42,blue,'paper',{'data-base-objects':base});rect(s,x+B,59,W-B,42,red,'paper',{'data-delta-objects':delta});label(s,x+B/2,84,'Base',13,'paper','middle');label(s,x+(W+B)/2,84,'Delta',14,'paper','middle');
    label(s,12,121,'0',12,grey);label(s,w-12,121,'163,238,166 objects',12,grey,'end');
    const rs=[['Lean core','38,750,305','37 blocks','12,770 parts',blue],['Mathlib additions','124,487,861','119 blocks','55,625 parts with base',red]];
    rs.forEach(([name,count,n,parts,t],i)=>{let y=149+i*59;rect(s,12,y,5,40,t,'none');label(s,26,y+13,name,14,t);label(s,w-12,y+13,count,14,t,'end',true);label(s,26,y+34,parts,13,grey);label(s,w-12,y+34,n,13,grey,'end')});
    foot(s,w,287,'A delta needs the exact base ID and object count.');return 307;
  });
  fig('8.8','Aligned and packed containers for the same four sections',null,(s,w)=>{
    const P=4096,B=1024,bytes=4*B,full=P*4+B,pack=100+4*24+bytes,W=w-24,X=n=>12+W*n/full;
    head(s,w,'Four illustrative 1 KiB sections');
    const strip=(name,top,header,offsets,len)=>{label(s,12,top-9,name,14,'ink');rect(s,12,top,W*len/full,32,'panel','strong-rule');rect(s,12,top,W*header/full,32,grey,'none',{'data-container-header':header});offsets.forEach((at,i)=>rect(s,X(at),top,W*B/full,32,i%2?red:blue,'paper',{'data-container':name,'data-section-start':at}));label(s,12,top+52,`Header + table: ${header.toLocaleString('en-US')} B`,12,grey);label(s,w-12,top+52,`${len.toLocaleString('en-US')} B total`,12,grey,'end');};
    strip('Aligned',70,P,[P,2*P,3*P,4*P],full);strip('Packed',172,196,[196,196+B,196+2*B,196+3*B],pack);
    let y=265;rect(s,12,y-10,10,11,grey,'none');label(s,29,y,'Header / table',12,grey);rect(s,w*.47,y-10,10,11,'panel','strong-rule');label(s,w*.47+17,y,'Alignment gap',12,grey);foot(s,w,y+33,'Four 24-byte entries + 100 fixed bytes = 196 B.');return y+52;
  });
  fig('8.9','One cold fill and later reads of a local module cache',{kind:'toggle',label:'Use a warm region cache'},(s,w,warm)=>{
    head(s,w,warm?'Warm · a complete cache entry':'Cold · no cache entry yet');
    const W=w-28;label(s,14,48,warm?'Local regions · existing module ID':'Source: .store.slean → cache by module ID',13,grey);rect(s,14,61,W,53,'paper','strong-rule');
    if(!warm){const parts=['Decode','Re-compact','Write parts'];parts.forEach((n,i)=>{let width=W/3,x=14+width*(i+.5);pill(s,x,88,width-8,n,i===2?blue:red,false,w<470?11:13,{'data-cache-fill':n})});}
    else {const sw=Math.min(42,(W-14)/7);for(let i=0;i<5;i++)rect(s,w/2-2.5*sw+i*sw,75,sw-2,26,blue,'none',{'data-shared-page':i});}
    arrow(s,w/2,117,w/2,155,warm?blue:red);pill(s,w/2,176,180,warm?'Map existing regions':'Write, then map',warm?blue:red,false,13,{'data-cache-reader':0});
    foot(s,w,222,'Measured: one process importing Lean');label(s,w/2,250,warm?'0.70 s · 1.4 GB peak':'7.92 s · 6.5 GB peak',16,warm?blue:red,'middle',true);return 273;
  });
  fig('8.10','Verifying a downloaded payload and installing it in either mode',null,(s,w)=>{
    head(s,w,'From a selected index entry to a package');const x=w/2, cw=Math.min(260,w-30);
    ['Pinned packages → index entry','File size and BLAKE3-256 match'].forEach((n,i)=>{const y=63+52*i;pill(s,x,y,cw,n,i?red:blue,false,w<470?11.8:13,{'data-fetch-check':i});if(!i)arrow(s,x,y+16,x,y+35,grey)});
    const left=w*.26,right=w*.74, box=Math.min(180,w*.44);arrow(s,x,132,left,166);arrow(s,x,132,right,166,red);pill(s,left,186,box,'Hydrate parts',blue);pill(s,right,186,box,'Keep store',red);label(s,left,224,'Per-package regions',w<470?11.5:14,blue,'middle');label(s,right,224,'.store.slean',13,red,'middle',true);
    foot(s,w,266,'In both modes: unpack missing Lake support files.');foot(s,w,286,'Then Lake compares the traces with the sources.');return 307;
  });
  fig('8.11','Normal proof-cache hit versus fallback to elaboration',{kind:'toggle',label:'Use a changed definition'},(s,w,changed)=>{
    head(s,w,'Same statement, syntax and scope key');
    const narrow=w<520, main=w*.34, side=w*.81, mw=Math.min(245,w*.60), sw=Math.min(150,w*.3);
    const steps=['Entry and checksum','Check shape; realize names','Instantiate; deprecation check','Scratch kernel check','Add needed aux. theorems','Replay module uses','Constants and hit registration'];
    const gateAt=i=>49+37*i;
    steps.forEach((n,i)=>{const y=gateAt(i),active=!changed||i<=3;rect(s,main-mw/2,y,mw,26,'paper',active?(changed&&i===3?red:blue):'rule',{'data-cache-gate':i+1,'data-on-path':active?1:0});label(s,main,y+17,`${i+1}. ${n}`,narrow?10.7:13,active?'ink':grey,'middle');if(i<steps.length-1&&(!changed||i<3))arrow(s,main,y+27,main,y+36)});
    const outY=gateAt(7)+22;
    if(changed){arrow(s,main+mw/2,gateAt(3)+13,side,gateAt(3)+38,red);pill(s,side,gateAt(3)+62,sw,narrow?'Elaborate':'Elaborate proof',red,false,narrow?11:13,{'data-proof-fallback':'yes'});line(s,side,gateAt(3)+78,side,outY,'rust');arrow(s,side,outY,main+mw/2+2,outY,red)}else{arrow(s,main,gateAt(6)+27,main,outY-16)}
    pill(s,main,outY,mw,'Declaration check',blue,true,13,{'data-real-check':'yes'});
    foot(s,w,outY+45,changed?'Here the old term no longer has the required type.':'The cached term still has to prove the statement.');return outY+65;
  });
})();
