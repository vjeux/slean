/* Diagrams of ordinary compiler-produced values. No file input, mutation, decoding, network requests or executable artifacts. */
(()=>{
  'use strict';
  const {el,label,rect,line,arrow,pill,fig,col}=window.BookPlate;
  const blue='accent',rust='rust',grey='muted';
  const head=(s,w,t)=>label(s,w/2,23,t,w<490?15:18,'ink','middle');
  const note=(s,w,y,t)=>label(s,w/2,y,t,w<490?12:14,grey,'middle');
  const cx=(s,x,y,r,c,attrs={})=>el(s,'circle',{cx:x,cy:y,r,fill:col(c),...attrs});
  const buf=[['Header',0,88,grey],['Root',88,8,rust],['“Nat”',96,40,blue],['Nat',136,32,grey],['“add”',168,40,blue],['Nat.add',208,32,rust]];
  // Keep the true byte scale; put labels for the small root slot in the key rather than widening it.
  fig('8.1','The name Nat.add as a 240-byte compacted region',null,(s,w)=>{
    head(s,w,'One Name · 240 bytes');
    const x=o=>12+(w-24)*o/240,mid=i=>x(buf[i][1]+buf[i][2]/2), top=91;
    for(const [i,[name,start,n,t]] of buf.entries()){
      rect(s,x(start),top,x(n)-x(0),29,t,'paper',{'data-region-block':name,'data-start':start,'data-bytes':n});
      if(n>8)label(s,mid(i),top+19,name,Math.min(13,(x(n)-x(0))/(name.length*.7+1)),'paper','middle');
    }
    const edge=(i,j,y,t)=>{const a=mid(i),b=mid(j);el(s,'path',{d:`M${a} ${top} V${y} H${b}`,stroke:col(t),fill:'none','stroke-width':1.5,'data-object-edge':`${i}:${j}`});arrow(s,b,y,b,top-2,t)};
    edge(1,5,38,rust);edge(5,3,52,blue);edge(5,4,65,blue);edge(3,2,75,grey);
    const firstY=148,cols=w<520?1:2,W=(w-24)/cols;
    buf.forEach(([name,start,n,t],i)=>{const x0=12+(i%cols)*W,y=firstY+Math.floor(i/cols)*26;rect(s,x0,y-9,9,9,t,'none');label(s,x0+16,y,`${start}–${start+n}  ${name} · ${n} B`,13,'ink','start',true)});
    let y=firstY+Math.ceil(6/cols)*26+11;
    ['Both Name.str: rc 0 · prefix, string and cached hash','Nat hash: 11,442,535,297,760,353,691','Nat.add hash: 17,073,733,886,952,259,026','Strings: size 4 · capacity 4 · length 3'].forEach(t=>{note(s,w,y,t);y+=20});return y+3;
  });
  fig('8.2','Reading the same unmodified Name from two placements',{kind:'toggle',label:'Use a different base address'},(s,w,moved)=>{
    head(s,w,moved?'Private buffer at another address':'Mapping at the preferred address');
    const W=w-24,x=12, yA=62,yB=moved?154:96;
    label(s,x,yA-9,'Stored references',13,grey);rect(s,x,yA,W,25,'paper','strong-rule');
    const refs=['Root','String','Prefix','String'];
    refs.forEach((t,i)=>{const xx=x+(i+.5)*W/4;cx(s,xx,yA+12,5,blue,{'data-source-word':i});if(moved){arrow(s,xx,yA+25,xx,yB-17,i?blue:rust);pill(s,xx,yB,Math.min(W/4-5,81),t,i?blue:rust,false,12,{'data-translated':i?'field':'result'})}});
    const y=moved?202:141;label(s,12,y,'Returned root',13,rust);label(s,w-12,y,moved?'Translated in a local variable':'Used at the stored address',13,'ink','end');
    label(s,12,y+28,'Object fields',13,blue);label(s,w-12,y+28,moved?'3 non-immediate fields adjusted':'No field adjustment',13,'ink','end');
    note(s,w,y+61,moved?'Root result: 0x7F3A200000D0':'Root result: 0x55F0F8A500D0');note(s,w,y+81,'The file on disk is unchanged.');return y+100;
  });
  // Separate getting a byte view from following pointers; a checksum is not a type checker.
  fig('8.3','Checks on local stock, validated region and native store reads',null,(s,w)=>{
    head(s,w,'From file bytes to a usable module');
    const rows=[['Stock lean · local v2 region',['Header','Place bytes','Use root'],grey],['Stock Lake · downloaded artifact',['Download','64-bit hash','Local import'],grey],['slean · data region',['Header','Place bytes','Walk or record','Use root'],blue],['slean · native store',['Decode data','Re-compact','Record result','Use region'],rust]];
    const details=['Magic, version, flags; checked builds match the githash.','Compare file bytes with the expected Lake content hash.','Check object starts or reuse the result for this file version.','Expected size and BLAKE3 digest: downloaded stores only.'];
    let y=55;for(const [j,[name,steps,t]] of rows.entries()){label(s,12,y,name,15,t);const cols=steps.length,W=(w-24)/cols;steps.forEach((step,i)=>{const xx=12+(i+.5)*W;rect(s,xx-W*.46,y+9,W*.92,27,'paper',t,{'data-read-lane':name});label(s,xx,y+27,step,Math.min(13,(W*.9-3)/(.57*step.length)),t,'middle');});label(s,12,y+55,details[j],w<480?10.8:13,grey);y+=83;}
    return y-9;
  });
  const starts=[1,6,10,15],objects=['“Nat”','Nat','“add”','Nat.add'];
  fig('8.4','Marking the starts of four valid objects',{kind:'range',label:'Objects walked, then root check',min:0,max:5,init:0},(s,w,n)=>{
    head(s,w,n===5?'Root checked · valid Name':`${n} of 4 objects visited`);note(s,w,47,'Data section: 19 words of 8 bytes');
    const cols=w<480?10:19,W=(w-22)/cols;let h=w<480?2:1;
    for(let i=0;i<19;i++){const k=starts.indexOf(i),x=11+(i%cols)*W,y=65+Math.floor(i/cols)*59,on=k>=0&&k<n;rect(s,x,y,W-2,31,on?blue:'paper',on?blue:'strong-rule',{'data-bit-index':i,'data-bit-value':on?1:0});label(s,x+(W-2)/2,y+20,on?'1':'0',14,on?'paper':grey,'middle',true);label(s,x+(W-2)/2,y+47,String(i),11,grey,'middle',true);}
    let y=74+h*59;for(let i=0;i<4;i++){const on=i<n;cx(s,20,y-3,5,on?blue:'strong-rule',{'data-visited':on});label(s,32,y,objects[i],14,on?blue:grey);label(s,w-12,y,`word ${starts[i]} · byte ${starts[i]*8}`,13,'ink','end',true);y+=25;}
    const targets=n===2?[1]:n===4?[6,10]:n===5?[15]:[];
    if(targets.length){
      const two=targets.length===2, left=w*.24, right=w*.76, trunk=w*.49, boxW=Math.min(128,w*.38), targetW=Math.min(112,w*.29), yc=y+(two?31:12);
      pill(s,left,yc,boxW,n===5?'Root':n===4?'Nat.add':'Nat',rust,false,12);
      line(s,left+boxW/2,yc,trunk,yc,blue,1.6);
      if(two)line(s,trunk,yc-21,trunk,yc+21,blue,1.6);
      for(const [k,to] of targets.entries()){const yy=two?yc+(k?21:-21):yc;arrow(s,trunk,yy,right-targetW/2-2,yy,blue);pill(s,right,yy,targetW,`bit ${to}`,blue,false,12,{'data-checked-start':to});}
      y+=two?85:49;
    }
    note(s,w,y+10,n===5?'The root resolves to the fourth object.':n===4?'All four objects walked; the root is checked last.':'A set bit marks an object start, not its payload.');return y+30;
  });
  fig('8.5','Lookup and merging in the validation record',null,(s,w)=>{
    head(s,w,'Finding a previous validation');const rows=[['1','Known in this process','Previously checked identity'],['2','Recent log entries','Hash map built from the short log'],['3','Sorted index','Binary search; no full index table']];
    rows.forEach(([n,a,b],i)=>{let y=50+i*62;cx(s,24,y+10,10,i===0?rust:blue,{'data-lookup-step':n});label(s,24,y+14,n,12,'paper','middle');label(s,44,y+8,a,15,'ink');label(s,44,y+29,b,12,grey);if(i<2)arrow(s,24,y+22,24,y+47,grey)});
    line(s,12,237,w-12,237);label(s,12,263,'Log: 96 B/entry',13,blue);label(s,w-12,263,'Index: 104 B/entry',13,rust,'end');arrow(s,w*.46,258,w*.57,258,grey);
    const kinds=[['7 identity words',7],['Policy',1],['HMAC',4],['Merge #',1]],start=12,dx=(w-24)/13;let k=0;kinds.forEach(([n,words],i)=>{let xx=start+k*dx;rect(s,xx,279,words*dx,23,i===3?rust:i===2?blue:'paper',i===3?rust:grey,{'data-record-words':words});if(i===0||i===2)label(s,xx+words*dx/2,295,n,12,i===2?'paper':'ink','middle');k+=words});
    note(s,w,329,'Seal checked on first disk hit; merge past 1 MiB.');return 349;
  });
})();
