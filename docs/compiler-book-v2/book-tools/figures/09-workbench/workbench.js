/* Chapter 9: ordinary Lake inputs/outputs and finite models of recorded reads. The folio does not run a build, start a daemon, or process a proof request. */
(()=>{
 'use strict'; const {el,fig,label,rect,line,arrow,pill,col}=window.BookPlate, A='accent',R='rust',M='muted';
 const head=(s,w,t)=>label(s,w/2,24,t,w<500?15:18,'ink','middle'); const txt=(s,x,y,t,k=M,n=12)=>label(s,x,y,t,n,k);
 const bottom=(s,w,y,t)=>label(s,w/2,y,t,w<470?11.8:13,M,'middle');
 fig('9.1','An ordinary import in the Demo.B trace',null,(s,w)=>{
   head(s,w,'Demo.B · selected trace inputs');const x=12, rootY=42;
   rect(s,x,rootY,w-24,38,'paper',A,{'data-trace-root':'f43a88700c4b3e89'});label(s,w/2,rootY+24,'depHash  f43a88700c4b3e89',15,A,'middle',true);
   const d1=22,d2=42,d3=62;line(s,d1,80,d1,288);line(s,d1,98,d1+9,98);txt(s,d1+14,102,'deps','ink',14);line(s,d2,107,d2,122);line(s,d2,122,d2+9,122);txt(s,d2+14,126,'imports','ink',14);
   line(s,d3,133,d3,170);['Demo.A transitive imports (public)','Demo.A:importArts'].forEach((n,i)=>{const yy=145+25*i;line(s,d3,yy,d3+8,yy);txt(s,d3+12,yy+4,n,i?A:M,w<490?11.5:13)});
   ['Lean version','Demo/B.lean','options','Module.name: Demo.B','Other inputs omitted'].forEach((n,i)=>{const yy=192+i*24;line(s,d1,yy,d1+9,yy);label(s,d1+14,yy+4,n,12,i===4?M:'ink','start',false,{'data-trace-input':i})});
   rect(s,12,313,w-24,82,'paper',A);txt(s,22,333,'How the importArts leaf is calculated',A,14);
   txt(s,22,357,'mixHash(1723, 0x87670c0858999d90)',M,w<490?12:14);label(s,22,382,'= 0xa9b605efd541b667',15,A,'start',true,{'data-mixed-import':'a9b605efd541b667'});
   bottom(s,w,422,'Not used on this ordinary import edge:');pill(s,w*.29,449,w*.37,'.olean.server',M,false,12);pill(s,w*.71,449,w*.37,'.olean.private',M,false,12);return 473;
 });
 const names=['rfl','Eq.refl 2','by rfl','by decide'],priv=['dfbf951a','9945e603','a26d21a8','cb227660'];
 fig('9.2','Normal and wide importers after a proof edit',{kind:'range',label:'Proof version',min:0,max:3},(s,w,k)=>{
   head(s,w,`Proof in Demo.A: ${names[k]}`);const margin=12,W=w-24,slot=W/4;
   names.forEach((n,i)=>{const x=margin+(i+.5)*slot;pill(s,x,58,slot-4,n,i===k?A:M,i===k,w<500?10.5:13,{'data-proof-version':i,'data-selected':i===k?1:0})});
   txt(s,13,100,'A · public .olean',A,14);label(s,w-13,100,`${k?'87670c08':'2120eeb2'}…`,14,A,'end',true,{'data-public':k?'87670c08':'2120eeb2'});
   txt(s,13,125,'A · private part',R,14);label(s,w-13,125,`${priv[k]}…`,14,R,'end',true,{'data-private':priv[k]});
   txt(s,13,151,k?'No inferred @[defeq] tag here':'Inferred @[defeq] in public data',M,13);
   const row=(y,title,state,wide)=>{const c=state==='Built'?R:A;rect(s,13,y+3,7,34,c,'none');label(s,29,y+24,title,w<480?12:15,'ink');pill(s,w*.8,y+20,w*.32,state,c,state==='Built',13,{'data-importer':wide?'all':'normal','data-result':state})};
   const bits=(y,hash,t)=>{const step=Math.min((w-34)/32,13),x=w-13-32*step;for(let j=0;j<32;j++){const bit=(parseInt(hash[j>>2],16)>>(3-j%4))&1;rect(s,x+j*step,y,step-1,9,bit?t:'panel','rule',{'data-hash-bit':bit})}};
   bits(157,k?'87670c08':'2120eeb2',A);bits(173,priv[k],R);bottom(s,w,203,'First 32 hash bits: public above, private below');
   row(217,'B · ordinary import',k<2?'Built':'Replayed',false);row(262,'B′ · import all','Built',true);
   bottom(s,w,335,k<2?'Both importers build in this version.':'Same public bytes · only the wide importer rebuilds.');return 354;
 });
 fig('9.3','Command snapshots around one proof edit',null,(s,w)=>{
   head(s,w,'275 commands · edit at index 62');const x=12,W=w-24;
   const groups=[[60,M,'Kept'],[2,'strong-rule','Reparsed'],[1,R,'Edited'],[212,A,'Run again']];let left=0;
   groups.forEach(([n,c,t])=>{rect(s,x+left*W/275,53,n*W/275,31,c,'none',{'data-snapshot-count':n});left+=n});label(s,x,105,'0',12,M);label(s,w-x,105,'274',12,M,'end');
   txt(s,x,140,'Near the edit · enlarged',R,14);const cell=W/8;for(let i=0;i<8;i++){const v=58+i,c=v<60?M:v<62?'strong-rule':v===62?R:A;rect(s,x+i*cell,154,cell-2,30,c,'none');if(v===60||v===61){for(let j=0;j<3;j++)line(s,x+i*cell+4+j*cell/4,180,x+i*cell+10+j*cell/4,158,'ink',.8)}label(s,x+(i+.5)*cell,204,String(v),12,c===M?M:'ink','middle',true)}
   groups.forEach(([n,c,t],i)=>{const yy=236+i*22;rect(s,12,yy-10,10,10,c,'none');txt(s,29,yy,`${t} · ${n}`,M,13)});bottom(s,w,342,'213 elaborations: the edit and the 212 after it.');return 360;
 });
 const reuse=[62,62,62,67,107,112,128,156,195,270],precision=['Whole extension state','Keyed lookup tables','IR and namespace reads','Write-once key checks','Separate linter frames','Instance queries','Scoped entries and hints','Persistent entry contents','Local scopes and open','Keyed compiler caches'];
 fig('9.4','Counts of commands predicted reusable in one measurement',{kind:'range',label:'Read precision',min:0,max:9},(s,w,k)=>{
   head(s,w,precision[k]);const W=w-24,x=12; const groups=[[reuse[k],M,'Reusable'],[1,R,'Edited'],[274-reuse[k],A,'Invalidated']];let at=0;
   groups.forEach(([n,c,t])=>{rect(s,x+at*W/275,63,n*W/275,46,c,'none',{'data-reuse-number':n,'data-group':t});at+=n});groups.forEach(([n,c,t],i)=>{let y=148+27*i;rect(s,13,y-11,11,11,c,'none');txt(s,32,y,t,M,13);label(s,w-13,y,String(n),15,'ink','end',true)});
   line(s,x,256,w-x,256);for(let i=0;i<10;i++){const cx=x+i*W/9;el(s,'circle',{cx,cy:256,r:i===k?6:3,fill:col(i===k?R:'strong-rule'),'data-precision':i,'data-selected':i===k?1:0})}
   bottom(s,w,285,`Measurement ${k+1} of 10 · counts, not command positions`);return 305;
 });
 fig('9.5','Verifying reads in their recorded order',null,(s,w)=>{
   head(s,w,'Compare to the recorded fingerprint');const rows=[['Index · tree step','instance query','41'],['ExtKey · map entry','one declaration','8c'],['Const · interface','Ne.lt_of_le','12'],['Option · value','pp.explicit','ae']];
   const X=[13,w*.57,w*.84];label(s,X[0],53,'Read / saved',13,M);label(s,X[1],53,'All match',12,A,'middle');label(s,X[2],53,'Key missing',12,R,'middle');
   rows.forEach(([n,key,fp],i)=>{let y=90+i*52;line(s,12,y-19,w-12,y-19);txt(s,13,y-1,`${i+1}. ${n}`,i===1?R:'ink',w<480?11.5:14);txt(s,13,y+15,`${key} · ${fp}`,M,w<480?10.8:12);['match',i===0?'match':i===1?'no value':'not read'].forEach((v,j)=>{const c=v==='match'?A:v==='no value'?R:M;pill(s,X[j+1],y,w*.22,v==='match'?fp:v,c,v==='no value',w<480?10.5:12,{'data-reading':`${j}:${i}`,'data-verdict':v})})});bottom(s,w,284,'Illustrative fingerprints · shown in hexadecimal');bottom(s,w,310,'126 unchanged reads: 126 comparisons.');bottom(s,w,330,'Second read missing: stop after 2.');return 349;
 });
 fig('9.6','How a single-file check is routed to a resident process',null,(s,w)=>{
   head(s,w,'Routing a single-file check');const x=w*.5, boxw=Math.min(w-52,321), left=12, edge=left+boxw, trunk=edge+16;
   txt(s,12,51,'Client: a file importing Mathlib','ink',14);['Binary path and file identity','Lean-relevant environment','Import order · flags · module mode'].forEach((t,i)=>{let y=78+i*39;pill(s,left+boxw/2,y,boxw,t,i===2?A:M,false,w<490?12:13,{'data-route-input':i});line(s,edge,y,trunk,y,M)});line(s,trunk,78,trunk,182,M);line(s,x,182,trunk,182,M);arrow(s,x,182,x,193);pill(s,x,210,Math.min(230,w-35),'Socket key',A,true,14);
   arrow(s,x,226,x,250);const cols=[.17,.5,.83],ww=Math.min(w*.28,154);cols.forEach((a,i)=>pill(s,w*a,268,ww,['Prelude','Mathlib','Other'][i],i===1?A:M,i===1,w<480?11.5:13,{'data-daemon':i,'data-routed':i===1?'yes':'no'}));
   bottom(s,w,312,'Selected: Mathlib imports + two saved files');line(s,12,329,w-12,329);const origin=w*.28,z=w*.8;pill(s,origin,356,Math.min(w*.50,220),'Not served here',M,false,w<480?12:13);line(s,origin+Math.min(w*.50,220)/2,356,z-Math.min(w*.28,132)/2-9,356,R,1.5,{'stroke-dasharray':'4 3'});arrow(s,z-Math.min(w*.28,132)/2-9,356,z-Math.min(w*.28,132)/2-1,356,R);pill(s,z,356,Math.min(w*.28,132),'Run cold',R,false,13);bottom(s,w,398,'A warm Lake build uses a separate daemon.');return 418;
 });
 fig('9.7','A recorded proof read changes whether a fast answer is possible',{kind:'toggle',label:'A later command inspects the proof'},(s,w,body)=>{
   head(s,w,'Edited theorem: only its proof changes');const rows=[body?'Body of the theorem':'Interface of the theorem','One instance-tree step','An option'];rows.forEach((n,i)=>{const y=55+i*46,isConflict=body&&i===0,c=isConflict?R:A;rect(s,12,y,5,29,c,'none');txt(s,25,y+19,n,'ink',w<480?12:14);pill(s,w*.83,y+15,w*.28,isConflict?'Conflict':'Unchanged',c,isConflict,w<480?10.5:12,{'data-conflict':isConflict?1:0})});const xx=body?w*.72:w*.29;arrow(s,w/2,186,xx,215,body?R:A);pill(s,xx,235,Math.min(w*.47,196),body?'Decline fast answer':'Fast answer',body?R:A,true,w<480?11.5:14,{'data-outcome':body?'decline':'fast'});bottom(s,w,282,body?'Use normal snapshot reuse from the edit.':'Full check follows the normal fast reply.');return 303;
 });
})();
