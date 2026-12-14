/* Timelines are in seconds; diagrams label toy schedules separately from historical measurements. No real request is run. */
(()=>{'use strict';const {el,label,rect,line,arrow,pill,fig}=window.BookPlate,A='accent',R='rust',M='muted';
const title=(s,w,t)=>label(s,w/2,24,t,w<510?15:18,'ink','middle'); const note=(s,w,y,t)=>label(s,w/2,y,t,w<510?11.8:13,M,'middle');
fig('9.8','Five illustrative jobs on two workers',{kind:'toggle',label:'Start C and D first'},(s,w,short)=>{
 title(s,w,short?'Short jobs first':'Longest remaining path first');note(s,w,53,'A → B → E   ·   A → C   ·   A → D');
 const x0=39,x1=w-17,step=(x1-x0)/7, X=t=>x0+t*step;const jobs=short?[['A',0,0,1],['C',0,1,2],['D',1,1,2],['B',0,2,6],['E',0,6,7]]:[['A',0,0,1],['B',0,1,5],['C',1,1,2],['D',1,2,3],['E',0,5,6]];
 for(let i=0;i<8;i++){line(s,X(i),78,X(i),154,'rule');label(s,X(i),177,String(i),12,M,'middle',true)}for(let l=0;l<2;l++)label(s,8,100+38*l,`W${l+1}`,12,M);
 jobs.forEach(([name,l,start,end])=>{const x=X(start),W=(end-start)*step,y=80+l*38,hot='ABE'.includes(name);rect(s,x+1,y,W-2,29,hot?A:M,'none',{'data-job':name,'data-start':start,'data-end':end,'data-worker':l+1});label(s,x+W/2,y+19,name,13,'paper','middle',true)});
 const end=short?7:6;line(s,X(end),73,X(end),155,R,2);note(s,w,210,'Priorities: A 6 · B 5 · C 1 · D 1 · E 1');label(s,w/2,243,`Build ends at ${end} s`,17,R,'middle',false,{'data-build-end':end});return 263;
});
fig('9.9','The work bound and the longest module chain',null,(s,w)=>{
 title(s,w,'A 673 s file-level build');const left=16,W=w-32,X=t=>left+W*t/700;
 const vals=[[639.5,'Work / 40',57,A],[672,'156-module chain',92,M],[673,'Measured build',127,R]];for(const [n,name,y,c]of vals){const x=X(n);label(s,left,y,`${name}: ${n} s`,13,c);line(s,left,y+8,w-left,y+8,'rule');line(s,left,y+8,x,y+8,c,1.8,{'data-bound-seconds':n});el(s,'circle',{cx:x,cy:y+8,r:3,fill:`var(--${c})`})}line(s,left,158,w-left,158);for(let i=0;i<=7;i++){const x=X(i*100);line(s,x,155,x,163);label(s,x,180,String(i*100),w<470?10:12,M,'middle',true)}
 const y=216;label(s,left,y,'156 equal segments · one per module',14,'ink');rect(s,left,y+12,W,28,'panel','rule');
 for(let i=0;i<156;i++){let dx=W/156;rect(s,left+i*dx,y+12,Math.max(.25,dx-.48),28,i%2?A:M,'none',{'data-chain-index':i})}label(s,left,y+61,'Mathlib linters',12,M);label(s,w-left,y+61,'Root module',12,M,'end');note(s,w,315,'25,580 s of module work ÷ 40 = 639.5 s');note(s,w,335,'Measured time is 1 s above the 672 s chain.');return 356;
});
fig('9.10','Ordered replies behind one slow request',{kind:'toggle',label:'Allow 128 starts per worker'},(s,w,wide)=>{
 title(s,w,wide?'Wide window: 3,840 started checks':'Narrow window: 240 started checks');const x0=23,x1=w-15,W=x1-x0,X=t=>x0+W*t/15;
 label(s,x0,51,'Illustration · 30 workers; head request takes 15 s',w<500?11.5:14,M);
 rect(s,x0,67,W,18,R,'none',{'data-running-head':15});label(s,x0,106,'Workers 2–30 · 0.26 s per short check',12,A);
 for(let i=0;i<29;i++){const y=120+i*3.4,end=wide?15:(i<8?9:8)*.26;rect(s,x0,y,W,2.6,'paper','none');rect(s,x0,y,W*end/15,2.6,A,'none',{'data-short-worker':i+2,'data-working-until':end})}
 for(const t of [0,5,10,15]){line(s,X(t),227,X(t),234);label(s,X(t),251,`${t}`,12,M,'middle',true)}label(s,w/2,272,'Time since request 1 started (s)',12,M,'middle');
 note(s,w,300,wide?'Short checks can keep running.':'Short checks finish; the remaining workers wait.');line(s,12,318,w-12,318);label(s,w/2,349,wide?'Window: 128 × 30 = 3,840':'Window: 8 × 30 = 240',16,wide?A:R,'middle',false,{'data-window':wide?3840:240});note(s,w,374,'One slow request · 29 workers for the short ones');return 394;
});
fig('9.11','Independent candidates from a retained example state',null,(s,w)=>{
 title(s,w,'One saved goal, four candidate tactics');const sx=27,px=w<480?w*.55:w*.50,ww=Math.min(w*.73,340);pill(s,w/2,55,Math.min(200,w-30),'Root · 1 goal',A,true,13,{'data-saved-state':'root'});line(s,w/2,71,w/2,81);line(s,sx,81,w/2,81);line(s,sx,81,sx,246);const cases=[['Closed · kernelChecked: true',A],['Closed · kernelChecked: true',A],['Failed · tactic error',R],['Open · retain 2 goals',M]];cases.forEach(([n,c],i)=>{const y=106+i*46;arrow(s,sx,y,px-ww/2-1,y,c);pill(s,px,y,ww,n,c,false,w<480?11.5:14,{'data-choice':i,'data-checked':i<2?'yes':'no'})});
 arrow(s,px,261,px,280);pill(s,px,298,Math.min(200,w*.65),'Child · 2 goals',A,true,13,{'data-saved-state':'child'});for(const[i,cx]of [w*.30,w*.76].entries()){arrow(s,px,314,cx,342);pill(s,cx,362,Math.min(w*.35,140),`Try ${i+5}`,M,false,13,{'data-child-choice':i+5})}note(s,w,407,'6 tactic runs · 2 retained states');note(s,w,427,'A closed result alone is not a kernel receipt.');return 447;
});
fig('9.12','Whole modules versus statements-first across imports',null,(s,w)=>{
 title(s,w,'Illustration · enough workers');note(s,w,49,'A → B → C → D   ·   B → E, F');const x0=30,W=w-46,X=t=>x0+W*t/20;
 const draw=(base,fast)=>{label(s,10,base,fast?'Statements first · 8 s':'Whole modules · 20 s',14,fast?A:R);const starts=fast?[0,1,2,3,2,2]:[0,5,10,15,10,10];starts.forEach((t,i)=>{const y=base+11+i*20;label(s,11,y+12,'ABCDEF'[i],11,M);rect(s,X(t),y,W/20,14,A,'none',{'data-schedule':fast?'statements':'whole','data-module':'ABCDEF'[i],'data-phase':'statement','data-start':t,'data-end':t+1});rect(s,X(t+1),y,W/5,14,R,'none',{'data-schedule':fast?'statements':'whole','data-module':'ABCDEF'[i],'data-phase':'proof','data-start':t+1,'data-end':t+5})});const ay=base+136;line(s,x0,ay,X(20),ay,M);for(const t of [0,5,10,15,20]){line(s,X(t),ay,X(t),ay+5,M);label(s,X(t),ay+19,String(t),11,M,'middle',true)}};
 draw(79,false);draw(266,true);const y=442;rect(s,13,y-12,14,13,A,'none');label(s,33,y,'Statement · 1 s',12,A);rect(s,w*.55,y-12,14,13,R,'none');label(s,w*.55+20,y,'Proof · 4 s',12,R);note(s,w,471,'Both charts use the same time scale.');return 491;
});})();
