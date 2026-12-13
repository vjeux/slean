bookPlate('dag', {height:176, modes:[
  {name:'Lake build jobs',steps:[
    ['Build Basics','Only the Basics job has no unfinished dependencies. Facts and Demo each require its module output.'],
    ['Start the dependent jobs','When Basics finishes, the scheduler can start Facts and Demo. The two jobs can run in parallel.'],
    ['Check unfinished dependencies','Facts has finished. The scheduler must still wait for Demo before it starts All.'],
    ['Start All','The outputs of Facts and Demo are available. The scheduler can start All. Priority affects only jobs with complete dependencies.']]},
  {name:'Separate file processes',steps:[
    ['Select two input files','Both files import the same compiled Basics module. Each file has a separate process.'],
    ['Import Basics for Facts','The first process constructs the imported environment. It then elaborates the declarations in Facts.'],
    ['Import Basics for Demo','The second process constructs another environment. The operating system can share mapped pages between the two processes.'],
    ['Release process memory','Each process exits after its check. The operating system releases the private memory of that process.']]},
  {name:'Shared batch worker',steps:[
    ['Group files by header','The batch processor groups Facts and Demo by their common import header.'],
    ['Import the common header','One worker process constructs the imported environment. A different import set requires a separate group.'],
    ['Create two tasks','Both tasks use the same imported environment. Each task stores its new declarations in a separate environment.'],
    ['Return results in input order','The tasks can finish in either order. The batch processor returns each result in the position of its input file.']]}
],draw(p,s,m){
  if(!m){const labels=['Basics','Facts','Demo','All'];const xy=[[12,66],[180,18],[180,112],[350,66]];const now=[[0],[1,2],[2],[3]][s];return p.arrow(113,80,179,42)+p.arrow(113,90,179,129)+p.arrow(282,42,348,79)+p.arrow(282,130,348,92)+xy.map(([x,y],i)=>p.box(x,y,102,36,labels[i],now.includes(i))).join('')+p.text(240,81,['dependencies','two ready jobs','Demo incomplete','All ready'][s],'hint','middle');}
  if(m===1){return [0,1].map((row)=>{let y=15+row*76;return p.rect(7,y,464,65,'ghost')+p.text(16,y+17,`process ${row+1}`,'hint')+p.box(18,y+23,165,33,'import Basics',s===row+1)+p.arrow(186,y+39,243,y+39)+p.box(248,y+23,114,33,row?'Demo':'Facts',s===3||s===row+1)+p.text(372,y+44,s===3?'exit':'private','mono');}).join('');}
  return p.rect(8,10,464,156,'ghost')+p.text(18,30,'One worker process for this header','hint')+p.box(19,67,153,40,'Basics environment',s===1)+p.arrow(174,80,261,53,s>=2?'accent':'wire')+p.arrow(174,94,261,124,s>=2?'accent':'wire')+p.box(264,33,129,40,'Facts task',s>=2)+p.box(264,103,129,40,'Demo task',s>=2)+p.text(405,59,s===3?'r₁':'','mono')+p.text(405,129,s===3?'r₂':'','mono');
}});
bookPlate('branches',{height:187,modes:[
  {name:'Separate proofs of P and Q',steps:[
    ['Capture the initial proof state','The local context contains hp : P and hq : Q. The parent snapshot contains the goal P ∧ Q.'],
    ['Apply constructor','The constructor tactic creates a child snapshot with two goals. The parent snapshot retains its original goal.'],
    ['Use the proof of P','In the child snapshot, exact hp completes the first goal. The second goal still requires a proof of Q.'],
    ['Use the proof of Q','The tactic exact hq completes the second goal. The kernel can check the resulting proof term for P ∧ Q.']]},
  {name:'Independent tactic candidates',steps:[
    ['Use the same parent snapshot','The server starts both candidates on the same proof state. Each candidate has its own assignments.'],
    ['Apply the first hypothesis','The term hp has type P. The goal requires a proof of P ∧ Q. The server rejects this candidate.'],
    ['Construct the conjunction','The term ⟨hp, hq⟩ contains proofs of both propositions. The exact tactic assigns this term to the goal.'],
    ['Check the completed proof','The server excludes incomplete terms and self-references. With kernel checking enabled, the kernel checks the proof term against the goal.']]}
],draw(p,s,m){
 const root=p.box(130,6,220,35,'S₀  ⊢ P ∧ Q',s===0);const edge=(x,y,u,v,active)=>p.arrow(x,y,u,v,active?'accent':'wire');
 if(!m){return root+edge(235,43,235,73,s>0)+p.text(252,63,'constructor','mono')+p.box(148,76,177,34,s<2?'S₁  ⊢ P, Q':s===2?'S₂  ⊢ Q':'S₃  no goals',s>0)+edge(225,112,135,144,s>1)+edge(249,112,342,144,s>2)+p.box(70,148,120,32,'exact hp',s>1)+p.box(287,148,120,32,'exact hq',s>2);}
 return root+edge(208,43,116,85,s===1)+edge(268,43,353,85,s>=2)+p.box(15,88,199,39,'exact hp',s===1)+p.box(264,88,201,39,'exact ⟨hp, hq⟩',s>=2)+p.text(115,152,s>=1?'type mismatch':'candidate A','small','middle')+p.text(363,152,s===3?'kernel accepts P ∧ Q':s===2?'no goals':'candidate B',s===3?'bright':'small','middle')+p.text(240,180,'The parent snapshot S₀ retains its original goal.','hint','middle');
}});
bookPlate('replay',{height:164,modes:[
 {name:'Source elaboration',steps:[
   ['Read the theorem statement','The statement specifies the type bump 0 = 1. The source uses rfl as its proof.'],
   ['Construct the proof term','The elaborator selects reflexivity and supplies the implicit arguments. A tactic script can also construct a term through proof search.'],
   ['Check the proof term','The kernel compares the type of the proof term with the statement. Computation reduces bump 0 to 1.']]},
 {name:'Valid cached term',steps:[
   ['Look up the proof term','The experimental cache uses fingerprints of the closed theorem type and the proof syntax to identify a candidate.'],
   ['Decode the proof term','The decoder reads the pointer-free proof term. The elaborator submits it to the kernel in the current environment.'],
   ['Accept the proof term','The kernel accepts the term if its type matches the current statement. The elaborator can then skip tactic execution.']]},
 {name:'Stale cached term',steps:[
   ['Change the definition','In this example, the new definition of bump adds two. The cache still contains a proof term from the previous definition.'],
   ['Check the previous term','The kernel now reduces bump 0 to 2. The previous reflexivity proof fails the check for bump 0 = 1.'],
   ['Process the source again','The elaborator discards the candidate and processes the source. The original rfl also fails for this definition.']]}
],draw(p,s,m){const labels=m===0?['source: rfl','elaborator','kernel']:['cache key','proof term','kernel']; const xs=[8,179,350];return p.arrow(132,51,175,51)+p.arrow(303,51,346,51)+xs.map((x,i)=>p.box(x,30,122,41,labels[i],i===s)).join('')+p.path('M411 73 V104 H74 V122',m===2&&s===2?'accent':'dash')+p.text(240,98,'current goal:  bump 0 = 1','mono','middle')+p.text(240,147,s===2?(m===2?'kernel rejection: run the elaborator':'kernel result: accepted'):(m===2?'definition: bump n := n + 2':'definition: bump n := n + 1'),s===2?'bright':'hint','middle');
}});
