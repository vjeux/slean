// WebDriver script: inspect the rendered manuscript, excluding only the reader's chrome.
const [g,p,prefix,metaSha]=arguments, live=document.querySelector('#reader-article');
if(!live||!g.blocks?.length||!g.block_selector)throw Error('missing manuscript or independent oracle');
// A copy lets us remove explicitly generated UI even when it sits *inside* a source
// paragraph or fence. Never remove a callout's authored content with its wrapper.
const root=live.cloneNode(true);
root.querySelectorAll('[data-stage],[data-controls],[data-readout],[data-ui],[role="tooltip"]').forEach(n=>n.remove());
for(const n of root.querySelectorAll('[data-glossary-term]'))if(['a','button','span','abbr'].includes(n.localName))n.replaceWith(...n.childNodes);
const fail=(m)=>{throw Error(p.key+': '+m)}, eq=(a,b,m)=>{if(JSON.stringify(a)!==JSON.stringify(b))fail(m+': '+JSON.stringify(a)?.slice(0,180)+' != '+JSON.stringify(b)?.slice(0,180));};
const ignore='[data-stage],[data-controls],[data-readout],[data-ui]';
const select=s=>[...root.querySelectorAll(s)].filter(e=>!e.closest(ignore));
const fullHref=h=>h?.startsWith('__BOOK_ROOT__')?prefix+h.slice('__BOOK_ROOT__'.length):h;
const marks=e=>[...e.querySelectorAll('em,strong,code,a')].map(n=>{
 let v={tag:n.localName,text:n.textContent};for(const [k,a] of Object.entries({href:'href',title:'title',target:'target',rel:'rel',book_page:'data-book-page',citation:'data-citation'}))if(n.hasAttribute(a))v[k]=n.getAttribute(a);return v;
});
function path(n,until){const tags=[];while(n&&n!==until){if(!['div','span'].includes(n.localName)&&!n.matches('aside[role=note],aside[data-callout],section[data-callout]'))tags.unshift(n.localName);n=n.parentElement;}if(!n)fail('detached manuscript block');return tags.join('/');}
eq(document.querySelector('meta[name="manuscript-sha256"]')?.content,metaSha,'physical source SHA');
eq(document.body.dataset.page||document.body.dataset.start,p.key,'logical route');eq(root.querySelector('h1')?.textContent,p.title,'title');
const nodes=select(g.block_selector);eq(nodes.length,g.blocks.length,'block count');
for(const [i,b] of g.blocks.entries()){const e=nodes[i],at='lines '+b.source_lines;eq(e.textContent,b.text,at+' text');eq(path(e,root),b.path,at+' path');eq(e.closest('figure')?.dataset.figure,b.figure,at+' figure');
 if(e.localName==='pre'){eq(e.children.length,1,at+' fence children');eq(e.firstElementChild.localName,'code',at+' fence');eq(e.firstElementChild.getAttribute('class'),b.language?'language-'+b.language:null,at+' fence language');}
 else {const got=marks(e),want=b.marks||[];eq(got.length,want.length,at+' inline mark count');for(const [i,m] of want.entries()){let a=got[i];for(const k of new Set([...Object.keys(a),...Object.keys(m)]))eq(a[k],k==='href'?fullHref(m[k]):m[k],at+' mark '+i+' '+k);}}
}
// Compare authored text outside the selected blocks, too: an extra bare sentence cannot hide
// between two valid paragraphs. Only native disclosure labels and explicit reader chrome are UI.
const walker=document.createTreeWalker(root,NodeFilter.SHOW_TEXT);let node;
while((node=walker.nextNode())){if(!node.textContent.trim())continue;const e=node.parentElement;if(e&&!e.closest(ignore+',summary,style,script,template')&&!e.closest(g.block_selector))fail('text outside source blocks: '+node.textContent.slice(0,100));}
eq(select('table').map(t=>[...t.rows].map(r=>r.cells.length)),g.table_widths_by_row,'table shape');
if(g.ordered_list_starts)eq(select('ol').map(o=>o.start),g.ordered_list_starts,'ordered list starts');
if(g.thematic_breaks!==undefined)eq(select('hr').length,g.thematic_breaks,'thematic breaks');
if(g.source_links){const links=select('a');eq(links.length,g.source_links.length,'source link count');g.source_links.forEach((s,i)=>{const a=links[i],at='link lines '+s.source_lines;eq(a.textContent,s.label,at+' label');eq(a.getAttribute('href'),fullHref(s.href),at+' href');const nested=[...a.querySelectorAll('code,strong,em')];eq(nested.length,s.label_marks.length,at+' label marks');nested.forEach((n,k)=>{eq(path(n,a),s.label_marks[k].path,at+' nested path');eq(n.textContent,s.label_marks[k].text,at+' nested text');});});}
eq(select('figure[data-figure]').map(f=>f.dataset.figure),p.figures.map(f=>f.id),'figure inventory');
const external=[...document.querySelectorAll('script[src],img[src],source[src],video[src],audio[src],iframe[src],embed[src],object[data],link[href]:not([rel=canonical])')].filter(n=>!/^data:|^blob:/.test(n.getAttribute('src')||n.getAttribute('href')||n.getAttribute('data')||''));if(external.length)fail('external runtime asset in DOM: '+external[0].outerHTML.slice(0,140));
return {blocks:nodes.length,marks:g.blocks.reduce((n,b)=>n+(b.marks||[]).length,0),fences:nodes.filter(e=>e.localName==='pre').length,links:select('a').length,figures:p.figures.length};
