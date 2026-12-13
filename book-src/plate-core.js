// SVG primitives used by the plates and by the typesetter's static first frames.
const plates = new Map();
function bookPlate(id, def) {
  if (plates.has(id)) throw Error(`Duplicate plate: ${id}`);
  plates.set(id, def);
}
const esc = v => String(v).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const P = {
  esc,
  text:(x,y,t,cls='label',anchor='start')=>`<text x="${x}" y="${y}" class="${esc(cls)}" text-anchor="${esc(anchor)}">${esc(t)}</text>`,
  rect:(x,y,w,h,cls='shape')=>`<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="2" class="${esc(cls)}"/>`,
  line:(x1,y1,x2,y2,cls='wire')=>`<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" class="${esc(cls)}"/>`,
  path:(d,cls='wire')=>`<path d="${esc(d)}" class="${esc(cls)}"/>`,
  circle:(x,y,r,cls='shape')=>`<circle cx="${x}" cy="${y}" r="${r}" class="${esc(cls)}"/>`,
  box(x,y,w,h,t,active=false){return P.rect(x,y,w,h,active?'on':'shape')+P.text(x+w/2,y+h/2+5,t,active?'bright':'label','middle');},
  arrow(x1,y1,x2,y2,cls='wire'){
    const d=Math.hypot(x2-x1,y2-y1); if(!d) return '';
    const u=(x2-x1)/d,v=(y2-y1)/d, h=6, s=3.3;
    const a=[x2-h*u-s*v,y2-h*v+s*u],b=[x2-h*u+s*v,y2-h*v-s*u];
    return P.line(x1,y1,x2,y2,cls)+P.path(`M${a.join(' ')}L${x2} ${y2}L${b.join(' ')}`,cls);
  }
};
function svgFor(def,s,m){
  const [title,note]=def.modes[m].steps[s];
  return `<svg viewBox="0 0 480 ${def.height}" role="img" aria-label="${esc(title)}" aria-description="${esc(note)}"><title>${esc(title)}</title><desc>${esc(note)}</desc>${def.draw(P,s,m)}</svg>`;
}
