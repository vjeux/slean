'use strict';
(() => {
  const $ = (s, root = document) => root.querySelector(s);
  const art = $('#reader-article'), toc = $('#section-nav'), pager = $('#pager');
  const figdir = $('[data-figdir]'), notice = $('#reader-notice');
  const start = document.body.dataset.start, root = document.body.dataset.root;
  const embedded = self !== top || ['about:', 'blob:', 'data:'].includes(location.protocol);
  const chapterLinks = [...$('#chapter-nav').querySelectorAll('a[data-book-page]')];
  const keys = new Set([start, 'glossary', ...chapterLinks.map(a => a.dataset.bookPage)]);
  const strip = $('#stage-strip'), glossaryHome = $('.glossary-home');
  const groups = [...document.querySelectorAll('details[data-book-chapter]')];
  // Resolve relative hrefs as if this physical folio were at the root of a local book.
  // A srcdoc's actual base URI belongs to the embedder, not the book.
  const physicalBase = 'file:///' + (root ? start + '.html' : 'index.html');
  let current = start, routeVersion = 0, archive, headings = [], pending = 0, opener = null;
  const buttonTemplate = $('#ax-buttons').content.querySelector('button[data-act="reset"]');

  function appearance() {
    const b = $('#theme-toggle'), mode = document.documentElement.dataset.theme;
    b.setAttribute('aria-label', `Switch to ${mode === 'dark' ? 'light' : 'dark'} appearance`);
    b.title = 'Current appearance: ' + mode;
  }
  $('#theme-toggle').addEventListener('click', () => window.chapterAppearance.toggle());
  document.addEventListener('book-theme-change', appearance);
  appearance();

  function closeMenus(restore = false) {
    for (const k of ['chapters', 'sections']) {
      const b = $('#' + k + '-toggle');
      document.getElementById(b.getAttribute('aria-controls')).classList.remove('open');
      b.setAttribute('aria-expanded', 'false');
    }
    if (restore && opener) opener.focus({preventScroll: true});
    opener = null;
  }
  for (const k of ['chapters', 'sections']) {
    const b = $('#' + k + '-toggle');
    b.addEventListener('click', e => {
      const open = b.getAttribute('aria-expanded') === 'true';
      closeMenus();
      if (!open) {
        opener = b;
        const rail = document.getElementById(b.getAttribute('aria-controls'));
        rail.classList.add('open');
        b.setAttribute('aria-expanded', 'true');
        if (e.detail === 0) { // Keyboard/AT: the section rail follows the entire article in DOM order.
          const first = [...rail.querySelectorAll('summary, a[href]')].find(el => el.getClientRects().length);
          first?.focus();
        }
      }
    });
  }
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape' && opener) { closeMenus(true); e.preventDefault(); }
  });
  document.addEventListener('pointerdown', e => {
    if (opener && !e.target.closest('.rail,.mobile-nav')) closeMenus();
  });

  const copyGlyph = '<svg viewBox="0 0 20 20" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="1.45"><rect x="7" y="6" width="9" height="11" rx="1.4"/><path d="M13 4H5a1 1 0 0 0-1 1v9"/></svg>';
  function highlight(code, lang) {
    // Render plain text only. Never flatten authored markup (notably source anchors).
    if (code.childElementCount || !/^(lean|rust|c|cpp|c\+\+|text-lean|js)$/.test(lang)) return;
    const src = code.textContent;
    const re = /(\/\*[\s\S]*?\*\/|\/\/[^\n]*|--[^\n]*|"(?:\\.|[^"\\\n])*"|\b(?:let|fn|unsafe|pub|struct|impl|const|if|else|return|while|for|loop|match|true|false|case|switch|typedef|extern|static|inline|goto|def|theorem|structure|inductive|where|by|do|then|fun|in|mut|use|private|public|namespace|class|void|unsigned|int|sizeof|break|continue)\b|\b(?:0[xX][0-9a-fA-F_]+|\d[0-9_]*(?:\.\d+)?)\b)/g;
    const f = document.createDocumentFragment();
    let p = 0, m;
    while ((m = re.exec(src))) {
      if (m.index > p) f.append(src.slice(p, m.index));
      const s = document.createElement('span'), x = m[0];
      s.className = /^(?:\/\/|\/\*|--)/.test(x) ? 'tok-comment' : x[0] === '"' ? 'tok-str' : /^\d/.test(x) ? 'tok-num' : 'tok-key';
      s.textContent = x; f.append(s); p = re.lastIndex;
    }
    if (p < src.length) f.append(src.slice(p));
    code.replaceChildren(f);
  }
  async function copyText(code, b) {
    let copied = false;
    try { if (navigator.clipboard?.writeText) { await navigator.clipboard.writeText(code.textContent); copied = true; } } catch {}
    if (!copied) {
      const s = getSelection(), range = document.createRange(); range.selectNodeContents(code);
      s.removeAllRanges(); s.addRange(range);
      try { copied = document.execCommand('copy'); } catch {}
      if (copied) s.removeAllRanges();
    }
    b.title = copied ? 'Code copied' : 'Code selected; use the copy command';
    b.setAttribute('aria-label', b.title); b.dataset.copied = copied ? 'yes' : 'selected';
    setTimeout(() => { b.dataset.copied = ''; b.title = 'Copy code'; b.setAttribute('aria-label', b.title); }, 1400);
  }
  function adaptFigure(host) {
    // Current plates have a header, a stage, optional controls and exactly one caption.
    // Legacy prose scaffolding is not part of the revised plate design.
    host.querySelectorAll(':scope > :is([data-readout], .fig-readout, .fig-spec, .fig-by-hand, .fig-hand, .by-hand)').forEach(el => el.remove());
    const tag = $('figcaption.fig-title > em', host);
    if (tag?.textContent.trim() === '(interactive)') tag.remove();
    const title = $('.fig-title > strong', host) || $('.fig-title', host);
    if (title && !title.childElementCount) {
      const m = /^(Figure [\d.]+)( — )(.+)$/.exec(title.textContent);
      if (m && m[0] === title.textContent) {
        title.replaceChildren(...['figure-no', 'figure-dash', 'figure-name'].map((name, i) => {
          const span = document.createElement('span'); span.className = name; span.textContent = m[i + 1]; return span;
        }));
      }
    }
    const construct = window.BookFigures[host.dataset.figure];
    const mounts = ['stage', 'controls'].map(name => $(`[data-${name}]`, host));
    if (typeof construct !== 'function' || mounts.some(m => !m)) return;
    // Factories measure live, connected stages. Keep the real SSR children for rollback.
    const fallback = mounts.map(m => [...m.childNodes]);
    const [stage, controls] = mounts;
    // Older factories may write to ctx.readout; it must never become visible.
    let legacyReadout;
    const action = (id, label, fn) => {
      const b = buttonTemplate.cloneNode(true);
      b.dataset.act = id; b.title = label; b.setAttribute('aria-label', label);
      b.querySelector('[dir]')?.replaceChildren(label);
      b.addEventListener('click', fn); controls.append(b); return b;
    };
    try {
      mounts.forEach((m, i) => { m.replaceChildren(); m.classList.add(['fig-stage', 'fig-controls'][i]); });
      construct({host, stage, controls, action, get readout() { return legacyReadout ??= document.createElement('div'); }});
      host.dataset.ready = 'true';
    } catch (error) {
      mounts.forEach((m, i) => m.replaceChildren(...fallback[i]));
      console.warn('Using first frame for figure ' + host.dataset.figure, error);
    }
  }
  function codeLabel(pre, code, lang) {
    const explicit = code.dataset.codeLabel || pre.closest('[data-code-label]')?.dataset.codeLabel;
    if (explicit?.trim()) {
      const name = explicit.trim();
      return new Map([['Stock Lean runtime', 'Lean 4 (stock)'], ['Stock Lean source', 'Lean 4 (stock)'], ['slean Rust', 'slean (Rust)']]).get(name) || name;
    }
    const text = code.textContent, line = text.trimStart().split('\n', 1)[0];
    const label = line.match(/^\s*(?:\/\/|--|#|\/\*)\s*(Lean 4 \(stock\)|slean \(Rust\)|Compiled IR|Lean source|Compiled C|Layout|Illustrative)(?=\s*(?:[:;,—]|\*\/|$))/i)?.[1];
    if (label) return label;
    // Look only at the immediately introducing paragraph, never a distant section's prose.
    const prev = pre.previousElementSibling;
    const intro = prev?.matches('p') ? prev.textContent.slice(-340) : '';
    if (/^(?:ir|lcnf|lean-ir|llvm)$/.test(lang) || /\b(?:ctor_\d+\[|[os]proj\[|jp\s+\S+\s+\S+|def [^\n]+: (?:tobj|obj) :=)|trace\.Compiler\.saveImpure/.test(text) || (!lang && /\b(?:impure LCNF|compiler IR|LCNF listing)\b/i.test(intro))) return 'Compiled IR';
    if (/^(rust|rs)$/.test(lang) || /^\/\/\s*crates\/[^\n]+\.rs\b/.test(line)) return 'slean (Rust)';
    if (/^(?:asm-layout|layout|graph|bytes)$/.test(lang) || /(?:^|\n)\s*\+?(?:0x)?[\da-f]{1,4}\s+(?:[0-9a-f]{2}\s+){3}/i.test(text) || (!lang && /[│└├─▼]/.test(text))) return 'Layout';
    if (/^c(?:pp|\+\+)?$/.test(lang) && /(?:generated|compiled|emitted) C\b|C (?:code )?(?:that )?(?:Lean |the compiler )?(?:emits|emitted|generates)|\bl_\w+___(?:boxed|closed)/i.test(intro + '\n' + text)) return 'Compiled C';
    const stockPath = /(?:leanprover\/lean4\/|\bsrc\/(?:Lean\/|Init\/|Std\/|lake\/Lake\/|include\/lean\/|runtime\/)|\(Lean v?[\d.]+\))/i;
    if (stockPath.test(line) || (prev?.matches('p') && prev.querySelector('a[href*="/leanprover/lean4/"]') && /:\s*$/.test(intro))) return 'Lean 4 (stock)';
    // A language identifies syntax, not provenance. Unknown C/C++ is not automatically stock.
    return ({lean:'Lean source', 'text-lean':'Lean source', c:'C', cpp:'C++', 'c++':'C++', js:'JavaScript'})[lang] || 'Listing';
  }
  function adaptCallouts() {
    const shell = $('#ax-callout')?.content.querySelector('.astryx-card');
    if (!shell) return;
    const labels = {invariant:'Core invariant', tradeoff:'Key trade-off', edge:'Edge case'};
    for (const quote of art.querySelectorAll('blockquote[data-callout], p[data-callout]')) {
      const label = labels[quote.dataset.callout];
      if (typeof label !== 'string' || quote.closest('.reader-callout')) continue;
      const card = shell.cloneNode(true), slot = [...card.querySelectorAll('*')].find(el => !el.childElementCount && el.textContent.trim() === 'BOOK_NOTE');
      if (!slot) continue;
      card.classList.add('reader-callout'); card.setAttribute('aria-label', label);
      if (!/^(?:(?:core )?invariant|(?:key )?trade[- ]?off|edge case)(?=\s*[:.—]|\n|$)/i.test(quote.textContent.trimStart()) && quote.querySelector('strong')?.textContent.trim() !== label) {
        const tag = document.createElement('span'); tag.dataset.ui = ''; tag.dataset.calloutLabel = ''; tag.textContent = label; slot.before(tag);
      }
      quote.before(card); slot.replaceWith(quote); // Move the *original* block, including its authored markup.
    }
  }
  const terms = new Map(); // Values come only from the embedded glossary compiler output.
  let termPattern;
  function glossaryIndex() {
    let lib;
    try { lib = library(); } catch { return; } // A malformed index must not break the SSR page.
    if (!Object.hasOwn(lib.pages, 'glossary') || !Array.isArray(lib.glossary)) return;
    const names = new Map();
    for (const entry of lib.glossary) {
      if (!entry || ['term','slug','definition'].some(k => typeof entry[k] !== 'string' || !entry[k])) continue;
      terms.set(entry.slug, entry);
      for (const name of [entry.term, ...(Array.isArray(entry.aliases) ? entry.aliases : [])]) {
        if (typeof name === 'string' && name.trim() && !names.has(name.toLowerCase())) names.set(name.toLowerCase(), entry.slug);
      }
    }
    if (!names.size) return;
    const choices = [...names.keys()].sort((a,b) => b.length - a.length).map(s => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'));
    const word = '[\\p{L}\\p{M}\\p{N}_]';
    termPattern = {names, re: new RegExp(`(?<!${word})(?:${choices.join('|')})(?!${word})`, 'giu')};
  }
  function annotateTerms() {
    if (!termPattern || current === 'glossary') return;
    const skip = 'a, button, input, select, textarea, pre, code, kbd, samp, cite, sup, figure, nav, aside, script, style, svg, math, summary, [hidden], [data-ui], [data-citation], [role=doc-biblioref], [contenteditable=true], .code-frame';
    const prose = 'p, li, blockquote, dd, dt';
    let seen = new Set(), sources = 0, pieces = [];
    const ranges = [];
    function flush() {
      if (!pieces.length) return;
      const text = pieces.map(p => p.text).join('');
      let cursor = 0, end = pieces[0].text.length;
      for (const m of text.matchAll(termPattern.re)) {
        const slug = termPattern.names.get(m[0].toLowerCase());
        if (!slug || seen.has(slug)) continue;
        const a = m.index, z = a + m[0].length;
        while (end <= a) end += pieces[++cursor].text.length;
        let last = cursor, right = end;
        while (right < z) right += pieces[++last].text.length;
        if (pieces.slice(cursor,last+1).some(p => !p.node)) continue;
        const r = document.createRange();
        r.setStart(pieces[cursor].node, a - (end - pieces[cursor].text.length));
        r.setEnd(pieces[last].node, z - (right - pieces[last].text.length));
        // DOM Range.extractContents splits an inline element if a term starts or ends
        // at its text edge (e.g. *neutral* value). Move complete marks with the button;
        // never clone, split, or discard a partially covered emphasis. A later safe
        // occurrence remains eligible if this one would require changing authored marks.
        if (r.startContainer !== r.endContainer) {
          const inline = el => el?.nodeType === 1 && el.matches('em,strong,span,i,b');
          while (r.startOffset === 0 && (inline(r.startContainer) || inline(r.startContainer.parentElement))) r.setStartBefore(r.startContainer);
          const length = n => n.nodeType === 3 ? n.length : n.childNodes.length;
          while (r.endOffset === length(r.endContainer) && (inline(r.endContainer) || inline(r.endContainer.parentElement))) r.setEndAfter(r.endContainer);
          const partial = n => { while(n && n !== r.commonAncestorContainer) { if(n.nodeType === 1) return true; n = n.parentNode; } return false; };
          if (partial(r.startContainer) || partial(r.endContainer)) continue;
        }
        ranges.push([r, slug]); seen.add(slug);
      }
      pieces = [];
    }
    // Keep inline emphasis within a phrase and look at both sides of inline boundaries.
    // Non-prose pieces participate in word boundaries but can never become a control.
    function visit(n, inside) {
      if (n.nodeType === Node.TEXT_NODE) { if (inside && n.length) pieces.push({node:n, text:n.data}); return; }
      if (n.nodeType !== Node.ELEMENT_NODE) return;
      if (n.matches(skip)) { if (inside) pieces.push({text:n.textContent || '\uFFFC'}); return; }
      if (/^H[1-6]$/.test(n.tagName)) {
        flush(); seen = new Set(); const depth = Number(n.tagName[1]);
        if (sources && depth <= sources) sources = 0;
        if (/^(?:sources|references|bibliography)\b/i.test(n.textContent.trim())) sources = depth;
        return;
      }
      if (n.matches('section')) { flush(); seen = new Set(); }
      const block = n.matches(prose);
      if (block || n.tagName === 'BR') flush();
      for (const child of n.childNodes) visit(child, !sources && (inside || block));
      if (block) flush();
    }
    visit(art, false); flush();
    for (const [range, slug] of ranges.reverse()) {
      const b = document.createElement('button'); b.type = 'button'; b.className = 'glossary-term'; b.dataset.glossaryTerm = slug;
      b.setAttribute('aria-haspopup', 'dialog'); b.setAttribute('aria-controls', 'glossary-popup'); b.setAttribute('aria-expanded','false');
      range.surroundContents(b);
    }
  }

  const pop = $('#glossary-popup'), popLink = $('#glossary-open');
  let trigger = null, pinned = false, dismissTimer = 0;
  function positionDefinition() {
    if (!trigger) return;
    const t = trigger.getBoundingClientRect(), w = document.documentElement.clientWidth, h = window.innerHeight;
    const size = pop.getBoundingClientRect(), gap = 6;
    pop.style.left = Math.max(gap, Math.min(t.left, w - size.width - gap)) + 'px';
    const y = t.bottom + gap + size.height <= h ? t.bottom + gap : t.top - gap - size.height;
    pop.style.top = Math.max(gap, Math.min(y, h - size.height - gap)) + 'px';
  }
  function closeDefinition(restore = false) {
    clearTimeout(dismissTimer);
    if (!trigger) return;
    const b = trigger; trigger = null; pinned = false;
    b.setAttribute('aria-expanded', 'false'); pop.hidden = true;
    if (restore) b.focus({preventScroll: true});
  }
  function showDefinition(b, pin) {
    const entry = terms.get(b.dataset.glossaryTerm);
    if (!entry) return;
    if (trigger !== b) closeDefinition();
    clearTimeout(dismissTimer); trigger = b; pinned = !!pin;
    $('#glossary-popup-title').textContent = entry.term; $('#glossary-definition').textContent = entry.definition;
    popLink.setAttribute('href', root + 'glossary.html#' + encodeURIComponent(entry.slug));
    b.setAttribute('aria-expanded','true'); pop.hidden = false; positionDefinition();
    if (pin) pop.focus({preventScroll: true});
  }
  art.addEventListener('click', e => {
    const b = e.target.closest?.('button[data-glossary-term]');
    if (b) { if (trigger === b && pinned) closeDefinition(true); else showDefinition(b, true); }
  });
  // Scroll and layout can place an unrelated term under a stationary pointer. Only
  // actual pointer motion opens an unpinned definition; a TOC jump must stay visible.
  art.addEventListener('pointermove', e => {
    const b = e.target.closest?.('button[data-glossary-term]');
    if (e.pointerType === 'mouse' && b && !pinned && b !== trigger) showDefinition(b, false);
  });
  function leaveDefinition(e) {
    if (!trigger || pinned || trigger.contains(e.relatedTarget) || pop.contains(e.relatedTarget)) return;
    clearTimeout(dismissTimer); dismissTimer = setTimeout(() => closeDefinition(), 250);
  }
  art.addEventListener('pointerout', leaveDefinition);
  pop.addEventListener('pointerleave', leaveDefinition);
  pop.addEventListener('pointerenter', () => clearTimeout(dismissTimer));
  $('#glossary-close').addEventListener('click', () => closeDefinition(true));
  document.addEventListener('keydown', e => { if (e.key === 'Escape' && trigger) { closeDefinition(pinned); e.preventDefault(); } });
  function dismissOutside(e) { if (trigger && !pop.contains(e.target) && !trigger.contains(e.target)) closeDefinition(); }
  document.addEventListener('pointerdown', dismissOutside); document.addEventListener('focusin', dismissOutside);
  window.addEventListener('resize', positionDefinition); window.addEventListener('scroll', positionDefinition, {passive:true});

  function adaptArticle() {
    adaptCallouts();
    for (const pre of art.querySelectorAll('pre')) {
      if (pre.closest('.fig-stage,.fig-controls,.fig-readout,.code-frame')) continue;
      const code = $('code', pre) || pre;
      const lang = String(code.className || '').split(/\s+/).find(c => c.startsWith('language-'))?.slice(9) || '';
      const label = codeLabel(pre, code, lang);
      const w = document.createElement('div'); w.className = 'code-frame'; pre.before(w);
      const bar = document.createElement('div'); bar.className = 'code-bar'; bar.dataset.ui = '';
      bar.dataset.language = label;
      const b = document.createElement('button'); b.className = 'code-copy'; b.type = 'button'; b.title = 'Copy code';
      b.setAttribute('aria-label', b.title); b.innerHTML = copyGlyph; b.addEventListener('click', () => copyText(code, b));
      bar.append(b); w.append(bar, pre); highlight(code, lang);
      pre.tabIndex = 0; pre.setAttribute('aria-label', bar.dataset.language + ' listing');
    }
    for (const table of art.querySelectorAll('table')) {
      if (table.closest('.table-box,.fig-stage,.fig-readout')) continue;
      const w = document.createElement('div'); w.className = 'table-box'; w.setAttribute('role', 'region');
      w.setAttribute('aria-label', 'Table: ' + ($('th', table)?.textContent.trim() || 'comparison'));
      w.tabIndex = 0; table.before(w); w.append(table);
    }
    art.querySelectorAll('figure[data-figure]:not([data-ready])').forEach(adaptFigure);
    annotateTerms();
    headings = [...art.querySelectorAll('h2[id],h3[id]')];
  }
  function decodeHash(s) { try { return decodeURIComponent(s); } catch { return s; } }
  function mark() {
    pending = 0;
    const bar = $('#mobile-nav'), edge = (bar.offsetHeight ? bar : $('.mast')).getBoundingClientRect().bottom + 30;
    let lo = 0, hi = headings.length;
    while (lo < hi) {
      const mid = (lo + hi) >>> 1;
      if (headings[mid].getBoundingClientRect().top <= edge) lo = mid + 1; else hi = mid;
    }
    const id = headings[Math.max(0, lo - 1)]?.id;
    for (const a of toc.querySelectorAll('a[href]')) {
      if (id && decodeHash(a.hash.slice(1)) === id) a.setAttribute('aria-current', 'location');
      else a.removeAttribute('aria-current');
    }
  }
  function queue() { if (!pending) pending = requestAnimationFrame(mark); }
  window.addEventListener('scroll', queue, {passive: true}); window.addEventListener('resize', queue); window.addEventListener('load', queue);
  // Keep the active stage visible when a frame obtains its final viewport size, too.
  function revealStage() {
    const active = strip?.querySelector('[aria-current="step"]');
    if (!active) return;
    const item = active.getBoundingClientRect(), viewport = strip.getBoundingClientRect();
    strip.scrollLeft += Math.min(0, item.left - viewport.left) + Math.max(0, item.right - viewport.right);
  }
  if (strip && 'ResizeObserver' in window) new ResizeObserver(revealStage).observe(strip);
  window.addEventListener('load', revealStage);
  function selectPage(key, chapter) {
    current = art.dataset.page = document.body.dataset.page = key;
    for (const a of chapterLinks) {
      if (a.dataset.bookPage === key) a.setAttribute('aria-current', 'page'); else a.removeAttribute('aria-current');
    }
    groups.forEach(g => { g.open = g.dataset.bookChapter === chapter; });
    if (key === 'glossary') glossaryHome.setAttribute('aria-current', 'page'); else glossaryHome.removeAttribute('aria-current');
    for (const el of strip?.querySelectorAll('[data-stage-chapter]') || []) {
      if (chapter && el.matches('a[href]') && el.dataset.stageChapter === chapter) {
        el.setAttribute('aria-current', 'step');
      } else el.removeAttribute('aria-current');
    }
    revealStage();
  }
  function moveTo(id, focus) {
    // Only this article owns fragment links, even when two chapters use the same id.
    const t = id && id !== art.id ? art.querySelector('#' + CSS.escape(id)) || art : art;
    if (focus) { if (!t.hasAttribute('tabindex')) t.tabIndex = -1; t.focus({preventScroll: true}); }
    if (t === art) window.scrollTo({top: 0, behavior: 'instant'}); else t.scrollIntoView({block: 'start', behavior: 'instant'});
    queue();
  }

  // Parse the glossary index once; page packets stay compressed until actually opened.
  function library() {
    if (!archive) {
      const lib = JSON.parse($('#folio-library').textContent);
      if (lib.schema !== 1 || !lib.pages || !Object.hasOwn(lib.pages, lib.entry)) throw Error('Invalid folio library');
      archive = lib;
      Object.keys(lib.pages).forEach(key => keys.add(key));
    }
    return archive;
  }
  async function unpack(key) {
    const {pages} = library();
    if (!Object.hasOwn(pages, key)) throw Error('Missing folio');
    const meta = pages[key];
    if (['data','title','label'].some(k => typeof meta[k] !== 'string') || (meta.chapter != null && typeof meta.chapter !== 'string')) throw Error('Invalid page metadata');
    const bytes = Uint8Array.from(atob(meta.data), c => c.charCodeAt(0));
    const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
    const payload = JSON.parse(new TextDecoder('utf-8', {fatal:true}).decode(await new Response(stream).arrayBuffer()));
    const parts = {};
    for (const name of ['article','toc','pager','figdir']) {
      if (typeof payload[name] !== 'string') throw Error('Invalid folio fragment: ' + name);
      const t = document.createElement('template'); t.innerHTML = payload[name];
      for (const el of t.content.querySelectorAll('[href^="__BOOK_ROOT__"]')) {
        el.setAttribute('href', root + el.getAttribute('href').slice('__BOOK_ROOT__'.length));
      }
      parts[name] = t.content;
    }
    if (!parts.article.querySelector('h1')) throw Error('Missing folio heading');
    return {meta, parts};
  }
  function historyRoute() {
    const state = history.state?.bookRoute;
    return state && keys.has(state.key) && typeof state.id === 'string' ? state : {key: start, id: decodeHash(location.hash.slice(1))};
  }
  function record(key, id) {
    const old = historyRoute();
    if (old.key === key && old.id === id) return;
    // No synthetic URL or parent access: srcdoc/blob may forbid *any* URL change.
    // A same-document history entry still records the logical page and anchor.
    try { history.pushState({bookRoute: {key, id}}, ''); } catch { /* Reading does not depend on History API permission. */ }
  }
  const returnLink = $('#glossary-back');
  let readingPlace = null;
  async function navigate(key, id, push, returning = false) {
    const version = ++routeVersion;
    const from = current, fromTerm = trigger;
    const place = key === 'glossary' && from !== key ? {key: from, y: scrollY, term: fromTerm?.dataset.glossaryTerm,
      occurrence: fromTerm ? [...art.querySelectorAll('button[data-glossary-term]')].indexOf(fromTerm) : -1} : null;
    closeMenus(); closeDefinition();
    try {
      if (current !== key) {
        if (typeof DecompressionStream !== 'function') throw Error('gzip unavailable');
        const {meta, parts} = await unpack(key);
        if (version !== routeVersion) return;
        art.replaceChildren(parts.article); toc.replaceChildren(parts.toc);
        pager.replaceChildren(parts.pager); figdir.replaceChildren(parts.figdir);
        $('#folio-label').textContent = meta.label;
        document.title = meta.title + ' · The slean compiler book';
        selectPage(key, meta.chapter);
        adaptArticle();
      }
    } catch (error) {
      if (version !== routeVersion) return;
      console.warn('Could not display book page ' + key, error);
      notice.textContent = typeof DecompressionStream !== 'function'
        ? 'This browser cannot decompress other pages in the embedded book. Open the downloaded book’s index.html to follow its links.'
        : 'This embedded page could not be read. Open the downloaded book’s index.html to continue.';
      notice.hidden = false; notice.focus(); return;
    }
    notice.hidden = true;
    if (place) readingPlace = place;
    returnLink.hidden = key !== 'glossary' || !readingPlace;
    if (!returnLink.hidden) {
      returnLink.dataset.bookPage = readingPlace.key;
      returnLink.setAttribute('href', root + readingPlace.key + '.html');
    }
    if (push) record(key, id);
    if ((returning || !push) && from === 'glossary' && key === readingPlace?.key) {
      const term = art.querySelectorAll('button[data-glossary-term]')[readingPlace.occurrence];
      (term && term.dataset.glossaryTerm === readingPlace.term ? term : art).focus({preventScroll:true});
      window.scrollTo({top:readingPlace.y, behavior:'instant'}); queue();
    } else moveTo(id, push);
  }
  function pageForPath(path) {
    const url = new URL(path, physicalBase);
    return decodeHash(url.pathname.slice(1)).replace(/\.html$/, '');
  }
  const home = $('[data-book-home]'); home.dataset.bookPage = pageForPath(home.getAttribute('href'));
  document.addEventListener('click', e => {
    if (e.defaultPrevented || e.button !== 0 || e.ctrlKey || e.metaKey || e.altKey || e.shiftKey) return;
    const a = e.target.closest?.('a[href]');
    if (!a || a.hasAttribute('download') || (a.target && a.target !== '_self')) return;
    const raw = a.getAttribute('href').trim();
    // Only book-relative links participate. In particular every source link keeps its
    // native browsing context, menu, modifier behavior and the embedder's sandbox policy.
    if (!raw || /^[a-z][\w+.\-]*:|^\/|\\/i.test(raw)) return;
    const i = raw.indexOf('#'), file = i < 0 ? raw : raw.slice(0, i), id = i < 0 ? '' : decodeHash(raw.slice(i + 1));
    if (file && !file.endsWith('.html')) return;
    const key = !file ? current : a.dataset.bookPage || pageForPath(file);
    if (!keys.has(key) && key !== current) return;
    if (!embedded) { closeMenus(); closeDefinition(); return; } // Real files, fragments, back/forward, copy link: all native.
    if (current !== key && !window.DecompressionStream && window.origin !== 'null' && /^https?:$/.test(location.protocol)) {
      closeMenus(); return;
    }
    e.preventDefault(); void navigate(key, id, true, a === returnLink);
  });
  window.addEventListener('popstate', () => {
    if (embedded) { const {key, id} = historyRoute(); void navigate(key, id, false); } else { closeMenus(); queue(); }
  });
  glossaryIndex();
  selectPage(start, archive?.pages[start]?.chapter ?? (start.includes('/') ? start.split('/')[0] : '')); adaptArticle(); queue();
  const initial = embedded ? historyRoute() : {key: start, id: decodeHash(location.hash.slice(1))};
  if (initial.key !== start || initial.id) {
    requestAnimationFrame(() => { if (!routeVersion) void navigate(initial.key, initial.id, false); });
  }
  document.documentElement.dataset.readerReady = 'true';
})();
