//! All navigation evidence comes from Chromium DOM and native clicks. Only the
//! expected heading text, destinations, and source anchors come from book metadata.
use super::*;
use crate::book::{href_from, norm};
use std::collections::BTreeSet;
pub fn embed(b: &Driver, html: &str) -> R<()> {
    // Use a real standalone wrapper document, not the synthetic initial empty
    // browsing context. No site-relative base URL, CSS, scripts or origin grants.
    b.go("data:text/html;charset=utf-8,<!doctype%20html><title>Offline%20archive%20host</title><body></body>")?;
    let f=b.async_js("const [html,done]=arguments;document.body.style='margin:0';const f=document.createElement('iframe');f.style='display:block;border:0;width:100vw;height:100vh';f.setAttribute('sandbox','allow-scripts');f.onload=()=>done(f);f.srcdoc=html;document.body.append(f)",json!([html]))?;
    b.cmd("POST", "/frame", Some(json!({"id":f})))?;
    b.paint()?;
    ensure(
        b.js("return [location.href,origin,window!==top]", json!([]))?
            == json!(["about:srcdoc", "null", true]),
        "sandbox not opaque",
    )
}
fn click(b: &mut Driver, js: &str, args: Value) -> R<()> {
    let e = b.js(js, args)?;
    ensure(!e.is_null(), format!("no eligible element: {js}"))?;
    b.click(e)?;
    b.paint()
}
pub fn theme(b: &mut Driver, want: &str) -> R<()> {
    for i in 0..=3 {
        if b.js("return document.documentElement.dataset.theme", json!([]))? == want {
            return Ok(());
        }
        if i < 3 {
            click(
                b,
                "return document.getElementById('theme-toggle')",
                json!([]),
            )?
        }
    }
    Err(format!("native theme did not reach {want}").into())
}
const INVENTORY: &str = r#"const a=document.querySelector('#reader-article');if(!a)throw Error('missing article');const all=(s,n=document)=>[...n.querySelectorAll(s)],vis=e=>e.checkVisibility({visibilityProperty:true})&&e.getBoundingClientRect().width>0;const label=e=>e?.textContent.trim();const rows=s=>all(s+' a').map(x=>({key:x.getAttribute('data-book-page'),href:x.getAttribute('href'),title:label(x.querySelector(s==='#pager'?':scope > span':'[data-nav-title]')),direction:label(x.querySelector(':scope > small')),current:x.getAttribute('aria-current'),groups:(()=>{let a=x.closest('details'),gs=[];while(a){gs.push({open:a.open,summary:label(a.querySelector(':scope>summary')),inSummary:a.querySelector(':scope>summary')?.contains(x)});a=a.parentElement.closest('details')}return gs})()}));const headings=all('h1,h2,h3,h4,h5,h6',a).filter(vis).map(h=>({level:+h.tagName[1],id:h.id,text:label(h)}));const start=all('h2,h3',a).find(x=>label(x).toLowerCase()==='sources'),next=start&&all('h1,h2,h3',a).find(x=>+x.tagName[1]<=+start.tagName[1]&&(start.compareDocumentPosition(x)&4));const src=e=>start&&(start.compareDocumentPosition(e)&4)&&(!next||(e.compareDocumentPosition(next)&4));const sources=all('a[href]',a).filter(src).map(x=>({text:label(x),href:x.getAttribute('href'),protocol:x.protocol,target:x.target,rel:[...x.relList]}));return {title:document.title,h1:all('body h1').filter(vis).map(label),heads:headings,ids:all('[id]').map(n=>n.id),figures:all('figure[data-figure]',a).map(f=>({id:f.dataset.figure,anchor:f.id,ready:!!f.querySelector('svg')})),sources,sourceLines:all('li',a).filter(src).map(x=>{const own=x.cloneNode(true);own.querySelectorAll('ul,ol').forEach(c=>c.remove());return label(own)}),sidebar:rows('#chapter-nav'),pager:rows('#pager'),sections:all('#section-nav a[href]').map(x=>x.getAttribute('href')),allLinks:all('a[href]').map(x=>({href:x.getAttribute('href'),key:x.getAttribute('data-book-page')})),width:innerWidth,height:innerHeight,client:document.documentElement.clientWidth,scroll:Math.max(document.documentElement.scrollWidth,document.body.scrollWidth),images:all('img').filter(i=>i.complete&&!i.naturalWidth).map(i=>i.src)};"#;
pub fn snapshot(q: &Qa) -> R<Value> {
    q.b.js(INVENTORY, json!([]))
}
fn strings(v: &Value) -> R<Vec<String>> {
    v.as_array()
        .ok_or("expected array")?
        .iter()
        .map(text)
        .collect()
}
fn split_href(h: &str) -> (&str, &str) {
    h.split_once('#').unwrap_or((h, ""))
}
fn dest(q: &Qa, from: &str, i: usize, href: &str) -> R<usize> {
    let (file, _) = split_href(href);
    if file.is_empty() {
        return Ok(i);
    }
    let home = href_from(from, "index.html");
    if file == home {
        return Ok(q.book.entry);
    }
    let prefix = "../".repeat(from.bytes().filter(|c| *c == b'/').count());
    let dest = q
        .book
        .pages
        .iter()
        .position(|p| href_from(from, &p.href) == file || format!("{prefix}{}", p.href) == file)
        .ok_or_else(|| format!("{from}: noncanonical or unpublished href {href}"))?;
    Ok(dest)
}
pub fn audit(q: &Qa, i: usize, from: &str, v: &Value, w: u32) -> R<Value> {
    let p = &q.book.pages[i];
    ensure(
        strings(&v["h1"])? == [p.title.clone()],
        format!("{from}: H1 {} != {}", v["h1"], p.title),
    )?;
    let heads = v["heads"].as_array().ok_or("missing headings")?;
    let actual: Vec<_> = heads
        .iter()
        .filter(|h| h["level"] == 2)
        .map(|h| h["text"].as_str().unwrap())
        .collect();
    let exp: Vec<_> = p
        .heads
        .iter()
        .filter(|(l, _)| *l == 2)
        .map(|(_, h)| h.as_str())
        .collect();
    ensure(actual == exp, format!("{from}: H2 manuscript mismatch"))?;
    ensure(
        v["width"] == w
            && v["height"] == if w == 390 { 844 } else { 1000 }
            && v["scroll"].as_i64().unwrap() <= v["client"].as_i64().unwrap() + 1,
        format!(
            "{from} viewport/overflow: {}x{} scroll {} client {}",
            v["width"], v["height"], v["scroll"], v["client"]
        ),
    )?;
    ensure(v["images"] == json!([]), "broken image")?;
    let figs = v["figures"].as_array().unwrap();
    ensure(
        figs.iter()
            .map(|f| f["id"].as_str().unwrap())
            .eq(p.figs.iter().map(String::as_str)),
        "rendered figures differ from manifest",
    )?;
    for f in figs {
        ensure(
            f["ready"] == true,
            format!("unimplemented figure {}", f["id"]),
        )?
    }
    let ids = strings(&v["ids"])?;
    let mut fragments = vec![];
    for l in v["allLinks"].as_array().unwrap() {
        let href = text(&l["href"])?;
        if href.starts_with("https://")
            || href.starts_with("http://")
            || href.starts_with("mailto:")
        {
            continue;
        }
        if split_href(&href).0 == href_from(from, "glossary.html") {
            continue;
        } // audited separately against auxiliary metadata + actual glossary targets
        let d = dest(q, from, i, &href)?;
        if let Some(k) = l["key"].as_str() {
            ensure(
                q.book.pages[d].key == k,
                format!("canonical href mismatch {href} for {k}"),
            )?
        }
        let (_, frag) = split_href(&href);
        if !frag.is_empty() {
            if d == i {
                ensure(
                    ids.iter().any(|s| s == frag),
                    format!("dangling fragment {href}"),
                )?
            }
            fragments.push(json!([q.book.pages[d].key, frag]));
        }
    }
    let mut seen = BTreeSet::new();
    let mut marked = vec![];
    for n in v["sidebar"].as_array().unwrap() {
        let k = text(&n["key"])?;
        let d = q.book.id(&k)?;
        let b = &q.book.pages[d];
        ensure(
            n["title"] == b.title,
            format!(
                "sidebar label for {k}: {} expected {:?}",
                n["title"], b.title
            ),
        )?;
        ensure(
            dest(q, from, i, &text(&n["href"])?)? == d,
            "sidebar href/key mismatch",
        )?;
        ensure(
            seen.insert(k.clone()),
            format!("duplicate sidebar link {k}"),
        )?;
        ensure(
            n["groups"].as_array().is_some_and(|g| !g.is_empty()),
            format!("{k}: sidebar link is not nested in a chapter disclosure"),
        )?;
        if n["current"] == "page" {
            marked.push(k.clone())
        }
        for g in n["groups"].as_array().unwrap() {
            ensure(
                g["open"] == (b.chapter == p.chapter),
                format!("wrong initial disclosure for {k} on {}: {g}", p.key),
            )?;
            ensure(
                g["summary"].as_str().is_some_and(|s| !s.trim().is_empty()),
                "unlabeled chapter disclosure",
            )?
        }
    }
    ensure(
        seen.len() == q.book.pages.len(),
        format!("sidebar covers {}/{} pages", seen.len(), q.book.pages.len()),
    )?;
    ensure(
        marked == [p.key.clone()],
        format!("wrong active chapter {marked:?}"),
    )?;
    let mut prev = vec![];
    let mut next = vec![];
    for n in v["pager"].as_array().unwrap() {
        let k = text(&n["key"])?;
        let d = q.book.id(&k)?;
        ensure(
            n["title"] == q.book.pages[d].title,
            format!(
                "footer label for {k}: {} expected {:?}",
                n["title"], q.book.pages[d].title
            ),
        )?;
        ensure(
            dest(q, from, i, &text(&n["href"])?)? == d,
            "footer href/key mismatch",
        )?;
        let dir = text(&n["direction"])?.to_lowercase();
        if dir.contains("prev") {
            prev.push(d)
        } else if dir.contains("next") {
            next.push(d)
        } else {
            return Err(format!("unknown pager direction {dir}").into());
        }
    }
    ensure(
        prev == i.checked_sub(1).into_iter().collect::<Vec<_>>()
            && next
                == ((i + 1 < q.book.pages.len()).then_some(i + 1))
                    .into_iter()
                    .collect::<Vec<_>>(),
        format!("wrong footer neighbors {prev:?}/{next:?} at {i}"),
    )?;
    let refs = v["sources"].as_array().unwrap();
    let mut found = vec![];
    for r in refs {
        let u = text(&r["href"])?;
        ensure(
            u.starts_with("https://")
                && r["protocol"] == "https:"
                && r["target"] == "_blank"
                && strings(&r["rel"])?.iter().any(|x| x == "noopener"),
            format!("unsafe/malformed source anchor {r}"),
        )?;
        found.push((u, norm(&text(&r["text"])?)))
    }
    ensure(
        found == p.sources,
        format!(
            "{from}: source href/text mismatch, expected {:?}, got {found:?}",
            p.sources
        ),
    )?;
    ensure(
        strings(&v["sourceLines"])?
            .iter()
            .map(|s| norm(s))
            .eq(p.source_lines.iter().cloned()),
        format!("{from}: source-list text changed"),
    )?;
    let toc = strings(&v["sections"])?;
    for h in heads.iter().filter(|h| h["level"] == 2 || h["level"] == 3) {
        let id = text(&h["id"])?;
        ensure(
            !id.is_empty() && toc.iter().any(|s| split_href(s).1 == id),
            format!("TOC missing section {id}"),
        )?
    }
    Ok(
        json!({"title":p.title,"sourceLinks":refs,"sidebarEntries":seen.len(),"previous":prev,"next":next,"fragments":fragments}),
    )
}
fn selector(b: &Driver, scope: &str, href: &str) -> R<Value> {
    b.js("const [s,u]=arguments;return [...document.querySelectorAll(s+' a[href]')].find(a=>a.getAttribute('href')===u)||null",json!([scope,href]))
}
fn reveal(b: &mut Driver, scope: &str, href: &str) -> R<()> {
    let args = json!([scope, href]);
    for _ in 0..5 {
        let e = selector(b, scope, href)?;
        ensure(!e.is_null(), format!("missing {scope} {href}"))?;
        let action=b.js(r#"const [e,s]=arguments;const shown=n=>n&&n.checkVisibility({visibilityProperty:true})&&n.getBoundingClientRect().width>0;const closed=[];for(let p=e.parentElement;p;p=p.parentElement)if(p.matches('details:not([open])')&&!p.querySelector(':scope>summary')?.contains(e))closed.unshift(p);const d=closed.find(p=>shown(p.querySelector(':scope>summary')));if(d)return {btn:d.querySelector(':scope>summary')};if(shown(e))return {link:e};const id=s.includes('section')?'sections-toggle':'chapters-toggle',b=document.getElementById(id);if(shown(b)&&b.getAttribute('aria-expanded')!=='true')return {btn:b};return {};"#,json!([e,scope]))?;
        if !action["link"].is_null() {
            b.click(action["link"].clone())?;
            return b.paint();
        }
        ensure(
            !action["btn"].is_null(),
            format!("no visible disclosure to reach {args}"),
        )?;
        b.click(action["btn"].clone())?;
        b.paint()?
    }
    Err("nested disclosure depth exceeded".into())
}
fn target(b: &Driver, id: &str) -> R<Value> {
    let v=b.js(r#"const e=document.getElementById(arguments[0]);if(!e)return null;const r=e.getBoundingClientRect(),point=document.elementFromPoint(Math.min(innerWidth-1,Math.max(1,r.left+Math.min(r.width/2,50))),Math.min(innerHeight-1,Math.max(1,r.top+Math.min(r.height/2,16))));return {id:e.id,top:r.top,hit:point?.tagName+'#'+point?.id+'.'+point?.className,openRail:[...document.querySelectorAll('aside.open')].map(a=>a.id),glossaryOpen:!document.getElementById('glossary-popup')?.hidden,visible:r.bottom>0&&r.top<innerHeight&&r.width>0&&!!point&&e.contains(point),focused:document.activeElement?.id,hash:decodeURIComponent(location.hash.slice(1))};"#,json!([id]))?;
    ensure(
        v["visible"] == true,
        format!("unreached or obscured target {id}: {v}"),
    )?;
    Ok(v)
}
pub fn open(q: &Qa, file: &str, opaque: bool) -> R<()> {
    if opaque {
        embed(&q.b, &fs::read_to_string(q.site.join(file))?)
    } else {
        q.open_file(file, "")
    }
}
pub fn gestures(q: &mut Qa, i: usize, file: &str, w: u32, opaque: bool) -> R<Value> {
    q.b.viewport(w)?;
    open(q, file, opaque)?;
    let v = snapshot(q)?;
    for (name, id) in [("chapters", "chapter-nav"), ("sections", "section-nav")] {
        if w == 390 {
            let toggle = format!("{name}-toggle");
            let expanded=q.b.js("const t=document.getElementById(arguments[0]);return t?.checkVisibility()&&t.getAttribute('aria-expanded')==='false'",json!([toggle]))?;
            ensure(
                expanded == true,
                format!("hidden or already-open mobile {toggle}"),
            )?;
            let e = q.b.js(
                "return document.getElementById(arguments[0])",
                json!([toggle]),
            )?;
            q.b.click(e.clone())?;
            q.b.paint()?;
            let visible=q.b.js("return document.getElementById(arguments[0]).checkVisibility()&&document.getElementById(arguments[1]).getAttribute('aria-expanded')==='true'",json!([id,toggle]))?;
            ensure(visible == true, format!("{toggle} did not expose {id}"))?;
            q.b.click(e)?;
            q.b.paint()?;
        }
    }
    let mut moves = vec![];
    for href in strings(&v["sections"])? {
        reveal(&mut q.b, "#section-nav", &href)?;
        let id = split_href(&href).1;
        let seen = target(&q.b, id)?;
        ensure(
            seen["hash"] == id || seen["focused"] == id,
            "fragment click has neither focus nor URL",
        )?;
        moves.push(seen)
    }
    // Every figure must be reachable by direct file fragment and by the native directory in the sandbox.
    for f in v["figures"].as_array().unwrap() {
        let id = text(&f["anchor"])?;
        ensure(!id.is_empty(), "figure missing deep-link ID")?;
        let l=q.b.js("const id=arguments[0];return [...document.querySelectorAll('nav a[href]')].filter(a=>a.getAttribute('href').split('#')[1]===id).map(a=>a.getAttribute('href'))",json!([id]))?;
        let href = strings(&l)?
            .into_iter()
            .find(|h| dest(q, file, i, h).is_ok_and(|d| d == i))
            .ok_or_else(|| format!("figure directory missing {id}"))?;
        reveal(&mut q.b, "nav", &href)?;
        moves.push(target(&q.b, &id)?);
        if !opaque {
            q.open_file(file, &format!("#{id}"))?;
            target(&q.b, &id)?;
        }
    }
    if !opaque {
        for href in strings(&v["sections"])? {
            let id = split_href(&href).1;
            q.open_file(file, &format!("#{id}"))?;
            target(&q.b, id)?;
        }
    }
    let mut routes = vec![];
    for (scope, rows) in [("#pager", &v["pager"]), ("#chapter-nav", &v["sidebar"])] {
        for l in rows.as_array().unwrap() {
            let k = text(&l["key"])?;
            let d = q.book.id(&k)?;
            open(q, file, opaque)?;
            reveal(&mut q.b, scope, &text(&l["href"])?)?;
            if opaque && d != i {
                // Wait for the archive's asynchronous decompression + DOM swap, not a fixed delay.
                let ready=q.b.async_js(r#"const [want,done]=arguments;const matches=()=>document.querySelector('#reader-article h1')?.textContent.trim()===want;if(matches()){done(true);return}const obs=new MutationObserver(()=>{if(matches()){obs.disconnect();clearTimeout(timer);done(true)}}),timer=setTimeout(()=>{obs.disconnect();done(false)},3000);obs.observe(document.body,{subtree:true,childList:true,characterData:true});"#,json!([q.book.pages[d].title]))?;
                ensure(
                    ready == true,
                    format!(
                        "opaque archive did not open {} after {scope} click",
                        q.book.pages[d].key
                    ),
                )?;
            }
            let h = q.b.js(
                "return document.querySelector('#reader-article h1')?.textContent.trim()",
                json!([]),
            )?;
            ensure(
                h == q.book.pages[d].title,
                format!("native {scope} from {file} to {k} rendered {h}"),
            )?;
            if opaque {
                ensure(
                    q.b.js("return [origin,window!==top]", json!([]))? == json!(["null", true]),
                    "left opaque archive",
                )?
            } else {
                let got = q.b.js("return location.href.split('#')[0]", json!([]))?;
                let expected = file_url(&q.site.join(&q.book.pages[d].href));
                ensure(
                    got == expected
                        || (file == "index.html" && d == i && got == file_url(&q.site.join(file))),
                    format!("wrong physical destination {got} expected {expected}"),
                )?
            }
            routes.push(json!([scope, k, h]));
        }
    }
    Ok(
        json!({"origin":if opaque{"opaque"}else{"file"},"sectionsAndFigures":moves,"nativeRoutes":routes}),
    )
}
