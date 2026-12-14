//! Unified reader affordances. All comparisons use native DOM and independent goldens;
//! assertions do not bless whatever happens to be on screen as the expected text.
use super::*;
fn wait_title(b: &Driver, title: &str) -> R<()> {
    let done=b.async_js("const [want,done]=arguments,has=()=>document.querySelector('#reader-article h1,main h1')?.textContent.trim()===want;if(has()){done(true);return}const timer=setTimeout(()=>{obs.disconnect();done(false)},3000),obs=new MutationObserver(()=>{if(has()){clearTimeout(timer);obs.disconnect();done(true)}});obs.observe(document.body,{childList:true,subtree:true,characterData:true});",json!([title]))?;
    ensure(
        done == true,
        format!("archive did not load target H1 {title}"),
    )
}
fn k(b: &Driver, s: &str) -> R<()> {
    b.cmd("POST","/actions",Some(json!({"actions":[{"type":"key","id":"reader-keys","actions":[{"type":"keyDown","value":s},{"type":"keyUp","value":s}]}]})))?;
    b.paint()
}
fn tap(b: &Driver, e: Value) -> R<()> {
    b.cmd("POST","/actions",Some(json!({"actions":[{"type":"pointer","id":"reader-finger","parameters":{"pointerType":"touch"},"actions":[{"type":"pointerMove","origin":e,"x":0,"y":0,"duration":0},{"type":"pointerDown","button":0},{"type":"pointerUp","button":0}]}]})))?;
    b.paint()
}
fn stage(q: &Qa, chapter: Option<u32>, file: &str) -> R<Value> {
    let rows=q.b.js(r#"return [...document.querySelectorAll('#stage-strip [data-stage-chapter]')].map(e=>{const a=e.matches('a')?e:e.querySelector('a');let box=e.getBoundingClientRect();return {cy:box.y+box.height/2,stage:e.dataset.stageChapter,href:a?.getAttribute('href')??null,current:e.getAttribute('aria-current')||a?.getAttribute('aria-current'),label:e.textContent.trim(),visible:e.checkVisibility()&&e.getBoundingClientRect().width>0}});"#,json!([]))?;
    let list = rows.as_array().ok_or("stage list")?;
    ensure(
        list.len() == 9,
        format!("{file}: {} stages, need 9", list.len()),
    )?;
    let middle = list[0]["cy"].as_f64().ok_or("missing stage geometry")?;
    ensure(
        list.iter()
            .all(|v| v["cy"].as_f64().is_some_and(|y| (y - middle).abs() < 3.)),
        format!("{file}: stages must form a horizontal strip, not a nine-line list"),
    )?;
    for (n, s) in list.iter().enumerate() {
        let n = n as u32 + 1;
        let id = text(&s["stage"])?;
        let num = id.split('-').next().unwrap().parse::<u32>()?;
        ensure(
            num == n && s["visible"] == true && s["label"].as_str().is_some_and(|x| !x.is_empty()),
            format!("{file}: stage {n} missing, hidden or out of order: {s}"),
        )?;
        let active = chapter == Some(n);
        ensure(
            (s["current"] == "step") == active,
            format!("{file}: wrong active stage {n}: {s}"),
        )?;
        if let Some(p) = q.book.pages.iter().find(|p| p.chapter == n) {
            let href = text(&s["href"])?;
            let relative = book::href_from(file, &p.href);
            let rooted = "../".repeat(file.matches('/').count()) + &p.href;
            ensure(
                href == relative || href == rooted,
                format!("{file}: stage {n} -> {href} rather than {}", p.href),
            )?
        } else {
            ensure(s["href"].is_null(), format!("unpublished stage {n} linked"))?
        }
    }
    Ok(rows)
}
fn library(q: &Qa) -> R<Value> {
    let g=q.b.js("const n=document.querySelector('#folio-library,script[data-book-library]');const x=n&&JSON.parse(n.textContent);return x?.glossary??null",json!([]))?;
    ensure(
        !g.is_null() && g == q.book.reviewed_terms,
        "embedded library.glossary differs from reviewed build input",
    )?;
    Ok(g)
}
fn terms(v: &Value) -> Vec<&Value> {
    if let Some(v) = v.as_array() {
        return v.iter().collect();
    }
    if let Some(es) = v.get("terms").or(v.get("entries")) {
        return terms(es);
    }
    v.as_object()
        .map(|m| m.values().filter(|v| v.is_object()).collect())
        .unwrap_or_default()
}
fn term_slug(e: &Value) -> Option<&str> {
    e.get("slug")
        .or(e.get("id"))
        .or(e.get("key"))
        .and_then(Value::as_str)
}
fn term_def(e: &Value) -> Option<&str> {
    e.get("definition")
        .or(e.get("description"))
        .or(e.get("meaning"))
        .or(e.get("text"))
        .and_then(Value::as_str)
}
fn head(q: &Qa, file: &str) -> R<()> {
    let expected = book::href_from(file, "glossary.html");
    let v=q.b.js("return [...document.querySelectorAll('header a[href], .mast a[href]')].filter(a=>a.checkVisibility()).map(a=>[a.getAttribute('href'),a.textContent.trim()])",json!([]))?;
    ensure(
        v.as_array().is_some_and(|rs| {
            rs.iter()
                .any(|r| r[0] == expected && r[1].as_str().is_some_and(|s| !s.is_empty()))
        }),
        format!("{file}: missing visible masthead glossary link {expected}"),
    )
}
pub fn globe(q: &Qa) -> R<Value> {
    let file = "glossary.html";
    q.open_file(file, "")?;
    let v=q.b.js("const a=document.querySelector('#reader-article')||document.querySelector('main');return [a?.querySelector('h1')?.textContent.trim(),Object.fromEntries([...a.querySelectorAll('dt[id],h2[id]')].filter(e=>e.nextElementSibling?.matches('dd,p')).map(e=>[e.id,[e.innerText,e.nextElementSibling.innerText]]))]",json!([]))?;
    ensure(
        v[0] == q.book.glossary_title,
        "auxiliary H1 differs from manifest",
    )?;
    let entries = library(q)?;
    let terms = terms(&entries);
    ensure(!terms.is_empty(), "empty reviewed glossary")?;
    let mut ids = vec![];
    for t in terms {
        let slug = term_slug(t).ok_or("glossary entry lacks id/slug")?;
        let def = term_def(t).ok_or("glossary lacks definition")?;
        let anchor = [
            slug.to_owned(),
            format!("term-{slug}"),
            format!("glossary-{slug}"),
        ]
        .into_iter()
        .find(|id| v[1].get(id).is_some())
        .ok_or_else(|| format!("glossary: no article term/definition pair for {slug}"))?;
        let pair = &v[1][&anchor];
        let alias = t["aliases"]
            .as_array()
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .collect::<Vec<_>>()
                    .join(", ")
            })
            .unwrap_or_default();
        let expected = if alias.is_empty() {
            def.to_owned()
        } else {
            format!("{def} Aliases: {alias}")
        };
        ensure(
            book::norm(&text(&pair[1])?) == book::norm(&expected)
                && t["term"].as_str().is_none_or(|n| {
                    pair[0]
                        .as_str()
                        .is_some_and(|actual| book::norm(actual) == book::norm(n))
                }),
            format!("glossary: wrong definition or term for {slug}"),
        )?;
        ids.push(anchor)
    }
    let s = stage(q, None, file)?;
    Ok(json!({"anchors":ids,"stageCount":s.as_array().unwrap().len()}))
}
fn authored_provenance(literal: &str) -> Option<&'static str> {
    let line = literal.lines().next()?.trim_start();
    let v = ["--", "//", "/*", "# "]
        .into_iter()
        .find_map(|m| line.strip_prefix(m))?
        .trim();
    [
        "Lean 4 (stock)",
        "slean (Rust)",
        "Compiled IR",
        "Lean source",
        "Compiled C",
        "Illustrative",
        "Layout",
    ]
    .into_iter()
    .find(|s| {
        v == *s
            || v.strip_prefix(s)
                .is_some_and(|r| r.starts_with([':', ';', ',', '(', ' ']))
    })
}
pub fn inspect(q: &Qa, i: usize, file: &str) -> R<Value> {
    let p = &q.book.pages[i];
    let stages = stage(q, Some(p.chapter), file)?;
    head(q, file)?;
    let lib = library(q)?;
    let reviewed = terms(&lib);
    ensure(!reviewed.is_empty(), "no reviewed glossary entries")?;
    let v=q.b.js(r#"const art=document.querySelector('#reader-article');const vis=e=>e&&e.checkVisibility({visibilityProperty:true})&&e.getBoundingClientRect().width>0;const sel=arguments[0];const get=(e)=>{const c=e.cloneNode(true);c.querySelectorAll('[data-ui],[role=tooltip],[role=dialog],[data-glossary-popup],[data-callout-label]').forEach(n=>n.remove());return c.textContent};const blocks=[...art.querySelectorAll(sel)].filter(e=>!e.closest('[data-ui],[data-stage],[data-controls],[role=tooltip],[role=dialog],[data-glossary-popup],[data-callout-label]')).map(e=>[e.localName,get(e)]);const listings=[...art.querySelectorAll('pre')].map(pre=>{const code=pre.querySelector('code')||pre,frame=pre.closest('.code-frame,[data-listing],figure')||pre.parentElement,bar=frame.querySelector('.code-bar,[data-code-label],[data-listing-label]');let lab=bar&&bar.innerText.trim();if(!lab&&bar){const before=getComputedStyle(bar,'::before').content;lab=before?.replace(/^"|"$/g,'');if(lab==='none'||lab==='normal')lab=''}return {lang:(code.className||'').replace('language-',''),label:lab,shown:vis(bar),sample:code.textContent.slice(0,160)}});const glossary=[...art.querySelectorAll('[data-glossary-term]')].filter(vis).map(e=>({id:e.dataset.glossaryTerm,label:e.innerText,dotted:[getComputedStyle(e).textDecorationStyle,getComputedStyle(e).borderBottomStyle].includes('dotted'),tab:e.tabIndex}));const cards=[...art.querySelectorAll('[data-callout]')].filter(vis).map(e=>{const box=e.closest('[role=note]')||e.querySelector('[role=note]')||e;return {kind:e.dataset.callout,label:box.innerText.trim(),note:box.getAttribute('role'),class:box.className,variant:box.dataset.variant,elevation:box.dataset.elevation,title:box.ariaLabel}});return {blocks,listings,glossary,cards};"#,json!([p.golden["block_selector"].as_str().unwrap_or("h1,h2,h3,h4,h5,h6,p,pre,th,td,li,figure>header,figcaption")]))?;
    let rows = v["blocks"].as_array().unwrap();
    let exp = p.golden["blocks"].as_array().unwrap();
    ensure(
        rows.len() == exp.len(),
        format!(
            "{file}: article block count {} != golden {}",
            rows.len(),
            exp.len()
        ),
    )?;
    for ((j, b), g) in rows.iter().enumerate().zip(exp) {
        let tag = text(&g["path"])?;
        ensure(
            b[0] == tag.split('/').next_back().unwrap() && b[1] == g["text"],
            format!(
                "{file}: exact {tag} text mismatch at block {j}, manuscript lines {}: expected {} chars, rendered {} chars",
                g["source_lines"],
                g["text"].as_str().unwrap_or("").len(),
                b[1].as_str().unwrap_or("").len()
            ),
        )?
    }
    let pre = exp
        .iter()
        .filter(|g| {
            g["path"]
                .as_str()
                .is_some_and(|k| k.split('/').next_back() == Some("pre"))
        })
        .collect::<Vec<_>>();
    let actual = v["listings"]
        .as_array()
        .ok_or("missing rendered listing array")?;
    ensure(
        actual.len() == pre.len(),
        format!(
            "{file}: {} source fences, {} observed",
            pre.len(),
            actual.len()
        ),
    )?;
    for (l, g) in actual.iter().zip(pre) {
        let lang = text(&l["lang"])?;
        let lab = l["label"].as_str().unwrap_or("");
        if let Some(want) = authored_provenance(g["text"].as_str().unwrap_or("")) {
            ensure(
                lab == want,
                format!(
                    "{file} lines {}: authored provenance {want:?} rendered as {lab:?}",
                    g["source_lines"]
                ),
            )?;
        }
        let allowed = match lang.as_str() {
            "rust" => ["slean (Rust)", "Illustrative"].contains(&lab),
            "lean" => [
                "Lean 4 (stock)",
                "Lean source",
                "Compiled IR",
                "Illustrative",
            ]
            .contains(&lab),
            "c" | "cpp" | "c++" => {
                ["Lean 4 (stock)", "Compiled C", "Illustrative", "C", "C++"].contains(&lab)
            }
            "ir" | "lcnf" => lab == "Compiled IR",
            _ => [
                "Compiled IR",
                "Lean source",
                "Lean 4 (stock)",
                "slean (Rust)",
                "Layout",
                "Memory layout",
                "Diagram",
                "Data layout",
                "Listing",
                "Illustrative",
                "Compiled C",
            ]
            .contains(&lab),
        };
        ensure(
            l["shown"] == true && allowed,
            format!("{file}: missing/mismatched visible listing provenance {l}"),
        )?
    }
    for term in v["glossary"].as_array().unwrap() {
        let id = text(&term["id"])?;
        ensure(
            term["dotted"] == true
                && term["tab"].as_i64().unwrap_or(-1) >= 0
                && reviewed.iter().any(|t| term_slug(t) == Some(&id)),
            format!("{file}: unreviewed, undifferentiated or unreachable term {term}"),
        )?
    }
    let authored_cards = p.golden["annotations"].as_array().map_or(0, |rows| {
        rows.iter()
            .filter(|x| x["attribute"] == "data-callout")
            .count()
    });
    ensure(
        v["cards"]
            .as_array()
            .is_some_and(|cs| cs.len() == authored_cards),
        format!(
            "{file}: the rendered callouts do not match the author's annotated positions (expected {authored_cards})"
        ),
    )?;
    let rendered_order = |value: &Value| {
        value.as_array().map(|items| {
            items
                .iter()
                .filter_map(|x| x["kind"].as_str())
                .collect::<Vec<_>>()
                .join("/")
        })
    };
    let expected_order = p.golden["annotations"].as_array().map(|items| {
        items
            .iter()
            .filter(|x| x["attribute"] == "data-callout")
            .filter_map(|x| x["value"].as_str())
            .collect::<Vec<_>>()
            .join("/")
    });
    ensure(
        rendered_order(&v["cards"]) == expected_order,
        format!("{file}: author callout kinds/order differs"),
    )?;
    for c in v["cards"].as_array().unwrap() {
        let label = text(&c["label"])?;
        let required = match c["kind"].as_str() {
            Some("invariant") => "Core invariant",
            Some("tradeoff") => "Key trade-off",
            Some("edge") => "Edge case",
            _ => return Err(format!("unknown editorial callout {}", c["kind"]).into()),
        };
        ensure(
            c["note"] == "note"
                && c["variant"] == "muted"
                && c["elevation"] == "none"
                && c["class"]
                    .as_str()
                    .is_some_and(|s| s.split_whitespace().any(|class| class == "astryx-card"))
                && (label.contains(required) || c["title"] == required),
            format!("{file}: missing named note/card: {c}"),
        )?
    }
    Ok(
        json!({"exactBlocks":rows.len(),"fences":v["listings"],"terms":v["glossary"],"cards":v["cards"],"stageCount":stages.as_array().unwrap().len()}),
    )
}
const POP: &str = r#"const term=document.querySelector('[data-glossary-term]'),links=[...document.querySelectorAll('a[href]')].filter(e=>e.checkVisibility({visibilityProperty:true})&&e.getBoundingClientRect().width&&/glossary\.html#/.test(e.getAttribute('href'))&&e!==term),a=links[0];if(!a)return null;const popup=a.closest('[role=dialog],[role=tooltip],[popover],[data-glossary-popup],.glossary-popover')||a.parentElement;const r=popup.getBoundingClientRect();return {link:a,href:a.getAttribute('href'),text:popup.innerText,onscreen:r.left>=-1&&r.right<=innerWidth+1&&r.bottom>0&&r.top<innerHeight};"#;
pub fn glossary_gesture(q: &mut Qa, i: usize, file: &str, w: u32, opaque: bool) -> R<Value> {
    q.b.viewport(w)?;
    nav::open(q, file, opaque)?;
    let term = q.b.js(
        "return document.querySelector('#reader-article [data-glossary-term]')",
        json!([]),
    )?;
    if term.is_null() {
        return Ok(json!({"terms":0}));
    }
    let id = text(&q.b.js("return arguments[0].dataset.glossaryTerm", json!([term]))?)?;
    let g = library(q)?;
    let ent = terms(&g)
        .into_iter()
        .find(|e| term_slug(e) == Some(&id))
        .ok_or("unknown glossary term")?;
    let def = book::norm(term_def(ent).ok_or("no definition")?);
    let before = q.b.js(
        "return performance.getEntriesByType('resource').length",
        json!([]),
    )?;
    q.b.js(
        "arguments[0].scrollIntoView({block:'center',behavior:'instant'})",
        json!([term]),
    )?;
    q.b.cmd("POST","/actions",Some(json!({"actions":[{"type":"pointer","id":"reader-mouse","parameters":{"pointerType":"mouse"},"actions":[{"type":"pointerMove","origin":term,"x":0,"y":0,"duration":80}]}]})))?;
    q.b.paint()?;
    let after = q.b.js(
        "return performance.getEntriesByType('resource').length",
        json!([]),
    )?;
    ensure(before == after, "hover triggered resource load")?;
    let hovered = q.b.js(POP, json!([]))?;
    ensure(
        hovered["onscreen"] == true
            && book::norm(hovered["text"].as_str().unwrap_or("")).contains(&def),
        "hover did not show the reviewed definition",
    )?;
    // Native pointer focus, dismiss, then reopen using only the keyboard.
    q.b.click(term.clone())?;
    k(&q.b, "\u{e00c}")?;
    ensure(
        q.b.js(POP, json!([]))?.is_null(),
        "Escape did not dismiss definition",
    )?;
    ensure(
        q.b.js(
            "return document.activeElement===arguments[0]",
            json!([term]),
        )? == true,
        "Escape lost term focus",
    )?;
    k(&q.b, "\u{e007}")?;
    let key_popup = q.b.js(POP, json!([]))?;
    ensure(
        key_popup["onscreen"] == true
            && book::norm(key_popup["text"].as_str().unwrap_or("")).contains(&def),
        format!("{id}: Enter did not open reviewed definition in viewport"),
    )?;
    k(&q.b, "\u{e00c}")?;
    tap(&q.b, term.clone())?;
    let touch = q.b.js(POP, json!([]))?;
    ensure(touch["onscreen"] == true, "touch did not open glossary")?;
    let close = q.b.js(
        "return document.querySelector('#glossary-close')",
        json!([]),
    )?;
    tap(&q.b, if close.is_null() { term.clone() } else { close })?;
    ensure(
        q.b.js(POP, json!([]))?.is_null(),
        "touch did not dismiss definition",
    )?;
    tap(&q.b, term.clone())?;
    let touch = q.b.js(POP, json!([]))?;
    ensure(
        touch["onscreen"] == true,
        "touch could not reopen definition",
    )?;
    let href = text(&touch["href"])?;
    let (dest, fragment) = href.split_once('#').ok_or("missing glossary fragment")?;
    ensure(
        dest == book::href_from(file, "glossary.html") && !fragment.is_empty(),
        format!("bad glossary destination {href}"),
    )?;
    ensure(
        dest == book::href_from(file, "glossary.html") && fragment == id,
        format!("wrong definition anchor for {id}: {href}"),
    )?;
    q.b.click(touch["link"].clone())?;
    if opaque {
        wait_title(&q.b, &q.book.glossary_title)?;
    }
    q.b.paint()?;
    let landed=q.b.js("const e=document.getElementById(decodeURIComponent(arguments[0]));return [document.querySelector('main h1,#reader-article h1')?.textContent.trim(),!!e&&e.getBoundingClientRect().bottom>0&&e.getBoundingClientRect().top<innerHeight,document.activeElement?.id,location.href,origin,window!==top]",json!([fragment]))?;
    ensure(
        landed[0] == q.book.glossary_title && landed[1] == true,
        format!("glossary anchor did not land: {landed}"),
    )?;
    stage(q, None, if opaque { file } else { "glossary.html" })?;
    if opaque {
        ensure(
            landed[4] == "null" && landed[5] == true,
            "term link escaped opaque frame",
        )?;
        let back=q.b.js("return [...document.querySelectorAll('[data-glossary-back],#glossary-back,a,button')].find(e=>e.checkVisibility()&&/back to|return to/i.test(e.innerText))||null",json!([]))?;
        ensure(!back.is_null(), "opaque glossary missing return control")?;
        q.b.click(back)?;
        wait_title(&q.b, &q.book.pages[i].title)?;
        q.b.paint()?;
        ensure(
            q.b.js(
                "return document.querySelector('#reader-article h1')?.textContent.trim()",
                json!([]),
            )? == q.book.pages[i].title,
            "opaque glossary return lost article",
        )?;
        ensure(q.b.js("return document.activeElement?.dataset.glossaryTerm||document.activeElement?.closest('[data-glossary-term]')?.dataset.glossaryTerm",json!([]))?==id,"opaque glossary return did not restore term focus")?
    } else {
        ensure(
            landed[3].as_str().is_some_and(|s| {
                s == format!("{}#{fragment}", file_url(&q.site.join("glossary.html")))
            }),
            "wrong physical glossary URL",
        )?
    }
    Ok(
        json!({"terms":1,"term":id,"href":href,"landed":landed,"hoverResourceDelta":0,"keyboardAndTouch":true}),
    )
}
