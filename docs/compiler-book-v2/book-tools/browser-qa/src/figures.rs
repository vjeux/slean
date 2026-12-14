//! Unified book format. The old preview's state machines and reset/readout contracts
//! do NOT apply here. Inspect only visible reader UI; DOM reads never advance a model.
use super::*;
mod components;
mod contrast;
mod controls;
mod environment;
mod execution;
mod introsearch;
mod kernel;
mod storage;
mod syntax;
mod workbench;
pub use components::check as fixture_components;
pub use controls::run as fixture_controls;
pub fn unregistered(id: &str) -> R<Value> {
    Err(format!("unregistered interactive figure oracle {id}; register independent by-hand and geometry expectations before acceptance").into())
}
const SCOPE: &str = "const f=[...document.querySelectorAll('#reader-article figure[data-figure]')].find(e=>e.dataset.figure===arguments[0]);if(!f)throw Error('missing figure '+arguments[0]);const vis=e=>e.checkVisibility({visibilityProperty:true,opacityProperty:true})&&e.getBoundingClientRect().width>0;";
const SNAP: &str = r#"const stage=f.querySelector('[data-stage]')||f, caps=[...f.querySelectorAll('figcaption,[data-caption],.fig-caption,.figure-caption')].filter(vis),svgs=[...stage.querySelectorAll('svg')].filter(e=>vis(e)&&!e.closest('button')),controls=[...f.querySelectorAll('button,input,select,textarea,[role=button],[role=slider],[role=switch],[tabindex="0"]')].filter(e=>vis(e)&&e!==f&&!e.matches('svg')&&!e.closest('svg')),hits=[...f.querySelectorAll('svg [tabindex],svg [role=button],svg [data-act],svg [data-hit]')].filter(vis);const labels=svgs.flatMap(s=>[...s.querySelectorAll('text')].filter(vis).map(t=>t.textContent.trim()));const nums=controls.map(e=>({tag:e.localName,type:e.type||e.getAttribute('role'),name:e.getAttribute('aria-label')||e.textContent.trim()||e.labels?.[0]?.textContent||'',min:e.min,max:e.max,value:e.value,step:e.step}));const shapes=svgs.flatMap((s,si)=>{const r=s.getBoundingClientRect();return [...s.querySelectorAll('rect,circle,ellipse,line,path,polyline,polygon,image,use')].filter(e=>!e.closest('defs,marker,clipPath,mask,button')&&e.checkVisibility({visibilityProperty:true,opacityProperty:true})).map(e=>{const t=e.getBoundingClientRect(),css=getComputedStyle(e),q=x=>Math.round(x*2)/2;return [si,e.localName,q(t.x-r.x),q(t.y-r.y),q(t.width),q(t.height),e.getAttribute('d')||e.getAttribute('points')||'',css.fill,css.stroke,css.opacity]})});return {anchors:svgs.flatMap((s,si)=>{const r=s.getBoundingClientRect();return [...s.querySelectorAll('text')].filter(vis).map(e=>{const b=e.getBoundingClientRect();return {svg:si,x:Math.round(b.x-r.x),y:Math.round(b.y-r.y),label:e.textContent.trim()}})}),cap:caps.map(e=>e.innerText||e.textContent),prose:f.innerText,labels,controls:nums,hits:hits.length,banned:[...f.querySelectorAll('[data-readout],details,summary')].filter(vis).map(e=>e.innerText||e.tagName),state:f.dataset.state?JSON.parse(f.dataset.state):null,shapes,rects:svgs.map(s=>{const r=s.getBoundingClientRect();return [r.left,r.right,r.width,r.height]})};"#;
fn js(b: &Driver, id: &str, code: &str, args: Vec<Value>) -> R<Value> {
    let mut a = vec![json!(id)];
    a.extend(args);
    b.js(&format!("{SCOPE}{code}"), json!(a))
}
fn snapshot(b: &Driver, id: &str) -> R<Value> {
    js(b, id, SNAP, vec![])
}
fn geom(v: &Value) -> R<&Vec<Value>> {
    Ok(v["shapes"].as_array().ok_or("missing geometry")?)
}
fn geometry_diff(a: &Value, b: &Value) -> R<usize> {
    let (a, b) = (geom(a)?, geom(b)?);
    let hist = |v: &Vec<Value>| {
        let mut m = BTreeMap::new();
        for x in v {
            *m.entry(x.to_string()).or_insert(0i32) += 1
        }
        m
    };
    let mut m = hist(a);
    for (k, n) in hist(b) {
        *m.entry(k).or_default() -= n
    }
    Ok(m.values().map(|n| n.unsigned_abs() as usize).sum())
}
fn change(a: &Value, b: &Value, label: &str) -> R<usize> {
    let n = geometry_diff(a, b)?;
    ensure(
        n > 0,
        format!(
            "{label}: changed only text, counters, focus, or hidden telemetry; no rendered non-text shapes changed"
        ),
    )?;
    Ok(n)
}
fn scene(q: &mut Qa, id: &str, label: &str) -> R<Value> {
    let v = snapshot(&q.b, id)?;
    q.trace.push(json!({"figure":id,"action":label,"state":v["state"],"labels":v["labels"],"geometrySha256":digest(v["shapes"].to_string().as_bytes())}));
    Ok(v)
}
fn control(b: &Driver, id: &str, selector: &str, idx: usize) -> R<Value> {
    let e = js(
        b,
        id,
        "return [...f.querySelectorAll(arguments[1])].filter(vis)[arguments[2]]||null",
        vec![json!(selector), json!(idx)],
    )?;
    ensure(!e.is_null(), format!("{id}: no {selector} at {idx}"))?;
    Ok(e)
}
fn key(b: &Driver, e: Value, k: &str) -> R<()> {
    let send = |value: &str| -> R<()> {
        b.cmd("POST","/actions",Some(json!({"actions":[{"type":"key","id":"physical-keyboard","actions":[{"type":"keyDown","value":value},{"type":"keyUp","value":value}]}]})))?;
        Ok(())
    };
    // Start at the title by native pointer, then Tab to the actual element. This
    // tests keyboard reachability instead of synthetic .focus() inside srcdoc.
    let active = || -> R<bool> {
        Ok(b.js("return document.activeElement===arguments[0]", json!([e]))? == true)
    };
    if !active()? {
        let header=b.js("const f=arguments[0].closest('figure');return f.querySelector('header')||f.querySelector('figcaption')",json!([e]))?;
        let eid = text(&header["element-6066-11e4-a52e-4f735466cecf"])?;
        b.js(
            "arguments[0].scrollIntoView({block:'center',behavior:'instant'})",
            json!([header]),
        )?;
        b.cmd("POST", &format!("/element/{eid}/click"), Some(json!({})))?;
        for _ in 0..90 {
            send("\u{e004}")?;
            if active()? {
                break;
            }
        }
    }
    ensure(
        active()?,
        "figure control cannot be reached by native Tab from title",
    )?;
    send(k)?;
    b.paint()
}
const TOGGLE: &str = "button,input[type=checkbox],[role=switch],[role=button]:not(svg *)";
const RANGE: &str = "input[type=range],[role=slider]";
fn assert_intent(v: &Value, intent: &Value, id: &str, w: u32) -> R<()> {
    let static_ = intent["format"] == "static";
    ensure(
        v["rects"].as_array().is_some_and(|rs| {
            !rs.is_empty()
                && rs.iter().all(|r| {
                    r[0].as_f64().is_some_and(|x| x >= -1.)
                        && r[1].as_f64().is_some_and(|x| x <= w as f64 + 1.)
                        && r[2].as_f64().is_some_and(|x| x > 20.)
                        && r[3].as_f64().is_some_and(|x| x > 12.)
                })
        }),
        format!("{id}: blank or overflowing SVG: {}", v["rects"]),
    )?;
    ensure(
        !geom(v)?.is_empty()
            && v["labels"]
                .as_array()
                .is_some_and(|l| l.iter().any(|s| s.as_str().is_some_and(|s| !s.is_empty()))),
        format!("{id}: no visible shaped, labeled diagram"),
    )?;
    let cap = book::norm(&text(&intent["caption"])?);
    let title = book::norm(&text(&intent["title"])?);
    let prose = book::norm(&text(&v["prose"])?);
    let exact = v["cap"]
        .as_array()
        .ok_or("captions")?
        .iter()
        .filter_map(Value::as_str)
        .map(book::norm)
        .any(|s| {
            s == cap
                || s.strip_suffix(&cap)
                    .is_some_and(|prefix| book::norm(prefix).ends_with(&title))
        });
    ensure(
        exact && prose.contains(&title),
        format!(
            "{id}: reader caption/title does not match intent: {}",
            v["cap"]
        ),
    )?;
    let words = prose.to_lowercase();
    ensure(
        v["banned"].as_array().is_some_and(Vec::is_empty)
            && ![
                "by hand:",
                "by hand ·",
                "by hand.",
                "reader controls:",
                "initial state:",
                "test probe",
                "test annotation:",
                "readouts:",
            ]
            .iter()
            .any(|s| words.contains(s)),
        format!("{id}: specification/readout exposed in reader"),
    )?;
    let n = v["controls"].as_array().unwrap().len();
    ensure(
        n <= intent["max_controls"].as_u64().unwrap_or(0) as usize,
        format!("{id}: {n} visible controls exceed editorial budget"),
    )?;
    if static_ {
        ensure(
            n == 0 && v["hits"] == 0,
            format!("{id}: static illustration has actionable controls"),
        )?
    }
    Ok(())
}
fn media(b: &Driver, reduced: bool) -> R<()> {
    // Browser launch flag applies consistently across the sandboxed cross-process frame.
    // Test the actual media query instead of a CSS change or page-script shim.
    b.paint()?;
    ensure(
        b.js(
            "return matchMedia('(prefers-reduced-motion:reduce)').matches",
            json!([]),
        )? == reduced,
        "motion emulation failed",
    )
}
fn motion(b: &Driver, id: &str) -> R<Value> {
    let script = format!(
        "{SCOPE}{}",
        r#"const done=arguments[arguments.length-1],st=f.querySelector('[data-stage]')||f,out=[],start=performance.now();function frame(t){const box=st.getBoundingClientRect();out.push([...st.querySelectorAll('svg rect,svg circle,svg ellipse,svg line,svg path,svg polyline,svg polygon,svg use')].filter(e=>!e.closest('defs,clipPath,marker')&&e.checkVisibility({visibilityProperty:true,opacityProperty:true})).map(e=>{const b=e.getBoundingClientRect();return [Math.round(b.x-box.x),Math.round(b.y-box.y),Math.round(b.width),Math.round(b.height),e.getAttribute('d')||'']}));if(t-start>=900){let maxTravel=0;for(let i=1;i<out.length;i++)if(out[i].length===out[0].length)out[i].forEach((b,j)=>{const a=out[0][j];maxTravel=Math.max(maxTravel,Math.hypot(b[0]-a[0],b[1]-a[1]))});done({frames:out.length,distinct:new Set(out.map(JSON.stringify)).size,maxTravel})}else requestAnimationFrame(frame)}requestAnimationFrame(frame);"#
    );
    b.async_js(&script, json!([id]))
}
fn has_num(v: &Value, n: i64) -> bool {
    v["labels"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .any(|s| {
            s.replace(',', "")
                .split(|c: char| !c.is_ascii_digit())
                .any(|x| x.parse::<i64>() == Ok(n))
        })
}
fn assert_ch1(q: &mut Qa, id: &str, reduced: bool) -> R<Value> {
    let mut a = scene(q, id, "initial")?;
    let ct = a["controls"].as_array().unwrap().len();
    match id {
        "1.3" => {
            let e = control(&q.b, id, "[data-act=alias]", 0)?;
            key(&q.b, e, " ")?;
            let copied = scene(q, id, "retain the first alias")?;
            let topology = js(
                &q.b,
                id,
                "return ['alias','result'].map(k=>[...f.querySelectorAll('[data-spine='+k+'] [data-cell]')].filter(vis).map(c=>({address:c.dataset.address,head:+c.dataset.head,storage:c.dataset.storage})))",
                vec![],
            )?;
            for (branch, offset) in [(0, 1), (1, 2)] {
                let row = topology[branch].as_array().ok_or("missing spine")?;
                ensure(
                    row.len() == 3
                        && row.iter().enumerate().all(|(i, c)| {
                            c["head"] == offset + i
                                && c["storage"] == if branch == 0 { "original" } else { "new" }
                        }),
                    format!("copied graph has wrong cells: {topology}"),
                )?;
            }
            ensure(
                !(0..3).any(|i| {
                    topology[0]
                        .as_array()
                        .unwrap()
                        .iter()
                        .any(|x| x["address"] == topology[1][i]["address"])
                }),
                "copy aliases original storage",
            )?;
            let d = change(&a, &copied, "1.3 added copy of three cells")?;
            ensure(d >= 3, "1.3: alias changed fewer than three diagram shapes")?;
            let el = control(&q.b, id, "[data-act=alias]", 0)?;
            q.b.click(el)?;
            q.b.paint()?;
            let restored = scene(q, id, "restore exclusive spine")?;
            ensure(
                geometry_diff(&a, &restored)? == 0,
                "1.3 original cell topology not restored",
            )?;
            Ok(json!({"changedShapes":d}))
        }
        "1.6" => {
            let e = control(&q.b, id, "[data-act=round]", 0)?;
            let range =
                q.b.js("return [arguments[0].min,arguments[0].max]", json!([e]))?;
            ensure(
                range == json!(["0", "8"]),
                format!("1.6 round range {range}"),
            )?;
            key(&q.b, e, "\u{e011}")?;
            a = scene(q, id, "initial round")?;
            let mut deltas = vec![];
            for _ in 0..8 {
                key(&q.b, control(&q.b, id, "[data-act=round]", 0)?, "\u{e014}")?;
                let b = scene(q, id, "rotate worker round")?;
                deltas.push(change(&a, &b, "1.6 worker rotation")?);
                a = b;
            }
            ensure(
                has_num(&a, 40) && has_num(&a, 12),
                "1.6 round 8 must show both 40 and 12 in SVG",
            )?;
            Ok(json!({"totals":[40,12],"shapeChanges":deltas}))
        }
        "1.4" => {
            ensure(ct == 0, "1.4 should have no toolbar")?;
            let pages = js(
                &q.b,
                id,
                "return [...f.querySelectorAll('svg [data-page]')].filter(vis).map(x=>x.dataset.page)",
                vec![],
            )?;
            let blocks = js(
                &q.b,
                id,
                "return [...f.querySelectorAll('svg [data-block]')].filter(vis).map(x=>x.dataset.block)",
                vec![],
            )?;
            ensure(
                pages.as_array().is_some_and(|v| v.len() == 64)
                    && blocks.as_array().is_some_and(|v| v.len() == 5),
                format!("1.4 expects 64 direct pages and 5 blocks, got {pages}/{blocks}"),
            )?;
            ensure(
                a["state"]["offsetBytes"] == 196704 && a["state"]["recordIndex"] == 3,
                "1.4 default is not fifth block on page 3",
            )?;
            let mut deltas = vec![];
            for (kind, n) in [("page", 63), ("block", 0), ("page", 0), ("block", 4)] {
                let sel = format!("svg [data-{kind}='{n}']");
                let e = control(&q.b, id, &sel, 0)?;
                q.b.click(e)?;
                q.b.paint()?;
                let b = scene(q, id, &format!("choose {kind} {n}"))?;
                deltas.push(change(&a, &b, "direct SVG selection")?);
                ensure(b["state"][kind] == n, "wrong selection")?;
                let p = b["state"]["page"].as_u64().unwrap();
                let block = b["state"]["block"].as_u64().unwrap();
                ensure(
                    b["state"]["offsetBytes"]
                        == p * 65536 + 24 * block + if p == 0 { 5888 } else { 0 }
                        && b["state"]["recordIndex"] == p,
                    "offset/record index incorrect",
                )?;
                a = b;
            }
            for (kind, keystroke, want) in [("page", "\u{e014}", 1), ("block", "\u{e011}", 0)] {
                let el = control(&q.b, id, &format!("[data-{kind}][tabindex='0']"), 0)?;
                key(&q.b, el, keystroke)?;
                let b = scene(q, id, "keyboard choose a new gridcell")?;
                ensure(
                    b["state"][kind] == want,
                    "roving grid keyboard selection failed",
                )?;
                deltas.push(change(&a, &b, "SVG keyboard selection")?);
                a = b;
            }
            Ok(json!(deltas))
        }
        "1.7" => {
            ensure(ct == 1, "1.7 needs precisely one mode switch")?;
            let before = motion(&q.b, id)?;
            let e = control(&q.b, id, TOGGLE, 0)?;
            q.b.click(e)?;
            q.b.paint()?;
            let frozen = scene(q, id, "select frozen")?;
            let diff = change(&a, &frozen, "1.7 counted vs frozen")?;
            let lines = js(
                &q.b,
                id,
                "return [[...f.querySelectorAll('[data-role=resident-line]')].filter(vis).map(x=>x.dataset.core),[...f.querySelectorAll('[data-role=moving-line]')].filter(vis).length]",
                vec![],
            )?;
            ensure(
                lines == json!([["A", "B"], 0]),
                format!("expected one stationary copy per core: {lines}"),
            )?;
            let after = motion(&q.b, id)?;
            ensure(
                after["distinct"] == 1,
                format!("frozen cache geometry still moves: {after}"),
            )?;
            if reduced {
                ensure(
                    before["distinct"] == 1,
                    format!("continuous motion under prefers-reduced-motion: {before}"),
                )?
            } else {
                ensure(
                    before["maxTravel"].as_f64().unwrap_or(0.) >= 2.,
                    format!("counted cache line did not visibly travel: {before}"),
                )?
            }
            key(&q.b, control(&q.b, id, TOGGLE, 0)?, " ")?;
            let back = scene(q, id, "keyboard restore counted")?;
            change(&frozen, &back, "1.7 keyboard mode change")?;
            let journey = if !reduced {
                let v=q.b.async_js(&format!("{SCOPE}{}",r#"const done=arguments[arguments.length-1],moving=f.querySelector('[data-role=moving-line]'),ports=[...f.querySelectorAll('[data-role=socket]')];if(!moving||ports.length!==2){done(null);return}const cx=e=>{const b=e.getBoundingClientRect();return b.x+b.width/2},st=performance.now(),seq=[],samples=[];function frame(t){const x=cx(moving);samples.push([t-st,x]);for(let i=0;i<ports.length;i++)if(Math.abs(x-cx(ports[i]))<4&&seq.at(-1)!==i)seq.push(i);if(t-st>=3400){const end=samples.filter(v=>v[0]>3200).map(v=>v[1]);done({seq,frames:samples.length,rest:end.length>1&&Math.max(...end)-Math.min(...end)<1});}else requestAnimationFrame(frame)}requestAnimationFrame(frame)"#),json!([id]))?;
                ensure(
                    v["seq"] == json!([0, 1, 0, 1]) && v["rest"] == true,
                    format!("moving cache line did not traverse A→B→A→B and rest: {v}"),
                )?;
                v
            } else {
                Value::Null
            };
            Ok(
                json!({"counted":before,"frozen":after,"changedShapes":diff,"actualJourney":journey}),
            )
        }
        "1.9" => {
            ensure(ct == 2, "1.9 expects one toggle and one slider")?;
            let e = control(&q.b, id, RANGE, 0)?;
            let range =
                q.b.js("return [arguments[0].min,arguments[0].max]", json!([e]))?;
            ensure(range == json!(["1", "100"]), format!("1.9 range {range}"))?;
            key(&q.b, e.clone(), "\u{e011}")?;
            let first = scene(q, id, "Home = 1 push")?;
            key(&q.b, e, "\u{e010}")?;
            let unique = scene(q, id, "End = 100 exclusive pushes")?;
            change(&first, &unique, "1.9 slider")?;
            ensure(
                has_num(&unique, 176),
                "1.9: missing visible exclusive total 176 at 100",
            )?;
            key(&q.b, control(&q.b, id, TOGGLE, 0)?, " ")?;
            let shared = scene(q, id, "keep every push")?;
            ensure(
                has_num(&shared, 4950),
                "1.9: missing visible shared total 4950 at 100",
            )?;
            ensure(
                unique["state"]["totalCopied"] == 176
                    && unique["state"]["capacity"] == 190
                    && unique["state"]["arraysAllocated"] == 6
                    && shared["state"]["totalCopied"] == 4950
                    && shared["state"]["arraysAllocated"] == 101,
                "1.9 incorrect cumulative array work",
            )?;
            let active = js(
                &q.b,
                id,
                "const p=f.querySelector('[data-role=work-curve]:has([data-role=work-area])');return [p?.dataset.mode,p?.dataset.total,!!p?.querySelector('[data-role=work-area]'),[...f.querySelectorAll('[data-role=slot-transfer]')].filter(vis).length]",
                vec![],
            )?;
            ensure(
                active[0] == "shared"
                    && active[1] == "4950"
                    && active[2] == true
                    && active[3].as_u64().unwrap_or(0) > 0,
                format!("no visible transfer geometry in shared mode: {active}"),
            )?;
            let d = change(&unique, &shared, "1.9 staircase vs shared curve")?;
            Ok(json!({"totals":[176,4950],"changedShapes":d}))
        }
        "1.11" => {
            ensure(ct == 1, "1.11 needs a single scrubber")?;
            let e = control(&q.b, id, RANGE, 0)?;
            let stops = q.b.js(
                "const e=arguments[0];return 1+(+e.max-e.min)/(+e.step||1)",
                json!([e]),
            )?;
            ensure(
                stops == 5,
                format!("1.11 must have five stops, got {stops}"),
            )?;
            key(&q.b, e, "\u{e011}")?;
            a = scene(q, id, "start timeline")?;
            let mut ds = vec![];
            let mut history = vec![a.clone()];
            for _ in 1..5 {
                key(&q.b, control(&q.b, id, RANGE, 0)?, "\u{e014}")?;
                let b = scene(q, id, "advance timeline")?;
                let occupied = js(
                    &q.b,
                    id,
                    "return ['bare-track','owned-track'].map(k=>['A','B'].map(slot=>{const cell=f.querySelector('[data-role='+k+'] [data-role=slot][data-slot='+slot+']'),obj=cell?.querySelector('[data-role=occupant]');return obj&&vis(obj)?[obj.dataset.object,obj.querySelector('circle,polygon')?.localName]:null}))",
                    vec![],
                )?;
                let frame = history.len() + 1;
                let x = json!(["X", "circle"]);
                let y = json!(["Y", "polygon"]);
                let bare = if frame <= 2 {
                    x.clone()
                } else if frame == 3 {
                    Value::Null
                } else {
                    y.clone()
                };
                let owned = if frame >= 4 { y } else { Value::Null };
                ensure(
                    occupied == json!([[bare, null], [x, owned]]),
                    format!("frame {frame} wrong visible occupants by track and slot: {occupied}"),
                )?;
                ds.push(change(&a, &b, "1.11 timeline stop")?);
                a = b;
                history.push(a.clone())
            }
            let labels = a["labels"].to_string().to_uppercase();
            ensure(
                labels.contains("SKIPPED") && labels.contains("FOUND"),
                format!("1.11 terminal outcomes missing: {labels}"),
            )?;
            ensure(
                history
                    .iter()
                    .any(|v| v["labels"].to_string().contains('X'))
                    && labels.contains('Y'),
                "1.11 missing original X or replacement Y",
            )?;
            Ok(json!({"stops":5,"shapeChanges":ds,"finalLabels":a["labels"]}))
        }
        _ => unregistered(id),
    }
}
pub fn plate_matrix(q: &mut Qa, i: usize, id: &str, w: u32) -> R<Value> {
    let intent = q.book.intents.get(id).ok_or("no figure intent")?.clone();
    let file = q.book.pages[i].href.clone();
    let mut errors = vec![];
    let mut cases = vec![];
    let static_ = intent["format"] == "static";
    for opaque in [false, true] {
        for t in ["light", "dark"] {
            let variants: &[bool] = if !static_ && id == "1.7" {
                &[false, true]
            } else {
                &[true]
            };
            for &reduced in variants {
                let r = (|| -> R<Value> {
                    q.prefer_motion(reduced)?;
                    q.b.viewport(w)?;
                    nav::open(q, &file, opaque)?;
                    media(&q.b, reduced)?;
                    nav::theme(&mut q.b, t)?;
                    js(
                        &q.b,
                        id,
                        "f.scrollIntoView({block:'start',behavior:'instant'});return true",
                        vec![],
                    )?;
                    q.b.paint()?;
                    let v = snapshot(&q.b, id)?;
                    if !opaque && reduced {
                        q.capture(i,w,t,&format!("figures/{w}-{t}/figure-{id}.png"),json!({"figure":id,"format":intent["format"],"caption":intent["caption"],"labels":v["labels"]}))?
                    }
                    assert_intent(&v, &intent, id, w)?;
                    let colors = contrast::check(&q.b, id)?;
                    let r = if id.starts_with("0.") || id.starts_with("5.") {
                        introsearch::run(q, id)
                    } else if id.starts_with("2.") {
                        syntax::run(q, id)
                    } else if id.starts_with("3.") || id.starts_with("4.") {
                        environment::run(q, id)
                    } else if id.starts_with("9.") {
                        workbench::run(q, id)
                    } else if id.starts_with("8.") {
                        storage::run(q, id)
                    } else if id.starts_with("7.") {
                        execution::run(q, id)
                    } else if id.starts_with("6.") {
                        kernel::run(q, id)
                    } else if static_ {
                        Ok(json!({"labels":v["labels"],"controls":0}))
                    } else {
                        assert_ch1(q, id, reduced)
                    }?;
                    Ok(json!({"contrast":colors,"result":r}))
                })();
                match r{Ok(result)=>cases.push(json!({"opaque":opaque,"theme":t,"reducedMotion":reduced,"evidence":result})),Err(e)=>errors.push(format!("{t}/{opaque}/{reduced}: {e}"))};
                q.drain(&format!("{id}/{w}/{t}/opaque-{opaque}/reduced-{reduced}"));
            }
        }
    }
    q.prefer_motion(false)?;
    ensure(errors.is_empty(), errors.join("; "))?;
    Ok(json!(cases))
}
