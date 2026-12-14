//! The entry alias and glossary are real published files, not extra pager neighbors. Their screenshot hashes refer to those physical HTML files.
use super::*;
pub fn capture(q: &mut Qa) -> R<()> {
    let mut rows = Vec::new();
    let h1 = q.book.pages[q.book.entry].title.clone();
    for (name, title) in [("index", h1.as_str()), ("glossary", "Glossary")] {
        let file = format!("{name}.html");
        let hash = digest(&fs::read(q.site.join(&file))?);
        for w in [390, 1440] {
            q.b.viewport(w)?;
            for theme in ["light", "dark"] {
                let mut pair = Vec::new();
                for opaque in [false, true] {
                    nav::open(q, &file, opaque)?;
                    nav::theme(&mut q.b, theme)?;
                    q.b.js("scrollTo({top:0,behavior:'instant'})", json!([]))?;
                    q.b.paint()?;
                    let h=q.b.js("const a=document.querySelector('#reader-article'),h=a.querySelector('h1'),r=h.getBoundingClientRect(); return [h.innerText,r.top,r.bottom,a.querySelectorAll('dt[id]').length,document.documentElement.scrollWidth,document.documentElement.clientWidth,innerWidth,a.querySelector('dd')?.getBoundingClientRect().top,innerHeight,a.querySelector('nav[aria-label=\"Glossary index\"]')?.getBoundingClientRect().height]",json!([]))?;
                    ensure(
                        h[0] == title
                            && h[1].as_f64().is_some_and(|y| (0.0..640.).contains(&y))
                            && h[4]
                                .as_u64()
                                .zip(h[5].as_u64())
                                .is_some_and(|(scroll, client)| scroll <= client + 1),
                        format!("auxiliary layout {file}, {opaque}: {h}"),
                    )?;
                    if name == "glossary" {
                        ensure(h[7].as_f64().zip(h[8].as_f64()).is_some_and(|(first,vh)| first > 0. && first < vh-30.) && h[9].as_f64().is_some_and(|height|height>0. && height<320.),format!("Glossary alphabet displaced the first definition below the viewport: {h}"))?;
                        ensure(
                            h[3] == q
                                .book
                                .reviewed_terms
                                .as_array()
                                .ok_or("glossary rows")?
                                .len(),
                            "missing complete glossary on opening",
                        )?;
                    }
                    pair.push(h.clone());
                    if !opaque {
                        let rel = format!("pages/{w}-{theme}/auxiliary/{name}.png");
                        let p = q.out.join(&rel);
                        fs::create_dir_all(p.parent().unwrap())?;
                        q.b.shot(&p)?;
                        let data = fs::read(p)?;
                        let px = pixels::Pixels::load(&data)?;
                        ensure(
                            px.w == w as usize && px.h == (if w == 390 { 844 } else { 1000 }),
                            "auxiliary resolution",
                        )?;
                        rows.push(json!({"file":rel,"page":file,"pageSha256":hash,"theme":theme,"subject":{"title":title},"pixels":px.stats(),"sha256":digest(&data)}));
                    }
                    q.logs()?;
                }
                ensure(
                    pair[0][0] == pair[1][0] && pair[0][3] == pair[1][3],
                    "native/opaque auxiliary disagreed",
                )?;
            }
        }
        ensure(
            hash == digest(&fs::read(q.site.join(&file))?),
            "auxiliary changed during capture",
        )?;
    }
    let scriptless = scriptless_aux::capture(q, &mut rows)?;
    let manifest = json!({"auxiliary":true,"count":rows.len(),"captures":rows});
    json_file(&q.out.join("screenshot-manifest.json"), &manifest)?;
    json_file(
        &q.out.join("test-report.json"),
        &json!({"scope":"physical root alias and glossary openings","status":"automated_pass","manifestSha256":q.book.manifest_hash,"screens":rows.len(),"no_script":scriptless,"nativeAndOpaqueViews":16,"browser":q.b.version}),
    )?;
    println!("Two auxiliaries: 16 live native/opaque checks, 8 system-themed scriptless openings, 16 actual screenshots");
    Ok(())
}
