//! The five newly authored references are used in prose. Reaching the same destinations via the sidebar is not a test of these links.
use super::*;
pub(super) fn run(q: &mut Qa, w: u32) -> R<Value> {
    let refs = [
        ("Chapter 6", "06-kernel/index"),
        ("Chapter 7", "07-execution/index"),
        ("7", "07-execution/index"),
        ("8", "08-storage/index"),
        ("Chapter 9", "09-workbench/index"),
    ];
    let files = ["index.html", "00-introduction/index.html"];
    let mut rows = vec![];
    q.b.viewport(w)?;
    for file in files {
        for opaque in [false, true] {
            for (label, key) in refs {
                nav::open(q, file, opaque)?;
                let el=q.b.js("const [key,name]=arguments,all=[...document.querySelectorAll('#reader-article li a[data-book-page]')].filter(e=>e.dataset.bookPage===key&&e.textContent===name);return all.length===1?all[0]:null;",json!([key,label]))?;
                ensure(
                    !el.is_null(),
                    format!("{file}: no unique authored inline {label} → {key}"),
                )?;
                q.b.click(el)?;
                let target = &q.book.pages[q.book.id(key)?];
                let found=q.b.async_js("const [key,title,done]=arguments;const ok=()=>document.body.dataset.page===key&&document.querySelector('#reader-article h1')?.textContent.trim()===title;if(ok()){done(true);return};const ob=new MutationObserver(()=>{if(ok()){ob.disconnect();clearTimeout(timer);done(true)}});let timer=setTimeout(()=>{ob.disconnect();done(false)},4000);ob.observe(document.body,{attributes:true,subtree:true,childList:true});",json!([key,target.title]))?;
                ensure(
                    found == true,
                    format!("{file}/{opaque}: wrong destination for actual inline link {label}"),
                )?;
                let route = q.b.js(
                    "return [location.href.split('#')[0],origin,window!==top]",
                    json!([]),
                )?;
                if opaque {
                    ensure(
                        route == json!(["about:srcdoc", "null", true]),
                        "inline link escaped the opaque reader",
                    )?;
                } else {
                    ensure(
                        route[0] == file_url(&q.site.join(&target.href)) && route[2] == false,
                        "inline link did not open the physical chapter",
                    )?;
                }
                rows.push(json!({"from":file,"opaque":opaque,"label":label,"key":key,"title":target.title}));
                q.logs()?;
            }
        }
    }
    ensure(
        rows.len() == 20,
        "incomplete introductory inline-link matrix",
    )?;
    Ok(json!(rows))
}
