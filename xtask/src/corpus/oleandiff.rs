//! `corpus olean-diff <a.olean> <b.olean>` (spec 041 FR8's companion): the objects two builds of
//! one module differ in, decoded. Each part's objects are walked in address order on both sides
//! (two builds that agree on the layout up to a point keep the same addresses up to it); for each
//! of the first differing objects it prints the object on both sides (a `Name` in full), then its
//! chain of referrers up to the part's root, each with the names its fields hold, which says
//! where the object sits (the constant or environment extension entry).

use slean_olean::image::{Image, Ptr};
use std::collections::HashMap;
use std::path::Path;

/// A short description of the object at `p`: its kind and, for a `Name`, the name.
fn describe(img: &Image, p: Ptr) -> String {
    if let Some(n) = p.unbox() {
        return format!("box({n})");
    }
    let Ok(o) = img.obj(p) else {
        return format!("{p:?} (outside)");
    };
    if let Ok(s) = img.name_string(p)
        && (o.tag() == 1 || o.tag() == 2)
    {
        return format!("Name `{s}`");
    }
    if let Ok(s) = img.str(p) {
        let s: String = s.chars().take(60).collect();
        return format!("string {s:?}");
    }
    format!(
        "tag {} with {} fields, {} bytes",
        o.tag(),
        o.num_objs(),
        o.bytes().len()
    )
}

/// The names an object's fields hold directly (its sibling labels: a constant's name, an
/// extension's name).
fn field_names(img: &Image, p: Ptr) -> Vec<String> {
    let Ok(o) = img.obj(p) else { return vec![] };
    o.fields()
        .filter(|f| !f.is_scalar())
        .filter_map(|f| {
            let fo = img.obj(f).ok()?;
            ((fo.tag() == 1 || fo.tag() == 2) && fo.num_objs() == 2)
                .then(|| img.name_string(f).ok())
                .flatten()
        })
        .take(3)
        .collect()
}

pub fn run(a: &Path, b: &Path, max: usize) -> Result<Vec<String>, String> {
    let ia = Image::open_module(a).map_err(|e| format!("{}: {e}", a.display()))?;
    let ib = Image::open_module(b).map_err(|e| format!("{}: {e}", b.display()))?;
    let mut lines = vec![];
    for (pa, pb) in ia.parts().iter().zip(ib.parts()) {
        // Every object's first referrer, for the paths.
        let mut parent: HashMap<u64, u64> = HashMap::new();
        let range = pa.object_range();
        let mut addr = range.start;
        while addr < range.end {
            let Ok(o) = ia.obj(Ptr(addr)) else { break };
            for f in o.fields() {
                if !f.is_scalar() {
                    parent.entry(f.0).or_insert(addr);
                }
            }
            addr += o.bytes().len().next_multiple_of(8) as u64;
        }
        let mut shown = 0;
        let mut addr = range.start;
        let end = range.end.min(pb.object_range().end);
        while addr < end && shown < max {
            let (Ok(x), Ok(y)) = (ia.obj(Ptr(addr)), ib.obj(Ptr(addr))) else {
                lines.push(format!(
                    "{}: layouts part at {addr:#x}",
                    pa.path().display()
                ));
                break;
            };
            if x.bytes() != y.bytes() {
                shown += 1;
                lines.push(format!(
                    "{}: object at {addr:#x} differs: {} | {}",
                    pa.path().display(),
                    describe(&ia, Ptr(addr)),
                    describe(&ib, Ptr(addr))
                ));
                let mut at = addr;
                let mut depth = 0;
                while let Some(&up) = parent.get(&at) {
                    let names = field_names(&ia, Ptr(up));
                    lines.push(format!(
                        "    in {}{}",
                        describe(&ia, Ptr(up)),
                        if names.is_empty() {
                            String::new()
                        } else {
                            format!(" (names: {})", names.join(", "))
                        }
                    ));
                    at = up;
                    depth += 1;
                    if depth > 12 {
                        break;
                    }
                }
            }
            if x.bytes().len() != y.bytes().len() {
                lines.push(format!(
                    "{}: object sizes differ at {addr:#x}; later addresses are not comparable",
                    pa.path().display()
                ));
                break;
            }
            addr += x.bytes().len().next_multiple_of(8) as u64;
        }
    }
    Ok(lines)
}
