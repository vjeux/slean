//! spec 035 FR22, FR23: what the CDN publishes of a project's modules is the file that `lean` reads in a project: one library's file ([`crate::form`]), in which
//! each module has its package and its `.ilean`, and behind its last piece what Lake wrote down of them ([`crate::lake_traces`]). Nothing is unpacked where it
//! arrives, and nothing is written into it.

use crate::lake_traces::{Record, Records, is_record_path};
use crate::merge::{self, Module};
use crate::raw::Pack;
use slean_base::part::Part;
use std::borrow::Borrow;
use std::collections::BTreeMap;

/// The object of `modules`, each one's own file with its package ([`merge::packages_of`]), made of `files` too, what Lake wrote for them: each as
/// `<package>/<path in its build directory>`, and its bytes. It has no module's C, nor the hash of one (spec 017 FR63): who wants a module's C compiles it. A
/// file that it has no place for is an error.
pub fn make<'a, P: Borrow<Pack>>(
    modules: impl IntoIterator<Item = (&'a str, P)>,
    files: impl IntoIterator<Item = (String, Vec<u8>)>,
) -> Result<Vec<u8>, String> {
    // (each `.ilean` by the package and the module's path below it)
    let (mut ileans, mut records) = (BTreeMap::new(), Records::new());
    for (key, data) in files {
        let (package, rel) = key.split_once('/').unwrap_or(("", ""));
        if is_c(rel) {
            continue;
        }
        if Part::Ilean.is(rel.as_ref()) {
            ileans.insert((package.to_string(), rel.to_string()), data);
        } else if is_record_path(rel) {
            // (it's the same whenever it's made, and older than any file that a build leaves)
            let mtime = (0, 0);
            records.insert(key, Record { data, mtime });
        } else {
            return Err(format!("{key}: an object has no place for it"));
        }
    }
    let mut wrong = None;
    let modules = modules.into_iter().map_while(|(package, pack)| {
        let name = crate::adapter::module_identity(pack.borrow());
        let (name, _) = name.map_err(|e| wrong = Some(e.to_string())).ok()?;
        // (with `/`, as it's asked for on every system)
        let rel = format!(
            "lib/lean/{}",
            Part::Ilean.name(&slean_base::modname::stem(&name))
        );
        let key = (package.to_string(), rel);
        let ilean = ileans.remove(&key);
        let package = Some(package);
        Some(Module {
            pack,
            package,
            ilean,
        })
    });
    let made = merge::of(modules).map_err(|e| e.to_string());
    if let Some(e) = wrong {
        return Err(e);
    }
    if let Some((package, rel)) = ileans.into_keys().next() {
        return Err(format!("{package}/{rel}: the object has no such module"));
    }
    crate::form::behind::with(made?, &crate::lake_traces::encode(&records))
        .map_err(|e| e.to_string())
}

/// Whether the file `rel` of a build directory is a module's C, or its hash.
fn is_c(rel: &str) -> bool {
    Part::C.is(rel.strip_suffix(".hash").unwrap_or(rel).as_ref())
}
