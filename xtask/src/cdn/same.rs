//! spec 035 FR22, `cargo xtask cdn same`: whether two objects of one channel hold the same modules. A channel's tag promises what its objects
//! hold, not their bytes: a slean that puts a pack's rows in another order writes another file that every reader takes for the same. (On
//! Dec 25, 2026 the release of 1.18.0 waited for the answer: `cdn publish` had refused the new objects of three Lean versions, whose
//! numbers were 1.17.0's, and only their rows' order was another.)

use rayon::prelude::*;
use slean_base::names::Name;
use slean_base::part::Part;
use slean_pack::adapter::{self, PartInfo};
use slean_pack::format::{Level, ModuleRow, NONE};
use slean_pack::lake_traces::Record;
use slean_pack::raw::Pack;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// How many differences are named.
const NAMED: usize = 20;

/// The object at `path`.
fn open(path: &Path) -> Result<Arc<Pack>, String> {
    slean_pack::install::open(path).map_err(|e| e.to_string())
}

/// The modules of a pack, each with its row, under its package and its name.
fn modules(pack: &Pack) -> Result<BTreeMap<(String, Name), u32>, String> {
    let names = adapter::module_names(pack).map_err(|e| e.to_string())?;
    let mut rows = BTreeMap::new();
    for (row, name) in (0u32..).zip(names) {
        let package = pack.package_of(row).map_err(|e| e.to_string())?;
        if rows.insert((package.to_string(), name), row).is_some() {
            return Err(format!("two modules of one name, the second at row {row}"));
        }
    }
    Ok(rows)
}

/// What the rows of `pack`'s tables say of its modules beside their files, which its readers take from there: a module's row what its parts' heads
/// say, each constant's which module and level it's of, and what an import finds by a name (its modules, constants and functions). An error names the first that says
/// something else.
fn rows_say_the_same(pack: &Pack) -> Result<(), String> {
    let parts = adapter::part_infos(pack).map_err(|e| e.to_string())?;
    let mut of: BTreeMap<u32, Vec<&PartInfo>> = BTreeMap::new();
    for p in &parts {
        of.entry(p.module).or_default().push(p);
    }
    let e = |e: slean_pack::raw::Error| e.to_string();
    let (modules, consts) = (pack.modules().map_err(e)?, pack.consts().map_err(e)?);
    pack.has_each_function_once().map_err(e)?;
    let mut seen = 0;
    for row in 0..modules.len() {
        let is = modules.get(row).map_err(e)?;
        let parts = of.get(&row).map_or(&[][..], Vec::as_slice);
        let (data, code): (Vec<&PartInfo>, Vec<&PartInfo>) =
            parts.iter().partition(|p| p.level < Level::Ir as u8);
        let first = parts.first();
        let mut says = ModuleRow {
            name: is.name,
            package: is.package,
            is_module: first.is_some_and(|p| p.is_module),
            imports: first.map_or(NONE, |p| p.imports),
            extra_const_names: first.map_or(0, |p| p.extra),
            ir: [NONE, NONE],
            ..Default::default()
        };
        for (i, p) in data.iter().enumerate().take(3) {
            (says.consts[i], says.entries[i]) = (p.consts, p.entries);
        }
        for (i, p) in code.iter().enumerate().take(2) {
            says.ir[i] = p.entries;
        }
        if is != says {
            return Err(format!(
                "module row {row} is {is:?}, and its parts say {says:?}"
            ));
        }
        pack.agrees_by_names(row, parts).map_err(e)?;
        for p in data {
            for id in p.consts.0..p.consts.1 {
                let c = consts.get(id).map_err(e)?;
                if (c.module, c.level) != (row, p.level) {
                    return Err(format!(
                        "constant row {id} says module {} and level {}, and lies in module {row}'s part of level {}",
                        c.module, c.level, p.level
                    ));
                }
                seen += 1;
            }
        }
    }
    match seen == consts.len() {
        true => Ok(()),
        false => Err(format!(
            "{} constant rows, of which {seen} are of a module",
            consts.len()
        )),
    }
}

/// The files that Lake wrote for the modules of the object `pack`, which is at `at`, as it holds them (spec 035 FR23), each under its package and path with the
/// time that it's known by, if it has one.
fn lake_files(pack: &Arc<Pack>, at: &Path) -> Result<BTreeMap<String, Record>, String> {
    let files = slean_pack::lake_traces::read_pack(at);
    let mut files = files.ok_or("its Lake records don't read")?;
    for ((package, name), row) in modules(pack)? {
        if !slean_pack::ilean::is_of_row(pack, row) {
            continue;
        }
        let rel = slean_base::modname::path(Path::new("lib/lean"), &name, Part::Ilean);
        let key = format!("{package}/{}", rel.display());
        let data = slean_pack::ilean::of_row(pack, row).ok_or(format!("{key} doesn't read"))?;
        let mtime = Default::default();
        files.insert(key, Record { data, mtime });
    }
    Ok(files)
}

/// What the two have not alike under the keys of either.
fn others<K: Ord + Clone, V: PartialEq>(a: &BTreeMap<K, V>, b: &BTreeMap<K, V>) -> Vec<K> {
    let keys: BTreeSet<&K> = a.keys().chain(b.keys()).collect();
    let differ = |k: &&K| a.get(*k) != b.get(*k);
    keys.into_iter().filter(differ).cloned().collect()
}

/// [`super::USAGE`]'s `cdn same A B`.
pub(super) fn run(args: &crate::util::Args) -> Result<(), String> {
    let [a, b] = &args.positional[..] else {
        return Err("cdn same A B".into());
    };
    let libs = args
        .value("workspace")
        .map(|ws| super::package_libs(Path::new(ws)));
    let libs = libs.transpose()?.unwrap_or_default();
    let libs: Vec<PathBuf> = libs.into_iter().map(|(_, lib)| lib).collect();
    let (modules, bytes, lake) = same(Path::new(a), Path::new(b), &libs)
        .map_err(|e| format!("cdn same: {a} and {b}: {e}"))?;
    println!(
        "cdn same: {modules} modules, {:.1} GB of files, and {lake} files of Lake's: the same in both{}",
        bytes as f64 / 1e9,
        if libs.is_empty() {
            ""
        } else {
            ", and official Lean's own"
        }
    );
    Ok(())
}

/// What two objects hold, where it's the same: how many modules, their files' bytes, and how many files of Lake's. Otherwise what differs. With
/// `libs`, each module's files have to be official Lean's own there, too.
fn same(a: &Path, b: &Path, libs: &[PathBuf]) -> Result<(usize, u64, usize), String> {
    let (one, two) = rayon::join(|| open(a), || open(b));
    let (one, two) = (one?, two?);
    if one.profile != two.profile {
        // (a reader of an install's packs passes one over that says it's of another kind)
        let (one, two) = (one.profile, two.profile);
        return Err(format!(
            "one is a pack of profile {one}, and the other of {two}"
        ));
    }
    let of = |pack: &Pack, path: &Path| {
        let rows = rows_say_the_same(pack).and_then(|()| modules(pack));
        rows.map_err(|e| format!("{}: {e}", path.display()))
    };
    let (rows, theirs) = (of(&one, a)?, of(&two, b)?);
    let bytes = AtomicU64::new(0);
    let names: BTreeSet<&(String, Name)> = rows.keys().chain(theirs.keys()).collect();
    let mut differ: Vec<String> = names
        .into_par_iter()
        .filter_map(|key| {
            let (package, name) = key;
            let says = |what: String| Some(format!("{name} of {package}: {what}"));
            let (Some(row), Some(other)) = (rows.get(key), theirs.get(key)) else {
                let only = if rows.contains_key(key) { a } else { b };
                return says(format!("only in {}", only.display()));
            };
            let of = |pack: &Pack, row: u32| {
                let files = adapter::module_files_of(pack, row).map_err(|e| e.to_string())?;
                Ok::<Vec<(u8, Vec<u8>)>, String>(
                    files.into_iter().map(|(p, b)| (p.level, b)).collect(),
                )
            };
            let (files, other) = match (of(&one, *row), of(&two, *other)) {
                (Ok(files), Ok(other)) => (files, other),
                (Err(e), _) | (_, Err(e)) => return says(e),
            };
            bytes.fetch_add(files.iter().map(|(_, b)| b.len() as u64).sum(), Relaxed);
            if files != other {
                return says("its files".into());
            }
            if libs.is_empty() {
                return None;
            }
            let olean = libs
                .iter()
                .map(|l| slean_base::modname::path(l, name, Part::Olean));
            let Some(olean) = olean.into_iter().find(|f| f.is_file()) else {
                return says("no file of official Lean's".into());
            };
            let files: Vec<Vec<u8>> = files.into_iter().map(|(_, b)| b).collect();
            match crate::pack::files_of_stock(&olean) {
                Ok(stock) if stock == files => None,
                Ok(_) => says(format!("its files aren't those at {}", olean.display())),
                Err(e) => says(e),
            }
        })
        .collect();
    let of = |pack: &Arc<Pack>, path: &Path| {
        lake_files(pack, path).map_err(|e| format!("{}: {e}", path.display()))
    };
    let (lake, others_lake) = (of(&one, a)?, of(&two, b)?);
    differ.extend(
        others(&lake, &others_lake)
            .into_iter()
            .map(|key| format!("Lake's file {key}")),
    );
    if differ.is_empty() {
        return Ok((rows.len(), bytes.into_inner(), lake.len()));
    }
    let more = differ.len().saturating_sub(NAMED);
    let named = differ[..differ.len() - more].join("\n  ");
    let more = if more > 0 {
        format!("\n  and {more} more")
    } else {
        String::new()
    };
    Err(format!("{} difference(s):\n  {named}{more}", differ.len()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR22: two objects whose rows lie in another order hold the same modules; one that lacks a module, has it for another package,
    /// or has another file of Lake's doesn't hold the same, and says what differs. Official Lean's own files are asked for by themselves.
    #[test]
    fn objects_in_another_order_are_the_same() {
        let lib = slean_test_env::stock_toolchain().unwrap().join("lib/lean");
        let pack = |name: &str| {
            let olean = lib.join(format!("{}.olean", name.replace('.', "/")));
            let (bytes, _) = crate::pack::convert_one(&lib, &olean, false).unwrap();
            Pack::of_bytes(bytes).unwrap()
        };
        let packs = ["Init.Prelude", "Init.Coe", "Init.Notation"].map(pack);
        let dir = std::env::temp_dir().join(format!("slean-cdn-same-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let object = |name: &str, modules: &[(&str, usize)], ilean: &str| {
            let modules = modules.iter().map(|(package, i)| (*package, &packs[*i]));
            let files = [
                ("p/lib/lean/A.trace", "{}"),
                ("p/lib/lean/Init/Prelude.ilean", ilean),
            ];
            let files = files.map(|(k, b)| (k.to_string(), b.as_bytes().to_vec()));
            let to = dir.join(name);
            std::fs::write(&to, slean_pack::cdn::object::make(modules, files).unwrap()).unwrap();
            to
        };
        let a = object("a", &[("p", 0), ("p", 1), ("q", 2)], "{\"version\":4}");
        let b = object("b", &[("q", 2), ("p", 1), ("p", 0)], "{\"version\":4}");
        assert_ne!(std::fs::read(&a).unwrap(), std::fs::read(&b).unwrap());
        let (modules, bytes, lake) = same(&a, &b, std::slice::from_ref(&lib)).unwrap();
        assert_eq!((modules, lake), (3, 2));
        assert!(bytes > 1 << 20, "{bytes}");

        let why = |b: &Path, libs: &[PathBuf]| same(&a, b, libs).unwrap_err();
        let fewer = object("fewer", &[("p", 0), ("q", 2)], "{\"version\":4}");
        let said = why(&fewer, &[]);
        assert!(
            said.starts_with("1 difference(s):\n  Init.Coe of p: only in "),
            "{said}"
        );
        let moved = object("moved", &[("p", 0), ("q", 1), ("q", 2)], "{\"version\":4}");
        let said = why(&moved, &[]);
        assert!(
            said.contains("Init.Coe of p: only in ") && said.contains("Init.Coe of q: only in "),
            "{said}"
        );
        let lakes = object("lakes", &[("p", 0), ("p", 1), ("q", 2)], "{\"version\":5}");
        assert_eq!(
            why(&lakes, &[]),
            "1 difference(s):\n  Lake's file p/lib/lean/Init/Prelude.ilean"
        );
        let said = why(&b, std::slice::from_ref(&dir));
        assert!(
            said.contains("Init.Coe of p: no file of official Lean's"),
            "{said}"
        );
        let _ = std::fs::remove_dir_all(dir);
    }

    /// spec 035 FR22: an object with one thing changed that its modules' files don't show, everything that it says of itself right: a word
    /// of a module's row, the module or the level of a constant, the time of one of Lake's records, what kind of file it is. (olean/db, Dec 25: ten such ones were
    /// taken for the same.) What the one form has no words for is no object at all.
    #[test]
    fn a_forged_object_is_not_the_same() {
        use slean_pack::form::changed::Apart;
        use slean_pack::form::layout::module;
        let lib = slean_test_env::stock_toolchain().unwrap().join("lib/lean");
        let one = |name: &str| {
            let olean = lib.join(format!("{}.olean", name.replace('.', "/")));
            crate::pack::convert_one(&lib, &olean, false).unwrap().0
        };
        let packs = ["Init.Prelude", "Init.Coe", "Init.Notation"];
        let packs = packs.map(|name| Pack::of_bytes(one(name)).unwrap());
        let modules = [("p", &packs[0]), ("p", &packs[1]), ("q", &packs[2])];
        let whole = Apart::of(&slean_pack::merge::packages_of(modules).unwrap()).unwrap();
        let dir = std::env::temp_dir().join(format!("slean-cdn-forged-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let object = |of: &Apart, mtime: (i64, u32)| {
            let to = dir.join("forged");
            std::fs::write(&to, of.file()).unwrap();
            let data = b"{}".to_vec();
            let record = ("p/lib/lean/A.trace".to_string(), Record { data, mtime });
            slean_pack::lake_traces::fill_pack(&to, &[record].into()).unwrap();
            to
        };
        let a = dir.join("a");
        std::fs::rename(object(&whole, (0, 0)), &a).unwrap();
        assert_eq!(same(&a, &object(&whole, (0, 0)), &[]).unwrap().0, 3);
        let why = |b: &Path| same(&a, b, &[]).unwrap_err();
        // Each number of the last module's row but its name and its package's, which are another module's then: one less, so that it's a row that there is.
        let mut seen = 0;
        for word in (1..module::SUMS_AT / 4).filter(|w| *w != module::PACKAGE) {
            let mut forged = whole.clone();
            let its = forged.word_of_module(2, word).unwrap();
            let was = u32::from_le_bytes(its.try_into().unwrap());
            if was == NONE {
                continue; // nobody's, and it stays that
            }
            its.copy_from_slice(&was.checked_sub(1).unwrap_or(1).to_le_bytes());
            let said = same(&a, &object(&forged, (0, 0)), &[]);
            let said = said.expect_err(&format!("word {word}"));
            assert!(!said.contains("Lake's file"), "word {word}: {said}");
            seen += 1;
        }
        assert!(seen >= 10, "{seen}");
        let said = why(&object(&whole, (1, 0)));
        assert_eq!(said, "1 difference(s):\n  Lake's file p/lib/lean/A.trace");
        let own = dir.join("own");
        std::fs::write(&own, one("Init.Coe")).unwrap();
        let said = why(&own);
        assert!(said.starts_with("one is a pack of profile "), "{said}");
        let _ = std::fs::remove_dir_all(dir);
    }
}
