//! spec 035 FR22, `cargo xtask cdn same`: whether two objects of one channel hold the same modules. A channel's tag promises what its objects
//! hold, not their bytes: a slean that puts a pack's rows in another order writes another file that every reader takes for the same. (On
//! Dec 25, 2026 the release of 1.18.0 waited for the answer: `cdn publish` had refused the new objects of three Lean versions, whose
//! numbers were 1.17.0's, and only their rows' order was another.)

use rayon::prelude::*;
use slean_base::names::Name;
use slean_base::part::Part;
use slean_pack::adapter::{self, PartInfo};
use slean_pack::format::{Level, ModuleRow, NONE, SectionKind};
use slean_pack::lake_traces::Record;
use slean_pack::raw::Pack;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// How many differences are named.
const NAMED: usize = 20;

/// The object at `path`, raw.
fn open(path: &Path) -> Result<Pack, String> {
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
    let bytes = std::fs::read(path).map_err(|e| at(&e))?;
    let raw = match slean_pack::compact::is_compact(&bytes) {
        true => slean_pack::compact::decode_owned(bytes).map_err(|e| at(&e))?,
        false => bytes,
    };
    Pack::of_bytes(raw).map_err(|e| at(&e))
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

/// Which kinds of sections a pack has, each with its level: a reader that finds none of a kind does without. (The name indexes are made of the
/// other tables as an object is unpacked, spec 017 FR52, where it says that it has them. So of these nothing else is asked.)
fn kinds(pack: &Pack) -> BTreeSet<(SectionKind, u8)> {
    pack.sections.iter().map(|s| (s.kind, s.level)).collect()
}

/// What the rows of `pack`'s tables say of its modules beside their files, which its readers take from there: a module's row what its parts' heads
/// say, and each constant's which module and level it's of. An error names the first that says something else.
fn rows_say_the_same(pack: &Pack) -> Result<(), String> {
    let parts = adapter::part_infos(pack).map_err(|e| e.to_string())?;
    let mut of: BTreeMap<u32, Vec<&PartInfo>> = BTreeMap::new();
    for p in &parts {
        of.entry(p.module).or_default().push(p);
    }
    let e = |e: slean_pack::raw::Error| e.to_string();
    let (modules, consts) = (pack.modules().map_err(e)?, pack.consts().map_err(e)?);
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

/// The files that Lake wrote for the modules of a pack, as it holds them (spec 035 FR23), each under its package and path with the time that
/// it's known by, if it has one.
fn lake_files(pack: &Pack) -> Result<BTreeMap<String, Record>, String> {
    let section = |kind: SectionKind| match pack.sections.iter().any(|s| s.kind == kind) {
        true => pack
            .section(kind)
            .map(|(b, _)| b)
            .map_err(|e| e.to_string()),
        false => Ok(&[][..]),
    };
    let traces = slean_pack::lake_traces::decode(section(SectionKind::LakeTraces)?);
    let traces = traces.ok_or("its Lake records don't read")?;
    let mut files = traces;
    let ileans = section(SectionKind::Ilean)?;
    if !ileans.is_empty() {
        let ileans = slean_pack::ilean::open(ileans).ok_or("its `.ilean` files don't read")?;
        for key in ileans.keys() {
            let file = ileans
                .get(key)
                .ok_or_else(|| format!("{key} doesn't read"))?;
            let mtime = Default::default();
            files.insert(key.to_string(), Record { data: file, mtime });
        }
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
    if kinds(&one) != kinds(&two) {
        let (one, two) = (kinds(&one), kinds(&two));
        let differ: Vec<_> = one.symmetric_difference(&two).collect();
        return Err(format!("one of them lacks what the other has: {differ:?}"));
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
    let of =
        |pack: &Pack, path: &Path| lake_files(pack).map_err(|e| format!("{}: {e}", path.display()));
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
    use slean_pack::cdn::install::with_lake_files;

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
            let raw = slean_pack::merge::packages_of(modules).unwrap();
            let files = [("p/lib/lean/A.trace", "{}"), ("p/lib/lean/A.ilean", ilean)];
            let files = files.map(|(k, b)| (k.to_string(), b.as_bytes().to_vec()));
            let raw = Pack::of_bytes(with_lake_files(&raw, files).unwrap()).unwrap();
            let to = dir.join(name);
            std::fs::write(&to, slean_pack::compact::encode(&raw, 3).unwrap()).unwrap();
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
            "1 difference(s):\n  Lake's file p/lib/lean/A.ilean"
        );
        let said = why(&b, std::slice::from_ref(&dir));
        assert!(
            said.contains("Init.Coe of p: no file of official Lean's"),
            "{said}"
        );
        let _ = std::fs::remove_dir_all(dir);
    }

    /// spec 035 FR22: an object with one thing changed that its modules' files don't show, its content id right: a section that's missing, a word
    /// of a module's row, the module or the level of a constant, the time of one of Lake's records. (olean/db, Dec 25: ten such ones were
    /// taken for the same.)
    #[test]
    fn a_forged_object_is_not_the_same() {
        use slean_pack::format::{CONST_ROW_LEN, MODULE_ROW_LEN};
        use slean_pack::write::Section;
        let lib = slean_test_env::stock_toolchain().unwrap().join("lib/lean");
        let packs = ["Init.Prelude", "Init.Coe", "Init.Notation"].map(|name| {
            let olean = lib.join(format!("{}.olean", name.replace('.', "/")));
            let (bytes, _) = crate::pack::convert_one(&lib, &olean, false).unwrap();
            Pack::of_bytes(bytes).unwrap()
        });
        let modules = [("p", &packs[0]), ("p", &packs[1]), ("q", &packs[2])];
        let whole = slean_pack::merge::packages_of(modules).unwrap();
        let files = [
            ("p/lib/lean/A.trace", "{}"),
            ("p/lib/lean/A.ilean", "{\"version\":4}"),
        ];
        let files = files.map(|(k, b)| (k.to_string(), b.as_bytes().to_vec()));
        let whole = Pack::of_bytes(with_lake_files(&whole, files).unwrap()).unwrap();
        let dir = std::env::temp_dir().join(format!("slean-cdn-forged-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let sections = |pack: &Pack| -> Vec<Section> {
            let of = |s: &slean_pack::raw::SectionEntry| Section {
                kind: s.kind,
                level: s.level,
                rows: s.rows,
                bytes: pack.bytes()[s.range.clone()].to_vec(),
            };
            pack.sections.iter().map(of).collect()
        };
        let object = |name: &str, change: &dyn Fn(&mut Vec<Section>)| {
            let mut sections = sections(&whole);
            change(&mut sections);
            let profile = whole.profile ^ u8::from(name == "profile") * 2;
            let (raw, _) = slean_pack::write::bytes_as(profile, &whole.toolchain, &sections);
            let to = dir.join(name);
            std::fs::write(&to, raw).unwrap();
            to
        };
        // (each forged one lies there raw, as it is once it's installed)
        let table = |kind: SectionKind, len: usize, at: usize| {
            move |sections: &mut Vec<Section>| {
                let s = sections.iter_mut().find(|s| s.kind == kind).unwrap();
                let last = s.bytes.len() - len;
                s.bytes[last + at] ^= 1;
            }
        };
        let a = object("a", &|_| {});
        assert_eq!(same(&a, &object("again", &|_| {}), &[]).unwrap().0, 3);
        let why = |b: &Path| same(&a, b, &[]).unwrap_err();
        let said = why(&object("profile", &|_| {}));
        assert!(said.starts_with("one is a pack of profile "), "{said}");
        for kind in [SectionKind::Index, SectionKind::IrIndex] {
            let said = why(&object("fewer", &|s| s.retain(|s| s.kind != kind)));
            assert!(said.starts_with("one of them lacks "), "{kind:?}: {said}");
        }
        // Each word of the last module's row but its name and its package's, which are another module's then.
        for at in (4..MODULE_ROW_LEN - 4).step_by(4) {
            let said = why(&object(
                "row",
                &table(SectionKind::Module, MODULE_ROW_LEN, at),
            ));
            assert!(said.contains(": module row 2 is "), "byte {at}: {said}");
        }
        // The constant's level is its row's byte 6, and its module the word at 24. (The four bytes after it are nobody's.)
        for at in [6, 24] {
            let said = why(&object(
                "const",
                &table(SectionKind::Const, CONST_ROW_LEN, at),
            ));
            assert!(said.contains(": constant row "), "byte {at}: {said}");
        }
        let later = |sections: &mut Vec<Section>| {
            let s = sections
                .iter_mut()
                .find(|s| s.kind == SectionKind::LakeTraces)
                .unwrap();
            let mut records = slean_pack::lake_traces::decode(&s.bytes).unwrap();
            records.get_mut("p/lib/lean/A.trace").unwrap().mtime = (1, 0);
            s.bytes = slean_pack::lake_traces::encode(&records);
        };
        let said = why(&object("later", &later));
        assert_eq!(said, "1 difference(s):\n  Lake's file p/lib/lean/A.trace");
        let _ = std::fs::remove_dir_all(dir);
    }
}
