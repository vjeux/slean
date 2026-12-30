//! spec 040 FR110: what builds of the same sources wrote, held together (`cargo xtask oracle diff-builds`): the net
//! under a change that is to change no output.

use crate::fetch;
use crate::hash::{self, H};
use crate::olean_store::ir_same;
use slean_base::modname;
use slean_base::names::Name;
use slean_base::part::Part;
use slean_olean::equiv::{Equivalence, equivalent_with};
use slean_olean::image::{self, Image};
use slean_pack::format::{MADE_AT, SectionKind};
use slean_pack::raw::{Pack, is_pack, is_package};
use slean_pack::{adapter, c_text, ilean, lake_traces};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The endings of files that say how a build went, not what it made: Lake's traces and logs, and its locks.
const OF_THE_RUN: [&str; 3] = [".trace", ".log.json", ".lock"];

/// The endings of a toolchain's own code, which lies beside its library's modules.
const OF_THE_PROGRAMS: [&str; 5] = [".a", ".so", ".dylib", ".dll", ".lib"];

/// So many modules that differ are looked into; of the others only the name is said.
const LOOKED_INTO: usize = 40;
const NOT_LOOKED_INTO: &str = "other bytes (not looked into)";

/// What builds before a change and builds after it wrote.
#[derive(Debug, Default, PartialEq)]
pub struct Held {
    /// The outputs that no build after has as a build before has them, each with what differs.
    pub differ: Vec<String>,
    /// The outputs that came out in more than one way, and in one of these ways both before and after: what differs
    /// from build to build says nothing of the change.
    pub vary: Vec<String>,
    /// How many outputs are the same in every build.
    pub same: usize,
}

/// The builds at `before` and those at `after` held together, output by output. A build is a Lake workspace (its
/// packages' outputs with its own), a toolchain (its library) or a build directory.
pub fn hold(before: &[PathBuf], after: &[PathBuf]) -> Result<Held, String> {
    let builds: Vec<Build> = before
        .iter()
        .chain(after)
        .map(|at| Build::at(at))
        .collect::<Result<_, _>>()?;
    let names: BTreeSet<&String> = builds.iter().flat_map(|b| b.files.keys()).collect();
    let mut held = Held::default();
    let mut left = LOOKED_INTO;
    for name in names {
        let whole = builds
            .iter()
            .map(|b| b.content(name))
            .collect::<Result<Vec<_>, _>>()?;
        if all_same(&whole) {
            held.same += 1;
            continue;
        }
        // A pack of many modules is as many outputs.
        let packs = of_each(&builds, |b| b.modules(name))?;
        if packs.iter().all(|p| p.is_empty()) {
            held.put(name, &whole, before.len(), &mut |i, j| {
                if left == 0 {
                    return NOT_LOOKED_INTO.into();
                }
                left -= 1;
                builds[i].apart(&builds[j], name)
            });
            continue;
        }
        let of_module = |m: &Name| packs.iter().map(|p| p.get(m).copied()).collect::<Vec<_>>();
        let modules: BTreeSet<&Name> = packs.iter().flat_map(|p| p.keys()).collect();
        let (same, others): (Vec<&Name>, Vec<&Name>) =
            modules.into_iter().partition(|m| all_same(&of_module(m)));
        held.same += same.len();
        if others.is_empty() {
            held.put(name, &whole, before.len(), &mut |_, _| {
                "the same modules, the pack's tables in another order".into()
            });
            continue;
        }
        // (the pack is decoded once for all of them)
        let seen: BTreeSet<&Name> = others.iter().copied().take(left).collect();
        left -= seen.len();
        let files = of_each(&builds, |b| b.modules_files(name, &|m| seen.contains(m)))?;
        for m in others {
            held.put(
                &format!("{name}: {m}"),
                &of_module(m),
                before.len(),
                &mut |i, j| match (files[i].get(m), files[j].get(m)) {
                    (Some(a), Some(b)) => files_apart(a, b),
                    _ => NOT_LOOKED_INTO.into(),
                },
            );
        }
    }
    Ok(held)
}

/// What `f` says of each of `builds`, asked at once: a pack of a whole library takes a while.
fn of_each<T: Send>(
    builds: &[Build],
    f: impl Fn(&Build) -> Result<T, String> + Sync,
) -> Result<Vec<T>, String> {
    slean_base::sync::scope(|s| {
        let f = &f;
        let asked: Vec<_> = builds.iter().map(|b| s.spawn(move || f(b))).collect();
        let died = |_| Err("a thread that read a pack ended with a panic".to_string());
        asked
            .into_iter()
            .map(|t| t.join().unwrap_or_else(died))
            .collect()
    })
}

fn all_same(what: &[Option<H>]) -> bool {
    what.iter().all(|w| *w == what[0])
}

impl Held {
    /// Notes the output `name`, which isn't the same in every build: `what` it is in each, the first `before` of them
    /// before the change; `apart` says what differs between two builds.
    fn put(
        &mut self,
        name: &str,
        what: &[Option<H>],
        before: usize,
        apart: &mut dyn FnMut(usize, usize) -> String,
    ) {
        let (b, a) = what.split_at(before);
        // What it is as a rule, and the first build that has it otherwise.
        let times = |w: &Option<H>| what.iter().filter(|x| *x == w).count();
        let usual = (0..what.len())
            .rev()
            .max_by_key(|&i| times(&what[i]))
            .unwrap_or(0);
        let changed = !a.iter().any(|w| b.contains(w));
        let (i, j) = match changed {
            true => (0, before),
            false => (
                usual,
                (0..what.len())
                    .find(|&j| what[j] != what[usual])
                    .unwrap_or(usual),
            ),
        };
        let how = match (&what[i], &what[j]) {
            (Some(_), Some(_)) => apart(i, j),
            (Some(_), None) => "not there".to_string(),
            _ => "there, where it isn't as a rule".to_string(),
        };
        if changed {
            let how = match (&what[i], &what[j]) {
                (Some(_), Some(_)) => how,
                (Some(_), None) => "only before".to_string(),
                _ => "only after".to_string(),
            };
            self.differ.push(format!("{name}: {how}"));
        } else {
            let otherwise = |side: &[Option<H>]| side.iter().filter(|w| **w != what[usual]).count();
            self.vary.push(format!(
                "{name}: otherwise in {} of {} builds before and {} of {} after: {how}",
                otherwise(b),
                b.len(),
                otherwise(a),
                a.len()
            ));
        }
    }
}

/// The outputs of the build at `at`, each with the hash of what it holds; none where nothing was built.
pub(crate) fn outputs(at: &Path) -> Result<BTreeMap<String, H>, String> {
    if !at.is_dir() {
        return Ok(BTreeMap::new());
    }
    let build = Build::at(at)?;
    let mut out = BTreeMap::new();
    for name in build.files.keys() {
        out.extend(build.content(name)?.map(|h| (name.clone(), h)));
    }
    Ok(out)
}

/// What differs between the outputs `name` of the builds at `a` and `b`.
pub(crate) fn apart(a: &Path, b: &Path, name: &str) -> Result<String, String> {
    Ok(Build::at(a)?.apart(&Build::at(b)?, name))
}

/// One build: where it is, and its outputs by their paths there.
struct Build {
    at: PathBuf,
    files: BTreeMap<String, PathBuf>,
}

/// The files of one module, by their endings.
type Parts = BTreeMap<Part, Vec<u8>>;

impl Build {
    fn at(at: &Path) -> Result<Build, String> {
        let at = at
            .canonicalize()
            .map_err(|e| format!("{}: {e}", at.display()))?;
        let mut files = BTreeMap::new();
        let toolchain = at.join("bin").is_dir() && at.join("lib/lean").is_dir();
        let dirs = match toolchain {
            true => vec![Path::new("lib").join("lean")],
            false => directories(&at)?,
        };
        for dir in dirs {
            let mut found = Vec::new();
            fetch::files_under(&at, &dir, &[], &mut found)?;
            for f in found {
                let name = f.to_string_lossy().replace('\\', "/");
                let code = toolchain && OF_THE_PROGRAMS.iter().any(|end| name.ends_with(end));
                if !code && !OF_THE_RUN.iter().any(|end| name.ends_with(end)) {
                    files.insert(name, at.join(f));
                }
            }
        }
        match files.is_empty() {
            true => Err(format!("{}: nothing was built there", at.display())),
            false => Ok(Build { at, files }),
        }
    }

    /// The bytes of the output `name`, a pack with this slean's number in the place of its maker's (spec 017 FR73), which
    /// says nothing of what it holds.
    fn bytes(&self, name: &str) -> Result<Option<Vec<u8>>, String> {
        let Some(path) = self.files.get(name) else {
            return Ok(None);
        };
        let mut bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
        if is_pack(&bytes)
            && let Some(number) = bytes.get_mut(MADE_AT..MADE_AT + 16)
        {
            number.copy_from_slice(slean_base::made::number());
        }
        Ok(Some(bytes))
    }

    /// What the output `name` holds, without what is the build's own: in a pack Lake's records, in a module's setup the
    /// name of the build's directory.
    fn content(&self, name: &str) -> Result<Option<H>, String> {
        let Some(bytes) = self.bytes(name)? else {
            return Ok(None);
        };
        if is_pack(&bytes) {
            return Ok(Some(hash::bytes(&lake_traces::without_lake_records(bytes))));
        }
        if !name.ends_with(".setup.json") {
            return Ok(Some(hash::bytes(&bytes)));
        }
        // (a build directory, or one moved aside, is in its workspace's `.lake`)
        let workspace = match self.at.parent() {
            Some(lake) if lake.ends_with(".lake") => lake.parent().unwrap_or(&self.at),
            _ => &self.at,
        };
        let text = String::from_utf8_lossy(&bytes);
        let text = text.replace(&*workspace.to_string_lossy(), "<workspace>");
        Ok(Some(hash::bytes(text.as_bytes())))
    }

    /// The modules of the output `name`, where it's a pack of more than one's, each with the hash of its files.
    fn modules(&self, name: &str) -> Result<BTreeMap<Name, H>, String> {
        let mut out: BTreeMap<Name, Vec<u8>> = BTreeMap::new();
        if let Some(pack) = self.bytes(name)?
            && is_package(&pack)
        {
            each_file(pack, &|_| true, &mut |module, part, bytes| {
                let of = out.entry(module.clone()).or_default();
                of.extend_from_slice(part.ext().as_bytes());
                of.extend_from_slice(&hash::bytes(&bytes).0.to_le_bytes());
            })
            .map_err(|e| format!("{}: {e}", self.at.join(name).display()))?;
        }
        Ok(out.into_iter().map(|(m, b)| (m, hash::bytes(&b))).collect())
    }

    /// The files of the modules that `wanted` picks in the pack `name`.
    fn modules_files(
        &self,
        name: &str,
        wanted: &dyn Fn(&Name) -> bool,
    ) -> Result<BTreeMap<Name, Parts>, String> {
        let mut out: BTreeMap<Name, Parts> = BTreeMap::new();
        if let Some(pack) = self.bytes(name)? {
            each_file(pack, wanted, &mut |module, part, bytes| {
                out.entry(module.clone()).or_default().insert(part, bytes);
            })?;
        }
        Ok(out)
    }

    /// The files of the module whose file is `name`: what its pack holds, or its `.olean` and those beside it. None of
    /// any other output.
    fn module_files(&self, name: &str) -> Result<Parts, String> {
        if self.bytes(name)?.is_some_and(|b| is_pack(&b)) {
            let one = self.modules_files(name, &|_| true)?;
            return Ok(one.into_values().next().unwrap_or_default());
        }
        let mut out = Parts::new();
        if let Some((stem, Part::Olean)) = Part::split(name) {
            for part in Part::LEVELS {
                if let Some(b) = self.bytes(&part.name(stem))? {
                    out.insert(part, b);
                }
            }
        }
        Ok(out)
    }

    /// What differs between this build's output `name` and `other`'s.
    fn apart(&self, other: &Build, name: &str) -> String {
        match (self.module_files(name), other.module_files(name)) {
            (Ok(a), Ok(b)) if a.is_empty() && b.is_empty() => "other bytes".into(),
            (Ok(a), Ok(b)) => files_apart(&a, &b),
            (Err(e), _) | (_, Err(e)) => format!("other bytes, not readable ({e})"),
        }
    }
}

/// Where the workspace at `at` has its outputs and its packages', by their paths there, or the build directory at `at`.
fn directories(at: &Path) -> Result<Vec<PathBuf>, String> {
    let own = Path::new(".lake").join("build");
    if !at.join(&own).is_dir() {
        return Ok(vec![PathBuf::new()]);
    }
    let packages = Path::new(".lake").join("packages");
    let mut dirs = vec![own.clone()];
    if let Ok(entries) = std::fs::read_dir(at.join(&packages)) {
        for e in entries {
            let e = e.map_err(|e| format!("{}: {e}", packages.display()))?;
            let dir = packages.join(e.file_name()).join(&own);
            if at.join(&dir).is_dir() {
                dirs.push(dir);
            }
        }
    }
    Ok(dirs)
}

/// Gives `f` each file of each module that `wanted` picks in the pack `bytes`: the module, which file it is and its
/// bytes.
fn each_file(
    bytes: Vec<u8>,
    wanted: &dyn Fn(&Name) -> bool,
    f: &mut dyn FnMut(&Name, Part, Vec<u8>),
) -> Result<(), String> {
    let of_package = is_package(&bytes);
    let pack = Pack::of_bytes(bytes).map_err(|e| e.to_string())?;
    let names = adapter::module_names(&pack).map_err(|e| e.to_string())?;
    adapter::for_each_module_file(&pack, |info, b| {
        let module = &names[info.module as usize];
        if wanted(module) {
            let no_part = || adapter::Error::Write(format!("level {} is no file's", info.level));
            f(module, Part::of_level(info.level).ok_or_else(no_part)?, b);
        }
        Ok(())
    })
    .map_err(|e| e.to_string())?;
    // (a module's own pack has one `.ilean`, a package's or the toolchain's has each by its path: `p/lib/lean/A/B.ilean`,
    // `A/B.ilean`)
    if let Ok((b, _)) = pack.section(SectionKind::Ilean)
        && let Some(section) = ilean::open(b)
    {
        for key in section.keys() {
            let module = match Part::split(key) {
                _ if !of_package => names.first().cloned(),
                Some((path, _)) => {
                    let of_lib = path.split_once("/lib/lean/").map_or(path, |(_, m)| m);
                    modname::of_path(Path::new(of_lib))
                }
                None => None,
            };
            if let Some(module) = module.filter(|m| wanted(m))
                && let Some(b) = section.get(key)
            {
                f(&module, Part::Ilean, b);
            }
        }
    }
    if let Ok((b, _)) = pack.section(SectionKind::CText)
        && let (Some(c), [module]) = (c_text::decode(b), &names[..])
    {
        f(module, Part::C, c);
    }
    Ok(())
}

/// What differs between two builds' files of one module.
fn files_apart(a: &Parts, b: &Parts) -> String {
    let differs = |parts: &[Part]| parts.iter().any(|p| a.get(p) != b.get(p));
    let images = |parts: &[Part]| Ok::<_, String>((image(a, parts)?, image(b, parts)?));
    let mut said = Vec::new();
    if differs(&Part::DATA) {
        let how = images(&Part::DATA).and_then(|(x, y)| {
            equivalent_with(&x, &y, &ir_same)
                .map(|e| equivalent_but_for(&e))
                .map_err(|e| e.to_string())
        });
        said.push(how.unwrap_or_else(|e| e));
    }
    if differs(&Part::CODE) {
        let same = images(&Part::CODE).is_ok_and(|(x, y)| ir_same(&x, &y));
        let how = match same {
            true => "its compiled code by made-up names alone",
            false => "its compiled code",
        };
        said.push(how.to_string());
    }
    for part in [Part::Ilean, Part::C] {
        if differs(&[part]) {
            said.push(format!("its `.{}`", part.ext()));
        }
    }
    match said.is_empty() {
        true => "the same files, the pack's tables in another order".into(),
        false => said.join("; "),
    }
}

/// The module whose files are `files`, of those that are `parts`, which make one chain.
fn image(files: &Parts, parts: &[Part]) -> Result<Image, String> {
    let chain = parts.iter().filter_map(|p| Some((p, files.get(p)?)));
    let chain: Vec<image::Part> = chain
        .map(|(p, b)| image::Part::from_vec(p.name("M").into(), b.clone()))
        .collect::<Result<_, _>>()
        .map_err(|e| e.to_string())?;
    match chain.is_empty() {
        true => Err("one has no such file".into()),
        false => Image::from_parts(chain).map_err(|e| e.to_string()),
    }
}

/// What two modules that are the same but for `e` differ in.
fn equivalent_but_for(e: &Equivalence) -> String {
    let few = |what: &str, names: &[Name]| {
        let shown: Vec<String> = names.iter().take(4).map(Name::to_string).collect();
        let shown = shown.join(", ");
        let more = names.len().saturating_sub(4);
        match (names.is_empty(), more) {
            (true, _) => None,
            (_, 0) => Some(format!("{what} {shown}")),
            _ => Some(format!("{what} {shown} and {more} more")),
        }
    };
    let said: Vec<String> = [
        few("another proof of", &e.proofs_differ),
        few("another statement of", &e.auxiliaries_differ),
        few("fewer axioms of", &e.fewer_axioms),
        few("nothing of what it hasn't,", &e.not_declared),
        few("other made-up names in", &e.uniq_renamed),
        few("another order in", &e.reordered),
    ]
    .into_iter()
    .flatten()
    .collect();
    match said.is_empty() {
        true => "the same module, its objects in another order".into(),
        false => said.join(", "),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::{name, names::NameLit};
    use slean_pack::cdn::install::{PACK_FILE, with_lake_files};
    use slean_pack::merge;

    /// A directory of its own for `test`, empty.
    fn scratch(test: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-builds-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// A workspace at `at` with the outputs `files`, by their paths in its `.lake`.
    fn workspace(at: &Path, files: &[(&str, &[u8])]) {
        for (f, bytes) in files {
            let f = at.join(".lake").join(f);
            std::fs::create_dir_all(f.parent().unwrap()).unwrap();
            std::fs::write(f, bytes).unwrap();
        }
    }

    /// spec 040 FR110: builds are held together output by output, the packages' with the workspace's own: what no build
    /// after the change has as one before has differs; what comes out in more than one way, once the same on both
    /// sides, varies. Lake's traces and locks are no outputs, and a module's setup may name its build's directory. A
    /// directory where nothing was built is refused.
    #[test]
    fn what_changed_is_told_from_what_varies() {
        let root = scratch("hold");
        let at = |name: &str| root.join(name);
        let own = "build/lib/lean/";
        let package = "packages/p/.lake/build/lib/lean/";
        for (name, changed, varies, new) in [
            ("one", "a", "x", false),
            ("two", "a", "y", false),
            ("three", "b", "x", true),
        ] {
            let setup = format!("{{\"olean\": \"{}/.lake/A.olean\"}}", at(name).display());
            workspace(
                &at(name),
                &[
                    (&format!("{own}A.ilean"), changed.as_bytes()),
                    (&format!("{own}A.trace"), name.as_bytes()),
                    (&format!("{own}{name}.package.slean.lock"), b""),
                    ("build/ir/A.setup.json", setup.as_bytes()),
                    (&format!("{package}B.ilean"), varies.as_bytes()),
                ],
            );
            if new {
                workspace(&at(name), &[(&format!("{own}C.ilean"), b"c")]);
            }
        }
        let held = hold(&[at("one"), at("two")], &[at("three")]).unwrap();
        let expected = Held {
            differ: vec![
                ".lake/build/lib/lean/A.ilean: other bytes".into(),
                ".lake/build/lib/lean/C.ilean: only after".into(),
            ],
            vary: vec![
                ".lake/packages/p/.lake/build/lib/lean/B.ilean: otherwise in 1 of 2 builds before and 0 of 1 after: \
                 other bytes"
                    .into(),
            ],
            same: 1,
        };
        assert_eq!(held, expected);
        std::fs::create_dir_all(at("nothing")).unwrap();
        for nothing in ["nothing", "not there"] {
            assert!(hold(&[at("one")], &[at(nothing)]).is_err(), "{nothing}");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 040 FR110: a module's pack is what it holds: Lake's records in it and the number of the slean that made it
    /// are no difference, another module is, and says in what. (The modules are stock Lean's.)
    #[test]
    fn a_pack_is_held_against_another_by_what_it_holds() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let root = scratch("pack");
        let at = |name: &str| root.join(name);
        let pack = |module: &str, name: NameLit, text: &str| {
            let olean = stock.join("lib/lean").join(module);
            let image = Image::open_module(&olean).unwrap();
            let ilean = ilean::module_section(&name.into(), text.as_bytes());
            adapter::module_pack(&name.into(), &image, None, vec![ilean]).unwrap()
        };
        let one = pack("Init/Data/Ord.olean", name!("A"), "{}");
        let file = |name: &str| at(name).join(".lake/build/lib/lean/A.slean");
        for (name, bytes, built) in [
            ("one", &one, 1),
            ("later", &one, 2),
            ("another maker", &one, 1),
            (
                "another",
                &pack("Init/Data/Char.olean", name!("A"), "{}"),
                1,
            ),
        ] {
            workspace(&at(name), &[("build/lib/lean/A.slean", bytes)]);
            let trace = lake_traces::Record {
                data: name.as_bytes().to_vec(),
                mtime: (built, 0),
            };
            let records = [("lib/lean/A.trace".to_string(), trace)].into();
            lake_traces::fill_pack(&file(name), &records).unwrap();
        }
        let read = |name: &str| std::fs::read(file(name)).unwrap();
        let mut made = read("another maker");
        made[MADE_AT] ^= 1;
        std::fs::write(file("another maker"), made).unwrap();
        for same in ["later", "another maker"] {
            assert!(read(same) != read("one"));
            let held = hold(&[at("one")], &[at(same)]).unwrap();
            assert_eq!((held.same, held.differ.len()), (1, 0), "{same}: {held:?}");
        }
        let held = hold(&[at("one")], &[at("another")]).unwrap();
        let [differs] = &held.differ[..] else {
            panic!("{held:?}");
        };
        let start = ".lake/build/lib/lean/A.slean: ";
        let says = differs.strip_prefix(start).unwrap_or_default();
        assert!(says.contains("the modules differ: "), "{differs}");
        // (a module of more parts than one has its `.ilean` too, and the packages' modules have theirs)
        for (name, text) in [("its", "{}"), ("no more its", "{\"a\":1}")] {
            let own = pack("Init/Data/Ord.olean", name!("A.B"), text);
            let of_package = merge::package(&[&Pack::of_bytes(own.clone()).unwrap()]).unwrap();
            let ileans = [("p/lib/lean/A/B.ilean".to_string(), text.as_bytes().to_vec())];
            let of_package = with_lake_files(&of_package, ileans).unwrap();
            workspace(
                &at(name),
                &[
                    ("build/lib/lean/A/B.slean", &own),
                    (&format!("build/lib/lean/{PACK_FILE}"), &of_package),
                ],
            );
        }
        let held = hold(&[at("its")], &[at("no more its")]).unwrap();
        let of = |file: String| format!(".lake/build/lib/lean/{file}: its `.ilean`");
        let differ = [of("A/B.slean".into()), of(format!("{PACK_FILE}: A.B"))];
        assert_eq!(held.differ, differ);
        let _ = std::fs::remove_dir_all(&root);
    }
}
