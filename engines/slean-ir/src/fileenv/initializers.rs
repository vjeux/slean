//! spec 015 FR82: what a precompiled module's native code initializes and in what order, for a run that has the
//! module's files and does it itself.

use super::*;
use crate::init_order::{CStep, in_c, listed};
use crate::name::{IrPhases, module_init_fn_name};

impl FileEnv {
    /// What the native code of the module `m` initializes, in its order: each `[builtin_init]` and `[init]`
    /// declaration and its initializer (anonymous for an action). The module's files say that ([`listed`]),
    /// or the C its build kept does; an error when neither does. `read`: the pack or the part file that an
    /// import read it from. `dirs`: the search path. `package`: its package (`Package.id?`).
    pub fn initializers(
        read: &Path,
        dirs: &[PathBuf],
        m: &Name,
        package: Option<&str>,
    ) -> Result<Vec<(Name, Name)>, String> {
        let (data, c) = own_files(read, dirs, m)?;
        let all = data.with(m, true, |md| {
            let regular = md.name_pairs("Lean.regularInitAttr", &mut Decoder::new())?;
            Ok((Module::attrs_in(md)?, regular))
        })?;
        let (attrs, regular) = all.ok_or_else(|| format!("{m}: no data"))?;
        let kind = |all: &[(Name, Name)], builtin| {
            let init = move |(d, by): &(Name, Name)| (d.clone(), by.clone(), builtin);
            all.iter().map(init).collect::<Vec<Init>>()
        };
        let inits = [kind(&attrs.builtin_inits, true), kind(&regular, false)].concat();
        let order = match by_files(&data, m, &attrs, &inits) {
            Ok(order) => order,
            Err(why) => {
                let c = c.text(m).and_then(|c| String::from_utf8(c).ok());
                order_in_c(&c.ok_or(why)?, m, package, &attrs, &inits)?
            }
        };
        let init = |i: usize| (inits[i].0.clone(), inits[i].1.clone());
        Ok(order.into_iter().map(init).collect())
    }
}

/// Where the C is that a module's last build wrote.
enum KeptC {
    /// In its pack.
    Pack(PathBuf),
    /// Beside its `.olean`, if at all ([`kept_c`]).
    Olean(PathBuf),
    /// In a file its trace names.
    File(PathBuf),
    None,
}

impl KeptC {
    fn text(&self, m: &Name) -> Option<Vec<u8>> {
        match self {
            KeptC::Pack(p) => slean_pack::c_text::of(&slean_pack::held::Held::Own(p.clone())),
            KeptC::Olean(p) => kept_c(p, m),
            KeptC::File(p) => std::fs::read(p).ok(),
            KeptC::None => None,
        }
    }
}

/// All of the module `m`'s data, by the file `read` an import read some of it from: the pack, or the part
/// file with the others beside it, each of which has the name of its contents in Lake's artifact cache.
fn own_files(read: &Path, dirs: &[PathBuf], m: &Name) -> Result<(Olean, KeptC), String> {
    if read.extension().is_some_and(|x| x == "slean") {
        let src = PackSrc::open(read)?;
        let row = (src.module_row(m)).ok_or_else(|| format!("{m}: not in its pack"))?;
        return Ok((Olean::Pack(src, row), KeptC::Pack(read.to_path_buf())));
    }
    if let Some(olean) = olean_beside(read, m) {
        return Ok((Olean::Path(olean.clone()), KeptC::Olean(olean)));
    }
    if let Some((parts, c)) = cached_files(read, dirs, m) {
        let img = Image::open_chain(&parts.each_ref()).map_err(err(read))?;
        return Ok((Olean::Open(img), c.map_or(KeptC::None, KeptC::File)));
    }
    // (a file outside the module system is all there is of its module)
    let img = Image::open_chain(&[read]).map_err(err(read))?;
    let data = ModuleData::read(&img, img.root()).map_err(|e| format!("{m}: {e}"))?;
    match data.is_module {
        true => Err("its other files are not found".to_string()),
        false => Ok((Olean::Open(img), KeptC::None)),
    }
}

/// The phases whose initializers a module's native code runs, one after the other.
fn phases(attrs: &Attrs) -> &'static [IrPhases] {
    match attrs.is_module {
        Some(true) => &[IrPhases::Runtime, IrPhases::Comptime],
        _ => &[IrPhases::All],
    }
}

/// The places in `inits` in the order the module's native code runs them, where its files prove it.
fn by_files(olean: &Olean, m: &Name, attrs: &Attrs, inits: &[Init]) -> Result<Vec<usize>, String> {
    if inits.len() < 2 {
        return Ok((0..inits.len()).collect());
    }
    let at = olean.starts(m)?;
    let mut order = Vec::with_capacity(inits.len());
    for phase in phases(attrs) {
        let mine = |i: &usize| {
            *phase == IrPhases::All
                || (*phase == IrPhases::Comptime) == attrs.meta.contains(&inits[*i].0)
        };
        let places: Vec<usize> = (0..inits.len()).filter(mine).collect();
        let of_phase: Vec<&Init> = places.iter().map(|&i| &inits[i]).collect();
        listed(&of_phase, Vec::new(), &at, &|_| false)?;
        order.extend(places);
    }
    Ok(order)
}

/// The places in `inits` in the order the module's C runs them.
fn order_in_c(
    c: &str,
    m: &Name,
    package: Option<&str>,
    attrs: &Attrs,
    inits: &[Init],
) -> Result<Vec<usize>, String> {
    let prefix = package_symbol_prefix(package);
    let symbol = |d: &Name| {
        let exported = attrs.exports.get(d).cloned();
        exported.unwrap_or_else(|| d.mangle(&prefix))
    };
    let places = inits.iter().enumerate();
    let places: FxMap<String, usize> = places.map(|(i, init)| (symbol(&init.0), i)).collect();
    let mut order = Vec::with_capacity(inits.len());
    for phase in phases(attrs) {
        for step in in_c(c, &module_init_fn_name(m, package, *phase))? {
            let d = match step {
                CStep::Set { decl, .. } => decl,
                CStep::Do(action) => action,
                CStep::Compute(_) => continue,
            };
            let place = places.get(d);
            order.push(*place.ok_or_else(|| format!("its C runs `{d}`, no initializer of it"))?);
        }
    }
    let mut once = order.clone();
    once.sort_unstable();
    match once.into_iter().eq(0..inits.len()) {
        true => Ok(order),
        false => Err("its C does not run each of its initializers once".to_string()),
    }
}

/// The extensions of the files that an import reads of a module.
const PARTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];

/// The `.olean` beside the part file `read` of the module `m`, where it has the module's name.
fn olean_beside(read: &Path, m: &Name) -> Option<PathBuf> {
    let dir = read.ancestors().nth(m.comps().len())?;
    let key = module_key_of(m);
    let file = |ext| slean_base::modname::path(dir, &key, ext);
    PARTS
        .iter()
        .any(|ext| file(ext) == read)
        .then(|| file(PARTS[0]))
}

/// The files beside `read` that are the module `m`'s data and its C, by the trace of its last build, which
/// is under one of `dirs` and names each by its contents (`<hash>.olean`), `read` too.
fn cached_files(
    read: &Path,
    dirs: &[PathBuf],
    m: &Name,
) -> Option<([PathBuf; 3], Option<PathBuf>)> {
    let name = read.file_name()?.to_str()?;
    let key = module_key_of(m);
    let traces = dirs
        .iter()
        .map(|d| slean_base::modname::path(d, &key, "trace"));
    let names = |t: &String| t.split('"').any(|s| s == name);
    let trace = traces
        .filter_map(|t| std::fs::read_to_string(t).ok())
        .find(names)?;
    let named = |ext: &str| {
        let is = |s: &&str| {
            let hash = s.strip_suffix(ext).and_then(|s| s.strip_suffix('.'));
            hash.is_some_and(|h| h.len() == 16 && h.bytes().all(|b| b.is_ascii_hexdigit()))
        };
        trace.split('"').find(is).map(|s| read.with_file_name(s))
    };
    let parts = [named(PARTS[0])?, named(PARTS[1])?, named(PARTS[2])?];
    Some((parts, named("c").filter(|c| c.is_file())))
}

/// The directory in which `olean` is the `.olean` of the module `m`.
fn directory_of<'a>(olean: &'a Path, m: &Name) -> Option<&'a Path> {
    let dir = olean.ancestors().nth(m.comps().len())?;
    (slean_base::modname::path(dir, &module_key_of(m), "olean") == olean).then_some(dir)
}

/// The C that Lake keeps apart from the module `m`'s `.olean` file `olean` (`<build>/lib/lean/<m>.olean`,
/// `<build>/ir/<m>.c`), as stock Lake does for every module: when its trace says that one build wrote both.
fn kept_c(olean: &Path, m: &Name) -> Option<Vec<u8>> {
    use slean_base::modname::path;
    let key = module_key_of(m);
    let lib = directory_of(olean, m)?;
    let build = lib.parent()?.parent()?;
    let c = std::fs::read(path(&build.join("ir"), &key, "c")).ok()?;
    let trace = std::fs::read(path(lib, &key, "trace")).ok()?;
    let wrote = |bytes: &[u8]| {
        let hash = format!("{:016x}", slean_pack::records::lake_hash(bytes));
        trace.windows(hash.len()).any(|w| w == hash.as_bytes())
    };
    (wrote(&c) && wrote(&std::fs::read(olean).ok()?)).then_some(c)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What Lean writes of a module of the module system that starts with four initializers.
    const C: &str = "LEAN_EXPORT lean_object* runtime_initialize_p_M(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = lp_p_M_r__init();
if (lean_io_result_is_error(res)) return res;
lp_p_r = lean_io_result_get_value(res);
lean_mark_persistent(lp_p_r);
lean_dec_ref(res);
res = lp_p_add();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = times();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
LEAN_EXPORT lean_object* meta_initialize_p_M(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = lp_p_late();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
";

    /// spec 015 FR82: both kinds in turn as the C has them, an exported name and the `meta` phase
    /// included; C that is another module's, or an older one's, is an error and never an order.
    #[test]
    fn initializers_run_as_the_c_says() {
        let name = Name::from_dotted;
        let init = |d: &str, by: &str, builtin| (name(d), name(by), builtin);
        let inits = [
            init("r", "M.r_init", true),
            init("timesTen", "", true),
            init("add", "", false),
            init("late", "", false),
        ];
        let mut attrs = Attrs {
            is_module: Some(true),
            ..Attrs::default()
        };
        attrs.exports.insert(name("timesTen"), "times".into());
        let order =
            |attrs: &Attrs, inits: &[Init]| order_in_c(C, &name("M"), Some("p"), attrs, inits);
        assert_eq!(order(&attrs, &inits), Ok(vec![0, 2, 1, 3]));
        // (one that it does not run, one that it runs and the files do not have, and no such phase)
        let more = [&inits[..], &[init("more", "", false)]].concat();
        assert!(
            order(&attrs, &more)
                .unwrap_err()
                .contains("each of its initializers once")
        );
        assert!(
            order(&attrs, &inits[..3])
                .unwrap_err()
                .contains("`lp_p_late`")
        );
        assert!(order(&Attrs::default(), &inits).is_err());
    }

    /// spec 015 FR82: files that have the names of their contents, as Lake's artifact cache keeps them, are
    /// a module's when its trace names them together; without that, one of them is not all of it.
    #[test]
    fn a_modules_files_are_found_by_its_trace() {
        let dir = std::env::temp_dir().join(format!("slean-ir-cached-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (cache, lib) = (dir.join("cache"), dir.join("lib"));
        for d in [&cache, &lib.join("A")] {
            std::fs::create_dir_all(d).unwrap();
        }
        let m = Name::from_dotted("A.B");
        let file = |k: usize, ext: &str| cache.join(format!("{k:016x}.{ext}"));
        let parts = [file(1, PARTS[0]), file(2, PARTS[1]), file(3, PARTS[2])];
        let found = |read: &Path| cached_files(read, &[dir.clone(), lib.clone()], &m);
        assert_eq!(found(&parts[0]), None);
        let name = |f: &PathBuf| f.file_name().unwrap().to_str().unwrap().to_string();
        let names = parts.each_ref().map(name);
        let trace = format!(
            r#"{{"o": ["{}", "{}", "{}"], "r": "{}", "c": "{}", "log": "-c M.c"}}"#,
            names[0],
            names[1],
            names[2],
            name(&file(4, "ir")),
            name(&file(5, "c")),
        );
        std::fs::write(lib.join("A/B.trace"), trace).unwrap();
        // (whichever of them was read; the C only where it is)
        assert_eq!(found(&file(4, "ir")), Some((parts.clone(), None)));
        std::fs::write(file(5, "c"), "").unwrap();
        assert_eq!(found(&parts[0]), Some((parts.clone(), Some(file(5, "c")))));
        assert_eq!(found(&file(6, "olean")), None);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 015 FR82: the C beside a module's `.olean` counts when its trace says that one build wrote both.
    #[test]
    fn a_c_counts_that_its_build_wrote() {
        let build = std::env::temp_dir().join(format!("slean-ir-kept-c-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&build);
        let (lib, ir) = (build.join("lib/lean/A"), build.join("ir/A"));
        for d in [&lib, &ir] {
            std::fs::create_dir_all(d).unwrap();
        }
        let olean = lib.join("B.olean");
        std::fs::write(ir.join("B.c"), C).unwrap();
        let kept = |m: &str| kept_c(&olean, &Name::from_dotted(m));
        assert_eq!(kept("A.B"), None);
        std::fs::write(&olean, "data").unwrap();
        let [data, c] = ["data", C].map(|b| slean_pack::records::lake_hash(b.as_bytes()));
        let trace = |data: u64, c: u64| {
            let trace =
                format!(r#"{{"outputs": {{"o": ["{data:016x}.olean"], "c": "{c:016x}.c"}}}}"#);
            std::fs::write(lib.join("B.trace"), trace).unwrap();
        };
        trace(data, c);
        assert_eq!(kept("A.B").as_deref(), Some(C.as_bytes()));
        assert_eq!((kept("A.C"), kept("B")), (None, None));
        for (data, c) in [(data, c ^ 1), (data ^ 1, c)] {
            trace(data, c);
            assert_eq!(kept("A.B"), None);
        }
        std::fs::remove_dir_all(&build).unwrap();
    }
}
