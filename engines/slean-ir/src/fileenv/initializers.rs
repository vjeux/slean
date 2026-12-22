//! spec 015 FR82: the order in which a precompiled module's native code initializes it, for a run that has
//! the module's files and does it itself.

use super::*;
use crate::init_order::{CStep, in_c, listed};
use crate::name::{IrPhases, module_init_fn_name};

impl FileEnv {
    /// The places in `inits`, the `[builtin_init]` declarations of the module `m` and then its `[init]`
    /// ones, each kind in its attribute's order, in the order that the module's native code runs them.
    /// Its files say that ([`listed`]), or the C its build kept does; an error when neither does. `file`:
    /// the pack or a part of the `.olean` it was read from. `package`: its package (`Package.id?`).
    pub fn init_order(
        file: &Path,
        m: &Name,
        package: Option<&str>,
        inits: &[Init],
    ) -> Result<Vec<usize>, String> {
        let (olean, c) = if file.extension().is_some_and(|x| x == "slean") {
            let src = PackSrc::open(file)?;
            let row = (src.module_row(m)).ok_or_else(|| format!("{m}: not in its pack"))?;
            let held = slean_pack::held::Held::Own(file.to_path_buf());
            (Olean::Pack(src, row), slean_pack::c_text::of(&held))
        } else {
            let mut file = file.to_path_buf();
            while file.extension().is_some_and(|x| x != "olean") {
                file.set_extension("");
            }
            let c = kept_c(&file, m);
            (Olean::Path(file), c)
        };
        let by_files = olean.starts(m).and_then(|at| {
            let inits: Vec<&Init> = inits.iter().collect();
            listed(&inits, Vec::new(), &at, &|_| false)
        });
        let why = match by_files {
            Ok(_) => return Ok((0..inits.len()).collect()),
            Err(why) => why,
        };
        let Some(c) = c.and_then(|c| String::from_utf8(c).ok()) else {
            return Err(why);
        };
        let attrs = olean.with(m, true, Module::attrs_in)?.unwrap_or_default();
        order_in_c(&c, m, package, &attrs, inits)
    }
}

/// [`FileEnv::init_order`] by the module's C.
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
    let phases: &[IrPhases] = match attrs.is_module {
        Some(true) => &[IrPhases::Runtime, IrPhases::Comptime],
        _ => &[IrPhases::All],
    };
    let mut order = Vec::with_capacity(inits.len());
    for phase in phases {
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

/// The C that Lake keeps apart from the module `m`'s `.olean` file `olean` (`<build>/lib/lean/<m>.olean`,
/// `<build>/ir/<m>.c`), as stock Lake does for every module: when its trace says that the module's last build
/// wrote it.
fn kept_c(olean: &Path, m: &Name) -> Option<Vec<u8>> {
    use slean_base::modname::path;
    let key = module_key_of(m);
    let lib = olean.ancestors().nth(m.comps().len())?;
    let build = lib.parent()?.parent()?;
    if path(lib, &key, "olean") != olean {
        return None;
    }
    let c = std::fs::read(path(&build.join("ir"), &key, "c")).ok()?;
    let trace = std::fs::read(path(lib, &key, "trace")).ok()?;
    let hash = format!("{:016x}", slean_pack::records::lake_hash(&c));
    let says = trace.windows(hash.len()).any(|w| w == hash.as_bytes());
    says.then_some(c)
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

    /// spec 015 FR82: the C beside a module's `.olean` counts when its trace says that the build which wrote
    /// the one wrote the other.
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
        let hash = slean_pack::records::lake_hash(C.as_bytes());
        let trace = |hash: u64| {
            let trace =
                format!(r#"{{"outputs": {{"o": ["{hash:016x}.olean"], "c": "{hash:016x}.c"}}}}"#);
            std::fs::write(lib.join("B.trace"), trace).unwrap();
        };
        trace(hash);
        assert_eq!(kept("A.B").as_deref(), Some(C.as_bytes()));
        assert_eq!((kept("A.C"), kept("B")), (None, None));
        trace(hash ^ 1);
        assert_eq!(kept("A.B"), None);
        std::fs::remove_dir_all(&build).unwrap();
    }
}
