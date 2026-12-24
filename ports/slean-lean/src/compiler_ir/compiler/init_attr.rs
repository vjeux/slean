//! Port of `Lean.Compiler.InitAttr` (`src/Lean/Compiler/InitAttr.lean`): the `@[init]` and
//! `@[builtin_init]` attributes and queries, `declareBuiltin`, and the interpreter-side initializer
//! runs (`runInitAttrs`, `runInitAttrsForModules`, `runInitAttrForMod`).

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, Name, NameView};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::{ParametricAttribute, ParametricAttributeApi};
use lean_types::lean::environment::{LeanEnvironment, PersistentEnvExtension};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::setup::IRPhases;
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};

/// `n == c` for a name `c` with one string component.
fn is_name1(n: &Name, c: &str) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            matches!(pre.view(), NameView::Anonymous) && str.as_str() == c
        }
        _ => false,
    }
}

/// `n`'s module key ([`slean_base::modname::join`] of its components): a module name as Lake's
/// planner writes it.
fn dotted(n: &Name) -> String {
    let mut comps = Vec::new();
    let mut cur = n.clone();
    loop {
        let next = match cur.view() {
            NameView::Str { pre, str } => {
                comps.push(str.as_str().to_string());
                pre.clone()
            }
            NameView::Num { pre, i } => {
                comps.push(i.to_string());
                pre.clone()
            }
            NameView::Anonymous => break,
        };
        cur = next;
    }
    comps.reverse();
    slean_base::modname::join(&comps)
}

/// spec 015 FR77: what this run loads as native code: the libraries that stock Lake links and lists
/// among a module's `dynlibs` and plugins, and slean's Lake lists as files saying what they are
/// (`slean_ir::library::LoadList`).
#[derive(Default)]
struct Loads {
    /// Those files, in the order the libraries are loaded.
    lists: Vec<String>,
    /// How many of them are loaded, and the number of the library they make, 0 for none.
    loaded: (usize, u32),
}

static LOADS: lean_obj::session::SessionLocal<crate::sync::Mutex<Loads>> =
    lean_obj::session::SessionLocal::new();

fn loads<R>(f: impl FnOnce(&mut Loads) -> R) -> R {
    LOADS.with(|l| f(&mut l.lock().unwrap_or_else(|e| e.into_inner())))
}

/// spec 015 FR77: the place of `path` among the files that say what this run loads, whose modules the
/// next import loads ([`load_plugins`]); `None` for a shared library.
pub fn load_list(path: &str) -> Option<usize> {
    slean_base::natives::is_load_list(path).then(|| {
        loads(|l| {
            l.lists.iter().position(|x| x == path).unwrap_or_else(|| {
                l.lists.push(path.to_string());
                l.lists.len() - 1
            })
        })
    })
}

/// What `importModules` does first: loads the plugins `plugins` and runs their initializers, once each.
/// spec 015 FR77: with them the precompiled libraries this run loads in memory. (Outside any module's
/// initializers: what they register is every import's of this run, whatever it imports.)
pub(crate) fn load_plugins(
    plugins: &LArray<lean_types::lean::setup::Plugin>,
) -> Result<(), IoError> {
    use lean_types::lean::setup::PluginApi as _;
    let importing = crate::lean_globals::lean::importing_flag::IMPORTING_REF.get();
    let importing = lean_obj::monad::LeanRef::<Obj>::new(importing.clone());
    let importing = importing.expect("importingRef: an IO.Ref");
    let places = plugins
        .iter()
        .map(|p| load_list(p.path().to_string().as_str()));
    let places: Vec<Option<usize>> = places.collect();
    let (lists, loaded) = loads(|l| (l.lists.clone(), l.loaded.0));
    if loaded != 0 && lists.len() != loaded {
        let e = "the precompiled libraries of this run are loaded already";
        return Err(IoError::user_error(LString::new(e)));
    }
    let strings = |s: &[String]| LArray::from_vec(s.iter().map(|s| LString::new(s)).collect());
    let (paths, dirs) = (
        strings(&lists),
        strings(&crate::data::util::path::search_path_dirs()),
    );
    let load = |plugin: usize| {
        let number = slean_library_load(&paths, &dirs, plugin as u32)?;
        loads(|l| l.loaded = (lists.len(), number.unbox().unwrap_or(0) as u32));
        Ok(())
    };
    // `withImporting`
    let was = importing.get();
    importing.set(Obj::boxed(1));
    let r = (|| {
        if !lists.is_empty() {
            // (the code of every shared library is there before that of those in memory, which may use it)
            for (p, _) in plugins.iter().zip(&places).filter(|(_, l)| l.is_none()) {
                crate::env::load_dynlib::open_plugin(&p.path())?;
            }
            load(lists.len())?;
        }
        for (p, place) in plugins.iter().zip(places) {
            match place {
                Some(place) => load(place)?,
                None => {
                    crate::env::load_dynlib::load_plugin(p.path().clone(), p.init_fn_q().clone())?;
                }
            }
        }
        Ok(())
    })();
    importing.set(was);
    r
}

/// The files that say what this run loads, in order ([`load_list`]).
pub fn load_lists() -> Vec<String> {
    loads(|l| l.lists.clone())
}

/// The number of the libraries this run loaded, 0 for none ([`load_plugins`]).
pub(crate) fn libraries() -> u32 {
    loads(|l| l.loaded.1)
}

/// Whether `module` is one of the libraries this run loaded.
fn is_loaded(module: &Name) -> bool {
    let n = libraries();
    n != 0 && slean_library_has(n, module) != 0
}

/// What each import this process made was made with ([`libraries`]), if with any, by the address of its
/// list of module data, which all its environments share.
static OF_IMPORTS: crate::sync::LazyLock<
    crate::sync::RwLock<std::collections::HashMap<usize, u32>>,
> = crate::sync::LazyLock::new(Default::default);

/// Notes the run's libraries as those of the import whose modules' data is `data`. (Called for every
/// import, so that a list at an address a freed one had has its own.)
pub(crate) fn note_libraries(data: &Obj) {
    let mut of = OF_IMPORTS.write().unwrap_or_else(|e| e.into_inner());
    match libraries() {
        0 => of.remove(&data.addr()),
        n => of.insert(data.addr(), n),
    };
}

/// spec 015 FR77: the number of the libraries loaded by the run that imported `env`'s modules, 0 for
/// none: not this run's, which may be a later one of the process, calling a closure of the first.
pub fn library_of(env: &lean_types::lean::environment::LeanEnvironment) -> u32 {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let header = crate::env::environment::header(env);
    let of = OF_IMPORTS.read().unwrap_or_else(|e| e.into_inner());
    let n = of.get(&header.module_data().as_obj().addr());
    n.copied().unwrap_or(0)
}

/// Whether an import this run makes can go on from the import `env`: one of a run that loaded the same
/// libraries, whose initializers registered the same extensions in the same order.
pub(crate) fn same_libraries(env: &lean_types::lean::environment::LeanEnvironment) -> bool {
    library_of(env) == libraries()
}

/// Whose a module is that an environment imports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Whose {
    /// Lean's own library's: `Init`, `Std`, `Lean`, or below one of them.
    Library,
    /// The toolchain's too, `Lake` or below it.
    Lake,
    /// Any other one, by its name or by where it was read from.
    User,
}

/// spec 015 FR74: whose the modules are that `env` imports, and the place of `Init.Prelude` where the
/// library was read from a pack. The toolchain's are those of its names that were read from the pack that
/// holds `Init.Prelude` with other modules. Where there is no such pack (the library as files, or being
/// built, each module in one of its own), those of no package: a package's `Std.Extra` is the package's.
pub fn whose_modules(
    env: &lean_types::lean::environment::LeanEnvironment,
) -> (Vec<Whose>, Option<usize>) {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let header = crate::env::environment::header(env);
    let data: Vec<&Obj> = header.module_data().iter().map(|m| m.as_obj()).collect();
    let packs = crate::env::pack_read::pack_numbers(&data);
    let names = crate::env::environment::all_imported_module_names(env);
    let named: Vec<Whose> = names.iter().map(named_as).collect();
    let is_prelude =
        |(n, of): (&Name, &Whose)| *of == Whose::Library && dotted(n) == "Init.Prelude";
    let prelude = names.iter().zip(&named).position(is_prelude);
    let toolchain = prelude
        .and_then(|i| *packs.get(i)?)
        .filter(|pack| packs.iter().filter(|p| **p == Some(*pack)).count() > 1);
    let of_no_package = |i: usize| {
        let package =
            crate::compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_by_idx_q;
        package(env, &Nat::from_u64(i as u64)).get().is_none()
    };
    let whose = named.into_iter().enumerate().map(|(i, named)| {
        let is_the_toolchains = |i: usize| match toolchain {
            Some(pack) => packs.get(i) == Some(&Some(pack)),
            None => of_no_package(i),
        };
        match named != Whose::User && is_the_toolchains(i) {
            true => named,
            false => Whose::User,
        }
    });
    (whose.collect(), toolchain.and(prelude))
}

/// Whose `module` is by its name alone.
fn named_as(module: &Name) -> Whose {
    let mut n = module.clone();
    loop {
        let pre = match n.view() {
            NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
                return match str.as_str() {
                    "Init" | "Std" | "Lean" => Whose::Library,
                    "Lake" => Whose::Lake,
                    _ => Whose::User,
                };
            }
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.clone(),
            NameView::Anonymous => return Whose::User,
        };
        n = pre;
    }
}

/// `Lean.getIOTypeArg` (private): `α` of `IO α`.
pub fn get_io_type_arg(e: &Expr) -> Option<&Expr> {
    match e.view() {
        ExprView::App { r#fn, arg } => match r#fn.view() {
            ExprView::Const { decl_name, .. } if is_name1(decl_name, "IO") => Some(arg),
            _ => None,
        },
        _ => None,
    }
}

/// `Lean.getIOTypeArg` (private), with an owned result.
#[lean_obj::lean_export("_private.Lean.Compiler.InitAttr.0.Lean.getIOTypeArg", boxed)]
pub fn get_io_type_arg_entry(e: &Expr) -> LOption<Expr> {
    LOption::from_option(get_io_type_arg(e).cloned())
}

/// `Lean.isUnitType` (private).
#[lean_obj::lean_export("_private.Lean.Compiler.InitAttr.0.Lean.isUnitType", boxed)]
pub fn is_unit_type(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if is_name1(decl_name, "Unit"))
}

/// `Lean.isIOUnit` (private).
#[lean_obj::lean_export("_private.Lean.Compiler.InitAttr.0.Lean.isIOUnit", boxed)]
pub fn is_io_unit(e: &Expr) -> bool {
    get_io_type_arg(e).is_some_and(is_unit_type)
}

/// `Lean.runModInit` (private): runs the module's native initializer, if it is linked.
#[lean_obj::lean_export("_private.Lean.Compiler.InitAttr.0.Lean.runModInit", io, boxed, repr(x2 = u8))]
pub fn run_mod_init(
    module: Name,
    pkg_q: &LOption<LString>,
    phases: IRPhases,
) -> Result<bool, IoError> {
    let sym = crate::compiler_ir::compiler::name_mangling::mk_module_initialization_function_name(
        module, pkg_q, phases,
    );
    lean_run_mod_init_core(&sym)
}

lean_obj::import! {
    /// spec 015 FR78: runs the `[init]` declaration `decl` of the imported module `module`: `init_decl`, whose
    /// result is its value, or `decl` itself where that is anonymous (slean's `Lean.runInit`).
    fn slean_run_init_of(env: &LeanEnvironment, opts: &lean_types::lean::data::options::Options, module: u32, decl: &Name, init_decl: &Name) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "slean_run_init_of";
    /// spec 015 FR101: whether the initializer that the imported module `module` has for its `[init]` constant `decl`, or one
    /// that does the same, ran where this session's do: 1; 0: it is to run; above 1: it is to, and can't (slean's).
    fn slean_init_ran(env: &LeanEnvironment, opts: &lean_types::lean::data::options::Options, module: u32, decl: &Name) -> u8 = "slean_init_ran";
    /// spec 015 FR77: loads the libraries the files `lists` say, for the bound session (slean's).
    fn slean_library_load(lists: &LArray<LString>, dirs: &LArray<LString>, plugin: u32) -> core::result::Result<Obj, lean_types::init::system::io_error::Error> = "slean_library_load";
    /// spec 015 FR77: runs the initializer of `module` for `phase` (0 the runtime's, 1 the `meta` one's, 2
    /// both) if the loaded library `library` has the module (slean's).
    fn slean_library_init(library: u32, module: &Name, phase: u8) -> core::result::Result<bool, lean_types::init::system::io_error::Error> = "slean_library_init";
    /// spec 015 FR77: whether the loaded library `library` has `module` (slean's).
    fn slean_library_has(library: u32, module: &Name) -> u8 = "slean_library_has";
    /// `Lean.runModInitCore` (`@[extern "lean_run_mod_init_core"]`, the runtime's): runs the module
    /// initializer named `sym` if the binary has it.
    fn lean_run_mod_init_core(sym: &lean_obj::LString) -> core::result::Result<bool, lean_types::init::system::io_error::Error> = "lean_run_mod_init_core";
}

/// `attr.getParam? env fn`.
fn init_param(env: LeanEnvironment, attr: &ParametricAttribute<Name>, fn_: Name) -> Option<Name> {
    let attr = ParametricAttribute::<Obj>::cast_ref(attr.as_obj());
    let r =
        crate::env::attributes::get_param_q(crate::compiler_ir::unused_inhabited(), attr, env, fn_);
    r.get().map(|o| Name::cast_ref(o).clone())
}

/// `Lean.getInitFnNameForCore?`: the initialization function, if `fn` has one (not an `IO Unit`
/// initializer).
#[lean_obj::lean_export("Lean.getInitFnNameForCore?", boxed)]
pub fn get_init_fn_name_for_core_q(
    env: LeanEnvironment,
    attr: &ParametricAttribute<Name>,
    fn_: Name,
) -> LOption<Name> {
    match init_param(env, attr, fn_) {
        Some(n) if !matches!(n.view(), NameView::Anonymous) => LOption::some(n),
        _ => LOption::none(),
    }
}

/// `Lean.getBuiltinInitFnNameFor?`.
#[lean_obj::lean_export("Lean.getBuiltinInitFnNameFor?")]
pub fn get_builtin_init_fn_name_for_q(env: LeanEnvironment, fn_: Name) -> LOption<Name> {
    get_init_fn_name_for_core_q(
        env,
        crate::lean_globals::lean::compiler::init_attr::BUILTIN_INIT_ATTR.get(),
        fn_,
    )
}

/// `Lean.getRegularInitFnNameFor?`.
#[lean_obj::lean_export(
    "Lean.getRegularInitFnNameFor?",
    symbol = "lean_get_regular_init_fn_name_for"
)]
pub fn get_regular_init_fn_name_for_q(env: LeanEnvironment, fn_: Name) -> LOption<Name> {
    get_init_fn_name_for_core_q(
        env,
        crate::lean_globals::lean::compiler::init_attr::REGULAR_INIT_ATTR.get(),
        fn_,
    )
}

/// `Lean.getInitFnNameFor?`: the builtin initializer, else the regular one.
#[lean_obj::lean_export("Lean.getInitFnNameFor?", symbol = "lean_get_init_fn_name_for")]
pub fn get_init_fn_name_for_q(env: LeanEnvironment, fn_: Name) -> LOption<Name> {
    let b = get_builtin_init_fn_name_for_q(env.clone(), fn_.clone());
    if b.get().is_some() {
        return b;
    }
    get_regular_init_fn_name_for_q(env, fn_)
}

/// `Lean.isIOUnitInitFnCore`: `fn` is an `IO Unit` initializer of `attr`.
#[lean_obj::lean_export("Lean.isIOUnitInitFnCore", boxed)]
pub fn is_io_unit_init_fn_core(
    env: LeanEnvironment,
    attr: &ParametricAttribute<Name>,
    fn_: Name,
) -> bool {
    matches!(init_param(env, attr, fn_), Some(n) if matches!(n.view(), NameView::Anonymous))
}

/// `Lean.isIOUnitRegularInitFn`.
#[lean_obj::lean_export("Lean.isIOUnitRegularInitFn", boxed)]
pub fn is_io_unit_regular_init_fn(env: LeanEnvironment, fn_: Name) -> bool {
    is_io_unit_init_fn_core(
        env,
        crate::lean_globals::lean::compiler::init_attr::REGULAR_INIT_ATTR.get(),
        fn_,
    )
}

/// `Lean.isIOUnitBuiltinInitFn`.
#[lean_obj::lean_export("Lean.isIOUnitBuiltinInitFn", boxed)]
pub fn is_io_unit_builtin_init_fn(env: LeanEnvironment, fn_: Name) -> bool {
    is_io_unit_init_fn_core(
        env,
        crate::lean_globals::lean::compiler::init_attr::BUILTIN_INIT_ATTR.get(),
        fn_,
    )
}

/// `Lean.isIOUnitInitFn`.
#[lean_obj::lean_export("Lean.isIOUnitInitFn", boxed)]
pub fn is_io_unit_init_fn(env: LeanEnvironment, fn_: Name) -> bool {
    is_io_unit_builtin_init_fn(env.clone(), fn_.clone()) || is_io_unit_regular_init_fn(env, fn_)
}

/// `Lean.hasInitAttr`.
#[lean_obj::lean_export("Lean.hasInitAttr", boxed)]
pub fn has_init_attr(env: LeanEnvironment, fn_: Name) -> bool {
    get_init_fn_name_for_q(env, fn_).get().is_some()
}

/// `Lean.setBuiltinInitAttr`: `builtinInitAttr.setParam env declName initFnName`.
#[lean_obj::lean_export("Lean.setBuiltinInitAttr")]
pub fn set_builtin_init_attr(
    env: LeanEnvironment,
    decl_name: Name,
    init_fn_name: Name,
) -> Except<LString, LeanEnvironment> {
    crate::env::attributes::set_param(
        crate::compiler_ir::recast(
            crate::lean_globals::lean::compiler::init_attr::BUILTIN_INIT_ATTR
                .get()
                .clone(),
        ),
        env,
        decl_name,
        init_fn_name.into_obj(),
    )
}

/// `Lean.getRegularInitAttrModIdxs`: the modules with `[init]` entries (in the `.olean` or the
/// `.ir`), for `--incr-load`.
#[lean_obj::lean_export("Lean.getRegularInitAttrModIdxs", boxed)]
pub fn get_regular_init_attr_mod_idxs(env: &LeanEnvironment) -> LArray<Nat> {
    let attr = crate::lean_globals::lean::compiler::init_attr::REGULAR_INIT_ATTR.get();
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(attr.ext().as_obj());
    let n = crate::env::environment::header(env).modules().len();
    let mut idxs = Vec::with_capacity(n);
    for mod_idx in 0..n {
        let m = Nat::small(mod_idx);
        let entries = crate::env::environment::get_module_entries(
            crate::compiler_ir::unused_inhabited(),
            ext,
            env,
            &m,
            lean_types::lean::environment::OLeanLevel::Exported,
        );
        if !entries.is_empty()
            || !crate::env::environment::get_module_ir_entries(
                crate::compiler_ir::unused_inhabited(),
                ext,
                env,
                &m,
            )
            .is_empty()
        {
            idxs.push(m);
        }
    }
    LArray::from_vec(idxs)
}

// Startup code (the module's `builtin_initialize` blocks and the attribute they register).

/// `registerInitAttrUnsafe` (`@[implemented_by]` of `registerInitAttrInner`, which
/// `registerInitAttr` calls): an `[init]`-style attribute, `preserveOrder := true` so that `[init]`
/// runs in declaration order.
#[lean_obj::lean_export("Lean.registerInitAttrUnsafe", io, boxed)]
pub fn register_init_attr_unsafe(
    attr_name: Name,
    run_after_import: bool,
    r: Name,
) -> Result<ParametricAttribute<Name>, IoError> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImplCore, AttributeImplCoreApi as _,
        ParametricAttributeImpl, ParametricAttributeImplApi as _,
    };
    let core = AttributeImplCore::mk(
        r,
        attr_name,
        LString::new("initialization procedure for global references"),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let r#impl = ParametricAttributeImpl::<lean_obj::Obj>::mk(
        core,
        register_init_attr_get_param().into_obj(),
        register_init_attr_after_set().into_obj(),
        true,
        register_init_attr_filter_export(run_after_import as u8, 1).into_obj(),
    );
    crate::env::attributes::register_parametric_attribute(crate::compiler_ir::shared(r#impl))
        .map(crate::compiler_ir::recast)
}

/// `registerInitAttrUnsafe`'s `getParam` body (under `withoutExporting`, see
/// [`register_init_attr_unsafe_lam_1`]): the initialization function an `[init f]` names, whose
/// type must be `IO` of the declaration's type, or `Name.anonymous` for an `IO Unit` declaration
/// without one.
#[lean_obj::lean_export("Lean.registerInitAttrUnsafe._lam_0", via = "Lean.Core.CoreM", boxed)]
pub fn register_init_attr_unsafe_lam_0(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Obj,
    stx: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::declaration::{ConstantInfo, ConstantValApi as _};
    let decl = init_attr_get_const_info(m, Name::from_obj(decl_name))?;
    let decl_type = crate::data::vocab::declaration::to_constant_val(&decl)
        .r#type()
        .clone();
    let ident =
        crate::env::attributes::get_ident_q(m, lean_types::init::prelude::Syntax::from_obj(stx))?;
    match ident.get().cloned() {
        Some(init_fn_stx) => {
            let init_fn_name =
                crate::elab::info_tree::main::realize_global_const_no_overload_with_info(
                    m,
                    &init_fn_stx,
                    None,
                )?;
            crate::env::core_m_ops::check_deprecated_at(m, &init_fn_stx, &init_fn_name)?;
            let init_decl: ConstantInfo = init_attr_get_const_info(m, init_fn_name.clone())?;
            let init_type = crate::data::vocab::declaration::to_constant_val(&init_decl)
                .r#type()
                .clone();
            match get_io_type_arg(&init_type) {
                None => {
                    let msg = crate::m!(
                        "initialization function `",
                        init_fn_name,
                        "` must have type of the form `IO <type>`"
                    );
                    crate::compiler_ir::throw_error(m, msg)
                }
                Some(init_type_arg) => {
                    if slean_leanobj::expr_eq::expr_eqv(&decl_type, init_type_arg) {
                        Ok(init_fn_name.into_obj())
                    } else {
                        let msg =
                            crate::m!("initialization function `", init_fn_name, "` type mismatch");
                        crate::compiler_ir::throw_error(m, msg)
                    }
                }
            }
        }
        None => {
            if is_io_unit(&decl_type) {
                Ok(Name::anonymous().into_obj())
            } else {
                let msg = crate::m!("initialization function must have type `IO Unit`");
                crate::compiler_ir::throw_error(m, msg)
            }
        }
    }
}

/// `registerInitAttrUnsafe`'s `getParam`: [`register_init_attr_unsafe_lam_0`] under
/// `withoutExporting`.
#[lean_obj::lean_export("Lean.registerInitAttrUnsafe._lam_1", via = "Lean.Core.CoreM", boxed)]
pub fn register_init_attr_unsafe_lam_1(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Obj,
    stx: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::compiler_ir::compiler::implemented_by_attr::without_exporting(m, |m| {
        register_init_attr_unsafe_lam_0(m, decl_name, stx)
    })
}

/// `registerInitAttrUnsafe`'s `afterSet`, the default `fun _ _ => pure ()`.
#[lean_obj::lean_export("Lean.registerInitAttrUnsafe._lam_2", via = "Lean.Core.CoreM", boxed)]
pub fn register_init_attr_unsafe_lam_2(
    _m: &mut lean_types::monad::CoreM<'_>,
    _decl_name: &Obj,
    _value: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    Ok(Obj::boxed(0))
}

/// `registerInitAttrUnsafe`'s `filterExport := fun env declName _ => !runAfterImport ||
/// isMarkedMeta env declName` (`t` is the lifted `true`).
#[lean_obj::lean_export("Lean.registerInitAttrUnsafe._lam_3", boxed)]
pub fn register_init_attr_unsafe_lam_3(
    run_after_import: u8,
    t: u8,
    env: Obj,
    decl_name: Obj,
    _param: &Obj,
) -> u8 {
    if run_after_import == 0 {
        t
    } else {
        crate::compiler_ir::compiler::meta_attr::is_marked_meta(
            LeanEnvironment::from_obj(env),
            Name::from_obj(decl_name),
        ) as u8
    }
}

/// `builtin_initialize interpretedModInits : IO.Ref NameSet ← IO.mkRef {}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.InitAttr.0.Lean.initFn._@.Lean.Compiler.InitAttr.3590725331._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_interpreted_mod_inits() -> Result<Obj, IoError> {
    use slean_rt::containers::TreeSetExt as _;
    // `{}`: the empty `NameSet` (`Std.TreeSet Name`).
    let empty = lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::empty().into_obj();
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(empty)
        .as_obj()
        .clone())
}

names! {
    INIT = "init";
    BUILTIN_INIT = "builtin_init";
    LEAN_REGULAR_INIT_ATTR = "Lean.regularInitAttr";
    LEAN_BUILTIN_INIT_ATTR = "Lean.builtinInitAttr";
}

// `builtin_initialize regularInitAttr : ParametricAttribute Name ← registerInitAttr `init true`
// (`ref := decl_name%`): its `initFn`, and its `@[builtin_doc]` (the doc string below, the
// declaration's ranges).
/// Registers an initialization procedure. Initialization procedures are run in files that import the
/// file they are defined in.
///
/// This attribute comes in two kinds: Without arguments, the tagged declaration should have type
/// `IO Unit` and are simply run during initialization. With a declaration name as a argument, the
/// tagged declaration should be an opaque constant and the provided declaration name an action in `IO`
/// that returns a value of the type of the tagged declaration. Such initialization procedures store
/// the resulting value and make it accessible through the tagged declaration.
///
/// The `initialize` command should usually be preferred over using this attribute directly.
#[lean_obj::builtin_doc(
    decl = "Lean.regularInitAttr",
    lean_src = "Lean/Compiler/InitAttr.lean:103",
    doc,
    range = "103:0-116:91",
    selection = "116:19-116:34"
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.InitAttr.0.Lean.initFn._@.Lean.Compiler.InitAttr.3980671908._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_regular_init_attr() -> Result<ParametricAttribute<Name>, IoError> {
    register_init_attr_unsafe(
        INIT.get().clone(),
        true,
        LEAN_REGULAR_INIT_ATTR.get().clone(),
    )
}

// `builtin_initialize builtinInitAttr : ParametricAttribute Name ← registerInitAttr `builtin_init
// false`: its `initFn`, and its `@[builtin_doc]`.
/// Registers a builtin initialization procedure.
///
/// This attribute is used internally to define builtin initialization procedures for bootstrapping and
/// should not be used otherwise.
#[lean_obj::builtin_doc(
    decl = "Lean.builtinInitAttr",
    lean_src = "Lean/Compiler/InitAttr.lean:118",
    doc,
    range = "118:0-125:100",
    selection = "125:19-125:34"
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.InitAttr.0.Lean.initFn._@.Lean.Compiler.InitAttr.1632222590._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_init_attr() -> Result<ParametricAttribute<Name>, IoError> {
    register_init_attr_unsafe(
        BUILTIN_INIT.get().clone(),
        false,
        LEAN_BUILTIN_INIT_ATTR.get().clone(),
    )
}

/// `registerInitAttr`'s `ref := by exact decl_name%`: the auto-parameter's tactic block, a
/// compiled constant (own constant, spec 002 FR16).
#[lean_obj::lean_export("Lean.registerInitAttr._auto_1", module = "Lean.Compiler.InitAttr")]
pub fn register_init_attr_auto_1() -> lean_types::init::prelude::Syntax {
    crate::compiler_ir::decl_name_auto_param()
}

/// `getConstInfo` at `CoreM`.
fn init_attr_get_const_info(
    m: &mut lean_types::monad::CoreM<'_>,
    c: Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, lean_types::lean::exception::Exception> {
    crate::core::rt::monad_env::get_const_info(m, c)
}

lean_obj::import! {
    pap fn register_init_attr_get_param() -> lean_obj::closure::Closure = "l_Lean_registerInitAttrUnsafe___lam__1___boxed" / 5;
    pap fn register_init_attr_after_set() -> lean_obj::closure::Closure = "l_Lean_registerInitAttrUnsafe___lam__2___boxed" / 5;
    pap fn register_init_attr_filter_export(run_after_import: u8, t: u8) -> lean_obj::closure::Closure = "l_Lean_registerInitAttrUnsafe___lam__3___boxed" / 5;
}

/// `declareBuiltin forDecl value` (private under `withoutExporting`): the auxiliary definition
/// `mkAuxDeclName (kind := `_regBuiltin ++ forDecl)` of type `IO Unit` and body `value`, added and
/// compiled, then marked `@[builtin_init]` (`IO.ofExcept`'s error as CoreM's message at the
/// current reference).
#[lean_obj::lean_export("Lean.declareBuiltin", boxed)]
pub fn declare_builtin(
    m: &mut lean_types::monad::CoreM<'_>,
    for_decl: Name,
    value: Expr,
) -> Result<(), lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionSafety,
        DefinitionVal, DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _,
    };
    use lean_types::lean::exception::{Exception, ExceptionApi as _};
    crate::compiler_ir::compiler::implemented_by_attr::without_exporting(m, |m| {
        // `mkAuxDeclName (kind := `_regBuiltin ++ forDecl)` at `CoreM`: the auxiliary-declaration
        // name generator's unique name, the generator advanced.
        let kind = slean_init::core_data::init::prelude::name_append(
            crate::core::rt::names::name(&["_regBuiltin"]),
            for_decl,
        );
        let ngen = m.with_state(|s| s.aux_decl_n_gen().clone());
        let p = crate::env::core_m_ops::mk_unique_name(m.env(), ngen, kind);
        let (name, ngen) = (p.fst().clone(), p.snd().clone());
        m.state().update(|s| s.with_aux_decl_n_gen(ngen));
        let ty = Expr::app(
            Expr::r#const(
                crate::core::rt::names::name(&["IO"]),
                lean_types::List::nil(),
            ),
            Expr::r#const(
                crate::core::rt::names::name(&["Unit"]),
                lean_types::List::nil(),
            ),
        );
        let val = DefinitionVal::mk(
            ConstantVal::mk(name.clone(), lean_types::List::nil(), ty),
            value,
            ReducibilityHints::opaque(),
            DefinitionSafety::Safe,
            lean_types::List::cons(name.clone(), lean_types::List::nil()),
        );
        crate::env::add_decl::add_and_compile(m, Declaration::defn_decl(val), true, false)?;
        use lean_types::init::data::format::basic::{Format, FormatApi as _};
        use lean_types::init::prelude::ExceptView;
        match set_builtin_init_attr(m.env(), name, Name::anonymous()).view() {
            ExceptView::Ok { a0: env } => {
                let env = env.clone();
                m.modify_env(|_| env);
                Ok(())
            }
            ExceptView::Error { a0: msg } => {
                let msg = crate::data::vocab::message::message_of_format(Format::text(msg.clone()));
                Err(Exception::error(m.ref_(), msg))
            }
        }
    })
}

/// `getImportedDeclModule env declName` (private, `@[export lean_get_imported_decl_module]`,
/// v4.37): the module defining the imported declaration, or `Name.anonymous`. C++'s interpreter
/// asks it which module a declaration comes from; slean-ir doesn't, but the export is Lean's.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.InitAttr.0.Lean.getImportedDeclModule",
    symbol = "lean_get_imported_decl_module"
)]
pub fn get_imported_decl_module(env: LeanEnvironment, decl_name: Name) -> Name {
    let header = crate::env::environment::header_ref(&env);
    crate::env::environment::get_module_idx_for_q(&env, &decl_name)
        .get()
        .and_then(|idx| idx.to_u64())
        .and_then(|i| header.module_names().get(i as usize).cloned())
        .unwrap_or_else(Name::anonymous)
}

/// `hasNonNativeImport env noNative modIdx` (private, v4.37): whether a direct import of the module
/// is marked in `noNative`. A module's native initializer calls those of all its direct imports, so
/// then the module has no native code either.
fn has_non_native_import(
    env: &LeanEnvironment,
    no_native: &LArray<lean_types::Boxed<bool>>,
    mod_idx: &Nat,
) -> bool {
    let header = crate::env::environment::header_ref(env);
    let Some(data) = mod_idx
        .to_u64()
        .and_then(|i| header.module_data().get(i as usize))
    else {
        return false;
    };
    data.imports().iter().any(|imp| {
        crate::env::environment::get_module_idx_q(env, imp.module())
            .get()
            .and_then(|idx| idx.to_u64())
            .and_then(|i| no_native.get(i as usize))
            .is_some_and(|b| b.get())
    })
}

/// `runInitAttrForMod env opts mod modIdx noNative` (private, unsafe): the module's native
/// initializer when the interpreter's process has one (`runModInit`, not even looked up when a
/// direct import is marked in `noNative`), else, once per module (`interpretedModInits`), each of
/// its `[init]` declarations, interpreted (`evalConst` of an `IO Unit` declaration, or `runInit`
/// of its initializer). Returns whether the module has no native code (v4.37), after
/// `markNonNativeModule`: a hint for C++'s interpreter that slean-ir, which caches its lookups'
/// misses, has no use for.
#[lean_obj::lean_export("_private.Lean.Compiler.InitAttr.0.Lean.runInitAttrForMod", io, boxed)]
pub fn run_init_attr_for_mod(
    env: LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    m: lean_types::lean::environment::EffectiveImport,
    mod_idx: &Nat,
    no_native: &LArray<lean_types::Boxed<bool>>,
) -> Result<bool, IoError> {
    // spec 011 FR30: the extensions its initializers register are the module's
    let module = m.to_import().module().clone();
    // spec 044 FR18: a module whose initializers this process found to do nothing is only recorded
    let init_runtime = runs_runtime_inits(opts, &m);
    let non_native_imp = has_non_native_import(&env, no_native, mod_idx);
    let idle = if non_native_imp {
        None
    } else {
        idle_key(&env, mod_idx, init_runtime, is_loaded(&module))
    };
    if let Some(key) = idle
        && IDLE.read().unwrap_or_else(|e| e.into_inner()).is_idle(key)
    {
        note_module_inits(&module, init_runtime);
        return Ok(true);
    }
    // spec 011 FR32: a module whose initializers write a reference cell they did not create, outside
    // the registries slean scopes, left process-wide state behind (the covering rule's record)
    exempt_scoped_registries();
    let extensions = crate::env::module_data::persistent_env_extensions();
    let ((r, wrote), acted) = crate::env::session_base::acting(|| {
        lean_obj::init_watch::watching_writes(|| {
            crate::env::environment::running_inits_of(&module, &env, || {
                run_init_attr_for_mod_inits(env.clone(), opts, m, mod_idx, non_native_imp)
            })
        })
    });
    // spec 044 FR17: what they saw there may be in the extensions' states
    // (spec 011 FR30: and an import that did more to the list of extensions than add to it gives them their entries by
    // their places in it, which are others in a session that runs the initializers first)
    let now = crate::env::module_data::persistent_env_extensions();
    if acted || !crate::env::environment::only_grown(&extensions, &now) {
        crate::env::session_base::note_acted(|| format!("an initializer of {}", dotted(&module)));
    }
    if wrote {
        note_initialized(dotted(&module));
    }
    if let (Ok((true, Ran::Nothing)), Some(key)) = (&r, idle) {
        IDLE.write().unwrap_or_else(|e| e.into_inner()).note(key);
    }
    r.map(|(none, _)| none)
}

/// What [`run_init_attr_for_mod_inits`] found to run for a module: nothing (no native module
/// initializer, no `[init]` entries), or something.
enum Ran {
    Nothing,
    Something,
}

/// Whether a module's runtime initializers run in this import (`Elab.inServer`, or a module not
/// imported for its runtime only).
fn runs_runtime_inits(
    opts: &lean_types::lean::data::options::Options,
    m: &lean_types::lean::environment::EffectiveImport,
) -> bool {
    in_server(opts) || m.ir_phases() != IRPhases::Runtime
}

/// `Elab.inServer` in `opts`.
fn in_server(opts: &lean_types::lean::data::options::Options) -> bool {
    crate::data::data::options::get(opts, crate::lean_globals::lean::core_m::IN_SERVER.get())
}

/// spec 044 FR18: the modules whose initializers this process found to do nothing: no native
/// module initializer for the phases it runs and no `[init]` or `[builtin_init]` entries in its
/// data, by the address of its module data (a mapped region's, kept for the process; one more in a
/// session that finds no code of Lake's, spec 044 FR45), whether its runtime initializers run, whether
/// the importer is a module and whether the module is a native import of the run (spec 015 FR21: its
/// `[builtin_init]` entries run only then, and a module found to do nothing in one of Lake's in-process
/// sessions that did not import it natively ran none of them in one that did); cleared once a library was
/// loaded or a module initializer registered (`slean_base::natives`), or regions were freed. A
/// session taking a base runs its modules' initializers again (FR18): 2,681 of a 2,802-module
/// Mathlib base's modules have none, and asking each for its native initializer (its symbol
/// name mangled and looked up) and its entries took 9.6 of the 28 ms.
#[derive(Default)]
struct Idle {
    modules: slean_base::natives::Generational<IdleKey>,
}

/// An [`Idle`] module: its module data's address, whether its runtime initializers run, whether
/// the importer is a module, whether it is a native import of the run.
type IdleKey = (usize, bool, bool, bool);

impl Idle {
    /// What the facts kept hold for: the libraries and initializers loaded, the regions mapped.
    fn now() -> (u64, u64) {
        (
            slean_base::natives::initializers_generation(),
            slean_rt::containers::regions::generation(),
        )
    }

    fn is_idle(&self, key: IdleKey) -> bool {
        self.modules.contains(Idle::now(), &key)
    }

    fn note(&mut self, key: IdleKey) {
        self.modules.insert(Idle::now(), key);
    }
}

static IDLE: crate::sync::LazyLock<crate::sync::RwLock<Idle>> =
    crate::sync::LazyLock::new(Default::default);

/// The [`Idle`] key of the module at `mod_idx` of `env`'s header; `None` when its data is not
/// persistent (a module data object that can be freed, whose address another may take).
fn idle_key(
    env: &LeanEnvironment,
    mod_idx: &Nat,
    init_runtime: bool,
    native: bool,
) -> Option<IdleKey> {
    idle_key_in(
        &crate::env::environment::header(env),
        mod_idx.to_u64()? as usize,
        init_runtime,
        native,
    )
}

/// [`idle_key`] of the module at `i` of `header`.
fn idle_key_in(
    header: &lean_types::lean::environment::EnvironmentHeader,
    i: usize,
    init_runtime: bool,
    native: bool,
) -> Option<IdleKey> {
    // (a persistent object: count 0, not a scalar)
    let o = header.module_data().get(i)?.as_obj();
    let at = o.addr() | usize::from(slean_rt::session::shares_process());
    (!o.is_scalar() && o.rc() == 0).then(|| (at, init_runtime, header.is_module(), native))
}

/// `[init]` declarations can have global side effects: each run at most once. A module imported
/// for its runtime only skips its runtime declarations' initializers (whose `.ir` entries such an
/// import may not even read). A process that imports more than once (spec 031 FR66's
/// `lean --lake-worker`) can import it so first and at compile time later: that import runs the
/// initializers the first did not ([`RUNTIME_ONLY`], [`INITS_RUN`]), and none twice. Records the
/// module's initializers as run; whether its `[init]` declarations are to run now.
fn note_module_inits(module: &Name, init_runtime: bool) -> bool {
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    let inits = lean_obj::monad::LeanRef::<TreeSet<Name>>::new(INTERPRETED_MOD_INITS.get().clone())
        .expect("interpretedModInits: an IO.Ref");
    fn lock(
        m: &crate::sync::Mutex<std::collections::BTreeSet<String>>,
    ) -> slean_base::sync::MutexGuard<'_, std::collections::BTreeSet<String>> {
        m.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }
    // this session's records (spec 044 FR5), or the process's
    let runtime_only = RUNTIME_ONLY.get();
    if crate::data::data::name_map::basic::name_set_contains(&inits.get(), module) {
        init_runtime && lock(&runtime_only).remove(&dotted(module))
    } else {
        inits.modify(|s| crate::data::data::name_map::basic::name_set_insert(s, module.clone()));
        if !init_runtime {
            lock(&runtime_only).insert(dotted(module));
        }
        true
    }
}

/// spec 011 FR32: the registries slean scopes per import closure, whose writes leave nothing an
/// import without the writing module sees: attributes and the maps keyed by an attribute's name
/// (simp, simproc, label and `sym` simp sets: `attribute_of_env`), options, linters, derivable
/// classes, equation getters, parser aliases (and the formatter and parenthesizer aliases
/// registered with them, read only for syntax the aliases parse), the environment extensions
/// (FR30: another closure's are at their initial state in an import, scoped ones included), and
/// `interpretedModInits`, the record of the modules whose initializers ran.
fn exempt_scoped_registries() {
    static ONCE: crate::sync::Once = crate::sync::Once::new();
    ONCE.call_once(|| {
        use crate::lean_globals::lean as g;
        for cell in [
            g::attributes::ATTRIBUTE_MAP_REF.get(),
            g::meta::tactic::simp::simp_theorems::SIMP_EXTENSION_MAP_REF.get(),
            g::meta::tactic::simp::simproc::SIMPROC_EXTENSION_MAP_REF.get(),
            g::label_attribute::LABEL_EXTENSION_MAP_REF.get(),
            g::meta::sym::simp::theorems::SYM_SIMP_EXTENSION_MAP_REF.get(),
            g::data::options::OPTION_DECLS_REF.get(),
            g::elab::command::LINTERS_REF.get(),
            g::elab::command::MODULE_LINTERS_REF.get(),
            g::elab::command::STATEFUL_LINTERS_REF.get(),
            g::elab::term::term_elab_m::DERIVABLE_REF.get(),
            g::meta::eqns::GET_EQNS_FNS_REF.get(),
            g::meta::eqns::GET_UNFOLD_EQN_FNS_REF.get(),
            g::parser::extension::PARSER_ALIASES_REF.get(),
            g::pretty_printer::formatter::FORMATTER_ALIASES_REF.get(),
            g::pretty_printer::parenthesizer::PARENTHESIZER_ALIASES_REF.get(),
            g::environment::ENV_EXTENSIONS_REF.get(),
            g::environment::PERSISTENT_ENV_EXTENSIONS_REF.get(),
            g::scoped_env_extension::SCOPED_ENV_EXTENSIONS_REF.get(),
            // the record of the modules whose initializers ran, which this run keeps
            INTERPRETED_MOD_INITS.get(),
        ] {
            lean_obj::init_watch::exempt(cell);
        }
    });
}

/// [`run_init_attr_for_mod`]'s initializers.
fn run_init_attr_for_mod_inits(
    env: LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    m: lean_types::lean::environment::EffectiveImport,
    mod_idx: &Nat,
    non_native_imp: bool,
) -> Result<(bool, Ran), IoError> {
    let module = m.to_import().module().clone();
    let init_runtime = runs_runtime_inits(opts, &m);
    let importer_is_module = crate::env::environment::header(&env).is_module();
    // spec 015 FR77: `runModInit` of a module of the libraries this run loaded, which have its native
    // initializer: what did not run as they were loaded runs now.
    let library = libraries();
    if !non_native_imp && library != 0 {
        let run = |phase| slean_library_init(library, &module, phase);
        let ran = match importer_is_module {
            true => (init_runtime && run(0)?) | run(1)?,
            false => run(2)?,
        };
        if ran {
            return Ok((false, Ran::Something));
        }
    }
    let pkg = crate::compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_by_idx_q(
        &env, mod_idx,
    );
    if !non_native_imp {
        if importer_is_module {
            let runtime = init_runtime && run_mod_init(module.clone(), &pkg, IRPhases::Runtime)?;
            let comptime = run_mod_init(module.clone(), &pkg, IRPhases::Comptime)?;
            if runtime || comptime {
                return Ok((false, Ran::Something));
            }
        } else if run_mod_init(module.clone(), &pkg, IRPhases::All)? {
            return Ok((false, Ran::Something));
        }
    }
    // No native code: `markNonNativeModule mod.module` is C++'s interpreter's hint only.
    // `[init]` declarations can have global side effects: each run at most once. A module imported
    // for its runtime only skips its runtime declarations' initializers (whose `.ir` entries such an
    // import may not even read). A process that imports more than once (spec 031 FR66's
    // `lean --lake-worker`) can import it so first and at compile time later: that import runs the
    // initializers the first did not ([`RUNTIME_ONLY`], [`INITS_RUN`]), and none twice.
    let first = note_module_inits(&module, init_runtime);
    let runs_first = |decl: &Name| {
        let inits_run = INITS_RUN.get();
        let mut run = inits_run.lock().unwrap_or_else(|e| e.into_inner());
        first && run.insert((dotted(&module), dotted(decl)))
    };
    let attr = crate::lean_globals::lean::compiler::init_attr::REGULAR_INIT_ATTR.get();
    let all = module_entries(&env, mod_idx, attr);
    let at = mod_idx.to_u64().expect("an imported module's place") as u32;
    for e in &all {
        let (decl, init_decl) = (e.fst(), e.snd());
        if !init_runtime
            && crate::compiler_ir::compiler::meta_attr::get_ir_phases(env.clone(), decl.clone())
                == IRPhases::Runtime
        {
            continue;
        }
        let run = || {
            lean_obj::init_watch::one_initializer(|| {
                slean_run_init_of(&env, opts, at, decl, init_decl)
            })
        };
        if runs_first(decl) {
            run()?;
        } else if !matches!(init_decl.view(), NameView::Anonymous) {
            // spec 015 FR101: the module may have been built again since, with another initializer
            match slean_init_ran(&env, opts, at, decl) {
                0 => drop(crate::env::environment::running_an_init_again(run)?),
                1 => {}
                why => return Err(cannot_run_again(&module, decl, why)),
            }
        }
    }
    // (else whether it has any was found the first time)
    let ran = match first && all.is_empty() {
        true => Ran::Nothing,
        false => Ran::Something,
    };
    Ok((true, ran))
}

/// spec 011 FR32: the modules whose initializers left process-wide state in this process, by their
/// names (`A.B`): those whose initializers (interpreted or native, [`run_init_attr_for_mod`]) wrote
/// a reference cell they did not create, outside the registries slean scopes per import closure
/// ([`exempt_scoped_registries`]), and outside the toolchain's own libraries
/// ([`TOOLCHAIN_LIBRARIES`]). What they did stays: a package's `IO.Ref`s (Aesop's declared rule
/// sets, written by Mathlib's `declare_aesop_rule_sets`), which no environment scopes.
static INITIALIZED: lean_obj::session::SessionLocal<
    crate::sync::Mutex<std::collections::BTreeSet<String>>,
> = lean_obj::session::SessionLocal::new();

/// The toolchain's own libraries: their modules' initializers are taken as every process's (their
/// native initializers run at an executable's start, and what the others write only their own code
/// reads, through the registries slean scopes).
const TOOLCHAIN_LIBRARIES: [&str; 9] = [
    "Init",
    "Std",
    "Lean",
    "Lake",
    "LakeMain",
    "LeanChecker",
    "LeanExport",
    "LeanIR",
    "Leanc",
];

/// Whether `module` is one of the toolchain's libraries', by its name.
fn of_the_toolchain(module: &Name) -> bool {
    let root = crate::data::util::path::get_root(module);
    TOOLCHAIN_LIBRARIES.contains(&dotted(&root).as_str())
}

/// Notes the module `key` (`A.B`), whose initializers ran, among [`INITIALIZED`] unless it is one of
/// the toolchain's libraries'.
pub fn note_initialized(key: String) {
    let root = key.split('.').next().unwrap_or_default();
    if !TOOLCHAIN_LIBRARIES.contains(&root) {
        INITIALIZED
            .get()
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .insert(key);
    }
}

/// spec 011 FR32: a module whose initializers ran in this process ([`INITIALIZED`]) that an import of
/// the modules `closure` holds (by their names, as `A.B`) lacks. Such an import must not run in this
/// process: it would see what those initializers did, which a process importing only `closure` does
/// not (a later module of a `lean --lake-worker` that does not import Mathlib's
/// `declare_aesop_rule_sets [SetLike]` found `SetLike` among Aesop's default rule sets). `None` when
/// the import covers every one of them.
pub fn foreign_inits(closure: &dyn Fn(&str) -> bool) -> Option<String> {
    INITIALIZED
        .get()
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .iter()
        .find(|m| !closure(m))
        .cloned()
}

/// [`foreign_inits`] of the imported environment `env`'s modules.
pub fn foreign_inits_of(env: &LeanEnvironment) -> Option<String> {
    let header = crate::env::environment::header(env);
    let modules: std::collections::HashSet<String> =
        header.module_names().clone().iter().map(dotted).collect();
    foreign_inits(&|m| modules.contains(m))
}

/// The modules of `interpretedModInits` that only imports for their runtime took in this process
/// ([`run_init_attr_for_mod`]), by their names: their runtime declarations' initializers wait for an
/// import at compile time.
static RUNTIME_ONLY: lean_obj::session::SessionLocal<
    crate::sync::Mutex<std::collections::BTreeSet<String>>,
> = lean_obj::session::SessionLocal::new();

/// The `[init]` declarations [`run_init_attr_for_mod`] ran in this process, by the names of their modules and
/// their own (two modules may have one of a name, each its own: spec 015 FR78): an import that took a module for
/// its runtime only ran some of them, and a later import of the module runs the others.
static INITS_RUN: lean_obj::session::SessionLocal<
    crate::sync::Mutex<std::collections::BTreeSet<(String, String)>>,
> = lean_obj::session::SessionLocal::new();

/// spec 015 FR101: the error of an import that has the module `module` in another build than the one before, and can't run
/// its initializer of the constant `decl`: `why`, as `slean_init_ran` says it.
fn cannot_run_again(module: &Name, decl: &Name, why: u8) -> IoError {
    use lean_types::init::system::io_error::ErrorApi as _;
    let (it, why) = match why {
        2 => ("another", "others have changed what the one before made"),
        3 => (
            "another",
            "the one before has changed what another one made",
        ),
        _ => ("its first", "what that one registered was replaced since"),
    };
    IoError::user_error(LString::new(&format!(
        "module '{}' was built again since this process imported it, with {it} initializer for '{}', and {why}: \
         a new process can import it",
        dotted(module),
        dotted(decl)
    )))
}

/// spec 015 FR101: what the modules of an import say of their code: their IR declarations, and what initializes their
/// constants, as imported and by the modules' places. It holds nothing else of the environment.
pub struct ImportedCode {
    /// The entries of the `.ir` files, then those of the `.olean` files.
    decls: [lean_obj::Shared<LArray<LArray<Obj>>>; 2],
    inits: [lean_obj::Shared<LArray<LArray<Obj>>>; 2],
}

impl ImportedCode {
    pub fn of(env: &LeanEnvironment) -> ImportedCode {
        use crate::env::environment::{imported_ir_entries, imported_olean_entries};
        let of = |ext: &PersistentEnvExtension<Obj, Obj, Obj>| {
            let both = [
                imported_ir_entries(ext, env),
                imported_olean_entries(ext, env),
            ];
            both.map(lean_obj::Shared::new)
        };
        let inits = crate::lean_globals::lean::compiler::init_attr::REGULAR_INIT_ATTR.get();
        ImportedCode {
            decls: of(super::ir::compiler_m::decl_map_ext()),
            inits: of(PersistentEnvExtension::cast_ref(inits.ext().as_obj())),
        }
    }

    /// The IR declaration of the function `f` that the module at `m` has.
    pub fn declaration(
        &self,
        m: usize,
        f: &Name,
    ) -> Option<lean_types::lean::compiler::ir::basic::Decl> {
        let of = |entries: &lean_obj::Shared<LArray<LArray<Obj>>>| {
            let its = entries.get().get(m).cloned();
            its.unwrap_or_else(|| LArray::from_vec(Vec::new()))
        };
        let [ir, olean] = &self.decls;
        super::ir::compiler_m::decl_of_entries(of(ir), || of(olean), f)
    }

    /// The function that the module at `m` has as the initializer of its constant `c`.
    pub fn initializer(&self, m: usize, c: &Name) -> Option<Name> {
        self.inits.iter().find_map(|entries| {
            let its = crate::env::pack_read::built(entries.get().get(m)?.clone());
            let mut its = its.iter().map(lean_types::Prod::<Name, Name>::cast_ref);
            let e = its.find(|e| lean_types::externs::init::prelude::name_beq(e.fst(), c))?;
            (!matches!(e.snd().view(), NameView::Anonymous)).then(|| e.snd().clone())
        })
    }
}

/// `attr.ext.getModuleEntries env modIdx`, then its `.ir` entries not among them.
fn module_entries(
    env: &LeanEnvironment,
    mod_idx: &Nat,
    attr: &ParametricAttribute<Name>,
) -> Vec<lean_types::Prod<Name, Name>> {
    use lean_types::Prod;
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    let ext = PersistentEnvExtension::<Prod<Name, Name>, Prod<Name, Name>, Obj>::cast_ref(
        attr.ext().as_obj(),
    );
    let inst = Inhabited::mk(
        Prod::<Obj, Obj>::new(lean_types::List::<Obj>::nil().into_obj(), Obj::boxed(1)).into_obj(),
    );
    let entries: LArray<Prod<Name, Name>> = LArray::from_obj(
        crate::env::environment::get_module_entries(
            inst.clone(),
            crate::compiler_ir::recast_ref(ext),
            env,
            mod_idx,
            lean_types::lean::environment::OLeanLevel::Exported,
        )
        .into_obj(),
    );
    let ir: LArray<Prod<Name, Name>> = LArray::from_obj(
        crate::env::environment::get_module_ir_entries(
            inst,
            crate::compiler_ir::recast_ref(ext),
            env,
            mod_idx,
        )
        .into_obj(),
    );
    let same = |a: &Prod<Name, Name>, b: &Prod<Name, Name>| {
        lean_types::externs::init::prelude::name_beq(a.fst(), b.fst())
            && lean_types::externs::init::prelude::name_beq(a.snd(), b.snd())
    };
    let mut all: Vec<Prod<Name, Name>> = entries.iter().cloned().collect();
    let first = all.len();
    for e in ir.iter() {
        if !all[..first].iter().any(|x| same(x, e)) {
            all.push(e.clone());
        }
    }
    all
}

/// spec 015 FR78: whether the imported module `mod_idx` gives its declaration `decl` an initializer, whatever another
/// module says of that name.
pub fn has_init_attr_in(env: &LeanEnvironment, mod_idx: &Nat, decl: &Name) -> bool {
    use crate::lean_globals::lean::compiler::init_attr::{BUILTIN_INIT_ATTR, REGULAR_INIT_ATTR};
    [REGULAR_INIT_ATTR.get(), BUILTIN_INIT_ATTR.get()]
        .into_iter()
        .flat_map(|attr| module_entries(env, mod_idx, attr))
        .any(|e| {
            lean_types::externs::init::prelude::name_beq(e.fst(), decl)
                && !matches!(e.snd().view(), NameView::Anonymous)
        })
}

/// `runInitAttrsForModules env modIdxs opts` (`--incr-load`): [`run_init_attr_for_mod`] for each
/// given module index in range, once initializer execution is enabled.
#[lean_obj::lean_export("Lean.runInitAttrsForModules", io, boxed)]
pub fn run_init_attrs_for_modules(
    env: LeanEnvironment,
    mod_idxs: &LArray<Nat>,
    opts: &lean_types::lean::data::options::Options,
) -> Result<(), IoError> {
    use lean_types::init::system::io_error::ErrorApi as _;
    if !crate::data::util::importing_flag::is_initializer_execution_enabled() {
        return Err(IoError::user_error(LString::new(
            "`enableInitializersExecution` must be run before reusing a `--incr-load` snapshot",
        )));
    }
    let mods = crate::env::environment::header(&env).modules().clone();
    for idx in mod_idxs.iter() {
        if let Some(m) = idx.to_u64().and_then(|i| mods.get(i as usize)) {
            run_init_attr_for_mod(env.clone(), opts, m.clone(), idx, &LArray::from_vec(vec![]))?;
        }
    }
    run_left_initializers(&env, opts)
}

/// spec 015 FR87: runs the initializers that an import by a module leaves alone, those of a module it has
/// for its runtime only ([`runs_runtime_inits`]), where a loaded library has the module's code: that code
/// runs for the importer all the same, and reads the constants they set. Called once the import has read
/// all that initializers register, so that the importer gets no attribute, parser or extension by it.
/// (One that ran before does nothing. Lean's own modules are asked too: a package can have a `Std.Extra`.)
pub fn run_left_initializers(
    env: &LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
) -> Result<(), IoError> {
    let header = crate::env::environment::header(env);
    let library = libraries();
    if library == 0 && !slean_base::natives::foreign_code()
        || !header.is_module()
        || !crate::data::util::importing_flag::is_initializer_execution_enabled()
    {
        return Ok(());
    }
    for (i, m) in header.modules().iter().enumerate() {
        if !runs_runtime_inits(opts, m) {
            let module = m.to_import().module();
            if library != 0 && slean_library_init(library, module, 0)? {
                continue;
            }
            let i = Nat::from_u64(i as u64);
            let package =
                crate::compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_by_idx_q(
                    env, &i,
                );
            run_mod_init(module.clone(), &package, IRPhases::Runtime)?;
        }
    }
    Ok(())
}

/// `runInitAttrs env opts` (private, `@[export lean_run_init_attrs]`): [`run_init_attr_for_mod`]
/// for every imported module, once initializer execution is enabled.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.InitAttr.0.Lean.runInitAttrs",
    symbol = "lean_run_init_attrs",
    io,
    boxed
)]
pub fn run_init_attrs(
    env: LeanEnvironment,
    opts: lean_types::lean::data::options::Options,
) -> Result<(), IoError> {
    use lean_types::init::system::io_error::ErrorApi as _;
    if !crate::data::util::importing_flag::is_initializer_execution_enabled() {
        return Err(IoError::user_error(LString::new(
            "`enableInitializersExecution` must be run before calling `importModules (loadExts := true)`",
        )));
    }
    let header = crate::env::environment::header(&env);
    let mods = header.modules().clone();
    // v4.37: each module's result marks it for its importers (`hasNonNativeImport`);
    // spec 044 FR18: modules found idle in this process are only recorded and push `true`.
    let in_server = in_server(&opts);
    let mut no_native = LArray::<lean_types::Boxed<bool>>::with_capacity(mods.len());
    for (i, m) in mods.iter().enumerate() {
        let init_runtime = in_server || m.ir_phases() != IRPhases::Runtime;
        let native = is_loaded(m.to_import().module());
        let non_native_imp = has_non_native_import(&env, &no_native, &Nat::from_u64(i as u64));
        let is_idle = !non_native_imp && {
            let idle = IDLE.read().unwrap_or_else(|e| e.into_inner());
            let generation = Idle::now();
            matches!(
                idle_key_in(&header, i, init_runtime, native),
                Some(key) if idle.modules.contains(generation, &key)
            )
        };
        let none = if is_idle {
            note_module_inits(m.to_import().module(), init_runtime);
            true
        } else {
            run_init_attr_for_mod(
                env.clone(),
                &opts,
                m.clone(),
                &Nat::from_u64(i as u64),
                &no_native,
            )?
        };
        // spec 015 FR77: stock Lean's program has native code for every module of Lean's own library. slean's has an
        // initializer only for one that has something to initialize, and a precompiled module that imports another one has
        // native code all the same.
        let none = none && !of_the_toolchain(m.to_import().module());
        no_native = no_native.push(lean_types::Boxed::new(none));
    }
    Ok(())
}

lean_obj::global! {
    /// `interpretedModInits : IO.Ref NameSet` (this module's own; its initFn is ported above).
    pub static INTERPRETED_MOD_INITS: Obj = "l_Lean_interpretedModInits";
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_types::names::printed as name;

    /// spec 015 FR1: stock Lean's `lean` links Init, Std and Lean natively, and nothing else
    /// (a module named like them included).
    #[test]
    fn stock_lean_links_init_std_and_lean() {
        let m = |s: &str| named_as(&name(s)) == Whose::Library;
        assert!(m("Init") && m("Init.Data.Array.Basic") && m("Std.Time") && m("Lean.Elab.Term"));
        assert!(!m("Lake.Build") && !m("Mathlib.Data.Nat") && !m("Initial.Thing") && !m("User"));
    }
}
