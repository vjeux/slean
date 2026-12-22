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

/// The module names of `SLEAN_INTERNAL_NATIVE_IMPORTS`' file, one per line (spec 015 FR21).
pub fn parse_native_imports(text: &str) -> std::collections::HashSet<String> {
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(String::from)
        .collect()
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

/// spec 015 FR21: whether `module` is one of the imports whose native code stock Lake loads into
/// this process (a precompiled library's shared library, among its `--setup` plugins) and that
/// slean's build runs natively without it: `SLEAN_INTERNAL_NATIVE_IMPORTS` names a file of such
/// modules, which slean's `lake` writes for each module it builds so: the bound session's own
/// variable (spec 044 FR8: Lake's in-process modules and its workers' sessions each have theirs),
/// else the process's.
pub(crate) fn is_native_import(module: &Name) -> bool {
    native_import_in(native_imports().as_deref(), module)
}

/// Whether `module` is among `natives` ([`native_imports`]).
fn native_import_in(natives: Option<&std::collections::HashSet<String>>, module: &Name) -> bool {
    natives.is_some_and(|s| !s.is_empty() && is_native_in(s, module))
}

/// Whether `module` is one of `natives` ([`natives_of`]), named as Lake writes a module.
pub fn is_native_in(natives: &std::collections::HashSet<String>, module: &Name) -> bool {
    natives.contains(&dotted(module))
}

/// The modules [`is_native_import`] answers for in this run, if it names any: those of the setup it
/// was given ([`set_native_imports`]), else of the file its variable names.
fn native_imports() -> Option<std::sync::Arc<std::collections::HashSet<String>>> {
    if let Some(given) = OF_SETUP.with(|n| n.lock().unwrap_or_else(|e| e.into_inner()).clone()) {
        return Some(given);
    }
    let file = match slean_rt::session::env_var(NATIVE_IMPORTS_VAR) {
        Some(v) => v.map(std::path::PathBuf::from),
        None => std::env::var_os(NATIVE_IMPORTS_VAR).map(Into::into),
    }?;
    Some(native_imports_of(file))
}

/// The native imports of the last setup Lake made for this run.
static OF_SETUP: lean_obj::session::SessionLocal<
    crate::sync::Mutex<Option<std::sync::Arc<std::collections::HashSet<String>>>>,
> = lean_obj::session::SessionLocal::new();

/// spec 015 FR78: the imports this run makes from now on have the native imports `modules`: those Lake's
/// `setup-file` names for the file a language server's worker elaborates.
pub fn set_native_imports(modules: impl IntoIterator<Item = String>) {
    let given = std::sync::Arc::new(modules.into_iter().collect());
    OF_SETUP.with(|n| *n.lock().unwrap_or_else(|e| e.into_inner()) = Some(given));
}

/// spec 015 FR78: the modules of an import that stock Lean loads native code of ([`natives_of`]).
pub struct Natives {
    /// The precompiled ones, as Lake names them ([`is_native_import`]).
    named: std::sync::Arc<std::collections::HashSet<String>>,
    /// By place, whether a module is one of them, or one that they import, directly or through others:
    /// theirs are linked to its library.
    linked: Vec<bool>,
}

impl Natives {
    /// Those of this run's import of `modules`, each with its name and data, in its order; `None` when there
    /// are none.
    pub(crate) fn of_run(
        modules: impl FnOnce() -> Vec<(Name, lean_types::lean::environment::ModuleData)>,
    ) -> Option<std::sync::Arc<Natives>> {
        use lean_types::lean::environment::ModuleDataApi as _;
        use lean_types::lean::setup::ImportApi as _;
        let named = native_imports().filter(|n| !n.is_empty())?;
        let modules = modules();
        let places = modules.iter().zip(0..).map(|((name, _), i)| (name, i));
        let places: rustc_hash::FxHashMap<&Name, usize> = places.collect();
        let is_named = |i: &usize| is_native_in(&named, &modules[*i].0);
        let mut work: Vec<usize> = (0..modules.len()).filter(is_named).collect();
        let mut linked = vec![false; modules.len()];
        while let Some(i) = work.pop() {
            if !std::mem::replace(&mut linked[i], true) {
                let imports = modules[i].1.imports().iter();
                work.extend(imports.filter_map(|m| places.get(m.module())));
            }
        }
        Some(std::sync::Arc::new(Natives { named, linked }))
    }

    /// Whether the import's module at `i` is one of them, or of Lean's own library and imported by one: the
    /// library runs one way wherever it is ([`library_modules`]).
    pub fn has(&self, i: usize) -> bool {
        self.linked.get(i).is_some_and(|&l| l)
    }
}

/// The [`Natives`] of each import this process made that had some, by the address of its list of
/// module data, which all its environments share.
static OF_IMPORTS: crate::sync::LazyLock<
    crate::sync::RwLock<std::collections::HashMap<usize, std::sync::Arc<Natives>>>,
> = crate::sync::LazyLock::new(Default::default);

/// spec 015 FR78: notes `natives` as those of the import whose modules' data is `data`. (Called for every
/// import, so that a list at an address a freed one had has its own.)
pub(crate) fn note_natives(data: &Obj, natives: Option<std::sync::Arc<Natives>>) {
    let mut of = OF_IMPORTS.write().unwrap_or_else(|e| e.into_inner());
    match natives {
        Some(natives) => of.insert(data.addr(), natives),
        None => of.remove(&data.addr()),
    };
}

/// spec 015 FR78: the modules of `env`'s imports whose native code stock Lean loaded for the run that
/// imported them, if any: not this run's, which may be a later one of the process, calling a
/// closure of the first.
pub fn natives_of(
    env: &lean_types::lean::environment::LeanEnvironment,
) -> Option<std::sync::Arc<Natives>> {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let header = crate::env::environment::header(env);
    let of = OF_IMPORTS.read().unwrap_or_else(|e| e.into_inner());
    of.get(&header.module_data().as_obj().addr()).cloned()
}

/// Whether the same ones of the import `env`'s modules were precompiled there as are for this run, which
/// reads more of such a module: only then may the run's walk of its imports' files start from `env`'s.
pub(crate) fn same_precompiled(env: &lean_types::lean::environment::LeanEnvironment) -> bool {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let (its, ours) = (natives_of(env), native_imports());
    if its.is_none() && ours.as_ref().is_none_or(|n| n.is_empty()) {
        return true;
    }
    let its = its.as_ref().map(|n| &*n.named);
    let header = crate::env::environment::header(env);
    let mut modules = header.module_names().iter();
    modules.all(|m| native_import_in(its, m) == native_import_in(ours.as_deref(), m))
}

/// spec 015 FR78, spec 044 FR21: whether each module of the import `env` has native code there if it has some
/// in this run's import, whose first modules those are and whose [`Natives`] are `ours`. Only then may the
/// run's start from `env`, whose extensions hold what the modules' functions answered, and closures
/// over them: they run where the modules do so the same way (spec 015 FR73).
pub(crate) fn same_natives(
    env: &lean_types::lean::environment::LeanEnvironment,
    ours: Option<&Natives>,
) -> bool {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let its = natives_of(env);
    if its.is_none() && ours.is_none() {
        return true;
    }
    let has = |of: Option<&Natives>, i| of.is_some_and(|n| n.has(i));
    let modules = crate::env::environment::header(env).module_names().len();
    let mut differ = (0..modules).filter(|&i| has(its.as_deref(), i) != has(ours, i));
    let Some(first) = differ.next() else {
        return true;
    };
    let (library, _) = library_modules(env);
    library[first] && differ.all(|i| library[i])
}

/// spec 015 FR74: which of the modules `env` imports are Lean's own library's, and the place of
/// `Init.Prelude` where the library was read from a pack. They are those named `Init`, `Std` or
/// `Lean`, or below them, and read from the pack that holds `Init.Prelude` with other modules, the
/// toolchain's. Where there is no such pack (the library as files, or being built, each module in one
/// of its own), those of no package: a package's `Std.Extra` is the package's.
pub fn library_modules(
    env: &lean_types::lean::environment::LeanEnvironment,
) -> (Vec<bool>, Option<usize>) {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let header = crate::env::environment::header(env);
    let data: Vec<&Obj> = header.module_data().iter().map(|m| m.as_obj()).collect();
    let packs = crate::env::pack_read::pack_numbers(&data);
    let names = crate::env::environment::all_imported_module_names(env);
    let named_so: Vec<bool> = names.iter().map(is_named_as_the_library).collect();
    let mut named = names.iter().zip(&named_so);
    let prelude = named.position(|(n, so)| *so && dotted(n) == "Init.Prelude");
    let toolchain = prelude
        .and_then(|i| *packs.get(i)?)
        .filter(|pack| packs.iter().filter(|p| **p == Some(*pack)).count() > 1);
    let of_no_package = |i: usize| {
        let package =
            crate::compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_by_idx_q;
        package(env, &Nat::from_u64(i as u64)).get().is_none()
    };
    let library = named_so.into_iter().enumerate().map(|(i, named_so)| {
        named_so
            && match toolchain {
                Some(pack) => packs.get(i) == Some(&Some(pack)),
                None => of_no_package(i),
            }
    });
    (library.collect(), toolchain.and(prelude))
}

/// Whether `module` is `Init`, `Std` or `Lean`, or below one of them.
fn is_named_as_the_library(module: &Name) -> bool {
    let mut n = module.clone();
    loop {
        let pre = match n.view() {
            NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
                return matches!(str.as_str(), "Init" | "Std" | "Lean");
            }
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.clone(),
            NameView::Anonymous => return false,
        };
        n = pre;
    }
}

/// The run's native imports in order, part of what an import is asked for ([`same_precompiled`]).
pub(crate) fn sorted_native_imports() -> Vec<String> {
    let natives = native_imports();
    let mut natives: Vec<String> = natives.iter().flat_map(|n| n.iter().cloned()).collect();
    natives.sort_unstable();
    natives
}

/// The variable naming a run's native imports ([`is_native_import`]).
const NATIVE_IMPORTS_VAR: &str = "SLEAN_INTERNAL_NATIVE_IMPORTS";

/// The modules each file [`is_native_import`] read names, read once a process: Lake names a file
/// after its contents and never writes other contents to it (`write_native_imports`).
static NATIVE_IMPORTS: crate::sync::LazyLock<
    crate::sync::Mutex<
        std::collections::HashMap<
            std::path::PathBuf,
            std::sync::Arc<std::collections::HashSet<String>>,
        >,
    >,
> = crate::sync::LazyLock::new(Default::default);

fn native_imports_of(
    file: std::path::PathBuf,
) -> std::sync::Arc<std::collections::HashSet<String>> {
    let mut m = NATIVE_IMPORTS.lock().unwrap_or_else(|e| e.into_inner());
    m.entry(file)
        .or_insert_with_key(|f| {
            std::sync::Arc::new(
                std::fs::read_to_string(f)
                    .map(|t| parse_native_imports(&t))
                    .unwrap_or_default(),
            )
        })
        .clone()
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
    /// `Lean.runInit` (`@[extern "lean_run_init"]`, the runtime's): runs `initDecl` and records its
    /// result as `decl`'s value.
    fn lean_run_init(env: &LeanEnvironment, opts: &lean_types::lean::data::options::Options, decl: &Name, init_decl: &Name) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_run_init";
    /// `Lean.runModInitCore` (`@[extern "lean_run_mod_init_core"]`, the runtime's): runs the module
    /// initializer named `sym` if the binary has it.
    fn lean_run_mod_init_core(sym: &lean_obj::LString) -> core::result::Result<bool, lean_types::init::system::io_error::Error> = "lean_run_mod_init_core";
    /// spec 015 FR82: what the native code of the precompiled module `module`, which the import read from the
    /// file `read`, initializes, in its order: each declaration and its initializer (slean's).
    fn slean_module_initializers(read: &LString, dirs: &LArray<LString>, module: &Name, package: &LOption<LString>) -> core::result::Result<LArray<lean_types::Prod<Name, Name>>, lean_types::init::system::io_error::Error> = "slean_module_initializers";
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

crate::static_name! {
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
    lean_src = "Lean/Compiler/InitAttr.lean:88",
    doc,
    range = "88:0-101:91",
    selection = "101:19-101:34"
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
    lean_src = "Lean/Compiler/InitAttr.lean:103",
    doc,
    range = "103:0-110:100",
    selection = "110:19-110:34"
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

/// `runInitAttrForMod env opts mod modIdx` (private, unsafe): the module's native initializer
/// when the interpreter's process has one (`runModInit`), else, once per module
/// (`interpretedModInits`), each of its `[init]` declarations, interpreted (`evalConst` of an
/// `IO Unit` declaration, or `runInit` of its initializer).
#[lean_obj::lean_export("_private.Lean.Compiler.InitAttr.0.Lean.runInitAttrForMod", io, boxed)]
pub fn run_init_attr_for_mod(
    env: LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    m: lean_types::lean::environment::EffectiveImport,
    mod_idx: &Nat,
) -> Result<(), IoError> {
    // spec 011 FR30: the extensions its initializers register are the module's
    let module = m.to_import().module().clone();
    // spec 044 FR18: a module whose initializers this process found to do nothing is only recorded
    let init_runtime = runs_runtime_inits(opts, &m);
    let idle = idle_key(&env, mod_idx, init_runtime, is_native_import(&module));
    if let Some(key) = idle
        && IDLE.read().unwrap_or_else(|e| e.into_inner()).is_idle(key)
    {
        note_module_inits(&module, init_runtime);
        return Ok(());
    }
    // spec 011 FR32: a module whose initializers write a reference cell they did not create, outside
    // the registries slean scopes, left process-wide state behind (the covering rule's record)
    exempt_scoped_registries();
    let (r, wrote) = lean_obj::init_watch::watching_writes(|| {
        crate::env::environment::running_inits_of(&module, || {
            run_init_attr_for_mod_inits(env, opts, m, mod_idx)
        })
    });
    if wrote {
        note_initialized(dotted(&module));
    }
    if let (Ok(Ran::Nothing), Some(key)) = (&r, idle) {
        IDLE.write().unwrap_or_else(|e| e.into_inner()).note(key);
    }
    r.map(|_| ())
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
    crate::data::data::options::get_bool_q(
        opts,
        &crate::core::rt::names::name(&["Elab", "inServer"]),
    )
    .unwrap_or(false)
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
    ) -> std::sync::MutexGuard<'_, std::collections::BTreeSet<String>> {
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

/// spec 015 FR82: what the native code of the precompiled module `module`, `env`'s import of index `idx`,
/// initializes, in its order.
fn native_initializers(
    env: &LeanEnvironment,
    idx: &Nat,
    module: &Name,
    package: &LOption<LString>,
) -> Result<Vec<lean_types::Prod<Name, Name>>, IoError> {
    let absolute = |p: &str| {
        let p = crate::env::fs_view::resolve_path(std::path::Path::new(p));
        LString::new(&p.to_string_lossy())
    };
    let read = absolute(&crate::elab::import::file_of_module(env, idx, module));
    let dirs = crate::data::util::path::search_path_dirs();
    let dirs = LArray::from_vec(dirs.iter().map(|d| absolute(d)).collect());
    let inits = slean_module_initializers(&read, &dirs, module, package)?;
    Ok(inits.iter().cloned().collect())
}

/// [`run_init_attr_for_mod`]'s initializers.
fn run_init_attr_for_mod_inits(
    env: LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    m: lean_types::lean::environment::EffectiveImport,
    mod_idx: &Nat,
) -> Result<Ran, IoError> {
    use lean_types::Prod;
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    let module = m.to_import().module().clone();
    // spec 015 FR47: a precompiled module's native code is loaded as a plugin, whose initializer
    // runs its runtime phase's initializers, `[builtin_init]` ones included (EmitC's runtime
    // initializer with `builtin`), whatever the import's phases: so do its initializers here (an
    // importer under the module system imports it for its runtime only, and loogle's
    // `@[builtin_term_parser]`s were never registered for its own `⊢` quotations).
    let native = is_native_import(&module);
    let init_runtime = runs_runtime_inits(opts, &m) || native;
    let pkg = crate::compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_by_idx_q(
        &env, mod_idx,
    );
    if crate::env::environment::header(&env).is_module() {
        let runtime = init_runtime && run_mod_init(module.clone(), &pkg, IRPhases::Runtime)?;
        let comptime = run_mod_init(module.clone(), &pkg, IRPhases::Comptime)?;
        if runtime || comptime {
            return Ok(Ran::Something);
        }
    } else if run_mod_init(module.clone(), &pkg, IRPhases::All)? {
        return Ok(Ran::Something);
    }
    if !note_module_inits(&module, init_runtime) {
        // (its initializers ran before: whether it has any was found then)
        return Ok(Ran::Something);
    }
    fn lock(
        m: &crate::sync::Mutex<std::collections::BTreeSet<String>>,
    ) -> std::sync::MutexGuard<'_, std::collections::BTreeSet<String>> {
        m.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }
    let inits_run = INITS_RUN.get();
    // `attr.ext.getModuleEntries env modIdx`, then its `.ir` entries not among them.
    let module_entries = |attr: &ParametricAttribute<Name>| -> Vec<Prod<Name, Name>> {
        let ext = PersistentEnvExtension::<Prod<Name, Name>, Prod<Name, Name>, Obj>::cast_ref(
            attr.ext().as_obj(),
        );
        let inst = Inhabited::mk(
            Prod::<Obj, Obj>::new(lean_types::List::<Obj>::nil().into_obj(), Obj::boxed(1))
                .into_obj(),
        );
        let entries: LArray<Prod<Name, Name>> = LArray::from_obj(
            crate::env::environment::get_module_entries(
                inst.clone(),
                crate::compiler_ir::recast_ref(ext),
                &env,
                mod_idx,
                lean_types::lean::environment::OLeanLevel::Exported,
            )
            .into_obj(),
        );
        let ir: LArray<Prod<Name, Name>> = LArray::from_obj(
            crate::env::environment::get_module_ir_entries(
                inst,
                crate::compiler_ir::recast_ref(ext),
                &env,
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
    };
    // spec 015 FR21, FR82: a module whose native code stock Lean would have loaded here, run without it, runs
    // its `[builtin_init]` initializers too, both kinds in turn, in the order they were compiled, as its
    // native initializer does: its files say that, not what the import has of them (of a module it reads for
    // its IR alone, no `[builtin_init]` ones).
    let all = match native {
        true => native_initializers(&env, mod_idx, &module, &pkg)?,
        false => {
            module_entries(crate::lean_globals::lean::compiler::init_attr::REGULAR_INIT_ATTR.get())
        }
    };
    for e in &all {
        let (decl, init_decl) = (e.fst(), e.snd());
        if !init_runtime
            && crate::compiler_ir::compiler::meta_attr::get_ir_phases(env.clone(), decl.clone())
                == IRPhases::Runtime
        {
            continue;
        }
        if lock(&inits_run).insert(dotted(decl)) {
            run_init_entry(&env, opts, decl, init_decl)?;
        }
    }
    Ok(if all.is_empty() {
        Ran::Nothing
    } else {
        Ran::Something
    })
}

/// spec 011 FR32: the modules whose initializers left process-wide state in this process, by their
/// names (`A.B`): those whose initializers (interpreted or native, [`run_init_attr_for_mod`]) wrote
/// a reference cell they did not create, outside the registries slean scopes per import closure
/// ([`exempt_scoped_registries`]), and outside the toolchain's own libraries
/// ([`TOOLCHAIN_LIBRARIES`]). What they did stays: a package's `IO.Ref`s (Aesop's declared rule
/// sets, written by Mathlib's `declare_aesop_rule_sets`), which no environment scopes.
/// Per session (spec 044 FR5): a session's import runs its modules' initializers itself.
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
        lean_types::compat::env_header_module_names(&header)
            .iter()
            .map(dotted)
            .collect();
    foreign_inits(&|m| modules.contains(m))
}

/// The modules of `interpretedModInits` that only imports for their runtime took in this process
/// ([`run_init_attr_for_mod`]), by their names: their runtime declarations' initializers wait for an
/// import at compile time.
static RUNTIME_ONLY: lean_obj::session::SessionLocal<
    crate::sync::Mutex<std::collections::BTreeSet<String>>,
> = lean_obj::session::SessionLocal::new();

/// The `[init]` declarations [`run_init_attr_for_mod`] ran in this process, by their names: an
/// import that took a module for its runtime only ran some of them, and a later import of the module
/// runs the others.
static INITS_RUN: lean_obj::session::SessionLocal<
    crate::sync::Mutex<std::collections::BTreeSet<String>>,
> = lean_obj::session::SessionLocal::new();

/// One `[init]` declaration's run, as [`run_init_attr_for_mod`] runs each of its module's: an `IO Unit`
/// declaration (`init_decl` anonymous) evaluated and run, else `runInit` of its initializer, which
/// stores the value (the interpreter's `[init]` values, or the declaration's native slot).
fn run_init_entry(
    env: &LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    decl: &Name,
    init_decl: &Name,
) -> Result<(), IoError> {
    use lean_types::init::prelude::ExceptView;
    use lean_types::init::system::io_error::ErrorApi as _;
    if matches!(init_decl.view(), NameView::Anonymous) {
        let f = match crate::env::environment::eval_const(env, opts, decl, false).view() {
            ExceptView::Ok { a0 } => lean_obj::closure::Closure::from_obj(a0.clone()),
            ExceptView::Error { a0 } => return Err(IoError::user_error(a0.clone())),
        };
        f.call(&mut lean_obj::monad::Io::new(), Vec::new())
            .map_err(IoError::from_obj)?;
    } else {
        lean_run_init(env, opts, decl, init_decl)?;
    }
    Ok(())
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
            run_init_attr_for_mod(env.clone(), opts, m.clone(), idx)?;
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
    if !slean_base::natives::foreign_code()
        || !header.is_module()
        || !crate::data::util::importing_flag::is_initializer_execution_enabled()
    {
        return Ok(());
    }
    for (i, m) in header.modules().iter().enumerate() {
        if !runs_runtime_inits(opts, m) {
            let i = Nat::from_u64(i as u64);
            let package =
                crate::compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_by_idx_q(
                    env, &i,
                );
            run_mod_init(m.to_import().module().clone(), &package, IRPhases::Runtime)?;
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
    // spec 044 FR18: the modules whose initializers this process found to do nothing are only
    // recorded, in one pass under one look at what was found (most of a Mathlib import's)
    let in_server = in_server(&opts);
    let natives = native_imports();
    let mut work = Vec::new();
    {
        let idle = IDLE.read().unwrap_or_else(|e| e.into_inner());
        let generation = Idle::now();
        for (i, m) in mods.iter().enumerate() {
            let init_runtime = in_server || m.ir_phases() != IRPhases::Runtime;
            let native = native_import_in(natives.as_deref(), m.to_import().module());
            match idle_key_in(&header, i, init_runtime, native) {
                Some(key) if idle.modules.contains(generation, &key) => {
                    note_module_inits(m.to_import().module(), init_runtime);
                }
                _ => work.push(i),
            }
        }
    }
    for i in work {
        if let Some(m) = mods.get(i) {
            run_init_attr_for_mod(env.clone(), &opts, m.clone(), &Nat::from_u64(i as u64))?;
        }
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

    fn name(dotted: &str) -> Name {
        let parts = dotted.split('.');
        parts.fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
    }

    /// spec 015 FR1: stock Lean's `lean` links Init, Std and Lean natively, and nothing else
    /// (a module named like them included).
    #[test]
    fn stock_lean_links_init_std_and_lean() {
        let m = |s: &str| is_named_as_the_library(&name(s));
        assert!(m("Init") && m("Init.Data.Array.Basic") && m("Std.Time") && m("Lean.Elab.Term"));
        assert!(!m("Lake.Build") && !m("Mathlib.Data.Nat") && !m("Initial.Thing") && !m("User"));
    }
}
