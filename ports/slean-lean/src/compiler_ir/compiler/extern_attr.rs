//! Port of `Lean.Compiler.ExternAttr` (`src/Lean/Compiler/ExternAttr.lean`): `@[extern]` data, its
//! syntax and its queries. The attribute's registration stays Lean's.

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax};
use lean_types::lean::attributes::ParametricAttribute;
use lean_types::lean::compiler::extern_attr::{
    ExternAttrData, ExternAttrDataApi, ExternEntry, ExternEntryApi, ExternEntryView,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

names! {
    ALL = "all";
}

/// `` `all ``.
pub(crate) fn all_name() -> Name {
    ALL.get().clone()
}

/// `{ entries := [ ExternEntry.adhoc `all ] }`, a closed term (spec 002 FR16).
static ADHOC_ALL: lean_obj::LeanLazy<ExternAttrData> = lean_obj::LeanLazy::new(|| {
    ExternAttrData::mk(List::cons(ExternEntry::adhoc(all_name()), List::nil()))
});

/// `Lean.syntaxToExternAttrData` (private): `@[extern]`'s parameter from its syntax
/// (`extern (num)? (ident? "inline "? str)*`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ExternAttr.0.Lean.syntaxToExternAttrData",
    boxed
)]
pub fn syntax_to_extern_attr_data(
    m: &mut CoreM<'_>,
    stx: &Syntax,
) -> Result<ExternAttrData, Exception> {
    use slean_init::core_data::init::prelude::syntax_get_arg as get_arg;
    let entries_stx =
        slean_init::core_data::init::prelude::syntax_get_args(&get_arg(stx, &Nat::small(1)));
    if entries_stx.is_empty() {
        return Ok(ADHOC_ALL.get().clone());
    }
    let mut entries: Vec<ExternEntry> = Vec::with_capacity(entries_stx.len());
    for entry_stx in entries_stx.iter() {
        let s0 = slean_init::core_data::init::prelude::syntax_get_arg(entry_stx, &Nat::small(0));
        let backend = if slean_init::core_data::init::meta::defs::syntax_is_none(&s0) {
            all_name()
        } else {
            slean_init::core_data::init::prelude::syntax_get_id(
                &slean_init::core_data::init::prelude::syntax_get_arg(&s0, &Nat::small(0)),
            )
        };
        let s2 = slean_init::core_data::init::prelude::syntax_get_arg(entry_stx, &Nat::small(2));
        let str = match slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(&s2).get() {
            None => {
                return crate::compiler_ir::throw_error_at(
                    m,
                    &s2,
                    crate::core::rt::message::of_str("string literal expected"),
                );
            }
            Some(str) => str.clone(),
        };
        if slean_init::core_data::init::meta::defs::syntax_is_none(
            &slean_init::core_data::init::prelude::syntax_get_arg(entry_stx, &Nat::small(1)),
        ) {
            entries.push(ExternEntry::standard(backend, str));
        } else {
            entries.push(ExternEntry::inline(backend, str));
        }
    }
    Ok(ExternAttrData::mk(List::from_vec(entries)))
}

/// `Lean.getExternAttrData?`: `externAttr.getParam? env n`.
#[lean_obj::lean_export("Lean.getExternAttrData?")]
pub fn get_extern_attr_data_q(env: LeanEnvironment, n: Name) -> LOption<ExternAttrData> {
    let attr = ParametricAttribute::<Obj>::cast_ref(
        crate::lean_globals::lean::compiler::extern_attr::EXTERN_ATTR
            .get()
            .as_obj(),
    );
    let r =
        crate::env::attributes::get_param_q(crate::compiler_ir::unused_inhabited(), attr, env, n);
    LOption::from_obj(r.into_obj())
}

/// Whether `n` of the imported module `m` is an `@[extern]`, as far as that says it to `env`'s file.
pub fn is_extern_in(env: &LeanEnvironment, m: &lean_types::Nat, n: &Name) -> bool {
    let attr = crate::lean_globals::lean::compiler::extern_attr::EXTERN_ATTR.get();
    let attr = ParametricAttribute::<Obj>::cast_ref(attr.as_obj());
    let all = slean_record::unrecorded(|| crate::env::attributes::params_in(attr, env, m));
    all.iter().any(|(f, _)| f == n)
}

/// `Lean.parseOptNum` (private): the decimal number at the start of `pattern` and the byte
/// position after it (saturating where Lean's `Nat` grows: an index that large selects no
/// argument either way).
fn parse_opt_num(pattern: &str) -> (usize, usize) {
    let mut r: usize = 0;
    let mut it = 0;
    for c in pattern.chars() {
        if c.is_ascii_digit() {
            r = r
                .saturating_mul(10)
                .saturating_add(c as usize - '0' as usize);
            it += c.len_utf8();
        } else {
            break;
        }
    }
    (it, r)
}

/// `Lean.expandExternPatternAux` on Rust strings: `#n` is replaced by the `n`th argument.
fn expand_extern_pattern_aux(args: &[&str], pattern: &str, mut it: usize, r: &mut String) {
    while it < pattern.len() {
        let c = pattern[it..].chars().next().unwrap_or('\0');
        if c != '#' {
            r.push(c);
            it += c.len_utf8();
        } else {
            let it1 = it + c.len_utf8();
            let (n, j) = parse_opt_num(&pattern[it1..]);
            let j = j.saturating_sub(1);
            r.push_str(args.get(j).copied().unwrap_or(""));
            it = it1 + n;
        }
    }
}

/// `Lean.expandExternPatternAux`.
#[lean_obj::lean_export("Lean.expandExternPatternAux", boxed)]
pub fn expand_extern_pattern_aux_entry(
    args: &List<LString>,
    pattern: LString,
    it: lean_types::init::data::string::defs::StringPos,
    r: LString,
) -> LString {
    let args: Vec<&str> = args.iter().map(|a| a.as_str()).collect();
    let mut out = String::from(r.as_str());
    // `String.Pos` is represented by its byte index.
    let it = Nat::cast_ref(it.as_obj())
        .to_u64()
        .map_or(usize::MAX, |i| i as usize);
    if it <= pattern.as_str().len() {
        expand_extern_pattern_aux(&args, pattern.as_str(), it, &mut out);
    }
    LString::new(&out)
}

/// `Lean.expandExternPattern` on Rust strings.
pub fn expand_extern_pattern_str(pattern: &str, args: &[&str]) -> String {
    let mut r = String::new();
    expand_extern_pattern_aux(args, pattern, 0, &mut r);
    r
}

/// `Lean.expandExternPattern`: `pattern` with each `#n` replaced by the `n`th of `args`.
#[lean_obj::lean_export("Lean.expandExternPattern", boxed)]
pub fn expand_extern_pattern(pattern: LString, args: &List<LString>) -> LString {
    let args: Vec<&str> = args.iter().map(|a| a.as_str()).collect();
    LString::new(&expand_extern_pattern_str(pattern.as_str(), &args))
}

/// `Lean.mkSimpleFnCall` on Rust strings: `fn(arg1, arg2, ...)`.
pub fn mk_simple_fn_call_str(fn_: &str, args: &[&str]) -> String {
    let mut s = String::from(fn_);
    s.push('(');
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(a);
    }
    s.push(')');
    s
}

/// `Lean.mkSimpleFnCall`.
#[lean_obj::lean_export("Lean.mkSimpleFnCall")]
pub fn mk_simple_fn_call(fn_: LString, args: List<LString>) -> LString {
    let args: Vec<&str> = args.iter().map(|a| a.as_str()).collect();
    LString::new(&mk_simple_fn_call_str(fn_.as_str(), &args))
}

/// `Lean.ExternEntry.backend` (borrowed: `opaque`'s backend is the closed term `` `all ``).
pub fn extern_entry_backend_ref(e: &ExternEntry) -> &Name {
    match e.view() {
        ExternEntryView::Adhoc { backend } => backend,
        ExternEntryView::Inline { backend, .. } => backend,
        ExternEntryView::Standard { backend, .. } => backend,
        ExternEntryView::Opaque => ALL.get(),
        ExternEntryView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.ExternEntry.backend`.
#[lean_obj::lean_export("Lean.ExternEntry.backend", boxed)]
pub fn extern_entry_backend(e: &ExternEntry) -> Name {
    extern_entry_backend_ref(e).clone()
}

/// `n == `all`.
fn is_all(n: &Name) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            matches!(pre.view(), NameView::Anonymous) && str.as_str() == "all"
        }
        _ => false,
    }
}

/// `Lean.getExternEntryForAux` on a borrowed list.
pub fn get_extern_entry_for_aux_ref<'a>(
    backend: &Name,
    entries: &'a List<ExternEntry>,
) -> Option<&'a ExternEntry> {
    entries.iter().find(|e| {
        let b = extern_entry_backend_ref(e);
        is_all(b) || b == backend
    })
}

/// `Lean.getExternEntryForAux`: the first entry for `backend` or for all backends.
#[lean_obj::lean_export("Lean.getExternEntryForAux", boxed)]
pub fn get_extern_entry_for_aux(
    backend: &Name,
    entries: &List<ExternEntry>,
) -> LOption<ExternEntry> {
    LOption::from_option(get_extern_entry_for_aux_ref(backend, entries).cloned())
}

/// `Lean.getExternEntryFor`.
#[lean_obj::lean_export("Lean.getExternEntryFor", boxed)]
pub fn get_extern_entry_for(d: &ExternAttrData, backend: &Name) -> LOption<ExternEntry> {
    get_extern_entry_for_aux(backend, d.entries())
}

/// `Lean.isExtern`.
#[lean_obj::lean_export("Lean.isExtern", boxed)]
pub fn is_extern(env: LeanEnvironment, fn_: Name) -> bool {
    get_extern_attr_data_q(env, fn_).get().is_some()
}

/// `Lean.isExternC`: `@[extern "c_fn"]` for all backends, a C function (no mangling).
#[lean_obj::lean_export("Lean.isExternC", boxed)]
pub fn is_extern_c(env: LeanEnvironment, fn_: Name) -> bool {
    match get_extern_attr_data_q(env, fn_).get() {
        Some(d) => {
            let es = d.entries();
            es.len() == 1
                && es.iter().all(
                    |e| matches!(e.view(), ExternEntryView::Standard { backend, .. } if is_all(backend)),
                )
        }
        None => false,
    }
}

/// `Lean.getExternNameFor`: the C name of `fn` for `backend`, if it is a `standard` entry.
#[lean_obj::lean_export("Lean.getExternNameFor", boxed)]
pub fn get_extern_name_for(env: LeanEnvironment, backend: &Name, fn_: Name) -> LOption<LString> {
    let data = get_extern_attr_data_q(env, fn_);
    let Some(d) = data.get() else {
        return LOption::none();
    };
    match get_extern_entry_for_aux_ref(backend, d.entries()).map(|e| e.view()) {
        Some(ExternEntryView::Standard { r#fn, .. }) => LOption::some(r#fn.clone()),
        _ => LOption::none(),
    }
}

/// `` mkStr1 "all" `` as a fresh name (not the shared closed term).
#[allow(dead_code)]
fn fresh_all() -> Name {
    Name::str(Name::anonymous(), LString::new("all"))
}

/// `builtin_initialize externAttr : ParametricAttribute ExternAttrData ←
/// registerParametricAttribute { name := `extern, descr := "builtin and foreign functions",
/// getParam, afterSet }`: its `initFn`, the callbacks the paps the compiled closed terms build
/// (spec 002 FR26), `filterExport` the default (`env.contains n`, `skipRealize := false`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ExternAttr.0.Lean.initFn._@.Lean.Compiler.ExternAttr.2498400062._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImplCore, AttributeImplCoreApi as _,
        ParametricAttributeImpl, ParametricAttributeImplApi as _,
    };
    let name = |p: &[&str]| lean_obj::Shared::new(crate::core::rt::names::name(p)).into_inner();
    let core = AttributeImplCore::mk(
        name(&["Lean", "externAttr"]),
        name(&["extern"]),
        lean_obj::Shared::new(LString::new("builtin and foreign functions")).into_inner(),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let r#impl = ParametricAttributeImpl::<Obj>::mk(
        core,
        init_fn_get_param().into_obj(),
        init_fn_after_set().into_obj(),
        false,
        init_fn_filter_export(0).into_obj(),
    );
    crate::env::attributes::register_parametric_attribute(crate::compiler_ir::shared(r#impl))
        .map(Value::into_obj)
}

/// `externAttr`'s `getParam := fun _ stx => syntaxToExternAttrData stx` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ExternAttr.0.Lean.initFn._lam_0._@.Lean.Compiler.ExternAttr.2498400062._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_0(m: &mut CoreM<'_>, _decl: &Obj, stx: &Obj) -> Result<Obj, Exception> {
    syntax_to_extern_attr_data(m, Syntax::cast_ref(stx)).map(Value::into_obj)
}

/// `externAttr`'s `afterSet` (`initFn._lam_1`): a projection or constructor marked `extern` is
/// compiled right away (`compileDecls #[declName]`), unless it is a theorem.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ExternAttr.0.Lean.initFn._lam_1._@.Lean.Compiler.ExternAttr.2498400062._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_1(m: &mut CoreM<'_>, decl_name: Obj, _data: &Obj) -> Result<Obj, Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    let decl_name = Name::from_obj(decl_name);
    let env = m.env();
    if crate::core::proj_fns::is_projection_fn(env.clone(), decl_name.clone())
        || crate::env::environment::is_constructor(env.clone(), decl_name.clone())
    {
        use lean_types::lean::declaration::ConstantInfoView;
        let c = crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
        if let Some(c) = c.get()
            && let ConstantInfoView::ThmInfo { .. } = c.view()
        {
            return Ok(Obj::boxed(0));
        }
        return crate::env::core_m_ops::compile_decls(m, LArray::from_vec(vec![decl_name]), true);
    }
    Ok(Obj::boxed(0))
}

/// `externAttr`'s `filterExport := fun env n _ => env.contains (skipRealize := false) n`
/// (`initFn._lam_2`), its `skipRealize` argument passed in.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ExternAttr.0.Lean.initFn._lam_2._@.Lean.Compiler.ExternAttr.2498400062._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_2(skip_realize: u8, env: Obj, n: Obj, _param: &Obj) -> u8 {
    crate::env::environment::contains(
        LeanEnvironment::from_obj(env),
        Name::from_obj(n),
        skip_realize != 0,
    ) as u8
}

lean_obj::import! {
    pap fn init_fn_get_param() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExternAttr_2498400062____hygCtx___hyg_2____boxed" / 5;
    pap fn init_fn_after_set() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExternAttr_2498400062____hygCtx___hyg_2____boxed" / 5;
    pap fn init_fn_filter_export(skip_realize: u8) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExternAttr_2498400062____hygCtx___hyg_2____boxed" / 4;
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "extern_attr/derived.rs"]
pub mod derived;
