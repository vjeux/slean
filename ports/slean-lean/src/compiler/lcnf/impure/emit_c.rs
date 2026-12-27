//! Port of `Lean.Compiler.LCNF.EmitC` (`src/Lean/Compiler/LCNF/EmitC.lean`): the C code of a
//! module's impure declarations. `EmitM`'s context and state (the output buffer, the mangling
//! caches) are Rust data (spec 023 FR71); the output is byte-identical (spec 023 FR69).

use crate::compiler::lcnf::impure::emit_util::{alt_code, collect_used_decls_rs, uses_module_from};
use crate::compiler::lcnf::impure::lcnf_m::{
    CompilerTrace, expr_is_erased, expr_is_obj, expr_is_scalar, expr_is_void, find_fun_decl,
    get_binder_name, get_type,
};
use crate::compiler::lcnf::impure::simple_ground_expr::{
    get_simple_ground_expr_ref, is_simple_ground_decl_ref, uint64_to_byte_array_le_rs,
};
use crate::compiler::to_ir_type::{ImpureType, impure_type};
use crate::compiler_ir::compiler::closed_term_cache::is_closed_term_name;
use crate::compiler_ir::compiler::export_attr::get_export_name_for_q;
use crate::compiler_ir::compiler::extern_attr::{
    expand_extern_pattern, get_extern_attr_data_q, get_extern_entry_for, get_extern_name_for,
    is_extern_c,
};
use crate::compiler_ir::compiler::init_attr::{
    get_builtin_init_fn_name_for_q, get_init_fn_name_for_q, has_init_attr,
    is_io_unit_builtin_init_fn, is_io_unit_init_fn,
};
use crate::compiler_ir::compiler::meta_attr::is_marked_meta;
use crate::compiler_ir::compiler::mod_pkg_ext::{
    environment_get_module_package_by_idx_q, environment_get_module_package_q, symbol_stem,
};
use crate::compiler_ir::compiler::name_mangling::{
    mk_module_initialization_function_name, mk_module_initialization_prefix, name_mangle_str,
};
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, LString, Nat, Obj};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::extern_attr::ExternEntryView;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, ArgView, Cases, Code, CodeView, CtorInfo, Decl, DeclValueView, LetDecl,
    LetValueView, LitValue, LitValueView, Param, Purity, Signature,
};
use lean_types::lean::compiler::lcnf::simple_ground_expr::{
    SimpleGroundArgView, SimpleGroundExprView,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::setup::IRPhases;
use lean_types::monad::{CompilerM, CoreM};
use lean_types::prelude::*;
use slean_base::hash::table::{FxHashMap as HashMap, FxHashSet as HashSet};

type Res<T> = Result<T, Exception>;

/// `Lean.Compiler.LCNF.leanMainFn`.
const LEAN_MAIN_FN: &str = "_lean_main";

names! {
    C_BACKEND = "c";
    MAIN = "main";
    pub(crate) LEAN = "Lean";
}

/// `unreachable!` in `ImpureType`'s op names (`""`, `String`'s default).
fn unreachable_str(decl: &str, line: u32) -> &'static str {
    crate::compiler_ir::panic_at(
        Obj::boxed(0),
        &format!(
            "_private.Lean.Compiler.LCNF.EmitC.0.Lean.Compiler.LCNF.ImpureType.Lean.Expr.{decl}"
        ),
        "Lean.Compiler.LCNF.EmitC",
        line,
        9,
        "unreachable code has been reached",
    );
    ""
}

/// `Lean.Expr.toCType`.
fn to_c_type(t: &Expr) -> &'static str {
    match impure_type(t) {
        Some(ImpureType::Float) => "double",
        Some(ImpureType::Float32) => "float",
        Some(ImpureType::Uint8) => "uint8_t",
        Some(ImpureType::Uint16) => "uint16_t",
        Some(ImpureType::Uint32) => "uint32_t",
        Some(ImpureType::Uint64) => "uint64_t",
        Some(ImpureType::Usize) => "size_t",
        Some(
            ImpureType::Object
            | ImpureType::Tagged
            | ImpureType::Tobject
            | ImpureType::Erased
            | ImpureType::Void,
        ) => "lean_object*",
        None => unreachable_str("toCType", 44),
    }
}

/// `Lean.Expr.unboxOpName`.
fn unbox_op_name(t: &Expr) -> &'static str {
    match impure_type(t) {
        Some(ImpureType::Usize) => "lean_unbox_usize",
        Some(ImpureType::Uint32) => "lean_unbox_uint32",
        Some(ImpureType::Uint64) => "lean_unbox_uint64",
        Some(ImpureType::Float) => "lean_unbox_float",
        Some(ImpureType::Float32) => "lean_unbox_float32",
        _ => "lean_unbox",
    }
}

/// `Lean.Expr.boxOpName`.
fn box_op_name(t: &Expr) -> &'static str {
    match impure_type(t) {
        Some(ImpureType::Usize) => "lean_box_usize",
        Some(ImpureType::Uint32) => "lean_box_uint32",
        Some(ImpureType::Uint64) => "lean_box_uint64",
        Some(ImpureType::Float) => "lean_box_float",
        Some(ImpureType::Float32) => "lean_box_float32",
        _ => "lean_box",
    }
}

/// `Lean.Expr.sprojOpName`.
fn sproj_op_name(t: &Expr) -> &'static str {
    match impure_type(t) {
        Some(ImpureType::Float) => "lean_ctor_get_float",
        Some(ImpureType::Float32) => "lean_ctor_get_float32",
        Some(ImpureType::Uint8) => "lean_ctor_get_uint8",
        Some(ImpureType::Uint16) => "lean_ctor_get_uint16",
        Some(ImpureType::Uint32) => "lean_ctor_get_uint32",
        Some(ImpureType::Uint64) => "lean_ctor_get_uint64",
        _ => unreachable_str("sprojOpName", 72),
    }
}

/// `Lean.Expr.ssetOpName`.
fn sset_op_name(t: &Expr) -> &'static str {
    match impure_type(t) {
        Some(ImpureType::Float) => "lean_ctor_set_float",
        Some(ImpureType::Float32) => "lean_ctor_set_float32",
        Some(ImpureType::Uint8) => "lean_ctor_set_uint8",
        Some(ImpureType::Uint16) => "lean_ctor_set_uint16",
        Some(ImpureType::Uint32) => "lean_ctor_set_uint32",
        Some(ImpureType::Uint64) => "lean_ctor_set_uint64",
        _ => unreachable_str("ssetOpName", 82),
    }
}

/// `Lean.Expr.closedTermReadOpName`.
fn closed_term_read_op_name(t: &Expr) -> &'static str {
    match impure_type(t) {
        Some(ImpureType::Float) => "lean_float_once",
        Some(ImpureType::Float32) => "lean_float32_once",
        Some(ImpureType::Uint8) => "lean_uint8_once",
        Some(ImpureType::Uint16) => "lean_uint16_once",
        Some(ImpureType::Uint32) => "lean_uint32_once",
        Some(ImpureType::Uint64) => "lean_uint64_once",
        Some(ImpureType::Usize) => "lean_usize_once",
        Some(ImpureType::Object | ImpureType::Tobject | ImpureType::Tagged | ImpureType::Void) => {
            "lean_obj_once"
        }
        _ => unreachable_str("closedTermReadOpName", 94),
    }
}

/// `Lean.Compiler.LCNF.toDigit`.
fn to_digit(c: u32) -> char {
    char::from_digit(c, 10).unwrap_or('*')
}

/// `Lean.Compiler.LCNF.quoteString`: a C string literal.
pub fn quote_string(s: &str) -> String {
    let mut q = String::with_capacity(s.len() + 2);
    q.push('"');
    for c in s.chars() {
        match c {
            '\n' => q.push_str("\\n"),
            '\r' => q.push_str("\\r"),
            '\t' => q.push_str("\\t"),
            '\\' => q.push_str("\\\\"),
            '"' => q.push_str("\\\""),
            '?' => q.push_str("\\?"),
            c if (c as u32) <= 31 => {
                let n = c as u32;
                q.push('\\');
                q.push(to_digit(n / 64));
                q.push(to_digit((n / 8) % 8));
                q.push(to_digit(n % 8));
            }
            c => q.push(c),
        }
    }
    q.push('"');
    q
}

/// `Lean.Compiler.LCNF.ctorScalarSizeExpression`.
fn ctor_scalar_size_expression(usize: &Nat, ssize: &Nat) -> String {
    if usize.is_zero() {
        format!("{ssize}")
    } else if ssize.is_zero() {
        format!("sizeof(size_t)*{usize}")
    } else {
        format!("sizeof(size_t)*{usize} + {ssize}")
    }
}

/// `Lean.Compiler.LCNF.offsetExpression`.
fn offset_expression(i: &Nat, offset: &Nat) -> String {
    if !i.is_zero() {
        if !offset.is_zero() {
            format!("sizeof(void*)*{i} + {offset}")
        } else {
            format!("sizeof(void*)*{i}")
        }
    } else {
        format!("{offset}")
    }
}

/// `Lean.Compiler.LCNF.toOnceTokenName`.
fn to_once_token_name(cpp_base_name: &str) -> String {
    format!("{cpp_base_name}_once")
}

/// The same of a constant that's computed when it's asked for. (`a.once` has the name that Lean's scheme gives `a`'s.)
fn once_token_of_constant(cpp_base_name: &str) -> String {
    format!("_once_{cpp_base_name}")
}

/// spec 023 FR132: the constants among `decls` that code can read before the module's initializer has computed them, which it does in this
/// order: a constant that comes to itself, or to one behind it, by the functions of the module that it calls or hands on. A read of the
/// variable finds zero then. `is_meta` are initialized apart.
fn read_too_early(
    decls: &[Decl],
    is_meta: impl Fn(&Name) -> bool,
    is_computed: impl Fn(&Decl) -> bool,
) -> HashSet<Name> {
    let code_of: HashMap<&Name, &Decl> = decls.iter().map(|d| (decl_name(d), d)).collect();
    let mut early = HashSet::default();
    for meta in [false, true] {
        let order = decls
            .iter()
            .filter(|d| is_computed(d) && is_meta(decl_name(d)) == meta);
        let order: Vec<&Name> = order.map(decl_name).collect();
        // (what's still to be computed, and the code that comes to none of that: it won't later)
        let mut behind: HashSet<&Name> = order.iter().copied().collect();
        let mut clean: HashSet<Name> = HashSet::default();
        for c in order {
            let mut seen: HashSet<Name> = HashSet::default();
            let mut found = Vec::new();
            let mut todo = vec![c.clone()];
            while let Some(f) = todo.pop() {
                if clean.contains(&f) || !seen.insert(f.clone()) {
                    continue;
                }
                let Some(d) = code_of.get(&f) else {
                    continue;
                };
                let mut names = Vec::new();
                if let DeclValueView::Code { code } = d.value().view() {
                    crate::compiler::lcnf::main_decls::let_const_names(code, &mut names);
                }
                found.extend(names.iter().filter(|n| behind.contains(n)).cloned());
                todo.extend(names);
            }
            match found.is_empty() {
                true => clean.extend(seen),
                false => early.extend(found),
            }
            behind.remove(c);
        }
    }
    early
}

/// `Lean.Compiler.LCNF.isBoxedName`.
fn is_boxed_name(n: &Name) -> bool {
    matches!(n.view(), NameView::Str { str, .. } if str.as_str() == "_boxed")
}

fn params_without_void(ps: &LArray<Param>) -> Vec<Param> {
    ps.iter()
        .filter(|p| !expr_is_void(p.r#type()))
        .cloned()
        .collect()
}

fn closure_max_args() -> usize {
    crate::lean_globals::lean::runtime::CLOSURE_MAX_ARGS
        .get()
        .to_u64()
        .map_or(usize::MAX, |n| n as usize)
}

fn sig_of(d: &Decl) -> &Signature {
    d.view().to_signature
}

fn decl_name(d: &Decl) -> &Name {
    sig_of(d).view().name
}

/// `EmitM`'s `Context` and `State`.
struct Emit {
    local_decls: Vec<Decl>,
    /// Constants that code can read before the module's initializer has computed them ([`read_too_early`]).
    computed_when_asked: HashSet<Name>,
    other_module_decls: Vec<Signature>,
    mod_name: Name,
    curr_fn: Name,
    curr_params: Vec<Param>,
    buf: String,
    var_mangle_cache: HashMap<Name, String>,
    fun_mangle_cache: HashMap<Name, String>,
    fun_init_mangle_cache: HashMap<Name, String>,
}

/// `compileGround`'s `GroundState` and the declaration it emits.
struct Ground<'b> {
    aux_counter: u64,
    cpp_base_name: &'b str,
}

fn env_of(m: &CompilerM<'_>) -> LeanEnvironment {
    m.inner().env()
}

fn core<'a, 'b>(m: &'b mut CompilerM<'a>) -> &'b mut CoreM<'a> {
    m.inner_mut()
}

use crate::core::rt::monad_env::throw_error;

/// `panic! what` in `EmitM Unit`: the report, and the function that it stands in is through. (`EmitM` has a state, so its default is
/// `pure ()`.)
fn panicked(decl: &str, line: u32, col: u32, what: &str) -> Res<()> {
    let module = "Lean.Compiler.LCNF.EmitC";
    let decl = format!("_private.{module}.0.Lean.Compiler.LCNF.{decl}");
    crate::compiler_ir::panic_at(Obj::boxed(0), &decl, module, line, col, what);
    Ok(())
}

const UNREACHABLE: &str = "unreachable code has been reached";

impl Emit {
    fn emit(&mut self, s: &str) {
        self.buf.push_str(s);
    }

    fn emit_ln(&mut self, s: &str) {
        self.buf.push_str(s);
        self.buf.push('\n');
    }

    /// `EmitToString Name`: the variable's mangled name (cached).
    fn var_name(&mut self, n: &Name) -> String {
        if let Some(s) = self.var_mangle_cache.get(n) {
            return s.clone();
        }
        let s = name_mangle_str(n, "v_");
        self.var_mangle_cache.insert(n.clone(), s.clone());
        s
    }

    /// `EmitToString FVarId`.
    fn fvar(&mut self, m: &mut CompilerM<'_>, fvar_id: &FVarId) -> Res<String> {
        let n = get_binder_name(m, fvar_id)?;
        Ok(self.var_name(&n))
    }

    /// `Arg.toCString`.
    fn arg(&mut self, m: &mut CompilerM<'_>, a: &Arg) -> Res<String> {
        match a.view() {
            ArgView::Fvar { fvar_id } => self.fvar(m, fvar_id),
            _ => Ok("lean_box(0)".to_string()),
        }
    }

    /// `emitArgs`.
    fn emit_args(&mut self, m: &mut CompilerM<'_>, args: &[Arg]) -> Res<()> {
        for (i, a) in args.iter().enumerate() {
            if i > 0 {
                self.emit(", ");
            }
            let s = self.arg(m, a)?;
            self.emit(&s);
        }
        Ok(())
    }

    /// `throwInvalidExportName`.
    fn throw_invalid_export_name<T>(&mut self, m: &mut CompilerM<'_>, n: &Name) -> Res<T> {
        let msg = format!("invalid export name '{}'", n);
        throw_error(
            &mut CompilerTrace(m),
            crate::core::rt::message::of_str(&msg),
        )
    }

    /// `toCName` (cached).
    fn to_c_name(&mut self, m: &mut CompilerM<'_>, n: &Name) -> Res<String> {
        if let Some(s) = self.fun_mangle_cache.get(n) {
            return Ok(s.clone());
        }
        let env = env_of(m);
        let mangled = match get_export_name_for_q(env.clone(), n.clone()).get() {
            Some(e) => match e.view() {
                NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
                    str.as_str().to_string()
                }
                _ => return self.throw_invalid_export_name(m, n),
            },
            None => {
                if n == MAIN.get() {
                    LEAN_MAIN_FN.to_string()
                } else {
                    symbol_stem(&env, n)
                }
            }
        };
        self.fun_mangle_cache.insert(n.clone(), mangled.clone());
        Ok(mangled)
    }

    /// `toCInitName` (cached).
    fn to_c_init_name(&mut self, m: &mut CompilerM<'_>, n: &Name) -> Res<String> {
        if let Some(s) = self.fun_init_mangle_cache.get(n) {
            return Ok(s.clone());
        }
        let env = env_of(m);
        let mangled = match get_export_name_for_q(env.clone(), n.clone()).get() {
            Some(e) => match e.view() {
                NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
                    format!("_init_{}", str.as_str())
                }
                _ => return self.throw_invalid_export_name(m, n),
            },
            None => format!("_init_{}", symbol_stem(&env, n)),
        };
        self.fun_init_mangle_cache
            .insert(n.clone(), mangled.clone());
        Ok(mangled)
    }

    /// `getModInitFn`.
    fn mod_init_fn(&self, m: &CompilerM<'_>, phases: IRPhases) -> String {
        let pkg_q = environment_get_module_package_q(env_of(m));
        mk_module_initialization_function_name(self.mod_name.clone(), &pkg_q, phases)
            .as_str()
            .to_string()
    }

    /// `emitFileHeader`.
    fn emit_file_header(&mut self, m: &mut CompilerM<'_>) {
        let env = env_of(m);
        self.emit_ln("// Lean compiler output");
        let modn = format!("// Module: {}", self.mod_name);
        self.emit_ln(&modn);
        self.emit("// Imports:");
        for imp in crate::env::environment::header(&env).imports().iter() {
            let s = format!(
                " {}{}import {}{}",
                if imp.is_exported() { "public " } else { "" },
                if imp.is_meta() { "meta " } else { "" },
                if imp.import_all() { "all " } else { "" },
                imp.module()
            );
            self.emit(&s);
        }
        self.emit_ln("");
        self.emit_ln("#include <lean/lean.h>");
        for l in [
            "#if defined(__clang__)",
            "#pragma clang diagnostic ignored \"-Wunused-parameter\"",
            "#pragma clang diagnostic ignored \"-Wunused-label\"",
            "#elif defined(__GNUC__) && !defined(__CLANG__)",
            "#pragma GCC diagnostic ignored \"-Wunused-parameter\"",
            "#pragma GCC diagnostic ignored \"-Wunused-label\"",
            "#pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"",
            "#endif",
            "#ifdef __cplusplus",
            "extern \"C\" {",
            "#endif",
        ] {
            self.emit_ln(l);
        }
    }
}

// ----- emitGroundDecl -----

/// `emitGroundDecl.mkHeader`.
fn mk_header(cs_sz: &str, other: &Nat, tag: u32) -> String {
    format!("{{.m_rc = 0, .m_cs_sz = {cs_sz}, .m_other = {other}, .m_tag = {tag}}}")
}

/// `emitGroundDecl.mkCtorHeader`.
fn mk_ctor_header(num_objs: usize, usize: usize, ssize: usize, tag: &Nat) -> String {
    let size = format!(
        "sizeof(lean_ctor_object) + sizeof(void*)*{num_objs} + {}",
        ctor_scalar_size_expression(&Nat::from_u64(usize as u64), &Nat::from_u64(ssize as u64))
    );
    format!("{{.m_rc = 0, .m_cs_sz = {size}, .m_other = {num_objs}, .m_tag = {tag}}}")
}

fn mk_value_name(name: &str) -> String {
    format!("{name}_value")
}

lean_obj::import! {
    /// spec 023 FR120: which of the modules imported in `env` a program has to initialize beside its imports without `meta`, where its
    /// functions and constants call and close over what `uses` says of each (slean's).
    fn slean_late_modules(env: &LeanEnvironment, opts: &lean_types::lean::data::options::Options, uses: &LArray<lean_types::Prod<Name, LArray<Name>>>) -> LArray<Name> = "slean_late_modules";
}

impl Emit {
    /// `emitGroundDecl`.
    fn emit_ground_decl(
        &mut self,
        m: &mut CompilerM<'_>,
        decl: &Decl,
        cpp_base_name: &str,
    ) -> Res<()> {
        let env = env_of(m);
        let Some(ground) = get_simple_ground_expr_ref(&env, decl_name(decl)) else {
            return panicked("emitGroundDecl", 310, 64, UNREACHABLE);
        };
        let mut g = Ground {
            aux_counter: 0,
            cpp_base_name,
        };
        // `compileGround`.
        let value_name = self.compile_ground_to_value(m, &mut g, &ground)?;
        let decl_prefix = if is_closed_term_name(env, decl_name(decl)) {
            "static"
        } else {
            "LEAN_EXPORT"
        };
        let l = format!(
            "{decl_prefix} const lean_object* {cpp_base_name} = (const lean_object*)&{value_name};"
        );
        self.emit_ln(&l);
        Ok(())
    }

    /// `emitGroundDecl.mkAuxDecl`.
    fn mk_aux_decl(&mut self, g: &mut Ground<'_>, ty: &str, value: &str) -> String {
        let idx = g.aux_counter;
        g.aux_counter += 1;
        let name = format!("{}_aux_{idx}", mk_value_name(g.cpp_base_name));
        let l = format!("static const {ty} {name} = {value};");
        self.emit_ln(&l);
        name
    }

    /// `emitGroundDecl.mkValueCLit`.
    fn mk_value_c_lit(&mut self, g: &Ground<'_>, ty: &str, value: &str) -> String {
        let value_name = mk_value_name(g.cpp_base_name);
        let l = format!("static const {ty} {value_name} = {value};");
        self.emit_ln(&l);
        value_name
    }

    /// `emitGroundDecl.compileGroundToValue`.
    fn compile_ground_to_value(
        &mut self,
        m: &mut CompilerM<'_>,
        g: &mut Ground<'_>,
        e: &lean_types::lean::compiler::lcnf::simple_ground_expr::SimpleGroundExpr,
    ) -> Res<String> {
        match e.view() {
            SimpleGroundExprView::Ctor {
                cidx,
                obj_args,
                usize_args,
                scalar_args,
            } => {
                let objs: Vec<GroundArg> = obj_args.iter().map(ground_arg_of).collect();
                let us: Vec<u64> = usize_args.iter().map(|b| b.get()).collect();
                let ss: Vec<u8> = scalar_args.iter().map(|b| b.get()).collect();
                let val = self.compile_ctor(m, cidx, &objs, &us, &ss)?;
                Ok(self.mk_value_c_lit(g, "lean_ctor_object", &val))
            }
            SimpleGroundExprView::String { data } => {
                let header = mk_header("0", &Nat::small(0), 249);
                let size = data.as_str().len() + 1;
                let length = data.as_str().chars().count();
                let data = quote_string(data.as_str());
                let v = format!(
                    "{{.m_header = {header}, .m_size = {size}, .m_capacity = {size}, .m_length = {length}, .m_data = {data}}}"
                );
                Ok(self.mk_value_c_lit(g, "lean_string_object", &v))
            }
            SimpleGroundExprView::Pap { func, args } => {
                let num_fixed = args.len();
                let header = mk_header(
                    &format!("sizeof(lean_closure_object) + sizeof(void*)*{num_fixed}"),
                    &Nat::small(0),
                    245,
                );
                let fun_ptr = format!("(void*){}", self.to_c_name(m, func)?);
                let arity = match crate::compiler::lcnf::phase_ext::get_impure_signature(
                    core(m),
                    func.clone(),
                )?
                .get()
                {
                    Some(sig) => sig.view().params.len(),
                    None => crate::compiler_ir::panic_at(
                        Obj::boxed(0),
                        "Option.get!",
                        "Init.Data.Option.BasicAux",
                        22,
                        14,
                        "value is none",
                    )
                    .unbox()
                    .unwrap_or(0),
                };
                let mut lits = Vec::with_capacity(args.len());
                for a in args.iter() {
                    lits.push(self.ground_arg_to_c_lit(m, &ground_arg_of(a))?);
                }
                let arg_array = lits.join(",");
                let v = format!(
                    "{{.m_header = {header}, .m_fun = {fun_ptr}, .m_arity = {arity}, .m_num_fixed = {num_fixed}, .m_objs = {{{arg_array}}} }}"
                );
                Ok(self.mk_value_c_lit(g, "lean_closure_object", &v))
            }
            SimpleGroundExprView::NameMkStr { args } => {
                let args: Vec<(Name, u64)> = args
                    .iter()
                    .map(|p| (p.fst().clone(), p.snd().get()))
                    .collect();
                let obj = self.ground_name_mk_str_to_c_lit(m, g, &args)?;
                Ok(self.mk_value_c_lit(g, "lean_ctor_object", &obj))
            }
            SimpleGroundExprView::Array { elems } => {
                let n = elems.len();
                let header = mk_header(
                    &format!("sizeof(lean_array_object) + sizeof(void*)*{n}"),
                    &Nat::small(0),
                    246,
                );
                let mut lits = Vec::with_capacity(n);
                for a in elems.iter() {
                    lits.push(self.ground_arg_to_c_lit(m, &ground_arg_of(a))?);
                }
                let data_array = lits.join(",");
                let v = format!(
                    "{{.m_header = {header}, .m_size = {n}, .m_capacity = {n}, .m_data = {{{data_array}}}}}"
                );
                Ok(self.mk_value_c_lit(g, "lean_array_object", &v))
            }
            SimpleGroundExprView::ByteArray { data } => {
                let n = data.len();
                let header = mk_header(
                    &format!("sizeof(lean_sarray_object) + {n}"),
                    &Nat::small(1),
                    248,
                );
                let lits: Vec<String> = data.iter().map(|b| b.get().to_string()).collect();
                let data_array = lits.join(",");
                let v = format!(
                    "{{.m_header = {header}, .m_size = {n}, .m_capacity = {n}, .m_data = {{{data_array}}}}}"
                );
                Ok(self.mk_value_c_lit(g, "lean_sarray_object", &v))
            }
            SimpleGroundExprView::Reference { n } => self.find_value_decl(m, n),
            SimpleGroundExprView::_Phantom(..) => unreachable!(),
        }
    }

    /// `emitGroundDecl.groundNameMkStrToCLit`.
    fn ground_name_mk_str_to_c_lit(
        &mut self,
        m: &mut CompilerM<'_>,
        g: &mut Ground<'_>,
        args: &[(Name, u64)],
    ) -> Res<String> {
        if args.is_empty() {
            let what = "assertion violation: args.size > 0\n    ";
            panicked("emitGroundDecl.groundNameMkStrToCLit", 383, 4, what)?;
            return Ok(String::new());
        }
        if args.len() == 1 {
            let (r, hash) = &args[0];
            let hash = uint64_to_byte_array_le_rs(*hash);
            self.compile_ctor(
                m,
                &Nat::small(1),
                &[
                    GroundArg::Tagged(Nat::small(0)),
                    GroundArg::Reference(r.clone()),
                ],
                &[],
                &hash,
            )
        } else {
            let (r, hash) = args[args.len() - 1].clone();
            let lit = self.ground_name_mk_str_to_c_lit(m, g, &args[..args.len() - 1])?;
            let aux_name = self.mk_aux_decl(g, "lean_ctor_object", &lit);
            let hash = uint64_to_byte_array_le_rs(hash);
            self.compile_ctor(
                m,
                &Nat::small(1),
                &[GroundArg::Raw(aux_name), GroundArg::Reference(r)],
                &[],
                &hash,
            )
        }
    }

    /// `emitGroundDecl.groundArgToCLit`.
    fn ground_arg_to_c_lit(&mut self, m: &mut CompilerM<'_>, a: &GroundArg) -> Res<String> {
        Ok(match a {
            GroundArg::Tagged(v) => format!("((lean_object*)(((size_t)({v}) << 1) | 1))"),
            GroundArg::Reference(d) => format!("((lean_object*)&{})", self.find_value_decl(m, d)?),
            GroundArg::Raw(d) => format!("((lean_object*)&{d})"),
        })
    }

    /// `emitGroundDecl.findValueDecl`.
    fn find_value_decl(&mut self, m: &mut CompilerM<'_>, decl: &Name) -> Res<String> {
        let env = env_of(m);
        let mut decl = decl.clone();
        loop {
            match get_simple_ground_expr_ref(&env, &decl)
                .as_ref()
                .map(|g| g.view())
            {
                Some(SimpleGroundExprView::Reference { n }) => decl = n.clone(),
                _ => break,
            }
        }
        Ok(mk_value_name(&self.to_c_name(m, &decl)?))
    }

    /// `emitGroundDecl.compileCtor`.
    fn compile_ctor(
        &mut self,
        m: &mut CompilerM<'_>,
        cidx: &Nat,
        obj_args: &[GroundArg],
        usize_args: &[u64],
        scalar_args: &[u8],
    ) -> Res<String> {
        let header = mk_ctor_header(obj_args.len(), usize_args.len(), scalar_args.len(), cidx);
        let mut parts = Vec::new();
        for a in obj_args {
            parts.push(self.ground_arg_to_c_lit(m, a)?);
        }
        for v in usize_args {
            parts.push(format!("(lean_object*)(size_t)({v}ULL)"));
        }
        if scalar_args.len() % 8 != 0 {
            let what = "assertion violation: scalarArgs.size % 8 == 0\n    ";
            panicked("emitGroundDecl.compileCtor", 416, 4, what)?;
            return Ok(String::new());
        }
        for c in scalar_args.chunks_exact(8) {
            parts.push(format!(
                "LEAN_SCALAR_PTR_LITERAL({}, {}, {}, {}, {}, {}, {}, {})",
                c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]
            ));
        }
        let arg_array = parts.join(",");
        Ok(format!(
            "{{.m_header = {header}, .m_objs = {{{arg_array}}}}}"
        ))
    }
}

/// `SimpleGroundArg`, Rust side.
enum GroundArg {
    Tagged(Nat),
    Reference(Name),
    Raw(String),
}

fn ground_arg_of(
    a: &lean_types::lean::compiler::lcnf::simple_ground_expr::SimpleGroundArg,
) -> GroundArg {
    match a.view() {
        SimpleGroundArgView::Tagged { val } => GroundArg::Tagged(val.clone()),
        SimpleGroundArgView::Reference { n } => GroundArg::Reference(n.clone()),
        SimpleGroundArgView::RawReference { s } => GroundArg::Raw(s.as_str().to_string()),
        SimpleGroundArgView::_Phantom(..) => unreachable!(),
    }
}

// ----- emitFnDecls -----

impl Emit {
    /// `emitFnDecls`.
    fn emit_fn_decls(&mut self, m: &mut CompilerM<'_>) -> Res<()> {
        for sig in self.other_module_decls.clone() {
            let name = sig.view().name.clone();
            match get_extern_name_for(env_of(m), C_BACKEND.get(), name).get() {
                Some(extern_name) => self.emit_extern_decl(m, &sig, extern_name.as_str())?,
                None => self.emit_fn_decl_standard(m, &sig, true)?,
            }
        }
        for decl in self.local_decls.clone() {
            match get_extern_name_for(env_of(m), C_BACKEND.get(), decl_name(&decl).clone()).get() {
                Some(extern_name) => {
                    self.emit_extern_decl(m, sig_of(&decl), extern_name.as_str())?
                }
                None => self.emit_fn_decl(m, &decl, false)?,
            }
        }
        Ok(())
    }

    /// `emitFnDecls.emitExternDecl`.
    fn emit_extern_decl(
        &mut self,
        m: &mut CompilerM<'_>,
        sig: &Signature,
        extern_name: &str,
    ) -> Res<()> {
        let ext_c = is_extern_c(env_of(m), sig.view().name.clone());
        self.emit_fn_decl_aux(m, sig, extern_name, ext_c);
        Ok(())
    }

    /// `emitFnDecls.emitFnDecl`.
    fn emit_fn_decl(&mut self, m: &mut CompilerM<'_>, decl: &Decl, is_external: bool) -> Res<()> {
        let env = env_of(m);
        let cpp_base_name = self.to_c_name(m, decl_name(decl))?;
        if is_simple_ground_decl_ref(&env, decl_name(decl)) {
            self.emit_ground_decl(m, decl, &cpp_base_name)
        } else if is_closed_term_name(env, decl_name(decl)) {
            // `emitFnDeclClosed`.
            let l = format!(
                "static lean_once_cell_t {} = LEAN_ONCE_CELL_INITIALIZER;",
                to_once_token_name(&cpp_base_name)
            );
            self.emit_ln(&l);
            let l = format!(
                "static {} {cpp_base_name};",
                to_c_type(sig_of(decl).r#type())
            );
            self.emit_ln(&l);
            Ok(())
        } else {
            self.emit_fn_decl_standard(m, sig_of(decl), is_external)?;
            if self.computed_when_asked.contains(decl_name(decl)) {
                let token = once_token_of_constant(&cpp_base_name);
                self.emit_ln(&format!(
                    "static lean_once_cell_t {token} = LEAN_ONCE_CELL_INITIALIZER;"
                ));
                let (ty, init) = (
                    to_c_type(sig_of(decl).r#type()),
                    self.to_c_init_name(m, decl_name(decl))?,
                );
                self.emit_ln(&format!("static {ty} {init}(void);"));
            }
            Ok(())
        }
    }

    /// `emitFnDecls.emitFnDeclStandard`.
    fn emit_fn_decl_standard(
        &mut self,
        m: &mut CompilerM<'_>,
        sig: &Signature,
        is_external: bool,
    ) -> Res<()> {
        let cpp_base_name = self.to_c_name(m, sig.view().name)?;
        self.emit_fn_decl_aux(m, sig, &cpp_base_name, is_external);
        Ok(())
    }

    /// `emitFnDecls.emitFnDeclAux`.
    fn emit_fn_decl_aux(
        &mut self,
        m: &mut CompilerM<'_>,
        sig: &Signature,
        cpp_base_name: &str,
        is_external: bool,
    ) {
        let sv = sig.view();
        let ps = sv.params;
        if ps.is_empty() {
            if is_external {
                self.emit("extern ");
            } else {
                self.emit("LEAN_EXPORT ");
            }
        } else if !is_external {
            self.emit("LEAN_EXPORT ");
        }
        let head = format!("{} {cpp_base_name}", to_c_type(sv.r#type));
        self.emit(&head);
        if !ps.is_empty() {
            self.emit("(");
            let mut ps = params_without_void(ps);
            if is_extern_c(env_of(m), sv.name.clone()) {
                ps.retain(|p| !expr_is_erased(p.r#type()));
            }
            if ps.len() > closure_max_args() && is_boxed_name(sv.name) {
                self.emit("lean_object**");
            } else {
                for (i, p) in ps.iter().enumerate() {
                    if i > 0 {
                        self.emit(", ");
                    }
                    self.emit(to_c_type(p.r#type()));
                }
            }
            self.emit(")");
        }
        self.emit_ln(";");
    }
}

// ----- code -----

impl Emit {
    /// `isTailCall`.
    fn is_tail_call(&self, code: &Code) -> bool {
        match code.view() {
            CodeView::Let { decl, k } => match (decl.value().view(), k.view()) {
                (LetValueView::Fap { r#fn, .. }, CodeView::Return { fvar_id }) => {
                    decl.fvar_id() == fvar_id && &self.curr_fn == r#fn
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// `declareVars.declareVar`.
    fn declare_var(&mut self, binder_name: &Name, ty: &Expr) {
        self.emit(to_c_type(ty));
        self.emit(" ");
        let v = self.var_name(binder_name);
        self.emit(&v);
        self.emit("; ");
    }

    /// `declareVars`: whether any variable was declared.
    fn declare_vars(&mut self, code: &Code) -> bool {
        let mut did_change = false;
        let mut code = code;
        loop {
            match code.view() {
                CodeView::Let { decl, k } => {
                    if self.is_tail_call(code) {
                        return did_change;
                    }
                    self.declare_var(decl.binder_name(), decl.r#type());
                    did_change = true;
                    code = k;
                }
                CodeView::Jp { decl, k } => {
                    let dv = decl.view();
                    for p in dv.params.iter() {
                        self.declare_var(p.binder_name(), p.r#type());
                    }
                    did_change = did_change || !dv.params.is_empty();
                    code = k;
                }
                CodeView::Del { k, .. }
                | CodeView::Dec { k, .. }
                | CodeView::Inc { k, .. }
                | CodeView::SetTag { k, .. }
                | CodeView::Sset { k, .. }
                | CodeView::Uset { k, .. }
                | CodeView::Oset { k, .. } => code = k,
                _ => return did_change,
            }
        }
    }

    /// `emitLetDecl.withEmitAssignment`'s left-hand side.
    fn emit_lhs(&mut self, decl: &LetDecl) {
        let v = self.var_name(decl.binder_name());
        self.emit(&v);
        self.emit(" = ");
    }

    /// `emitLetDecl.emitAllocCtor`.
    fn alloc_ctor(info: &CtorInfo) -> String {
        let v = info.view();
        format!(
            "lean_alloc_ctor({}, {}, {})",
            v.cidx,
            v.size,
            ctor_scalar_size_expression(v.usize, v.ssize)
        )
    }

    /// `emitLetDecl.emitCtorSetArgs`.
    fn emit_ctor_set_args(
        &mut self,
        m: &mut CompilerM<'_>,
        target: &FVarId,
        args: &LArray<Arg>,
    ) -> Res<()> {
        for (i, a) in args.iter().enumerate() {
            let t = self.fvar(m, target)?;
            let a = self.arg(m, a)?;
            let l = format!("lean_ctor_set({t}, {i}, {a})");
            self.emit(&l);
            self.emit_ln(";");
        }
        Ok(())
    }

    /// `emitLeanFunReference`.
    fn emit_lean_fun_reference(&mut self, m: &mut CompilerM<'_>, ty: &Expr, f: &Name) -> Res<()> {
        let env = env_of(m);
        if is_simple_ground_decl_ref(&env, f) {
            let s = format!("((lean_object*)({}))", self.to_c_name(m, f)?);
            self.emit(&s);
        } else if is_closed_term_name(env, f) {
            let cname = self.to_c_name(m, f)?;
            let init_name = self.to_c_init_name(m, f)?;
            let s = format!(
                "{}(&{cname}, &{}, {init_name})",
                closed_term_read_op_name(ty),
                to_once_token_name(&cname)
            );
            self.emit(&s);
        } else if self.computed_when_asked.contains(f) {
            let s = self.ask_for_constant(m, ty, f)?;
            self.emit(&s);
        } else {
            let s = self.to_c_name(m, f)?;
            self.emit(&s);
        }
        Ok(())
    }

    /// The constant `f`, which is computed now if it isn't yet.
    fn ask_for_constant(&mut self, m: &mut CompilerM<'_>, ty: &Expr, f: &Name) -> Res<String> {
        let (cname, init) = (self.to_c_name(m, f)?, self.to_c_init_name(m, f)?);
        let token = once_token_of_constant(&cname);
        Ok(format!(
            "{}(&{cname}, &{token}, {init})",
            closed_term_read_op_name(ty)
        ))
    }

    /// `emitLetDecl`.
    fn emit_let_decl(&mut self, m: &mut CompilerM<'_>, decl: &LetDecl) -> Res<()> {
        match decl.value().view() {
            LetValueView::Ctor { i, args } => {
                let v = i.view();
                if v.size.is_zero() && v.usize.is_zero() && v.ssize.is_zero() {
                    self.emit_lhs(decl);
                    let s = format!("lean_box({})", v.cidx);
                    self.emit(&s);
                    self.emit_ln(";");
                } else {
                    self.emit_lhs(decl);
                    self.emit(&Self::alloc_ctor(i));
                    self.emit_ln(";");
                    self.emit_ctor_set_args(m, decl.fvar_id(), args)?;
                }
            }
            LetValueView::Reset { n, var } => {
                let x = self.fvar(m, var)?;
                let s = format!("if(lean_is_exclusive({x}))");
                self.emit(&s);
                self.emit_ln("{");
                let n = n.to_u64().unwrap_or(0);
                for i in 0..n {
                    let s = format!("lean_ctor_release({x}, {i})");
                    self.emit(&s);
                    self.emit_ln(";");
                }
                self.emit_lhs(decl);
                self.emit(&x);
                self.emit_ln(";");
                self.emit_ln("}");
                self.emit("else");
                self.emit_ln("{");
                let s = format!("lean_dec_ref({x})");
                self.emit(&s);
                self.emit_ln(";");
                self.emit_lhs(decl);
                self.emit("lean_box(0)");
                self.emit_ln(";");
                self.emit_ln("}");
            }
            LetValueView::Reuse {
                var,
                i,
                update_header,
                args,
            } => {
                let x = self.fvar(m, var)?;
                let s = format!("if(lean_is_scalar({x}))");
                self.emit(&s);
                self.emit_ln("{");
                self.emit_lhs(decl);
                self.emit(&Self::alloc_ctor(i));
                self.emit_ln(";");
                self.emit_ln("}");
                self.emit("else");
                self.emit_ln("{");
                self.emit_lhs(decl);
                self.emit(&x);
                self.emit_ln(";");
                if update_header {
                    let t = self.fvar(m, decl.fvar_id())?;
                    let s = format!("lean_ctor_set_tag({t}, {})", i.view().cidx);
                    self.emit(&s);
                    self.emit_ln(";");
                }
                self.emit_ln("}");
                self.emit_ctor_set_args(m, decl.fvar_id(), args)?;
            }
            LetValueView::Oproj { i, var } => {
                let x = self.fvar(m, var)?;
                self.emit_lhs(decl);
                let s = format!("lean_ctor_get({x}, {i})");
                self.emit(&s);
                self.emit_ln(";");
            }
            LetValueView::Uproj { i, var } => {
                let x = self.fvar(m, var)?;
                self.emit_lhs(decl);
                let s = format!("lean_ctor_get_usize({x}, {i})");
                self.emit(&s);
                self.emit_ln(";");
            }
            LetValueView::Sproj { n, offset, var } => {
                let x = self.fvar(m, var)?;
                self.emit_lhs(decl);
                let s = format!(
                    "{}({x}, {})",
                    sproj_op_name(decl.r#type()),
                    offset_expression(n, offset)
                );
                self.emit(&s);
                self.emit_ln(";");
            }
            LetValueView::Fap { r#fn, args } => self.emit_fap(m, decl, r#fn, args)?,
            LetValueView::Pap { r#fn, args } => {
                let Some(sig) =
                    crate::compiler::lcnf::phase_ext::get_impure_signature(core(m), r#fn.clone())?
                        .get()
                        .cloned()
                else {
                    return panicked("emitLetDecl.emitPap", 666, 44, UNREACHABLE);
                };
                let arity = sig.view().params.len();
                self.emit_lhs(decl);
                let s = format!(
                    "lean_alloc_closure((void*)({}), {arity}, {})",
                    self.to_c_name(m, r#fn)?,
                    args.len()
                );
                self.emit(&s);
                self.emit_ln(";");
                for (i, a) in args.iter().enumerate() {
                    let t = self.fvar(m, decl.fvar_id())?;
                    let a = self.arg(m, a)?;
                    let s = format!("lean_closure_set({t}, {i}, {a})");
                    self.emit(&s);
                    self.emit_ln(";");
                }
            }
            LetValueView::Fvar { fvar_id, args } => {
                if args.is_empty() {
                    let what = "assertion violation: !args.isEmpty\n    ";
                    return panicked("emitLetDecl.emitAp", 675, 4, what);
                }
                let args: Vec<Arg> = args.iter().cloned().collect();
                if args.len() > closure_max_args() {
                    self.emit_ln("{");
                    self.emit("lean_object* _aargs[] = {");
                    self.emit_args(m, &args)?;
                    self.emit_ln("};");
                    let f = self.fvar(m, fvar_id)?;
                    self.emit_lhs(decl);
                    let s = format!("lean_apply_m({f}, {}, _aargs)", args.len());
                    self.emit(&s);
                    self.emit_ln(";");
                    self.emit_ln("}");
                } else {
                    self.emit_lhs(decl);
                    let s = format!("lean_apply_{}(", args.len());
                    self.emit(&s);
                    let f = self.fvar(m, fvar_id)?;
                    self.emit(&f);
                    self.emit(", ");
                    self.emit_args(m, &args)?;
                    self.emit(")");
                    self.emit_ln(";");
                }
            }
            LetValueView::Box { ty, fvar_id } => {
                let x = self.fvar(m, fvar_id)?;
                self.emit_lhs(decl);
                let s = format!("{}({x})", box_op_name(ty));
                self.emit(&s);
                self.emit_ln(";");
            }
            LetValueView::Unbox { fvar_id } => {
                let x = self.fvar(m, fvar_id)?;
                self.emit_lhs(decl);
                let s = format!("{}({x})", unbox_op_name(decl.r#type()));
                self.emit(&s);
                self.emit_ln(";");
            }
            LetValueView::IsShared { fvar_id } => {
                let x = self.fvar(m, fvar_id)?;
                self.emit_lhs(decl);
                let s = format!("!lean_is_exclusive({x})");
                self.emit(&s);
                self.emit_ln(";");
            }
            LetValueView::Lit { value } => {
                self.emit_lhs(decl);
                self.emit_lit(value);
                self.emit_ln(";");
            }
            _ => {
                // `.erased` (pure-phase values do not occur in impure code).
                self.emit_lhs(decl);
                self.emit("lean_box(0)");
                self.emit_ln(";");
            }
        }
        Ok(())
    }

    /// `emitLetDecl.emitLit` (inside the assignment).
    fn emit_lit(&mut self, v: &LitValue) {
        let s = match v.view() {
            LitValueView::Uint8 { val } => val.to_string(),
            LitValueView::Uint16 { val } => val.to_string(),
            LitValueView::Uint32 { val } => val.to_string(),
            LitValueView::Uint64 { val } => format!("{val}ULL"),
            LitValueView::Usize { val } => format!("((size_t){val}ULL)"),
            LitValueView::Nat { val } => {
                if *val < Nat::from_u64(1 << 32) {
                    format!("lean_unsigned_to_nat({val}u)")
                } else {
                    format!("lean_cstr_to_nat(\"{val}\")")
                }
            }
            LitValueView::Str { val } => format!(
                "lean_mk_string_unchecked({}, {}, {})",
                quote_string(val.as_str()),
                val.as_str().len(),
                val.as_str().chars().count()
            ),
            LitValueView::_Phantom(..) => unreachable!(),
        };
        self.emit(&s);
    }

    /// `emitLetDecl.emitFap`.
    fn emit_fap(
        &mut self,
        m: &mut CompilerM<'_>,
        decl: &LetDecl,
        f: &Name,
        args: &LArray<Arg>,
    ) -> Res<()> {
        let Some(sig) = crate::compiler::lcnf::phase_ext::get_impure_signature(core(m), f.clone())?
            .get()
            .cloned()
        else {
            return panicked("emitLetDecl.emitFap", 639, 44, UNREACHABLE);
        };
        let ps = sig.view().params;
        self.emit_lhs(decl);
        let entry = get_extern_attr_data_q(env_of(m), f.clone())
            .get()
            .and_then(|d| get_extern_entry_for(d, C_BACKEND.get()).get().cloned());
        match entry.as_ref().map(|e| e.view()) {
            Some(ExternEntryView::Standard { r#fn: cfn, .. }) => {
                let args: Vec<Arg> = ps
                    .iter()
                    .zip(args.iter())
                    .filter(|(p, _)| !(expr_is_void(p.r#type()) || expr_is_erased(p.r#type())))
                    .map(|(_, a)| a.clone())
                    .collect();
                self.emit(cfn.as_str());
                self.emit("(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.emit(", ");
                    }
                    let s = self.arg(m, a)?;
                    self.emit(&s);
                }
                self.emit(")");
            }
            Some(ExternEntryView::Inline { pattern, .. }) => {
                let mut strs = Vec::with_capacity(args.len());
                for a in args.iter() {
                    strs.push(LString::new(&self.arg(m, a)?));
                }
                let s = expand_extern_pattern(pattern.clone(), &lean_types::List::from_vec(strs));
                self.emit(s.as_str());
            }
            Some(ExternEntryView::Opaque) | None => {
                self.emit_lean_fun_reference(m, decl.r#type(), f)?;
                if !args.is_empty() {
                    let args: Vec<Arg> = ps
                        .iter()
                        .zip(args.iter())
                        .filter(|(p, _)| !expr_is_void(p.r#type()))
                        .map(|(_, a)| a.clone())
                        .collect();
                    self.emit("(");
                    self.emit_args(m, &args)?;
                    self.emit(")");
                }
            }
            _ => {
                let msg = format!("failed to emit extern application '{}'", f);
                return throw_error(
                    &mut CompilerTrace(m),
                    crate::core::rt::message::of_str(&msg),
                );
            }
        }
        self.emit_ln(";");
        Ok(())
    }
}

// ----- basic blocks -----

/// `emitTailCall.paramEqArg`.
fn param_eq_arg(p: &Param, a: &Arg) -> bool {
    match a.view() {
        ArgView::Fvar { fvar_id } => p.fvar_id() == fvar_id,
        _ => false,
    }
}

/// `emitTailCall.overwriteParam`: some `p_i` is read by a later `arg_j`.
fn overwrite_param(ps: &[Param], args: &[Arg]) -> bool {
    for (i, p) in ps.iter().enumerate() {
        for a in args.iter().skip(i + 1) {
            if param_eq_arg(p, a) {
                return true;
            }
        }
    }
    false
}

impl Emit {
    /// `emitTailCall`.
    fn emit_tail_call(&mut self, m: &mut CompilerM<'_>, decl: &LetDecl) -> Res<()> {
        let LetValueView::Fap { args, .. } = decl.value().view() else {
            return panicked("emitTailCall", 726, 34, UNREACHABLE);
        };
        let ps = self.curr_params.clone();
        if ps.len() != args.len() {
            let what = "assertion violation: ps.size == args.size\n  ";
            return panicked("emitTailCall", 728, 2, what);
        }
        let (ps, args): (Vec<Param>, Vec<Arg>) = ps
            .iter()
            .zip(args.iter())
            .filter(|(p, _)| !expr_is_void(p.r#type()))
            .map(|(p, a)| (p.clone(), a.clone()))
            .unzip();
        if overwrite_param(&ps, &args) {
            self.emit_ln("{");
            for (i, p) in ps.iter().enumerate() {
                let a = args.get(i).cloned().unwrap_or_else(|| {
                    crate::compiler_ir::array_get_bang_out_of_bounds(Arg::erased())
                });
                if !param_eq_arg(p, &a) {
                    self.emit(to_c_type(p.r#type()));
                    let s = format!(" _tmp_{i} = ");
                    self.emit(&s);
                    let a = self.arg(m, &a)?;
                    self.emit(&a);
                    self.emit_ln(";");
                }
            }
            for (i, p) in ps.iter().enumerate() {
                let a = args.get(i).cloned().unwrap_or_else(|| {
                    crate::compiler_ir::array_get_bang_out_of_bounds(Arg::erased())
                });
                if !param_eq_arg(p, &a) {
                    let v = self.var_name(p.binder_name());
                    self.emit(&v);
                    let s = format!(" = _tmp_{i}");
                    self.emit(&s);
                    self.emit_ln(";");
                }
            }
            self.emit_ln("}");
        } else {
            for (p, a) in ps.iter().zip(args.iter()) {
                if !param_eq_arg(p, a) {
                    let v = self.var_name(p.binder_name());
                    self.emit(&v);
                    self.emit(" = ");
                    let a = self.arg(m, a)?;
                    self.emit(&a);
                    self.emit_ln(";");
                }
            }
        }
        self.emit_ln("goto _start;");
        Ok(())
    }

    /// `emitBasicBlock`.
    fn emit_basic_block(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<()> {
        let mut code = code;
        loop {
            match code.view() {
                CodeView::Jp { k, .. } => code = k,
                CodeView::Let { decl, k } => {
                    if self.is_tail_call(code) {
                        return self.emit_tail_call(m, decl);
                    }
                    self.emit_let_decl(m, decl)?;
                    code = k;
                }
                CodeView::Inc {
                    fvar_id,
                    n,
                    check,
                    persistent,
                    k,
                } => {
                    if !persistent {
                        let x = self.fvar(m, fvar_id)?;
                        let s = if *n == Nat::small(1) {
                            format!("{}({x})", if check { "lean_inc" } else { "lean_inc_ref" })
                        } else {
                            format!(
                                "{}({x}, {n})",
                                if check {
                                    "lean_inc_n"
                                } else {
                                    "lean_inc_ref_n"
                                }
                            )
                        };
                        self.emit(&s);
                        self.emit_ln(";");
                    }
                    code = k;
                }
                CodeView::Dec {
                    fvar_id,
                    n,
                    check,
                    persistent,
                    objs_q,
                    k,
                } => {
                    if !persistent {
                        if *n != Nat::small(1) {
                            let what = "assertion violation: n == 1\n    ";
                            panicked("emitBasicBlock.emitDec", 826, 4, what)?;
                            code = k;
                            continue;
                        }
                        let x = self.fvar(m, fvar_id)?;
                        let s = match objs_q.get() {
                            Some(objs) => format!("lean_dec_ref_known({x}, {objs})"),
                            None => {
                                format!("{}({x})", if check { "lean_dec" } else { "lean_dec_ref" })
                            }
                        };
                        self.emit(&s);
                        self.emit_ln(";");
                    }
                    code = k;
                }
                CodeView::Del { fvar_id, k } => {
                    let x = self.fvar(m, fvar_id)?;
                    let s = format!("lean_del_object({x})");
                    self.emit(&s);
                    self.emit_ln(";");
                    code = k;
                }
                CodeView::SetTag { fvar_id, cidx, k } => {
                    let x = self.fvar(m, fvar_id)?;
                    let s = format!("lean_ctor_set_tag({x}, {cidx})");
                    self.emit(&s);
                    self.emit_ln(";");
                    code = k;
                }
                CodeView::Oset { fvar_id, i, y, k } => {
                    let x = self.fvar(m, fvar_id)?;
                    let y = self.arg(m, y)?;
                    let s = format!("lean_ctor_set({x}, {i}, {y})");
                    self.emit(&s);
                    self.emit_ln(";");
                    code = k;
                }
                CodeView::Uset { fvar_id, i, y, k } => {
                    let x = self.fvar(m, fvar_id)?;
                    let y = self.fvar(m, y)?;
                    let s = format!("lean_ctor_set_usize({x}, {i}, {y})");
                    self.emit(&s);
                    self.emit_ln(";");
                    code = k;
                }
                CodeView::Sset {
                    fvar_id,
                    i,
                    offset,
                    y,
                    ty,
                    k,
                } => {
                    let x = self.fvar(m, fvar_id)?;
                    let y = self.fvar(m, y)?;
                    let s = format!(
                        "{}({x}, {}, {y})",
                        sset_op_name(ty),
                        offset_expression(i, offset)
                    );
                    self.emit(&s);
                    self.emit_ln(";");
                    code = k;
                }
                CodeView::Cases { cases } => return self.emit_cases(m, cases),
                CodeView::Return { fvar_id } => {
                    let x = self.fvar(m, fvar_id)?;
                    self.emit("return ");
                    self.emit(&x);
                    self.emit_ln(";");
                    return Ok(());
                }
                CodeView::Jmp { fvar_id, args } => return self.emit_jmp(m, fvar_id, args),
                CodeView::Unreach { .. } => {
                    self.emit_ln("lean_internal_panic_unreachable();");
                    return Ok(());
                }
                // Local functions are lambda lifted before this phase.
                _ => return Ok(()),
            }
        }
    }

    /// `emitBasicBlock.emitTag`.
    fn emit_tag(&mut self, m: &mut CompilerM<'_>, fvar_id: &FVarId) -> Res<()> {
        let ty = get_type(m, fvar_id)?;
        let x = self.fvar(m, fvar_id)?;
        if expr_is_obj(&ty) {
            let s = format!("lean_obj_tag({x})");
            self.emit(&s);
        } else {
            self.emit(&x);
        }
        Ok(())
    }

    /// `emitBasicBlock.emitCases`.
    fn emit_cases(&mut self, m: &mut CompilerM<'_>, cs: &Cases) -> Res<()> {
        let cv = cs.view();
        // `isIf`.
        let is_if = if cv.alts.len() == 2 {
            match cv.alts.get(0).map(|a| a.view()) {
                Some(AltView::CtorAlt { info, code }) => Some((
                    info.view().cidx.clone(),
                    code.clone(),
                    alt_code(cv.alts.get(1).expect("two alternatives")).clone(),
                )),
                _ => None,
            }
        } else {
            None
        };
        match is_if {
            Some((tag, t, e)) => {
                self.emit("if (");
                self.emit_tag(m, cv.discr)?;
                let s = format!(" == {tag}");
                self.emit(&s);
                self.emit_ln(")");
                self.emit_code(m, &t)?;
                self.emit_ln("else");
                self.emit_code(m, &e)
            }
            None => {
                self.emit("switch(");
                self.emit_tag(m, cv.discr)?;
                self.emit_ln(")");
                self.emit_ln("{");
                let alts =
                    crate::compiler::lcnf::simp_case::entries::ensure_has_default(cv.alts.clone());
                for alt in alts.iter() {
                    match alt.view() {
                        AltView::CtorAlt { info, code } => {
                            let s = format!("case {}:", info.view().cidx);
                            self.emit_ln(&s);
                            self.emit_code(m, code)?;
                        }
                        AltView::Default { code } => {
                            self.emit_ln("default: ");
                            self.emit_code(m, code)?;
                        }
                        _ => {}
                    }
                }
                self.emit_ln("}");
                Ok(())
            }
        }
    }

    /// `emitBasicBlock.emitJmp`.
    fn emit_jmp(&mut self, m: &mut CompilerM<'_>, fvar_id: &FVarId, args: &LArray<Arg>) -> Res<()> {
        let Some(jp) = find_fun_decl(m, Purity::Impure, fvar_id) else {
            return panicked("emitBasicBlock.emitJmp", 895, 60, UNREACHABLE);
        };
        let ps = jp.view().params;
        if args.len() != ps.len() {
            return throw_error(
                &mut CompilerTrace(m),
                crate::core::rt::message::of_str("invalid jump"),
            );
        }
        for (a, p) in args.iter().zip(ps.iter()) {
            let v = self.var_name(p.binder_name());
            self.emit(&v);
            self.emit(" = ");
            let a = self.arg(m, a)?;
            self.emit(&a);
            self.emit_ln(";");
        }
        let j = self.fvar(m, fvar_id)?;
        self.emit("goto ");
        self.emit(&j);
        self.emit_ln(";");
        Ok(())
    }

    /// `emitJoinPoints`.
    fn emit_join_points(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<()> {
        let mut code = code;
        loop {
            match code.view() {
                CodeView::Jp { decl, k } => {
                    let dv = decl.view();
                    let v = self.var_name(dv.binder_name);
                    self.emit(&v);
                    self.emit_ln(":");
                    self.emit_code(m, dv.value)?;
                    code = k;
                }
                CodeView::Let { k, .. }
                | CodeView::Del { k, .. }
                | CodeView::Dec { k, .. }
                | CodeView::Inc { k, .. }
                | CodeView::SetTag { k, .. }
                | CodeView::Sset { k, .. }
                | CodeView::Uset { k, .. }
                | CodeView::Oset { k, .. } => code = k,
                _ => return Ok(()),
            }
        }
    }

    /// `emitCode`.
    fn emit_code(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<()> {
        self.emit_ln("{");
        if self.declare_vars(code) {
            self.emit_ln("");
        }
        self.emit_basic_block(m, code)?;
        self.emit_join_points(m, code)?;
        self.emit_ln("}");
        Ok(())
    }
}

// ----- declarations and initialization -----

impl Emit {
    /// `emitDecl`.
    fn emit_decl(&mut self, m: &mut CompilerM<'_>, decl: &Decl) -> Res<()> {
        let env = env_of(m);
        let name = decl_name(decl).clone();
        if has_init_attr(env.clone(), name.clone()) || is_simple_ground_decl_ref(&env, &name) {
            return Ok(());
        }
        let DeclValueView::Code { code } = decl.view().value.view() else {
            return Ok(());
        };
        let base_name = self.to_c_name(m, &name)?;
        let sig = sig_of(decl).view();
        let ps = sig.params;
        if ps.is_empty() {
            self.emit("static ");
        } else {
            self.emit("LEAN_EXPORT ");
        }
        self.emit(to_c_type(sig.r#type));
        self.emit(" ");
        let boxed_args = |n: usize| n > closure_max_args() && is_boxed_name(&name);
        if ps.is_empty() {
            let init = self.to_c_init_name(m, &name)?;
            self.emit(&init);
            self.emit("(void)");
        } else {
            self.emit(&base_name);
            self.emit("(");
            let ps2 = params_without_void(ps);
            if boxed_args(ps2.len()) {
                self.emit("lean_object** _args");
            } else {
                for (i, p) in ps2.iter().enumerate() {
                    if i > 0 {
                        self.emit(", ");
                    }
                    self.emit(to_c_type(p.r#type()));
                    self.emit(" ");
                    let v = self.var_name(p.binder_name());
                    self.emit(&v);
                }
            }
            self.emit(")");
        }
        self.emit_ln("{");
        if boxed_args(ps.len()) {
            for (i, p) in ps.iter().enumerate() {
                self.emit("lean_object* ");
                let v = self.var_name(p.binder_name());
                self.emit(&v);
                let s = format!(" = _args[{i}];");
                self.emit_ln(&s);
            }
        }
        self.emit_ln("_start:");
        let saved = (
            std::mem::replace(&mut self.curr_fn, name.clone()),
            std::mem::replace(&mut self.curr_params, ps.iter().cloned().collect()),
        );
        let r = self.emit_code(m, code);
        (self.curr_fn, self.curr_params) = saved;
        r?;
        self.emit_ln("}");
        Ok(())
    }

    /// `emitFns`.
    fn emit_fns(&mut self, m: &mut CompilerM<'_>) -> Res<()> {
        for decl in self.local_decls.clone() {
            let subst: lean_types::lean_std::data::hash_map::basic::HashMap<FVarId, Arg> =
                slean_rt::containers::hash_map::HashMapExt::empty();
            let decl = crate::compiler::lcnf::internalize::decl_internalize(
                m,
                Purity::Impure,
                decl,
                subst.into_obj(),
                true,
            )?;
            let r = lean_obj::except::try_catch(
                &mut (&mut *self, &mut *m),
                |(e, m)| e.emit_decl(m, &decl),
                |(_, m), err| {
                    let msg = crate::m!(
                        crate::env::exception::to_message_data(err),
                        "\ncompiling:\n",
                        decl_name(&decl).clone()
                    );
                    throw_error(&mut CompilerTrace(m), msg)
                },
            );
            r?;
        }
        Ok(())
    }

    /// `withErrRet`.
    fn with_err_ret(&mut self, io_res: &str) {
        self.emit("res = ");
        self.emit(io_res);
        self.emit_ln(";");
        self.emit_ln("if (lean_io_result_is_error(res)) return res;");
    }

    /// `emitMarkPersistent`.
    fn emit_mark_persistent(&mut self, m: &mut CompilerM<'_>, decl: &Decl) -> Res<()> {
        if expr_is_obj(sig_of(decl).r#type()) {
            let s = format!(
                "lean_mark_persistent({})",
                self.to_c_name(m, decl_name(decl))?
            );
            self.emit(&s);
            self.emit_ln(";");
        }
        Ok(())
    }

    /// `emitDeclInit`.
    fn emit_decl_init(&mut self, m: &mut CompilerM<'_>, decl: &Decl, is_builtin: bool) -> Res<()> {
        let env = env_of(m);
        let name = decl_name(decl).clone();
        if (is_builtin && is_io_unit_builtin_init_fn(env.clone(), name.clone()))
            || is_io_unit_init_fn(env.clone(), name.clone())
        {
            let s = format!("{}()", self.to_c_name(m, &name)?);
            self.with_err_ret(&s);
            self.emit_ln("lean_dec_ref(res);");
        } else if sig_of(decl).view().params.is_empty() {
            let builtin = if is_builtin {
                get_builtin_init_fn_name_for_q(env.clone(), name.clone())
                    .get()
                    .cloned()
            } else {
                None
            };
            let init_fn = builtin.or_else(|| {
                get_init_fn_name_for_q(env.clone(), name.clone())
                    .get()
                    .cloned()
            });
            if let Some(init_fn) = init_fn {
                let s = format!("{}()", self.to_c_name(m, &init_fn)?);
                self.with_err_ret(&s);
                let c = self.to_c_name(m, &name)?;
                self.emit(&c);
                let ty = sig_of(decl).r#type();
                if expr_is_scalar(ty) {
                    let l = format!(" = {}(lean_io_result_get_value(res));", unbox_op_name(ty));
                    self.emit_ln(&l);
                } else {
                    self.emit_ln(" = lean_io_result_get_value(res);");
                    self.emit_mark_persistent(m, decl)?;
                }
                self.emit_ln("lean_dec_ref(res);");
            } else if !(is_closed_term_name(env.clone(), &name)
                || is_simple_ground_decl_ref(&env, &name))
            {
                if self.computed_when_asked.contains(&name) {
                    let s = self.ask_for_constant(m, sig_of(decl).r#type(), &name)?;
                    self.emit_ln(&format!("{s};"));
                    return Ok(());
                }
                let c = self.to_c_name(m, &name)?;
                self.emit(&c);
                self.emit(" = ");
                let i = self.to_c_init_name(m, &name)?;
                self.emit(&i);
                self.emit_ln("();");
                self.emit_mark_persistent(m, decl)?;
            }
        }
        Ok(())
    }

    /// The initialization functions of the imports (`emitInitFn`'s and `emitLegacyInitFn`'s
    /// `filterMapM`), declared as they are found.
    fn import_init_fns(
        &mut self,
        m: &mut CompilerM<'_>,
        phases: Option<IRPhases>,
    ) -> Res<Vec<String>> {
        let env = env_of(m);
        let mut fns = Vec::new();
        for imp in crate::env::environment::header(&env).imports().iter() {
            if let Some(phases) = phases {
                if phases != IRPhases::All && imp.is_meta() != (phases == IRPhases::Comptime) {
                    continue;
                }
            }
            let Some(idx) = crate::env::environment::get_module_idx_q(&env, imp.module())
                .get()
                .cloned()
            else {
                return throw_error(
                    &mut CompilerTrace(m),
                    crate::core::rt::message::of_str("(internal) import without module index"),
                );
            };
            let pkg_q = environment_get_module_package_by_idx_q(&env, &idx);
            let fn_phases = match phases {
                None | Some(IRPhases::All) => IRPhases::All,
                Some(_) if imp.is_meta() => IRPhases::Runtime,
                Some(p) => p,
            };
            let f = mk_module_initialization_function_name(imp.module().clone(), &pkg_q, fn_phases)
                .as_str()
                .to_string();
            let l = format!("lean_object* {f}(uint8_t builtin);");
            self.emit_ln(&l);
            fns.push(f);
        }
        Ok(fns)
    }

    /// spec 023 FR120: the imported modules that the run-time initializer has to initialize beside the imports without `meta`: code that can run
    /// here reads a constant of theirs that nothing else sets. Lean's leaves them out: `meta import all` gives a module's code to what runs, too,
    /// and each such constant is zero in the program.
    fn modules_beside_the_imports(&self, m: &mut CompilerM<'_>) -> LArray<Name> {
        let env = env_of(m);
        let header = crate::env::environment::header(&env);
        if !header.is_module() || !header.imports().iter().any(|i| i.is_meta()) {
            return LArray::new();
        }
        let uses = self.local_decls.iter().map(|d| {
            let mut used = Vec::new();
            if let DeclValueView::Code { code } = d.view().value.view() {
                crate::compiler::lcnf::main_decls::let_const_names(code, &mut used);
            }
            lean_types::Prod::new(decl_name(d).clone(), LArray::from_vec(used))
        });
        let uses = LArray::from_vec(uses.collect());
        let opts = m.inner().ctx().to_cold().options().clone();
        slean_late_modules(&env, &opts, &uses)
    }

    /// `emitInitFn`.
    fn emit_init_fn(&mut self, m: &mut CompilerM<'_>, phases: IRPhases) -> Res<()> {
        let env = env_of(m);
        let imp_init_fns = self.import_init_fns(m, Some(phases))?;
        let mut late_init_fns = Vec::new();
        let mut uses_lean = uses_module_from(&env, LEAN.get());
        if phases == IRPhases::Runtime {
            for beside in self.modules_beside_the_imports(m).iter() {
                // (all of `Lean` is initialized at once)
                if crate::data::data::name::is_prefix_of(LEAN.get(), beside) {
                    uses_lean = true;
                    continue;
                }
                let pkg = crate::env::environment::get_module_idx_q(&env, beside);
                let pkg = pkg.get().map_or(lean_types::Option::none(), |idx| {
                    environment_get_module_package_by_idx_q(&env, idx)
                });
                let f = mk_module_initialization_function_name(beside.clone(), &pkg, phases);
                // (a link can leave the module out: `late_modules.rs` of slean-ir)
                self.emit_ln(&format!(
                    "lean_object* {}(uint8_t builtin) __attribute__((weak));",
                    f.as_str()
                ));
                late_init_fns.push(f.as_str().to_string());
            }
        }
        let lean_init_fn_q = if phases == IRPhases::Comptime {
            None
        } else if uses_lean && !crate::data::data::name::is_prefix_of(LEAN.get(), &self.mod_name) {
            Some("lean_initialize")
        } else {
            Some("lean_initialize_runtime_module")
        };
        if let Some(f) = lean_init_fn_q {
            let l = format!("void {f}();");
            self.emit_ln(&l);
        }
        let initialized = format!(
            "_G_{}initialized",
            mk_module_initialization_prefix(phases).as_str()
        );
        let l = format!("static bool {initialized} = false;");
        self.emit_ln(&l);
        let l = format!(
            "LEAN_EXPORT lean_object* {}(uint8_t builtin) {{",
            self.mod_init_fn(m, phases)
        );
        self.emit_ln(&l);
        self.emit_ln("lean_object * res;");
        let l = format!("if ({initialized}) return lean_io_result_mk_ok(lean_box(0));");
        self.emit_ln(&l);
        let l = format!("{initialized} = true;");
        self.emit_ln(&l);
        if let Some(f) = lean_init_fn_q {
            let l = format!("{f}();");
            self.emit_ln(&l);
        }
        for f in imp_init_fns {
            self.with_err_ret(&format!("{f}(builtin)"));
            self.emit_ln("lean_dec_ref(res);");
        }
        for f in late_init_fns {
            self.emit_ln(&format!("if ({f}) {{"));
            self.with_err_ret(&format!("{f}(builtin)"));
            self.emit_ln("lean_dec_ref(res);");
            self.emit_ln("}");
        }
        for decl in self.local_decls.clone() {
            if phases == IRPhases::All
                || (phases == IRPhases::Comptime)
                    == is_marked_meta(env.clone(), decl_name(&decl).clone())
            {
                self.emit_decl_init(m, &decl, phases != IRPhases::Comptime)?;
            }
        }
        self.emit_ln("return lean_io_result_mk_ok(lean_box(0));");
        self.emit_ln("}");
        Ok(())
    }

    /// `emitLegacyInitFn`: the initializer of modules before the phase split.
    fn emit_legacy_init_fn(&mut self, m: &mut CompilerM<'_>) -> Res<()> {
        let imp_init_fns = self.import_init_fns(m, None)?;
        let initialized = "_G_initialized";
        let l = format!("static bool {initialized} = false;");
        self.emit_ln(&l);
        let l = format!(
            "LEAN_EXPORT lean_object* {}(uint8_t builtin) {{",
            self.mod_init_fn(m, IRPhases::All)
        );
        self.emit_ln(&l);
        self.emit_ln("lean_object * res;");
        let l = format!("if ({initialized}) return lean_io_result_mk_ok(lean_box(0));");
        self.emit_ln(&l);
        let l = format!("{initialized} = true;");
        self.emit_ln(&l);
        for f in imp_init_fns {
            self.with_err_ret(&format!("{f}(builtin)"));
            self.emit_ln("lean_dec_ref(res);");
        }
        let r = format!("{}(builtin)", self.mod_init_fn(m, IRPhases::Runtime));
        self.with_err_ret(&r);
        self.emit_ln("lean_dec_ref(res);");
        let c = format!("{}(builtin)", self.mod_init_fn(m, IRPhases::Comptime));
        self.with_err_ret(&c);
        self.emit_ln("lean_dec_ref(res);");
        let l = format!("return {}(builtin);", self.mod_init_fn(m, IRPhases::All));
        self.emit_ln(&l);
        self.emit_ln("}");
        Ok(())
    }

    /// `emitMainFnIfNeeded`.
    fn emit_main_fn_if_needed(&mut self, m: &mut CompilerM<'_>) -> Res<()> {
        let Some(decl) = self
            .local_decls
            .iter()
            .find(|d| decl_name(d) == MAIN.get())
            .cloned()
        else {
            return Ok(());
        };
        // `emitMainFn`.
        if !matches!(decl.view().value.view(), DeclValueView::Code { .. }) {
            return throw_error(
                &mut CompilerTrace(m),
                crate::core::rt::message::of_str("Expected Lean function declaration as `main`"),
            );
        }
        let n = sig_of(&decl).view().params.len();
        if n != 1 && n != 2 {
            return throw_error(
                &mut CompilerTrace(m),
                crate::core::rt::message::of_str(
                    "invalid main function, incorrect arity when generating code",
                ),
            );
        }
        let env = env_of(m);
        // v4.33: `main` initializes the runtime (`lean_initialize` when the program uses the `Lean`
        // package); v4.34 on, each module's initializer does.
        let uses_lean_api = uses_module_from(&env, LEAN.get());
        let (_init_decl, _init_call) = if uses_lean_api {
            ("void lean_initialize();", "  lean_initialize();")
        } else {
            (
                "void lean_initialize_runtime_module();",
                "  lean_initialize_runtime_module();",
            )
        };
        self.emit_ln("char ** lean_setup_args(int argc, char ** argv);");
        for l in [
            "#if defined(WIN32) || defined(_WIN32)",
            "#include <windows.h>",
            "#endif",
            "lean_object* run_main(int argc, char ** argv) {",
        ] {
            self.emit_ln(l);
        }
        if n == 2 {
            for l in [
                "    lean_object* in = lean_box(0);",
                "    int i = argc;",
                "    while (i > 1) {",
                "      lean_object* n;",
                "      i--;",
                "      n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); lean_ctor_set(n, 1, in);",
                "      in = n;",
                "    }",
            ] {
                self.emit_ln(l);
            }
            let l = format!("    return {LEAN_MAIN_FN}(in);");
            self.emit_ln(&l);
        } else {
            let l = format!("    return {LEAN_MAIN_FN}();");
            self.emit_ln(&l);
        }
        let phases = if crate::env::environment::header(&env).is_module() {
            IRPhases::Runtime
        } else {
            IRPhases::All
        };
        let res_line = format!("  res = {}(1 /* builtin */);", self.mod_init_fn(m, phases));
        for l in [
            "}",
            "int main(int argc, char ** argv) {",
            "#if defined(WIN32) || defined(_WIN32)",
            "  SetErrorMode(SEM_FAILCRITICALERRORS);",
            "  SetConsoleOutputCP(CP_UTF8);",
            "#endif",
            "  lean_object* res;",
            "  argv = lean_setup_args(argc, argv);",
        ] {
            self.emit_ln(l);
        }
        for l in [
            res_line.as_str(),
            "  lean_io_mark_end_initialization();",
            "  if (lean_io_result_is_ok(res)) {",
            "    lean_dec_ref(res);",
            "    lean_init_task_manager();",
            "    res = lean_run_main(&run_main, argc, argv);",
            "  }",
        ] {
            self.emit_ln(l);
        }
        // `IO _`: either `UInt32` or `(P)Unit`.
        let has_exit_code = main_returns_uint32(&env);
        let ret_line = format!(
            "    int ret = {}",
            if has_exit_code {
                "lean_unbox_uint32(lean_io_result_get_value(res));"
            } else {
                "0;"
            }
        );
        for l in [
            "  lean_finalize_task_manager();",
            "  if (lean_io_result_is_ok(res)) {",
            &ret_line,
            "    lean_dec_ref(res);",
            "    return ret;",
            "  } else {",
            "    lean_io_result_show_error(res);",
            "    lean_dec_ref(res);",
            "    return 1;",
            "  }",
        ] {
            self.emit_ln(l);
        }
        self.emit_ln("}");
        Ok(())
    }

    /// `main` (of `EmitM`).
    fn main(&mut self, m: &mut CompilerM<'_>) -> Res<()> {
        self.emit_file_header(m);
        self.emit_fn_decls(m)?;
        self.emit_fns(m)?;
        if crate::env::environment::header(&env_of(m)).is_module() {
            self.emit_init_fn(m, IRPhases::Runtime)?;
            self.emit_init_fn(m, IRPhases::Comptime)?;
            self.emit_legacy_init_fn(m)?;
        } else {
            self.emit_init_fn(m, IRPhases::All)?;
        }
        self.emit_main_fn_if_needed(m)?;
        // `emitFileFooter`.
        for l in ["#ifdef __cplusplus", "}", "#endif"] {
            self.emit_ln(l);
        }
        Ok(())
    }
}

/// `(env.find? `main).get!.type.getForallBody.appArg!.isConstOf ``UInt32`.
fn main_returns_uint32(env: &LeanEnvironment) -> bool {
    use lean_types::lean::expr::ExprView;
    let Some(ci) = crate::env::environment::find_q(env.clone(), MAIN.get().clone(), true)
        .get()
        .cloned()
    else {
        crate::compiler_ir::panic_at(
            Obj::boxed(0),
            "Option.get!",
            "Init.Data.Option.BasicAux",
            22,
            14,
            "value is none",
        );
        return false;
    };
    let mut t = crate::data::vocab::declaration::ci_type(&ci);
    while let ExprView::ForallE { body, .. } = t.view() {
        let b = body.clone();
        t = b;
    }
    match t.view() {
        ExprView::App { arg, .. } => matches!(arg.view(), ExprView::Const { decl_name, .. }
            if matches!(decl_name.view(), NameView::Str { pre, str }
                if matches!(pre.view(), NameView::Anonymous) && str.as_str() == "UInt32")),
        _ => false,
    }
}

/// `Lean.Compiler.LCNF.emitCForDecls`: the C code of `decls` and what they use.
pub fn emit_c_for_decls(m: &mut CoreM<'_>, mod_name: Name, decls: &LArray<Name>) -> Res<LString> {
    let names: Vec<Name> = decls.iter().cloned().collect();
    let (local_decls, other_module_decls) = collect_used_decls_rs(m, &names)?;
    let env = m.env();
    let index_map = crate::compiler::lcnf::phase_ext::get_impure_decl_indices(env, decls);
    // `qsort (fun l r => indexMap[l.name]! < indexMap[r.name]!)`: each declaration's index looked up
    // once, not twice per comparison; a missing one is still `get!`'s panic at every comparison
    // that reads it, left operand first, as Lean evaluates it.
    let mut keyed: Vec<(Option<Nat>, Decl)> = {
        use slean_rt::containers::hash_map::HashMapExt;
        local_decls
            .into_iter()
            .map(|d| (index_map.get(decl_name(&d)).cloned(), d))
            .collect()
    };
    let index = |i: &Option<Nat>| -> Nat {
        match i {
            Some(i) => i.clone(),
            None => crate::compiler_ir::hash_map_get_bang_missing(Nat::small(0)),
        }
    };
    slean_base::sort::qsort(
        &mut keyed,
        |l: &(Option<Nat>, Decl), r: &(Option<Nat>, Decl)| match (&l.0, &r.0) {
            (Some(a), Some(b)) => a < b,
            _ => index(&l.0) < index(&r.0),
        },
    );
    let local_decls: Vec<Decl> = keyed.into_iter().map(|(_, d)| d).collect();
    let opts = m.ctx().to_cold().options().clone();
    let ctx = lean_types::lean::compiler::lcnf::compiler_m::Context::mk(
        lean_types::lean::compiler::lcnf::compiler_m::Phase::Impure,
        crate::compiler::lcnf::config_options::entries::to_config_options(&opts),
    );
    let st = lean_types::lean::compiler::lcnf::compiler_m::State::mk(
        crate::lean_globals::lean::compiler::lcnf::l_ctx::DEFAULT
            .get()
            .clone(),
        Nat::small(1),
    );
    let env = m.env();
    let is_computed = |d: &Decl| {
        let n = decl_name(d);
        sig_of(d).view().params.is_empty()
            && !has_init_attr(env.clone(), n.clone())
            && !is_closed_term_name(env.clone(), n)
            && !is_simple_ground_decl_ref(&env, n)
    };
    let is_meta = |n: &Name| {
        crate::env::environment::header(&env).is_module() && is_marked_meta(env.clone(), n.clone())
    };
    let computed_when_asked = read_too_early(&local_decls, is_meta, is_computed);
    let mut e = Emit {
        local_decls,
        computed_when_asked,
        other_module_decls,
        mod_name,
        curr_fn: Name::anonymous(),
        curr_params: Vec::new(),
        buf: String::new(),
        var_mangle_cache: HashMap::default(),
        fun_mangle_cache: HashMap::default(),
        fun_init_mangle_cache: HashMap::default(),
    };
    let (r, _) = {
        use lean_obj::monad::MonadHandle;
        lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |cm| e.main(&mut cm.reborrow()))
    };
    r?;
    Ok(LString::new(&e.buf))
}

/// `Lean.Compiler.LCNF.emitC`: the C code of the current module.
pub fn emit_c(m: &mut CoreM<'_>, mod_name: Name) -> Res<LString> {
    let decls = crate::compiler::lcnf::phase_ext::get_local_impure_decls(m)?;
    emit_c_for_decls(m, mod_name, &decls)
}

/// `Lean.Compiler.LCNF.quoteString`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.EmitC.0.Lean.Compiler.LCNF.quoteString",
    boxed
)]
pub fn quote_string_entry(s: &LString) -> LString {
    LString::new(&quote_string(s.as_str()))
}
