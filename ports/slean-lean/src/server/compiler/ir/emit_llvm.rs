//! Port of `Lean.Compiler.IR.EmitLLVM` (`src/Lean/Compiler/IR/EmitLLVM.lean`): the LLVM backend's
//! IR-to-LLVM emitter, `emitLLVM` (`lean_ir_emit_llvm`), over the `Lean.Compiler.IR.LLVMBindings`
//! externs (`lean_llvm_*`; a toolchain built without LLVM traps in them). The monad
//! `M := StateRefT State (ReaderT Context (ExceptT String IO))` is [`M`]: the context's fields and
//! the state's maps (variable slots, join-point blocks) as Rust data, `throw` as `Err(String)`.

use crate::compiler_ir::compiler::ir::llvm_natives as llvm;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::ir::basic::{
    Alt, AltApi as _, AltView, Arg, ArgView, CtorInfo, CtorInfoApi as _, Decl, DeclView, Expr,
    ExprView, FnBody, FnBodyView, IRType, IRTypeView, JoinPointId, LitVal, LitValView, Param,
    ParamApi as _, VarId,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::prelude::*;
use std::collections::HashMap;

type LLVMValue = usize;
type LLVMType = usize;
type LLVMBasicBlock = usize;
type LLVMBuilder = usize;
type LLVMModule = usize;

/// `M`'s failures: `throw` (an `Error := String`).
type R<T> = Result<T, String>;

/// `leanMainFn`.
#[lean_obj::lean_export("Lean.IR.leanMainFn", module = "Lean.Compiler.IR.EmitLLVM")]
pub fn lean_main_fn() -> LString {
    LString::new("_lean_main")
}

fn nat_u64(n: &Nat) -> u64 {
    // `UInt64.ofNat n`: `n` modulo 2⁶⁴ (a big number's lowest limb).
    n.to_u64()
        .unwrap_or_else(|| n.limbs().and_then(|l| l.first().copied()).unwrap_or(0))
}

fn nat_usize(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |v| v as usize)
}

fn idx(n: &Obj) -> u64 {
    // A `VarId`/`JoinPointId` is its index.
    Nat::cast_ref(n).to_u64().unwrap_or(u64::MAX)
}

fn var_idx(x: &VarId) -> u64 {
    idx(x.as_obj())
}

fn jp_idx(j: &JoinPointId) -> u64 {
    idx(j.as_obj())
}

/// `toString x` of a variable: `x_<idx>`.
fn var_str(x: &VarId) -> String {
    format!("x_{}", Nat::cast_ref(x.as_obj()))
}

/// `toString j` of a join point: `block_<idx>`.
fn jp_str(j: &JoinPointId) -> String {
    format!("block_{}", Nat::cast_ref(j.as_obj()))
}

fn ir_type_str(t: &IRType) -> String {
    let inst = crate::lean_globals::lean::compiler::ir::format::INST_TO_STRING_IR_TYPE.get();
    LString::from_obj(
        lean_obj::closure::Closure::cast_ref(inst.as_obj()).apply1(t.clone().into_obj()),
    )
    .as_str()
    .to_owned()
}

fn expr_str(e: &Expr) -> String {
    let inst = crate::lean_globals::lean::compiler::ir::format::INST_TO_STRING_EXPR.get();
    LString::from_obj(
        lean_obj::closure::Closure::cast_ref(inst.as_obj()).apply1(e.clone().into_obj()),
    )
    .as_str()
    .to_owned()
}

fn decl_str(d: &Decl) -> String {
    let inst = crate::lean_globals::lean::compiler::ir::format::INST_TO_STRING_DECL.get();
    LString::from_obj(
        lean_obj::closure::Closure::cast_ref(inst.as_obj()).apply1(d.clone().into_obj()),
    )
    .as_str()
    .to_owned()
}

fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_owned()
}

fn handles(vs: &[usize]) -> LArray<lean_types::Boxed<usize>> {
    LArray::from_vec(
        vs.iter()
            .map(|v| lean_types::Boxed::<usize>::new(*v))
            .collect(),
    )
}

/// `IRType.isScalar`.
fn is_scalar(t: &IRType) -> bool {
    matches!(
        t.view(),
        IRTypeView::Float
            | IRTypeView::Float32
            | IRTypeView::Uint8
            | IRTypeView::Uint16
            | IRTypeView::Uint32
            | IRTypeView::Uint64
            | IRTypeView::Usize
    )
}

// ## `namespace LLVM`

/// `LLVM.size_tType ctx`: `i64`.
#[lean_obj::lean_export("Lean.IR.LLVM.size_tType", world, boxed, types(ret = "usize"))]
pub fn size_t_type(llvmctx: usize) -> LLVMType {
    crate::compiler_ir::compiler::ir::llvm_bindings::i64_type(llvmctx)
}

/// `LLVM.unsignedType ctx`: `i32`.
#[lean_obj::lean_export("Lean.IR.LLVM.unsignedType", world, boxed, types(ret = "usize"))]
pub fn unsigned_type(llvmctx: usize) -> LLVMType {
    crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(llvmctx)
}

/// `LLVM.getOrAddFunction m name type`: the module's function `name`, else a new one (with
/// `probe-stack=inline-asm`, as clang's `-fstack-clash-protection`).
#[lean_obj::lean_export(
    "Lean.IR.LLVM.getOrAddFunction",
    world,
    boxed,
    types(x1 = "usize", x3 = "usize", ret = "usize")
)]
pub fn get_or_add_function(
    llvmctx: usize,
    m: LLVMModule,
    name: &LString,
    ty: LLVMType,
) -> LLVMValue {
    let n = name.clone();
    match llvm::get_named_function(llvmctx, m, &n).get() {
        Some(f) => f.get(),
        None => {
            let f = llvm::add_function(llvmctx, m, &n, ty);
            let attr = llvm::create_string_attribute(
                llvmctx,
                LString::new("probe-stack"),
                LString::new("inline-asm"),
            );
            // `LLVM.AttributeIndex.function` (`~0`).
            llvm::add_attribute_at_index(llvmctx, f, u64::MAX, attr);
            f
        }
    }
}

/// `LLVM.getOrAddGlobal m name type`.
#[lean_obj::lean_export(
    "Lean.IR.LLVM.getOrAddGlobal",
    world,
    boxed,
    types(x1 = "usize", x3 = "usize", ret = "usize")
)]
pub fn get_or_add_global(llvmctx: usize, m: LLVMModule, name: &LString, ty: LLVMType) -> LLVMValue {
    let n = name.clone();
    match llvm::get_named_global(llvmctx, m, &n).get() {
        Some(g) => g.get(),
        None => llvm::add_global(llvmctx, m, &n, ty),
    }
}

// ## `namespace EmitLLVM`

/// `RefcountKind`.
#[derive(Clone, Copy)]
pub enum RefcountKind {
    Inc,
    Dec,
}

/// `instToStringRefcountKind`.
fn refcount_kind_to_string(k: RefcountKind) -> &'static str {
    match k {
        RefcountKind::Inc => "inc",
        RefcountKind::Dec => "dec",
    }
}

/// `ShouldForwardControlFlow`.
#[derive(Clone, Copy, PartialEq)]
pub enum ShouldForwardControlFlow {
    Yes,
    No,
}

/// `M llvmctx`: `Context` (the environment, the module name, the join points' parameters, the
/// function being emitted and its parameters, the LLVM module) and `State` (each variable's type
/// and slot, each join point's block).
pub struct M {
    llvmctx: usize,
    env: LeanEnvironment,
    mod_name: Name,
    jp_map: HashMap<u64, LArray<Param>>,
    main_fn: Name,
    main_params: LArray<Param>,
    llvmmodule: LLVMModule,
    var2val: HashMap<u64, (LLVMType, LLVMValue)>,
    jp2bb: HashMap<u64, LLVMBasicBlock>,
}

/// `instInhabitedM`: `default := throw "Error: inhabitant"` (an `M` action: state reference,
/// context, world).
#[lean_obj::lean_export("Lean.IR.EmitLLVM.instInhabitedM", erased = [1], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_inhabited_m(_llvmctx: usize) -> lean_types::init::prelude::Inhabited<Obj> {
    use lean_types::init::prelude::{Except, ExceptApi as _};
    let act = crate::server::support::closure_fn(3, |_| {
        lean_obj::closure::est_out(Ok(Except::<LString, Obj>::error(LString::new(
            "Error: inhabitant",
        ))
        .into_obj()))
    });
    Value::from_obj(act.into_obj())
}

const INT_PREDICATE_NE: u64 = 33;
const INT_PREDICATE_UGT: u64 = 34;
const VISIBILITY_HIDDEN: u64 = 1;
const DLL_STORAGE_CLASS_EXPORT: u64 = 2;
const LINKAGE_INTERNAL: u64 = 8;

impl M {
    fn void_ptr(&self) -> LLVMType {
        crate::compiler_ir::compiler::ir::llvm_bindings::void_ptr_type(self.llvmctx)
    }

    /// `addVarToState x v ty`.
    pub fn add_var_to_state(&mut self, x: &VarId, v: LLVMValue, ty: LLVMType) {
        self.var2val.insert(var_idx(x), (ty, v));
    }

    /// `addJpToState jp bb`.
    pub fn add_jp_to_state(&mut self, jp: &JoinPointId, bb: LLVMBasicBlock) {
        self.jp2bb.insert(jp_idx(jp), bb);
    }

    /// `emitJp jp`: the join point's block.
    pub fn emit_jp(&self, jp: &JoinPointId) -> R<LLVMBasicBlock> {
        match self.jp2bb.get(&jp_idx(jp)) {
            Some(bb) => Ok(*bb),
            None => Err(format!("unable to find join point {}", jp_str(jp))),
        }
    }

    /// `getLLVMModule`.
    pub fn get_llvm_module(&self) -> LLVMModule {
        self.llvmmodule
    }

    /// `getEnv`.
    pub fn get_env(&self) -> LeanEnvironment {
        self.env.clone()
    }

    /// `getModName`.
    pub fn get_mod_name(&self) -> Name {
        self.mod_name.clone()
    }

    /// `getDecl n`.
    pub fn get_decl(&self, n: &Name) -> R<Decl> {
        match crate::compiler_ir::compiler::ir::compiler_m::find_env_decl(
            self.env.clone(),
            n.clone(),
        )
        .get()
        {
            Some(d) => Ok(d.clone()),
            None => Err(format!("unknown declaration {}", name_str(n))),
        }
    }

    /// `constInt8 n`.
    pub fn const_int8(&self, n: u64) -> LLVMValue {
        crate::compiler_ir::compiler::ir::llvm_bindings::const_int8(self.llvmctx, n, false)
    }

    /// `constInt64 n`.
    pub fn const_int64(&self, n: u64) -> LLVMValue {
        crate::compiler_ir::compiler::ir::llvm_bindings::const_int64(self.llvmctx, n, false)
    }

    /// `constIntSizeT n`.
    pub fn const_int_size_t(&self, n: u64) -> LLVMValue {
        crate::compiler_ir::compiler::ir::llvm_bindings::const_int_size_t(self.llvmctx, n, false)
    }

    /// `constIntUnsigned n`.
    pub fn const_int_unsigned(&self, n: u64) -> LLVMValue {
        crate::compiler_ir::compiler::ir::llvm_bindings::const_int_unsigned(self.llvmctx, n, false)
    }

    /// `getOrCreateFunctionPrototype mod retty name args`.
    pub fn get_or_create_function_prototype(
        &self,
        m: LLVMModule,
        retty: LLVMType,
        name: &str,
        args: &[LLVMType],
    ) -> LLVMValue {
        let fnty = llvm::function_type(self.llvmctx, retty, &handles(args), false);
        get_or_add_function(self.llvmctx, m, &LString::new(name), fnty)
    }

    /// A call of the runtime function `name : argtys → retty` (the prototype added if missing).
    fn call_runtime(
        &self,
        builder: LLVMBuilder,
        retty: LLVMType,
        name: &str,
        argtys: &[LLVMType],
        args: &[LLVMValue],
        ret_name: &str,
    ) -> LLVMValue {
        let f = self.get_or_create_function_prototype(self.get_llvm_module(), retty, name, argtys);
        let fnty = llvm::function_type(self.llvmctx, retty, &handles(argtys), false);
        llvm::build_call2(
            self.llvmctx,
            builder,
            fnty,
            f,
            &handles(args),
            LString::new(ret_name),
        )
    }

    /// `callLeanBox builder arg name`.
    pub fn call_lean_box(&self, builder: LLVMBuilder, arg: LLVMValue, name: &str) -> LLVMValue {
        self.call_runtime(
            builder,
            self.void_ptr(),
            "lean_box",
            &[size_t_type(self.llvmctx)],
            &[arg],
            name,
        )
    }

    /// `callLeanMarkPersistentFn builder arg`.
    pub fn call_lean_mark_persistent_fn(&self, builder: LLVMBuilder, arg: LLVMValue) {
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_mark_persistent",
            &[self.void_ptr()],
            &[arg],
            "",
        );
    }

    /// `callLeanRefcountFn builder kind checkRef? arg delta`: `lean_{inc,dec}{,_ref}{,_n}`.
    pub fn call_lean_refcount_fn(
        &self,
        builder: LLVMBuilder,
        kind: RefcountKind,
        check_ref: bool,
        arg: LLVMValue,
        delta: Option<LLVMValue>,
    ) {
        let fn_name = format!(
            "lean_{}{}{}",
            refcount_kind_to_string(kind),
            if check_ref { "" } else { "_ref" },
            if delta.is_none() { "" } else { "_n" }
        );
        let retty = llvm::void_type_in_context(self.llvmctx);
        let argtys: Vec<LLVMType> = if delta.is_none() {
            vec![self.void_ptr()]
        } else {
            vec![self.void_ptr(), size_t_type(self.llvmctx)]
        };
        match delta {
            None => self.call_runtime(builder, retty, &fn_name, &argtys, &[arg], ""),
            Some(n) => self.call_runtime(builder, retty, &fn_name, &argtys, &[arg, n], ""),
        };
    }

    /// `callLeanDecRef builder res`.
    pub fn call_lean_dec_ref(&self, builder: LLVMBuilder, res: LLVMValue) {
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_dec_ref",
            &[crate::compiler_ir::compiler::ir::llvm_bindings::i8_ptr_type(self.llvmctx)],
            &[res],
            "",
        );
    }

    /// `callLeanUnsignedToNatFn builder n name`.
    pub fn call_lean_unsigned_to_nat_fn(
        &self,
        builder: LLVMBuilder,
        n: &Nat,
        name: &str,
    ) -> LLVMValue {
        let m = self.get_llvm_module();
        let argtys = [crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(
            self.llvmctx,
        )];
        let retty = self.void_ptr();
        let f = self.get_or_create_function_prototype(m, retty, "lean_unsigned_to_nat", &argtys);
        let fnty = llvm::function_type(self.llvmctx, retty, &handles(&argtys), false);
        let nv = self.const_int_unsigned(nat_u64(n));
        llvm::build_call2(
            self.llvmctx,
            builder,
            fnty,
            f,
            &handles(&[nv]),
            LString::new(name),
        )
    }

    /// `callLeanMkStringUncheckedFn builder strPtr nBytes nChars name`.
    pub fn call_lean_mk_string_unchecked_fn(
        &self,
        builder: LLVMBuilder,
        str_ptr: LLVMValue,
        n_bytes: LLVMValue,
        n_chars: LLVMValue,
        name: &str,
    ) -> LLVMValue {
        let st = size_t_type(self.llvmctx);
        self.call_runtime(
            builder,
            self.void_ptr(),
            "lean_mk_string_unchecked",
            &[self.void_ptr(), st, st],
            &[str_ptr, n_bytes, n_chars],
            name,
        )
    }

    /// `callLeanMkString builder strPtr name`.
    pub fn call_lean_mk_string(
        &self,
        builder: LLVMBuilder,
        str_ptr: LLVMValue,
        name: &str,
    ) -> LLVMValue {
        self.call_runtime(
            builder,
            self.void_ptr(),
            "lean_mk_string",
            &[self.void_ptr()],
            &[str_ptr],
            name,
        )
    }

    /// `callLeanCStrToNatFn builder n name`.
    pub fn call_lean_cstr_to_nat_fn(&self, builder: LLVMBuilder, n: &Nat, name: &str) -> LLVMValue {
        let retty = self.void_ptr();
        let argtys = [self.void_ptr()];
        let f = self.get_or_create_function_prototype(
            self.get_llvm_module(),
            retty,
            "lean_cstr_to_nat",
            &argtys,
        );
        let fnty = llvm::function_type(self.llvmctx, retty, &handles(&argtys), false);
        let s = llvm::build_global_string(
            self.llvmctx,
            builder,
            &LString::new(&n.to_string()),
            LString::new(""),
        );
        llvm::build_call2(
            self.llvmctx,
            builder,
            fnty,
            f,
            &handles(&[s]),
            LString::new(name),
        )
    }

    /// `callLeanIOMkWorld builder`.
    pub fn call_lean_io_mk_world(&self, builder: LLVMBuilder) -> LLVMValue {
        self.call_runtime(
            builder,
            self.void_ptr(),
            "lean_io_mk_world",
            &[],
            &[],
            "mk_io_out",
        )
    }

    /// `callLeanIOResultIsError builder arg name`.
    pub fn call_lean_io_result_is_error(
        &self,
        builder: LLVMBuilder,
        arg: LLVMValue,
        name: &str,
    ) -> LLVMValue {
        self.call_runtime(
            builder,
            crate::compiler_ir::compiler::ir::llvm_bindings::i1_type(self.llvmctx),
            "lean_io_result_is_error",
            &[self.void_ptr()],
            &[arg],
            name,
        )
    }

    /// `callLeanAllocCtor builder tag num_objs scalar_sz name`.
    pub fn call_lean_alloc_ctor(
        &self,
        builder: LLVMBuilder,
        tag: u64,
        num_objs: u64,
        scalar_sz: u64,
        name: &str,
    ) -> LLVMValue {
        let i32 = crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(self.llvmctx);
        let retty = self.void_ptr();
        let argtys = [i32, i32, i32];
        let f = self.get_or_create_function_prototype(
            self.get_llvm_module(),
            retty,
            "lean_alloc_ctor",
            &argtys,
        );
        let fnty = llvm::function_type(self.llvmctx, retty, &handles(&argtys), false);
        let tag = self.const_int_unsigned(tag);
        let num_objs = self.const_int_unsigned(num_objs);
        let scalar_sz = self.const_int_unsigned(scalar_sz);
        llvm::build_call2(
            self.llvmctx,
            builder,
            fnty,
            f,
            &handles(&[tag, num_objs, scalar_sz]),
            LString::new(name),
        )
    }

    /// `callLeanCtorSet builder o i v`.
    pub fn call_lean_ctor_set(
        &self,
        builder: LLVMBuilder,
        o: LLVMValue,
        i: LLVMValue,
        v: LLVMValue,
    ) {
        let voidptr = self.void_ptr();
        let unsigned = unsigned_type(self.llvmctx);
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_ctor_set",
            &[voidptr, unsigned, voidptr],
            &[o, i, v],
            "",
        );
    }

    /// `callLeanIOResultMKOk builder v name`.
    pub fn call_lean_io_result_mk_ok(
        &self,
        builder: LLVMBuilder,
        v: LLVMValue,
        name: &str,
    ) -> LLVMValue {
        let voidptr = self.void_ptr();
        self.call_runtime(
            builder,
            voidptr,
            "lean_io_result_mk_ok",
            &[voidptr],
            &[v],
            name,
        )
    }

    /// `callLeanAllocClosureFn builder f arity nys retName`.
    pub fn call_lean_alloc_closure_fn(
        &self,
        builder: LLVMBuilder,
        f: LLVMValue,
        arity: LLVMValue,
        nys: LLVMValue,
        ret_name: &str,
    ) -> LLVMValue {
        let u = unsigned_type(self.llvmctx);
        self.call_runtime(
            builder,
            self.void_ptr(),
            "lean_alloc_closure",
            &[self.void_ptr(), u, u],
            &[f, arity, nys],
            ret_name,
        )
    }

    /// `callLeanClosureSetFn builder closure ix arg retName`.
    pub fn call_lean_closure_set_fn(
        &self,
        builder: LLVMBuilder,
        closure: LLVMValue,
        ix: LLVMValue,
        arg: LLVMValue,
        ret_name: &str,
    ) {
        let u = unsigned_type(self.llvmctx);
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_closure_set",
            &[self.void_ptr(), u, self.void_ptr()],
            &[closure, ix, arg],
            ret_name,
        );
    }

    /// `callLeanObjTag builder closure retName`: the tag, sign-extended or truncated to `i64`.
    pub fn call_lean_obj_tag(
        &self,
        builder: LLVMBuilder,
        closure: LLVMValue,
        ret_name: &str,
    ) -> LLVMValue {
        let out = self.call_runtime(
            builder,
            crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(self.llvmctx),
            "lean_obj_tag",
            &[self.void_ptr()],
            &[closure],
            ret_name,
        );
        llvm::build_sext_or_trunc(
            self.llvmctx,
            builder,
            out,
            crate::compiler_ir::compiler::ir::llvm_bindings::i64_type(self.llvmctx),
            LString::new(""),
        )
    }

    /// `callLeanIOResultGetValue builder v name`.
    pub fn call_lean_io_result_get_value(
        &self,
        builder: LLVMBuilder,
        v: LLVMValue,
        name: &str,
    ) -> LLVMValue {
        self.call_runtime(
            builder,
            self.void_ptr(),
            "lean_io_result_get_value",
            &[self.void_ptr()],
            &[v],
            name,
        )
    }

    /// `callLeanCtorRelease builder closure i retName`.
    pub fn call_lean_ctor_release(
        &self,
        builder: LLVMBuilder,
        closure: LLVMValue,
        i: LLVMValue,
        ret_name: &str,
    ) {
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_ctor_release",
            &[self.void_ptr(), unsigned_type(self.llvmctx)],
            &[closure, i],
            ret_name,
        );
    }

    /// `callLeanCtorSetTag builder closure i retName`.
    pub fn call_lean_ctor_set_tag(
        &self,
        builder: LLVMBuilder,
        closure: LLVMValue,
        i: LLVMValue,
        ret_name: &str,
    ) {
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_ctor_set_tag",
            &[
                self.void_ptr(),
                crate::compiler_ir::compiler::ir::llvm_bindings::i8_type(self.llvmctx),
            ],
            &[closure, i],
            ret_name,
        );
    }

    /// `toLLVMType t`. A structure or union type panics (`panic! "not implemented yet"`), and `M`'s
    /// `Inhabited` default then throws.
    pub fn to_llvm_type(&self, t: &IRType) -> R<LLVMType> {
        let c = self.llvmctx;
        let panic = |line: u32| -> R<LLVMType> {
            let msg = format!(
                "PANIC at Lean.IR.EmitLLVM.toLLVMType Lean.Compiler.IR.EmitLLVM:{line}:25: not implemented yet"
            );
            let _: Obj = lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0)),
                LString::new(&msg),
            );
            Err("Error: inhabitant".to_string())
        };
        Ok(match t.view() {
            IRTypeView::Float => llvm::double_type_in_context(c),
            IRTypeView::Float32 => llvm::float_type_in_context(c),
            IRTypeView::Uint8 => llvm::int_type_in_context(c, 8),
            IRTypeView::Uint16 => llvm::int_type_in_context(c, 16),
            IRTypeView::Uint32 => llvm::int_type_in_context(c, 32),
            IRTypeView::Uint64 => llvm::int_type_in_context(c, 64),
            IRTypeView::Usize => size_t_type(c),
            IRTypeView::Object
            | IRTypeView::Tagged
            | IRTypeView::Tobject
            | IRTypeView::Erased
            | IRTypeView::Void => llvm::pointer_type(
                c,
                crate::compiler_ir::compiler::ir::llvm_bindings::i8_type(c),
            ),
            IRTypeView::Struct { .. } => return panic(344),
            _ => return panic(345),
        })
    }

    /// `throwInvalidExportName n`.
    pub fn throw_invalid_export_name<T>(&self, n: &Name) -> R<T> {
        Err(format!("invalid export name {}", name_str(n)))
    }

    /// `toCName n`: the export name, else `_lean_main` for `main`, else the symbol stem.
    pub fn to_c_name(&self, n: &Name) -> R<String> {
        use lean_types::init::prelude::NameView;
        match crate::compiler_ir::compiler::export_attr::get_export_name_for_q(
            self.env.clone(),
            n.clone(),
        )
        .get()
        {
            Some(e) => match e.view() {
                NameView::Str { pre, str: s } if matches!(pre.view(), NameView::Anonymous) => {
                    Ok(s.as_str().to_owned())
                }
                _ => self.throw_invalid_export_name(n),
            },
            None => {
                if *n == Name::str(Name::anonymous(), LString::new("main")) {
                    Ok(lean_main_fn().as_str().to_owned())
                } else {
                    Ok(crate::compiler_ir::compiler::mod_pkg_ext::get_symbol_stem(
                        self.env.clone(),
                        n.clone(),
                    )
                    .as_str()
                    .to_owned())
                }
            }
        }
    }

    /// `toCInitName n`: `_init_` and the export name or the symbol stem.
    pub fn to_c_init_name(&self, n: &Name) -> R<String> {
        use lean_types::init::prelude::NameView;
        match crate::compiler_ir::compiler::export_attr::get_export_name_for_q(
            self.env.clone(),
            n.clone(),
        )
        .get()
        {
            Some(e) => match e.view() {
                NameView::Str { pre, str: s } if matches!(pre.view(), NameView::Anonymous) => {
                    Ok(format!("_init_{}", s.as_str()))
                }
                _ => self.throw_invalid_export_name(n),
            },
            None => Ok(format!(
                "_init_{}",
                crate::compiler_ir::compiler::mod_pkg_ext::get_symbol_stem(
                    self.env.clone(),
                    n.clone()
                )
                .as_str()
            )),
        }
    }
}

// ## LLVM control flow utilities

impl M {
    /// `builderGetInsertionFn builder`: the function being inserted into.
    pub fn builder_get_insertion_fn(&self, builder: LLVMBuilder) -> LLVMValue {
        let bb = llvm::get_insert_block(Obj::boxed(0), builder);
        llvm::get_basic_block_parent(self.llvmctx, bb)
    }

    /// `builderAppendBasicBlock builder name`.
    pub fn builder_append_basic_block(&self, builder: LLVMBuilder, name: &str) -> LLVMBasicBlock {
        let f = self.builder_get_insertion_fn(builder);
        llvm::append_basic_block_in_context(self.llvmctx, f, &LString::new(name))
    }

    /// `buildPrologueAlloca builder ty name`: an alloca at the start of the function's entry
    /// block (where mem2reg looks), the builder back at the end of its block.
    pub fn build_prologue_alloca(
        &self,
        builder: LLVMBuilder,
        ty: LLVMType,
        name: &str,
    ) -> R<LLVMValue> {
        let orig_bb = llvm::get_insert_block(Obj::boxed(0), builder);
        let f = self.builder_get_insertion_fn(builder);
        if llvm::count_basic_blocks(self.llvmctx, f) == 0 {
            return Err("Attempt to obtain first BB of function without BBs".to_string());
        }
        let entry_bb = llvm::get_entry_basic_block(self.llvmctx, f);
        match llvm::get_first_instruction(self.llvmctx, entry_bb).get() {
            Some(instr) => {
                llvm::position_builder_before(self.llvmctx, builder, instr.get());
            }
            None => {
                llvm::position_builder_at_end(Obj::boxed(0), builder, entry_bb);
            }
        }
        let alloca = llvm::build_alloca(self.llvmctx, builder, ty, LString::new(name));
        llvm::position_builder_at_end(Obj::boxed(0), builder, orig_bb);
        Ok(alloca)
    }

    /// `buildWhile_ builder name condcodegen bodycodegen`.
    pub fn build_while_(
        &mut self,
        builder: LLVMBuilder,
        name: &str,
        condcodegen: &mut dyn FnMut(&mut M, LLVMBuilder) -> R<LLVMValue>,
        bodycodegen: &mut dyn FnMut(&mut M, LLVMBuilder) -> R<()>,
    ) -> R<()> {
        let c = self.llvmctx;
        let f = self.builder_get_insertion_fn(builder);
        let headerbb =
            llvm::append_basic_block_in_context(c, f, &LString::new(&format!("{name}header")));
        llvm::build_br(c, builder, headerbb);
        let bodybb =
            llvm::append_basic_block_in_context(c, f, &LString::new(&format!("{name}body")));
        let mergebb =
            llvm::append_basic_block_in_context(c, f, &LString::new(&format!("{name}merge")));
        llvm::position_builder_at_end(Obj::boxed(0), builder, headerbb);
        let cond = condcodegen(self, builder)?;
        llvm::build_cond_br(c, builder, cond, bodybb, mergebb);
        llvm::position_builder_at_end(Obj::boxed(0), builder, bodybb);
        bodycodegen(self, builder)?;
        llvm::build_br(c, builder, headerbb);
        llvm::position_builder_at_end(Obj::boxed(0), builder, mergebb);
        Ok(())
    }

    /// `buildIfThen_ builder name brval thencodegen`: the builder ends at the merge block.
    pub fn build_if_then_(
        &mut self,
        builder: LLVMBuilder,
        name: &str,
        brval: LLVMValue,
        thencodegen: &mut dyn FnMut(&mut M, LLVMBuilder) -> R<ShouldForwardControlFlow>,
    ) -> R<()> {
        let c = self.llvmctx;
        let f = self.builder_get_insertion_fn(builder);
        let thenbb =
            llvm::append_basic_block_in_context(c, f, &LString::new(&format!("{name}Then")));
        let elsebb =
            llvm::append_basic_block_in_context(c, f, &LString::new(&format!("{name}Else")));
        let mergebb =
            llvm::append_basic_block_in_context(c, f, &LString::new(&format!("{name}Merge")));
        llvm::build_cond_br(c, builder, brval, thenbb, elsebb);
        llvm::position_builder_at_end(Obj::boxed(0), builder, thenbb);
        if thencodegen(self, builder)? == ShouldForwardControlFlow::Yes {
            llvm::build_br(c, builder, mergebb);
        }
        llvm::position_builder_at_end(Obj::boxed(0), builder, elsebb);
        llvm::build_br(c, builder, mergebb);
        llvm::position_builder_at_end(Obj::boxed(0), builder, mergebb);
        Ok(())
    }

    /// `buildIfThenElse_ builder name brval thencodegen elsecodegen`.
    pub fn build_if_then_else_(
        &mut self,
        builder: LLVMBuilder,
        name: &str,
        brval: LLVMValue,
        thencodegen: &mut dyn FnMut(&mut M, LLVMBuilder) -> R<ShouldForwardControlFlow>,
        elsecodegen: &mut dyn FnMut(&mut M, LLVMBuilder) -> R<ShouldForwardControlFlow>,
    ) -> R<()> {
        let c = self.llvmctx;
        let f = llvm::get_basic_block_parent(c, llvm::get_insert_block(Obj::boxed(0), builder));
        let thenbb =
            llvm::append_basic_block_in_context(c, f, &LString::new(&format!("{name}Then")));
        let elsebb =
            llvm::append_basic_block_in_context(c, f, &LString::new(&format!("{name}Else")));
        let mergebb =
            llvm::append_basic_block_in_context(c, f, &LString::new(&format!("{name}Merge")));
        llvm::build_cond_br(c, builder, brval, thenbb, elsebb);
        llvm::position_builder_at_end(Obj::boxed(0), builder, thenbb);
        if thencodegen(self, builder)? == ShouldForwardControlFlow::Yes {
            llvm::build_br(c, builder, mergebb);
        }
        llvm::position_builder_at_end(Obj::boxed(0), builder, elsebb);
        if elsecodegen(self, builder)? == ShouldForwardControlFlow::Yes {
            llvm::build_br(c, builder, mergebb);
        }
        llvm::position_builder_at_end(Obj::boxed(0), builder, mergebb);
        Ok(())
    }

    /// `buildLeanBoolTrue? builder b name`: `b ≠ 0` (Lean booleans are `i8`).
    pub fn build_lean_bool_true_q(
        &self,
        builder: LLVMBuilder,
        b: LLVMValue,
        name: &str,
    ) -> LLVMValue {
        let zero = self.const_int8(0);
        llvm::build_icmp(
            self.llvmctx,
            builder,
            INT_PREDICATE_NE,
            b,
            zero,
            LString::new(name),
        )
    }

    /// `emitFnDeclAux mod decl cppBaseName isExternal`: a global for a constant, else a function
    /// (packed arguments for a boxed declaration over `closureMaxArgs`), then its visibility.
    pub fn emit_fn_decl_aux(
        &self,
        m: LLVMModule,
        decl: &Decl,
        cpp_base_name: &str,
        is_external: bool,
    ) -> R<LLVMValue> {
        let c = self.llvmctx;
        let ps = crate::compiler_ir::compiler::ir::basic::decl_params(decl);
        let env = self.get_env();
        let dname = crate::compiler_ir::compiler::ir::basic::decl_name(decl);
        let global = if ps.is_empty() {
            let retty = self.to_llvm_type(
                &crate::compiler_ir::compiler::ir::basic::decl_result_type(decl),
            )?;
            let global = get_or_add_global(c, m, &LString::new(cpp_base_name), retty);
            if !is_external {
                llvm::set_initializer(c, global, llvm::get_undef(c, retty));
            }
            global
        } else {
            let retty = self.to_llvm_type(
                &crate::compiler_ir::compiler::ir::basic::decl_result_type(decl),
            )?;
            let mut argtys = Vec::new();
            for p in ps.iter() {
                // An extern's erased arguments are not passed.
                if !crate::compiler_ir::compiler::extern_attr::is_extern_c(
                    env.clone(),
                    dname.clone(),
                ) || !crate::compiler_ir::compiler::ir::basic::ir_type_is_erased(p.ty())
                {
                    argtys.push(self.to_llvm_type(p.ty())?);
                }
            }
            if argtys.len() > closure_max_args()
                && crate::compiler::lcnf::types::entries::is_boxed_name(&dname)
            {
                argtys = vec![llvm::pointer_type(c, self.void_ptr())];
            }
            let fnty = llvm::function_type(c, retty, &handles(&argtys), false);
            get_or_add_function(c, m, &LString::new(cpp_base_name), fnty)
        };
        if ps.is_empty() {
            if crate::compiler_ir::compiler::closed_term_cache::is_closed_term_name(
                env.clone(),
                &dname,
            ) {
                llvm::set_visibility(c, global, VISIBILITY_HIDDEN);
            } else if is_external {
            } else {
                llvm::set_dll_storage_class(c, global, DLL_STORAGE_CLASS_EXPORT);
            }
        } else if !is_external {
            llvm::set_dll_storage_class(c, global, DLL_STORAGE_CLASS_EXPORT);
        }
        Ok(global)
    }

    /// `emitFnDecl decl isExternal`.
    pub fn emit_fn_decl(&self, decl: &Decl, is_external: bool) -> R<()> {
        let cpp_base_name =
            self.to_c_name(&crate::compiler_ir::compiler::ir::basic::decl_name(decl))?;
        self.emit_fn_decl_aux(self.get_llvm_module(), decl, &cpp_base_name, is_external)?;
        Ok(())
    }

    /// `emitExternDeclAux decl cNameStr`.
    pub fn emit_extern_decl_aux(&self, decl: &Decl, c_name_str: &str) -> R<()> {
        let ext_c = crate::compiler_ir::compiler::extern_attr::is_extern_c(
            self.get_env(),
            crate::compiler_ir::compiler::ir::basic::decl_name(decl),
        );
        self.emit_fn_decl_aux(self.get_llvm_module(), decl, c_name_str, ext_c)?;
        Ok(())
    }

    /// `emitFnDecls`: the declarations the module's code uses (an extern under its C name; others
    /// external unless the module defines them).
    pub fn emit_fn_decls(&self) -> R<()> {
        use slean_rt::containers::TreeSetExt as _;
        let env = self.get_env();
        let decls = crate::compiler_ir::compiler::ir::compiler_m::get_decls(env.clone());
        let cmp = |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b);
        let mod_decls = decls.iter().fold(
            lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::empty(),
            |s, d| s.insert(cmp, crate::compiler_ir::compiler::ir::basic::decl_name(d)),
        );
        let used = crate::compiler_ir::compiler::ir::emit_util::collect_used_decls(&env, decls);
        let c_backend = Name::str(Name::anonymous(), LString::new("c"));
        for n in used.iter() {
            let decl = self.get_decl(n)?;
            match crate::compiler_ir::compiler::extern_attr::get_extern_name_for(
                env.clone(),
                &c_backend,
                crate::compiler_ir::compiler::ir::basic::decl_name(&decl),
            )
            .get()
            {
                Some(c_name) => self.emit_extern_decl_aux(&decl, c_name.as_str())?,
                None => self.emit_fn_decl(&decl, !mod_decls.contains(cmp, n))?,
            }
        }
        Ok(())
    }

    /// `emitLhsSlot_ x`: the variable's type and slot.
    pub fn emit_lhs_slot_(&self, x: &VarId) -> R<(LLVMType, LLVMValue)> {
        match self.var2val.get(&var_idx(x)) {
            Some(v) => Ok(*v),
            None => Err(format!("unable to find variable {}", var_str(x))),
        }
    }

    /// `emitLhsVal builder x name`.
    pub fn emit_lhs_val(&self, builder: LLVMBuilder, x: &VarId, name: &str) -> R<LLVMValue> {
        let (xty, xslot) = self.emit_lhs_slot_(x)?;
        Ok(llvm::build_load2(
            self.llvmctx,
            builder,
            xty,
            xslot,
            LString::new(name),
        ))
    }

    /// `emitLhsSlotStore builder x v`.
    pub fn emit_lhs_slot_store(&self, builder: LLVMBuilder, x: &VarId, v: LLVMValue) -> R<()> {
        let (_, slot) = self.emit_lhs_slot_(x)?;
        llvm::build_store(self.llvmctx, builder, v, slot);
        Ok(())
    }

    /// `emitArgSlot_ builder x`: a variable's slot, or a fresh slot holding `box(0)` for `◾`.
    pub fn emit_arg_slot_(&self, builder: LLVMBuilder, x: &Arg) -> R<(LLVMType, LLVMValue)> {
        match x.view() {
            ArgView::Var { id } => self.emit_lhs_slot_(id),
            _ => {
                let slotty = self.void_ptr();
                let slot = self.build_prologue_alloca(builder, slotty, "erased_slot")?;
                let v = self.call_lean_box(builder, self.const_int_size_t(0), "erased_val");
                llvm::build_store(self.llvmctx, builder, v, slot);
                Ok((slotty, slot))
            }
        }
    }

    /// `emitArgVal builder x name`.
    pub fn emit_arg_val(
        &self,
        builder: LLVMBuilder,
        x: &Arg,
        name: &str,
    ) -> R<(LLVMType, LLVMValue)> {
        let (xty, xslot) = self.emit_arg_slot_(builder, x)?;
        let xval = llvm::build_load2(self.llvmctx, builder, xty, xslot, LString::new(name));
        Ok((xty, xval))
    }

    /// `emitAllocCtor builder c` (`void*` taken as 8 bytes).
    pub fn emit_alloc_ctor(&self, builder: LLVMBuilder, c: &CtorInfo) -> LLVMValue {
        let hack_sizeof_void_ptr = 8u64;
        let scalar_size = hack_sizeof_void_ptr
            .wrapping_mul(nat_u64(c.usize()))
            .wrapping_add(nat_u64(c.ssize()));
        self.call_lean_alloc_ctor(
            builder,
            nat_u64(c.cidx()),
            nat_u64(c.size()),
            scalar_size,
            "lean_alloc_ctor_out",
        )
    }

    /// `emitCtorSetArgs builder z ys`.
    pub fn emit_ctor_set_args(&self, builder: LLVMBuilder, z: &VarId, ys: &LArray<Arg>) -> R<()> {
        for (i, y) in ys.iter().enumerate() {
            let zv = self.emit_lhs_val(builder, z, "")?;
            let (_yty, yv) = self.emit_arg_val(builder, y, "")?;
            let iv = self.const_int_unsigned(i as u64);
            self.call_lean_ctor_set(builder, zv, iv, yv);
            self.emit_lhs_slot_store(builder, z, zv)?;
        }
        Ok(())
    }

    /// `emitCtor builder z c ys`: `box(cidx)` for a constructor without fields.
    pub fn emit_ctor(
        &self,
        builder: LLVMBuilder,
        z: &VarId,
        c: &CtorInfo,
        ys: &LArray<Arg>,
    ) -> R<()> {
        let (_llvmty, slot) = self.emit_lhs_slot_(z)?;
        if c.size().is_zero() && c.usize().is_zero() && c.ssize().is_zero() {
            let v = self.call_lean_box(
                builder,
                self.const_int_size_t(nat_u64(c.cidx())),
                "lean_box_outv",
            );
            llvm::build_store(self.llvmctx, builder, v, slot);
        } else {
            let v = self.emit_alloc_ctor(builder, c);
            llvm::build_store(self.llvmctx, builder, v, slot);
            self.emit_ctor_set_args(builder, z, ys)?;
        }
        Ok(())
    }

    /// `emitInc builder x n checkRef?`.
    pub fn emit_inc(&self, builder: LLVMBuilder, x: &VarId, n: &Nat, check_ref: bool) -> R<()> {
        let xv = self.emit_lhs_val(builder, x, "")?;
        if *n != Nat::small(1) {
            let nv = self.const_int_size_t(nat_u64(n));
            self.call_lean_refcount_fn(builder, RefcountKind::Inc, check_ref, xv, Some(nv));
        } else {
            self.call_lean_refcount_fn(builder, RefcountKind::Inc, check_ref, xv, None);
        }
        Ok(())
    }

    /// `emitDec builder x n checkRef?` (`n` must be 1).
    pub fn emit_dec(&self, builder: LLVMBuilder, x: &VarId, n: &Nat, check_ref: bool) -> R<()> {
        let xv = self.emit_lhs_val(builder, x, "")?;
        if *n != Nat::small(1) {
            return Err("expected n = 1 for emitDec".to_string());
        }
        self.call_lean_refcount_fn(builder, RefcountKind::Dec, check_ref, xv, None);
        Ok(())
    }

    /// `emitNumLit builder t v`.
    pub fn emit_num_lit(&self, builder: LLVMBuilder, t: &IRType, v: &Nat) -> R<LLVMValue> {
        if crate::compiler_ir::compiler::ir::basic::ir_type_is_obj(t) {
            if v.to_u64().is_some_and(|x| x < (1u64 << 32)) {
                Ok(self.call_lean_unsigned_to_nat_fn(builder, v, ""))
            } else {
                Ok(self.call_lean_cstr_to_nat_fn(builder, v, ""))
            }
        } else {
            Ok(llvm::const_int(
                self.llvmctx,
                self.to_llvm_type(t)?,
                nat_u64(v),
                false,
            ))
        }
    }
}

/// `closureMaxArgs`.
fn closure_max_args() -> usize {
    nat_usize(crate::lean_globals::lean::runtime::CLOSURE_MAX_ARGS.get())
}

/// `toHexDigit c`.
#[lean_obj::lean_export("Lean.IR.EmitLLVM.toHexDigit", boxed)]
pub fn to_hex_digit(c: &Nat) -> LString {
    let d = c.to_u64().unwrap_or(u64::MAX);
    // `Nat.digitChar`: `0`-`9`, `a`-`f`, else `*`.
    let ch = match d {
        0..=9 => (b'0' + d as u8) as char,
        10..=15 => (b'a' + (d - 10) as u8) as char,
        _ => '*',
    };
    LString::new(&ch.to_string())
}

/// `quoteString s`: a C string literal (`\n`, `\r`, `\t`, `\\`, `\"` escaped, other control
/// characters as `\xHH`).
#[lean_obj::lean_export("Lean.IR.EmitLLVM.quoteString", boxed)]
pub fn quote_string(s: &LString) -> LString {
    let mut q = String::from("\"");
    for c in s.as_str().chars() {
        match c {
            '\n' => q.push_str("\\n"),
            '\r' => q.push_str("\\r"),
            '\t' => q.push_str("\\t"),
            '\\' => q.push_str("\\\\"),
            '"' => q.push_str("\\\""),
            c if (c as u32) <= 31 => {
                q.push_str("\\x");
                q.push_str(to_hex_digit(&Nat::small(c as usize / 16)).as_str());
                q.push_str(to_hex_digit(&Nat::small(c as usize % 16)).as_str());
            }
            c => q.push(c),
        }
    }
    q.push('"');
    LString::new(&q)
}

/// A Lean panic with `msg`, then `M`'s `Inhabited` default: `throw "Error: inhabitant"`.
fn panic_m<T>(msg: &str) -> R<T> {
    let _: Obj = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0)),
        LString::new(msg),
    );
    Err("Error: inhabitant".to_string())
}

impl M {
    /// `emitSimpleExternalCall builder f ps ys retty name`: a call of the C function `f` on the
    /// arguments of the parameters that are not erased.
    pub fn emit_simple_external_call(
        &self,
        builder: LLVMBuilder,
        f: &str,
        ps: &LArray<Param>,
        ys: &LArray<Arg>,
        retty: &IRType,
        name: &str,
    ) -> R<LLVMValue> {
        let mut args = Vec::new();
        let mut arg_tys = Vec::new();
        for (p, y) in ps.iter().zip(ys.iter()) {
            if !crate::compiler_ir::compiler::ir::basic::ir_type_is_erased(p.ty()) {
                let (_yty, yv) = self.emit_arg_val(builder, y, "")?;
                arg_tys.push(self.to_llvm_type(p.ty())?);
                args.push(yv);
            }
        }
        let fnty = llvm::function_type(
            self.llvmctx,
            self.to_llvm_type(retty)?,
            &handles(&arg_tys),
            false,
        );
        let f = get_or_add_function(self.llvmctx, self.get_llvm_module(), &LString::new(f), fnty);
        Ok(llvm::build_call2(
            self.llvmctx,
            builder,
            fnty,
            f,
            &handles(&args),
            LString::new(name),
        ))
    }

    /// `emitExternCall builder f ps extData ys retty name`: the `c` backend's standard entry;
    /// inline code and other cases fail.
    pub fn emit_extern_call(
        &self,
        builder: LLVMBuilder,
        f: &Name,
        ps: &LArray<Param>,
        ext_data: &lean_types::lean::compiler::extern_attr::ExternAttrData,
        ys: &LArray<Arg>,
        retty: &IRType,
        name: &str,
    ) -> R<LLVMValue> {
        use lean_types::init::prelude::NameView;
        use lean_types::lean::compiler::extern_attr::ExternEntryView;
        let c_backend = Name::str(Name::anonymous(), LString::new("c"));
        match crate::compiler_ir::compiler::extern_attr::get_extern_entry_for(ext_data, &c_backend)
            .get()
            .map(|e| e.view())
        {
            Some(ExternEntryView::Standard { r#fn, .. }) => {
                self.emit_simple_external_call(builder, r#fn.as_str(), ps, ys, retty, name)
            }
            Some(ExternEntryView::Inline { backend, pattern }) => {
                let is_llvm = matches!(backend.view(), NameView::Str { pre, str: s } if matches!(pre.view(), NameView::Anonymous) && s.as_str() == "llvm");
                if is_llvm {
                    Err("Unimplemented codegen of inline LLVM".to_string())
                } else {
                    Err(format!(
                        "Cannot codegen non-LLVM inline code '{}'.",
                        pattern.as_str()
                    ))
                }
            }
            Some(ExternEntryView::Opaque) => panic_m(
                "PANIC at Lean.IR.EmitLLVM.emitExternCall Lean.Compiler.IR.EmitLLVM:685:31: unreachable code has been reached",
            ),
            _ => Err(format!(
                "Failed to emit extern application '{}'.",
                name_str(f)
            )),
        }
    }

    /// `getFunIdTy f`: the function type of `f`'s declaration.
    pub fn get_fun_id_ty(&self, f: &Name) -> R<LLVMType> {
        let decl = self.get_decl(f)?;
        let retty = self.to_llvm_type(
            &crate::compiler_ir::compiler::ir::basic::decl_result_type(&decl),
        )?;
        let mut argtys = Vec::new();
        for p in crate::compiler_ir::compiler::ir::basic::decl_params(&decl).iter() {
            argtys.push(self.to_llvm_type(p.ty())?);
        }
        Ok(llvm::function_type(
            self.llvmctx,
            retty,
            &handles(&argtys),
            false,
        ))
    }

    /// `getOrAddFunIdValue builder f`: the function pointer of `f`, or for a constant the value
    /// loaded from its global.
    pub fn get_or_add_fun_id_value(&self, builder: LLVMBuilder, f: &Name) -> R<LLVMValue> {
        let decl = self.get_decl(f)?;
        let fcname = self.to_c_name(f)?;
        let retty = self.to_llvm_type(
            &crate::compiler_ir::compiler::ir::basic::decl_result_type(&decl),
        )?;
        let params = crate::compiler_ir::compiler::ir::basic::decl_params(&decl);
        if params.is_empty() {
            let gslot = get_or_add_global(
                self.llvmctx,
                self.get_llvm_module(),
                &LString::new(&fcname),
                retty,
            );
            Ok(llvm::build_load2(
                self.llvmctx,
                builder,
                retty,
                gslot,
                LString::new(""),
            ))
        } else {
            let mut argtys = Vec::new();
            for p in params.iter() {
                argtys.push(self.to_llvm_type(p.ty())?);
            }
            let fnty = llvm::function_type(self.llvmctx, retty, &handles(&argtys), false);
            Ok(get_or_add_function(
                self.llvmctx,
                self.get_llvm_module(),
                &LString::new(&fcname),
                fnty,
            ))
        }
    }

    /// `emitPartialApp builder z f ys`: a closure of `f` over `ys`.
    pub fn emit_partial_app(
        &self,
        builder: LLVMBuilder,
        z: &VarId,
        f: &Name,
        ys: &LArray<Arg>,
    ) -> R<()> {
        let decl = self.get_decl(f)?;
        let fv = self.get_or_add_fun_id_value(builder, f)?;
        let arity = crate::compiler_ir::compiler::ir::basic::decl_params(&decl).len();
        let (_zty, zslot) = self.emit_lhs_slot_(z)?;
        let zval = self.call_lean_alloc_closure_fn(
            builder,
            fv,
            self.const_int_unsigned(arity as u64),
            self.const_int_unsigned(ys.len() as u64),
            "",
        );
        llvm::build_store(self.llvmctx, builder, zval, zslot);
        for (i, y) in ys.iter().enumerate() {
            let (yty, yslot) = self.emit_arg_slot_(builder, y)?;
            let yval = llvm::build_load2(self.llvmctx, builder, yty, yslot, LString::new(""));
            self.call_lean_closure_set_fn(
                builder,
                zval,
                self.const_int_unsigned(i as u64),
                yval,
                "",
            );
        }
        Ok(())
    }

    /// `emitApp builder z f ys`: `lean_apply_<n>`, or `lean_apply_m` over a stack array past
    /// `closureMaxArgs`.
    pub fn emit_app(&self, builder: LLVMBuilder, z: &VarId, f: &VarId, ys: &LArray<Arg>) -> R<()> {
        let c = self.llvmctx;
        if ys.len() > closure_max_args() {
            let aargs = self.build_prologue_alloca(
                builder,
                llvm::array_type(c, self.void_ptr(), ys.len() as u64),
                "aargs",
            )?;
            for i in 0..ys.len() {
                let (yty, yv) = self.emit_arg_val(builder, ys.get(i).expect("an argument"), "")?;
                let ixs = [
                    self.const_int_unsigned(0),
                    self.const_int_unsigned(i as u64),
                ];
                let aslot = llvm::build_inbounds_gep2(
                    c,
                    builder,
                    yty,
                    aargs,
                    &handles(&ixs),
                    LString::new(&format!("param_{i}_slot")),
                );
                llvm::build_store(c, builder, yv, aslot);
            }
            let retty = self.void_ptr();
            let args = [
                self.emit_lhs_val(builder, f, "")?,
                self.const_int_unsigned(ys.len() as u64),
                aargs,
            ];
            let argtys = [self.void_ptr(), unsigned_type(c), self.void_ptr()];
            let f = self.get_or_create_function_prototype(
                self.get_llvm_module(),
                retty,
                "lean_apply_m",
                &argtys,
            );
            let fnty = llvm::function_type(c, retty, &handles(&argtys), false);
            let zv = llvm::build_call2(c, builder, fnty, f, &handles(&args), LString::new(""));
            self.emit_lhs_slot_store(builder, z, zv)
        } else {
            let fn_name = format!("lean_apply_{}", ys.len());
            let retty = self.void_ptr();
            let mut args = vec![self.emit_lhs_val(builder, f, "")?];
            for y in ys.iter() {
                args.push(self.emit_arg_val(builder, y, "")?.1);
            }
            let argtys = vec![self.void_ptr(); 1 + ys.len()];
            let f = self.get_or_create_function_prototype(
                self.get_llvm_module(),
                retty,
                &fn_name,
                &argtys,
            );
            let fnty = llvm::function_type(c, retty, &handles(&argtys), false);
            let zv = llvm::build_call2(c, builder, fnty, f, &handles(&args), LString::new(""));
            self.emit_lhs_slot_store(builder, z, zv)
        }
    }

    /// `emitFullApp builder z f ys`: a call of `f` (its global's value when it takes no
    /// arguments), or an extern call.
    pub fn emit_full_app(
        &self,
        builder: LLVMBuilder,
        z: &VarId,
        f: &Name,
        ys: &LArray<Arg>,
    ) -> R<()> {
        use lean_types::lean::compiler::extern_attr::{ExternAttrDataApi as _, ExternEntryView};
        let (_zty, zslot) = self.emit_lhs_slot_(z)?;
        let decl = self.get_decl(f)?;
        let opaque_extern = |ext: &lean_types::lean::compiler::extern_attr::ExternAttrData| {
            let es: Vec<_> = ext.entries().iter().cloned().collect();
            es.len() == 1 && matches!(es[0].view(), ExternEntryView::Opaque)
        };
        let call = match decl.view() {
            DeclView::Fdecl { .. } => true,
            DeclView::Extern { ext, .. } => opaque_extern(ext),
            _ => unreachable!(),
        };
        if call {
            if !ys.is_empty() {
                let fv = self.get_or_add_fun_id_value(builder, f)?;
                let mut args = Vec::new();
                for y in ys.iter() {
                    let (yty, yslot) = self.emit_arg_slot_(builder, y)?;
                    args.push(llvm::build_load2(
                        self.llvmctx,
                        builder,
                        yty,
                        yslot,
                        LString::new(""),
                    ));
                }
                let zv = llvm::build_call2(
                    self.llvmctx,
                    builder,
                    self.get_fun_id_ty(f)?,
                    fv,
                    &handles(&args),
                    LString::new(""),
                );
                llvm::build_store(self.llvmctx, builder, zv, zslot);
            } else {
                let zv = self.get_or_add_fun_id_value(builder, f)?;
                llvm::build_store(self.llvmctx, builder, zv, zslot);
            }
            return Ok(());
        }
        let DeclView::Extern {
            xs, r#type, ext, ..
        } = decl.view()
        else {
            unreachable!()
        };
        let zv = self.emit_extern_call(builder, f, xs, ext, ys, r#type, "")?;
        llvm::build_store(self.llvmctx, builder, zv, zslot);
        Ok(())
    }

    /// `emitLit builder z t v`: a fresh slot for `z` holding the literal (returned).
    pub fn emit_lit(
        &mut self,
        builder: LLVMBuilder,
        z: &VarId,
        t: &IRType,
        v: &LitVal,
    ) -> R<LLVMValue> {
        let c = self.llvmctx;
        let llvmty = self.to_llvm_type(t)?;
        let zslot = self.build_prologue_alloca(builder, llvmty, "")?;
        self.add_var_to_state(z, zslot, llvmty);
        let zv = match v.view() {
            LitValView::Num { v } => self.emit_num_lit(builder, t, v)?,
            LitValView::Str { v } => {
                let zero = self.const_int_unsigned(0);
                let str_global = llvm::build_global_string(c, builder, v, LString::new(""));
                let str_ptr = llvm::build_inbounds_gep2(
                    c,
                    builder,
                    llvm::opaque_pointer_type_in_context(c, 0),
                    str_global,
                    &handles(&[zero]),
                    LString::new(""),
                );
                let nbytes = self.const_int_size_t(v.as_str().len() as u64);
                let nchars = self.const_int_size_t(v.as_str().chars().count() as u64);
                self.call_lean_mk_string_unchecked_fn(builder, str_ptr, nbytes, nchars, "")
            }
            _ => unreachable!(),
        };
        llvm::build_store(c, builder, zv, zslot);
        Ok(zslot)
    }

    /// `callLeanCtorGet builder x i retName` (`i` truncated or extended to `i32`).
    pub fn call_lean_ctor_get(
        &self,
        builder: LLVMBuilder,
        x: LLVMValue,
        i: LLVMValue,
        ret_name: &str,
    ) -> LLVMValue {
        let c = self.llvmctx;
        let retty = self.void_ptr();
        let argtys = [
            self.void_ptr(),
            crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(c),
        ];
        let fnty = llvm::function_type(c, retty, &handles(&argtys), false);
        let f = self.get_or_create_function_prototype(
            self.get_llvm_module(),
            retty,
            "lean_ctor_get",
            &argtys,
        );
        let i = llvm::build_sext_or_trunc(
            c,
            builder,
            i,
            crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(c),
            LString::new(""),
        );
        llvm::build_call2(
            c,
            builder,
            fnty,
            f,
            &handles(&[x, i]),
            LString::new(ret_name),
        )
    }

    /// `emitProj builder z i x`.
    pub fn emit_proj(&self, builder: LLVMBuilder, z: &VarId, i: &Nat, x: &VarId) -> R<()> {
        let xval = self.emit_lhs_val(builder, x, "")?;
        let zval = self.call_lean_ctor_get(builder, xval, self.const_int_unsigned(nat_u64(i)), "");
        self.emit_lhs_slot_store(builder, z, zval)
    }

    /// `callLeanCtorGetUsize builder x i retName`.
    pub fn call_lean_ctor_get_usize(
        &self,
        builder: LLVMBuilder,
        x: LLVMValue,
        i: LLVMValue,
        ret_name: &str,
    ) -> LLVMValue {
        self.call_runtime(
            builder,
            size_t_type(self.llvmctx),
            "lean_ctor_get_usize",
            &[self.void_ptr(), unsigned_type(self.llvmctx)],
            &[x, i],
            ret_name,
        )
    }

    /// `emitUProj builder z i x`.
    pub fn emit_u_proj(&self, builder: LLVMBuilder, z: &VarId, i: &Nat, x: &VarId) -> R<()> {
        let xval = self.emit_lhs_val(builder, x, "")?;
        let zval =
            self.call_lean_ctor_get_usize(builder, xval, self.const_int_unsigned(nat_u64(i)), "");
        self.emit_lhs_slot_store(builder, z, zval)
    }

    /// `emitOffset builder n offset`: `8 * n + offset` (`void*` taken as 8 bytes).
    pub fn emit_offset(&self, builder: LLVMBuilder, n: &Nat, offset: &Nat) -> LLVMValue {
        let c = self.llvmctx;
        let out = self.const_int_unsigned(8);
        let out = llvm::build_mul(
            c,
            builder,
            out,
            self.const_int_unsigned(nat_u64(n)),
            LString::new(""),
        );
        llvm::build_add(
            c,
            builder,
            out,
            self.const_int_unsigned(nat_u64(offset)),
            LString::new(""),
        )
    }

    /// `emitSProj builder z t n offset x`: `lean_ctor_get_<scalar>`.
    pub fn emit_s_proj(
        &self,
        builder: LLVMBuilder,
        z: &VarId,
        t: &IRType,
        n: &Nat,
        offset: &Nat,
        x: &VarId,
    ) -> R<()> {
        let c = self.llvmctx;
        let (fn_name, retty) = match t.view() {
            IRTypeView::Float => ("lean_ctor_get_float", llvm::double_type_in_context(c)),
            IRTypeView::Float32 => ("lean_ctor_get_float32", llvm::float_type_in_context(c)),
            IRTypeView::Uint8 => (
                "lean_ctor_get_uint8",
                crate::compiler_ir::compiler::ir::llvm_bindings::i8_type(c),
            ),
            IRTypeView::Uint16 => (
                "lean_ctor_get_uint16",
                crate::compiler_ir::compiler::ir::llvm_bindings::i16_type(c),
            ),
            IRTypeView::Uint32 => (
                "lean_ctor_get_uint32",
                crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(c),
            ),
            IRTypeView::Uint64 => (
                "lean_ctor_get_uint64",
                crate::compiler_ir::compiler::ir::llvm_bindings::i64_type(c),
            ),
            _ => {
                return Err(format!(
                    "Invalid type for lean_ctor_get: '{}'",
                    ir_type_str(t)
                ));
            }
        };
        let argtys = [self.void_ptr(), unsigned_type(c)];
        let f =
            self.get_or_create_function_prototype(self.get_llvm_module(), retty, fn_name, &argtys);
        let xval = self.emit_lhs_val(builder, x, "")?;
        let offset = self.emit_offset(builder, n, offset);
        let fnty = llvm::function_type(c, retty, &handles(&argtys), false);
        let zval = llvm::build_call2(
            c,
            builder,
            fnty,
            f,
            &handles(&[xval, offset]),
            LString::new(""),
        );
        self.emit_lhs_slot_store(builder, z, zval)
    }

    /// `callLeanIsExclusive builder closure retName` (`i1` extended or truncated to `i8`).
    pub fn call_lean_is_exclusive(
        &self,
        builder: LLVMBuilder,
        closure: LLVMValue,
        ret_name: &str,
    ) -> LLVMValue {
        let out = self.call_runtime(
            builder,
            crate::compiler_ir::compiler::ir::llvm_bindings::i1_type(self.llvmctx),
            "lean_is_exclusive",
            &[self.void_ptr()],
            &[closure],
            ret_name,
        );
        llvm::build_sext_or_trunc(
            self.llvmctx,
            builder,
            out,
            crate::compiler_ir::compiler::ir::llvm_bindings::i8_type(self.llvmctx),
            LString::new(""),
        )
    }

    /// `callLeanIsScalar builder closure retName`.
    pub fn call_lean_is_scalar(
        &self,
        builder: LLVMBuilder,
        closure: LLVMValue,
        ret_name: &str,
    ) -> LLVMValue {
        self.call_runtime(
            builder,
            crate::compiler_ir::compiler::ir::llvm_bindings::i8_type(self.llvmctx),
            "lean_is_scalar",
            &[self.void_ptr()],
            &[closure],
            ret_name,
        )
    }

    /// `emitIsShared builder z x`: `!lean_is_exclusive(x)` as an `i8`.
    pub fn emit_is_shared(&self, builder: LLVMBuilder, z: &VarId, x: &VarId) -> R<()> {
        let c = self.llvmctx;
        let xv = self.emit_lhs_val(builder, x, "")?;
        let exclusive = self.call_lean_is_exclusive(builder, xv, "");
        let exclusive = llvm::build_sext_or_trunc(
            c,
            builder,
            exclusive,
            crate::compiler_ir::compiler::ir::llvm_bindings::i1_type(c),
            LString::new(""),
        );
        let shared = llvm::build_not(c, builder, exclusive, LString::new(""));
        let shared = llvm::build_sext(
            c,
            builder,
            shared,
            crate::compiler_ir::compiler::ir::llvm_bindings::i8_type(c),
            LString::new(""),
        );
        self.emit_lhs_slot_store(builder, z, shared)
    }

    /// `emitBox builder z x xType`: `lean_box_<type>`, or `lean_box` of the sign-extended value.
    pub fn emit_box(&self, builder: LLVMBuilder, z: &VarId, x: &VarId, x_type: &IRType) -> R<()> {
        let c = self.llvmctx;
        let xv = self.emit_lhs_val(builder, x, "")?;
        let (fn_name, arg_ty, xv) = match x_type.view() {
            IRTypeView::Usize => ("lean_box_usize", size_t_type(c), xv),
            IRTypeView::Uint32 => (
                "lean_box_uint32",
                crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(c),
                xv,
            ),
            IRTypeView::Uint64 => ("lean_box_uint64", size_t_type(c), xv),
            IRTypeView::Float => ("lean_box_float", llvm::double_type_in_context(c), xv),
            IRTypeView::Float32 => ("lean_box_float32", llvm::float_type_in_context(c), xv),
            _ => {
                let xv = llvm::build_sext(c, builder, xv, size_t_type(c), LString::new(""));
                ("lean_box", size_t_type(c), xv)
            }
        };
        let zv = self.call_runtime(builder, self.void_ptr(), fn_name, &[arg_ty], &[xv], "");
        self.emit_lhs_slot_store(builder, z, zv)
    }
}

/// `IRType.isIntegerType t`.
#[lean_obj::lean_export("Lean.IR.EmitLLVM.IRType.isIntegerType", boxed)]
pub fn ir_type_is_integer_type(t: &IRType) -> bool {
    matches!(
        t.view(),
        IRTypeView::Uint8
            | IRTypeView::Uint16
            | IRTypeView::Uint32
            | IRTypeView::Uint64
            | IRTypeView::Usize
    )
}

impl M {
    /// `callUnboxForType builder t v retName`: `lean_unbox_<type>`, else `lean_unbox` (a
    /// `size_t`).
    pub fn call_unbox_for_type(
        &self,
        builder: LLVMBuilder,
        t: &IRType,
        v: LLVMValue,
        ret_name: &str,
    ) -> R<LLVMValue> {
        let (fn_name, retty) = match t.view() {
            IRTypeView::Usize => ("lean_unbox_usize", self.to_llvm_type(t)?),
            IRTypeView::Uint32 => ("lean_unbox_uint32", self.to_llvm_type(t)?),
            IRTypeView::Uint64 => ("lean_unbox_uint64", self.to_llvm_type(t)?),
            IRTypeView::Float => ("lean_unbox_float", self.to_llvm_type(t)?),
            IRTypeView::Float32 => ("lean_unbox_float32", self.to_llvm_type(t)?),
            _ => ("lean_unbox", size_t_type(self.llvmctx)),
        };
        Ok(self.call_runtime(builder, retty, fn_name, &[self.void_ptr()], &[v], ret_name))
    }

    /// `emitUnbox builder z t x retName` (an integer truncated or extended to its width).
    pub fn emit_unbox(
        &self,
        builder: LLVMBuilder,
        z: &VarId,
        t: &IRType,
        x: &VarId,
        ret_name: &str,
    ) -> R<()> {
        let xv = self.emit_lhs_val(builder, x, "")?;
        let zval = self.call_unbox_for_type(builder, t, xv, ret_name)?;
        let zval = if ir_type_is_integer_type(t) {
            llvm::build_sext_or_trunc(
                self.llvmctx,
                builder,
                zval,
                self.to_llvm_type(t)?,
                LString::new(""),
            )
        } else {
            zval
        };
        self.emit_lhs_slot_store(builder, z, zval)
    }

    /// `emitReset builder z n x`: if `x` is exclusive, release its `n` fields and reuse it, else
    /// `dec_ref` it and use `box(0)`.
    pub fn emit_reset(&mut self, builder: LLVMBuilder, z: &VarId, n: &Nat, x: &VarId) -> R<()> {
        let xv = self.emit_lhs_val(builder, x, "")?;
        let is_exclusive = self.call_lean_is_exclusive(builder, xv, "");
        let is_exclusive = self.build_lean_bool_true_q(builder, is_exclusive, "");
        let n = nat_u64(n);
        self.build_if_then_else_(
            builder,
            "isExclusive",
            is_exclusive,
            &mut |m, builder| {
                let xv = m.emit_lhs_val(builder, x, "")?;
                for i in 0..n {
                    m.call_lean_ctor_release(builder, xv, m.const_int_unsigned(i), "");
                }
                m.emit_lhs_slot_store(builder, z, xv)?;
                Ok(ShouldForwardControlFlow::Yes)
            },
            &mut |m, builder| {
                let xv = m.emit_lhs_val(builder, x, "")?;
                m.call_lean_dec_ref(builder, xv);
                let box0 = m.call_lean_box(builder, m.const_int_size_t(0), "box0");
                m.emit_lhs_slot_store(builder, z, box0)?;
                Ok(ShouldForwardControlFlow::Yes)
            },
        )
    }

    /// `emitReuse builder z x c updtHeader ys`: a new constructor if `x` is a scalar, else `x`
    /// (its tag updated if asked); then the fields.
    pub fn emit_reuse(
        &mut self,
        builder: LLVMBuilder,
        z: &VarId,
        x: &VarId,
        c: &CtorInfo,
        updt_header: bool,
        ys: &LArray<Arg>,
    ) -> R<()> {
        let xv = self.emit_lhs_val(builder, x, "")?;
        let is_scalar = self.call_lean_is_scalar(builder, xv, "");
        let is_scalar = self.build_lean_bool_true_q(builder, is_scalar, "");
        self.build_if_then_else_(
            builder,
            "isScalar",
            is_scalar,
            &mut |m, builder| {
                let cv = m.emit_alloc_ctor(builder, c);
                m.emit_lhs_slot_store(builder, z, cv)?;
                Ok(ShouldForwardControlFlow::Yes)
            },
            &mut |m, builder| {
                let xv = m.emit_lhs_val(builder, x, "")?;
                m.emit_lhs_slot_store(builder, z, xv)?;
                if updt_header {
                    let zv = m.emit_lhs_val(builder, z, "")?;
                    m.call_lean_ctor_set_tag(builder, zv, m.const_int8(nat_u64(c.cidx())), "");
                }
                Ok(ShouldForwardControlFlow::Yes)
            },
        )?;
        self.emit_ctor_set_args(builder, z, ys)
    }

    /// `emitVDecl builder z t v`.
    pub fn emit_v_decl(&mut self, builder: LLVMBuilder, z: &VarId, t: &IRType, v: &Expr) -> R<()> {
        match v.view() {
            ExprView::Ctor { i, ys } => self.emit_ctor(builder, z, i, ys),
            ExprView::Reset { n, x } => self.emit_reset(builder, z, n, x),
            ExprView::Reuse {
                x,
                i,
                updt_header,
                ys,
            } => self.emit_reuse(builder, z, x, i, updt_header, ys),
            ExprView::Proj { i, x } => self.emit_proj(builder, z, i, x),
            ExprView::Uproj { i, x } => self.emit_u_proj(builder, z, i, x),
            ExprView::Sproj { n, offset, x } => self.emit_s_proj(builder, z, t, n, offset, x),
            ExprView::Fap { c, ys, .. } => self.emit_full_app(builder, z, c, ys),
            ExprView::Pap { c, ys, .. } => self.emit_partial_app(builder, z, c, ys),
            ExprView::Ap { x, ys } => self.emit_app(builder, z, x, ys),
            ExprView::Box { ty, x } => self.emit_box(builder, z, x, ty),
            ExprView::Unbox { x } => self.emit_unbox(builder, z, t, x, ""),
            ExprView::IsShared { x } => self.emit_is_shared(builder, z, x),
            ExprView::Lit { v } => self.emit_lit(builder, z, t, v).map(drop),
            _ => unreachable!(),
        }
    }

    /// `declareVar builder x t`: a slot for `x`.
    pub fn declare_var(&mut self, builder: LLVMBuilder, x: &VarId, t: &IRType) -> R<()> {
        let llvmty = self.to_llvm_type(t)?;
        let alloca = self.build_prologue_alloca(builder, llvmty, "varx")?;
        self.add_var_to_state(x, alloca, llvmty);
        Ok(())
    }

    /// `declareVars builder f`: slots for the variables and join-point parameters `f` declares
    /// (not inside join-point bodies or case branches).
    pub fn declare_vars(&mut self, builder: LLVMBuilder, f: &FnBody) -> R<()> {
        let mut f = f.clone();
        loop {
            match f.view() {
                FnBodyView::Vdecl { x, ty, b, .. } => {
                    self.declare_var(builder, x, ty)?;
                    f = b.clone();
                }
                FnBodyView::Jdecl { xs, b, .. } => {
                    for p in xs.iter() {
                        self.declare_var(builder, p.x(), p.ty())?;
                    }
                    f = b.clone();
                }
                _ => {
                    if crate::compiler_ir::compiler::ir::basic::fn_body_is_terminal(&f) {
                        return Ok(());
                    }
                    f = crate::compiler_ir::compiler::ir::basic::fn_body_body(&f);
                }
            }
        }
    }

    /// `emitTag builder x xType`: an object's tag, or a scalar's value.
    pub fn emit_tag(&self, builder: LLVMBuilder, x: &VarId, x_type: &IRType) -> R<LLVMValue> {
        if crate::compiler_ir::compiler::ir::basic::ir_type_is_obj(x_type) {
            let xval = self.emit_lhs_val(builder, x, "")?;
            Ok(self.call_lean_obj_tag(builder, xval, ""))
        } else if is_scalar(x_type) {
            self.emit_lhs_val(builder, x, "")
        } else {
            Err("Do not know how to `emitTag` in general.".to_string())
        }
    }

    /// `emitSet builder x i y`.
    pub fn emit_set(&self, builder: LLVMBuilder, x: &VarId, i: &Nat, y: &Arg) -> R<()> {
        let c = self.llvmctx;
        let retty = llvm::void_type_in_context(c);
        let argtys = [self.void_ptr(), unsigned_type(c), self.void_ptr()];
        let f = self.get_or_create_function_prototype(
            self.get_llvm_module(),
            retty,
            "lean_ctor_set",
            &argtys,
        );
        let fnty = llvm::function_type(c, retty, &handles(&argtys), false);
        let args = [
            self.emit_lhs_val(builder, x, "")?,
            self.const_int_unsigned(nat_u64(i)),
            self.emit_arg_val(builder, y, "")?.1,
        ];
        llvm::build_call2(c, builder, fnty, f, &handles(&args), LString::new(""));
        Ok(())
    }

    /// `emitUSet builder x i y`.
    pub fn emit_u_set(&self, builder: LLVMBuilder, x: &VarId, i: &Nat, y: &VarId) -> R<()> {
        let c = self.llvmctx;
        let retty = llvm::void_type_in_context(c);
        let argtys = [self.void_ptr(), unsigned_type(c), size_t_type(c)];
        let f = self.get_or_create_function_prototype(
            self.get_llvm_module(),
            retty,
            "lean_ctor_set_usize",
            &argtys,
        );
        let fnty = llvm::function_type(c, retty, &handles(&argtys), false);
        let args = [
            self.emit_lhs_val(builder, x, "")?,
            self.const_int_unsigned(nat_u64(i)),
            self.emit_lhs_val(builder, y, "")?,
        ];
        llvm::build_call2(c, builder, fnty, f, &handles(&args), LString::new(""));
        Ok(())
    }

    /// `emitTailCall builder f v`: a self tail call (marked `tail`) and its return.
    pub fn emit_tail_call(&self, builder: LLVMBuilder, f: &Name, v: &Expr) -> R<()> {
        match v.view() {
            ExprView::Fap { ys, .. } => {
                let ps = &self.main_params;
                if ps.len() != ys.len() {
                    return Err(format!(
                        "Invalid tail call. f:'{}' v:'{}'",
                        name_str(f),
                        expr_str(v)
                    ));
                }
                let mut args = Vec::new();
                for y in ys.iter() {
                    args.push(self.emit_arg_val(builder, y, "")?.1);
                }
                let fun = self.builder_get_insertion_fn(builder);
                let call = llvm::build_call2(
                    self.llvmctx,
                    builder,
                    self.get_fun_id_ty(f)?,
                    fun,
                    &handles(&args),
                    LString::new(""),
                );
                llvm::set_tail_call(self.llvmctx, call, true);
                llvm::build_ret(self.llvmctx, builder, call);
                Ok(())
            }
            _ => Err(format!(
                "EmitTailCall expects function application, found '{}'",
                expr_str(v)
            )),
        }
    }

    /// `emitJmp builder jp xs`: the arguments stored into the join point's parameters, then a
    /// branch to its block.
    pub fn emit_jmp(&self, builder: LLVMBuilder, jp: &JoinPointId, xs: &LArray<Arg>) -> R<()> {
        let ps = match self.jp_map.get(&jp_idx(jp)) {
            Some(ps) => ps.clone(),
            None => return Err(format!("Unknown join point {}", jp_str(jp))),
        };
        if xs.len() != ps.len() {
            return Err(
                "Invalid goto, mismatched sizes between arguments and formal parameters."
                    .to_string(),
            );
        }
        for (p, x) in ps.iter().zip(xs.iter()) {
            let (_xty, xv) = self.emit_arg_val(builder, x, "")?;
            self.emit_lhs_slot_store(builder, p.x(), xv)?;
        }
        llvm::build_br(self.llvmctx, builder, self.emit_jp(jp)?);
        Ok(())
    }

    /// `emitSSet builder x n offset y t`: `lean_ctor_set_<scalar>`.
    pub fn emit_s_set(
        &self,
        builder: LLVMBuilder,
        x: &VarId,
        n: &Nat,
        offset: &Nat,
        y: &VarId,
        t: &IRType,
    ) -> R<()> {
        let c = self.llvmctx;
        let (fn_name, setty) = match t.view() {
            IRTypeView::Float => ("lean_ctor_set_float", llvm::double_type_in_context(c)),
            IRTypeView::Float32 => ("lean_ctor_set_float32", llvm::float_type_in_context(c)),
            IRTypeView::Uint8 => (
                "lean_ctor_set_uint8",
                crate::compiler_ir::compiler::ir::llvm_bindings::i8_type(c),
            ),
            IRTypeView::Uint16 => (
                "lean_ctor_set_uint16",
                crate::compiler_ir::compiler::ir::llvm_bindings::i16_type(c),
            ),
            IRTypeView::Uint32 => (
                "lean_ctor_set_uint32",
                crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(c),
            ),
            IRTypeView::Uint64 => (
                "lean_ctor_set_uint64",
                crate::compiler_ir::compiler::ir::llvm_bindings::i64_type(c),
            ),
            _ => {
                return Err(format!(
                    "invalid type for 'lean_ctor_set': '{}'",
                    ir_type_str(t)
                ));
            }
        };
        let argtys = [self.void_ptr(), unsigned_type(c), setty];
        let retty = llvm::void_type_in_context(c);
        let f =
            self.get_or_create_function_prototype(self.get_llvm_module(), retty, fn_name, &argtys);
        let xv = self.emit_lhs_val(builder, x, "")?;
        let offset = self.emit_offset(builder, n, offset);
        let yv = self.emit_lhs_val(builder, y, "")?;
        let fnty = llvm::function_type(c, retty, &handles(&argtys), false);
        llvm::build_call2(
            c,
            builder,
            fnty,
            f,
            &handles(&[xv, offset, yv]),
            LString::new(""),
        );
        Ok(())
    }

    /// `emitDel builder x`.
    pub fn emit_del(&self, builder: LLVMBuilder, x: &VarId) -> R<()> {
        let c = self.llvmctx;
        let argtys = [self.void_ptr()];
        let retty = llvm::void_type_in_context(c);
        let f = self.get_or_create_function_prototype(
            self.get_llvm_module(),
            retty,
            "lean_del_object",
            &argtys,
        );
        let xv = self.emit_lhs_val(builder, x, "")?;
        let fnty = llvm::function_type(c, retty, &handles(&argtys), false);
        llvm::build_call2(c, builder, fnty, f, &handles(&[xv]), LString::new(""));
        Ok(())
    }

    /// `emitSetTag builder x i`.
    pub fn emit_set_tag(&self, builder: LLVMBuilder, x: &VarId, i: &Nat) -> R<()> {
        let c = self.llvmctx;
        let argtys = [
            self.void_ptr(),
            crate::compiler_ir::compiler::ir::llvm_bindings::i8_type(c),
        ];
        let retty = llvm::void_type_in_context(c);
        let f = self.get_or_create_function_prototype(
            self.get_llvm_module(),
            retty,
            "lean_ctor_set_tag",
            &argtys,
        );
        let xv = self.emit_lhs_val(builder, x, "")?;
        let fnty = llvm::function_type(c, retty, &handles(&argtys), false);
        llvm::build_call2(
            c,
            builder,
            fnty,
            f,
            &handles(&[xv, self.const_int8(nat_u64(i))]),
            LString::new(""),
        );
        Ok(())
    }
}

/// `ensureHasDefault' alts`: the last alternative turned into the default when none is.
#[lean_obj::lean_export("Lean.IR.EmitLLVM.ensureHasDefault'")]
pub fn ensure_has_default_prime(alts: LArray<Alt>) -> LArray<Alt> {
    if alts
        .iter()
        .any(crate::compiler_ir::compiler::ir::basic::alt_is_default)
    {
        return alts;
    }
    // `alts.back!` (`Array.get!Internal`: an empty array panics, giving `instInhabitedAlt.default_1`).
    let mut v: Vec<Alt> = alts.iter().cloned().collect();
    let last = match v.pop() {
        Some(a) => a,
        None => lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::<Alt>::from_obj(
                crate::lean_globals::lean::compiler::ir::basic::INST_INHABITED_ALT_DEFAULT_1
                    .get()
                    .clone()
                    .into_obj(),
            ),
            LString::new("Error: index out of bounds"),
        ),
    };
    let body = match last.view() {
        AltView::Ctor { b, .. } | AltView::Default { b } => b.clone(),
        _ => unreachable!(),
    };
    v.push(Alt::default(body));
    LArray::from_vec(v)
}

impl M {
    /// `emitCase builder x xType alts`: a switch on the tag (zero-extended to `i64`), each
    /// alternative's body in its own block; the builder back at its block.
    pub fn emit_case(
        &mut self,
        builder: LLVMBuilder,
        x: &VarId,
        x_type: &IRType,
        alts: &LArray<Alt>,
    ) -> R<()> {
        let c = self.llvmctx;
        let old_bb = llvm::get_insert_block(Obj::boxed(0), builder);
        let tag = self.emit_tag(builder, x, x_type)?;
        let tag = llvm::build_zext(
            c,
            builder,
            tag,
            crate::compiler_ir::compiler::ir::llvm_bindings::i64_type(c),
            LString::new(""),
        );
        let alts = ensure_has_default_prime(alts.clone());
        let ty = ir_type_str(x_type);
        let default_bb = self.builder_append_basic_block(builder, &format!("case_{ty}_default"));
        let num_cases_hint = alts.len() as u64;
        let switch = llvm::build_switch(c, builder, tag, default_bb, num_cases_hint);
        for alt in alts.iter() {
            match alt.view() {
                AltView::Ctor { info, b } => {
                    let destbb = self.builder_append_basic_block(
                        builder,
                        &format!("case_{ty}_{}_{}", name_str(info.name()), info.cidx()),
                    );
                    llvm::add_case(
                        c,
                        switch,
                        self.const_int_size_t(nat_u64(info.cidx())),
                        destbb,
                    );
                    llvm::position_builder_at_end(Obj::boxed(0), builder, destbb);
                    self.emit_fn_body(builder, b)?;
                }
                AltView::Default { b } => {
                    llvm::position_builder_at_end(Obj::boxed(0), builder, default_bb);
                    self.emit_fn_body(builder, b)?;
                }
                _ => unreachable!(),
            }
        }
        llvm::clear_insertion_position(Obj::boxed(0), builder);
        llvm::position_builder_at_end(Obj::boxed(0), builder, old_bb);
        Ok(())
    }

    /// `emitJDecl builder jp ps b`: the join point's block (its body's slots declared first);
    /// the builder back at its block.
    pub fn emit_j_decl(
        &mut self,
        builder: LLVMBuilder,
        jp: &JoinPointId,
        _ps: &LArray<Param>,
        b: &FnBody,
    ) -> R<()> {
        let old_bb = llvm::get_insert_block(Obj::boxed(0), builder);
        let jpbb =
            self.builder_append_basic_block(builder, &format!("jp_{}", Nat::cast_ref(jp.as_obj())));
        self.add_jp_to_state(jp, jpbb);
        llvm::position_builder_at_end(Obj::boxed(0), builder, jpbb);
        self.declare_vars(builder, b)?;
        self.emit_block(builder, b)?;
        llvm::position_builder_at_end(Obj::boxed(0), builder, old_bb);
        Ok(())
    }

    /// `emitUnreachable builder`.
    pub fn emit_unreachable(&self, builder: LLVMBuilder) {
        let c = self.llvmctx;
        let retty = llvm::void_type_in_context(c);
        let f = self.get_or_create_function_prototype(
            self.get_llvm_module(),
            retty,
            "lean_internal_panic_unreachable",
            &[],
        );
        let fnty = llvm::function_type(c, retty, &handles(&[]), false);
        llvm::build_call2(c, builder, fnty, f, &handles(&[]), LString::new(""));
        llvm::build_unreachable(c, builder);
    }

    /// `emitBlock builder b`.
    pub fn emit_block(&mut self, builder: LLVMBuilder, b: &FnBody) -> R<()> {
        let mut b = b.clone();
        loop {
            let next = match b.view() {
                FnBodyView::Jdecl { j, xs, v, b: rest } => {
                    self.emit_j_decl(builder, j, xs, v)?;
                    rest.clone()
                }
                FnBodyView::Vdecl { x, ty, e, b: rest } => {
                    if crate::compiler_ir::compiler::ir::emit_util::is_tail_call_to(
                        &self.main_fn,
                        &b,
                    ) {
                        let main_fn = self.main_fn.clone();
                        return self.emit_tail_call(builder, &main_fn, e);
                    }
                    self.emit_v_decl(builder, x, ty, e)?;
                    rest.clone()
                }
                FnBodyView::Inc {
                    x,
                    n,
                    c,
                    persistent,
                    b: rest,
                } => {
                    if !persistent {
                        self.emit_inc(builder, x, n, c)?;
                    }
                    rest.clone()
                }
                FnBodyView::Dec {
                    x,
                    n,
                    c,
                    persistent,
                    b: rest,
                } => {
                    if !persistent {
                        self.emit_dec(builder, x, n, c)?;
                    }
                    rest.clone()
                }
                FnBodyView::Del { x, b: rest } => {
                    self.emit_del(builder, x)?;
                    rest.clone()
                }
                FnBodyView::SetTag { x, cidx, b: rest } => {
                    self.emit_set_tag(builder, x, cidx)?;
                    rest.clone()
                }
                FnBodyView::Set { x, i, y, b: rest } => {
                    self.emit_set(builder, x, i, y)?;
                    rest.clone()
                }
                FnBodyView::Uset { x, i, y, b: rest } => {
                    self.emit_u_set(builder, x, i, y)?;
                    rest.clone()
                }
                FnBodyView::Sset {
                    x,
                    i,
                    offset,
                    y,
                    ty,
                    b: rest,
                } => {
                    self.emit_s_set(builder, x, i, offset, y, ty)?;
                    rest.clone()
                }
                FnBodyView::Ret { x } => {
                    let (_xty, xv) = self.emit_arg_val(builder, x, "ret_val")?;
                    llvm::build_ret(self.llvmctx, builder, xv);
                    return Ok(());
                }
                FnBodyView::Case { x, x_type, cs, .. } => {
                    return self.emit_case(builder, x, x_type, cs);
                }
                FnBodyView::Jmp { j, ys } => return self.emit_jmp(builder, j, ys),
                FnBodyView::Unreachable => {
                    self.emit_unreachable(builder);
                    return Ok(());
                }
                _ => unreachable!(),
            };
            b = next;
        }
    }

    /// `emitFnBody builder b`: the body's slots, then its code.
    pub fn emit_fn_body(&mut self, builder: LLVMBuilder, b: &FnBody) -> R<()> {
        self.declare_vars(builder, b)?;
        self.emit_block(builder, b)
    }

    /// `emitFnArgs builder needsPackedArgs? llvmfn params`: a slot per parameter, loaded from
    /// the packed `lean_object**` argument or taken from the function's parameters.
    pub fn emit_fn_args(
        &mut self,
        builder: LLVMBuilder,
        needs_packed_args: bool,
        llvmfn: LLVMValue,
        params: &LArray<Param>,
    ) -> R<()> {
        let c = self.llvmctx;
        if needs_packed_args {
            let argsp = llvm::get_param(c, llvmfn, 0);
            for (i, param) in params.iter().enumerate() {
                let argsi = llvm::build_gep2(
                    c,
                    builder,
                    self.void_ptr(),
                    argsp,
                    &handles(&[self.const_int_unsigned(i as u64)]),
                    LString::new(&format!("packed_arg_{i}_slot")),
                );
                let llvmty = self.to_llvm_type(param.ty())?;
                let pv = llvm::build_load2(c, builder, llvmty, argsi, LString::new(""));
                let alloca = self.build_prologue_alloca(builder, llvmty, &format!("arg_{i}"))?;
                llvm::build_store(c, builder, pv, alloca);
                self.add_var_to_state(param.x(), alloca, llvmty);
            }
        } else {
            let n = llvm::count_params(c, llvmfn);
            for i in 0..n {
                // `params[i]!`.
                let param = match params.get(i as usize) {
                    Some(p) => p.clone(),
                    None => lean_types::externs::init::prelude::panic_core(
                        &crate::lean_globals::lean::compiler::ir::basic::INST_INHABITED_PARAM
                            .get()
                            .clone(),
                        LString::new("Error: index out of bounds"),
                    ),
                };
                let llvmty = self.to_llvm_type(param.ty())?;
                let alloca = self.build_prologue_alloca(builder, llvmty, &format!("arg_{i}"))?;
                let arg = llvm::get_param(c, llvmfn, i);
                llvm::build_store(c, builder, arg, alloca);
                self.add_var_to_state(param.x(), alloca, llvmty);
            }
        }
        Ok(())
    }

    /// `emitDeclAux mod builder d`: the definition of a function without `[init]` (a constant as
    /// its `_init_` function, hidden; others exported).
    pub fn emit_decl_aux(&mut self, m: LLVMModule, builder: LLVMBuilder, d: &Decl) -> R<()> {
        let c = self.llvmctx;
        let env = self.get_env();
        let jp_map = mk_jp_params_map(d);
        let saved_jp_map = std::mem::replace(&mut self.jp_map, jp_map);
        let r = (|| -> R<()> {
            if crate::compiler_ir::compiler::init_attr::has_init_attr(
                env.clone(),
                crate::compiler_ir::compiler::ir::basic::decl_name(d),
            ) {
                return Ok(());
            }
            let DeclView::Fdecl {
                f,
                xs,
                r#type: t,
                body: b,
                ..
            } = d.view()
            else {
                return Ok(());
            };
            let base_name = self.to_c_name(f)?;
            let name = if !xs.is_empty() {
                base_name
            } else {
                format!("_init_{base_name}")
            };
            let retty = self.to_llvm_type(t)?;
            let needs_packed_args = xs.len() > closure_max_args()
                && crate::compiler::lcnf::types::entries::is_boxed_name(
                    &crate::compiler_ir::compiler::ir::basic::decl_name(d),
                );
            let mut argtys = Vec::new();
            if needs_packed_args {
                argtys = vec![llvm::pointer_type(c, self.void_ptr())];
            } else {
                for x in xs.iter() {
                    argtys.push(self.to_llvm_type(x.ty())?);
                }
            }
            let fnty = llvm::function_type(c, retty, &handles(&argtys), false);
            let llvmfn = get_or_add_function(c, m, &LString::new(&name), fnty);
            if xs.is_empty() {
                llvm::set_visibility(c, llvmfn, VISIBILITY_HIDDEN);
            } else {
                llvm::set_dll_storage_class(c, llvmfn, DLL_STORAGE_CLASS_EXPORT);
            }
            let saved = (
                std::mem::replace(&mut self.main_fn, f.clone()),
                std::mem::replace(&mut self.main_params, xs.clone()),
            );
            let r = (|| -> R<()> {
                self.var2val.clear();
                self.jp2bb.clear();
                let bb = llvm::append_basic_block_in_context(c, llvmfn, &LString::new("entry"));
                llvm::position_builder_at_end(Obj::boxed(0), builder, bb);
                self.emit_fn_args(builder, needs_packed_args, llvmfn, xs)?;
                self.emit_fn_body(builder, b)
            })();
            self.main_fn = saved.0;
            self.main_params = saved.1;
            r
        })();
        self.jp_map = saved_jp_map;
        r
    }

    /// `emitDecl mod builder d`: `emitDeclAux` on `d` with normalized indices; a failure names the
    /// declaration.
    pub fn emit_decl(&mut self, m: LLVMModule, builder: LLVMBuilder, d: &Decl) -> R<()> {
        let d = crate::compiler_ir::compiler::ir::norm_ids::decl_normalize_ids(d.clone());
        self.emit_decl_aux(m, builder, &d)
            .map_err(|err| format!("emitDecl:\ncompiling:\n{}\nerr:\n{err}\n", decl_str(&d)))
    }

    /// `emitFns mod builder`: the module's declarations, in order.
    pub fn emit_fns(&mut self, m: LLVMModule, builder: LLVMBuilder) -> R<()> {
        let decls: Vec<Decl> =
            crate::compiler_ir::compiler::ir::compiler_m::get_decls(self.get_env())
                .iter()
                .cloned()
                .collect();
        for d in decls.iter().rev() {
            self.emit_decl(m, builder, d)?;
        }
        Ok(())
    }

    /// `callIODeclInitFn builder initFnName world`.
    pub fn call_io_decl_init_fn(
        &self,
        builder: LLVMBuilder,
        init_fn_name: &str,
        world: LLVMValue,
    ) -> LLVMValue {
        self.call_runtime(
            builder,
            self.void_ptr(),
            init_fn_name,
            &[self.void_ptr()],
            &[world],
            "",
        )
    }

    /// `callPureDeclInitFn builder initFnName retty`.
    pub fn call_pure_decl_init_fn(
        &self,
        builder: LLVMBuilder,
        init_fn_name: &str,
        retty: LLVMType,
    ) -> LLVMValue {
        self.call_runtime(builder, retty, init_fn_name, &[], &[], "")
    }
}

/// `(mkVarJPMaps d).2`: each join point's parameters (`CollectMaps.collectDecl`).
fn mk_jp_params_map(d: &Decl) -> HashMap<u64, LArray<Param>> {
    fn go(b: &FnBody, js: &mut HashMap<u64, LArray<Param>>) {
        let mut b = b.clone();
        loop {
            match b.view() {
                FnBodyView::Vdecl { b: rest, .. } => b = rest.clone(),
                FnBodyView::Jdecl { j, xs, v, b: rest } => {
                    go(rest, js);
                    go(v, js);
                    js.insert(jp_idx(j), xs.clone());
                    return;
                }
                FnBodyView::Case { cs, .. } => {
                    for alt in cs.iter() {
                        let body = match alt.view() {
                            AltView::Ctor { b, .. } | AltView::Default { b } => b.clone(),
                            _ => unreachable!(),
                        };
                        go(&body, js);
                    }
                    return;
                }
                _ => {
                    if crate::compiler_ir::compiler::ir::basic::fn_body_is_terminal(&b) {
                        return;
                    }
                    b = crate::compiler_ir::compiler::ir::basic::fn_body_body(&b);
                }
            }
        }
    }
    let mut js = HashMap::new();
    if let DeclView::Fdecl { body, .. } = d.view() {
        go(body, &mut js);
    }
    js
}

impl M {
    /// `emitDeclInit builder parentFn d`: the module initializer's code for `d`: run an `IO Unit`
    /// initializer, an `[init]` declaration's initializer (skipped for a builtin one unless
    /// `builtin`), or a constant's `_init_` function, storing (and marking persistent) the value.
    pub fn emit_decl_init(
        &mut self,
        builder: LLVMBuilder,
        parent_fn: LLVMValue,
        d: &Decl,
    ) -> R<()> {
        let c = self.llvmctx;
        let env = self.get_env();
        let dname = crate::compiler_ir::compiler::ir::basic::decl_name(d);
        let dn = name_str(&dname);
        let result_type = crate::compiler_ir::compiler::ir::basic::decl_result_type(d);
        if crate::compiler_ir::compiler::init_attr::is_io_unit_init_fn(env.clone(), dname.clone()) {
            let world = self.call_lean_io_mk_world(builder);
            let resv = self.call_io_decl_init_fn(builder, &self.to_c_name(&dname)?, world);
            let err = self.call_lean_io_result_is_error(builder, resv, "is_error");
            self.build_if_then_(
                builder,
                &format!("init_{dn}_isError"),
                err,
                &mut |m, builder| {
                    llvm::build_ret(m.llvmctx, builder, resv);
                    Ok(ShouldForwardControlFlow::No)
                },
            )?;
        } else if crate::compiler_ir::compiler::ir::basic::decl_params(d).is_empty() {
            match crate::compiler_ir::compiler::init_attr::get_init_fn_name_for_q(
                env.clone(),
                dname.clone(),
            )
            .get()
            {
                Some(init_fn) => {
                    let llvmty = self.to_llvm_type(&result_type)?;
                    let dslot = get_or_add_global(
                        c,
                        self.get_llvm_module(),
                        &LString::new(&self.to_c_name(&dname)?),
                        llvmty,
                    );
                    llvm::set_initializer(c, dslot, llvm::get_undef(c, llvmty));
                    let init_bb =
                        self.builder_append_basic_block(builder, &format!("do_{dn}_init"));
                    let rest_bb =
                        self.builder_append_basic_block(builder, &format!("post_{dn}_init"));
                    let check_builtin =
                        crate::compiler_ir::compiler::init_attr::get_builtin_init_fn_name_for_q(
                            env.clone(),
                            dname.clone(),
                        )
                        .get()
                        .is_some();
                    if check_builtin {
                        let builtin_param = llvm::get_param(c, parent_fn, 0);
                        let cond =
                            self.build_lean_bool_true_q(builder, builtin_param, "is_builtin_true");
                        llvm::build_cond_br(c, builder, cond, init_bb, rest_bb);
                    } else {
                        llvm::build_br(c, builder, init_bb);
                    }
                    llvm::position_builder_at_end(Obj::boxed(0), builder, init_bb);
                    let world = self.call_lean_io_mk_world(builder);
                    let resv = self.call_io_decl_init_fn(builder, &self.to_c_name(init_fn)?, world);
                    let err =
                        self.call_lean_io_result_is_error(builder, resv, &format!("{dn}_is_error"));
                    self.build_if_then_(
                        builder,
                        &format!("init_{dn}_isError"),
                        err,
                        &mut |m, builder| {
                            llvm::build_ret(m.llvmctx, builder, resv);
                            Ok(ShouldForwardControlFlow::No)
                        },
                    )?;
                    if is_scalar(&result_type) {
                        let dval =
                            self.call_lean_io_result_get_value(builder, resv, &format!("{dn}_res"));
                        let dval = self.call_unbox_for_type(builder, &result_type, dval, "")?;
                        llvm::build_store(c, builder, dval, dslot);
                    } else {
                        let dval =
                            self.call_lean_io_result_get_value(builder, resv, &format!("{dn}_res"));
                        llvm::build_store(c, builder, dval, dslot);
                        self.call_lean_mark_persistent_fn(builder, dval);
                    }
                    llvm::build_br(c, builder, rest_bb);
                    llvm::position_builder_at_end(Obj::boxed(0), builder, rest_bb);
                }
                None => {
                    let llvmty = self.to_llvm_type(&result_type)?;
                    let dslot = get_or_add_global(
                        c,
                        self.get_llvm_module(),
                        &LString::new(&self.to_c_name(&dname)?),
                        llvmty,
                    );
                    llvm::set_initializer(c, dslot, llvm::get_undef(c, llvmty));
                    let dval = self.call_pure_decl_init_fn(
                        builder,
                        &self.to_c_init_name(&dname)?,
                        self.to_llvm_type(&result_type)?,
                    );
                    llvm::build_store(c, builder, dval, dslot);
                    if crate::compiler_ir::compiler::ir::basic::ir_type_is_obj(&result_type) {
                        self.call_lean_mark_persistent_fn(builder, dval);
                    }
                }
            }
        }
        Ok(())
    }

    /// `callModInitFn builder modName pkg? input world retName`.
    pub fn call_mod_init_fn(
        &self,
        builder: LLVMBuilder,
        mod_name: &Name,
        pkg: &lean_types::Option<LString>,
        input: LLVMValue,
        world: LLVMValue,
        ret_name: &str,
    ) -> LLVMValue {
        // `IRPhases.all`.
        let fn_name =
            crate::compiler_ir::compiler::name_mangling::mk_module_initialization_function_name(
                mod_name.clone(),
                pkg,
                lean_types::lean::setup::IRPhases::from_repr(2),
            );
        self.call_runtime(
            builder,
            self.void_ptr(),
            fn_name.as_str(),
            &[
                crate::compiler_ir::compiler::ir::llvm_bindings::i8_type(self.llvmctx),
                self.void_ptr(),
            ],
            &[input, world],
            ret_name,
        )
    }

    /// `emitInitFn mod builder`: the module initializer (run once): the imports' initializers,
    /// then the declarations'.
    pub fn emit_init_fn(&mut self, m: LLVMModule, builder: LLVMBuilder) -> R<()> {
        use lean_types::lean::setup::ImportApi as _;
        let c = self.llvmctx;
        let env = self.get_env();
        let mod_name = self.get_mod_name();
        let pkg = crate::compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_q(
            env.clone(),
        );
        let init_fn_ty = llvm::function_type(
            c,
            self.void_ptr(),
            &handles(&[
                crate::compiler_ir::compiler::ir::llvm_bindings::i8_type(c),
                self.void_ptr(),
            ]),
            false,
        );
        let init_fn_name =
            crate::compiler_ir::compiler::name_mangling::mk_module_initialization_function_name(
                mod_name.clone(),
                &pkg,
                lean_types::lean::setup::IRPhases::from_repr(2),
            );
        let init_fn = get_or_add_function(c, m, &init_fn_name, init_fn_ty);
        llvm::set_dll_storage_class(c, init_fn, DLL_STORAGE_CLASS_EXPORT);
        let entry_bb = llvm::append_basic_block_in_context(c, init_fn, &LString::new("entry"));
        llvm::position_builder_at_end(Obj::boxed(0), builder, entry_bb);
        let ginit_ty = crate::compiler_ir::compiler::ir::llvm_bindings::i1_type(c);
        let mangled = crate::compiler_ir::compiler::name_mangling::name_mangle(
            mod_name.clone(),
            LString::new("l_"),
        );
        let ginit_slot = get_or_add_global(
            c,
            m,
            &LString::new(&format!("{}_G_initialized", mangled.as_str())),
            ginit_ty,
        );
        llvm::set_visibility(c, ginit_slot, VISIBILITY_HIDDEN);
        llvm::set_initializer(
            c,
            ginit_slot,
            crate::compiler_ir::compiler::ir::llvm_bindings::const_false(c),
        );
        let ginit_v = llvm::build_load2(c, builder, ginit_ty, ginit_slot, LString::new("init_v"));
        self.build_if_then_(builder, "isGInitialized", ginit_v, &mut |m, builder| {
            let box0 = m.call_lean_box(builder, m.const_int_size_t(0), "box0");
            let out = m.call_lean_io_result_mk_ok(builder, box0, "retval");
            llvm::build_ret(m.llvmctx, builder, out);
            Ok(ShouldForwardControlFlow::No)
        })?;
        llvm::build_store(
            c,
            builder,
            crate::compiler_ir::compiler::ir::llvm_bindings::const_true(c),
            ginit_slot,
        );
        for import_ in crate::env::environment::imports(&env).iter() {
            let module = import_.module().clone();
            let builtin = llvm::get_param(c, init_fn, 0);
            let world = self.call_lean_io_mk_world(builder);
            let Some(idx) = crate::env::environment::get_module_idx_q(&env, &module)
                .get()
                .cloned()
            else {
                return Err("(internal) import without module index".to_string());
            };
            let pkg =
                crate::compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_by_idx_q(
                    &env, &idx,
                );
            let mm = crate::compiler_ir::compiler::name_mangling::name_mangle(
                module.clone(),
                LString::new("l_"),
            );
            let res = self.call_mod_init_fn(
                builder,
                &module,
                &pkg,
                builtin,
                world,
                &format!("res_{}", mm.as_str()),
            );
            let err = self.call_lean_io_result_is_error(
                builder,
                res,
                &format!("res_is_error_{}", mm.as_str()),
            );
            self.build_if_then_(
                builder,
                &format!("IsError{}", mm.as_str()),
                err,
                &mut |m, builder| {
                    llvm::build_ret(m.llvmctx, builder, res);
                    Ok(ShouldForwardControlFlow::No)
                },
            )?;
            self.call_lean_dec_ref(builder, res);
        }
        let decls: Vec<Decl> = crate::compiler_ir::compiler::ir::compiler_m::get_decls(env.clone())
            .iter()
            .cloned()
            .collect();
        for d in decls.iter().rev() {
            self.emit_decl_init(builder, init_fn, d)?;
        }
        let box0 = self.call_lean_box(builder, self.const_int_size_t(0), "box0");
        let out = self.call_lean_io_result_mk_ok(builder, box0, "retval");
        llvm::build_ret(c, builder, out);
        Ok(())
    }

    /// `callLeanInitialize builder`.
    pub fn call_lean_initialize(&self, builder: LLVMBuilder) {
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_initialize",
            &[],
            &[],
            "",
        );
    }

    /// `callLeanSetupLibUV builder argc argv`: `lean_setup_args` (declared returning `int`, called
    /// as returning `char**`).
    pub fn call_lean_setup_lib_uv(
        &self,
        builder: LLVMBuilder,
        argc: LLVMValue,
        argv: LLVMValue,
    ) -> LLVMValue {
        let c = self.llvmctx;
        let int_ty = crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(c);
        let char_ptr_ptr_ty = llvm::pointer_type(
            c,
            llvm::pointer_type(
                c,
                crate::compiler_ir::compiler::ir::llvm_bindings::i8_type(c),
            ),
        );
        let argtys = [int_ty, char_ptr_ptr_ty];
        let fnty = llvm::function_type(c, char_ptr_ptr_ty, &handles(&argtys), false);
        let f = self.get_or_create_function_prototype(
            self.get_llvm_module(),
            int_ty,
            "lean_setup_args",
            &argtys,
        );
        llvm::build_call2(
            c,
            builder,
            fnty,
            f,
            &handles(&[argc, argv]),
            LString::new(""),
        )
    }

    /// `callLeanInitializeRuntimeModule builder`.
    pub fn call_lean_initialize_runtime_module(&self, builder: LLVMBuilder) {
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_initialize_runtime_module",
            &[],
            &[],
            "",
        );
    }

    /// `callLeanSetPanicMessages builder enable?`.
    pub fn call_lean_set_panic_messages(&self, builder: LLVMBuilder, enable: LLVMValue) {
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_set_panic_messages",
            &[crate::compiler_ir::compiler::ir::llvm_bindings::i1_type(
                self.llvmctx,
            )],
            &[enable],
            "",
        );
    }

    /// `callLeanIOMarkEndInitialization builder`.
    pub fn call_lean_io_mark_end_initialization(&self, builder: LLVMBuilder) {
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_io_mark_end_initialization",
            &[],
            &[],
            "",
        );
    }

    /// `callLeanIOResultIsOk builder arg name`.
    pub fn call_lean_io_result_is_ok(
        &self,
        builder: LLVMBuilder,
        arg: LLVMValue,
        name: &str,
    ) -> LLVMValue {
        self.call_runtime(
            builder,
            crate::compiler_ir::compiler::ir::llvm_bindings::i1_type(self.llvmctx),
            "lean_io_result_is_ok",
            &[self.void_ptr()],
            &[arg],
            name,
        )
    }

    /// `callLeanInitTaskManager builder`.
    pub fn call_lean_init_task_manager(&self, builder: LLVMBuilder) {
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_init_task_manager",
            &[],
            &[],
            "",
        );
    }

    /// `callLeanFinalizeTaskManager builder`.
    pub fn call_lean_finalize_task_manager(&self, builder: LLVMBuilder) {
        self.call_runtime(
            builder,
            self.void_ptr(),
            "lean_finalize_task_manager",
            &[],
            &[],
            "",
        );
    }

    /// `callLeanUnboxUint32 builder v name`.
    pub fn call_lean_unbox_uint32(
        &self,
        builder: LLVMBuilder,
        v: LLVMValue,
        name: &str,
    ) -> LLVMValue {
        self.call_runtime(
            builder,
            crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(self.llvmctx),
            "lean_unbox_uint32",
            &[self.void_ptr()],
            &[v],
            name,
        )
    }

    /// `callLeanIOResultShowError builder v name`.
    pub fn call_lean_io_result_show_error(&self, builder: LLVMBuilder, v: LLVMValue, name: &str) {
        self.call_runtime(
            builder,
            llvm::void_type_in_context(self.llvmctx),
            "lean_io_result_show_error",
            &[self.void_ptr()],
            &[v],
            name,
        );
    }

    /// `callLeanMainFn builder argv? world name`: `_lean_main` with the argument list, if any, and
    /// the world.
    pub fn call_lean_main_fn(
        &self,
        builder: LLVMBuilder,
        argv: Option<LLVMValue>,
        world: LLVMValue,
        name: &str,
    ) -> LLVMValue {
        let voidptr = self.void_ptr();
        let argtys: Vec<LLVMType> = if argv.is_some() {
            vec![voidptr, voidptr]
        } else {
            vec![voidptr]
        };
        let args: Vec<LLVMValue> = match argv {
            Some(argv) => vec![argv, world],
            None => vec![world],
        };
        self.call_runtime(
            builder,
            voidptr,
            lean_main_fn().as_str(),
            &argtys,
            &args,
            name,
        )
    }
}

impl M {
    /// `emitMainFn mod builder`: the C `main`: runtime setup, the module initializer, the
    /// argument list (for a two-argument `main`), `_lean_main`, and its result as the exit code.
    pub fn emit_main_fn(&mut self, m: LLVMModule, builder: LLVMBuilder) -> R<()> {
        let c = self.llvmctx;
        let main_name = Name::str(Name::anonymous(), LString::new("main"));
        let d = self.get_decl(&main_name)?;
        let xs = match d.view() {
            DeclView::Fdecl { xs, .. } => xs.clone(),
            _ => return Err("Function declaration expected for 'main'".to_string()),
        };
        if !(xs.len() == 2 || xs.len() == 1) {
            return Err(format!(
                "Invalid main function, main expected to have '2' or '1' arguments, found '{}' arguments",
                xs.len()
            ));
        }
        let env = self.get_env();
        let uses_lean_api = crate::compiler_ir::compiler::ir::emit_util::uses_module_from(
            &env,
            &Name::str(Name::anonymous(), LString::new("Lean")),
        );
        let main_ty = llvm::function_type(
            c,
            crate::compiler_ir::compiler::ir::llvm_bindings::i64_type(c),
            &handles(&[
                crate::compiler_ir::compiler::ir::llvm_bindings::i64_type(c),
                llvm::pointer_type(c, self.void_ptr()),
            ]),
            false,
        );
        let main = get_or_add_function(c, m, &LString::new("main"), main_ty);
        let entry = llvm::append_basic_block_in_context(c, main, &LString::new("entry"));
        llvm::position_builder_at_end(Obj::boxed(0), builder, entry);
        let inty = self.void_ptr();
        let inslot = self.build_prologue_alloca(builder, llvm::pointer_type(c, inty), "in")?;
        let resty = self.void_ptr();
        let res = self.build_prologue_alloca(builder, llvm::pointer_type(c, resty), "res")?;
        let argcval = llvm::get_param(c, main, 0);
        let argvval = llvm::get_param(c, main, 1);
        let trunc_argcval = llvm::build_sext_or_trunc(
            c,
            builder,
            argcval,
            crate::compiler_ir::compiler::ir::llvm_bindings::i32_type(c),
            LString::new(""),
        );
        let argvval = self.call_lean_setup_lib_uv(builder, trunc_argcval, argvval);
        if uses_lean_api {
            self.call_lean_initialize(builder);
        } else {
            self.call_lean_initialize_runtime_module(builder);
        }
        // Panic messages are off while initializing (issue #534).
        self.call_lean_set_panic_messages(
            builder,
            crate::compiler_ir::compiler::ir::llvm_bindings::const_false(c),
        );
        let world = self.call_lean_io_mk_world(builder);
        let mod_name = self.get_mod_name();
        let pkg = crate::compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_q(
            env.clone(),
        );
        let resv = self.call_mod_init_fn(
            builder,
            &mod_name,
            &pkg,
            self.const_int8(1),
            world,
            &format!("{}_init_out", name_str(&mod_name)),
        );
        llvm::build_store(c, builder, resv, res);
        self.call_lean_set_panic_messages(
            builder,
            crate::compiler_ir::compiler::ir::llvm_bindings::const_true(c),
        );
        self.call_lean_io_mark_end_initialization(builder);
        let resv = llvm::build_load2(c, builder, resty, res, LString::new("resv"));
        let res_is_ok = self.call_lean_io_result_is_ok(builder, resv, "res_is_ok");
        let two_args = xs.len() == 2;
        self.build_if_then_(builder, "resIsOkBranches", res_is_ok, &mut |me, builder| {
            me.call_lean_dec_ref(builder, resv);
            me.call_lean_init_task_manager(builder);
            if two_args {
                let inv = me.call_lean_box(builder, me.const_int_size_t(0), "inv");
                llvm::build_store(c, builder, inv, inslot);
                let ity = size_t_type(c);
                let islot = me.build_prologue_alloca(builder, ity, "islot")?;
                llvm::build_store(c, builder, argcval, islot);
                me.build_while_(
                    builder,
                    "argv",
                    &mut |me, builder| {
                        let iv = llvm::build_load2(c, builder, ity, islot, LString::new("iv"));
                        Ok(llvm::build_icmp(
                            c,
                            builder,
                            INT_PREDICATE_UGT,
                            iv,
                            me.const_int_size_t(1),
                            LString::new("i_gt_1"),
                        ))
                    },
                    &mut |me, builder| {
                        let iv = llvm::build_load2(c, builder, ity, islot, LString::new("iv"));
                        let iv_next = llvm::build_sub(
                            c,
                            builder,
                            iv,
                            me.const_int_size_t(1),
                            LString::new("iv.next"),
                        );
                        llvm::build_store(c, builder, iv_next, islot);
                        let nv = me.call_lean_alloc_ctor(builder, 1, 2, 0, "nv");
                        let argv_i_next_slot = llvm::build_gep2(
                            c,
                            builder,
                            me.void_ptr(),
                            argvval,
                            &handles(&[iv_next]),
                            LString::new("argv.i.next.slot"),
                        );
                        let argv_i_next_val = llvm::build_load2(
                            c,
                            builder,
                            me.void_ptr(),
                            argv_i_next_slot,
                            LString::new("argv.i.next.val"),
                        );
                        let argv_i_next_val_str =
                            me.call_lean_mk_string(builder, argv_i_next_val, "arg.i.next.val.str");
                        me.call_lean_ctor_set(
                            builder,
                            nv,
                            me.const_int_unsigned(0),
                            argv_i_next_val_str,
                        );
                        let inv = llvm::build_load2(c, builder, inty, inslot, LString::new("inv"));
                        me.call_lean_ctor_set(builder, nv, me.const_int_unsigned(1), inv);
                        llvm::build_store(c, builder, nv, inslot);
                        Ok(())
                    },
                )?;
                let world = me.call_lean_io_mk_world(builder);
                let inv = llvm::build_load2(c, builder, inty, inslot, LString::new("inv"));
                let resv = me.call_lean_main_fn(builder, Some(inv), world, "resv");
                llvm::build_store(c, builder, resv, res);
                Ok(ShouldForwardControlFlow::Yes)
            } else {
                let world = me.call_lean_io_mk_world(builder);
                let resv = me.call_lean_main_fn(builder, None, world, "resv");
                llvm::build_store(c, builder, resv, res);
                Ok(ShouldForwardControlFlow::Yes)
            }
        })?;
        // `IO _`: `UInt32` or `(P)Unit` (`env.find? `main |>.get!`).
        let ci = match crate::env::environment::find_q(env.clone(), main_name.clone(), false).get()
        {
            Some(ci) => ci.clone(),
            None => lean_types::externs::init::prelude::panic_core(
                &crate::lean_globals::lean::declaration::INST_INHABITED_CONSTANT_INFO
                    .get()
                    .clone(),
                LString::new("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none"),
            ),
        };
        let ret_ty = crate::data::vocab::expr::get_forall_body(
            &crate::data::vocab::declaration::ci_type(&ci),
        );
        let ret_ty = crate::data::vocab::expr::app_arg_bang(&ret_ty);
        self.call_lean_finalize_task_manager(builder);
        let resv = llvm::build_load2(c, builder, resty, res, LString::new("resv"));
        let res_is_ok = self.call_lean_io_result_is_ok(builder, resv, "res_is_ok");
        let uint32 = Name::str(Name::anonymous(), LString::new("UInt32"));
        let returns_uint32 = crate::data::vocab::expr::const_name_q(&ret_ty).get() == Some(&uint32);
        self.build_if_then_else_(
            builder,
            "res.is.ok",
            res_is_ok,
            &mut |me, builder| {
                if returns_uint32 {
                    let resv = llvm::build_load2(c, builder, resty, res, LString::new("resv"));
                    let io_val = me.call_lean_io_result_get_value(builder, resv, "io_val");
                    let retv = me.call_lean_unbox_uint32(builder, io_val, "retv");
                    let retv = llvm::build_sext(
                        c,
                        builder,
                        retv,
                        crate::compiler_ir::compiler::ir::llvm_bindings::i64_type(c),
                        LString::new("retv_sext"),
                    );
                    me.call_lean_dec_ref(builder, resv);
                    llvm::build_ret(c, builder, retv);
                } else {
                    me.call_lean_dec_ref(builder, resv);
                    llvm::build_ret(c, builder, me.const_int64(0));
                }
                Ok(ShouldForwardControlFlow::No)
            },
            &mut |me, builder| {
                let resv = llvm::build_load2(c, builder, resty, res, LString::new("resv"));
                me.call_lean_io_result_show_error(builder, resv, "");
                me.call_lean_dec_ref(builder, resv);
                llvm::build_ret(c, builder, me.const_int64(1));
                Ok(ShouldForwardControlFlow::No)
            },
        )?;
        llvm::build_unreachable(c, builder);
        Ok(())
    }

    /// `hasMainFn`: the module defines `main`.
    pub fn has_main_fn(&self) -> bool {
        let main_name = Name::str(Name::anonymous(), LString::new("main"));
        crate::compiler_ir::compiler::ir::compiler_m::get_decls(self.get_env())
            .iter()
            .any(|d| crate::compiler_ir::compiler::ir::basic::decl_name(d) == main_name)
    }

    /// `emitMainFnIfNeeded mod builder`.
    pub fn emit_main_fn_if_needed(&mut self, m: LLVMModule, builder: LLVMBuilder) -> R<()> {
        if self.has_main_fn() {
            self.emit_main_fn(m, builder)?;
        }
        Ok(())
    }

    /// `main`: the declarations, the definitions, the module initializer and the C `main`.
    pub fn main(&mut self) -> R<()> {
        self.emit_fn_decls()?;
        let builder = llvm::create_builder_in_context(self.llvmctx);
        let m = self.get_llvm_module();
        self.emit_fns(m, builder)?;
        self.emit_init_fn(m, builder)?;
        self.emit_main_fn_if_needed(m, builder)
    }
}

type IoError = lean_types::init::system::io_error::Error;

/// `getLeanHBcPath`: `<lib dir>/lean.h.bc`.
#[lean_obj::lean_export("Lean.IR.getLeanHBcPath", io, boxed)]
pub fn get_lean_h_bc_path() -> Result<lean_types::init::system::file_path::FilePath, IoError> {
    use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
    let lib = crate::data::util::path::get_lib_dir(crate::data::util::path::get_build_dir()?)?;
    Ok(slean_init::system::init::system::file_path::join(
        lib,
        FilePath::mk(LString::new("lean.h.bc")),
    ))
}

/// `getModuleGlobals mod`: the module's globals, in order.
#[lean_obj::lean_export("Lean.IR.getModuleGlobals", io, boxed, types(x1 = "usize"))]
pub fn get_module_globals(
    llvmctx: usize,
    m: LLVMModule,
) -> Result<LArray<lean_types::Boxed<usize>>, IoError> {
    Ok(handles(&module_globals(llvmctx, m)))
}

fn module_globals(llvmctx: usize, m: LLVMModule) -> Vec<LLVMValue> {
    let mut acc = Vec::new();
    let mut v = llvm::get_first_global(llvmctx, m);
    while !crate::compiler_ir::compiler::ir::llvm_bindings::value_is_null(llvmctx, v) {
        acc.push(v);
        v = llvm::get_next_global(llvmctx, v);
    }
    acc
}

/// `getModuleFunctions mod`: the module's functions, in order.
#[lean_obj::lean_export("Lean.IR.getModuleFunctions", io, boxed, types(x1 = "usize"))]
pub fn get_module_functions(
    llvmctx: usize,
    m: LLVMModule,
) -> Result<LArray<lean_types::Boxed<usize>>, IoError> {
    Ok(handles(&module_functions(llvmctx, m)))
}

fn module_functions(llvmctx: usize, m: LLVMModule) -> Vec<LLVMValue> {
    let mut acc = Vec::new();
    let mut v = llvm::get_first_function(llvmctx, m);
    while !crate::compiler_ir::compiler::ir::llvm_bindings::value_is_null(llvmctx, v) {
        acc.push(v);
        v = llvm::get_next_function(llvmctx, v);
    }
    acc
}

/// `Lean.IR.emitLLVM env modName filepath` (`lean_ir_emit_llvm`): the module's bitcode, linked
/// with the runtime's (`lean.h.bc`, whose definitions become internal), verified and written.
#[lean_obj::lean_export("Lean.IR.emitLLVM", symbol = "lean_ir_emit_llvm", io, boxed)]
pub fn emit_llvm(env: LeanEnvironment, mod_name: Name, filepath: LString) -> Result<(), IoError> {
    use lean_types::init::system::io_error::ErrorApi as _;
    llvm::initialize_target_info();
    let llvmctx = llvm::create_context();
    let module = llvm::create_module(llvmctx, &LString::new(&name_str(&mod_name)));
    let mut m = M {
        llvmctx,
        env,
        mod_name,
        jp_map: HashMap::new(),
        main_fn: Name::anonymous(),
        main_params: LArray::new(),
        llvmmodule: module,
        var2val: HashMap::new(),
        jp2bb: HashMap::new(),
    };
    match m.main() {
        Ok(()) => {
            let path = get_lean_h_bc_path()?;
            let membuf = llvm::create_memory_buffer_with_contents_of_file(
                llvmctx,
                lean_types::init::system::file_path::FilePathApi::to_string(&path),
            );
            let modruntime = llvm::parse_bitcode(llvmctx, membuf);
            // The names first: linking invalidates pointers into `modruntime`.
            let runtime_globals: Vec<LString> = module_globals(llvmctx, modruntime)
                .into_iter()
                .map(|g| llvm::get_value_name2(llvmctx, g))
                .collect();
            // Intrinsics and declarations (`lean_inc_ref_cold`) keep their linkage.
            let runtime_functions: Vec<LString> = module_functions(llvmctx, modruntime)
                .into_iter()
                .filter(|f| !llvm::is_declaration(llvmctx, *f))
                .map(|f| llvm::get_value_name2(llvmctx, f))
                .collect();
            llvm::link_modules(llvmctx, module, modruntime);
            for name in &runtime_globals {
                let Some(global) = llvm::get_named_global(llvmctx, module, name)
                    .get()
                    .map(|g| g.get())
                else {
                    return Err(IoError::user_error(LString::new(&format!(
                        "ERROR: linked module must have global from runtime module: '{}'",
                        name.as_str()
                    ))));
                };
                llvm::set_linkage(llvmctx, global, LINKAGE_INTERNAL);
            }
            for name in &runtime_functions {
                let Some(f) = llvm::get_named_function(llvmctx, module, name)
                    .get()
                    .map(|g| g.get())
                else {
                    return Err(IoError::user_error(LString::new(&format!(
                        "ERROR: linked module must have function from runtime module: '{}'",
                        name.as_str()
                    ))));
                };
                llvm::set_linkage(llvmctx, f, LINKAGE_INTERNAL);
            }
            if let Some(err) = llvm::verify_module(llvmctx, module).get() {
                return Err(IoError::user_error(err.clone()));
            }
            llvm::write_bitcode_to_file(llvmctx, module, &filepath);
            llvm::dispose_module(llvmctx, module);
            Ok(())
        }
        Err(err) => Err(IoError::user_error(LString::new(&err))),
    }
}

/// `emitLhsSlot_ x` (Lean.Compiler.IR.EmitLLVM), exported for compiled callers: the variable's
/// type and slot from the state's `var2val`, else `throw s!"unable to find variable {x}"`.
#[lean_obj::lean_export("Lean.IR.EmitLLVM.emitLhsSlot_", io, boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed)]
pub fn emit_lhs_slot_export(
    _llvmctx: usize,
    x: VarId,
    st: &lean_types::init::system::st::Ref<Obj, lean_types::lean::compiler::ir::emit_llvm::State>,
    _ctx: &lean_types::lean::compiler::ir::emit_llvm::Context,
) -> Result<
    lean_types::init::prelude::Except<
        LString,
        lean_types::Prod<lean_types::Boxed<usize>, lean_types::Boxed<usize>>,
    >,
    IoError,
> {
    use lean_types::init::prelude::{Except, ExceptApi as _};
    use lean_types::lean::compiler::ir::basic::VarIdApi as _;
    use lean_types::lean::compiler::ir::emit_llvm::StateApi as _;
    type Slot = lean_types::Prod<lean_types::Boxed<usize>, lean_types::Boxed<usize>>;
    let state = lean_obj::monad::LeanRef::<lean_types::lean::compiler::ir::emit_llvm::State>::new(
        st.as_obj().clone(),
    )
    .expect("emitLhsSlot_: the state is a reference")
    .get();
    // `state.var2val[x]?`: keys are unique, and `VarId`'s `BEq` compares indices.
    let found = slean_rt::containers::hash_map::raw::fold(
        state.var2val().as_obj(),
        None,
        |acc: Option<Slot>, k, v| {
            acc.or_else(|| (VarId::cast_ref(k).idx() == x.idx()).then(|| Slot::cast_ref(v).clone()))
        },
    );
    Ok(match found {
        Some(v) => Except::ok(v),
        None => Except::error(LString::new(&format!(
            "unable to find variable {}",
            var_str(&x)
        ))),
    })
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_ir_emitllvm_insttostringrefcountkind_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_IR_EmitLLVM_instToStringRefcountKind___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.IR.EmitLLVM.instToStringRefcountKind", module = "Lean.Compiler.IR.EmitLLVM")] pub c_l_lean_ir_emitllvm_insttostringrefcountkind "Lean.IR.EmitLLVM.instToStringRefcountKind" = { obj(p_l_lean_ir_emitllvm_insttostringrefcountkind_lam_0_boxed_0()) } }
}
