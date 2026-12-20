//! Port of `Lean.Compiler.IR.Basic` (`src/Lean/Compiler/IR/Basic.lean`): λPure/λRc's IR — the
//! types' helpers, function bodies' shape operations, declarations, the local context and alpha
//! equivalence. The data types (and their derived instances) stay Lean's: compiled code and the
//! interpreter read them.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::extern_attr::ExternAttrData;
use lean_types::lean::compiler::ir::basic::DeclInfoApi as _;
use lean_types::lean::compiler::ir::basic::{
    Alt, AltApi, AltView, Arg, ArgView, CtorInfo, CtorInfoApi, CtorInfoView, Decl, DeclApi,
    DeclInfo, DeclView, Expr, ExprView, FnBody, FnBodyApi, FnBodyView, IRType, IRTypeApi,
    IRTypeView, JoinPointId, LitVal, LitValView, LocalContextEntry, LocalContextEntryApi,
    LocalContextEntryView, Param, ParamApi, VarId,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::{Option as LOption, OptionApi, Prod, ProdApi};
use slean_rt::containers::{TreeMapExt, TreeSetExt};
use std::cmp::Ordering;

/// `Lean.IR.Index`'s order (`compare` on `Nat`), the key order of the IR's tree maps.
pub fn index_cmp(a: &Nat, b: &Nat) -> Ordering {
    a.cmp(b)
}

/// The index of a variable (`VarId` is represented by its `idx`).
pub fn var_idx(x: &VarId) -> &Nat {
    Nat::cast_ref(x.as_obj())
}

/// The index of a join point (`JoinPointId` is represented by its `idx`).
pub fn jp_idx(j: &JoinPointId) -> &Nat {
    Nat::cast_ref(j.as_obj())
}

/// `Lean.IR.Index.lt`.
#[lean_obj::lean_export("Lean.IR.Index.lt", boxed)]
pub fn index_lt(a: &Nat, b: &Nat) -> bool {
    a < b
}

/// `instBEqIRType` (derived): structural equality.
pub fn ir_type_beq(a: &IRType, b: &IRType) -> bool {
    match (a.view(), b.view()) {
        (
            IRTypeView::Struct {
                lean_type_name: n1,
                types: t1,
            },
            IRTypeView::Struct {
                lean_type_name: n2,
                types: t2,
            },
        ) => n1.get() == n2.get() && ir_types_beq(t1, t2),
        (
            IRTypeView::Union {
                lean_type_name: n1,
                types: t1,
            },
            IRTypeView::Union {
                lean_type_name: n2,
                types: t2,
            },
        ) => n1 == n2 && ir_types_beq(t1, t2),
        (IRTypeView::Struct { .. }, _) | (_, IRTypeView::Struct { .. }) => false,
        (IRTypeView::Union { .. }, _) | (_, IRTypeView::Union { .. }) => false,
        // The other constructors are scalars: equal when they are the same constructor.
        _ => a.as_obj().unbox() == b.as_obj().unbox(),
    }
}

fn ir_types_beq(a: &LArray<IRType>, b: &LArray<IRType>) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| ir_type_beq(x, y))
}

/// `Lean.IR.IRType.isScalar`.
#[lean_obj::lean_export("Lean.IR.IRType.isScalar", boxed)]
pub fn ir_type_is_scalar(t: &IRType) -> bool {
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

/// `Lean.IR.IRType.isObj`.
#[lean_obj::lean_export("Lean.IR.IRType.isObj", boxed)]
pub fn ir_type_is_obj(t: &IRType) -> bool {
    matches!(
        t.view(),
        IRTypeView::Object | IRTypeView::Tagged | IRTypeView::Tobject | IRTypeView::Void
    )
}

/// `Lean.IR.IRType.isPossibleRef`.
#[lean_obj::lean_export("Lean.IR.IRType.isPossibleRef", boxed)]
pub fn ir_type_is_possible_ref(t: &IRType) -> bool {
    matches!(t.view(), IRTypeView::Object | IRTypeView::Tobject)
}

/// `Lean.IR.IRType.isDefiniteRef`.
#[lean_obj::lean_export("Lean.IR.IRType.isDefiniteRef", boxed)]
pub fn ir_type_is_definite_ref(t: &IRType) -> bool {
    matches!(t.view(), IRTypeView::Object)
}

/// `Lean.IR.IRType.isErased`.
#[lean_obj::lean_export("Lean.IR.IRType.isErased", boxed)]
pub fn ir_type_is_erased(t: &IRType) -> bool {
    matches!(t.view(), IRTypeView::Erased)
}

/// `Lean.IR.IRType.isVoid`.
#[lean_obj::lean_export("Lean.IR.IRType.isVoid", boxed)]
pub fn ir_type_is_void(t: &IRType) -> bool {
    matches!(t.view(), IRTypeView::Void)
}

/// `Lean.IR.IRType.boxed`: the type of the boxed form of a value of type `t`.
#[lean_obj::lean_export("Lean.IR.IRType.boxed", boxed)]
pub fn ir_type_boxed(t: &IRType) -> IRType {
    match t.view() {
        IRTypeView::Object | IRTypeView::Float | IRTypeView::Float32 => IRType::object(),
        IRTypeView::Void | IRTypeView::Tagged | IRTypeView::Uint8 | IRTypeView::Uint16 => {
            IRType::tagged()
        }
        _ => IRType::tobject(),
    }
}

/// `instBEqVarId` (derived).
pub fn var_id_beq(a: &VarId, b: &VarId) -> bool {
    var_idx(a) == var_idx(b)
}

/// `Lean.IR.Arg.beq`.
#[lean_obj::lean_export("Lean.IR.Arg.beq", boxed)]
pub fn arg_beq(a: &Arg, b: &Arg) -> bool {
    match (a.view(), b.view()) {
        (ArgView::Var { id: x }, ArgView::Var { id: y }) => var_id_beq(x, y),
        (ArgView::Erased, ArgView::Erased) => true,
        _ => false,
    }
}

/// `instBEqLitVal` (derived).
pub fn lit_val_beq(a: &LitVal, b: &LitVal) -> bool {
    match (a.view(), b.view()) {
        (LitValView::Num { v: x }, LitValView::Num { v: y }) => x == y,
        (LitValView::Str { v: x }, LitValView::Str { v: y }) => x.as_str() == y.as_str(),
        _ => false,
    }
}

/// `instBEqCtorInfo` (derived).
pub fn ctor_info_beq(a: &CtorInfo, b: &CtorInfo) -> bool {
    let (a, b) = (a.view(), b.view());
    a.name == b.name
        && a.cidx == b.cidx
        && a.size == b.size
        && a.usize == b.usize
        && a.ssize == b.ssize
}

/// `Lean.IR.CtorInfo.isRef`: the constructor has fields (a heap object).
#[lean_obj::lean_export("Lean.IR.CtorInfo.isRef", boxed)]
pub fn ctor_info_is_ref(info: &CtorInfo) -> bool {
    let v: CtorInfoView<'_> = info.view();
    !v.size.is_zero() || !v.usize.is_zero() || !v.ssize.is_zero()
}

/// `Lean.IR.CtorInfo.isScalar`.
#[lean_obj::lean_export("Lean.IR.CtorInfo.isScalar", boxed)]
pub fn ctor_info_is_scalar(info: &CtorInfo) -> bool {
    !ctor_info_is_ref(info)
}

/// `Lean.IR.CtorInfo.type`.
#[lean_obj::lean_export("Lean.IR.CtorInfo.type", boxed)]
pub fn ctor_info_type(info: &CtorInfo) -> IRType {
    if ctor_info_is_ref(info) {
        IRType::object()
    } else {
        IRType::tagged()
    }
}

/// `Lean.IR.FnBody.isTerminal`.
#[lean_obj::lean_export("Lean.IR.FnBody.isTerminal", boxed)]
pub fn fn_body_is_terminal(b: &FnBody) -> bool {
    matches!(
        b.view(),
        FnBodyView::Case { .. }
            | FnBodyView::Ret { .. }
            | FnBodyView::Jmp { .. }
            | FnBodyView::Unreachable
    )
}

/// `Lean.IR.FnBody.body`, borrowed: the continuation of an instruction, a terminal itself.
pub fn fn_body_body_ref(b: &FnBody) -> &FnBody {
    match b.view() {
        FnBodyView::Vdecl { b, .. }
        | FnBodyView::Jdecl { b, .. }
        | FnBodyView::Set { b, .. }
        | FnBodyView::Uset { b, .. }
        | FnBodyView::Sset { b, .. }
        | FnBodyView::SetTag { b, .. }
        | FnBodyView::Inc { b, .. }
        | FnBodyView::Dec { b, .. }
        | FnBodyView::Del { b, .. } => b,
        _ => b,
    }
}

/// `Lean.IR.FnBody.body`.
#[lean_obj::lean_export("Lean.IR.FnBody.body", boxed)]
pub fn fn_body_body(b: &FnBody) -> FnBody {
    fn_body_body_ref(b).clone()
}

/// `Lean.IR.FnBody.setBody`: the instruction `b` continued by `k` (a terminal stays as is).
#[lean_obj::lean_export("Lean.IR.FnBody.setBody")]
pub fn fn_body_set_body(b: FnBody, k: FnBody) -> FnBody {
    match b.view() {
        FnBodyView::Vdecl { x, ty, e, .. } => FnBody::vdecl(x.clone(), ty.clone(), e.clone(), k),
        FnBodyView::Jdecl { j, xs, v, .. } => FnBody::jdecl(j.clone(), xs.clone(), v.clone(), k),
        FnBodyView::Set { x, i, y, .. } => FnBody::set(x.clone(), i.clone(), y.clone(), k),
        FnBodyView::Uset { x, i, y, .. } => FnBody::uset(x.clone(), i.clone(), y.clone(), k),
        FnBodyView::Sset {
            x,
            i,
            offset,
            y,
            ty,
            ..
        } => FnBody::sset(
            x.clone(),
            i.clone(),
            offset.clone(),
            y.clone(),
            ty.clone(),
            k,
        ),
        FnBodyView::SetTag { x, cidx, .. } => FnBody::set_tag(x.clone(), cidx.clone(), k),
        FnBodyView::Inc {
            x,
            n,
            c,
            persistent,
            ..
        } => FnBody::inc(x.clone(), n.clone(), c, persistent, k),
        FnBodyView::Dec {
            x,
            n,
            c,
            persistent,
            ..
        } => FnBody::dec(x.clone(), n.clone(), c, persistent, k),
        FnBodyView::Del { x, .. } => FnBody::del(x.clone(), k),
        _ => b,
    }
}

/// `Lean.IR.FnBody.resetBody`: the instruction alone (continued by `FnBody.nil`).
#[lean_obj::lean_export("Lean.IR.FnBody.resetBody")]
pub fn fn_body_reset_body(b: FnBody) -> FnBody {
    fn_body_set_body(b, FnBody::unreachable())
}

/// `Lean.IR.FnBody.split`: `(c, b')` with `b == c <;> b'` and `c.body == FnBody.nil`.
#[lean_obj::lean_export("Lean.IR.FnBody.split")]
pub fn fn_body_split(b: FnBody) -> Prod<FnBody, FnBody> {
    let b2 = fn_body_body(&b);
    let c = fn_body_reset_body(b);
    Prod::new(c, b2)
}

/// `Lean.IR.Alt.body`.
pub fn alt_body_ref(a: &Alt) -> &FnBody {
    match a.view() {
        AltView::Ctor { b, .. } | AltView::Default { b } => b,
        AltView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.Alt.body`.
#[lean_obj::lean_export("Lean.IR.Alt.body", boxed)]
pub fn alt_body(a: &Alt) -> FnBody {
    alt_body_ref(a).clone()
}

/// `Lean.IR.Alt.setBody`.
#[lean_obj::lean_export("Lean.IR.Alt.setBody")]
pub fn alt_set_body(a: Alt, b: FnBody) -> Alt {
    match a.view() {
        AltView::Ctor { info, .. } => Alt::ctor(info.clone(), b),
        AltView::Default { .. } => Alt::default(b),
        AltView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.Alt.modifyBody` with a Rust function.
pub fn alt_modify_body_with(a: &Alt, f: impl FnOnce(&FnBody) -> FnBody) -> Alt {
    match a.view() {
        AltView::Ctor { info, b } => Alt::ctor(info.clone(), f(b)),
        AltView::Default { b } => Alt::default(f(b)),
        AltView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.Alt.modifyBody`.
#[lean_obj::lean_export("Lean.IR.Alt.modifyBody")]
pub fn alt_modify_body(f: Obj, a: Alt) -> Alt {
    let f = Closure::cast_ref(&f);
    alt_modify_body_with(&a, |b| FnBody::from_obj(f.apply1(b.clone().into_obj())))
}

/// `Lean.IR.Alt.isDefault`.
#[lean_obj::lean_export("Lean.IR.Alt.isDefault", boxed)]
pub fn alt_is_default(a: &Alt) -> bool {
    matches!(a.view(), AltView::Default { .. })
}

/// `Lean.IR.push`: `b` alone, pushed on `bs`.
#[lean_obj::lean_export("Lean.IR.push")]
pub fn push(bs: LArray<FnBody>, b: FnBody) -> LArray<FnBody> {
    bs.push(fn_body_reset_body(b))
}

/// `Lean.IR.flattenAux`: the instructions of `b` (each alone) pushed on `r`, and its terminal.
#[lean_obj::lean_export("Lean.IR.flattenAux")]
pub fn flatten_aux(b: FnBody, r: LArray<FnBody>) -> Prod<LArray<FnBody>, FnBody> {
    let (r, t) = flatten_aux_rs(b, r);
    Prod::new(r, t)
}

fn flatten_aux_rs(mut b: FnBody, mut r: LArray<FnBody>) -> (LArray<FnBody>, FnBody) {
    loop {
        if fn_body_is_terminal(&b) {
            return (r, b);
        }
        let next = fn_body_body(&b);
        r = push(r, b);
        b = next;
    }
}

/// `Lean.IR.FnBody.flatten`.
#[lean_obj::lean_export("Lean.IR.FnBody.flatten")]
pub fn fn_body_flatten(b: FnBody) -> Prod<LArray<FnBody>, FnBody> {
    flatten_aux(b, LArray::new())
}

/// `Lean.IR.FnBody.flatten` as a Rust pair.
pub fn fn_body_flatten_rs(b: FnBody) -> (LArray<FnBody>, FnBody) {
    flatten_aux_rs(b, LArray::new())
}

/// `Lean.IR.reshapeAux`: the instructions `a[0:i]` (each alone) continued by `b`.
#[lean_obj::lean_export("Lean.IR.reshapeAux")]
pub fn reshape_aux(a: LArray<FnBody>, i: Nat, b: FnBody) -> FnBody {
    let i = i.to_u64().map_or(usize::MAX, |i| i as usize);
    reshape_aux_rs(a, i, b)
}

fn reshape_aux_rs(mut a: LArray<FnBody>, mut i: usize, mut b: FnBody) -> FnBody {
    while i != 0 {
        i -= 1;
        // `a.swapAt! i default`: out of bounds, `swapAt!` panics and returns `(default, a)`.
        let curr = if i < a.len() {
            let mut m = a.make_mut();
            let c = m.take(i);
            m.set(i, FnBody::unreachable());
            c
        } else {
            crate::compiler_ir::panic_at(
                FnBody::unreachable(),
                "Array.swapAt!",
                "Init.Data.Array.Basic",
                0,
                0,
                "index out of bounds",
            )
        };
        b = fn_body_set_body(curr, b);
    }
    b
}

/// `Lean.IR.reshape`: the instructions `bs` (each alone) continued by `term`.
#[lean_obj::lean_export("Lean.IR.reshape")]
pub fn reshape(bs: LArray<FnBody>, term: FnBody) -> FnBody {
    let n = bs.len();
    reshape_aux_rs(bs, n, term)
}

/// `Lean.IR.modifyJPs` with a Rust function: `f` applied to the join points' bodies.
pub fn modify_jps_with(bs: LArray<FnBody>, f: impl Fn(&FnBody) -> FnBody) -> LArray<FnBody> {
    LArray::from_vec(
        bs.iter()
            .map(|b| match b.view() {
                FnBodyView::Jdecl { j, xs, v, b: k } => {
                    FnBody::jdecl(j.clone(), xs.clone(), f(v), k.clone())
                }
                _ => b.clone(),
            })
            .collect(),
    )
}

/// `Lean.IR.modifyJPs`.
#[lean_obj::lean_export("Lean.IR.modifyJPs")]
pub fn modify_jps(bs: LArray<FnBody>, f: Obj) -> LArray<FnBody> {
    let f = Closure::cast_ref(&f);
    modify_jps_with(bs, |v| FnBody::from_obj(f.apply1(v.clone().into_obj())))
}

/// `Lean.IR.Decl.name`.
pub fn decl_name_ref(d: &Decl) -> &Name {
    match d.view() {
        DeclView::Fdecl { f, .. } | DeclView::Extern { f, .. } => f,
        DeclView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.Decl.name`.
#[lean_obj::lean_export("Lean.IR.Decl.name", boxed)]
pub fn decl_name(d: &Decl) -> Name {
    decl_name_ref(d).clone()
}

/// `Lean.IR.Decl.params`.
pub fn decl_params_ref(d: &Decl) -> &LArray<Param> {
    match d.view() {
        DeclView::Fdecl { xs, .. } | DeclView::Extern { xs, .. } => xs,
        DeclView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.Decl.params`.
#[lean_obj::lean_export("Lean.IR.Decl.params", boxed)]
pub fn decl_params(d: &Decl) -> LArray<Param> {
    decl_params_ref(d).clone()
}

/// `Lean.IR.Decl.resultType`.
pub fn decl_result_type_ref(d: &Decl) -> &IRType {
    match d.view() {
        DeclView::Fdecl { r#type, .. } | DeclView::Extern { r#type, .. } => r#type,
        DeclView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.Decl.resultType`.
#[lean_obj::lean_export("Lean.IR.Decl.resultType", boxed)]
pub fn decl_result_type(d: &Decl) -> IRType {
    decl_result_type_ref(d).clone()
}

/// `Lean.IR.Decl.isExtern`.
#[lean_obj::lean_export("Lean.IR.Decl.isExtern", boxed)]
pub fn decl_is_extern(d: &Decl) -> bool {
    matches!(d.view(), DeclView::Extern { .. })
}

/// `Lean.IR.Decl.getInfo`.
#[lean_obj::lean_export("Lean.IR.Decl.getInfo", boxed)]
pub fn decl_get_info(d: &Decl) -> DeclInfo {
    match d.view() {
        DeclView::Fdecl { info, .. } => info.clone(),
        _ => lean_types::lean::compiler::ir::basic::DeclInfo::mk(
            LOption::none(),
            Nat::small(0),
            Nat::small(0),
        ),
    }
}

/// `Lean.IR.Decl.updateBody!`.
#[lean_obj::lean_export("Lean.IR.Decl.updateBody!")]
pub fn decl_update_body_bang(d: Decl, b_new: FnBody) -> Decl {
    match d.view() {
        DeclView::Fdecl {
            f,
            xs,
            r#type,
            info,
            ..
        } => Decl::fdecl(f.clone(), xs.clone(), r#type.clone(), b_new, info.clone()),
        _ => crate::compiler_ir::panic_at(
            d.clone(),
            "Lean.IR.Decl.updateBody!",
            "Lean.Compiler.IR.Basic",
            384,
            9,
            "expected definition",
        ),
    }
}

/// `Lean.IR.mkDummyExternDecl`: the stub of an `implemented_by`/`init` declaration.
#[lean_obj::lean_export("Lean.IR.mkDummyExternDecl")]
pub fn mk_dummy_extern_decl(f: Name, xs: LArray<Param>, ty: IRType) -> Decl {
    Decl::fdecl(
        f,
        xs,
        ty,
        FnBody::unreachable(),
        lean_types::lean::compiler::ir::basic::DeclInfo::mk(
            LOption::none(),
            Nat::small(0),
            Nat::small(0),
        ),
    )
}

/// `Lean.IR.mkIndexSet`.
#[lean_obj::lean_export("Lean.IR.mkIndexSet")]
pub fn mk_index_set(idx: Nat) -> TreeSet<Nat> {
    TreeSet::<Nat>::empty().insert(index_cmp, idx)
}

type LocalContext = lean_types::lean::compiler::ir::basic::LocalContext;
type JpCheckArg<'a> = &'a JoinPointId;
type VarCheckArg<'a> = &'a VarId;

#[allow(dead_code)]
type JpEntry = Prod<LArray<Param>, FnBody>;

/// `Lean.IR.LocalContext.addLocal`.
#[lean_obj::lean_export("Lean.IR.LocalContext.addLocal")]
pub fn local_context_add_local(ctx: LocalContext, x: VarId, t: IRType, v: Expr) -> LocalContext {
    {
        use lean_types::lean::compiler::ir::basic::LocalContextApi as _;
        let vars = ctx.vars().clone();
        ctx.with_vars(vars.insert(
            index_cmp,
            var_idx(&x).clone(),
            LocalContextEntry::local_var(t, v),
        ))
    }
}

/// `Lean.IR.LocalContext.addJP`.
#[lean_obj::lean_export("Lean.IR.LocalContext.addJP")]
pub fn local_context_add_jp(
    ctx: LocalContext,
    j: JoinPointId,
    xs: LArray<Param>,
    b: FnBody,
) -> LocalContext {
    {
        use lean_types::lean::compiler::ir::basic::LocalContextApi as _;
        let jps = ctx.jps().clone();
        ctx.with_jps(jps.insert(index_cmp, jp_idx(&j).clone(), Prod::new(xs, b)))
    }
}

/// `Lean.IR.LocalContext.addParam`.
pub fn local_context_add_param(ctx: LocalContext, p: &Param) -> LocalContext {
    {
        use lean_types::lean::compiler::ir::basic::LocalContextApi as _;
        let vars = ctx.vars().clone();
        ctx.with_vars(vars.insert(
            index_cmp,
            var_idx(p.x()).clone(),
            LocalContextEntry::param(p.ty().clone()),
        ))
    }
}

/// `Lean.IR.LocalContext.addParam` (owned parameter).
#[lean_obj::lean_export("Lean.IR.LocalContext.addParam")]
pub fn local_context_add_param_entry(ctx: LocalContext, p: Param) -> LocalContext {
    local_context_add_param(ctx, &p)
}

/// `Lean.IR.LocalContext.addParams`.
#[lean_obj::lean_export("Lean.IR.LocalContext.addParams", boxed)]
pub fn local_context_add_params(ctx: LocalContext, ps: &LArray<Param>) -> LocalContext {
    ps.iter().fold(ctx, local_context_add_param)
}

/// `Lean.IR.LocalContext.isJP`.
#[lean_obj::lean_export(
    "Lean.IR.LocalContext.isJP",
    boxed,
    types(x1 = "&lean_types::lean::compiler::ir::basic::JoinPointId")
)]
pub fn local_context_is_jp(ctx: &LocalContext, j: JpCheckArg<'_>) -> bool {
    {
        use lean_types::lean::compiler::ir::basic::LocalContextApi as _;
        ctx.jps().contains(index_cmp, jp_idx(j))
    }
}

/// `Lean.IR.LocalContext.getJPBody`.
#[lean_obj::lean_export("Lean.IR.LocalContext.getJPBody", boxed)]
pub fn local_context_get_jp_body(ctx: &LocalContext, j: &JoinPointId) -> LOption<FnBody> {
    {
        use lean_types::lean::compiler::ir::basic::LocalContextApi as _;
        LOption::from_option(
            TreeMap::<Nat, JpEntry>::cast_ref(ctx.jps().as_obj())
                .get(index_cmp, jp_idx(j))
                .map(|e| e.snd().clone()),
        )
    }
}

/// `Lean.IR.LocalContext.getJPParams`.
#[lean_obj::lean_export("Lean.IR.LocalContext.getJPParams", boxed)]
pub fn local_context_get_jp_params(ctx: &LocalContext, j: &JoinPointId) -> LOption<LArray<Param>> {
    {
        use lean_types::lean::compiler::ir::basic::LocalContextApi as _;
        LOption::from_option(
            TreeMap::<Nat, JpEntry>::cast_ref(ctx.jps().as_obj())
                .get(index_cmp, jp_idx(j))
                .map(|e| e.fst().clone()),
        )
    }
}

fn var_entry<'a>(ctx: &'a LocalContext, x: &Nat) -> Option<&'a LocalContextEntry> {
    {
        use lean_types::lean::compiler::ir::basic::LocalContextApi as _;
        ctx.vars().get(index_cmp, x)
    }
}

/// `Lean.IR.LocalContext.isParam`.
#[lean_obj::lean_export(
    "Lean.IR.LocalContext.isParam",
    boxed,
    types(x1 = "&lean_types::lean::compiler::ir::basic::VarId")
)]
pub fn local_context_is_param(ctx: &LocalContext, x: VarCheckArg<'_>) -> bool {
    let idx: &Nat = var_idx(x);
    matches!(
        var_entry(ctx, idx).map(|e| e.view()),
        Some(LocalContextEntryView::Param { .. })
    )
}

/// `Lean.IR.LocalContext.isLocalVar`.
#[lean_obj::lean_export(
    "Lean.IR.LocalContext.isLocalVar",
    boxed,
    types(x1 = "&lean_types::lean::compiler::ir::basic::VarId")
)]
pub fn local_context_is_local_var(ctx: &LocalContext, x: VarCheckArg<'_>) -> bool {
    let idx: &Nat = var_idx(x);
    matches!(
        var_entry(ctx, idx).map(|e| e.view()),
        Some(LocalContextEntryView::LocalVar { .. })
    )
}

/// `Lean.IR.LocalContext.eraseJoinPointDecl`.
#[lean_obj::lean_export("Lean.IR.LocalContext.eraseJoinPointDecl", boxed)]
pub fn local_context_erase_join_point_decl(ctx: LocalContext, j: &JoinPointId) -> LocalContext {
    {
        use lean_types::lean::compiler::ir::basic::LocalContextApi as _;
        let jps = ctx.jps().clone();
        ctx.with_jps(jps.erase(index_cmp, jp_idx(j)))
    }
}

/// `Lean.IR.LocalContext.getType`, borrowed.
pub fn local_context_get_type_ref<'a>(ctx: &'a LocalContext, x: &VarId) -> Option<&'a IRType> {
    match var_entry(ctx, var_idx(x)).map(|e| e.view()) {
        Some(LocalContextEntryView::Param { a0 }) => Some(a0),
        Some(LocalContextEntryView::LocalVar { a0, .. }) => Some(a0),
        _ => None,
    }
}

/// `Lean.IR.LocalContext.getType`.
#[lean_obj::lean_export("Lean.IR.LocalContext.getType", boxed)]
pub fn local_context_get_type(ctx: &LocalContext, x: &VarId) -> LOption<IRType> {
    LOption::from_option(local_context_get_type_ref(ctx, x).cloned())
}

/// `Lean.IR.LocalContext.getValue`.
#[lean_obj::lean_export("Lean.IR.LocalContext.getValue", boxed)]
pub fn local_context_get_value(ctx: &LocalContext, x: &VarId) -> LOption<Expr> {
    LOption::from_option(match var_entry(ctx, var_idx(x)).map(|e| e.view()) {
        Some(LocalContextEntryView::LocalVar { a1, .. }) => Some(a1.clone()),
        _ => None,
    })
}

/// `Lean.IR.IndexRenaming`.
pub type IndexRenaming = TreeMap<Nat, Nat>;

/// `Lean.IR.VarId.alphaEqv`.
#[lean_obj::lean_export("Lean.IR.VarId.alphaEqv", boxed)]
pub fn var_id_alpha_eqv(rho: &IndexRenaming, v1: &VarId, v2: &VarId) -> bool {
    match rho.get(index_cmp, var_idx(v1)) {
        Some(v) => v == var_idx(v2),
        None => var_id_beq(v1, v2),
    }
}

/// `Lean.IR.Arg.alphaEqv`.
#[lean_obj::lean_export("Lean.IR.Arg.alphaEqv", boxed)]
pub fn arg_alpha_eqv(rho: &IndexRenaming, a1: &Arg, a2: &Arg) -> bool {
    match (a1.view(), a2.view()) {
        (ArgView::Var { id: v1 }, ArgView::Var { id: v2 }) => var_id_alpha_eqv(rho, v1, v2),
        (ArgView::Erased, ArgView::Erased) => true,
        _ => false,
    }
}

/// `Lean.IR.args.alphaEqv`.
#[lean_obj::lean_export("Lean.IR.args.alphaEqv", boxed)]
pub fn args_alpha_eqv(rho: &IndexRenaming, args1: &LArray<Arg>, args2: &LArray<Arg>) -> bool {
    args1.len() == args2.len()
        && args1
            .iter()
            .zip(args2.iter())
            .all(|(a, b)| arg_alpha_eqv(rho, a, b))
}

/// `Lean.IR.Expr.alphaEqv`.
#[lean_obj::lean_export("Lean.IR.Expr.alphaEqv", boxed)]
pub fn expr_alpha_eqv(rho: &IndexRenaming, e1: &Expr, e2: &Expr) -> bool {
    use ExprView as E;
    match (e1.view(), e2.view()) {
        (E::Ctor { i: i1, ys: ys1 }, E::Ctor { i: i2, ys: ys2 }) => {
            ctor_info_beq(i1, i2) && args_alpha_eqv(rho, ys1, ys2)
        }
        (E::Reset { n: n1, x: x1 }, E::Reset { n: n2, x: x2 }) => {
            n1 == n2 && var_id_alpha_eqv(rho, x1, x2)
        }
        (
            E::Reuse {
                x: x1,
                i: i1,
                updt_header: u1,
                ys: ys1,
            },
            E::Reuse {
                x: x2,
                i: i2,
                updt_header: u2,
                ys: ys2,
            },
        ) => {
            var_id_alpha_eqv(rho, x1, x2)
                && ctor_info_beq(i1, i2)
                && u1 == u2
                && args_alpha_eqv(rho, ys1, ys2)
        }
        (E::Proj { i: i1, x: x1 }, E::Proj { i: i2, x: x2 }) => {
            i1 == i2 && var_id_alpha_eqv(rho, x1, x2)
        }
        (E::Uproj { i: i1, x: x1 }, E::Uproj { i: i2, x: x2 }) => {
            i1 == i2 && var_id_alpha_eqv(rho, x1, x2)
        }
        (
            E::Sproj {
                n: n1,
                offset: o1,
                x: x1,
            },
            E::Sproj {
                n: n2,
                offset: o2,
                x: x2,
            },
        ) => n1 == n2 && o1 == o2 && var_id_alpha_eqv(rho, x1, x2),
        (E::Fap { c: c1, ys: ys1, .. }, E::Fap { c: c2, ys: ys2, .. }) => {
            c1 == c2 && args_alpha_eqv(rho, ys1, ys2)
        }
        (E::Pap { c: c1, ys: ys1, .. }, E::Pap { c: c2, ys: ys2, .. }) => {
            c1 == c2 && args_alpha_eqv(rho, ys1, ys2)
        }
        (E::Ap { x: x1, ys: ys1 }, E::Ap { x: x2, ys: ys2 }) => {
            var_id_alpha_eqv(rho, x1, x2) && args_alpha_eqv(rho, ys1, ys2)
        }
        (E::Box { ty: t1, x: x1 }, E::Box { ty: t2, x: x2 }) => {
            ir_type_beq(t1, t2) && var_id_alpha_eqv(rho, x1, x2)
        }
        (E::Unbox { x: x1 }, E::Unbox { x: x2 }) => var_id_alpha_eqv(rho, x1, x2),
        (E::Lit { v: v1 }, E::Lit { v: v2 }) => lit_val_beq(v1, v2),
        (E::IsShared { x: x1 }, E::IsShared { x: x2 }) => var_id_alpha_eqv(rho, x1, x2),
        _ => false,
    }
}

/// `Lean.IR.addVarRename`.
#[lean_obj::lean_export("Lean.IR.addVarRename")]
pub fn add_var_rename(rho: IndexRenaming, x1: Nat, x2: Nat) -> IndexRenaming {
    if x1 == x2 {
        rho
    } else {
        rho.insert(index_cmp, x1, x2)
    }
}

/// `Lean.IR.addParamRename`.
pub fn add_param_rename(rho: IndexRenaming, p1: &Param, p2: &Param) -> Option<IndexRenaming> {
    let (v1, v2) = (p1.view(), p2.view());
    if ir_type_beq(v1.ty, v2.ty) && v1.borrow == v2.borrow {
        Some(add_var_rename(
            rho,
            var_idx(v1.x).clone(),
            var_idx(v2.x).clone(),
        ))
    } else {
        None
    }
}

/// `Lean.IR.addParamRename` (owned parameters, Lean's `Option`).
#[lean_obj::lean_export("Lean.IR.addParamRename")]
pub fn add_param_rename_entry(rho: IndexRenaming, p1: Param, p2: Param) -> LOption<IndexRenaming> {
    LOption::from_option(add_param_rename(rho, &p1, &p2))
}

/// `Lean.IR.addParamsRename`.
pub fn add_params_rename(
    rho: IndexRenaming,
    ps1: &LArray<Param>,
    ps2: &LArray<Param>,
) -> Option<IndexRenaming> {
    if ps1.len() != ps2.len() {
        return None;
    }
    let mut rho = rho;
    for (p1, p2) in ps1.iter().zip(ps2.iter()) {
        rho = add_param_rename(rho, p1, p2)?;
    }
    Some(rho)
}

/// `Lean.IR.addParamsRename` (Lean's `Option`).
#[lean_obj::lean_export("Lean.IR.addParamsRename", boxed)]
pub fn add_params_rename_entry(
    rho: IndexRenaming,
    ps1: &LArray<Param>,
    ps2: &LArray<Param>,
) -> LOption<IndexRenaming> {
    LOption::from_option(add_params_rename(rho, ps1, ps2))
}

/// `Lean.IR.FnBody.alphaEqv` on borrowed bodies.
pub fn fn_body_alpha_eqv_ref(rho: &IndexRenaming, b1: &FnBody, b2: &FnBody) -> bool {
    use FnBodyView as B;
    let (mut rho, mut b1, mut b2) = (rho.clone(), b1, b2);
    loop {
        match (b1.view(), b2.view()) {
            (
                B::Vdecl {
                    x: x1,
                    ty: t1,
                    e: v1,
                    b: k1,
                },
                B::Vdecl {
                    x: x2,
                    ty: t2,
                    e: v2,
                    b: k2,
                },
            ) => {
                if !(ir_type_beq(t1, t2) && expr_alpha_eqv(&rho, v1, v2)) {
                    return false;
                }
                rho = add_var_rename(rho, var_idx(x1).clone(), var_idx(x2).clone());
                (b1, b2) = (k1, k2);
            }
            (
                B::Jdecl {
                    j: j1,
                    xs: ys1,
                    v: v1,
                    b: k1,
                },
                B::Jdecl {
                    j: j2,
                    xs: ys2,
                    v: v2,
                    b: k2,
                },
            ) => match add_params_rename(rho.clone(), ys1, ys2) {
                Some(rho2) => {
                    if !fn_body_alpha_eqv_ref(&rho2, v1, v2) {
                        return false;
                    }
                    rho = add_var_rename(rho, jp_idx(j1).clone(), jp_idx(j2).clone());
                    (b1, b2) = (k1, k2);
                }
                None => return false,
            },
            (
                B::Set {
                    x: x1,
                    i: i1,
                    y: y1,
                    b: k1,
                },
                B::Set {
                    x: x2,
                    i: i2,
                    y: y2,
                    b: k2,
                },
            ) => {
                if !(var_id_alpha_eqv(&rho, x1, x2) && i1 == i2 && arg_alpha_eqv(&rho, y1, y2)) {
                    return false;
                }
                (b1, b2) = (k1, k2);
            }
            (
                B::Uset {
                    x: x1,
                    i: i1,
                    y: y1,
                    b: k1,
                },
                B::Uset {
                    x: x2,
                    i: i2,
                    y: y2,
                    b: k2,
                },
            ) => {
                if !(var_id_alpha_eqv(&rho, x1, x2) && i1 == i2 && var_id_alpha_eqv(&rho, y1, y2)) {
                    return false;
                }
                (b1, b2) = (k1, k2);
            }
            (
                B::Sset {
                    x: x1,
                    i: i1,
                    offset: o1,
                    y: y1,
                    ty: t1,
                    b: k1,
                },
                B::Sset {
                    x: x2,
                    i: i2,
                    offset: o2,
                    y: y2,
                    ty: t2,
                    b: k2,
                },
            ) => {
                if !(var_id_alpha_eqv(&rho, x1, x2)
                    && i1 == i2
                    && o1 == o2
                    && var_id_alpha_eqv(&rho, y1, y2)
                    && ir_type_beq(t1, t2))
                {
                    return false;
                }
                (b1, b2) = (k1, k2);
            }
            (
                B::SetTag {
                    x: x1,
                    cidx: i1,
                    b: k1,
                },
                B::SetTag {
                    x: x2,
                    cidx: i2,
                    b: k2,
                },
            ) => {
                if !(var_id_alpha_eqv(&rho, x1, x2) && i1 == i2) {
                    return false;
                }
                (b1, b2) = (k1, k2);
            }
            (
                B::Inc {
                    x: x1,
                    n: n1,
                    c: c1,
                    persistent: p1,
                    b: k1,
                },
                B::Inc {
                    x: x2,
                    n: n2,
                    c: c2,
                    persistent: p2,
                    b: k2,
                },
            )
            | (
                B::Dec {
                    x: x1,
                    n: n1,
                    c: c1,
                    persistent: p1,
                    b: k1,
                },
                B::Dec {
                    x: x2,
                    n: n2,
                    c: c2,
                    persistent: p2,
                    b: k2,
                },
            ) => {
                if !(var_id_alpha_eqv(&rho, x1, x2) && n1 == n2 && c1 == c2 && p1 == p2) {
                    return false;
                }
                (b1, b2) = (k1, k2);
            }
            (B::Del { x: x1, b: k1 }, B::Del { x: x2, b: k2 }) => {
                if !var_id_alpha_eqv(&rho, x1, x2) {
                    return false;
                }
                (b1, b2) = (k1, k2);
            }
            (
                B::Case {
                    tid: n1,
                    x: x1,
                    cs: alts1,
                    ..
                },
                B::Case {
                    tid: n2,
                    x: x2,
                    cs: alts2,
                    ..
                },
            ) => {
                return n1 == n2
                    && var_id_alpha_eqv(&rho, x1, x2)
                    && alts1.len() == alts2.len()
                    && alts1.iter().zip(alts2.iter()).all(|(a1, a2)| {
                        match (a1.view(), a2.view()) {
                            (
                                AltView::Ctor { info: i1, b: c1 },
                                AltView::Ctor { info: i2, b: c2 },
                            ) => ctor_info_beq(i1, i2) && fn_body_alpha_eqv_ref(&rho, c1, c2),
                            (AltView::Default { b: c1 }, AltView::Default { b: c2 }) => {
                                fn_body_alpha_eqv_ref(&rho, c1, c2)
                            }
                            _ => false,
                        }
                    });
            }
            (B::Jmp { j: j1, ys: ys1 }, B::Jmp { j: j2, ys: ys2 }) => {
                return jp_idx(j1) == jp_idx(j2) && args_alpha_eqv(&rho, ys1, ys2);
            }
            (B::Ret { x: x1 }, B::Ret { x: x2 }) => return arg_alpha_eqv(&rho, x1, x2),
            (B::Unreachable, B::Unreachable) => return true,
            _ => return false,
        }
    }
}

/// `Lean.IR.FnBody.alphaEqv`.
#[lean_obj::lean_export("Lean.IR.FnBody.alphaEqv", boxed)]
pub fn fn_body_alpha_eqv(rho: IndexRenaming, b1: FnBody, b2: FnBody) -> bool {
    fn_body_alpha_eqv_ref(&rho, &b1, &b2)
}

/// `Lean.IR.FnBody.beq`: alpha equivalence from the empty renaming.
#[lean_obj::lean_export("Lean.IR.FnBody.beq", boxed)]
pub fn fn_body_beq(b1: FnBody, b2: FnBody) -> bool {
    fn_body_alpha_eqv_ref(&IndexRenaming::empty(), &b1, &b2)
}

crate::static_name! {
    BOOL = "Bool";
    BOOL_FALSE = "Bool.false";
    BOOL_TRUE = "Bool.true";
}

/// The closed terms `{name := ``Bool.false, cidx := 0, ..}` and `{name := ``Bool.true, ..}`.
static CTOR_BOOL_FALSE: lean_obj::LeanLazy<CtorInfo> = lean_obj::LeanLazy::new(|| {
    CtorInfo::mk(
        BOOL_FALSE.get().clone(),
        Nat::small(0),
        Nat::small(0),
        Nat::small(0),
        Nat::small(0),
    )
});
static CTOR_BOOL_TRUE: lean_obj::LeanLazy<CtorInfo> = lean_obj::LeanLazy::new(|| {
    CtorInfo::mk(
        BOOL_TRUE.get().clone(),
        Nat::small(1),
        Nat::small(0),
        Nat::small(0),
        Nat::small(0),
    )
});

/// `Lean.IR.mkIf`: `case x of Bool.false → e; Bool.true → t`.
#[lean_obj::lean_export("Lean.IR.mkIf")]
pub fn mk_if(x: VarId, t: FnBody, e: FnBody) -> FnBody {
    FnBody::case(
        BOOL.get().clone(),
        x,
        IRType::uint8(),
        LArray::from_vec(vec![
            Alt::ctor(CTOR_BOOL_FALSE.get().clone(), e),
            Alt::ctor(CTOR_BOOL_TRUE.get().clone(), t),
        ]),
    )
}

/// `Lean.IR.getUnboxOpName` on a Rust string.
pub fn get_unbox_op_name_str(t: &IRType) -> &'static str {
    match t.view() {
        IRTypeView::Usize => "lean_unbox_usize",
        IRTypeView::Uint32 => "lean_unbox_uint32",
        IRTypeView::Uint64 => "lean_unbox_uint64",
        IRTypeView::Float => "lean_unbox_float",
        IRTypeView::Float32 => "lean_unbox_float32",
        _ => "lean_unbox",
    }
}

/// `Lean.IR.getUnboxOpName`.
#[lean_obj::lean_export("Lean.IR.getUnboxOpName", boxed)]
pub fn get_unbox_op_name(t: &IRType) -> LString {
    LString::new(get_unbox_op_name_str(t))
}

#[allow(dead_code)]
fn _types(_: ExternAttrData, _: Name) {}

// Own constants (spec 002 FR16): the instances this module writes by hand (its `deriving`
// instances come from lean-derive) and `FnBody.nil`, built in Rust instead of copied from the
// compiled original.

/// `instance : ToString VarId := ⟨fun a => "x_" ++ toString a.idx⟩`: its function.
#[lean_obj::lean_export("Lean.IR.instToStringVarId._lam_0", boxed)]
pub fn inst_to_string_var_id_lam_0(idx: &Obj) -> Obj {
    let idx = idx.clone();
    LString::new(&format!("x_{}", Nat::from_obj(idx))).into_obj()
}

/// `instance : ToString JoinPointId := ⟨fun a => "block_" ++ toString a.idx⟩`: its function.
#[lean_obj::lean_export("Lean.IR.instToStringJoinPointId._lam_0", boxed)]
pub fn inst_to_string_join_point_id_lam_0(idx: &Obj) -> Obj {
    let idx = idx.clone();
    LString::new(&format!("block_{}", Nat::from_obj(idx))).into_obj()
}

lean_obj::import! {
    pap fn inst_to_string_var_id_pap() -> lean_obj::closure::Closure = "l_Lean_IR_instToStringVarId___lam__0___boxed" / 1;
    pap fn inst_to_string_join_point_id_pap() -> lean_obj::closure::Closure = "l_Lean_IR_instToStringJoinPointId___lam__0___boxed" / 1;
    pap fn inst_alpha_eqv_var_id_pap() -> lean_obj::closure::Closure = "l_Lean_IR_VarId_alphaEqv___boxed" / 3;
    pap fn inst_alpha_eqv_arg_pap() -> lean_obj::closure::Closure = "l_Lean_IR_Arg_alphaEqv___boxed" / 3;
    pap fn inst_alpha_eqv_array_arg_pap() -> lean_obj::closure::Closure = "l_Lean_IR_args_alphaEqv___boxed" / 3;
    pap fn inst_alpha_eqv_expr_pap() -> lean_obj::closure::Closure = "l_Lean_IR_Expr_alphaEqv___boxed" / 3;
    pap fn inst_beq_fn_body_pap() -> lean_obj::closure::Closure = "l_Lean_IR_FnBody_beq___boxed" / 2;
}

macro_rules! instance_globals {
    ($($(#[$doc:meta])* $f:ident = $lazy:ident($pap:ident);)*) => {$(
        static $lazy: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| $pap().into_obj());
        $(#[$doc])*
        pub fn $f() -> Obj {
            $lazy.get().clone()
        }
    )*};
}

instance_globals! {
    /// `instToStringVarId`: its function as a closure.
    #[lean_obj::lean_export("Lean.IR.instToStringVarId", module = "Lean.Compiler.IR.Basic")] inst_to_string_var_id = INST_TO_STRING_VAR_ID(inst_to_string_var_id_pap);
    /// `instToStringJoinPointId`: its function as a closure.
    #[lean_obj::lean_export("Lean.IR.instToStringJoinPointId", module = "Lean.Compiler.IR.Basic")] inst_to_string_join_point_id = INST_TO_STRING_JOIN_POINT_ID(inst_to_string_join_point_id_pap);
    /// `instance : AlphaEqv VarId := ⟨VarId.alphaEqv⟩`.
    #[lean_obj::lean_export("Lean.IR.instAlphaEqvVarId", module = "Lean.Compiler.IR.Basic")] inst_alpha_eqv_var_id = INST_ALPHA_EQV_VAR_ID(inst_alpha_eqv_var_id_pap);
    /// `instance : AlphaEqv Arg := ⟨Arg.alphaEqv⟩`.
    #[lean_obj::lean_export("Lean.IR.instAlphaEqvArg", module = "Lean.Compiler.IR.Basic")] inst_alpha_eqv_arg = INST_ALPHA_EQV_ARG(inst_alpha_eqv_arg_pap);
    /// `instance : AlphaEqv (Array Arg) := ⟨args.alphaEqv⟩`.
    #[lean_obj::lean_export("Lean.IR.instAlphaEqvArrayArg", module = "Lean.Compiler.IR.Basic")] inst_alpha_eqv_array_arg = INST_ALPHA_EQV_ARRAY_ARG(inst_alpha_eqv_array_arg_pap);
    /// `instance : AlphaEqv Expr := ⟨Expr.alphaEqv⟩`.
    #[lean_obj::lean_export("Lean.IR.instAlphaEqvExpr", module = "Lean.Compiler.IR.Basic")] inst_alpha_eqv_expr = INST_ALPHA_EQV_EXPR(inst_alpha_eqv_expr_pap);
    /// `instance : BEq FnBody := ⟨FnBody.beq⟩`.
    #[lean_obj::lean_export("Lean.IR.instBEqFnBody", module = "Lean.Compiler.IR.Basic")] inst_beq_fn_body = INST_BEQ_FN_BODY(inst_beq_fn_body_pap);
}

/// `abbrev FnBody.nil := FnBody.unreachable`.
#[lean_obj::lean_export("Lean.IR.FnBody.nil", module = "Lean.Compiler.IR.Basic")]
pub fn fn_body_nil() -> FnBody {
    use lean_types::lean::compiler::ir::basic::FnBodyApi as _;
    FnBody::unreachable()
}
