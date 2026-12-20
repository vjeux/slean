//! Lean module `Lean.Compiler.IR.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.IR.Alt")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Alt as AltApi>::ctor(<CtorInfo as crate::derive::Inhabited>::default_value(), <FnBody as crate::derive::Inhabited>::default_value()))]
pub enum Alt {
    Ctor { info: CtorInfo, b: FnBody },
    Default { b: FnBody },
}

#[lean_obj::lean_enum("Lean.IR.Arg")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default = <Arg as ArgApi>::var(<VarId as crate::derive::Inhabited>::default_value()))]
pub enum Arg {
    Var { id: VarId },
    Erased,
}

#[lean_obj::lean_struct("Lean.IR.CtorInfo")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <CtorInfo as CtorInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct CtorInfo {
    name: crate::init::prelude::Name,
    cidx: lean_obj::Nat,
    size: lean_obj::Nat,
    usize: lean_obj::Nat,
    ssize: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.IR.Decl")]
#[derive(LeanInhabited)]
#[lean(default = <Decl as DeclApi>::r#extern(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<Param>>::new(), <IRType as crate::derive::Inhabited>::default_value(), <crate::lean::compiler::extern_attr::ExternAttrData as crate::derive::Inhabited>::default_value()))]
pub enum Decl {
    Fdecl {
        f: crate::init::prelude::Name,
        xs: lean_obj::LArray<Param>,
        r#type: IRType,
        body: FnBody,
        info: DeclInfo,
    },
    Extern {
        f: crate::init::prelude::Name,
        xs: lean_obj::LArray<Param>,
        r#type: IRType,
        ext: crate::lean::compiler::extern_attr::ExternAttrData,
    },
}

#[lean_obj::lean_struct("Lean.IR.DeclInfo")]
pub struct DeclInfo {
    #[lean("sorryDep?")]
    sorry_dep_q: crate::Option<crate::init::prelude::Name>,
    max_jp: lean_obj::Nat,
    max_var: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.IR.Expr")]
#[derive(LeanInhabited)]
#[lean(default =<Expr as ExprApi>:: ctor (< CtorInfo as crate::derive::Inhabited>:: default_value () ,<lean_obj::LArray<Arg>>:: new ()))]
pub enum Expr {
    Ctor {
        i: CtorInfo,
        ys: lean_obj::LArray<Arg>,
    },
    Reset {
        n: lean_obj::Nat,
        x: VarId,
    },
    Reuse {
        x: VarId,
        i: CtorInfo,
        updt_header: bool,
        ys: lean_obj::LArray<Arg>,
    },
    Proj {
        i: lean_obj::Nat,
        x: VarId,
    },
    Uproj {
        i: lean_obj::Nat,
        x: VarId,
    },
    Sproj {
        n: lean_obj::Nat,
        offset: lean_obj::Nat,
        x: VarId,
    },
    Fap {
        c: crate::init::prelude::Name,
        ys: lean_obj::LArray<Arg>,
        r#mod: crate::init::prelude::Name,
    },
    Pap {
        c: crate::init::prelude::Name,
        ys: lean_obj::LArray<Arg>,
        r#mod: crate::init::prelude::Name,
    },
    Ap {
        x: VarId,
        ys: lean_obj::LArray<Arg>,
    },
    #[lean(fn = r#box)]
    Box {
        ty: IRType,
        x: VarId,
    },
    Unbox {
        x: VarId,
    },
    Lit {
        v: LitVal,
    },
    IsShared {
        x: VarId,
    },
}

#[lean_obj::lean_enum("Lean.IR.FnBody")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <FnBody as FnBodyApi>::case(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <VarId as crate::derive::Inhabited>::default_value(), <IRType as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<Alt>>::new()))]
pub enum FnBody {
    Vdecl {
        x: VarId,
        ty: IRType,
        e: Expr,
        b: FnBody,
    },
    Jdecl {
        j: JoinPointId,
        xs: lean_obj::LArray<Param>,
        v: FnBody,
        b: FnBody,
    },
    Set {
        x: VarId,
        i: lean_obj::Nat,
        y: Arg,
        b: FnBody,
    },
    SetTag {
        x: VarId,
        cidx: lean_obj::Nat,
        b: FnBody,
    },
    Uset {
        x: VarId,
        i: lean_obj::Nat,
        y: VarId,
        b: FnBody,
    },
    Sset {
        x: VarId,
        i: lean_obj::Nat,
        offset: lean_obj::Nat,
        y: VarId,
        ty: IRType,
        b: FnBody,
    },
    Inc {
        x: VarId,
        n: lean_obj::Nat,
        c: bool,
        persistent: bool,
        b: FnBody,
    },
    Dec {
        x: VarId,
        n: lean_obj::Nat,
        c: bool,
        persistent: bool,
        b: FnBody,
    },
    Del {
        x: VarId,
        b: FnBody,
    },
    Case {
        tid: crate::init::prelude::Name,
        x: VarId,
        x_type: IRType,
        cs: lean_obj::LArray<Alt>,
    },
    Ret {
        x: Arg,
    },
    Jmp {
        j: JoinPointId,
        ys: lean_obj::LArray<Arg>,
    },
    Unreachable,
}

#[lean_obj::lean_enum("Lean.IR.IRType")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <IRType as IRTypeApi>::float())]
pub enum IRType {
    Float,
    Uint8,
    Uint16,
    Uint32,
    Uint64,
    Usize,
    Erased,
    Object,
    Tobject,
    Float32,
    Struct {
        lean_type_name: crate::Option<crate::init::prelude::Name>,
        types: lean_obj::LArray<IRType>,
    },
    Union {
        lean_type_name: crate::init::prelude::Name,
        types: lean_obj::LArray<IRType>,
    },
    Tagged,
    Void,
}

#[lean_obj::lean_struct("Lean.IR.JoinPointId", trivial)]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default = <JoinPointId as JoinPointIdApi>::mk(lean_obj::Nat::from_u64(0)))]
pub struct JoinPointId {
    idx: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.IR.LitVal")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default =<LitVal as LitValApi>:: num (lean_obj::Nat::from_u64 (0)))]
pub enum LitVal {
    Num { v: lean_obj::Nat },
    Str { v: lean_obj::LString },
    ByteArray { v: crate::ByteArray },
}

#[lean_obj::lean_struct("Lean.IR.LocalContext")]
pub struct LocalContext {
    vars: crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::Nat, LocalContextEntry>,
    jps: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::Nat,
        crate::Prod<lean_obj::LArray<Param>, FnBody>,
    >,
}

#[lean_obj::lean_enum("Lean.IR.LocalContextEntry")]
pub enum LocalContextEntry {
    Param(IRType),
    LocalVar(IRType, Expr),
}

#[lean_obj::lean_struct("Lean.IR.Param")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <Param as ParamApi>::mk(<VarId as crate::derive::Inhabited>::default_value(), false, <IRType as crate::derive::Inhabited>::default_value()))]
pub struct Param {
    x: VarId,
    borrow: bool,
    ty: IRType,
}

#[lean_obj::lean_struct("Lean.IR.VarId", trivial)]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default = <VarId as VarIdApi>::mk(lean_obj::Nat::from_u64(0)))]
pub struct VarId {
    idx: lean_obj::Nat,
}

/// `Hash`/`Eq` of [`JoinPointId`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::JoinPointId {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<JoinPointId as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <JoinPointId as lean_obj::Value>::cast_ref(a),
            <JoinPointId as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`VarId`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::VarId {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<VarId as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <VarId as lean_obj::Value>::cast_ref(a),
            <VarId as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Alt;
    pub struct Arg;
    pub struct CtorInfo;
    pub struct Decl;
    pub struct DeclInfo;
    pub struct Expr;
    pub struct FnBody;
    pub struct IRType;
    pub struct JoinPointId;
    pub struct LitVal;
    pub struct LocalContext;
    pub struct LocalContextEntry;
    pub struct Param;
    pub struct VarId;
}
