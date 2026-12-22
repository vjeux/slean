//! Lean module `Lean.Compiler.LCNF.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Compiler.LCNF.Alt")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), extra(Elim = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]))]
#[lean(default = <Alt as AltApi>::default(<Code as CodeApi>::jmp(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<Arg>>::new())))]
pub enum Alt {
    Alt {
        ctor_name: crate::init::prelude::Name,
        params: lean_obj::LArray<Param>,
        code: Code,
    },
    CtorAlt {
        info: CtorInfo,
        code: Code,
    },
    Default {
        code: Code,
    },
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.Arg")]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(
    no_inst(BEq),
    extra(BEq = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]),
    no_inst(Hashable),
    extra(Hashable = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]),
    no_inst(Inhabited),
    extra(Inhabited = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]),
    extra(Elim = [::lean_types::lean::compiler::lcnf::basic::Purity as u8])
)]
#[lean(default = <Arg as ArgApi>::erased())]
#[lean(no_red(Inhabited))]
pub enum Arg {
    Erased,
    Fvar {
        fvar_id: crate::lean::expr::FVarId,
    },
    #[lean(proofs = 1)]
    Type {
        expr: crate::lean::expr::Expr,
    },
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Cases", inductive)]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Cases as CasesApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<Alt>>::new()))]
pub struct Cases {
    type_name: crate::init::prelude::Name,
    result_type: crate::lean::expr::Expr,
    discr: crate::lean::expr::FVarId,
    alts: lean_obj::LArray<Alt>,
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.Code")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), extra(Elim = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]))]
#[lean(default = <Code as CodeApi>::jmp(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<Arg>>::new()))]
pub enum Code {
    Let {
        decl: LetDecl,
        k: Code,
    },
    Fun {
        decl: FunDecl,
        k: Code,
    },
    Jp {
        decl: FunDecl,
        k: Code,
    },
    Jmp {
        fvar_id: crate::lean::expr::FVarId,
        args: lean_obj::LArray<Arg>,
    },
    Cases {
        cases: Cases,
    },
    Return {
        fvar_id: crate::lean::expr::FVarId,
    },
    Unreach {
        r#type: crate::lean::expr::Expr,
    },
    Oset {
        fvar_id: crate::lean::expr::FVarId,
        i: lean_obj::Nat,
        y: Arg,
        k: Code,
    },
    Uset {
        fvar_id: crate::lean::expr::FVarId,
        i: lean_obj::Nat,
        y: crate::lean::expr::FVarId,
        k: Code,
    },
    Sset {
        fvar_id: crate::lean::expr::FVarId,
        i: lean_obj::Nat,
        offset: lean_obj::Nat,
        y: crate::lean::expr::FVarId,
        ty: crate::lean::expr::Expr,
        k: Code,
    },
    SetTag {
        fvar_id: crate::lean::expr::FVarId,
        cidx: lean_obj::Nat,
        k: Code,
    },
    Inc {
        fvar_id: crate::lean::expr::FVarId,
        n: lean_obj::Nat,
        check: bool,
        persistent: bool,
        k: Code,
    },
    Dec {
        fvar_id: crate::lean::expr::FVarId,
        n: lean_obj::Nat,
        check: bool,
        persistent: bool,
        #[lean("objs?")]
        objs_q: crate::Option<lean_obj::Nat>,
        k: Code,
    },
    Del {
        fvar_id: crate::lean::expr::FVarId,
        k: Code,
    },
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.CodeDecl")]
#[derive(LeanInhabited)]
#[lean(no_inst(Inhabited), extra(Inhabited = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]), extra(Elim = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]))]
#[lean(default = <CodeDecl as CodeDeclApi>::r#let(<LetDecl as LetDeclApi>::mk(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <LetValue as LetValueApi>::lit(<LitValue as crate::derive::Inhabited>::default_value()))))]
#[lean(no_red(Inhabited))]
pub enum CodeDecl {
    Let {
        decl: LetDecl,
    },
    Fun {
        decl: FunDecl,
    },
    Jp {
        decl: FunDecl,
    },
    Oset {
        fvar_id: crate::lean::expr::FVarId,
        i: lean_obj::Nat,
        y: Arg,
    },
    Uset {
        fvar_id: crate::lean::expr::FVarId,
        i: lean_obj::Nat,
        y: crate::lean::expr::FVarId,
    },
    Sset {
        fvar_id: crate::lean::expr::FVarId,
        i: lean_obj::Nat,
        offset: lean_obj::Nat,
        y: crate::lean::expr::FVarId,
        ty: crate::lean::expr::Expr,
    },
    SetTag {
        fvar_id: crate::lean::expr::FVarId,
        cidx: lean_obj::Nat,
    },
    Inc {
        fvar_id: crate::lean::expr::FVarId,
        n: lean_obj::Nat,
        check: bool,
        persistent: bool,
    },
    Dec {
        fvar_id: crate::lean::expr::FVarId,
        n: lean_obj::Nat,
        check: bool,
        persistent: bool,
        #[lean("objs?")]
        objs_q: crate::Option<lean_obj::Nat>,
    },
    Del {
        fvar_id: crate::lean::expr::FVarId,
    },
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.CtorInfo")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = <CtorInfo as CtorInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct CtorInfo {
    name: crate::init::prelude::Name,
    cidx: lean_obj::Nat,
    size: lean_obj::Nat,
    usize: lean_obj::Nat,
    ssize: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Decl")]
#[derive(LeanInhabited)]
#[lean(no_inst(Inhabited), extra(Inhabited = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]))]
#[lean(default = <Decl as DeclApi>::mk(<Signature as SignatureApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <lean_obj::LArray<Param>>::new(), true), <DeclValue as DeclValueApi>::code(<Code as CodeApi>::jmp(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<Arg>>::new())), false, <crate::Option<crate::Boxed<crate::lean::compiler::inline_attrs::InlineAttributeKind>> as crate::OptionApi<_>>::none()))]
#[lean(no_red(Inhabited))]
pub struct Decl {
    to_signature: Signature,
    value: DeclValue,
    recursive: bool,
    #[lean("inlineAttr?")]
    inline_attr_q:
        crate::Option<crate::Boxed<crate::lean::compiler::inline_attrs::InlineAttributeKind>>,
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.DeclValue")]
#[derive(LeanInhabited)]
#[lean(no_inst(Inhabited), extra(Inhabited = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]), extra(Elim = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]))]
#[lean(default = <DeclValue as DeclValueApi>::code(<Code as CodeApi>::jmp(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<Arg>>::new())))]
#[lean(no_red(Inhabited))]
pub enum DeclValue {
    Code {
        code: Code,
    },
    Extern {
        extern_attr_data: crate::lean::compiler::extern_attr::ExternAttrData,
    },
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.FunDecl", inductive)]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <FunDecl as FunDeclApi>::mk(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<Param>>::new(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <Code as CodeApi>::jmp(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<Arg>>::new())))]
pub struct FunDecl {
    fvar_id: crate::lean::expr::FVarId,
    binder_name: crate::init::prelude::Name,
    params: lean_obj::LArray<Param>,
    r#type: crate::lean::expr::Expr,
    value: Code,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.LetDecl")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(no_inst(BEq), extra(BEq = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]), no_inst(Inhabited), extra(Inhabited = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]))]
#[lean(default = <LetDecl as LetDeclApi>::mk(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <LetValue as LetValueApi>::lit(<LitValue as crate::derive::Inhabited>::default_value())))]
#[lean(no_red(BEq, Inhabited))]
pub struct LetDecl {
    fvar_id: crate::lean::expr::FVarId,
    binder_name: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    value: LetValue,
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.LetValue")]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(
    no_inst(BEq),
    extra(BEq = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]),
    no_inst(Hashable),
    extra(Hashable = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]),
    no_inst(Inhabited),
    extra(Inhabited = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]),
    extra(Elim = [::lean_types::lean::compiler::lcnf::basic::Purity as u8])
)]
#[lean(default = <LetValue as LetValueApi>::lit(<LitValue as crate::derive::Inhabited>::default_value()))]
#[lean(no_red(BEq, Hashable, Inhabited))]
pub enum LetValue {
    Lit {
        value: LitValue,
    },
    Erased,
    #[lean(proofs = 1)]
    Proj {
        type_name: crate::init::prelude::Name,
        idx: lean_obj::Nat,
        r#struct: crate::lean::expr::FVarId,
    },
    #[lean(proofs = 1)]
    Const {
        decl_name: crate::init::prelude::Name,
        us: crate::List<crate::lean::level::Level>,
        args: lean_obj::LArray<Arg>,
    },
    Fvar {
        fvar_id: crate::lean::expr::FVarId,
        args: lean_obj::LArray<Arg>,
    },
    #[lean(proofs = 1)]
    Ctor {
        i: CtorInfo,
        args: lean_obj::LArray<Arg>,
    },
    #[lean(proofs = 1)]
    Oproj {
        i: lean_obj::Nat,
        var: crate::lean::expr::FVarId,
    },
    #[lean(proofs = 1)]
    Uproj {
        i: lean_obj::Nat,
        var: crate::lean::expr::FVarId,
    },
    #[lean(proofs = 1)]
    Sproj {
        n: lean_obj::Nat,
        offset: lean_obj::Nat,
        var: crate::lean::expr::FVarId,
    },
    #[lean(proofs = 1)]
    Fap {
        r#fn: crate::init::prelude::Name,
        args: lean_obj::LArray<Arg>,
    },
    #[lean(proofs = 1)]
    Pap {
        r#fn: crate::init::prelude::Name,
        args: lean_obj::LArray<Arg>,
    },
    #[lean(proofs = 1)]
    Reset {
        n: lean_obj::Nat,
        var: crate::lean::expr::FVarId,
    },
    #[lean(proofs = 1)]
    Reuse {
        var: crate::lean::expr::FVarId,
        i: CtorInfo,
        update_header: bool,
        args: lean_obj::LArray<Arg>,
    },
    #[lean(proofs = 1)]
    Box {
        ty: crate::lean::expr::Expr,
        fvar_id: crate::lean::expr::FVarId,
    },
    #[lean(proofs = 1)]
    Unbox {
        fvar_id: crate::lean::expr::FVarId,
    },
    #[lean(proofs = 1)]
    IsShared {
        fvar_id: crate::lean::expr::FVarId,
    },
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.LitValue")]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = <LitValue as LitValueApi>::nat(lean_obj::Nat::from_u64(0)))]
pub enum LitValue {
    Nat { val: lean_obj::Nat },
    Str { val: lean_obj::LString },
    Uint8 { val: u8 },
    Uint16 { val: u16 },
    Uint32 { val: u32 },
    Uint64 { val: u64 },
    Usize { val: u64 },
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Param")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(no_inst(BEq), extra(BEq = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]), no_inst(Inhabited), extra(Inhabited = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]))]
#[lean(default = <Param as ParamApi>::mk(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), false))]
#[lean(no_red(Inhabited))]
pub struct Param {
    fvar_id: crate::lean::expr::FVarId,
    binder_name: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    borrow: bool,
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.Purity")]
#[derive(LeanHashable, LeanInhabited)]
#[lean(default = crate::lean::compiler::lcnf::basic::Purity::Pure)]
pub enum Purity {
    Pure,
    Impure,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Signature")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(no_inst(BEq), extra(BEq = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]), no_inst(Inhabited), extra(Inhabited = [::lean_types::lean::compiler::lcnf::basic::Purity as u8]))]
#[lean(default = <Signature as SignatureApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <lean_obj::LArray<Param>>::new(), true))]
#[lean(no_red(BEq, Inhabited))]
pub struct Signature {
    name: crate::init::prelude::Name,
    level_params: crate::List<crate::init::prelude::Name>,
    r#type: crate::lean::expr::Expr,
    params: lean_obj::LArray<Param>,
    safe: bool,
}

/// `Hash`/`Eq` of [`CtorInfo`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::CtorInfo {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<CtorInfo as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <CtorInfo as lean_obj::Value>::cast_ref(a),
            <CtorInfo as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`LitValue`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::LitValue {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<LitValue as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <LitValue as lean_obj::Value>::cast_ref(a),
            <LitValue as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Alt;
    pub struct Arg;
    pub struct Cases;
    pub struct Code;
    pub struct CodeDecl;
    pub struct CtorInfo;
    pub struct Decl;
    pub struct DeclValue;
    pub struct FunDecl;
    pub struct LetDecl;
    pub struct LetValue;
    pub struct LitValue;
    pub struct Param;
    pub struct Signature;
}
