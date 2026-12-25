//! Lean module `Lean.Expr`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.BinderInfo")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::expr::BinderInfo::Default)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

/// The constructors of [`Expr`] (`Lean.Expr`), fields borrowed.
pub enum ExprView<'a> {
    /// `Lean.Expr.bvar`
    Bvar { de_bruijn_index: &'a lean_obj::Nat },
    /// `Lean.Expr.fvar`
    Fvar {
        fvar_id: &'a crate::lean::expr::FVarId,
    },
    /// `Lean.Expr.mvar`
    Mvar {
        mvar_id: &'a crate::lean::expr::MVarId,
    },
    /// `Lean.Expr.sort`
    Sort { u: &'a crate::lean::level::Level },
    /// `Lean.Expr.const`
    Const {
        decl_name: &'a crate::init::prelude::Name,
        us: &'a crate::List<crate::lean::level::Level>,
    },
    /// `Lean.Expr.app`
    App {
        r#fn: &'a crate::lean::expr::Expr,
        arg: &'a crate::lean::expr::Expr,
    },
    /// `Lean.Expr.lam`
    Lam {
        binder_name: &'a crate::init::prelude::Name,
        binder_type: &'a crate::lean::expr::Expr,
        body: &'a crate::lean::expr::Expr,
        binder_info: crate::lean::expr::BinderInfo,
    },
    /// `Lean.Expr.forallE`
    ForallE {
        binder_name: &'a crate::init::prelude::Name,
        binder_type: &'a crate::lean::expr::Expr,
        body: &'a crate::lean::expr::Expr,
        binder_info: crate::lean::expr::BinderInfo,
    },
    /// `Lean.Expr.letE`
    LetE {
        decl_name: &'a crate::init::prelude::Name,
        r#type: &'a crate::lean::expr::Expr,
        value: &'a crate::lean::expr::Expr,
        body: &'a crate::lean::expr::Expr,
        nondep: bool,
    },
    /// `Lean.Expr.lit`
    Lit { a0: &'a crate::lean::expr::Literal },
    /// `Lean.Expr.mdata`
    Mdata {
        data_0: &'a crate::lean::data::kv_map::KVMap,
        expr: &'a crate::lean::expr::Expr,
    },
    /// `Lean.Expr.proj`
    Proj {
        type_name: &'a crate::init::prelude::Name,
        idx: &'a lean_obj::Nat,
        r#struct: &'a crate::lean::expr::Expr,
    },
    #[doc(hidden)]
    _Phantom(core::convert::Infallible, core::marker::PhantomData<&'a ()>),
}

impl lean_obj::Kind for kinds::Expr {
    type View<'a> = ExprView<'a>;
    #[inline(always)]
    #[allow(unreachable_code)]
    fn view(o: &lean_obj::Obj) -> ExprView<'_> {
        if let Some(i) = o.unbox() {
            return match i {
                _ => lean_obj::Obj::bad_shape("Expr", o),
            };
        }
        let c = o
            .ctor()
            .unwrap_or_else(|| lean_obj::Obj::bad_shape("Expr", o));
        match c.tag() {
            0 if c.has_shape(1, 8) => ExprView::Bvar {
                de_bruijn_index: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(0)),
            },
            1 if c.has_shape(1, 8) => ExprView::Fvar {
                fvar_id: <crate::lean::expr::FVarId as lean_obj::Value>::cast_ref(c.field(0)),
            },
            2 if c.has_shape(1, 8) => ExprView::Mvar {
                mvar_id: <crate::lean::expr::MVarId as lean_obj::Value>::cast_ref(c.field(0)),
            },
            3 if c.has_shape(1, 8) => ExprView::Sort {
                u: <crate::lean::level::Level as lean_obj::Value>::cast_ref(c.field(0)),
            },
            4 if c.has_shape(2, 8) => ExprView::Const {
                decl_name: <crate::init::prelude::Name as lean_obj::Value>::cast_ref(c.field(0)),
                us: <crate::List<crate::lean::level::Level> as lean_obj::Value>::cast_ref(
                    c.field(1),
                ),
            },
            5 if c.has_shape(2, 8) => ExprView::App {
                r#fn: <crate::lean::expr::Expr as lean_obj::Value>::cast_ref(c.field(0)),
                arg: <crate::lean::expr::Expr as lean_obj::Value>::cast_ref(c.field(1)),
            },
            6 if c.has_shape(3, 9) => ExprView::Lam {
                binder_name: <crate::init::prelude::Name as lean_obj::Value>::cast_ref(c.field(0)),
                binder_type: <crate::lean::expr::Expr as lean_obj::Value>::cast_ref(c.field(1)),
                body: <crate::lean::expr::Expr as lean_obj::Value>::cast_ref(c.field(2)),
                binder_info: crate::lean::expr::BinderInfo::from_repr(c.u8(8)),
            },
            7 if c.has_shape(3, 9) => ExprView::ForallE {
                binder_name: <crate::init::prelude::Name as lean_obj::Value>::cast_ref(c.field(0)),
                binder_type: <crate::lean::expr::Expr as lean_obj::Value>::cast_ref(c.field(1)),
                body: <crate::lean::expr::Expr as lean_obj::Value>::cast_ref(c.field(2)),
                binder_info: crate::lean::expr::BinderInfo::from_repr(c.u8(8)),
            },
            8 if c.has_shape(4, 9) => ExprView::LetE {
                decl_name: <crate::init::prelude::Name as lean_obj::Value>::cast_ref(c.field(0)),
                r#type: <crate::lean::expr::Expr as lean_obj::Value>::cast_ref(c.field(1)),
                value: <crate::lean::expr::Expr as lean_obj::Value>::cast_ref(c.field(2)),
                body: <crate::lean::expr::Expr as lean_obj::Value>::cast_ref(c.field(3)),
                nondep: c.u8(8) != 0,
            },
            9 if c.has_shape(1, 8) => ExprView::Lit {
                a0: <crate::lean::expr::Literal as lean_obj::Value>::cast_ref(c.field(0)),
            },
            10 if c.has_shape(2, 8) => ExprView::Mdata {
                data_0: <crate::lean::data::kv_map::KVMap as lean_obj::Value>::cast_ref(c.field(0)),
                expr: <crate::lean::expr::Expr as lean_obj::Value>::cast_ref(c.field(1)),
            },
            11 if c.has_shape(3, 8) => ExprView::Proj {
                type_name: <crate::init::prelude::Name as lean_obj::Value>::cast_ref(c.field(0)),
                idx: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(1)),
                r#struct: <crate::lean::expr::Expr as lean_obj::Value>::cast_ref(c.field(2)),
            },
            _ => lean_obj::Obj::bad_shape("Expr", o),
        }
    }
    #[inline]
    fn matches(o: &lean_obj::Obj) -> bool {
        match o.unbox() {
            Some(i) => [].contains(&i),
            None => o.ctor().is_some_and(|c| match c.tag() {
                0 => o.is_exactly(0, 1, 8),
                1 => o.is_exactly(1, 1, 8),
                2 => o.is_exactly(2, 1, 8),
                3 => o.is_exactly(3, 1, 8),
                4 => o.is_exactly(4, 2, 8),
                5 => o.is_exactly(5, 2, 8),
                6 => o.is_exactly(6, 3, 9),
                7 => o.is_exactly(7, 3, 9),
                8 => o.is_exactly(8, 4, 9),
                9 => o.is_exactly(9, 1, 8),
                10 => o.is_exactly(10, 2, 8),
                11 => o.is_exactly(11, 3, 8),
                _ => false,
            }),
        }
    }
}

/// `Lean.Expr`
pub type Expr = lean_obj::Lean<kinds::Expr>;

/// Constructors of [`Expr`].
pub trait ExprApi: Sized {
    /// `Lean.Expr.bvar`
    fn bvar(de_bruijn_index: lean_obj::Nat) -> Self;
    /// `Lean.Expr.fvar`
    fn fvar(fvar_id: crate::lean::expr::FVarId) -> Self;
    /// `Lean.Expr.mvar`
    fn mvar(mvar_id: crate::lean::expr::MVarId) -> Self;
    /// `Lean.Expr.sort`
    fn sort(u: crate::lean::level::Level) -> Self;
    /// `Lean.Expr.const`
    fn r#const(
        decl_name: crate::init::prelude::Name,
        us: crate::List<crate::lean::level::Level>,
    ) -> Self;
    /// `Lean.Expr.app`
    fn app(r#fn: crate::lean::expr::Expr, arg: crate::lean::expr::Expr) -> Self;
    /// `Lean.Expr.lam`
    fn lam(
        binder_name: crate::init::prelude::Name,
        binder_type: crate::lean::expr::Expr,
        body: crate::lean::expr::Expr,
        binder_info: crate::lean::expr::BinderInfo,
    ) -> Self;
    /// `Lean.Expr.forallE`
    fn forall_e(
        binder_name: crate::init::prelude::Name,
        binder_type: crate::lean::expr::Expr,
        body: crate::lean::expr::Expr,
        binder_info: crate::lean::expr::BinderInfo,
    ) -> Self;
    /// `Lean.Expr.letE`
    fn let_e(
        decl_name: crate::init::prelude::Name,
        r#type: crate::lean::expr::Expr,
        value: crate::lean::expr::Expr,
        body: crate::lean::expr::Expr,
        nondep: bool,
    ) -> Self;
    /// `Lean.Expr.lit`
    fn lit(a0: crate::lean::expr::Literal) -> Self;
    /// `Lean.Expr.mdata`
    fn mdata(data_0: crate::lean::data::kv_map::KVMap, expr: crate::lean::expr::Expr) -> Self;
    /// `Lean.Expr.proj`
    fn proj(
        type_name: crate::init::prelude::Name,
        idx: lean_obj::Nat,
        r#struct: crate::lean::expr::Expr,
    ) -> Self;
    fn data(&self) -> u64;
}

impl ExprApi for Expr {
    fn bvar(de_bruijn_index: lean_obj::Nat) -> Self {
        crate::computed::expr_bvar(de_bruijn_index)
    }
    fn fvar(fvar_id: crate::lean::expr::FVarId) -> Self {
        crate::computed::expr_fvar(fvar_id)
    }
    fn mvar(mvar_id: crate::lean::expr::MVarId) -> Self {
        crate::computed::expr_mvar(mvar_id)
    }
    fn sort(u: crate::lean::level::Level) -> Self {
        crate::computed::expr_sort(u)
    }
    fn r#const(
        decl_name: crate::init::prelude::Name,
        us: crate::List<crate::lean::level::Level>,
    ) -> Self {
        crate::computed::expr_const(decl_name, us)
    }
    fn app(r#fn: crate::lean::expr::Expr, arg: crate::lean::expr::Expr) -> Self {
        crate::computed::expr_app(r#fn, arg)
    }
    fn lam(
        binder_name: crate::init::prelude::Name,
        binder_type: crate::lean::expr::Expr,
        body: crate::lean::expr::Expr,
        binder_info: crate::lean::expr::BinderInfo,
    ) -> Self {
        crate::computed::expr_lam(binder_name, binder_type, body, binder_info)
    }
    fn forall_e(
        binder_name: crate::init::prelude::Name,
        binder_type: crate::lean::expr::Expr,
        body: crate::lean::expr::Expr,
        binder_info: crate::lean::expr::BinderInfo,
    ) -> Self {
        crate::computed::expr_forall_e(binder_name, binder_type, body, binder_info)
    }
    fn let_e(
        decl_name: crate::init::prelude::Name,
        r#type: crate::lean::expr::Expr,
        value: crate::lean::expr::Expr,
        body: crate::lean::expr::Expr,
        nondep: bool,
    ) -> Self {
        crate::computed::expr_let_e(decl_name, r#type, value, body, nondep)
    }
    fn lit(a0: crate::lean::expr::Literal) -> Self {
        crate::computed::expr_lit(a0)
    }
    fn mdata(data_0: crate::lean::data::kv_map::KVMap, expr: crate::lean::expr::Expr) -> Self {
        crate::computed::expr_mdata(data_0, expr)
    }
    fn proj(
        type_name: crate::init::prelude::Name,
        idx: lean_obj::Nat,
        r#struct: crate::lean::expr::Expr,
    ) -> Self {
        crate::computed::expr_proj(type_name, idx, r#struct)
    }
    #[inline]
    fn data(&self) -> u64 {
        let c = self.obj().ctor().expect("Expr: a constructor");
        c.u64(0)
    }
}

#[lean_obj::lean_struct("Lean.ExprStructEq", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <ExprStructEq as ExprStructEqApi>::mk(<Expr as ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct ExprStructEq {
    val: Expr,
}

#[lean_obj::lean_struct("Lean.FVarId", trivial)]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = <FVarId as FVarIdApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub struct FVarId {
    name: crate::init::prelude::Name,
}

#[lean_obj::lean_enum("Lean.Literal")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <Literal as LiteralApi>::nat_val(lean_obj::Nat::from_u64(0)))]
pub enum Literal {
    NatVal { val: lean_obj::Nat },
    StrVal { val: lean_obj::LString },
}

#[lean_obj::lean_struct("Lean.MVarId", trivial)]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = <MVarId as MVarIdApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub struct MVarId {
    name: crate::init::prelude::Name,
}

/// `Hash`/`Eq` of [`Literal`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::Literal {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Literal_hash(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_instBEqLiteral_beq(a, b)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    #[derive(lean_obj_macros::Repr)]
    #[lean(name = "Lean.Expr", rust = crate::lean::expr::Expr, inductive)]
    #[lean(ctor = "bvar", variant = Bvar, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::bvar(de_bruijn_index), fields(de_bruijn_index: lean_obj::Nat = "deBruijnIndex"))]
    #[lean(reprctor = "Lean.Expr.bvar", variant = Bvar, args(de_bruijn_index))]
    #[lean(ctor = "fvar", variant = Fvar, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::fvar(fvar_id), fields(fvar_id: crate::lean::expr::FVarId = "fvarId"))]
    #[lean(reprctor = "Lean.Expr.fvar", variant = Fvar, args(fvar_id))]
    #[lean(ctor = "mvar", variant = Mvar, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::mvar(mvar_id), fields(mvar_id: crate::lean::expr::MVarId = "mvarId"))]
    #[lean(reprctor = "Lean.Expr.mvar", variant = Mvar, args(mvar_id))]
    #[lean(ctor = "sort", variant = Sort, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::sort(u), fields(u: crate::lean::level::Level = "u"))]
    #[lean(reprctor = "Lean.Expr.sort", variant = Sort, args(u))]
    #[lean(ctor = "const", variant = Const, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(decl_name, us), fields(decl_name: crate::init::prelude::Name = "declName", us: crate::List<crate::lean::level::Level> = "us"))]
    #[lean(reprctor = "Lean.Expr.const", variant = Const, args(decl_name, us))]
    #[lean(ctor = "app", variant = App, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::app(r#fn, arg), fields(r#fn: crate::lean::expr::Expr = "fn", arg: crate::lean::expr::Expr = "arg"))]
    #[lean(reprctor = "Lean.Expr.app", variant = App, args(r#fn, arg))]
    #[lean(ctor = "lam", variant = Lam, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::lam(binder_name, binder_type, body, binder_info), fields(binder_name: crate::init::prelude::Name = "binderName", binder_type: crate::lean::expr::Expr = "binderType", body: crate::lean::expr::Expr = "body", binder_info: crate::lean::expr::BinderInfo = "binderInfo"))]
    #[lean(reprctor = "Lean.Expr.lam", variant = Lam, args(binder_name, binder_type, body, binder_info))]
    #[lean(ctor = "forallE", variant = ForallE, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::forall_e(binder_name, binder_type, body, binder_info), fields(binder_name: crate::init::prelude::Name = "binderName", binder_type: crate::lean::expr::Expr = "binderType", body: crate::lean::expr::Expr = "body", binder_info: crate::lean::expr::BinderInfo = "binderInfo"))]
    #[lean(reprctor = "Lean.Expr.forallE", variant = ForallE, args(binder_name, binder_type, body, binder_info))]
    #[lean(ctor = "letE", variant = LetE, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::let_e(decl_name, r#type, value, body, nondep), fields(decl_name: crate::init::prelude::Name = "declName", r#type: crate::lean::expr::Expr = "type", value: crate::lean::expr::Expr = "value", body: crate::lean::expr::Expr = "body", nondep: bool = "nondep"))]
    #[lean(reprctor = "Lean.Expr.letE", variant = LetE, args(decl_name, r#type, value, body, nondep))]
    #[lean(ctor = "lit", variant = Lit, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::lit(a0), fields(a0: crate::lean::expr::Literal = _))]
    #[lean(reprctor = "Lean.Expr.lit", variant = Lit, args(a0))]
    #[lean(ctor = "mdata", variant = Mdata, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::mdata(data_0, expr), fields(data_0: crate::lean::data::kv_map::KVMap = "data", expr: crate::lean::expr::Expr = "expr"))]
    #[lean(reprctor = "Lean.Expr.mdata", variant = Mdata, args(data_0, expr))]
    #[lean(ctor = "proj", variant = Proj, mk = <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::proj(type_name, idx, r#struct), fields(type_name: crate::init::prelude::Name = "typeName", idx: lean_obj::Nat = "idx", r#struct: crate::lean::expr::Expr = "struct"))]
    #[lean(reprctor = "Lean.Expr.proj", variant = Proj, args(type_name, idx, r#struct))]
    pub struct Expr;
    pub struct ExprStructEq;
    pub struct FVarId;
    pub struct Literal;
    pub struct MVarId;
}
