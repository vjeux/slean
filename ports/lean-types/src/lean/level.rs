//! Lean module `Lean.Level`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The constructors of [`Level`] (`Lean.Level`), fields borrowed.
pub enum LevelView<'a> {
    /// `Lean.Level.zero`
    Zero,
    /// `Lean.Level.succ`
    Succ { a0: &'a crate::lean::level::Level },
    /// `Lean.Level.max`
    Max {
        a0: &'a crate::lean::level::Level,
        a1: &'a crate::lean::level::Level,
    },
    /// `Lean.Level.imax`
    Imax {
        a0: &'a crate::lean::level::Level,
        a1: &'a crate::lean::level::Level,
    },
    /// `Lean.Level.param`
    Param { a0: &'a crate::init::prelude::Name },
    /// `Lean.Level.mvar`
    Mvar {
        a0: &'a crate::lean::level::LevelMVarId,
    },
    #[doc(hidden)]
    _Phantom(core::convert::Infallible, core::marker::PhantomData<&'a ()>),
}

impl lean_obj::Kind for kinds::Level {
    type View<'a> = LevelView<'a>;
    #[inline(always)]
    #[allow(unreachable_code)]
    fn view(o: &lean_obj::Obj) -> LevelView<'_> {
        if let Some(i) = o.unbox() {
            return match i {
                0 => LevelView::Zero,
                _ => lean_obj::Obj::bad_shape("Level", o),
            };
        }
        let c = o
            .ctor()
            .unwrap_or_else(|| lean_obj::Obj::bad_shape("Level", o));
        match c.tag() {
            1 if c.has_shape(1, 8) => LevelView::Succ {
                a0: <crate::lean::level::Level as lean_obj::Value>::cast_ref(c.field(0)),
            },
            2 if c.has_shape(2, 8) => LevelView::Max {
                a0: <crate::lean::level::Level as lean_obj::Value>::cast_ref(c.field(0)),
                a1: <crate::lean::level::Level as lean_obj::Value>::cast_ref(c.field(1)),
            },
            3 if c.has_shape(2, 8) => LevelView::Imax {
                a0: <crate::lean::level::Level as lean_obj::Value>::cast_ref(c.field(0)),
                a1: <crate::lean::level::Level as lean_obj::Value>::cast_ref(c.field(1)),
            },
            4 if c.has_shape(1, 8) => LevelView::Param {
                a0: <crate::init::prelude::Name as lean_obj::Value>::cast_ref(c.field(0)),
            },
            5 if c.has_shape(1, 8) => LevelView::Mvar {
                a0: <crate::lean::level::LevelMVarId as lean_obj::Value>::cast_ref(c.field(0)),
            },
            _ => lean_obj::Obj::bad_shape("Level", o),
        }
    }
    #[inline]
    fn matches(o: &lean_obj::Obj) -> bool {
        match o.unbox() {
            Some(i) => [0usize].contains(&i),
            None => o.ctor().is_some_and(|c| match c.tag() {
                1 => c.has_shape(1, 8),
                2 => c.has_shape(2, 8),
                3 => c.has_shape(2, 8),
                4 => c.has_shape(1, 8),
                5 => c.has_shape(1, 8),
                _ => false,
            }),
        }
    }
}

/// `Lean.Level`
pub type Level = lean_obj::Lean<kinds::Level>;

/// Constructors of [`Level`].
pub trait LevelApi: Sized {
    /// `Lean.Level.zero`
    fn zero() -> Self;
    /// `Lean.Level.succ`
    fn succ(a0: crate::lean::level::Level) -> Self;
    /// `Lean.Level.max`
    fn max(a0: crate::lean::level::Level, a1: crate::lean::level::Level) -> Self;
    /// `Lean.Level.imax`
    fn imax(a0: crate::lean::level::Level, a1: crate::lean::level::Level) -> Self;
    /// `Lean.Level.param`
    fn param(a0: crate::init::prelude::Name) -> Self;
    /// `Lean.Level.mvar`
    fn mvar(a0: crate::lean::level::LevelMVarId) -> Self;
    fn data(&self) -> u64;
}

impl LevelApi for Level {
    fn zero() -> Self {
        crate::computed::level_zero()
    }
    fn succ(a0: crate::lean::level::Level) -> Self {
        crate::computed::level_succ(a0)
    }
    fn max(a0: crate::lean::level::Level, a1: crate::lean::level::Level) -> Self {
        crate::computed::level_max(a0, a1)
    }
    fn imax(a0: crate::lean::level::Level, a1: crate::lean::level::Level) -> Self {
        crate::computed::level_imax(a0, a1)
    }
    fn param(a0: crate::init::prelude::Name) -> Self {
        crate::computed::level_param(a0)
    }
    fn mvar(a0: crate::lean::level::LevelMVarId) -> Self {
        crate::computed::level_mvar(a0)
    }
    #[inline]
    fn data(&self) -> u64 {
        match self.obj().ctor() {
            Some(c) => c.u64(0),
            None => crate::computed::level_data_of_scalar(self.obj()),
        }
    }
}

#[lean_obj::lean_struct("Lean.Level.PP.Context")]
pub struct Context {
    mvars: bool,
    #[lean("lIndex?")]
    l_index_q: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Level.PP.Result")]
pub enum Result {
    Leaf(crate::init::prelude::Name),
    Num(lean_obj::Nat),
    Offset(Result, lean_obj::Nat),
    MaxNode(crate::List<Result>),
    ImaxNode(crate::List<Result>),
}

#[lean_obj::lean_struct("Lean.LevelMVarId", trivial)]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = <LevelMVarId as LevelMVarIdApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub struct LevelMVarId {
    name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Level.Canonical.Node")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default =<Node as NodeApi>:: mk (lean_obj::Nat::from_u64 (0) ,<crate::List<VarNode> as crate::ListApi<_>>:: nil ()))]
pub struct Node {
    r#const: lean_obj::Nat,
    var: crate::List<VarNode>,
}

#[lean_obj::lean_struct("Lean.Level.Canonical.VarNode")]
#[derive(LeanBEq, LeanRepr)]
pub struct VarNode {
    var: crate::init::prelude::Name,
    offset: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    #[derive(lean_obj_macros::Repr, lean_obj_macros::Inhabited)]
    #[lean(default = <crate::lean::level::Level as crate::lean::level::LevelApi>::zero())]
    #[lean(name = "Lean.Level", rust = crate::lean::level::Level, inductive)]
    #[lean(ctor = "zero", variant = Zero, mk = <crate::lean::level::Level as crate::lean::level::LevelApi>::zero(), fields())]
    #[lean(reprctor = "Lean.Level.zero", variant = Zero, args())]
    #[lean(ctor = "succ", variant = Succ, mk = <crate::lean::level::Level as crate::lean::level::LevelApi>::succ(a0), fields(a0: crate::lean::level::Level = _))]
    #[lean(reprctor = "Lean.Level.succ", variant = Succ, args(a0))]
    #[lean(ctor = "max", variant = Max, mk = <crate::lean::level::Level as crate::lean::level::LevelApi>::max(a0, a1), fields(a0: crate::lean::level::Level = _, a1: crate::lean::level::Level = _))]
    #[lean(reprctor = "Lean.Level.max", variant = Max, args(a0, a1))]
    #[lean(ctor = "imax", variant = Imax, mk = <crate::lean::level::Level as crate::lean::level::LevelApi>::imax(a0, a1), fields(a0: crate::lean::level::Level = _, a1: crate::lean::level::Level = _))]
    #[lean(reprctor = "Lean.Level.imax", variant = Imax, args(a0, a1))]
    #[lean(ctor = "param", variant = Param, mk = <crate::lean::level::Level as crate::lean::level::LevelApi>::param(a0), fields(a0: crate::init::prelude::Name = _))]
    #[lean(reprctor = "Lean.Level.param", variant = Param, args(a0))]
    #[lean(ctor = "mvar", variant = Mvar, mk = <crate::lean::level::Level as crate::lean::level::LevelApi>::mvar(a0), fields(a0: crate::lean::level::LevelMVarId = _))]
    #[lean(reprctor = "Lean.Level.mvar", variant = Mvar, args(a0))]
    pub struct Level;
    pub struct Context;
    pub struct Result;
    pub struct LevelMVarId;
    pub struct Node;
    pub struct VarNode;
}
