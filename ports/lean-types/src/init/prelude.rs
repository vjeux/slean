//! Lean module `Init.Prelude`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Add", trivial)]
pub struct Add<T0> {
    add: lean_obj::Obj,
}

#[lean_obj::lean_struct("Append", trivial)]
pub struct Append<T0> {
    append: lean_obj::Obj,
}

#[lean_obj::lean_struct("Applicative")]
pub struct Applicative<T0> {
    to_functor: Functor<T0>,
    to_pure: Pure<T0>,
    to_seq: Seq<T0>,
    to_seq_left: SeqLeft<T0>,
    to_seq_right: SeqRight<T0>,
}

#[lean_obj::lean_struct("BEq", trivial)]
pub struct BEq<T0> {
    beq: lean_obj::Obj,
}

#[lean_obj::lean_struct("Bind", trivial)]
pub struct Bind<T0> {
    bind: lean_obj::Obj,
}

#[lean_obj::lean_struct("BitVec", ctor = "BitVec.ofFin", trivial)]
pub struct BitVec {
    to_fin: Fin,
}

#[lean_obj::lean_enum("Bool")]
#[derive(LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::init::prelude::Bool::False)]
pub enum Bool {
    False,
    True,
}

#[lean_obj::lean_enum("EStateM.Result")]
#[lean(skip(Elim))]
pub enum Result<T0, T1, T2> {
    Ok(T2, T1),
    Error(T0, T1),
}

#[lean_obj::lean_enum("Except")]
#[lean(skip(Elim))]
pub enum Except<T0, T1> {
    Error(T0),
    Ok(T1),
}

#[lean_obj::lean_struct("Fin", trivial)]
pub struct Fin {
    val: lean_obj::Nat,
}

#[lean_obj::lean_struct("Functor")]
pub struct Functor<T0> {
    map: lean_obj::Obj,
    map_const: lean_obj::Obj,
}

#[lean_obj::lean_struct("HAppend", trivial)]
pub struct HAppend<T0, T1> {
    h_append: lean_obj::Obj,
}

#[lean_obj::lean_struct("Hashable", trivial)]
pub struct Hashable<T0> {
    hash: lean_obj::Obj,
}

#[lean_obj::lean_struct("Inhabited", trivial)]
pub struct Inhabited<T0> {
    default: T0,
}

/// The fields of [`LE`] (`LE`), borrowed.
pub struct LEView<'a, T0> {
    #[doc(hidden)]
    pub _p: core::marker::PhantomData<&'a (T0,)>,
}

impl<T0: lean_obj::Value> lean_obj::Kind for kinds::LE<T0> {
    type View<'a> = LEView<'a, T0>;
    fn view(o: &lean_obj::Obj) -> LEView<'_, T0> {
        let c = ();
        assert!(o.unbox() == Some(0), "LE: not a LE: {o:?}");
        LEView {
            _p: {
                let _ = c;
                core::marker::PhantomData
            },
        }
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        o.unbox() == Some(0)
    }
}

/// `LE`
pub type LE<T0> = lean_obj::Lean<kinds::LE<T0>>;

/// Constructor, fields and updates of [`LE`].
pub trait LEApi<T0>: Sized {
    /// `LE.mk`
    fn mk() -> Self;
}

impl<T0: lean_obj::Value> LEApi<T0> for LE<T0> {
    fn mk() -> Self {
        lean_obj::Lean::from_obj(lean_obj::Obj::boxed(0))
    }
}

/// The fields of [`LT`] (`LT`), borrowed.
pub struct LTView<'a, T0> {
    #[doc(hidden)]
    pub _p: core::marker::PhantomData<&'a (T0,)>,
}

impl<T0: lean_obj::Value> lean_obj::Kind for kinds::LT<T0> {
    type View<'a> = LTView<'a, T0>;
    fn view(o: &lean_obj::Obj) -> LTView<'_, T0> {
        let c = ();
        assert!(o.unbox() == Some(0), "LT: not a LT: {o:?}");
        LTView {
            _p: {
                let _ = c;
                core::marker::PhantomData
            },
        }
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        o.unbox() == Some(0)
    }
}

/// `LT`
pub type LT<T0> = lean_obj::Lean<kinds::LT<T0>>;

/// Constructor, fields and updates of [`LT`].
pub trait LTApi<T0>: Sized {
    /// `LT.mk`
    fn mk() -> Self;
}

impl<T0: lean_obj::Value> LTApi<T0> for LT<T0> {
    fn mk() -> Self {
        lean_obj::Lean::from_obj(lean_obj::Obj::boxed(0))
    }
}

#[lean_obj::lean_struct("Lean.Macro.Context")]
pub struct Context {
    methods: lean_obj::Obj,
    quot_context: Name,
    curr_macro_scope: lean_obj::Nat,
    curr_rec_depth: lean_obj::Nat,
    max_rec_depth: lean_obj::Nat,
    r#ref: Syntax,
}

#[lean_obj::lean_enum("Lean.Macro.Exception")]
#[lean(skip(Elim))]
pub enum Exception {
    Error(Syntax, lean_obj::LString),
    UnsupportedSyntax,
}

#[lean_obj::lean_struct("Lean.Macro.Methods")]
pub struct Methods {
    #[lean("expandMacro?")]
    expand_macro_q: lean_obj::Obj,
    get_curr_namespace: lean_obj::Obj,
    has_decl: lean_obj::Obj,
    resolve_namespace: lean_obj::Obj,
    resolve_global_name: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "Lean.Macro.State",
    ctor = "_private.Init.Prelude.0.Lean.Macro.State.mk"
)]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(lean_obj::Nat::from_u64(0), <crate::List<crate::Prod<Name, lean_obj::LString>> as crate::ListApi<_>>::nil(), <crate::List<Name> as crate::ListApi<_>>::nil()))]
pub struct State {
    macro_scope: lean_obj::Nat,
    trace_msgs: crate::List<crate::Prod<Name, lean_obj::LString>>,
    expanded_macro_decls: crate::List<Name>,
}

#[lean_obj::lean_struct("Lean.MacroScopesView")]
pub struct MacroScopesView {
    name: Name,
    imported: Name,
    ctx: Name,
    scopes: crate::List<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.MonadQuotation")]
pub struct MonadQuotation<T0> {
    to_monad_ref: MonadRef<T0>,
    get_curr_macro_scope: T0,
    get_context: T0,
    with_fresh_macro_scope: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.MonadRef")]
pub struct MonadRef<T0> {
    get_ref: T0,
    with_ref: lean_obj::Obj,
}

/// The constructors of [`Name`] (`Lean.Name`), fields borrowed.
pub enum NameView<'a> {
    /// `Lean.Name.anonymous`
    Anonymous,
    /// `Lean.Name.str`
    Str {
        pre: &'a crate::init::prelude::Name,
        str: &'a lean_obj::LString,
    },
    /// `Lean.Name.num`
    Num {
        pre: &'a crate::init::prelude::Name,
        i: &'a lean_obj::Nat,
    },
    #[doc(hidden)]
    _Phantom(core::convert::Infallible, core::marker::PhantomData<&'a ()>),
}

impl lean_obj::Kind for kinds::Name {
    type View<'a> = NameView<'a>;
    #[inline(always)]
    #[allow(unreachable_code)]
    fn view(o: &lean_obj::Obj) -> NameView<'_> {
        if let Some(i) = o.unbox() {
            return match i {
                0 => NameView::Anonymous,
                _ => lean_obj::Obj::bad_shape("Name", o),
            };
        }
        let c = o
            .ctor()
            .unwrap_or_else(|| lean_obj::Obj::bad_shape("Name", o));
        match c.tag() {
            1 if c.has_shape(2, 8) => NameView::Str {
                pre: <crate::init::prelude::Name as lean_obj::Value>::cast_ref(c.field(0)),
                str: <lean_obj::LString as lean_obj::Value>::cast_ref(c.field(1)),
            },
            2 if c.has_shape(2, 8) => NameView::Num {
                pre: <crate::init::prelude::Name as lean_obj::Value>::cast_ref(c.field(0)),
                i: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(1)),
            },
            _ => lean_obj::Obj::bad_shape("Name", o),
        }
    }
    #[inline]
    fn matches(o: &lean_obj::Obj) -> bool {
        match o.unbox() {
            Some(i) => [0usize].contains(&i),
            None => o.ctor().is_some_and(|c| match c.tag() {
                1 => o.is_exactly(1, 2, 8),
                2 => o.is_exactly(2, 2, 8),
                _ => false,
            }),
        }
    }
}

/// `Lean.Name`
pub type Name = lean_obj::Lean<kinds::Name>;

/// Constructors of [`Name`].
pub trait NameApi: Sized {
    /// `Lean.Name.anonymous`
    fn anonymous() -> Self;
    /// `Lean.Name.str`
    fn str(pre: crate::init::prelude::Name, str: lean_obj::LString) -> Self;
    /// `Lean.Name.num`
    fn num(pre: crate::init::prelude::Name, i: lean_obj::Nat) -> Self;
    fn hash(&self) -> u64;
}

impl NameApi for Name {
    fn anonymous() -> Self {
        crate::computed::name_anonymous()
    }
    fn str(pre: crate::init::prelude::Name, str: lean_obj::LString) -> Self {
        crate::computed::name_str(pre, str)
    }
    fn num(pre: crate::init::prelude::Name, i: lean_obj::Nat) -> Self {
        crate::computed::name_num(pre, i)
    }
    #[inline]
    fn hash(&self) -> u64 {
        match self.obj().ctor() {
            Some(c) => c.u64(0),
            None => crate::computed::name_hash_of_scalar(self.obj()),
        }
    }
}

#[lean_obj::lean_enum("Lean.ParserDescr")]
#[lean(skip(Elim))]
pub enum ParserDescr {
    Const {
        name: Name,
    },
    Unary {
        name: Name,
        p: ParserDescr,
    },
    Binary {
        name: Name,
        #[lean("p₁")]
        p1: ParserDescr,
        #[lean("p₂")]
        p2: ParserDescr,
    },
    Node {
        kind: Name,
        prec: lean_obj::Nat,
        p: ParserDescr,
    },
    TrailingNode {
        kind: Name,
        prec: lean_obj::Nat,
        lhs_prec: lean_obj::Nat,
        p: ParserDescr,
    },
    Symbol {
        val: lean_obj::LString,
    },
    NonReservedSymbol {
        val: lean_obj::LString,
        include_ident: bool,
    },
    Cat {
        cat_name: Name,
        rbp: lean_obj::Nat,
    },
    Parser {
        decl_name: Name,
    },
    NodeWithAntiquot {
        name: lean_obj::LString,
        kind: Name,
        p: ParserDescr,
    },
    SepBy {
        p: ParserDescr,
        sep: lean_obj::LString,
        psep: ParserDescr,
        allow_trailing_sep: bool,
    },
    SepBy1 {
        p: ParserDescr,
        sep: lean_obj::LString,
        psep: ParserDescr,
        allow_trailing_sep: bool,
    },
    UnicodeSymbol {
        val: lean_obj::LString,
        ascii_val: lean_obj::LString,
        #[lean("preserveForPP")]
        preserve_for_pp: bool,
    },
}

#[lean_obj::lean_enum("Lean.SourceInfo")]
#[derive(LeanBEq, LeanRepr)]
#[lean(reads(place))]
#[lean(skip(BEq), skip(Repr), skip(Elim))]
pub enum SourceInfo {
    Original {
        leading: SubstringRaw,
        pos: PosRaw,
        trailing: SubstringRaw,
        end_pos: PosRaw,
    },
    Synthetic {
        pos: PosRaw,
        end_pos: PosRaw,
        canonical: bool,
    },
    None,
}

#[lean_obj::lean_enum("Lean.Syntax")]
#[derive(LeanRepr)]
#[lean(skip(Repr), skip(Elim))]
pub enum Syntax {
    Missing,
    Node {
        info: SourceInfo,
        kind: Name,
        args: lean_obj::LArray<Syntax>,
    },
    Atom {
        info: SourceInfo,
        val: lean_obj::LString,
    },
    Ident {
        info: SourceInfo,
        raw_val: SubstringRaw,
        val: Name,
        preresolved: crate::List<Preresolved>,
    },
}

#[lean_obj::lean_enum("Lean.Syntax.Preresolved")]
#[derive(LeanBEq, LeanRepr)]
#[lean(skip(BEq), skip(Repr), skip(Elim))]
pub enum Preresolved {
    Namespace {
        ns: Name,
    },
    Decl {
        n: Name,
        fields: crate::List<lean_obj::LString>,
    },
}

#[lean_obj::lean_struct("Lean.Syntax.SepArray", trivial)]
pub struct SepArray {
    elems_and_seps: lean_obj::LArray<Syntax>,
}

#[lean_obj::lean_struct("Lean.Syntax.TSepArray", trivial)]
pub struct TSepArray {
    elems_and_seps: lean_obj::LArray<Syntax>,
}

#[lean_obj::lean_struct("Lean.TSyntax", trivial)]
#[derive(LeanRepr)]
#[lean(inst(Repr = "Lean.Syntax.instReprTSyntax"), no_inst(Repr), extra(Repr = [&::lean_obj::Obj]))]
pub struct TSyntax {
    raw: Syntax,
}

/// The fields of [`Membership`] (`Membership`), borrowed.
pub struct MembershipView<'a, T1> {
    #[doc(hidden)]
    pub _p: core::marker::PhantomData<&'a (T1,)>,
}

impl<T1: lean_obj::Value> lean_obj::Kind for kinds::Membership<T1> {
    type View<'a> = MembershipView<'a, T1>;
    fn view(o: &lean_obj::Obj) -> MembershipView<'_, T1> {
        let c = ();
        assert!(o.unbox() == Some(0), "Membership: not a Membership: {o:?}");
        MembershipView {
            _p: {
                let _ = c;
                core::marker::PhantomData
            },
        }
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        o.unbox() == Some(0)
    }
}

/// `Membership`
pub type Membership<T1> = lean_obj::Lean<kinds::Membership<T1>>;

/// Constructor, fields and updates of [`Membership`].
pub trait MembershipApi<T1>: Sized {
    /// `Membership.mk`
    fn mk() -> Self;
}

impl<T1: lean_obj::Value> MembershipApi<T1> for Membership<T1> {
    fn mk() -> Self {
        lean_obj::Lean::from_obj(lean_obj::Obj::boxed(0))
    }
}

#[lean_obj::lean_struct("Monad")]
pub struct Monad<T0> {
    to_applicative: Applicative<T0>,
    to_bind: Bind<T0>,
}

#[lean_obj::lean_struct("MonadExcept")]
pub struct MonadExcept<T1> {
    throw: lean_obj::Obj,
    try_catch: lean_obj::Obj,
}

#[lean_obj::lean_struct("MonadExceptOf")]
pub struct MonadExceptOf<T1> {
    throw: lean_obj::Obj,
    try_catch: lean_obj::Obj,
}

#[lean_obj::lean_struct("MonadFunctor", trivial)]
pub struct MonadFunctor<T1> {
    monad_map: lean_obj::Obj,
}

#[lean_obj::lean_struct("MonadFunctorT", trivial)]
pub struct MonadFunctorT<T0, T1> {
    monad_map: lean_obj::Obj,
}

#[lean_obj::lean_struct("MonadLift", trivial)]
pub struct MonadLift<T1> {
    monad_lift: lean_obj::Obj,
}

#[lean_obj::lean_struct("MonadLiftT", trivial)]
pub struct MonadLiftT<T0, T1> {
    monad_lift: lean_obj::Obj,
}

#[lean_obj::lean_struct("MonadReaderOf", trivial)]
pub struct MonadReaderOf<T1> {
    read: T1,
}

#[lean_obj::lean_struct("MonadState")]
pub struct MonadState<T1> {
    get: T1,
    set: lean_obj::Obj,
    modify_get: lean_obj::Obj,
}

#[lean_obj::lean_struct("MonadStateOf")]
pub struct MonadStateOf<T1> {
    get: T1,
    set: lean_obj::Obj,
    modify_get: lean_obj::Obj,
}

#[lean_obj::lean_struct("MonadWithReader", trivial)]
pub struct MonadWithReader<T1> {
    with_reader: lean_obj::Obj,
}

#[lean_obj::lean_struct("MonadWithReaderOf", trivial)]
pub struct MonadWithReaderOf<T1> {
    with_reader: lean_obj::Obj,
}

#[lean_obj::lean_struct("OfNat", trivial)]
pub struct OfNat<T0> {
    of_nat: T0,
}

#[lean_obj::lean_struct("OrElse", trivial)]
pub struct OrElse<T0> {
    or_else: lean_obj::Obj,
}

#[lean_obj::lean_struct("PLift", ctor = "PLift.up", trivial)]
#[derive(LeanDecidableEq)]
pub struct PLift<T0> {
    down: T0,
}

#[lean_obj::lean_enum("PUnit", inductive)]
pub enum PUnit {
    Unit,
}

#[lean_obj::lean_struct("Pure", trivial)]
pub struct Pure<T0> {
    pure: lean_obj::Obj,
}

#[lean_obj::lean_struct("Seq", trivial)]
pub struct Seq<T0> {
    seq: lean_obj::Obj,
}

#[lean_obj::lean_struct("SeqLeft", trivial)]
pub struct SeqLeft<T0> {
    seq_left: lean_obj::Obj,
}

#[lean_obj::lean_struct("SeqRight", trivial)]
pub struct SeqRight<T0> {
    seq_right: lean_obj::Obj,
}

#[lean_obj::lean_struct("String.Pos.Raw", trivial)]
#[derive(LeanHashable)]
#[lean(inst(Hashable = "String.instHashableRaw"))]
pub struct PosRaw {
    byte_idx: lean_obj::Nat,
}

#[lean_obj::lean_struct("Substring.Raw")]
pub struct SubstringRaw {
    str: lean_obj::LString,
    start_pos: PosRaw,
    stop_pos: PosRaw,
}

#[lean_obj::lean_struct("Subtype", trivial)]
pub struct Subtype<T0, T1> {
    val: T0,
}

#[lean_obj::lean_struct("ULift", ctor = "ULift.up", trivial)]
#[derive(LeanDecidableEq)]
pub struct ULift<T0> {
    down: T0,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Add<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Append<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Applicative<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct BEq<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Bind<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct BitVec;
    pub struct Result<T0, T1, T2>(core::marker::PhantomData<fn() -> (T0, T1, T2)>);
    pub struct Except<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct Fin;
    pub struct Functor<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct HAppend<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct Hashable<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Inhabited<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct LE<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct LT<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Context;
    pub struct Exception;
    pub struct Methods;
    pub struct State;
    pub struct MacroScopesView;
    pub struct MonadQuotation<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MonadRef<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Name;
    pub struct ParserDescr;
    pub struct SourceInfo;
    pub struct Syntax;
    pub struct Preresolved;
    pub struct SepArray;
    pub struct TSepArray;
    pub struct TSyntax;
    pub struct Membership<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct Monad<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MonadExcept<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct MonadExceptOf<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct MonadFunctor<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct MonadFunctorT<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct MonadLift<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct MonadLiftT<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct MonadReaderOf<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct MonadState<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct MonadStateOf<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct MonadWithReader<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct MonadWithReaderOf<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct OfNat<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct OrElse<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct PLift<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct PUnit;
    pub struct Pure<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Seq<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct SeqLeft<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct SeqRight<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct PosRaw;
    pub struct SubstringRaw;
    pub struct Subtype<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct ULift<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
