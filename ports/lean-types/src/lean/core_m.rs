//! Lean module `Lean.CoreM`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Core.Cache")]
#[derive(LeanInhabited)]
#[lean(default = <Cache as CacheApi>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::NodeApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::NodeApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>>::null(); 32])))))]
pub struct Cache {
    inst_level_type: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::init::prelude::Name,
        crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>,
    >,
    inst_level_value: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::init::prelude::Name,
        crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>,
    >,
}

/// The fields of [`Context`] (`Lean.Core.Context`), borrowed.
pub struct ContextView<'a> {
    /// `toCold`
    pub to_cold: &'a crate::lean::core_m::Cold,
    /// `currRecDepth`
    pub curr_rec_depth: &'a lean_obj::Nat,
    /// `ref`
    pub r#ref: &'a crate::init::prelude::Syntax,
    /// `optionFlags`
    pub option_flags: u16,
    /// `suppressElabErrors`
    pub suppress_elab_errors: bool,
    /// `checkDeprecated`
    pub check_deprecated: crate::lean::core_m::DeprecationCheck,
    /// `isRecordingDeps`
    pub is_recording_deps: bool,
    #[doc(hidden)]
    pub _p: core::marker::PhantomData<&'a ()>,
}

impl lean_obj::Kind for kinds::Context {
    type View<'a> = ContextView<'a>;
    fn view(o: &lean_obj::Obj) -> ContextView<'_> {
        let c = o
            .ctor()
            .filter(|c| c.tag() == 0 && c.has_shape(3, 5))
            .unwrap_or_else(|| panic!("Context: not a Context: {o:?}"));
        ContextView {
            to_cold: <crate::lean::core_m::Cold as lean_obj::Value>::cast_ref(c.field(0)),
            curr_rec_depth: <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(1)),
            r#ref: <crate::init::prelude::Syntax as lean_obj::Value>::cast_ref(c.field(2)),
            option_flags: c.u16(0),
            suppress_elab_errors: c.u8(2) != 0,
            check_deprecated: crate::lean::core_m::DeprecationCheck::from_repr(c.u8(3)),
            is_recording_deps: c.u8(4) != 0,
            _p: core::marker::PhantomData,
        }
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        o.ctor().is_some_and(|c| c.tag() == 0 && c.has_shape(3, 5))
    }
}

/// `Lean.Core.Context`
pub type Context = lean_obj::Lean<kinds::Context>;

/// Constructor, fields and updates of [`Context`].
pub trait ContextApi: Sized {
    /// `Lean.Core.Context.mk`
    fn mk(
        to_cold: crate::lean::core_m::Cold,
        curr_rec_depth: lean_obj::Nat,
        r#ref: crate::init::prelude::Syntax,
        option_flags: u16,
        suppress_elab_errors: bool,
        check_deprecated: crate::lean::core_m::DeprecationCheck,
        is_recording_deps: bool,
    ) -> Self;
    /// `toCold`
    fn to_cold(&self) -> &crate::lean::core_m::Cold;
    /// `{ self with toCold := v }`
    fn with_to_cold(self, v: crate::lean::core_m::Cold) -> Self;
    /// `currRecDepth`
    fn curr_rec_depth(&self) -> &lean_obj::Nat;
    /// `{ self with currRecDepth := v }`
    fn with_curr_rec_depth(self, v: lean_obj::Nat) -> Self;
    /// `ref`
    fn r#ref(&self) -> &crate::init::prelude::Syntax;
    /// `{ self with ref := v }`
    fn with_ref(self, v: crate::init::prelude::Syntax) -> Self;
    /// `optionFlags`
    fn option_flags(&self) -> u16;
    /// `{ self with optionFlags := v }`
    fn with_option_flags(self, v: u16) -> Self;
    /// `suppressElabErrors`
    fn suppress_elab_errors(&self) -> bool;
    /// `{ self with suppressElabErrors := v }`
    fn with_suppress_elab_errors(self, v: bool) -> Self;
    /// `checkDeprecated`
    fn check_deprecated(&self) -> crate::lean::core_m::DeprecationCheck;
    /// `{ self with checkDeprecated := v }`
    fn with_check_deprecated(self, v: crate::lean::core_m::DeprecationCheck) -> Self;
    /// `isRecordingDeps`
    fn is_recording_deps(&self) -> bool;
    /// `{ self with isRecordingDeps := v }`
    fn with_is_recording_deps(self, v: bool) -> Self;
}

impl ContextApi for Context {
    fn mk(
        to_cold: crate::lean::core_m::Cold,
        curr_rec_depth: lean_obj::Nat,
        r#ref: crate::init::prelude::Syntax,
        option_flags: u16,
        suppress_elab_errors: bool,
        check_deprecated: crate::lean::core_m::DeprecationCheck,
        is_recording_deps: bool,
    ) -> Self {
        lean_obj::Lean::from_obj(
            lean_obj::Obj::new_ctor(
                0,
                [
                    lean_obj::Value::into_obj(to_cold),
                    lean_obj::Value::into_obj(curr_rec_depth),
                    lean_obj::Value::into_obj(r#ref),
                ],
                5,
            )
            .u16(0, option_flags)
            .u8(2, suppress_elab_errors as u8)
            .u8(3, check_deprecated as u8)
            .u8(4, is_recording_deps as u8)
            .finish(),
        )
    }
    fn to_cold(&self) -> &crate::lean::core_m::Cold {
        let c = self
            .obj()
            .ctor()
            .filter(|c| c.tag() == 0 && c.has_shape(3, 5))
            .unwrap_or_else(|| panic!("Context: not a Context: {:?}", self.obj()));
        <crate::lean::core_m::Cold as lean_obj::Value>::cast_ref(c.field(0))
    }
    fn with_to_cold(self, v: crate::lean::core_m::Cold) -> Self {
        let mut o = self.into_obj();
        {
            let mut m = o.make_mut().expect("a constructor");
            m.set(0, lean_obj::Value::into_obj(v));
        }
        lean_obj::Lean::from_obj(o)
    }
    fn curr_rec_depth(&self) -> &lean_obj::Nat {
        let c = self
            .obj()
            .ctor()
            .filter(|c| c.tag() == 0 && c.has_shape(3, 5))
            .unwrap_or_else(|| panic!("Context: not a Context: {:?}", self.obj()));
        <lean_obj::Nat as lean_obj::Value>::cast_ref(c.field(1))
    }
    fn with_curr_rec_depth(self, v: lean_obj::Nat) -> Self {
        let mut o = self.into_obj();
        {
            let mut m = o.make_mut().expect("a constructor");
            m.set(1, lean_obj::Value::into_obj(v));
        }
        lean_obj::Lean::from_obj(o)
    }
    fn r#ref(&self) -> &crate::init::prelude::Syntax {
        let c = self
            .obj()
            .ctor()
            .filter(|c| c.tag() == 0 && c.has_shape(3, 5))
            .unwrap_or_else(|| panic!("Context: not a Context: {:?}", self.obj()));
        <crate::init::prelude::Syntax as lean_obj::Value>::cast_ref(c.field(2))
    }
    fn with_ref(self, v: crate::init::prelude::Syntax) -> Self {
        let mut o = self.into_obj();
        {
            let mut m = o.make_mut().expect("a constructor");
            m.set(2, lean_obj::Value::into_obj(v));
        }
        lean_obj::Lean::from_obj(o)
    }
    fn option_flags(&self) -> u16 {
        let c = self
            .obj()
            .ctor()
            .filter(|c| c.tag() == 0 && c.has_shape(3, 5))
            .unwrap_or_else(|| panic!("Context: not a Context: {:?}", self.obj()));
        c.u16(0)
    }
    fn with_option_flags(self, v: u16) -> Self {
        let mut o = self.into_obj();
        {
            let mut m = o.make_mut().expect("a constructor");
            m.set_u16(0, v);
        }
        lean_obj::Lean::from_obj(o)
    }
    fn suppress_elab_errors(&self) -> bool {
        let c = self
            .obj()
            .ctor()
            .filter(|c| c.tag() == 0 && c.has_shape(3, 5))
            .unwrap_or_else(|| panic!("Context: not a Context: {:?}", self.obj()));
        c.u8(2) != 0
    }
    fn with_suppress_elab_errors(self, v: bool) -> Self {
        let mut o = self.into_obj();
        {
            let mut m = o.make_mut().expect("a constructor");
            m.set_u8(2, v as u8);
        }
        lean_obj::Lean::from_obj(o)
    }
    fn check_deprecated(&self) -> crate::lean::core_m::DeprecationCheck {
        let c = self
            .obj()
            .ctor()
            .filter(|c| c.tag() == 0 && c.has_shape(3, 5))
            .unwrap_or_else(|| panic!("Context: not a Context: {:?}", self.obj()));
        crate::lean::core_m::DeprecationCheck::from_repr(c.u8(3))
    }
    fn with_check_deprecated(self, v: crate::lean::core_m::DeprecationCheck) -> Self {
        let mut o = self.into_obj();
        {
            let mut m = o.make_mut().expect("a constructor");
            m.set_u8(3, v as u8);
        }
        lean_obj::Lean::from_obj(o)
    }
    fn is_recording_deps(&self) -> bool {
        let c = self
            .obj()
            .ctor()
            .filter(|c| c.tag() == 0 && c.has_shape(3, 5))
            .unwrap_or_else(|| panic!("Context: not a Context: {:?}", self.obj()));
        c.u8(4) != 0
    }
    fn with_is_recording_deps(self, v: bool) -> Self {
        let mut o = self.into_obj();
        {
            let mut m = o.make_mut().expect("a constructor");
            m.set_u8(4, v as u8);
        }
        lean_obj::Lean::from_obj(o)
    }
}

#[lean_obj::lean_struct("Lean.Core.Context.Cold")]
pub struct Cold {
    file_name: lean_obj::LString,
    file_map: crate::lean::data::position::FileMap,
    options: crate::lean::data::options::Options,
    max_rec_depth: lean_obj::Nat,
    curr_namespace: crate::init::prelude::Name,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
    init_heartbeats: lean_obj::Nat,
    max_heartbeats: lean_obj::Nat,
    quot_context: crate::init::prelude::Name,
    curr_macro_scope: lean_obj::Nat,
    #[lean("cancelTk?")]
    cancel_tk_q: crate::Option<crate::init::system::cancel_token::CancelToken>,
    inherited_trace_options:
        crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Name>,
}

#[lean_obj::lean_enum("Lean.Core.DeprecationCheck")]
#[lean(skip(Elim))]
pub enum DeprecationCheck {
    All,
    UserWritten,
    None,
}

#[lean_obj::lean_struct("Lean.Core.SavedState")]
pub struct SavedState {
    to_state: State,
    passed_heartbeats: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Core.State")]
pub struct State {
    env: crate::lean::environment::LeanEnvironment,
    next_macro_scope: lean_obj::Nat,
    ngen: crate::init::meta_types::NameGenerator,
    aux_decl_n_gen: DeclNameGenerator,
    trace_state: crate::lean::util::trace::TraceState,
    cache: Cache,
    recorded_deps: RecordedDeps,
    messages: crate::lean::message::MessageLog,
    info_state: crate::lean::elab::info_tree::types::InfoState,
    snapshot_tasks: lean_obj::LArray<
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotTree>,
    >,
}

#[lean_obj::lean_struct("Lean.DeclNameGenerator")]
#[derive(LeanInhabited)]
#[lean(default = <DeclNameGenerator as DeclNameGeneratorApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(1), <crate::List<lean_obj::Nat> as crate::ListApi<_>>::nil()))]
pub struct DeclNameGenerator {
    name_prefix: crate::init::prelude::Name,
    idx: lean_obj::Nat,
    parent_idxs: crate::List<lean_obj::Nat>,
}

#[lean_obj::lean_enum("Lean.InstanceChange")]
#[derive(LeanBEq)]
#[lean(skip(BEq), skip(Elim))]
pub enum InstanceChange {
    Add {
        val: crate::lean::expr::Expr,
        priority: lean_obj::Nat,
        synth_order: lean_obj::LArray<lean_obj::Nat>,
    },
    Erase {
        decl_name: crate::init::prelude::Name,
    },
}

#[lean_obj::lean_struct("Lean.MonadDeclNameGenerator")]
pub struct MonadDeclNameGenerator<T0> {
    get_decl_n_gen: T0,
    set_decl_n_gen: lean_obj::Obj,
}

/// `Lean.OptionFlags`, represented by its field `bits`.
pub type OptionFlags = u16;

#[lean_obj::lean_struct("Lean.RecordedDeps")]
#[derive(LeanInhabited)]
#[lean(default = <RecordedDeps as RecordedDepsApi>::mk(lean_obj::LArray::from_vec(vec![]), <crate::lean::data::options::Options as crate::lean::data::options::OptionsApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), false), lean_obj::LArray::from_vec(vec![]), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![])))]
pub struct RecordedDeps {
    options: lean_obj::LArray<crate::init::prelude::Name>,
    base: crate::lean::data::options::Options,
    ext_gens: lean_obj::LArray<crate::Prod<lean_obj::Nat, lean_obj::Nat>>,
    base_tracked_gen: lean_obj::Nat,
    base_change_log_pos: lean_obj::Nat,
    base_const_gen: lean_obj::Nat,
    local_inst_classes: lean_obj::LArray<crate::init::prelude::Name>,
    inst_class_changes:
        lean_obj::LArray<crate::Prod<crate::init::prelude::Name, crate::List<InstanceChange>>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Cache;
    pub struct Context;
    pub struct Cold;
    pub struct SavedState;
    pub struct State;
    pub struct DeclNameGenerator;
    pub struct InstanceChange;
    pub struct MonadDeclNameGenerator<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct RecordedDeps;
}
