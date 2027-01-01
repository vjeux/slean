//! The functions by which slean's own code changes a table's state, or a kernel's environment, each with a name. A step says which one it was and what that
//! held (spec 043 FR41), where a closure alone has the address of its code, which is another one in each process.

use crate::env::environment as env;
use crate::env::{env_extension, scoped_env_extension as scoped};
use lean_obj::closure::Closure;
use lean_obj::graph::{Node, node, unboxed_entry_offset};
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::meta::tactic::cbv::cbv_simproc::{
    CbvSimprocDeclExtState, CbvSimprocDeclExtStateApi as _,
};
use lean_types::lean::meta::tactic::simp::simproc::{
    SimprocDeclExtState, SimprocDeclExtStateApi as _,
};

macro_rules! functions {
    ($($(#[$doc:meta])* $name:ident => $run:expr;)*) => {
        /// Which one.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(usize)]
        pub enum By {
            $($(#[$doc])* $name,)*
        }

        impl By {
            const ALL: &'static [By] = &[$(By::$name,)*];

            /// What it makes of `s`, with what it holds.
            fn run(self, held: &mut [Obj], s: Obj) -> Obj {
                match self {
                    $(By::$name => {
                        let run: fn(&mut [Obj], Obj) -> Obj = $run;
                        run(held, s)
                    })*
                }
            }
        }
    };
}

functions! {
    /// `PersistentEnvExtension.addEntry`: the extension's function, the entry.
    AddEntry => |h, s| env::pea_lam_0(h[0].take(), h[1].take(), s);
    /// `PersistentEnvExtension.modifyState`: the function for the state inside.
    ModifyState => |h, s| env::pems_lam_0(h[0].take(), s);
    /// `PersistentEnvExtension.setState`: the state.
    SetState => |h, s| env::pess_lam_0(h[0].take(), s);
    /// `EnvExtension.setState`: the state.
    SetAll => |h, _| h[0].take();
    /// `SimplePersistentEnvExtension.setState`: the state.
    SimpleSetState => |h, s| env_extension::spes_lam_0(h[0].take(), s);
    /// `SimplePersistentEnvExtension.modifyState`: the function for the state inside.
    SimpleModifyState => |h, s| env_extension::spems_lam_0(h[0].take(), s);
    /// The function that Lean code gives, once the state's imported entries are built.
    OnBuiltEntries => |h, s| env::on_built(h[0].take(), s);
    /// `setDefHeightOverride`: the declaration, the height.
    DefHeight => |h, s| {
        let height = h[1].unbox().and_then(|n| u32::try_from(n).ok());
        env::sdho_lam_0(h[0].take(), height.expect("a height"), s)
    };
    /// `Kernel.resetDiag`.
    ResetDiag => |_, k| env::kernel_reset_diag_of(k);
    /// `Kernel.enableDiag`: whether.
    EnableDiag => |h, k| env::kernel_enable_diag_lam_0(u8::from(h[0].unbox() == Some(1)), k);
    /// `Kernel.setDiagnostics`: these.
    SetDiagnostics => |h, k| env::kernel_set_diagnostics_lam_0(h[0].take(), k);
    /// `ScopedEnvExtension.pushScope`.
    PushScope => |_, s| of_the_stack(s, scoped::pushed);
    /// `ScopedEnvExtension.popScope`.
    PopScope => |_, s| of_the_stack(s, scoped::popped);
    /// `ScopedEnvExtension.setDelimitsLocal`: how deep.
    DelimitsLocal => |h, s| of_the_stack(s, |s| scoped::delimited(Nat::cast_ref(&h[0]), s));
    /// `ScopedEnvExtension.activateScoped`: the extension's description, the namespace.
    ActivateScoped => |h, s| {
        let (descr, ns) = (Value::cast_ref(&h[0]), Value::cast_ref(&h[1]));
        of_the_stack(s, |s| scoped::activated(descr, ns, s))
    };
    /// `ScopedEnvExtension.addLocalEntry`: the extension's description, the entry.
    LocalEntry => |h, s| of_the_stack(s, |s| scoped::with_local_entry(Value::cast_ref(&h[0]), &h[1], s));
    /// `ScopedEnvExtension.modifyState`: whether the extension notes what changes in a scope, the function for the top state.
    ModifyTop => |h, s| of_the_stack(s, |s| scoped::with_top_changed(h[0].unbox() == Some(1), &h[1], s));
    /// `CacheExtension.insert`, of LCNF's caches by a declaration's name: the name, what's known of it.
    CacheByName => |h, s| {
        use slean_init::lean_globals::init::prelude::{INST_B_EQ, INST_HASHABLE_NAME};
        cached([INST_B_EQ.get().as_obj(), INST_HASHABLE_NAME.get().as_obj()], h, s)
    };
    /// The same of its cache of auxiliary declarations: the key, the name.
    CacheAuxDecl => |h, s| {
        use crate::lean_globals::lean::compiler::lcnf::aux_decl_cache as of;
        cached([of::INST_B_EQ_AUX_DECL_CACHE_KEY.get().as_obj(), of::INST_HASHABLE_AUX_DECL_CACHE_KEY.get().as_obj()], h, s)
    };
    /// `addSimpleGroundDecl`: the declaration, the expression.
    GroundDecl => |h, s| {
        crate::compiler::lcnf::impure::simple_ground_expr::add_simple_ground_decl_lam_0(h[0].take(), h[1].take(), s)
    };
    /// `getOtherDeclMonoType`: the declaration, its type, the extension's function.
    MonoType => |h, s| crate::compiler::lcnf::mono_types::with_type(h, s);
    /// `Decl.saveImpure`: the declaration.
    ImpureDecl => |h, s| crate::compiler::lcnf::phase_ext::with_impure_decl(h[0].take(), s);
    /// `cacheClosedTermName`: the term, its name.
    ClosedTerm => |h, s| {
        crate::compiler_ir::compiler::closed_term_cache::cache_closed_term_name_lam_0(h[0].take(), h[1].take(), s)
    };
    /// One more in an ordered set of declarations (`mkOrderedDeclSetExt`): its name.
    DeclInSet => |h, s| crate::compiler_ir::compiler::lcnf::public_decls_ext::with_decl(h[0].take(), s);
    /// `mkAuxLemma`: the key, the lemma, its universe parameters.
    AuxLemma => |h, s| crate::tactic_meta::meta::tactic::aux_lemma::with_lemma(h, s);
    /// `setStructureResolutionOrder`: the structure, the order.
    ResolutionOrder => |h, s| crate::env::structure::with_order(h[0].take(), h[1].take(), s);
    /// `registerStructure`, `setStructureParents`: the extension's function, the entry.
    StructureEntry => |h, s| crate::env::structure::with_structure(h[0].take(), h[1].take(), s);
    /// `registerEqnThms`: the declaration, its equations.
    EqnThms => |h, s| crate::meta::eqns::with_eqn_thms(h, s);
    /// `mkSparseCasesOn`: the key, the declaration.
    SparseCasesOn => |h, s| {
        crate::meta_match::constructions::sparse_cases_on::cache_lam_0(h[0].take(), h[1].take(), s)
    };
    /// `mkMatcherAuxDefinition`: the key, the matcher.
    Matcher => |h, s| crate::meta_match::match_::match_::with_matcher(h, s);
    /// `registerMatchEqns`: the equations, the matcher.
    MatchEqns => |h, s| crate::meta_match::match_::match_eqs_ext::register_lam_0(h[0].take(), h[1].take(), s);
    /// `attribute [-instance]`: the declaration.
    InstanceErased => |h, s| crate::meta::instances::without(h[0].take(), s);
    /// `attribute [-simp]`, and of another set of that kind: the lemma, if the set has it.
    SimpErased => |h, s| crate::simp::simp_theorems::without(&h[0], s);
    /// `attribute [-simproc]`: the declaration.
    SimprocErased => |h, s| crate::simp::simproc::without(&h[0], s);
    /// `attribute [-ext]`: the declaration.
    ExtErased => |h, s| crate::tactic_meta::meta::tactic::ext::without(h[0].take(), s);
    /// `registerSimproc`: the declaration, its keys.
    SimprocDecl => |h, s| {
        let s = SimprocDeclExtState::from_obj(s);
        let all = with_keys(s.new_entries().as_obj().clone(), h);
        s.with_new_entries(all).into_obj()
    };
    /// `registerCbvSimproc`: the declaration, its keys.
    CbvSimprocDecl => |h, s| {
        let s = CbvSimprocDeclExtState::from_obj(s);
        let all = with_keys(s.new_entries().as_obj().clone(), h);
        s.with_new_entries(all).into_obj()
    };
    /// `Environment.setDeprecatedModule`: the entry.
    DeprecatedModule => |h, s| crate::env::deprecated_module::sdm_lam_0(h[0].take(), s);
}

/// The state `s` of one of LCNF's caches, whose keys are compared and hashed by `by`, with what `held` has: a key, and what's known of it.
fn cached(by: [&Obj; 2], held: &mut [Obj], s: Obj) -> Obj {
    use crate::compiler::lcnf::compiler_m_ports::m_entries::cache_extension_insert_lam_0;
    let [eq, hash] = by.map(Obj::clone);
    cache_extension_insert_lam_0(held[0].take(), eq, hash, held[1].take(), s)
}

/// The map `all` from simprocs' declarations to their keys, with the one that `held` has and its keys.
fn with_keys(all: Obj, held: &mut [Obj]) -> Obj {
    use slean_rt::containers::PersistentHashMapExt as _;
    type Keys = lean_obj::LArray<lean_types::lean::meta::discr_tree::types::Key>;
    let all = PersistentHashMap::<Name, Keys>::from_obj(all);
    let [name, keys] = [held[0].take(), held[1].take()];
    all.insert(Name::from_obj(name), Keys::from_obj(keys))
        .into_obj()
}

/// `f` of a scoped extension's stack of states.
fn of_the_stack(s: Obj, f: impl FnOnce(scoped::Stack) -> scoped::Stack) -> Obj {
    f(scoped::Stack::from_obj(s)).into_obj()
}

impl By {
    /// The function, holding `held`.
    pub fn holding<const N: usize>(self, held: [Obj; N]) -> Obj {
        self.with(held.into())
    }

    pub fn with(self, held: Vec<Obj>) -> Obj {
        let all: Vec<Obj> = [Obj::boxed(self as usize)]
            .into_iter()
            .chain(held)
            .collect();
        Closure::from_fn_with(all, 1, |held, mut args| {
            let (first, held) = held.split_first_mut().expect("which one");
            let by = By::numbered(first).expect("one of these");
            by.run(held, args.pop().expect("a state"))
        })
        .into_obj()
    }

    pub fn numbered(n: &Obj) -> Option<By> {
        By::ALL.get(n.unbox()?).copied()
    }

    /// Which one the function `f` is, and what it holds, if it's one of these.
    pub fn of(f: &Obj) -> Option<(By, &[Obj])> {
        static CODE: crate::sync::OnceLock<Option<usize>> = crate::sync::OnceLock::new();
        let code = |f: &Obj| match node(f) {
            Node::Closure { fun, fixed, .. } => unboxed_entry_offset(fun, fixed),
            _ => None,
        };
        let its = code(f)?;
        if *CODE.get_or_init(|| code(&By::ResetDiag.holding([]))) != Some(its) {
            return None;
        }
        // (its code's address and how many it holds come first)
        let Node::Closure { fixed, .. } = node(f) else {
            return None;
        };
        let (first, held) = fixed.get(2..)?.split_first()?;
        Some((By::numbered(first)?, held))
    }
}
