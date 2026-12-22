//! spec 015 FR4, spec 044 OQ1: whether a constant's value may differ between the sessions of one
//! process ([`SessionDependence`]), which decides which constants a module's once-cell keeps for
//! every session. An analysis of the environment's declarations, apart from code generation.

use crate::code::{FxMap, FxSet};
use std::sync::Arc;

use super::c_extern_entry;
use crate::code::{FnId, intern};
use crate::name::Name;
use crate::types::*;

/// spec 015 FR4, spec 044 OQ1: whether a constant's value may differ between the sessions of one
/// process, over the environment's declarations. It may unless shown not to: only a constant built
/// from literals, constructors, Lean's own functions that reach no effect (called, or partially
/// applied: Lean's higher-order code may apply them) and constants shown not to is the same in
/// every session, so that its module's once-cell may keep it. So a package's `[init]` or
/// `[builtin_init]` declaration may differ (each session runs it), and a package constant computed
/// from such a value, from a package function's result or a closure over one (which may read such
/// a value), by applying a closure, or by an effect of Lean's own (an IO or ST primitive, directly
/// or in Lean's code: a reference made or read, a promise, mutex, condition variable or task made,
/// which a constant evaluated once would share between the sessions). Lean's own constants are the
/// process's.
pub(super) struct SessionDependence<'e> {
    pub decl: &'e dyn Fn(&Name) -> Option<Arc<Decl>>,
    /// Whether a declaration is a package's (whatever symbol `@[export]` gives it).
    pub package: &'e dyn Fn(&Decl) -> bool,
    /// Whether a constant is a package's `[init]` or `[builtin_init]` declaration.
    pub initialized: &'e dyn Fn(&Name) -> bool,
}

/// The C functions that run an effect a constant evaluated once would share between sessions,
/// besides those that take the world (`IrType::Void`: every `IO` and `ST` primitive's last
/// parameter): the runtime's IO and ST primitives, and the tasks a pure function makes.
const EFFECT_PREFIXES: [&str; 5] = [
    "lean_io_",
    "lean_st_",
    "lean_task_spawn",
    "lean_task_map",
    "lean_task_bind",
];

impl SessionDependence<'_> {
    /// Whether constant `f`'s value may differ between sessions; `memo` keeps the answers (keyed
    /// by the constant, and by Lean's own functions with a marker bit for [`Self::effectful`]).
    pub fn constant(&self, f: &Name, memo: &mut FxMap<FnId, bool>) -> bool {
        let id = intern(f);
        if let Some(&r) = memo.get(&id) {
            return r;
        }
        // (a constant cannot depend on itself; the provisional answer is the safe one)
        memo.insert(id, true);
        let r = match (self.decl)(f) {
            None => true,
            Some(d) if !(self.package)(&d) => false,
            Some(d) => {
                (self.initialized)(f)
                    || match &*d {
                        Decl::Fdecl { body, .. } => self.body(body, memo),
                        Decl::Extern { .. } => true,
                    }
            }
        };
        memo.insert(id, r);
        r
    }

    /// Whether a constant's body reads a value that may be a session's. (Every kind of expression,
    /// instruction and terminal is named, so that a new one is decided here.)
    fn body(&self, b: &FnBody, memo: &mut FxMap<FnId, bool>) -> bool {
        for i in &b.instrs {
            let dependent = match i {
                Instr::Vdecl(_, _, e) => match e {
                    Expr::Fap(g, ys) => match (self.decl)(g) {
                        None => true,
                        Some(_) if ys.is_empty() => self.constant(g, memo),
                        Some(d) => (self.package)(&d) || self.effectful(g, memo),
                    },
                    Expr::Pap(g, _) => match (self.decl)(g) {
                        None => true,
                        Some(d) => (self.package)(&d) || self.effectful(g, memo),
                    },
                    Expr::Ap(..) => true,
                    Expr::Lit(..)
                    | Expr::Ctor(..)
                    | Expr::Reset(..)
                    | Expr::Reuse(..)
                    | Expr::Proj(..)
                    | Expr::UProj(..)
                    | Expr::SProj(..)
                    | Expr::Box(..)
                    | Expr::Unbox(_)
                    | Expr::IsShared(_) => false,
                },
                Instr::Jdecl(_, _, jb) => self.body(jb, memo),
                Instr::Set(..)
                | Instr::SetTag(..)
                | Instr::USet(..)
                | Instr::SSet(..)
                | Instr::Inc { .. }
                | Instr::Dec { .. }
                | Instr::Del(_) => false,
            };
            if dependent {
                return true;
            }
        }
        match &b.term {
            Terminal::Case { alts, .. } => alts.iter().any(|a| self.body(a.body(), memo)),
            Terminal::Ret(_) | Terminal::Jmp(..) | Terminal::Unreachable => false,
        }
    }

    /// Whether Lean's own function `g` reaches an effect ([`Self::effect`]): one of its code's, or
    /// of the functions and constants that code names, called or partially applied, and theirs. A
    /// search over the declarations reached; when it finds none, it found none for any of them.
    /// (Answered declaration by declaration, a function in a cycle was said to reach no effect
    /// when it reached one through the function whose answer was being found.)
    fn effectful(&self, g: &Name, memo: &mut FxMap<FnId, bool>) -> bool {
        let root = intern(g) | EFFECTFUL_BIT;
        if let Some(&r) = memo.get(&root) {
            return r;
        }
        let mut seen = FxSet::default();
        let mut todo = vec![g.clone()];
        while let Some(h) = todo.pop() {
            let key = intern(&h) | EFFECTFUL_BIT;
            if !seen.insert(key) {
                continue;
            }
            let effect = match memo.get(&key) {
                Some(&known) => known,
                None => match (self.decl)(&h).as_deref() {
                    None => true,
                    Some(Decl::Fdecl { body, .. }) => {
                        named(body, &mut todo);
                        false
                    }
                    Some(d @ Decl::Extern { .. }) => Self::effect(d),
                },
            };
            if effect {
                memo.insert(root, true);
                return true;
            }
        }
        memo.extend(seen.into_iter().map(|k| (k, false)));
        false
    }

    /// Whether the extern `d` runs an effect: it takes the world, its C function is one of
    /// [`EFFECT_PREFIXES`], or none is named.
    fn effect(d: &Decl) -> bool {
        let named = |ext: &[ExternEntry]| match c_extern_entry(ext) {
            Some(ExternEntry::Standard(_, sym) | ExternEntry::Inline(_, sym)) => {
                EFFECT_PREFIXES.iter().any(|p| sym.starts_with(p))
            }
            Some(ExternEntry::Adhoc(_) | ExternEntry::Opaque) | None => true,
        };
        d.params().iter().any(|p| p.ty == IrType::Void)
            || matches!(d, Decl::Extern { ext, .. } if named(ext))
    }
}

/// The functions and constants `b` names, onto `out`.
fn named(b: &FnBody, out: &mut Vec<Name>) {
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Fap(g, _) | Expr::Pap(g, _)) => out.push(g.clone()),
            Instr::Jdecl(_, _, jb) => named(jb, out),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            named(a.body(), out);
        }
    }
}

/// The bit that keys [`SessionDependence::effectful`]'s answers apart from the constants' in
/// their shared memo.
const EFFECTFUL_BIT: u32 = 1 << 31;

#[cfg(test)]
mod tests {
    use super::*;

    fn fdecl(name: &str, instrs: Vec<Instr>) -> (Name, Arc<Decl>) {
        let n = Name::from_dotted(name);
        let d = Decl::Fdecl {
            name: n.clone(),
            params: Vec::new(),
            ty: IrType::Object,
            body: FnBody {
                instrs,
                term: Terminal::Ret(Arg::Var(0)),
            },
            info: DeclInfo::default(),
        };
        (n, Arc::new(d))
    }

    fn extern_decl(name: &str, sym: &str) -> (Name, Arc<Decl>) {
        let n = Name::from_dotted(name);
        let d = Decl::Extern {
            name: n.clone(),
            params: Vec::new(),
            ty: IrType::Object,
            ext: vec![ExternEntry::Standard(Name::from_dotted("c"), sym.into())],
        };
        (n, Arc::new(d))
    }

    /// An extern that takes the world (`BaseIO α`: its last parameter is erased).
    fn action(name: &str, sym: &str) -> (Name, Arc<Decl>) {
        let (n, d) = extern_decl(name, sym);
        let Decl::Extern { name, ty, ext, .. } = &*d else {
            unreachable!()
        };
        let world = Param {
            x: 1,
            borrow: false,
            ty: IrType::Void,
        };
        let d = Decl::Extern {
            name: name.clone(),
            params: vec![world],
            ty: ty.clone(),
            ext: ext.clone(),
        };
        (n, Arc::new(d))
    }

    fn fap(g: &str, args: usize) -> Instr {
        Instr::Vdecl(
            0,
            IrType::Object,
            Expr::Fap(Name::from_dotted(g), vec![Arg::Erased; args]),
        )
    }

    fn adhoc(name: &str) -> (Name, Arc<Decl>) {
        let n = Name::from_dotted(name);
        let d = Decl::Extern {
            name: n.clone(),
            params: Vec::new(),
            ty: IrType::Object,
            ext: vec![ExternEntry::Adhoc(Name::from_dotted("c"))],
        };
        (n, Arc::new(d))
    }

    fn pap(g: &str) -> Instr {
        Instr::Vdecl(
            1,
            IrType::Object,
            Expr::Pap(Name::from_dotted(g), Vec::new()),
        )
    }

    /// spec 015 FR4, spec 044 OQ1: a package constant's once-cell keeps it only when it is the same
    /// in every session. A constant made from an `[init]` value, a package function's result, an
    /// effect of Lean's own (a reference made by `ST.Prim.mkRef`, a mutex made in Lean's code) or
    /// a closure over a package function that Lean's code applies differs; one made from Lean's
    /// pure functions and closures over them does not. Positive control: before this, the
    /// effect and the closure over a package function were each read as the same in every
    /// session, so the first session's reference, mutex or closure result was every session's.
    #[test]
    fn a_constant_is_the_same_in_every_session_only_without_session_values_or_effects() {
        let decls: FxMap<Name, Arc<Decl>> = [
            fdecl("Pkg.initVal", vec![]),
            fdecl("Pkg.lit", vec![fap("Nat.add", 2)]),
            fdecl("Pkg.fromInit", vec![fap("Pkg.initVal", 0)]),
            fdecl("Pkg.fromPkgFn", vec![fap("Pkg.f", 1)]),
            fdecl("Pkg.f", vec![]),
            fdecl("Pkg.ref", vec![fap("ST.Prim.mkRef", 2)]),
            fdecl("Pkg.mutex", vec![fap("Std.Mutex.new", 2)]),
            fdecl("Pkg.mapped", vec![pap("Pkg.lam"), fap("List.map", 4)]),
            fdecl("Pkg.lam", vec![fap("Pkg.initVal", 0)]),
            fdecl("Pkg.leanClosure", vec![pap("Nat.add")]),
            fdecl("Pkg.recursiveLean", vec![fap("Lean.loop", 1)]),
            fdecl("Pkg.leanAction", vec![pap("Lean.now")]),
            fdecl("Pkg.throughCycle", vec![fap("Lean.even", 1)]),
            fdecl("Pkg.sameCycle", vec![fap("Lean.odd", 1)]),
            fdecl("Pkg.closureInLean", vec![fap("Lean.actions", 1)]),
            fdecl("Pkg.waited", vec![fap("Task.get", 1)]),
            fdecl("Pkg.unnamedC", vec![fap("Lean.adhoc", 1)]),
            extern_decl("Nat.add", "lean_nat_add"),
            extern_decl("ST.Prim.mkRef", "lean_st_mk_ref"),
            fdecl("Std.Mutex.new", vec![fap("IO.BaseMutex.new", 1)]),
            extern_decl("IO.BaseMutex.new", "lean_io_basemutex_new"),
            fdecl("List.map", vec![fap("List.map", 4)]),
            fdecl("Lean.loop", vec![fap("Lean.loop", 1), fap("Nat.add", 2)]),
            action("Lean.now", "lean_get_prefix"),
            // `odd` is asked about while `even` is being decided, before `even`'s own effect.
            fdecl(
                "Lean.even",
                vec![fap("Lean.odd", 1), fap("ST.Prim.mkRef", 2)],
            ),
            fdecl("Lean.odd", vec![fap("Lean.even", 1)]),
            fdecl("Lean.actions", vec![pap("ST.Prim.mkRef")]),
            extern_decl("Task.get", "lean_task_get_own"),
            adhoc("Lean.adhoc"),
        ]
        .into_iter()
        .collect();
        let decl = |g: &Name| decls.get(g).cloned();
        let package = |d: &Decl| d.name().to_string().starts_with("Pkg.");
        let initialized = |g: &Name| g.to_string() == "Pkg.initVal";
        let analysis = SessionDependence {
            decl: &decl,
            package: &package,
            initialized: &initialized,
        };
        let mut memo = FxMap::default();
        let mut dependent = |c: &str| analysis.constant(&Name::from_dotted(c), &mut memo);
        assert!(
            dependent("Pkg.initVal"),
            "an [init] value is each session's"
        );
        assert!(!dependent("Pkg.lit"), "Lean's pure arithmetic");
        assert!(dependent("Pkg.fromInit"));
        assert!(
            dependent("Pkg.fromPkgFn"),
            "a package function's result may read one"
        );
        assert!(dependent("Pkg.ref"), "a reference made at initialization");
        assert!(dependent("Pkg.mutex"), "an effect in Lean's own code");
        assert!(
            dependent("Pkg.mapped"),
            "a closure over a package function, which Lean's List.map applies"
        );
        assert!(
            !dependent("Pkg.leanClosure"),
            "a closure over Lean's own function"
        );
        assert!(
            !dependent("Pkg.recursiveLean"),
            "Lean's recursive pure code ends"
        );
        assert!(
            !dependent("Lean.loop"),
            "Lean's own constants are the process's"
        );
        // Before Dec 21 `leanAction`, `sameCycle`, `closureInLean` and `unnamedC` were each read as
        // the same in every session.
        assert!(
            dependent("Pkg.leanAction"),
            "an action by its type, whatever its C function is called"
        );
        assert!(dependent("Pkg.throughCycle"));
        assert!(
            dependent("Pkg.sameCycle"),
            "the other function of a cycle reaches the effect too"
        );
        assert!(
            dependent("Pkg.closureInLean"),
            "Lean's code makes a closure over an effect, which it may run"
        );
        assert!(dependent("Pkg.unnamedC"), "a C function no entry names");
        assert!(!dependent("Pkg.waited"), "a task's value is its own");
    }
}
