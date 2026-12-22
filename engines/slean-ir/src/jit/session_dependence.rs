//! spec 015 FR4, spec 044 OQ1: whether a constant's value may differ between the sessions of one
//! process ([`SessionDependence`]), which decides which constants a module's once-cell keeps for
//! every session. An analysis of the environment's declarations, apart from code generation.

use crate::code::FxMap;
use std::sync::Arc;

use super::c_extern_entry;
use crate::code::{FnId, intern};
use crate::name::Name;
use crate::types::*;

/// spec 015 FR4, spec 044 OQ1: whether a constant's value may differ between the sessions of one
/// process, over the environment's declarations. A package's `[init]` declaration differs (each
/// session runs it), and so does a package constant computed from such a value: from a package
/// function's result (which may read one), by applying a closure, from a closure over a package
/// function (Lean's own higher-order code applies it: `List.map` of a lambda that reads an
/// `[init]` value), or by running an effect of Lean's own (an IO or ST primitive, directly or in
/// Lean's code: a reference made or read, a promise, mutex, condition variable or task made,
/// which a constant evaluated once would share between the sessions). A constant built only from
/// literals, constructors, Lean's own pure functions, partial applications of Lean's functions
/// and constants that are not is the same in every session, so its module's once-cell may keep
/// it; Lean's own constants are the process's.
pub(super) struct SessionDependence<'e> {
    pub signature: &'e dyn Fn(&Name) -> Option<Signature>,
    pub body: &'e dyn Fn(&Name) -> Option<Arc<Decl>>,
    /// Whether a declaration is a package's (its C symbol has the packages' prefix).
    pub package: &'e dyn Fn(&Signature) -> bool,
    /// Whether a constant is a package's `[init]` declaration.
    pub regular_init: &'e dyn Fn(&Name) -> bool,
}

/// The C functions that run an effect a constant evaluated once would share between sessions: the
/// runtime's IO and ST primitives.
const EFFECT_PREFIXES: [&str; 2] = ["lean_io_", "lean_st_"];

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
        let r = match (self.signature)(f) {
            None => true,
            Some(d) if !(self.package)(&d) => false,
            Some(_) => {
                (self.regular_init)(f)
                    || match (self.body)(f).as_deref() {
                        Some(Decl::Fdecl { body, .. }) => self.body(body, memo),
                        _ => true,
                    }
            }
        };
        memo.insert(id, r);
        r
    }

    /// Whether a constant's body reads a value that may be a session's.
    fn body(&self, b: &FnBody, memo: &mut FxMap<FnId, bool>) -> bool {
        for i in &b.instrs {
            let dependent = match i {
                Instr::Vdecl(_, _, Expr::Fap(g, ys)) => match (self.signature)(g) {
                    None => true,
                    Some(_) if ys.is_empty() => self.constant(g, memo),
                    Some(d) if (self.package)(&d) => true,
                    Some(_) => self.effectful(g, memo, &mut Vec::new()),
                },
                Instr::Vdecl(_, _, Expr::Pap(g, _)) => match (self.signature)(g) {
                    None => true,
                    Some(d) => (self.package)(&d),
                },
                Instr::Vdecl(_, _, Expr::Ap(..)) => true,
                Instr::Jdecl(_, _, jb) => self.body(jb, memo),
                _ => false,
            };
            if dependent {
                return true;
            }
        }
        match &b.term {
            Terminal::Case { alts, .. } => alts.iter().any(|a| self.body(a.body(), memo)),
            _ => false,
        }
    }

    /// Whether calling Lean's own function `g` runs an effect ([`EFFECT_PREFIXES`]): an extern
    /// that is one, or a function whose code calls one, directly or through Lean's functions it
    /// calls (`on` holds those being decided: a cycle adds nothing).
    fn effectful(&self, g: &Name, memo: &mut FxMap<FnId, bool>, on: &mut Vec<FnId>) -> bool {
        let key = intern(g) | EFFECTFUL_BIT;
        if let Some(&r) = memo.get(&key) {
            return r;
        }
        let id = intern(g);
        if on.contains(&id) {
            return false;
        }
        let r = match (self.body)(g).as_deref() {
            None => true,
            Some(Decl::Extern { ext, .. }) => match c_extern_entry(ext) {
                Some(ExternEntry::Standard(_, sym) | ExternEntry::Inline(_, sym)) => {
                    EFFECT_PREFIXES.iter().any(|p| sym.starts_with(p))
                }
                _ => false,
            },
            Some(Decl::Fdecl { body, .. }) => {
                on.push(id);
                let r = self.body_effectful(body, memo, on);
                on.pop();
                r
            }
        };
        memo.insert(key, r);
        r
    }

    fn body_effectful(&self, b: &FnBody, memo: &mut FxMap<FnId, bool>, on: &mut Vec<FnId>) -> bool {
        for i in &b.instrs {
            let effectful = match i {
                Instr::Vdecl(_, _, Expr::Fap(g, _)) => match (self.signature)(g) {
                    Some(d) if (self.package)(&d) => false,
                    _ => self.effectful(g, memo, on),
                },
                Instr::Jdecl(_, _, jb) => self.body_effectful(jb, memo, on),
                _ => false,
            };
            if effectful {
                return true;
            }
        }
        match &b.term {
            Terminal::Case { alts, .. } => {
                alts.iter().any(|a| self.body_effectful(a.body(), memo, on))
            }
            _ => false,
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

    fn fap(g: &str, args: usize) -> Instr {
        Instr::Vdecl(
            0,
            IrType::Object,
            Expr::Fap(Name::from_dotted(g), vec![Arg::Erased; args]),
        )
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
            extern_decl("Nat.add", "lean_nat_add"),
            extern_decl("ST.Prim.mkRef", "lean_st_mk_ref"),
            fdecl("Std.Mutex.new", vec![fap("IO.BaseMutex.new", 1)]),
            extern_decl("IO.BaseMutex.new", "lean_io_basemutex_new"),
            fdecl("List.map", vec![fap("List.map", 4)]),
            fdecl("Lean.loop", vec![fap("Lean.loop", 1), fap("Nat.add", 2)]),
        ]
        .into_iter()
        .collect();
        let body = |g: &Name| decls.get(g).cloned();
        let signature = |g: &Name| body(g).map(Signature::new);
        let package = |d: &Signature| d.name().to_string().starts_with("Pkg.");
        let regular_init = |g: &Name| g.to_string() == "Pkg.initVal";
        let analysis = SessionDependence {
            signature: &signature,
            body: &body,
            package: &package,
            regular_init: &regular_init,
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
    }
}
