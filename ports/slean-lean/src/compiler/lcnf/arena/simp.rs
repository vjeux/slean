//! The LCNF simplifier on the arena: `Lean.Compiler.LCNF.Simp` (src/Lean/Compiler/LCNF/Simp.lean
//! and Simp/*.lean) on [`Arena`] code: spec 023 FR86. This file holds the state (`Simp.Context`,
//! `Simp.State`, `DiscrM.Context`; Simp/SimpM.lean, Simp/DiscrM.lean) and the primitives
//! (substitution, the auxiliary declarations, CompilerM.lean's `normArg`/`normExpr`); simp_ops.rs
//! the middle layer, simp_main.rs and simp_body.rs the simplification itself.

use super::{AltN, Arena, ArgN, C, CasesN, CodeN, Kind, Span, Sync, V, Val, Var};
use crate::compiler::lcnf::basic::FKey;
use crate::compiler::lcnf::compiler_m::{mk_fresh_fvar_id, next_idx};
use lean_obj::{LString, Nat, Obj};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_rt::containers::key::Key;

pub(super) type Res<T> = Result<T, Exception>;

/// `Simp.Config`'s flags.
#[derive(Clone, Copy)]
pub(crate) struct Config {
    pub eta_poly: bool,
    pub inline_partial: bool,
    pub implemented_by: bool,
    pub inline_defs: bool,
}

/// A `Name` as a Rust map key (Lean's hash and equality).
#[derive(Clone)]
pub(crate) struct NameKey(pub Name);
impl PartialEq for NameKey {
    fn eq(&self, o: &Self) -> bool {
        self.0.key_eq(&o.0)
    }
}
impl Eq for NameKey {}
impl std::hash::Hash for NameKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(self.0.key_hash());
    }
}

/// An `Expr` as a Rust map key.
#[derive(Clone)]
pub(crate) struct ExprKey(pub Expr);
impl PartialEq for ExprKey {
    fn eq(&self, o: &Self) -> bool {
        self.0.key_eq(&o.0)
    }
}
impl Eq for ExprKey {}
impl std::hash::Hash for ExprKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(self.0.key_hash());
    }
}

/// A constructor application keyed as the `Expr` `LetValue.toExpr` makes of it is in
/// `DiscrM.Context.ctorDiscrMap` (a `PersistentExprMap`: `Expr`'s structural equality), without
/// making it: the constructor, its universe levels and its arguments as `Arg.toExpr` gives them (a
/// variable or a type that is one is that variable's id, an erased argument the erased expression).
#[derive(Clone)]
pub(crate) struct CtorKey {
    name: Name,
    us: lean_types::List<lean_types::lean::level::Level>,
    args: Vec<KeyArg>,
    hash: u64,
}

#[derive(Clone)]
enum KeyArg {
    Var(FKey),
    Expr(ExprKey),
}

impl KeyArg {
    fn of_expr(e: &Expr) -> KeyArg {
        match e.view() {
            lean_types::lean::expr::ExprView::Fvar { fvar_id } => {
                KeyArg::Var(FKey(fvar_id.clone()))
            }
            _ => KeyArg::Expr(ExprKey(e.clone())),
        }
    }

    fn hash(&self) -> u64 {
        match self {
            KeyArg::Var(f) => f.0.name().key_hash(),
            KeyArg::Expr(e) => e.0.key_hash(),
        }
    }
}

impl CtorKey {
    /// The key of `name.{us} args`.
    fn new(
        name: &Name,
        us: &lean_types::List<lean_types::lean::level::Level>,
        args: Vec<KeyArg>,
    ) -> CtorKey {
        let mut h = name.key_hash();
        for u in us.iter() {
            h = h.rotate_left(5) ^ u.key_hash();
        }
        for a in &args {
            h = h.rotate_left(5) ^ a.hash();
        }
        CtorKey {
            name: name.clone(),
            us: us.clone(),
            args,
            hash: h,
        }
    }

    /// The key of an arena application's arguments.
    pub fn of_args(
        a: &Arena,
        name: &Name,
        us: &lean_types::List<lean_types::lean::level::Level>,
        args: &[ArgN],
    ) -> CtorKey {
        let args = args
            .iter()
            .map(|x| match x {
                ArgN::Var(v) => KeyArg::Var(FKey(a.var(*v).fvar.clone())),
                ArgN::Type(e) => KeyArg::of_expr(e),
                ArgN::Erased => KeyArg::Expr(ExprKey(crate::compiler::lcnf::types::erased_expr())),
            })
            .collect();
        CtorKey::new(name, us, args)
    }

    /// The key of an `Expr` key of Lean's map (a constant applied to arguments), if it is one.
    pub fn of_expr(e: &Expr) -> Option<CtorKey> {
        let f = crate::data::vocab::expr::get_app_fn(e);
        let lean_types::lean::expr::ExprView::Const { decl_name, us } = f.view() else {
            return None;
        };
        let args = crate::data::vocab::expr::get_app_args(e.clone())
            .iter()
            .map(KeyArg::of_expr)
            .collect();
        Some(CtorKey::new(decl_name, us, args))
    }

    pub fn head(&self) -> &Name {
        &self.name
    }
}

impl PartialEq for CtorKey {
    fn eq(&self, o: &Self) -> bool {
        self.hash == o.hash
            && self.name.key_eq(&o.name)
            && self.us.len() == o.us.len()
            && self.us.iter().zip(o.us.iter()).all(|(x, y)| x.key_eq(y))
            && self.args.len() == o.args.len()
            && self
                .args
                .iter()
                .zip(o.args.iter())
                .all(|(x, y)| match (x, y) {
                    (KeyArg::Var(f), KeyArg::Var(g)) => f == g,
                    (KeyArg::Expr(e), KeyArg::Expr(d)) => e == d,
                    _ => false,
                })
    }
}
impl Eq for CtorKey {}
impl std::hash::Hash for CtorKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(self.hash);
    }
}

/// `Simp.CtorInfo`.
#[derive(Clone)]
pub(crate) enum CtorInfo {
    Ctor {
        val: lean_types::lean::declaration::ConstructorVal,
        args: Vec<ArgN>,
    },
    NatVal(Nat),
}

/// A declaration of code spine (`CodeDecl .pure`).
#[derive(Clone, Copy)]
pub(crate) enum Decl {
    Let(V),
    Fun(V),
}

impl Decl {
    pub fn var(self) -> V {
        match self {
            Decl::Let(v) | Decl::Fun(v) => v,
        }
    }
}

/// An inlined declaration instantiated at universe levels (`InlineCandidate.lean`'s `instantiate`):
/// its parameters, code and type, a template in the arena.
pub(crate) struct Inst {
    /// Keeps the declaration alive: [`ASimp::insts`] is keyed by its address.
    pub _decl: lean_types::lean::compiler::lcnf::basic::Decl,
    pub us: lean_types::List<lean_types::lean::level::Level>,
    pub params: Span,
    pub value: C,
    pub f_type: Expr,
}

/// `DiscrM`'s context.
#[derive(Default)]
pub(crate) struct Discr {
    pub discr_ctor_map: FxHashMap<V, CtorInfo>,
    pub ctor_discr_map: FxHashMap<CtorKey, V>,
    pub ctor_heads: FxHashMap<NameKey, u32>,
}

/// The simplifier: the arena, `Simp.Context`, `Simp.State`, `DiscrM.Context`.
pub(crate) struct ASimp {
    pub a: Arena,
    pub config: Config,
    pub inline_stack: Vec<Name>,
    pub inline_stack_occs: FxHashMap<NameKey, usize>,
    pub discr: Discr,
    /// The substitution, by variable.
    pub subst: Vec<Option<ArgN>>,
    pub used: Vec<bool>,
    /// `binderRenaming`: applied when a step ends.
    pub binder_renaming: FxHashMap<V, Name>,
    /// `FunDeclInfoMap`, by variable (0: none).
    pub fdi: Vec<u8>,
    pub simplified: bool,
    pub visited: usize,
    pub inline: usize,
    pub inline_local: usize,
    pub folders: Option<Obj>,
    pub insts: FxHashMap<usize, Vec<Inst>>,
    /// `withIncRecDepth`'s depth and limit.
    pub depth: usize,
    pub max_depth: usize,
    /// `FunDeclInfoMap`'s inserts in order, while a trace shows the map (its `toList` order is
    /// the Lean map's, built by replaying them).
    pub fdi_log: Option<Vec<(V, u8)>>,
    /// The substitution's additions in order, while Lean's `SimpM` state is written back from
    /// this one (simp/lean_api.rs: its `FVarSubst` is a Lean hash map).
    pub subst_log: Option<Vec<(V, ArgN)>>,
    /// `isInductiveWithNoCtors` of the types asked so far (the environment does not change while
    /// the simplifier runs).
    pub no_ctors: FxHashMap<ExprKey, bool>,
    /// `env.find? n` as a constructor, for the constants asked so far (the environment does not
    /// change while the simplifier runs).
    pub ctor_vals: std::cell::RefCell<
        FxHashMap<NameKey, Option<lean_types::lean::declaration::ConstructorVal>>,
    >,
    /// `getIndInfo? type ind` of the discriminants' types so far, its parameters as arena
    /// arguments (the environment does not change while the simplifier runs).
    #[allow(clippy::type_complexity)]
    pub ind_info: FxHashMap<
        (ExprKey, NameKey),
        Option<(lean_types::List<lean_types::lean::level::Level>, Vec<ArgN>)>,
    >,
    /// `binderRenaming`'s additions in order, likewise.
    pub renaming_log: Option<Vec<(V, Name)>>,
}

pub(super) const FDI_ONCE: u8 = 1;
pub(super) const FDI_MANY: u8 = 2;
pub(super) const FDI_MUST: u8 = 3;

pub(super) fn name1(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

impl ASimp {
    pub fn new(a: Arena, config: Config) -> ASimp {
        ASimp {
            a,
            config,
            inline_stack: Vec::new(),
            inline_stack_occs: FxHashMap::default(),
            discr: Discr::default(),
            subst: Vec::new(),
            used: Vec::new(),
            binder_renaming: FxHashMap::default(),
            fdi: Vec::new(),
            simplified: false,
            visited: 0,
            inline: 0,
            inline_local: 0,
            folders: None,
            insts: FxHashMap::default(),
            depth: 0,
            max_depth: 0,
            fdi_log: None,
            subst_log: None,
            no_ctors: FxHashMap::default(),
            ind_info: FxHashMap::default(),
            ctor_vals: Default::default(),
            renaming_log: None,
        }
    }

    /// A step's fresh state (`Simp.State` and context are per step; the arena and the
    /// instantiated templates are kept).
    pub fn reset_step(&mut self) {
        self.inline_stack.clear();
        self.inline_stack_occs.clear();
        self.discr = Discr::default();
        self.subst.clear();
        self.used.clear();
        self.binder_renaming.clear();
        self.fdi.clear();
        self.simplified = false;
        self.visited = 0;
        self.inline = 0;
        self.inline_local = 0;
    }

    /// `find_ctor_val n`, remembered.
    pub fn ctor_val(
        &self,
        m: &CompilerM<'_>,
        n: &Name,
    ) -> Option<lean_types::lean::declaration::ConstructorVal> {
        let key = NameKey(n.clone());
        if let Some(r) = self.ctor_vals.borrow().get(&key) {
            return r.clone();
        }
        let r = crate::compiler::lcnf::simp::find_ctor_val(m, n);
        self.ctor_vals.borrow_mut().insert(key, r.clone());
        r
    }

    pub fn mark_simplified(&mut self) {
        self.simplified = true;
    }

    /// Whether `v` is in the local context (Lean's lookups see it): neither erased nor a
    /// template's.
    pub fn live(&self, v: V) -> bool {
        let var = self.a.var(v);
        !var.erased && !var.template
    }

    // --- the substitution (`MonadFVarSubst SimpM .pure false`)

    pub fn subst_of(&self, v: V) -> Option<&ArgN> {
        self.subst.get(v as usize).and_then(|a| a.as_ref())
    }

    pub fn add_subst(&mut self, v: V, a: ArgN) {
        if let Some(log) = &mut self.subst_log {
            log.push((v, a.clone()));
        }
        let i = v as usize;
        if self.subst.len() <= i {
            self.subst.resize(i + 1, None);
        }
        self.subst[i] = Some(a);
    }

    /// `normFVarImp s v false`: `None` when erased.
    pub fn norm_fvar(&self, v: V) -> Option<V> {
        let mut v = v;
        loop {
            match self.subst_of(v) {
                Some(ArgN::Var(w)) => v = *w,
                Some(ArgN::Erased | ArgN::Type(_)) => return None,
                None => return Some(v),
            }
        }
    }

    /// `normArgImp s a false`.
    pub fn norm_arg(&self, a: &ArgN) -> ArgN {
        match a {
            ArgN::Erased => ArgN::Erased,
            ArgN::Var(v) => match self.subst_of(*v) {
                Some(ArgN::Var(w)) => self.norm_arg(&ArgN::Var(*w)),
                Some(other) => other.clone(),
                None => a.clone(),
            },
            ArgN::Type(e) => {
                let e2 = self.norm_expr(e);
                if e2.ptr_eq(e) {
                    a.clone()
                } else {
                    ArgN::Type(e2)
                }
            }
        }
    }

    /// `normArgsImp`: the same span when nothing changes.
    pub fn norm_args(&mut self, s: Span) -> Span {
        let mut out: Option<Vec<ArgN>> = None;
        for (i, a) in self.a.args_of(s).iter().enumerate() {
            let n = self.norm_arg(a);
            let same = arg_same(a, &n);
            match &mut out {
                Some(v) => v.push(n),
                None if !same => {
                    let mut v: Vec<ArgN> = self.a.args_of(s)[..i].to_vec();
                    v.push(n);
                    out = Some(v);
                }
                None => {}
            }
        }
        match out {
            Some(v) => self.a.mk_args(v),
            None => s,
        }
    }

    /// `normExprImp s e false`.
    pub fn norm_expr(&self, e: &Expr) -> Expr {
        norm_expr_with(
            e,
            &|f: &FVarId| {
                let v = self.a.lookup(f)?;
                self.subst_of(v).map(|a| self.a.lean_arg_expr(a))
            },
            false,
        )
    }

    /// `normLetValueImp`: `None` when unchanged.
    pub fn norm_val(&mut self, val: &Val) -> Option<Val> {
        match val {
            Val::Erased | Val::Lit(_) => None,
            Val::Proj(t, i, s) => match self.norm_fvar(*s) {
                Some(w) if w == *s => None,
                Some(w) => Some(Val::Proj(t.clone(), i.clone(), w)),
                None => Some(Val::Erased),
            },
            Val::Const(n, us, args) => {
                let a2 = self.norm_args(*args);
                (a2 != *args).then(|| Val::Const(n.clone(), us.clone(), a2))
            }
            Val::Var(f, args) => match self.norm_fvar(*f) {
                Some(w) => {
                    let a2 = self.norm_args(*args);
                    (w != *f || a2 != *args).then_some(Val::Var(w, a2))
                }
                None => Some(Val::Erased),
            },
        }
    }

    /// `normLetDecl` on `v` in place: whether it changed (`baseDecl != decl`).
    pub fn norm_let_decl(&mut self, v: V) -> bool {
        let ty = self.a.var(v).ty.clone();
        let ty2 = self.norm_expr(&ty);
        let Kind::Let(val) = self.a.var(v).kind.clone() else {
            unreachable!("norm_let_decl: not a let")
        };
        let val2 = self.norm_val(&val);
        let ty_changed = !ty2.ptr_eq(&ty);
        if !ty_changed && val2.is_none() {
            return false;
        }
        let changed = (ty_changed && !ty2.key_eq(&ty))
            || val2.as_ref().is_some_and(|n| !self.val_beq(&val, n));
        {
            let var = self.a.var_mut(v);
            var.ty = ty2;
            if let Some(n) = val2 {
                var.kind = Kind::Let(n);
            }
        }
        self.a.touch(v);
        changed
    }

    /// `LetValue`'s derived `BEq`.
    pub fn val_beq(&self, a: &Val, b: &Val) -> bool {
        match (a, b) {
            (Val::Erased, Val::Erased) => true,
            (Val::Lit(x), Val::Lit(y)) => {
                ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_lit_value_beq::<
                    crate::data::derive_rt::Rt,
                >(x, y)
            }
            (Val::Proj(t1, i1, s1), Val::Proj(t2, i2, s2)) => {
                t1.key_eq(t2) && i1 == i2 && self.a.var(*s1).fvar.key_eq(&self.a.var(*s2).fvar)
            }
            (Val::Const(n1, u1, a1), Val::Const(n2, u2, a2)) => {
                n1.key_eq(n2)
                    && u1.len() == u2.len()
                    && u1.iter().zip(u2.iter()).all(|(x, y)| x.key_eq(y))
                    && self.args_beq(*a1, *a2)
            }
            (Val::Var(f1, a1), Val::Var(f2, a2)) => {
                self.a.var(*f1).fvar.key_eq(&self.a.var(*f2).fvar) && self.args_beq(*a1, *a2)
            }
            _ => false,
        }
    }

    fn args_beq(&self, a: Span, b: Span) -> bool {
        a.len == b.len
            && self
                .a
                .args_of(a)
                .iter()
                .zip(self.a.args_of(b).iter())
                .all(|(x, y)| match (x, y) {
                    (ArgN::Erased, ArgN::Erased) => true,
                    (ArgN::Var(x), ArgN::Var(y)) => {
                        self.a.var(*x).fvar.key_eq(&self.a.var(*y).fvar)
                    }
                    (ArgN::Type(x), ArgN::Type(y)) => x.key_eq(y),
                    _ => false,
                })
    }

    /// `normParams` in place.
    pub fn norm_params(&mut self, ps: Span) {
        for i in ps.range() {
            let p = self.a.plist[i];
            let ty = self.a.var(p).ty.clone();
            let ty2 = self.norm_expr(&ty);
            if !ty2.ptr_eq(&ty) {
                self.a.var_mut(p).ty = ty2;
                self.a.touch(p);
            }
        }
    }

    /// `normFunDeclImp` in place (its code normalized throughout).
    pub fn norm_fun_decl(&mut self, m: &mut CompilerM<'_>, v: V) -> Res<()> {
        let ty = self.a.var(v).ty.clone();
        let ty2 = self.norm_expr(&ty);
        let Kind::Fun { params, body } = self.a.var(v).kind.clone() else {
            unreachable!("norm_fun_decl: not a local function")
        };
        self.norm_params(params);
        let body2 = self.norm_code(m, body)?;
        let var = self.a.var_mut(v);
        var.ty = ty2;
        var.kind = Kind::Fun {
            params,
            body: body2,
        };
        self.a.touch(v);
        Ok(())
    }

    /// `normCodeImp`.
    pub fn norm_code(&mut self, m: &mut CompilerM<'_>, c: C) -> Res<C> {
        let mut spine = Vec::new();
        let mut c = c;
        let tail = loop {
            match self.a.code(c).clone() {
                CodeN::Let(v, k) => {
                    self.norm_let_decl(v);
                    spine.push(c);
                    c = k;
                }
                CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    self.norm_fun_decl(m, v)?;
                    spine.push(c);
                    c = k;
                }
                CodeN::Return(x) => match self.norm_fvar(x) {
                    Some(w) if w == x => break c,
                    Some(w) => break self.a.mk_code(CodeN::Return(w)),
                    None => break self.mk_return_erased(m),
                },
                CodeN::Jmp(j, args) => match self.norm_fvar(j) {
                    Some(w) => {
                        let a2 = self.norm_args(args);
                        break if w == j && a2 == args {
                            c
                        } else {
                            self.a.mk_code(CodeN::Jmp(w, a2))
                        };
                    }
                    None => break self.mk_return_erased(m),
                },
                CodeN::Unreach(t) => {
                    let t2 = self.norm_expr(&t);
                    break if t2.ptr_eq(&t) {
                        c
                    } else {
                        self.a.mk_code(CodeN::Unreach(t2))
                    };
                }
                CodeN::Cases(i) => {
                    let cs = self.a.cases[i as usize].clone();
                    let result_type = self.norm_expr(&cs.result_type);
                    match self.norm_fvar(cs.discr) {
                        Some(discr) => {
                            let mut alts = Vec::with_capacity(cs.alts.len as usize);
                            for ai in cs.alts.range() {
                                alts.push(match self.a.alts[ai].clone() {
                                    AltN::Alt(n, ps, k) => {
                                        self.norm_params(ps);
                                        AltN::Alt(n, ps, self.norm_code(m, k)?)
                                    }
                                    AltN::Default(k) => AltN::Default(self.norm_code(m, k)?),
                                });
                            }
                            let alts = self.a.mk_alts(alts);
                            break self.a.mk_cases(CasesN {
                                type_name: cs.type_name,
                                result_type,
                                discr,
                                alts,
                            });
                        }
                        None => break self.mk_return_erased(m),
                    }
                }
            }
        };
        Ok(self.rebuild(spine, tail))
    }

    /// The spine nodes `spine` (outermost first) over `tail`.
    pub fn rebuild(&mut self, spine: Vec<C>, tail: C) -> C {
        let mut k = tail;
        for c in spine.into_iter().rev() {
            let n = match self.a.code(c).clone() {
                CodeN::Let(v, old) => (old != k).then_some(CodeN::Let(v, k)),
                CodeN::Fun(v, old) => (old != k).then_some(CodeN::Fun(v, k)),
                CodeN::Jp(v, old) => (old != k).then_some(CodeN::Jp(v, k)),
                _ => unreachable!("a spine node"),
            };
            k = match n {
                Some(n) => self.a.mk_code(n),
                None => c,
            };
        }
        k
    }

    // --- new declarations

    fn new_var(&mut self, fvar: FVarId, name: Name, ty: Expr, kind: Kind) -> V {
        self.a.add_fresh_var(Var {
            fvar,
            name,
            ty,
            kind,
            sync: Sync::Absent,
            erased: false,
            template: false,
        })
    }

    /// `mkFreshBinderName prefix`.
    pub fn fresh_binder_name(&mut self, m: &mut CompilerM<'_>, prefix: Name) -> Name {
        Name::num(prefix, next_idx(m))
    }

    /// `ensureNotAnonymous`.
    fn ensure_named(&mut self, m: &mut CompilerM<'_>, n: Name, base: &str) -> Name {
        if n == Name::anonymous() {
            self.fresh_binder_name(m, name1(base))
        } else {
            n
        }
    }

    /// `mkParam binderName type borrow`.
    pub fn mk_param(&mut self, m: &mut CompilerM<'_>, n: Name, ty: Expr, borrow: bool) -> V {
        let f = mk_fresh_fvar_id(m);
        let n = self.ensure_named(m, n, "_y");
        self.new_var(f, n, ty, Kind::Param { borrow })
    }

    /// `mkAuxParam type borrow`.
    pub fn mk_aux_param(&mut self, m: &mut CompilerM<'_>, ty: Expr, borrow: bool) -> V {
        let n = self.fresh_binder_name(m, name1("_y"));
        self.mk_param(m, n, ty, borrow)
    }

    /// `mkLetDecl binderName type value`.
    pub fn mk_let_decl(&mut self, m: &mut CompilerM<'_>, n: Name, ty: Expr, val: Val) -> V {
        let f = mk_fresh_fvar_id(m);
        let n = self.ensure_named(m, n, "_x");
        self.new_var(f, n, ty, Kind::Let(val))
    }

    /// `mkAuxLetDecl value prefix`.
    pub fn mk_aux_let_decl(&mut self, m: &mut CompilerM<'_>, val: Val, prefix: Name) -> Res<V> {
        let n = self.fresh_binder_name(m, prefix);
        let ty = self.a.infer_val_type(m, &val)?;
        Ok(self.mk_let_decl(m, n, ty, val))
    }

    /// `mkFunDecl binderName type params value`.
    pub fn mk_fun_decl(
        &mut self,
        m: &mut CompilerM<'_>,
        n: Name,
        ty: Expr,
        params: Span,
        body: C,
    ) -> V {
        let f = mk_fresh_fvar_id(m);
        let n = self.ensure_named(m, n, "_f");
        self.new_var(f, n, ty, Kind::Fun { params, body })
    }

    /// `mkAuxFunDecl params code prefix` (and `mkAuxJpDecl`).
    pub fn mk_aux_fun_decl(
        &mut self,
        m: &mut CompilerM<'_>,
        params: Span,
        body: C,
        prefix: Name,
    ) -> Res<V> {
        let code_ty = self.a.infer_code_type(m, body)?;
        let ps: Vec<V> = self.a.params_of(params).to_vec();
        let ty = self.a.mk_forall_params(&ps, code_ty);
        let n = self.fresh_binder_name(m, prefix);
        Ok(self.mk_fun_decl(m, n, ty, params, body))
    }

    /// `mkReturnErased`.
    pub fn mk_return_erased(&mut self, m: &mut CompilerM<'_>) -> C {
        let n = self.fresh_binder_name(m, name1("_x"));
        let v = self.mk_let_decl(
            m,
            n,
            crate::compiler::lcnf::types::erased_expr(),
            Val::Erased,
        );
        let r = self.a.mk_code(CodeN::Return(v));
        self.a.mk_code(CodeN::Let(v, r))
    }

    // --- erasure (`Simp.eraseLetDecl` & co. mark the step simplified)

    pub fn erase_let(&mut self, v: V) {
        self.a.erase_var(v);
        self.mark_simplified();
    }

    pub fn erase_fun(&mut self, v: V) {
        self.a.erase_fun_decl(v, true);
        self.mark_simplified();
    }

    /// `eraseCodeDecl`.
    pub fn erase_code_decl(&mut self, d: Decl) {
        match d {
            Decl::Let(v) => self.a.erase_var(v),
            Decl::Fun(v) => self.a.erase_fun_decl(v, true),
        }
    }

    /// `Simp.addFVarSubst`: a user-facing binder name kept for the replacement.
    pub fn add_fvar_subst(&mut self, v: V, w: V) {
        self.add_subst(v, ArgN::Var(w));
        let n = self.a.var(v).name.clone();
        if !crate::data::data::name::is_internal(&n) {
            let n2 = &self.a.var(w).name;
            if crate::data::data::name::is_internal(n2) {
                if let Some(log) = &mut self.renaming_log {
                    log.push((w, n.clone()));
                }
                self.binder_renaming.insert(w, n);
            }
        }
    }
}

/// Whether two arguments are the same (`ptrEq` on what `mapMono` keeps).
pub(super) fn arg_same(a: &ArgN, b: &ArgN) -> bool {
    match (a, b) {
        (ArgN::Erased, ArgN::Erased) => true,
        (ArgN::Var(x), ArgN::Var(y)) => x == y,
        (ArgN::Type(x), ArgN::Type(y)) => x.ptr_eq(y),
        _ => false,
    }
}

impl Arena {
    /// `Arg.toExpr`.
    pub fn lean_arg_expr(&self, a: &ArgN) -> LeanArg {
        match a {
            ArgN::Erased => LeanArg::Erased,
            ArgN::Var(v) => LeanArg::Fvar(self.var(*v).fvar.clone()),
            ArgN::Type(e) => LeanArg::Type(e.clone()),
        }
    }
}

/// A substitution's entry, for the expression walkers.
pub(crate) enum LeanArg {
    Erased,
    Fvar(FVarId),
    Type(Expr),
}

/// `normExprImp.go` over a substitution given as a lookup.
pub(super) fn norm_expr_with(
    e: &Expr,
    s: &dyn Fn(&FVarId) -> Option<LeanArg>,
    translator: bool,
) -> Expr {
    use crate::core::rt::views::ExprUpdate;
    if !e.has_fvar() {
        return e.clone();
    }
    match e.view() {
        ExprView::Fvar { fvar_id } => match s(fvar_id) {
            Some(LeanArg::Fvar(f)) => {
                if translator {
                    Expr::fvar(f)
                } else {
                    norm_expr_with(&Expr::fvar(f), s, translator)
                }
            }
            Some(LeanArg::Type(t)) => {
                if translator {
                    t
                } else {
                    norm_expr_with(&t, s, translator)
                }
            }
            Some(LeanArg::Erased) => crate::lean_globals::lean::compiler::lcnf::types::ERASED_EXPR
                .get()
                .clone(),
            None => e.clone(),
        },
        ExprView::App { .. } => {
            let f = norm_app_with(e, s, translator);
            crate::data::vocab::expr2::head_beta(f)
        }
        ExprView::Mdata { expr, .. } => e.update_mdata(norm_expr_with(expr, s, translator)),
        ExprView::Proj { r#struct, .. } => e.update_proj(norm_expr_with(r#struct, s, translator)),
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let d = norm_expr_with(binder_type, s, translator);
            let b = norm_expr_with(body, s, translator);
            e.update_forall(d, b)
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let d = norm_expr_with(binder_type, s, translator);
            let b = norm_expr_with(body, s, translator);
            e.update_lambda(d, b)
        }
        _ => e.clone(),
    }
}

/// `normExprImp`'s application case: the spine's function by `goApp`, each argument by `go`.
fn norm_app_with(e: &Expr, s: &dyn Fn(&FVarId) -> Option<LeanArg>, translator: bool) -> Expr {
    use crate::core::rt::views::ExprUpdate;
    match e.view() {
        ExprView::App { r#fn, arg } => {
            let f = match r#fn.view() {
                ExprView::App { .. } => norm_app_with(r#fn, s, translator),
                _ => norm_expr_with(r#fn, s, translator),
            };
            e.update_app(f, norm_expr_with(arg, s, translator))
        }
        _ => norm_expr_with(e, s, translator),
    }
}

pub(super) type JpSet = FxHashSet<V>;
/// Internalization's substitution (`Internalize`'s `FVarSubst`): each old variable's argument, by
/// the old variable's id. The ids of an inlined declaration's code are numbered `_uniq.<n>` from
/// 1 (saved declarations' ids are numbered from the start, spec 001 DEC-9), so the ids under one
/// prefix and in a window of numbers are a vector's slots; the rest are hashed.
pub(crate) struct FSubst {
    prefix: Option<Name>,
    base: u64,
    dense: Vec<Option<ArgN>>,
    map: FxHashMap<FKey, ArgN>,
}

/// The numbers [`FSubst`] keeps in its vector, from the first one it is given (less a margin).
const FSUBST_WINDOW: u64 = 1 << 12;

impl FSubst {
    /// `f`'s slot in the vector, if its id is a number under the vector's prefix and in its window
    /// (the first id given sets both).
    fn slot(&mut self, f: &FVarId) -> Option<usize> {
        let (pre, n) = super::fvar_num(f)?;
        match &self.prefix {
            None => {
                self.prefix = Some(pre.clone());
                self.base = n.saturating_sub(64);
            }
            Some(p) if p.key_eq(pre) => {}
            Some(_) => return None,
        }
        (n >= self.base && n - self.base < FSUBST_WINDOW).then(|| (n - self.base) as usize)
    }

    fn slot_of(&self, f: &FVarId) -> Option<usize> {
        let (pre, n) = super::fvar_num(f)?;
        let p = self.prefix.as_ref()?;
        (p.key_eq(pre) && n >= self.base && n - self.base < FSUBST_WINDOW)
            .then(|| (n - self.base) as usize)
    }

    /// `s.insert f a`.
    pub fn insert(&mut self, f: &FVarId, a: ArgN) {
        match self.slot(f) {
            Some(i) => {
                if i >= self.dense.len() {
                    self.dense.resize(i + 1, None);
                }
                self.dense[i] = Some(a);
            }
            None => {
                self.map.insert(FKey(f.clone()), a);
            }
        }
    }

    /// `s[f]?`.
    pub fn get(&self, f: &FVarId) -> Option<&ArgN> {
        match self.slot_of(f) {
            Some(i) => self.dense.get(i).and_then(|a| a.as_ref()),
            None => {
                if self.map.is_empty() {
                    return None;
                }
                self.map.get(&FKey(f.clone()))
            }
        }
    }

    /// `s.contains f`.
    pub fn contains_key(&self, f: &FVarId) -> bool {
        self.get(f).is_some()
    }
}

/// An empty [`FSubst`].
pub(super) fn fsubst() -> FSubst {
    FSubst {
        prefix: None,
        base: 0,
        dense: Vec::new(),
        map: FxHashMap::default(),
    }
}

/// `refreshBinderName` (Internalize.lean).
pub(super) fn refresh_binder_name(m: &mut CompilerM<'_>, n: &Name) -> Name {
    match n.view() {
        NameView::Num { pre, .. } => Name::num(pre.clone(), next_idx(m)),
        _ => n.clone(),
    }
}
