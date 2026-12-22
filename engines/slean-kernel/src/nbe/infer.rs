//! Type inference: the types of terms (in an environment of values) and of values, as
//! values. Follows Lean 4's `infer_type_core` (lean4 `src/kernel/type_checker.cpp`, v4.36.0).

use slean_term::decl::*;
use slean_term::*;

use super::Vk;
use super::value::*;
use crate::error::{Detail, R, reject, reject_as};

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// A use of constant `c` at levels `ls` in a term: declared before the declaration, with
    /// as many levels as universe parameters, and, unless only inferring, safe for the
    /// declaration and with well-formed levels.
    pub(super) fn const_use(&mut self, c: NameId, ls: LevelsId, infer_only: bool) -> R<()> {
        self.ensure_const(c)?;
        let Some(d) = self.decl(c) else {
            return self.unknown_constant(c);
        };
        let nls = self.st.levels(ls).len();
        if d.cval().level_params.len() != nls {
            return reject(format!(
                "incorrect number of universe levels parameters for '{}', #{} expected, #{nls} provided",
                self.name_str(c),
                d.cval().level_params.len(),
            ));
        }
        if !infer_only {
            let partial =
                matches!(d, ConstantInfo::Defn(x) if x.safety == DefinitionSafety::Partial);
            if d.is_unsafe() || partial || !self.block_defs.is_empty() {
                self.restricted_use(c, d.is_unsafe(), partial)?;
            }
            let levels: smallvec::SmallVec<[LevelId; 4]> =
                smallvec::SmallVec::from_slice(self.st.levels(ls));
            for l in levels {
                self.check_level(l)?;
            }
        }
        Ok(())
    }

    /// [`Vk::const_use`] of an unsafe or partial constant `c`, or of any while an unsafe or partial
    /// definition's block is visible. Lean's `infer_constant`: an unsafe constant only in an unsafe
    /// declaration, a partial one in an unsafe or partial one. A use only the declaration's safety
    /// mode or block allows is counted ([`Vk::infer_slow`] keeps what it made for inference alone).
    #[cold]
    #[inline(never)]
    fn restricted_use(&mut self, c: NameId, is_unsafe: bool, partial: bool) -> R<()> {
        if is_unsafe && self.safety != DefinitionSafety::Unsafe {
            return reject(format!(
                "invalid declaration, it uses unsafe declaration '{}'",
                self.name_str(c)
            ));
        }
        if partial && self.safety == DefinitionSafety::Safe {
            return reject(format!(
                "invalid declaration, safe declaration must not contain partial declaration '{}'",
                self.name_str(c)
            ));
        }
        if is_unsafe || partial || self.block_defs.contains(&c) {
            self.mode_uses += 1;
        }
        Ok(())
    }

    /// A literal's type, `Nat` or `String` (spec 014 FR20): a use of that constant as one
    /// written ([`Vk::const_use`]), which must be the built-in.
    pub(super) fn lit_type(&mut self, nat: bool, infer_only: bool) -> R<V> {
        let c = if nat {
            self.names.nat
        } else {
            self.names.string
        };
        self.const_use(c, LevelsId::EMPTY, infer_only)?;
        let b = self.builtins();
        // spec 014 FR64: an export's string literal needs Lean's `String`; the kernel on `addDecl`
        // types literals by `String`'s name, as Lean's kernel does.
        let string = if L::LOADS { b.string } else { b.string_literal };
        if !(if nat { b.nat } else { string }) {
            return reject(format!(
                "'{}' is not the built-in type a literal needs",
                if nat { "Nat" } else { "String" }
            ));
        }
        Ok(if nat { self.w.nat } else { self.w.string })
    }

    /// spec 014 FR31: Lean's `unknownConstant`, which holds the environment (with the declaration, in
    /// a value checked with it visible) and the name.
    #[cold]
    #[inline(never)]
    fn unknown_constant<T>(&self, c: NameId) -> R<T> {
        reject_as(
            format!("unknown constant '{}'", self.name_str(c)),
            Detail::UnknownConstant(c),
            !self.block_defs.is_empty(),
        )
    }

    /// The type of constant `c` at levels `ls`.
    pub(super) fn const_type(&mut self, c: NameId, ls: LevelsId) -> R<V> {
        if let Some(&t) = self.const_ty.get(&(c, ls)) {
            return Ok(t);
        }
        self.ensure_const(c)?;
        let Some(d) = self.decl(c) else {
            return self.unknown_constant(c);
        };
        let sub = self.mk_sub(c, &d.cval().level_params, ls)?;
        let t = self.eval(d.cval().ty, EnvId::EMPTY, sub)?;
        self.const_ty.insert((c, ls), t);
        Ok(t)
    }

    /// `ensure_sort_core`: the level of a type.
    pub(super) fn ensure_sort(&mut self, t: V) -> R<LevelId> {
        let n = self.node(t);
        if n.tag == Tag::Sort {
            return Ok(LevelId(n.a));
        }
        let w = self.whnf(t)?;
        let n = self.node(w);
        if n.tag == Tag::Sort {
            Ok(LevelId(n.a))
        } else {
            reject("type expected")
        }
    }

    /// `ensure_pi_core`: a `Pi` value.
    pub(super) fn ensure_pi(&mut self, t: V) -> R<V> {
        if matches!(self.tag(t), Tag::Pi | Tag::PiTyped) {
            return Ok(t);
        }
        let w = self.whnf(t)?;
        if matches!(self.tag(w), Tag::Pi | Tag::PiTyped) {
            Ok(w)
        } else {
            reject("function expected")
        }
    }

    /// Whether the type `t` is a proposition. Its type must reduce to a sort (lean4 PR
    /// #14807: a stuck sort is "type expected", not "not a proposition").
    pub(super) fn is_prop(&mut self, t: V) -> R<bool> {
        let s = self.type_of(t)?;
        // `ensure_sort(infer_type(e))`: Lean's `typeExpected` names the inferred type.
        let l = match self.ensure_sort(s) {
            Ok(l) => l,
            Err(err) => return self.type_expected_value(err, s),
        };
        Ok(crate::level::LevelOps::normalizes_to_zero(&self.st, l))
    }

    /// The type of a value.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn type_of(&mut self, v: V) -> R<V> {
        let m = self.memo(v).ty;
        if !m.is_none() {
            return Ok(m);
        }
        self.guard()?;
        let n = self.node(v);
        let t = match n.tag {
            Tag::Sort => {
                let l = self.st.mk_succ(LevelId(n.a));
                self.mk_sort(l)
            }
            Tag::Nat | Tag::NatBig => self.w.nat,
            Tag::Str => self.w.string,
            Tag::Pi | Tag::PiTyped => {
                let d = V::of_field(n.d);
                let s1 = self.type_of(d)?;
                // `infer_pi`: Lean's `typeExpected` names the domain, then the body.
                let u = match self.ensure_sort(s1) {
                    Ok(u) => u,
                    Err(err) => return self.type_expected_value(err, d),
                };
                let sort_of = |k: &mut Self, x: V| {
                    let b = k.inst(v, x)?;
                    let s2 = k.type_of(b)?;
                    match k.ensure_sort(s2) {
                        Ok(w) => Ok(w),
                        Err(err) => k.type_expected_value(err, b),
                    }
                };
                let w = if n.tag == Tag::Pi || !V::of_field(n.b).is_none() {
                    self.with_binder_var(ExprId(n.a), d, sort_of)?
                } else {
                    sort_of(self, self.w.dummy)?
                };
                let l = crate::level::LevelOps::mk_imax_simp(&mut self.st, u, w);
                self.mk_sort(l)
            }
            Tag::Lam => self.lambda_type(v, true)?,
            Tag::Let => self.let_type(v, true)?,
            Tag::LetTyped => self.let_typed_type(v)?,
            Tag::Const => self.const_type(NameId(n.a), LevelsId(n.b))?,
            Tag::FVar => {
                let t = self.lctx[n.a as usize].ty;
                // A query's variable its context does not declare (spec 014 FR29).
                if t.is_none() {
                    return reject("unknown free variable");
                }
                t
            }
            Tag::Proj => {
                let x = V::of_field(n.c);
                let xt = self.type_of(x)?;
                self.proj_type(NameId(n.a), n.b, x, xt)?
            }
            Tag::App => {
                let t = self.type_of(V::of_field(n.a))?;
                let args = self.args(v);
                // `infer_app` (inferring only): Lean's `funExpected` names the application.
                match self.inst_args(t, &args) {
                    Ok(t) => t,
                    Err(err) => return self.fun_expected_value(err, v),
                }
            }
        };
        self.memo_mut(v).ty = t;
        Ok(t)
    }

    /// The function type `ft` instantiated with the values `xs`, one after another (the type
    /// of an application from the type of its head). Pi closures are walked as chains of Pi
    /// terms, as in `infer_app`: only the type after the last argument is made a value, and
    /// no domain is evaluated.
    #[allow(clippy::indexing_slicing)] // `i` runs below the arguments' length
    fn inst_args(&mut self, mut ft: V, xs: &[V]) -> R<V> {
        let mut i = 0;
        while i < xs.len() {
            let p = self.ensure_pi(ft)?;
            let pn = self.node(p);
            if pn.tag != Tag::Pi {
                // The type of a lambda: the arguments in its variables' places.
                let mut b = super::bind::Bound::default();
                let mut p = p;
                loop {
                    let pn = self.node(p);
                    b.bind(V::of_field(pn.b), xs[i]);
                    i += 1;
                    let t = V::of_field(pn.c);
                    if i < xs.len() && self.tag(t) == Tag::PiTyped {
                        p = t;
                        continue;
                    }
                    ft = self.replace(t, &mut b)?;
                    break;
                }
                continue;
            }
            let (mut t, mut tenv, s) = (ExprId(pn.a), EnvId::of_field(pn.b), Sub(pn.c));
            loop {
                let body = self.ex(t).binder_body();
                let bn = self.ex(body);
                let x = if self.reads_binder(body, &bn) {
                    xs[i]
                } else {
                    self.w.dummy
                };
                tenv = self.push(tenv, x)?;
                i += 1;
                if i < xs.len() && bn.kind() == ExprKind::Pi {
                    t = body;
                    continue;
                }
                ft = self.eval_node(body, &bn, tenv, s)?;
                break;
            }
        }
        Ok(ft)
    }

    /// The type of the projection `s.i x`, where `x` has type `xt` (Lean's `infer_proj`).
    #[allow(clippy::indexing_slicing)] // one constructor, checked above
    pub(super) fn proj_type(&mut self, s: NameId, idx: u32, x: V, xt: V) -> R<V> {
        let ty = self.whnf(xt)?;
        let Some((i_name, i_levels, nargs)) = self.const_head(ty) else {
            return reject("invalid projection");
        };
        if i_name != s {
            return reject("invalid projection");
        }
        let Some(ConstantInfo::Induct(i_val)) = self.decl(i_name) else {
            return reject("invalid projection");
        };
        if i_val.ctors.len() != 1
            || nargs as usize != i_val.num_params as usize + i_val.num_indices as usize
        {
            return reject("invalid projection");
        }
        let nparams = i_val.num_params as usize;
        let ctor = i_val.ctors[0];
        let args = self.args(ty);
        let mut r = self.const_type(ctor, i_levels)?;
        for &a in args.iter().take(nparams) {
            r = self.whnf(r)?;
            if !matches!(self.tag(r), Tag::Pi | Tag::PiTyped) {
                return reject("invalid projection");
            }
            r = self.inst(r, a)?;
        }
        let is_prop_type = self.is_prop(ty)?;
        for k in 0..idx {
            r = self.whnf(r)?;
            if !matches!(self.tag(r), Tag::Pi | Tag::PiTyped) {
                return reject("invalid projection");
            }
            if self.uses_arg(r) {
                let d = V::of_field(self.node(r).d);
                if is_prop_type && !self.is_prop(d)? {
                    return reject("invalid projection");
                }
                // As it is written, not the field it may reduce to: Lean's `mk_proj`.
                let p = self.mk_proj(i_name, k, x);
                r = self.inst(r, p)?;
            } else {
                r = self.inst(r, self.w.dummy)?;
            }
        }
        r = self.whnf(r)?;
        if !matches!(self.tag(r), Tag::Pi | Tag::PiTyped) {
            return reject("invalid projection");
        }
        let d = V::of_field(self.node(r).d);
        if is_prop_type && !self.is_prop(d)? {
            return reject("invalid projection");
        }
        Ok(d)
    }
}
