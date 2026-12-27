//! Type inference: the types of terms (in an environment of values) and of values, as
//! values. Follows Lean 4's `infer_type_core` (lean4 `src/kernel/type_checker.cpp`, v4.36.0).

use slean_term::decl::*;
use slean_term::*;

use super::eval::Reads;
use super::value::*;
use super::{Stranger, Vk};
use crate::builtins::Held;
use crate::error::{Detail, Kind, R, decline, reject};

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// A use of constant `c` at levels `ls` in a term: declared before the declaration, with
    /// as many levels as universe parameters, and, unless only inferring, safe for the
    /// declaration and with well-formed levels.
    pub(super) fn const_use(&mut self, c: NameId, ls: LevelsId, infer_only: bool) -> R<()> {
        let d = self.get(c)?;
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
            if d.is_unsafe() || partial {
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

    /// [`Vk::const_use`] of an unsafe or partial constant `c`. Lean's `infer_constant`: an unsafe
    /// constant only in an unsafe declaration, a partial one in an unsafe or partial one.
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
        let held = match nat {
            true if b.nat => Held::Leans,
            true => Held::No,
            false => b.string_literal,
        };
        match held {
            Held::Leans => Ok(if nat { self.w.nat } else { self.w.string }),
            Held::No => reject(format!(
                "'{}' is not the built-in type a literal needs",
                self.name_str(c)
            )),
            Held::Unknown => decline(format!(
                "a literal of '{}', which is none of a Lean release that this kernel knows",
                self.name_str(c)
            )),
        }
    }

    /// The type of constant `c` at levels `ls`.
    pub(super) fn const_type(&mut self, c: NameId, ls: LevelsId) -> R<V> {
        if let Some(&t) = self.const_ty.get(&(c, ls)) {
            return Ok(t);
        }
        let d = self.get(c)?;
        let sub = self.mk_sub(c, &d.cval().level_params, ls)?;
        let t = self.eval(d.cval().ty, EnvId::EMPTY, sub)?;
        self.const_ty.insert((c, ls), t);
        Ok(t)
    }

    /// `ensure_sort_core`: the level of a type; `None` for what is not one, which the caller names in its
    /// exception ([`Vk::type_expected`]).
    pub(super) fn ensure_sort(&mut self, t: V) -> R<Option<LevelId>> {
        let n = self.node(t);
        if n.tag == Tag::Sort {
            return Ok(Some(LevelId(n.a)));
        }
        let w = self.whnf(t)?;
        let n = self.node(w);
        Ok((n.tag == Tag::Sort).then_some(LevelId(n.a)))
    }

    /// `ensure_pi_core`: a `Pi` value; `None` for the type of what is not a function, whose application the
    /// caller names in its exception ([`Vk::fun_expected`]).
    pub(super) fn ensure_pi(&mut self, t: V) -> R<Option<V>> {
        if matches!(self.tag(t), Tag::Pi | Tag::PiTyped) {
            return Ok(Some(t));
        }
        let w = self.whnf(t)?;
        Ok(matches!(self.tag(w), Tag::Pi | Tag::PiTyped).then_some(w))
    }

    /// Whether the type `t` is a proposition. Its type must reduce to a sort (lean4 PR
    /// #14807: a stuck sort is "type expected", not "not a proposition").
    pub(super) fn is_prop(&mut self, t: V) -> R<bool> {
        let s = self.type_of(t)?;
        // `ensure_sort(infer_type(e))`: Lean's `typeExpected` names the inferred type.
        let Some(l) = self.ensure_sort(s)? else {
            return self.type_expected(s);
        };
        Ok(crate::level::LevelOps::normalizes_to_zero(&self.st, l))
    }

    /// The answer about [`Tag::Unread`] to whoever asks for its type or its term: nobody does while the
    /// checker tells right which variables a term reads, and if it doesn't, the declaration is refused.
    pub(super) fn no_term<T>() -> R<T> {
        reject("internal error: a variable that no term reads was read")
    }

    /// The type of a value.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn type_of(&mut self, v: V) -> R<V> {
        self.one_more()?;
        let k = self.key(v)?;
        let m = self.memo(k).ty;
        if !m.is_none() {
            return Ok(m);
        }
        self.guard()?;
        self.refuse_loose(v)?;
        let t = self.with_kept_answer(|k| k.nested(|k| k.type_of_miss(v)))?;
        let kept = self.keep(self.memo(k).ty, t)?;
        self.memo_mut(k).ty = kept;
        Ok(t)
    }

    #[inline(always)]
    fn type_of_miss(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        Ok(match n.tag {
            Tag::Sort => {
                let l = self.st.mk_succ(LevelId(n.a));
                self.mk_sort(l)
            }
            Tag::Nat | Tag::NatBig => self.w.nat,
            Tag::Str => self.w.string,
            Tag::Pi | Tag::PiTyped => self.pi_type(v, true)?,
            Tag::Lam => self.lambda_type(v, true)?,
            Tag::Expansion => self.expansion_type(v, true)?,
            Tag::Let => self.let_type(v, true)?,
            Tag::LetTyped => self.let_typed_type(v)?,
            Tag::Const => self.const_type(NameId(n.a), LevelsId(n.b))?,
            Tag::Unread => return Self::no_term(),
            Tag::FVar => self.local_type(v)?,
            Tag::Proj => {
                let xt = self.type_of(V::of_field(n.c))?;
                self.proj_type(v, xt)?
            }
            Tag::MData => self.type_of(V::of_field(n.c))?,
            Tag::App => {
                // (Lean has the type of one that [`Vk::proof_irrel`] left out: it makes no call for the head.)
                let known = self.deep >= self.deepest && self.statically_not_proof(v);
                let t = self.in_the_same_call(known, |k| k.type_of(V::of_field(n.a)))?;
                let args = self.args(v);
                // `infer_app` (inferring only): Lean's `funExpected` names the application.
                match self.inst_args(t, &args)? {
                    Some(t) => t,
                    None => return self.fun_expected(v),
                }
            }
        })
    }

    /// The function type `ft` instantiated with the values `xs`, one after another (the type
    /// of an application from the type of its head). Pi closures are walked as chains of Pi
    /// terms, as in `infer_app`: only the type after the last argument is made a value, and
    /// no domain is evaluated. `None` when one of them is given to what is not a function.
    #[allow(clippy::indexing_slicing)] // `i` runs below the arguments' length
    fn inst_args(&mut self, mut ft: V, xs: &[V]) -> R<Option<V>> {
        let mut i = 0;
        while i < xs.len() {
            let Some(p) = self.ensure_pi(ft)? else {
                return Ok(None);
            };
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
                let x = match self.reads_binder_quickly(body, &bn) {
                    Reads::No => self.w.unread,
                    Reads::Yes | Reads::Maybe => xs[i],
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
        Ok(Some(ft))
    }

    /// The type of the projection `v`, whose structure has type `xt` (Lean's `infer_proj`).
    #[allow(clippy::indexing_slicing)] // one constructor, checked above
    pub(super) fn proj_type(&mut self, v: V, xt: V) -> R<V> {
        let n = self.node(v);
        let (s, idx, x) = (NameId(n.a), n.b, V::of_field(n.c));
        let ty = self.whnf(xt)?;
        let Some((i_name, i_levels, nargs)) = self.const_head(ty) else {
            return self.invalid_proj(v);
        };
        if i_name != s {
            return self.invalid_proj(v);
        }
        let ConstantInfo::Induct(i_val) = self.get(i_name)? else {
            return self.invalid_proj(v);
        };
        if i_val.ctors.len() != 1
            || nargs as usize != i_val.num_params as usize + i_val.num_indices as usize
        {
            return self.invalid_proj(v);
        }
        let nparams = i_val.num_params as usize;
        let ctor = i_val.ctors[0];
        let args = self.args(ty);
        let mut r = self.const_type(ctor, i_levels)?;
        for &a in args.iter().take(nparams) {
            r = self.whnf(r)?;
            if !matches!(self.tag(r), Tag::Pi | Tag::PiTyped) {
                return self.invalid_proj(v);
            }
            r = self.inst(r, a)?;
        }
        let is_prop_type = self.is_prop(ty)?;
        for k in 0..idx {
            r = self.whnf(r)?;
            if !matches!(self.tag(r), Tag::Pi | Tag::PiTyped) {
                return self.invalid_proj(v);
            }
            if self.uses_arg(r) {
                let d = V::of_field(self.node(r).d);
                if is_prop_type && !self.is_prop(d)? {
                    return self.invalid_proj(v);
                }
                // As it is written, not the field it may reduce to: Lean's `mk_proj`.
                let p = self.mk_proj(i_name, k, x);
                r = self.inst(r, p)?;
            } else {
                r = self.inst(r, self.w.unread)?;
            }
        }
        r = self.whnf(r)?;
        if !matches!(self.tag(r), Tag::Pi | Tag::PiTyped) {
            return self.invalid_proj(v);
        }
        let d = V::of_field(self.node(r).d);
        if is_prop_type && !self.is_prop(d)? {
            return self.invalid_proj(v);
        }
        Ok(d)
    }

    /// The type of the local `v`: Lean's `infer_fvar`, and its refusal of a metavariable (spec 014
    /// FR29).
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn local_type(&self, v: V) -> R<V> {
        let t = self.lctx[self.node(v).a as usize].ty;
        if t.is_none() {
            let kind = self.stranger(v).unwrap_or(Stranger::FreeVar);
            return reject(kind.refusal());
        }
        Ok(t)
    }

    /// What the local `v` is of a query's that have no type.
    pub(super) fn stranger(&self, v: V) -> Option<Stranger> {
        let mut found = self.strangers.iter();
        found.find(|s| s.0 == v).map(|s| s.1)
    }

    /// What the term is that `v` stands for, where it's of no binder.
    pub(super) fn its_term(&self, v: V) -> Option<ExprId> {
        self.strangers.iter().find(|s| s.0 == v).map(|s| s.2)
    }

    /// Refuses `v` when its term holds a variable of no binder: the first thing Lean's
    /// `infer_type_core` asks of a term.
    #[inline(always)]
    pub(super) fn refuse_loose(&mut self, v: V) -> R<()> {
        if self.strangers.is_empty() {
            return Ok(());
        }
        self.refuse_loose_in(v)
    }

    #[cold]
    fn refuse_loose_in(&mut self, v: V) -> R<()> {
        let xs: Vec<V> = self.loose_vars().collect();
        if !xs.is_empty() && self.names_any(v, &xs)? {
            return reject(Stranger::LooseVar.refusal());
        }
        Ok(())
    }

    /// The query's variables of no binder.
    pub(super) fn loose_vars(&self) -> impl Iterator<Item = V> + '_ {
        let loose = |s: &&(V, Stranger, ExprId)| s.1 == Stranger::LooseVar;
        self.strangers.iter().filter(loose).map(|s| s.0)
    }

    /// Lean's `invalidProj` of the projection `v`.
    #[cold]
    fn invalid_proj<T>(&mut self, v: V) -> R<T> {
        self.reject_as(Kind::InvalidProj, |k, rb| {
            Ok(Detail::InvalidProj(k.term_of(v, rb)?))
        })
    }
}
