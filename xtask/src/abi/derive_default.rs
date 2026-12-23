//! `deriving Inhabited`'s default values for lean-derive (spec 002 FR17): the kernel value of
//! each `<inst>.default` definition, read from the .olean, written as the Rust expression that
//! builds it (spec 023 DEC-8: data generated from definitions, never from compiled code).
//!
//! The translation reads constructor applications, literals and the definitions they reach
//! (instances, `{}`, `#[]`, small arithmetic on literals), substituting a definition's
//! arguments for its bound variables; anything else is left out, with the reason.

use crate::abi::safe_views::fty;
use crate::abi::types::{Field, Inductive, RustTy, Scalar, TypeDb};
use crate::abi::views::upper_camel;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_term::{ExprId, ExprView, NatValue, Terms};
use std::rc::Rc;

/// How deep a default value's terms nest before the translation gives up.
const MAX_DEPTH: u32 = 96;

/// A translation in progress: the derived `Inhabited` instances usable through lean-derive's
/// trait (instance name -> type name), and the types the value reaches through them.
pub(crate) struct DefaultCx<'a> {
    pub insts: &'a FxHashMap<String, String>,
    pub ok: &'a FxHashSet<String>,
    pub deps: Vec<String>,
}

/// The values of the bound variables: `#0` first, each with the environment it is read in.
#[derive(Clone, Default)]
struct Env(Option<Rc<(ExprId, Env, Env)>>);

impl Env {
    fn push(&self, e: ExprId, env: &Env) -> Env {
        Env(Some(Rc::new((e, env.clone(), self.clone()))))
    }

    fn get(&self, i: u32) -> Option<(ExprId, Env)> {
        let mut cur = self;
        let mut k = i;
        loop {
            let node = cur.0.as_ref()?;
            if k == 0 {
                return Some((node.0, node.1.clone()));
            }
            k -= 1;
            cur = &node.2;
        }
    }
}

impl TypeDb {
    /// The Rust type of a non-parametric inductive's values: its enumeration or its view.
    pub(crate) fn self_ty(&self, ind: &Inductive) -> Option<RustTy> {
        let path = self.view_path(&ind.name)?;
        match self.impure.get(&ind.name).copied().and_then(|i| i.scalar()) {
            Some(repr) => Some(RustTy::Enum { path, repr }),
            None => Some(RustTy::View {
                path,
                args: Vec::new(),
                trivial: self.trivial.contains_key(&ind.name),
            }),
        }
    }

    /// The Rust expression of `ind`'s derived default value (`<ns>.instInhabited<T>.default`), or
    /// why it can't be written.
    pub(crate) fn inhabited_value(
        &self,
        ind: &Inductive,
        cx: &mut DefaultCx<'_>,
    ) -> Result<String, String> {
        // A type over value parameters only (`MatchAltView (k : SyntaxNodeKinds)`): its default
        // takes them, and must not read them.
        if ind.num_indices > 0 || !self.type_params(ind).is_empty() {
            return Err("a parametric type".into());
        }
        let (ns, last) = match ind.name.rsplit_once('.') {
            Some((ns, last)) => (format!("{ns}."), last.to_string()),
            None => (String::new(), ind.name.clone()),
        };
        // A private type's default keeps the public name (`register_derived`).
        let decl = self
            .derived_decl
            .get(&(ind.name.clone(), "Inhabited"))
            .cloned()
            .unwrap_or_else(|| format!("{ns}instInhabited{last}.default"));
        let rec = self.record(&decl).ok_or_else(|| format!("no {decl}"))?;
        let mut value = ExprId(self.db.consts()[rec as usize].value);
        // Past the value parameters' binders, left unbound: a default reading one stays
        // compiled ("a free bound variable").
        for _ in 0..ind.num_params {
            match self.db.terms().expr_view(value) {
                ExprView::Lam(_, _, body, _) => value = body,
                _ => return Err("a default not over its parameters".into()),
            }
        }
        let want = self.self_ty(ind).ok_or("no view")?;
        self.dv(value, &Env::default(), &want, false, cx, 0)
    }

    /// A one-field structure over a scalar's derived default (`OptionFlags`, `Lsp.RpcRef`): its
    /// field's value, of Rust type `want` (the structure is that scalar), or why it can't be
    /// written.
    pub(crate) fn trivial_scalar_default(
        &self,
        name: &str,
        want: &RustTy,
    ) -> Result<String, String> {
        let ind = self.inductive(name).ok_or("not an inductive type")?;
        let t = self.trivial.get(name).ok_or("not a one-field structure")?;
        let (ns, last) = match name.rsplit_once('.') {
            Some((ns, last)) => (format!("{ns}."), last.to_string()),
            None => (String::new(), name.to_string()),
        };
        let decl = self
            .derived_decl
            .get(&(name.to_string(), "Inhabited"))
            .cloned()
            .unwrap_or_else(|| format!("{ns}instInhabited{last}.default"));
        let rec = self.record(&decl).ok_or_else(|| format!("no {decl}"))?;
        let (mut v, mut env) = self.resolve(
            ExprId(self.db.consts()[rec as usize].value),
            &Env::default(),
        );
        for _ in 0..MAX_DEPTH {
            let (h, xs) = self.head_args(v);
            let h = h.ok_or("an application of a non-constant")?;
            if h == t.ctor {
                let f = *xs
                    .get(ind.num_params as usize + t.field_idx as usize)
                    .ok_or("a constructor without its field")?;
                let insts = FxHashMap::default();
                let ok = FxHashSet::default();
                let mut cx = DefaultCx {
                    insts: &insts,
                    ok: &ok,
                    deps: Vec::new(),
                };
                return self.dv(f, &env, want, false, &mut cx, 0);
            }
            let (body, benv, rest) = self.definition_body(&h, &xs, &env)?;
            if !rest.is_empty() {
                return Err(format!("{h}: applied past its lambdas"));
            }
            (v, env) = self.resolve(body, &benv);
        }
        Err("nested too deep".into())
    }

    /// `e` without its metadata, and with a bound variable replaced by its value.
    fn resolve(&self, mut e: ExprId, env: &Env) -> (ExprId, Env) {
        let t = self.db.terms();
        let mut env = env.clone();
        loop {
            match t.expr_view(e) {
                ExprView::MData(_, b) => e = b,
                ExprView::BVar(i) => match env.get(i) {
                    Some((v, venv)) => {
                        e = v;
                        env = venv;
                    }
                    None => return (e, env),
                },
                _ => return (e, env),
            }
        }
    }

    /// The Rust expression of the term `e` (in `env`), of Rust type `want` (`boxed`: inside a
    /// container, where scalars are boxed).
    fn dv(
        &self,
        e: ExprId,
        env: &Env,
        want: &RustTy,
        boxed: bool,
        cx: &mut DefaultCx<'_>,
        depth: u32,
    ) -> Result<String, String> {
        if depth > MAX_DEPTH {
            return Err("nested too deep".into());
        }
        let (e, env) = self.resolve(e, env);
        let t = self.db.terms();
        let v = match t.expr_view(e) {
            ExprView::Nat(NatValue::Small(n)) => return lit_nat(n, want, boxed),
            ExprView::Str(s) => {
                return match want {
                    RustTy::Str => Ok(format!("lean_obj::LString::new({:?})", t.str(s))),
                    _ => Err("a string literal of another type".into()),
                };
            }
            ExprView::App(..) | ExprView::Const(..) => {
                let (head, args) = self.head_args(e);
                let Some(head) = head else {
                    return Err("an application of a non-constant".into());
                };
                // A number computed from literals.
                if matches!(want, RustTy::Nat | RustTy::Int | RustTy::Scalar(_))
                    && let Some(n) = self.eval_nat(e, &env, depth + 1)
                {
                    return lit_nat(n, want, boxed);
                }
                self.dv_app(&head, &args, &env, want, cx, depth)?
            }
            ExprView::BVar(_) => return Err("a free bound variable".into()),
            ExprView::Lam(..) => return Err("a function".into()),
            ExprView::Let(_, _, val, body, _) => {
                return self.dv(body, &env.push(val, &env), want, boxed, cx, depth + 1);
            }
            ExprView::Proj(_, idx, s) => {
                let (f, fenv) = self.proj_field(s, &env, idx, depth + 1)?;
                return self.dv(f, &fenv, want, boxed, cx, depth + 1);
            }
            ExprView::Sort(_) | ExprView::Pi(..) => {
                return Err("a type in a relevant position".into());
            }
            _ => return Err("a free variable or metavariable".into()),
        };
        Ok(box_if(v, want, boxed))
    }

    /// `head args` (in `env`), of Rust type `want` (unboxed).
    fn dv_app(
        &self,
        head: &str,
        args: &[ExprId],
        env: &Env,
        want: &RustTy,
        cx: &mut DefaultCx<'_>,
        depth: u32,
    ) -> Result<String, String> {
        let d = depth + 1;
        let arg = |i: usize| -> Result<ExprId, String> {
            args.get(i)
                .copied()
                .ok_or_else(|| format!("{head}: missing argument {i}"))
        };
        // An untyped value of a built-in type: built as that type, then as an object.
        if matches!(want, RustTy::Obj) {
            let o = Box::new(RustTy::Obj);
            let alt = match head {
                "Array.mk"
                | "List.toArray"
                | "Array.mkEmpty"
                | "Array.emptyWithCapacity"
                | "Array.empty"
                | "Array.replicate" => Some(RustTy::Array(o)),
                "List.nil" | "List.cons" => Some(RustTy::List(o)),
                "Option.none" | "Option.some" => Some(RustTy::Option(o)),
                "Prod.mk" => Some(RustTy::Prod(o.clone(), o)),
                "Unit.unit" | "PUnit.unit" => Some(RustTy::Unit),
                _ => None,
            };
            if let Some(alt) = alt {
                let v = self.dv_app(head, args, env, &alt, cx, d)?;
                return Ok(format!("lean_obj::Value::into_obj({v})"));
            }
        }
        match (head, want) {
            ("Inhabited.default", _) if args.len() == 2 => {
                return self.inst_value(arg(1)?, env, "Inhabited.mk", want, cx, d);
            }
            ("EmptyCollection.emptyCollection", _) if args.len() == 2 => {
                return self.inst_value(arg(1)?, env, "EmptyCollection.mk", want, cx, d);
            }
            ("Int.ofNat" | "Int.negSucc", RustTy::Int) if args.len() == 1 => {
                let n = self
                    .eval_nat(arg(0)?, env, d)
                    .ok_or_else(|| format!("{head} of a non-literal"))?;
                let n = i64::try_from(n).map_err(|_| "a big integer literal")?;
                let v = if head == "Int.ofNat" { n } else { -n - 1 };
                return Ok(format!("lean_obj::Int::from_i64({v})"));
            }
            ("Bool.false", RustTy::Bool) => return Ok("false".into()),
            ("Bool.true", RustTy::Bool) => return Ok("true".into()),
            ("Option.none", RustTy::Option(_)) => {
                return Ok(format!(
                    "<{} as crate::OptionApi<_>>::none()",
                    want_ty(want)
                ));
            }
            ("Option.some", RustTy::Option(a)) if args.len() == 2 => {
                let x = self.dv(arg(1)?, env, a, true, cx, d)?;
                return Ok(format!(
                    "<{} as crate::OptionApi<_>>::some({x})",
                    want_ty(want)
                ));
            }
            // `Task.pure a` (`instInhabitedTask`'s `⟨.pure default⟩`): a finished task.
            (
                "Task.pure",
                RustTy::View {
                    path, args: targs, ..
                },
            ) if path == "Task" && targs.len() == 1 && args.len() == 2 => {
                let x = self.dv(arg(1)?, env, &targs[0], true, cx, d)?;
                return Ok(format!("<{}>::pure({x})", want_ty(want)));
            }
            ("List.nil", RustTy::List(_)) => {
                return Ok(format!("<{} as crate::ListApi<_>>::nil()", want_ty(want)));
            }
            ("List.cons", RustTy::List(a)) if args.len() == 3 => {
                let h = self.dv(arg(1)?, env, a, true, cx, d)?;
                let tl = self.dv(arg(2)?, env, want, false, cx, d)?;
                return Ok(format!(
                    "<{} as crate::ListApi<_>>::cons({h}, {tl})",
                    want_ty(want)
                ));
            }
            ("Prod.mk", RustTy::Prod(a, b)) if args.len() == 4 => {
                let x = self.dv(arg(2)?, env, a, true, cx, d)?;
                let y = self.dv(arg(3)?, env, b, true, cx, d)?;
                return Ok(format!(
                    "<{} as crate::ProdApi<_, _>>::new({x}, {y})",
                    want_ty(want)
                ));
            }
            ("Unit.unit" | "PUnit.unit", RustTy::Unit) => {
                return Ok("lean_obj::Obj::boxed(0)".into());
            }
            ("Array.mkEmpty" | "Array.emptyWithCapacity", RustTy::Array(_)) => {
                return Ok(format!("<{}>::new()", want_ty(want)));
            }
            ("Array.empty", RustTy::Array(_)) if args.len() == 1 => {
                return Ok(format!("<{}>::new()", want_ty(want)));
            }
            ("Array.replicate", RustTy::Array(a)) if args.len() == 3 => {
                let n = self.eval_nat(arg(1)?, env, d).ok_or_else(|| {
                    format!(
                        "Array.replicate of a size that is no literal ({:?})",
                        self.head_args(self.resolve(args[1], env).0).0
                    )
                })?;
                let v = self.dv(arg(2)?, env, a, true, cx, d)?;
                return Ok(format!("lean_obj::LArray::from_vec(vec![{v}; {n}])"));
            }
            ("List.toArray" | "Array.mk", RustTy::Array(a)) if args.len() == 2 => {
                let mut elems = Vec::new();
                let (mut l, mut lenv) = (arg(1)?, env.clone());
                loop {
                    let (le, len_env) = self.resolve(l, &lenv);
                    let (h, xs) = self.head_args(le);
                    match (h.as_deref(), xs.len()) {
                        (Some("List.nil"), 1) => break,
                        (Some("List.cons"), 3) => {
                            elems.push(self.dv(xs[1], &len_env, a, true, cx, d)?);
                            l = xs[2];
                            lenv = len_env;
                        }
                        _ => return Err("an array of a non-literal list".into()),
                    }
                }
                // An empty array of untyped elements names its element type (nothing else infers it).
                if elems.is_empty() && matches!(**a, RustTy::Obj) {
                    return Ok("lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![])".into());
                }
                return Ok(format!(
                    "lean_obj::LArray::from_vec(vec![{}])",
                    elems.join(", ")
                ));
            }
            // A path joined from literals (Lake's defaults: `home / ".lake" / "build"`).
            (h, RustTy::View { path, .. })
                if path == "init::system::file_path::FilePath"
                    && matches!(h, "HDiv.hDiv" | "System.FilePath.join")
                    && args.len() >= 2 =>
            {
                let (p, q) = (args[args.len() - 2], args[args.len() - 1]);
                let (p, q) = (
                    self.eval_path(p, env, d).ok_or("a path of a non-literal")?,
                    self.eval_path(q, env, d).ok_or("a path of a non-literal")?,
                );
                let s = if q.starts_with('/') {
                    q
                } else {
                    format!("{p}/{q}")
                };
                return Ok(format!(
                    "<crate::init::system::file_path::FilePath as crate::init::system::file_path::FilePathApi>::mk(lean_obj::LString::new({s:?}))"
                ));
            }
            // `instInhabitedFloat := ⟨UInt64.toFloat 0⟩`: a float from a natural number literal.
            (
                "UInt64.toFloat" | "Float.ofNat" | "Nat.toFloat",
                RustTy::Scalar(crate::abi::types::Scalar::F64),
            ) if args.len() == 1 => {
                let n = self
                    .eval_nat(arg(0)?, env, d)
                    .ok_or("a float of a non-literal")?;
                return Ok(format!("{n}f64"));
            }
            ("Char.ofNat", RustTy::Char) if args.len() == 1 => {
                let n = self
                    .eval_nat(arg(0)?, env, d)
                    .ok_or("Char.ofNat of a non-literal")?;
                return Ok(format!("{n}u32"));
            }
            (h, RustTy::View { path, .. })
                if path == "init::prelude::Name"
                    && (h == "Lean.Name.mkSimple"
                        || h.strip_prefix("Lean.Name.mkStr")
                            .is_some_and(|k| k.parse::<usize>().is_ok())) =>
            {
                let name = "<crate::init::prelude::Name as crate::init::prelude::NameApi>";
                let mut v = format!("{name}::anonymous()");
                let t = self.db.terms();
                for a in args {
                    let (a, _) = self.resolve(*a, env);
                    let ExprView::Str(s) = t.expr_view(a) else {
                        return Err(format!("{h} of a non-literal"));
                    };
                    v = format!("{name}::str({v}, lean_obj::LString::new({:?}))", t.str(s));
                }
                return Ok(v);
            }
            _ => {}
        }
        // A constructor of a type with a view or an enumeration.
        if let Some(ind_name) = self.ctor_type(head) {
            return self.dv_ctor(&ind_name, head, args, env, want, cx, d);
        }
        // Another definition: its value, its arguments for its bound variables.
        let (body, benv, rest) = self.definition_body(head, args, env)?;
        if !rest.is_empty() {
            return Err(format!("{head}: applied past its lambdas"));
        }
        self.dv(body, &benv, want, false, cx, d)
    }

    /// The value of the instance term `inst` (of a one-field class whose constructor is `mk`).
    fn inst_value(
        &self,
        inst: ExprId,
        env: &Env,
        mk: &str,
        want: &RustTy,
        cx: &mut DefaultCx<'_>,
        depth: u32,
    ) -> Result<String, String> {
        if depth > MAX_DEPTH {
            return Err("nested too deep".into());
        }
        let (inst, env) = self.resolve(inst, env);
        let (h, args) = self.head_args(inst);
        let h = h.ok_or("an instance that is not a constant")?;
        // A derived instance: lean-derive's `Inhabited` impl.
        if mk == "Inhabited.mk" && args.is_empty() {
            let same = |ty: &String| match (want, self.view_path(ty)) {
                (RustTy::View { path, .. } | RustTy::Enum { path, .. }, Some(p)) => *path == p,
                _ => false,
            };
            if let Some(ty) = cx
                .insts
                .get(&h)
                .filter(|ty| cx.ok.contains(*ty) && same(ty))
            {
                let ty = ty.clone();
                let path = self.view_path(&ty).ok_or("no view")?;
                cx.deps.push(ty);
                return Ok(format!(
                    "<crate::{path} as crate::derive::Inhabited>::default_value()"
                ));
            }
        }
        // `mk _ v`, directly or as the instance definition's value.
        if h == mk && args.len() == 2 {
            return self.dv(args[1], &env, want, false, cx, depth + 1);
        }
        let (body, benv, rest) = self.definition_body(&h, &args, &env)?;
        if !rest.is_empty() {
            return Err(format!("{h}: applied past its lambdas"));
        }
        self.inst_value(body, &benv, mk, want, cx, depth + 1)
    }

    /// `ctor args` (in `env`) of the inductive `ind_name`.
    #[allow(clippy::too_many_arguments)]
    fn dv_ctor(
        &self,
        ind_name: &str,
        ctor: &str,
        args: &[ExprId],
        env: &Env,
        want: &RustTy,
        cx: &mut DefaultCx<'_>,
        depth: u32,
    ) -> Result<String, String> {
        let ind = self.inductive(ind_name).ok_or("not an inductive")?;
        let path = self.view_path(ind_name).ok_or("no view")?;
        let np = ind.num_params as usize;
        let generics = self.type_params(&ind);
        // A one-field structure over a scalar has the scalar's Rust type: its value is the field's.
        if self.trivial.contains_key(ind_name)
            && !matches!(want, RustTy::View { path: p, .. } if *p == path)
        {
            let cv = self
                .api_ctors(&ind, &generics)
                .into_iter()
                .find(|c| c.lean_name == ctor)
                .ok_or("no constructor view")?;
            let rel: Vec<usize> = cv
                .fields
                .iter()
                .enumerate()
                .filter(|(_, f)| !matches!(f.place, Field::Erased | Field::Void))
                .map(|(i, _)| i)
                .collect();
            return match rel.as_slice() {
                [i] if args.len() > np + i => self.dv(args[np + i], env, want, false, cx, depth),
                _ => Err("a trivial structure's constructor".into()),
            };
        }
        // An untyped field (a type parameter the view leaves untyped): the value built with
        // every type argument untyped, as an object.
        if matches!(want, RustTy::Obj)
            && !self.trivial.contains_key(ind_name)
            && !BUILTIN.contains(&ind_name)
        {
            let objs = RustTy::View {
                path: path.clone(),
                args: vec![RustTy::Obj; generics.len()],
                trivial: false,
            };
            if self
                .impure
                .get(ind_name)
                .copied()
                .and_then(|i| i.scalar())
                .is_none()
            {
                let v = self.dv_ctor(ind_name, ctor, args, env, &objs, cx, depth)?;
                return Ok(format!("lean_obj::Value::into_obj({v})"));
            }
        }
        match want {
            RustTy::Enum { path: p, .. } if *p == path => {
                let i = ind
                    .ctors
                    .iter()
                    .position(|c| c == ctor)
                    .ok_or("not a constructor")?;
                let mut v = upper_camel(ctor.rsplit('.').next().unwrap_or(ctor));
                if ind.ctors[..i]
                    .iter()
                    .any(|c| upper_camel(c.rsplit('.').next().unwrap_or(c)) == v)
                {
                    v = format!("{v}{i}");
                }
                Ok(format!("crate::{path}::{v}"))
            }
            RustTy::View {
                path: p,
                args: targs,
                ..
            } if *p == path => {
                if targs.len() != generics.len() {
                    return Err(format!("{ctor}: type arguments"));
                }
                let cvs = self.api_ctors(&ind, &generics);
                // The view's constructor function: `mk` for a structure (one constructor with
                // fields), else the constructor's own name.
                let structure =
                    cvs.len() == 1 && (!cvs[0].fields.is_empty() || cvs[0].num_objs > 0);
                let cv = cvs
                    .into_iter()
                    .find(|c| c.lean_name == ctor)
                    .ok_or_else(|| format!("no constructor view {ctor} in {ind_name}"))?;
                if args.len() != np + cv.fields.len() {
                    return Err(format!("{ctor}: a partial application"));
                }
                let mut vals = Vec::new();
                for (f, a) in cv.fields.iter().zip(&args[np..]) {
                    if matches!(f.place, Field::Erased | Field::Void) {
                        continue;
                    }
                    let fty = subst(&f.ty, &generics, targs);
                    vals.push(self.dv(*a, env, &fty, false, cx, depth)?);
                }
                let fname = if structure || self.trivial.contains_key(ind_name) {
                    "mk".to_string()
                } else {
                    cv.ident.clone()
                };
                let tys = if targs.is_empty() {
                    String::new()
                } else {
                    format!(
                        "<{}>",
                        targs
                            .iter()
                            .map(|t| crate::abi::safe_views::sty(t, &[]))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                };
                Ok(format!(
                    "<crate::{path}{tys} as crate::{path}Api{tys}>::{fname}({})",
                    vals.join(", ")
                ))
            }
            _ => Err(format!("{ctor}: a value of another Rust type ({want:?})")),
        }
    }

    /// `head`'s definition value under one lambda per argument, with the arguments (in `env`)
    /// as the values of its bound variables; the arguments past its lambdas.
    fn definition_body<'b>(
        &self,
        head: &str,
        args: &'b [ExprId],
        env: &Env,
    ) -> Result<(ExprId, Env, &'b [ExprId]), String> {
        let rec = self
            .record(head)
            .ok_or_else(|| format!("{head}: no declaration"))?;
        let r = self.db.consts()[rec as usize];
        if r.kind != slean_pack::format::const_kind::DEFN {
            return Err(format!("{head}: not a definition"));
        }
        let t = self.db.terms();
        let mut body = ExprId(r.value);
        let mut benv = Env::default();
        let mut i = 0;
        while i < args.len() {
            let ExprView::Lam(_, _, b, _) = t.expr_view(body) else {
                break;
            };
            benv = benv.push(args[i], env);
            body = b;
            i += 1;
        }
        Ok((body, benv, &args[i..]))
    }

    /// The natural number `e` (in `env`) computes, when it is literals and a little arithmetic.
    /// Field `idx` of `s` once `s` reduces to a constructor application: definitions unfolded,
    /// nested projections reduced (`(default : ConstantVal).name` is a projection of
    /// `Inhabited.default`'s projection).
    fn proj_field(
        &self,
        s: ExprId,
        env: &Env,
        idx: u32,
        depth: u32,
    ) -> Result<(ExprId, Env), String> {
        if depth > MAX_DEPTH {
            return Err("nested too deep".into());
        }
        let (mut s, mut senv) = self.resolve(s, env);
        for _ in 0..MAX_DEPTH {
            if let ExprView::Proj(_, i, inner) = self.db.terms().expr_view(s) {
                let (f, fenv) = self.proj_field(inner, &senv, i, depth + 1)?;
                (s, senv) = self.resolve(f, &fenv);
                continue;
            }
            let (h, xs) = self.head_args(s);
            let h = h.ok_or("a projection of a non-constant")?;
            if let Some(ind) = self.ctor_type(&h) {
                let np = self.inductive(&ind).map_or(0, |i| i.num_params as usize);
                let f = *xs
                    .get(np + idx as usize)
                    .ok_or("a projection out of range")?;
                return Ok((f, senv));
            }
            let (body, benv, rest) = self.definition_body(&h, &xs, &senv)?;
            if !rest.is_empty() {
                return Err(format!("{h}: applied past its lambdas"));
            }
            (s, senv) = self.resolve(body, &benv);
        }
        Err("nested too deep".into())
    }

    /// A `System.FilePath` or `String` value computed from literals: `FilePath.mk`, and `p / q`
    /// (`FilePath.join`, Init/System/FilePath.lean: `sub` when it is absolute, else
    /// `p ++ "/" ++ sub` on Linux).
    fn eval_path(&self, e: ExprId, env: &Env, depth: u32) -> Option<String> {
        if depth > MAX_DEPTH {
            return None;
        }
        let (e, env) = self.resolve(e, env);
        let t = self.db.terms();
        if let ExprView::Str(s) = t.expr_view(e) {
            return Some(t.str(s).to_string());
        }
        if let ExprView::Proj(_, i, s) = t.expr_view(e) {
            let (f, fenv) = self.proj_field(s, &env, i, depth + 1).ok()?;
            return self.eval_path(f, &fenv, depth + 1);
        }
        let (head, args) = self.head_args(e);
        let head = head?;
        match (head.as_str(), args.len()) {
            ("HAppend.hAppend", 6) | ("String.append", 2) => Some(format!(
                "{}{}",
                self.eval_path(args[args.len() - 2], &env, depth + 1)?,
                self.eval_path(args[args.len() - 1], &env, depth + 1)?
            )),
            ("System.FilePath.mk", 1) => self.eval_path(args[0], &env, depth + 1),
            ("HDiv.hDiv", 6) | ("System.FilePath.join", 2) => {
                let (p, q) = (args[args.len() - 2], args[args.len() - 1]);
                let (p, q) = (
                    self.eval_path(p, &env, depth + 1)?,
                    self.eval_path(q, &env, depth + 1)?,
                );
                Some(if q.starts_with('/') {
                    q
                } else {
                    format!("{p}/{q}")
                })
            }
            _ => {
                let (body, benv, rest) = self.definition_body(&head, &args, &env).ok()?;
                if !rest.is_empty() {
                    return None;
                }
                self.eval_path(body, &benv, depth + 1)
            }
        }
    }

    fn eval_nat(&self, e: ExprId, env: &Env, depth: u32) -> Option<u64> {
        if depth > MAX_DEPTH {
            return None;
        }
        let (e, env) = self.resolve(e, env);
        let t = self.db.terms();
        if let ExprView::Nat(NatValue::Small(n)) = t.expr_view(e) {
            return Some(n);
        }
        let (head, args) = self.head_args(e);
        let head = head?;
        let a = |i: usize| self.eval_nat(*args.get(i)?, &env, depth + 1);
        if let Some(v) = nat_op(&head, args.len(), &a) {
            return v;
        }
        // Anything else reduces first (definitions unfolded, recursors on constructors:
        // `Bool.toUInt64 c.iota`, `TransparencyMode.toUInt64 c.transparency`), stopping at the
        // operations `nat_op` computes.
        let stop = |n: &str| NAT_OPS.contains(&n) || BRANCHES.contains(&n);
        let (h, _, xs) = self.whnf(e, &env, &stop, depth + 1)?;
        match t.expr_view(h) {
            ExprView::Nat(NatValue::Small(n)) if xs.is_empty() => Some(n),
            ExprView::Const(c, _) => {
                let head = self.name(c);
                if let Some((b, benv)) = self.branch(&head, &xs, depth + 1) {
                    return self.eval_nat(b, &benv, depth + 1);
                }
                let a = |i: usize| {
                    let (x, xenv) = xs.get(i)?;
                    self.eval_nat(*x, xenv, depth + 1)
                };
                nat_op(&head, xs.len(), &a).flatten()
            }
            _ => None,
        }
    }

    /// The branch `head xs` takes when it is a conditional of [`BRANCHES`] whose condition
    /// evaluates: `ite c t e`, `dite c (fun h => t) (fun h => e)` (the proof bound to the
    /// condition, which computations erase), `cond b t e`.
    fn branch(&self, head: &str, xs: &[(ExprId, Env)], depth: u32) -> Option<(ExprId, Env)> {
        let pick = |c: bool, t: usize, e: usize| xs.get(if c { t } else { e }).cloned();
        match (head, xs.len()) {
            ("ite", 5) => pick(self.eval_prop(xs[1].0, &xs[1].1, depth)?, 3, 4),
            ("dite", 5) => {
                let (b, benv) = pick(self.eval_prop(xs[1].0, &xs[1].1, depth)?, 3, 4)?;
                let (b, benv) = self.resolve(b, &benv);
                match self.db.terms().expr_view(b) {
                    ExprView::Lam(_, _, body, _) => Some((body, benv.push(xs[1].0, &xs[1].1))),
                    _ => None,
                }
            }
            ("cond", 4) => pick(self.eval_bool(xs[1].0, &xs[1].1, depth)?, 2, 3),
            _ => None,
        }
    }

    /// The truth of the proposition `p` (in `env`), when it compares numbers [`TypeDb::eval_nat`]
    /// computes or Booleans [`TypeDb::eval_bool`] computes.
    fn eval_prop(&self, p: ExprId, env: &Env, depth: u32) -> Option<bool> {
        if depth > MAX_DEPTH {
            return None;
        }
        let (p, env) = self.resolve(p, env);
        let (head, args) = self.head_args(p);
        let n = |i: usize| self.eval_nat(*args.get(i)?, &env, depth + 1);
        let b = |i: usize| self.eval_bool(*args.get(i)?, &env, depth + 1);
        let q = |i: usize| self.eval_prop(*args.get(i)?, &env, depth + 1);
        match (head?.as_str(), args.len()) {
            ("LT.lt", 4) => Some(n(2)? < n(3)?),
            ("LE.le", 4) => Some(n(2)? <= n(3)?),
            ("GT.gt", 4) => Some(n(2)? > n(3)?),
            ("GE.ge", 4) => Some(n(2)? >= n(3)?),
            ("Eq", 3) => n(1)
                .zip(n(2))
                .map(|(x, y)| x == y)
                .or_else(|| Some(b(1)? == b(2)?)),
            ("Ne", 3) => n(1)
                .zip(n(2))
                .map(|(x, y)| x != y)
                .or_else(|| Some(b(1)? != b(2)?)),
            ("Not", 1) => Some(!q(0)?),
            ("And", 2) => Some(q(0)? && q(1)?),
            ("Or", 2) => Some(q(0)? || q(1)?),
            ("True", 0) => Some(true),
            ("False", 0) => Some(false),
            _ => None,
        }
    }

    /// The Boolean `e` (in `env`) reduces to: `true`, `false`, `decide p` of a proposition
    /// [`TypeDb::eval_prop`] decides, a conditional of [`BRANCHES`].
    fn eval_bool(&self, e: ExprId, env: &Env, depth: u32) -> Option<bool> {
        if depth > MAX_DEPTH {
            return None;
        }
        let stop = |n: &str| n == "Decidable.decide" || BRANCHES.contains(&n);
        let (h, _, xs) = self.whnf(e, env, &stop, depth + 1)?;
        let ExprView::Const(c, _) = self.db.terms().expr_view(h) else {
            return None;
        };
        let head = self.name(c);
        match (head.as_str(), xs.len()) {
            ("Bool.true", 0) => Some(true),
            ("Bool.false", 0) => Some(false),
            ("Decidable.decide", 2) => self.eval_prop(xs[0].0, &xs[0].1, depth + 1),
            _ => {
                let (b, benv) = self.branch(&head, &xs, depth + 1)?;
                self.eval_bool(b, &benv, depth + 1)
            }
        }
    }

    /// `e` (in `env`) reduced at its head: bound variables replaced, lambdas applied, `let`s
    /// entered, definitions unfolded, projections and recursors of non-recursive types on
    /// constructor applications reduced (iota), until a constructor, a literal, a constant
    /// `stop` names or one with nothing to unfold: the head and its arguments, each in its own
    /// environment.
    fn whnf(
        &self,
        e: ExprId,
        env: &Env,
        stop: &dyn Fn(&str) -> bool,
        depth: u32,
    ) -> Option<(ExprId, Env, Vec<(ExprId, Env)>)> {
        if depth > MAX_DEPTH {
            return None;
        }
        let t = self.db.terms();
        let (mut e, mut env) = (e, env.clone());
        // The pending arguments, innermost last: `args.pop()` is the next to apply.
        let mut args: Vec<(ExprId, Env)> = Vec::new();
        for _ in 0..WHNF_STEPS {
            match t.expr_view(e) {
                ExprView::MData(_, b) => e = b,
                ExprView::BVar(i) => (e, env) = env.get(i)?,
                ExprView::App(f, a) => {
                    args.push((a, env.clone()));
                    e = f;
                }
                ExprView::Lam(_, _, b, _) => match args.pop() {
                    Some((a, aenv)) => {
                        env = env.push(a, &aenv);
                        e = b;
                    }
                    None => break,
                },
                ExprView::Let(_, _, val, b, _) => {
                    env = env.push(val, &env);
                    e = b;
                }
                ExprView::Proj(_, idx, s) => {
                    let (h, _, xs) = self.whnf(s, &env, &|_| false, depth + 1)?;
                    let ExprView::Const(c, _) = t.expr_view(h) else {
                        return None;
                    };
                    let ind = self.ctor_type(&self.name(c))?;
                    let np = self.inductive(&ind)?.num_params as usize;
                    (e, env) = xs.get(np + idx as usize)?.clone();
                }
                ExprView::Const(c, _) => {
                    let name = self.name(c);
                    if stop(&name) {
                        break;
                    }
                    let rec = self.record(&name)?;
                    let r = self.db.consts()[rec as usize];
                    match r.kind {
                        slean_pack::format::const_kind::DEFN => {
                            (e, env) = (ExprId(r.value), Env::default());
                        }
                        slean_pack::format::const_kind::REC => {
                            // `T.rec params motive minors indices major extra…` of a
                            // non-recursive, non-mutual `T`.
                            let ind = self.inductive(name.strip_suffix(".rec")?)?;
                            if ind.is_rec {
                                return None;
                            }
                            let np = ind.num_params as usize;
                            let major = np + 1 + ind.ctors.len() + ind.num_indices as usize;
                            if args.len() <= major {
                                break;
                            }
                            let n = args.len();
                            let (m, menv) = args[n - 1 - major].clone();
                            let (h, _, xs) = self.whnf(m, &menv, &|_| false, depth + 1)?;
                            let ExprView::Const(c, _) = t.expr_view(h) else {
                                return None;
                            };
                            let i = ind.ctors.iter().position(|k| *k == self.name(c))?;
                            let minor = args[n - 1 - (np + 1 + i)].clone();
                            // The minor premise applied to the constructor's fields, then to the
                            // arguments past the major premise.
                            args.truncate(n - 1 - major);
                            args.extend(xs.into_iter().skip(np).rev());
                            (e, env) = minor;
                        }
                        _ => break,
                    }
                }
                _ => break,
            }
        }
        args.reverse();
        Some((e, env, args))
    }

    /// The inductive type of the constructor `c`, if `c` is one.
    fn ctor_type(&self, c: &str) -> Option<String> {
        let rec = self.record(c)?;
        if self.db.consts()[rec as usize].kind != slean_pack::format::const_kind::CTOR {
            return None;
        }
        match self.db.constant(rec).ok()? {
            slean_olean::decode::ConstantInfo::Ctor { induct, .. } => Some(self.name(induct)),
            _ => None,
        }
    }

    /// The constructors of `ind`'s view as its API names them: the runtime constructors (a
    /// computed-field type's `._impl` ones), duplicate names numbered as the view numbers them.
    fn api_ctors(&self, ind: &Inductive, generics: &[u32]) -> Vec<crate::abi::views::CtorView> {
        let runtime = self
            .inductive(&format!("{}._impl", ind.name))
            .map_or_else(|| ind.ctors.clone(), |i| i.ctors);
        let mut ctors: Vec<crate::abi::views::CtorView> = runtime
            .iter()
            .map(|c| self.ctor_view(ind, c, generics))
            .collect();
        let mut fns = FxHashSet::default();
        for (i, c) in ctors.iter_mut().enumerate() {
            if !fns.insert(c.ident.clone()) {
                c.ident = format!("{}_{i}", c.ident.trim_start_matches("r#"));
                fns.insert(c.ident.clone());
            }
        }
        ctors
    }
}

/// `ty` with the view's type parameters (`generics`) replaced by its arguments.
pub(crate) fn subst(ty: &RustTy, generics: &[u32], args: &[RustTy]) -> RustTy {
    let s = |t: &RustTy| Box::new(subst(t, generics, args));
    match ty {
        RustTy::Param(i) => generics
            .iter()
            .position(|g| g == i)
            .and_then(|k| args.get(k).cloned())
            .unwrap_or(RustTy::Obj),
        RustTy::Array(t) => RustTy::Array(s(t)),
        RustTy::List(t) => RustTy::List(s(t)),
        RustTy::Option(t) => RustTy::Option(s(t)),
        RustTy::Prod(a, b) => RustTy::Prod(s(a), s(b)),
        RustTy::View {
            path,
            args: a,
            trivial,
        } => RustTy::View {
            path: path.clone(),
            args: a.iter().map(|t| subst(t, generics, args)).collect(),
            trivial: *trivial,
        },
        t => t.clone(),
    }
}

/// The Rust type `want` spelled inside lean-types.
pub(crate) fn want_ty(want: &RustTy) -> String {
    fty(want, &[])
}

/// A number literal `n` of Rust type `want`.
fn lit_nat(n: u64, want: &RustTy, boxed: bool) -> Result<String, String> {
    let v = match want {
        RustTy::Nat => format!("lean_obj::Nat::from_u64({n})"),
        RustTy::Int => format!(
            "lean_obj::Int::from_i64({})",
            i64::try_from(n).map_err(|_| "a big integer")?
        ),
        RustTy::Scalar(s) => match s {
            Scalar::F64 | Scalar::F32 => return Err("a float literal".into()),
            _ => format!("{n}{}", s.rust()),
        },
        _ => return Err("a number literal of another type".into()),
    };
    Ok(box_if(v, want, boxed))
}

/// `v` boxed when it is a scalar stored in a container.
fn box_if(v: String, want: &RustTy, boxed: bool) -> String {
    if boxed
        && matches!(
            want,
            RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. }
        )
    {
        format!(
            "<crate::Boxed<{}> as crate::BoxedApi<_>>::new({v})",
            fty(want, &[])
        )
    } else {
        v
    }
}

/// The arithmetic [`TypeDb::eval_nat`] computes itself: [`TypeDb::whnf`] stops at them.
const NAT_OPS: &[&str] = &[
    "OfNat.ofNat",
    "Nat.zero",
    "Nat.succ",
    "HAdd.hAdd",
    "HSub.hSub",
    "HMul.hMul",
    "HDiv.hDiv",
    "HMod.hMod",
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.div",
    "Nat.nextPowerOfTwo",
    "HPow.hPow",
    "Nat.pow",
    "HShiftLeft.hShiftLeft",
    "HShiftRight.hShiftRight",
    "HOr.hOr",
    "HAnd.hAnd",
    "Nat.shiftLeft",
    "UInt8.toNat",
    "UInt16.toNat",
    "UInt32.toNat",
    "UInt64.toNat",
    "USize.toNat",
    "UInt8.ofNat",
    "UInt16.ofNat",
    "UInt32.ofNat",
    "UInt64.ofNat",
    "USize.ofNat",
    "UInt8.ofNatLT",
    "UInt16.ofNatLT",
    "UInt32.ofNatLT",
    "UInt64.ofNatLT",
    "USize.ofNatLT",
];

/// The conditionals [`TypeDb::eval_nat`] and [`TypeDb::eval_bool`] decide themselves (their
/// `Decidable` instances reduce through `Nat.ble` and other recursive definitions).
const BRANCHES: &[&str] = &["ite", "dite", "cond"];

/// [`TypeDb::whnf`]'s step budget.
const WHNF_STEPS: usize = 4096;

/// `head` applied to `n` arguments, when it is one of [`NAT_OPS`] at its arity, on the arguments
/// `a` evaluates: its value (`None` inside when an argument has none, or on overflow).
fn nat_op(head: &str, n: usize, a: &dyn Fn(usize) -> Option<u64>) -> Option<Option<u64>> {
    let sh = |i: usize| a(i).and_then(|x| u32::try_from(x).ok());
    Some(match (head, n) {
        ("OfNat.ofNat", 3) => a(1),
        ("Nat.zero", 0) => Some(0),
        ("Nat.succ", 1) => a(0).and_then(|x| x.checked_add(1)),
        ("HAdd.hAdd", 6) => a(4).zip(a(5)).and_then(|(x, y)| x.checked_add(y)),
        // Truncated on `Nat`, wrapped on fixed-width types: only the exact case is taken.
        ("HSub.hSub", 6) => a(4).zip(a(5)).and_then(|(x, y)| x.checked_sub(y)),
        ("HMul.hMul", 6) => a(4).zip(a(5)).and_then(|(x, y)| x.checked_mul(y)),
        ("HDiv.hDiv", 6) => a(4).zip(a(5)).and_then(|(x, y)| x.checked_div(y)),
        ("HMod.hMod", 6) => a(4).zip(a(5)).and_then(|(x, y)| x.checked_rem(y)),
        ("Nat.add", 2) => a(0).zip(a(1)).and_then(|(x, y)| x.checked_add(y)),
        ("Nat.sub", 2) => a(0).zip(a(1)).map(|(x, y)| x.saturating_sub(y)),
        ("Nat.mul", 2) => a(0).zip(a(1)).and_then(|(x, y)| x.checked_mul(y)),
        ("Nat.div", 2) => a(0).zip(a(1)).and_then(|(x, y)| x.checked_div(y)),
        ("Nat.nextPowerOfTwo", 1) => a(0).and_then(u64::checked_next_power_of_two),
        ("HPow.hPow", 6) => a(4).zip(sh(5)).and_then(|(x, y)| x.checked_pow(y)),
        ("Nat.pow", 2) => a(0).zip(sh(1)).and_then(|(x, y)| x.checked_pow(y)),
        ("HShiftLeft.hShiftLeft", 6) => a(4).zip(sh(5)).and_then(|(x, y)| x.checked_shl(y)),
        ("HShiftRight.hShiftRight", 6) => a(4).zip(sh(5)).and_then(|(x, y)| x.checked_shr(y)),
        ("HOr.hOr", 6) => a(4).zip(a(5)).map(|(x, y)| x | y),
        ("HAnd.hAnd", 6) => a(4).zip(a(5)).map(|(x, y)| x & y),
        ("Nat.shiftLeft", 2) => a(0).zip(sh(1)).and_then(|(x, y)| x.checked_shl(y)),
        (
            "UInt8.toNat" | "UInt16.toNat" | "UInt32.toNat" | "UInt64.toNat" | "USize.toNat"
            | "UInt8.ofNat" | "UInt16.ofNat" | "UInt32.ofNat" | "UInt64.ofNat" | "USize.ofNat"
            | "UInt8.ofNatLT" | "UInt16.ofNatLT" | "UInt32.ofNatLT" | "UInt64.ofNatLT"
            | "USize.ofNatLT",
            1 | 2,
        ) => a(0),
        // The structures a fixed-width number is: `⟨BitVec.ofFin ⟨n, h⟩⟩`.
        (
            "UInt8.ofBitVec" | "UInt16.ofBitVec" | "UInt32.ofBitVec" | "UInt64.ofBitVec"
            | "USize.ofBitVec",
            1,
        ) => a(0),
        ("BitVec.ofFin", 2) => a(1),
        ("Fin.mk", 3) => a(1),
        _ => return None,
    })
}

/// Types lean-types writes by hand (no generated view to build them through).
const BUILTIN: &[&str] = &[
    "Array",
    "List",
    "Option",
    "Prod",
    "Nat",
    "Int",
    "String",
    "Bool",
    "Char",
    "UInt8",
    "UInt16",
    "UInt32",
    "UInt64",
    "USize",
    "Float",
    "Float32",
    "Unit",
    "PUnit",
    "Thunk",
    "Task",
    "ByteArray",
    "FloatArray",
    "Float32Array",
];
