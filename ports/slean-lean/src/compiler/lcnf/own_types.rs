//! Types that follow from what a value is. In code that never runs a hypothesis can give a value another type (`h ▸ x`), and `unsafeCast`
//! can anywhere. Such code is right where it stands, and nowhere else.

use crate::compiler::lcnf::basic::FKey;
use crate::compiler::lcnf::copies::{Writer, tagged};
use crate::compiler::lcnf::types::{caught, is_any, is_erased};
use crate::data::vocab::expr2::head_beta;
use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, ArgView, CasesApi as _, Code, CodeDecl, CodeDeclView, CodeView, Decl,
    DeclApi as _, DeclValueView, FunDeclApi as _, LetDecl, LetDeclApi as _, LetValueView, Param,
    ParamApi as _, Purity, SignatureApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashSet;

type Res<T> = Result<T, Exception>;

/// The places in `d`'s code, whose variables are declared, where a type that it says doesn't follow from its values: what says it, what
/// makes the values, and the two types, as `w` writes them, which has written `d`. Without any, the code is right for each call with the
/// same values, whatever hypothesis the call that it was made for has given one of them another type by.
pub(crate) fn places(m: &mut CompilerM<'_>, d: &Decl, w: &Writer) -> Res<Vec<Expr>> {
    let mut places = Places::default();
    let sig = d.to_signature();
    if let DeclValueView::Code { code } = d.value().view() {
        places.fun(m, None, sig.r#type(), sig.params(), code)?;
    }
    let written = |(what, xs, ty, own): Place| {
        let xs = xs.iter().map(|x| w.made_by(x));
        let own = own.map_or_else(|| tagged("unknown", []), |own| w.ty(&own));
        let parts: Vec<Expr> = xs.chain([w.ty(&ty), own]).collect();
        tagged(what, parts)
    };
    Ok(places.found.into_iter().map(written).collect())
}

/// Whether the types of the declarations `decls`, whose variables are declared, follow from their values. What a function among them says
/// inside, of its own variables alone, doesn't count: a key has that code whole, so it's the same for each call with the key.
pub(crate) fn follow_from_their_values(m: &mut CompilerM<'_>, decls: &[CodeDecl]) -> Res<bool> {
    let name = |d: &CodeDecl| match d.view() {
        CodeDeclView::Let { decl } => FKey(decl.fvar_id().clone()),
        CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => FKey(decl.fvar_id().clone()),
        _ => unreachable!("impure code"),
    };
    let mut places = Places {
        only_of: Some(decls.iter().map(name).collect()),
        ..Places::default()
    };
    for d in decls {
        match d.view() {
            CodeDeclView::Let { decl } => places.r#let(m, decl)?,
            CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => {
                let x = Some(decl.fvar_id());
                places.fun(m, x, decl.r#type(), decl.params(), decl.value())?;
            }
            _ => unreachable!("impure code"),
        }
    }
    Ok(places.found.is_empty())
}

/// The variable that a type was asked of, if one was.
type By<'a> = Option<&'a FVarId>;

/// The variable whose type `code` has.
fn result(code: &Code) -> Option<FVarId> {
    let mut code = code;
    loop {
        code = match code.view() {
            CodeView::Let { k, .. } | CodeView::Fun { k, .. } | CodeView::Jp { k, .. } => k,
            CodeView::Return { fvar_id } | CodeView::Jmp { fvar_id, .. } => {
                return Some(fvar_id.clone());
            }
            _ => return None,
        };
    }
}

/// `what` says a type of the variables, and another one follows from them, or none that's known here.
type Place = (&'static str, Vec<FVarId>, Expr, Option<Expr>);

#[derive(Default)]
struct Places {
    found: Vec<Place>,
    /// If it's there, a place counts only if the type of one of these variables is in it.
    only_of: Option<FxHashSet<FKey>>,
}

impl Places {
    /// Whether what's said of one of `xs` can count. If not, there's no need to ask for its type.
    fn counts<'a>(&self, xs: impl IntoIterator<Item = &'a FVarId>) -> bool {
        let Some(of) = &self.only_of else {
            return true;
        };
        xs.into_iter().any(|x| of.contains(&FKey(x.clone())))
    }

    /// `by`: another variable whose type makes this one a place.
    fn add(
        &mut self,
        what: &'static str,
        xs: &[&FVarId],
        by: By<'_>,
        ty: &Expr,
        own: Option<Expr>,
    ) {
        // (a key doesn't say which type a `match` gives)
        if what != "alternative" && !self.counts(xs.iter().copied().chain(by)) {
            return;
        }
        let xs = xs.iter().map(|&x| x.clone()).collect();
        self.found.push((what, xs, ty.clone(), own));
    }

    /// `what` says that `xs` have the type `ty`, and `own` follows from them, if anything does.
    fn holds(
        &mut self,
        what: &'static str,
        xs: &[&FVarId],
        by: By<'_>,
        ty: &Expr,
        own: Option<Expr>,
    ) {
        if !own.as_ref().is_some_and(|own| follows(ty, own)) {
            self.add(what, xs, by, ty, own);
        }
    }

    /// `fun params => code`, the function `x` if it has a name, with the type `ty`.
    fn fun(
        &mut self,
        m: &mut CompilerM<'_>,
        x: Option<&FVarId>,
        ty: &Expr,
        params: &LArray<Param>,
        code: &Code,
    ) -> Res<()> {
        use crate::compiler::lcnf::infer_type::{code_infer_type, mk_forall_params};
        let by = result(code);
        if self.counts(x.into_iter().chain(&by)) {
            let own = match known(code_infer_type(m, code))? {
                Some(gives) => Some(mk_forall_params(m, params, gives)?),
                None => None,
            };
            self.holds("function", x.as_slice(), by.as_ref(), ty, own);
        }
        self.code(m, code)
    }

    fn code(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<()> {
        use crate::compiler::lcnf::infer_type::code_infer_type;
        let mut code = code;
        loop {
            code = match code.view() {
                CodeView::Let { decl, k } => {
                    self.r#let(m, decl)?;
                    k
                }
                CodeView::Fun { decl, k, .. } | CodeView::Jp { decl, k } => {
                    let x = Some(decl.fvar_id());
                    self.fun(m, x, decl.r#type(), decl.params(), decl.value())?;
                    k
                }
                CodeView::Jmp { fvar_id, args } => {
                    let ty = type_of(m, fvar_id)?;
                    return self.applied(m, fvar_id, None, ty, args);
                }
                CodeView::Return { .. } | CodeView::Unreach { .. } => return Ok(()),
                CodeView::Cases { cases } => {
                    let discr = cases.discr();
                    let of = type_of(m, discr)?;
                    if !is_of(&of, cases.type_name()) {
                        self.add(
                            "match",
                            &[discr],
                            None,
                            cases.result_type(),
                            Some(of.clone()),
                        );
                    }
                    for alt in cases.alts().iter() {
                        if let AltView::Alt {
                            ctor_name, params, ..
                        } = alt.view()
                        {
                            self.fields(m, discr, &of, ctor_name, params)?;
                        }
                        let code = crate::compiler::lcnf::basic::alt_code(alt);
                        let own = known(code_infer_type(m, code))?;
                        let by = result(code);
                        self.holds(
                            "alternative",
                            &[discr],
                            by.as_ref(),
                            cases.result_type(),
                            own,
                        );
                        self.code(m, code)?;
                    }
                    return Ok(());
                }
                _ => unreachable!("impure code"),
            };
        }
    }

    /// The variables that an alternative gives to `ctor`'s fields, of a value with the type `of`.
    fn fields(
        &mut self,
        m: &mut CompilerM<'_>,
        discr: &FVarId,
        of: &Expr,
        ctor: &Name,
        params: &LArray<Param>,
    ) -> Res<()> {
        if !self.counts(
            [discr]
                .into_iter()
                .chain(params.iter().map(|p| p.fvar_id())),
        ) {
            return Ok(());
        }
        let ty = crate::compiler::lcnf::infer_type::infer_const_type(m, ctor, &List::nil())?;
        let given = crate::data::vocab::expr::get_app_args(head_beta(of.clone()));
        let args = given
            .iter()
            .map(|a| Arg::r#type(a.clone()))
            .chain(params.iter().map(|p| Arg::fvar(p.fvar_id().clone())));
        let args = LArray::from_vec(args.collect());
        self.applied(m, discr, None, ty, &args)
    }

    fn r#let(&mut self, m: &mut CompilerM<'_>, decl: &LetDecl) -> Res<()> {
        use crate::compiler::lcnf::infer_type::{infer_const_type, let_value_infer_type};
        let (x, value) = (decl.fvar_id(), decl.value());
        let by = match value.view() {
            LetValueView::Fvar { fvar_id, .. } => Some(fvar_id),
            LetValueView::Proj { r#struct, .. } => Some(r#struct),
            _ => None,
        };
        let it_counts = self.counts([x].into_iter().chain(by));
        if it_counts {
            let own = known(let_value_infer_type(m, value))?;
            self.holds("value", &[x], by, decl.r#type(), own);
        }
        let given = match value.view() {
            LetValueView::Const { args, .. } | LetValueView::Fvar { args, .. } => args.as_slice(),
            _ => &[],
        };
        let variables = given.iter().filter_map(|a| match a.view() {
            ArgView::Fvar { fvar_id } => Some(fvar_id),
            _ => None,
        });
        if !it_counts && !self.counts(variables) {
            return Ok(());
        }
        match value.view() {
            LetValueView::Const {
                decl_name,
                us,
                args,
            } => match known(infer_const_type(m, decl_name, us))? {
                Some(ty) => self.applied(m, x, None, ty, args),
                None => {
                    self.add("constant", &[x], None, decl.r#type(), None);
                    Ok(())
                }
            },
            LetValueView::Fvar { fvar_id, args } => {
                let ty = type_of(m, fvar_id)?;
                self.applied(m, x, by, ty, args)
            }
            LetValueView::Proj {
                type_name,
                r#struct,
                ..
            } => {
                let of = type_of(m, r#struct)?;
                if !is_of(&of, type_name) {
                    self.add("projection", &[x], by, decl.r#type(), Some(of));
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// `args` for a function with the type `ty`, whose call is `x`; `f`: the function, if it's a variable.
    fn applied(
        &mut self,
        m: &mut CompilerM<'_>,
        x: &FVarId,
        f: By<'_>,
        mut ty: Expr,
        args: &LArray<Arg>,
    ) -> Res<()> {
        for arg in args.iter() {
            ty = head_beta(ty);
            let ExprView::ForallE {
                binder_type, body, ..
            } = ty.view()
            else {
                self.add("no function", &[x], f, &ty, None);
                return Ok(());
            };
            if let ArgView::Fvar { fvar_id } = arg.view() {
                let own = type_of(m, fvar_id)?;
                self.holds("argument", &[x, fvar_id], f, binder_type, Some(own));
            }
            let arg = crate::compiler::lcnf::basic::arg_to_expr(Purity::Pure, arg.clone());
            ty = slean_leanobj::instantiate::instantiate1(body, &arg);
        }
        Ok(())
    }
}

/// A type that Lean's inference gives. None where it fails: here one doesn't see all of a type that another module keeps to itself.
fn known(ty: Res<Expr>) -> Res<Option<Expr>> {
    match ty {
        Ok(ty) => Ok(Some(ty)),
        Err(e) if caught(&e) => Ok(None),
        Err(e) => Err(e),
    }
}

fn type_of(m: &mut CompilerM<'_>, x: &FVarId) -> Res<Expr> {
    crate::compiler::lcnf::compiler_m_ports::get_type(m, x)
}

/// Whether `ty` is the type `name`, applied.
fn is_of(ty: &Expr, name: &Name) -> bool {
    let ty = head_beta(ty.clone());
    let f = crate::data::vocab::expr::get_app_fn(&ty);
    matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == name)
}

/// Whether `ty` is `Char`, or `UInt32`, which that is in compiled code: Lean's compiler writes a character's number down as either.
pub(crate) fn is_character(ty: &Name) -> bool {
    matches!(ty.to_string().as_str(), "Char" | "UInt32")
}

/// Whether `ty`, which a program says, follows from the type `own` that the value has by itself: they're one type, or `ty` says less of
/// it, `lcAny` in the place of a type. Where it says more, or something else, that comes from a hypothesis. (Universes say nothing of a
/// value: a constructor's type has its parameters for them here.)
fn follows(ty: &Expr, own: &Expr) -> bool {
    use crate::compiler::lcnf::infer_type::eqv_types;
    if eqv_types(ty, own) {
        return true;
    }
    let (ty, own) = (head_beta(ty.clone()), head_beta(own.clone()));
    match (ty.view(), own.view()) {
        _ if is_any(&ty) => !is_erased(&own),
        (ExprView::Const { decl_name: a, .. }, ExprView::Const { decl_name: b, .. }) => {
            a == b || is_character(a) && is_character(b)
        }
        (ExprView::Sort { .. }, ExprView::Sort { .. }) => true,
        (ExprView::App { r#fn: f, arg: a }, ExprView::App { r#fn: g, arg: b }) => {
            follows(a, b) && follows(f, g)
        }
        (
            ExprView::ForallE {
                binder_type: takes,
                body: gives,
                ..
            },
            ExprView::ForallE {
                binder_type: takes_too,
                body: gives_too,
                ..
            },
        ) => follows(takes_too, takes) && follows(gives, gives_too),
        _ => false,
    }
}
