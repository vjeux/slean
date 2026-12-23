//! Port of Lake's `Lake.Util.Binder` (`src/lake/Lake/Util/Binder.lean`): binder syntax views
//! (`BinderSyntaxView`), read from binder syntax and turned back into bracketed binders, function
//! binders, dependent arrows and named arguments. The `binder` parser and
//! the derived `Repr`/`Inhabited` instances stay the original's. Lake code is not under a
//! heartbeat budget.
//!
//! Layout: a `BinderSyntaxView` holds `ref`, `id`, `type`, `modifier?`, then the `info` byte
//! (`BinderInfo`: 0 `default`, 1 `implicit`, 2 `strictImplicit`, 3 `instImplicit`).

#![forbid(unsafe_code)]

use crate::dsl::quote::{self, Quot};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Syntax, TSyntax};
use slean_base::names::NameLit;

lean_obj::import! {
    /// `Lean.mkAtomFrom`
    fn mk_atom_from(src: &Syntax, val: LString, canonical: u8) -> Syntax = "l_Lean_mkAtomFrom";
    /// `Macro.throwErrorAt`
    fn macro_throw_error_at(r: &Syntax, msg: LString, ctx: &Obj, state: Obj) -> Obj = "l_Lean_Macro_throwErrorAt___redArg";
    /// `Macro.throwUnsupported`
    fn macro_throw_unsupported(state: Obj) -> Obj = "l_Lean_Macro_throwUnsupported___redArg";
}

fn ts(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn sx(t: TSyntax) -> Syntax {
    Syntax::from_obj(t.into_obj())
}

/// `EStateM.Result.ok a s`.
fn ok(a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(0, [a, s], 0).finish()
}

/// A quotation of `Unhygienic.run` under `withRef r`.
fn unhygienic_at(r: &Syntax) -> Quot {
    Quot::new(r, lean_name!("UnhygienicMain"), Nat::from_u64(1))
}

/// `Lake.mkHoleFrom ref`: `_`, its atom from `ref`.
#[lean_obj::lean_export("Lake.mkHoleFrom", boxed)]
pub fn mk_hole_from(r: &Syntax) -> TSyntax {
    let atom = mk_atom_from(r, LString::new("_"), 0);
    ts(quote::mk_node(
        &lean_name!("Lean.Parser.Term.hole"),
        vec![atom],
    ))
}

/// `Lake.expandOptType ref optType`: the type of `(: type)?`, else a hole.
#[lean_obj::lean_export("Lake.expandOptType", boxed)]
pub fn expand_opt_type(r: &Syntax, opt_type: &Syntax) -> TSyntax {
    if slean_init::core_data::init::meta::defs::syntax_is_none(opt_type) {
        mk_hole_from(r)
    } else {
        ts(quote::arg(&quote::arg(opt_type, 0), 1))
    }
}

/// `Lake.getBinderIds ids` (`MacroM`): the identifiers or holes of `ids`.
#[lean_obj::lean_export("Lake.getBinderIds", boxed)]
pub fn get_binder_ids(
    ids: &Syntax,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult<LArray<TSyntax>> {
    MacroResult::from_obj(get_binder_ids_s(ids, ctx.as_obj(), state.into_obj()))
}

/// [`get_binder_ids`] on `MacroM` objects.
fn get_binder_ids_s(ids: &Syntax, ctx: &Obj, state: Obj) -> Obj {
    let mut out = Vec::new();
    for id in quote::args(ids) {
        if quote::is_of_kind(&id, &lean_name!("ident"))
            || quote::is_of_kind(&id, &lean_name!("Lean.Parser.Term.hole"))
        {
            out.push(ts(id));
        } else {
            return macro_throw_error_at(
                &id,
                LString::new("identifier or `_` expected"),
                ctx,
                state,
            );
        }
    }
    ok(LArray::from_vec(out).into_obj(), state)
}

/// `Lake.expandBinderIdent stx` (`MacroM`): `x` for a hole, else the identifier.
#[lean_obj::lean_export("Lake.expandBinderIdent", boxed)]
pub fn expand_binder_ident(
    stx: Syntax,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult<TSyntax> {
    MacroResult::from_obj(expand_binder_ident_s(stx, ctx.as_obj(), state.into_obj()))
}

/// [`expand_binder_ident`] on `MacroM` objects.
fn expand_binder_ident_s(stx: Syntax, ctx: &Obj, state: Obj) -> Obj {
    if quote::is_of_kind(&stx, &lean_name!("Lean.Parser.Term.hole")) {
        // `(x)`
        let q = crate::dsl::script::MacroCtx(ctx).quot();
        let x = q.ident("x", &lean_name!("x"), {
            use lean_types::ListApi;
            lean_types::List::nil()
        });
        return ok(x.into_obj(), state);
    }
    ok(stx.into_obj(), state)
}

/// `Lake.expandOptIdent stx`: the identifier of `ident?`, else a hole.
#[lean_obj::lean_export("Lake.expandOptIdent", boxed)]
pub fn expand_opt_ident(stx: &Syntax) -> TSyntax {
    if slean_init::core_data::init::meta::defs::syntax_is_none(stx) {
        mk_hole_from(stx)
    } else {
        ts(quote::arg(stx, 0))
    }
}

/// `Lake.expandBinderType ref stx`: the type of `binderType`, else a hole.
#[lean_obj::lean_export("Lake.expandBinderType", boxed)]
pub fn expand_binder_type(r: &Syntax, stx: &Syntax) -> TSyntax {
    if quote::args(stx).is_empty() {
        mk_hole_from(r)
    } else {
        ts(quote::arg(stx, 1))
    }
}

/// `Lake.expandBinderModifier optBinderModifier`: the binder's default or tactic, if any.
#[lean_obj::lean_export("Lake.expandBinderModifier", boxed)]
pub fn expand_binder_modifier(opt: &Syntax) -> lean_types::Option<TSyntax> {
    use lean_types::containers::OptionApi;
    match quote::get_optional(opt) {
        Some(m) => lean_types::Option::some(ts(m)),
        None => lean_types::Option::none(),
    }
}

/// A `BinderSyntaxView`.
fn view(r: &Syntax, id: Obj, ty: TSyntax, info: u8, modifier: Obj) -> Obj {
    Obj::new_ctor(0, [r.clone().into_obj(), id, ty.into_obj(), modifier], 1)
        .u8(0, info)
        .finish()
}

/// `Lake.expandBinderCore binders stx` (`MacroM`): `binders` with the views of `stx`'s binders.
#[lean_obj::lean_export("Lake.expandBinderCore", boxed)]
pub fn expand_binder_core(
    binders: LArray<Obj>,
    stx: Syntax,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult<LArray<Obj>> {
    MacroResult::from_obj(expand_binder_core_s(
        binders,
        stx,
        ctx.as_obj(),
        state.into_obj(),
    ))
}

/// [`expand_binder_core`] on `MacroM` objects.
fn expand_binder_core_s(binders: LArray<Obj>, stx: Syntax, ctx: &Obj, state: Obj) -> Obj {
    let binders = binders;
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let none = Obj::boxed(0);
    if slean_init::core_data::init::prelude::syntax_is_ident(&stx)
        || k == lean_name!("Lean.Parser.Term.hole")
    {
        let r = expand_binder_ident_s(stx.clone(), ctx, state);
        let rc = r.ctor().expect("an EStateM.Result");
        if rc.tag() != 0 {
            return r;
        }
        let (id, state) = (rc.field(0).clone(), rc.field(1).clone());
        let binders = binders.push(view(&stx, id, mk_hole_from(&stx), 0, none));
        return ok(binders.into_obj(), state);
    }
    let group = |info: u8, modifier: Obj, binders: LArray<Obj>| -> Obj {
        let r = get_binder_ids_s(&quote::arg(&stx, 1), ctx, state.clone());
        let rc = r.ctor().expect("an EStateM.Result");
        if rc.tag() != 0 {
            return r;
        }
        let ids = LArray::<TSyntax>::cast_ref(rc.field(0)).clone();
        let mut state = rc.field(1).clone();
        let ty = quote::arg(&stx, 2);
        let mut binders = binders;
        for id in ids.iter() {
            let id = Syntax::cast_ref(id.as_obj()).clone();
            let r = expand_binder_ident_s(id.clone(), ctx, state);
            let rc = r.ctor().expect("an EStateM.Result");
            if rc.tag() != 0 {
                return r;
            }
            let x = rc.field(0).clone();
            state = rc.field(1).clone();
            binders = binders.push(view(
                &stx,
                x,
                expand_binder_type(&id, &ty),
                info,
                modifier.clone(),
            ));
        }
        ok(binders.into_obj(), state)
    };
    if k == lean_name!("Lean.Parser.Term.explicitBinder") {
        let modifier = expand_binder_modifier(&quote::arg(&stx, 3)).into_obj();
        return group(0, modifier, binders);
    }
    if k == lean_name!("Lean.Parser.Term.implicitBinder") {
        return group(1, none, binders);
    }
    if k == lean_name!("Lean.Parser.Term.strictImplicitBinder") {
        return group(2, none, binders);
    }
    if k == lean_name!("Lean.Parser.Term.instBinder") {
        let id = expand_opt_ident(&quote::arg(&stx, 1));
        let ty = quote::arg(&stx, 2);
        let r = expand_binder_ident_s(sx(id), ctx, state);
        let rc = r.ctor().expect("an EStateM.Result");
        if rc.tag() != 0 {
            return r;
        }
        let (x, state) = (rc.field(0).clone(), rc.field(1).clone());
        let binders = binders.push(view(&stx, x, ts(ty), 3, none));
        return ok(binders.into_obj(), state);
    }
    macro_throw_unsupported(state)
}

/// `Lake.expandBinder stx` (`MacroM`): the views of `stx`'s binders.
#[lean_obj::lean_export("Lake.expandBinder", boxed)]
pub fn expand_binder(
    stx: Syntax,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult<LArray<Obj>> {
    expand_binder_core(LArray::new(), stx, ctx, state)
}

/// `Lake.expandBinders stxs` (`MacroM`): the views of the binders of each of `stxs`.
#[lean_obj::lean_export("Lake.expandBinders", boxed)]
pub fn expand_binders(
    stxs: &LArray<Syntax>,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult<LArray<Obj>> {
    MacroResult::from_obj(expand_binders_s(stxs, ctx.as_obj(), state.into_obj()))
}

/// [`expand_binders`] on `MacroM` objects.
fn expand_binders_s(stxs: &LArray<Syntax>, ctx: &Obj, state: Obj) -> Obj {
    let mut binders = LArray::<Obj>::new();
    let mut state = state;
    for stx in stxs.iter() {
        let r = expand_binder_core_s(binders, stx.clone(), ctx, state);
        let rc = r.ctor().expect("an EStateM.Result");
        if rc.tag() != 0 {
            return r;
        }
        binders = LArray::<Obj>::cast_ref(rc.field(0)).clone();
        state = rc.field(1).clone();
    }
    ok(binders.into_obj(), state)
}

fn field(o: &Obj, i: usize) -> Syntax {
    Syntax::cast_ref(o.ctor().expect("a BinderSyntaxView").field(i)).clone()
}

/// `{$id : $type}`-style binder: `open id : type close` under `kind`.
fn bracketed(q: &Quot, kind: NameLit, open: &str, close: &str, id: Syntax, ty: Syntax) -> Syntax {
    q.node(
        &slean_lean::data::names::of(kind),
        vec![
            q.atom(open),
            q.null(vec![id]),
            q.null(vec![q.atom(":"), ty]),
            q.atom(close),
        ],
    )
}

/// `Lake.BinderSyntaxView.mkBinder`: the view as a bracketed binder.
#[lean_obj::lean_export("Lake.BinderSyntaxView.mkBinder")]
pub fn binder_syntax_view_mk_binder(v: Obj) -> TSyntax {
    let c = v.ctor().expect("a BinderSyntaxView");
    let r = field(&v, 0);
    let (id, ty) = (field(&v, 1), field(&v, 2));
    let q = unhygienic_at(&r);
    let stx = match c.u8(0) {
        0 => {
            // `(bracketedBinder| ($id : $type $[$modifier?]?))`
            let modifier: Vec<Syntax> = {
                use lean_types::containers::OptionApi;
                lean_types::Option::<Syntax>::cast_ref(c.field(3))
                    .get()
                    .cloned()
                    .into_iter()
                    .collect()
            };
            q.node(
                &lean_name!("Lean.Parser.Term.explicitBinder"),
                vec![
                    q.atom("("),
                    q.null(vec![id]),
                    q.null(vec![q.atom(":"), ty]),
                    q.null(modifier),
                    q.atom(")"),
                ],
            )
        }
        1 => bracketed(
            &q,
            name!("Lean.Parser.Term.implicitBinder"),
            "{",
            "}",
            id,
            ty,
        ),
        2 => bracketed(
            &q,
            name!("Lean.Parser.Term.strictImplicitBinder"),
            "⦃",
            "⦄",
            id,
            ty,
        ),
        _ => q.node(
            &lean_name!("Lean.Parser.Term.instBinder"),
            vec![q.atom("["), q.null(vec![id, q.atom(":")]), ty, q.atom("]")],
        ),
    };
    ts(stx)
}

/// `Lake.BinderSyntaxView.mkDepArrow res self`: `$(self.mkBinder) → $res`.
#[lean_obj::lean_export("Lake.BinderSyntaxView.mkDepArrow")]
pub fn binder_syntax_view_mk_dep_arrow(res: TSyntax, v: Obj) -> TSyntax {
    let q = unhygienic_at(&field(&v, 0));
    let binder = sx(binder_syntax_view_mk_binder(v));
    ts(q.node(
        &lean_name!("Lean.Parser.Term.depArrow"),
        vec![binder, q.atom("→"), sx(res)],
    ))
}

/// `Lake.mkDepArrow binders res`: `res` under the dependent arrows of `binders`.
#[lean_obj::lean_export("Lake.mkDepArrow", boxed)]
pub fn mk_dep_arrow(binders: &LArray<Obj>, res: TSyntax) -> TSyntax {
    binders
        .iter()
        .fold(res, |r, v| binder_syntax_view_mk_dep_arrow(r, v.clone()))
}

/// `Lake.BinderSyntaxView.mkFunBinder`: the view as a function binder.
#[lean_obj::lean_export("Lake.BinderSyntaxView.mkFunBinder")]
pub fn binder_syntax_view_mk_fun_binder(v: Obj) -> TSyntax {
    let c = v.ctor().expect("a BinderSyntaxView");
    let r = field(&v, 0);
    let (id, ty) = (field(&v, 1), field(&v, 2));
    let q = unhygienic_at(&r);
    let stx = match c.u8(0) {
        0 => {
            // `(Term.funBinder| ($id : $type))`: a type ascription.
            let lparen = q.node(
                &lean_name!("Lean.Parser.Term.hygienicLParen"),
                vec![
                    q.atom("("),
                    q.hygiene_info(&[
                        name!("Lake.BinderSyntaxView"),
                        name!("Lean.Parser"),
                        name!("Lean"),
                    ]),
                ],
            );
            q.node(
                &lean_name!("Lean.Parser.Term.typeAscription"),
                vec![lparen, id, q.atom(":"), q.null(vec![ty]), q.atom(")")],
            )
        }
        1 => bracketed(
            &q,
            name!("Lean.Parser.Term.implicitBinder"),
            "{",
            "}",
            id,
            ty,
        ),
        2 => bracketed(
            &q,
            name!("Lean.Parser.Term.strictImplicitBinder"),
            "⦃",
            "⦄",
            id,
            ty,
        ),
        _ => q.node(
            &lean_name!("Lean.Parser.Term.instBinder"),
            vec![q.atom("["), q.null(vec![id, q.atom(":")]), ty, q.atom("]")],
        ),
    };
    ts(stx)
}

/// `Lake.BinderSyntaxView.mkArgument`: `($id := $id)`.
#[lean_obj::lean_export("Lake.BinderSyntaxView.mkArgument")]
pub fn binder_syntax_view_mk_argument(v: Obj) -> TSyntax {
    let q = unhygienic_at(&field(&v, 0));
    let id = field(&v, 1);
    ts(q.node(
        &lean_name!("Lean.Parser.Term.namedArgument"),
        vec![q.atom("("), id.clone(), q.atom(":="), id, q.atom(")")],
    ))
}

type MacroContext = lean_types::init::prelude::Context;
type MacroState = lean_types::init::prelude::State;
type MacroResult<T> =
    lean_types::init::prelude::Result<lean_types::lean::exception::Exception, MacroState, T>;

// ----- The `Coe` instances between binder syntax kinds (each `coe s := ⟨s.raw⟩`)

lean_obj::import! {
    pap fn coe_raw_pap() -> lean_obj::closure::Closure = "l_Lake_instCoeTermArgument___lam__0___boxed" / 1;
    pap fn coe_raw_binder_pap() -> lean_obj::closure::Closure = "l_Lake_instCoeBinderIdentBinder___lam__0___boxed" / 1;
}

/// `Lake.instCoeTermArgument._lam_0 s`: `⟨s.raw⟩`, the syntax itself.
#[lean_obj::lean_export("Lake.instCoeTermArgument._lam_0", boxed)]
pub fn inst_coe_term_argument_lam_0(s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

/// `Lake.instCoeBinderIdentBinder._lam_0 stx`: `⟨stx.raw⟩`, the syntax itself.
#[lean_obj::lean_export("Lake.instCoeBinderIdentBinder._lam_0", boxed)]
pub fn inst_coe_binder_ident_binder_lam_0(s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

/// The `Coe` instances whose `coe` is `instCoeTermArgument._lam_0` (`Term`/`Ellipsis`/
/// `NamedArgument` to `Argument`, `Hole` to `Term`/`BinderIdent`, `Ident` to `BinderIdent`,
/// `BinderIdent` to `FunBinder`).
pub fn inst_coe_raw() -> lean_obj::Obj {
    use lean_obj::Value as _;
    coe_raw_pap().into_obj()
}

/// The `Coe` instances whose `coe` is `instCoeBinderIdentBinder._lam_0` (`BinderIdent`/
/// `BracketedBinder` to `Binder`, `Binder` to `DeclBinder`, `DepArrow` to `Term`).
pub fn inst_coe_raw_binder() -> lean_obj::Obj {
    use lean_obj::Value as _;
    coe_raw_binder_pap().into_obj()
}

/// `Lake.instCoeTermArgument`.
#[lean_obj::lean_export("Lake.instCoeTermArgument", module = "Lake.Util.Binder")]
pub fn inst_coe_term_argument() -> lean_obj::Obj {
    inst_coe_raw()
}
/// `Lake.instCoeEllipsisArgument`.
#[lean_obj::lean_export("Lake.instCoeEllipsisArgument", module = "Lake.Util.Binder")]
pub fn inst_coe_ellipsis_argument() -> lean_obj::Obj {
    inst_coe_raw()
}
/// `Lake.instCoeNamedArgumentArgument`.
#[lean_obj::lean_export("Lake.instCoeNamedArgumentArgument", module = "Lake.Util.Binder")]
pub fn inst_coe_named_argument_argument() -> lean_obj::Obj {
    inst_coe_raw()
}
/// `Lake.instCoeHoleTerm`.
#[lean_obj::lean_export("Lake.instCoeHoleTerm", module = "Lake.Util.Binder")]
pub fn inst_coe_hole_term() -> lean_obj::Obj {
    inst_coe_raw()
}
/// `Lake.instCoeHoleBinderIdent`.
#[lean_obj::lean_export("Lake.instCoeHoleBinderIdent", module = "Lake.Util.Binder")]
pub fn inst_coe_hole_binder_ident() -> lean_obj::Obj {
    inst_coe_raw()
}
/// `Lake.instCoeIdentBinderIdent`.
#[lean_obj::lean_export("Lake.instCoeIdentBinderIdent", module = "Lake.Util.Binder")]
pub fn inst_coe_ident_binder_ident() -> lean_obj::Obj {
    inst_coe_raw()
}
/// `Lake.instCoeBinderIdentFunBinder`.
#[lean_obj::lean_export("Lake.instCoeBinderIdentFunBinder", module = "Lake.Util.Binder")]
pub fn inst_coe_binder_ident_fun_binder() -> lean_obj::Obj {
    inst_coe_raw()
}
/// `Lake.instCoeBinderIdentBinder`.
#[lean_obj::lean_export("Lake.instCoeBinderIdentBinder", module = "Lake.Util.Binder")]
pub fn inst_coe_binder_ident_binder() -> lean_obj::Obj {
    inst_coe_raw_binder()
}
/// `Lake.instCoeBracketedBinderBinder`.
#[lean_obj::lean_export("Lake.instCoeBracketedBinderBinder", module = "Lake.Util.Binder")]
pub fn inst_coe_bracketed_binder_binder() -> lean_obj::Obj {
    inst_coe_raw_binder()
}
/// `Lake.instCoeBinderDeclBinder`.
#[lean_obj::lean_export("Lake.instCoeBinderDeclBinder", module = "Lake.Util.Binder")]
pub fn inst_coe_binder_decl_binder() -> lean_obj::Obj {
    inst_coe_raw_binder()
}
/// `Lake.instCoeDepArrowTerm`.
#[lean_obj::lean_export("Lake.instCoeDepArrowTerm", module = "Lake.Util.Binder")]
pub fn inst_coe_dep_arrow_term() -> lean_obj::Obj {
    inst_coe_raw_binder()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    lean_obj::import! {
        fn f_l_lean_parser_orelse(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_orelse";
        fn f_l_lean_parser_term_bracketedbinder(a0: u8) -> lean_obj::Obj = "l_Lean_Parser_Term_bracketedBinder";
    }
    lean_obj::global! {
        pub static G_L_LEAN_PARSER_TERM_BINDERIDENT: lean_obj::Obj = "l_Lean_Parser_Term_binderIdent";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.binder", module = "Lake.Util.Binder")] pub c_l_lake_binder "Lake.binder" = {
        let v1_x_1 = 0u8;
        let v2_x_1 = f_l_lean_parser_term_bracketedbinder(v1_x_1);
        let v2_x_2 = G_L_LEAN_PARSER_TERM_BINDERIDENT.get().clone();
        f_l_lean_parser_orelse(v2_x_2.clone(), v2_x_1.clone())
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "binder/derived.rs"]
pub mod derived;
