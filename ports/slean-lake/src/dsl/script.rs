//! Port of Lake's `Lake.DSL.Script` (`src/lake/Lake/DSL/Script.lean`): the `script` declaration,
//! expanded to a definition of its `ScriptFn`. Lake code is not under a heartbeat budget.
//!
//! A `scriptDecl` node holds `docComment?`, `attributes?`, the `script` keyword and a
//! `scriptDeclSpec`: the name, `simpleBinder?` and a `declValSimple` or `declValDo`.

#![forbid(unsafe_code)]

use super::decl_util::{
    expand_attrs_s, expand_ident_or_str_as_ident_s, expand_opt_simple_binder_s,
};
use super::quote::{self, Quot};
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, SyntaxApi};
use slean_base::names::NameLit;

lean_obj::import! {
    /// `Macro.throwErrorAt`
    pub(crate) fn macro_throw_error_at(r: &Syntax, msg: LString, ctx: &Obj, state: Obj) -> Obj = "l_Lean_Macro_throwErrorAt___redArg";
}

/// A `MacroM` context's fields: `methods`, `quotContext` (the main module), `currMacroScope`,
/// `currRecDepth`, `maxRecDepth`, `ref`.
pub(crate) struct MacroCtx<'a>(pub &'a Obj);

impl MacroCtx<'_> {
    pub fn field(&self, i: usize) -> &Obj {
        self.0.ctor().expect("a Macro.Context").field(i)
    }
    pub fn r#ref(&self) -> Syntax {
        Syntax::cast_ref(self.field(5)).clone()
    }
    /// A quotation under the context's reference.
    pub fn quot(&self) -> Quot {
        Quot::new(
            &self.r#ref(),
            Name::cast_ref(self.field(1)).clone(),
            Nat::cast_ref(self.field(2)).clone(),
        )
    }
    /// `withRef r`: the context with `replaceRef r ref` as its reference.
    pub fn with_ref(&self, r: &Syntax) -> Obj {
        let new_ref = slean_init::core_data::init::prelude::replace_ref(r, &self.r#ref());
        let mut c = self.0.clone();
        c.make_mut()
            .expect("a Macro.Context")
            .set(5, new_ref.into_obj());
        c
    }
}

/// A `MacroM` context.
pub type MacroContext = lean_types::init::prelude::Context;
/// A `MacroM` state.
pub type MacroState = lean_types::init::prelude::State;
/// A macro's result.
pub type MacroResult =
    lean_types::init::prelude::Result<lean_types::init::prelude::Exception, MacroState, Syntax>;

/// `EStateM.Result.ok a s`.
pub(crate) fn macro_ok(a: Syntax, s: Obj) -> Obj {
    Obj::new_ctor(0, [a.into_obj(), s], 0).finish()
}

/// An optional child: `none` for none, `Some(child)` for one, `None` for anything else.
pub(crate) fn opt_child(stx: &Syntax) -> Option<Option<Syntax>> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(stx) {
        Some(None)
    } else if matches_null(stx, 1) {
        Some(Some(quote::arg(stx, 0)))
    } else {
        None
    }
}

/// `stx.matchesNull n`.
pub(crate) fn matches_null(stx: &Syntax, n: usize) -> bool {
    quote::is_of_kind(stx, &lean_name!("null")) && quote::args(stx).len() == n
}

/// `$[$wds?:whereDecls]?` matched (see [`opt_child`]), the child a `whereDecls`.
pub(crate) fn opt_where_decls(stx: &Syntax) -> Option<Option<Syntax>> {
    match opt_child(stx)? {
        None => Some(None),
        Some(w) if quote::is_of_kind(&w, &lean_name!("Lean.Parser.Term.whereDecls")) => {
            Some(Some(w))
        }
        Some(_) => None,
    }
}

/// `$[$x?]?` in an output quotation: a null node with the optional child.
fn opt_node(q: &Quot, x: &Option<Syntax>) -> Syntax {
    q.null(x.iter().cloned().collect())
}

/// `` `(Term.attrInstance| «$attr») ``: a simple attribute named `attr` (written `«attr»`).
pub(crate) fn simple_attr(q: &Quot, attr: NameLit) -> Syntax {
    let empty = q.null(vec![]);
    let kind = q.node(
        &lean_name!("Lean.Parser.Term.attrKind"),
        vec![empty.clone()],
    );
    let id = q.ident(
        &format!("«{}»", attr.text()),
        &slean_lean::data::names::of(attr),
        {
            use lean_types::ListApi;
            lean_types::List::nil()
        },
    );
    let simple = q.node(&lean_name!("Lean.Parser.Attr.simple"), vec![id, empty]);
    q.node(
        &lean_name!("Lean.Parser.Term.attrInstance"),
        vec![kind, simple],
    )
}

/// `@[$attrs,*]`.
pub(crate) fn attributes(q: &Quot, attrs: &[Syntax]) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Term.attributes"),
        vec![
            q.atom("@["),
            q.null(quote::sep_array(",", attrs)),
            q.atom("]"),
        ],
    )
}

/// `$id` as a `declId` (`mkNode ``declId #[id, mkNullNode]`).
pub(crate) fn decl_id(id: Syntax) -> Syntax {
    quote::mk_node(
        &lean_name!("Lean.Parser.Command.declId"),
        vec![id, quote::mk_null_node(vec![])],
    )
}

/// `Termination.suffix` with no hints.
pub(crate) fn no_termination(q: &Quot) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Termination.suffix"),
        vec![q.null(vec![]), q.null(vec![])],
    )
}

/// `:= $val $[$wds?:whereDecls]?` (`declValSimple`).
pub(crate) fn decl_val_simple(q: &Quot, val: Syntax, wds: &Option<Syntax>) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Command.declValSimple"),
        vec![q.atom(":="), val, no_termination(q), opt_node(q, wds)],
    )
}

/// `` `(ScriptFn) ``: the type, preresolved to `Lake.ScriptFn`.
fn script_fn_ident(q: &Quot) -> Syntax {
    q.ident(
        "ScriptFn",
        &lean_name!("ScriptFn"),
        quote::decl(name!("Lake.ScriptFn")),
    )
}

/// `_private.Lake.DSL.Script.0.Lake.DSL.expandScriptDecl` (`@[builtin_macro scriptDecl]`): a
/// `do` script as a `:= do` one; a `:=` script as `def $id : ScriptFn := fun $args => $defn`
/// with the `script` attribute.
#[lean_obj::builtin_macro(
    "Lake.DSL.scriptDecl",
    decl = "_private.Lake.DSL.Script.0.Lake.DSL.expandScriptDecl",
    lean_src = "Lake/DSL/Script.lean:22"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Script.0.Lake.DSL.expandScriptDecl", boxed)]
pub fn expand_script_decl(stx: Syntax, ctx: &MacroContext, state: MacroState) -> MacroResult {
    MacroResult::from_obj(expand_script_decl_s(stx, ctx.as_obj(), state.into_obj()))
}

/// [`expand_script_decl`] on `MacroM` objects.
fn expand_script_decl_s(stx: Syntax, ctx: &Obj, state: Obj) -> Obj {
    let fail = |state: Obj| {
        macro_throw_error_at(
            &stx,
            LString::new("ill-formed script declaration"),
            ctx,
            state,
        )
    };
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.scriptDecl")) {
        return fail(state);
    }
    let Some(doc) = opt_child(&quote::arg(&stx, 0)) else {
        return fail(state);
    };
    let Some(attrs) = opt_child(&quote::arg(&stx, 1)) else {
        return fail(state);
    };
    let spec = quote::arg(&stx, 3);
    if !quote::is_of_kind(&spec, &lean_name!("Lake.DSL.scriptDeclSpec")) {
        return fail(state);
    }
    let kw = quote::arg(&stx, 2);
    let script_name = quote::arg(&spec, 0);
    let Some(args) = opt_child(&quote::arg(&spec, 1)) else {
        return fail(state);
    };
    let v = quote::arg(&spec, 2);
    let mctx = MacroCtx(ctx);
    if quote::is_of_kind(&v, &lean_name!("Lake.DSL.declValDo")) {
        // `($[$doc?]? $[$attrs?]? script%$kw $name $[$args?]? do $seq $[$wds?:whereDecls]?)`
        let d = quote::arg(&v, 0);
        if !quote::is_of_kind(&d, &lean_name!("Lean.Parser.Term.do")) {
            return fail(state);
        }
        let seq = quote::arg(&d, 1);
        let Some(wds) = opt_where_decls(&quote::arg(&v, 1)) else {
            return fail(state);
        };
        let q = mctx.quot();
        // `script%$kw`: the keyword with the canonical info of `kw`.
        let script_kw = Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(&kw, true),
            LString::new("script"),
        );
        let body = q.node(&lean_name!("Lean.Parser.Term.do"), vec![q.atom("do"), seq]);
        let spec = q.node(
            &lean_name!("Lake.DSL.scriptDeclSpec"),
            vec![
                script_name,
                opt_node(&q, &args),
                decl_val_simple(&q, body, &wds),
            ],
        );
        let out = q.node(
            &lean_name!("Lake.DSL.scriptDecl"),
            vec![opt_node(&q, &doc), opt_node(&q, &attrs), script_kw, spec],
        );
        return macro_ok(out, state);
    }
    if !quote::is_of_kind(&v, &lean_name!("Lean.Parser.Command.declValSimple")) {
        return fail(state);
    }
    // `($[$doc?]? $[$attrs?]? script%$kw $name $[$args?]? := $defn $[$wds?:whereDecls]?)`
    let suffix = quote::arg(&v, 2);
    if !quote::is_of_kind(&suffix, &lean_name!("Lean.Parser.Termination.suffix"))
        || !matches_null(&quote::arg(&suffix, 0), 0)
        || !matches_null(&quote::arg(&suffix, 1), 0)
    {
        return fail(state);
    }
    let defn = quote::arg(&v, 1);
    let Some(wds) = opt_where_decls(&quote::arg(&v, 3)) else {
        return fail(state);
    };
    // `withRef kw`
    let ctx2 = mctx.with_ref(&kw);
    let r = expand_opt_simple_binder_s(lean_opt(args), &ctx2, state);
    let rc = r.ctor().expect("an EStateM.Result");
    if rc.tag() != 0 {
        return r;
    }
    let args = Syntax::cast_ref(rc.field(0)).clone();
    let state = rc.field(1).clone();
    let id = expand_ident_or_str_as_ident_s(script_name);
    let q = MacroCtx(&ctx2).quot();
    let mut all_attrs = vec![simple_attr(&q, name!("script"))];
    all_attrs.extend(expand_attrs_s(lean_opt(attrs)).iter().cloned());
    // `($[$doc?]? @[$attrs,*] def $id : ScriptFn := fun $args => $defn $[$wds?:whereDecls]?)`
    let empty = q.null(vec![]);
    let mods = q.node(
        &lean_name!("Lean.Parser.Command.declModifiers"),
        vec![
            opt_node(&q, &doc),
            q.null(vec![attributes(&q, &all_attrs)]),
            empty.clone(),
            empty.clone(),
            empty.clone(),
            empty.clone(),
            empty.clone(),
        ],
    );
    let type_spec = q.node(
        &lean_name!("Lean.Parser.Term.typeSpec"),
        vec![q.atom(":"), script_fn_ident(&q)],
    );
    let sig = q.node(
        &lean_name!("Lean.Parser.Command.optDeclSig"),
        vec![empty.clone(), q.null(vec![type_spec])],
    );
    let basic_fun = q.node(
        &lean_name!("Lean.Parser.Term.basicFun"),
        vec![q.null(vec![args]), empty.clone(), q.atom("=>"), defn],
    );
    let fun = q.node(
        &lean_name!("Lean.Parser.Term.fun"),
        vec![q.atom("fun"), basic_fun],
    );
    let def = q.node(
        &lean_name!("Lean.Parser.Command.definition"),
        vec![
            q.atom("def"),
            decl_id(id),
            sig,
            decl_val_simple(&q, fun, &wds),
            empty,
        ],
    );
    let out = q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![mods, def],
    );
    macro_ok(out, state)
}

/// A Rust option as a Lean one.
pub(crate) fn lean_opt(x: Option<Syntax>) -> lean_types::Option<Syntax> {
    use lean_types::containers::OptionApi;
    match x {
        Some(s) => lean_types::Option::some(s),
        None => lean_types::Option::none(),
    }
}
