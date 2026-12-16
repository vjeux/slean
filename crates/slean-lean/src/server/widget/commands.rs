//! Port of `Lean.Widget.Commands` (`src/Lean/Widget/Commands.lean`): the `show_panel_widgets`
//! and `#widget` commands. The quotations are built as their compiled code builds them, in
//! `TermElabM`'s quotation context; the specializations compiled code makes of `liftMacroM`,
//! `throwError` and `addPanelWidgetGlobal`/`Scoped` at `TermElabM` are called as compiled.

use crate::elab::quot::{Quot, name as qn};
use crate::meta::basic::MetaOps as _;
use crate::server::widget::user_widget as uw;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::monad::{CommandM, TermM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

type R<T> = Result<T, Exception>;

/// `liftMacroM (toAttributeKind attr)` in `TermElabM`: `global` (0) without a kind, `scoped` (2;
/// in the root namespace the macro's error, thrown at its reference) or `local` (1).
fn attribute_kind_term(m: &mut TermM<'_>, attr: &Syntax) -> R<u8> {
    let k0 = crate::elab::quot::arg(attr, 0);
    if crate::elab::quot::is_none(&k0) {
        return Ok(0);
    }
    if !kind_is(&crate::elab::quot::arg(&k0, 0), &term("scoped")) {
        return Ok(1);
    }
    use crate::core::rt::trace::TraceM as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ctx = m.inner().inner().ctx();
    if ctx.to_cold().curr_namespace() == &Name::anonymous() {
        // `throwErrorAt ref msg` with the macro's `ref`, the current one (so `withRef` keeps it).
        let r = ctx.r#ref().clone();
        let mm = m.inner_mut();
        let msg = crate::data::vocab::message_format::string_to_message_data_port(
            lean_obj::LString::new("Scoped attributes must be used inside namespaces"),
        );
        let msg = mm.add_message_context(msg)?;
        return Err(Exception::error(r, msg));
    }
    Ok(2)
}

fn term(k: &str) -> Name {
    qn(&["Lean", "Parser", "Term", k])
}

fn widget(k: &str) -> Name {
    qn(&["Lean", "Widget", k])
}

fn unsupported() -> Exception {
    crate::elab::exception::unsupported_syntax_exception()
}

fn kind_is(stx: &Syntax, k: &Name) -> bool {
    crate::elab::quot::is_of_kind(stx, k)
}

/// The namespaces open at the module's quotations (their `hygieneInfo`).
const OPENS: &[&[&str]] = &[&["Lean", "Widget"], &["Lean", "Elab"], &["Lean", "Meta"]];

/// `ToModule.toModule $mod`, quoted.
fn to_module_app(q: &Quot, md: Syntax) -> Syntax {
    let f = q.global(
        "ToModule.toModule",
        qn(&["Lean", "Widget", "ToModule", "toModule"]),
    );
    q.node(term("app"), vec![f, q.null(vec![md])])
}

/// `mkConst n`.
fn mk_const(n: Name) -> Expr {
    crate::data::vocab::expr::mk_const(n, List::nil())
}

/// `elabWidgetInstanceSpecAux mod props`: `{ id := $(quote mod.getId), javascriptHash :=
/// (ToModule.toModule $mod).javascriptHash, props := Server.RpcEncodable.rpcEncode $props }`
/// elaborated as a `WidgetInstance`.
pub fn elab_widget_instance_spec_aux(m: &mut TermM<'_>, md: TSyntax, props: TSyntax) -> R<Expr> {
    let q = crate::elab::syntax::term_quot(m);
    let md = Syntax::from_obj(md.into_obj());
    let props = Syntax::from_obj(props.into_obj());
    let field = |lval: Syntax, val: Syntax| {
        let lval = q.node(term("structInstLVal"), vec![lval, q.null(vec![])]);
        let def = q.node(
            term("structInstFieldDef"),
            vec![q.atom(":="), q.null(vec![]), val],
        );
        q.node(
            term("structInstField"),
            vec![lval, q.null(vec![q.null(vec![]), q.null(vec![]), def])],
        )
    };
    let id_val = crate::elab::quot::quote_name(&crate::elab::quot::get_id(&md));
    let id = field(q.global("id", qn(&["id"])), id_val);
    let hash_ident = q.ident("javascriptHash");
    let hash_val = q.node(
        term("proj"),
        vec![
            q.paren(OPENS, to_module_app(&q, md)),
            q.atom("."),
            hash_ident.clone(),
        ],
    );
    let hash = field(hash_ident, hash_val);
    let encode = q.global(
        "Server.RpcEncodable.rpcEncode",
        qn(&["Lean", "Server", "RpcEncodable", "rpcEncode"]),
    );
    let props_val = q.node(term("app"), vec![encode, q.null(vec![props])]);
    let props_field = field(q.ident("props"), props_val);
    let fields = q.node(
        term("structInstFields"),
        vec![q.null(vec![id, q.null(vec![]), hash, q.null(vec![]), props_field])],
    );
    let stx = q.node(
        term("structInst"),
        vec![
            q.atom("{"),
            q.null(vec![]),
            fields,
            q.node(term("optEllipsis"), vec![q.null(vec![])]),
            q.null(vec![]),
            q.atom("}"),
        ],
    );
    let expected = LOption::some(mk_const(widget("WidgetInstance")));
    crate::elab::term::term_elab_m::elab_term(m, stx, expected, true, true)
}

/// `Lean.Widget.elabWidgetInstanceSpec`: `$mod` (with props ``(Json.mkObj [])) or `$mod with
/// $props`.
pub fn elab_widget_instance_spec(m: &mut TermM<'_>, stx: TSyntax) -> R<Expr> {
    let stx = Syntax::from_obj(stx.into_obj());
    if !kind_is(&stx, &widget("widgetInstanceSpec")) {
        return Err(unsupported());
    }
    let md = crate::elab::quot::arg(&stx, 0);
    if !kind_is(&md, &qn(&["ident"])) {
        return Err(unsupported());
    }
    let rest = crate::elab::quot::arg(&stx, 1);
    let props = if crate::elab::quot::matches_null(&rest, 0) {
        let q = crate::elab::syntax::term_quot(m);
        let mk_obj = q.global("Json.mkObj", qn(&["Lean", "Json", "mkObj"]));
        let list = q.node(
            qn(&["term[_]"]),
            vec![q.atom("["), q.null(vec![]), q.atom("]")],
        );
        q.node(term("app"), vec![mk_obj, q.null(vec![list])])
    } else if crate::elab::quot::matches_null(&rest, 2) {
        crate::elab::quot::arg(&rest, 1)
    } else {
        return Err(unsupported());
    };
    elab_widget_instance_spec_aux(
        m,
        TSyntax::from_obj(md.into_obj()),
        TSyntax::from_obj(props.into_obj()),
    )
}

/// `liftTermElabM x` for a `TermElabM Unit` action.
fn lift_term_elab_m(
    m: &mut CommandM<'_>,
    f: impl Fn(&mut TermM<'_>) -> R<()> + Send + Sync + 'static,
) -> R<()> {
    let action = crate::server::support::closure_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |m, _| f(m).map(|()| Obj::boxed(0)).map_err(Value::into_obj),
    );
    crate::elab::command::lift_term_elab_m(m, action.into_obj()).map(|_| ())
}

/// One `showWidgetSpec` of `show_panel_widgets`.
fn show_widget_spec(m: &mut TermM<'_>, w: &Syntax) -> R<()> {
    if !kind_is(w, &widget("showWidgetSpec")) {
        return Err(unsupported());
    }
    let s = crate::elab::quot::arg(w, 0);
    if kind_is(&s, &widget("eraseWidgetSpec")) {
        // `- $mod:ident`.
        let md = crate::elab::quot::arg(&s, 1);
        if !kind_is(&md, &qn(&["ident"])) {
            return Err(unsupported());
        }
        let q = crate::elab::syntax::term_quot(m);
        let stx = to_module_app(&q, md);
        let expected = LOption::some(mk_const(widget("Module")));
        let e = crate::elab::term::term_elab_m::elab_term(m, stx, expected, true, true)?;
        let module =
            crate::server::widget::user_widget::exports::eval_module_unsafe(m.inner_mut(), e)?;
        use lean_types::lean::widget::types::ModuleApi as _;
        let h = module.javascript_hash();
        // TermElabM's `modifyEnv` is MetaM's: it also clears the Meta cache.
        crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
            uw::modify_panel_widgets_state(env, uw::erase_fn(h).into_obj())
        });
        return Ok(());
    }
    if !kind_is(&s, &widget("addWidgetSpec")) {
        return Err(unsupported());
    }
    // `$attr:attrKind $spec:widgetInstanceSpec`.
    let attr = crate::elab::quot::arg(&s, 0);
    if !kind_is(&attr, &term("attrKind")) {
        return Err(unsupported());
    }
    let spec = crate::elab::quot::arg(&s, 1);
    if !kind_is(&spec, &widget("widgetInstanceSpec")) {
        return Err(unsupported());
    }
    let kind = attribute_kind_term(m, &attr)?;
    let wi_expr = elab_widget_instance_spec(m, TSyntax::from_obj(spec.into_obj()))?;
    let wi = crate::server::widget::user_widget::exports::eval_widget_instance_unsafe(
        m.inner_mut(),
        wi_expr.clone(),
    )?;
    use lean_types::lean::widget::types::WidgetInstanceApi as _;
    // `AttributeKind`: global 0, local 1, scoped 2.
    if kind == 1 {
        crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
            uw::modify_panel_widgets_state(env, uw::add_local_fn(wi).into_obj())
        });
        return Ok(());
    }
    let h = wi.javascript_hash();
    let base =
        slean_init::core_data::init::prelude::name_append(wi.id().clone(), qn(&["_instance"]));
    let name = crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut().inner_mut(), base)?;
    let wi_expr = m.inner_mut().instantiate_mvars(wi_expr);
    if crate::data::vocab::expr::has_mvar(&wi_expr) {
        let msg = MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new("failed to compile expression, it contains metavariables"),
            ),
            crate::data::vocab::message_format::indent_expr_port(wi_expr.clone()),
        );
        return crate::elab::log::term_throw_error(m, msg);
    }
    {
        use lean_types::lean::declaration::{
            ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionSafety,
            DefinitionVal, DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _,
        };
        let cval = ConstantVal::mk(
            name.clone(),
            List::nil(),
            mk_const(widget("WidgetInstance")),
        );
        let dval = DefinitionVal::mk(
            cval,
            wi_expr,
            ReducibilityHints::opaque(),
            DefinitionSafety::Safe,
            List::cons(name.clone(), List::nil()),
        );
        crate::env::add_decl::add_and_compile(
            m.inner_mut().inner_mut(),
            Declaration::defn_decl(dval),
            true,
            false,
        )?;
    }
    // `addPanelWidgetGlobal`/`addPanelWidgetScoped h name`: `panelWidgetsExt.add (h, name) kind`.
    let ns = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        m.inner().inner().ctx().to_cold().curr_namespace().clone()
    };
    crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
        uw::add_panel_widget_env(env, h, name, kind, ns)
    });
    Ok(())
}

/// `Lean.Widget.elabShowPanelWidgetsCmd`: `show_panel_widgets [$ws,*]`, each spec in order.
pub fn elab_show_panel_widgets_cmd(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    if !kind_is(&stx, &widget("showPanelWidgetsCmd")) {
        return Err(unsupported());
    }
    // `ws.getElems`: the separated array's elements, every other argument.
    let ws: Vec<Syntax> = crate::elab::quot::args(&crate::elab::quot::arg(&stx, 2))
        .into_iter()
        .step_by(2)
        .collect();
    let ws = lean_obj::Shared::new(LArray::from_vec(ws));
    lift_term_elab_m(m, move |m| {
        for w in ws.get().iter() {
            show_widget_spec(m, w)?;
        }
        Ok(())
    })
}

/// `Lean.Widget.elabWidgetCmd`: `#widget $s`, the instance saved as panel widget info at the
/// command.
pub fn elab_widget_cmd(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    if !kind_is(&stx, &widget("widgetCmd")) {
        return Err(unsupported());
    }
    let s = crate::elab::quot::arg(&stx, 1);
    let caps = lean_obj::Shared::new(lean_types::Prod::<Syntax, Syntax>::new(s, stx));
    lean_calls_free_lift(m, caps)
}

fn lean_calls_free_lift(
    m: &mut CommandM<'_>,
    caps: lean_obj::Shared<lean_types::Prod<Syntax, Syntax>>,
) -> R<()> {
    lift_term_elab_m(m, move |m| {
        let (s, stx) = (caps.get().fst().clone(), caps.get().snd().clone());
        let wi = elab_widget_instance_spec(m, TSyntax::from_obj(s.into_obj()))?;
        let wi = crate::server::widget::user_widget::exports::eval_widget_instance_unsafe(
            m.inner_mut(),
            wi,
        )?;
        use lean_types::lean::widget::types::WidgetInstanceApi as _;
        uw::save_panel_widget_info(
            m.inner_mut().inner_mut(),
            wi.javascript_hash(),
            wi.props().clone(),
            stx,
        )
    })
}

fn _unused(_: Nat) {}
