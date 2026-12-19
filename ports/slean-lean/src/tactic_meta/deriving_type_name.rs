//! Port of Lean v4.36.0's `src/Lean/Elab/Deriving/TypeName.lean` (Copyright (c) 2022 Microsoft
//! Corporation, Apache 2.0; author Gabriel Ebner): the `TypeName` deriving handler and its
//! `initialize registerDerivingHandler ``TypeName deriveTypeNameInstance` block.

use crate::elab::quot::{Quot, name, null_kind, quote_name};
use lean_obj::LArray;
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi as _, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::{List, ListApi as _};

mod compiled {
    lean_obj::import! {
        /// `deriveTypeNameInstance : Array Name → CommandElabM Bool` as a closure (its Rust port).
        pub pap fn derive_type_name_instance() -> lean_obj::closure::Closure =
            "l___private_Lean_Elab_Deriving_TypeName_0__Lean_Elab_deriveTypeNameInstance___boxed" / 4;
    }
}

fn cmd(k: &str) -> Name {
    name(&["Lean", "Parser", "Command", k])
}

fn term(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

/// The quotation
/// ```lean
/// unsafe def instImpl : TypeName @$(mkCIdent declName) := .mk _ $(quote declName)
/// @[implemented_by instImpl] opaque inst : TypeName @$(mkCIdent declName)
/// instance : TypeName @$(mkCIdent declName) := inst
/// ```
/// as its compiled code builds it (shared subterms included).
fn type_name_commands(q: &Quot, decl_name: &Name) -> Syntax {
    let null = || q.null(Vec::new());
    // `TypeName @C` and its type specification
    let type_name = q.ident_pre(
        "TypeName",
        name(&["TypeName"]),
        vec![
            Preresolved::decl(name(&["TypeName"]), List::nil()),
            Preresolved::namespace(name(&["TypeName"])),
        ],
    );
    let c = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_c_ident(decl_name.clone()).into_obj(),
    );
    let explicit = q.node(term("explicit"), vec![q.atom("@"), c]);
    let app = q.node(term("app"), vec![type_name, q.null(vec![explicit])]);
    let type_spec = q.node(term("typeSpec"), vec![q.atom(":"), app]);
    let termination = q.node(
        name(&["Lean", "Parser", "Termination", "suffix"]),
        vec![null(), null()],
    );
    let assign = q.atom(":=");
    let inst_impl = q.ident("instImpl");
    // unsafe def instImpl : TypeName @C := .mk _ `C
    let modifiers_unsafe = q.node(
        cmd("declModifiers"),
        vec![
            null(),
            null(),
            null(),
            null(),
            null(),
            q.null(vec![q.node(cmd("unsafe"), vec![q.atom("unsafe")])]),
            null(),
        ],
    );
    let mk = q.node(term("dotIdent"), vec![q.atom("."), q.ident("mk")]);
    let hole = q.node(term("hole"), vec![q.atom("_")]);
    let body = q.node(
        term("app"),
        vec![mk, q.null(vec![hole, quote_name(decl_name)])],
    );
    let def = q.node(
        cmd("definition"),
        vec![
            q.atom("def"),
            q.node(cmd("declId"), vec![inst_impl.clone(), null()]),
            q.node(
                cmd("optDeclSig"),
                vec![null(), q.null(vec![type_spec.clone()])],
            ),
            q.node(
                cmd("declValSimple"),
                vec![assign.clone(), body, termination.clone(), null()],
            ),
            null(),
        ],
    );
    let cmd1 = q.node(cmd("declaration"), vec![modifiers_unsafe, def]);
    // @[implemented_by instImpl] opaque inst : TypeName @C
    let attr_kind = q.node(term("attrKind"), vec![null()]);
    let simple = q.node(
        name(&["Lean", "Parser", "Attr", "simple"]),
        vec![q.ident("implemented_by"), q.null(vec![inst_impl])],
    );
    let attr_instance = q.node(term("attrInstance"), vec![attr_kind.clone(), simple]);
    let attributes = q.node(
        term("attributes"),
        vec![q.atom("@["), q.null(vec![attr_instance]), q.atom("]")],
    );
    let modifiers_attrs = q.node(
        cmd("declModifiers"),
        vec![
            null(),
            q.null(vec![attributes]),
            null(),
            null(),
            null(),
            null(),
            null(),
        ],
    );
    let inst = q.ident("inst");
    let decl_sig = q.node(cmd("declSig"), vec![null(), type_spec]);
    let opaque = q.node(
        cmd("opaque"),
        vec![
            q.atom("opaque"),
            q.node(cmd("declId"), vec![inst.clone(), null()]),
            decl_sig.clone(),
            null(),
        ],
    );
    let cmd2 = q.node(cmd("declaration"), vec![modifiers_attrs, opaque]);
    // instance : TypeName @C := inst
    let modifiers = q.node(cmd("declModifiers"), (0..7).map(|_| null()).collect());
    let instance = q.node(
        cmd("instance"),
        vec![
            attr_kind,
            q.atom("instance"),
            null(),
            null(),
            decl_sig,
            q.node(
                cmd("declValSimple"),
                vec![assign, inst, termination, null()],
            ),
        ],
    );
    let cmd3 = q.node(cmd("declaration"), vec![modifiers, instance]);
    q.node(null_kind(), vec![cmd1, cmd2, cmd3])
}

/// `getConstInfo n` at `CommandElabM`.
fn get_const_info(
    m: &mut CommandM<'_>,
    n: &Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::command::StateApi as _;
    let env = m.with_state(|s| s.env().clone());
    match crate::env::environment::find_q(env, n.clone(), false)
        .get()
        .cloned()
    {
        Some(info) => Ok(info),
        None => crate::elab::log::throw_unknown_constant(m, n),
    }
}

/// `deriveTypeNameInstance declNames` (private): for each declaration, which must have no
/// universe level parameters, the `TypeName` instance commands above elaborated, the quotation
/// in a fresh macro scope, all with `warn.classDefReducibility` off (`withScope`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.TypeName.0.Lean.Elab.deriveTypeNameInstance",
    boxed
)]
pub fn derive_type_name_instance(
    m: &mut CommandM<'_>,
    decl_names: &LArray<Name>,
) -> Result<bool, Exception> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    for decl_name in decl_names.iter() {
        let cinfo = get_const_info(m, decl_name)?;
        if !crate::data::vocab::declaration::level_params(&cinfo).is_nil() {
            let msg = MessageData::compose(
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new(" has universe level parameters"),
                ),
            );
            return crate::elab::command::throw_error(m, msg);
        }
        // `withScope (fun scope => { scope with opts := scope.opts.setBool
        // `warn.classDefReducibility false })`
        let scopes = m.with_state(|s| s.scopes().clone());
        if let Some(h) = scopes.iter().next().cloned() {
            let opts = crate::data::data::options::set_bool(
                h.opts().clone(),
                name(&["warn", "classDefReducibility"]),
                false,
            );
            let mut v: Vec<_> = scopes.iter().cloned().collect();
            v[0] = h.with_opts(opts);
            let updated = List::from_vec(v);
            m.state().update(|s| s.with_scopes(updated));
        }
        let r = (|| {
            // `withFreshMacroScope `(…)`
            let fresh = m.with_state(|s| s.next_macro_scope().clone());
            let next = fresh.add(&lean_obj::Nat::from_u64(1));
            m.state().update(|s| s.with_next_macro_scope(next));
            let q = {
                use lean_types::OptionApi as _;
                let ctx = m.ctx();
                let main_module = match ctx.quot_context_q().get() {
                    Some(n) => n.clone(),
                    None => m.with_state(|s| crate::env::environment::main_module(s.env())),
                };
                Quot::new(m.ctx().r#ref(), main_module, fresh)
            };
            let stx = type_name_commands(&q, decl_name);
            crate::elab::command::elab_command(m, stx)
        })();
        if !scopes.is_nil() {
            m.state().update(|s| s.with_scopes(scopes));
        }
        r?;
    }
    Ok(true)
}

/// `initialize registerDerivingHandler ``TypeName deriveTypeNameInstance`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.TypeName.0.Lean.Elab.initFn._@.Lean.Elab.Deriving.TypeName.4279947348._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_register_type_name_handler() -> Result<(), lean_types::init::system::io_error::Error>
{
    use lean_obj::Value as _;
    crate::tactic::elab::deriving::basic::register_deriving_handler(
        crate::core::rt::names::name(&["TypeName"]),
        compiled::derive_type_name_instance().into_obj(),
    )
}
