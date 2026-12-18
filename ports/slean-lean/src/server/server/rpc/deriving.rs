//! Port of Lean v4.37.0's `src/Lean/Server/Rpc/Deriving.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the `RpcEncodable` deriving handler. The commands it elaborates are built as the
//! handler's syntax quotations build them (`crate::elab::quot`): every node, atom and identifier
//! at `SourceInfo.fromRef` of the current reference, identifiers with the current macro scope and
//! the preresolved names the quotations recorded (kinds, atoms and preresolutions read off the
//! compiled closed constants).

use crate::elab::quot::Quot;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, Syntax, TSyntax};
use lean_types::lean::declaration::{ConstantValApi, InductiveVal, InductiveValApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, ListApi};

use crate::server::support::name;

type Result<T> = core::result::Result<T, Exception>;

/// `Lean.Server.RpcEncodable.isOptField n`: whether the field's name ends in `?`.
#[lean_obj::lean_export("Lean.Server.RpcEncodable.isOptField", boxed)]
pub fn is_opt_field(n: Name) -> bool {
    slean_init::core_data::init::data::to_string::name::name_to_string(n, true)
        .as_str()
        .ends_with('?')
}

/// The quotation context of the term elaborator: `SourceInfo.fromRef (← getRef)`, the main
/// module (`quotContext`) and the current macro scope.
fn quot(m: &mut TermM<'_>) -> Quot {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ctx = m.inner().inner().ctx();
    let cold = ctx.to_cold();
    Quot::new(
        ctx.r#ref(),
        cold.quot_context().clone(),
        cold.curr_macro_scope().clone(),
    )
}

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

fn decl(parts: &[&str]) -> Preresolved {
    Preresolved::decl(name(parts), List::nil())
}

fn ns(parts: &[&str]) -> Preresolved {
    Preresolved::namespace(name(parts))
}

/// The namespaces open where the quotations are written (`hygieneInfo`'s preresolution).
fn open_namespaces() -> Vec<Preresolved> {
    vec![
        ns(&["Lean", "Server", "RpcEncodable"]),
        ns(&["Lean", "Parser", "Term"]),
        ns(&["Lean", "Elab", "Term"]),
        ns(&["Lean", "Meta", "Command"]),
        ns(&["Lean", "Elab", "Command"]),
        ns(&["Lean", "Elab"]),
        ns(&["Lean", "Meta"]),
    ]
}

fn command(k: &str) -> Name {
    name(&["Lean", "Parser", "Command", k])
}

fn term(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

/// `Json` as the quotations write it.
fn json_ident(q: &Quot) -> Syntax {
    q.ident_pre(
        "Json",
        name(&["Json"]),
        vec![decl(&["Lean", "Json"]), ns(&["Lean", "Json"])],
    )
}

/// `(<lval> := ← <value>)` as a `structInstField`.
fn struct_inst_field_nested(q: &Quot, lval: Syntax, value: Syntax) -> Syntax {
    let n0 = || q.null(vec![]);
    q.node(
        term("structInstField"),
        vec![
            q.node(term("structInstLVal"), vec![lval, n0()]),
            q.null(vec![
                n0(),
                n0(),
                q.node(
                    term("structInstFieldDef"),
                    vec![
                        q.atom(":="),
                        n0(),
                        q.node(
                            term("nestedAction"),
                            vec![q.atom("←"), q.node(term("doExpr"), vec![value])],
                        ),
                    ],
                ),
            ]),
        ],
    )
}

/// `a.<fid>`.
fn proj_a(q: &Quot, fid: &Syntax) -> Syntax {
    q.node(term("proj"), vec![q.ident("a"), q.atom("."), fid.clone()])
}

/// `rpcEncode` or `rpcDecode` as the quotations write them.
fn rpc_fn_ident(q: &Quot, f: &str) -> Syntax {
    q.ident_pre(
        f,
        name(&[f]),
        vec![decl(&["Lean", "Server", "RpcEncodable", f])],
    )
}

/// `$fid:ident := ← (a.$fid).mapM <f>` (an optional field).
fn opt_field_init(q: &Quot, fid: &Syntax, f: &str) -> Syntax {
    let paren = q.node(
        term("paren"),
        vec![
            q.node(
                term("hygienicLParen"),
                vec![
                    q.atom("("),
                    q.node(
                        name(&["hygieneInfo"]),
                        vec![q.ident_pre("", Name::anonymous(), open_namespaces())],
                    ),
                ],
            ),
            proj_a(q, fid),
            q.atom(")"),
        ],
    );
    let map_m = q.node(term("proj"), vec![paren, q.atom("."), q.ident("mapM")]);
    let value = q.node(term("app"), vec![map_m, q.null(vec![rpc_fn_ident(q, f)])]);
    struct_inst_field_nested(q, fid.clone(), value)
}

/// `$fid:ident := ← <f> a.$fid` (a plain field).
fn field_init(q: &Quot, fid: &Syntax, f: &str) -> Syntax {
    let value = q.node(
        term("app"),
        vec![rpc_fn_ident(q, f), q.null(vec![proj_a(q, fid)])],
    );
    struct_inst_field_nested(q, fid.clone(), value)
}

/// `Lean.Server.RpcEncodable.deriveStructureInstance indVal params encInstBinders` (TermElabM):
/// the `RpcEncodablePacket` structure with a `Json` field per field and the instance encoding
/// through it.
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.Deriving.0.Lean.Server.RpcEncodable.deriveStructureInstance",
    boxed
)]
pub fn derive_structure_instance(
    m: &mut TermM<'_>,
    ind_val: InductiveVal,
    params: LArray<Expr>,
    enc_inst_binders: &LArray<TSyntax>,
) -> Result<TSyntax> {
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let ind_name = ind_val.to_constant_val().name().clone();
    let fields =
        crate::env::structure::get_structure_fields_flattened(env, ind_name.clone(), false);
    let cls = name(&["Elab", "Deriving", "RpcEncodable"]);
    crate::core::rt::trace::trace(m, &cls, || {
        let ps = List::from_vec(
            params
                .iter()
                .map(|p| crate::data::vocab::message_format::of_expr_port(p.clone()))
                .collect(),
        );
        let msg = MessageData::compose(
            text("for structure "),
            crate::data::vocab::message::message_of_name(ind_name.clone()),
        );
        let msg = MessageData::compose(msg, text(" with params "));
        MessageData::compose(msg, crate::data::vocab::message::message_of_list(ps))
    })?;
    let mut field_ids: Vec<Syntax> = Vec::new();
    let mut field_tys: Vec<Syntax> = Vec::new();
    let mut enc_inits: Vec<Syntax> = Vec::new();
    let mut dec_inits: Vec<Syntax> = Vec::new();
    for field_name in fields.iter() {
        if name_beq(field_name, &name(&["__rpcref"])) {
            return crate::elab::log::term_throw_error(
                m,
                text(
                    "'__rpcref' is reserved and cannot be used as a field name. See the `RpcEncodable` docstring.",
                ),
            );
        }
        let fid = Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_ident(field_name.clone()).into_obj(),
        );
        field_ids.push(fid.clone());
        if is_opt_field(field_name.clone()) {
            let q = quot(m);
            field_tys.push(q.node(
                term("app"),
                vec![
                    q.ident_pre(
                        "Option",
                        name(&["Option"]),
                        vec![decl(&["Option"]), ns(&["Lean", "Option"])],
                    ),
                    q.null(vec![json_ident(&q)]),
                ],
            ));
            let q = quot(m);
            enc_inits.push(opt_field_init(&q, &fid, "rpcEncode"));
            let q = quot(m);
            dec_inits.push(opt_field_init(&q, &fid, "rpcDecode"));
        } else {
            let q = quot(m);
            field_tys.push(json_ident(&q));
            let q = quot(m);
            enc_inits.push(field_init(&q, &fid, "rpcEncode"));
            let q = quot(m);
            dec_inits.push(field_init(&q, &fid, "rpcDecode"));
        }
    }
    let mut param_ids = Vec::with_capacity(params.len());
    for p in params.iter() {
        let d = crate::meta::meta_basic::exports::get_fvar_local_decl(m.inner_mut(), p)?;
        let user_name = crate::data::vocab::local_context::user_name(&d);
        param_ids.push(Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_ident(user_name).into_obj(),
        ));
    }
    let q = quot(m);
    let n0 = || q.null(vec![]);
    let decl_modifiers = || q.node(command("declModifiers"), (0..7).map(|_| n0()).collect());
    let packet = q.ident("RpcEncodablePacket");
    let where_atom = q.atom("where");
    let binders: Vec<Syntax> = field_ids
        .iter()
        .zip(field_tys.iter())
        .map(|(id, ty)| {
            q.node(
                command("structExplicitBinder"),
                vec![
                    decl_modifiers(),
                    q.atom("("),
                    q.null(vec![id.clone()]),
                    q.node(
                        command("optDeclSig"),
                        vec![
                            n0(),
                            q.null(vec![
                                q.node(term("typeSpec"), vec![q.atom(":"), ty.clone()]),
                            ]),
                        ],
                    ),
                    n0(),
                    q.atom(")"),
                ],
            )
        })
        .collect();
    let deriving_class = |raw: &str, full: &[&str]| {
        q.node(
            command("derivingClass"),
            vec![
                n0(),
                q.ident_pre(raw, name(&[raw]), vec![decl(full), ns(full)]),
            ],
        )
    };
    let structure = q.node(
        command("structure"),
        vec![
            q.node(command("structureTk"), vec![q.atom("structure")]),
            q.node(command("declId"), vec![packet.clone(), n0()]),
            q.node(command("optDeclSig"), vec![n0(), n0()]),
            n0(),
            q.null(vec![
                where_atom.clone(),
                n0(),
                q.node(command("structFields"), vec![q.null(binders)]),
            ]),
            q.node(
                command("optDeriving"),
                vec![q.null(vec![
                    q.atom("deriving"),
                    q.null(vec![
                        deriving_class("FromJson", &["Lean", "FromJson"]),
                        q.atom(","),
                        deriving_class("ToJson", &["Lean", "ToJson"]),
                    ]),
                ])],
            ),
        ],
    );
    let packet_decl = q.node(command("declaration"), vec![decl_modifiers(), structure]);
    let instance = derive_instance_command(
        &q,
        &ind_name,
        &param_ids,
        enc_inst_binders,
        StructBodies {
            packet: &packet,
            where_atom: &where_atom,
            enc_inits: &enc_inits,
            dec_inits: &dec_inits,
        },
    );
    Ok(TSyntax::from_obj(
        q.null(vec![packet_decl, instance]).into_obj(),
    ))
}

struct StructBodies<'a> {
    packet: &'a Syntax,
    where_atom: &'a Syntax,
    enc_inits: &'a [Syntax],
    dec_inits: &'a [Syntax],
}

/// `{ <fields>,* }` with an optional type ascription.
fn struct_inst(q: &Quot, fields: Vec<Syntax>, ascription: Option<&Syntax>) -> Syntax {
    let n0 = || q.null(vec![]);
    q.node(
        term("structInst"),
        vec![
            q.atom("{"),
            n0(),
            q.node(term("structInstFields"), vec![q.null(fields)]),
            q.node(term("optEllipsis"), vec![n0()]),
            match ascription {
                Some(t) => q.null(vec![q.atom(":"), t.clone()]),
                None => n0(),
            },
            q.atom("}"),
        ],
    )
}

/// `mkSepArray xs (mkAtom ",")`: the separators carry no source information.
fn sep_by_comma(xs: &[Syntax]) -> Vec<Syntax> {
    let sep = slean_init::core_data::init::prelude::mk_atom(LString::new(","));
    slean_init::core_data::init::meta::defs::mk_sep_array(&LArray::from_vec(xs.to_vec()), sep)
        .iter()
        .cloned()
        .collect()
}

/// `variable $encInstBinders* in instance : RpcEncodable (@$(mkCIdent indVal.name) $paramIds*) :=
/// { rpcEncode := enc, rpcDecode := dec } where enc a := ...; dec j := ...` (structures).
fn derive_instance_command(
    q: &Quot,
    ind_name: &Name,
    param_ids: &[Syntax],
    enc_inst_binders: &LArray<TSyntax>,
    b: StructBodies<'_>,
) -> Syntax {
    let n0 = || q.null(vec![]);
    let decl_modifiers = q.node(command("declModifiers"), (0..7).map(|_| n0()).collect());
    let variable = q.node(
        command("variable"),
        vec![
            n0(),
            q.atom("variable"),
            q.null(
                enc_inst_binders
                    .iter()
                    .map(|t| Syntax::from_obj(t.clone().into_obj()))
                    .collect(),
            ),
        ],
    );
    let type_id = rpc_encodable_type(q, ind_name, param_ids);
    let enc = q.ident("enc");
    let dec = q.ident("dec");
    let field = |f: &str, value: &Syntax| {
        q.node(
            term("structInstField"),
            vec![
                q.node(term("structInstLVal"), vec![rpc_fn_ident(q, f), n0()]),
                q.null(vec![
                    n0(),
                    n0(),
                    q.node(
                        term("structInstFieldDef"),
                        vec![q.atom(":="), n0(), value.clone()],
                    ),
                ]),
            ],
        )
    };
    let body = struct_inst(
        q,
        vec![
            field("rpcEncode", &enc),
            q.atom(","),
            field("rpcDecode", &dec),
        ],
        None,
    );
    let suffix = || {
        q.node(
            name(&["Lean", "Parser", "Termination", "suffix"]),
            vec![n0(), n0()],
        )
    };
    let let_rec_decl = |f: &Syntax, arg: &Syntax, value: Syntax| {
        q.node(
            term("letRecDecl"),
            vec![
                n0(),
                n0(),
                q.node(
                    term("letDecl"),
                    vec![q.node(
                        term("letIdDecl"),
                        vec![
                            q.node(term("letId"), vec![f.clone()]),
                            q.null(vec![arg.clone()]),
                            n0(),
                            q.atom(":="),
                            value,
                        ],
                    )],
                ),
                suffix(),
            ],
        )
    };
    let a = q.ident("a");
    let to_json = q.ident_pre(
        "toJson",
        name(&["toJson"]),
        vec![decl(&["Lean", "ToJson", "toJson"])],
    );
    // `return toJson { $[$encInits],* : RpcEncodablePacket }`
    let enc_value = q.node(
        term("termReturn"),
        vec![
            q.atom("return"),
            q.null(vec![q.node(
                term("app"),
                vec![
                    to_json,
                    q.null(vec![struct_inst(
                        q,
                        sep_by_comma(b.enc_inits),
                        Some(b.packet),
                    )]),
                ],
            )]),
        ],
    );
    let j = q.ident("j");
    let from_json = q.ident_pre(
        "fromJson?",
        name(&["fromJson?"]),
        vec![decl(&["Lean", "FromJson", "fromJson?"])],
    );
    // `do let a : RpcEncodablePacket ← fromJson? j; return { $decInits:structInstField,* }`
    let let_arrow = q.node(
        term("doLetArrow"),
        vec![
            q.atom("let"),
            n0(),
            q.node(term("letConfig"), vec![n0()]),
            q.node(
                term("doIdDecl"),
                vec![
                    a.clone(),
                    q.null(vec![
                        q.node(term("typeSpec"), vec![q.atom(":"), b.packet.clone()]),
                    ]),
                    q.atom("←"),
                    q.node(
                        term("doExpr"),
                        vec![q.node(term("app"), vec![from_json, q.null(vec![j.clone()])])],
                    ),
                ],
            ),
        ],
    );
    let do_return = q.node(
        term("doReturn"),
        vec![
            q.atom("return"),
            q.null(vec![struct_inst(q, sep_by_comma(b.dec_inits), None)]),
        ],
    );
    let dec_value = q.node(
        term("do"),
        vec![
            q.atom("do"),
            q.node(
                term("doSeqIndent"),
                vec![q.null(vec![
                    q.node(term("doSeqItem"), vec![let_arrow, n0()]),
                    q.node(term("doSeqItem"), vec![do_return, n0()]),
                ])],
            ),
        ],
    );
    let where_decls = q.node(
        term("whereDecls"),
        vec![
            b.where_atom.clone(),
            q.null(vec![
                let_rec_decl(&enc, &a, enc_value),
                n0(),
                let_rec_decl(&dec, &j, dec_value),
            ]),
            n0(),
        ],
    );
    let decl_val = q.node(
        command("declValSimple"),
        vec![q.atom(":="), body, suffix(), q.null(vec![where_decls])],
    );
    let instance = q.node(
        command("instance"),
        vec![
            q.node(term("attrKind"), vec![n0()]),
            q.atom("instance"),
            n0(),
            n0(),
            q.node(
                command("declSig"),
                vec![n0(), q.node(term("typeSpec"), vec![q.atom(":"), type_id])],
            ),
            decl_val,
        ],
    );
    q.node(
        command("in"),
        vec![
            variable,
            q.atom("in"),
            q.node(command("declaration"), vec![decl_modifiers, instance]),
        ],
    )
}

/// `RpcEncodable (@$(mkCIdent indVal.name) $paramIds*)`.
fn rpc_encodable_type(q: &Quot, ind_name: &Name, param_ids: &[Syntax]) -> Syntax {
    q.node(
        term("app"),
        vec![
            q.ident_pre(
                "RpcEncodable",
                name(&["RpcEncodable"]),
                vec![
                    decl(&["Lean", "Server", "RpcEncodable"]),
                    ns(&["Lean", "Server", "RpcEncodable"]),
                ],
            ),
            q.null(vec![q.node(
                term("paren"),
                vec![
                    q.node(
                        term("hygienicLParen"),
                        vec![
                            q.atom("("),
                            q.node(
                                name(&["hygieneInfo"]),
                                vec![q.ident_pre("", Name::anonymous(), open_namespaces())],
                            ),
                        ],
                    ),
                    q.node(
                        term("app"),
                        vec![
                            q.node(
                                term("explicit"),
                                vec![
                                        q.atom("@"),
                                        Syntax::from_obj(
                                            slean_init::core_data::init::meta::defs::mk_c_ident(
                                                ind_name.clone(),
                                            )
                                            .into_obj(),
                                        ),
                                    ],
                            ),
                            q.null(param_ids.to_vec()),
                        ],
                    ),
                    q.atom(")"),
                ],
            )]),
        ],
    )
}

/// `getConstInfoCtor ctorName`: the constructor's declaration.
fn get_const_info_ctor(
    m: &mut TermM<'_>,
    n: &Name,
) -> Result<lean_types::lean::declaration::ConstructorVal> {
    use lean_types::lean::declaration::ConstantInfoView;
    let env = m.inner().inner().with_state(|s| s.env().clone());
    match crate::meta::imports::environment_find_q(&env, n)
        .as_ref()
        .map(|c| c.view())
    {
        Some(ConstantInfoView::CtorInfo { val }) => Ok(val.clone()),
        _ => {
            let msg = MessageData::compose(
                MessageData::compose(
                    text("`"),
                    crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                ),
                text("` is not a constructor"),
            );
            crate::elab::log::term_throw_error(m, msg)
        }
    }
}

/// `mkFreshBinderName` (TermElabM): `x` with a fresh macro scope.
fn mk_fresh_binder_name(m: &mut TermM<'_>) -> Name {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    let core = m.inner_mut().inner_mut();
    let fresh = core.with_state(|s| s.next_macro_scope().clone());
    let next = fresh.clone().add(&Nat::small(1));
    core.state().update(|s| s.with_next_macro_scope(next));
    let main_module = core.ctx().to_cold().quot_context().clone();
    slean_init::core_data::init::prelude::add_macro_scope(main_module, name(&["x"]), fresh)
}

fn mk_ident(n: Name) -> Syntax {
    Syntax::from_obj(slean_init::core_data::init::meta::defs::mk_ident(n).into_obj())
}

/// `(← <f> $nm)`.
fn nested_rpc_call(q: &Quot, f: &str, nm: &Syntax) -> Syntax {
    q.node(
        term("nestedAction"),
        vec![
            q.atom("←"),
            q.node(
                term("doExpr"),
                vec![q.node(
                    term("app"),
                    vec![rpc_fn_ident(q, f), q.null(vec![nm.clone()])],
                )],
            ),
        ],
    )
}

/// `.$ctorId <args>*`.
fn dot_ctor_app(q: &Quot, ctor_id: &Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(
        term("app"),
        vec![
            q.node(term("dotIdent"), vec![q.atom("."), ctor_id.clone()]),
            q.null(args),
        ],
    )
}

/// `| .$ctorId $nms* => <rhs>` (a `matchAlt` with a term right-hand side).
fn match_alt(q: &Quot, ctor_id: &Syntax, nms: &[Syntax], rhs: Syntax) -> Syntax {
    q.node(
        term("matchAlt"),
        vec![
            q.atom("|"),
            q.null(vec![q.null(vec![dot_ctor_app(q, ctor_id, nms.to_vec())])]),
            q.atom("=>"),
            rhs,
        ],
    )
}

/// The `(` of a parenthesized term: `hygienicLParen` with the open namespaces.
fn hygienic_lparen(q: &Quot) -> Syntax {
    q.node(
        term("hygienicLParen"),
        vec![
            q.atom("("),
            q.node(
                name(&["hygieneInfo"]),
                vec![q.ident_pre("", Name::anonymous(), open_namespaces())],
            ),
        ],
    )
}

/// One constructor of `deriveInductiveInstance`, inside the telescope of its arguments: the
/// packet's constructor and the encoding and decoding alternatives.
fn derive_inductive_ctor(
    m: &mut TermM<'_>,
    ctor_name: &Name,
    arg_vars: &LArray<Expr>,
) -> Result<(Syntax, Syntax, Syntax)> {
    use lean_types::init::prelude::NameView;
    let ctor = match ctor_name.view() {
        NameView::Str { str, .. } => str.clone(),
        _ => {
            let msg = MessageData::compose(
                text("constructor name not a string: "),
                crate::data::vocab::message::message_of_name(ctor_name.clone()),
            );
            return crate::elab::log::term_throw_error(m, msg);
        }
    };
    let ctor_id = mk_ident(Name::str(Name::anonymous(), ctor));
    let mut field_stxs = Vec::with_capacity(arg_vars.len());
    for arg in arg_vars.iter() {
        let d = crate::meta::meta_basic::exports::get_fvar_local_decl(m.inner_mut(), arg)?;
        let n = crate::data::vocab::local_context::user_name(&d);
        if name_beq(&n, &name(&["__rpcref"])) {
            return crate::elab::log::term_throw_error(
                m,
                text(
                    "'__rpcref' is reserved and cannot be used as an argument name. See the `RpcEncodable` docstring.",
                ),
            );
        }
        let q = quot(m);
        field_stxs.push(q.node(
            term("explicitBinder"),
            vec![
                q.atom("("),
                q.null(vec![mk_ident(n)]),
                q.null(vec![q.atom(":"), json_ident(&q)]),
                q.null(vec![]),
                q.atom(")"),
            ],
        ));
    }
    let q = quot(m);
    let n0 = || q.null(vec![]);
    let pkt_ctor = q.node(
        command("ctor"),
        vec![
            n0(),
            q.atom("|"),
            q.node(command("declModifiers"), (0..7).map(|_| n0()).collect()),
            ctor_id.clone(),
            q.node(
                command("optDeclSig"),
                vec![
                    q.null(field_stxs),
                    q.null(vec![q.node(
                        term("typeSpec"),
                        vec![q.atom(":"), q.ident("RpcEncodablePacket")],
                    )]),
                ],
            ),
        ],
    );
    let mut nms = Vec::with_capacity(arg_vars.len());
    for _ in arg_vars.iter() {
        let n = mk_fresh_binder_name(m);
        nms.push(mk_ident(n));
    }
    let enc_args: Vec<Syntax> = nms
        .iter()
        .map(|nm| nested_rpc_call(&quot(m), "rpcEncode", nm))
        .collect();
    let q = quot(m);
    // `| .$ctorId $nms* => return toJson (.$ctorId $encArgs* : RpcEncodablePacket)`
    let enc_arm = match_alt(
        &q,
        &ctor_id,
        &nms,
        q.node(
            term("termReturn"),
            vec![
                q.atom("return"),
                q.null(vec![q.node(
                    term("app"),
                    vec![
                        q.ident_pre(
                            "toJson",
                            name(&["toJson"]),
                            vec![decl(&["Lean", "ToJson", "toJson"])],
                        ),
                        q.null(vec![q.node(
                            term("typeAscription"),
                            vec![
                                hygienic_lparen(&q),
                                dot_ctor_app(&q, &ctor_id, enc_args),
                                q.atom(":"),
                                q.null(vec![q.ident("RpcEncodablePacket")]),
                                q.atom(")"),
                            ],
                        )]),
                    ],
                )]),
            ],
        ),
    );
    let dec_args: Vec<Syntax> = nms
        .iter()
        .map(|nm| nested_rpc_call(&quot(m), "rpcDecode", nm))
        .collect();
    let q = quot(m);
    // `| .$ctorId $nms* => return (.$ctorId $decArgs*)`
    let dec_arm = match_alt(
        &q,
        &ctor_id,
        &nms,
        q.node(
            term("termReturn"),
            vec![
                q.atom("return"),
                q.null(vec![q.node(
                    term("paren"),
                    vec![
                        hygienic_lparen(&q),
                        dot_ctor_app(&q, &ctor_id, dec_args),
                        q.atom(")"),
                    ],
                )]),
            ],
        ),
    );
    Ok((pkt_ctor, enc_arm, dec_arm))
}

/// `Lean.Server.RpcEncodable.deriveInductiveInstance indVal params encInstBinders` (TermElabM):
/// the `RpcEncodablePacket` inductive mirroring the constructors with `Json` fields and the
/// (partial) instance encoding through it.
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.Deriving.0.Lean.Server.RpcEncodable.deriveInductiveInstance",
    boxed
)]
pub fn derive_inductive_instance(
    m: &mut TermM<'_>,
    ind_val: InductiveVal,
    params: LArray<Expr>,
    enc_inst_binders: &LArray<TSyntax>,
) -> Result<TSyntax> {
    use lean_types::lean::declaration::ConstructorValApi as _;
    let ind_name = ind_val.to_constant_val().name().clone();
    let cls = name(&["Elab", "Deriving", "RpcEncodable"]);
    crate::core::rt::trace::trace(m, &cls, || {
        let ps = List::from_vec(
            params
                .iter()
                .map(|p| crate::data::vocab::message_format::of_expr_port(p.clone()))
                .collect(),
        );
        let msg = MessageData::compose(
            text("for inductive "),
            crate::data::vocab::message::message_of_name(ind_name.clone()),
        );
        let msg = MessageData::compose(msg, text(" with params "));
        MessageData::compose(msg, crate::data::vocab::message::message_of_list(ps))
    })?;
    let mut ctors = Vec::new();
    let mut encodes = Vec::new();
    let mut decodes = Vec::new();
    for ctor_name in ind_val.ctors().iter() {
        let info = get_const_info_ctor(m, ctor_name)?;
        let ctor_ty = crate::meta::basic_misc::exports::instantiate_forall(
            m.inner_mut(),
            info.to_constant_val().r#type().clone(),
            &params,
        )?;
        let cn = lean_obj::Shared::new(ctor_name.clone());
        let k = crate::server::support::closure_monadic_fn::<lean_types::monad::TermFamily>(
            2,
            move |m, a| {
                let arg_vars = LArray::<Expr>::cast_ref(&a[0]).clone();
                derive_inductive_ctor(m, cn.get(), &arg_vars)
                    .map(|(c, e, d)| {
                        lean_types::Prod::new(c, lean_types::Prod::new(e, d)).into_obj()
                    })
                    .map_err(Value::into_obj)
            },
        );
        let r = crate::elab::app::forall_telescope_reducing_at_elab_as_elim(
            m,
            lean_obj::Value::into_obj(ctor_ty),
            k.into_obj(),
            u8::from(false),
            u8::from(false),
        )?;
        let r = lean_types::Prod::<Syntax, lean_types::Prod<Syntax, Syntax>>::from_obj(r);
        let (c, rest) = r.view();
        let (e, d) = rest.view();
        ctors.push(c.clone());
        encodes.push(e.clone());
        decodes.push(d.clone());
    }
    let mut param_ids = Vec::with_capacity(params.len());
    for p in params.iter() {
        let d = crate::meta::meta_basic::exports::get_fvar_local_decl(m.inner_mut(), p)?;
        param_ids.push(mk_ident(crate::data::vocab::local_context::user_name(&d)));
    }
    let q = quot(m);
    // `(@$(mkCIdent indVal.name) $paramIds*)`
    let type_id = q.node(
        term("app"),
        vec![
            q.node(
                term("explicit"),
                vec![
                    q.atom("@"),
                    Syntax::from_obj(
                        slean_init::core_data::init::meta::defs::mk_c_ident(ind_name.clone())
                            .into_obj(),
                    ),
                ],
            ),
            q.null(param_ids),
        ],
    );
    let q = quot(m);
    let n0 = || q.null(vec![]);
    let decl_modifiers = |partial: bool| {
        let mut args: Vec<Syntax> = (0..6).map(|_| n0()).collect();
        args.push(if partial {
            q.null(vec![q.node(command("partial"), vec![q.atom("partial")])])
        } else {
            n0()
        });
        q.node(command("declModifiers"), args)
    };
    let packet = q.ident("RpcEncodablePacket");
    let where_atom = q.atom("where");
    let deriving_class = |raw: &str, full: &[&str]| {
        q.node(
            command("derivingClass"),
            vec![
                n0(),
                q.ident_pre(raw, name(&[raw]), vec![decl(full), ns(full)]),
            ],
        )
    };
    let inductive = q.node(
        command("inductive"),
        vec![
            q.atom("inductive"),
            q.node(command("declId"), vec![packet.clone(), n0()]),
            q.node(command("optDeclSig"), vec![n0(), n0()]),
            q.null(vec![where_atom.clone()]),
            q.null(ctors),
            n0(),
            q.node(
                command("optDeriving"),
                vec![q.null(vec![
                    q.atom("deriving"),
                    q.null(vec![
                        deriving_class("FromJson", &["Lean", "FromJson"]),
                        q.atom(","),
                        deriving_class("ToJson", &["Lean", "ToJson"]),
                    ]),
                ])],
            ),
            n0(),
        ],
    );
    let packet_decl = q.node(
        command("declaration"),
        vec![decl_modifiers(false), inductive],
    );
    let variable = q.node(
        command("variable"),
        vec![
            n0(),
            q.atom("variable"),
            q.null(
                enc_inst_binders
                    .iter()
                    .map(|t| Syntax::from_obj(t.clone().into_obj()))
                    .collect(),
            ),
        ],
    );
    // `RpcEncodable $typeId`
    let inst_type = q.node(
        term("typeSpec"),
        vec![
            q.atom(":"),
            q.node(
                term("app"),
                vec![
                    q.ident_pre(
                        "RpcEncodable",
                        name(&["RpcEncodable"]),
                        vec![
                            decl(&["Lean", "Server", "RpcEncodable"]),
                            ns(&["Lean", "Server", "RpcEncodable"]),
                        ],
                    ),
                    q.null(vec![type_id]),
                ],
            ),
        ],
    );
    let enc = q.ident("enc");
    let dec = q.ident("dec");
    let field = |f: &str, value: &Syntax| {
        q.node(
            term("structInstField"),
            vec![
                q.node(term("structInstLVal"), vec![rpc_fn_ident(&q, f), n0()]),
                q.null(vec![
                    n0(),
                    n0(),
                    q.node(
                        term("structInstFieldDef"),
                        vec![q.atom(":="), n0(), value.clone()],
                    ),
                ]),
            ],
        )
    };
    // `{ rpcEncode := enc, rpcDecode := dec }`
    let body = struct_inst(
        &q,
        vec![
            field("rpcEncode", &enc),
            q.atom(","),
            field("rpcDecode", &dec),
        ],
        None,
    );
    let suffix = || {
        q.node(
            name(&["Lean", "Parser", "Termination", "suffix"]),
            vec![n0(), n0()],
        )
    };
    // `inst : RpcEncodable $typeId := { rpcEncode := enc, rpcDecode := dec }` (a `letDecl`)
    let inst_decl = q.node(
        term("letDecl"),
        vec![q.node(
            term("letIdDecl"),
            vec![
                q.node(term("letId"), vec![q.ident("inst")]),
                n0(),
                q.null(vec![inst_type.clone()]),
                q.atom(":="),
                body.clone(),
            ],
        )],
    );
    let let_rec_decl = |f: &Syntax, arg: &Syntax, value: Syntax| {
        q.node(
            term("letRecDecl"),
            vec![
                n0(),
                n0(),
                q.node(
                    term("letDecl"),
                    vec![q.node(
                        term("letIdDecl"),
                        vec![
                            q.node(term("letId"), vec![f.clone()]),
                            q.null(vec![arg.clone()]),
                            n0(),
                            q.atom(":="),
                            value,
                        ],
                    )],
                ),
                suffix(),
            ],
        )
    };
    let match_on = |discr: &Syntax, alts: Vec<Syntax>| {
        q.node(
            term("match"),
            vec![
                q.atom("match"),
                n0(),
                n0(),
                q.null(vec![q.node(term("matchDiscr"), vec![n0(), discr.clone()])]),
                q.atom("with"),
                q.node(term("matchAlts"), vec![q.null(alts)]),
            ],
        )
    };
    let x = q.ident("x");
    // `have inst : RpcEncodable $typeId := { ... }; match x with $[$encodes:matchAlt]*`
    let enc_value = q.node(
        term("have"),
        vec![
            q.atom("have"),
            q.node(term("letConfig"), vec![n0()]),
            inst_decl.clone(),
            n0(),
            match_on(&x, encodes),
        ],
    );
    let j = q.ident("j");
    let pkt = q.ident("pkt");
    let let_arrow = q.node(
        term("doLetArrow"),
        vec![
            q.atom("let"),
            n0(),
            q.node(term("letConfig"), vec![n0()]),
            q.node(
                term("doIdDecl"),
                vec![
                    pkt.clone(),
                    q.null(vec![
                        q.node(term("typeSpec"), vec![q.atom(":"), packet.clone()]),
                    ]),
                    q.atom("←"),
                    q.node(
                        term("doExpr"),
                        vec![q.node(
                            term("app"),
                            vec![
                                q.ident_pre(
                                    "fromJson?",
                                    name(&["fromJson?"]),
                                    vec![decl(&["Lean", "FromJson", "fromJson?"])],
                                ),
                                q.null(vec![j.clone()]),
                            ],
                        )],
                    ),
                ],
            ),
        ],
    );
    // `id <| match pkt with $[$decodes:matchAlt]*`
    let id_app = q.node(
        name(&["term_<|_"]),
        vec![
            q.ident_pre("id", name(&["id"]), vec![decl(&["id"])]),
            q.atom("<|"),
            match_on(&pkt, decodes),
        ],
    );
    let dec_value = q.node(
        term("do"),
        vec![
            q.atom("do"),
            q.node(
                term("doSeqIndent"),
                vec![q.null(vec![
                    q.node(
                        term("doSeqItem"),
                        vec![
                            q.node(
                                term("doHave"),
                                vec![
                                    q.atom("have"),
                                    q.node(term("letConfig"), vec![n0()]),
                                    inst_decl,
                                ],
                            ),
                            n0(),
                        ],
                    ),
                    q.node(term("doSeqItem"), vec![let_arrow, n0()]),
                    q.node(
                        term("doSeqItem"),
                        vec![q.node(term("doExpr"), vec![id_app]), n0()],
                    ),
                ])],
            ),
        ],
    );
    let where_decls = q.node(
        term("whereDecls"),
        vec![
            where_atom,
            q.null(vec![
                let_rec_decl(&enc, &x, enc_value),
                n0(),
                let_rec_decl(&dec, &j, dec_value),
            ]),
            n0(),
        ],
    );
    let instance = q.node(
        command("instance"),
        vec![
            q.node(term("attrKind"), vec![n0()]),
            q.atom("instance"),
            n0(),
            n0(),
            q.node(command("declSig"), vec![n0(), inst_type]),
            q.node(
                command("declValSimple"),
                vec![q.atom(":="), body, suffix(), q.null(vec![where_decls])],
            ),
        ],
    );
    let in_cmd = q.node(
        command("in"),
        vec![
            variable,
            q.atom("in"),
            q.node(command("declaration"), vec![decl_modifiers(true), instance]),
        ],
    );
    Ok(TSyntax::from_obj(
        q.null(vec![packet_decl, in_cmd]).into_obj(),
    ))
}

/// `[RpcEncodable $(mkIdent n):ident]`.
fn inst_binder(q: &Quot, n: Name) -> Syntax {
    q.node(
        term("instBinder"),
        vec![
            q.atom("["),
            q.null(vec![]),
            q.node(
                term("app"),
                vec![
                    q.ident_pre(
                        "RpcEncodable",
                        name(&["RpcEncodable"]),
                        vec![
                            decl(&["Lean", "Server", "RpcEncodable"]),
                            ns(&["Lean", "Server", "RpcEncodable"]),
                        ],
                    ),
                    q.null(vec![mk_ident(n)]),
                ],
            ),
            q.atom("]"),
        ],
    )
}

/// The instance commands for `ind_val`, inside the telescope of its parameters (TermElabM).
fn derive_instance_body(
    m: &mut TermM<'_>,
    type_name: &Name,
    ind_val: &InductiveVal,
    params: LArray<Expr>,
) -> Result<TSyntax> {
    let mut types = Vec::new();
    for p in params.iter() {
        if crate::meta::infer_type::exports::is_type(m.inner_mut(), p.clone())? {
            types.push(p.clone());
        }
    }
    let mut enc_inst_binders = Vec::with_capacity(types.len());
    for p in &types {
        let d = crate::meta::meta_basic::exports::get_fvar_local_decl(m.inner_mut(), p)?;
        let q = quot(m);
        let b = inst_binder(&q, crate::data::vocab::local_context::user_name(&d));
        enc_inst_binders.push(TSyntax::from_obj(b.into_obj()));
    }
    let enc_inst_binders = LArray::from_vec(enc_inst_binders);
    let env = m.inner().inner().with_state(|s| s.env().clone());
    if crate::env::structure::is_structure(env, type_name.clone()) {
        derive_structure_instance(m, ind_val.clone(), params, &enc_inst_binders)
    } else {
        derive_inductive_instance(m, ind_val.clone(), params, &enc_inst_binders)
    }
}

/// `Lean.Server.RpcEncodable.deriveInstance declNames` (CommandElabM): the `RpcEncodable`
/// deriving handler for one inductive type without indices.
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.Deriving.0.Lean.Server.RpcEncodable.deriveInstance",
    boxed
)]
pub fn derive_instance(
    m: &mut lean_types::monad::CommandM<'_>,
    decl_names: &LArray<Name>,
) -> Result<bool> {
    use lean_types::lean::declaration::ConstantInfoView;
    use lean_types::lean::elab::command::StateApi as _;
    let names: Vec<Name> = decl_names.iter().cloned().collect();
    let [type_name] = names.as_slice() else {
        return Ok(false);
    };
    let throw = |m: &mut lean_types::monad::CommandM<'_>, msg: MessageData| -> Result<bool> {
        crate::elab::command::throw_error_spec(m, msg)
            .map(|_| unreachable!("throwError returns no value"))
    };
    // `getConstInfoInduct typeName`; deriving handlers get existing declarations.
    let env = m.with_state(|s| s.env().clone());
    let ind_val = match crate::meta::imports::environment_find_q(&env, type_name)
        .as_ref()
        .map(|c| c.view())
    {
        Some(ConstantInfoView::InductInfo { val }) => val.clone(),
        Some(_) => {
            let msg = MessageData::compose(
                MessageData::compose(
                    text("`"),
                    crate::data::vocab::message_format::of_const_name_port(
                        type_name.clone(),
                        false,
                    ),
                ),
                text("` is not an inductive type"),
            );
            return throw(m, msg);
        }
        None => {
            let msg = MessageData::compose(
                MessageData::compose(
                    text("Unknown constant `"),
                    crate::data::vocab::message_format::of_const_name_port(
                        type_name.clone(),
                        false,
                    ),
                ),
                text("`"),
            );
            return throw(m, msg);
        }
    };
    if ind_val.all().iter().count() != 1 {
        return throw(m, text("mutually inductive types are not supported"));
    }
    if *ind_val.num_indices() != Nat::small(0) {
        return throw(m, text("indexed inductive families are not supported"));
    }
    let (tn, iv) = (
        lean_obj::Shared::new(type_name.clone()),
        lean_obj::Shared::new(ind_val.clone()),
    );
    let action = crate::server::support::closure_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |m, _| {
            let ty = iv.get().to_constant_val().r#type().clone();
            let (tn, iv) = (tn.clone(), iv.clone());
            let k = crate::server::support::closure_monadic_fn::<lean_types::monad::TermFamily>(
                2,
                move |m, a| {
                    let params = LArray::<Expr>::cast_ref(&a[0]).clone();
                    derive_instance_body(m, tn.get(), iv.get(), params)
                        .map(Value::into_obj)
                        .map_err(Value::into_obj)
                },
            );
            crate::elab::app::forall_telescope_reducing_at_elab_as_elim(
                m,
                lean_obj::Value::into_obj(ty),
                k.into_obj(),
                u8::from(false),
                u8::from(false),
            )
            .map_err(Value::into_obj)
        },
    );
    let cmd: TSyntax = ::lean_obj::retype(crate::elab::command::lift_term_elab_m(
        m,
        action.into_obj(),
    )?);
    crate::elab::command::elab_command(m, Syntax::from_obj(cmd.into_obj()))?;
    Ok(true)
}

/// `matchAltTerm`: `Lean.Parser.Term.matchAlt (rhsParser := Lean.Parser.termParser)`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.Deriving.0.Lean.Server.RpcEncodable.matchAltTerm",
    module = "Lean.Server.Rpc.Deriving"
)]
pub fn match_alt_term() -> lean_types::lean::parser::types::Parser {
    crate::grammar::term::term_match_alt(crate::parser::safe::entries::term_parser(
        lean_obj::Nat::small(0),
    ))
}

/// The `Coe (TSyntax ``matchAltTerm) (TSyntax ``Parser.Term.matchAlt)` instance's function
/// (`coe s := ⟨s⟩`, `_lam_0`): the same syntax.
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.Deriving.0.Lean.Server.RpcEncodable.instCoeTSyntaxConsSyntaxNodeKindStrNumAnonymousOfNatNatNilMkStr4._lam_0",
    boxed
)]
pub fn coe_match_alt_term(s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

/// The `Coe (TSyntax ``matchAltTerm) (TSyntax ``Parser.Term.matchAlt)` instance.
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.Deriving.0.Lean.Server.RpcEncodable.instCoeTSyntaxConsSyntaxNodeKindStrNumAnonymousOfNatNatNilMkStr4",
    module = "Lean.Server.Rpc.Deriving"
)]
pub fn inst_coe_match_alt_term() -> lean_obj::Obj {
    crate::server::support::closure_fn(1, |a| coe_match_alt_term(&a[0])).into_obj()
}
