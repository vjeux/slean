//! Port of Lean v4.37.0's `src/Lean/Elab/DefView.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): definition kinds and the `DefView`s of `def`, `abbrev`, `theorem` and `example`
//! (`instance` and `opaque` views, which build syntax with quotations, stay compiled for now).

use crate::elab::decl_util::{expand_decl_sig, expand_opt_decl_sig};
use crate::elab::options::name_of;
use lean_obj::{HashEq, LArray, LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntaxApi};
use lean_types::lean::attributes::AttributeKind;
use lean_types::lean::elab::attributes::{Attribute, AttributeApi};
use lean_types::lean::elab::decl_modifiers::{ComputeKind, Modifiers, ModifiersApi};
use lean_types::lean::elab::def_view::{DefKind, DefView, DefViewApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};

type CommandResult<T> = Result<T, Exception>;

fn arg(stx: &Syntax, i: u64) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i))
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

static INSTANCE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["instance"]));
static DEFEQ: LeanLazy<Name> = LeanLazy::new(|| name_of(&["defeq"]));
static INLINE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["inline"]));
static REDUCIBLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["reducible"]));
static EXAMPLE_NAME: LeanLazy<Name> = LeanLazy::new(|| name_of(&["_example"]));
static DECL_ID: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "declId"]));
static ABBREV: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "abbrev"]));
static DEFINITION: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "definition"]));
static THEOREM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "theorem"]));
static OPAQUE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "opaque"]));
static INSTANCE_CMD: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "instance"]));
static EXAMPLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "example"]));

/// `{ name := n }`: an attribute with the default kind and syntax.
fn attr(n: &Name) -> Attribute {
    lean_types::lean::elab::attributes::Attribute::mk(
        AttributeKind::Global,
        n.clone(),
        Syntax::missing(),
        lean_types::Option::none(),
        LArray::new(),
    )
}

/// `DefKind.isTheorem`.
#[lean_obj::lean_export("Lean.Elab.DefKind.isTheorem", boxed, repr(x0 = u8))]
pub fn def_kind_is_theorem(k: DefKind) -> bool {
    k == DefKind::Theorem
}

/// `DefKind.isExample`.
#[lean_obj::lean_export("Lean.Elab.DefKind.isExample", boxed, repr(x0 = u8))]
pub fn def_kind_is_example(k: DefKind) -> bool {
    k == DefKind::Example
}

/// `DefView.isInstance`: whether the view carries the `instance` attribute.
#[lean_obj::lean_export("Lean.Elab.DefView.isInstance", boxed)]
pub fn def_view_is_instance(view: &DefView) -> bool {
    view.modifiers()
        .attrs()
        .iter()
        .any(|a| name_beq(a.name(), INSTANCE.get()))
}

/// `DefView.markDefEq`: the `defeq` attribute first, without other `defeq` attributes.
#[lean_obj::lean_export("Lean.Elab.DefView.markDefEq")]
pub fn def_view_mark_def_eq(view: DefView) -> DefView {
    let modifiers = view.modifiers().clone();
    let attrs: Vec<Attribute> = modifiers
        .attrs()
        .iter()
        .filter(|a| !name_beq(a.name(), DEFEQ.get()))
        .cloned()
        .collect();
    let modifiers = modifiers.with_attrs(LArray::from_vec(attrs));
    let modifiers =
        crate::elab::decl_modifiers::modifiers_add_first_attr(modifiers, attr(DEFEQ.get()));
    view.with_modifiers(modifiers)
}

/// `mkNullNode stx.getArgs[*...n]`: the first `n` arguments as a null node.
fn header_ref(stx: &Syntax, n: usize) -> Syntax {
    let args = slean_init::core_data::init::prelude::syntax_get_args(stx);
    let v: Vec<Syntax> = args.iter().take(n).cloned().collect();
    slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(v))
}

fn doc_string_q(modifiers: &Modifiers) -> LOption<lean_types::init::prelude::TSyntax> {
    modifiers.doc_string_q().clone()
}

#[allow(clippy::too_many_arguments)]
fn def_view(
    kind: DefKind,
    stx: &Syntax,
    header_args: usize,
    modifiers: Modifiers,
    decl_id: Syntax,
    binders: Syntax,
    type_q: LOption<Syntax>,
    value: Syntax,
    deriving_q: LOption<LArray<Syntax>>,
) -> DefView {
    let doc = doc_string_q(&modifiers);
    DefView::mk(
        kind,
        stx.clone(),
        header_ref(stx, header_args),
        modifiers,
        decl_id,
        binders,
        type_q,
        value,
        doc,
        LOption::none(),
        deriving_q,
    )
}

/// `mkDefViewOfAbbrev modifiers stx`: `abbrev` is an inline, reducible definition.
#[lean_obj::lean_export("Lean.Elab.Command.mkDefViewOfAbbrev")]
pub fn mk_def_view_of_abbrev(modifiers: Modifiers, stx: Syntax) -> DefView {
    let stx = &stx;
    let sig = expand_opt_decl_sig(&arg(stx, 2));
    let modifiers = crate::elab::decl_modifiers::modifiers_add_attr(modifiers, attr(INLINE.get()));
    let modifiers =
        crate::elab::decl_modifiers::modifiers_add_attr(modifiers, attr(REDUCIBLE.get()));
    def_view(
        DefKind::Abbrev,
        stx,
        3,
        modifiers,
        arg(stx, 1),
        sig.fst().clone(),
        sig.snd().clone(),
        arg(stx, 3),
        LOption::none(),
    )
}

/// `mkDefViewOfDef modifiers stx`.
#[lean_obj::lean_export("Lean.Elab.Command.mkDefViewOfDef")]
pub fn mk_def_view_of_def(modifiers: Modifiers, stx: Syntax) -> DefView {
    let stx = &stx;
    let sig = expand_opt_decl_sig(&arg(stx, 2));
    let d = arg(stx, 4);
    let deriving_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&d) {
        LOption::none()
    } else {
        LOption::some(slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(&d, 1)))
    };
    def_view(
        DefKind::Def,
        stx,
        3,
        modifiers,
        arg(stx, 1),
        sig.fst().clone(),
        sig.snd().clone(),
        arg(stx, 3),
        deriving_q,
    )
}

/// `mkDefViewOfTheorem modifiers stx`.
#[lean_obj::lean_export("Lean.Elab.Command.mkDefViewOfTheorem")]
pub fn mk_def_view_of_theorem(modifiers: Modifiers, stx: Syntax) -> DefView {
    let stx = &stx;
    let sig = expand_decl_sig(&arg(stx, 2));
    def_view(
        DefKind::Theorem,
        stx,
        3,
        modifiers,
        arg(stx, 1),
        sig.fst().clone(),
        LOption::some(sig.snd().clone()),
        arg(stx, 3),
        LOption::none(),
    )
}

/// `mkDefViewOfExample modifiers stx`: named `_example`.
#[lean_obj::lean_export("Lean.Elab.Command.mkDefViewOfExample")]
pub fn mk_def_view_of_example(modifiers: Modifiers, stx: Syntax) -> DefView {
    let stx = &stx;
    let sig = expand_opt_decl_sig(&arg(stx, 1));
    let id = slean_init::core_data::init::meta::defs::mk_ident_from(
        &arg(stx, 0),
        EXAMPLE_NAME.get().clone(),
        true,
    )
    .raw()
    .clone();
    let decl_id = slean_init::core_data::init::prelude::mk_node(
        DECL_ID.get().clone(),
        LArray::from_vec(vec![
            id,
            slean_init::core_data::init::prelude::mk_null_node(LArray::new()),
        ]),
    )
    .raw()
    .clone();
    def_view(
        DefKind::Example,
        stx,
        2,
        modifiers,
        decl_id,
        sig.fst().clone(),
        sig.snd().clone(),
        arg(stx, 2),
        LOption::none(),
    )
}

/// `isDefLike stx`: whether `stx` is a definition-like command.
#[lean_obj::lean_export("Lean.Elab.Command.isDefLike", boxed)]
pub fn is_def_like(stx: Syntax) -> bool {
    let stx = &stx;
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    [
        &ABBREV,
        &DEFINITION,
        &THEOREM,
        &OPAQUE,
        &INSTANCE_CMD,
        &EXAMPLE,
    ]
    .iter()
    .any(|n| name_beq(&k, n.get()))
}

/// `mkDefView modifiers stx`: the view of a definition-like command (in a `meta` section,
/// definitions are `meta`).
#[lean_obj::lean_export("Lean.Elab.Command.mkDefView", boxed)]
pub fn mk_def_view(
    m: &mut CommandM<'_>,
    modifiers: Modifiers,
    stx: Syntax,
) -> CommandResult<DefView> {
    use lean_types::lean::elab::command::scope::ScopeApi;
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let is_meta_scope = crate::elab::command::get_scope(m)?.is_meta();
    let modifiers = if modifiers.compute_kind() == ComputeKind::Regular
        && is_meta_scope
        && !name_beq(&k, THEOREM.get())
        && !name_beq(&k, EXAMPLE.get())
    {
        modifiers.with_compute_kind(ComputeKind::Meta)
    } else {
        modifiers
    };
    if name_beq(&k, ABBREV.get()) {
        Ok(mk_def_view_of_abbrev(modifiers, stx))
    } else if name_beq(&k, DEFINITION.get()) {
        Ok(mk_def_view_of_def(modifiers, stx))
    } else if name_beq(&k, THEOREM.get()) {
        Ok(mk_def_view_of_theorem(modifiers, stx))
    } else if name_beq(&k, OPAQUE.get()) {
        crate::elab::def_view::mk_def_view_of_opaque(m, modifiers, stx)
    } else if name_beq(&k, INSTANCE_CMD.get()) {
        crate::elab::def_view::mk_def_view_of_instance(m, modifiers, stx)
    } else if name_beq(&k, EXAMPLE.get()) {
        Ok(mk_def_view_of_example(modifiers, stx))
    } else {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(
            lean_obj::LString::new("unexpected kind of definition"),
        );
        crate::elab::command::throw_error_spec(m, msg)
            .map(|_| unreachable!("throwError returns no value"))
    }
}

static DECL_VAL_SIMPLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "declValSimple"]));
static TERMINATION_SUFFIX: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Termination", "suffix"]));
static DEFAULT_OR_OF_NONEMPTY: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "defaultOrOfNonempty"]));
static NULL_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["null"]));

/// `mkDefViewOfOpaque modifiers stx`: an `opaque` declaration, its value `default_or_ofNonempty%`
/// (`unsafe` for an unsafe one) when absent.
#[lean_obj::lean_export("Lean.Elab.Command.mkDefViewOfOpaque", boxed)]
pub fn mk_def_view_of_opaque(
    m: &mut CommandM<'_>,
    modifiers: Modifiers,
    stx: Syntax,
) -> Result<DefView, Exception> {
    use lean_types::init::prelude::SyntaxApi as _;
    let stx = &stx;
    let sig = expand_decl_sig(&arg(stx, 2));
    let val = match slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(stx, 3))
        .get()
        .cloned()
    {
        Some(val) => val,
        None => {
            let node =
                |info: &lean_types::init::prelude::SourceInfo, k: &Name, args: Vec<Syntax>| {
                    Syntax::node(info.clone(), k.clone(), LArray::from_vec(args))
                };
            let atom = |info: &lean_types::init::prelude::SourceInfo, s: &str| {
                Syntax::atom(info.clone(), lean_obj::LString::new(s))
            };
            // `(default_or_ofNonempty%)` or `(default_or_ofNonempty% unsafe)`
            let r = crate::elab::command::get_ref(m)?;
            let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
            let opt = if modifiers.is_unsafe() {
                node(&info, NULL_KIND.get(), vec![atom(&info, "unsafe")])
            } else {
                node(&info, NULL_KIND.get(), vec![])
            };
            let val = node(
                &info,
                DEFAULT_OR_OF_NONEMPTY.get(),
                vec![atom(&info, "default_or_ofNonempty%"), opt],
            );
            // `(Parser.Command.declValSimple| := $val)`
            let r = crate::elab::command::get_ref(m)?;
            let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
            let empty = node(&info, NULL_KIND.get(), vec![]);
            let suffix = node(
                &info,
                TERMINATION_SUFFIX.get(),
                vec![empty.clone(), empty.clone()],
            );
            node(
                &info,
                DECL_VAL_SIMPLE.get(),
                vec![atom(&info, ":="), val, suffix, empty],
            )
        }
    };
    Ok(def_view(
        DefKind::Opaque,
        stx,
        3,
        modifiers,
        arg(stx, 1),
        sig.fst().clone(),
        LOption::some(sig.snd().clone()),
        val,
        LOption::none(),
    ))
}

// ---------------------------------------------------------------------------------------------
// `mkDefViewOfInstance` (docstring track).

mod instance_imports {
    lean_obj::import! {
        /// `checkTraceOption.go inherited opts opt` (private).
        pub fn check_trace_option_go(inherited: &lean_obj::Obj, opts: &lean_types::lean::data::options::Options, opt: &lean_types::init::prelude::Name) -> bool =
            "l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go";
        /// `toAttributeKind stx`, as a MacroM closure.
        pub pap fn to_attribute_kind(stx: lean_types::init::prelude::Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_toAttributeKind___boxed" / 3;
        /// `expandOptNamedPrio stx`, as a MacroM closure.
        pub pap fn expand_opt_named_prio(stx: lean_types::init::prelude::Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_expandOptNamedPrio___boxed" / 3;
    }
    lean_obj::global! {
        /// `Lean.inheritedTraceOptions : IO.Ref (Std.HashSet Name)`.
        pub static INHERITED_TRACE_OPTIONS: lean_obj::Obj = "l_Lean_inheritedTraceOptions";
    }

    type R = Result<lean_obj::Obj, lean_types::lean::exception::Exception>;

    /// `liftMacroM x` at `CommandElabM`.
    pub fn lift_macro_m(m: &mut lean_types::monad::CommandM<'_>, x: lean_obj::Obj) -> R {
        crate::elab::util::lift_macro_m(m, &x)
    }

    /// `addTrace cls msg` at `CommandElabM`.
    pub fn add_trace(
        m: &mut lean_types::monad::CommandM<'_>,
        cls: lean_types::init::prelude::Name,
        msg: lean_types::lean::message::MessageData,
    ) -> R {
        crate::elab::syntax::add_trace_cmd(m, &cls, msg)?;
        Ok(lean_obj::Obj::boxed(0))
    }
}

static ATTR_INSTANCE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Attr", "instance"]));
static MK_INSTANCE_NAME: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Elab", "instance", "mkInstanceName"]));
static TRACE_MK_INSTANCE_NAME: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["trace", "Elab", "instance", "mkInstanceName"]));

/// `isTracingEnabledFor cls` at `CommandElabM`: the scope's options name the class (or an
/// inherited ancestor).
pub(crate) fn cmd_tracing_enabled(m: &mut CommandM<'_>, opt: &Name) -> CommandResult<bool> {
    use lean_types::lean::data::options::OptionsApi as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let opts = crate::elab::command::get_scope(m)?.opts().clone();
    if !opts.has_trace() {
        return Ok(false);
    }
    let r = lean_obj::monad::LeanRef::<lean_obj::Obj>::new(
        instance_imports::INHERITED_TRACE_OPTIONS.get().clone(),
    )
    .expect("IO.Ref");
    Ok(instance_imports::check_trace_option_go(
        &r.get(),
        &opts,
        &opt,
    ))
}

/// `m!"generated {(← getCurrNamespace) ++ id}"`, with ` for {declId}` when given.
fn generated_msg(
    m: &mut CommandM<'_>,
    id: &Name,
    decl_id: Option<&Syntax>,
) -> CommandResult<lean_types::lean::message::MessageData> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let s = |t: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(t))
    };
    let ns = crate::elab::command::get_scope(m)?.curr_namespace().clone();
    let full = slean_init::core_data::init::prelude::name_append(ns, id.clone());
    let msg = MessageData::compose(
        s("generated "),
        crate::data::vocab::message::message_of_name(full),
    );
    Ok(match decl_id {
        Some(d) => MessageData::compose(
            MessageData::compose(msg, s(" for ")),
            crate::data::vocab::message_format::of_syntax(d.clone()),
        ),
        None => msg,
    })
}

/// `mkDefViewOfInstance modifiers stx`: an instance is a definition with the `instance` attribute
/// at its priority, named by `mkInstanceName` when it has no name.
#[lean_obj::lean_export("Lean.Elab.Command.mkDefViewOfInstance", boxed)]
pub fn mk_def_view_of_instance(
    m: &mut CommandM<'_>,
    modifiers: Modifiers,
    stx: Syntax,
) -> CommandResult<DefView> {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, SyntaxApi as _};
    let stx = &stx;
    // leading_parser Term.attrKind >> "instance " >> optNamedPrio >> optional declId >> declSig >> declVal
    let attr_kind = instance_imports::lift_macro_m(
        m,
        instance_imports::to_attribute_kind(arg(stx, 0)).into_obj(),
    )?;
    let attr_kind = {
        use lean_types::BoxedApi as _;
        lean_types::Boxed::<AttributeKind>::from_obj(attr_kind).get()
    };
    let prio = Nat::from_obj(instance_imports::lift_macro_m(
        m,
        instance_imports::expand_opt_named_prio(arg(stx, 2)).into_obj(),
    )?);
    // `(attr| instance $(quote prio):num)`
    let r = crate::elab::command::get_ref(m)?;
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let num = slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
        lean_obj::LString::new(&prio.to_string()),
        SourceInfo::none(),
    )
    .raw()
    .clone();
    let attr_stx = Syntax::node(
        info.clone(),
        ATTR_INSTANCE.get().clone(),
        LArray::from_vec(vec![
            Syntax::atom(info.clone(), lean_obj::LString::new("instance")),
            Syntax::node(info, NULL_KIND.get().clone(), LArray::from_vec(vec![num])),
        ]),
    );
    let modifiers = crate::elab::decl_modifiers::modifiers_add_attr(
        modifiers,
        lean_types::lean::elab::attributes::Attribute::mk(
            attr_kind,
            INSTANCE.get().clone(),
            attr_stx,
            lean_types::Option::none(),
            LArray::new(),
        ),
    );
    let sig = expand_decl_sig(&arg(stx, 4));
    let (binders, ty) = (sig.fst().clone(), sig.snd().clone());
    let decl_id = match slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(stx, 3))
        .get()
        .cloned()
    {
        Some(decl_id) => {
            if cmd_tracing_enabled(m, TRACE_MK_INSTANCE_NAME.get())? {
                let id = crate::elab::decl_name_gen::mk_instance_name(
                    m,
                    slean_init::core_data::init::prelude::syntax_get_args(&binders),
                    ty.clone(),
                )?;
                let msg = generated_msg(m, &id, Some(&decl_id))?;
                instance_imports::add_trace(m, MK_INSTANCE_NAME.get().clone(), msg)?;
            }
            decl_id
        }
        None => {
            let id = crate::elab::decl_name_gen::mk_instance_name(
                m,
                slean_init::core_data::init::prelude::syntax_get_args(&binders),
                ty.clone(),
            )?;
            if cmd_tracing_enabled(m, TRACE_MK_INSTANCE_NAME.get())? {
                let msg = generated_msg(m, &id, None)?;
                instance_imports::add_trace(m, MK_INSTANCE_NAME.get().clone(), msg)?;
            }
            let ident =
                slean_init::core_data::init::meta::defs::mk_ident_from(&arg(stx, 1), id, true);
            Syntax::node(
                SourceInfo::none(),
                DECL_ID.get().clone(),
                LArray::from_vec(vec![
                    ident.raw().clone(),
                    slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![])),
                ]),
            )
        }
    };
    Ok(def_view(
        DefKind::Instance,
        stx,
        5,
        modifiers,
        decl_id,
        binders,
        LOption::some(ty),
        arg(stx, 5),
        LOption::none(),
    ))
}

/// `addTrace cls msg` at `CommandElabM`.
pub(crate) fn cmd_add_trace(
    m: &mut CommandM<'_>,
    cls: Name,
    msg: lean_types::lean::message::MessageData,
) -> CommandResult<()> {
    instance_imports::add_trace(m, cls, msg).map(|_| ())
}

lean_obj::import! {
    fn snapshot_transform(s: lean_obj::Obj, ctx: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Language_Snapshot_transform";
    fn snapshot_task_transform_with(t: lean_obj::Obj, f: lean_obj::Obj, ctx: &lean_obj::Obj) -> lean_obj::Obj =
        "l_Lean_Language_SnapshotTask_transformWith___redArg";
    pap fn snapshot_tree_transform_pap() -> lean_obj::closure::Closure = "l_Lean_Language_SnapshotTree_transform___boxed" / 2;
}

/// `instance : Language.ToSnapshotTree BodyProcessedSnapshot`: `toSnapshotTreeM s := return
/// ⟨← s.toSnapshot.transform, ← s.moreSnaps.mapM (·.transform)⟩`, a function of the snapshot and
/// the transformation context (its reader).
#[lean_obj::lean_export(
    "Lean.Elab.instToSnapshotTreeBodyProcessedSnapshot",
    module = "Lean.Elab.DefView"
)]
pub fn inst_to_snapshot_tree_body_processed_snapshot() -> lean_obj::Obj {
    use lean_obj::{LArray, Obj, Value};
    crate::elab::port_util::closure_fn(2, |args| {
        let s = args[0].ctor().expect("a BodyProcessedSnapshot");
        let ctx = &args[1];
        let element = snapshot_transform(s.field(0).clone(), ctx);
        let f = snapshot_tree_transform_pap().into_obj();
        let children: Vec<Obj> = LArray::<Obj>::cast_ref(s.field(3))
            .iter()
            .map(|t| snapshot_task_transform_with(t.clone(), f.clone(), ctx))
            .collect();
        Obj::new_ctor(0, [element, LArray::from_vec(children).into_obj()], 0).finish()
    })
    .into_obj()
}

// The `ToSnapshotTree` instances' compiled lambdas (src/Lean/Elab/DefView.lean:55-98) that their
// generated constants close over: the functions `toSnapshotTreeM` maps over the children, each
// applied to the transformation context (the reader's), and the trees' builders.

/// `xs.mapM g` in the instances' reader monad (`inst`), run on the context `ctx`.
fn map_children(
    inst: &lean_obj::Obj,
    g: &lean_obj::Obj,
    xs: lean_obj::Obj,
    ctx: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::{LArray, Obj, Value};
    let xs = LArray::<lean_types::init::core::NonScalar>::from_obj(xs);
    let n = xs.len();
    let act: Obj = slean_init::core_data::init::data::array::basic::array_map_m_unsafe_map(
        lean_types::init::prelude::Monad::from_obj(inst.clone()),
        g.clone(),
        n,
        0,
        xs,
    );
    lean_obj::closure::Closure::from_obj(act).apply1(ctx.clone())
}

/// `SnapshotTree.mk element children`.
fn snapshot_tree(element: lean_obj::Obj, children: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::Obj::new_ctor(0, [element, children], 0).finish()
}

/// `instToSnapshotTreeDefsParsedSnapshot._lam_0 f d ctx`: the definition's
/// `headerProcessedSnap.transformWith f`.
#[lean_obj::lean_export("Lean.Elab.instToSnapshotTreeDefsParsedSnapshot._lam_0", boxed)]
pub fn defs_parsed_snapshot_lam_0(
    f: lean_obj::Obj,
    d: lean_obj::Obj,
    ctx: &lean_obj::Obj,
) -> lean_obj::Obj {
    let task = d.ctor().expect("a DefParsed").field(1).clone();
    snapshot_task_transform_with(task, f, ctx)
}

/// `instToSnapshotTreeDefsParsedSnapshot._lam_1 inst g f s ctx`:
/// `⟨s.toSnapshot.transform, s.defs.mapM g ++ #[s.tacStx.transformWith f]⟩`.
#[lean_obj::lean_export("Lean.Elab.instToSnapshotTreeDefsParsedSnapshot._lam_1", boxed)]
pub fn defs_parsed_snapshot_lam_1(
    inst: lean_obj::Obj,
    g: lean_obj::Obj,
    f: lean_obj::Obj,
    s: lean_obj::Obj,
    ctx: &lean_obj::Obj,
) -> lean_obj::Obj {
    let c = s.ctor().expect("a DefsParsedSnapshot");
    let element = snapshot_transform(c.field(0).clone(), ctx);
    let children = map_children(&inst, &g, c.field(1).clone(), ctx);
    let extra = snapshot_task_transform_with(c.field(2).clone(), f, ctx);
    let arr = lean_obj::LArray::<lean_obj::Obj>::from_obj(children).push(extra);
    snapshot_tree(element, lean_obj::Value::into_obj(arr))
}

/// `instToSnapshotTreeHeaderProcessedSnapshot._lam_0 f t ctx`: `t.transformWith f`.
#[lean_obj::lean_export("Lean.Elab.instToSnapshotTreeHeaderProcessedSnapshot._lam_0", boxed)]
pub fn header_processed_snapshot_lam_0(
    f: lean_obj::Obj,
    t: lean_obj::Obj,
    ctx: &lean_obj::Obj,
) -> lean_obj::Obj {
    snapshot_task_transform_with(t, f, ctx)
}

/// `instToSnapshotTreeHeaderProcessedSnapshot._lam_2 inst g f h s ctx`: `⟨s.toSnapshot.transform,
/// (s.tacSnap?.toArray.mapM g) ++ #[s.bodySnap.transformWith f] ++ (s.moreSnaps.mapM h)⟩`.
#[lean_obj::lean_export("Lean.Elab.instToSnapshotTreeHeaderProcessedSnapshot._lam_2", boxed)]
pub fn header_processed_snapshot_lam_2(
    inst: lean_obj::Obj,
    g: lean_obj::Obj,
    f: lean_obj::Obj,
    h: lean_obj::Obj,
    s: lean_obj::Obj,
    ctx: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::{LArray, Obj, Value};
    let c = s.ctor().expect("a HeaderProcessedSnapshot");
    let element = snapshot_transform(c.field(0).clone(), ctx);
    let tac: Vec<Obj> = match c.field(4).ctor() {
        Some(some) => vec![some.field(0).clone()],
        None => Vec::new(),
    };
    let tacs = map_children(&inst, &g, LArray::from_vec(tac).into_obj(), ctx);
    let body = snapshot_task_transform_with(c.field(6).clone(), f, ctx);
    let more = map_children(&inst, &h, c.field(7).clone(), ctx);
    let mut children: Vec<Obj> = LArray::<Obj>::from_obj(tacs).iter().cloned().collect();
    children.push(body);
    children.extend(LArray::<Obj>::from_obj(more).iter().cloned());
    snapshot_tree(element, LArray::from_vec(children).into_obj())
}

/// `instToSnapshotTreeBodyProcessedSnapshot._lam_0 f t ctx`: `t.transformWith f`.
#[lean_obj::lean_export("Lean.Elab.instToSnapshotTreeBodyProcessedSnapshot._lam_0", boxed)]
pub fn body_processed_snapshot_lam_0(
    f: lean_obj::Obj,
    t: lean_obj::Obj,
    ctx: &lean_obj::Obj,
) -> lean_obj::Obj {
    snapshot_task_transform_with(t, f, ctx)
}

/// `instToSnapshotTreeBodyProcessedSnapshot._lam_1 inst g s ctx`: `⟨s.toSnapshot.transform,
/// s.moreSnaps.mapM g⟩`.
#[lean_obj::lean_export("Lean.Elab.instToSnapshotTreeBodyProcessedSnapshot._lam_1", boxed)]
pub fn body_processed_snapshot_lam_1(
    inst: lean_obj::Obj,
    g: lean_obj::Obj,
    s: lean_obj::Obj,
    ctx: &lean_obj::Obj,
) -> lean_obj::Obj {
    let c = s.ctor().expect("a BodyProcessedSnapshot");
    let element = snapshot_transform(c.field(0).clone(), ctx);
    let children = map_children(&inst, &g, c.field(3).clone(), ctx);
    snapshot_tree(element, children)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        fn f_l_readert_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_ReaderT_instMonad___redArg";
        pap fn p_l_id_instmonad_lam_0_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__0" / 4;
        pap fn p_l_id_instmonad_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__1___boxed" / 4;
        pap fn p_l_id_instmonad_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__2___boxed" / 2;
        pap fn p_l_id_instmonad_lam_3_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__3" / 4;
        pap fn p_l_id_instmonad_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__4___boxed" / 4;
        pap fn p_l_id_instmonad_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__5___boxed" / 4;
        pap fn p_l_id_instmonad_lam_6_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__6" / 4;
        pap fn p_l_lean_elab_insttosnapshottreebodyprocessedsnapshot_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_instToSnapshotTreeBodyProcessedSnapshot___lam__0___boxed" / 3;
        pap fn p_l_lean_elab_insttosnapshottreebodyprocessedsnapshot_lam_1_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_instToSnapshotTreeBodyProcessedSnapshot___lam__1___boxed" / 4;
        pap fn p_l_lean_elab_insttosnapshottreedefsparsedsnapshot_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_instToSnapshotTreeDefsParsedSnapshot___lam__0___boxed" / 3;
        pap fn p_l_lean_elab_insttosnapshottreedefsparsedsnapshot_lam_1_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_instToSnapshotTreeDefsParsedSnapshot___lam__1___boxed" / 5;
        pap fn p_l_lean_elab_insttosnapshottreeheaderprocessedsnapshot_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_instToSnapshotTreeHeaderProcessedSnapshot___lam__0___boxed" / 3;
        pap fn p_l_lean_elab_insttosnapshottreeheaderprocessedsnapshot_lam_2_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_instToSnapshotTreeHeaderProcessedSnapshot___lam__2___boxed" / 6;
        pap fn p_l_lean_elab_tactic_insttosnapshottreetacticparsedsnapshot_go_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_instToSnapshotTreeTacticParsedSnapshot_go___boxed" / 2;
        pap fn p_l_lean_language_insttosnapshottreeoption_redarg_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Language_instToSnapshotTreeOption___redArg___lam__0___boxed" / 3;
        pap fn p_l_lean_language_snapshottree_transform_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Language_SnapshotTree_transform___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.instImpl._@.Lean.Elab.DefView.2042677648._hygCtx._hyg.24", module = "Lean.Elab.DefView")] pub c_l_lean_elab_instimpl_00_x40_lean_elab_defview_2042677648_hygctx_hyg_21 "Lean.Elab.instImpl._@.Lean.Elab.DefView.2042677648._hygCtx._hyg.24" = {
        let v344_x_1 = s("DefsParsedSnapshot");
        let v344_x_2 = s("Elab");
        let v344_x_3 = s("Lean");
        f_l_lean_name_mkstr3(v344_x_3.clone(), v344_x_2.clone(), v344_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_insttosnapshottreebodyprocessedsnapshot_closed_10 "Lean.Elab.instToSnapshotTreeBodyProcessedSnapshot._closed_10" = {
        let v360_x_1 = obj(p_l_id_instmonad_lam_6_0());
        let v359_x_1 = obj(p_l_id_instmonad_lam_5_boxed_0());
        let v359_x_2 = obj(p_l_id_instmonad_lam_4_boxed_0());
        let v359_x_3 = obj(p_l_id_instmonad_lam_3_0());
        let v359_x_4 = obj(p_l_id_instmonad_lam_2_boxed_0());
        let v358_x_1 = obj(p_l_id_instmonad_lam_1_boxed_0());
        let v358_x_2 = obj(p_l_id_instmonad_lam_0_0());
        let v359_x_5 = ctor(0, [v358_x_2.clone(), v358_x_1.clone()], 0).finish();
        let v360_x_2 = ctor(0, [v359_x_5.clone(), v359_x_4.clone(), v359_x_3.clone(), v359_x_2.clone(), v359_x_1.clone()], 0).finish();
        let x_1 = ctor(0, [v360_x_2.clone(), v360_x_1.clone()], 0).finish();
        f_l_readert_instmonad_redarg(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_insttosnapshottreebodyprocessedsnapshot_closed_12 "Lean.Elab.instToSnapshotTreeBodyProcessedSnapshot._closed_12" = {
        let x_1 = obj(p_l_lean_language_snapshottree_transform_boxed_0());
        obj(p_l_lean_elab_insttosnapshottreebodyprocessedsnapshot_lam_0_boxed_1(x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.instToSnapshotTreeDefsParsedSnapshot", module = "Lean.Elab.DefView")] pub c_l_lean_elab_insttosnapshottreedefsparsedsnapshot "Lean.Elab.instToSnapshotTreeDefsParsedSnapshot" = {
        let v361_x_1 = c_l_lean_elab_insttosnapshottreeheaderprocessedsnapshot();
        let v362_x_1 = obj(p_l_lean_language_insttosnapshottreeoption_redarg_lam_0_boxed_1(v361_x_1.clone()));
        let v363_x_1 = obj(p_l_lean_elab_insttosnapshottreedefsparsedsnapshot_lam_0_boxed_1(v362_x_1.clone()));
        let v363_x_2 = c_l_lean_elab_insttosnapshottreebodyprocessedsnapshot_closed_10();
        let v363_x_3 = obj(p_l_lean_language_snapshottree_transform_boxed_0());
        obj(p_l_lean_elab_insttosnapshottreedefsparsedsnapshot_lam_1_boxed_2(v363_x_2.clone(), v363_x_1.clone(), v363_x_3))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.instToSnapshotTreeHeaderProcessedSnapshot", module = "Lean.Elab.DefView")] pub c_l_lean_elab_insttosnapshottreeheaderprocessedsnapshot "Lean.Elab.instToSnapshotTreeHeaderProcessedSnapshot" = {
        let v367_x_1 = c_l_lean_elab_insttosnapshottreebodyprocessedsnapshot_closed_12();
        let v352_x_1 = c_l_lean_elab_insttosnapshottreebodyprocessedsnapshot_closed_12();
        let v352_x_2 = c_l_lean_elab_insttosnapshottreebodyprocessedsnapshot_closed_10();
        let v366_x_1 = obj(p_l_lean_elab_insttosnapshottreebodyprocessedsnapshot_lam_1_boxed_2(v352_x_2.clone(), v352_x_1.clone()));
        let v367_x_2 = obj(p_l_lean_language_insttosnapshottreeoption_redarg_lam_0_boxed_1(v366_x_1.clone()));
        let v365_x_1 = obj(p_l_lean_elab_tactic_insttosnapshottreetacticparsedsnapshot_go_boxed_0());
        let v367_x_3 = obj(p_l_lean_elab_insttosnapshottreeheaderprocessedsnapshot_lam_0_boxed_1(v365_x_1.clone()));
        let v367_x_4 = c_l_lean_elab_insttosnapshottreebodyprocessedsnapshot_closed_10();
        obj(p_l_lean_elab_insttosnapshottreeheaderprocessedsnapshot_lam_2_boxed_4(v367_x_4.clone(), v367_x_3.clone(), v367_x_2.clone(), v367_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.instTypeNameDefsParsedSnapshot", module = "Lean.Elab.DefView")] pub c_l_lean_elab_insttypenamedefsparsedsnapshot "Lean.Elab.instTypeNameDefsParsedSnapshot" = { c_l_lean_elab_instimpl_00_x40_lean_elab_defview_2042677648_hygctx_hyg_21() } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "def_view/derived.rs"]
pub mod derived;
