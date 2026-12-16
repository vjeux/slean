//! Port of Lake's `Lake.Toml.Load` (`src/lake/Lake/Toml/Load.lean`): `loadToml`, which parses a
//! TOML document with Lake's TOML grammar and elaborates it (`elabToml`) into a table, in a
//! `CoreM` context made from the input alone. Lake code is not under a heartbeat budget.
//!
//! The context is the default one `{fileName, fileMap}` denotes, and the state `{env}`'s, as the
//! compiled closed constants build them (`cargo xtask abi-gen --ir-resolve Lake.Toml.Load
//! loadToml`): empty options, no namespace or open declarations, the frontend's first macro scope,
//! the inherited trace options, and the kernel's diagnostics switched to the (empty) options' as
//! `CoreM.run` does.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::message::MessageLog;
use lean_types::lean::parser::types::{InputContext, ParserModuleContext, ParserModuleContextApi};
use lean_types::{List, ListApi};

lean_obj::import! {
    /// `Lake.Toml.elabToml` (`CoreM Table`)
    fn elab_toml(stx: Syntax, ctx: &Obj, sref: &Obj) -> Obj = "l_Lake_Toml_elabToml";
    /// `ST.Prim.mkRef`
    fn mk_ref(a: Obj) -> Obj = "lean_st_mk_ref";
    /// `ST.Prim.Ref.get`
    fn ref_get(r: &Obj) -> Obj = "lean_st_ref_get";
    /// `ST.Prim.Ref.set` (as a swap, dropping the old value)
    fn ref_swap(r: &Obj, a: Obj) -> Obj = "lean_st_ref_swap";
}

lean_obj::global! {
    pub static TOML: Obj = "l_Lake_Toml_toml";
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `mkParserErrorMessage ictx s e`, the port called directly: it takes `ictx` owned (spec 031
/// FR84; through its symbol with `ictx` borrowed, a parse error freed the input context once too
/// often, and a `lakefile.toml` syntax error crashed every command).
fn parser_error_message(ictx: &InputContext, s: &Obj, e: Obj) -> Obj {
    crate::util::message::mk_parser_error_message(
        ictx.clone(),
        lean_types::lean::parser::types::ParserState::cast_ref(s),
        lean_types::lean::parser::types::Error::from_obj(e),
    )
    .into_obj()
}

/// `MessageLog.empty.add msg`.
fn single(msg: Obj) -> MessageLog {
    slean_lean::data::vocab::message::add(
        lean_types::lean::message::BaseMessage::from_obj(msg),
        slean_lean::lean_globals::lean::message::EMPTY.get().clone(),
    )
}

/// An empty `PersistentHashMap` (its root, an empty entries node).
fn phash_map_empty() -> Obj {
    let entries = slean_lean::data::data::persistent_hash_map::mk_empty_entries_array();
    Obj::new_ctor(0, [entries.into_obj()], 0).finish()
}

/// An empty `PersistentArray`.
fn parray_empty() -> Obj {
    slean_lean::data::data::persistent_array::empty().into_obj()
}

/// `{ traces := traces, tid := 0 }`: a `TraceState` (Lean's layout: the `traces` object, then the
/// `tid` scalar).
pub fn empty_trace_state(traces: Obj) -> Obj {
    use lean_types::lean::util::trace::{TraceState, TraceStateApi as _};
    TraceState::mk(0, Value::from_obj(traces)).into_obj()
}

/// `{env}`: the `Core.State` of an environment, every other field its default.
pub(crate) fn core_state(env: Obj) -> Obj {
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
    use lean_types::lean::core_m::{
        Cache, CacheApi as _, DeclNameGenerator, DeclNameGeneratorApi as _, State, StateApi as _,
    };
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    let next_macro_scope = slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
        .get()
        .clone()
        .add(&Nat::from_u64(1));
    let ngen = NameGenerator::mk(
        Name::str(Name::anonymous(), LString::new("_uniq")),
        Nat::from_u64(1),
    );
    let aux_ngen = DeclNameGenerator::mk(Name::anonymous(), Nat::from_u64(1), List::nil());
    let trace_state = empty_trace_state(parray_empty());
    // `{ instLevelType := {}, instLevelValue := {} }`
    let cache = Cache::mk(
        Value::from_obj(phash_map_empty()),
        Value::from_obj(phash_map_empty()),
    );
    let messages = slean_lean::lean_globals::lean::message::EMPTY.get().clone();
    // `{ enabled := true, assignment := {}, lazyAssignment := {}, trees := {} }`
    let info_state = InfoState::mk(
        true,
        Value::from_obj(phash_map_empty()),
        Value::from_obj(phash_map_empty()),
        Value::from_obj(parray_empty()),
    );
    slean_version::if_else_ge_4_36!({
        {
            use lean_types::lean::core_m::{RecordedDeps, RecordedDepsApi as _};
            let nat0 = || Nat::from_u64(0);
            let recorded_deps = RecordedDeps::mk(
                LArray::new(),
                slean_lean::lean_globals::lean::data::options::EMPTY.get().clone(),
                LArray::new(),
                nat0(),
                nat0(),
                nat0(),
            );
            State::mk(
                Value::from_obj(env),
                next_macro_scope,
                ngen,
                aux_ngen,
                Value::from_obj(trace_state),
                cache,
                recorded_deps,
                messages,
                info_state,
                LArray::new(),
            )
            .into_obj()
        }
    } else {
        State::mk(
            Value::from_obj(env),
            next_macro_scope,
            ngen,
            aux_ngen,
            Value::from_obj(trace_state),
            cache,
            messages,
            info_state,
            LArray::new(),
        )
        .into_obj()
    })
}

/// `{fileName, fileMap}`: the `Core.Context` of an input, every other field its default.
pub(crate) fn core_context(file_name: Obj, file_map: Obj) -> Obj {
    let options = slean_lean::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    // `maxRecDepth.get {}`: the option's default value.
    let max_rec_depth = field(
        slean_lean::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH
            .get()
            .as_obj(),
        1,
    )
    .clone();
    let max_heartbeats = slean_lean::env::core_m::get_max_heartbeats(&options);
    let flags = slean_lean::env::core_m::option_flags_of_options(&options);
    let inherited =
        ref_get(slean_lean::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS.get());
    let cold = Obj::new_ctor(
        0,
        [
            file_name,
            file_map,
            options.into_obj(),
            max_rec_depth,
            Name::anonymous().into_obj(),
            List::<Obj>::nil().into_obj(),
            Nat::from_u64(0).into_obj(),
            max_heartbeats.into_obj(),
            Name::anonymous().into_obj(),
            slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
                .get()
                .clone()
                .into_obj(),
            Obj::boxed(0),
            inherited,
        ],
        0,
    )
    .finish();
    // `currRecDepth := 0`, `ref := .missing`, the option flags, no suppressed errors or recording.
    slean_version::if_else_ge_4_36!({
        Obj::new_ctor(
            0,
            [
                cold,
                Nat::from_u64(0).into_obj(),
                quote_missing().into_obj(),
            ],
            4,
        )
        .u16(0, flags)
        .u8(2, 0)
        .u8(3, 0)
        .finish()
    } else {
        Obj::new_ctor(
            0,
            [
                cold,
                Nat::from_u64(0).into_obj(),
                quote_missing().into_obj(),
            ],
            2,
        )
        .u8(0, ((flags & 512) != 0) as u8)
        .u8(1, 0)
        .finish()
    })
}

/// `Lake.Toml.loadToml ictx`: the TOML table of the input, or the messages of its parse or
/// elaboration errors.
pub fn load_toml(ictx: InputContext) -> Result<Obj, MessageLog> {
    let ictx_obj = ictx.as_obj().clone();
    let env = match slean_lean::env::environment::mk_empty_environment(0) {
        Ok(env) => env,
        Err(e) => {
            // `m!"failed to initialize TOML environment: {e}"`
            let head = slean_lean::data::vocab::message_format::string_to_message_data_port(
                LString::new("failed to initialize TOML environment: "),
            );
            let text = slean_init::system::init::system::io_error::to_string(e);
            let body = slean_lean::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::from_obj(
                    Obj::new_ctor(3, [text.into_obj()], 0).finish(),
                ),
            );
            let msg = Obj::new_ctor(7, [head.into_obj(), body.into_obj()], 0).finish();
            return Err(single(
                crate::util::message::mk_message_no_pos(
                    ictx.clone(),
                    lean_types::lean::message::MessageData::from_obj(msg),
                    lean_types::lean::message::MessageSeverity::Error,
                )
                .into_obj(),
            ));
        }
    };
    let pmctx = ParserModuleContext::mk(
        env.clone(),
        slean_lean::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
        Name::anonymous(),
        List::nil(),
    );
    let p = field(TOML.get(), 1).clone();
    let input = LString::cast_ref(field(&ictx_obj, 0)).clone();
    let s0 = slean_lean::parser::safe::entries2::mk_parser_state(&input);
    let s = slean_lean::parser::safe::entries::parser_fn_run(
        p,
        ictx.clone(),
        pmctx,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            slean_lean::data::data::trie::empty(),
        )),
        s0,
    );
    let s_obj = s.as_obj().clone();
    if let Some(err) = field(&s_obj, 4).ctor().filter(|c| c.tag() == 1) {
        return Err(single(parser_error_message(
            &ictx,
            &s_obj,
            err.field(0).clone(),
        )));
    }
    let pos = lean_types::init::prelude::PosRaw::cast_ref(field(&s_obj, 2));
    if !slean_lean::parser::safe::entries::input_context_at_end(&ictx, pos) {
        // `{ expected := ["end of input"] }`
        let e = Obj::new_ctor(
            0,
            [
                quote_missing().into_obj(),
                LString::new("").into_obj(),
                List::from_vec(vec![LString::new("end of input")]).into_obj(),
            ],
            0,
        )
        .finish();
        return Err(single(parser_error_message(&ictx, &s_obj, e)));
    }
    let stx = slean_lean::parser::safe::entries::syntax_stack_back(
        lean_types::lean::parser::types::SyntaxStack::cast_ref(field(&s_obj, 0)),
    );
    let sref = mk_ref(core_state(env.into_obj()));
    // `CoreM.run`: the kernel's diagnostics follow the options' `diagnostics`.
    let diag = slean_lean::env::core_m::option_flags_of_options(
        slean_lean::lean_globals::lean::data::options::EMPTY.get(),
    ) & 512
        != 0;
    let st = ref_get(&sref);
    let st_env = lean_types::lean::environment::LeanEnvironment::cast_ref(field(&st, 0)).clone();
    if slean_lean::env::environment::kernel_is_diagnostics_enabled(&st_env) != diag {
        let env = slean_lean::env::environment::kernel_enable_diag(st_env, diag);
        let mut c = st.clone();
        let mut cc = c.make_mut().expect("a Core.State");
        cc.set(0, env.into_obj());
        // The cache is reset with the diagnostics setting.
        cc.set(
            5,
            Obj::new_ctor(0, [phash_map_empty(), phash_map_empty()], 0).finish(),
        );
        ref_swap(&sref, c);
    }
    drop(st);
    let ctx = core_context(field(&ictx_obj, 1).clone(), field(&ictx_obj, 2).clone());
    let r = elab_toml(stx, &ctx, &sref);
    match lean_obj::closure::decode_est_out(r) {
        Ok(t) => {
            let st = ref_get(&sref);
            let messages = {
                use lean_types::lean::core_m::{State, StateApi as _};
                State::cast_ref(&st).messages().clone()
            };
            if slean_lean::data::vocab::message::has_errors(&messages) {
                Err(messages)
            } else {
                Ok(t)
            }
        }
        Err(e) => Err(single(
            crate::util::message::mk_exception_message(
                ictx.clone(),
                lean_types::lean::exception::Exception::from_obj(e),
            )
            .into_obj(),
        )),
    }
}

/// `Syntax.missing`.
fn quote_missing() -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    Syntax::missing()
}
