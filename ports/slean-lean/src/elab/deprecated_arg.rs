//! Port of Lean v4.37.0's `src/Lean/Elab/DeprecatedArg.lean` (Apache 2.0): the deprecated-parameter
//! table and its message. The option, the environment extension and the `deprecated_arg` attribute
//! are startup code.

use lean_obj::{Obj, Value};
use lean_types::OptionApi as _;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::deprecated_arg::{DeprecatedArgEntry, DeprecatedArgEntryApi as _};
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use slean_rt::containers::tree_map::TreeMapExt as _;

/// `addDeprecatedArgEntry s e` (private in Lean): `e` under its declaration and old parameter name.
#[lean_obj::lean_export("_private.Lean.Elab.DeprecatedArg.0.Lean.Elab.addDeprecatedArgEntry")]
pub fn add_deprecated_arg_entry(s: Obj, e: DeprecatedArgEntry) -> Obj {
    let cmp = slean_rt::containers::name::quick_cmp;
    let s = TreeMap::<Name, TreeMap<Name, DeprecatedArgEntry>>::from_obj(s);
    let decl = e.decl_name().clone();
    let inner = s.get(cmp, &decl).cloned().unwrap_or_else(TreeMap::empty);
    let inner = inner.insert(cmp, e.old_arg().clone(), e);
    s.insert(cmp, decl, inner).into_obj()
}

/// `findDeprecatedArg? env declName argName`: the deprecation entry of the parameter, if any.
#[lean_obj::lean_export("Lean.Elab.findDeprecatedArg?", boxed)]
pub fn find_deprecated_arg_q(
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
    arg_name: &Name,
) -> lean_types::Option<DeprecatedArgEntry> {
    use lean_types::lean::environment::EnvExtensionApi as _;
    let cmp = slean_rt::containers::name::quick_cmp;
    let ext = crate::lean_globals::lean::elab::deprecated_arg::DEPRECATED_ARG_EXT.get();
    let to_env_ext = lean_types::lean::environment::EnvExtension::<Obj>::cast_ref(
        ext.ctor()
            .expect("PersistentEnvExtension: a constructor")
            .field(0),
    );
    let empty = TreeMap::<Name, Obj>::empty().into_obj();
    let state: TreeMap<Name, TreeMap<Name, DeprecatedArgEntry>> =
        ::lean_obj::retype(crate::env::env_extension::simple_state_ref(
            lean_types::init::prelude::Inhabited::from_obj(empty),
            ext,
            &env,
            to_env_ext.async_mode(),
            &<Name as lean_types::init::prelude::NameApi>::anonymous(),
        ));
    match state
        .get(cmp, decl_name)
        .and_then(|inner| inner.get(cmp, arg_name).cloned())
    {
        Some(e) => lean_types::Option::some(e),
        None => lean_types::Option::none(),
    }
}

/// `formatDeprecatedArgMsg entry`: ``parameter `old` of `decl` has been deprecated`` (with the
/// replacement and the text when the entry has them).
#[lean_obj::lean_export("Lean.Elab.formatDeprecatedArgMsg")]
pub fn format_deprecated_arg_msg(entry: DeprecatedArgEntry) -> MessageData {
    let s = |t: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(t))
    };
    let c = MessageData::compose;
    let base = c(
        c(
            c(
                c(
                    s("parameter `"),
                    crate::data::vocab::message::message_of_name(entry.old_arg().clone()),
                ),
                s("` of `"),
            ),
            crate::data::vocab::message_format::of_const_name_port(
                entry.decl_name().clone(),
                false,
            ),
        ),
        match entry.new_arg_q().get() {
            None => s("` has been deprecated"),
            Some(_) => s("` has been deprecated, use `"),
        },
    );
    let base = match entry.new_arg_q().get() {
        None => base,
        Some(n) => c(
            c(
                base,
                crate::data::vocab::message::message_of_name(n.clone()),
            ),
            s("` instead"),
        ),
    };
    match entry.text_q().get() {
        None => base,
        Some(t) => c(
            base,
            c(
                s(": "),
                crate::data::vocab::message_format::string_to_message_data_port(t.clone()),
            ),
        ),
    }
}
