//! Lean/ErrorExplanation.lean: the environment-taking getters of the error explanation table
//! (`getErrorExplanationRaw?`, `getErrorExplanationsRaw`).

use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use slean_rt::containers::TreeMapExt;

type LOption<T> = lean_types::Option<T>;
type Expl = lean_types::lean::error_explanation::ErrorExplanation;

/// `errorExplanationExt.getState env`: the explanations by name.
fn table(env: &LeanEnvironment) -> TreeMap<Name, Obj> {
    let ext = crate::lean_globals::lean::error_explanation::ERROR_EXPLANATION_EXT.get();
    let mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone();
    let s = crate::env::env_extension::simple_state_ref(
        Inhabited::mk(TreeMap::<Name, Obj>::empty().into_obj()),
        ext,
        env,
        &mode,
        &Name::anonymous(),
    );
    TreeMap::from_obj(s)
}
/// `getErrorExplanationRaw? env name`.
#[lean_obj::lean_export("Lean.getErrorExplanationRaw?", boxed)]
pub fn get_error_explanation_raw_q(env: LeanEnvironment, name: &Name) -> LOption<Expl> {
    LOption::from_option(
        table(&env)
            .get(slean_rt::containers::name::quick_cmp, name)
            .map(|x| Expl::cast_ref(x).clone()),
    )
}
/// `getErrorExplanationsRaw env`: the table ordered by the names' strings.
#[lean_obj::lean_export("Lean.getErrorExplanationsRaw")]
pub fn get_error_explanations_raw(env: LeanEnvironment) -> LArray<Prod<Name, Expl>> {
    let mut v: Vec<(String, Name, Obj)> = table(&env).foldl(Vec::new(), |mut v, k, x| {
        let s = slean_init::core_data::init::data::to_string::name::name_to_string(k.clone(), true)
            .as_str()
            .to_owned();
        v.push((s, k.clone(), x.clone()));
        v
    });
    crate::data::util::misc::lean_qsort(&mut v, &mut |a, b| a.0 < b.0);
    LArray::from_vec(
        v.into_iter()
            .map(|(_, k, x)| Prod::new(k, Expl::from_obj(x)))
            .collect(),
    )
}

/// `ErrorExplanation.summaryWithSeverity explan`:
/// `s!"({explan.metadata.severity}) {explan.metadata.summary}"` (`MessageSeverity.toString`).
#[lean_obj::lean_export("Lean.ErrorExplanation.summaryWithSeverity", boxed)]
pub fn summary_with_severity(explan: &Expl) -> lean_obj::LString {
    use lean_types::lean::error_explanation::{ErrorExplanationApi as _, MetadataApi as _};
    use lean_types::lean::message::MessageSeverity as S;
    let m = explan.metadata();
    let severity = match m.severity() {
        S::Information => "information",
        S::Warning => "warning",
        S::Error => "error",
    };
    lean_obj::LString::new(&format!("({severity}) {}", m.summary().as_str()))
}
