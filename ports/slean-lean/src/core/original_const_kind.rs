//! Port of Lean v4.36.0's `src/Lean/OriginalConstKind.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the kind of a declaration as originally declared, not as exported.

use crate::env::environment::{constant_kind_of, is_name};
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::environment::{
    AsyncMode, ConstantKind, KernelEnvironment, KernelEnvironmentApi, LeanEnvironment, OLeanEntries,
};
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption};
use slean_rt::containers::PersistentHashMapExt as _;
use slean_rt::containers::const_map::ConstMapExt as _;

/// `OLeanLevel.exported`, `MapDeclarationExtension.find?`'s default level.
const EXPORTED: u8 = 0;

/// `getOriginalConstKind? env declName`: `privateConstKindsExt.find? (asyncMode := .local) env
/// declName <|> (env.setExporting false |>.findAsync? declName).map (·.kind)`.
#[lean_obj::lean_export("Lean.getOriginalConstKind?")]
pub fn get_original_const_kind_q(
    env: LeanEnvironment,
    decl_name: Name,
) -> LOption<Boxed<ConstantKind>> {
    let found = crate::core::ext_calls::find_q(
        Inhabited::mk(Boxed::new(ConstantKind::Defn)),
        crate::lean_globals::lean::original_const_kind::PRIVATE_CONST_KINDS_EXT.get(),
        env.clone(),
        decl_name.clone(),
        &AsyncMode::local(),
        EXPORTED,
    );
    if found.get().is_some() {
        return found;
    }
    match crate::env::environment::find_async_q(
        crate::env::environment::set_exporting(env, false),
        decl_name,
        false,
    )
    .get()
    {
        Some(c) => LOption::some(Boxed::new(c.kind())),
        None => LOption::none(),
    }
}

/// `wasOriginallyDefn env declName`: `getOriginalConstKind? env declName |>.map (· matches
/// .defn) |>.getD false`.
#[lean_obj::lean_export("Lean.wasOriginallyDefn", boxed)]
pub fn was_originally_defn(env: LeanEnvironment, decl_name: Name) -> bool {
    get_original_const_kind_q(env, decl_name)
        .get()
        .is_some_and(|k| k.get() == ConstantKind::Defn)
}

/// `wasOriginallyTheorem env declName`: as [`was_originally_defn`], for `.thm`.
#[lean_obj::lean_export("Lean.wasOriginallyTheorem", boxed)]
pub fn was_originally_theorem(env: LeanEnvironment, decl_name: Name) -> bool {
    get_original_const_kind_q(env, decl_name)
        .get()
        .is_some_and(|k| k.get() == ConstantKind::Thm)
}

/// What `privateConstKindsExt` says in the module with the constants of `kenv`: those of Lean's `entries` that are so of a constant of its own (spec 014 FR112). A theorem or a definition that
/// the kernel refuses stays as an axiom (`addDecl`'s `addAsAxiom`), and of a theorem whose statement is wrong there's nothing; but the table has what each was declared as, noted before that. Whoever
/// imports the module would be told so of the axiom, and of any constant of the other one's name, if the module has code of that name, which nobody knows here where `leanir` makes the code later.
/// What's no entry at all stays, and the module isn't written (`TakenIn::check_saved`).
pub(crate) fn those_that_are_so(
    entries: &OLeanEntries<Obj>,
    kenv: &KernelEnvironment,
) -> OLeanEntries<Obj> {
    let own = kenv.constants_unrecorded().local();
    let is_so = |entry: &Obj| {
        // (the file's own code can have put anything there, also something else that begins with a name and a number)
        let its = entry.ctor().filter(|its| its.tag() == 0);
        let Some([name, kind]) = its.map(|its| its.fields()) else {
            return true;
        };
        if !is_name(name) {
            return true;
        }
        let its = own.find(Name::cast_ref(name)).map(constant_kind_of);
        its.is_some_and(|its| kind.unbox() == Some(its as usize))
    };
    let of = |all: &Obj| {
        let all = LArray::<Obj>::cast_ref(all);
        if all.iter().all(is_so) {
            return all.clone().into_obj();
        }
        LArray::from_vec(all.iter().filter(|e| is_so(e)).cloned().collect()).into_obj()
    };
    let shown = of(entries.exported());
    // (one list for both, as Lean has it)
    let server = match entries.server().ptr_eq(entries.exported()) {
        true => shown.clone(),
        false => of(entries.server()),
    };
    OLeanEntries::mk(shown, server, of(entries.private()))
}
