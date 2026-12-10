//! Port of Lean v4.36.0's `src/Lean/Linter/Extra/UnreachableTactic.lean` (Copyright Mario
//! Carneiro, Apache 2.0) on lean-obj's safe API: the `unreachableTactic` linter: the tactic
//! syntaxes of the command (`getTactics`) less the ones the info trees ran
//! (`eraseUsedTactics`), linted outermost first (`unreachableTacticLinter._lam_0`).

#![forbid(unsafe_code)]

use lean_containers::hash_map::HashMapExt;
use lean_containers::hash_set::HashSetExt;
use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, SyntaxView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::{InfoTree, InfoTreeView, InfoView};
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::MessageData;
use lean_types::lean::syntax::Range;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type IoResult<T> = Result<T, lean_types::init::system::io_error::Error>;
type TacMap = HashMap<Range, Syntax>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `getLinterOptions` at `CommandElabM`, as compiled `unreachableTacticLinter` specializes it.
    fn get_linter_options(m: &mut CommandM<'_>) -> Result<LinterOptions, Exception> =
        "l_Lean_Linter_getLinterOptions___at___00Lean_Linter_Extra_UnreachableTactic_unreachableTacticLinter_spec__1"(m..2);
    /// `getInfoTrees` at `CommandElabM`.
    fn get_info_trees(m: &mut CommandM<'_>) -> Result<PersistentArray<InfoTree>, Exception> =
        "l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Extra_UnreachableTactic_unreachableTacticLinter_spec__5"(m..2);
    /// `logLintIf` at `CommandElabM`.
    fn log_lint_if(m: &mut CommandM<'_>, opt: Obj, stx: Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_Linter_logLintIf___at___00Lean_Linter_Extra_UnreachableTactic_unreachableTacticLinter_spec__9"(opt, stx, msg, m..2);
}

lean_obj::global! {
    /// `linter.extra.unreachableTactic : Lean.Option Bool`.
    pub static LINTER_UNREACHABLE_TACTIC: Obj = "l_Lean_Linter_Extra_linter_extra_unreachableTactic";
    /// `ignoreTacticKindsRef : IO.Ref NameHashSet`.
    pub static IGNORE_TACTIC_KINDS_REF: Obj = "l_Lean_Linter_Extra_UnreachableTactic_ignoreTacticKindsRef";
}

/// `isIgnoreTacticKind ignoreTacticKinds k`: a quotation, or a kind of the set.
pub fn is_ignore_tactic_kind(ignore: &HashSet<Name>, k: &Name) -> bool {
    match k.view() {
        NameView::Str { str, .. } if str.as_str() == "quot" => true,
        _ => ignore.contains(k),
    }
}

/// `addIgnoreTacticKind kind`.
pub fn add_ignore_tactic_kind(kind: Name) -> IoResult<()> {
    let r = lean_obj::monad::LeanRef::<HashSet<Name>>::new(IGNORE_TACTIC_KINDS_REF.get().clone())
        .ok_or_else(|| {
        lean_calls::init::system::io_error::user_error(LString::new("not an IO.Ref"))
    })?;
    r.modify(|s| s.insert(kind));
    Ok(())
}

/// `stx.getRange? (canonicalOnly := true)`.
fn canonical_range(stx: &Syntax) -> Option<Range> {
    lean_calls::lean::syntax::syntax_get_range_q(stx, true)
        .get()
        .cloned()
}

/// `getTactics ignoreTacticKinds isTacKind stx`: every node of a tactic kind with a canonical
/// range, by range (children first, except under an ignored kind).
pub fn get_tactics(
    ignore: &HashSet<Name>,
    is_tac_kind: &dyn Fn(&Name) -> bool,
    stx: &Syntax,
    map: TacMap,
) -> TacMap {
    let SyntaxView::Node { kind, args, .. } = stx.view() else {
        return map;
    };
    let mut map = map;
    if !is_ignore_tactic_kind(ignore, kind) {
        for a in args.iter() {
            map = get_tactics(ignore, is_tac_kind, a, map);
        }
    }
    if is_tac_kind(kind) {
        if let Some(r) = canonical_range(stx) {
            map = map.insert(r, stx.clone());
        }
    }
    map
}

/// `eraseUsedTactics t`: the ranges of the tactics the info tree ran removed.
pub fn erase_used_tactics(t: &InfoTree, map: TacMap) -> TacMap {
    use lean_types::lean::elab::info_tree::types::{ElabInfoApi as _, TacticInfoApi as _};
    match t.view() {
        InfoTreeView::Node { i, children } => {
            let mut map = map;
            if let InfoView::OfTacticInfo { i: ti } = i.view() {
                if let Some(r) = canonical_range(ti.to_elab_info().stx()) {
                    map = map.erase(&r);
                }
            }
            erase_used_tactics_list(children, map)
        }
        InfoTreeView::Context { t, .. } => erase_used_tactics(t, map),
        _ => map,
    }
}

/// `eraseUsedTacticsList trees`.
pub fn erase_used_tactics_list(trees: &PersistentArray<InfoTree>, map: TacMap) -> TacMap {
    let ts: Vec<InfoTree> = trees.foldl(Vec::new(), |mut v, t| {
        v.push(t.clone());
        v
    });
    ts.iter().fold(map, |m, t| erase_used_tactics(t, m))
}

/// `unreachableTacticLinter.run stx`.
pub fn run(m: &mut CommandM<'_>, inst: &Obj, stx: &Syntax) -> Result<(), Exception> {
    use lean_containers::phash_map::PersistentHashMapExt;
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::parser::basic::ParserCategoryApi as _;
    use lean_types::lean::parser::extension::StateApi as _;
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let lo = get_linter_options(m)?;
    let enabled = m.with_state(|st| st.info_state().enabled());
    if !(crate::init::get_linter_value(
        &name(&["linter", "extra", "unreachableTactic"]),
        false,
        &lo,
    ) && enabled)
    {
        return Ok(());
    }
    if m.with_state(|st| lean_calls::lean::message::has_errors(st.messages())) {
        return Ok(());
    }
    let env = m.with_state(|st| st.env().clone());
    let ext = lean_calls::lean::parser::extension::PARSER_EXTENSION.get();
    let async_mode = ext.ext().to_env_extension().async_mode();
    let state: lean_types::lean::parser::extension::State =
        lean_calls::lean::scoped_env_extension::get_state(
            &lean_types::init::prelude::Inhabited::from_obj(inst.clone()),
            ext,
            env,
            async_mode,
            false,
        );
    let cats = state.categories();
    let Some(tactics) = cats.find(&name(&["tactic"])).map(|c| c.kinds().clone()) else {
        return Ok(());
    };
    let Some(convs) = cats.find(&name(&["conv"])).map(|c| c.kinds().clone()) else {
        return Ok(());
    };
    let trees = get_info_trees(m)?;
    let ignore =
        lean_obj::monad::LeanRef::<HashSet<Name>>::new(IGNORE_TACTIC_KINDS_REF.get().clone())
            .map(|r| r.get())
            .unwrap_or_else(HashSet::empty);
    let is_tac = |k: &Name| tactics.contains(k) || convs.contains(k);
    let map = get_tactics(&ignore, &is_tac, stx, HashMap::empty());
    let map = erase_used_tactics_list(&trees, map);
    let mut unreachable: Vec<(Range, Syntax)> = map.fold(Vec::new(), |mut v, r, s| {
        v.push((r.clone(), s.clone()));
        v
    });
    // `qsort` by `(start, -stop)`: the ranges are distinct map keys, so the order is total.
    let pos = |r: &Range| {
        (
            r.start().byte_idx().to_small().unwrap_or(usize::MAX),
            r.stop().byte_idx().to_small().unwrap_or(usize::MAX),
        )
    };
    unreachable.sort_by(|a, b| {
        let (sa, ea) = pos(&a.0);
        let (sb, eb) = pos(&b.0);
        sa.cmp(&sb).then(eb.cmp(&ea))
    });
    let mut last = (0usize, 0usize);
    for (r, stx) in unreachable {
        let (start, stop) = pos(&r);
        if last.0 <= start && stop <= last.1 {
            continue;
        }
        let msg = lean_calls::lean::message::string_to_message_data(LString::new(
            "this tactic is never executed",
        ));
        log_lint_if(m, LINTER_UNREACHABLE_TACTIC.get().clone(), stx, msg)?;
        last = (start, stop);
    }
    Ok(())
}

/// Port entries of the `unreachableTactic` linter.
pub mod entries {
    use super::*;

    /// `UnreachableTactic.isIgnoreTacticKind`.
    pub fn is_ignore_tactic_kind(ignore: &HashSet<Name>, k: &Name) -> bool {
        super::is_ignore_tactic_kind(ignore, k)
    }
    /// `UnreachableTactic.addIgnoreTacticKind`.
    pub fn add_ignore_tactic_kind(kind: Name) -> IoResult<()> {
        super::add_ignore_tactic_kind(kind)
    }
    /// `unreachableTacticLinter._lam_0` (`run`'s body under `withSetOptionIn`, given the parser
    /// extension's `Inhabited` state).
    pub fn lam_0(m: &mut CommandM<'_>, inst: &Obj, stx: Obj) -> Result<Obj, Exception> {
        run(m, inst, &Syntax::from_obj(stx))?;
        Ok(Obj::boxed(0))
    }
}

/// Port entries of the `M` (`StateRefT (Std.HashMap Range Syntax) IO`) traversals, the state in
/// the reference `r`.
pub mod m_entries {
    use super::*;
    use lean_obj::Value;

    type StateRef = lean_types::init::system::st::Ref<Obj, TacMap>;

    fn state(r: &StateRef) -> IoResult<lean_obj::monad::LeanRef<TacMap>> {
        lean_obj::monad::LeanRef::<TacMap>::new(r.obj().clone()).ok_or_else(|| {
            lean_calls::init::system::io_error::user_error(LString::new("not an ST.Ref"))
        })
    }

    /// `UnreachableTactic.getTactics`.
    pub fn get_tactics(
        ignore: HashSet<Name>,
        is_tac_kind: Obj,
        stx: Syntax,
        r: &StateRef,
    ) -> IoResult<()> {
        let f = lean_obj::closure::Closure::from_obj(is_tac_kind);
        let is_tac = |k: &Name| f.apply1(k.clone().into_obj()).unbox().unwrap_or(0) != 0;
        let st = state(r)?;
        st.modify(|m| super::get_tactics(&ignore, &is_tac, &stx, m));
        Ok(())
    }
    /// `UnreachableTactic.eraseUsedTactics`.
    pub fn erase_used_tactics(t: InfoTree, r: &StateRef) -> IoResult<()> {
        let st = state(r)?;
        st.modify(|m| super::erase_used_tactics(&t, m));
        Ok(())
    }
    /// `UnreachableTactic.eraseUsedTacticsList`.
    pub fn erase_used_tactics_list(trees: PersistentArray<InfoTree>, r: &StateRef) -> IoResult<()> {
        let st = state(r)?;
        st.modify(|m| super::erase_used_tactics_list(&trees, m));
        Ok(())
    }
}
