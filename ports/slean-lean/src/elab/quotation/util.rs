//! Port of Lean v4.37.0's `src/Lean/Elab/Quotation/Util.lean` (Copyright (c) 2020 Sebastian
//! Ullrich, Apache 2.0): the pattern variables of syntax patterns.

use crate::elab::quot::{arg, is_of_kind, matches_null, name};
use lean_obj::{LArray, LString, LeanLazy};
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, SyntaxView, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::TermM;
use lean_types::{Option as LOption, OptionApi};
static HOLE: LeanLazy<Name> = LeanLazy::new(|| name(&["Lean", "Parser", "Term", "hole"]));
static IDENT: LeanLazy<Name> = LeanLazy::new(|| name(&["ident"]));
static NAMED_PATTERN: LeanLazy<Name> =
    LeanLazy::new(|| name(&["Lean", "Parser", "Term", "namedPattern"]));
static CHOICE: LeanLazy<Name> = LeanLazy::new(|| name(&["choice"]));

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn fail<T>(m: &mut TermM<'_>, r: &Syntax, msg: MessageData) -> Result<T, Exception> {
    crate::elab::log::term_throw_error_at(m, r, msg)
}

/// `for stx in stx.topDown (firstChoiceOnly := true)`: the nodes in pre-order, a choice node's
/// first alternative only.
fn top_down_first_choice(stx: &Syntax, out: &mut Vec<Syntax>) {
    out.push(stx.clone());
    if let SyntaxView::Node { kind, args: a, .. } = stx.view() {
        if lean_types::externs::init::prelude::name_beq(kind, CHOICE.get()) {
            // `args[0]!`
            let first = a.iter().next().cloned().unwrap_or_else(Syntax::missing);
            top_down_first_choice(&first, out);
        } else {
            for c in a.iter() {
                top_down_first_choice(c, out);
            }
        }
    }
}

/// `getAntiquotationIds stx`: the identifiers of the antiquotations of `stx`.
#[lean_obj::lean_export("Lean.Elab.Term.Quotation.getAntiquotationIds", boxed)]
pub fn get_antiquotation_ids(m: &mut TermM<'_>, stx: Syntax) -> Result<LArray<TSyntax>, Exception> {
    let mut ids = Vec::new();
    let mut nodes = Vec::new();
    top_down_first_choice(&stx, &mut nodes);
    for s in nodes {
        if (crate::data::vocab::syntax::is_antiquot(&s)
            || crate::data::vocab::syntax::is_token_antiquot(s.clone()))
            && !crate::data::vocab::syntax::is_escaped_antiquot(&s)
        {
            let anti = crate::data::vocab::syntax::get_antiquot_term(&s);
            if slean_init::core_data::init::prelude::syntax_is_ident(&anti) {
                ids.push(TSyntax::from_obj(lean_obj::Value::into_obj(anti)));
            } else if is_of_kind(&anti, HOLE.get()) {
            } else {
                return fail(m, &s, text("complex antiquotation not allowed here"));
            }
        }
    }
    Ok(LArray::from_vec(ids))
}

/// `getPatternVars stx`: the pattern variables (as identifiers) of a syntax pattern.
#[lean_obj::lean_export("Lean.Elab.Term.Quotation.getPatternVars", boxed)]
pub fn get_pattern_vars(m: &mut TermM<'_>, stx: Syntax) -> Result<LArray<Syntax>, Exception> {
    if crate::data::vocab::syntax::is_quot(&stx) {
        let ids = get_antiquotation_ids(m, stx)?;
        return Ok(LArray::from_vec(
            ids.iter()
                .map(|i| Syntax::from_obj(lean_obj::Value::into_obj(i.clone())))
                .collect(),
        ));
    }
    // `(_)`
    if is_of_kind(&stx, HOLE.get()) {
        return Ok(LArray::new());
    }
    // `($id:ident)`
    if is_of_kind(&stx, IDENT.get()) {
        return Ok(LArray::from_vec(vec![stx]));
    }
    // `($id:ident@$e)`
    if is_of_kind(&stx, NAMED_PATTERN.get())
        && is_of_kind(&arg(&stx, 0), IDENT.get())
        && matches_null(&arg(&stx, 2), 0)
    {
        let id = arg(&stx, 0);
        let vars = get_pattern_vars(m, arg(&stx, 3))?;
        return Ok(vars.push(id));
    }
    let msg = MessageData::compose(
        text("unsupported pattern in syntax match"),
        crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
            stx.clone(),
        )),
    );
    fail(m, &stx, msg)
}

/// `getPatternsVars pats`.
#[lean_obj::lean_export("Lean.Elab.Term.Quotation.getPatternsVars", boxed)]
pub fn get_patterns_vars(
    m: &mut TermM<'_>,
    pats: &LArray<Syntax>,
) -> Result<LArray<Syntax>, Exception> {
    let mut vars: Vec<Syntax> = Vec::new();
    for pat in pats.iter() {
        vars.extend(get_pattern_vars(m, pat.clone())?.iter().cloned());
    }
    Ok(LArray::from_vec(vars))
}

/// `getAntiquotKindSpec? antiquot`: the `"term"` atom of `$e:term`, if present.
#[lean_obj::lean_export("Lean.Elab.Term.Quotation.getAntiquotKindSpec?", boxed)]
pub fn get_antiquot_kind_spec_q(antiquot: &Syntax) -> LOption<Syntax> {
    let n = arg(&arg(antiquot, 3), 1);
    if slean_init::core_data::init::prelude::syntax_is_missing(&n) {
        LOption::none()
    } else {
        LOption::some(n)
    }
}

/// `resolveSectionVariable sectionVars id`: the section variable `id` (or a prefix of it, the
/// rest as projections) names, with `id`'s macro scopes (v4.37 moved it here from Quotation.lean).
pub fn resolve_section_variable(
    section_vars: &lean_obj::Obj,
    id: Name,
) -> lean_types::List<lean_types::Prod<Name, lean_types::List<LString>>> {
    use lean_types::ListApi as _;
    let view = slean_init::core_data::init::prelude::extract_macro_scopes(id);
    resolve_section_variable_loop(
        section_vars,
        &view,
        lean_types::init::prelude::MacroScopesViewApi::name(&view).clone(),
        lean_types::List::nil(),
    )
}

/// `resolveSectionVariable.loop`: from `id` (with `projs` already split off) up, `id` given the
/// extraction's macro scopes.
fn resolve_section_variable_loop(
    section_vars: &lean_obj::Obj,
    extraction_result: &lean_types::init::prelude::MacroScopesView,
    id: Name,
    projs: lean_types::List<LString>,
) -> lean_types::List<lean_types::Prod<Name, lean_types::List<LString>>> {
    use lean_types::init::prelude::{MacroScopesViewApi as _, NameView};
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use lean_types::{List, ListApi as _, Prod, ProdApi as _};
    use slean_rt::containers::TreeMapExt as _;
    let vars = <TreeMap<Name, Name> as lean_obj::Value>::cast_ref(section_vars);
    let mut cur = id;
    let mut projs: Vec<LString> = projs.iter().cloned().collect();
    loop {
        let NameView::Str { pre, str: s } = cur.view() else {
            return List::nil();
        };
        let (pre, s) = (pre.clone(), s.clone());
        let id = slean_init::core_data::init::prelude::macro_scopes_view_review(
            extraction_result.clone().with_name(cur.clone()),
        );
        if let Some(new_id) = vars.get(slean_rt::containers::name::quick_cmp, &id) {
            return List::from_vec(vec![Prod::new(new_id.clone(), List::from_vec(projs))]);
        }
        projs.insert(0, s);
        cur = pre;
    }
}

/// Port entries of `resolveSectionVariable`.
pub mod section_variable_entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.resolveSectionVariable", boxed)]
    pub fn resolve_section_variable(
        section_vars: &lean_obj::Obj,
        id: Name,
    ) -> lean_types::List<lean_types::Prod<Name, lean_types::List<LString>>> {
        super::resolve_section_variable(section_vars, id)
    }

    /// `resolveSectionVariable.loop`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.Util.0.Lean.Elab.Term.Quotation.resolveSectionVariable.loop",
        boxed
    )]
    pub fn resolve_section_variable_loop(
        section_vars: &lean_obj::Obj,
        extraction_result: &lean_types::init::prelude::MacroScopesView,
        id: Name,
        projs: lean_types::List<LString>,
    ) -> lean_types::List<lean_types::Prod<Name, lean_types::List<LString>>> {
        super::resolve_section_variable_loop(section_vars, extraction_result, id, projs)
    }
}
