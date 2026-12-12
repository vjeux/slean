//! Startup code of `Lean.PrettyPrinter.Delaborator.Options`
//! (`src/Lean/PrettyPrinter/Delaborator/Options.lean`): its 49 `register_builtin_option`s'
//! `initFn`s (each registers the option and returns it; `ref := decl_name%`, the option's `Lean.…`
//! constant). The getters stay in `delab_options.rs`. Ported by compiler-ir for runtime (the
//! coordinator's startup work).

slean_data::builtin_options! {
    namespace "Lean";
    init_fn_pp_max_steps = "pp.maxSteps": Nat = 5000,
        "(pretty printer) maximum number of expressions to visit, after which terms will pretty print as `⋯`";
    init_fn_pp_all = "pp.all": Bool = false,
        "(pretty printer) display coercions, implicit parameters, proof terms, fully qualified names, universe, and disable beta reduction and notations during pretty printing";
    init_fn_pp_notation = "pp.notation": Bool = true,
        "(pretty printer) disable/enable notation (infix, mixfix, postfix operators and unicode characters)";
    init_fn_pp_parens = "pp.parens": Bool = false,
        "(pretty printer) if set to true, notation is wrapped in parentheses regardless of precedence";
    init_fn_pp_unicode = "pp.unicode": Bool = true,
        "(pretty printer) if set to false, avoid using non-unicode symbols when formatting";
    init_fn_pp_unicode_fun = "pp.unicode.fun": Bool = false,
        "(pretty printer) if set to true, use unicode `↦` notation for functions";
    init_fn_pp_match = "pp.match": Bool = true,
        "(pretty printer) disable/enable 'match' notation";
    init_fn_pp_sorry_source = "pp.sorrySource": Bool = false,
        "(pretty printer) if true, pretty print 'sorry' with its originating source position, if available";
    init_fn_pp_coercions = "pp.coercions": Bool = true,
        "(pretty printer) hide coercion applications";
    init_fn_pp_coercions_types = "pp.coercions.types": Bool = false,
        "(pretty printer) display coercion applications with a type ascription";
    init_fn_pp_universes = "pp.universes": Bool = false,
        "(pretty printer) display universe";
    init_fn_pp_full_names = "pp.fullNames": Bool = false,
        "(pretty printer) display fully qualified names";
    init_fn_pp_private_names = "pp.privateNames": Bool = false,
        "(pretty printer) display internal names assigned to private declarations";
    init_fn_pp_fun_binder_types = "pp.funBinderTypes": Bool = false,
        "(pretty printer) display types of lambda parameters";
    init_fn_pp_pi_binder_types = "pp.piBinderTypes": Bool = true,
        "(pretty printer) display types of pi parameters";
    init_fn_pp_pi_binder_names = "pp.piBinderNames": Bool = false,
        "(pretty printer) display names for pi parameters, even if they are unused; when `pp.piBinderNames.hygienic` is false then unused hygienic parameters are not displayed.";
    init_fn_pp_pi_binder_names_hygienic = "pp.piBinderNames.hygienic": Bool = false,
        "(pretty printer) if false, disables displaying names for unused pi parameters with hygienic names.";
    init_fn_pp_foralls = "pp.foralls": Bool = true,
        "(pretty printer) display pi types that are propositions using `∀` notation rather than with dependent arrows";
    init_fn_pp_let_var_types = "pp.letVarTypes": Bool = false,
        "(pretty printer) display types of let-bound variables";
    init_fn_pp_nat_lit = "pp.natLit": Bool = false,
        "(pretty printer) display raw natural number literals with `nat_lit` prefix";
    init_fn_pp_numeric_types = "pp.numericTypes": Bool = false,
        "(pretty printer) display types of numeric literals";
    init_fn_pp_mdata = "pp.mdata": Bool = false,
        "(pretty printer) displays a representation of mdata annotations";
    init_fn_pp_instantiate_m_vars = "pp.instantiateMVars": Bool = true,
        "(pretty printer) instantiate mvars before delaborating";
    init_fn_pp_mvars = "pp.mvars": Bool = true,
        "(pretty printer) display names of metavariables when true, and otherwise display them as '?_' (for expression metavariables) and as '_' (for universe level metavariables)";
    init_fn_pp_mvars_levels = "pp.mvars.levels": Bool = true,
        "(pretty printer) display universe level metavariables as `?u.22` when true, and otherwise display them as '_'. When either 'pp.mvars' or 'pp.mvars.anonymous' is false, this is 'false' as well.";
    init_fn_pp_mvars_anonymous = "pp.mvars.anonymous": Bool = true,
        "(pretty printer) display names for auto-generated metavariables such as `?m.22` when true, and otherwise display them as '?_' (for expression metavariables) and as '_' (for universe level metavariables). When 'pp.mvars' is false, this is 'false' as well.";
    init_fn_pp_mvars_with_type = "pp.mvars.withType": Bool = false,
        "(pretty printer) display metavariables with a type ascription";
    init_fn_pp_mvars_delayed = "pp.mvars.delayed": Bool = false,
        "(pretty printer) display delayed assigned metavariables when true, otherwise display what they are assigned to";
    init_fn_pp_fvars_anonymous = "pp.fvars.anonymous": Bool = true,
        "(pretty printer) display names for loose free variables (not in the local context) such as `_fvar.22` when true, and otherwise display them as `_fvar._`. Useful for stabilizing output in `#guard_msgs`.";
    init_fn_pp_beta = "pp.beta": Bool = false,
        "(pretty printer) apply beta-reduction when pretty printing";
    init_fn_pp_structure_instances = "pp.structureInstances": Bool = true,
        "(pretty printer) display structure instances using the '{ fieldName := fieldValue, ... }' notation, or using '⟨fieldValue, ... ⟩' if structure is tagged with the '@[pp_using_anonymous_constructor]' attribute";
    init_fn_pp_structure_instances_flatten = "pp.structureInstances.flatten": Bool = true,
        "(pretty printer) flatten nested structure instances for parent projections";
    init_fn_pp_structure_instances_defaults = "pp.structureInstances.defaults": Bool = false,
        "(pretty printer) if false, omit structure instance fields that equal their default values";
    init_fn_pp_field_notation = "pp.fieldNotation": Bool = true,
        "(pretty printer) use field notation when pretty printing, including for structure projections, unless '@[pp_nodot]' is applied";
    init_fn_pp_field_notation_generalized = "pp.fieldNotation.generalized": Bool = true,
        "(pretty printer) when `pp.fieldNotation` is true, enable using generalized field notation when the argument for field notation is the first explicit argument";
    init_fn_pp_explicit = "pp.explicit": Bool = false,
        "(pretty printer) display implicit arguments";
    init_fn_pp_structure_instance_types = "pp.structureInstanceTypes": Bool = false,
        "(pretty printer) display type of structure instances";
    init_fn_pp_safe_shadowing = "pp.safeShadowing": Bool = true,
        "(pretty printer) allow variable shadowing if there is no collision";
    init_fn_pp_tag_app_fns = "pp.tagAppFns": Bool = false,
        "(pretty printer) tag all constants that are the function in a function application";
    init_fn_pp_proofs = "pp.proofs": Bool = false,
        "(pretty printer) display proofs when true, and replace proofs appearing within expressions by `⋯` when false";
    init_fn_pp_proofs_with_type = "pp.proofs.withType": Bool = false,
        "(pretty printer) when `pp.proofs` is false, adds a type ascription to the omitted proof";
    init_fn_pp_proofs_threshold = "pp.proofs.threshold": Nat = 0,
        "(pretty printer) when `pp.proofs` is false, controls the complexity of proofs at which they begin being replaced with `⋯`";
    init_fn_pp_instances = "pp.instances": Bool = true,
        "(pretty printer) if set to false, replace inst-implicit arguments to explicit applications with placeholders";
    init_fn_pp_instance_types = "pp.instanceTypes": Bool = false,
        "(pretty printer) when printing explicit applications, show the types of inst-implicit arguments";
    init_fn_pp_deep_terms = "pp.deepTerms": Bool = false,
        "(pretty printer) display deeply nested terms, replacing them with `⋯` if set to false";
    init_fn_pp_deep_terms_threshold = "pp.deepTerms.threshold": Nat = 50,
        "(pretty printer) when `pp.deepTerms` is false, the depth at which terms start being replaced with `⋯`";
    init_fn_pp_motives_pi = "pp.motives.pi": Bool = true,
        "(pretty printer) print all motives that return pi types";
    init_fn_pp_motives_non_const = "pp.motives.nonConst": Bool = false,
        "(pretty printer) print all motives that are not constant functions";
    init_fn_pp_motives_all = "pp.motives.all": Bool = false,
        "(pretty printer) print all motives";
}
